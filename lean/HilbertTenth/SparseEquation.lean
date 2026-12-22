import HilbertTenth.Foundations

/-!
# Sparse input for bivariate equations

Every occurrence of `(i, j, c)` contributes `c * x ^ i * y ^ j`, including repeated
rows. Only the semantic maps use polynomials; evaluation and point testing run on lists.
-/

namespace HilbertTenth

universe u

/-- Rows are neither sorted nor required to have distinct exponent pairs. -/
abbrev SparseEquation (K : Type u) := List (ℕ × ℕ × K)

namespace SparseEquation

variable {K : Type u} [CommSemiring K]

/-- Evaluate the input directly, without equality tests on coefficients. -/
def eval (s : SparseEquation K) (p : K × K) : K :=
  (s.map fun t => t.2.2 * p.1 ^ t.1 * p.2 ^ t.2.1).sum

@[simp] theorem eval_nil (p : K × K) : eval [] p = 0 := by
  simp [eval]

@[simp] theorem eval_cons (i j : ℕ) (c : K) (s : SparseEquation K) (p : K × K) :
    eval ((i, j, c) :: s) p = c * p.1 ^ i * p.2 ^ j + s.eval p := by
  simp [eval]

@[simp] theorem eval_append (s t : SparseEquation K) (p : K × K) :
    eval (s ++ t) p = s.eval p + t.eval p := by
  simp [eval]

/-- Interpret the list as a sum, not a set, of monomials. -/
noncomputable def decode (s : SparseEquation K) : PlaneEquation K :=
  ⟨(s.map fun t => MvPolynomial.C t.2.2 * MvPolynomial.X (0 : Fin 2) ^ t.1 *
      MvPolynomial.X (1 : Fin 2) ^ t.2.1).sum⟩

@[simp] theorem eval_decode (s : SparseEquation K) (p : K × K) :
    s.decode.eval p = s.eval p := by
  simp [PlaneEquation.eval, decode, eval, map_list_sum, Function.comp_def]

/-- Choose an enumeration of the support. No order on the coefficients is needed. -/
noncomputable def encode (e : PlaneEquation K) : SparseEquation K :=
  e.polynomial.support.toList.map fun d => (d 0, d 1, e.polynomial.coeff d)

private theorem row_monomial (d : Fin 2 →₀ ℕ) (c : K) :
    MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ d 0 * MvPolynomial.X 1 ^ d 1 =
      MvPolynomial.monomial d c := by
  have hd : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) = d := by
    apply Finsupp.ext
    rw [Fin.forall_fin_two]
    simp
  rw [MvPolynomial.C_mul_X_pow_eq_monomial, ← MvPolynomial.monomial_add_single, hd]

/-- Equality of the actual polynomials, even over a finite semiring. -/
@[simp] theorem decode_encode (e : PlaneEquation K) : (encode e).decode = e := by
  obtain ⟨f⟩ := e
  simp only [encode, decode, List.map_map, Function.comp_def, row_monomial,
    Finset.sum_map_toList, MvPolynomial.support_sum_monomial_coeff]

theorem decode_surjective : Function.Surjective (decode (K := K)) :=
  fun e => ⟨encode e, decode_encode e⟩

theorem exists_decode_polynomial (f : MvPolynomial (Fin 2) K) :
    ∃ s : SparseEquation K, s.decode.polynomial = f :=
  ⟨encode ⟨f⟩, congrArg PlaneEquation.polynomial (decode_encode ⟨f⟩)⟩

@[simp] theorem eval_encode (e : PlaneEquation K) (p : K × K) :
    (encode e).eval p = e.eval p := by
  rw [← eval_decode, decode_encode]

theorem mem_solutions_iff (s : SparseEquation K) (p : K × K) :
    p ∈ s.decode.solutions ↔ s.eval p = 0 := by
  rw [PlaneEquation.mem_solutions, eval_decode]

variable [DecidableEq K]

/-- Decide membership at a supplied point, not existence over all of `K × K`. -/
def isSolution (s : SparseEquation K) (p : K × K) : Bool :=
  decide (s.eval p = 0)

@[simp] theorem isSolution_eq_true (s : SparseEquation K) (p : K × K) :
    s.isSolution p = true ↔ p ∈ s.decode.solutions := by
  simp [isSolution]

@[simp] theorem isSolution_eq_false (s : SparseEquation K) (p : K × K) :
    s.isSolution p = false ↔ p ∉ s.decode.solutions := by
  simp [isSolution]

/-- A finite search tests precisely the points in the supplied list. -/
theorem any_isSolution_iff (s : SparseEquation K) (ps : List (K × K)) :
    ps.any s.isSolution = true ↔ ∃ p ∈ ps, p ∈ s.decode.solutions := by
  simp only [List.any_eq_true, isSolution_eq_true]

/-- An explicit decision procedure for the semantic membership proposition. -/
def decidableMem (s : SparseEquation K) (p : K × K) : Decidable (p ∈ s.decode.solutions) :=
  decidable_of_iff (s.eval p = 0) (mem_solutions_iff s p).symm

end SparseEquation
end HilbertTenth
