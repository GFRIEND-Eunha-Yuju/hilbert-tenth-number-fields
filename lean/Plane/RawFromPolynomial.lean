import Plane.RawBridge

/-! # Executable round trip for integer plane polynomials

`RawQuery.rows` already encodes an arbitrary polynomial from its finite support.
`decode` recovers the polynomial itself, not just its rational zero set. On an
arbitrary `Finset` of triples it adds the coefficients at each exponent pair
and drops zeros. The query interface uses only the original `RawBridge.Input`.
-/

namespace Plane.RawFromPolynomial
open MvPolynomial Plane.RawQuery Plane.Clear

/-- Reconstruct the exponent vector without using abstract polynomial operations. -/
def exponent (a : ℕ × ℕ × ℤ) : Fin 2 →₀ ℕ :=
  ⟨Finset.univ.filter (fun i ↦ ![a.1, a.2.1] i ≠ 0), ![a.1, a.2.1], by simp⟩

@[simp] theorem exponent_row (d : Fin 2 →₀ ℕ) (z : ℤ) : exponent (d 0, d 1, z) = d := by
  ext i
  fin_cases i <;> rfl

/-- The integer coefficient at `d`, allowing distinct rows with the same exponents. -/
def coeffAt (r : Table) (d : Fin 2 →₀ ℕ) : ℤ :=
  ∑ a ∈ r, if exponent a = d then a.2.2 else 0

/-- Only exponent pairs present in the input need to be tested for cancellation. -/
def decode (r : Table) : MvPolynomial (Fin 2) ℤ :=
  AddMonoidAlgebra.ofCoeff {
    support := (r.image exponent).filter (fun d ↦ coeffAt r d ≠ 0)
    toFun := coeffAt r
    mem_support_toFun := by
      intro d
      rw [Finset.mem_filter, and_iff_right_iff_imp]
      intro h
      by_contra hn
      apply h
      refine Finset.sum_eq_zero fun a ha ↦ ite_eq_right ?_
      exact fun he ↦ hn (Finset.mem_image.mpr ⟨a, ha, he⟩) }

/-- Specification also for tables which are not already in canonical form. -/
theorem decode_eq_sum (r : Table) :
    decode r = ∑ a ∈ r, monomial (exponent a) a.2.2 := by
  apply MvPolynomial.ext
  intro d
  simp only [coeff_sum, coeff_monomial]
  rfl

/-- An unconditional left inverse for the existing executable encoder. -/
@[simp] theorem decode_rows (p : MvPolynomial (Fin 2) ℤ) : decode (rows p) = p := by
  rw [decode_eq_sum, rows, Finset.sum_image]
  · simpa only [exponent_row] using p.as_sum.symm
  · apply Function.Injective.injOn
    exact Function.LeftInverse.injective (g := exponent) (fun d ↦ exponent_row d _)

/-- Export the sparse rows together with their exact reconstruction certificate.
Only the rows are needed at runtime. -/
def encode (p : MvPolynomial (Fin 2) ℤ) : {r : Table // decode r = p} :=
  ⟨rows p, decode_rows p⟩

theorem rows_injective : Function.Injective rows :=
  Function.LeftInverse.injective (g := decode) decode_rows

/-- Decoding agrees with direct evaluation even if coefficients cancel. -/
theorem eval₂_decode (r : Table) (x y : ℚ) :
    eval₂ (Int.castRingHom ℚ) ![x, y] (decode r) = evalTable r x y := by
  rw [decode_eq_sum, eval₂_sum, evalTable]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  rfl

/-- Maximum row degree; exact on exported tables, which have no zero rows. -/
def tableDegree (r : Table) : ℕ := r.sup fun a ↦ a.1 + a.2.1

@[simp] theorem tableDegree_rows (p : MvPolynomial (Fin 2) ℤ) :
    tableDegree (rows p) = p.totalDegree := by
  rw [tableDegree, rows, Finset.sup_image, totalDegree]
  apply Finset.sup_congr rfl
  intro d _
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  rfl

/-- Rational solutions of a table of integer coefficients. -/
def tablePoints (r : Table) : Set (ℚ × ℚ) := {p | evalTable r p.1 p.2 = 0}

@[simp] theorem tablePoints_rows (p : MvPolynomial (Fin 2) ℤ) :
    tablePoints (rows p) = intPoints p := by
  ext q
  simp only [tablePoints, intPoints, Set.mem_ofPred_eq, eval_rows]

variable {ι : Type*}

/-- A caller supplies no table or proof that it represents the query. -/
def outputTable (d : RawBridge.Input ι) : Table := (encode d.output).val

@[simp] theorem decode_outputTable (d : RawBridge.Input ι) : decode (outputTable d) = d.output :=
  (encode d.output).property

/-- Detection, the promise and the degree budget directly on the exported rows. -/
theorem integer_query (d : RawBridge.Input ι) :
    ((intPoints d.F).Infinite ↔ (tablePoints (outputTable d)).Nonempty) ∧
    ((tablePoints (outputTable d)).Nonempty ↔ (tablePoints (outputTable d)).Infinite) ∧
    tableDegree (outputTable d) ≤ d.F.totalDegree * (16 + Nat.choose (d.F.totalDegree - 1) 2) := by
  simp only [outputTable, encode, tablePoints_rows, tableDegree_rows]
  exact RawBridge.integer_query d

#guard (encode (decode ∅)).val == ∅
#guard tableDegree (encode (decode {(4, 1, -3), (4, 1, 3), (2, 1, 1)})).val == 3
#guard rows (decode {(4, 0, -3), (4, 0, 3), (1, 2, 0), (0, 1000, -4), (0, 1000, 1)}) ==
  {(0, 1000, -3)}
#guard rows (decode (cutTable {(0, 1), (1, 0)} (fun i _ ↦ if i = 0 then 1 else -1/2) {1} 1)) ==
  {(0, 0, 2), (1, 0, -1), (1, 1, 2), (0, 1, -2)}

end Plane.RawFromPolynomial
