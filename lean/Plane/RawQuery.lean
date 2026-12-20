import Plane.Query
import Plane.Box

/-! # Executable sparse plane queries

`cut` and `transform` compute the very polynomials specified by `Delete.cut` and
`Query.transform`. Only the proofs use the abstract polynomial ring operations.
The executable path folds over finite supports, then clears denominators **once**
on the product. `cutTable` and `queryTable` return nonzero integer coefficient
triples, not a procedure that needs a candidate point to construct the query.
-/

namespace Plane.RawQuery
open MvPolynomial

variable {ι : Type*}

private abbrev QPoly := MvPolynomial (Fin 2) ℚ
private abbrev Exponent := Fin 2 →₀ ℕ

/-! ## Computable sparse arithmetic -/

private def pack (d : Fin 2 → ℕ) : Exponent :=
  ⟨Finset.univ.filter (fun i ↦ d i ≠ 0), d, by simp⟩

private def term (d : Exponent) (q : ℚ) : QPoly :=
  AddMonoidAlgebra.ofCoeff ⟨if q = 0 then ∅ else {d}, fun e ↦ if d = e then q else 0, by
    intro e
    by_cases h : q = 0 <;> simp [h, eq_comm]⟩

private theorem term_eq (d : Exponent) (q : ℚ) : term d q = monomial d q := by
  apply MvPolynomial.ext
  intro e
  rw [coeff_monomial]
  rfl

private def constQ (q : ℚ) : QPoly := term 0 q

private theorem constQ_eq (q : ℚ) : constQ q = C q := by
  rw [constQ, term_eq, C_apply]

private def varQ (i : Fin 2) : QPoly := term (pack fun j ↦ if i = j then 1 else 0) 1

private theorem varQ_eq (i : Fin 2) : varQ i = X i := by
  have h : (pack fun j ↦ if i = j then 1 else 0) = Finsupp.single i 1 := by
    ext j
    rw [Finsupp.single_apply]
    rfl
  rw [varQ, term_eq, h]
  rfl

/-- Merge equal exponents, removing cancellations from the support. -/
private def plus (p q : QPoly) : QPoly :=
  AddMonoidAlgebra.ofCoeff ⟨(p.support ∪ q.support).filter (fun d ↦ p.coeff d + q.coeff d ≠ 0),
    fun d ↦ p.coeff d + q.coeff d, by
      intro d
      rw [Finset.mem_filter, and_iff_right_iff_imp]
      intro h
      by_contra hn
      rw [Finset.mem_union, mem_support_iff, mem_support_iff, not_or, not_not, not_not] at hn
      exact h (by rw [hn.1, hn.2, zero_add])⟩

private theorem plus_eq (p q : QPoly) : plus p q = p + q := by
  apply MvPolynomial.ext
  intro d
  rw [AddMonoidAlgebra.coeff_add]
  rfl

private instance : Std.Commutative plus := ⟨by intros; simp only [plus_eq, add_comm]⟩
private instance : Std.Associative plus := ⟨by intros; simp only [plus_eq, add_assoc]⟩

private def sumQ (t : Finset ι) (f : ι → QPoly) : QPoly := t.fold plus (constQ 0) f

private theorem sumQ_eq (t : Finset ι) (f : ι → QPoly) : sumQ t f = ∑ i ∈ t, f i := by
  classical
  unfold sumQ
  induction t using Finset.induction_on with
  | empty => rw [Finset.fold_empty, constQ_eq, map_zero, Finset.sum_empty]
  | @insert i t hi ih => rw [Finset.fold_insert hi, plus_eq, ih, Finset.sum_insert hi]

/-- Sparse convolution: only pairs of nonzero monomials contribute. -/
private def times (p q : QPoly) : QPoly :=
  sumQ p.support fun d ↦ sumQ q.support fun e ↦
    term (pack fun i ↦ d i + e i) (p.coeff d * q.coeff e)

private theorem times_eq (p q : QPoly) : times p q = p * q := by
  have h (d e : Exponent) : (pack fun i ↦ d i + e i) = d + e := by ext; rfl
  simp only [times, sumQ_eq, term_eq, h, ← monomial_mul_monomial, ← Finset.mul_sum,
    ← Finset.sum_mul, ← MvPolynomial.as_sum]

private instance : Std.Commutative times := ⟨by intros; simp only [times_eq, mul_comm]⟩
private instance : Std.Associative times := ⟨by intros; simp only [times_eq, mul_assoc]⟩

/-- An empty product is the constant polynomial one. -/
def product (t : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ :=
  t.fold times (constQ 1) f

theorem product_eq (t : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ) :
    product t f = ∏ i ∈ t, f i := by
  classical
  unfold product
  induction t using Finset.induction_on with
  | empty => rw [Finset.fold_empty, constQ_eq, map_one, Finset.prod_empty]
  | @insert i t hi ih => rw [Finset.fold_insert hi, times_eq, ih, Finset.prod_insert hi]

private def power (p : QPoly) (n : ℕ) : QPoly := product (Finset.range n) fun _ ↦ p

private theorem power_eq (p : QPoly) (n : ℕ) : power p n = p ^ n := by
  rw [power, product_eq, Finset.prod_const, Finset.card_range]

/-! ## Substitution and integer output -/

/-- Expand `f(X,c + (∏ s ∈ S, (X-s))Y)` before any point is supplied. -/
def cut (f : MvPolynomial (Fin 2) ℚ) (S : Finset ℚ) (c : ℚ) : MvPolynomial (Fin 2) ℚ :=
  let w := product S fun s ↦ plus (varQ 0) (constQ (-s))
  let g := ![varQ 0, plus (constQ c) (times w (varQ 1))]
  sumQ f.support fun d ↦ times (constQ (f.coeff d)) (product d.support fun i ↦ power (g i) (d i))

theorem cut_eq (f : MvPolynomial (Fin 2) ℚ) (S : Finset ℚ) (c : ℚ) :
    cut f S c = Delete.cut f S c := by
  let g : Fin 2 → QPoly := ![X 0, C c + (∏ s ∈ S, (X 0 - C s)) * X 1]
  calc
    _ = ∑ d ∈ f.support, bind₁ g (monomial d (f.coeff d)) := by
      simp only [cut, sumQ_eq, product_eq, times_eq, power_eq, plus_eq, varQ_eq, constQ_eq,
        map_neg, ← sub_eq_add_neg, bind₁_monomial, g]
    _ = _ := by rw [← map_sum, ← f.as_sum]; rfl

/-- The executable counterpart of `Query.transform`, including the same integral scaling. -/
def transform (t : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ)
    (S : ι → Finset ℚ) (c : ι → ℚ) : MvPolynomial (Fin 2) ℤ :=
  Clear.clearDenoms (product t fun i ↦ cut (f i) (S i) (c i))

theorem transform_eq (t : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ)
    (S : ι → Finset ℚ) (c : ι → ℚ) : transform t f S c = Query.transform t f S c := by
  simp only [transform, product_eq, cut_eq, Query.transform]

/-- Sparse output rows `(X exponent, Y exponent, integer coefficient)`. -/
abbrev Table := Finset (ℕ × ℕ × ℤ)

def rows (p : MvPolynomial (Fin 2) ℤ) : Table :=
  p.support.image fun d ↦ (d 0, d 1, p.coeff d)

/-- No zero rows or ambiguous coefficients occur in the exported table. -/
theorem mem_rows_iff (p : MvPolynomial (Fin 2) ℤ) (d : Fin 2 →₀ ℕ) (z : ℤ) :
    (d 0, d 1, z) ∈ rows p ↔ p.coeff d = z ∧ z ≠ 0 := by
  rw [rows, Finset.mem_image]
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨h₀, h₁, hz⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    have hed : e = d := by ext i; fin_cases i <;> assumption
    subst e
    exact ⟨hz, hz ▸ mem_support_iff.mp he⟩
  · rintro ⟨rfl, hn⟩
    exact ⟨d, mem_support_iff.mpr hn, rfl⟩

def evalTable (r : Table) (x y : ℚ) : ℚ :=
  ∑ a ∈ r, (a.2.2 : ℚ) * (x ^ a.1 * y ^ a.2.1)

theorem eval_rows (p : MvPolynomial (Fin 2) ℤ) (x y : ℚ) :
    evalTable (rows p) x y = eval₂ (Int.castRingHom ℚ) ![x, y] p := by
  rw [evalTable, rows, Finset.sum_image, eval₂_eq']
  · simp only [Fin.prod_univ_two]; rfl
  · intro d _ e _ h
    obtain ⟨h₀, h₁, _⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    ext i
    fin_cases i
    · exact h₀
    · exact h₁

/-- One cut in the same finite support / coefficient format as `Box.ofCoeffs`. -/
def cutTable (s : Finset (ℕ × ℕ)) (a : ℕ → ℕ → ℚ) (S : Finset ℚ) (c : ℚ) : Table :=
  rows (Clear.clearDenoms (cut (Box.ofCoeffs s a) S c))

/-- All factors are cut before multiplying; no degree or avoidance hypotheses are needed. -/
def queryTable (t : Finset ι) (s : ι → Finset (ℕ × ℕ)) (a : ι → ℕ → ℕ → ℚ)
    (S : ι → Finset ℚ) (c : ι → ℚ) : Table :=
  rows (transform t (fun i ↦ Box.ofCoeffs (s i) (a i)) S c)

theorem eval_cutTable_eq_zero_iff (s : Finset (ℕ × ℕ)) (a : ℕ → ℕ → ℚ)
    (S : Finset ℚ) (c x y : ℚ) :
    evalTable (cutTable s a S c) x y = 0 ↔
      (∑ ij ∈ s, a ij.1 ij.2 * (x ^ ij.1 * (c + Delete.weight S x * y) ^ ij.2)) = 0 := by
  rw [cutTable, eval_rows, Clear.eval₂_clearDenoms_eq_zero_iff, cut_eq, Delete.eval_cut,
    Box.eval_ofCoeffs]

theorem eval_queryTable_eq_zero_iff (t : Finset ι) (s : ι → Finset (ℕ × ℕ))
    (a : ι → ℕ → ℕ → ℚ) (S : ι → Finset ℚ) (c : ι → ℚ) (x y : ℚ) :
    evalTable (queryTable t s a S c) x y = 0 ↔ ∃ i ∈ t,
      (∑ ij ∈ s i, a i ij.1 ij.2 * (x ^ ij.1 * (c i + Delete.weight (S i) x * y) ^ ij.2)) = 0 := by
  simp only [queryTable, eval_rows, transform, Clear.eval₂_clearDenoms_eq_zero_iff,
    product_eq, map_prod, Finset.prod_eq_zero_iff, cut_eq, Delete.eval_cut, Box.eval_ofCoeffs]

theorem queryTable_points (t : Finset ι) (s : ι → Finset (ℕ × ℕ)) (a : ι → ℕ → ℕ → ℚ)
    (S : ι → Finset ℚ) (c : ι → ℚ) :
    {p : ℚ × ℚ | evalTable (queryTable t s a S c) p.1 p.2 = 0} =
      Clear.intPoints (Query.transform t (fun i ↦ Box.ofCoeffs (s i) (a i)) S c) := by
  ext p
  rw [Set.mem_ofPred_eq, queryTable, eval_rows, transform_eq]
  rfl

/-- Actual deletion (rather than just a substitution identity) requires avoidance.
A rational zero of the output exists exactly when a retained factor has a point
outside its excluded fibres. -/
theorem queryTable_nonempty_iff (t : Finset ι) (s : ι → Finset (ℕ × ℕ)) (a : ι → ℕ → ℕ → ℚ)
    (S : ι → Finset ℚ) (c : ι → ℚ)
    (havoid : ∀ i ∈ t, ∀ b ∈ S i, eval ![b, c i] (Box.ofCoeffs (s i) (a i)) ≠ 0) :
    {p : ℚ × ℚ | evalTable (queryTable t s a S c) p.1 p.2 = 0}.Nonempty ↔
      ∃ i ∈ t, ∃ p ∈ Delete.points (Box.ofCoeffs (s i) (a i)), p.1 ∉ S i := by
  rw [queryTable_points, Query.transform, Clear.intPoints_clearDenoms, Delete.prod_nonempty_iff]
  exact exists_congr fun i ↦ and_congr_right fun hi ↦ Delete.cut_nonempty_iff _ _ _ (havoid i hi)

-- For f = Y - X/2, S = {1}, c = 1, the integer cut is 2 - X + 2XY - 2Y.
#guard cutTable {(0, 1), (1, 0)} (fun i _ ↦ if i = 0 then 1 else -1/2) {1} 1 ==
  {(0, 0, 2), (1, 0, -1), (1, 1, 2), (0, 1, -2)}
-- Two cuts of Y: (1 + XY)(-1 + XY). The two XY contributions cancel.
#guard queryTable ({0, 1} : Finset ℕ) (fun _ ↦ {(0, 1)}) (fun _ _ _ ↦ 1)
  (fun _ ↦ {0}) (fun i ↦ if i = 0 then 1 else -1) == {(2, 2, 1), (0, 0, -1)}
#guard queryTable (∅ : Finset ℕ) (fun _ ↦ ∅) (fun _ _ _ ↦ 0) (fun _ ↦ ∅) (fun _ ↦ 0) ==
  {(0, 0, 1)}

end Plane.RawQuery
