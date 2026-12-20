import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Total degree of retained plane factors

A factorization certificate accounts for every occurrence, including multiplicities.
The retained indices form a finset, so charging them once needs only positivity of
 their exponents. No genus, irreducibility or pairwise coprimality test is needed.
-/

namespace Plane.TotalDegree
open MvPolynomial

variable {ι : Type*}

section Domain
variable {R : Type*} [CommSemiring R] [NoZeroDivisors R]

/-- A nonzero power has the expected degree, even when the exponent is zero. -/
theorem totalDegree_pow_eq (p : MvPolynomial (Fin 2) R) (n : ℕ) (h : p ^ n ≠ 0) :
    (p ^ n).totalDegree = n * p.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at h ⊢
    rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),
      ih (left_ne_zero_of_mul h), Nat.succ_mul]

/-- Count all occurrences, starting with zero degree for the empty product. -/
theorem totalDegree_prod_pow_eq (u : Finset ι) (f : ι → MvPolynomial (Fin 2) R)
    (e : ι → ℕ) (hp : (∏ i ∈ u, f i ^ e i) ≠ 0) :
    (∏ i ∈ u, f i ^ e i).totalDegree = ∑ i ∈ u, e i * (f i).totalDegree := by
  induction u using Finset.cons_induction with
  | empty => simp
  | cons i u hi ih =>
    rw [Finset.prod_cons] at hp ⊢
    rw [Finset.sum_cons, totalDegree_mul_of_isDomain (left_ne_zero_of_mul hp)
      (right_ne_zero_of_mul hp), totalDegree_pow_eq _ _ (left_ne_zero_of_mul hp),
      ih (right_ne_zero_of_mul hp)]

/-- Exact degree formula over the original coefficient ring, in particular `ℤ`.
Nonvanishing of the input already forces both scalar and product to be nonzero. -/
theorem totalDegree_eq_of_factorization (F : MvPolynomial (Fin 2) R) (u : Finset ι)
    (f : ι → MvPolynomial (Fin 2) R) (e : ι → ℕ) (a : R) (hF : F ≠ 0)
    (hfac : F = C a * ∏ i ∈ u, f i ^ e i) :
    F.totalDegree = ∑ i ∈ u, e i * (f i).totalDegree := by
  rw [hfac] at hF ⊢
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hF) (right_ne_zero_of_mul hF),
    totalDegree_C, zero_add, totalDegree_prod_pow_eq u f e (right_ne_zero_of_mul hF)]

/-- Only retained indices need positive multiplicity. -/
theorem sum_le_weighted (u t : Finset ι) (d e : ι → ℕ) (ht : t ⊆ u)
    (he : ∀ i ∈ t, 0 < e i) : (∑ i ∈ t, d i) ≤ ∑ i ∈ u, e i * d i := by
  calc
    _ ≤ ∑ i ∈ t, e i * d i := Finset.sum_le_sum fun i hi ↦ by
      simpa only [one_mul] using Nat.mul_le_mul_right (d i) (show 1 ≤ e i from he i hi)
    _ ≤ _ := Finset.sum_le_sum_of_subset ht

/-- Same-ring budget, including a factorization entirely over the integers. -/
theorem sum_totalDegree_le_of_factorization (F : MvPolynomial (Fin 2) R) (u t : Finset ι)
    (f : ι → MvPolynomial (Fin 2) R) (e : ι → ℕ) (a : R) (hF : F ≠ 0)
    (he : ∀ i ∈ u, 0 < e i) (hfac : F = C a * ∏ i ∈ u, f i ^ e i) (ht : t ⊆ u) :
    (∑ i ∈ t, (f i).totalDegree) ≤ F.totalDegree := by
  rw [totalDegree_eq_of_factorization F u f e a hF hfac]
  exact sum_le_weighted u t (fun i ↦ (f i).totalDegree) e ht (fun i hi ↦ he i (ht hi))

end Domain

/-- Extension from `ℤ` to `ℚ` preserves the entire support. -/
theorem totalDegree_map_int (F : MvPolynomial (Fin 2) ℤ) :
    (MvPolynomial.map (Int.castRingHom ℚ) F).totalDegree = F.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective F (show Function.Injective (Int.castRingHom ℚ) from
    Int.cast_injective)]

/-- Exact degree formula for the rational certificate of `Plane.Factor.query_cover`. -/
theorem totalDegree_eq_of_rat_factorization (F : MvPolynomial (Fin 2) ℤ) (u : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℚ) (e : ι → ℕ) (a : ℚ) (hF : F ≠ 0)
    (hfac : MvPolynomial.map (Int.castRingHom ℚ) F = C a * ∏ i ∈ u, f i ^ e i) :
    F.totalDegree = ∑ i ∈ u, e i * (f i).totalDegree := by
  rw [← totalDegree_map_int F]
  refine totalDegree_eq_of_factorization _ u f e a ?_ hfac
  intro hz
  exact hF (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    (hz.trans (map_zero _).symm))

/-- The `hd` argument of `Plane.Query.integer_query` and of
`Plane.LinearDegree.totalDegree_prod_le_of_sum_le` with `d i = (f i).totalDegree`. -/
theorem sum_totalDegree_le_of_rat_factorization (F : MvPolynomial (Fin 2) ℤ) (u t : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℚ) (e : ι → ℕ) (a : ℚ) (hF : F ≠ 0)
    (he : ∀ i ∈ u, 0 < e i)
    (hfac : MvPolynomial.map (Int.castRingHom ℚ) F = C a * ∏ i ∈ u, f i ^ e i)
    (ht : t ⊆ u) : (∑ i ∈ t, (f i).totalDegree) ≤ F.totalDegree := by
  rw [totalDegree_eq_of_rat_factorization F u f e a hF hfac]
  exact sum_le_weighted u t (fun i ↦ (f i).totalDegree) e ht (fun i hi ↦ he i (ht hi))

/-- Integer certificate, with retained factors measured after extension to `ℚ`. -/
theorem sum_totalDegree_map_le_of_integer_factorization (F : MvPolynomial (Fin 2) ℤ)
    (u t : Finset ι) (g : ι → MvPolynomial (Fin 2) ℤ) (e : ι → ℕ) (a : ℤ) (hF : F ≠ 0)
    (he : ∀ i ∈ u, 0 < e i) (hfac : F = C a * ∏ i ∈ u, g i ^ e i) (ht : t ⊆ u) :
    (∑ i ∈ t, (MvPolynomial.map (Int.castRingHom ℚ) (g i)).totalDegree) ≤ F.totalDegree := by
  simp only [totalDegree_map_int]
  exact sum_totalDegree_le_of_factorization F u t g e a hF he hfac ht

end Plane.TotalDegree
