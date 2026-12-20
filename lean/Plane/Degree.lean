import Plane.Delete
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Nat.Choose.Basic

/-! # Total degree of the one-query polynomial

The substitution and product estimates hold without any hypotheses on rational points.
The arithmetic step takes bounds on the deletion sets as input; it does not derive them
from the geometry of the curves.
-/
namespace Plane.Degree
open MvPolynomial Plane.Delete

/-- Substituting polynomials of degree at most `n` multiplies total degree by at most `n`. -/
theorem totalDegree_bind₁_le {σ τ R : Type*} [CommSemiring R] (p : MvPolynomial σ R)
    (g : σ → MvPolynomial τ R) (n : ℕ) (hg : ∀ i, (g i).totalDegree ≤ n) :
    (bind₁ g p).totalDegree ≤ p.totalDegree * n := by
  calc
    _ = (∑ m ∈ p.support, bind₁ g (monomial m (p.coeff m))).totalDegree := by
      rw [← map_sum, ← p.as_sum]
    _ ≤ _ := by
      refine totalDegree_finsetSum_le fun m hm ↦ ?_
      rw [bind₁_monomial]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans ?_
      calc
        _ ≤ ∑ i ∈ m.support, m i * n := Finset.sum_le_sum fun i _ ↦
          (totalDegree_pow (g i) (m i)).trans (Nat.mul_le_mul_left _ (hg i))
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact Nat.mul_le_mul_right n (le_totalDegree hm)

/-- The two substitution coordinates have degrees at most `1` and `S.card + 1`. -/
theorem totalDegree_cut_le (f : MvPolynomial (Fin 2) ℚ) (S : Finset ℚ) (c : ℚ) :
    (cut f S c).totalDegree ≤ f.totalDegree * (S.card + 1) := by
  have h : (∏ s ∈ S, (X 0 - C s : MvPolynomial (Fin 2) ℚ)).totalDegree ≤ S.card := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _s ∈ S, 1 := Finset.sum_le_sum fun s _ ↦
        (totalDegree_sub_C_le _ s).trans_eq (totalDegree_X _)
      _ = S.card := by simp
  unfold cut
  apply totalDegree_bind₁_le
  intro i
  fin_cases i
  · change (X 0 : MvPolynomial (Fin 2) ℚ).totalDegree ≤ S.card + 1
    rw [totalDegree_X]
    exact Nat.le_add_left 1 S.card
  · change (C c + (∏ s ∈ S, (X 0 - C s)) * X 1 : MvPolynomial (Fin 2) ℚ).totalDegree ≤
      S.card + 1
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add h (totalDegree_X _).le)

variable {ι : Type*}

/-- Each factor of the query may have its own deletion set and ordinate. -/
theorem totalDegree_prod_cut_le (t : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ)
    (S : ι → Finset ℚ) (c : ι → ℚ) :
    (∏ i ∈ t, cut (f i) (S i) (c i)).totalDegree ≤
      ∑ i ∈ t, (f i).totalDegree * ((S i).card + 1) :=
  (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦
    totalDegree_cut_le (f i) (S i) (c i))

/-- The numerical step, independent of the polynomials. Here `k i` counts deleted fibres. -/
theorem sum_degree_card_le (t : Finset ι) (d k : ι → ℕ) (D : ℕ)
    (hd : (∑ i ∈ t, d i) ≤ D) (hk : ∀ i ∈ t, k i ≤ Nat.choose (d i - 1) 2 + 15) :
    (∑ i ∈ t, d i * (k i + 1)) ≤ D * (16 + Nat.choose (D - 1) 2) := by
  calc
    _ ≤ ∑ i ∈ t, d i * (16 + Nat.choose (D - 1) 2) := by
      refine Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _ ?_
      have hdi := (Finset.single_le_sum (f := d) (fun j _ ↦ Nat.zero_le (d j)) hi).trans hd
      have hchoose := Nat.choose_le_choose 2 (Nat.sub_le_sub_right hdi 1)
      have hki := hk i hi
      omega
    _ ≤ _ := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hd

/-- A sum-of-degrees budget and factorwise cardinality estimates suffice. -/
theorem totalDegree_prod_cut_le_of_sum_le (t : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ)
    (S : ι → Finset ℚ) (c : ι → ℚ) (D : ℕ) (hd : (∑ i ∈ t, (f i).totalDegree) ≤ D)
    (hS : ∀ i ∈ t, (S i).card ≤ Nat.choose ((f i).totalDegree - 1) 2 + 15) :
    (∏ i ∈ t, cut (f i) (S i) (c i)).totalDegree ≤ D * (16 + Nat.choose (D - 1) 2) :=
  (totalDegree_prod_cut_le t f S c).trans
    (sum_degree_card_le t (fun i ↦ (f i).totalDegree) (fun i ↦ (S i).card) D hd hS)

/-- The retained factors consume at most the input degree if their product divides `F ≠ 0`.
Divisibility of each factor separately would not rule out double counting. -/
theorem sum_totalDegree_le_of_prod_dvd (t : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ)
    (F : MvPolynomial (Fin 2) ℚ) (hF : F ≠ 0) (hdiv : (∏ i ∈ t, f i) ∣ F) :
    (∑ i ∈ t, (f i).totalDegree) ≤ F.totalDegree := by
  have hp := ne_zero_of_dvd_ne_zero hF hdiv
  refine le_trans ?_ (totalDegree_le_of_dvd_of_isDomain hdiv hF)
  clear hdiv
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i t hi ih =>
    rw [Finset.prod_cons] at hp ⊢
    rw [Finset.sum_cons, totalDegree_mul_of_isDomain (left_ne_zero_of_mul hp)
      (right_ne_zero_of_mul hp)]
    exact Nat.add_le_add_left (ih (right_ne_zero_of_mul hp)) _

/-- The degree estimate with the genus-dependent cardinality bound supplied explicitly.
`hpa` ensures that subtraction of the genus in `hS` is not truncated in `ℕ`. -/
theorem totalDegree_prod_cut_le_of_genus (F : MvPolynomial (Fin 2) ℚ) (t : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℚ) (S : ι → Finset ℚ) (c : ι → ℚ) (g : ι → ℕ)
    (D : ℕ) (hF : F ≠ 0) (hD : F.totalDegree ≤ D) (hdiv : (∏ i ∈ t, f i) ∣ F)
    (hg : ∀ i ∈ t, g i ≤ 1) (hpa : ∀ i ∈ t, g i ≤ Nat.choose ((f i).totalDegree - 1) 2)
    (hS : ∀ i ∈ t, (S i).card ≤ Nat.choose ((f i).totalDegree - 1) 2 - g i + 16 * g i) :
    (∏ i ∈ t, cut (f i) (S i) (c i)).totalDegree ≤ D * (16 + Nat.choose (D - 1) 2) := by
  refine totalDegree_prod_cut_le_of_sum_le t f S c D
    ((sum_totalDegree_le_of_prod_dvd t f F hF hdiv).trans hD) ?_
  intro i hi
  have hgi := hg i hi
  have hpai := hpa i hi
  have hSi := hS i hi
  omega

end Plane.Degree
