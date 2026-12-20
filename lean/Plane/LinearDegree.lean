import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # A linear total-degree bound for a product of new plane models

This is a degree calculation, not a construction of the models. The geometric inputs
(including the choice of a line in the rational genus-zero case, the genus-one model
and the bound on the exceptional set) are supplied by the caller. In particular there
is no assertion here about Hilbert irreducibility or preservation of rational points.
-/

namespace Plane.LinearDegree
open MvPolynomial

/-- Prescribed genus-one degree, where `b` counts the points of `B`. -/
def genusOneDegree (d b : ℕ) : ℕ := if b = 0 then d else max 3 b

/-- Degree data only. Constants, including a discarded factor replaced by `1`, cost
nothing. Every nonconstant branch consumes positive original degree. -/
inductive ModelDegree (d : ℕ) : ℕ → Prop where
  | constant : ModelDegree d 0
  | line (hd : 1 ≤ d) : ModelDegree d 1
  | genusOne {b : ℕ} (hd : 3 ≤ d) (hb : b ≤ 16) : ModelDegree d (genusOneDegree d b)

/-- Use an actual finite exceptional set, without choosing an ordering of its points. -/
theorem ModelDegree.of_finset {α : Type*} [DecidableEq α] {d n : ℕ} (B : Finset α)
    (hd : 3 ≤ d) (hb : B.card ≤ 16) (hn : n = if B = ∅ then d else max 3 B.card) :
    ModelDegree d n := by
  rw [hn]
  simpa only [genusOneDegree, Finset.card_eq_zero] using ModelDegree.genusOne hd hb

/-- Only the nonempty genus-one case needs the ratio `16 / 3`. -/
theorem ModelDegree.bound {d n : ℕ} (h : ModelDegree d n) : 3 * n ≤ 16 * d := by
  cases h with
  | constant => simp
  | line hd => omega
  | genusOne hd hb =>
    unfold genusOneDegree
    split <;> omega

variable {ι : Type*}

/-- The actual model degrees may be smaller than the prescribed `n`. No factor is
required to be nonzero, and the empty product is the constant `1`. -/
theorem totalDegree_prod_le_of_bounds (t : Finset ι) (P : ι → MvPolynomial (Fin 2) ℤ)
    (d n : ι → ℕ) (D : ℕ) (hd : (∑ i ∈ t, d i) ≤ D)
    (hmodel : ∀ i ∈ t, ModelDegree (d i) (n i)) (hP : ∀ i ∈ t, (P i).totalDegree ≤ n i) :
    3 * (∏ i ∈ t, P i).totalDegree ≤ 16 * D := by
  calc
    _ ≤ 3 * ∑ i ∈ t, n i := Nat.mul_le_mul_left 3
      ((totalDegree_finsetProd t P).trans (Finset.sum_le_sum hP))
    _ ≤ 16 * ∑ i ∈ t, d i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ (hmodel i hi).bound
    _ ≤ 16 * D := Nat.mul_le_mul_left 16 hd

/-- Direct version for the measured degrees of the integer polynomial factors. -/
theorem totalDegree_prod_le_of_sum_le (t : Finset ι) (P : ι → MvPolynomial (Fin 2) ℤ)
    (d : ι → ℕ) (D : ℕ) (hd : (∑ i ∈ t, d i) ≤ D)
    (hmodel : ∀ i ∈ t, ModelDegree (d i) (P i).totalDegree) :
    3 * (∏ i ∈ t, P i).totalDegree ≤ 16 * D :=
  totalDegree_prod_le_of_bounds t P d (fun i ↦ (P i).totalDegree) D hd hmodel (fun _ _ ↦ le_rfl)

/-- Only retained indices need model data. A scalar, even zero, adds no degree. -/
theorem totalDegree_C_mul_prod_le_of_subset (keep all : Finset ι) (a : ℤ)
    (P : ι → MvPolynomial (Fin 2) ℤ) (d : ι → ℕ) (D : ℕ) (hkeep : keep ⊆ all)
    (hd : (∑ i ∈ all, d i) ≤ D) (hmodel : ∀ i ∈ keep, ModelDegree (d i) (P i).totalDegree) :
    3 * (C a * ∏ i ∈ keep, P i).totalDegree ≤ 16 * D := by
  have h := totalDegree_mul (C a) (∏ i ∈ keep, P i)
  rw [totalDegree_C, zero_add] at h
  exact (Nat.mul_le_mul_left 3 h).trans (totalDegree_prod_le_of_sum_le keep P d D
    ((Finset.sum_le_sum_of_subset hkeep).trans hd) hmodel)

/-- Alternatively, recover the budget from the original polynomial. The *product*
of original factors must divide the nonzero input, not merely each factor separately.
The original factors may be over either `ℤ` or `ℚ`; the output is always over `ℤ`. -/
theorem totalDegree_prod_le_of_dvd {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    (t : Finset ι) (f : ι → MvPolynomial (Fin 2) R) (F : MvPolynomial (Fin 2) R)
    (P : ι → MvPolynomial (Fin 2) ℤ) (hF : F ≠ 0) (hdiv : (∏ i ∈ t, f i) ∣ F)
    (hmodel : ∀ i ∈ t, ModelDegree (f i).totalDegree (P i).totalDegree) :
    3 * (∏ i ∈ t, P i).totalDegree ≤ 16 * F.totalDegree := by
  refine totalDegree_prod_le_of_sum_le t P (fun i ↦ (f i).totalDegree) _ ?_ hmodel
  refine le_trans ?_ (totalDegree_le_of_dvd_of_isDomain hdiv hF)
  have hp := ne_zero_of_dvd_ne_zero hF hdiv
  clear hdiv hmodel
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i t hi ih =>
    rw [Finset.prod_cons] at hp ⊢
    rw [Finset.sum_cons, totalDegree_mul_of_isDomain (left_ne_zero_of_mul hp)
      (right_ne_zero_of_mul hp)]
    exact Nat.add_le_add_left (ih (right_ne_zero_of_mul hp)) _

end Plane.LinearDegree
