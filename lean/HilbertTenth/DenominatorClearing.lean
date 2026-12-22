import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# A bounded denominator for an algebraic root

In a number field, scaling a root by the absolute leading coefficient puts it
in the ring of integers. This supplies the integral input for trace coordinates.
The scaling argument itself works over any commutative ring.
-/

namespace HilbertTenth.DenominatorClearing

open Polynomial

variable {p : ℤ[X]} {U : ℕ} {K : Type*} [CommRing K] {a : K}

/-- A nonzero polynomial gives a positive natural denominator. -/
theorem one_le_natAbs_leadingCoeff (hp : p ≠ 0) : 1 ≤ p.leadingCoeff.natAbs :=
  Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp)

/-- Removing the sign of the leading coefficient preserves integrality. -/
theorem isIntegral_natAbs_leadingCoeff_mul (ha : aeval a p = 0) :
    IsIntegral ℤ ((p.leadingCoeff.natAbs : K) * a) := by
  have h := isIntegral_leadingCoeff_smul p a ha
  rw [zsmul_eq_mul] at h
  rcases Int.natAbs_eq p.leadingCoeff with hpos | hneg
  · rw [hpos, Int.cast_natCast] at h
    exact h
  · rw [hneg, Int.cast_neg, Int.cast_natCast, neg_mul] at h
    simpa only [neg_neg] using h.neg

/-- The absolute leading coefficient clears the root without a height hypothesis. -/
theorem clear_denominator (hp : p ≠ 0) (ha : aeval a p = 0) :
    1 ≤ p.leadingCoeff.natAbs ∧ IsIntegral ℤ ((p.leadingCoeff.natAbs : K) * a) :=
  ⟨one_le_natAbs_leadingCoeff hp, isIntegral_natAbs_leadingCoeff_mul ha⟩

/-- It suffices to bound the finitely many coefficients on the support. -/
theorem clear_bounded_of_support (hp : p ≠ 0) (ha : aeval a p = 0)
    (hU : ∀ i ∈ p.support, (p.coeff i).natAbs ≤ U) :
    1 ≤ p.leadingCoeff.natAbs ∧ p.leadingCoeff.natAbs ≤ U ∧
      IsIntegral ℤ ((p.leadingCoeff.natAbs : K) * a) :=
  ⟨one_le_natAbs_leadingCoeff hp, hU p.natDegree (natDegree_mem_support_of_nonzero hp),
    isIntegral_natAbs_leadingCoeff_mul ha⟩

/-- Clear denominators with the explicit multiplier certified by a coefficient bound. -/
theorem clear_bounded (hp : p ≠ 0) (ha : aeval a p = 0)
    (hU : ∀ i, (p.coeff i).natAbs ≤ U) :
    1 ≤ p.leadingCoeff.natAbs ∧ p.leadingCoeff.natAbs ≤ U ∧
      IsIntegral ℤ ((p.leadingCoeff.natAbs : K) * a) :=
  clear_bounded_of_support hp ha fun i _ => hU i

/-- Interface for a trace-coordinate search over denominators from `1` to `U`. -/
theorem exists_bounded (hp : p ≠ 0) (ha : aeval a p = 0)
    (hU : ∀ i, (p.coeff i).natAbs ≤ U) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ U ∧ IsIntegral ℤ ((c : K) * a) :=
  ⟨p.leadingCoeff.natAbs, clear_bounded hp ha hU⟩

end HilbertTenth.DenominatorClearing
