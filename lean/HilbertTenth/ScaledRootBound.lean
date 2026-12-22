import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Polynomial.CauchyBound

/-! # A uniform bound for scaled roots under complex embeddings

Multiplying Cauchy's bound by the norm of the leading coefficient cancels its
denominator. The remaining two terms are each bounded by the coefficient bound.
-/

namespace HilbertTenth.ScaledRootBound

open Polynomial NNReal

private theorem scaled_nnnorm_le {q : ℂ[X]} {z : ℂ} {U : ℝ≥0}
    (hq : q ≠ 0) (hz : q.IsRoot z) (hc : ∀ i, ‖q.coeff i‖₊ ≤ U) :
    ‖q.leadingCoeff‖₊ * ‖z‖₊ ≤ 2 * U := by
  have hl : 0 < ‖q.leadingCoeff‖₊ := nnnorm_pos.mpr (leadingCoeff_ne_zero.mpr hq)
  calc
    _ ≤ ‖q.leadingCoeff‖₊ * q.cauchyBound :=
      mul_le_mul_of_nonneg_left (hz.norm_lt_cauchyBound hq).le hl.le
    _ ≤ 2 * U := by
      rw [cauchyBound, mul_add, mul_div_cancel₀ _ hl.ne', mul_one, two_mul]
      exact add_le_add (Finset.sup_le fun i _ ↦ hc i) (hc q.natDegree)

private theorem nnnorm_intCast_natAbs (n : ℤ) :
    ‖Int.castRingHom ℂ n‖₊ = (n.natAbs : ℝ≥0) := by
  apply Subtype.ext
  change ‖(n : ℂ)‖ = ((n.natAbs : ℝ≥0) : ℝ)
  rw [Complex.norm_intCast, NNReal.coe_natCast, Nat.cast_natAbs, Int.cast_abs]

/-- Every complex embedding of a root scaled by the absolute leading coefficient
has norm at most twice the coefficient bound. This works for any field admitting
such an embedding, in particular for a number field. -/
theorem norm_le {K : Type*} [Field K] {p : ℤ[X]} {a : K} {U : ℕ}
    (hp : p ≠ 0) (hU : ∀ i, (p.coeff i).natAbs ≤ U) (ha : aeval a p = 0)
    (σ : K →+* ℂ) : ‖σ ((p.leadingCoeff.natAbs : K) * a)‖ ≤ 2 * (U : ℝ) := by
  have hf : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hroot : (p.map (Int.castRingHom ℂ)).IsRoot (σ a) := by
    rw [IsRoot.def, eval_map, RingHom.ext_int (Int.castRingHom ℂ) (σ.comp (algebraMap ℤ K)),
      ← hom_eval₂, ← aeval_def, ha, map_zero]
  have hc : ∀ i, ‖(p.map (Int.castRingHom ℂ)).coeff i‖₊ ≤ (U : ℝ≥0) := by
    intro i
    rw [coeff_map, nnnorm_intCast_natAbs]
    exact Nat.cast_le.mpr (hU i)
  have h := scaled_nnnorm_le ((Polynomial.map_ne_zero_iff hf).mpr hp) hroot hc
  rw [leadingCoeff_map_of_injective hf, nnnorm_intCast_natAbs] at h
  rw [_root_.map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  simpa using NNReal.coe_le_coe.mpr h

end HilbertTenth.ScaledRootBound
