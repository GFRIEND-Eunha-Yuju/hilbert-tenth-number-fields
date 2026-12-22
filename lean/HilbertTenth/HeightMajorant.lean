import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Integer parameters for the affine Effective Mordell estimate

Here `d` is the field degree, `δ` the degree bound and `D` the signed discriminant.
Only the numerical conversion is proved: a bound on an actual point still needs the
geometric estimate. The natural parameters are symbolic; no large power is evaluated.
-/

namespace HilbertTenth.HeightMajorant

/-- Coefficient of the logarithmic term. -/
def A (d δ : ℕ) : ℕ := (15 * δ * d) ^ (2 * 10 ^ 9 * d)

/-- Additive term. -/
def B (d δ : ℕ) : ℕ := (15 * δ * d) ^ (4 * 10 ^ 16 * d)

/-- Combine the coefficient bound and the absolute discriminant before taking logs. -/
def M (C : ℕ) (D : ℤ) : ℕ := C * D.natAbs

/-- The real-valued expression, before any change of height normalization. -/
noncomputable def affineBound (d δ : ℕ) (H : ℝ) (D : ℤ) : ℝ :=
  (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(D : ℝ)|) +
    (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

variable {C : ℕ} {D : ℤ} {H : ℝ}

/-- The natural-number premise is exactly the real absolute-value premise. -/
theorem one_le_natAbs_iff : 1 ≤ D.natAbs ↔ 1 ≤ |(D : ℝ)| := by
  rw [← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_one (R := ℝ), Nat.cast_le]

theorem M_pos (hC : 1 ≤ C) (hD : 1 ≤ D.natAbs) : 0 < M C D :=
  Nat.mul_pos hC hD

theorem log_M (hC : 1 ≤ C) (hD : 1 ≤ D.natAbs) :
    Real.log (M C D) = Real.log C + Real.log |(D : ℝ)| := by
  rw [M, Nat.cast_mul, Real.log_mul (ne_of_gt (Nat.cast_pos.mpr hC))
    (ne_of_gt (Nat.cast_pos.mpr hD)), Nat.cast_natAbs, Int.cast_abs]

/-- Cast the powers with both degrees still symbolic. -/
theorem affineBound_eq (d δ : ℕ) (H : ℝ) (D : ℤ) :
    affineBound d δ H D =
      (A d δ : ℝ) * (1 + H + Real.log |(D : ℝ)|) + (B d δ : ℝ) := by
  simp only [affineBound, A, B, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]

/-- At the endpoint `H = log C` merging the logarithms incurs no loss. -/
theorem affineBound_log_eq (d δ : ℕ) (hC : 1 ≤ C) (hD : 1 ≤ D.natAbs) :
    affineBound d δ (Real.log C) D =
      (A d δ : ℝ) * (1 + Real.log (M C D)) + (B d δ : ℝ) := by
  rw [affineBound_eq, log_M hC hD, add_assoc (1 : ℝ)]

/-- Integer parameters in the original normalization. No sign assumption on `H` is needed. -/
theorem affineBound_le (d δ : ℕ) (hH : H ≤ Real.log C) (hC : 1 ≤ C) (hD : 1 ≤ D.natAbs) :
    affineBound d δ H D ≤ (A d δ : ℝ) * (1 + Real.log (M C D)) + (B d δ : ℝ) := by
  rw [affineBound_eq, log_M hC hD, ← add_assoc (1 : ℝ)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_right hH 1) _) (Nat.cast_nonneg _)) _

/-- Scaling the entire estimate by `d` multiplies both natural coefficients, not `M`. -/
theorem mul_affineBound_le (d δ : ℕ) (hH : H ≤ Real.log C) (hC : 1 ≤ C) (hD : 1 ≤ D.natAbs) :
    (d : ℝ) * affineBound d δ H D ≤
      ((d * A d δ : ℕ) : ℝ) * (1 + Real.log (M C D)) + ((d * B d δ : ℕ) : ℝ) := by
  refine (mul_le_mul_of_nonneg_left (affineBound_le d δ hH hC hD)
    (Nat.cast_nonneg d : (0 : ℝ) ≤ d)).trans_eq ?_
  rw [mul_add, ← mul_assoc, Nat.cast_mul d (A d δ), Nat.cast_mul d (B d δ)]

/-- Pass from an estimate on `h / d` to one on `h` in the relative normalization. -/
theorem relative_le_of_div_le {d δ : ℕ} {h : ℝ} (hd : 0 < d) (hH : H ≤ Real.log C)
    (hC : 1 ≤ C) (hD : 1 ≤ D.natAbs) (hx : h / (d : ℝ) ≤ affineBound d δ H D) :
    h ≤ ((d * A d δ : ℕ) : ℝ) * (1 + Real.log (M C D)) + ((d * B d δ : ℕ) : ℝ) := by
  have hr := (div_le_iff₀ (Nat.cast_pos.mpr hd : (0 : ℝ) < d)).mp hx
  rw [mul_comm] at hr
  exact hr.trans (mul_affineBound_le d δ hH hC hD)

/-- If instead the *input* coefficient height is multiplied by `d`, replace `C` by
`C ^ d`. This lemma can also be used as `hH` in the scaled-output theorems. -/
theorem mul_le_log_pow (d : ℕ) (hH : H ≤ Real.log C) :
    (d : ℝ) * H ≤ Real.log ((C ^ d : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Real.log_pow]
  exact mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)

theorem affineBound_mul_height_le (d δ : ℕ) (hH : H ≤ Real.log C) (hC : 1 ≤ C)
    (hD : 1 ≤ D.natAbs) :
    affineBound d δ ((d : ℝ) * H) D ≤
      (A d δ : ℝ) * (1 + Real.log (M (C ^ d) D)) + (B d δ : ℝ) :=
  affineBound_le d δ (mul_le_log_pow d hH) (one_le_pow₀ hC) hD

/-- For a genuine number field, positivity of the degree and nonvanishing of the
signed discriminant follow from Mathlib. The pointwise absolute estimate is an input. -/
theorem logHeight₁_le_of_absolute_le {K : Type*} [Field K] [NumberField K] {δ : ℕ} {x : K}
    (hH : H ≤ Real.log C) (hC : 1 ≤ C)
    (hx : Height.logHeight₁ x / (Module.finrank ℚ K : ℝ) ≤
      affineBound (Module.finrank ℚ K) δ H (NumberField.discr K)) :
    Height.logHeight₁ x ≤
      ((Module.finrank ℚ K * A (Module.finrank ℚ K) δ : ℕ) : ℝ) *
        (1 + Real.log (M C (NumberField.discr K))) +
      ((Module.finrank ℚ K * B (Module.finrank ℚ K) δ : ℕ) : ℝ) :=
  relative_le_of_div_le Module.finrank_pos hH hC
    (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) hx

end HilbertTenth.HeightMajorant
