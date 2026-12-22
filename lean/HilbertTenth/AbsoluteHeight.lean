import HilbertTenth.HeightMajorant
import HilbertTenth.HeightPolynomial
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Log

/-!
# Absolute logarithmic height and relative search bounds

Project 03, `Statements/EffectiveMordell.lean:15,114–119`, uses the absolute
height of each coefficient and each affine coordinate separately. Mathlib counts
all infinite places with multiplicities and uses the norm-normalized finite
places, without dividing their sum by the degree. We use the canonical number
field instance throughout. No geometric height estimate is proved or imported.
-/

namespace HilbertTenth.AbsoluteHeight

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {x : K} {H : ℝ}

/-- The scalar convention of `EffectiveMordell.AbcStatement.absoluteLogHeight`. -/
noncomputable def absoluteLogHeight (x : K) : ℝ :=
  Height.logHeight₁ x / (finrank ℚ K : ℝ)

/-- The weighted place formula, including the finite contribution for nonintegers. -/
theorem absoluteLogHeight_eq_places (x : K) :
    absoluteLogHeight x =
      ((∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (v x))) +
        ∑ᶠ v : FinitePlace K, Real.log (max 1 (v x))) / (finrank ℚ K : ℝ) := by
  rw [absoluteLogHeight, NumberField.logHeight₁_eq]
  simp [Real.posLog_eq_log_max_one]

open scoped Classical in
/-- Equivalently, sum once over each embedding into `ℂ`, including both members
of each nonreal conjugate pair. The finite places keep their original weights. -/
theorem absoluteLogHeight_eq_embeddings (x : K) :
    absoluteLogHeight x =
      ((∑ σ : K →+* ℂ, Real.log (max 1 ‖σ x‖)) +
        ∑ᶠ v : FinitePlace K, Real.log (max 1 (v x))) / (finrank ℚ K : ℝ) := by
  rw [absoluteLogHeight_eq_places, ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk
    (fun σ : K →+* ℂ => Real.log (max 1 ‖σ x‖))]
  have h (v : InfinitePlace K) (σ : K →+* ℂ)
      (hσ : σ ∈ ({σ | InfinitePlace.mk σ = v} : Finset _)) :
      Real.log (max 1 ‖σ x‖) = Real.log (max 1 (v x)) := by
    rw [← (Finset.mem_filter.mp hσ).2, InfinitePlace.apply]
  simp_rw [Finset.sum_congr rfl (h _), Finset.sum_const, InfinitePlace.card_filter_mk_eq,
    nsmul_eq_mul]

/-- In degree one this is the usual rational height, with no scaling. -/
theorem absoluteLogHeight_rat (q : ℚ) :
    absoluteLogHeight q = Real.log (max q.num.natAbs q.den : ℕ) := by
  rw [absoluteLogHeight, finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]

theorem logHeight₁_eq_mul_absoluteLogHeight (x : K) :
    Height.logHeight₁ x = (finrank ℚ K : ℝ) * absoluteLogHeight x :=
  (mul_div_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr finrank_pos))).symm

theorem absoluteLogHeight_le_iff :
    absoluteLogHeight x ≤ H ↔ Height.logHeight₁ x ≤ (finrank ℚ K : ℝ) * H := by
  rw [absoluteLogHeight, div_le_iff₀ (Nat.cast_pos.mpr finrank_pos), mul_comm]

/-- For a real budget the natural ceiling is a specification, not an algorithm on reals. -/
theorem logHeight₁_le_ceil (hx : absoluteLogHeight x ≤ H) :
    Height.logHeight₁ x ≤ (⌈(finrank ℚ K : ℝ) * H⌉₊ : ℝ) :=
  (absoluteLogHeight_le_iff.mp hx).trans (Nat.le_ceil _)

/-- For a natural absolute budget, multiply by the degree exactly once. -/
theorem logHeight₁_le_nat {N : ℕ} (hx : absoluteLogHeight x ≤ (N : ℝ)) :
    Height.logHeight₁ x ≤ ((finrank ℚ K * N : ℕ) : ℝ) := by
  rw [Nat.cast_mul]
  exact absoluteLogHeight_le_iff.mp hx

/-- An executable majorant for a natural logarithm, including the Lean convention at zero. -/
theorem log_le_clog_two (n : ℕ) : Real.log n ≤ (Nat.clog 2 n : ℝ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hp : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h₂
  refine (Real.log_le_log (Nat.cast_pos.mpr hn) hp).trans ?_
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) h₂

theorem logHeight₁_le_of_le_log {C : ℕ} (hx : absoluteLogHeight x ≤ Real.log C) :
    Height.logHeight₁ x ≤ ((finrank ℚ K * Nat.clog 2 C : ℕ) : ℝ) :=
  logHeight₁_le_nat (hx.trans (log_le_clog_two C))

section Affine

open HeightMajorant

/-- Natural relative budget for the affine estimate. `D` is the signed discriminant.
All inputs are discrete; no evaluation of a real logarithm or ceiling is needed. -/
def affineNatBound (d δ C : ℕ) (D : ℤ) : ℕ :=
  (d * A d δ) * (1 + Nat.clog 2 (M C D)) + d * B d δ

variable {d δ C : ℕ}

/-- Consume the scalar conclusion of `JointStatement` at one coordinate. The field
factor multiplies both terms, not the argument of the logarithm. -/
theorem logHeight₁_le_affineNatBound (hd : finrank ℚ K = d) (hH : H ≤ Real.log C)
    (hC : 1 ≤ C) (hx : absoluteLogHeight x ≤ affineBound d δ H (discr K)) :
    Height.logHeight₁ x ≤ (affineNatBound d δ C (discr K) : ℝ) := by
  subst d
  refine (logHeight₁_le_of_absolute_le hH hC hx).trans ?_
  refine (add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_right (log_le_clog_two (M C (discr K))) 1) (Nat.cast_nonneg _)) _).trans_eq ?_
  simp only [affineNatBound, Nat.cast_add, Nat.cast_mul, Nat.cast_one]

open Polynomial in
/-- Interface to the bounded annihilator theorem, without an integrality assumption. -/
theorem exists_annihilator_of_affine (hd : finrank ℚ K = d) (hH : H ≤ Real.log C)
    (hC : 1 ≤ C) (hx : absoluteLogHeight x ≤ affineBound d δ H (discr K)) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ d ∧ aeval x P = 0 ∧
      ∀ i, (P.coeff i).natAbs ≤ HeightPolynomial.U d (affineNatBound d δ C (discr K)) := by
  subst d
  exact HeightPolynomial.exists_annihilator (logHeight₁_le_affineNatBound rfl hH hC hx)

end Affine

section Projective

variable {ι σ : Type*} [Finite ι]

/-- The tuple convention, with the Mathlib value zero for the zero tuple. -/
noncomputable def absoluteProjectiveHeight (y : ι → K) : ℝ :=
  Height.logHeight y / (finrank ℚ K : ℝ)

theorem absoluteLogHeight_eq_projective (x : K) :
    absoluteLogHeight x = absoluteProjectiveHeight ![x, 1] := by
  rw [absoluteLogHeight, absoluteProjectiveHeight, Height.logHeight₁_eq_logHeight]

theorem absoluteProjectiveHeight_smul (y : ι → K) {c : K} (hc : c ≠ 0) :
    absoluteProjectiveHeight (c • y) = absoluteProjectiveHeight y := by
  rw [absoluteProjectiveHeight, absoluteProjectiveHeight, Height.logHeight_smul_eq_logHeight y hc]

/-- Projection controls ratios, not the original unnormalized coordinates. -/
theorem absoluteLogHeight_div_le (y : ι → K) (i j : ι) :
    absoluteLogHeight (y i / y j) ≤ absoluteProjectiveHeight y := by
  rw [absoluteLogHeight, absoluteProjectiveHeight, Height.logHeight₁_div_eq_logHeight]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have e : y ∘ ![i, j] = ![y i, y j] := by funext k; fin_cases k <;> rfl
  rw [← e]
  exact Height.logHeight_comp_le _ _

/-- Divide by a fixed nonzero coefficient. The estimate covers every monomial,
including the ones outside the finite support, as required by `JointStatement`. -/
theorem coeff_div_le_of_projective (G : MvPolynomial σ K) {t : σ →₀ ℕ} (ht : G.coeff t ≠ 0)
    (hG : absoluteProjectiveHeight (fun m : G.support => G.coeff m.val) ≤ H) :
    ∀ m, absoluteLogHeight (G.coeff m / G.coeff t) ≤ H := by
  intro m
  by_cases hm : G.coeff m = 0
  · rw [hm, zero_div, absoluteLogHeight, Height.logHeight₁_zero, zero_div]
    exact (div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)).trans hG
  · exact (absoluteLogHeight_div_le (fun r : G.support => G.coeff r.val)
      ⟨m, MvPolynomial.mem_support_iff.mpr hm⟩ ⟨t, MvPolynomial.mem_support_iff.mpr ht⟩).trans hG

/-- If a coefficient already equals one, a projective bound supplies the original
coefficientwise hypothesis without modifying the equation. -/
theorem coeff_le_of_projective (G : MvPolynomial σ K) {t : σ →₀ ℕ} (ht : G.coeff t = 1)
    (hG : absoluteProjectiveHeight (fun m : G.support => G.coeff m.val) ≤ H) :
    ∀ m, absoluteLogHeight (G.coeff m) ≤ H := by
  intro m
  have hne : G.coeff t ≠ 0 := by rw [ht]; exact one_ne_zero
  have hm := coeff_div_le_of_projective G hne hG m
  rw [ht, div_one] at hm
  exact hm

end Projective

end HilbertTenth.AbsoluteHeight
