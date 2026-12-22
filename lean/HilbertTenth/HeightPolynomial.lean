import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# From number field height to a bounded integer polynomial

The finite part of the (unnormalized) multiplicative height clears denominators.
The archimedean part then controls all conjugates of the resulting algebraic integer.
Keeping the coefficient index in the root bound pays for rescaling the variable.
-/

namespace HilbertTenth.HeightPolynomial

open NumberField Polynomial
open scoped WithZero NNReal

/-- Uniform, computable coefficient bound for degree `d` and logarithmic height `L`. -/
def U (d L : ℕ) : ℕ := 2 ^ d * 3 ^ (d * L)

variable {K : Type*} [Field K] [NumberField K]

private lemma mk_le_one_iff (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) :
    FinitePlace.mk v x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
    ← NNReal.coe_one, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)

private lemma finite_nat_le_one (w : FinitePlace K) (n : ℕ) : w (n : K) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_natCast_le_one K _ _

/-- If `w a > 1`, its value is the norm of a prime ideal power. That norm
belongs to the same ideal power, so already clears the denominator at `w`. -/
private lemma local_denominator (a : K) (w : FinitePlace K) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) = max (w a) 1 ∧ w ((n : K) * a) ≤ 1 := by
  by_cases hw : w a ≤ 1
  · exact ⟨1, Nat.one_pos, by rw [max_eq_right hw, Nat.cast_one], by simpa using hw⟩
  rw [max_eq_left (le_of_not_ge hw)]
  let v := w.maximalIdeal
  have hwv : FinitePlace.mk v = w := w.mk_maximalIdeal
  rw [← hwv] at hw ⊢
  have hv : 1 < v.valuation K a := lt_of_not_ge (fun h => hw ((mk_le_one_iff v a).mpr h))
  have hne := (zero_lt_one.trans hv).ne.symm
  have hlog : 0 ≤ (v.valuation K a).log := by
    rw [← WithZero.exp_le_exp, WithZero.exp_zero, WithZero.exp_log hne]
    exact hv.le
  let m := (v.valuation K a).log.toNat
  have hm : v.valuation K a = WithZero.exp (m : ℤ) := by
    rw [show (m : ℤ) = (v.valuation K a).log from Int.toNat_of_nonneg hlog, WithZero.exp_log hne]
  let n := Ideal.absNorm v.asIdeal ^ m
  refine ⟨n, pow_pos (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)) m, ?_, ?_⟩
  · rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
      hm, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    simp [n, WithZero.exp_eq_coe_ofAdd]
  · have hn : v.valuation K (n : K) ≤ WithZero.exp (-(m : ℤ)) := by
      rw [← map_natCast (algebraMap (𝓞 K) K), v.valuation_of_algebraMap]
      apply (v.intValuation_le_pow_iff_mem _ m).mpr
      simpa only [n, map_pow] using Ideal.absNorm_mem (v.asIdeal ^ m)
    rw [mk_le_one_iff, map_mul, hm]
    exact (mul_le_mul_of_nonneg_right hn zero_le).trans (by
      rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero])

/-- The finite factor of the height is a positive integer clearing every denominator. -/
theorem exists_denominator (a : K) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) = ∏ᶠ w : FinitePlace K, max (w a) 1 ∧
      IsIntegral ℤ ((D : K) * a) := by
  classical
  let f := fun w : FinitePlace K => max (w a) 1
  have hf : (Function.mulSupport f).Finite := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp [f, Function.mulSupport]
    · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport ha) ?_
      intro w hw heq
      exact hw (show max (w a) 1 = 1 by rw [show w a = 1 from heq, max_self])
  let s := hf.toFinset
  have hs : Function.mulSupport f ⊆ ↑s := by simp [s]
  choose n hpos heq hlocal using local_denominator a
  let D := ∏ w ∈ s, n w
  refine ⟨D, Finset.prod_pos fun w _ => hpos w, ?_, ?_⟩
  · change ((∏ w ∈ s, n w : ℕ) : ℝ) = ∏ᶠ w, f w
    rw [Nat.cast_prod, finprod_eq_prod_of_mulSupport_subset f hs]
    exact Finset.prod_congr rfl fun w _ => heq w
  have hall (w : FinitePlace K) : w ((D : K) * a) ≤ 1 := by
    by_cases hw : w ∈ s
    · obtain ⟨q, hq⟩ : n w ∣ D := Finset.dvd_prod_of_mem n hw
      rw [hq, Nat.cast_mul, mul_comm (n w : K), mul_assoc, map_mul]
      exact mul_le_one₀ (finite_nat_le_one w q) (apply_nonneg w _) (hlocal w)
    · have h1 : f w = 1 := by_contra fun h => hw (hs h)
      rw [map_mul]
      exact mul_le_one₀ (finite_nat_le_one w D) (apply_nonneg w a) ((le_max_left _ _).trans h1.le)
  obtain ⟨b, hb⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 K) K ((D : K) * a) fun v => (mk_le_one_iff v _).mp (hall (FinitePlace.mk v))
  rw [← hb]
  exact RingOfIntegers.isIntegral_coe b

/-- Clearing the finite denominator simultaneously bounds it and every conjugate
of the cleared element by the *same* height bound. -/
theorem exists_bounded_denominator {a : K} {L : ℕ} (h : Height.logHeight₁ a ≤ (L : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 3 ^ L ∧ IsIntegral ℤ ((D : K) * a) ∧
      ∀ φ : K →+* ℂ, ‖φ ((D : K) * a)‖ ≤ ((3 ^ L : ℕ) : ℝ) := by
  obtain ⟨D, hD, hfin, hint⟩ := exists_denominator a
  have hB : Height.mulHeight₁ a ≤ ((3 ^ L : ℕ) : ℝ) := by
    rw [Height.logHeight₁_eq_log_mulHeight₁] at h
    have hl := Real.exp_le_exp.mpr h
    rw [Real.exp_log (Height.mulHeight₁_pos a)] at hl
    refine hl.trans ?_
    rw [← mul_one (L : ℝ), Real.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le L
  rw [NumberField.mulHeight₁_eq, ← hfin] at hB
  let f := fun v : InfinitePlace K => max (v a) 1 ^ v.mult
  have hf (v : InfinitePlace K) : 1 ≤ f v := one_le_pow₀ (le_max_right _ _)
  have hprod : 1 ≤ ∏ v, f v := Finset.one_le_prod fun v _ => hf v
  refine ⟨D, hD, ?_, hint, fun φ => ?_⟩
  · exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg D) hprod).trans hB
  · let w := InfinitePlace.mk φ
    have hw : ‖φ a‖ ≤ ∏ v, f v := by
      calc
        ‖φ a‖ = w a := rfl
        _ ≤ max (w a) 1 := le_max_left _ _
        _ ≤ f w := le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_ne_zero
        _ ≤ ∏ v, f v := by
          simpa only [show ∀ v, max (f v) 1 = f v from fun v => max_eq_left (hf v)] using
            Finset.le_prod_max_one (Finset.mem_univ w) f
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_comm]
    exact (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg D)).trans hB

/-- Keep the exponent `k - i` in the Northcott coefficient estimate for the
minimal polynomial of degree `k`, before replacing `X` by `D * X`. -/
private lemma coeff_bound {x : K} {B : ℕ} (hx : IsIntegral ℤ x)
    (hφ : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ (B : ℝ)) (i : ℕ) :
    ((minpoly ℤ x).coeff i).natAbs ≤
      B ^ ((minpoly ℤ x).natDegree - i) * (minpoly ℤ x).natDegree.choose i := by
  have hq : ‖(minpoly ℚ x).coeff i‖ ≤
      (B : ℝ) ^ ((minpoly ℚ x).natDegree - i) * (minpoly ℚ x).natDegree.choose i := by
    rw [← norm_algebraMap' ℂ, ← coeff_map (algebraMap ℚ ℂ)]
    refine coeff_le_of_roots_le i (minpoly.monic (Algebra.IsSeparable.isIntegral ℚ x))
      (IsAlgClosed.splits _) (fun z hz => ?_)
    classical
    rw [← Multiset.mem_toFinset] at hz
    obtain ⟨φ, rfl⟩ := (NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ x).symm.subset hz
    exact hφ φ
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx, (minpoly.monic hx).natDegree_map,
    coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, ← Int.cast_abs,
    ← Int.natCast_natAbs, Int.cast_natCast] at hq
  exact_mod_cast hq

/-- A bounded logarithmic height gives a nonzero annihilator over the integers.
No integrality assumption on `a` is required. -/
theorem exists_annihilator {a : K} {L : ℕ} (h : Height.logHeight₁ a ≤ (L : ℝ)) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ Module.finrank ℚ K ∧
      aeval a P = 0 ∧ ∀ i : ℕ, (P.coeff i).natAbs ≤ U (Module.finrank ℚ K) L := by
  obtain ⟨D, hD, hDB, hx, hφ⟩ := exists_bounded_denominator h
  let x := (D : K) * a
  let p := minpoly ℤ x
  let d := Module.finrank ℚ K
  have hd : p.natDegree ≤ d := by
    unfold p
    rw [← (minpoly.monic hx).natDegree_map (algebraMap ℤ ℚ),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx]
    exact minpoly.natDegree_le x
  have hDz : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨p.comp (C (D : ℤ) * X), ?_, ?_, ?_, fun i => ?_⟩
  · exact (comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_iff_ne_zero.mpr hDz)).not.mpr
      (minpoly.ne_zero hx)
  · rw [natDegree_comp, natDegree_C_mul_X _ hDz, mul_one]
    exact hd
  · rw [aeval_comp]
    simp [p, x, minpoly.aeval]
  · rw [comp_C_mul_X_coeff, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    by_cases hi : i ≤ p.natDegree
    · calc
        (p.coeff i).natAbs * D ^ i ≤
            (3 ^ L) ^ (p.natDegree - i) * p.natDegree.choose i * (3 ^ L) ^ i :=
          Nat.mul_le_mul (coeff_bound hx hφ i) (Nat.pow_le_pow_left hDB i)
        _ = p.natDegree.choose i * (3 ^ L) ^ p.natDegree := by
          rw [mul_comm _ (p.natDegree.choose i), mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
        _ ≤ 2 ^ d * (3 ^ L) ^ d := Nat.mul_le_mul
          ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hd))
          (Nat.pow_le_pow_right (by positivity) hd)
        _ = U d L := by rw [U, ← pow_mul, Nat.mul_comm L d]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi)]
      simp

end HilbertTenth.HeightPolynomial
