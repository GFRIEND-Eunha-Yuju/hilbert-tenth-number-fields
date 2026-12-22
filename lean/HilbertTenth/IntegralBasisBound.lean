import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Bounds for complex images of integral basis elements

An integer annihilator need not be monic: its nonzero leading coefficient has
absolute value at least one. For integral elements the minimal polynomial gives
an automatic choice of annihilator, with a finite coefficient bound.
-/

namespace HilbertTenth.IntegralBasisBound

open Module Polynomial
open scoped NNReal NumberField

variable {K : Type*} [Field K]

/-- Cauchy's bound transported along a field embedding, for any nonzero integer
annihilator of `x`. No integrality of `x` or monicity of `p` is required. -/
theorem norm_embed_lt_of_aeval_eq_zero {x : K} {p : ℤ[X]} {R : ℝ}
    (hp : p ≠ 0) (he : aeval x p = 0) (hR : ∀ n, |(p.coeff n : ℝ)| ≤ R)
    (σ : K →+* ℂ) : ‖σ x‖ < 1 + R := by
  have hf : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective (α := ℂ)
  have hσ : σ.comp (algebraMap ℤ K) = algebraMap ℤ ℂ := Subsingleton.elim _ _
  let q := p.map (algebraMap ℤ ℂ)
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff hf).mpr hp
  have hr : q.IsRoot (σ x) := by
    have h := congrArg σ he
    rw [aeval_def, hom_eval₂, hσ, map_zero] at h
    rw [IsRoot.def, eval_map]
    exact h
  have hl : 1 ≤ ‖q.leadingCoeff‖₊ := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnnorm, leadingCoeff_map_of_injective hf]
    change 1 ≤ ‖(p.leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hp)
  let r : ℝ≥0 := ⟨R, (abs_nonneg _).trans (hR 0)⟩
  have hs : (Finset.range q.natDegree).sup (fun n => ‖q.coeff n‖₊) ≤ r := by
    apply Finset.sup_le
    intro n _
    rw [← NNReal.coe_le_coe, coe_nnnorm, coeff_map]
    change ‖(p.coeff n : ℂ)‖ ≤ R
    rw [Complex.norm_intCast]
    exact hR n
  have hc : q.cauchyBound ≤ r + 1 :=
    add_le_add ((div_le_self zero_le hl).trans hs) le_rfl
  have h := (hr.norm_lt_cauchyBound hq).trans_le hc
  rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_add, NNReal.coe_one] at h
  rw [add_comm]
  exact h

/-- Maximum absolute coefficient, computed over the finite support. -/
def coeffBound (p : ℤ[X]) : ℕ := p.support.sup fun n => (p.coeff n).natAbs

theorem abs_coeff_le_coeffBound (p : ℤ[X]) (n : ℕ) : |(p.coeff n : ℝ)| ≤ coeffBound p := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  apply Nat.cast_le.mpr
  by_cases hn : n ∈ p.support
  · exact Finset.le_sup (f := fun j => (p.coeff j).natAbs) hn
  · simp [notMem_support_iff.mp hn]

section Basis

variable [Algebra ℚ K] {d : ℕ} (b : Basis (Fin d) ℚ K)

/-- Supplied annihilators and coefficient bounds suffice, even for a basis
whose elements are not known to be integral. -/
theorem norm_basis_le (p : Fin d → ℤ[X]) (R : Fin d → ℝ) (hp : ∀ i, p i ≠ 0)
    (he : ∀ i, aeval (b i) (p i) = 0) (hR : ∀ i n, |((p i).coeff n : ℝ)| ≤ R i)
    (σ : K →+* ℂ) (i : Fin d) : ‖σ (b i)‖ ≤ 1 + R i :=
  (norm_embed_lt_of_aeval_eq_zero (hp i) (he i) (hR i) σ).le

/-- For integral entries, neither the annihilators nor the bounds need to be supplied. -/
theorem norm_basis_le_minpoly (hb : ∀ i, IsIntegral ℤ (b i)) (σ : K →+* ℂ) (i : Fin d) :
    ‖σ (b i)‖ ≤ 1 + (coeffBound (minpoly ℤ (b i)) : ℝ) :=
  norm_basis_le b (fun j => minpoly ℤ (b j)) (fun j => coeffBound (minpoly ℤ (b j)))
    (fun j => minpoly.ne_zero (hb j)) (fun j => minpoly.aeval ℤ (b j))
    (fun j => abs_coeff_le_coeffBound (minpoly ℤ (b j))) σ i

end Basis

section NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- Mathlib's integral basis, reindexed by the degree of the number field. -/
noncomputable def integralBasis : Basis (Fin (finrank ℚ K)) ℚ K :=
  (NumberField.integralBasis K).reindex
    (Fintype.equivFinOfCardEq (finrank_eq_card_basis (NumberField.integralBasis K)).symm)

theorem integralBasis_isIntegral (i : Fin (finrank ℚ K)) : IsIntegral ℤ (integralBasis K i) := by
  rw [integralBasis, Basis.reindex_apply, NumberField.integralBasis_apply]
  exact NumberField.RingOfIntegers.isIntegral_coe _

/-- An embedding-independent bound for the standard integral basis of any number field. -/
theorem norm_integralBasis_le (σ : K →+* ℂ) (i : Fin (finrank ℚ K)) :
    ‖σ (integralBasis K i)‖ ≤ 1 + (coeffBound (minpoly ℤ (integralBasis K i)) : ℝ) :=
  norm_basis_le_minpoly (integralBasis K) (integralBasis_isIntegral K) σ i

end NumberField

end HilbertTenth.IntegralBasisBound
