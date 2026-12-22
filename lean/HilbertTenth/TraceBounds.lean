import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Trace.Basic

/-!
# Bounded integer traces for coordinate recovery

The trace is a sum over all complex embeddings, counting conjugate embeddings
separately. The scale can be any field element; only the product `c * a` needs
to be integral. The cast equations are oriented for `TraceRecovery.recover_eq`.
-/

namespace HilbertTenth.TraceBounds

open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

/-- The field trace of an algebraic integer comes from its integral trace. -/
theorem exists_int_trace {x : K} (hx : IsIntegral ℤ x) :
    ∃ z : ℤ, (z : ℚ) = Algebra.trace ℚ K x :=
  ⟨_, Algebra.coe_trace_int (⟨x, hx⟩ : 𝓞 K)⟩

/-- The archimedean estimate does not require integrality or separate sign hypotheses. -/
theorem abs_trace_mul_le {x y : K} {U R : ℝ}
    (hx : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ 2 * U) (hy : ∀ σ : K →+* ℂ, ‖σ y‖ ≤ R) :
    |(Algebra.trace ℚ K (x * y) : ℝ)| ≤ 2 * (Module.finrank ℚ K : ℝ) * U * R := by
  rw [← Complex.norm_ratCast]
  change ‖algebraMap ℚ ℂ (Algebra.trace ℚ K (x * y))‖ ≤ _
  rw [trace_eq_sum_embeddings]
  calc
    _ ≤ ∑ _σ : K →ₐ[ℚ] ℂ, 2 * U * R := by
      apply norm_sum_le_of_le
      intro σ _
      rw [map_mul, norm_mul]
      exact mul_le_mul (hx σ.toRingHom) (hy σ.toRingHom) (norm_nonneg _)
        ((norm_nonneg _).trans (hx σ.toRingHom))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
      ac_rfl

/-- One simultaneous integer vector represents all the scaled traces. -/
theorem exists_int_trace_bounds (b : Module.Basis ι ℚ K) {c a : K} {U : ℝ} {R : ι → ℝ}
    (hca : IsIntegral ℤ (c * a)) (hb : ∀ i, IsIntegral ℤ (b i))
    (hU : ∀ σ : K →+* ℂ, ‖σ (c * a)‖ ≤ 2 * U)
    (hR : ∀ i (σ : K →+* ℂ), ‖σ (b i)‖ ≤ R i) :
    ∃ z : ι → ℤ, (∀ i, (z i : ℚ) = Algebra.trace ℚ K (c * a * b i)) ∧
      ∀ i, |(z i : ℝ)| ≤ 2 * (Module.finrank ℚ K : ℝ) * U * R i := by
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice fun i => exists_int_trace (hca.mul (hb i))
  refine ⟨z, hz, fun i => ?_⟩
  have h := abs_trace_mul_le hU (hR i)
  rw [← hz i, Rat.cast_intCast] at h
  exact h

/-- The basis supplies finiteness of the index type. Rounding the real bounds
 down gives finite integer intervals without excluding any admissible trace. -/
theorem finite_trace_box (b : Module.Basis ι ℚ K) (U : ℝ) (R : ι → ℝ) :
    {z : ι → ℤ | ∀ i, |(z i : ℝ)| ≤ 2 * (Module.finrank ℚ K : ℝ) * U * R i}.Finite := by
  letI := Module.Finite.finite_basis b
  let B (i : ι) : ℤ := ⌊2 * (Module.finrank ℚ K : ℝ) * U * R i⌋
  refine (Set.Finite.pi' fun i => Set.finite_Icc (-(B i)) (B i)).subset ?_
  intro z hz i
  apply Set.mem_Icc.mpr
  apply abs_le.mp
  exact Int.le_floor.mpr (by rw [Int.cast_abs]; exact hz i)

end HilbertTenth.TraceBounds
