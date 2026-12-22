import Mathlib.NumberTheory.Height.NumberField

/-!
# Heights of algebraic integers from their complex embeddings

Mathlib uses the relative height for a number field. Integrality removes every
finite factor, and at infinity each place contributes with its local multiplicity.
Dividing the logarithmic bound by the field degree gives the absolute bound.
-/

namespace HilbertTenth.IntegralHeight

open NumberField

variable {K : Type*} [Field K] [NumberField K] {a : K} {B : ℝ}

/-- At a finite place, an algebraic integer belongs to the valuation ring. -/
theorem finitePlace_le_one (ha : IsIntegral ℤ a) (v : FinitePlace K) : v a ≤ 1 := by
  rw [← v.norm_embedding_eq a]
  exact FinitePlace.norm_le_one K v.maximalIdeal (⟨a, ha⟩ : 𝓞 K)

/-- Every finite height factor is one, including when `a = 0`. -/
theorem finiteProd_eq_one (ha : IsIntegral ℤ a) :
    (∏ᶠ v : FinitePlace K, max (v a) 1) = 1 :=
  finprod_eq_one_of_forall_eq_one fun v => max_eq_right (finitePlace_le_one ha v)

/-- The relative multiplicative height of an algebraic integer is purely archimedean. -/
theorem mulHeight₁_eq_infiniteProd (ha : IsIntegral ℤ a) :
    Height.mulHeight₁ a = ∏ v : InfinitePlace K, max (v a) 1 ^ v.mult := by
  rw [NumberField.mulHeight₁_eq, finiteProd_eq_one ha, mul_one]

/-- Bound the infinite product, counting real places once and complex places twice. -/
theorem infiniteProd_le (hB : 1 ≤ B) (hσ : ∀ σ : K →+* ℂ, ‖σ a‖ ≤ B) :
    (∏ v : InfinitePlace K, max (v a) 1 ^ v.mult) ≤ B ^ Module.finrank ℚ K := by
  have h0 (v : InfinitePlace K) : 0 ≤ max (v a) 1 := zero_le_one.trans (le_max_right _ _)
  calc
    _ ≤ ∏ v : InfinitePlace K, B ^ v.mult := by
      refine Finset.prod_le_prod (fun v _ => pow_nonneg (h0 v) _) fun v _ => ?_
      apply pow_le_pow_left₀ (h0 v) (max_le _ hB)
      rw [← v.norm_embedding_eq a]
      exact hσ v.embedding
    _ = B ^ Module.finrank ℚ K := by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

/-- A common bound on the conjugates gives a relative multiplicative height bound. -/
theorem mulHeight₁_le (ha : IsIntegral ℤ a) (hB : 1 ≤ B)
    (hσ : ∀ σ : K →+* ℂ, ‖σ a‖ ≤ B) :
    Height.mulHeight₁ a ≤ B ^ Module.finrank ℚ K := by
  rw [mulHeight₁_eq_infiniteProd ha]
  exact infiniteProd_le hB hσ

/-- Relative logarithmic height, with the full field degree. -/
theorem logHeight₁_le (ha : IsIntegral ℤ a) (hB : 1 ≤ B)
    (hσ : ∀ σ : K →+* ℂ, ‖σ a‖ ≤ B) :
    Height.logHeight₁ a ≤ (Module.finrank ℚ K : ℝ) * Real.log B := by
  rw [Height.logHeight₁_eq_log_mulHeight₁, ← Real.log_pow]
  exact Real.log_le_log (Height.mulHeight₁_pos a) (mulHeight₁_le ha hB hσ)

/-- The degree-normalized logarithmic height used in absolute height estimates. -/
theorem logHeight₁_div_finrank_le (ha : IsIntegral ℤ a) (hB : 1 ≤ B)
    (hσ : ∀ σ : K →+* ℂ, ‖σ a‖ ≤ B) :
    Height.logHeight₁ a / (Module.finrank ℚ K : ℝ) ≤ Real.log B := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [div_le_iff₀ hd, mul_comm]
  exact logHeight₁_le ha hB hσ

end HilbertTenth.IntegralHeight
