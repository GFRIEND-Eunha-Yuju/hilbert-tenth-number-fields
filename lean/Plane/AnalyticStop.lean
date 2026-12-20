import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! # Interval stopping at the order of vanishing

`j s` is the current rank lower bound. `D k` represents the real derivative of order `k`
at the central point. The first nonzero order being the target rank `r` is an assumption,
not a proof of weak BSD. We assume the lower bounds and certified rational approximations
are supplied; we do not construct them or evaluate an L-function. Only `j`, `c`, `ρ` and
finite fuel enter the executable search. No modulus of convergence is required.
-/

namespace Plane.AnalyticStop

open Filter Topology

/-- The closed rational interval with centre `c s` and radius `ρ s` excludes zero.
Touching zero is not a certificate. -/
def excludesZero (c ρ : ℕ → ℚ) (s : ℕ) : Bool := decide (ρ s < |c s|)

/-- Inspect stages `0, ..., fuel - 1`, returning the order at the first success. -/
def search (j : ℕ → ℕ) (c ρ : ℕ → ℚ) (fuel : ℕ) : Option ℕ :=
  ((List.range fuel).find? (excludesZero c ρ)).map j

/-- Mathematical hypotheses only. The error bound implies nonnegative radii. -/
structure Certified (r : ℕ) (D : ℕ → ℝ) (j : ℕ → ℕ) (c ρ : ℕ → ℚ) : Prop where
  lower : ∀ s, j s ≤ r
  stabilizes : ∀ᶠ s in atTop, j s = r
  vanishes : ∀ k < r, D k = 0
  leading : D r ≠ 0
  encloses : ∀ s, |D (j s) - (c s : ℝ)| ≤ (ρ s : ℝ)
  shrinks : Tendsto (fun s ↦ (ρ s : ℝ)) atTop (𝓝 0)

variable {r : ℕ} {D : ℕ → ℝ} {j : ℕ → ℕ} {c ρ : ℕ → ℚ}

theorem excludesZero_iff (s : ℕ) :
    excludesZero c ρ s = true ↔ (ρ s : ℝ) < |(c s : ℝ)| := by
  rw [excludesZero, decide_eq_true_eq, ← Rat.cast_abs, Rat.cast_lt]

/-- Even a success before the known tail of the sequence gives the correct rank. -/
theorem success_eq_rank (h : Certified r D j c ρ) {s : ℕ}
    (hs : excludesZero c ρ s = true) : j s = r := by
  rcases (h.lower s).eq_or_lt with he | hl
  · exact he
  have he := h.encloses s
  rw [h.vanishes _ hl, zero_sub, abs_neg] at he
  exact False.elim ((not_lt_of_ge he) ((excludesZero_iff s).mp hs))

/-- Once the order has stabilised, a radius below half the leading magnitude suffices. -/
theorem eventually_success (h : Certified r D j c ρ) :
    ∀ᶠ s in atTop, excludesZero c ρ s = true := by
  have small := (tendsto_order.mp h.shrinks).2 _ (half_pos (abs_pos.mpr h.leading))
  refine (h.stabilizes.and small).mono ?_
  rintro s ⟨hj, hs⟩
  apply (excludesZero_iff s).mpr
  have he := h.encloses s
  rw [hj] at he
  have ht := abs_sub_le (D r) (c s : ℝ) 0
  rw [sub_zero, sub_zero] at ht
  linarith only [ht, he, hs]

theorem exists_success (h : Certified r D j c ρ) :
    ∃ s, excludesZero c ρ s = true :=
  (eventually_success h).exists

/-- No finite run can return a wrong answer. -/
theorem search_sound (h : Certified r D j c ρ) {fuel k : ℕ}
    (hk : search j c ρ fuel = some k) : k = r := by
  unfold search at hk
  cases e : (List.range fuel).find? (excludesZero c ρ) with
  | none => simp [e] at hk
  | some s =>
    have hj : j s = k := by simpa [e] using hk
    exact hj.symm.trans (success_eq_rank h (List.find?_some e))

/-- Every sufficiently large finite search returns the rank, including when `r = 0`. -/
theorem search_terminates (h : Certified r D j c ρ) :
    ∃ N, ∀ fuel ≥ N, search j c ρ fuel = some r := by
  obtain ⟨s, hs⟩ := exists_success h
  refine ⟨s + 1, ?_⟩
  intro fuel hf
  unfold search
  cases e : (List.range fuel).find? (excludesZero c ρ) with
  | none => exact False.elim ((List.find?_eq_none.mp e) s (List.mem_range.mpr hf) hs)
  | some t => exact congrArg some (success_eq_rank h (List.find?_some e))

#print axioms excludesZero_iff
#print axioms success_eq_rank
#print axioms eventually_success
#print axioms exists_success
#print axioms search_sound
#print axioms search_terminates

end Plane.AnalyticStop
