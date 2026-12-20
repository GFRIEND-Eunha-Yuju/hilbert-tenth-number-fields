import Plane.RankSchedule
import Plane.AnalyticStop

/-! # From arithmetic data to compatible finite rank searches

The square search and the single-triple scan use different fuel units. One witness gives
an explicit common sufficient budget, not a comparison of running times. The independent
analytic bridge samples order `j s` at precision stage `s`. Neither bridge computes its
arithmetic inputs or proves any finiteness or order-of-vanishing conjecture.
-/

namespace Plane.RankBridge

variable {r : ℕ} {j : ℕ → ℕ}

section Counts

variable {S a N T : ℕ → ℕ → ℕ}

/-- A shared finite witness and a common bound on the two *fuel* parameters. -/
structure Agreement (r : ℕ) (S a : ℕ → ℕ → ℕ) (j : ℕ → ℕ) : Prop where
  certified : SelmerStop.Certified r S a j
  sound : ∀ fuel n, SelmerStop.search S j fuel = some n ∨ RankSchedule.scan S j fuel = some n →
    n = r
  witness : ∃ s p k, RankSchedule.Hit S j s p k ∧ SelmerStop.passes S j s = true ∧
    RankSchedule.probe S j (RankSchedule.slot s p k) = some r ∧
    ∀ fuel > RankSchedule.slot s p k,
      SelmerStop.search S j fuel = some r ∧ RankSchedule.scan S j fuel = some r

/-- Obtain a common tail directly from the shared certificate. -/
theorem Agreement.eventually (h : Agreement r S a j) :
    ∃ F, ∀ fuel ≥ F,
      SelmerStop.search S j fuel = some r ∧ RankSchedule.scan S j fuel = some r := by
  obtain ⟨s, p, k, _, _, _, hf⟩ := h.witness
  exact ⟨RankSchedule.slot s p k + 1, hf⟩

/-- Normalised counts. No prime, exponent or cutoff is required by either program. -/
theorem selmer_bridge (lower : ∀ s, j s ≤ r) (stable : ∃ t, ∀ s ≥ t, j s = r)
    (positive : ∀ p, Nat.Prime p → ∀ k, 0 < k → 0 < a p k)
    (size : ∀ p, Nat.Prime p → ∀ k, 0 < k → S p k = p ^ (k * r) * a p k)
    (bounded : ∃ p, Nat.Prime p ∧ ∃ B, ∀ k, 0 < k → a p k ≤ B) :
    Agreement r S a j := by
  have h : SelmerStop.Certified r S a j := ⟨⟨lower, positive, size⟩, stable, bounded⟩
  refine ⟨h, fun _ _ e ↦ e.elim (SelmerStop.search_sound h.toCounts)
    (RankSchedule.scan_sound h.toCounts), ?_⟩
  obtain ⟨s, hs⟩ := SelmerStop.eventually_passes h
  have pass := hs s le_rfl
  obtain ⟨p, _, hp, k, _, hk, ht⟩ := (SelmerStop.passes_iff s).mp pass
  have hit : RankSchedule.Hit S j s p k := ⟨hp, hk, ht⟩
  have hr := SelmerStop.success_eq_rank h.toCounts pass
  refine ⟨s, p, k, hit, pass, RankSchedule.probe_slot_iff.mpr ⟨hit, hr⟩, ?_⟩
  intro fuel hf
  refine ⟨?_, RankSchedule.scan_of_hit h.toCounts hit hf⟩
  have hsf : s < fuel := lt_of_le_of_lt (Nat.left_le_pair s (Nat.pair p k)) hf
  unfold SelmerStop.search
  cases e : (List.range fuel).find? (SelmerStop.passes S j) with
  | none => exact False.elim ((List.find?_eq_none.mp e) s (List.mem_range.mpr hsf) pass)
  | some u => exact congrArg some (SelmerStop.success_eq_rank h.toCounts (List.find?_some e))

/-- Executable normalisation of raw Selmer counts by torsion counts. -/
def normalized (N T : ℕ → ℕ → ℕ) (p k : ℕ) : ℕ := N p k / T p k

/-- Exact multiplication and a positive divisor justify natural-number division.
Values at composite bases and at level zero are unrestricted. -/
theorem raw_bridge (lower : ∀ s, j s ≤ r) (stable : ∃ t, ∀ s ≥ t, j s = r)
    (torsion : ∀ p, Nat.Prime p → ∀ k, 0 < k → 0 < T p k)
    (positive : ∀ p, Nat.Prime p → ∀ k, 0 < k → 0 < a p k)
    (size : ∀ p, Nat.Prime p → ∀ k, 0 < k → N p k = T p k * (p ^ (k * r) * a p k))
    (bounded : ∃ p, Nat.Prime p ∧ ∃ B, ∀ k, 0 < k → a p k ≤ B) :
    Agreement r (normalized N T) a j := by
  apply selmer_bridge lower stable positive _ bounded
  intro p hp k hk
  rw [normalized, size p hp k hk, Nat.mul_div_cancel_left _ (torsion p hp k hk)]

end Counts

section Intervals

open Filter Topology

variable {D : ℕ → ℝ} {c ρ : ℕ → ℕ → ℚ}

/-- At a fixed order, nonvanishing is precisely the existence of a finite exclusion.
No computable rate of convergence is an input. -/
theorem nonzero_iff_exclusion {x : ℝ} {u v : ℕ → ℚ}
    (encloses : ∀ s, |x - (u s : ℝ)| ≤ (v s : ℝ))
    (shrinks : Tendsto (fun s ↦ (v s : ℝ)) atTop (𝓝 0)) :
    x ≠ 0 ↔ ∃ s, AnalyticStop.excludesZero u v s = true := by
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := ((tendsto_order.mp shrinks).2 _ (half_pos (abs_pos.mpr hx))).exists
    refine ⟨s, (AnalyticStop.excludesZero_iff s).mpr ?_⟩
    have ht := abs_sub_le x (u s : ℝ) 0
    rw [sub_zero, sub_zero] at ht
    linarith only [ht, encloses s, hs]
  · rintro ⟨s, hs⟩ rfl
    have he := encloses s
    rw [zero_sub, abs_neg] at he
    exact (not_lt_of_ge he) ((AnalyticStop.excludesZero_iff s).mp hs)

/-- Select the current lower-bound order and use the current precision index. -/
def diagonal (j : ℕ → ℕ) (u : ℕ → ℕ → ℚ) (s : ℕ) : ℚ := u (j s) s

/-- Per-order enclosures suffice. Only the radius at the true order must tend to zero;
no uniform convergence over orders is required. The order equality is an assumption. -/
theorem analytic_bridge (lower : ∀ s, j s ≤ r) (stable : ∃ t, ∀ s ≥ t, j s = r)
    (vanishes : ∀ k < r, D k = 0) (leading : D r ≠ 0)
    (encloses : ∀ k ≤ r, ∀ s, |D k - (c k s : ℝ)| ≤ (ρ k s : ℝ))
    (shrinks : Tendsto (fun s ↦ (ρ r s : ℝ)) atTop (𝓝 0)) :
    AnalyticStop.Certified r D j (diagonal j c) (diagonal j ρ) ∧
    (∀ fuel n, AnalyticStop.search j (diagonal j c) (diagonal j ρ) fuel = some n → n = r) ∧
    ∃ F, ∀ fuel ≥ F, AnalyticStop.search j (diagonal j c) (diagonal j ρ) fuel = some r := by
  have tail : ∀ᶠ s in atTop, j s = r := eventually_atTop.2 stable
  have h : AnalyticStop.Certified r D j (diagonal j c) (diagonal j ρ) := by
    refine ⟨lower, tail, vanishes, leading, fun s ↦ encloses _ (lower s) s, ?_⟩
    exact shrinks.congr' (tail.mono fun s hs ↦ by simp only [diagonal, hs])
  exact ⟨h, fun _ _ e ↦ AnalyticStop.search_sound h e, AnalyticStop.search_terminates h⟩

end Intervals

#print axioms Agreement.eventually
#print axioms selmer_bridge
#print axioms raw_bridge
#print axioms nonzero_iff_exclusion
#print axioms analytic_bridge

end Plane.RankBridge
