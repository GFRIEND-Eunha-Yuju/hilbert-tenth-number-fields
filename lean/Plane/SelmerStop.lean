import Plane.Descent
import Mathlib.Data.Nat.Prime.Basic

/-! # Dovetailing the finite Selmer count tests

`S p k` is the supplied normalised count and `j s` a supplied rank lower bound.
At stage `s` the finite search tests primes `p ≤ s` and levels `1 ≤ k ≤ s`.
Only `S`, `j` and fuel are executable inputs. Neither computing Selmer groups nor
proving primary finiteness is part of this module. The two single-prime arguments
are imported from `Plane.Descent`.
-/

namespace Plane.SelmerStop

/-- Short-circuit the guards before consulting the count at a prime and positive level. -/
def passes (S : ℕ → ℕ → ℕ) (j : ℕ → ℕ) (s : ℕ) : Bool :=
  (List.range (s + 1)).any fun p ↦
    decide (Nat.Prime p) && (List.range (s + 1)).any fun k ↦
      decide (0 < k) && decide (S p k < p ^ (k * (j s + 1)))

/-- Try stages strictly below `fuel` in increasing order. `none` means out of fuel. -/
def search (S : ℕ → ℕ → ℕ) (j : ℕ → ℕ) (fuel : ℕ) : Option ℕ :=
  ((List.range fuel).find? (passes S j)).map j

/-- The data needed for soundness, with no termination hypotheses. -/
structure Counts (r : ℕ) (S a : ℕ → ℕ → ℕ) (j : ℕ → ℕ) : Prop where
  lower : ∀ s, j s ≤ r
  positive : ∀ p, Nat.Prime p → ∀ k, 0 < k → 0 < a p k
  exactCount : ∀ p, Nat.Prime p → ∀ k, 0 < k → S p k = p ^ (k * r) * a p k

/-- The witnesses are existential, not parameters of `search`. -/
structure Certified (r : ℕ) (S a : ℕ → ℕ → ℕ) (j : ℕ → ℕ) : Prop
    extends Counts r S a j where
  stabilizes : ∃ t, ∀ s ≥ t, j s = r
  bounded : ∃ p, Nat.Prime p ∧ ∃ B, ∀ k, 0 < k → a p k ≤ B

variable {r : ℕ} {S a : ℕ → ℕ → ℕ} {j : ℕ → ℕ}

/-- Exact range and strict inequality tested in one finite stage. -/
theorem passes_iff (s : ℕ) : passes S j s = true ↔
    ∃ p ≤ s, Nat.Prime p ∧ ∃ k ≤ s, 0 < k ∧ S p k < p ^ (k * (j s + 1)) := by
  simp only [passes, List.any_eq_true, List.mem_range, Nat.lt_succ_iff, Bool.and_eq_true,
    decide_eq_true_eq]

/-- No boundedness or convergence assumption is needed to trust a successful stage. -/
theorem success_eq_rank (h : Counts r S a j) {s : ℕ} (hs : passes S j s = true) :
    j s = r := by
  obtain ⟨p, _, hp, k, _, hk, ht⟩ := (passes_iff s).mp hs
  exact (Descent.rank_eq_of_stop hp.pos (h.lower s) (h.positive p hp k hk)
    (h.exactCount p hp k hk) ht).symm

/-- A single witness pair is revisited at every sufficiently late stage. -/
theorem eventually_passes (h : Certified r S a j) : ∃ t, ∀ s ≥ t, passes S j s = true := by
  obtain ⟨p, hp, B, hb⟩ := h.bounded
  obtain ⟨k, hk, ht⟩ := Descent.exists_stop_of_bounded hp.two_le (h.exactCount p hp) hb
  obtain ⟨t, hj⟩ := h.stabilizes
  refine ⟨max t (max p k), ?_⟩
  intro s hs
  obtain ⟨hts, hpk⟩ := max_le_iff.mp hs
  obtain ⟨hps, hks⟩ := max_le_iff.mp hpk
  apply (passes_iff s).mpr
  refine ⟨p, hps, hp, k, hks, hk, ?_⟩
  rw [hj s hts]
  exact ht

/-- A finite search cannot return a spurious rank, even without a good prime. -/
theorem search_sound (h : Counts r S a j) {fuel n : ℕ} (hn : search S j fuel = some n) :
    n = r := by
  unfold search at hn
  cases e : (List.range fuel).find? (passes S j) with
  | none => simp [e] at hn
  | some s =>
    have hj : j s = n := by simpa [e] using hn
    exact hj.symm.trans (success_eq_rank h (List.find?_some e))

/-- Increasing the fuel eventually returns the rank, with no supplied prime or bound. -/
theorem search_terminates (h : Certified r S a j) :
    ∃ N, ∀ fuel ≥ N, search S j fuel = some r := by
  obtain ⟨t, ht⟩ := eventually_passes h
  refine ⟨t + 1, ?_⟩
  intro fuel hf
  unfold search
  cases e : (List.range fuel).find? (passes S j) with
  | none => exact False.elim ((List.find?_eq_none.mp e) t (List.mem_range.mpr hf) (ht t le_rfl))
  | some s => exact congrArg some (success_eq_rank h.toCounts (List.find?_some e))

#print axioms passes_iff
#print axioms success_eq_rank
#print axioms eventually_passes
#print axioms search_sound
#print axioms search_terminates

end Plane.SelmerStop
