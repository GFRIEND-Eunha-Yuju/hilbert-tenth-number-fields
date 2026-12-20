import Plane.SelmerStop
import Mathlib.Data.Nat.Pairing

/-! # A fair, one-triple-at-a-time rank search

Unlike `SelmerStop.search`, this scan does not rerun a square of tests at each stage.
The stage, base and exponent are independent coordinates. In particular, a single
successful triple suffices even if the lower bound is never again exact. Fuel counts
scheduled triples, not the cost of evaluating the supplied total functions `S` and `j`.
-/

namespace Plane.RankSchedule

open SelmerStop (Counts Certified)

/-- The position of a triple in the nested square-diagonal enumeration. -/
def slot (s p k : ℕ) : ℕ := Nat.pair s (Nat.pair p k)

/-- Decode one tick into (stage, candidate prime, exponent). -/
def schedule (t : ℕ) : ℕ × ℕ × ℕ :=
  ((Nat.unpair t).1, Nat.unpair (Nat.unpair t).2)

@[simp] theorem schedule_slot (s p k : ℕ) : schedule (slot s p k) = (s, p, k) := by
  simp [schedule, slot, Nat.unpair_pair]

/-- No triple occurs twice. -/
theorem slot_schedule (t : ℕ) :
    slot (schedule t).1 (schedule t).2.1 (schedule t).2.2 = t := by
  simp only [schedule, slot, Nat.pair_unpair]

/-- Every fixed pair is revisited beyond any tick, at an arbitrarily late stage. -/
theorem fair (p k tick stage : ℕ) :
    ∃ t ≥ tick, ∃ s ≥ stage, schedule t = (s, p, k) := by
  exact ⟨slot (max tick stage) p k,
    (le_max_left tick stage).trans (Nat.left_le_pair _ _),
    max tick stage, le_max_right _ _, schedule_slot _ _ _⟩

/-- A certificate at a single stage. No relation between the three coordinates is needed. -/
def Hit (S : ℕ → ℕ → ℕ) (j : ℕ → ℕ) (s p k : ℕ) : Prop :=
  Nat.Prime p ∧ 0 < k ∧ S p k < p ^ (k * (j s + 1))

/-- Only consult the supplied count at a prime and a positive level. -/
def probe (S : ℕ → ℕ → ℕ) (j : ℕ → ℕ) (t : ℕ) : Option ℕ :=
  let (s, p, k) := schedule t
  if Nat.Prime p ∧ 0 < k ∧ S p k < p ^ (k * (j s + 1)) then some (j s) else none

/-- Tail-recursive first success in `[start, start + fuel)`. -/
def scanFrom (S : ℕ → ℕ → ℕ) (j : ℕ → ℕ) (start fuel : ℕ) : Option ℕ :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match probe S j start with
    | some v => some v
    | none => scanFrom S j (start + 1) n

/-- No rank, prime, exponent, bound or stabilization time is supplied to the scan. -/
def scan (S : ℕ → ℕ → ℕ) (j : ℕ → ℕ) (fuel : ℕ) : Option ℕ := scanFrom S j 0 fuel

variable {r : ℕ} {S a : ℕ → ℕ → ℕ} {j : ℕ → ℕ} {s p k t n fuel : ℕ}

theorem probe_slot_iff : probe S j (slot s p k) = some n ↔ Hit S j s p k ∧ j s = n := by
  simp [probe, Hit]

/-- Soundness requires only the count identities, positivity and certified lower bounds. -/
theorem probe_sound (h : Counts r S a j) (e : probe S j t = some n) : n = r := by
  rw [← slot_schedule t] at e
  obtain ⟨⟨hp, hk, ht⟩, rfl⟩ := probe_slot_iff.mp e
  exact (Descent.rank_eq_of_stop hp.pos (h.lower _) (h.positive _ hp _ hk)
    (h.exactCount _ hp _ hk) ht).symm

/-- Exact finite-window specification, including the empty window. -/
theorem scanFrom_iff (h : Counts r S a j) (start : ℕ) :
    scanFrom S j start fuel = some n ↔
      n = r ∧ ∃ t, start ≤ t ∧ t < start + fuel ∧ probe S j t ≠ none := by
  induction fuel generalizing start with
  | zero =>
    simp only [scanFrom, Nat.add_zero, reduceCtorEq, false_iff]
    rintro ⟨_, t, hlo, hhi, _⟩
    exact (not_lt_of_ge hlo) hhi
  | succ fuel ih =>
    rw [scanFrom]
    cases e : probe S j start with
    | some v =>
      have hv := probe_sound h e
      constructor
      · intro hn
        exact ⟨(Option.some.inj hn).symm.trans hv, start, le_rfl, by omega, by simp [e]⟩
      · rintro ⟨hn, _⟩
        exact congrArg some (hv.trans hn.symm)
    | none =>
      change scanFrom S j (start + 1) fuel = some n ↔ _
      rw [ih]
      constructor
      · rintro ⟨hn, t, hlo, hhi, ht⟩
        exact ⟨hn, t, by omega, by omega, ht⟩
      · rintro ⟨hn, t, hlo, hhi, ht⟩
        have hne : t ≠ start := by rintro rfl; exact ht e
        exact ⟨hn, t, by omega, by omega, ht⟩

theorem scan_sound (h : Counts r S a j) (e : scan S j fuel = some n) : n = r :=
  ((scanFrom_iff h 0).mp e).1

/-- Once this particular witness has been included, an earlier hit can only agree with it. -/
theorem scan_of_hit (h : Counts r S a j) (hit : Hit S j s p k) (hf : slot s p k < fuel) :
    scan S j fuel = some r := by
  have e : probe S j (slot s p k) = some (j s) := probe_slot_iff.mpr ⟨hit, rfl⟩
  exact (scanFrom_iff h 0).mpr
    ⟨rfl, slot s p k, Nat.zero_le _, by simpa using hf, by simp [e]⟩

/-- A one-time existential certificate suffices; individual late probes need not succeed. -/
theorem eventually_of_exists (h : Counts r S a j) (hex : ∃ s p k, Hit S j s p k) :
    ∃ N, ∀ fuel ≥ N, scan S j fuel = some r := by
  obtain ⟨s, p, k, hit⟩ := hex
  exact ⟨slot s p k + 1, fun _ hf ↦ scan_of_hit h hit hf⟩

/-- Reuse the finite-layer existence theorem without extracting any witness at runtime. -/
theorem scan_terminates (h : Certified r S a j) :
    ∃ N, ∀ fuel ≥ N, scan S j fuel = some r := by
  obtain ⟨s, hs⟩ := SelmerStop.eventually_passes h
  obtain ⟨p, _, hp, k, _, hk, ht⟩ := (SelmerStop.passes_iff s).mp (hs s le_rfl)
  exact eventually_of_exists h.toCounts ⟨s, p, k, hp, hk, ht⟩

/-- Uniqueness ranges over all successful budgets, not merely the eventual tail. -/
theorem unique_return (h : Certified r S a j) : ∃! n, ∃ fuel, scan S j fuel = some n := by
  obtain ⟨N, hN⟩ := scan_terminates h
  exact ⟨r, ⟨N, hN N le_rfl⟩, fun _ ⟨_, e⟩ ↦ scan_sound h.toCounts e⟩

#print axioms schedule_slot
#print axioms slot_schedule
#print axioms fair
#print axioms probe_slot_iff
#print axioms probe_sound
#print axioms scanFrom_iff
#print axioms scan_sound
#print axioms scan_of_hit
#print axioms eventually_of_exists
#print axioms scan_terminates
#print axioms unique_return

end Plane.RankSchedule
