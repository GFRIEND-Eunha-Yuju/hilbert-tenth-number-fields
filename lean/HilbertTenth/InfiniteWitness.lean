import HilbertTenth.Foundations
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Basic

/-!
# Executable witnesses for the infinite branch

`e` covers the ambient type, not just the points satisfying `P`. Surjectivity and
infinitude are proof inputs only. `Nat.find` searches by testing `P` on actual
values of `e`; neither a starting solution nor a search bound is supplied.

`enumerate` preserves every successful index, with no equality test on `α`.
With decidable equality, `enumerateDistinct` outputs first occurrences in order.
-/

namespace HilbertTenth.InfiniteWitness

universe u
variable {α : Type u}

private theorem exists_index (e : ℕ → α) (he : Function.Surjective e)
    (P : α → Prop) (hP : Set.Infinite {x | P x}) : ∃ n, P (e n) := by
  obtain ⟨x, hx⟩ := hP.nonempty
  obtain ⟨n, rfl⟩ := he x
  exact ⟨n, hx⟩

/-- An arbitrary exclusion list, including repetitions and non-solutions, is allowed. -/
theorem infinite_avoiding (P : α → Prop) (hP : Set.Infinite {x | P x}) (avoid : List α) :
    Set.Infinite {x | P x ∧ x ∉ avoid} :=
  hP.diff avoid.finite_toSet

variable (e : ℕ → α) (he : Function.Surjective e)
  (P : α → Prop) [DecidablePred P] (hP : Set.Infinite {x | P x})

/-- The least successful index in the ambient enumeration, with no fuel parameter. -/
def firstIndex : ℕ := Nat.find (exists_index e he P hP)

theorem firstIndex_spec : P (e (firstIndex e he P hP)) :=
  Nat.find_spec (exists_index e he P hP)

theorem firstIndex_le {n : ℕ} (hn : P (e n)) : firstIndex e he P hP ≤ n :=
  Nat.find_min' (exists_index e he P hP) hn

/-- Compute a point, not merely a proof of nonemptiness. -/
def witness : α := e (firstIndex e he P hP)

theorem witness_spec : P (witness e he P hP) := firstIndex_spec e he P hP

/-- Keep a successful input unchanged; replace a failed input by the first success. -/
def enumerate (n : ℕ) : α :=
  let x := e n
  if P x then x else witness e he P hP

theorem enumerate_of_pos {n : ℕ} (hn : P (e n)) : enumerate e he P hP n = e n :=
  if_pos hn

theorem enumerate_of_neg {n : ℕ} (hn : ¬P (e n)) :
    enumerate e he P hP n = witness e he P hP :=
  if_neg hn

theorem enumerate_sound (n : ℕ) : P (enumerate e he P hP n) := by
  by_cases hn : P (e n)
  · rw [enumerate_of_pos e he P hP hn]
    exact hn
  · rw [enumerate_of_neg e he P hP hn]
    exact witness_spec e he P hP

theorem enumerate_complete (x : α) (hx : P x) : ∃ n, enumerate e he P hP n = x := by
  obtain ⟨n, rfl⟩ := he x
  exact ⟨n, enumerate_of_pos e he P hP hx⟩

theorem range_enumerate : Set.range (enumerate e he P hP) = {x | P x} := by
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    exact enumerate_sound e he P hP n
  · exact enumerate_complete e he P hP x

/-- The universe lift keeps the parameter type in the same universe as `α`. -/
def description : ParameterDescription α P where
  Parameter := ULift.{u} ℕ
  encode t := enumerate e he P hP t.down
  sound t := enumerate_sound e he P hP t.down
  complete x hx := by
    obtain ⟨n, hn⟩ := enumerate_complete e he P hP x hx
    exact ⟨⟨n⟩, hn⟩
  infinite := by
    apply hP.mono
    intro x hx
    obtain ⟨n, hn⟩ := enumerate_complete e he P hP x hx
    exact ⟨⟨n⟩, hn⟩

/-- Package the certified infinite branch; this does not decide infinitude. -/
def classify : ClassificationOutput α P :=
  .infinite (description e he P hP) (witness e he P hP) (witness_spec e he P hP)

section Distinct

variable [DecidableEq α]

/-- Search again, skipping all values in the supplied finite list. -/
def fresh (avoid : List α) : α :=
  witness e he (fun x => P x ∧ x ∉ avoid) (infinite_avoiding P hP avoid)

theorem fresh_spec (avoid : List α) :
    P (fresh e he P hP avoid) ∧ fresh e he P hP avoid ∉ avoid :=
  witness_spec e he (fun x => P x ∧ x ∉ avoid) (infinite_avoiding P hP avoid)

/-- If all earlier successes are excluded, the next available one is selected. -/
theorem fresh_eq_of_first (avoid : List α) {i : ℕ} (hi : P (e i)) (ha : e i ∉ avoid)
    (before : ∀ j < i, P (e j) → e j ∈ avoid) : fresh e he P hP avoid = e i := by
  unfold fresh witness firstIndex
  apply congrArg e
  exact (Nat.find_eq_iff _).2 ⟨⟨hi, ha⟩, fun j hj h => h.2 (before j hj h.1)⟩

/-- The first `n` distinct outputs in reverse order, built without an input seed. -/
private def seen : ℕ → List α
  | 0 => []
  | n + 1 =>
    let xs := seen n
    fresh e he P hP xs :: xs

/-- Enumerate without repetitions even when the ambient surjection repeats values. -/
def enumerateDistinct (n : ℕ) : α := fresh e he P hP (seen e he P hP n)

theorem enumerateDistinct_sound (n : ℕ) : P (enumerateDistinct e he P hP n) :=
  (fresh_spec e he P hP (seen e he P hP n)).1

private theorem seen_succ (n : ℕ) :
    seen e he P hP (n + 1) = enumerateDistinct e he P hP n :: seen e he P hP n := by
  simp only [seen, enumerateDistinct]

private theorem mem_seen_iff (n : ℕ) {x : α} :
    x ∈ seen e he P hP n ↔ ∃ i < n, enumerateDistinct e he P hP i = x := by
  induction n with
  | zero => simp [seen]
  | succ n ih =>
    rw [seen_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self _, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact .inr ⟨i, h, rfl⟩
      · exact .inl rfl

theorem enumerateDistinct_injective : Function.Injective (enumerateDistinct e he P hP) := by
  have hne : ∀ i j : ℕ, i < j → enumerateDistinct e he P hP i ≠ enumerateDistinct e he P hP j := by
    intro i j hij heq
    exact (fresh_spec e he P hP (seen e he P hP j)).2
      ((mem_seen_iff e he P hP j).2 ⟨i, hij, heq⟩)
  intro i j hij
  exact le_antisymm (le_of_not_gt fun h => hne j i h hij.symm)
    (le_of_not_gt fun h => hne i j h hij)

/-- After `n` outputs every success at an ambient index below `n` is accounted for. -/
private theorem seen_covers (n : ℕ) :
    ∀ i < n, P (e i) → e i ∈ seen e he P hP n := by
  induction n with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    intro i hi hx
    rw [seen_succ, List.mem_cons]
    by_cases ha : e i ∈ seen e he P hP n
    · exact .inr ha
    · exact .inl (fresh_eq_of_first e he P hP _ hx ha fun j hj =>
        ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hi))).symm

/-- No starvation: a success at input index `i` occurs by output index `i`. -/
theorem enumerateDistinct_hits_by {i : ℕ} (hi : P (e i)) :
    ∃ n ≤ i, enumerateDistinct e he P hP n = e i := by
  obtain ⟨n, hn, eq⟩ := (mem_seen_iff e he P hP (i + 1)).1
    (seen_covers e he P hP (i + 1) i (Nat.lt_succ_self _) hi)
  exact ⟨n, Nat.le_of_lt_succ hn, eq⟩

theorem enumerateDistinct_complete (x : α) (hx : P x) :
    ∃ n, enumerateDistinct e he P hP n = x := by
  obtain ⟨i, rfl⟩ := he x
  obtain ⟨n, _, eq⟩ := enumerateDistinct_hits_by e he P hP hx
  exact ⟨n, eq⟩

theorem range_enumerateDistinct : Set.range (enumerateDistinct e he P hP) = {x | P x} := by
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    exact enumerateDistinct_sound e he P hP n
  · exact enumerateDistinct_complete e he P hP x

end Distinct
end HilbertTenth.InfiniteWitness
