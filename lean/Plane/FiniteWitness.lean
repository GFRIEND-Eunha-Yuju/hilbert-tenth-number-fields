import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card

/-! # Collecting a finite solution set from its cardinality

The stream may repeat and has no supplied exhaustion bound. The loop reads one entry at a
time and keeps only distinct solutions. The certificate uses `Set.encard`, so a target of
zero means an empty set, not a possibly infinite set with natural cardinality zero.
-/

namespace Plane.FiniteWitness

variable {α : Type*} [DecidableEq α]

/-- Insert a solution at most once, even when its stream index is not unique. -/
def step (P : α → Prop) [DecidablePred P] (seen : Finset α) (x : α) : Finset α :=
  if P x then insert x seen else seen

/-- Specification of the accumulator after reading indices strictly below `k`. -/
def scan (stream : ℕ → α) (P : α → Prop) [DecidablePred P] : ℕ → Finset α
  | 0 => ∅
  | k + 1 => step P (scan stream P k) (stream k)

theorem scan_eq (stream : ℕ → α) (P : α → Prop) [DecidablePred P] (k : ℕ) :
    scan stream P k = ((Finset.range k).image stream).filter P := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan, ih, Finset.range_add_one, Finset.image_insert, Finset.filter_insert, step]

theorem mem_scan (stream : ℕ → α) (P : α → Prop) [DecidablePred P] (k : ℕ) (x : α) :
    x ∈ scan stream P k ↔ P x ∧ ∃ i < k, stream i = x := by
  rw [scan_eq, Finset.mem_filter, and_comm]
  simp only [Finset.mem_image, Finset.mem_range]

variable {stream : ℕ → α} {P : α → Prop} [DecidablePred P] {n : ℕ}

/-- The count test is equivalent to full coverage, even for the empty prefix. -/
theorem card_eq_iff (hcard : {x | P x}.encard = n) (k : ℕ) :
    (scan stream P k).card = n ↔ (scan stream P k : Set α) = {x | P x} := by
  constructor
  · intro h
    apply (scan stream P k).finite_toSet.eq_of_subset_of_encard_le
    · exact fun x hx ↦ ((mem_scan stream P k x).mp hx).1
    · rw [Set.encard_coe_eq_coe_finsetCard, h, hcard]
  · intro h
    apply ENat.coe_inj.mp
    rw [← Set.encard_coe_eq_coe_finsetCard, h, hcard]

omit [DecidableEq α] in
private theorem bounded (hs : Function.Surjective stream) {s : Set α} (hf : s.Finite) :
    ∃ k, ∀ x ∈ s, ∃ i < k, stream i = x := by
  induction s, hf using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨i, hi⟩ := hs x
    obtain ⟨k, hk⟩ := ih
    refine ⟨max (i + 1) k, fun y hy ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _), hi⟩
    · obtain ⟨j, hj, he⟩ := hk y hy
      exact ⟨j, lt_of_lt_of_le hj (le_max_right _ _), he⟩

/-- A simultaneous hit follows from finiteness and surjectivity, without a height bound. -/
theorem exists_hit (hs : Function.Surjective stream) (hcard : {x | P x}.encard = n) :
    ∃ k, (scan stream P k).card = n := by
  obtain ⟨k, hk⟩ := bounded hs (Set.finite_of_encard_eq_coe hcard)
  refine ⟨k, (card_eq_iff hcard k).mpr (Set.ext fun x ↦ ?_)⟩
  exact (mem_scan stream P k x).trans ⟨And.left, fun hx ↦ ⟨hx, hk x hx⟩⟩

/-- The first stopping prefix, its duplicate-free solutions and their exact specification. -/
structure Result (stream : ℕ → α) (P : α → Prop) [DecidablePred P] (n : ℕ) where
  steps : ℕ
  points : Finset α
  state : points = scan stream P steps
  size : points.card = n
  first : ∀ k < steps, (scan stream P k).card ≠ n
  set_eq : (points : Set α) = {x | P x}

@[simp] theorem Result.mem_iff (r : Result stream P n) (x : α) : x ∈ r.points ↔ P x :=
  Set.ext_iff.mp r.set_eq x

theorem Result.steps_zero (r : Result stream P 0) : r.steps = 0 :=
  Nat.eq_zero_of_not_pos fun h ↦ r.first 0 h rfl

/-- `Nat.find` occurs only in proofs and the termination measure. No prefix is rescanned. -/
private def loop (stream : ℕ → α) (P : α → Prop) [DecidablePred P] (n : ℕ)
    (hcard : {x | P x}.encard = n) (hit : ∃ k, (scan stream P k).card = n)
    (k : ℕ) (seen : Finset α) (hseen : seen = scan stream P k) (hk : k ≤ Nat.find hit) :
    Result stream P n :=
  if h : seen.card = n then
    ⟨k, seen, hseen, h, fun _ hj ↦ Nat.find_min hit (lt_of_lt_of_le hj hk), by
      rw [hseen, ← card_eq_iff hcard, ← hseen, h]⟩
  else
    have hlt : k < Nat.find hit := lt_of_le_of_ne hk fun he ↦
      h (by rw [hseen, he]; exact Nat.find_spec hit)
    loop stream P n hcard hit (k + 1) (step P seen (stream k)) (by rw [hseen, scan]) hlt
termination_by Nat.find hit - k
decreasing_by omega

/-- Only the stream, predicate decision, equality test and target are needed at runtime. -/
def enumerate (stream : ℕ → α) (P : α → Prop) [DecidablePred P] (n : ℕ)
    (hs : Function.Surjective stream) (hcard : {x | P x}.encard = n) : Result stream P n :=
  loop stream P n hcard (exists_hit hs hcard) 0 ∅ rfl (Nat.zero_le _)

/-- A finite fibre can instead be certified by its subtype cardinality. Finiteness is
required separately here since `Nat.card` alone would not justify stopping at zero. -/
def fiber {β : Type*} [DecidableEq β] (stream : ℕ → α) (f : α → β) (y : β) (n : ℕ)
    (hs : Function.Surjective stream) [Finite {x // f x = y}]
    (hcard : Nat.card {x // f x = y} = n) : Result stream (fun x ↦ f x = y) n := by
  have hf : {x | f x = y}.Finite :=
    Set.finite_coe_iff.mp (inferInstance : Finite {x // f x = y})
  refine enumerate stream _ n hs ?_
  rw [← hf.cast_ncard_eq, ← Nat.card_coe_set_eq, ENat.coe_inj]
  exact hcard

end Plane.FiniteWitness
