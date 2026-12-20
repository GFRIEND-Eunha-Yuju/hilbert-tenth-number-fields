import Plane.Smooth

/-! # Classifying a finite union from smooth-side certificates

Each entry can use a different projective point type. Only the answer upstairs is
certified by the caller. The two exceptional tables and the open bijection come from
`Smooth.Chart`; no affine answer, disjointness or proof about the union is an input.
`extra` handles isolated points not attached to a chart. No factorisation, normalisation
or arithmetic oracle is implemented here.
-/

namespace Plane.Branches

open Classify

universe u

/-- A heterogeneous branch, retaining the equality test needed to delete points. -/
structure Branch where
  Model : Type u
  eqDec : DecidableEq Model
  C : Set Model
  A : Set Point
  chart : Smooth.Chart C A
  input : Option (Finset Model)
  sound : Smooth.Exact C input

/-- Compute the affine answer, deleting before mapping and restoring all singular points. -/
def Branch.solve (b : Branch) : Answer :=
  letI := b.eqDec
  b.chart.transport b.input

theorem Branch.correct (b : Branch) : Correct b.A b.solve := by
  let _ := b.eqDec
  exact Smooth.correct b.chart b.sound

theorem Branch.none_iff (b : Branch) : b.solve = none ↔ b.C.Infinite :=
  b.correct.none_iff.trans b.chart.infinite_iff

/-- The target is the actual union of affine loci, independent of all computed answers. -/
def union (extra : Finset Point) (bs : List Branch) : Set Point :=
  {p | p ∈ extra ∨ ∃ b ∈ bs, p ∈ b.A}

/-- Repeated labels and overlapping affine loci require no special handling. -/
def answer (extra : Finset Point) (bs : List Branch) : Answer :=
  Classify.collect Branch.solve extra bs

variable (extra : Finset Point) (bs : List Branch.{u})

theorem correct : Correct (union extra bs) (answer extra bs) :=
  Classify.collect_correct Branch.A Branch.solve extra bs (fun b _ ↦ b.correct)

def certified : {r : Answer // Correct (union extra bs) r} :=
  ⟨answer extra bs, correct extra bs⟩

/-- A point can enter through the extra table, a singular table (even without a
rational lift), or a surviving smooth point. This describes membership before solving. -/
theorem mem_union (p : Point) :
    p ∈ union extra bs ↔ p ∈ extra ∨ ∃ b ∈ bs,
      p ∈ b.chart.S ∨ ∃ q ∈ b.C, q ∉ b.chart.E ∧ b.chart.push q = p := by
  unfold union
  simp only [Set.mem_ofPred_eq]
  refine or_congr Iff.rfl (exists_congr fun b ↦ and_congr_right fun _ ↦ ?_)
  conv_lhs => rw [b.chart.decompose]
  simp [and_assoc]

/-- Exact criterion in terms of the *upstairs* inputs, including the empty family. -/
theorem none_iff : answer extra bs = none ↔ ∃ b ∈ bs, b.C.Infinite := by
  induction bs generalizing extra with
  | nil => simp [answer, collect]
  | cons b bs ih =>
    change collect Branch.solve extra (b :: bs) = none ↔ _
    rw [collect]
    cases h : b.solve with
    | none =>
      exact iff_of_true rfl ⟨b, List.mem_cons_self, b.none_iff.mp h⟩
    | some s =>
      have hn : ¬ b.C.Infinite := by simp [← b.none_iff, h]
      refine (ih (s ∪ extra)).trans ⟨?_, ?_⟩
      · rintro ⟨c, hc, hi⟩
        exact ⟨c, List.mem_cons_of_mem _ hc, hi⟩
      · rintro ⟨c, hc, hi⟩
        rcases List.mem_cons.mp hc with rfl | ht
        · exact (hn hi).elim
        · exact ⟨c, ht, hi⟩

theorem infinite_iff : (union extra bs).Infinite ↔ ∃ b ∈ bs, b.C.Infinite :=
  (correct extra bs).none_iff.symm.trans (none_iff extra bs)

theorem finite_iff : (union extra bs).Finite ↔ ∀ b ∈ bs, b.C.Finite := by
  simp only [← Set.not_infinite, infinite_iff, not_exists, not_and]

/-- Empty iff every singular table is empty and every smooth point was deleted. -/
theorem empty_iff : Classify.isEmpty (answer extra bs) = true ↔
    extra = ∅ ∧ ∀ b ∈ bs, b.chart.S = ∅ ∧ b.C ⊆ (b.chart.E : Set b.Model) := by
  rw [(correct extra bs).empty_iff]
  constructor
  · intro h
    have absent : ∀ p, p ∉ union extra bs := by simp [h]
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr (fun p hp ↦ absent p (Or.inl hp)), ?_⟩
    intro b hb
    exact b.chart.empty_iff.mp (Set.eq_empty_iff_forall_notMem.mpr
      fun p hp ↦ absent p (Or.inr ⟨b, hb, hp⟩))
  · rintro ⟨he, hall⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p (hp | ⟨b, hb, hp⟩)
    · simp [he] at hp
    · exact (Set.eq_empty_iff_forall_notMem.mp (b.chart.empty_iff.mpr (hall b hb))) p hp

/-- Exact finite membership directly in terms of the geometric source data. -/
theorem mem_answer {s : Finset Point} (h : answer extra bs = some s) (p : Point) :
    p ∈ s ↔ p ∈ extra ∨ ∃ b ∈ bs,
      p ∈ b.chart.S ∨ ∃ q ∈ b.C, q ∉ b.chart.E ∧ b.chart.push q = p :=
  (Set.ext_iff.mp (((correct extra bs).some_iff s).mp h) p).trans (mem_union extra bs p)

theorem singular_mem {s : Finset Point} (h : answer extra bs = some s)
    {b : Branch} (hb : b ∈ bs) {p : Point} (hp : p ∈ b.chart.S) : p ∈ s :=
  (mem_answer extra bs h p).mpr (Or.inr ⟨b, hb, Or.inl hp⟩)

/-- A finite aggregate forces *every* listed input to be finite. Thus a missing
branch table cannot silently stand for an empty list in a finite answer. -/
theorem all_inputs_finite {s : Finset Point} (h : answer extra bs = some s)
    {b : Branch} (hb : b ∈ bs) : ∃ t, b.input = some t ∧ (t : Set b.Model) = b.C := by
  have he := b.sound
  cases ht : b.input with
  | none =>
    rw [ht] at he
    have hn := (none_iff extra bs).mpr ⟨b, hb, he⟩
    simp [h] at hn
  | some t =>
    rw [ht] at he
    exact ⟨t, rfl, he⟩

/-- In the finite case membership can be read using just the actual tables. -/
theorem mem_from_inputs {s : Finset Point} (h : answer extra bs = some s) (p : Point) :
    p ∈ s ↔ p ∈ extra ∨ ∃ b ∈ bs, p ∈ b.chart.S ∨
      ∃ t, b.input = some t ∧ ∃ q ∈ t, q ∉ b.chart.E ∧ b.chart.push q = p := by
  rw [mem_answer extra bs h]
  refine or_congr Iff.rfl (exists_congr fun b ↦ and_congr_right fun hb ↦ or_congr Iff.rfl ?_)
  obtain ⟨t, ht, he⟩ := all_inputs_finite extra bs h hb
  constructor
  · rintro ⟨q, hq, hrest⟩
    exact ⟨t, ht, q, (Set.ext_iff.mp he q).mpr hq, hrest⟩
  · rintro ⟨v, hv, q, hq, hrest⟩
    obtain rfl := Option.some.inj (hv.symm.trans ht)
    exact ⟨q, (Set.ext_iff.mp he q).mp hq, hrest⟩

/-- A nonempty finite list is represented by its head and tail, never by a tag alone. -/
inductive Result where
  | empty
  | finite (head : Point) (tail : List Point)
  | infinite
  deriving Repr

def classify : Result :=
  match Classify.enumerate (answer extra bs) with
  | none => .infinite
  | some [] => .empty
  | some (p :: ps) => .finite p ps

/-- The three constructors certify mutually exclusive cases. The finite list has
no duplicates, even when several branches or the extra table report the same point. -/
theorem classify_spec :
    match classify extra bs with
    | .empty => union extra bs = ∅
    | .finite p ps => (union extra bs).Finite ∧ (union extra bs).Nonempty ∧
        (p :: ps).Nodup ∧ ∀ q, q ∈ p :: ps ↔ q ∈ union extra bs
    | .infinite => (union extra bs).Infinite := by
  have h := (correct extra bs).enumerate_spec
  unfold classify
  generalize Classify.enumerate (answer extra bs) = out at h ⊢
  cases out with
  | none => exact h
  | some xs =>
    change xs.Nodup ∧ ∀ q, q ∈ xs ↔ q ∈ union extra bs at h
    cases xs with
    | nil =>
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun q hq ↦ List.not_mem_nil ((h.2 q).mpr hq)
    | cons p ps =>
      have he : (↑(p :: ps).toFinset : Set Point) = union extra bs := by
        ext q
        simpa only [Finset.mem_coe, List.mem_toFinset] using h.2 q
      exact ⟨he ▸ (p :: ps).toFinset.finite_toSet, ⟨p, (h.2 p).mp List.mem_cons_self⟩, h⟩

end Plane.Branches
