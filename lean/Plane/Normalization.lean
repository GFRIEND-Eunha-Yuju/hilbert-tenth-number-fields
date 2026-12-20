import Plane.Branches

/-! # From an equivalence of rational opens to executable branch data

The only geometric map supplied is an equivalence of subtypes. In particular there is
no map on the exceptional fibres. A finite search need only cover the upstairs open;
it may omit every boundary point and include ambient points off the curve. Membership
in the upstairs locus is tested only in the executable interface. Nothing here computes
normalisation or proves that a given geometric construction has the required properties.
-/

namespace Plane.Normalization

open Classify

universe u
variable {α : Type u} {C : Set α} {A : Set Point}

/-- `E` and `S` list rational exceptions upstairs and downstairs, independently. -/
structure Opens (C : Set α) (A : Set Point) where
  E : Finset α
  S : Finset Point
  upstairs : (E : Set α) ⊆ C
  downstairs : (S : Set Point) ⊆ A
  equiv : ↥(C \ (E : Set α)) ≃ ↥(A \ (S : Set Point))

namespace Opens

variable (d : Opens C A)

/-- The finite case is coverage only, not correctness of any affine output. -/
def Covers (t : Finset α) : Prop := C \ (d.E : Set α) ⊆ (t : Set α)

/-- `none` certifies infinitely many points on the open, not a failed search. -/
def Search : Option (Finset α) → Prop
  | none => (C \ (d.E : Set α)).Infinite
  | some t => d.Covers t

section Extension
variable [DecidableEq α] [DecidablePred (· ∈ C)]

/-- A total adapter for `Smooth.Chart`. No call on a deleted point contributes an image. -/
def extend (q : α) : Point :=
  if h : q ∈ C ∧ q ∉ d.E then (d.equiv ⟨q, h⟩).val else (0, 0)

theorem extend_open (q : ↥(C \ (d.E : Set α))) : d.extend q.val = (d.equiv q).val := by
  exact dite_eq_left (show q.val ∈ C ∧ q.val ∉ d.E from q.property)

/-- Build the old ambient chart from the genuine partial maps. -/
def chart : Smooth.Chart C A where
  E := d.E
  S := d.S
  deleted := d.upstairs
  singular := d.downstairs
  push := d.extend
  bij := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rw [d.extend_open ⟨q, hq⟩]
      exact (d.equiv ⟨q, hq⟩).property
    · intro q hq r hr he
      rw [d.extend_open ⟨q, hq⟩, d.extend_open ⟨r, hr⟩] at he
      exact congrArg Subtype.val (d.equiv.injective (Subtype.ext he))
    · intro p hp
      let z : ↥(A \ (d.S : Set Point)) := ⟨p, hp⟩
      refine ⟨(d.equiv.symm z).val, (d.equiv.symm z).property, ?_⟩
      exact (d.extend_open (d.equiv.symm z)).trans (congrArg Subtype.val (d.equiv.apply_symm_apply z))

end Extension

include d in
/-- No decidability or search assumption is needed for the infinitude equivalences. -/
theorem infinite_iff : A.Infinite ↔ C.Infinite := by
  classical
  exact d.chart.infinite_iff

theorem infinite_open_iff : A.Infinite ↔ (C \ (d.E : Set α)).Infinite := by
  rw [d.infinite_iff]
  exact ⟨fun h ↦ h.sdiff d.E.finite_toSet, fun h ↦ h.mono Set.sdiff_subset⟩

/-- A fibre relation need agree with the equivalence only on surviving points. -/
theorem no_lift_mem (R : α → Point → Prop)
    (graph : ∀ q, R q.val (d.equiv q).val) {p : Point} (hp : p ∈ A)
    (miss : ¬ ∃ q ∈ C, R q p) : p ∈ d.S := by
  by_contra hs
  let z : ↥(A \ (d.S : Set Point)) := ⟨p, hp, hs⟩
  refine miss ⟨(d.equiv.symm z).val, (d.equiv.symm z).property.1, ?_⟩
  have h := graph (d.equiv.symm z)
  rw [Equiv.apply_symm_apply] at h
  exact h

variable [DecidableEq α] [DecidablePred (· ∈ C)]

/-- Reconstitute the full table required by `Branches`, discarding ambient junk. -/
def complete (t : Finset α) : Finset α := d.E ∪ t.filter (· ∈ C)

theorem complete_iff (t : Finset α) : (d.complete t : Set α) = C ↔ d.Covers t := by
  constructor
  · intro he q hq
    have hm : q ∈ d.complete t := (Set.ext_iff.mp he q).mpr hq.1
    exact (Finset.mem_filter.mp ((Finset.mem_union.mp hm).resolve_left hq.2)).1
  · intro cover
    ext q
    simp only [complete, Finset.mem_coe, Finset.mem_union, Finset.mem_filter]
    constructor
    · exact fun h ↦ h.elim (fun he ↦ d.upstairs he) And.right
    · intro hq
      by_cases he : q ∈ d.E
      · exact Or.inl he
      · exact Or.inr ⟨cover ⟨hq, he⟩, hq⟩

/-- Downstairs candidates are defined for every finite input, even incomplete ones. -/
def candidates (t : Finset α) : Finset Point := d.chart.fill (d.complete t)

/-- Exact membership uses only the true open equivalence, never the total extension. -/
theorem mem_candidates (t : Finset α) (p : Point) :
    p ∈ d.candidates t ↔ p ∈ d.S ∨
      ∃ q : ↥(C \ (d.E : Set α)), q.val ∈ t ∧ (d.equiv q).val = p := by
  rw [candidates, Smooth.Chart.mem_fill]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨q, hq, he, hp⟩
    obtain ⟨ht, hc⟩ := Finset.mem_filter.mp ((Finset.mem_union.mp hq).resolve_left he)
    exact ⟨⟨q, hc, he⟩, ht, (d.extend_open ⟨q, hc, he⟩).symm.trans hp⟩
  · rintro ⟨q, ht, hp⟩
    exact ⟨q.val, Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ht, q.property.1⟩)),
      q.property.2, (d.extend_open q).trans hp⟩

/-- Even an incomplete candidate search has no false positives. -/
theorem sound (t : Finset α) : (d.candidates t : Set Point) ⊆ A := by
  intro p hp
  rcases (d.mem_candidates t p).mp hp with hs | ⟨q, _, rfl⟩
  · exact d.downstairs hs
  · exact (d.equiv q).property.1

/-- Missing even one open point necessarily loses its distinct nonsingular image. -/
theorem image_mem_iff (t : Finset α) (q : ↥(C \ (d.E : Set α))) :
    (d.equiv q).val ∈ d.candidates t ↔ q.val ∈ t := by
  rw [d.mem_candidates]
  constructor
  · rintro (hs | ⟨r, hr, he⟩)
    · exact ((d.equiv q).property.2 hs).elim
    · obtain rfl := d.equiv.injective (Subtype.ext he)
      exact hr
  · exact fun ht ↦ Or.inr ⟨q, ht, rfl⟩

theorem exact_iff (t : Finset α) : (d.candidates t : Set Point) = A ↔ d.Covers t := by
  constructor
  · intro he q hq
    apply (d.image_mem_iff t ⟨q, hq⟩).mp
    exact (Set.ext_iff.mp he _).mpr (d.equiv ⟨q, hq⟩).property.1
  · exact fun h ↦ d.chart.fill_eq ((d.complete_iff t).mpr h)

/-- If the rational open is empty, only the downstairs table remains. -/
theorem isolated_only (h : C ⊆ (d.E : Set α)) (t : Finset α) : d.candidates t = d.S := by
  ext p
  rw [d.mem_candidates]
  exact or_iff_left (by rintro ⟨q, _, _⟩; exact q.property.2 (h q.property.1))

/-- Package a cover or an infinitude certificate for heterogeneous branch aggregation. -/
def branch {r : Option (Finset α)} (h : d.Search r) : Branches.Branch where
  Model := α
  eqDec := inferInstance
  C := C
  A := A
  chart := d.chart
  input := r.map d.complete
  sound := by
    cases r with
    | none => exact Set.Infinite.mono Set.sdiff_subset (show (C \ ↑d.E).Infinite from h)
    | some t => exact (d.complete_iff t).mpr h

theorem solve_eq {r : Option (Finset α)} (h : d.Search r) :
    (d.branch h).solve = r.map d.candidates := by
  cases r <;> rfl

theorem correct {r : Option (Finset α)} (h : d.Search r) : Correct A (r.map d.candidates) := by
  rw [← d.solve_eq h]
  exact (d.branch h).correct

/-- A point with no rational lift survives in every finite aggregate containing this
branch, irrespective of overlaps and of the other branches' point encodings. -/
theorem no_lift_in_answer {r : Option (Finset α)} (h : d.Search r)
    (R : α → Point → Prop) (graph : ∀ q, R q.val (d.equiv q).val)
    {p : Point} (hp : p ∈ A) (miss : ¬ ∃ q ∈ C, R q p)
    {extra s : Finset Point} {bs : List Branches.Branch.{u}} (hb : d.branch h ∈ bs)
    (ha : Branches.answer extra bs = some s) : p ∈ s :=
  Branches.singular_mem extra bs ha hb (d.no_lift_mem R graph hp miss)

end Opens
end Plane.Normalization
