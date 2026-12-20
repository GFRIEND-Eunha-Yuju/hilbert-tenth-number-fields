import Plane.Normalization

/-! # Complete rational point tables in both directions

For a high-genus model the arithmetic input here is an actual exhaustive `Finset`,
not just a proof of finiteness. The transport itself is independent of genus.
`E` includes all deleted rational points upstairs, and `S` is supplied independently:
an isolated rational singularity need not have any rational lift.

For `Smooth.Chart` we use the existing forward algorithm and an ambient lift correct
only on the open. For `Normalization.Opens` neither map needs to be defined off its
open, and no membership algorithm for either curve is needed.
-/

namespace Plane.ProjectiveList

open Classify

variable {α : Type*} {C : Set α} {A : Set Point} [DecidableEq α]

section Chart

variable (d : Smooth.Chart C A) (lift : Point → α)

/-- The reverse algorithm takes a possibly repeated affine list. Never lift `S`. -/
def recover (xs : List Point) : Finset α :=
  d.E ∪ (xs.toFinset \ d.S).image lift

variable (inv : Set.InvOn d.push lift (A \ ↑d.S) (C \ ↑d.E))
include inv

theorem recover_eq {xs : List Point} (hx : ∀ p, p ∈ xs ↔ p ∈ A) :
    (recover d lift xs : Set α) = C :=
  Smooth.pull_correct d lift inv (a := fromList xs) (fromList_correct hx)

/-- The existing chart listing can be fed straight back to the reverse algorithm. -/
theorem recover_listing {t : Finset α} (ht : (t : Set α) = C) :
    recover d lift (listing (d.fill t)) = t :=
  Finset.coe_injective ((recover_eq d lift inv (Smooth.list_complete d ht).2).trans ht.symm)

end Chart

/-- Complete finite data, with correctness erased at runtime. -/
abbrev Table {X : Type*} (Z : Set X) := {s : Finset X // (s : Set X) = Z}

private theorem table_ext {X : Type*} {Z : Set X} (s t : Table Z) : s = t :=
  Subtype.ext (Finset.coe_injective (s.property.trans t.property.symm))

section Transfer

variable {β : Type*} {B : Set β} [DecidableEq β]

/-- Membership of a surviving entry supplies the domain proof for the partial map.
In particular, no default value of the target type is needed, even for an empty open. -/
private def transfer (E : Finset α) (S : Finset β) (hS : (S : Set β) ⊆ B)
    (e : ↥(C \ (E : Set α)) ≃ ↥(B \ (S : Set β))) (t : Table C) : Table B :=
  let src (q : ↥(t.val \ E)) : ↥(C \ (E : Set α)) :=
    ⟨q.val, t.property.le (Finset.mem_sdiff.mp q.property).1,
      (Finset.mem_sdiff.mp q.property).2⟩
  ⟨S ∪ (t.val \ E).attach.image (fun q ↦ (e (src q)).val), by
    ext p
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hs | ⟨q, _, rfl⟩)
      · exact hS hs
      · exact (e (src q)).property.1
    · intro hp
      by_cases hs : p ∈ S
      · exact Or.inl hs
      · let z : ↥(B \ (S : Set β)) := ⟨p, hp, hs⟩
        let q := e.symm z
        have hq : q.val ∈ t.val \ E :=
          Finset.mem_sdiff.mpr ⟨t.property.symm.le q.property.1, q.property.2⟩
        exact Or.inr ⟨⟨q.val, hq⟩, Finset.mem_attach _ _,
          congrArg Subtype.val (e.apply_symm_apply z)⟩⟩

end Transfer

variable (d : Normalization.Opens C A)

/-- Delete `E`, push and restore `S`; inversely, delete `S`, lift and restore `E`.
Both directions compute with the supplied equivalence of rational opens. -/
def tables : Table C ≃ Table A where
  toFun := transfer d.E d.S d.downstairs d.equiv
  invFun := transfer d.S d.E d.upstairs d.equiv.symm
  left_inv _ := table_ext _ _
  right_inv _ := table_ext _ _

/-- Compatibility with the ambient implementation when its extra test is available. -/
theorem tables_eq_fill [DecidablePred (· ∈ C)] (t : Table C) :
    (tables d t).val = d.chart.fill t.val :=
  Finset.coe_injective ((tables d t).property.trans (d.chart.fill_eq t.property).symm)

/-- A sorted, duplicate-free list of rational affine points. -/
def affineList (t : Finset α) (ht : (t : Set α) = C) : List Point :=
  listing (tables d ⟨t, ht⟩).val

theorem affineList_spec {t : Finset α} (ht : (t : Set α) = C) :
    (affineList d t ht).Nodup ∧ ∀ p, p ∈ affineList d t ht ↔ p ∈ A := by
  refine ⟨listing_nodup _, fun p ↦ ?_⟩
  exact (mem_listing _ p).trans (Set.ext_iff.mp (tables d ⟨t, ht⟩).property p)

/-- Such a point comes from the independent singular table, not the open image. -/
theorem unliftable_mem {t : Finset α} (ht : (t : Set α) = C)
    (R : α → Point → Prop) (graph : ∀ q, R q.val (d.equiv q).val)
    {p : Point} (hp : p ∈ A) (miss : ¬ ∃ q ∈ C, R q p) :
    p ∈ d.S ∧ p ∈ affineList d t ht :=
  ⟨d.no_lift_mem R graph hp miss, (affineList_spec d ht).2 p |>.mpr hp⟩

/-- Inverse for a complete affine list, even with repetitions. The only inverse
map evaluated is `d.equiv.symm` on certified nonsingular affine points. -/
def projective (xs : List Point) (hx : ∀ p, p ∈ xs ↔ p ∈ A) : Finset α :=
  ((tables d).symm ⟨xs.toFinset, fromList_correct hx⟩).val

theorem projective_eq {xs : List Point} (hx : ∀ p, p ∈ xs ↔ p ∈ A) :
    (projective d xs hx : Set α) = C :=
  ((tables d).symm ⟨xs.toFinset, fromList_correct hx⟩).property

theorem projective_affineList {t : Finset α} (ht : (t : Set α) = C) :
    projective d (affineList d t ht) (affineList_spec d ht).2 = t :=
  Finset.coe_injective ((projective_eq d (affineList_spec d ht).2).trans ht.symm)

end Plane.ProjectiveList
