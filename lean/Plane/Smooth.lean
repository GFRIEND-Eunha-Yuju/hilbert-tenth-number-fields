import Plane.Classify
import Plane.Example

/-! # Transport of rational point classifications across a smooth open

`C` and `A` are sets of rational points in ambient types, not schemes. The finite tables
`E` and `S` are respectively the deleted points upstairs and the singular points downstairs.
Only the open bijection is required. In particular the values of `push` on `E` have no
meaning: they need neither encode points at infinity nor cover rational singularities.
This module does not construct a normalisation or compute the two exceptional loci.
-/

namespace Plane.Smooth

open Plane.Classify

variable {α β : Type*} {C : Set α} {A : Set β}

/-- Explicit data and the geometric obligations on the two complements. -/
structure Chart (C : Set α) (A : Set β) where
  E : Finset α
  S : Finset β
  push : α → β
  deleted : (E : Set α) ⊆ C
  singular : (S : Set β) ⊆ A
  bij : Set.BijOn push (C \ ↑E) (A \ ↑S)

/-- Generic analogue of `Classify.Correct` for projective point encodings. -/
def Exact (C : Set α) : Option (Finset α) → Prop
  | none => C.Infinite
  | some s => (s : Set α) = C

namespace Chart

variable (d : Chart C A)

theorem decompose : A = (d.S : Set β) ∪ d.push '' (C \ ↑d.E) := by
  rw [d.bij.image_eq]
  ext p
  constructor
  · intro hp
    by_cases hs : p ∈ d.S
    · exact Or.inl hs
    · exact Or.inr ⟨hp, hs⟩
  · rintro (hs | hp)
    · exact d.singular hs
    · exact hp.1

theorem disjoint : Disjoint (d.S : Set β) (d.push '' (C \ ↑d.E)) := by
  rw [d.bij.image_eq]
  exact Set.disjoint_left.mpr fun _ hs hp ↦ hp.2 hs

/-- Every nonsingular affine point lifts uniquely to the open, not to an arbitrary
extension of `push` on the deleted set. -/
theorem lift_unique {p : β} (hp : p ∈ A) (hs : p ∉ d.S) :
    ∃! q, q ∈ C \ (d.E : Set α) ∧ d.push q = p := by
  obtain ⟨q, hq, he⟩ := d.bij.surjOn (show p ∈ A \ (d.S : Set β) from ⟨hp, hs⟩)
  exact ⟨q, ⟨hq, he⟩, fun _ hr ↦ d.bij.injOn hr.1 hq (hr.2.trans he.symm)⟩

/-- Any affine point missed by the open image must be in the independent singular table. -/
theorem missing_iff {p : β} (hp : p ∈ A) :
    p ∉ d.push '' (C \ ↑d.E) ↔ p ∈ d.S := by
  rw [d.bij.image_eq]
  simp [hp]

theorem empty_iff : A = ∅ ↔ d.S = ∅ ∧ C ⊆ (d.E : Set α) := by
  conv_lhs => rw [d.decompose]
  simp [Set.sdiff_eq_empty]

theorem nonempty_iff : A.Nonempty ↔ d.S.Nonempty ∨ ∃ q ∈ C, q ∉ d.E := by
  conv_lhs => rw [d.decompose]
  rw [Set.union_nonempty, Set.image_nonempty]
  rfl

include d in
theorem infinite_iff : A.Infinite ↔ C.Infinite := by
  constructor
  · intro hA hC
    apply hA
    rw [d.decompose]
    exact d.S.finite_toSet.union ((hC.subset Set.sdiff_subset).image _)
  · intro hC
    have h := (hC.sdiff d.E.finite_toSet).image d.bij.injOn
    rw [d.bij.image_eq] at h
    exact h.mono Set.sdiff_subset

include d in
theorem finite_iff : A.Finite ↔ C.Finite := by
  rw [← Set.not_infinite, ← Set.not_infinite, d.infinite_iff]

/-- Reverse transport requires an explicit inverse only on the open. -/
def reverse (lift : β → α) (h : Set.InvOn d.push lift (A \ ↑d.S) (C \ ↑d.E)) :
    Chart A C where
  E := d.S
  S := d.E
  push := lift
  deleted := d.singular
  singular := d.deleted
  bij := d.bij.symm h

variable [DecidableEq α] [DecidableEq β]

/-- Filter *before* evaluating the map, then restore all singular points. -/
def fill (s : Finset α) : Finset β := d.S ∪ (s \ d.E).image d.push

theorem mem_fill (s : Finset α) (p : β) :
    p ∈ d.fill s ↔ p ∈ d.S ∨ ∃ q ∈ s, q ∉ d.E ∧ d.push q = p := by
  simp [fill, and_assoc]

theorem fill_eq {s : Finset α} (hs : (s : Set α) = C) : (d.fill s : Set β) = A := by
  rw [fill, Finset.coe_union, Finset.coe_image, Finset.coe_sdiff, hs, ← d.decompose]

/-- Exact cardinality for a certified finite list. In particular no two survivors collide. -/
theorem card_fill {s : Finset α} (hs : (s : Set α) = C) :
    (d.fill s).card = d.S.card + (s.card - d.E.card) := by
  have he : d.E ⊆ s := fun _ hq ↦ (Set.ext_iff.mp hs _).mpr (d.deleted hq)
  have ho : (↑(s \ d.E) : Set α) = C \ ↑d.E := by rw [Finset.coe_sdiff, hs]
  have hd : Disjoint d.S ((s \ d.E).image d.push) := by
    apply Finset.disjoint_left.mpr
    intro p hp hm
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
    exact (d.bij.mapsTo ((Set.ext_iff.mp ho _).mp hq)).2 hp
  have hi : Set.InjOn d.push (↑(s \ d.E) : Set α) := ho.symm ▸ d.bij.injOn
  rw [fill, Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn hi,
    Finset.card_sdiff_of_subset he]

/-- This works even if the supplied projective list has no surviving entries. -/
theorem fill_of_subset {s : Finset α} (hs : s ⊆ d.E) : d.fill s = d.S := by
  ext p
  rw [d.mem_fill]
  exact or_iff_left (by rintro ⟨q, hq, hn, _⟩; exact hn (hs hq))

/-- The fibre relation can include deleted points. No converse or totality is assumed. -/
theorem restore_unliftable (R : α → β → Prop)
    (graph : ∀ q ∈ C \ (d.E : Set α), R q (d.push q)) {p : β} (hp : p ∈ A)
    (noLift : ¬ ∃ q ∈ C, R q p) {s : Finset α} (h : (s : Set α) ⊆ C) :
    p ∈ d.S ∧ p ∈ d.fill s ∧ p ∉ (s \ d.E).image d.push := by
  have hs : p ∈ d.S := (d.missing_iff hp).mp (by
    rintro ⟨q, hq, rfl⟩
    exact noLift ⟨q, hq.1, graph q hq⟩)
  have hf := (d.mem_fill s p).mpr (Or.inl hs)
  refine ⟨hs, hf, ?_⟩
  intro hm
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hq, he⟩ := Finset.mem_sdiff.mp hq
  exact noLift ⟨q, h hq, graph q ⟨h hq, he⟩⟩

/-- `none` is an infinitude certificate, never an error or a missing list. -/
def transport (r : Option (Finset α)) : Option (Finset β) := r.map d.fill

theorem transport_exact {r : Option (Finset α)} (h : Exact C r) : Exact A (d.transport r) := by
  cases r with
  | none => exact d.infinite_iff.mpr h
  | some s => exact d.fill_eq h

/-- Given a certified inverse on the smooth open, the same algorithm recovers the
projective classification, putting back *all* of `E` rather than lifting `S`. -/
theorem pull_exact (lift : β → α) (inv : Set.InvOn d.push lift (A \ ↑d.S) (C \ ↑d.E))
    {r : Option (Finset β)} (h : Exact A r) :
    Exact C (r.map fun s ↦ d.E ∪ (s \ d.S).image lift) :=
  (d.reverse lift inv).transport_exact h

end Chart

variable {Z : Set Point} [DecidableEq α] (d : Chart C Z) {r : Option (Finset α)}

theorem correct (h : Exact C r) : Correct Z (d.transport r) := by
  have ht := d.transport_exact h
  generalize d.transport r = a at ht ⊢
  cases a <;> exact ht

/-- Direct input to `Classify.Entry` and `Classify.decideNonempty`. -/
def certified (h : Exact C r) : {a : Answer // Correct Z a} :=
  ⟨d.transport r, correct d h⟩

theorem test_empty (h : Exact C r) :
    Classify.isEmpty (d.transport r) = true ↔ d.S = ∅ ∧ C ⊆ (d.E : Set α) :=
  (correct d h).empty_iff.trans d.empty_iff

theorem test_infinite (h : Exact C r) : d.transport r = none ↔ C.Infinite :=
  (correct d h).none_iff.trans d.infinite_iff

theorem list_complete {s : Finset α} (hs : (s : Set α) = C) :
    (listing (d.fill s)).Nodup ∧ ∀ p, p ∈ listing (d.fill s) ↔ p ∈ Z := by
  refine ⟨listing_nodup _, fun p ↦ ?_⟩
  rw [mem_listing]
  exact Set.ext_iff.mp (d.fill_eq hs) p

/-- Pull a `Classify.Correct` certificate back to the projective model. -/
theorem pull_correct (lift : Point → α) (inv : Set.InvOn d.push lift (Z \ ↑d.S) (C \ ↑d.E))
    {a : Answer} (h : Correct Z a) :
    Exact C (a.map fun s ↦ d.E ∪ (s \ d.S).image lift) := by
  apply d.pull_exact lift inv
  cases a <;> exact h

namespace Quartic

/-- `none` denotes infinity in this point encoding, not the classification result. -/
def cubic : Set (Option Point) := {q | match q with
  | none => True
  | some (x, y) => y ^ 2 = x ^ 3 + x}

def affine : Set Point := {p | p.1 * p.2 ^ 2 = (p.1 + 1) ^ 2 * (p.1 ^ 2 + 1)}

def boundary : Finset (Option Point) := {none, some (0, 0)}

theorem cubic_points : (boundary : Set (Option Point)) = cubic := by
  ext q
  cases q with
  | none => simp [boundary, cubic]
  | some p =>
    obtain ⟨x, y⟩ := p
    simp [boundary, cubic, Example.E_iff]

/-- The open is empty over the rationals. The values assigned on the boundary
are irrelevant and do not represent images in the projective closure. -/
def chart : Chart cubic affine where
  E := boundary
  S := {(-1, 0)}
  push := fun q ↦ match q with
    | none => (0, 0)
    | some (x, y) => (x, (x + 1) * (y / x))
  deleted := cubic_points.le
  singular := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_singleton] at hp
    subst p
    norm_num [affine]
  bij := by
    have h : affine \ (↑({(-1, 0)} : Finset Point) : Set Point) = ∅ := by
      apply Set.sdiff_eq_empty.mpr
      rintro ⟨x, v⟩ he
      change x * v ^ 2 = (x + 1) ^ 2 * (x ^ 2 + 1) at he
      by_cases hx : x + 1 = 0
      · have hx' : x = -1 := by linarith
        subst x
        norm_num at he
        simp [he]
      · exact (Example.U_no_point _ _ ((Example.A_chart hx).mp he)).elim
    rw [h, ← cubic_points, Set.sdiff_self]
    exact ⟨fun _ hp ↦ hp.elim, fun _ hp ↦ hp.elim, fun _ hp ↦ hp.elim⟩

/-- Even though the rational fibre is empty, the affine answer is the singleton node.
This proof uses the chart and the finite table, not `Example.A_points`. -/
theorem node_output :
    (¬ ∃ t : ℚ, (-1 : ℚ) * t ^ 2 = (-1 : ℚ) ^ 2 + 1 ∧ (-1 + 1) * t = 0) ∧
    chart.transport (some boundary) = some {(-1, 0)} ∧ Correct affine (some {(-1, 0)}) := by
  have h : chart.transport (some boundary) = some {(-1, 0)} :=
    congrArg some (chart.fill_of_subset (s := boundary) (by exact Finset.Subset.refl _))
  refine ⟨Example.A_no_lift, h, ?_⟩
  rw [← h]
  exact correct chart (r := some boundary) cubic_points

end Quartic

end Plane.Smooth
