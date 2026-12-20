import Plane.FiberCount
import Plane.LinearDegree
import Mathlib.Data.Multiset.Replicate

/-! # From rational fibre tables to the divisor at infinity

`X` consists of rational points, `Y` of geometric points, and `ι` is their inclusion.
An effective divisor is recorded by its multiset of geometric points. The input line
section `D` need not split over the ground field. We count its degree with multiplicity,
not by the number of rational points in its support. Realising the prescribed divisor
by a plane model is a separate geometric step.
-/

namespace Plane.DivisorBudget

open LinearDegree

variable {X Y : Type*} (ι : X ↪ Y) (D : Multiset Y) (B : Finset X)

/-- One copy per point and just enough additional copies of `P` to reach degree three. -/
def pad (P : X) : Multiset Y :=
  (B.map ι).val + Multiset.replicate (3 - B.card) (ι P)

/-- The complete multiplicity function, including at points outside the support. -/
theorem count_pad [DecidableEq Y] (P : X) (Q : Y) :
    (pad ι B P).count Q = (if Q ∈ B.map ι then 1 else 0) +
      (if ι P = Q then 3 - B.card else 0) := by
  rw [pad, Multiset.count_add, Multiset.count_replicate]
  by_cases h : Q ∈ B.map ι
  · rw [ite_eq_left h, Multiset.count_eq_one_of_mem (B.map ι).nodup h]
  · rw [ite_eq_right h, Multiset.count_eq_zero_of_notMem h]

/-- Extra multiplicity at a listed point introduces no new geometric support. -/
theorem mem_pad {P : X} (hP : P ∈ B) (Q : Y) : Q ∈ pad ι B P ↔ Q ∈ B.map ι := by
  rw [pad, Multiset.mem_add, Finset.mem_val, Multiset.mem_replicate]
  refine or_iff_left_of_imp ?_
  rintro ⟨_, rfl⟩
  exact (Finset.mem_map' ι).mpr hP

theorem card_pad (P : X) : (pad ι B P).card = max 3 B.card := by
  rw [pad, Multiset.card_add, Finset.card_val, Finset.card_map, Multiset.card_replicate]
  omega

/-- Only the selection of an arbitrary member of an unordered nonempty table uses choice.
With a supplied member the nonempty branch is the explicit operation `pad`. -/
noncomputable def prescribe : Multiset Y := by
  classical
  exact if h : B.Nonempty then pad ι B h.choose else D

theorem prescribe_empty : prescribe ι D ∅ = D := by
  simp [prescribe]

theorem prescribe_nonempty (h : B.Nonempty) : prescribe ι D B = pad ι B h.choose := by
  classical
  exact dite_eq_left h

theorem card_prescribe [DecidableEq X] :
    (prescribe ι D B).card = if B = ∅ then D.card else max 3 B.card := by
  by_cases h : B = ∅
  · rw [ite_eq_left h, h, prescribe_empty]
  · rw [ite_eq_right h, prescribe_nonempty ι D B (Finset.nonempty_iff_ne_empty.mpr h), card_pad]

/-- The fallback may remove rational points of the old line section even if `B` is empty. -/
theorem mem_prescribe (Q : Y) :
    Q ∈ prescribe ι D B ↔ Q ∈ B.map ι ∨ (B = ∅ ∧ Q ∈ D) := by
  by_cases h : B.Nonempty
  · rw [prescribe_nonempty ι D B h, mem_pad ι B h.choose_spec]
    simp [Finset.nonempty_iff_ne_empty.mp h]
  · rw [not_iff_not.mpr Finset.nonempty_iff_ne_empty, not_not] at h
    simp [h, prescribe_empty]

variable {G : Type*} [AddCommGroup G] {φ : X → G} [DecidableEq X]
  (L : FiberCount.Tables φ)

/-- Exact rational deletion criterion for the whole table, without filtering by a chart. -/
theorem deleted_iff (P : X) :
    ι P ∈ prescribe ι D L.merge ↔
      φ P ∈ AddCommGroup.torsion G ∨ (L.merge = ∅ ∧ ι P ∈ D) := by
  rw [mem_prescribe, Finset.mem_map', L.mem_merge]

/-- The degree is determined by the raw fibre lengths, before taking their union. -/
theorem degree_from_fibers :
    (prescribe ι D L.merge).card =
      genusOneDegree D.card (∑ a ∈ L.targets, (L.fiber a).card) := by
  simp only [card_prescribe, ← L.card_merge, genusOneDegree, Finset.card_eq_zero]

/-- An infinite rational locus stays infinite, even when the fallback line is used. -/
theorem residual_infinite [Infinite X] : {P : X | ι P ∉ prescribe ι D L.merge}.Infinite := by
  classical
  have hf := (prescribe ι D L.merge).toFinset.finite_toSet.preimage ι.injective.injOn
  apply (Set.infinite_univ.sdiff hf).mono
  intro P hP
  exact fun h ↦ hP.2 (Multiset.mem_toFinset.mpr h)

variable [AddAction G X] (horbit : ∀ P : X, Function.Bijective fun T : G ↦ T +ᵥ P)

include horbit in
/-- If rational points are finite, none survives. No rational base point is assumed. -/
theorem residual_empty [Finite X] : {P : X | ι P ∉ prescribe ι D L.merge} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro P hP
  apply hP
  apply (deleted_iff ι D L P).mpr
  left
  show P ∈ Torsion.B φ
  rw [Torsion.B_eq_univ_of_finite horbit φ]
  exact Set.mem_univ P

include horbit in
/-- The multiplier is the original line degree. The only numerical upper bound supplied
is on the torsion targets, not on the merged table, the padding, or the new degree.
The `ModelDegree` conclusion is directly usable by the product bounds in `LinearDegree`. -/
theorem budget {d : ℕ} (hD : D.card = d) (hd : 3 ≤ d)
    (hφ : ∀ (T : G) (P : X), φ (T +ᵥ P) = φ P + d • T) (h16 : L.targets.card ≤ 16) :
    let A := prescribe ι D L.merge
    L.merge.card ≤ 16 ∧ 3 ≤ A.card ∧ (L.merge.Nonempty → A.card ≤ 16) ∧
      ModelDegree d A.card ∧ 3 * A.card ≤ 16 * d := by
  have hb := L.card_merge_le_sixteen (show 0 < d by omega) hφ horbit h16
  have hn := card_prescribe ι D L.merge
  rw [hD] at hn
  have hm := ModelDegree.of_finset L.merge hd hb hn
  refine ⟨hb, ?_, ?_, hm, hm.bound⟩
  · rw [hn]
    split <;> omega
  · intro h
    rw [hn, ite_eq_right (Finset.nonempty_iff_ne_empty.mp h)]
    omega

end Plane.DivisorBudget
