import Plane.TorsionCard
import Plane.Branches
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-! # From rational fibre lists to a torsion table and a rank-zero branch

`X` is the type of all rational points upstairs, possibly empty. `Tables.merge`
uses only the supplied finite lists. It does not enumerate `X` or compute with the
noncomputable table in `TorsionCard`. The upstream input certifies each listed
fibre separately; it does not assert correctness or a size bound for the union.
-/

namespace Plane.FiberCount

variable {G X : Type*} [AddCommGroup G] {φ : X → G}

/-- Entries outside `targets` are irrelevant. The exact target criterion includes zero. -/
structure Tables (φ : X → G) where
  targets : Finset G
  fiber : G → Finset X
  target_iff : ∀ a, a ∈ targets ↔ a ∈ AddCommGroup.torsion G
  fiber_iff : ∀ a ∈ targets, ∀ P, P ∈ fiber a ↔ φ P = a

namespace Tables

variable (L : Tables φ)

theorem targets_eq : (L.targets : Set G) = (AddCommGroup.torsion G : Set G) :=
  Set.ext L.target_iff

include L in
theorem finite_torsion : (AddCommGroup.torsion G : Set G).Finite :=
  L.targets_eq ▸ L.targets.finite_toSet

/-- A point cannot occur in the lists for two different target points. -/
theorem pairwise : (L.targets : Set G).PairwiseDisjoint L.fiber := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro P hPa hPb
  exact hab (((L.fiber_iff a ha P).mp hPa).symm.trans ((L.fiber_iff b hb P).mp hPb))

variable [DecidableEq X]

/-- Operational table: a finite union of the supplied rational fibres. -/
def merge : Finset X := L.targets.biUnion L.fiber

@[simp] theorem mem_merge (P : X) : P ∈ L.merge ↔ φ P ∈ AddCommGroup.torsion G := by
  rw [merge, Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, hP⟩
    rw [(L.fiber_iff a ha P).mp hP]
    exact (L.target_iff a).mp ha
  · intro h
    have ha := (L.target_iff (φ P)).mpr h
    exact ⟨φ P, ha, (L.fiber_iff _ ha P).mpr rfl⟩

theorem merge_eq_B : (L.merge : Set X) = Torsion.B φ := Set.ext L.mem_merge

/-- The raw sum before deduplication is already the exact number of points. -/
theorem card_merge : L.merge.card = ∑ a ∈ L.targets, (L.fiber a).card :=
  Finset.card_biUnion L.pairwise

section Count

variable [AddAction G X] {m : ℕ} (hm : 0 < m)
  (hφ : ∀ (T : G) (P : X), φ (T +ᵥ P) = φ P + m • T)
  (horbit : ∀ P : X, Function.Bijective fun T : G => T +ᵥ P)

theorem merge_eq_table : L.merge = TorsionCard.table hm hφ horbit L.finite_torsion := by
  ext P
  rw [mem_merge, TorsionCard.mem_table]

include hm hφ horbit in
/-- This is a bound for the entire union, not a separate bound for each target. -/
theorem card_merge_le_targets : L.merge.card ≤ L.targets.card := by
  rw [L.merge_eq_table hm hφ horbit, ← Set.ncard_coe_finset L.targets, L.targets_eq]
  exact TorsionCard.card_table_le_torsion hm hφ horbit L.finite_torsion

include hm hφ horbit in
theorem card_merge_le_sixteen (h16 : L.targets.card ≤ 16) : L.merge.card ≤ 16 :=
  (L.card_merge_le_targets hm hφ horbit).trans h16

include hm hφ horbit in
theorem sum_fibers_le_sixteen (h16 : L.targets.card ≤ 16) :
    (∑ a ∈ L.targets, (L.fiber a).card) ≤ 16 := by
  rw [← L.card_merge]
  exact L.card_merge_le_sixteen hm hφ horbit h16

include hm hφ horbit in
/-- The budget for the actual affine projection, including singular abscissae. -/
theorem card_abscissae_le (singular : Finset (ℚ × ℚ)) (E : Finset X)
    (push : X → ℚ × ℚ) (d : ℕ) (hs : singular.card + 1 ≤ Nat.choose (d - 1) 2)
    (h16 : L.targets.card ≤ 16) :
    (BadCount.abscissae singular (BadCount.project L.merge E push)).card ≤
      Nat.choose (d - 1) 2 + 15 := by
  rw [L.merge_eq_table hm hφ horbit]
  apply TorsionCard.card_abscissae_le_query hm hφ horbit L.finite_torsion singular E push d hs
  rwa [← L.targets_eq, Set.ncard_coe_finset]

end Count

section RankZero

variable [AddGroup.FG G] (hr : Module.finrank ℤ G = 0)

include hr in
/-- Rank zero makes every target torsion. No point, action, or bound on torsion is needed. -/
theorem merge_eq_univ_of_rank_zero : (L.merge : Set X) = Set.univ := by
  let _ : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let _ : Finite G := Module.finite_of_fg_torsion G
    ((Module.finrank_eq_zero_iff_isTorsion (R := ℤ) (M := G)).mp hr)
  apply Set.eq_univ_of_forall
  intro P
  exact (L.mem_merge P).mpr ((AddCommGroup.mem_torsion G _).mpr (isOfFinAddOrder_of_finite _))

variable {A : Set Classify.Point} (chart : Smooth.Chart (Set.univ : Set X) A)

/-- Feed the computed table, not a chosen enumeration of a finite type, to `Branches`. -/
def rankZeroBranch (chart : Smooth.Chart (Set.univ : Set X) A)
    (hr : Module.finrank ℤ G = 0) : Branches.Branch where
  Model := X
  eqDec := inferInstance
  C := Set.univ
  A := A
  chart := chart
  input := some L.merge
  sound := L.merge_eq_univ_of_rank_zero hr

/-- Removing the exceptional points and restoring the singular list is exactly `fill`. -/
theorem rankZeroBranch_solve : (L.rankZeroBranch chart hr).solve = some (chart.fill L.merge) := rfl

include hr in
theorem rankZeroBranch_correct : Classify.Correct A (some (chart.fill L.merge)) := by
  exact (L.rankZeroBranch chart hr).correct

end RankZero
end Tables
end Plane.FiberCount
