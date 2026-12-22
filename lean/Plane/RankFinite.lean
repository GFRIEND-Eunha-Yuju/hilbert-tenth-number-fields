import Plane.FiberCount

/-! # Rank, complete fibre lists and classification of a possibly empty genus-one model

`X` encodes all rational points upstairs. Orbit bijectivity is conditional on a point,
not an assumption that one exists. The algorithm branches on a supplied natural number,
not on `Module.finrank`. Only the zero branch needs torsion fibres; only the positive
branch needs a certified existence test. Neither branch chooses a base point.
-/

namespace Plane.RankFinite

open FiberCount

variable {G X : Type*} [AddCommGroup G] [AddGroup.FG G]

/-- Finite generation is essential: zero finrank alone need not imply finiteness. -/
theorem rank_zero_iff_finite (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    Module.finrank ℤ G = 0 ↔ Finite G := by
  let _ : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  rw [Module.finrank_eq_zero_iff_isTorsion]
  exact ⟨Module.finite_of_fg_torsion G,
    fun _ => AddMonoid.isTorsion_iff_isTorsion_int.mp is_add_torsion_of_finite⟩

theorem rank_pos_iff_infinite (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    0 < Module.finrank ℤ G ↔ Infinite G := by
  rw [Nat.pos_iff_ne_zero, ne_eq, rank_zero_iff_finite, not_finite_iff_infinite]

section Orbit

variable [AddAction G X] (horbit : ∀ P : X, Function.Bijective fun T : G => T +ᵥ P)
include horbit

/-- Empty models are finite even when the acting group has positive rank. -/
theorem finite_iff : Finite X ↔ IsEmpty X ∨ Module.finrank ℤ G = 0 := by
  rw [rank_zero_iff_finite]
  rcases isEmpty_or_nonempty X with h | hx
  · exact iff_of_true inferInstance (.inl h)
  · obtain ⟨P⟩ := hx
    constructor
    · intro _
      exact .inr (Finite.of_injective _ (horbit P).injective)
    · rintro (he | hf)
      · exact (he.false P).elim
      · exact Finite.of_surjective _ (horbit P).surjective

theorem infinite_iff : Infinite X ↔ Nonempty X ∧ 0 < Module.finrank ℤ G := by
  rw [← not_finite_iff_infinite, finite_iff horbit, not_or, not_isEmpty_iff,
    Nat.pos_iff_ne_zero]

theorem infinite_of_pos_of_nonempty (hr : 0 < Module.finrank ℤ G) (hx : Nonempty X) :
    Infinite X :=
  (infinite_iff horbit).mpr ⟨hx, hr⟩

omit [AddGroup.FG G] in
/-- An exact finite torsion-fibre table captures the entire model precisely in the
finite case. No compatibility of `φ` with the action is needed for this criterion. -/
theorem merge_complete_iff_finite [DecidableEq X] {φ : X → G} (L : Tables φ) :
    (L.merge : Set X) = Set.univ ↔ Finite X := by
  constructor
  · intro h
    exact Set.finite_univ_iff.mp (h ▸ L.merge.finite_toSet : (Set.univ : Set X).Finite)
  · intro _
    exact L.merge_eq_B.trans (Torsion.B_eq_univ_of_finite horbit φ)

end Orbit

variable [DecidableEq X] {φ : X → G} {A : Set Classify.Point}

/-- A sorted, duplicate-free affine list at rank zero, without any existence oracle. -/
def zeroList (chart : Smooth.Chart (Set.univ : Set X) A) (L : Tables φ) :
    List Classify.Point :=
  Classify.listing (chart.fill L.merge)

theorem zeroList_spec (chart : Smooth.Chart (Set.univ : Set X) A) (L : Tables φ)
    (hr : Module.finrank ℤ G = 0) :
    (zeroList chart L).Nodup ∧ ∀ p, p ∈ zeroList chart L ↔ p ∈ A :=
  (L.rankZeroBranch_correct hr chart).enumerate_spec

/-- Operational inputs are branch-local. The positive test has the return type of
`DescentBridge.solve`; a negative test must certify absence, not just search failure. -/
def upstairs (r : ℕ) (fibres : r = 0 → Tables φ)
    (test : 0 < r → {b : Bool // b = true ↔ Nonempty X}) : Option (Finset X) :=
  if h : r = 0 then some (fibres h).merge
  else if (test (Nat.pos_of_ne_zero h)).val then none else some ∅

variable [AddAction G X] (horbit : ∀ P : X, Function.Bijective fun T : G => T +ᵥ P)
  (r : ℕ) (hr : r = Module.finrank ℤ G) (fibres : r = 0 → Tables φ)
  (test : 0 < r → {b : Bool // b = true ↔ Nonempty X})

include horbit hr in
theorem upstairs_exact : Smooth.Exact Set.univ (upstairs r fibres test) := by
  unfold upstairs
  split
  · next h => exact (fibres h).merge_eq_univ_of_rank_zero (hr.symm.trans h)
  · next h =>
      have hp := Nat.pos_of_ne_zero h
      have ht := (test hp).property
      split
      · next hb =>
          exact Set.infinite_univ_iff.mpr
            (infinite_of_pos_of_nonempty horbit (hr ▸ hp) (ht.mp hb))
      · next hb =>
          change (↑(∅ : Finset X) : Set X) = Set.univ
          rw [Finset.coe_empty, eq_comm, Set.univ_eq_empty_iff, ← not_nonempty_iff]
          exact mt ht.mpr hb

/-- Package the rank split as an input to heterogeneous affine unions. -/
def branch (chart : Smooth.Chart (Set.univ : Set X) A)
    (horbit : ∀ P : X, Function.Bijective fun T : G => T +ᵥ P)
    (r : ℕ) (hr : r = Module.finrank ℤ G) (fibres : r = 0 → Tables φ)
    (test : 0 < r → {b : Bool // b = true ↔ Nonempty X}) : Branches.Branch where
  Model := X
  eqDec := inferInstance
  C := Set.univ
  A := A
  chart := chart
  input := upstairs r fibres test
  sound := upstairs_exact horbit r hr fibres test

/-- On an empty upstairs model the affine output still contains the singular table. -/
def classify (chart : Smooth.Chart (Set.univ : Set X) A)
    (horbit : ∀ P : X, Function.Bijective fun T : G => T +ᵥ P)
    (r : ℕ) (hr : r = Module.finrank ℤ G) (fibres : r = 0 → Tables φ)
    (test : 0 < r → {b : Bool // b = true ↔ Nonempty X}) :
    {a : Classify.Answer // Classify.Correct A a} :=
  let b := branch chart horbit r hr fibres test
  ⟨b.solve, b.correct⟩

theorem classify_none_iff (chart : Smooth.Chart (Set.univ : Set X) A) :
    (classify chart horbit r hr fibres test).val = none ↔ Nonempty X ∧ 0 < r := by
  rw [(classify chart horbit r hr fibres test).property.none_iff, chart.infinite_iff,
    Set.infinite_univ_iff, infinite_iff horbit, hr]

end Plane.RankFinite
