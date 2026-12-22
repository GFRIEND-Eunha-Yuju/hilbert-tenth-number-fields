import HilbertTenth.Foundations
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Basic

/-!
# Finite unions of classified affine loci

The executable inputs are a finite list of branch labels, a function returning
`none` (infinite) or `some s` (exactly `s`), and finitely many exceptional points.
Only the listed branches need certificates. Branches can overlap, labels can repeat,
and the exceptional points need not be disjoint from the branches.

The solution predicate and coverage proof are specifications, not algorithms for
finding a decomposition. No order, stream, or infinitude of the field is needed for
merging. To *compute* a list from a finset we allow any injective sorting key,
including first occurrence in a supplied surjective stream.
-/

namespace HilbertTenth.FiniteUnion

universe u v w

abbrev Point (K : Type u) := K × K
abbrev Answer (K : Type u) := Option (Finset (Point K))

variable {K : Type u} {ι : Type v}

/-- The predicate of `Theorem53Data.classify`, including the empty system. -/
def solutions [CommSemiring K] (system : List (PlaneEquation K)) : Set (Point K) :=
  {p | ∀ e ∈ system, e.eval p = 0}

@[simp] theorem mem_solutions [CommSemiring K] (system : List (PlaneEquation K)) (p : Point K) :
    p ∈ solutions system ↔ ∀ e ∈ system, e.eval p = 0 := Iff.rfl

/-- `none` never represents failure or an unknown result. -/
def Correct (Z : Set (Point K)) : Answer K → Prop
  | none => Z.Infinite
  | some s => (s : Set (Point K)) = Z

variable {Z W : Set (Point K)} {r t : Answer K}

theorem Correct.none_iff (h : Correct Z r) : r = none ↔ Z.Infinite := by
  cases r with
  | none => exact iff_of_true rfl h
  | some s =>
    change (s : Set (Point K)) = Z at h
    subst Z
    exact iff_of_false (by simp) s.finite_toSet.not_infinite

theorem Correct.some_iff (h : Correct Z r) (s : Finset (Point K)) :
    r = some s ↔ (s : Set (Point K)) = Z := by
  cases r with
  | none =>
    change Z.Infinite at h
    exact iff_of_false (by simp) (fun he => h (he ▸ s.finite_toSet))
  | some a =>
    change (a : Set (Point K)) = Z at h
    subst Z
    simp [eq_comm]

theorem Correct.mem_iff (h : Correct Z r) {s : Finset (Point K)} (hs : r = some s)
    (p : Point K) : p ∈ s ↔ p ∈ Z :=
  Set.ext_iff.mp ((h.some_iff s).mp hs) p

theorem Correct.finite_iff (h : Correct Z r) : Z.Finite ↔ ∃ s, r = some s := by
  rw [← Set.not_infinite, ← h.none_iff]
  cases r <;> simp

/-- The decision depends only on the tag, not on equality, enumeration or a witness. -/
def decideInfinite (a : {r : Answer K // Correct Z r}) : Decidable Z.Infinite :=
  decidable_of_iff (a.val.isNone = true) (Option.isNone_iff_eq_none.trans a.property.none_iff)

/-- The exact union, with the exceptional set kept even when there are no labels. -/
def locus (P : ι → Set (Point K)) (extra : Finset (Point K)) (ids : List ι) : Set (Point K) :=
  {p | p ∈ extra ∨ ∃ i ∈ ids, p ∈ P i}

/-- Both inclusions are required, but there is no global finiteness hypothesis. -/
def Covers (Z : Set (Point K)) (P : ι → Set (Point K)) (extra : Finset (Point K))
    (ids : List ι) : Prop := ∀ p, p ∈ Z ↔ p ∈ extra ∨ ∃ i ∈ ids, p ∈ P i

section Merge

variable [DecidableEq K]

/-- Binary union, with the infinite answer absorbing on either side. -/
def merge : Answer K → Answer K → Answer K
  | some s, some a => some (s ∪ a)
  | _, _ => none

theorem merge_correct (hr : Correct Z r) (ht : Correct W t) :
    Correct (Z ∪ W) (merge r t) := by
  cases r with
  | none => exact Set.Infinite.mono Set.subset_union_left hr
  | some s =>
    cases t with
    | none => exact Set.Infinite.mono Set.subset_union_right ht
    | some a =>
      change (s : Set (Point K)) = Z at hr
      change (a : Set (Point K)) = W at ht
      subst Z W
      exact Finset.coe_union s a

/-- Tail-recursive accumulation. A first infinite branch stops the scan. -/
def collect (solve : ι → Answer K) (extra : Finset (Point K)) : List ι → Answer K
  | [] => some extra
  | i :: ids => match merge (solve i) (some extra) with
    | none => none
    | some s => collect solve s ids

/-- Pure tag characterization, independent of any mathematical certificates. -/
theorem collect_eq_none_iff (solve : ι → Answer K) (extra : Finset (Point K)) (ids : List ι) :
    collect solve extra ids = none ↔ ∃ i ∈ ids, solve i = none := by
  induction ids generalizing extra with
  | nil => simp [collect]
  | cons i ids ih =>
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    cases h : solve i <;> simp [collect, h, merge, ih]

theorem collect_correct (P : ι → Set (Point K)) (solve : ι → Answer K)
    (extra : Finset (Point K)) (ids : List ι)
    (local_ok : ∀ i ∈ ids, Correct (P i) (solve i)) :
    Correct (locus P extra ids) (collect solve extra ids) := by
  induction ids generalizing extra with
  | nil =>
    change (extra : Set (Point K)) = locus P extra []
    ext p
    simp [locus]
  | cons i ids ih =>
    have step : Correct (P i ∪ ↑extra) (merge (solve i) (some extra)) :=
      merge_correct (local_ok i List.mem_cons_self) (show Correct ↑extra (some extra) from rfl)
    have split : locus P extra (i :: ids) =
        (P i ∪ ↑extra) ∪ {p | ∃ j ∈ ids, p ∈ P j} := by
      ext p
      simp only [locus, Set.mem_setOf_eq, Set.mem_union, Finset.mem_coe, List.mem_cons,
        or_and_right, exists_or, exists_eq_left]
      rw [or_assoc, or_left_comm]
    rw [split, collect]
    cases e : merge (solve i) (some extra) with
    | none =>
      rw [e] at step
      exact Set.Infinite.mono Set.subset_union_left step
    | some s =>
      rw [e] at step
      change (s : Set (Point K)) = P i ∪ ↑extra at step
      rw [← step]
      exact ih s (fun j hj => local_ok j (List.mem_cons_of_mem _ hj))

/-- Transport the computed answer across a pointwise cover, not an assumed classification. -/
theorem Covers.correct {P : ι → Set (Point K)} {solve : ι → Answer K}
    {extra : Finset (Point K)} {ids : List ι} (cover : Covers Z P extra ids)
    (local_ok : ∀ i ∈ ids, Correct (P i) (solve i)) : Correct Z (collect solve extra ids) := by
  have h : Z = locus P extra ids := Set.ext cover
  rw [h]
  exact collect_correct P solve extra ids local_ok

/-- A downstream witness search can start from a single infinite branch. -/
theorem Covers.infinite_iff {P : ι → Set (Point K)} {solve : ι → Answer K}
    {extra : Finset (Point K)} {ids : List ι} (cover : Covers Z P extra ids)
    (local_ok : ∀ i ∈ ids, Correct (P i) (solve i)) :
    Z.Infinite ↔ ∃ i ∈ ids, solve i = none :=
  (cover.correct local_ok).none_iff.symm.trans (collect_eq_none_iff solve extra ids)

/-- Inline so the compiler need not evaluate the specification-only polynomial system.
The runtime computation is exactly `collect solve extra ids`. -/
@[macro_inline] def classifySystem [CommSemiring K] (system : List (PlaneEquation K))
    (P : ι → Set (Point K)) (solve : ι → Answer K) (extra : Finset (Point K)) (ids : List ι)
    (cover : Covers (solutions system) P extra ids)
    (local_ok : ∀ i ∈ ids, Correct (P i) (solve i)) :
    {r : Answer K // Correct (solutions system) r} :=
  ⟨collect solve extra ids, cover.correct local_ok⟩

end Merge

/-- A proof of existence needs no effective ordering. `toList` is used only in this proof. -/
theorem Correct.exists_list (h : Correct Z r) {s : Finset (Point K)} (hs : r = some s) :
    ∃ xs : List (Point K), xs.Nodup ∧ FiniteListComplete (Point K) Z xs := by
  refine ⟨s.toList, s.nodup_toList, fun p => ?_⟩
  rw [← List.mem_iff_get, Finset.mem_toList]
  exact (h.mem_iff hs p).symm

section Listing

variable {A : Type w} [LinearOrder A]

/-- Sort using an arbitrary injective code; this is not an ordered-field assumption. -/
def listing (key : Point K ↪ A) (s : Finset (Point K)) : List (Point K) :=
  letI := LinearOrder.lift' key key.injective
  s.sort (· ≤ ·)

theorem listing_nodup (key : Point K ↪ A) (s : Finset (Point K)) : (listing key s).Nodup := by
  letI := LinearOrder.lift' key key.injective
  exact Finset.sort_nodup s (· ≤ ·)

@[simp] theorem mem_listing (key : Point K ↪ A) (s : Finset (Point K)) (p : Point K) :
    p ∈ listing key s ↔ p ∈ s := by
  letI := LinearOrder.lift' key key.injective
  exact Finset.mem_sort (· ≤ ·)

/-- The finite case gives exactly the indexed contract used by `ClassificationOutput.finite`. -/
theorem Correct.listing_complete (h : Correct Z r) (key : Point K ↪ A)
    {s : Finset (Point K)} (hs : r = some s) :
    FiniteListComplete (Point K) Z (listing key s) := by
  intro p
  rw [← List.mem_iff_get, mem_listing]
  exact (h.mem_iff hs p).symm

/-- Preserve the infinite tag; in particular, `some []` is distinct from `none`. -/
def enumerate (key : Point K ↪ A) (r : Answer K) : Option (List (Point K)) :=
  r.map (listing key)

theorem Correct.enumerate_spec (h : Correct Z r) (key : Point K ↪ A) :
    match enumerate key r with
    | none => Z.Infinite
    | some xs => xs.Nodup ∧ FiniteListComplete (Point K) Z xs := by
  cases r with
  | none => exact h
  | some s => exact ⟨listing_nodup key s, h.listing_complete key rfl⟩

theorem Correct.enumerate_none_iff (h : Correct Z r) (key : Point K ↪ A) :
    enumerate key r = none ↔ Z.Infinite := by
  rw [← h.none_iff]
  cases r <;> simp [enumerate]

theorem Correct.enumerate_some (h : Correct Z r) (key : Point K ↪ A)
    {xs : List (Point K)} (hx : enumerate key r = some xs) :
    xs.Nodup ∧ FiniteListComplete (Point K) Z xs := by
  have spec := h.enumerate_spec key
  rw [hx] at spec
  exact spec

end Listing

/-- First occurrence supplies an executable key even for streams with repetitions.
This optional adapter is independent of the system and its solution predicate. -/
def streamKey [DecidableEq K] (stream : ℕ → Point K) (hs : Function.Surjective stream) :
    Point K ↪ ℕ :=
  ⟨fun p => Nat.find (hs p), Function.LeftInverse.injective
    (g := stream) (fun p => Nat.find_spec (hs p))⟩

@[simp] theorem stream_streamKey [DecidableEq K] (stream : ℕ → Point K)
    (hs : Function.Surjective stream) (p : Point K) : stream (streamKey stream hs p) = p :=
  Nat.find_spec (hs p)

end HilbertTenth.FiniteUnion
