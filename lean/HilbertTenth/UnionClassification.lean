import HilbertTenth.Foundations
import HilbertTenth.FiniteUnion
import HilbertTenth.InfiniteWitness

/-!
# From local branch classifications to a full plane classification

One surjection onto the **ambient plane** suffices. In the finite case its first
occurrence indices order the merged finset. In the infinite case the global point
test, not a test for the first infinite branch, recovers the witness and describes
all solutions, including those contributed only by other branches or exceptions.
-/

namespace HilbertTenth.UnionClassification

open FiniteUnion (Point Answer Correct Covers solutions collect collect_eq_none_iff
  streamKey listing listing_nodup)

universe u v

/-- Guarantees beyond the soundness and completeness built into `ClassificationOutput`. -/
def NodupOrFirst {α : Type u} {Sol : α → Prop} (stream : ℕ → α) :
    ClassificationOutput α Sol → Prop
  | .finite xs _ => xs.Nodup
  | .infinite _ w _ => ∃ n, stream n = w ∧ ∀ j < n, ¬ Sol (stream j)

variable {K : Type u} {ι : Type v} [DecidableEq K]

section Union

variable {Z : Set (Point K)} [decideZ : DecidablePred Z]
  (stream : ℕ → Point K) (onto : Function.Surjective stream)
  (P : ι → Set (Point K)) (solve : ι → Answer K) (extra : Finset (Point K)) (ids : List ι)
  (cover : Covers Z P extra ids) (local_ok : ∀ i ∈ ids, Correct (P i) (solve i))

/-- Merge only the listed branches. Neither a decision about the union nor a seed
solution is an input. The finite arm never tests points for membership in `Z`. -/
def classify : ClassificationOutput (Point K) Z :=
  match tag : collect solve extra ids with
  | some s => .finite (listing (streamKey stream onto) s)
      ((cover.correct local_ok).listing_complete _ tag)
  | none => InfiniteWitness.classify stream onto Z ((cover.correct local_ok).none_iff.mp tag)

/-- The actual finite output, including when the merged finset is empty. -/
theorem classify_eq_finite {s : Finset (Point K)} (hs : collect solve extra ids = some s) :
    classify stream onto P solve extra ids cover local_ok =
      .finite (listing (streamKey stream onto) s)
        ((cover.correct local_ok).listing_complete _ hs) := by
  unfold classify
  split
  · next t ht =>
      obtain rfl := Option.some.inj (ht.symm.trans hs)
      rfl
  · next ht => cases ht.symm.trans hs

/-- A single listed infinite branch triggers search over the entire covered locus. -/
theorem classify_eq_infinite (branch : ∃ i ∈ ids, solve i = none) :
    classify stream onto P solve extra ids cover local_ok =
      InfiniteWitness.classify stream onto Z ((cover.infinite_iff local_ok).mpr branch) := by
  have hn := (collect_eq_none_iff solve extra ids).mpr branch
  unfold classify
  split
  · next _ ht => cases ht.symm.trans hn
  · rfl

theorem classify_spec : NodupOrFirst stream (classify stream onto P solve extra ids cover local_ok) := by
  cases tag : collect solve extra ids with
  | some s =>
    rw [classify_eq_finite stream onto P solve extra ids cover local_ok tag]
    exact listing_nodup _ s
  | none =>
    rw [classify_eq_infinite stream onto P solve extra ids cover local_ok
      ((collect_eq_none_iff solve extra ids).mp tag)]
    have inf := (cover.correct local_ok).none_iff.mp tag
    exact ⟨InfiniteWitness.firstIndex stream onto Z inf, rfl, fun j hj hjZ =>
      (Nat.not_le_of_gt hj) (InfiniteWitness.firstIndex_le stream onto Z inf hjZ)⟩

end Union

section System

variable [CommSemiring K] (system : List (PlaneEquation K))
  (stream : ℕ → Point K) (onto : Function.Surjective stream)
  (test : Point K → Bool) (test_ok : ∀ p, test p = true ↔ ∀ e ∈ system, e.eval p = 0)
  (P : ι → Set (Point K)) (solve : ι → Answer K) (extra : Finset (Point K)) (ids : List ι)
  (cover : Covers (solutions system) P extra ids)
  (local_ok : ∀ i ∈ ids, Correct (P i) (solve i))

/-- The output type of `Theorem53Data.classify`. Inline so that the semantic
polynomials are not evaluated at runtime: the caller supplies an executable test. -/
@[macro_inline] def classifySystem :
    ClassificationOutput (K × K) (fun p => ∀ e ∈ system, e.eval p = 0) :=
  classify (Z := solutions system)
    (decideZ := fun p => decidable_of_iff (test p = true) (test_ok p))
    stream onto P solve extra ids cover local_ok

theorem classifySystem_spec :
    NodupOrFirst stream
      (classifySystem system stream onto test test_ok P solve extra ids cover local_ok) :=
  classify_spec (Z := solutions system)
    (decideZ := fun p => decidable_of_iff (test p = true) (test_ok p))
    stream onto P solve extra ids cover local_ok

end System
end HilbertTenth.UnionClassification
