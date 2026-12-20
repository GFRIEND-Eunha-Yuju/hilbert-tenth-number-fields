import Plane.Delete
import Mathlib.Data.Set.Finite.Lattice

/-! # A single solvability query for infinitude of a rational plane locus

The input is a finite exceptional set and a finite family of loci, not necessarily disjoint.
The data certify only finiteness of discarded fibres, coverage in the finite case and
nonvanishing at the chosen ordinates. No arithmetic oracle or classification is used here.
-/
namespace Plane.Reduction
open Plane.Delete MvPolynomial

variable {ι : Type*}

/-- Finitely many individually finite fibres together remove only finitely many points. -/
theorem finite_removed (P : Set (ℚ × ℚ)) (S : Finset ℚ)
    (hf : ∀ s ∈ S, {p ∈ P | p.1 = s}.Finite) :
    {p ∈ P | p.1 ∈ S}.Finite := by
  have hu : (⋃ s ∈ S, {p ∈ P | p.1 = s}).Finite :=
    S.finite_toSet.biUnion (t := fun s ↦ {p ∈ P | p.1 = s}) hf
  exact hu.subset fun p hp ↦ Set.mem_iUnion₂.mpr ⟨p.1, hp.2, hp.1, rfl⟩

/-- An infinite locus survives finite deletion; a surviving point rules out finiteness. -/
theorem factor_iff (f : MvPolynomial (Fin 2) ℚ) (S : Finset ℚ) (c : ℚ)
    (hfin : {p ∈ points f | p.1 ∈ S}.Finite)
    (hcover : (points f).Finite → ∀ p ∈ points f, p.1 ∈ S)
    (havoid : ∀ s ∈ S, eval ![s, c] f ≠ 0) :
    ((points f).Infinite ↔ (points (cut f S c)).Nonempty) ∧
      ((points (cut f S c)).Nonempty ↔ (points (cut f S c)).Infinite) := by
  have survives : (points f).Infinite → (points (cut f S c)).Infinite := by
    intro hinf
    apply (cut_infinite_iff f S c havoid).mpr
    apply (hinf.sdiff hfin).mono
    intro p hp
    exact ⟨hp.1, fun hs ↦ hp.2 ⟨hp.1, hs⟩⟩
  have detects : (points (cut f S c)).Nonempty → (points f).Infinite := by
    intro hex hfinite
    obtain ⟨p, hp, hs⟩ := (cut_nonempty_iff f S c havoid).mp hex
    exact hs (hcover hfinite p hp)
  exact ⟨⟨fun h ↦ (survives h).nonempty, detects⟩,
    ⟨fun h ↦ survives (detects h), fun h ↦ h.nonempty⟩⟩

/-- An arbitrary finite exceptional set cannot affect infinitude of a finite union. -/
theorem infinite_union_iff (K : Set (ℚ × ℚ)) (t : Finset ι) (P : ι → Set (ℚ × ℚ))
    (hK : K.Finite) :
    (K ∪ ⋃ i ∈ t, P i).Infinite ↔ ∃ i ∈ t, (P i).Infinite := by
  constructor
  · intro hinf
    by_contra hn
    apply hinf
    apply hK.union
    apply t.finite_toSet.biUnion (t := P)
    intro i hi
    by_contra h
    exact hn ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact h.mono fun p hp ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, hp⟩)

/-- One polynomial query. Each factor may use its own deletion set and ordinate.
The three projections give the reduction, the promise equivalence and the dichotomy. -/
theorem one_query (F : MvPolynomial (Fin 2) ℚ) (K : Set (ℚ × ℚ)) (t : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℚ) (S : ι → Finset ℚ) (c : ι → ℚ)
    (hK : K.Finite) (hZ : points F = K ∪ ⋃ i ∈ t, points (f i))
    (hfin : ∀ i ∈ t, {p ∈ points (f i) | p.1 ∈ S i}.Finite)
    (hcover : ∀ i ∈ t, (points (f i)).Finite → ∀ p ∈ points (f i), p.1 ∈ S i)
    (havoid : ∀ i ∈ t, ∀ s ∈ S i, eval ![s, c i] (f i) ≠ 0) :
    ((points F).Infinite ↔ (points (∏ i ∈ t, cut (f i) (S i) (c i))).Nonempty) ∧
    ((points (∏ i ∈ t, cut (f i) (S i) (c i))).Nonempty ↔
      (points (∏ i ∈ t, cut (f i) (S i) (c i))).Infinite) ∧
    (points (∏ i ∈ t, cut (f i) (S i) (c i)) = ∅ ∨
      (points (∏ i ∈ t, cut (f i) (S i) (c i))).Infinite) := by
  let g := fun i ↦ cut (f i) (S i) (c i)
  have local_iff := fun i (hi : i ∈ t) ↦
    factor_iff (f i) (S i) (c i) (hfin i hi) (hcover i hi) (havoid i hi)
  have detects : (points F).Infinite ↔ (points (∏ i ∈ t, g i)).Nonempty := by
    rw [hZ, infinite_union_iff K t (fun i ↦ points (f i)) hK, prod_nonempty_iff]
    exact exists_congr fun i ↦ and_congr_right fun hi ↦ (local_iff i hi).1
  have grows : (points (∏ i ∈ t, g i)).Nonempty → (points (∏ i ∈ t, g i)).Infinite := by
    intro hex
    obtain ⟨i, hi, hp⟩ := (prod_nonempty_iff t g).mp hex
    have hinf := (local_iff i hi).2.mp hp
    exact hinf.mono fun p h ↦ (mem_prod_iff t g p).mpr ⟨i, hi, h⟩
  refine ⟨detects, ⟨grows, fun h ↦ h.nonempty⟩, ?_⟩
  exact (points (∏ i ∈ t, g i)).eq_empty_or_nonempty.imp_right grows

/-- Common `S` and `c`, with finiteness certified separately on each vertical fibre. -/
theorem one_query_common (F : MvPolynomial (Fin 2) ℚ) (K : Set (ℚ × ℚ)) (t : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℚ) (S : Finset ℚ) (c : ℚ)
    (hK : K.Finite) (hZ : points F = K ∪ ⋃ i ∈ t, points (f i))
    (hf : ∀ i ∈ t, ∀ s ∈ S, {p ∈ points (f i) | p.1 = s}.Finite)
    (hcover : ∀ i ∈ t, (points (f i)).Finite → ∀ p ∈ points (f i), p.1 ∈ S)
    (havoid : ∀ i ∈ t, ∀ s ∈ S, eval ![s, c] (f i) ≠ 0) :
    ((points F).Infinite ↔ (points (∏ i ∈ t, cut (f i) S c)).Nonempty) ∧
    ((points (∏ i ∈ t, cut (f i) S c)).Nonempty ↔
      (points (∏ i ∈ t, cut (f i) S c)).Infinite) ∧
    (points (∏ i ∈ t, cut (f i) S c) = ∅ ∨ (points (∏ i ∈ t, cut (f i) S c)).Infinite) :=
  one_query F K t f (fun _ ↦ S) (fun _ ↦ c) hK hZ
    (fun i hi ↦ finite_removed _ S (hf i hi)) hcover havoid

end Plane.Reduction
