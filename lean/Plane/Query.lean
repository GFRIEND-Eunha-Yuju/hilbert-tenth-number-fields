import Plane.Avoid
import Plane.Clear
import Plane.Reduction
import Plane.Degree

/-! # An integer query from a finite algebraic certificate

The hypotheses below specify the supplied factor data precisely.  No list of
points on the discarded high-genus locus is required.  This file does not
compute a factorisation or a normalisation. -/
namespace Plane.Query
open Plane.Delete Plane.Clear MvPolynomial
variable {ι : Type*}

/-- The two-variable integer polynomial used for the single query. -/
noncomputable def transform (t : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ)
    (S : ι → Finset ℚ) (c : ι → ℚ) : MvPolynomial (Fin 2) ℤ :=
  clearDenoms (∏ i ∈ t, cut (f i) (S i) (c i))

/-- A finite residual locus, retained factors and checked exceptional abscissae. -/
theorem integer_query (F : MvPolynomial (Fin 2) ℤ) (K : Set (ℚ × ℚ)) (t : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℚ) (S : ι → Finset ℚ) (c : ι → ℚ)
    (hK : K.Finite) (hZ : intPoints F = K ∪ ⋃ i ∈ t, points (f i))
    (hcover : ∀ i ∈ t, (points (f i)).Finite → ∀ p ∈ points (f i), p.1 ∈ S i)
    (havoid : ∀ i ∈ t, ∀ s ∈ S i, eval ![s, c i] (f i) ≠ 0)
    (hd : ∑ i ∈ t, (f i).totalDegree ≤ F.totalDegree)
    (hS : ∀ i ∈ t, (S i).card ≤ Nat.choose ((f i).totalDegree - 1) 2 + 15) :
    ((intPoints F).Infinite ↔ (intPoints (transform t f S c)).Nonempty) ∧
    ((intPoints (transform t f S c)).Nonempty ↔ (intPoints (transform t f S c)).Infinite) ∧
    (transform t f S c).totalDegree ≤ F.totalDegree * (16 + Nat.choose (F.totalDegree - 1) 2) := by
  have hmap : points (MvPolynomial.map (Int.castRingHom ℚ) F) = intPoints F := by
    ext p
    simp only [points, intPoints, Set.mem_ofPred_eq, eval_map]
  have hf := fun i (hi : i ∈ t) ↦ Plane.Avoid.finite_removed (f i) (S i)
    (fun s hs ↦ ⟨c i, havoid i hi s hs⟩)
  have h := Plane.Reduction.one_query _ K t f S c hK (hmap.trans hZ) hf hcover havoid
  rw [hmap] at h
  simp only [transform, intPoints_clearDenoms, totalDegree_clearDenoms]
  exact ⟨h.1, h.2.1, Plane.Degree.totalDegree_prod_cut_le_of_sum_le t f S c _ hd hS⟩

/-- Nonzero specialisations suffice, without supplying the avoiding ordinates. -/
theorem exists_integer_query (F : MvPolynomial (Fin 2) ℤ) (K : Set (ℚ × ℚ)) (t : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℚ) (S : ι → Finset ℚ)
    (hK : K.Finite) (hZ : intPoints F = K ∪ ⋃ i ∈ t, points (f i))
    (hcover : ∀ i ∈ t, (points (f i)).Finite → ∀ p ∈ points (f i), p.1 ∈ S i)
    (hnz : ∀ i ∈ t, ∀ s ∈ S i, ∃ y : ℚ, eval ![s, y] (f i) ≠ 0)
    (hd : ∑ i ∈ t, (f i).totalDegree ≤ F.totalDegree)
    (hS : ∀ i ∈ t, (S i).card ≤ Nat.choose ((f i).totalDegree - 1) 2 + 15) :
    ∃ T : MvPolynomial (Fin 2) ℤ, ((intPoints F).Infinite ↔ (intPoints T).Nonempty) ∧
      ((intPoints T).Nonempty ↔ (intPoints T).Infinite) ∧
      T.totalDegree ≤ F.totalDegree * (16 + Nat.choose (F.totalDegree - 1) 2) := by
  classical
  have hex : ∀ i, ∃ c : ℚ, i ∈ t → ∀ s ∈ S i, eval ![s, c] (f i) ≠ 0 := by
    intro i
    by_cases hi : i ∈ t
    · obtain ⟨c, hc⟩ := Plane.Avoid.exists_avoid (f i) (S i) (hnz i hi)
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice hex
  exact ⟨transform t f S c, integer_query F K t f S c hK hZ hcover hc hd hS⟩

end Plane.Query
