import Plane.Choice
import Plane.Query
import Plane.Oracle

/-! # One integer query, from a common avoiding ordinate to a certified classification

The finite table `A i` covers branch `i` in the finite case. `E` covers the
remaining locus `K`. No decidability assumption about infinitude occurs here.
The transform refers to the mathematical polynomial, not an implementation of
normalisation or of the construction of these tables. -/
namespace Plane.Integrated
open MvPolynomial Plane.Clear Plane.Delete Plane.Classify
variable {ι : Type*}

def xs (A : ι → Finset Point) (i : ι) := (A i).image Prod.fst

theorem classify (F : MvPolynomial (Fin 2) ℤ) (K : Set Point) (t : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℚ) (A : ι → Finset Point) (E : Finset Point)
    (hK : K ⊆ (E : Set Point)) (hZ : intPoints F = K ∪ ⋃ i ∈ t, points (f i))
    (hA : ∀ i ∈ t, (points (f i)).Finite → points (f i) ⊆ (A i : Set Point))
    (hn : ∀ i ∈ t, ∀ s ∈ xs A i, Avoid.vertical (f i) s ≠ 0)
    (hd : ∑ i ∈ t, (f i).totalDegree ≤ F.totalDegree)
    (hS : ∀ i ∈ t, (xs A i).card ≤ Nat.choose ((f i).totalDegree - 1) 2 + 15) :
    let d := fun i ↦ (f i).totalDegree
    let m := Choice.selectNat t f (xs A) d hn (fun _ _ ↦ le_rfl)
    let G := Query.transform t f (xs A) (fun _ ↦ m)
    m ≤ Choice.bound t (xs A) d ∧
    G.totalDegree ≤ F.totalDegree * (16 + Nat.choose (F.totalDegree - 1) 2) ∧
    ((intPoints F).Infinite ↔ (intPoints G).Nonempty) ∧
    ((intPoints G).Nonempty ↔ (intPoints G).Infinite) ∧
    ∀ ask : Oracle.Poly ℤ → Bool, (ask G = true ↔ (intPoints G).Nonempty) →
      Oracle.Spec (intPoints F) (Oracle.run (Int.castRingHom ℚ) ask F G (E ∪ t.biUnion A)) := by
  intro d m G
  have hc := Choice.select_spec t f (xs A) d hn (fun _ _ ↦ le_rfl)
  have hq := Query.integer_query F K t f (xs A) (fun _ ↦ m) (E.finite_toSet.subset hK) hZ
    (fun i hi hfin _ hp ↦ Finset.mem_image_of_mem _ (hA i hi hfin hp)) hc.2 hd hS
  refine ⟨hc.1, hq.2.2, hq.1, hq.2.1, fun ask reply ↦ ?_⟩
  refine Oracle.run_spec (Int.castRingHom ℚ) ask F G _ hq.1 reply ?_
  intro hf p hp
  change (intPoints F).Finite at hf
  change p ∈ intPoints F at hp
  rw [hZ] at hp hf
  apply Finset.mem_union.mpr
  rcases hp with hp | hp
  · exact Or.inl (hK hp)
  · obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.mp hp
    have hfi : (points (f i)).Finite := hf.subset fun _ h ↦
      Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, h⟩)
    exact Or.inr (Finset.mem_biUnion.mpr ⟨i, hi, hA i hi hfi hpi⟩)

end Plane.Integrated
