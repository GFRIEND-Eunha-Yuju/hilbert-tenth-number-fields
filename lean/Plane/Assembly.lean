import Plane.Factor
import Plane.TotalDegree
import Plane.High
import Plane.Integrated

/-! # Classification from a checked factorisation and per-component certificates

The omitted components split into those with a finite exceptional table and those
with logarithmic bounds. No equality describing the zero set of the input, degree
budget or global bound for its coordinates is assumed. For retained factors we
need the local candidate, specialisation and cardinality certificates. -/
namespace Plane.Assembly
open MvPolynomial Plane.Clear Plane.Delete Plane.Classify Plane.Integrated
variable {ι : Type*} [DecidableEq ι]

def rest (f : ι → MvPolynomial (Fin 2) ℚ) (E : ι → Finset Point)
    (h : ι → Bool) (a b m : ι → ℕ) (i : ι) : Finset Point :=
  if h i then Box.search (f i) (a i) (b i) (m i) else E i

theorem classify (F : MvPolynomial (Fin 2) ℤ) (u t : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℚ) (e : ι → ℕ) (c : ℚ)
    (A E : ι → Finset Point) (h : ι → Bool) (a b m : ι → ℕ)
    (hF : F ≠ 0) (hc : c ≠ 0) (he : ∀ i ∈ u, 0 < e i) (ht : t ⊆ u)
    (hfac : MvPolynomial.map (Int.castRingHom ℚ) F = C c * ∏ i ∈ u, f i ^ e i)
    (hx : ∀ i ∈ u \ t, h i = false → points (f i) ⊆ (E i : Set Point))
    (hm : ∀ i ∈ u \ t, h i = true → 0 < m i)
    (hlog : ∀ i ∈ u \ t, h i = true → ∀ x y : ℚ, eval ![x, y] (f i) = 0 →
      max (Height.logHeight x) (Height.logHeight y) ≤
        (a i : ℝ) * (1 + Real.log (m i : ℝ)) + (b i : ℝ))
    (hA : ∀ i ∈ t, (points (f i)).Finite → points (f i) ⊆ (A i : Set Point))
    (hn : ∀ i ∈ t, ∀ s ∈ xs A i, Avoid.vertical (f i) s ≠ 0)
    (hS : ∀ i ∈ t, (xs A i).card ≤ Nat.choose ((f i).totalDegree - 1) 2 + 15) :
    let d := fun i ↦ (f i).totalDegree
    let k := Choice.selectNat t f (xs A) d hn (fun _ _ ↦ le_rfl)
    let G := Query.transform t f (xs A) (fun _ ↦ k)
    let R := (u \ t).biUnion (rest f E h a b m)
    k ≤ Choice.bound t (xs A) d ∧
    G.totalDegree ≤ F.totalDegree * (16 + Nat.choose (F.totalDegree - 1) 2) ∧
    ((intPoints F).Infinite ↔ (intPoints G).Nonempty) ∧
    ((intPoints G).Nonempty ↔ (intPoints G).Infinite) ∧
    ∀ ask : Oracle.Poly ℤ → Bool, (ask G = true ↔ (intPoints G).Nonempty) →
      Oracle.Spec (intPoints F) (Oracle.run (Int.castRingHom ℚ) ask F G (R ∪ t.biUnion A)) := by
  have hs : ∀ i ∈ u \ t, points (f i) ⊆ (rest f E h a b m i : Set Point) := by
    intro i hi
    cases hh : h i with
    | false => simpa only [rest, hh, Bool.false_eq_true, ↓reduceIte] using hx i hi hh
    | true =>
      have heq := High.search_eq_rationalZeros (f i) (a i) (b i) (m i) (hm i hi hh) (hlog i hi hh)
      simp only [rest, hh, ↓reduceIte]
      exact heq.symm.subset
  have hz := Factor.query_cover F u t f e c hc he hfac ht
    (fun i hi ↦ (rest f E h a b m i).finite_toSet.subset (hs i hi))
  have hd := TotalDegree.sum_totalDegree_le_of_rat_factorization F u t f e c hF he hfac ht
  refine Integrated.classify F _ t f A ((u \ t).biUnion (rest f E h a b m)) ?_ hz.2 hA hn hd hS
  intro p hp
  obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.mp hp
  exact Finset.mem_biUnion.mpr ⟨i, hi, hs i hi hpi⟩

end Plane.Assembly
