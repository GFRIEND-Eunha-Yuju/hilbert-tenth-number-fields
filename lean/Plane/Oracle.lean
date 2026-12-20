import Plane.Classify
import Plane.Reduction

/-! # Recovering a complete list and the trichotomy from one solvability answer

`run` takes two actual bivariate polynomials, one oracle and a finite pool of candidates.
Only the answer at the supplied query matters. `solveInt` also permits a list generator
that needs a proof of finiteness, and calls it only on a negative answer. The polynomial
transformation, oracle and candidate generator are data, not obtained by choice.

`reduction_spec` discharges the reduction and global coverage hypotheses from component
information. Finiteness of a discarded locus does not by itself supply a list of its points.
-/

namespace Plane.Oracle
open Plane.Classify Plane.Delete MvPolynomial

abbrev Poly (R : Type) [CommSemiring R] := MvPolynomial (Fin 2) R

variable {R : Type} [CommSemiring R]

/-- Rational affine zeros, with coefficients read through `k`. -/
def zeros (k : R →+* ℚ) (F : Poly R) : Set Point :=
  {p | eval₂ k ![p.1, p.2] F = 0}

@[simp] theorem zeros_id (F : Poly ℚ) : zeros (RingHom.id ℚ) F = points F := rfl

/-- A negative reply triggers the candidate generator. Test the original equation, not
its transform. No equation test or list, even a partial one, is needed on a yes reply. -/
def answer (k : R →+* ℚ) (F : Poly R) (yes : Bool) (pool : yes ≠ true → Finset Point) :
    Answer :=
  if h : yes = true then none
  else some ((pool h).filter fun p ↦ eval₂ k ![p.1, p.2] F = 0)

theorem answer_correct {k : R →+* ℚ} {F G : Poly R} {yes : Bool}
    {pool : yes ≠ true → Finset Point}
    (red : (zeros k F).Infinite ↔ (zeros k G).Nonempty)
    (reply : yes = true ↔ (zeros k G).Nonempty)
    (cover : ∀ h, (zeros k F).Finite → zeros k F ⊆ (pool h : Set Point)) :
    Correct (zeros k F) (answer k F yes pool) := by
  have detect := reply.trans red.symm
  unfold answer
  split
  · exact infinite_correct (detect.mp ‹yes = true›)
  · rename_i hn
    have hf := Set.not_infinite.mp (mt detect.mpr hn)
    change (↑((pool hn).filter fun p ↦ eval₂ k ![p.1, p.2] F = 0) : Set Point) = zeros k F
    ext p
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨And.right, fun hp ↦ ⟨cover hn hf hp, hp⟩⟩

/-- The three output shapes are mutually exclusive. A finite output is also an exact,
duplicate-free enumeration, not merely a certificate of its cardinality class. -/
structure Spec (Z : Set Point) (out : Option (List Point)) : Prop where
  infinite_iff : out = none ↔ Z.Infinite
  empty_iff : out = some [] ↔ Z = ∅
  finite_nonempty_iff : (∃ p ps, out = some (p :: ps)) ↔ Z.Finite ∧ Z.Nonempty
  list_spec : ∀ xs, out = some xs → xs.Nodup ∧ ∀ p, p ∈ xs ↔ p ∈ Z

theorem Spec.of_correct {Z : Set Point} {r : Answer} (h : Correct Z r) :
    Spec Z (enumerate r) := by
  have hi : enumerate r = none ↔ Z.Infinite := Option.map_eq_none_iff.trans h.none_iff
  have hl : ∀ xs, enumerate r = some xs → xs.Nodup ∧ ∀ p, p ∈ xs ↔ p ∈ Z := by
    intro xs hx
    have hs := h.enumerate_spec
    rw [hx] at hs
    exact hs
  have he : enumerate r = some [] ↔ Z = ∅ := by
    constructor
    · intro hx
      ext p
      rw [← (hl [] hx).2 p]
      simp
    · intro hz
      have hr := (h.some_iff ∅).mpr (by simp [hz])
      simp [hr, enumerate, listing]
  refine ⟨hi, he, ?_, hl⟩
  have hshape : (∃ p ps, enumerate r = some (p :: ps)) ↔
      enumerate r ≠ none ∧ enumerate r ≠ some [] := by
    cases enumerate r with
    | none => simp
    | some xs => cases xs <;> simp
  rw [hshape, ne_eq, hi, Set.not_infinite, ne_eq, he, Set.nonempty_iff_ne_empty]

theorem Spec.list_of_finite {Z : Set Point} {out : Option (List Point)}
    (h : Spec Z out) (hf : Z.Finite) :
    ∃ xs, out = some xs ∧ xs.Nodup ∧ ∀ p, p ∈ xs ↔ p ∈ Z := by
  cases hx : out with
  | none => exact (hf.not_infinite (h.infinite_iff.mp hx)).elim
  | some xs => exact ⟨xs, rfl, h.list_spec xs hx⟩

/-- Proof-free interface for an explicit candidate pool. The only oracle call is `ask G`. -/
def run (k : R →+* ℚ) (ask : Poly R → Bool) (F G : Poly R) (A : Finset Point) :
    Option (List Point) :=
  enumerate (answer k F (ask G) fun _ ↦ A)

theorem run_spec (k : R →+* ℚ) (ask : Poly R → Bool) (F G : Poly R) (A : Finset Point)
    (red : (zeros k F).Infinite ↔ (zeros k G).Nonempty)
    (reply : ask G = true ↔ (zeros k G).Nonempty)
    (cover : (zeros k F).Finite → zeros k F ⊆ (A : Set Point)) :
    Spec (zeros k F) (run k ask F G A) :=
  Spec.of_correct (answer_correct red reply (fun _ ↦ cover))

/-- Integer coefficients, rational points. -/
abbrev intZeros := zeros (Int.castRingHom ℚ)

/-- Uniform certified solver relative to input data. Lists may repeat points or include
non-solutions. The generator is required only on finite inputs, including the empty case. -/
def solveInt (T : Poly ℤ → Poly ℤ) (ask : Poly ℤ → Bool)
    (candidates : ∀ F : Poly ℤ, (intZeros F).Finite → List Point)
    (red : ∀ F, (intZeros F).Infinite ↔ (intZeros (T F)).Nonempty)
    (reply : ∀ F, ask (T F) = true ↔ (intZeros (T F)).Nonempty)
    (cover : ∀ F hf, ∀ p ∈ intZeros F, p ∈ candidates F hf) (F : Poly ℤ) :
    {out : Option (List Point) // Spec (intZeros F) out} := by
  let yes := ask (T F)
  have finiteOfNo : yes ≠ true → (intZeros F).Finite := fun hn ↦
    Set.not_infinite.mp (mt ((red F).trans (reply F).symm).mp hn)
  let pool := fun hn ↦ (candidates F (finiteOfNo hn)).toFinset
  refine ⟨enumerate (answer (Int.castRingHom ℚ) F yes pool), Spec.of_correct ?_⟩
  apply answer_correct (red F) (reply F)
  intro hn _ p hp
  exact List.mem_toFinset.mpr (cover F (finiteOfNo hn) p hp)

/-- Specialisation to `Reduction.one_query`. The actual first coordinates of the branch
pools supply the deletion sets. The finite exceptional locus `K` needs a covering pool `E`.
The product here specifies the query; this theorem does not implement its construction. -/
theorem reduction_spec {ι : Type*} (F : Poly ℚ) (K : Set Point) (t : Finset ι)
    (f : ι → Poly ℚ) (c : ι → ℚ) (E : Finset Point) (A : ι → Finset Point)
    (hZ : points F = K ∪ ⋃ i ∈ t, points (f i)) (hK : K ⊆ (E : Set Point))
    (hA : ∀ i ∈ t, (points (f i)).Finite → points (f i) ⊆ (A i : Set Point))
    (hf : ∀ i ∈ t, ∀ s ∈ (A i).image Prod.fst, {p ∈ points (f i) | p.1 = s}.Finite)
    (ha : ∀ i ∈ t, ∀ s ∈ (A i).image Prod.fst, eval ![s, c i] (f i) ≠ 0)
    (ask : Poly ℚ → Bool) :
    let G := ∏ i ∈ t, cut (f i) ((A i).image Prod.fst) (c i)
    (ask G = true ↔ (points G).Nonempty) →
      Spec (points F) (run (RingHom.id ℚ) ask F G (E ∪ t.biUnion A)) := by
  intro G reply
  let S := fun i ↦ (A i).image Prod.fst
  have red := (Reduction.one_query F K t f S c (E.finite_toSet.subset hK) hZ
    (fun i hi ↦ Reduction.finite_removed _ (S i) (hf i hi))
    (fun i hi hfi p hp ↦ Finset.mem_image_of_mem _ (hA i hi hfi hp)) ha).1
  refine run_spec (RingHom.id ℚ) ask F G _ red reply ?_
  intro hfinite p hp
  change (points F).Finite at hfinite
  change p ∈ points F at hp
  rw [hZ] at hp hfinite
  apply Finset.mem_union.mpr
  rcases hp with hp | hp
  · exact Or.inl (hK hp)
  · obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.mp hp
    have hfi : (points (f i)).Finite := hfinite.subset fun q hq ↦
      Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, hq⟩)
    exact Or.inr (Finset.mem_biUnion.mpr ⟨i, hi, hA i hi hfi hpi⟩)

end Plane.Oracle
