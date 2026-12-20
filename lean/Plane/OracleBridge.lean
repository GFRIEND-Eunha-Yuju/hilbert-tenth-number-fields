import Plane.Reverse
import Plane.Assembly

/-! # From one certified classification to the reverse integer plane query

The tail of `Assembly.classify` certifies the forward query and the actual finite
pool used by `Oracle.run`. On finite inputs the negative branch must be correct.
This recovers completeness without assuming a global cover or asking an oracle.
`transform` is executable given the two polynomials and the pool; `assembly_reverse`
identifies these data mathematically, not an algorithm for finding a factorisation.
-/

namespace Plane.OracleBridge
open MvPolynomial Plane.Classify Plane.Oracle

/-- Exactly the part of `Assembly.classify` after the bound on the selected ordinate. -/
def Classification (F G : Poly ℤ) (B : Finset Point) : Prop :=
  G.totalDegree ≤ F.totalDegree * (16 + Nat.choose (F.totalDegree - 1) 2) ∧
  ((intZeros F).Infinite ↔ (intZeros G).Nonempty) ∧
  ((intZeros G).Nonempty ↔ (intZeros G).Infinite) ∧
  ∀ ask : Poly ℤ → Bool, (ask G = true ↔ (intZeros G).Nonempty) →
    Oracle.Spec (intZeros F) (Oracle.run (Int.castRingHom ℚ) ask F G B)

/-- The raw pool may contain spurious points. Only a verified point selects the line. -/
def transform (F G : Poly ℤ) (B : Finset Point) : Poly ℤ :=
  Reverse.transform (Reverse.checked F B) G

/-- Solvability reduces to infinitude, with the same empty-or-infinite promise and budget. -/
structure ReverseSpec (F H : Poly ℤ) : Prop where
  solvable_iff : (intZeros F).Nonempty ↔ (intZeros H).Infinite
  promise : (intZeros H).Nonempty ↔ (intZeros H).Infinite
  degree : H.totalDegree ≤ F.totalDegree * (16 + Nat.choose (F.totalDegree - 1) 2)

variable {F G H : Poly ℤ} {B : Finset Point}

/-- Only the answer at the constructed polynomial needs to be correct. -/
theorem ReverseSpec.answer_iff (s : ReverseSpec F H) (askInf : Poly ℤ → Bool)
    (reply : askInf H = true ↔ (intZeros H).Infinite) :
    askInf H = true ↔ (intZeros F).Nonempty :=
  reply.trans s.solvable_iff.symm

/-- The constant negative answer is justified locally by `hf`, not taken as an oracle. -/
theorem Classification.finite_listing (cert : Classification F G B) (hf : (intZeros F).Finite) :
    (listing (Reverse.checked F B)).Nodup ∧
      ∀ p, p ∈ listing (Reverse.checked F B) ↔ p ∈ intZeros F := by
  obtain ⟨_, detect, _, classify⟩ := cert
  have no : false = true ↔ (intZeros G).Nonempty :=
    iff_of_false (by decide) (mt detect.mpr hf.not_infinite)
  exact (classify (fun _ ↦ false) no).list_spec _ rfl

/-- The unconditional candidate pool is already part of the classifier's input. -/
theorem Classification.cover (cert : Classification F G B) (hf : (intZeros F).Finite) :
    intZeros F ⊆ (B : Set Point) := by
  intro p hp
  have hm := ((cert.finite_listing hf).2 p).mpr hp
  exact (Finset.mem_filter.mp ((mem_listing _ p).mp hm)).1

/-- A verified point of a nonzero polynomial rules out the degree-zero case. -/
private theorem degree_pos (hF : F ≠ 0) (hp : (intZeros F).Nonempty) : 0 < F.totalDegree := by
  apply Nat.pos_of_ne_zero
  intro hd
  have hc := totalDegree_eq_zero_iff_eq_C.mp hd
  have hn : F.coeff 0 ≠ 0 := fun hz ↦ hF (hc.trans (by rw [hz, map_zero]))
  apply hp.ne_empty
  rw [hc]
  exact Factor.intPoints_C _ hn

/-- No reverse equivalence or finite-case cover is a hypothesis. -/
theorem of_classification (hF : F ≠ 0) (cert : Classification F G B) :
    ReverseSpec F (transform F G B) := by
  obtain ⟨sound, complete⟩ := Reverse.checked_spec F B cert.cover
  obtain ⟨hd, detect, promise, _⟩ := cert
  refine ⟨Reverse.reverse_iff F G _ sound complete detect promise, ?_, ?_⟩
  · unfold transform Reverse.transform
    split
    · exact promise
    · exact iff_of_true Reverse.line_infinite.nonempty Reverse.line_infinite
  · unfold transform Reverse.transform
    split
    · exact hd
    · rename_i hne
      have hp := (Finset.coe_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr hne)).mono sound
      rw [Reverse.line_eq_X, totalDegree_X]
      exact Nat.mul_pos (degree_pos hF hp) (Nat.add_pos_left (by decide) _)

/-- A uniform data provider need not handle the zero polynomial. No query is made here. -/
def reduce (data : ∀ F : Poly ℤ, F ≠ 0 → Poly ℤ × Finset Point) (F : Poly ℤ) : Poly ℤ :=
  if hs : F.support = ∅ then F else
    let d := data F (mt support_eq_empty.mpr hs)
    transform F d.1 d.2

theorem reduce_spec (data : ∀ F : Poly ℤ, F ≠ 0 → Poly ℤ × Finset Point)
    (cert : ∀ F hF, Classification F (data F hF).1 (data F hF).2) (F : Poly ℤ) :
    ReverseSpec F (reduce data F) := by
  unfold reduce
  split
  · rename_i hs
    have hF := support_eq_empty.mp hs
    subst F
    have hi : (intZeros 0).Infinite := Factor.intPoints_zero_infinite
    have he := iff_of_true hi.nonempty hi
    exact ⟨he, he, by simp⟩
  · rename_i hs
    have hF := mt support_eq_empty.mpr hs
    exact of_classification hF (cert F hF)

open Plane.Delete Plane.Integrated

/-- Concrete reverse query from the factorisation and local certificates alone.
The residual searches and the retained tables are precisely those of `Assembly.classify`. -/
theorem assembly_reverse {ι : Type*} [DecidableEq ι] (F : Poly ℤ) (u t : Finset ι)
    (f : ι → Poly ℚ) (e : ι → ℕ) (c : ℚ)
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
    let R := (u \ t).biUnion (Assembly.rest f E h a b m)
    k ≤ Choice.bound t (xs A) d ∧ ReverseSpec F (transform F G (R ∪ t.biUnion A)) := by
  have cls := Assembly.classify F u t f e c A E h a b m hF hc he ht hfac hx hm hlog hA hn hS
  exact ⟨cls.1, of_classification hF cls.2⟩

end Plane.OracleBridge
