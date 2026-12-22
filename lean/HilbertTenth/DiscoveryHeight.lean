import HilbertTenth.FiniteDiscovery
import HilbertTenth.HeightFromList
import HilbertTenth.HeightEnumeration

/-!
# An absolute height bound from finite discovery

`bound` starts with the empty list. Its only search oracle tests whether a
point is missing; the polynomial test and the height computation use rational
coordinates. `boundOfFinite` takes finiteness of the decoded locus instead.
The degree occurs only in the comparison with the relative height budget.
-/

namespace HilbertTenth.DiscoveryHeight

open FieldCoordinates (Coord MulTable TableSpec)
open CoordinateEquation (Point decodePoint isSolution)
open FiniteDiscovery (MoreSpec coordinateCertificate)
open HeightFromList (mass)
open AbsoluteHeight (absoluteLogHeight)

variable {d : ℕ}

/-- Take the maximum before the single integer logarithm. The empty budget is zero. -/
def listBound (R : Fin d → ℕ) (ps : List (Point d)) : ℕ :=
  Nat.clog 2 (ps.foldl (fun a p => max a (max (mass R p.1) (mass R p.2))) 0)

@[simp] theorem listBound_nil (R : Fin d → ℕ) : listBound R [] = 0 :=
  Nat.clog_zero_right 2

/-- The old relative budget is exactly the degree times the new absolute budget.
No division or rounding of a relative height is needed. -/
theorem relative_listBound (R : Fin d → ℕ) (ps : List (Point d)) :
    HeightFromList.listBound R ps = d * listBound R ps := by
  let g (n : ℕ) := d * Nat.clog 2 n
  have hg : Monotone g := fun _ _ h => Nat.mul_le_mul_left d (Nat.clog_mono_right 2 h)
  have h := List.foldl_hom g (l := ps) (init := 0)
    (g₁ := fun a p => max a (max (mass R p.1) (mass R p.2)))
    (g₂ := fun a p => max a (HeightFromList.pointBound R p)) (by
      intro a p
      rw [hg.map_max, hg.map_max]
      rfl)
  rw [show g 0 = 0 by simp [g]] at h
  exact h

/-- Also accepts an existing `RootInequality.certificate`, avoiding a second scan.
Cache the table radii once for all coordinates. -/
def ofCertificate (t : MulTable d) {Z : Point d → Prop} (c : FiniteSearchCertificate Z) : ℕ :=
  let R := Vector.ofFn (TableRadius.radius t)
  listBound (fun i => R[i.val]) c.candidates

theorem relative_eq (t : MulTable d) {Z : Point d → Prop} (c : FiniteSearchCertificate Z) :
    HeightFromList.listBound (TableRadius.radius t) c.candidates = d * ofCertificate t c := by
  rw [relative_listBound]
  simp [ofCertificate]

/-- Executable input: the rational table, the unit, sparse rows and `more`.
Neither finiteness nor the specification of `more` supplies computational data. -/
def bound (t : MulTable d) (one : Coord d) (f : CoordinateEquation d)
    (more : List (Point d) → Bool) (hfin : {p | isSolution t one f p = true}.Finite)
    (hm : MoreSpec {p | isSolution t one f p = true} more) : ℕ :=
  ofCertificate t (coordinateCertificate (isSolution t one f) more hfin hm)

variable {K : Type*} [Field K] [NumberField K] (b : Module.Basis (Fin d) ℚ K)
  {t : MulTable d} {one : Coord d} (ht : TableSpec b t) (h1 : FieldCoordinates.decode b one = 1)
  (hb : ∀ i, IsIntegral ℤ (b i)) (f : CoordinateEquation d) {more : List (Point d) → Bool}

include ht h1 hb in
/-- Bound both coordinates of every actual field solution, not just tested vectors. -/
theorem ofCertificate_correct (c : FiniteSearchCertificate (fun p => isSolution t one f p = true)) :
    HeightEnumeration.AbsoluteBounded (CoordinateEquation.decode b f).solutions
      (ofCertificate t c) := by
  intro x hx
  rw [← CoordinateEquation.image_isSolution b ht h1 f] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have h := HeightFromList.max_logHeight₁_le_listBound b hb (TableRadius.norm_basis_le_radius ht)
    (List.mem_iff_get.mpr ((c.complete p).mp hp))
  rw [relative_eq t c, Nat.cast_mul] at h
  rw [max_le_iff, AbsoluteHeight.absoluteLogHeight_le_iff, AbsoluteHeight.absoluteLogHeight_le_iff,
    Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact max_le_iff.mp h

include ht h1 hb in
theorem bound_correct (hfin : {p | isSolution t one f p = true}.Finite)
    (hm : MoreSpec {p | isSolution t one f p = true} more) :
    HeightEnumeration.AbsoluteBounded (CoordinateEquation.decode b f).solutions
      (bound t one f more hfin hm) :=
  ofCertificate_correct b ht h1 hb f (coordinateCertificate (isSolution t one f) more hfin hm)

variable (hf : (CoordinateEquation.decode b f).solutions.Finite)
  (hm : MoreSpec {p | isSolution t one f p = true} more)

include ht h1 hf in
private theorem test_finite : {p | isSolution t one f p = true}.Finite := by
  rw [← CoordinateEquation.image_isSolution b ht h1 f] at hf
  exact hf.of_finite_image (decodePoint b).injective.injOn

/-- Supply `RootInequality.moreSpec b ht h1 hD f` for `hm`. No list is required. -/
def boundOfFinite : ℕ := bound t one f more (test_finite b ht h1 f hf) hm

include hb in
theorem boundOfFinite_correct :
    HeightEnumeration.AbsoluteBounded (CoordinateEquation.decode b f).solutions
      (boundOfFinite b ht h1 f hf hm) :=
  bound_correct b ht h1 hb f (test_finite b ht h1 f hf) hm

include hb in
/-- The ceilings specify the two natural heights, never a computation on reals. -/
theorem boundOfFinite_spec {p : K × K} (hp : p ∈ (CoordinateEquation.decode b f).solutions) :
    ⌈absoluteLogHeight p.1⌉₊ ≤ boundOfFinite b ht h1 f hf hm ∧
      ⌈absoluteLogHeight p.2⌉₊ ≤ boundOfFinite b ht h1 f hf hm := by
  rw [Nat.ceil_le, Nat.ceil_le]
  exact max_le_iff.mp (boundOfFinite_correct b ht h1 hb f hf hm p hp)

end HilbertTenth.DiscoveryHeight
