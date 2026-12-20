import Plane.RankFinite
import Plane.DescentBridge
import Plane.Factor
import Plane.Box

/-! # A direct classifier with no plane-existence oracle

The input to `run` is an integer polynomial and certified preprocessing data.
The data do not include an answer for that polynomial. `genusOne` uses only a
rank, the action, division and fibre lists, a torsion table and a point stream;
it does not require an origin on the curve or a transversal. `bounded` and
`projective` are distinct ways to supply the higher-genus data. No claim is
made here that the geometric preprocessing or rank computation is implemented.
-/

namespace Plane.Decision
open Classify Delete Clear
abbrev Poly := MvPolynomial (Fin 2) ℚ
abbrev Input := MvPolynomial (Fin 2) ℤ
abbrev Solved (f : Poly) := {a : Answer // Correct (points f) a}

/-- A finite *superset* (for instance from elimination) can contain extraneous pairs. -/
def isolated (f : Poly) (s : Finset Point) (h : points f ⊆ (s : Set Point)) : Solved f :=
  ⟨some (s.filter fun p ↦ MvPolynomial.eval ![p.1,p.2] f = 0), by
    change (↑(s.filter fun p ↦ MvPolynomial.eval ![p.1,p.2] f = 0) : Set Point) = points f
    ext p
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨And.right, fun hp ↦ ⟨h hp, hp⟩⟩⟩

def bounded (f : Poly) (A B M : ℕ) (hM : 0 < M) (h : Box.HeightBound f A B M) : Solved f :=
  ⟨some (Box.search f A B M), Box.search_eq_points hM h⟩

/-- The finite projective list is an alternative to any explicit affine height bound. -/
def projective {X : Type*} [DecidableEq X] {f : Poly} {C : Set X}
    (d : Smooth.Chart C (points f)) (s : Finset X) (hs : (s : Set X) = C) : Solved f :=
  ⟨some (d.fill s), d.fill_eq hs⟩

/-- The conic input concerns the complete curve, not the punctured affine locus. -/
def genusZero {X : Type*} [DecidableEq X] {f : Poly} {C : Set X}
    (d : Smooth.Chart C (points f)) (b : Bool) (hb : b = true ↔ C.Nonempty)
    (hparam : C.Nonempty → C.Infinite) : Solved f :=
  if ht : b = true then ⟨none, d.infinite_iff.mpr (hparam (hb.mp ht))⟩
  else projective d ∅ (by rw [Finset.coe_empty, eq_comm, ← Set.not_nonempty_iff_eq_empty]; exact mt hb.mpr ht)

/-- No solubility bit is supplied. The division and torsor-fibre procedures only
have to recover witnesses when there are any. At rank zero the torsion fibres
are supplied in full, since we must list all the points. -/
def genusOne {G X : Type*} [AddCommGroup G] [AddGroup.FG G] [AddAction G X]
    [DecidableEq G] [DecidableEq X] {f : Poly}
    (d : Smooth.Chart (Set.univ : Set X) (points f))
    (orbit : ∀ P : X, Function.Bijective fun T : G ↦ T +ᵥ P)
    (m r t : ℕ) (stream : ℕ → G) (divs : G → Finset G)
    (φ : X → G) (fib : G → Finset X) (tables : r = 0 → FiberCount.Tables φ)
    (hm : 0 < m) (hr : r = Module.finrank ℤ G)
    (ht : t = Nat.card (RankCover.killed G m)) (hex : Function.Surjective stream)
    (hd : ∀ y, (∃ u : G, m • u = y) → ∃ u ∈ divs y, m • u = y)
    (he : ∀ (u : G) (x : X), φ (u +ᵥ x) = φ x + m • u)
    (hc : ∀ a, (∃ x, φ x = a) → ∃ x ∈ fib a, φ x = a) : Solved f :=
  RankFinite.classify d orbit r hr tables (fun _ ↦
    DescentBridge.solve m r t stream divs φ fib hm hr ht hex hd he hc)

/-- The preprocessor supplies *branch data*, not a classification of each factor.
`X` may be empty, and no solver for the original input is a field of this type.
The types of points and group elements are taken in universe zero. -/
inductive Branch (f : Poly) : Type 1 where
  | finiteCover (s : Finset Point) (h : points f ⊆ (s : Set Point))
  | height (A B M : ℕ) (hM : 0 < M) (h : Box.HeightBound f A B M)
  | model {X : Type} [DecidableEq X] {C : Set X}
      (d : Smooth.Chart C (points f)) (s : Finset X) (hs : (s : Set X) = C)
  | conic {X : Type} [DecidableEq X] {C : Set X}
      (d : Smooth.Chart C (points f)) (b : Bool) (hb : b = true ↔ C.Nonempty)
      (hparam : C.Nonempty → C.Infinite)
  | torsor {G X : Type} [AddCommGroup G] [AddGroup.FG G] [AddAction G X]
      [DecidableEq G] [DecidableEq X] (d : Smooth.Chart (Set.univ : Set X) (points f))
      (orbit : ∀ P : X, Function.Bijective fun T : G ↦ T +ᵥ P)
      (m r t : ℕ) (stream : ℕ → G) (divs : G → Finset G)
      (φ : X → G) (fib : G → Finset X) (tables : r = 0 → FiberCount.Tables φ)
      (hm : 0 < m) (hr : r = Module.finrank ℤ G)
      (ht : t = Nat.card (RankCover.killed G m)) (hex : Function.Surjective stream)
      (hd : ∀ y, (∃ u : G, m • u = y) → ∃ u ∈ divs y, m • u = y)
      (he : ∀ (u : G) (x : X), φ (u +ᵥ x) = φ x + m • u)
      (hc : ∀ a, (∃ x, φ x = a) → ∃ x ∈ fib a, φ x = a)

def Branch.solve {f : Poly} (b : Branch f) : Solved f := by
  cases b with
  | finiteCover s h => exact isolated f s h
  | height A B M hM h => exact bounded f A B M hM h
  | model d s hs => exact projective d s hs
  | conic d b hb hparam => exact genusZero d b hb hparam
  | torsor d orbit m r t stream divs φ fib tables hm hr ht hex hd he hc =>
      exact genusOne d orbit m r t stream divs φ fib tables hm hr ht hex hd he hc

/-- The empty factor list includes every nonzero constant. Positive multiplicities
are ignored by the algorithm, but not by the polynomial certificate. -/
structure ProductData (F : Input) where
  n : ℕ
  factor : Fin n → Poly
  multiplicity : Fin n → ℕ
  scalar : ℚ
  nonzero : scalar ≠ 0
  positive : ∀ i, 0 < multiplicity i
  equality : MvPolynomial.map (Int.castRingHom ℚ) F =
    MvPolynomial.C scalar * ∏ i, factor i ^ multiplicity i
  branch : ∀ i, Branch (factor i)

def ProductData.classify {F : Input} (d : ProductData F) :
    {a : Answer // Correct (intPoints F) a} :=
  ⟨collect (fun i ↦ (d.branch i).solve.val) ∅ (List.finRange d.n), by
    have he : intPoints F = locus (fun i ↦ points (d.factor i)) ∅ (List.finRange d.n) := by
      rw [Factor.intPoints_factorization F Finset.univ d.factor d.multiplicity d.scalar
        d.nonzero (fun i _ ↦ d.positive i) d.equality]
      ext p
      simp [locus]
    rw [he]
    exact collect_correct (fun i ↦ points (d.factor i)) _ _ _ (fun i _ ↦ (d.branch i).solve.property)⟩

/-- Only the nonzero case requests factorisation data. -/
def run (F : Input) (prep : F ≠ 0 → ProductData F) : {a : Answer // Correct (intPoints F) a} :=
  if h : F.support.card = 0 then
    ⟨none, by
      have hz : F = 0 := MvPolynomial.support_eq_empty.mp (Finset.card_eq_zero.mp h)
      subst F; exact Factor.intPoints_zero_infinite⟩
  else (prep (by intro hz; apply h; simp [hz])).classify

def existsPoint (F : Input) (prep : F ≠ 0 → ProductData F) : Decidable (intPoints F).Nonempty :=
  decideNonempty (run F prep)

theorem output_spec (F : Input) (prep : F ≠ 0 → ProductData F) :
    match enumerate (run F prep).val with
    | none => (intPoints F).Infinite
    | some xs => xs.Nodup ∧ ∀ p, p ∈ xs ↔ p ∈ intPoints F :=
  (run F prep).property.enumerate_spec

end Plane.Decision
