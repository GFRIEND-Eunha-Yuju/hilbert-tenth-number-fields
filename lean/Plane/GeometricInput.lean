import Plane.ConjugateSingular
import Plane.EliminantGrid
import Plane.Conic
import Plane.WeierstrassCase
import Plane.HeightInput

/-! # Four certificate formats for a product of rational factors

This is a consumer of geometric and analytic data, not an algorithm constructing
these data. In particular, reducibility over the algebraic closure, two radical
memberships, the punctured charts and finite fibre procedures enter explicitly.
An application can instantiate `Good` with the upstream smooth-model predicate.
No rank, complete list of torsion points or answer for a factor is requested.
-/
namespace Plane.GeometricInput
open Decision (Poly Input)
open Polynomial

/-- The generators are used only in proofs: numerical filtering uses `f` alone. -/
noncomputable def jacobian (f : Poly) : Finset Poly :=
  {f, MvPolynomial.pderiv 0 f, MvPolynomial.pderiv 1 f}

structure SplitData (f : Poly) where
  irreducible : Irreducible f
  splits : ¬ Irreducible (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) f)
  px : ℚ[X]
  py : ℚ[X]
  nx : px ≠ 0
  ny : py ≠ 0
  hx : EliminantGrid.onAxis 0 px ∈ (Ideal.span (jacobian f : Set Poly)).radical
  hy : EliminantGrid.onAxis 1 py ∈ (Ideal.span (jacobian f : Set Poly)).radical

variable {f : Poly}

theorem SplitData.jacobian_zero (s : SplitData f) {z : Classify.Point}
    (hz : z ∈ Delete.points f) : z ∈ EliminantGrid.zeros (jacobian f) := by
  have hd := ConjugateSingular.rational_plane s.irreducible s.splits
    (v := ![z.1,z.2]) hz
  intro g hg
  simp only [jacobian, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl
  · exact hz
  · exact hd.1
  · exact hd.2

def SplitData.axes (s : SplitData f) : AxisGrid.Certificate f where
  xPoly := s.px
  yPoly := s.py
  x_ne := s.nx
  y_ne := s.ny
  covers := fun _ hz ↦ ⟨EliminantGrid.root_of_mem_radical (s.jacobian_zero hz) s.hx,
    EliminantGrid.root_of_mem_radical (s.jacobian_zero hz) s.hy⟩

theorem SplitData.exact (s : SplitData f) :
    (AxisGrid.search f s.px s.py : Set Classify.Point) = Delete.points f :=
  AxisGrid.search_eq_points s.axes

def SplitData.branch (s : SplitData f) : Decision.Branch f :=
  .finiteCover _ (AxisGrid.subset_grid s.axes AxisGrid.byDivisors AxisGrid.byDivisors)

/-- Only the isotropy test concerns arithmetic on the conic. -/
structure ConicData (f : Poly) where
  Q : QuadraticForm ℚ Conic.V
  nd : Q.Nondegenerate
  chart : Smooth.Chart (Conic.points Q) (Delete.points f)
  eq : DecidableEq (Projectivization ℚ Conic.V)
  iso : Bool
  correct : iso = true ↔ ∃ v : Conic.V, v ≠ 0 ∧ Q v = 0

def ConicData.branch (c : ConicData f) : Decision.Branch f := by
  letI := c.eq
  refine .conic c.chart c.iso (c.correct.trans ?_) ?_
  · constructor
    · rintro ⟨v,hv,h0⟩
      exact ⟨_,v,hv,h0,rfl⟩
    · rintro ⟨_,v,hv,h0,_⟩
      exact ⟨v,hv,h0⟩
  · rintro ⟨_,v,hv,h0,_⟩
    exact Conic.infinite_points c.Q c.nd hv h0

/-- The Jacobian is given in Weierstrass form. `X` may be empty. -/
structure OneData (f : Poly) where
  W : WeierstrassCurve.Affine ℚ
  elliptic : W.IsElliptic
  fg : AddGroup.FG W.Point
  L : ℝ → ℝ
  arithmetic : WeierstrassCase.Data W L
  X : Type
  eq : DecidableEq X
  [act : AddAction W.Point X]
  fibre : AnalyticGenusOne.Fibre W.Point X
  chart : Smooth.Chart (Set.univ : Set X) (Delete.points f)

def OneData.branch (c : OneData f) : Decision.Branch f := by
  letI := c.fg
  letI := c.eq
  letI := c.act
  exact AnalyticGenusOne.branch c.arithmetic.input c.fibre c.chart

variable {Good : Input → Prop}

/-- The high-genus tag carries only the model evidence on the cleared factor. -/
abbrev Piece (Good : Input → Prop) (f : Poly) :=
  SplitData f ⊕ ConicData f ⊕ OneData f ⊕ PLift (Good (Clear.clearDenoms f))

def branch (bound : ∀ g, Good g → HeightInput.Estimate g) (d : Piece Good f) :
    Decision.Branch f :=
  match d with
  | .inl a => a.branch
  | .inr (.inl a) => a.branch
  | .inr (.inr (.inl a)) => a.branch
  | .inr (.inr (.inr a)) => HeightInput.factorBranch f (bound _ a.down)

structure Prepared (Good : Input → Prop) (F : Input) where
  n : ℕ
  factor : Fin n → Poly
  multiplicity : Fin n → ℕ
  scalar : ℚ
  nonzero : scalar ≠ 0
  positive : ∀ i, 0 < multiplicity i
  equality : MvPolynomial.map (Int.castRingHom ℚ) F =
    MvPolynomial.C scalar * ∏ i, factor i ^ multiplicity i
  data : ∀ i, Piece Good (factor i)

variable (bound : ∀ g, Good g → HeightInput.Estimate g) {F : Input}

def Prepared.compile (p : Prepared Good F) : Decision.ProductData F :=
  ⟨p.n, p.factor, p.multiplicity, p.scalar, p.nonzero, p.positive, p.equality,
    fun i ↦ branch bound (p.data i)⟩

def run (F : Input) (prepare : F ≠ 0 → Prepared Good F) :
    {out : Classify.Answer // Classify.Correct (Clear.intPoints F) out} :=
  Decision.run F fun h ↦ (prepare h).compile bound

def existsPoint (F : Input) (prepare : F ≠ 0 → Prepared Good F) :
    Decidable (Clear.intPoints F).Nonempty := Classify.decideNonempty (run bound F prepare)

theorem output_spec (F : Input) (prepare : F ≠ 0 → Prepared Good F) :
    match Classify.enumerate (run bound F prepare).val with
    | none => (Clear.intPoints F).Infinite
    | some xs => xs.Nodup ∧ ∀ p, p ∈ xs ↔ p ∈ Clear.intPoints F :=
  (run bound F prepare).property.enumerate_spec

#print axioms SplitData.exact
#print axioms ConicData.branch
#print axioms OneData.branch
#print axioms existsPoint
#print axioms output_spec
end Plane.GeometricInput
