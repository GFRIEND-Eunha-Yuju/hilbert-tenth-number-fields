import Plane.AxisGrid

/-! # Certified elimination for finite systems in the rational affine plane

The executable part tests the original equations, not an ideal membership predicate.
The two eliminants and their ideal-membership proofs are inputs; no elimination
algorithm or equality between the projected loci and the root sets is assumed.
-/

namespace Plane.EliminantGrid
open Polynomial Plane.Delete Plane.Classify
open Plane.Decision (Poly)

/-- The common rational zeros of all the original equations. -/
def zeros (F : Finset Poly) : Set Point :=
  {z | ∀ f ∈ F, MvPolynomial.eval ![z.1, z.2] f = 0}

/-- Both coordinate lists may overestimate the projections independently. -/
def filterGrid (F : Finset Poly) (xs ys : Finset ℚ) : Finset Point :=
  (xs.product ys).filter fun z ↦ ∀ f ∈ F, Box.evalSparse f z.1 z.2 = 0

theorem filterGrid_eq_zeros (F : Finset Poly) (xs ys : Finset ℚ)
    (h : ∀ z ∈ zeros F, z.1 ∈ xs ∧ z.2 ∈ ys) :
    (filterGrid F xs ys : Set Point) = zeros F := by
  ext z
  simp only [Finset.mem_coe, filterGrid, Finset.mem_filter, Box.evalSparse_eq_eval]
  exact ⟨And.right, fun hz ↦ ⟨Finset.mem_product.mpr (h z hz), hz⟩⟩

/-- Use the existing divisor-based rational-root procedure on each axis. -/
def search (F : Finset Poly) (px py : ℚ[X]) : Finset Point :=
  filterGrid F (AxisGrid.rationalRoots px) (AxisGrid.rationalRoots py)

variable {F : Finset Poly} {px py : ℚ[X]}

/-- One-way root coverage suffices, even for externally supplied, unpruned lists. -/
theorem filterGrid_eq_zeros_of_eliminants (xs ys : Finset ℚ)
    (hc : ∀ z ∈ zeros F, px.eval z.1 = 0 ∧ py.eval z.2 = 0)
    (hx : ∀ x : ℚ, px.eval x = 0 → x ∈ xs) (hy : ∀ y : ℚ, py.eval y = 0 → y ∈ ys) :
    (filterGrid F xs ys : Set Point) = zeros F := by
  apply filterGrid_eq_zeros
  intro z hz
  obtain ⟨h₁, h₂⟩ := hc z hz
  exact ⟨hx _ h₁, hy _ h₂⟩

/-- Interpret the univariate variable as `X i` in the original polynomial ring. -/
noncomputable def onAxis (i : Fin 2) (p : ℚ[X]) : Poly :=
  p.eval₂ MvPolynomial.C (MvPolynomial.X i)

theorem eval_onAxis (v : Fin 2 → ℚ) (i : Fin 2) (p : ℚ[X]) :
    MvPolynomial.eval v (onAxis i p) = p.eval (v i) := by
  have h : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id ℚ := by
    ext a
    exact MvPolynomial.eval_C a
  rw [onAxis, Polynomial.hom_eval₂, MvPolynomial.eval_X, h, Polynomial.eval₂_id]

/-- An explicit multiplier identity is a sufficient ideal membership certificate. -/
theorem mem_span_of_combination {g : Poly} (a : Poly → Poly)
    (h : g = ∑ f ∈ F, a f * f) : g ∈ Ideal.span (F : Set Poly) := by
  rw [h]
  exact Ideal.sum_mem _ fun f hf ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span hf)

/-- Evaluation at a common zero annihilates the entire generated ideal. -/
theorem eval_zero_of_mem_span {z : Point} (hz : z ∈ zeros F) {g : Poly}
    (hg : g ∈ Ideal.span (F : Set Poly)) : MvPolynomial.eval ![z.1, z.2] g = 0 := by
  have h : Ideal.span (F : Set Poly) ≤ RingHom.ker (MvPolynomial.eval ![z.1, z.2]) :=
    Ideal.span_le.mpr fun f hf ↦ RingHom.mem_ker.mpr (hz f hf)
  exact RingHom.mem_ker.mp (h hg)

/-- A power identity also suffices: the value field has no nonzero nilpotents. -/
theorem root_of_mem_radical {z : Point} (hz : z ∈ zeros F) {i : Fin 2} {p : ℚ[X]}
    (hp : onAxis i p ∈ (Ideal.span (F : Set Poly)).radical) :
    p.eval (![z.1, z.2] i) = 0 := by
  obtain ⟨n, hn⟩ := hp
  have h := eval_zero_of_mem_span hz hn
  rw [map_pow, eval_onAxis] at h
  exact IsNilpotent.eq_zero ⟨n, h⟩

/-- No projection hypothesis: derive both equations from the original ideal. -/
theorem covers_of_mem_span (hx : onAxis 0 px ∈ Ideal.span (F : Set Poly))
    (hy : onAxis 1 py ∈ Ideal.span (F : Set Poly)) :
    ∀ z ∈ zeros F, px.eval z.1 = 0 ∧ py.eval z.2 = 0 := by
  intro z hz
  exact ⟨root_of_mem_radical hz (Ideal.le_radical hx),
    root_of_mem_radical hz (Ideal.le_radical hy)⟩

/-- Exact executable enumeration from two nonzero eliminants in the equation ideal. -/
theorem search_eq_zeros (hpx : px ≠ 0) (hpy : py ≠ 0)
    (hx : onAxis 0 px ∈ Ideal.span (F : Set Poly))
    (hy : onAxis 1 py ∈ Ideal.span (F : Set Poly)) :
    (search F px py : Set Point) = zeros F :=
  filterGrid_eq_zeros_of_eliminants _ _ (covers_of_mem_span hx hy)
    (fun _ ↦ (AxisGrid.mem_rationalRoots hpx).mpr)
    (fun _ ↦ (AxisGrid.mem_rationalRoots hpy).mpr)

/-! ## The single-equation decision interface -/

/-- Proof-side encoding only. The executable search never expands the squares. -/
noncomputable def sumSquares (F : Finset Poly) : Poly := ∑ f ∈ F, f ^ 2

theorem points_sumSquares (F : Finset Poly) : points (sumSquares F) = zeros F := by
  ext z
  change MvPolynomial.eval ![z.1, z.2] (sumSquares F) = 0 ↔
    ∀ f ∈ F, MvPolynomial.eval ![z.1, z.2] f = 0
  simp only [sumSquares, map_sum, map_pow]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [sq_eq_zero_iff]

/-- Turn two ideal witnesses into the existing, one-way coordinate certificate. -/
def toCertificate (hpx : px ≠ 0) (hpy : py ≠ 0)
    (hx : onAxis 0 px ∈ Ideal.span (F : Set Poly))
    (hy : onAxis 1 py ∈ Ideal.span (F : Set Poly)) : AxisGrid.Certificate (sumSquares F) where
  xPoly := px
  yPoly := py
  x_ne := hpx
  y_ne := hpy
  covers := by
    rw [points_sumSquares]
    exact covers_of_mem_span hx hy

/-- On the same grid the single-equation classifier returns exactly our filtered set. -/
theorem isolated_eq_filterGrid (F : Finset Poly) (xs ys : Finset ℚ)
    (h : zeros F ⊆ (xs.product ys : Set Point)) :
    (Decision.isolated (sumSquares F) (xs.product ys)
      ((points_sumSquares F).le.trans h)).val = some (filterGrid F xs ys) := by
  apply congrArg some
  ext z
  rw [filterGrid, Finset.mem_filter, Finset.mem_filter]
  simp only [Box.evalSparse_eq_eval]
  change (_ ∧ z ∈ points (sumSquares F)) ↔ (_ ∧ z ∈ zeros F)
  rw [points_sumSquares]

/-- A computable `Decision.Solved` for the encoded system, using only the original
polynomials and the two univariate polynomials at runtime. -/
def solve (hpx : px ≠ 0) (hpy : py ≠ 0)
    (hx : onAxis 0 px ∈ Ideal.span (F : Set Poly))
    (hy : onAxis 1 py ∈ Ideal.span (F : Set Poly)) : Decision.Solved (sumSquares F) :=
  ⟨some (search F px py), (search_eq_zeros hpx hpy hx hy).trans (points_sumSquares F).symm⟩

/-- The ideal witnesses supply the entire coverage proof for `Decision.isolated`.
The two solvers agree as certified answers, not just on nonemptiness. -/
theorem solve_eq_isolated (hpx : px ≠ 0) (hpy : py ≠ 0)
    (hx : onAxis 0 px ∈ Ideal.span (F : Set Poly))
    (hy : onAxis 1 py ∈ Ideal.span (F : Set Poly)) :
    solve hpx hpy hx hy = Decision.isolated (sumSquares F) _
      (AxisGrid.subset_grid (toCertificate hpx hpy hx hy) AxisGrid.byDivisors AxisGrid.byDivisors) := by
  apply Subtype.ext
  have h := AxisGrid.subset_grid (toCertificate hpx hpy hx hy) AxisGrid.byDivisors AxisGrid.byDivisors
  exact (isolated_eq_filterGrid F (AxisGrid.rationalRoots px) (AxisGrid.rationalRoots py)
    ((points_sumSquares F).symm.le.trans h)).symm

/-! ## Algebraic and executable regressions -/

-- The second eliminant is not a generator: Y²-Y = (X²-X) - (X+Y-1)(X-Y).
private theorem diagonal_elimination :
    let x : Poly := MvPolynomial.X 0
    let y : Poly := MvPolynomial.X 1
    let F : Finset Poly := {x - y, x ^ 2 - x}
    let p : ℚ[X] := X ^ 2 - X
    (search F p p : Set Point) = zeros F := by
  intro x y F p
  have hp : p ≠ 0 := by
    intro h
    have hdeg := congrArg natDegree (sub_eq_zero.mp h)
    simp at hdeg
  have h₁ : x - y ∈ Ideal.span (F : Set Poly) :=
    Ideal.subset_span (show x - y ∈ F from Finset.mem_insert_self _ _)
  have h₂ : x ^ 2 - x ∈ Ideal.span (F : Set Poly) :=
    Ideal.subset_span (show x ^ 2 - x ∈ F from Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  apply search_eq_zeros hp hp
  · simpa [onAxis, p, x] using h₂
  · have he : onAxis 1 p = (x ^ 2 - x) - (x + y - 1) * (x - y) := by
      simp [onAxis, p, y]
      ring
    rw [he]
    exact Ideal.sub_mem _ h₂ (Ideal.mul_mem_left _ _ h₁)

private def diagonal := Box.ofCoeffs {(1,0), (0,1)} fun i _ ↦ if i = 1 then 1 else -1
private def binaryX := Box.ofCoeffs {(2,0), (1,0)} fun i _ ↦ if i = 2 then 1 else -1
private def binary := AxisGrid.ofCoeffs {2,1} fun i ↦ if i = 2 then 1 else -1

-- X = Y, X² = X. The off-diagonal combinations fail the first equation;
-- the extra diagonal pair (2,2) fails only the second equation.
#guard filterGrid {diagonal, binaryX} {0,1,2} {0,1,2} == {(0,0), (1,1)}
#guard search {diagonal, binaryX} binary binary == {(0,0), (1,1)}
#guard search {diagonal, binaryX, Box.ofCoeffs {(0,0)} (fun _ _ ↦ 1)} binary binary == ∅

end Plane.EliminantGrid
