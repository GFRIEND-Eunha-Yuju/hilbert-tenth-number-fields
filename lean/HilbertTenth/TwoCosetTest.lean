import Plane.AxisGrid
import Plane.PointStream
import Plane.RankFromScan
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.Data.List.ToFinsupp
import Mathlib.Tactic.LinearCombination

/-!
# Two-division on rational Weierstrass points

For an affine target of abscissa `z`, solve `Φ₂ - z Ψ₂² = 0`. For infinity,
solve `Ψ₂² = 0` and include infinity itself. Recover both possible ordinates,
reject singular points and check the actual group equation, not just the
abscissa. The same search at infinity supplies the kernel size for rank scans.
-/

namespace HilbertTenth.TwoCosetTest

open Polynomial WeierstrassCurve
open Plane

section Formula

variable {F : Type*} [Field F] {W : Affine F} {x y : F}

/-- The denominator of the duplication formula, including the vertical tangent case. -/
theorem eval_denominator (h : W.Equation x y) :
    W.Ψ₂Sq.eval x = (y - W.negY x y) ^ 2 := by
  simp only [Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_C, eval_X, b₂, b₄, b₆, Affine.negY]
  linear_combination -4 * ((W.equation_iff x y).mp h)

private theorem eval_numerator (h : W.Equation x y) :
    (W.Φ 2).eval x =
      (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2 +
        W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) * (y - W.negY x y) -
        (W.a₂ + x + x) * (y - W.negY x y) ^ 2 := by
  simp only [Φ_two, eval_sub, eval_mul, eval_pow, eval_C, eval_X, b₄, b₆, b₈, Affine.negY]
  linear_combination (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x) * ((W.equation_iff x y).mp h)

/-- The standard division polynomials compute the abscissa of the actual tangent sum. -/
theorem eval_duplication [DecidableEq F] (h : W.Equation x y) (hy : y ≠ W.negY x y) :
    (W.Φ 2).eval x = W.addX x x (W.slope x x y y) * W.Ψ₂Sq.eval x := by
  have hs : W.slope x x y y * (y - W.negY x y) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [Affine.slope_of_Y_ne rfl hy, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
  rw [eval_numerator h, eval_denominator h, ← hs, Affine.addX]
  ring

end Formula

/-! Polynomial ring operations are used only for proofs. Construct the actual
inputs of `AxisGrid.rationalRoots` directly from low-to-high coefficients. -/

private def poly (cs : List ℚ) : ℚ[X] := ⟨cs.toFinsupp⟩

private theorem poly_nil : poly [] = 0 := by
  ext n
  simp [poly]

private theorem poly_cons (c : ℚ) (cs : List ℚ) :
    poly (c :: cs) = C c + X * poly cs := by
  ext n
  cases n <;> simp [poly, coeff_X_mul]

private theorem poly_ne_zero {cs : List ℚ} (i : ℕ) (h : cs.getD i 0 ≠ 0) : poly cs ≠ 0 := by
  intro he
  apply h
  change (poly cs).coeff i = 0
  rw [he, coeff_zero]

variable (W : Affine ℚ)

/-- The cubic for infinity, or the monic quartic for an affine target. -/
def xPoly : W.Point → ℚ[X]
  | .zero => poly [W.b₆, 2 * W.b₄, W.b₂, 4]
  | .some z _ _ => poly [-W.b₈ - z * W.b₆, -2 * W.b₆ - z * (2 * W.b₄),
      -W.b₄ - z * W.b₂, -4 * z, 1]

theorem xPoly_zero : xPoly W 0 = W.Ψ₂Sq := by
  change poly [W.b₆, 2 * W.b₄, W.b₂, 4] = _
  simp only [poly_cons, poly_nil, Ψ₂Sq]
  ring

theorem xPoly_some {z w : ℚ} (h : W.Nonsingular z w) :
    xPoly W (.some z w h) = W.Φ 2 - C z * W.Ψ₂Sq := by
  simp only [xPoly, poly_cons, poly_nil, Φ_two, Ψ₂Sq, map_sub, map_neg, map_mul, map_one]
  ring

theorem xPoly_ne_zero (T : W.Point) : xPoly W T ≠ 0 := by
  cases T with
  | zero => exact poly_ne_zero 3 (by change (4 : ℚ) ≠ 0; norm_num)
  | some => exact poly_ne_zero 4 (by change (1 : ℚ) ≠ 0; exact one_ne_zero)

/-- The two cases in the group law give roots of the two different eliminants. -/
theorem root_of_double {x y : ℚ} (h : W.Nonsingular x y) :
    (xPoly W (2 • Affine.Point.some x y h)).eval x = 0 := by
  rw [two_smul]
  by_cases hy : y = W.negY x y
  · rw [Affine.Point.add_self_of_Y_eq hy, xPoly_zero, eval_denominator h.1,
      sub_eq_zero.mpr hy, zero_pow (by decide : 2 ≠ 0)]
  · rw [Affine.Point.add_self_of_Y_ne hy, xPoly_some, eval_sub, eval_mul, eval_C,
      eval_duplication h.1 hy, sub_self]

/-- Specialise the curve equation at an abscissa, retaining both signs. -/
def yPoly (x : ℚ) : ℚ[X] :=
  poly [-(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆), W.a₁ * x + W.a₃, 1]

theorem yPoly_ne_zero (x : ℚ) : yPoly W x ≠ 0 :=
  poly_ne_zero 2 (by change (1 : ℚ) ≠ 0; exact one_ne_zero)

theorem eval_yPoly_iff (x y : ℚ) : (yPoly W x).eval y = 0 ↔ W.Equation x y := by
  rw [W.equation_iff']
  simp only [yPoly, poly_cons, poly_nil, eval_add, eval_C, eval_mul, eval_X, eval_zero]
  ring_nf

private def liftPoint (x y : ℚ) : Finset W.Point :=
  letI : Decidable (W.Nonsingular x y) := PointStream.nonsingularDec W (x, y)
  if h : W.Nonsingular x y then {.some x y h} else ∅

/-- A finite superset of the entire fibre, including all rational two-torsion
when the target is infinity. No oracle or bound on point heights is required. -/
def candidates (T : W.Point) : Finset W.Point :=
  insert 0 ((AxisGrid.rationalRoots (xPoly W T)).biUnion fun x ↦
    (AxisGrid.rationalRoots (yPoly W x)).biUnion (liftPoint W x))

theorem mem_candidates {U T : W.Point} (h : 2 • U = T) : U ∈ candidates W T := by
  subst T
  cases U with
  | zero => exact Finset.mem_insert_self ..
  | some x y hp =>
    apply Finset.mem_insert_of_mem
    refine Finset.mem_biUnion.mpr ⟨x, (AxisGrid.mem_rationalRoots (xPoly_ne_zero W _)).mpr
      (root_of_double W hp), Finset.mem_biUnion.mpr ⟨y, ?_, ?_⟩⟩
    · exact (AxisGrid.mem_rationalRoots (yPoly_ne_zero W x)).mpr ((eval_yPoly_iff W x y).mpr hp.1)
    · simp [liftPoint, hp]

/-- The last test distinguishes a target from its negative even when both
have the same abscissa. -/
def fibre (T : W.Point) : Finset W.Point :=
  (candidates W T).filter fun U ↦ 2 • U = T

@[simp] theorem mem_fibre {U T : W.Point} : U ∈ fibre W T ↔ 2 • U = T := by
  rw [fibre, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨mem_candidates W h, h⟩⟩

/-- Executable comparison for the quotient by doubles. -/
def same : W.Point → W.Point → Bool := DescentBridge.sameByDivision 2 (candidates W)

theorem same_iff (a b : W.Point) : same W a b = true ↔ ∃ u : W.Point, 2 • u = a - b := by
  rw [same, DescentBridge.sameByDivision, decide_eq_true_eq]
  exact ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, mem_candidates W hu, hu⟩⟩

theorem same_correct : Representative.Correct 2 (same W) :=
  DescentBridge.sameByDivision_correct fun _ ⟨u, hu⟩ ↦ ⟨u, mem_candidates W hu, hu⟩

/-- The scan needs the order of the two-kernel, not the entire torsion subgroup. -/
def twoCard : ℕ := (fibre W 0).card

theorem twoCard_eq : twoCard W = Nat.card (RankCover.killed W.Point 2) := by
  have he : (↑(fibre W 0) : Set W.Point) = (RankCover.killed W.Point 2 : Set W.Point) := by
    ext U
    exact mem_fibre W
  rw [twoCard, ← Set.ncard_coe_finset, he]
  exact (Nat.card_coe_set_eq (RankCover.killed W.Point 2 : Set W.Point)).symm

/-- Each finite stage uses only the coefficients of the model and the budget. -/
def estimate : ℕ → ℕ :=
  RankFromScan.estimate (same W) (PointStream.weierstrass W) (twoCard W)

theorem estimates [AddGroup.FG W.Point] :
    (∀ n, estimate W n ≤ Module.finrank ℤ W.Point) ∧
    ∃ N, ∀ n ≥ N, estimate W n = Module.finrank ℤ W.Point :=
  RankFromScan.estimates (same_correct W) (PointStream.weierstrass_surjective W) (twoCard_eq W)

end HilbertTenth.TwoCosetTest
