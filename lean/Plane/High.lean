import Plane.Height
import Plane.Box
import Mathlib.Tactic.Linarith

/-! # A real height inequality gives an exact, executable list of rational zeros

Only the hypothesis uses real numbers. `Box.search f A B M` filters `Height.box` at radius
`3 ^ (A + B) * M ^ A` by exact evaluation over the rationals. The inequality must hold at
*every* affine rational zero, not merely at one small solution.
-/

namespace Plane.High

open MvPolynomial

/-- A coordinatewise logarithmic height certificate makes the finite search exhaustive.
Both the hypothesis and the target set refer directly to the original polynomial. -/
theorem search_eq_rationalZeros (f : MvPolynomial (Fin 2) ℚ) (A B M : ℕ) (hM : 0 < M)
    (hlog : ∀ x y : ℚ, eval ![x, y] f = 0 →
      max (Height.logHeight x) (Height.logHeight y) ≤
        (A : ℝ) * (1 + Real.log (M : ℝ)) + (B : ℝ)) :
    (↑(Box.search f A B M) : Set (ℚ × ℚ)) = {p : ℚ × ℚ | eval ![p.1, p.2] f = 0} := by
  apply Box.search_eq_points (f := f) (A := A) (B := B) hM
  exact fun p hp ↦ hlog p.1 p.2 hp

/-! ## Regression tests: a nonintegral point, an empty locus and an insufficient box -/

/-- The sparse input for `x² + (y - 1/2)² + c`. -/
private def shifted (c : ℚ) : MvPolynomial (Fin 2) ℚ :=
  Box.ofCoeffs {(2, 0), (0, 2), (0, 1), (0, 0)}
    (fun i j ↦ if i + j = 2 then 1 else if i + j = 1 then -1 else 1 / 4 + c)

private theorem eval_shifted (c x y : ℚ) :
    eval ![x, y] (shifted c) = x ^ 2 + (y - 1 / 2) ^ 2 + c := by
  rw [shifted, Box.eval_ofCoeffs]
  norm_num [Finset.sum_insert]
  ring

/-- The successful tests below have a proved height certificate for `(A,B,M) = (1,0,2)`. -/
private theorem shifted_exact (c : ℚ) (hc : 0 ≤ c) :
    (↑(Box.search (shifted c) 1 0 2) : Set (ℚ × ℚ)) =
      {p : ℚ × ℚ | eval ![p.1, p.2] (shifted c) = 0} := by
  apply search_eq_rationalZeros _ _ _ _ (by decide)
  intro x y h
  rw [eval_shifted] at h
  have hx : x = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x, sq_nonneg (y - 1 / 2)])
  have hy : y = 1 / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    linarith [sq_nonneg x, sq_nonneg (y - 1 / 2)]))
  subst x; subst y
  have half : Height.logHeight (1 / 2) = Real.log 2 := by
    have hn := Rat.num_div_eq_of_coprime (a := 1) (b := 2) (by decide) (by decide)
    have hd := Rat.den_div_eq_of_coprime (a := 1) (b := 2) (by decide) (by decide)
    norm_num at hn hd
    have hd' : (1 / 2 : ℚ).den = 2 := by exact_mod_cast hd
    norm_num [Height.logHeight, hn, hd']
  rw [half]
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  norm_num [Height.logHeight, max_eq_right h2]

#guard Box.search (shifted 0) 1 0 2 == {(0, 1 / 2)}
#guard Box.search (shifted 1) 1 0 2 == ∅
-- Radius one misses the actual zero: this last test makes no global emptiness claim.
#guard Box.search (shifted 0) 0 0 1 == ∅

end Plane.High
