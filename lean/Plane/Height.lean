import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

/-! # From logarithmic height bounds to finite rational search

Only the specification `logHeight` uses real numbers. The search limit and the enumeration
use integer and rational arithmetic, without rounding any real quantity.
-/

namespace Plane.Height

/-- Logarithmic height of a rational in lowest terms. -/
noncomputable def logHeight (x : ℚ) : ℝ := Real.log ((max x.num.natAbs x.den : ℕ) : ℝ)

/-- Integer majorant for `exp (A * (1 + log M) + B)` when `M` is positive. -/
def bound (A B M : ℕ) : ℕ := 3 ^ (A + B) * M ^ A

/-- A logarithmic bound controls both the absolute numerator and the denominator. -/
theorem max_le_bound {A B M : ℕ} {x : ℚ} (hM : 0 < M)
    (hx : logHeight x ≤ (A : ℝ) * (1 + Real.log M) + B) :
    max x.num.natAbs x.den ≤ bound A B M := by
  have hn : 0 < max x.num.natAbs x.den := lt_of_lt_of_le x.den_pos (le_max_right _ _)
  have hb : 0 < bound A B M := by unfold bound; positivity
  have h3 : (1 : ℝ) ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).2 Real.exp_one_lt_three.le
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (Real.log_le_log_iff (by exact_mod_cast hn) (by exact_mod_cast hb)).mp
  refine hx.trans ?_
  rw [bound, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_add]
  calc
    _ = ((A : ℝ) + B) * 1 + A * Real.log M := by ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left h3 (by positivity)) _

/-- Fractions with numerator in `[-T,T]` and denominator in `[1,T]`, deduplicated. -/
def fractions (T : ℕ) : Finset ℚ :=
  -- Keep `Finset.Icc` computable: avoid the noncomputable conditionally complete order.
  letI : Preorder ℤ := Int.instLinearOrder.toPreorder
  ((Finset.Icc (-(T : ℤ)) (T : ℤ)).product (Finset.Icc 1 T)).image
    (fun p => (p.1 : ℚ) / (p.2 : ℚ))

/-- Enumerate all ordered pairs of fractions from the same search range. -/
def box (T : ℕ) : Finset (ℚ × ℚ) := (fractions T).product (fractions T)

/-- The reduced numerator and denominator witness membership in `fractions`. -/
theorem mem_fractions {T : ℕ} {x : ℚ} (hx : max x.num.natAbs x.den ≤ T) :
    x ∈ fractions T := by
  obtain ⟨hnum, hden⟩ := max_le_iff.mp hx
  refine Finset.mem_image.mpr ⟨(x.num, x.den), Finset.mem_product.mpr ⟨?_, ?_⟩, x.num_div_den⟩
  · change x.num ∈ Finset.Icc (-(T : ℤ)) (T : ℤ)
    rw [Finset.mem_Icc]
    omega
  · exact Finset.mem_Icc.mpr ⟨x.den_pos, hden⟩

/-- Completeness of the finite box for coordinatewise integer bounds. -/
theorem mem_box {T : ℕ} {x y : ℚ} (hx : max x.num.natAbs x.den ≤ T)
    (hy : max y.num.natAbs y.den ≤ T) : (x, y) ∈ box T :=
  Finset.mem_product.mpr ⟨mem_fractions hx, mem_fractions hy⟩

/-- Coordinatewise logarithmic bounds suffice for the executable search. -/
theorem mem_box_of_logHeight_le {A B M : ℕ} {x y : ℚ} (hM : 0 < M)
    (hx : logHeight x ≤ (A : ℝ) * (1 + Real.log M) + B)
    (hy : logHeight y ≤ (A : ℝ) * (1 + Real.log M) + B) :
    (x, y) ∈ box (bound A B M) :=
  mem_box (max_le_bound hM hx) (max_le_bound hM hy)

/-- Variant accepting a single bound for the larger of the two heights. -/
theorem mem_box_of_max_logHeight_le {A B M : ℕ} {x y : ℚ} (hM : 0 < M)
    (hxy : max (logHeight x) (logHeight y) ≤ (A : ℝ) * (1 + Real.log M) + B) :
    (x, y) ∈ box (bound A B M) :=
  mem_box_of_logHeight_le hM (max_le_iff.mp hxy).1 (max_le_iff.mp hxy).2

end Plane.Height
