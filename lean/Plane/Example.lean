import Mathlib.NumberTheory.FLT.Four
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two affine models and the rational points lost by passing to a slope chart

These are arithmetic statements in coordinates, independent of any rank or descent oracle.
The fourth-power obstruction used below is Mathlib's integer theorem `not_fermat_42`.
-/
namespace Plane.Example

/-- A positive factor of a square, coprime to the other factor, is a square. -/
private theorem square_factor {a b c : ℤ} (ha : 0 < a) (h : IsCoprime a b)
    (he : a * b = c ^ 2) : ∃ u : ℤ, a = u ^ 2 ∧ u ≠ 0 := by
  obtain ⟨u, hu⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp h) he
  have hsq := hu.resolve_right (ne_of_gt (lt_of_le_of_lt (neg_nonpos.mpr (sq_nonneg u)) ha))
  refine ⟨u, hsq, ?_⟩
  intro hz
  rw [hz, zero_pow (by decide : 2 ≠ 0)] at hsq
  exact ha.ne' hsq

/-- For reduced positive `a/b`, the reduced fraction `(a²+b²)/(ab)` cannot be a square. -/
theorem reduced_fraction_ne_square {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hab : IsCoprime a b) (t : ℚ) :
    ((↑(a ^ 2 + b ^ 2 : ℤ) : ℚ) / ↑(a * b)) ≠ t ^ 2 := by
  intro h
  have hcop := Int.isCoprime_iff_nat_coprime.mp (Int.isCoprime_of_sq_sum' hab)
  have hn := Rat.num_div_eq_of_coprime (mul_pos ha hb) hcop
  have hd := Rat.den_div_eq_of_coprime (mul_pos ha hb) hcop
  rw [h, Rat.num_pow] at hn
  rw [h, Rat.den_pow, Nat.cast_pow] at hd
  obtain ⟨u, hu, hu0⟩ := square_factor ha hab hd.symm
  rw [mul_comm a b] at hd
  obtain ⟨v, hv, hv0⟩ := square_factor hb hab.symm hd.symm
  apply not_fermat_42 (c := t.num) hu0 hv0
  rw [hu, hv] at hn
  rw [hn]
  ring

/-- The affine cubic `U` has no rational point. -/
theorem U_no_point (x t : ℚ) : x * t ^ 2 ≠ x ^ 2 + 1 := by
  intro h
  have hx : 0 < x := by
    by_contra! hle
    have hnon := mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg t)
    linarith [sq_nonneg x]
  have ha := Rat.num_pos.mpr hx
  have hb : (0 : ℤ) < x.den := by exact_mod_cast x.den_pos
  have hab : IsCoprime x.num (x.den : ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa using x.reduced
  apply reduced_fraction_ne_square ha hb hab t
  have hfrac : (x.num : ℚ) / x.den * t ^ 2 = ((x.num : ℚ) / x.den) ^ 2 + 1 := by
    rw [Rat.num_div_den]; exact h
  have ha' : (x.num : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  push_cast
  field_simp at hfrac ⊢
  linarith

/-- Rational point set of `U`, in the original affine coordinates. -/
theorem U_points : {p : ℚ × ℚ | p.1 * p.2 ^ 2 = p.1 ^ 2 + 1} = ∅ := by
  ext p
  exact iff_of_false (U_no_point p.1 p.2) id

/-- On the affine Weierstrass model the only rational point is `(0,0)`. -/
theorem E_iff (x y : ℚ) : y ^ 2 = x ^ 3 + x ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · subst x
      simpa using h
    · exfalso
      apply U_no_point x (y / x)
      field_simp
      linarith
  · rintro ⟨rfl, rfl⟩; norm_num

/-- The coordinate substitution is reversible away from `x = -1`. -/
theorem A_chart {x v : ℚ} (hx : x + 1 ≠ 0) :
    x * v ^ 2 = (x + 1) ^ 2 * (x ^ 2 + 1) ↔ x * (v / (x + 1)) ^ 2 = x ^ 2 + 1 := by
  field_simp

/-- The quartic `A` has exactly one rational point, on the exceptional fibre. -/
theorem A_iff (x v : ℚ) :
    x * v ^ 2 = (x + 1) ^ 2 * (x ^ 2 + 1) ↔ x = -1 ∧ v = 0 := by
  constructor
  · intro h
    by_cases hx : x + 1 = 0
    · have he : x = -1 := by linarith
      subst x
      norm_num at h ⊢
      exact h
    · exact (U_no_point _ _ ((A_chart hx).mp h)).elim
  · rintro ⟨rfl, rfl⟩; norm_num

/-- Rational point set of the affine quartic. -/
theorem A_points :
    {p : ℚ × ℚ | p.1 * p.2 ^ 2 = (p.1 + 1) ^ 2 * (p.1 ^ 2 + 1)} = {(-1, 0)} := by
  ext ⟨x, v⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, A_iff]

/-- The fibre of the chart above `(-1,0)` requires `t² = -2`. -/
theorem A_no_lift : ¬ ∃ t : ℚ, (-1 : ℚ) * t ^ 2 = (-1 : ℚ) ^ 2 + 1 ∧ (-1 + 1) * t = 0 := by
  rintro ⟨t, ht, _⟩
  linarith [sq_nonneg t]

/-- The strict transform in the chart `y = x*t`, before restricting to `x = 0`. -/
theorem slope_chart (x t : ℚ) (hx : x ≠ 0) :
    (x * t) ^ 2 = x ^ 2 * (x ^ 5 - 1) ↔ t ^ 2 = x ^ 5 - 1 := by
  rw [mul_pow, mul_right_inj' (pow_ne_zero 2 hx)]

/-- The origin lies on `y² = x²(x⁵-1)`, but has no rational strict-transform slope. -/
theorem origin_no_slope :
    (0 : ℚ) ^ 2 = 0 ^ 2 * (0 ^ 5 - 1) ∧ ¬ ∃ t : ℚ, t ^ 2 = 0 ^ 5 - 1 := by
  constructor
  · norm_num
  · rintro ⟨t, ht⟩
    norm_num at ht
    linarith [sq_nonneg t]

/-- Translate `A` by its rational point and scale both variables by `s`.
The degree-two part in `s` is `-(v² + 2u²)`; constant and linear parts vanish. -/
theorem A_expansion (s u v : ℚ) :
    (s * u - 1) * (s * v) ^ 2 - ((s * u - 1) + 1) ^ 2 * ((s * u - 1) ^ 2 + 1) =
      s ^ 2 * (-(v ^ 2 + 2 * u ^ 2) + s * (u * v ^ 2 + 2 * u ^ 3) - s ^ 2 * u ^ 4) := by
  ring

/-- No nonzero rational direction, including the vertical one, lies on the tangent cone. -/
theorem A_tangent_cone (u v : ℚ) : v ^ 2 + 2 * u ^ 2 = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have hu : u ^ 2 = 0 := by linarith [sq_nonneg u, sq_nonneg v]
    have hv : v ^ 2 = 0 := by linarith
    exact ⟨sq_eq_zero_iff.mp hu, sq_eq_zero_iff.mp hv⟩
  · rintro ⟨rfl, rfl⟩; norm_num

end Plane.Example
