import Plane.Delete
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Clearing denominators of a rational plane query

Use the product of the positive reduced denominators on the support (one for the zero
polynomial). Each output coefficient uses the product with its own index removed. No
choice of a common denominator and no division in the integer coefficient ring are needed.
-/
namespace Plane.Clear
open MvPolynomial Plane.Delete

/-- Positive multiplier, not necessarily the smallest common denominator. -/
def scale (f : MvPolynomial (Fin 2) ℚ) : ℕ :=
  ∏ m ∈ f.support, (f.coeff m).den

/-- Integer coefficient, zero also at every exponent outside the support. -/
def scaledCoeff (f : MvPolynomial (Fin 2) ℚ) (m : Fin 2 →₀ ℕ) : ℤ :=
  (f.coeff m).num * ↑(∏ n ∈ f.support.erase m, (f.coeff n).den)

/-- The integer equation submitted in place of the rational query. -/
def clearDenoms (f : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℤ :=
  AddMonoidAlgebra.ofCoeff ⟨f.support, scaledCoeff f, by
    intro m
    have hd : (∏ n ∈ f.support.erase m, (f.coeff n).den) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Rat.den_ne_zero _
    rw [mem_support_iff, scaledCoeff, mul_ne_zero_iff, Rat.num_ne_zero,
      and_iff_left (Int.natCast_ne_zero.mpr hd)]⟩

/-- Rational solutions of the integer equation, not just integral solutions. -/
def intPoints (g : MvPolynomial (Fin 2) ℤ) : Set (ℚ × ℚ) :=
  {p | eval₂ (Int.castRingHom ℚ) ![p.1, p.2] g = 0}

theorem scale_ne_zero (f : MvPolynomial (Fin 2) ℚ) : scale f ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Rat.den_ne_zero _

theorem scale_pos (f : MvPolynomial (Fin 2) ℚ) : 0 < scale f :=
  Nat.pos_of_ne_zero (scale_ne_zero f)

theorem scaledCoeff_cast (f : MvPolynomial (Fin 2) ℚ) (m : Fin 2 →₀ ℕ) :
    (scaledCoeff f m : ℚ) = (scale f : ℚ) * f.coeff m := by
  by_cases hm : m ∈ f.support
  · unfold scaledCoeff scale
    rw [← Finset.mul_prod_erase f.support (fun n ↦ (f.coeff n).den) hm,
      Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
  · have hz : f.coeff m = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hm)
    simp [scaledCoeff, hz]

@[simp] theorem coeff_clearDenoms (f : MvPolynomial (Fin 2) ℚ) (m : Fin 2 →₀ ℕ) :
    (clearDenoms f).coeff m = scaledCoeff f m := rfl

theorem map_clearDenoms (f : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.map (Int.castRingHom ℚ) (clearDenoms f) = C (scale f : ℚ) * f := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_map, coeff_C_mul]
  exact scaledCoeff_cast f m

theorem eval₂_clearDenoms (f : MvPolynomial (Fin 2) ℚ) (v : Fin 2 → ℚ) :
    eval₂ (Int.castRingHom ℚ) v (clearDenoms f) = (scale f : ℚ) * eval v f := by
  rw [← eval_map, map_clearDenoms, map_mul, eval_C]

theorem eval₂_clearDenoms_eq_zero_iff (f : MvPolynomial (Fin 2) ℚ) (v : Fin 2 → ℚ) :
    eval₂ (Int.castRingHom ℚ) v (clearDenoms f) = 0 ↔ eval v f = 0 := by
  rw [eval₂_clearDenoms, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.mpr (scale_ne_zero f))]

@[simp] theorem intPoints_clearDenoms (f : MvPolynomial (Fin 2) ℚ) :
    intPoints (clearDenoms f) = points f := by
  ext p
  exact eval₂_clearDenoms_eq_zero_iff f ![p.1, p.2]

@[simp] theorem points_map_clearDenoms (f : MvPolynomial (Fin 2) ℚ) :
    points (MvPolynomial.map (Int.castRingHom ℚ) (clearDenoms f)) = points f := by
  ext p
  simp only [points, Set.mem_ofPred_eq, eval_map, eval₂_clearDenoms_eq_zero_iff]

@[simp] theorem support_clearDenoms (f : MvPolynomial (Fin 2) ℚ) :
    (clearDenoms f).support = f.support := rfl

@[simp] theorem totalDegree_clearDenoms (f : MvPolynomial (Fin 2) ℚ) :
    (clearDenoms f).totalDegree = f.totalDegree := rfl

/-- A single witness for the multiplier, coefficient identity, solution set and degree. -/
theorem exists_integer_model (f : MvPolynomial (Fin 2) ℚ) :
    ∃ (d : ℕ) (g : MvPolynomial (Fin 2) ℤ), d ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) g = C (d : ℚ) * f ∧
      intPoints g = points f ∧ g.totalDegree = f.totalDegree :=
  ⟨scale f, clearDenoms f, scale_ne_zero f, map_clearDenoms f, intPoints_clearDenoms f,
    totalDegree_clearDenoms f⟩

end Plane.Clear
