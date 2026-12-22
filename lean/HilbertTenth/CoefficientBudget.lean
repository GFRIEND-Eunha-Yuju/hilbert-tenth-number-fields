import HilbertTenth.AbsoluteHeight
import HilbertTenth.HeightFromList
import HilbertTenth.TableRadius

/-!
# Absolute logarithmic height of a single coefficient

Use the mass of the cleared pair `[D * decode b v : D]` before any conversion
of a logarithm to an integer. Integral basis elements control the finite places;
the multiplication table controls all infinite places. The field degree in the
relative bound cancels exactly in the absolute height.
-/

namespace HilbertTenth.CoefficientBudget

open FieldCoordinates (Coord MulTable TableSpec decode)
open AbsoluteHeight (absoluteLogHeight)

variable {d : ℕ}

/-- Maximum of the common denominator and the weighted sum of the absolute
cleared coefficients. Only rational and integer arithmetic is used. -/
def C (t : MulTable d) (v : Coord d) : ℕ :=
  HeightFromList.mass (TableRadius.radius t) v

theorem C_pos (t : MulTable d) (v : Coord d) : 0 < C t v :=
  HeightFromList.mass_pos _ _

theorem one_le_C (t : MulTable d) (v : Coord d) : 1 ≤ C t v := C_pos t v

@[simp] theorem C_zero (t : MulTable d) : C t 0 = 1 := by
  simp [C, HeightFromList.mass, HeightFromList.commonDen, HeightFromList.scaledCoeff]
  exact Nat.eq_one_of_dvd_one (Finset.lcm_dvd fun _ _ => dvd_rfl)

variable {K : Type*} [Field K] [NumberField K] (b : Module.Basis (Fin d) ℚ K)
  {t : MulTable d}

/-- Each basis element need only be integral; no maximal order basis is required. -/
theorem absoluteLogHeight_decode_le_log (ht : TableSpec b t) (hb : ∀ i, IsIntegral ℤ (b i))
    (v : Coord d) : absoluteLogHeight (decode b v) ≤ Real.log (C t v) := by
  rw [AbsoluteHeight.absoluteLogHeight_le_iff, Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact HeightFromList.logHeight₁_decode_le_log b hb (TableRadius.norm_basis_le_radius ht) v

/-- Enlarge a coefficient budget by comparing natural numbers alone. -/
theorem absoluteLogHeight_decode_le_log_of_le (ht : TableSpec b t) (hb : ∀ i, IsIntegral ℤ (b i))
    {v : Coord d} {B : ℕ} (h : C t v ≤ B) : absoluteLogHeight (decode b v) ≤ Real.log B :=
  (absoluteLogHeight_decode_le_log b ht hb v).trans
    (Real.log_le_log (Nat.cast_pos.mpr (C_pos t v)) (Nat.cast_le.mpr h))

end HilbertTenth.CoefficientBudget
