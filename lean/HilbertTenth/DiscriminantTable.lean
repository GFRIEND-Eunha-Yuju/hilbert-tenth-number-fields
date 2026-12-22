import HilbertTenth.TableTrace
import HilbertTenth.RationalMatrix
import HilbertTenth.IntegralBasisBound
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Signed discriminants from rational multiplication tables

The computation needs only the structure constants. For the standard integral
basis it returns the field discriminant. For a rational basis of integral elements
the determinant is still an integer, but can differ by a nonzero square.
-/

namespace HilbertTenth.DiscriminantTable

open FieldCoordinates (MulTable TableSpec)
open Module
open scoped NumberField

variable {d : ℕ}

/-- Determinant of the computed rational trace pairing. -/
def discrRat (t : MulTable d) : ℚ :=
  RationalMatrix.determinant (TableTrace.traceTable t)

/-- Signed integer output. On arbitrary tables this takes the reduced numerator;
`intCast_discr` proves exactness for a certified basis of integral elements. -/
def discr (t : MulTable d) : ℤ := (discrRat t).num

theorem discrRat_eq {K : Type*} [Field K] [Algebra ℚ K]
    (b : Basis (Fin d) ℚ K) {t : MulTable d} (ht : TableSpec b t) :
    discrRat t = Algebra.discr ℚ b := by
  rw [discrRat, RationalMatrix.determinant_eq, TableTrace.traceTable_eq b ht, Algebra.discr_def]

section IntegralBasis

variable (K : Type*) [Field K] [NumberField K] {t : MulTable (finrank ℚ K)}
  (ht : TableSpec (IntegralBasisBound.integralBasis K) t)

include ht

/-- Reindexing the standard integral basis does not change its discriminant. -/
theorem discrRat_eq_of_integralBasis : discrRat t = (NumberField.discr K : ℚ) := by
  rw [discrRat_eq _ ht, IntegralBasisBound.integralBasis, Basis.coe_reindex,
    Algebra.discr_reindex, NumberField.coe_discr]

/-- Compute the signed field discriminant from the integral basis table. -/
theorem discr_eq_of_integralBasis : discr t = NumberField.discr K := by
  rw [discr, discrRat_eq_of_integralBasis K ht, Rat.num_intCast]

end IntegralBasis

section IntegralElements

variable {K : Type*} [Field K] [NumberField K]
  (b : Basis (Fin d) ℚ K) {t : MulTable d} (ht : TableSpec b t)

include ht

/-- Nondegeneracy needs a basis, not integrality of the basis elements. -/
theorem discrRat_ne_zero : discrRat t ≠ 0 := by
  rw [discrRat_eq b ht]
  exact Algebra.discr_not_zero_of_basis ℚ b

theorem discr_ne_zero : discr t ≠ 0 := by
  rw [discr, ne_eq, Rat.num_eq_zero]
  exact discrRat_ne_zero b ht

/-- The columns of the change-of-basis matrix are integral coordinates. Its
integer determinant, squared, accounts for the difference of discriminants. -/
theorem discrRat_eq_sq_mul (hb : ∀ i, IsIntegral ℤ (b i)) :
    ∃ m : ℤ, discrRat t = ((m ^ 2 * NumberField.discr K : ℤ) : ℚ) := by
  let e := (NumberField.integralBasis K).indexEquiv b
  let c := (NumberField.integralBasis K).reindex e
  have hcoeff (i j : Fin d) : IsIntegral ℤ (c.toMatrix b i j) := by
    let x : 𝓞 K := ⟨b j, hb j⟩
    simp only [c, Basis.toMatrix_apply, Basis.repr_reindex_apply]
    change IsIntegral ℤ ((NumberField.integralBasis K).repr (algebraMap (𝓞 K) K x) (e.symm i))
    rw [NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hcoeff)
  change (m : ℚ) = (c.toMatrix b).det at hm
  have hc : Algebra.discr ℚ c = (NumberField.discr K : ℚ) := by
    dsimp only [c]
    rw [Basis.coe_reindex, Algebra.discr_reindex, NumberField.coe_discr]
  refine ⟨m, ?_⟩
  rw [discrRat_eq b ht, ← c.toMatrix_map_vecMul b, Algebra.discr_of_matrix_vecMul,
    hc, ← hm, Int.cast_mul, Int.cast_pow]

/-- No denominator is lost when taking the numerator for an integral family. -/
theorem intCast_discr (hb : ∀ i, IsIntegral ℤ (b i)) : (discr t : ℚ) = discrRat t := by
  obtain ⟨m, hm⟩ := discrRat_eq_sq_mul b ht hb
  rw [discr, hm, Rat.num_intCast]

/-- Such a basis need not generate the whole ring of integers over `ℤ`. -/
theorem discr_eq_sq_mul (hb : ∀ i, IsIntegral ℤ (b i)) :
    ∃ m : ℤ, m ≠ 0 ∧ discr t = m ^ 2 * NumberField.discr K := by
  obtain ⟨m, hm⟩ := discrRat_eq_sq_mul b ht hb
  have heq : discr t = m ^ 2 * NumberField.discr K := by
    rw [discr, hm, Rat.num_intCast]
  refine ⟨m, ?_, heq⟩
  intro h
  exact discr_ne_zero b ht (by simp [heq, h])

theorem discr_dvd (hb : ∀ i, IsIntegral ℤ (b i)) : NumberField.discr K ∣ discr t := by
  obtain ⟨m, _, hm⟩ := discr_eq_sq_mul b ht hb
  exact ⟨m ^ 2, hm.trans (mul_comm _ _)⟩

/-- An upper bound on the absolute field discriminant from the integer output. -/
theorem abs_discr_le (hb : ∀ i, IsIntegral ℤ (b i)) : |NumberField.discr K| ≤ |discr t| :=
  Int.le_of_dvd (abs_pos.mpr (discr_ne_zero b ht)) ((abs_dvd_abs _ _).mpr (discr_dvd b ht hb))

/-- The same bound directly in terms of the rational trace determinant. -/
theorem abs_discr_le_det (hb : ∀ i, IsIntegral ℤ (b i)) :
    |(NumberField.discr K : ℚ)| ≤ |RationalMatrix.determinant (TableTrace.traceTable t)| := by
  change _ ≤ |discrRat t|
  rw [← intCast_discr b ht hb, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le]
  exact abs_discr_le b ht hb

end IntegralElements

end HilbertTenth.DiscriminantTable
