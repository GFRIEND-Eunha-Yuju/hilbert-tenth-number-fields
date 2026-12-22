import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Recovering rational coordinates from scaled traces

The computation takes only rational data: a nonzero scale, a left inverse of the
trace matrix, and the measured traces. The basis supplies finite dimensionality;
separability over `ℚ` then gives an inverse without an extra hypothesis.
-/

namespace HilbertTenth.TraceRecovery

variable {d : ℕ}

/-- Apply the supplied rational matrix to the trace vector and undo the scale. -/
def recover (c : ℚ) (M : Matrix (Fin d) (Fin d) ℚ) (t : Fin d → ℚ) (j : Fin d) : ℚ :=
  c⁻¹ * ∑ i, M j i * t i

variable {K : Type*} [Field K] [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K)

/-- The row and column convention for the trace pairing. -/
theorem traceMatrix_entry (i j : Fin d) :
    Algebra.traceMatrix ℚ b i j = Algebra.trace ℚ K (b i * b j) := rfl

/-- Any certified left inverse recovers the entire coordinate vector. -/
theorem recover_eq (a : K) {c : ℚ} (hc : c ≠ 0)
    {M : Matrix (Fin d) (Fin d) ℚ} (hM : M * Algebra.traceMatrix ℚ b = 1)
    {t : Fin d → ℚ} (ht : ∀ i, t i = Algebra.trace ℚ K (algebraMap ℚ K c * a * b i)) :
    recover c M t = b.equivFun a := by
  have ht' : t = (Algebra.traceMatrix ℚ b).mulVec (b.equivFun (c • a)) := by
    rw [Algebra.traceMatrix_of_basis_mulVec, Algebra.smul_def]
    exact funext ht
  have h : M.mulVec t = c • b.equivFun a := by
    rw [ht', Matrix.mulVec_mulVec, hM, Matrix.one_mulVec, map_smul]
  funext j
  change c⁻¹ * M.mulVec t j = _
  rw [h, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hc]

/-- In particular the `j`-th coefficient is the dot product with row `j`, divided by `c`. -/
theorem coordinate_eq (a : K) {c : ℚ} (hc : c ≠ 0)
    {M : Matrix (Fin d) (Fin d) ℚ} (hM : M * Algebra.traceMatrix ℚ b = 1)
    {t : Fin d → ℚ} (ht : ∀ i, t i = Algebra.trace ℚ K (algebraMap ℚ K c * a * b i))
    (j : Fin d) : b.repr a j = c⁻¹ * ∑ i, M j i * t i :=
  (congrFun (recover_eq b a hc hM ht) j).symm

/-- The trace pairing of a rational basis has nonzero determinant. -/
theorem traceMatrix_det_ne_zero : (Algebra.traceMatrix ℚ b).det ≠ 0 := by
  letI : FiniteDimensional ℚ K := b.finiteDimensional_of_finite
  rw [Algebra.traceMatrix_of_basis]
  exact det_traceForm_ne_zero b

/-- Invertibility follows from the basis alone. -/
theorem traceMatrix_isUnit : IsUnit (Algebra.traceMatrix ℚ b) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (traceMatrix_det_ne_zero b))

/-- With the canonical inverse, the only data conditions are the scale and trace equations. -/
theorem recover_inv_eq (a : K) {c : ℚ} (hc : c ≠ 0)
    {t : Fin d → ℚ} (ht : ∀ i, t i = Algebra.trace ℚ K (algebraMap ℚ K c * a * b i)) :
    recover c (Algebra.traceMatrix ℚ b)⁻¹ t = b.equivFun a :=
  recover_eq b a hc (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (traceMatrix_det_ne_zero b))) ht

end HilbertTenth.TraceRecovery
