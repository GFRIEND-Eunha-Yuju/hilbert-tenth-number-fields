import HilbertTenth.FieldCoordinates
import Mathlib.RingTheory.Trace.Basic

/-!
# Trace pairing from rational structure constants

The diagonal of multiplication by `b i` has entries `t i k k`.  The trace of
`b i * b j` is then the dot product of its coordinates with the basis traces.
Only the correctness proofs use the field, its basis, or the abstract trace.
-/

namespace HilbertTenth.TableTrace

open FieldCoordinates (MulTable TableSpec tableSpec_iff basisTable_apply decode_eq_sum)

variable {d : ℕ}

/-- Sum the diagonal of the left multiplication matrix for basis element `i`. -/
def basisTrace (t : MulTable d) (i : Fin d) : ℚ := ∑ k, t i k k

/-- Compute the trace pairing using only rational data. Tabulate the basis
traces outside the two entry indices so the resulting function can share them. -/
def traceTable (t : MulTable d) : Fin d → Fin d → ℚ :=
  let tr := Vector.ofFn (basisTrace t)
  fun i j => ∑ k : Fin d, t i j k * tr[k.val]

theorem traceTable_apply (t : MulTable d) (i j : Fin d) :
    traceTable t i j = ∑ k, t i j k * basisTrace t k := by
  simp [traceTable]

variable {K : Type*} [Field K] [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K)
  {t : MulTable d} (ht : TableSpec b t)

include ht

/-- Each diagonal sum agrees with the field trace of the corresponding basis element. -/
theorem basisTrace_eq (i : Fin d) : basisTrace t i = Algebra.trace ℚ K (b i) := by
  rw [(tableSpec_iff b t).mp ht, Algebra.trace_eq_matrix_trace b]
  simp only [basisTrace, basisTable_apply, Matrix.trace, Matrix.diag_apply,
    Algebra.leftMulMatrix_eq_repr_mul]

/-- Linearity of the field trace transfers the calculation to products. -/
theorem traceTable_entry (i j : Fin d) :
    traceTable t i j = Algebra.trace ℚ K (b i * b j) := by
  rw [traceTable_apply, ← ht i j, decode_eq_sum]
  simp only [map_sum, map_smul, smul_eq_mul, basisTrace_eq b ht]

/-- The computed rational matrix is the trace matrix used for coordinate recovery. -/
theorem traceTable_eq : Matrix.of (traceTable t) = Algebra.traceMatrix ℚ b := by
  ext i j
  exact traceTable_entry b ht i j

end HilbertTenth.TableTrace
