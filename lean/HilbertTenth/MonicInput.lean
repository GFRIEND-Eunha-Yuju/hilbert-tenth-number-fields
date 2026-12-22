import HilbertTenth.PowerTable
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# A number field and its power basis from a monic integer polynomial

The input degree and coefficients refer to the original polynomial over `ℤ`.
The quotient and the basis are used only in proofs. `c` gives the reduction row
in ascending degree order, with the sign expected by `PowerTable.table`.
-/

namespace HilbertTenth

open Polynomial Module

/-- A monic integer polynomial certified irreducible after extending scalars to `ℚ`. -/
structure MonicInput where
  f : ℤ[X]
  monic : f.Monic
  irreducible : Irreducible (f.map (algebraMap ℤ ℚ))

namespace MonicInput

variable (p : MonicInput)

abbrev d : ℕ := p.f.natDegree

/-- Lower coefficients, negated to express the top power in the basis. -/
def c (i : Fin p.d) : ℚ := -(p.f.coeff i.val : ℚ)

noncomputable def ratPoly : ℚ[X] := p.f.map (algebraMap ℤ ℚ)

theorem ratPoly_monic : p.ratPoly.Monic := p.monic.map _

theorem natDegree_ratPoly : p.ratPoly.natDegree = p.d := p.monic.natDegree_map _

theorem d_pos : 0 < p.d := p.natDegree_ratPoly ▸ p.irreducible.natDegree_pos

/-- This fact supplies the standard `Field` and `NumberField` instances on `K`. -/
instance : Fact (Irreducible p.ratPoly) := ⟨p.irreducible⟩

abbrev K := AdjoinRoot p.ratPoly

noncomputable def α : p.K := AdjoinRoot.root p.ratPoly

theorem aeval_eq_zero : aeval p.α p.f = 0 :=
  (AdjoinRoot.aeval_eq_of_algebra p.ratPoly p.f).trans AdjoinRoot.mk_self

theorem integral_alpha : IsIntegral ℤ p.α := ⟨p.f, p.monic, p.aeval_eq_zero⟩

/-- Reindex the quotient power basis by the degree before casting the coefficients. -/
noncomputable def b : Basis (Fin p.d) ℚ p.K :=
  (AdjoinRoot.powerBasis' p.ratPoly_monic).basis.reindex (finCongr p.natDegree_ratPoly)

theorem b_apply (i : Fin p.d) : p.b i = p.α ^ i.val := by
  rw [b, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

theorem hb (i : Fin p.d) : IsIntegral ℤ (p.b i) := by
  rw [p.b_apply]
  exact p.integral_alpha.pow _

theorem finrank_eq : finrank ℚ p.K = p.d :=
  (finrank_eq_card_basis p.b).trans (Fintype.card_fin _)

/-- Splitting off the leading monomial leaves exactly the signed lower coefficients. -/
theorem pow_degree : p.α ^ p.d = ∑ i : Fin p.d, (-(p.f.coeff i.val : ℚ)) • p.α ^ i.val := by
  have h : aeval p.α p.ratPoly = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  rw [aeval_eq_sum_range, Finset.sum_range_succ, p.ratPoly_monic.coeff_natDegree,
    one_smul, p.natDegree_ratPoly, Finset.sum_range] at h
  simpa only [ratPoly, coeff_map, algebraMap_int_eq, Int.coe_castRingHom, neg_smul,
    Finset.sum_neg_distrib] using eq_neg_of_add_eq_zero_right h

/-- The multiplicative form of the relation used by `PowerTable.table_spec`. -/
theorem hc : p.α ^ p.d = ∑ i : Fin p.d, (p.c i : p.K) * p.α ^ i.val := by
  have hcast (q : ℚ) : algebraMap ℚ p.K q = (q : p.K) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ p.K) q
  simpa only [c, Algebra.smul_def, hcast] using p.pow_degree

/-- The table computed from the integer coefficients represents multiplication in `K`. -/
theorem table_spec : FieldCoordinates.TableSpec p.b (PowerTable.table p.c) :=
  PowerTable.table_spec p.b p.b_apply p.hc

theorem decode_one : FieldCoordinates.decode p.b (PowerTable.one p.d) = 1 :=
  PowerTable.decode_one p.b p.b_apply

end MonicInput
end HilbertTenth
