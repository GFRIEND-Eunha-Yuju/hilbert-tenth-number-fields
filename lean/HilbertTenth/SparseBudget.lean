import HilbertTenth.AbsoluteHeight
import HilbertTenth.CoordinateEncode
import Mathlib.Algebra.BigOperators.Fin

/-!
# A coefficient height budget from sparse coordinate rows

Use row *positions* as summation indices, so identical rows count with multiplicity.
For each monomial, every position contributes its decoded scalar or zero. The absolute
height inequality for this sum costs a single factor of the row count, independently of
cancellation. Only the original vectors need bounds; the algorithm uses no field operations.
-/

namespace HilbertTenth.SparseBudget

open FieldCoordinates (Coord decode)
open AbsoluteHeight (absoluteLogHeight absoluteLogHeight_le_iff)

variable {d : ℕ}

section Budget

variable (C : Coord d → ℕ)

/-- Natural multiplicative budget shared by all coefficients, computed entirely on rows. -/
def budget (s : CoordinateEquation d) : ℕ :=
  max 1 s.rows.length * (s.rows.map fun r => C r.2.2).prod

@[simp] theorem budget_empty : budget C ⟨[]⟩ = 1 := by simp [budget]

theorem budget_pos_of_rows (s : CoordinateEquation d) (hC : ∀ r ∈ s.rows, 0 < C r.2.2) :
    0 < budget C s := by
  rw [budget, ← Fin.prod_univ_fun_getElem]
  exact Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    (Finset.prod_pos fun i _ => hC _ (s.rows.get_mem i))

theorem budget_pos (hC : ∀ v, 0 < C v) (s : CoordinateEquation d) : 0 < budget C s :=
  budget_pos_of_rows C s fun r _ => hC r.2.2

end Budget

variable {K : Type*} [Field K]

/-- Coefficient extraction before any normalization. In particular, a repeated exponent
contributes once per occurrence, and the formula does not require membership in the support. -/
theorem coeff_decode [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K) (s : CoordinateEquation d)
    (m : Fin 2 →₀ ℕ) :
    (CoordinateEncode.decode b s).coeff m = ∑ i : Fin s.rows.length,
      if Finsupp.single (0 : Fin 2) s.rows[i.val].1 + Finsupp.single 1 s.rows[i.val].2.1 = m
      then decode b s.rows[i.val].2.2 else 0 := by
  simp only [CoordinateEncode.decode, CoordinateEquation.decode, CoordinateEquation.decodeSparse,
    SparseEquation.decode, List.map_map, Function.comp_def,
    MvPolynomial.C_mul_X_pow_eq_monomial, ← MvPolynomial.monomial_add_single]
  rw [← Fin.sum_univ_fun_getElem, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]

variable [NumberField K]

/-- A discrete form of the finite-sum height inequality. The number field degree cancels
against the normalization of absolute height. The empty sum receives budget one. -/
theorem absoluteLogHeight_sum_le_log {n : ℕ} (x : Fin n → K) (B : Fin n → ℕ)
    (hB : ∀ i, 0 < B i) (hx : ∀ i, absoluteLogHeight (x i) ≤ Real.log (B i)) :
    absoluteLogHeight (∑ i, x i) ≤ Real.log ((max 1 n * ∏ i, B i : ℕ) : ℝ) := by
  have hn : 0 < max 1 n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hp : 0 < ∏ i, B i := Finset.prod_pos fun i _ => hB i
  have hlog : Real.log ((max 1 n : ℕ) : ℝ) = Real.log n := by
    rcases n.eq_zero_or_pos with rfl | h
    · simp
    · rw [max_eq_right h]
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr hp.ne'),
    hlog, Nat.cast_prod, Real.log_prod (f := fun i => (B i : ℝ))
      (fun i _ => Nat.cast_ne_zero.mpr (hB i).ne'), absoluteLogHeight_le_iff, mul_add,
    Finset.mul_sum]
  have h := Height.logHeight₁_sum_le Finset.univ x
  rw [NumberField.totalWeight_eq_finrank, Finset.card_univ, Fintype.card_fin] at h
  exact h.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
    absoluteLogHeight_le_iff.mp (hx i)))

variable (b : Module.Basis (Fin d) ℚ K) (C : Coord d → ℕ)

/-- It suffices to know the scalar estimates on the entries of this particular input. -/
theorem coeff_decode_le_log_of_rows (s : CoordinateEquation d) (hC : ∀ r ∈ s.rows, 0 < C r.2.2)
    (h : ∀ r ∈ s.rows, absoluteLogHeight (decode b r.2.2) ≤ Real.log (C r.2.2))
    (m : Fin 2 →₀ ℕ) :
    absoluteLogHeight ((CoordinateEncode.decode b s).coeff m) ≤ Real.log (budget C s) := by
  rw [coeff_decode, budget, ← Fin.prod_univ_fun_getElem]
  refine absoluteLogHeight_sum_le_log _ _ (fun i => hC _ (s.rows.get_mem i)) ?_
  intro i
  split
  · exact h _ (s.rows.get_mem i)
  · rw [absoluteLogHeight, Height.logHeight₁_zero, zero_div]
    exact Real.log_natCast_nonneg _

/-- A vector bound valid for the whole basis presentation gives a uniform coefficient bound. -/
theorem coeff_decode_le_log (hC : ∀ v, 0 < C v)
    (h : ∀ v, absoluteLogHeight (decode b v) ≤ Real.log (C v))
    (s : CoordinateEquation d) (m : Fin 2 →₀ ℕ) :
    absoluteLogHeight ((CoordinateEncode.decode b s).coeff m) ≤ Real.log (budget C s) :=
  coeff_decode_le_log_of_rows b C s (fun r _ => hC r.2.2) (fun r _ => h r.2.2) m

/-- Specialization to an original polynomial via the semantic encoding map. -/
theorem coeff_encode_le_log (hC : ∀ v, 0 < C v)
    (h : ∀ v, absoluteLogHeight (decode b v) ≤ Real.log (C v))
    (F : MvPolynomial (Fin 2) K) (m : Fin 2 →₀ ℕ) :
    absoluteLogHeight (F.coeff m) ≤ Real.log (budget C (CoordinateEncode.encode b F)) := by
  simpa only [CoordinateEncode.decode_encode] using
    coeff_decode_le_log b C hC h (CoordinateEncode.encode b F) m

end HilbertTenth.SparseBudget
