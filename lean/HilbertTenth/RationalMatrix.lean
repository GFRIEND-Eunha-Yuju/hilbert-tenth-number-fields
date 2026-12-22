import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Inverting finite rational matrices

The computation uses rational arithmetic, finite folds and smaller matrices.
Mathlib determinants and adjugates appear only in the correctness proofs.
-/

namespace HilbertTenth.RationalMatrix

/- The standard rational normalization proof in this toolchain depends on choice.
Reprove reduction by the gcd so even the proof fields of our data avoid choice. -/
private def reduceFraction (a : ℤ) (b : ℕ) (hb : b ≠ 0) : ℚ where
  num := a / (a.natAbs.gcd b : ℤ)
  den := b / a.natAbs.gcd b
  den_nz := Nat.ne_of_gt (Nat.div_gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hb))
  reduced := by
    have hg := Nat.gcd_pos_of_pos_right a.natAbs (Nat.pos_of_ne_zero hb)
    have hd := Nat.gcd_dvd_left a.natAbs b
    have hz : (a.natAbs.gcd b : ℤ) ∣ a := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hd)
    have he : (a / (a.natAbs.gcd b : ℤ)).natAbs = a.natAbs / a.natAbs.gcd b := by
      apply Nat.mul_right_cancel hg
      rw [Nat.div_mul_cancel hd]
      have h := congrArg Int.natAbs (Int.ediv_mul_cancel hz)
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h
      exact h
    rw [he]
    exact Nat.coprime_div_gcd_div_gcd hg

private def addQ (x y : ℚ) : ℚ :=
  reduceFraction (x.num * y.den + y.num * x.den) (x.den * y.den)
    (Nat.mul_ne_zero x.den_nz y.den_nz)

private def mulQ (x y : ℚ) : ℚ :=
  reduceFraction (x.num * y.num) (x.den * y.den) (Nat.mul_ne_zero x.den_nz y.den_nz)

private theorem addQ_eq (x y : ℚ) : addQ x y = x + y := by
  rw [Rat.add_def, Rat.normalize_eq]
  rfl

private theorem mulQ_eq (x y : ℚ) : mulQ x y = x * y := by
  rw [Rat.mul_def, Rat.normalize_eq]
  rfl

private def signed (k : ℕ) (x : ℚ) : ℚ := if k % 2 = 0 then x else -x

private theorem signed_eq (k : ℕ) (x : ℚ) : signed k x = (-1 : ℚ) ^ k * x := by
  rw [signed, neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

private def sumQ {n : ℕ} (f : Fin n → ℚ) : ℚ := Fin.foldr n (fun i z => addQ (f i) z) 0

private theorem sumQ_eq {n : ℕ} (f : Fin n → ℚ) : sumQ f = ∑ i, f i := by
  induction n with
  | zero => simp [sumQ]
  | succ n ih =>
    rw [sumQ, Fin.foldr_succ, addQ_eq, Fin.sum_univ_succ, ← ih]
    rfl

/-- Expand along the first row, skipping zero entries before visiting a minor. -/
def determinant : {d : ℕ} → (Fin d → Fin d → ℚ) → ℚ
  | 0, _ => 1
  | n + 1, A =>
    sumQ fun j : Fin (n + 1) => if A 0 j = 0 then 0 else
      mulQ (signed j.val (A 0 j)) (determinant (fun r c : Fin n => A r.succ (j.succAbove c)))

/-- Transposed cofactors: entry `(i,j)` deletes row `j` and column `i`. -/
def adjugate : {d : ℕ} → (Fin d → Fin d → ℚ) → Fin d → Fin d → ℚ
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, A => fun i j =>
    signed (j.val + i.val) (determinant (fun r c : Fin n => A (j.succAbove r) (i.succAbove c)))

variable {d : ℕ} (A : Fin d → Fin d → ℚ)

/-- Total rational inverse, returning the zero matrix when the determinant vanishes. -/
def inverse : Fin d → Fin d → ℚ :=
  let scale := (determinant A)⁻¹
  fun i j => mulQ scale (adjugate A i j)

theorem determinant_eq : determinant A = (Matrix.of A).det := by
  induction d with
  | zero => rw [determinant, Matrix.det_fin_zero]
  | succ n ih =>
    rw [determinant, sumQ_eq, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.of_apply]
    split
    · rename_i h
      rw [h, mul_zero, zero_mul]
    · rw [mulQ_eq, signed_eq, ih]
      rfl

theorem adjugate_eq : Matrix.of (adjugate A) = (Matrix.of A).adjugate := by
  cases d with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    ext i j
    dsimp only [Matrix.of_apply, adjugate]
    rw [signed_eq, determinant_eq, Matrix.adjugate_fin_succ_eq_det_submatrix]
    rfl

theorem inverse_eq : Matrix.of (inverse A) = (Matrix.of A).det⁻¹ • (Matrix.of A).adjugate := by
  rw [← determinant_eq, ← adjugate_eq]
  ext i j
  exact mulQ_eq _ _

theorem inverse_mul (h : (Matrix.of A).det ≠ 0) :
    Matrix.of (inverse A) * Matrix.of A = 1 := by
  rw [inverse_eq, smul_mul_assoc, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem mul_inverse (h : (Matrix.of A).det ≠ 0) :
    Matrix.of A * Matrix.of (inverse A) = 1 := by
  rw [inverse_eq, mul_smul_comm, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem inverse_of_det_eq_zero (h : (Matrix.of A).det = 0) :
    Matrix.of (inverse A) = 0 := by
  rw [inverse_eq, h, inv_zero, zero_smul]

end HilbertTenth.RationalMatrix
