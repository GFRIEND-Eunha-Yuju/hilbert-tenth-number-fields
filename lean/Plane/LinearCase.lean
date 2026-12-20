import Plane.Decision
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Direct classification in total degree at most one

The degree bound forces the three-term expansion over both input rings. On a
line the free coordinate gives an exact parametrization, including vertical
lines. Neither factorization nor a geometric point certificate is needed.
-/

namespace Plane.LinearCase

open MvPolynomial Decision Classify Delete

/-- The polynomial expression is only used in specifications and proofs. -/
noncomputable def affine {R : Type*} [CommRing R] (a b c : R) : MvPolynomial (Fin 2) R :=
  C a * X 0 + C b * X 1 + C c

/-- Explicit finite support keeps coefficient lookup executable. -/
def unitExp (i : Fin 2) : Fin 2 →₀ ℕ :=
  ⟨{i}, fun j ↦ if i = j then 1 else 0, by intro j; simp [eq_comm]⟩

theorem unitExp_eq (i : Fin 2) : unitExp i = Finsupp.single i 1 := by
  ext j
  simp [unitExp, Finsupp.single_apply]

/-- Read the two linear coefficients by their actual exponent vectors. -/
def slope {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) (i : Fin 2) : R :=
  f.coeff (unitExp i)

theorem support_cases {R : Type*} [CommRing R] {f : MvPolynomial (Fin 2) R}
    (h : f.totalDegree ≤ 1) {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) :
    m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 := by
  have hs := (le_totalDegree hm).trans h
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hs
  have cases' : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨
      (m 0 = 0 ∧ m 1 = 1) := by omega
  rcases cases' with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · left; ext i; fin_cases i <;> simp [hx, hy]
  · right; left; ext i; fin_cases i <;> simp [hx, hy]
  · right; right; ext i; fin_cases i <;> simp [hx, hy]

/-- Recognition is a theorem, not an input to the classifier. -/
theorem expansion {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R)
    (h : f.totalDegree ≤ 1) : f = affine (slope f 0) (slope f 1) (f.coeff 0) := by
  apply MvPolynomial.ext
  intro m
  have hn (i : Fin 2) : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single i 1 := by
    exact Ne.symm (by simp)
  by_cases hm : m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1
  · rcases hm with rfl | rfl | rfl <;>
      simp [affine, slope, unitExp_eq, hn, coeff_C_mul, coeff_X, coeff_C, Finsupp.single_eq_single_iff]
  · have hz := notMem_support_iff.mp (mt (support_cases h) hm)
    push Not at hm
    simp [affine, coeff_C_mul, coeff_X, coeff_C, hm.1.symm, hm.2.1.symm, hm.2.2.symm, hz]

/-- Solve for the first coordinate if possible, otherwise for the second. -/
def param (a b c t : ℚ) : Point :=
  if a = 0 then (t, -c / b) else (-(b * t + c) / a, t)

theorem param_injective (a b c : ℚ) : Function.Injective (param a b c) := by
  intro s t he
  by_cases ha : a = 0
  · simpa [param, ha] using congrArg Prod.fst he
  · simpa [param, ha] using congrArg Prod.snd he

theorem range_param {a b c : ℚ} (h : a ≠ 0 ∨ b ≠ 0) :
    Set.range (param a b c) = points (affine a b c) := by
  ext ⟨x, y⟩
  simp only [Set.mem_range, points, Set.mem_ofPred_eq, affine, map_add, map_mul,
    eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases ha : a = 0
  · have hb := h.resolve_left (not_not.mpr ha)
    simp [param, ha, div_eq_iff hb, neg_eq_iff_add_eq_zero, mul_comm y b, add_comm c]
  · simp only [param, ite_eq_right ha, Prod.mk.injEq, exists_eq_right, div_eq_iff ha]
    rw [neg_eq_iff_add_eq_zero, mul_comm x a, add_comm (b * y + c), add_assoc]

theorem affine_infinite {a b c : ℚ} (h : a ≠ 0 ∨ b ≠ 0) :
    (points (affine a b c)).Infinite := by
  rw [← range_param h]
  exact Set.infinite_range_of_injective (param_injective a b c)

theorem constant_empty {c : ℚ} (hc : c ≠ 0) : points (C c) = ∅ := by
  ext p
  simp [points, hc]

theorem degree_one_infinite (f : Poly) (h : f.totalDegree = 1) : (points f).Infinite := by
  have he := expansion f h.le
  rw [he]
  apply affine_infinite
  by_contra! hz
  have hc : f = C (f.coeff 0) := by simpa [affine, hz.1, hz.2] using he
  exact Nat.zero_ne_one ((totalDegree_eq_zero_iff_eq_C.mpr hc).symm.trans h)

/-- `none` records infinitude; the only finite answer here is the empty finset. -/
def solveAffine (a b c : ℚ) : Solved (affine a b c) :=
  if h : a ≠ 0 ∨ b ≠ 0 then ⟨none, affine_infinite h⟩
  else if hc : c = 0 then ⟨none, by
    push Not at h
    apply infinite_correct
    simpa [affine, h.1, h.2, hc] using Factor.points_zero_infinite⟩
  else ⟨some ∅, by
    push Not at h
    change (↑(∅ : Finset Point) : Set Point) = points (affine a b c)
    simp [affine, h.1, h.2, constant_empty hc]⟩

/-- A solved branch in the original coordinates, with no extra data. -/
def solve (f : Poly) (h : f.totalDegree ≤ 1) : Solved f :=
  let d := solveAffine (slope f 0) (slope f 1) (f.coeff 0)
  ⟨d.val, (congrArg (fun g ↦ Correct (points g) d.val) (expansion f h)).mpr d.property⟩

/-- The outer option rejects higher degrees; the inner answer retains its usual meaning. -/
def trySolve (f : Poly) : Option (Solved f) :=
  if h : f.totalDegree ≤ 1 then some (solve f h) else none

/-- Integer input, still classifying *rational* points. Cast just three coefficients. -/
def solveInput (F : Input) (h : F.totalDegree ≤ 1) :
    {a : Answer // Correct (Clear.intPoints F) a} :=
  let d := solveAffine (↑(slope F 0 : ℤ)) (↑(slope F 1 : ℤ)) (↑(F.coeff 0 : ℤ))
  ⟨d.val, by
    have he : Clear.intPoints F = points (affine (↑(slope F 0 : ℤ) : ℚ)
        (↑(slope F 1 : ℤ)) (↑(F.coeff 0 : ℤ))) := by
      rw [← Factor.points_map_int]
      apply congrArg points
      exact (congrArg (MvPolynomial.map (Int.castRingHom ℚ)) (expansion F h)).trans
        (by simp [affine])
    exact (congrArg (fun Z ↦ Correct Z d.val) he).mpr d.property⟩

end Plane.LinearCase
