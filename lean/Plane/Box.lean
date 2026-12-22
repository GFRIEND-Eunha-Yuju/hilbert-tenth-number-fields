import Plane.Height
import Plane.Delete

/-! # Executable search for the affine rational zeros of a bivariate polynomial

`zerosInBox` tests the original equation at every point of a finite box. It is always sound.
`search_eq_points` needs a bound at **every** rational zero, not just a small witness. Neither
search nor the emptiness test computes real logarithms. `ofCoeffs` allows executable input
without using the noncomputable ring operations on `MvPolynomial`.
-/

namespace Plane.Box

open MvPolynomial Plane.Height Plane.Delete

/-- Evaluate directly from the sparse coefficients, without constructing the ring
homomorphism `MvPolynomial.eval` or its noncomputable polynomial ring instance. -/
def evalSparse (f : MvPolynomial (Fin 2) ℚ) (x y : ℚ) : ℚ :=
  ∑ d ∈ f.support, f.coeff d * ∏ i ∈ d.support, ![x, y] i ^ d i

theorem evalSparse_eq_eval (f : MvPolynomial (Fin 2) ℚ) (x y : ℚ) :
    evalSparse f x y = eval ![x, y] f :=
  (MvPolynomial.eval_eq _ _).symm

/-- Test the equation over the rationals, with no extra smoothness or chart restrictions. -/
def zerosInBox (f : MvPolynomial (Fin 2) ℚ) (T : ℕ) : Finset (ℚ × ℚ) :=
  (box T).filter fun p ↦ evalSparse f p.1 p.2 = 0

theorem mem_zerosInBox {f : MvPolynomial (Fin 2) ℚ} {T : ℕ} {p : ℚ × ℚ} :
    p ∈ zerosInBox f T ↔ p ∈ box T ∧ p ∈ points f :=
  Finset.mem_filter

/-- Use the integer majorant from `Plane.Height` as the search radius. -/
def search (f : MvPolynomial (Fin 2) ℚ) (A B M : ℕ) : Finset (ℚ × ℚ) :=
  zerosInBox f (bound A B M)

/-- A pointwise hypothesis on the full affine locus, independent of the finite search. -/
def HeightBound (f : MvPolynomial (Fin 2) ℚ) (A B M : ℕ) : Prop :=
  ∀ p ∈ points f, max (logHeight p.1) (logHeight p.2) ≤ (A : ℝ) * (1 + Real.log M) + B

variable {f : MvPolynomial (Fin 2) ℚ} {A B M : ℕ}

/-- The entire original affine zero set is returned, including any singular points. -/
theorem search_eq_points (hM : 0 < M) (h : HeightBound f A B M) :
    (↑(search f A B M) : Set (ℚ × ℚ)) = points f := by
  ext p
  rw [Finset.mem_coe, search, mem_zerosInBox]
  exact ⟨And.right, fun hp ↦ ⟨mem_box_of_max_logHeight_le hM (h p hp), hp⟩⟩

theorem search_nonempty_iff (hM : 0 < M) (h : HeightBound f A B M) :
    (search f A B M).Nonempty ↔ (points f).Nonempty := by
  rw [← Finset.coe_nonempty, search_eq_points hM h]

theorem search_eq_empty_iff (hM : 0 < M) (h : HeightBound f A B M) :
    search f A B M = ∅ ↔ points f = ∅ := by
  rw [← Finset.coe_eq_empty, search_eq_points hM h]

/-- Without a height certificate this Boolean reports only that the box is empty of zeros. -/
def isEmpty (f : MvPolynomial (Fin 2) ℚ) (A B M : ℕ) : Bool :=
  decide (search f A B M = ∅)

theorem isEmpty_iff (hM : 0 < M) (h : HeightBound f A B M) :
    isEmpty f A B M = true ↔ points f = ∅ := by
  rw [isEmpty, decide_eq_true_eq, search_eq_empty_iff hM h]

/-- A decision on the full locus, conditional on the supplied arithmetic data. -/
def decideEmpty (hM : 0 < M) (h : HeightBound f A B M) : Decidable (points f = ∅) :=
  decidable_of_iff (search f A B M = ∅) (search_eq_empty_iff hM h)

/-- The corresponding positive solvability decision. -/
def decideNonempty (hM : 0 < M) (h : HeightBound f A B M) : Decidable (points f).Nonempty :=
  decidable_of_iff (search f A B M).Nonempty (search_nonempty_iff hM h)

/-! ## Executable sparse input -/

/-- Package the two natural exponents using an explicit, computable support. -/
private def exponents : (ℕ × ℕ) ≃ (Fin 2 →₀ ℕ) where
  toFun ij := ⟨Finset.univ.filter (fun i ↦ ![ij.1, ij.2] i ≠ 0), ![ij.1, ij.2], by simp⟩
  invFun d := (d 0, d 1)
  left_inv _ := rfl
  right_inv d := by ext i; fin_cases i <;> rfl

/-- Build a polynomial with coefficient `c i j` at `(i,j) ∈ s` and zero elsewhere.
The input table may contain zero coefficients. -/
def ofCoeffs (s : Finset (ℕ × ℕ)) (c : ℕ → ℕ → ℚ) : MvPolynomial (Fin 2) ℚ :=
  AddMonoidAlgebra.ofCoeff {
    support := (s.filter fun ij ↦ c ij.1 ij.2 ≠ 0).map exponents.toEmbedding
    toFun := fun d ↦ if (d 0, d 1) ∈ s then c (d 0) (d 1) else 0
    mem_support_toFun := by
      intro d
      rw [Finset.mem_map_equiv, Finset.mem_filter]
      change ((d 0, d 1) ∈ s ∧ c (d 0) (d 1) ≠ 0) ↔ _
      by_cases h : (d 0, d 1) ∈ s <;> simp [h] }

/-- The executable input table represents the usual bivariate monomial sum. -/
theorem eval_ofCoeffs (s : Finset (ℕ × ℕ)) (c : ℕ → ℕ → ℚ) (x y : ℚ) :
    eval ![x, y] (ofCoeffs s c) = ∑ ij ∈ s, c ij.1 ij.2 * (x ^ ij.1 * y ^ ij.2) := by
  have hs : (ofCoeffs s c).support =
      (s.filter fun ij ↦ c ij.1 ij.2 ≠ 0).map exponents.toEmbedding := rfl
  rw [eval_eq', hs, Finset.sum_map, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [Fin.prod_univ_two]
  change (if c ij.1 ij.2 ≠ 0 then
    (if ij ∈ s then c ij.1 ij.2 else 0) * (x ^ ij.1 * y ^ ij.2) else 0) = _
  by_cases hz : c ij.1 ij.2 = 0 <;> simp [hij, hz]

/-- The sparse evaluator agrees with the input sum, including tables with zero entries. -/
theorem evalSparse_ofCoeffs (s : Finset (ℕ × ℕ)) (c : ℕ → ℕ → ℚ) (x y : ℚ) :
    evalSparse (ofCoeffs s c) x y = ∑ ij ∈ s, c ij.1 ij.2 * (x ^ ij.1 * y ^ ij.2) :=
  (evalSparse_eq_eval _ _ _).trans (eval_ofCoeffs s c x y)

end Plane.Box
