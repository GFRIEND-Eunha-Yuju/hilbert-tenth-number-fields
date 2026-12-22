import Plane.High
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! # From the rational specialization of the affine height estimate to exact search

The shape and constants are those of project 03, `Statements/EffectiveMordell.lean`,
`JointStatement` (lines 113–119). There is **no** import or invocation of its proof here.
`AffineHeightInput` is the remaining implication at one equation, degree bound and height,
after supplying the embedding and geometric `HasModel` witness. It concerns *all* affine
zeros. The field degree, discriminant, coefficient heights and two coordinates are handled below.

Only the specifications use real numbers. The natural powers in `search` are explicit
termination bounds, not practical sizes for experiments with positive degree.
-/

namespace Plane.HeightAdapter

open MvPolynomial

/-! ## Integer input and exact rational evaluation -/

/-- Executable coefficient extension. In particular, no exponent is lost. -/
def overQ (f : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℚ :=
  AddMonoidAlgebra.ofCoeff ⟨f.support, fun m ↦ ((f.coeff m : ℤ) : ℚ), by
    intro m
    rw [mem_support_iff, Int.cast_ne_zero]⟩

theorem overQ_eq_map (f : MvPolynomial (Fin 2) ℤ) :
    overQ f = MvPolynomial.map (Int.castRingHom ℚ) f := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_map]
  rfl

@[simp] theorem eval_overQ (f : MvPolynomial (Fin 2) ℤ) (P : Fin 2 → ℚ) :
    eval P (overQ f) = eval₂ (Int.castRingHom ℚ) P f := by
  rw [overQ_eq_map, eval_map]

@[simp] theorem totalDegree_overQ (f : MvPolynomial (Fin 2) ℤ) :
    (overQ f).totalDegree = f.totalDegree := rfl

/-- Maximum absolute coefficient, with value zero on the empty support. -/
def coeffNorm (f : MvPolynomial (Fin 2) ℤ) : ℕ :=
  f.support.sup fun m ↦ (f.coeff m).natAbs

/-- The bound also covers all the exponents absent from the support. -/
theorem coeffNorm_le_iff (f : MvPolynomial (Fin 2) ℤ) (M : ℕ) :
    coeffNorm f ≤ M ↔ ∀ m, (f.coeff m).natAbs ≤ M := by
  rw [coeffNorm, Finset.sup_le_iff]
  refine ⟨fun h m ↦ ?_, fun h m _ ↦ h m⟩
  by_cases hm : f.coeff m = 0
  · simp [hm]
  · exact h m (mem_support_iff.mpr hm)

/-- The actual signed coefficients, sorted with multiplicities, one per supported monomial. -/
def coeffList (f : MvPolynomial (Fin 2) ℤ) : List ℤ :=
  (f.support.val.map fun m ↦ f.coeff m).sort (· ≤ ·)

theorem mem_coeffList (f : MvPolynomial (Fin 2) ℤ) (z : ℤ) :
    z ∈ coeffList f ↔ ∃ m ∈ f.support, f.coeff m = z := by
  simp only [coeffList, Multiset.mem_sort, Multiset.mem_map, Finset.mem_val]

/-- A second, list-based calculation of the same norm, including the empty case. -/
def maxAbs (zs : List ℤ) : ℕ := zs.foldr (fun z n ↦ max z.natAbs n) 0

theorem maxAbs_le_iff (zs : List ℤ) (M : ℕ) :
    maxAbs zs ≤ M ↔ ∀ z ∈ zs, z.natAbs ≤ M := by
  induction zs with
  | nil => simp [maxAbs]
  | cons z zs ih =>
    change max z.natAbs (maxAbs zs) ≤ M ↔ _
    rw [max_le_iff, ih, List.forall_mem_cons]

theorem maxAbs_coeffList (f : MvPolynomial (Fin 2) ℤ) :
    maxAbs (coeffList f) = coeffNorm f := by
  apply le_antisymm
  · rw [maxAbs_le_iff]
    intro z hz
    obtain ⟨m, hm, rfl⟩ := (mem_coeffList f z).mp hz
    exact Finset.le_sup (f := fun m ↦ (f.coeff m).natAbs) hm
  · apply Finset.sup_le
    intro m hm
    exact (maxAbs_le_iff _ _).mp le_rfl _ ((mem_coeffList f _).mpr ⟨m, hm, rfl⟩)

/-- A positive coefficient majorant computed from the input, even for the zero polynomial. -/
def coeffBound (f : MvPolynomial (Fin 2) ℤ) : ℕ := max 1 (coeffNorm f)

theorem coeffBound_pos (f : MvPolynomial (Fin 2) ℤ) : 0 < coeffBound f :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (coeffNorm f))

/-! ## Exact normalization over the rational field -/

/-- The absolute logarithmic height in the upstream normalization, specialized to `ℚ`. -/
noncomputable def absoluteLogHeight (x : ℚ) : ℝ :=
  _root_.Height.logHeight₁ x / (Module.finrank ℚ ℚ : ℝ)

theorem absoluteLogHeight_eq (x : ℚ) : absoluteLogHeight x = Height.logHeight x := by
  rw [absoluteLogHeight, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]
  rfl

/-- Exactly the individual coefficient condition, not a projective vector height. -/
theorem coeffHeight_le_iff (f : MvPolynomial (Fin 2) ℤ) (M : ℕ) (hM : 0 < M) :
    (∀ m, absoluteLogHeight ((overQ f).coeff m) ≤ Real.log (M : ℝ)) ↔ coeffNorm f ≤ M := by
  rw [coeffNorm_le_iff]
  apply forall_congr'
  intro m
  change absoluteLogHeight ((f.coeff m : ℤ) : ℚ) ≤ _ ↔ _
  rw [absoluteLogHeight_eq, Height.logHeight, Rat.num_intCast, Rat.den_intCast,
    Real.log_le_log_iff (by positivity) (by positivity), Nat.cast_le, max_le_iff,
    and_iff_left (show 1 ≤ M from hM)]

-- Short-circuit degree zero: the kernel cannot normalize a `Nat.pow` with exponent
-- 4 * 10 ^ 16, even on base zero. Prove the power identity with a symbolic exponent.
private def scaledPow (δ n : ℕ) : ℕ := if δ = 0 then 0 else (15 * δ) ^ n

private theorem scaledPow_eq (δ n : ℕ) (hn : n ≠ 0) : scaledPow δ n = (15 * δ) ^ n := by
  unfold scaledPow
  split
  · subst δ
    rw [mul_zero, zero_pow hn]
  · rfl

/-- The two natural constants used by the executable search. -/
def A (δ : ℕ) : ℕ := scaledPow δ (2 * 10 ^ 9)
def B (δ : ℕ) : ℕ := scaledPow δ (4 * 10 ^ 16)

theorem A_eq (δ : ℕ) : A δ = (15 * δ) ^ (2 * 10 ^ 9) := scaledPow_eq δ _ (by decide)
theorem B_eq (δ : ℕ) : B δ = (15 * δ) ^ (4 * 10 ^ 16) := scaledPow_eq δ _ (by decide)

/-- Retain the field-degree factors and discriminant until the specialization proof. -/
noncomputable def affineBound (d δ : ℕ) (H : ℝ) : ℝ :=
  (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(NumberField.discr ℚ : ℝ)|) +
    (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

theorem affineBound_rat (δ : ℕ) (H : ℝ) :
    affineBound (Module.finrank ℚ ℚ) δ H = (A δ : ℝ) * (1 + H) + (B δ : ℝ) := by
  simp only [affineBound, Module.finrank_self, Rat.numberField_discr, Int.cast_one, abs_one,
    Real.log_one, add_zero, Nat.cast_one, mul_one, A_eq, B_eq, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]

/-- The sole arithmetic input after fixing `K = ℚ`, `d = [ℚ : ℚ]`, the embedding and model.
The caller need not prove the degree or individual coefficient premises for the canonical
parameters: `search_auto_eq_rationalZeros` discharges them. No geometric witness is produced. -/
def AffineHeightInput (g : MvPolynomial (Fin 2) ℚ) (δ : ℕ) (H : ℝ) : Prop :=
  g.totalDegree ≤ δ → (∀ m, absoluteLogHeight (g.coeff m) ≤ H) →
    ∀ P : Fin 2 → ℚ, eval P g = 0 → ∀ j : Fin 2,
      absoluteLogHeight (P j) ≤ affineBound (Module.finrank ℚ ℚ) δ H

/-- Use only integer parameters and exact rational filtering; never evaluate a logarithm. -/
def search (f : MvPolynomial (Fin 2) ℤ) (δ M : ℕ) : Finset (ℚ × ℚ) :=
  Box.search (overQ f) (A δ) (B δ) M

/-- A degree upper bound and any positive integer majorizing all coefficients suffice.
The target evaluates the original integer input, including at singular affine zeros. -/
theorem search_eq_rationalZeros (f : MvPolynomial (Fin 2) ℤ) (δ M : ℕ)
    (hδ : f.totalDegree ≤ δ) (hM : 0 < M) (hc : coeffNorm f ≤ M)
    (h : AffineHeightInput (MvPolynomial.map (Int.castRingHom ℚ) f) δ (Real.log M)) :
    (↑(search f δ M) : Set (ℚ × ℚ)) =
      {p : ℚ × ℚ | eval₂ (Int.castRingHom ℚ) ![p.1, p.2] f = 0} := by
  rw [← overQ_eq_map] at h
  have bound := h (by rwa [totalDegree_overQ]) ((coeffHeight_le_iff f M hM).mpr hc)
  have complete := High.search_eq_rationalZeros (overQ f) (A δ) (B δ) M hM (by
    intro x y hxy
    have both := bound ![x, y] hxy
    simp only [absoluteLogHeight_eq, affineBound_rat] at both
    exact max_le (both 0) (both 1))
  simpa only [search, eval_overQ] using complete

/-- Choose both parameters from the polynomial; no positivity or size certificates remain. -/
theorem search_auto_eq_rationalZeros (f : MvPolynomial (Fin 2) ℤ)
    (h : AffineHeightInput (MvPolynomial.map (Int.castRingHom ℚ) f) f.totalDegree
      (Real.log (coeffBound f))) :
    (↑(search f f.totalDegree (coeffBound f)) : Set (ℚ × ℚ)) =
      {p : ℚ × ℚ | eval₂ (Int.castRingHom ℚ) ![p.1, p.2] f = 0} :=
  search_eq_rationalZeros f _ _ le_rfl (coeffBound_pos f) (le_max_right _ _) h

/-- Decide emptiness of the entire rational locus using the same certified search. -/
def decideEmpty (f : MvPolynomial (Fin 2) ℤ)
    (h : AffineHeightInput (MvPolynomial.map (Int.castRingHom ℚ) f) f.totalDegree
      (Real.log (coeffBound f))) :
    Decidable ({p : ℚ × ℚ | eval₂ (Int.castRingHom ℚ) ![p.1, p.2] f = 0} = ∅) :=
  decidable_of_iff (search f f.totalDegree (coeffBound f) = ∅) (by
    rw [← search_auto_eq_rationalZeros f h, Finset.coe_eq_empty])

/-! ## Degree zero and small executable checks -/

@[simp] theorem A_zero : A 0 = 0 := rfl
@[simp] theorem B_zero : B 0 = 0 := rfl

/-- At degree zero the formula gives radius one, not an exhaustive search without `h`. -/
theorem search_degree_zero (f : MvPolynomial (Fin 2) ℤ) (M : ℕ) :
    search f 0 M = Box.zerosInBox (overQ f) 1 := by
  simp only [search, A_zero, B_zero, Box.search, Height.bound, zero_add, pow_zero, one_mul]

/-- No degree choice can turn the zero equation into an instance of the height input. -/
theorem not_affineHeightInput_zero (δ M : ℕ) (hM : 0 < M) :
    ¬ AffineHeightInput 0 δ (Real.log M) := by
  intro h
  have he := search_eq_rationalZeros 0 δ M (by simp) hM (by simp [coeffNorm_le_iff])
    (by simpa only [map_zero] using h)
  have hf := (search 0 δ M).finite_toSet
  rw [he] at hf
  exact (Set.infinite_univ (α := ℚ × ℚ)) (by simpa using hf)

/-- For constants the estimate is vacuous precisely when the equation is nonzero.
Together with the automatic parameters, this case requires no geometric input. -/
theorem affineHeightInput_degree_zero_iff (f : MvPolynomial (Fin 2) ℤ)
    (hd : f.totalDegree = 0) (δ M : ℕ) (hM : 0 < M) :
    AffineHeightInput (MvPolynomial.map (Int.castRingHom ℚ) f) δ (Real.log M) ↔ f ≠ 0 := by
  constructor
  · rintro h rfl
    rw [map_zero] at h
    exact not_affineHeightInput_zero δ M hM h
  · intro hf _ _ P hp
    have he := totalDegree_eq_zero_iff_eq_C.mp hd
    rw [he, map_C, eval_C, Int.coe_castRingHom, Int.cast_eq_zero] at hp
    exact (hf (he.trans (C_eq_zero.mpr hp))).elim

/-- Supply integer coefficients on a finite table using the executable exponent encoding
from `Box`. Taking the numerator is exact because the table entries are integral. -/
def ofCoeffs (s : Finset (ℕ × ℕ)) (c : ℕ → ℕ → ℤ) : MvPolynomial (Fin 2) ℤ :=
  let g := Box.ofCoeffs s (fun i j ↦ (c i j : ℚ))
  AddMonoidAlgebra.ofCoeff ⟨g.support, fun m ↦ (g.coeff m).num, by
    intro m
    rw [mem_support_iff, Rat.num_ne_zero]⟩

theorem overQ_ofCoeffs (s : Finset (ℕ × ℕ)) (c : ℕ → ℕ → ℤ) :
    overQ (ofCoeffs s c) = Box.ofCoeffs s (fun i j ↦ (c i j : ℚ)) := by
  apply MvPolynomial.ext
  intro m
  change (((if (m 0, m 1) ∈ s then (c (m 0) (m 1) : ℚ) else 0).num : ℤ) : ℚ) =
    (if (m 0, m 1) ∈ s then (c (m 0) (m 1) : ℚ) else 0)
  split <;> simp

-- 4x² + (2y - 1)², including a zero entry of higher degree and a repeated coefficient.
private def sample : MvPolynomial (Fin 2) ℤ :=
  ofCoeffs {(2, 0), (0, 2), (0, 1), (0, 0), (9, 9)} fun i j ↦
    if i + j = 2 then 4 else if i + j = 1 then -4 else if i + j = 0 then 1 else 0

#guard coeffList sample == [-4, 1, 4, 4]
#guard maxAbs (coeffList sample) == 4 && coeffBound sample == 4
#guard sample.totalDegree == 2
#guard Box.zerosInBox (overQ sample) 2 == {(0, 1 / 2)}
#guard search (ofCoeffs {(0, 0)} (fun _ _ ↦ -7)) 0 7 == ∅
#guard coeffBound (ofCoeffs ∅ (fun _ _ ↦ 0)) == 1

-- The paper's Y² - X⁵ + 1: check the parameters, not the astronomical search.
private def quintic : MvPolynomial (Fin 2) ℤ :=
  ofCoeffs {(0, 2), (5, 0), (0, 0)} (fun i _ ↦ if i = 5 then -1 else 1)

#guard quintic.totalDegree == 5 && coeffBound quintic == 1
#guard coeffList quintic == [-1, 1, 1]

end Plane.HeightAdapter
