import Plane.Decision
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Rational points of univariate plane equations

The executable search tests zero and signed divisor pairs for the lowest and
highest *nonzero* coefficients. The zero polynomial needs only a witness, not
a finite list of all its roots. A successful test leaves a whole free axis.
-/

namespace Plane.UnivariateCase

open Polynomial Plane.Classify Plane.Decision

/-- Evaluate without constructing a rational polynomial. -/
def value (p : Polynomial ℤ) (x : ℚ) : ℚ := p.eval₂ (Int.castRingHom ℚ) x

theorem value_eq (p : Polynomial ℤ) (x : ℚ) : value p x = aeval x p := rfl

/-- Both signs are needed: the fraction-ring denominator need not be positive. -/
def divisors (a : ℤ) : Finset ℤ :=
  -- Use the computable integer order for interval enumeration.
  letI : Preorder ℤ := Int.instLinearOrder.toPreorder
  (Finset.Icc (-(a.natAbs : ℤ)) (a.natAbs : ℤ)).filter fun n ↦ n ≠ 0 ∧ n ∣ a

theorem mem_divisors {a n : ℤ} (ha : a ≠ 0) (hd : n ∣ a) : n ∈ divisors a := by
  have hn := Int.natAbs_le_of_dvd_ne_zero hd ha
  have hn0 : n ≠ 0 := by rintro rfl; exact ha (zero_dvd_iff.mp hd)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), hn0, hd⟩

/-- Handle a vanishing constant term by removing the entire power of X.
The quotient is used only in the proof; the search reads `trailingCoeff`. -/
theorem num_dvd_trailing {p : Polynomial ℤ} {x : ℚ} (hx : x ≠ 0)
    (hr : aeval x p = 0) : IsFractionRing.num ℤ x ∣ p.trailingCoeff := by
  have hd : X ^ p.natTrailingDegree ∣ p := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    by_contra h
    exact (not_le.mpr hn) (natTrailingDegree_le_of_ne_zero h)
  obtain ⟨q, hq⟩ := hd
  have hc : p.trailingCoeff = q.coeff 0 := by
    calc
      _ = (X ^ p.natTrailingDegree * q).coeff p.natTrailingDegree :=
        congrArg (fun f : Polynomial ℤ ↦ f.coeff p.natTrailingDegree) hq
      _ = q.coeff 0 := by simpa only [zero_add] using coeff_X_pow_mul q p.natTrailingDegree 0
  rw [hq, map_mul, map_pow, aeval_X] at hr
  rw [hc]
  exact num_dvd_of_is_root ((mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ hx))

def candidates (p : Polynomial ℤ) : Finset ℚ :=
  insert 0 (((divisors p.trailingCoeff) ×ˢ (divisors p.leadingCoeff)).image
    fun t ↦ (t.1 : ℚ) / (t.2 : ℚ))

theorem root_mem_candidates {p : Polynomial ℤ} (hp : p ≠ 0) {x : ℚ}
    (hr : value p x = 0) : x ∈ candidates p := by
  rw [value_eq] at hr
  by_cases hx : x = 0
  · exact Finset.mem_insert.mpr (.inl hx)
  refine Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr
    ⟨(IsFractionRing.num ℤ x, (IsFractionRing.den ℤ x : ℤ)), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩))
  · exact mem_divisors (trailingCoeff_nonzero_iff_nonzero.mpr hp) (num_dvd_trailing hx hr)
  · exact mem_divisors (leadingCoeff_ne_zero.mpr hp) (den_dvd_of_is_root hr)
  · exact IsFractionRing.mk'_num_den' ℤ x

/-- This is the complete finite root set for nonzero inputs, and contains a
witness for the zero input. -/
def hits (p : Polynomial ℤ) : Finset ℚ := (candidates p).filter fun x ↦ value p x = 0

theorem mem_hits_iff {p : Polynomial ℤ} (hp : p ≠ 0) (x : ℚ) :
    x ∈ hits p ↔ value p x = 0 :=
  ⟨fun h ↦ (Finset.mem_filter.mp h).2,
   fun h ↦ Finset.mem_filter.mpr ⟨root_mem_candidates hp h, h⟩⟩

theorem hits_nonempty_iff (p : Polynomial ℤ) : (hits p).Nonempty ↔ ∃ x, value p x = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  · rintro ⟨x, hx⟩
    by_cases hp : p = 0
    · subst p
      exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., eval₂_zero _ _⟩⟩
    exact ⟨x, (mem_hits_iff hp x).mpr hx⟩

def decideRoot (p : Polynomial ℤ) : Decidable (∃ x, value p x = 0) :=
  decidable_of_iff (hits p).Nonempty (hits_nonempty_iff p)

theorem hits_C (c : ℤ) (hc : c ≠ 0) : hits (C c) = ∅ := by
  ext x
  rw [mem_hits_iff (by simpa using hc)]
  rw [value, eval₂_C]
  simp [hc]

theorem hits_zero : hits 0 = {0} := by
  have hd : divisors 0 = ∅ := by ext n; simp [divisors]
  simp [hits, candidates, hd, value]

/-- Rational plane locus with either coordinate constrained. -/
def locus (p : Polynomial ℤ) (i : Fin 2) : Set Point :=
  {z | value p (![z.1, z.2] i) = 0}

def line (i : Fin 2) (x t : ℚ) : Point := if i = 0 then (x, t) else (t, x)

theorem line_injective (i : Fin 2) (x : ℚ) : Function.Injective (line i x) := by
  intro s t h
  fin_cases i <;> simpa [line] using h

theorem locus_infinite {p : Polynomial ℤ} (i : Fin 2) {x : ℚ} (hx : value p x = 0) :
    (locus p i).Infinite := by
  apply (Set.infinite_range_of_injective (line_injective i x)).mono
  rintro _ ⟨t, rfl⟩
  fin_cases i <;> simpa [locus, line] using hx

theorem locus_empty {p : Polynomial ℤ} (i : Fin 2) (h : ¬ ∃ x, value p x = 0) :
    locus p i = ∅ := by
  exact Set.eq_empty_of_forall_notMem fun z hz ↦ h ⟨![z.1, z.2] i, hz⟩

def classify (p : Polynomial ℤ) (i : Fin 2) : {a : Answer // Correct (locus p i) a} :=
  if h : (hits p).Nonempty then
    ⟨none, by
      obtain ⟨x, hx⟩ := (hits_nonempty_iff p).mp h
      exact locus_infinite i hx⟩
  else ⟨some ∅, by
    change (↑(∅ : Finset Point) : Set Point) = locus p i
    rw [Finset.coe_empty, locus_empty i (mt (hits_nonempty_iff p).mpr h)]⟩

theorem intPoints_toMvPolynomial (p : Polynomial ℤ) (i : Fin 2) :
    Clear.intPoints (p.toMvPolynomial i) = locus p i := by
  ext z
  change MvPolynomial.aeval ![z.1,z.2] (p.toMvPolynomial i) = 0 ↔ value p _ = 0
  rw [MvPolynomial.aeval_toMvPolynomial, value_eq]

/-- `i = 0` is p(X); `i = 1` is p(Y). No solubility flag is supplied. -/
def solve (p : Polynomial ℤ) (i : Fin 2) :
    {a : Answer // Correct (Clear.intPoints (p.toMvPolynomial i)) a} :=
  ⟨(classify p i).val, by rw [intPoints_toMvPolynomial]; exact (classify p i).property⟩

/-! ## Recognition on the original sparse bivariate input -/

/-- No exponent in a different direction may be positive. -/
def Along (F : Input) (i : Fin 2) : Prop :=
  ∀ m ∈ F.support, ∀ j : Fin 2, j ≠ i → m j = 0

instance (F : Input) (i : Fin 2) : Decidable (Along F i) := by
  unfold Along
  infer_instance

/-- A computable exponent vector, also for the constant monomial. -/
def axisExp (i : Fin 2) (n : ℕ) : Fin 2 →₀ ℕ :=
  ⟨if n = 0 then ∅ else {i}, fun j ↦ if i = j then n else 0, by
    intro j
    by_cases hn : n = 0 <;> simp [hn, eq_comm]⟩

theorem recover {F : Input} {i : Fin 2} (h : Along F i) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ F.support) : axisExp i (m i) = m := by
  ext j
  by_cases hj : j = i
  · subst j; simp [axisExp]
  · simp [axisExp, Ne.symm hj, h m hm j hj]

/-- Compression preserves the support, with no duplicate exponents. -/
def compress (F : Input) (i : Fin 2) (h : Along F i) : Polynomial ℤ :=
  Polynomial.ofFinsupp <| AddMonoidAlgebra.ofCoeff
    ⟨F.support.image (fun m ↦ m i), fun n ↦ F.coeff (axisExp i n), by
      intro n
      rw [← MvPolynomial.mem_support_iff, Finset.mem_image]
      constructor
      · rintro ⟨m, hm, rfl⟩
        rwa [recover h hm]
      · intro hm
        exact ⟨axisExp i n, hm, by simp [axisExp]⟩⟩

theorem eval_compress (F : Input) (i : Fin 2) (h : Along F i) (v : Fin 2 → ℚ) :
    value (compress F i h) (v i) = MvPolynomial.eval₂ (Int.castRingHom ℚ) v F := by
  rw [value, eval₂_eq_sum, Polynomial.sum_def, MvPolynomial.eval₂_eq']
  change (∑ n ∈ F.support.image (fun m ↦ m i),
    Int.castRingHom ℚ (F.coeff (axisExp i n)) * v i ^ n) = _
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ ↦ m i) (↑F.support) := by
    intro m hm n hn he
    exact (recover h hm).symm.trans ((congrArg (axisExp i) he).trans (recover h hn))
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro m hm
  rw [recover h hm, Finset.prod_eq_single i]
  · intro j _ hj
    rw [h m hm j hj, pow_zero]
  · simp

theorem intPoints_compress (F : Input) (i : Fin 2) (h : Along F i) :
    Clear.intPoints F = locus (compress F i h) i := by
  ext z
  exact (congrArg (· = 0) (eval_compress F i h ![z.1,z.2])).symm.to_iff

def solveInput (F : Input) (i : Fin 2) (h : Along F i) :
    {a : Answer // Correct (Clear.intPoints F) a} :=
  let d := classify (compress F i h) i
  ⟨d.val, by rw [intPoints_compress F i h]; exact d.property⟩

/-- Outer `none` means genuinely mixed input; inner `none` means infinitely many points. -/
def trySolve (F : Input) : Option {a : Answer // Correct (Clear.intPoints F) a} :=
  if h : Along F 0 then some (solveInput F 0 h)
  else if h : Along F 1 then some (solveInput F 1 h) else none

theorem trySolve_isSome (F : Input) : (trySolve F).isSome ↔ Along F 0 ∨ Along F 1 := by
  unfold trySolve
  split
  · simp_all
  · split <;> simp_all

/-- The same recognizer on rational coefficients, using support-preserving
clearing of denominators. -/
def trySolvePoly (f : Poly) : Option (Solved f) :=
  (trySolve (Clear.clearDenoms f)).map fun d ↦
    ⟨d.val, by rw [← Clear.intPoints_clearDenoms f]; exact d.property⟩

theorem trySolvePoly_isSome (f : Poly) : (trySolvePoly f).isSome ↔
    (∀ m ∈ f.support, m 1 = 0) ∨ (∀ m ∈ f.support, m 0 = 0) := by
  rw [trySolvePoly, Option.isSome_map, trySolve_isSome]
  simp [Along, Fin.forall_fin_two]

theorem intPoints_empty_or_infinite (p : Polynomial ℤ) (i : Fin 2) :
    Clear.intPoints (p.toMvPolynomial i) = ∅ ∨ (Clear.intPoints (p.toMvPolynomial i)).Infinite := by
  rw [intPoints_toMvPolynomial]
  cases decideRoot p with
  | isFalse h => exact .inl (locus_empty i h)
  | isTrue h =>
    obtain ⟨x, hx⟩ := h
    exact .inr (locus_infinite i hx)

end Plane.UnivariateCase
