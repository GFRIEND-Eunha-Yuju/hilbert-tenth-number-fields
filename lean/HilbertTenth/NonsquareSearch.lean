import HilbertTenth.Nonsquare
import HilbertTenth.SingleEquation
import Mathlib.Data.Nat.Find

/-!
# Searching for a nonsquare with a single-equation oracle

Query `X² - n` in increasing order. The existence of a nonsquare prime is used
only to prove termination; neither a prime nor a bound is part of the input.
A caller can reuse the resulting coefficient for any number of finite systems.
-/

namespace HilbertTenth.NonsquareSearch

open FieldCoordinates (Coord MulTable TableSpec decode)

variable {d : ℕ}

/-- The second variable is free. The constant row uses additive scalar multiplication,
not pointwise multiplication of coefficient vectors. -/
def squareQuery (one : Coord d) (n : ℕ) : CoordinateEquation d :=
  ⟨[(2, 0, one), (0, 0, -(n • one))]⟩

variable {K : Type*} [Field K] [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K)
    {one : Coord d} (h1 : decode b one = 1)
    {oracle : CoordinateEquation d → Bool}
    (hD : ∀ g, oracle g = true ↔ ∃ p, p ∈ (CoordinateEquation.decode b g).solutions)

include h1 in
theorem eval_squareQuery (n : ℕ) (p : K × K) :
    (CoordinateEquation.decode b (squareQuery one n)).eval p = p.1 ^ 2 - (n : K) := by
  rw [CoordinateEquation.decode, SparseEquation.eval_decode]
  simp only [squareQuery, CoordinateEquation.decodeSparse, List.map_cons, List.map_nil,
    SparseEquation.eval_cons, SparseEquation.eval_nil, map_neg, map_nsmul, h1,
    pow_zero, one_mul, mul_one, add_zero, sub_eq_add_neg]
  rw [nsmul_eq_mul, mul_one]

include h1 hD in
theorem squareQuery_iff (n : ℕ) : oracle (squareQuery one n) = true ↔ IsSquare (n : K) := by
  simp only [hD, PlaneEquation.mem_solutions, eval_squareQuery b h1, sub_eq_zero, pow_two]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.1, hp.symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨(x, 0), hx.symm⟩

include h1 hD in
theorem reject_iff (n : ℕ) : oracle (squareQuery one n) = false ↔ ¬ IsSquare (n : K) := by
  rw [← Bool.not_eq_true, squareQuery_iff b h1 hD]

include h1 hD in
theorem exists_rejection : ∃ n : ℕ, oracle (squareQuery one n) = false := by
  letI : Module.Finite ℚ K := Module.Finite.of_basis b
  letI : NumberField K := NumberField.of_module_finite ℚ K
  obtain ⟨p, _, hp⟩ := exists_prime_not_isSquare K
  exact ⟨p, (reject_iff b h1 hD p).mpr hp⟩

/-- The executable predicate in `Nat.find` compares just the oracle bit to `false`. -/
@[macro_inline] def least : ℕ := Nat.find (exists_rejection b h1 hD)

theorem least_spec : ¬ IsSquare (least b h1 hD : K) :=
  (reject_iff b h1 hD _).mp (Nat.find_spec (exists_rejection b h1 hD))

/-- Minimal among all natural numbers, not merely among primes. -/
theorem least_isLeast : IsLeast {n : ℕ | ¬ IsSquare (n : K)} (least b h1 hD) := by
  refine ⟨least_spec b h1 hD, ?_⟩
  intro n hn
  exact Nat.find_min' (exists_rejection b h1 hD) ((reject_iff b h1 hD n).mpr hn)

/-- Coordinates of the least natural nonsquare in the supplied presentation. -/
@[macro_inline] def nonsquareCoord : Coord d := least b h1 hD • one

theorem decode_nonsquareCoord : decode b (nonsquareCoord b h1 hD) = (least b h1 hD : K) := by
  rw [nonsquareCoord, map_nsmul, h1, nsmul_eq_mul, mul_one]

theorem nonsquareCoord_spec : ¬ IsSquare (decode b (nonsquareCoord b h1 hD)) := by
  rw [decode_nonsquareCoord b h1 hD]
  exact least_spec b h1 hD

/-- After the search, make one call to the same oracle on the folded system. -/
@[macro_inline] def systemOracle (t : MulTable d) : List (CoordinateEquation d) → Bool :=
  let u := nonsquareCoord b h1 hD
  fun ss => oracle (SingleEquation.foldCoord t u ss)

variable {t : MulTable d} (ht : TableSpec b t)

include ht in
theorem systemOracle_iff (ss : List (CoordinateEquation d)) :
    systemOracle b h1 hD t ss = true ↔
      ∃ p : K × K, ∀ s ∈ ss, p ∈ (CoordinateEquation.decode b s).solutions := by
  rw [systemOracle, hD, SingleEquation.solutions_foldCoord b ht (nonsquareCoord_spec b h1 hD)]
  simp only [Set.mem_setOf_eq, CoordinateEncode.decodeSystem, List.forall_mem_map]
  rfl

include ht in
theorem systemOracle_coord_iff (ss : List (CoordinateEquation d)) :
    systemOracle b h1 hD t ss = true ↔ ∃ p, CoordinateEncode.testSystem t one ss p = true := by
  rw [systemOracle, hD]
  exact (CoordinateEquation.exists_isSolution_iff b ht h1 _).symm.trans (by
    simp only [SingleEquation.isSolution_foldCoord b ht h1 (nonsquareCoord_spec b h1 hD)])

include h1 ht in
/-- Specialization to the semantic `D2Task`; the executable interface above uses raw rows. -/
theorem d2_systemOracle_iff (D : D2Task K) (ss : List (CoordinateEquation d)) :
    systemOracle b h1 (fun g => D.correct (CoordinateEquation.decode b g)) t ss = true ↔
      ∃ p : K × K, ∀ s ∈ ss, p ∈ (CoordinateEquation.decode b s).solutions :=
  systemOracle_iff b h1 (fun g => D.correct (CoordinateEquation.decode b g)) ht ss

end HilbertTenth.NonsquareSearch
