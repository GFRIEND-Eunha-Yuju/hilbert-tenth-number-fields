import HilbertTenth.HeightEnumeration
import HilbertTenth.HeightFromList
import HilbertTenth.Nonsquare
import Mathlib.Data.Nat.Find

/-!
# Square testing from rational structure constants

A root has half the relative logarithmic height of the input. The finite trace
box need only cover that height ball: multiplication rejects all false positives.
For the nonsquare search, even the coordinates of one come from the table.
-/

namespace HilbertTenth.SquareTest

open FieldCoordinates (Coord MulTable TableSpec decode encode eqb mul eqb_spec decode_mul
  decode_encode)

variable {d : ℕ}

/-- Round half the computable bound up, including when the bound is zero. -/
def rootBound (t : MulTable d) (a : Coord d) : ℕ :=
  (HeightFromList.coordBound (TableRadius.radius t) a + 1) / 2

/-- A finite search using only rational coordinates and the multiplication table. -/
def test (t : MulTable d) (a : Coord d) : Bool :=
  (HeightEnumeration.candidates t (rootBound t a)).any fun x => eqb (mul t x x) a

/-- The trace vector of one against the basis is the list of basis traces. -/
def unitCoord (t : MulTable d) : Coord d :=
  TraceRecovery.recover 1 (Matrix.of (HeightEnumeration.dual t)) (TableTrace.basisTrace t)

variable {K : Type*} [Field K] [NumberField K] (b : Module.Basis (Fin d) ℚ K)
  {t : MulTable d} (ht : TableSpec b t) (hb : ∀ i, IsIntegral ℤ (b i))

include ht in
theorem decode_unitCoord : decode b (unitCoord t) = 1 := by
  have hu : unitCoord t = encode b 1 := by
    apply TraceRecovery.recover_eq b 1 one_ne_zero (HeightEnumeration.dual_spec b ht)
    intro i
    rw [map_one, one_mul, one_mul, TableTrace.basisTrace_eq b ht]
  rw [hu, decode_encode]

include ht hb

theorem logHeight₁_root_le {a : Coord d} {x : K} (hx : x ^ 2 = decode b a) :
    Height.logHeight₁ x ≤ (rootBound t a : ℝ) := by
  have h := HeightFromList.logHeight₁_decode_le b hb (TableRadius.norm_basis_le_radius ht) a
  rw [← hx, Height.logHeight₁_pow, Nat.cast_ofNat] at h
  have hn : HeightFromList.coordBound (TableRadius.radius t) a ≤ 2 * rootBound t a := by
    unfold rootBound
    omega
  apply (mul_le_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)).mp
  exact h.trans (by exact_mod_cast hn)

/-- Every root, not just one chosen representative, is in the search list. -/
theorem mem_candidates {a : Coord d} {x : K} (hx : x ^ 2 = decode b a) :
    encode b x ∈ HeightEnumeration.candidates t (rootBound t a) :=
  BoundedCoordinates.mem b hb (TableRadius.norm_basis_le_radius ht)
    (HeightEnumeration.dual_spec b ht) (logHeight₁_root_le b ht hb hx)

theorem test_eq_true_iff (a : Coord d) : test t a = true ↔ IsSquare (decode b a) := by
  rw [test, List.any_eq_true]
  constructor
  · rintro ⟨x, _, he⟩
    rw [eqb_spec b, decode_mul b ht] at he
    exact ⟨decode b x, he.symm⟩
  · rintro ⟨x, hx⟩
    have hs : x ^ 2 = decode b a := by rw [pow_two]; exact hx.symm
    refine ⟨encode b x, mem_candidates b ht hb hs, ?_⟩
    rw [eqb_spec b, decode_mul b ht, decode_encode]
    exact hx.symm

theorem test_eq_false_iff (a : Coord d) : test t a = false ↔ ¬ IsSquare (decode b a) := by
  rw [← Bool.not_eq_true, test_eq_true_iff b ht hb]

/-- Restrict the search to rational primes. Only termination uses the existence theorem. -/
theorem exists_nonsquare_prime : ∃ p : ℕ, p.Prime ∧ test t (p • unitCoord t) = false := by
  obtain ⟨p, hp, hn⟩ := exists_prime_not_isSquare K
  refine ⟨p, hp, (test_eq_false_iff b ht hb _).mpr ?_⟩
  rwa [map_nsmul, decode_unitCoord b ht, nsmul_eq_mul, mul_one]

/-- Least rational prime nonsquare in the field. The basis is used only in a proof. -/
@[macro_inline] def nonsquarePrime : ℕ := Nat.find (exists_nonsquare_prime b ht hb)

/-- A nonsquare coefficient for merging equations, with no unit or seed as input. -/
@[macro_inline] def nonsquareCoord : Coord d := nonsquarePrime b ht hb • unitCoord t

theorem nonsquareCoord_spec : ¬ IsSquare (decode b (nonsquareCoord b ht hb)) :=
  (test_eq_false_iff b ht hb _).mp (Nat.find_spec (exists_nonsquare_prime b ht hb)).2

theorem decode_nonsquareCoord : decode b (nonsquareCoord b ht hb) = (nonsquarePrime b ht hb : K) := by
  rw [nonsquareCoord, map_nsmul, decode_unitCoord b ht, nsmul_eq_mul, mul_one]

theorem nonsquarePrime_spec : (nonsquarePrime b ht hb).Prime ∧
    ¬ IsSquare (nonsquarePrime b ht hb : K) := by
  refine ⟨(Nat.find_spec (exists_nonsquare_prime b ht hb)).1, ?_⟩
  rw [← decode_nonsquareCoord b ht hb]
  exact nonsquareCoord_spec b ht hb

end HilbertTenth.SquareTest
