import HilbertTenth.HeightEnumeration
import HilbertTenth.IntegralCoordinates

/-!
# Bounded search over the ring of integers

The computation uses rational coordinates only. In the reindexed integral basis,
the two denominator tests cut out precisely the ring of integers in each factor.
Only integral common zeros must satisfy the height bound: field zeros outside the
lattice need not be bounded, or even finite in number.
-/

namespace HilbertTenth.BoundedIntegral

open Module
open scoped NumberField
open FieldCoordinates (Coord MulTable TableSpec)
open CoordinateEquation (Point decodePoint)
open CoordinateEncode (decodeSystem encodeSystem)
open IntegralBasisBound (integralBasis integralBasis_isIntegral)
open BoundedCoordinates (Bounded)
open HeightEnumeration (AbsoluteBounded)
open SystemGrid (zeros)

variable {d : ℕ}

/-- Both coordinates must lie in the integer lattice. -/
def test (p : Point d) : Bool :=
  IntegralCoordinates.integralb p.1 && IntegralCoordinates.integralb p.2

/-- Search from the multiplication table, unit vector, system and relative height bound. -/
def solve (t : MulTable d) (one : Coord d) (sys : List (CoordinateEquation d)) (L : ℕ) :
    List (Point d) :=
  (HeightEnumeration.solve t one sys L).filter test

def solveAbsolute (t : MulTable d) (one : Coord d) (sys : List (CoordinateEquation d)) (N : ℕ) :
    List (Point d) := solve t one sys (d * N)

theorem nodup (t : MulTable d) (one : Coord d) (sys : List (CoordinateEquation d)) (L : ℕ) :
    (solve t one sys L).Nodup :=
  List.Nodup.filter _ (HeightEnumeration.nodup t one sys L)

/-- The target is expressed in the field, so the input polynomials may have field coefficients. -/
def integralZeros {K : Type*} [Field K] (Fs : List (MvPolynomial (Fin 2) K)) : Set (K × K) :=
  {p | p ∈ zeros Fs ∧ IsIntegral ℤ p.1 ∧ IsIntegral ℤ p.2}

variable (K : Type*) [Field K] [NumberField K]

omit [NumberField K] in
theorem integralZeros_empty_iff (Fs : List (MvPolynomial (Fin 2) K)) :
    integralZeros Fs = ∅ ↔ ∀ x y : 𝓞 K, ((x : K), (y : K)) ∉ zeros Fs := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h x y hxy
    exact h ((x : K), (y : K)) ⟨hxy, NumberField.RingOfIntegers.isIntegral_coe x,
      NumberField.RingOfIntegers.isIntegral_coe y⟩
  · rintro h ⟨x, y⟩ ⟨hxy, hx, hy⟩
    exact h ⟨x, hx⟩ ⟨y, hy⟩ hxy

theorem test_spec (p : Point (finrank ℚ K)) :
    test p = true ↔ IsIntegral ℤ (decodePoint (integralBasis K) p).1 ∧
      IsIntegral ℤ (decodePoint (integralBasis K) p).2 := by
  rw [test, Bool.and_eq_true, IntegralCoordinates.integralb_spec K,
    IntegralCoordinates.integralb_spec K, CoordinateEquation.decodePoint_apply]

theorem decoded_nodup (t : MulTable (finrank ℚ K)) (one : Coord (finrank ℚ K))
    (sys : List (CoordinateEquation (finrank ℚ K))) (L : ℕ) :
    ((solve t one sys L).map (decodePoint (integralBasis K))).Nodup :=
  (nodup t one sys L).map (decodePoint (integralBasis K)).injective

variable {t : MulTable (finrank ℚ K)} {one : Coord (finrank ℚ K)}
  (ht : TableSpec (integralBasis K) t) (h1 : FieldCoordinates.decode (integralBasis K) one = 1)
  (sys : List (CoordinateEquation (finrank ℚ K))) {L N : ℕ}

include ht h1

/-- Grid-level soundness and completeness require no height hypothesis. -/
theorem image_solve (L : ℕ) :
    decodePoint (integralBasis K) '' {p | p ∈ solve t one sys L} =
      CoordinateGrid.grid (integralBasis K) (HeightEnumeration.candidates t L) ∩
        integralZeros (decodeSystem (integralBasis K) sys) := by
  ext p
  have hp := Set.ext_iff.mp (SystemGrid.image_solve (integralBasis K) ht h1 sys
    (HeightEnumeration.candidates t L)) p
  rw [Set.mem_image_equiv, Set.mem_setOf_eq, Set.mem_inter_iff] at hp
  rw [Set.mem_image_equiv, Set.mem_setOf_eq, solve, List.mem_filter, HeightEnumeration.solve,
    hp, test_spec K, Equiv.apply_symm_apply, and_assoc]
  rfl

/-- Apply coverage only to the integral locus, not to all field solutions. -/
theorem exact_image (h : Bounded (integralZeros (decodeSystem (integralBasis K) sys)) L) :
    decodePoint (integralBasis K) '' {p | p ∈ solve t one sys L} =
      integralZeros (decodeSystem (integralBasis K) sys) :=
  (image_solve K ht h1 sys L).trans (Set.inter_eq_self_of_subset_right
    (HeightEnumeration.cover (integralBasis K) ht (integralBasis_isIntegral K) h))

theorem complete (h : Bounded (integralZeros (decodeSystem (integralBasis K) sys)) L) :
    FiniteListComplete (K × K) (integralZeros (decodeSystem (integralBasis K) sys))
      ((solve t one sys L).map (decodePoint (integralBasis K))) := by
  intro p
  rw [← List.mem_iff_get, List.mem_map, ← exact_image K ht h1 sys h]
  rfl

theorem empty_iff (h : Bounded (integralZeros (decodeSystem (integralBasis K) sys)) L) :
    solve t one sys L = [] ↔ integralZeros (decodeSystem (integralBasis K) sys) = ∅ := by
  rw [← exact_image K ht h1 sys h, Set.image_eq_empty, Set.eq_empty_iff_forall_notMem,
    List.eq_nil_iff_forall_not_mem]
  rfl

/-- `List.isEmpty` decides nonexistence of a pair from the ring of integers. -/
theorem isEmpty_iff (h : Bounded (integralZeros (decodeSystem (integralBasis K) sys)) L) :
    (solve t one sys L).isEmpty = true ↔
      ∀ x y : 𝓞 K, ((x : K), (y : K)) ∉ zeros (decodeSystem (integralBasis K) sys) := by
  rw [List.isEmpty_iff, empty_iff K ht h1 sys h, integralZeros_empty_iff]

theorem exact_absolute (h : AbsoluteBounded (integralZeros (decodeSystem (integralBasis K) sys)) N) :
    decodePoint (integralBasis K) '' {p | p ∈ solveAbsolute t one sys N} =
      integralZeros (decodeSystem (integralBasis K) sys) :=
  exact_image K ht h1 sys (HeightEnumeration.relative_of_absolute (integralBasis K) h)

theorem exact_original (Fs : List (MvPolynomial (Fin 2) K))
    (h : AbsoluteBounded (integralZeros Fs) N) :
    decodePoint (integralBasis K) ''
      {p | p ∈ solveAbsolute t one (encodeSystem (integralBasis K) Fs) N} = integralZeros Fs := by
  have hb : AbsoluteBounded (integralZeros
      (decodeSystem (integralBasis K) (encodeSystem (integralBasis K) Fs))) N := by
    rwa [CoordinateEncode.decodeSystem_encodeSystem]
  simpa only [CoordinateEncode.decodeSystem_encodeSystem] using
    exact_absolute K ht h1 (encodeSystem (integralBasis K) Fs) hb

end HilbertTenth.BoundedIntegral
