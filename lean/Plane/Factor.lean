import Plane.Clear
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Set.Finite.Lattice

/-! # Rational loci from a supplied polynomial factorisation

An equality of polynomials, rather than an assumed equality of loci, is the certificate.
The factors need not be distinct or irreducible. Multiplicities must be positive only on
active indices. The exceptional factors need only have finite rational loci.
-/
namespace Plane.Factor
open Plane.Delete Plane.Clear MvPolynomial

variable {ι : Type*}

/-- Base change of the actual integer input, in the coordinates used by `points`. -/
theorem points_map_int (F : MvPolynomial (Fin 2) ℤ) :
    points (MvPolynomial.map (Int.castRingHom ℚ) F) = intPoints F := by
  ext p
  simp only [points, intPoints, Set.mem_ofPred_eq, eval_map]

theorem points_C_mul (a : ℚ) (ha : a ≠ 0) (f : MvPolynomial (Fin 2) ℚ) :
    points (C a * f) = points f := by
  ext p
  simp only [points, Set.mem_ofPred_eq, map_mul, eval_C, mul_eq_zero, or_iff_right ha]

theorem intPoints_C_mul (a : ℤ) (ha : a ≠ 0) (F : MvPolynomial (Fin 2) ℤ) :
    intPoints (C a * F) = intPoints F := by
  have hn : Int.castRingHom ℚ a ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [← points_map_int, map_mul, map_C, points_C_mul _ hn, points_map_int]

theorem points_pow (f : MvPolynomial (Fin 2) ℚ) (n : ℕ) (hn : 0 < n) :
    points (f ^ n) = points f := by
  ext p
  simp only [points, Set.mem_ofPred_eq, map_pow, pow_eq_zero_iff hn.ne']

/-- Scalar and positive multiplicities disappear from the set of rational points. -/
theorem points_factorization (t : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ)
    (e : ι → ℕ) (a : ℚ) (ha : a ≠ 0) (he : ∀ i ∈ t, 0 < e i) :
    points (C a * ∏ i ∈ t, f i ^ e i) = ⋃ i ∈ t, points (f i) := by
  rw [points_C_mul a ha]
  ext p
  rw [mem_prod_iff, Set.mem_iUnion₂]
  constructor
  · rintro ⟨i, hi, hp⟩
    rw [points_pow _ _ (he i hi)] at hp
    exact ⟨i, hi, hp⟩
  · rintro ⟨i, hi, hp⟩
    exact ⟨i, hi, by rwa [points_pow _ _ (he i hi)]⟩

/-- A factorisation after mapping the integer input into the rational polynomial ring. -/
theorem intPoints_factorization (F : MvPolynomial (Fin 2) ℤ) (t : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℚ) (e : ι → ℕ) (a : ℚ)
    (ha : a ≠ 0) (he : ∀ i ∈ t, 0 < e i)
    (hfac : MvPolynomial.map (Int.castRingHom ℚ) F = C a * ∏ i ∈ t, f i ^ e i) :
    intPoints F = ⋃ i ∈ t, points (f i) := by
  rw [← points_map_int, hfac, points_factorization t f e a ha he]

/-- The same bridge for a factorisation supplied entirely over the integers. -/
theorem intPoints_integer_factorization (F : MvPolynomial (Fin 2) ℤ) (t : Finset ι)
    (g : ι → MvPolynomial (Fin 2) ℤ) (e : ι → ℕ) (a : ℤ)
    (ha : a ≠ 0) (he : ∀ i ∈ t, 0 < e i) (hfac : F = C a * ∏ i ∈ t, g i ^ e i) :
    intPoints F = ⋃ i ∈ t, intPoints (g i) := by
  have hn : Int.castRingHom ℚ a ≠ 0 := Int.cast_ne_zero.mpr ha
  have h := intPoints_factorization F t (fun i ↦ MvPolynomial.map (Int.castRingHom ℚ) (g i))
    e (Int.castRingHom ℚ a) hn he (by rw [hfac]; simp only [map_mul, map_C, map_prod, map_pow])
  simpa only [points_map_int] using h

/-- With `t` retained from `u`, the omitted indices give exactly the residual locus.
No disjointness of the loci or enumeration of their points is required. -/
theorem query_cover [DecidableEq ι] (F : MvPolynomial (Fin 2) ℤ) (u t : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℚ) (e : ι → ℕ) (a : ℚ)
    (ha : a ≠ 0) (he : ∀ i ∈ u, 0 < e i)
    (hfac : MvPolynomial.map (Int.castRingHom ℚ) F = C a * ∏ i ∈ u, f i ^ e i)
    (ht : t ⊆ u) (hfinite : ∀ i ∈ u \ t, (points (f i)).Finite) :
    (⋃ i ∈ u \ t, points (f i)).Finite ∧
      intPoints F = (⋃ i ∈ u \ t, points (f i)) ∪ ⋃ i ∈ t, points (f i) := by
  refine ⟨(u \ t).finite_toSet.biUnion (t := fun i ↦ points (f i)) hfinite, ?_⟩
  rw [intPoints_factorization F u f e a ha he hfac]
  ext p
  simp only [Set.mem_union, Set.mem_iUnion₂]
  constructor
  · rintro ⟨i, hi, hp⟩
    by_cases hit : i ∈ t
    · exact Or.inr ⟨i, hit, hp⟩
    · exact Or.inl ⟨i, Finset.mem_sdiff.mpr ⟨hi, hit⟩, hp⟩
  · rintro (⟨i, hi, hp⟩ | ⟨i, hi, hp⟩)
    · exact ⟨i, (Finset.mem_sdiff.mp hi).1, hp⟩
    · exact ⟨i, ht hi, hp⟩

/-- Empty products are one, including when the indexing type itself is empty. -/
theorem points_empty_product (f : ι → MvPolynomial (Fin 2) ℚ) :
    points (∏ i ∈ (∅ : Finset ι), f i) = ∅ := by
  ext p
  simp [points]

theorem intPoints_empty_product (g : ι → MvPolynomial (Fin 2) ℤ) :
    intPoints (∏ i ∈ (∅ : Finset ι), g i) = ∅ := by
  rw [← points_map_int, map_prod, points_empty_product]

theorem intPoints_C (a : ℤ) (ha : a ≠ 0) : intPoints (C a) = ∅ := by
  have hn : Int.castRingHom ℚ a ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [← points_map_int, map_C]
  ext p
  simp only [points, Set.mem_ofPred_eq, eval_C, Set.notMem_empty, hn]

theorem points_zero : points 0 = Set.univ := by
  ext p
  simp [points]

theorem intPoints_zero : intPoints 0 = Set.univ := by
  rw [← points_map_int, map_zero, points_zero]

theorem points_zero_infinite : (points 0).Infinite := by
  rw [points_zero]
  exact Set.infinite_univ

theorem intPoints_zero_infinite : (intPoints 0).Infinite := by
  rw [intPoints_zero]
  exact Set.infinite_univ

end Plane.Factor
