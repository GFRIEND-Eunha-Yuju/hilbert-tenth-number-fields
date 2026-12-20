import Plane.Factor
import Plane.Reduction
import Plane.TotalDegree
import Plane.LinearDegree

/-! # One integer product of local plane models

The caller supplies the replacement equations and their local correctness certificates.
No construction of the models or enumeration of the discarded loci is needed here.
The input is factored over `ℚ`; the output is the actual product over `ℤ`.
-/

namespace Plane.LinearProduct
open MvPolynomial Plane.Clear Plane.Delete

variable {ι : Type*}

/-- Rational solutions of the product are precisely the union of the local solutions.
This includes empty products and allows zero or constant output factors. -/
theorem intPoints_prod (t : Finset ι) (P : ι → MvPolynomial (Fin 2) ℤ) :
    intPoints (∏ i ∈ t, P i) = ⋃ i ∈ t, intPoints (P i) := by
  exact Factor.intPoints_integer_factorization _ t P (fun _ ↦ 1) 1 one_ne_zero
    (fun _ _ ↦ Nat.zero_lt_one) (by simp)

/-- Global detection uses only finiteness of the discarded part and local semantics.
An infinite original component contributes infinitely many output points; any output
point witnesses an infinite original component. No disjointness is required. -/
theorem prod_iff (F : MvPolynomial (Fin 2) ℤ) (K : Set (ℚ × ℚ)) (t : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℚ) (P : ι → MvPolynomial (Fin 2) ℤ)
    (hK : K.Finite) (hZ : intPoints F = K ∪ ⋃ i ∈ t, points (f i))
    (hdetect : ∀ i ∈ t, (intPoints (P i)).Nonempty → (points (f i)).Infinite)
    (hsurvive : ∀ i ∈ t, (points (f i)).Infinite → (intPoints (P i)).Infinite) :
    ((intPoints F).Infinite ↔ (intPoints (∏ i ∈ t, P i)).Nonempty) ∧
    ((intPoints (∏ i ∈ t, P i)).Nonempty ↔ (intPoints (∏ i ∈ t, P i)).Infinite) := by
  rw [hZ, Reduction.infinite_union_iff K t (fun i ↦ points (f i)) hK, intPoints_prod]
  have forward : (∃ i ∈ t, (points (f i)).Infinite) →
      (⋃ i ∈ t, intPoints (P i)).Infinite := by
    rintro ⟨i, hi, h⟩
    exact (hsurvive i hi h).mono fun _ hp ↦ Set.mem_iUnion₂.mpr ⟨i, hi, hp⟩
  have backward : (⋃ i ∈ t, intPoints (P i)).Nonempty →
      ∃ i ∈ t, (points (f i)).Infinite := by
    rintro ⟨p, hp⟩
    obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp hp
    exact ⟨i, hi, hdetect i hi ⟨p, h⟩⟩
  exact ⟨⟨fun h ↦ (forward h).nonempty, backward⟩,
    ⟨fun h ↦ forward (backward h), fun h ↦ h.nonempty⟩⟩

/-- Sum local inequalities for measured output degrees. Unlike an exact degree
formula this upper bound does not require the new product to be nonzero. -/
theorem totalDegree_prod_le (t : Finset ι) (P : ι → MvPolynomial (Fin 2) ℤ)
    (d : ι → ℕ) (D : ℕ) (hd : (∑ i ∈ t, d i) ≤ D)
    (hdeg : ∀ i ∈ t, 3 * (P i).totalDegree ≤ 16 * d i) :
    3 * (∏ i ∈ t, P i).totalDegree ≤ 16 * D := by
  calc
    _ ≤ 3 * ∑ i ∈ t, (P i).totalDegree := Nat.mul_le_mul_left 3 (totalDegree_finsetProd t P)
    _ ≤ 16 * ∑ i ∈ t, d i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum hdeg
    _ ≤ 16 * D := Nat.mul_le_mul_left 16 hd

/-- A prescribed model degree is sufficient even if the realized polynomial has
smaller degree. This turns `LinearDegree` branch data into the local inequality. -/
theorem local_bound {P : MvPolynomial (Fin 2) ℤ} {d n : ℕ}
    (hmodel : LinearDegree.ModelDegree d n) (hP : P.totalDegree ≤ n) :
    3 * P.totalDegree ≤ 16 * d :=
  (Nat.mul_le_mul_left 3 hP).trans hmodel.bound

/-- The retained indices `t` may be empty. The factorization supplies both the
input locus and its degree budget; only local facts are required about the models. -/
theorem linear_product [DecidableEq ι] (F : MvPolynomial (Fin 2) ℤ) (u t : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℚ) (e : ι → ℕ) (a : ℚ)
    (P : ι → MvPolynomial (Fin 2) ℤ) (hF : F ≠ 0) (ha : a ≠ 0)
    (he : ∀ i ∈ u, 0 < e i) (ht : t ⊆ u)
    (hfac : MvPolynomial.map (Int.castRingHom ℚ) F = C a * ∏ i ∈ u, f i ^ e i)
    (hfinite : ∀ i ∈ u \ t, (points (f i)).Finite)
    (hdetect : ∀ i ∈ t, (intPoints (P i)).Nonempty → (points (f i)).Infinite)
    (hsurvive : ∀ i ∈ t, (points (f i)).Infinite → (intPoints (P i)).Infinite)
    (hdeg : ∀ i ∈ t, 3 * (P i).totalDegree ≤ 16 * (f i).totalDegree) :
    let G := ∏ i ∈ t, P i
    intPoints G = (⋃ i ∈ t, intPoints (P i)) ∧
    ((intPoints F).Infinite ↔ (intPoints G).Nonempty) ∧
    ((intPoints G).Nonempty ↔ (intPoints G).Infinite) ∧
    3 * G.totalDegree ≤ 16 * F.totalDegree := by
  obtain ⟨hK, hZ⟩ := Factor.query_cover F u t f e a ha he hfac ht hfinite
  obtain ⟨hred, hinf⟩ := prod_iff F _ t f P hK hZ hdetect hsurvive
  have hd := TotalDegree.sum_totalDegree_le_of_rat_factorization F u t f e a hF he hfac ht
  exact ⟨intPoints_prod t P, hred, hinf,
    totalDegree_prod_le t P (fun i ↦ (f i).totalDegree) F.totalDegree hd hdeg⟩

end Plane.LinearProduct
