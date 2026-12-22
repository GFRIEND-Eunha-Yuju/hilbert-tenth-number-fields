import HilbertTenth.FieldCoordinates
import HilbertTenth.IntegralBasisBound

/-!
# Testing integrality in integral-basis coordinates

The test reads only a finite vector of rationals. Its interpretation as membership
in the ring of integers uses the reindexed `NumberField.integralBasis` from
`IntegralBasisBound`; a basis of integral elements alone would not suffice.
-/

namespace HilbertTenth.IntegralCoordinates

open Module
open scoped NumberField
open FieldCoordinates (Coord decode encode decode_eq_sum encode_decode decode_encode)
open IntegralBasisBound (integralBasis integralBasis_isIntegral)

/-- Check the reduced denominators without computing in the number field. -/
def integralb {d : ℕ} (v : Coord d) : Bool := decide (∀ i, (v i).den = 1)

@[simp] theorem integralb_eq_true_iff {d : ℕ} (v : Coord d) :
    integralb v = true ↔ ∀ i, (v i).den = 1 := by
  rw [integralb, decide_eq_true_eq]

variable (K : Type*) [Field K] [NumberField K]

/-- The coordinates of a ring integer are the casts of its integer-basis coordinates. -/
theorem den_encode_integer (x : 𝓞 K) (i : Fin (finrank ℚ K)) :
    (encode (integralBasis K) (algebraMap (𝓞 K) K x) i).den = 1 := by
  rw [encode, Basis.equivFun_apply, integralBasis, Basis.repr_reindex_apply,
    NumberField.integralBasis_repr_apply]
  simp

/-- The rational coordinate lattice of the ring of integers has all denominators one. -/
theorem den_eq_one_iff_isIntegral (v : Coord (finrank ℚ K)) :
    (∀ i, (v i).den = 1) ↔ IsIntegral ℤ (decode (integralBasis K) v) := by
  constructor
  · intro h
    rw [decode_eq_sum]
    let S := (integralClosure ℤ K).toSubmodule
    change (∑ i, v i • integralBasis K i) ∈ S
    apply Submodule.sum_mem
    intro i _
    rw [← Rat.coe_int_num_of_den_eq_one (h i), Int.cast_smul_eq_zsmul]
    exact S.smul_mem _ (integralBasis_isIntegral K i)
  · intro h i
    let x : 𝓞 K := ⟨decode (integralBasis K) v, h⟩
    have hi := den_encode_integer K x i
    change (encode (integralBasis K) (decode (integralBasis K) v) i).den = 1 at hi
    rwa [encode_decode] at hi

/-- Correctness of the executable test on the given rational vector. -/
theorem integralb_spec (v : Coord (finrank ℚ K)) :
    integralb v = true ↔ IsIntegral ℤ (decode (integralBasis K) v) :=
  (integralb_eq_true_iff v).trans (den_eq_one_iff_isIntegral K v)

/-- A rejected vector cannot decode to an algebraic integer. -/
theorem integralb_false_spec (v : Coord (finrank ℚ K)) :
    integralb v = false ↔ ¬ IsIntegral ℤ (decode (integralBasis K) v) := by
  rw [← integralb_spec K v, Bool.not_eq_true]

/-- Equivalently, an accepted vector decodes to the image of a ring integer. -/
theorem integralb_iff_exists (v : Coord (finrank ℚ K)) :
    integralb v = true ↔ ∃ x : 𝓞 K, algebraMap (𝓞 K) K x = decode (integralBasis K) v := by
  rw [integralb_spec]
  constructor
  · intro h
    exact ⟨⟨_, h⟩, rfl⟩
  · rintro ⟨x, hx⟩
    rw [← hx]
    exact NumberField.RingOfIntegers.isIntegral_coe x

/-- When coordinates have already been obtained by encoding, test the original element. -/
theorem integralb_encode_iff (x : K) :
    integralb (encode (integralBasis K) x) = true ↔ IsIntegral ℤ x := by
  rw [integralb_spec K, decode_encode]

example : integralb ![(0 : ℚ), -3, 6 / 2] = true := by decide +kernel
example : integralb ![(0 : ℚ), -3, 1 / 2] = false := by decide +kernel

end HilbertTenth.IntegralCoordinates
