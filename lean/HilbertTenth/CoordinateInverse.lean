import HilbertTenth.FieldCoordinates
import HilbertTenth.CoordinateStream

/-!
# Inversion and division by search in rational coordinates

The basis is used only to justify termination and correctness. At runtime we check for
zero, then search the vector stream for a right inverse using the supplied multiplication
table and unit vector. The inline wrappers erase even a noncomputable basis at call sites.
-/

namespace HilbertTenth.CoordinateInverse

open FieldCoordinates (Coord MulTable TableSpec decode encode mul eqb eqb_spec eqb_eq_true_iff
  decode_encode decode_mul)
open CoordinateStream (vector vector_surjective)

variable {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K)
  {t : MulTable d} {one : Coord d} (ht : TableSpec b t) (h1 : decode b one = 1)

include ht h1 in
private theorem exists_index (x : Coord d) (hx : ¬ eqb x 0 = true) :
    ∃ n, eqb (mul t x (vector d n)) one = true := by
  have hne : decode b x ≠ 0 := by simpa only [eqb_spec b, map_zero] using hx
  obtain ⟨n, hn⟩ := vector_surjective d (encode b (decode b x)⁻¹)
  refine ⟨n, ?_⟩
  rw [hn, eqb_spec b, decode_mul b ht, decode_encode, mul_inv_cancel₀ hne, h1]

/-- Return zero at zero; otherwise take the first vector whose product with `x` is `one`. -/
@[macro_inline] def inv (x : Coord d) : Coord d :=
  if hx : eqb x 0 then 0 else vector d (Nat.find (exists_index b ht h1 x hx))

@[simp] theorem inv_zero : inv b ht h1 0 = 0 := by
  simp [inv]

theorem mul_inv_cancel (x : Coord d) (hx : x ≠ 0) : mul t x (inv b ht h1 x) = one := by
  have h : ¬ eqb x 0 = true := mt (eqb_eq_true_iff x 0).mp hx
  rw [inv, dif_neg h]
  exact (eqb_eq_true_iff _ _).mp (Nat.find_spec (exists_index b ht h1 x h))

theorem decode_inv (x : Coord d) : decode b (inv b ht h1 x) = (decode b x)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx]
  · apply eq_inv_of_mul_eq_one_right
    rw [← decode_mul b ht, mul_inv_cancel b ht h1 x hx, h1]

/-- Division uses the table product, not pointwise division of rational vectors. -/
@[macro_inline] def div (x y : Coord d) : Coord d := mul t x (inv b ht h1 y)

theorem decode_div (x y : Coord d) :
    decode b (div b ht h1 x y) = decode b x / decode b y := by
  rw [div, decode_mul b ht, decode_inv b ht h1, div_eq_mul_inv]

@[simp] theorem div_zero (x : Coord d) : div b ht h1 x 0 = 0 := by
  apply (decode b).injective
  simp [decode_div b ht h1]

end HilbertTenth.CoordinateInverse
