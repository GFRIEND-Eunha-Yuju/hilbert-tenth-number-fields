import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Executable rational coordinates for a number field

The runtime inputs are rational vectors and an explicit table of structure constants.
`decode` and `basisTable` are mathematical specifications, not extraction algorithms.
A caller supplies the table and proves `TableSpec` for the chosen basis; a presentation
name alone supplies neither. The basis already witnesses finite dimension over `ℚ`.
-/

namespace HilbertTenth.FieldCoordinates

/-- Coefficients in a fixed order, with no elements of the ambient field required. -/
abbrev Coord (d : ℕ) := Fin d → ℚ

/-- `t i j k` is the coefficient at `k` in the product of basis elements `i` and `j`. -/
abbrev MulTable (d : ℕ) := Fin d → Fin d → Coord d

variable {d : ℕ}

/-- Add coefficient vectors pointwise. -/
def add (x y : Coord d) : Coord d := fun i => x i + y i

@[simp] theorem add_apply (x y : Coord d) (k : Fin d) : add x y k = x k + y k := rfl

/-- Bilinear extension of the supplied table, using only rational arithmetic. -/
def mul (t : MulTable d) (x y : Coord d) : Coord d :=
  ∑ i, ∑ j, (x i * y j) • t i j

theorem mul_apply (t : MulTable d) (x y : Coord d) (k : Fin d) :
    mul t x y k = ∑ i, ∑ j, x i * y j * t i j k := by
  simp only [mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Test equality by checking the finitely many rational coordinates. -/
def eqb (x y : Coord d) : Bool := decide (∀ i, x i = y i)

@[simp] theorem eqb_eq_true_iff (x y : Coord d) : eqb x y = true ↔ x = y := by
  rw [eqb, decide_eq_true_eq, funext_iff]

variable {K : Type*} [Field K] [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K)

/-- The decoding bijection, bundled with its linearity and inverse. -/
noncomputable def decode : Coord d ≃ₗ[ℚ] K := b.equivFun.symm

/-- The mathematical inverse of decoding. -/
noncomputable def encode : K ≃ₗ[ℚ] Coord d := b.equivFun

theorem decode_eq_sum (x : Coord d) : decode b x = ∑ i, x i • b i :=
  b.equivFun_symm_apply x

theorem decode_bijective : Function.Bijective (decode b) := (decode b).bijective

@[simp] theorem decode_encode (a : K) : decode b (encode b a) = a :=
  b.equivFun.symm_apply_apply a

@[simp] theorem encode_decode (x : Coord d) : encode b (decode b x) = x :=
  b.equivFun.apply_symm_apply x

theorem decode_add (x y : Coord d) : decode b (add x y) = decode b x + decode b y :=
  map_add (decode b) x y

theorem encode_add (a c : K) : encode b (a + c) = add (encode b a) (encode b c) :=
  map_add (encode b) a c

theorem eqb_spec (x y : Coord d) : eqb x y = true ↔ decode b x = decode b y :=
  (eqb_eq_true_iff x y).trans (decode b).injective.eq_iff.symm

theorem eqb_false_spec (x y : Coord d) : eqb x y = false ↔ decode b x ≠ decode b y := by
  rw [← Bool.not_eq_true, eqb_spec b]

/-- Correctness obligation for the rational data passed to `mul`. -/
def TableSpec (t : MulTable d) : Prop := ∀ i j, decode b (t i j) = b i * b j

/-- Reference structure constants. This definition need not run in the field algorithm. -/
noncomputable def basisTable : MulTable d := fun i j => encode b (b i * b j)

theorem basisTable_apply (i j k : Fin d) : basisTable b i j k = b.repr (b i * b j) k :=
  rfl

theorem basisTable_spec : TableSpec b (basisTable b) :=
  fun i j => decode_encode b (b i * b j)

theorem tableSpec_iff (t : MulTable d) : TableSpec b t ↔ t = basisTable b := by
  constructor
  · intro h
    funext i j
    exact (decode b).injective ((h i j).trans (basisTable_spec b i j).symm)
  · rintro rfl
    exact basisTable_spec b

theorem decode_mul {t : MulTable d} (ht : TableSpec b t) (x y : Coord d) :
    decode b (mul t x y) = decode b x * decode b y := by
  rw [decode_eq_sum b x, decode_eq_sum b y, Finset.sum_mul]
  unfold TableSpec at ht
  simp only [mul, map_sum, map_smul, ht, Finset.mul_sum, smul_mul_smul_comm]

theorem decode_mul_basisTable (x y : Coord d) :
    decode b (mul (basisTable b) x y) = decode b x * decode b y :=
  decode_mul b (basisTable_spec b) x y

theorem encode_mul {t : MulTable d} (ht : TableSpec b t) (a c : K) :
    encode b (a * c) = mul t (encode b a) (encode b c) := by
  apply (decode b).injective
  rw [decode_mul b ht, decode_encode, decode_encode, decode_encode]

end HilbertTenth.FieldCoordinates
