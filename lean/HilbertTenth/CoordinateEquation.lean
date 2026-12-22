import HilbertTenth.FieldCoordinates
import HilbertTenth.SparseEquation
import Mathlib.Data.Nat.BinaryRec

/-!
# Bivariate equations on rational coordinates

The executable part takes a multiplication table and the coordinates of one. It does not
use the pointwise multiplication on `Fin d → ℚ`, which generally gives the wrong product.
Only the correctness statements and translations refer to the number field.
-/

namespace HilbertTenth

open FieldCoordinates (Coord MulTable TableSpec)

/-- Wrap the sparse rows to keep the table evaluator distinct from `SparseEquation.eval`. -/
structure CoordinateEquation (d : ℕ) where
  rows : SparseEquation (Coord d)

namespace CoordinateEquation

abbrev Point (d : ℕ) := Coord d × Coord d

variable {d : ℕ}

/-- The additive identity is independent of the chosen basis. -/
def zero (d : ℕ) : Coord d := fun _ => 0

def isZero (x : Coord d) : Bool := FieldCoordinates.eqb x (zero d)

/-- Store intermediate results as vectors to avoid re-evaluating nested coordinate functions. -/
private def coords (v : Vector ℚ d) : Coord d := fun i => v[i.val]

private theorem coords_ofFn (x : Coord d) : coords (Vector.ofFn x) = x := by
  funext i
  simp [coords]

/-- Binary powering, including exponent zero even when the input is zero. -/
def pow (t : MulTable d) (one x : Coord d) (n : ℕ) : Coord d :=
  coords (Nat.binaryRecFromOne (motive := fun _ => Vector ℚ d)
    (Vector.ofFn one) (Vector.ofFn x) (fun odd _ _ a =>
      let sq := Vector.ofFn (FieldCoordinates.mul t (coords a) (coords a))
      if odd then Vector.ofFn (FieldCoordinates.mul t (coords sq) x) else sq) n)

/-- Evaluate every occurrence, including repeated exponents and zero coefficients. -/
def eval (t : MulTable d) (one : Coord d) (s : CoordinateEquation d) (p : Point d) : Coord d :=
  coords (s.rows.foldr (fun r acc =>
    let cx := Vector.ofFn (FieldCoordinates.mul t r.2.2 (pow t one p.1 r.1))
    let term := FieldCoordinates.mul t (coords cx) (pow t one p.2 r.2.1)
    Vector.ofFn (FieldCoordinates.add term (coords acc))) (Vector.ofFn (zero d)))

/-- A test at a supplied point, not a decision procedure for existence. -/
def isSolution (t : MulTable d) (one : Coord d) (s : CoordinateEquation d) (p : Point d) : Bool :=
  isZero (eval t one s p)

noncomputable section

variable {K : Type*} [Field K] [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K)

def decodePoint : Point d ≃ K × K :=
  (FieldCoordinates.decode b).toEquiv.prodCongr (FieldCoordinates.decode b).toEquiv

def encodePoint : K × K ≃ Point d := (decodePoint b).symm

theorem decodePoint_apply (p : Point d) :
    decodePoint b p = (FieldCoordinates.decode b p.1, FieldCoordinates.decode b p.2) := rfl

theorem encodePoint_apply (p : K × K) :
    encodePoint b p = (FieldCoordinates.encode b p.1, FieldCoordinates.encode b p.2) := rfl

@[simp] theorem decodePoint_encodePoint (p : K × K) : decodePoint b (encodePoint b p) = p :=
  (decodePoint b).apply_symm_apply p

@[simp] theorem encodePoint_decodePoint (p : Point d) : encodePoint b (decodePoint b p) = p :=
  (decodePoint b).symm_apply_apply p

theorem decodePoint_bijective : Function.Bijective (decodePoint b) := (decodePoint b).bijective

/-- Convert coefficients only; never sort, combine or discard rows. -/
def decodeSparse (s : CoordinateEquation d) : SparseEquation K :=
  s.rows.map fun r => (r.1, r.2.1, FieldCoordinates.decode b r.2.2)

def encodeSparse (s : SparseEquation K) : CoordinateEquation d :=
  ⟨s.map fun r => (r.1, r.2.1, FieldCoordinates.encode b r.2.2)⟩

@[simp] theorem decodeSparse_encodeSparse (s : SparseEquation K) :
    decodeSparse b (encodeSparse b s) = s := by
  simp [decodeSparse, encodeSparse, Function.comp_def]

@[simp] theorem encodeSparse_decodeSparse (s : CoordinateEquation d) :
    encodeSparse b (decodeSparse b s) = s := by
  simp [decodeSparse, encodeSparse, Function.comp_def]

theorem encodeSparse_surjective : Function.Surjective (encodeSparse b) :=
  fun s => ⟨decodeSparse b s, encodeSparse_decodeSparse b s⟩

/-- Interpret the actual polynomial, not just its values. -/
def decode (s : CoordinateEquation d) : PlaneEquation K :=
  SparseEquation.decode (decodeSparse b s)

def encode (e : PlaneEquation K) : CoordinateEquation d :=
  encodeSparse b (SparseEquation.encode e)

@[simp] theorem decode_encode (e : PlaneEquation K) : decode b (encode b e) = e := by
  rw [encode, decode, decodeSparse_encodeSparse, SparseEquation.decode_encode]

theorem decode_surjective : Function.Surjective (decode b) :=
  fun e => ⟨encode b e, decode_encode b e⟩

@[simp] theorem decode_zero : FieldCoordinates.decode b (zero d) = 0 :=
  map_zero (FieldCoordinates.decode b)

/-- The converse surjectivity fails for polynomial encoding: an explicit zero row
and the empty input decode to the same polynomial. -/
theorem encode_not_surjective : ¬ Function.Surjective (encode b) := by
  intro h
  obtain ⟨e, he⟩ := h ⟨[(0, 0, zero d)]⟩
  have he0 : e = ⟨0⟩ := by
    rw [← decode_encode b e, he]
    simp [decode, decodeSparse, SparseEquation.decode]
  subst e
  simp [encode, encodeSparse, SparseEquation.encode] at he

theorem isZero_spec (x : Coord d) : isZero x = true ↔ FieldCoordinates.decode b x = 0 := by
  rw [isZero, FieldCoordinates.eqb_spec b, decode_zero]

variable {t : MulTable d} {one : Coord d} (ht : TableSpec b t)
  (h1 : FieldCoordinates.decode b one = 1)
include ht h1

theorem decode_pow (x : Coord d) (n : ℕ) :
    FieldCoordinates.decode b (pow t one x n) = FieldCoordinates.decode b x ^ n := by
  simp only [pow, coords_ofFn]
  induction n using Nat.binaryRecFromOne with
  | zero => simp [h1, coords_ofFn]
  | one => simp [coords_ofFn]
  | bit odd n hn ih =>
    rw [Nat.binaryRecFromOne_eq odd n hn]
    cases odd <;> simp only [Bool.false_eq_true, if_false, if_true, coords_ofFn,
      FieldCoordinates.decode_mul b ht, ih, Nat.bit_false_apply, Nat.bit_true_apply,
      pow_succ, two_mul, pow_add]

theorem decode_eval_sparse (s : CoordinateEquation d) (p : Point d) :
    FieldCoordinates.decode b (eval t one s p) =
      SparseEquation.eval (decodeSparse b s) (decodePoint b p) := by
  obtain ⟨rows⟩ := s
  induction rows with
  | nil => simp [eval, decodeSparse, coords_ofFn]
  | cons r rows ih =>
    obtain ⟨i, j, c⟩ := r
    simp only [eval, decodeSparse, decodePoint_apply, List.foldr_cons, List.map_cons,
      coords_ofFn, FieldCoordinates.decode_add, FieldCoordinates.decode_mul b ht,
      decode_pow b ht h1, SparseEquation.eval_cons] at ih ⊢
    rw [ih]

theorem decode_eval (s : CoordinateEquation d) (p : Point d) :
    FieldCoordinates.decode b (eval t one s p) = (decode b s).eval (decodePoint b p) := by
  rw [decode, SparseEquation.eval_decode, decode_eval_sparse b ht h1]

theorem eval_encode (e : PlaneEquation K) (p : K × K) :
    eval t one (encode b e) (encodePoint b p) = FieldCoordinates.encode b (e.eval p) := by
  apply (FieldCoordinates.decode b).injective
  rw [decode_eval b ht h1, decode_encode, decodePoint_encodePoint, FieldCoordinates.decode_encode]

theorem isSolution_eq_true (s : CoordinateEquation d) (p : Point d) :
    isSolution t one s p = true ↔ decodePoint b p ∈ (decode b s).solutions := by
  rw [isSolution, isZero_spec b, decode_eval b ht h1, PlaneEquation.mem_solutions]

theorem isSolution_eq_false (s : CoordinateEquation d) (p : Point d) :
    isSolution t one s p = false ↔ decodePoint b p ∉ (decode b s).solutions := by
  rw [← Bool.not_eq_true, isSolution_eq_true b ht h1]

theorem isSolution_encode (e : PlaneEquation K) (p : K × K) :
    isSolution t one (encode b e) (encodePoint b p) = true ↔ p ∈ e.solutions := by
  rw [isSolution_eq_true b ht h1, decode_encode, decodePoint_encodePoint]

/-- The accepted coordinate points cover exactly the semantic solution set. -/
theorem image_isSolution (s : CoordinateEquation d) :
    decodePoint b '' {p | isSolution t one s p = true} = (decode b s).solutions := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (isSolution_eq_true b ht h1 s p).mp hp
  · intro hq
    refine ⟨encodePoint b q, (isSolution_eq_true b ht h1 s _).mpr ?_, decodePoint_encodePoint b q⟩
    rwa [decodePoint_encodePoint]

theorem exists_isSolution_iff (s : CoordinateEquation d) :
    (∃ p, isSolution t one s p = true) ↔ (decode b s).solutions.Nonempty := by
  rw [← image_isSolution b ht h1, Set.image_nonempty]
  rfl

end
end CoordinateEquation
end HilbertTenth
