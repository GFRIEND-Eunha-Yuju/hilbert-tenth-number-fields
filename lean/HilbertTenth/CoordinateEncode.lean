import HilbertTenth.CoordinateEquation

/-!
# Polynomial arithmetic and finite systems on rational coordinate rows

Raw tables round-trip literally, including repetitions and zero coefficients. Passing
through polynomials preserves the polynomial and all test results, not the row order.
The executable operations below do not require a field instance or a choice of basis.
-/

namespace HilbertTenth.CoordinateEncode

open FieldCoordinates (Coord MulTable TableSpec)
open CoordinateEquation (Point eval isSolution decodePoint encodePoint)

variable {d : ℕ}

/-- One list of `(x exponent, y exponent, coefficient vector)` per equation. -/
def ofTables (rs : List (SparseEquation (Coord d))) : List (CoordinateEquation d) :=
  rs.map CoordinateEquation.mk

def toTables (ss : List (CoordinateEquation d)) : List (SparseEquation (Coord d)) :=
  ss.map CoordinateEquation.rows

@[simp] theorem toTables_ofTables (rs : List (SparseEquation (Coord d))) :
    toTables (ofTables rs) = rs := by
  simp [toTables, ofTables, Function.comp_def]

@[simp] theorem ofTables_toTables (ss : List (CoordinateEquation d)) :
    ofTables (toTables ss) = ss := by
  simp [toTables, ofTables, Function.comp_def]

def add (s u : CoordinateEquation d) : CoordinateEquation d := ⟨s.rows ++ u.rows⟩

def neg (s : CoordinateEquation d) : CoordinateEquation d :=
  ⟨s.rows.map fun r => (r.1, r.2.1, -r.2.2)⟩

def sub (s u : CoordinateEquation d) : CoordinateEquation d := add s (neg u)

private abbrev Row (d : ℕ) := ℕ × ℕ × Coord d

/-- Materialize each product once, even if used in several subsequent multiplications. -/
private def cache (x : Coord d) : Coord d :=
  let v := Vector.ofFn x
  fun k => v[k.val]

private theorem cache_eq (x : Coord d) : cache x = x := by
  funext i
  simp [cache]

private def rowMul (t : MulTable d) (a c : Row d) : Row d :=
  (a.1 + c.1, a.2.1 + c.2.1, cache (FieldCoordinates.mul t a.2.2 c.2.2))

/-- All cross terms; no ordering, equality or normalization of coefficients is needed. -/
def mul (t : MulTable d) (s u : CoordinateEquation d) : CoordinateEquation d :=
  ⟨s.rows.flatMap fun a => u.rows.map (rowMul t a)⟩

def pow (t : MulTable d) (one : Coord d) (s : CoordinateEquation d) : ℕ → CoordinateEquation d
  | 0 => ⟨[(0, 0, one)]⟩
  | n + 1 => mul t (pow t one s n) s

/-- Compile equalities between expressions to a conjunction of zero tests. -/
def differences (es : List (CoordinateEquation d × CoordinateEquation d)) :
    List (CoordinateEquation d) :=
  es.map fun z => sub z.1 z.2

/-- Test one supplied point; the empty system imposes no conditions. -/
def testSystem (t : MulTable d) (one : Coord d) (ss : List (CoordinateEquation d))
    (p : Point d) : Bool :=
  ss.all fun s => isSolution t one s p

noncomputable section

variable {K : Type*} [Field K] [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K)

def encode (F : MvPolynomial (Fin 2) K) : CoordinateEquation d :=
  CoordinateEquation.encode b ⟨F⟩

def decode (s : CoordinateEquation d) : MvPolynomial (Fin 2) K :=
  (CoordinateEquation.decode b s).polynomial

@[simp] theorem decode_encode (F : MvPolynomial (Fin 2) K) : decode b (encode b F) = F := by
  rw [decode, encode, CoordinateEquation.decode_encode]

theorem decode_surjective : Function.Surjective (decode b) :=
  fun F => ⟨encode b F, decode_encode b F⟩

def encodeSystem (Fs : List (MvPolynomial (Fin 2) K)) : List (CoordinateEquation d) :=
  Fs.map (encode b)

def decodeSystem (ss : List (CoordinateEquation d)) : List (MvPolynomial (Fin 2) K) :=
  ss.map (decode b)

@[simp] theorem decodeSystem_encodeSystem (Fs : List (MvPolynomial (Fin 2) K)) :
    decodeSystem b (encodeSystem b Fs) = Fs := by
  simp [decodeSystem, encodeSystem, Function.comp_def]

private def rowPoly (r : Row d) : MvPolynomial (Fin 2) K :=
  MvPolynomial.C (FieldCoordinates.decode b r.2.2) * MvPolynomial.X 0 ^ r.1 *
    MvPolynomial.X 1 ^ r.2.1

private theorem decode_rows (s : CoordinateEquation d) :
    decode b s = (s.rows.map (rowPoly b)).sum := by
  simp only [decode, CoordinateEquation.decode, CoordinateEquation.decodeSparse,
    SparseEquation.decode, List.map_map]
  rfl

@[simp] theorem decode_add (s u : CoordinateEquation d) :
    decode b (add s u) = decode b s + decode b u := by
  simp [decode_rows, add]

@[simp] theorem decode_neg (s : CoordinateEquation d) : decode b (neg s) = -decode b s := by
  simp only [decode_rows, neg]
  induction s.rows with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp [rowPoly, add_comm]

@[simp] theorem decode_sub (s u : CoordinateEquation d) :
    decode b (sub s u) = decode b s - decode b u := by
  rw [sub, decode_add, decode_neg, sub_eq_add_neg]

theorem decodeSystem_differences (es : List (CoordinateEquation d × CoordinateEquation d)) :
    decodeSystem b (differences es) = es.map (fun z => decode b z.1 - decode b z.2) := by
  simp [differences, decodeSystem, Function.comp_def]

variable {t : MulTable d} {one : Coord d}

private theorem rowPoly_mul (ht : TableSpec b t) (a c : Row d) :
    rowPoly b (rowMul t a c) = rowPoly b a * rowPoly b c := by
  simp only [rowPoly, rowMul, cache_eq, FieldCoordinates.decode_mul b ht, map_mul, pow_add]
  ac_rfl

theorem decode_mul (ht : TableSpec b t) (s u : CoordinateEquation d) :
    decode b (mul t s u) = decode b s * decode b u := by
  simp only [decode_rows, mul]
  induction s.rows with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons, add_mul]
    simp only [List.map_map, Function.comp_def, rowPoly_mul b ht, List.sum_map_mul_left]

variable (ht : TableSpec b t) (h1 : FieldCoordinates.decode b one = 1)
include ht h1

theorem decode_pow (s : CoordinateEquation d) (n : ℕ) :
    decode b (pow t one s n) = decode b s ^ n := by
  induction n with
  | zero => simp [pow, decode_rows, rowPoly, h1]
  | succ n ih => rw [pow, decode_mul b ht, ih, pow_succ]

theorem decode_eval (s : CoordinateEquation d) (p : Point d) :
    FieldCoordinates.decode b (eval t one s p) =
      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then FieldCoordinates.decode b p.1
        else FieldCoordinates.decode b p.2) (decode b s) :=
  CoordinateEquation.decode_eval b ht h1 s p

theorem eval_add (s u : CoordinateEquation d) (p : Point d) :
    eval t one (add s u) p = FieldCoordinates.add (eval t one s p) (eval t one u p) := by
  apply (FieldCoordinates.decode b).injective
  simp only [FieldCoordinates.decode_add, decode_eval b ht h1, decode_add, map_add]

theorem eval_neg (s : CoordinateEquation d) (p : Point d) :
    eval t one (neg s) p = -eval t one s p := by
  apply (FieldCoordinates.decode b).injective
  simp only [map_neg, decode_eval b ht h1, decode_neg]

theorem eval_sub (s u : CoordinateEquation d) (p : Point d) :
    eval t one (sub s u) p = eval t one s p - eval t one u p := by
  apply (FieldCoordinates.decode b).injective
  simp only [map_sub, decode_eval b ht h1, decode_sub]

theorem eval_mul (s u : CoordinateEquation d) (p : Point d) :
    eval t one (mul t s u) p = FieldCoordinates.mul t (eval t one s p) (eval t one u p) := by
  apply (FieldCoordinates.decode b).injective
  simp only [FieldCoordinates.decode_mul b ht, decode_eval b ht h1, decode_mul b ht, map_mul]

theorem eval_pow (s : CoordinateEquation d) (n : ℕ) (p : Point d) :
    eval t one (pow t one s n) p = CoordinateEquation.pow t one (eval t one s p) n := by
  apply (FieldCoordinates.decode b).injective
  simp only [CoordinateEquation.decode_pow b ht h1, decode_eval b ht h1, decode_pow b ht h1,
    map_pow]

theorem eval_encode_decode (s : CoordinateEquation d) (p : Point d) :
    eval t one (encode b (decode b s)) p = eval t one s p := by
  apply (FieldCoordinates.decode b).injective
  simp only [decode_eval b ht h1, decode_encode]

theorem testSystem_differences (es : List (CoordinateEquation d × CoordinateEquation d))
    (p : Point d) :
    testSystem t one (differences es) p = true ↔ ∀ z ∈ es, eval t one z.1 p = eval t one z.2 p := by
  have hz : CoordinateEquation.zero d = (0 : Coord d) := rfl
  simp [testSystem, differences, List.all_eq_true, CoordinateEquation.isSolution,
    CoordinateEquation.isZero, eval_sub b ht h1, hz, sub_eq_zero]

theorem testSystem_iff (ss : List (CoordinateEquation d)) (p : Point d) :
    testSystem t one ss p = true ↔
      ∀ F ∈ decodeSystem b ss, decodePoint b p ∈ (⟨F⟩ : PlaneEquation K).solutions := by
  simp [testSystem, List.all_eq_true, CoordinateEquation.isSolution_eq_true b ht h1,
    decodeSystem, decode]

theorem testSystem_encodeSystem (Fs : List (MvPolynomial (Fin 2) K)) (q : K × K) :
    testSystem t one (encodeSystem b Fs) (encodePoint b q) = true ↔
      ∀ F ∈ Fs, q ∈ (⟨F⟩ : PlaneEquation K).solutions := by
  rw [testSystem_iff b ht h1, decodeSystem_encodeSystem, CoordinateEquation.decodePoint_encodePoint]

theorem exists_testSystem_iff (ss : List (CoordinateEquation d)) :
    (∃ p, testSystem t one ss p = true) ↔
      ∃ q : K × K, ∀ F ∈ decodeSystem b ss, q ∈ (⟨F⟩ : PlaneEquation K).solutions := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨decodePoint b p, (testSystem_iff b ht h1 ss p).mp hp⟩
  · rintro ⟨q, hq⟩
    refine ⟨encodePoint b q, (testSystem_iff b ht h1 ss _).mpr ?_⟩
    rwa [CoordinateEquation.decodePoint_encodePoint]

/-- Even noncanonical input tables give exactly the same Boolean after re-encoding. -/
theorem testSystem_encode_decode (ss : List (CoordinateEquation d)) (p : Point d) :
    testSystem t one (encodeSystem b (decodeSystem b ss)) p = testSystem t one ss p := by
  rw [Bool.eq_iff_iff, testSystem_iff b ht h1, testSystem_iff b ht h1, decodeSystem_encodeSystem]

end
end HilbertTenth.CoordinateEncode
