import HilbertTenth.CoordinateEncode
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Encodable.Pi

/-!
# Finite codes for coordinate equations

`encodeNat` and `decodeNat` give a single natural number interface. Open the scope
`HilbertTenth.EquationCode` for the equation instance. The structured interface keeps
lists as lists instead of repeatedly pairing long inputs into a single number. Only
rational entries are packed; the dimension is supplied to the decoder.

These are executable data conversions, not proofs of `Computable` or `Primrec`.
Successful decoding checks the format, not the field laws for a supplied table.
-/

namespace HilbertTenth.EquationCode

open FieldCoordinates (Coord MulTable)
open CoordinateEquation (Point)

variable {d : ℕ} {α β : Type}

/-- Use the original sparse rows, including their order and multiplicities. -/
scoped instance instEncodableEquation : Encodable (CoordinateEquation d) :=
  Encodable.ofLeftInverse CoordinateEquation.rows CoordinateEquation.mk (fun _ => rfl)

def encodeNat [Encodable α] (x : α) : ℕ := Encodable.encode x

/-- Reject natural numbers outside the range of the chosen encoder. -/
def decodeNat (α : Type) [Encodable α] : ℕ → Option α := Encodable.decode₂ α

theorem decodeNat_eq_some_iff [Encodable α] {n : ℕ} {x : α} :
    decodeNat α n = some x ↔ encodeNat x = n := Encodable.decode₂_eq_some

@[simp] theorem decodeNat_encodeNat [Encodable α] (x : α) :
    decodeNat α (encodeNat x) = some x := Encodable.decode₂_encode x

/-! ## Shape checks for the list interface -/

private theorem mapM_iff {enc : α → β} {dec : β → Option α}
    (ok : ∀ {b a}, dec b = some a ↔ enc a = b) {ys : List β} {xs : List α} :
    ys.mapM dec = some xs ↔ xs.map enc = ys := by
  induction ys generalizing xs with
  | nil => cases xs <;> simp
  | cons y ys ih =>
    cases xs <;> simp [List.mapM_cons, Option.bind_eq_some_iff, ok, ih]

/-- Keep a random-access copy for repeated coordinate lookups. -/
private def asFn (d : ℕ) (xs : List α) : Option (Fin d → α) :=
  if h : xs.length = d then
    let a := xs.toArray
    some (fun i => a[i.val]'(by simp [a, h]))
  else none

private theorem asFn_iff {xs : List α} {x : Fin d → α} :
    asFn d xs = some x ↔ List.ofFn x = xs := by
  constructor
  · unfold asFn
    split
    · next h =>
      intro hx
      rw [← Option.some.inj hx]
      apply List.ext_getElem <;> simp [h]
    · simp
  · rintro rfl
    simp [asFn]

private def encodeVec (enc : α → β) (x : Fin d → α) : List β := (List.ofFn x).map enc

private def decodeVec (d : ℕ) (dec : β → Option α) (ys : List β) : Option (Fin d → α) :=
  (ys.mapM dec).bind (asFn d)

private theorem decodeVec_iff {enc : α → β} {dec : β → Option α}
    (ok : ∀ {b a}, dec b = some a ↔ enc a = b) {ys : List β} {x : Fin d → α} :
    decodeVec d dec ys = some x ↔ encodeVec enc x = ys := by
  simp [decodeVec, encodeVec, Option.bind_eq_some_iff, mapM_iff ok, asFn_iff]

/-! ## Coordinates and multiplication tables -/

abbrev CoordCode := List ℕ
abbrev MulTableCode := List (List CoordCode)

def encodeCoord (x : Coord d) : CoordCode := encodeVec encodeNat x

def decodeCoord (d : ℕ) : CoordCode → Option (Coord d) := decodeVec d (decodeNat ℚ)

theorem decodeCoord_eq_some_iff {c : CoordCode} {x : Coord d} :
    decodeCoord d c = some x ↔ encodeCoord x = c := decodeVec_iff decodeNat_eq_some_iff

@[simp] theorem decodeCoord_encodeCoord (x : Coord d) :
    decodeCoord d (encodeCoord x) = some x := decodeCoord_eq_some_iff.mpr rfl

/-- The three lists are indexed in the same `i, j, k` order as `t i j k`. -/
def encodeMulTable (t : MulTable d) : MulTableCode := encodeVec (encodeVec encodeCoord) t

def decodeMulTable (d : ℕ) : MulTableCode → Option (MulTable d) :=
  decodeVec d (decodeVec d (decodeCoord d))

theorem decodeMulTable_eq_some_iff {c : MulTableCode} {t : MulTable d} :
    decodeMulTable d c = some t ↔ encodeMulTable t = c :=
  decodeVec_iff (decodeVec_iff decodeCoord_eq_some_iff)

@[simp] theorem decodeMulTable_encodeMulTable (t : MulTable d) :
    decodeMulTable d (encodeMulTable t) = some t := decodeMulTable_eq_some_iff.mpr rfl

/-! ## Sparse equations and systems -/

abbrev RowsCode := SparseEquation CoordCode
abbrev SysCode := List RowsCode

private def encodeRow (r : ℕ × ℕ × Coord d) : ℕ × ℕ × CoordCode :=
  (r.1, r.2.1, encodeCoord r.2.2)

private def decodeRow (d : ℕ) (r : ℕ × ℕ × CoordCode) : Option (ℕ × ℕ × Coord d) :=
  (decodeCoord d r.2.2).map fun x => (r.1, r.2.1, x)

private theorem decodeRow_iff {r : ℕ × ℕ × CoordCode} {s : ℕ × ℕ × Coord d} :
    decodeRow d r = some s ↔ encodeRow s = r := by
  obtain ⟨i, j, c⟩ := r
  obtain ⟨k, l, x⟩ := s
  simp [decodeRow, encodeRow, decodeCoord_eq_some_iff, eq_comm, and_comm, and_left_comm]

def encodeEquation (s : CoordinateEquation d) : RowsCode := s.rows.map encodeRow

def decodeEquation (d : ℕ) (rs : RowsCode) : Option (CoordinateEquation d) :=
  (rs.mapM (decodeRow d)).map CoordinateEquation.mk

theorem decodeEquation_eq_some_iff {rs : RowsCode} {s : CoordinateEquation d} :
    decodeEquation d rs = some s ↔ encodeEquation s = rs := by
  cases s
  simp [decodeEquation, encodeEquation, Option.map_eq_some_iff, mapM_iff decodeRow_iff]

@[simp] theorem decodeEquation_encodeEquation (s : CoordinateEquation d) :
    decodeEquation d (encodeEquation s) = some s := decodeEquation_eq_some_iff.mpr rfl

def encodeSys (sys : List (CoordinateEquation d)) : SysCode := sys.map encodeEquation

def decodeSys (d : ℕ) (cs : SysCode) : Option (List (CoordinateEquation d)) :=
  cs.mapM (decodeEquation d)

theorem decodeSys_eq_some_iff {cs : SysCode} {sys : List (CoordinateEquation d)} :
    decodeSys d cs = some sys ↔ encodeSys sys = cs := mapM_iff decodeEquation_eq_some_iff

@[simp] theorem decodeSys_encodeSys (sys : List (CoordinateEquation d)) :
    decodeSys d (encodeSys sys) = some sys := decodeSys_eq_some_iff.mpr rfl

/-! ## Points and point lists -/

abbrev PointCode := CoordCode × CoordCode
abbrev PointsCode := List PointCode

def encodePoint (p : Point d) : PointCode := (encodeCoord p.1, encodeCoord p.2)

def decodePoint (d : ℕ) (c : PointCode) : Option (Point d) := do
  let x ← decodeCoord d c.1
  let y ← decodeCoord d c.2
  return (x, y)

theorem decodePoint_eq_some_iff {c : PointCode} {p : Point d} :
    decodePoint d c = some p ↔ encodePoint p = c := by
  obtain ⟨a, b⟩ := c
  obtain ⟨x, y⟩ := p
  simp [decodePoint, encodePoint, Option.bind_eq_some_iff, decodeCoord_eq_some_iff]

@[simp] theorem decodePoint_encodePoint (p : Point d) :
    decodePoint d (encodePoint p) = some p := decodePoint_eq_some_iff.mpr rfl

def encodePoints (ps : List (Point d)) : PointsCode := ps.map encodePoint

def decodePoints (d : ℕ) (cs : PointsCode) : Option (List (Point d)) := cs.mapM (decodePoint d)

theorem decodePoints_eq_some_iff {cs : PointsCode} {ps : List (Point d)} :
    decodePoints d cs = some ps ↔ encodePoints ps = cs := mapM_iff decodePoint_eq_some_iff

@[simp] theorem decodePoints_encodePoints (ps : List (Point d)) :
    decodePoints d (encodePoints ps) = some ps := decodePoints_eq_some_iff.mpr rfl

/-! ## Running the existing evaluator on finite codes -/

/-- Return the code of the value, distinguishing malformed input from a zero value. -/
def eval (d : ℕ) (tc : MulTableCode) (uc : CoordCode) (rs : RowsCode) (pc : PointCode) :
    Option CoordCode := do
  let t ← decodeMulTable d tc
  let one ← decodeCoord d uc
  let s ← decodeEquation d rs
  let p ← decodePoint d pc
  return encodeCoord (CoordinateEquation.eval t one s p)

@[simp] theorem eval_encode (t : MulTable d) (one : Coord d) (s : CoordinateEquation d)
    (p : Point d) : eval d (encodeMulTable t) (encodeCoord one) (encodeEquation s)
      (encodePoint p) = some (encodeCoord (CoordinateEquation.eval t one s p)) := by
  simp [eval]

/-- Test the supplied points in order. No search for additional solutions is performed. -/
def testPoints (d : ℕ) (tc : MulTableCode) (uc : CoordCode) (cs : SysCode) (ps : PointsCode) :
    Option (List Bool) := do
  let t ← decodeMulTable d tc
  let one ← decodeCoord d uc
  let sys ← decodeSys d cs
  let pts ← decodePoints d ps
  return pts.map (CoordinateEncode.testSystem t one sys)

@[simp] theorem testPoints_encode (t : MulTable d) (one : Coord d)
    (sys : List (CoordinateEquation d)) (ps : List (Point d)) :
    testPoints d (encodeMulTable t) (encodeCoord one) (encodeSys sys) (encodePoints ps) =
      some (ps.map (CoordinateEncode.testSystem t one sys)) := by
  simp [testPoints]

end HilbertTenth.EquationCode
