import HilbertTenth.MonicInput
import HilbertTenth.EquationCode

/-!
# Certified coordinate codes for a presented number field

`MonicInput` supplies a power basis and a multiplication table for the quotient
field `AdjoinRoot p.ratPoly`.  This module connects that mathematical basis to
the executable list-of-natural-numbers codes from `EquationCode` and records the
round-trip and evaluation correctness explicitly.
-/

namespace HilbertTenth.MonicCoordinateBridge

open FieldCoordinates
open CoordinateEncode

/-- The power-basis table attached to a monic irreducible input. -/
def table (p : MonicInput) : MulTable p.d :=
  PowerTable.table p.c

/-- The coordinate vector of the multiplicative identity. -/
def one (p : MonicInput) : Coord p.d :=
  PowerTable.one p.d

/-- The coordinate pair of a point of the presented field. -/
noncomputable def pointCoordinates (p : MonicInput) (q : p.K × p.K) : CoordinateEquation.Point p.d :=
  (FieldCoordinates.encode p.b q.1, FieldCoordinates.encode p.b q.2)

/-- The finite code of the multiplication table. -/
def tableCode (p : MonicInput) : EquationCode.MulTableCode :=
  EquationCode.encodeMulTable (table p)

/-- The finite code of the identity vector. -/
def oneCode (p : MonicInput) : EquationCode.CoordCode :=
  EquationCode.encodeCoord (one p)

/-- The finite code of a coordinate equation. -/
noncomputable def equationCode (p : MonicInput)
    (F : MvPolynomial (Fin 2) p.K) : EquationCode.RowsCode :=
  EquationCode.encodeEquation (CoordinateEncode.encode p.b F)

/-- The finite code of a system of field equations. -/
noncomputable def systemCode (p : MonicInput)
    (Fs : List (MvPolynomial (Fin 2) p.K)) : EquationCode.SysCode :=
  EquationCode.encodeSys (CoordinateEncode.encodeSystem p.b Fs)

/-- The finite code of a field point. -/
noncomputable def pointCode (p : MonicInput) (q : p.K × p.K) : EquationCode.PointCode :=
  EquationCode.encodePoint (pointCoordinates p q)

@[simp] theorem table_spec (p : MonicInput) :
    FieldCoordinates.TableSpec p.b (table p) := by
  simpa [table] using p.table_spec

@[simp] theorem decode_one (p : MonicInput) :
    FieldCoordinates.decode p.b (one p) = 1 := by
  simpa [one] using p.decode_one

@[simp] theorem decode_tableCode (p : MonicInput) :
    EquationCode.decodeMulTable p.d (tableCode p) = some (table p) := by
  simp [tableCode]

@[simp] theorem decode_oneCode (p : MonicInput) :
    EquationCode.decodeCoord p.d (oneCode p) = some (one p) := by
  simp [oneCode]

@[simp] theorem decode_equationCode (p : MonicInput)
    (F : MvPolynomial (Fin 2) p.K) :
    EquationCode.decodeEquation p.d (equationCode p F) =
      some (CoordinateEncode.encode p.b F) := by
  simp [equationCode]

@[simp] theorem decode_systemCode (p : MonicInput)
    (Fs : List (MvPolynomial (Fin 2) p.K)) :
    EquationCode.decodeSys p.d (systemCode p Fs) =
      some (CoordinateEncode.encodeSystem p.b Fs) := by
  simp [systemCode]

@[simp] theorem decode_pointCode (p : MonicInput) (q : p.K × p.K) :
    EquationCode.decodePoint p.d (pointCode p q) = some (pointCoordinates p q) := by
  simp [pointCode]

/-- Running the finite evaluator on a well-formed encoded equation produces the
encoded coordinate result of the mathematical evaluator. -/
@[simp] theorem evalCode_eq_encoded (p : MonicInput)
    (F : MvPolynomial (Fin 2) p.K) (q : p.K × p.K) :
    EquationCode.eval p.d (tableCode p) (oneCode p) (equationCode p F)
        (pointCode p q) =
      some (EquationCode.encodeCoord
        (CoordinateEquation.eval (table p) (one p)
          (CoordinateEncode.encode p.b F) (pointCoordinates p q))) := by
  simpa [tableCode, oneCode, equationCode, pointCode] using
    (EquationCode.eval_encode (table p) (one p)
      (CoordinateEncode.encode p.b F) (pointCoordinates p q))

/-- Decoding the result of the finite evaluator recovers the coordinate result. -/
@[simp] theorem evalCode_decode (p : MonicInput)
    (F : MvPolynomial (Fin 2) p.K) (q : p.K × p.K) :
    (EquationCode.eval p.d (tableCode p) (oneCode p) (equationCode p F)
      (pointCode p q)).bind (EquationCode.decodeCoord p.d) =
      some (CoordinateEquation.eval (table p) (one p)
        (CoordinateEncode.encode p.b F) (pointCoordinates p q)) := by
  rw [evalCode_eq_encoded]
  simp

/-- The decoded finite evaluator output is the value of the original polynomial
at the original field point. -/
theorem evalCode_polynomial (p : MonicInput)
    (F : MvPolynomial (Fin 2) p.K) (q : p.K × p.K) :
    ∃ c : EquationCode.CoordCode,
      EquationCode.eval p.d (tableCode p) (oneCode p) (equationCode p F)
          (pointCode p q) = some c ∧
      ∃ v : Coord p.d,
        EquationCode.decodeCoord p.d c = some v ∧
        FieldCoordinates.decode p.b v =
          MvPolynomial.eval (fun i : Fin 2 => if i = 0 then q.1 else q.2) F := by
  let s := CoordinateEncode.encode p.b F
  let r : CoordinateEquation.Point p.d := pointCoordinates p q
  refine ⟨EquationCode.encodeCoord (CoordinateEquation.eval (table p) (one p) s r), ?_,
    CoordinateEquation.eval (table p) (one p) s r,
    EquationCode.decodeCoord_encodeCoord _, ?_⟩
  · simpa [s, r, equationCode, pointCode, tableCode, oneCode] using
      evalCode_eq_encoded p F q
  · simpa [s, r, table, one, pointCoordinates] using
      (CoordinateEncode.decode_eval p.b (table_spec p) (decode_one p) s r)

/-- The coordinate test for an encoded system is equivalent to the original
polynomial system over the presented field. -/
theorem testSystem_iff (p : MonicInput)
    (Fs : List (MvPolynomial (Fin 2) p.K)) (q : p.K × p.K) :
    CoordinateEncode.testSystem (table p) (one p)
        (CoordinateEncode.encodeSystem p.b Fs) (pointCoordinates p q) = true ↔
      ∀ F ∈ Fs, q ∈ (⟨F⟩ : PlaneEquation p.K).solutions := by
  change CoordinateEncode.testSystem (table p) (one p)
      (CoordinateEncode.encodeSystem p.b Fs) (CoordinateEquation.encodePoint p.b q) = true ↔
    ∀ F ∈ Fs, q ∈ (⟨F⟩ : PlaneEquation p.K).solutions
  exact CoordinateEncode.testSystem_encodeSystem p.b
    (table_spec p) (decode_one p) Fs q

end HilbertTenth.MonicCoordinateBridge
