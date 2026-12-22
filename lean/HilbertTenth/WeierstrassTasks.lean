import HilbertTenth.RationalSelmer
import HilbertTenth.CoordinateEquation
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.FinCases

/-!
# Rank queries on elliptic Weierstrass models

`WeierstrassCurve.Affine K` abbreviates `WeierstrassCurve K`. A query provides the
model and its ellipticity proof, never a rank. The target uses the full point group,
including infinity. The coordinate tests below operate only on rational data.
Only the rational-field instance is connected to the conditional Selmer search.
-/

namespace HilbertTenth.WeierstrassTasks

open WeierstrassCurve
open FieldCoordinates (Coord MulTable TableSpec)

universe u v

structure Query (K : Type u) [Field K] [NumberField K] where
  W : Affine K
  elliptic : W.IsElliptic

/-- The point addition law in Mathlib uses decidable equality on the base field. -/
structure RankOracle (K : Type u) [Field K] [NumberField K] [DecidableEq K] where
  compute : Query K → ℕ
  correct : ∀ q, compute q = Module.finrank ℤ q.W.Point

variable {K : Type u} [Field K] [NumberField K]

theorem Query.discr_ne_zero (q : Query K) : q.W.Δ ≠ 0 := q.elliptic.isUnit.ne_zero

section Check

variable [DecidableEq K]

/-- Passing a validity test is mandatory. `none` is distinct from the answer zero. -/
def RankOracle.checked (o : RankOracle K) (W : Affine K) (ok : Bool)
    (hok : ok = true ↔ W.IsElliptic) : Option ℕ :=
  if h : ok = true then some (o.compute ⟨W, hok.mp h⟩) else none

theorem RankOracle.checked_spec (o : RankOracle K) (W : Affine K) (ok : Bool)
    (hok : ok = true ↔ W.IsElliptic) (r : ℕ) :
    o.checked W ok hok = some r ↔ W.IsElliptic ∧ r = Module.finrank ℤ W.Point := by
  rw [← hok]
  by_cases h : ok = true
  · rw [checked, dif_pos h, Option.some.injEq, o.correct, and_iff_right h]
    exact eq_comm
  · simp [checked, h]

end Check

/-- Coefficient order throughout: a₁, a₂, a₃, a₄, a₆. -/
def fromFive {R : Type*} (a : Fin 5 → R) : Affine R := ⟨a 0, a 1, a 2, a 3, a 4⟩

def five {R : Type*} (W : Affine R) : Fin 5 → R := ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]

@[simp] theorem fromFive_five {R : Type*} (W : Affine R) : fromFive (five W) = W := rfl

@[simp] theorem five_fromFive {R : Type*} (a : Fin 5 → R) : five (fromFive a) = a := by
  funext i
  fin_cases i <;> rfl

section Rational

/-- No choice of a basis and no arithmetic in an abstract number field is needed over ℚ. -/
def rationalValid (a : Fin 5 → ℚ) : Bool := decide ((fromFive a).Δ ≠ 0)

theorem rationalValid_spec (a : Fin 5 → ℚ) : rationalValid a = true ↔ (fromFive a).IsElliptic := by
  rw [rationalValid, decide_eq_true_eq, isElliptic_iff, isUnit_iff_ne_zero]

def RankOracle.onFive (o : RankOracle ℚ) (a : Fin 5 → ℚ) : Option ℕ :=
  o.checked (fromFive a) (rationalValid a) (rationalValid_spec a)

theorem RankOracle.onFive_spec (o : RankOracle ℚ) (a : Fin 5 → ℚ) (r : ℕ) :
    o.onFive a = some r ↔ (fromFive a).IsElliptic ∧ r = Module.finrank ℤ (fromFive a).Point :=
  o.checked_spec _ _ _ r

theorem RankOracle.onFive_encode (o : RankOracle ℚ) (q : Query ℚ) :
    o.onFive (five q.W) = some (o.compute q) :=
  (o.onFive_spec _ _).mpr ⟨q.elliptic, o.correct q⟩

/-- For a single query, the actual rational search agrees with any correct answer.
The order table, exact sequences for the same X at all levels, finite generation
and a finite primary subgroup are external inputs. -/
theorem RankOracle.compute_eq_selmer (o : RankOracle ℚ) (q : Query ℚ)
    [AddGroup.FG q.W.Point] {X : Type v} [AddCommGroup X] (orders : ℕ → ℕ → ℕ)
    (h : ∀ p : ℕ, p.Prime → ∀ k, SelmerRank.AtLevel q.W.Point X p k (orders p k))
    (hf : ∃ p : ℕ, p.Prime ∧ (PrimaryTorsion.primary X p).Finite) :
    o.compute q = RationalSelmer.compute q.W orders h hf :=
  (o.correct q).trans (RationalSelmer.compute_eq q.W orders h hf).symm

/-- A uniform supply of the hypotheses constructs an oracle, not just a relation
between two postulated answers. The auxiliary group may depend on the model. -/
def RankOracle.ofSelmer (orders : Query ℚ → ℕ → ℕ → ℕ) (X : Query ℚ → Type v)
    [∀ q, AddCommGroup (X q)] (fg : ∀ q : Query ℚ, AddGroup.FG q.W.Point)
    (h : ∀ q, ∀ p : ℕ, p.Prime → ∀ k, SelmerRank.AtLevel q.W.Point (X q) p k (orders q p k))
    (hf : ∀ q, ∃ p : ℕ, p.Prime ∧ (PrimaryTorsion.primary (X q) p).Finite) : RankOracle ℚ where
  compute q := by
    letI := fg q
    exact RationalSelmer.compute q.W (orders q) (h q) (hf q)
  correct q := by
    letI := fg q
    exact RationalSelmer.compute_eq q.W (orders q) (h q) (hf q)

end Rational

section Coordinates

/-- Five rational coordinate vectors, one per coefficient, over a fixed basis of size d. -/
abbrev Code (d : ℕ) := Fin 5 → Coord d

variable {d : ℕ} (b : Module.Basis (Fin d) ℚ K)

noncomputable def decode (c : Code d) : Affine K :=
  fromFive (fun i => FieldCoordinates.decode b (c i))

noncomputable def encode (W : Affine K) : Code d :=
  fun i => FieldCoordinates.encode b (five W i)

@[simp] theorem decode_encode (W : Affine K) : decode b (encode b W) = W := by
  simp [decode, encode]

@[simp] theorem encode_decode (c : Code d) : encode b (decode b c) = c := by
  funext i
  simp [encode, decode]

/-- Seven rows of the affine equation, retaining explicit zeros. `one` is the
coordinate vector of the field unit, not necessarily the constant vector. -/
def equation (c : Code d) (one : Coord d) : CoordinateEquation d :=
  ⟨[(0, 2, one), (1, 1, c 0), (0, 1, c 2), (3, 0, -one),
    (2, 0, -c 1), (1, 0, -c 3), (0, 0, -c 4)]⟩

/-- The discriminant uses table products, never pointwise products of vectors. -/
def discriminant (t : MulTable d) (c : Code d) : Coord d :=
  let m := FieldCoordinates.mul t
  let sq := fun x => m x x
  let b2 := sq (c 0) + (4 : ℕ) • c 1
  let b4 := (2 : ℕ) • c 3 + m (c 0) (c 2)
  let b6 := sq (c 2) + (4 : ℕ) • c 4
  let b8 := m (sq (c 0)) (c 4) + m ((4 : ℕ) • c 1) (c 4) -
    m (m (c 0) (c 2)) (c 3) + m (c 1) (sq (c 2)) - sq (c 3)
  m (-(sq b2)) b8 - (8 : ℕ) • m (sq b4) b4 - (27 : ℕ) • sq b6 +
    m (m ((9 : ℕ) • b2) b4) b6

def valid (t : MulTable d) (c : Code d) : Bool :=
  decide (CoordinateEquation.isZero (discriminant t c) ≠ true)

variable {t : MulTable d} {one : Coord d} (ht : TableSpec b t)
  (h1 : FieldCoordinates.decode b one = 1)

include ht in
theorem decode_discriminant (c : Code d) :
    FieldCoordinates.decode b (discriminant t c) = (decode b c).Δ := by
  simp only [discriminant, FieldCoordinates.decode_mul b ht, map_neg, map_add, map_sub, map_nsmul]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Δ, b₂, b₄, b₆, b₈, decode, fromFive,
    pow_succ, pow_zero, one_mul]

include ht in
theorem valid_spec (c : Code d) : valid t c = true ↔ (decode b c).IsElliptic := by
  rw [valid, decide_eq_true_eq, Ne, CoordinateEquation.isZero_spec b,
    decode_discriminant b ht, isElliptic_iff, isUnit_iff_ne_zero]

include ht h1 in
theorem equation_spec (c : Code d) (p : CoordinateEquation.Point d) :
    CoordinateEquation.isSolution t one (equation c one) p = true ↔
      (decode b c).Equation (FieldCoordinates.decode b p.1) (FieldCoordinates.decode b p.2) := by
  rw [CoordinateEquation.isSolution, CoordinateEquation.isZero_spec b,
    CoordinateEquation.decode_eval_sparse b ht h1, Affine.equation_iff']
  refine iff_of_eq (congrArg (fun z : K => z = 0) ?_)
  simp [equation, CoordinateEquation.decodeSparse, CoordinateEquation.decodePoint_apply,
    SparseEquation.eval, h1, decode, fromFive]
  ring

include ht h1 in
theorem nonsingular_spec (c : Code d) (hc : valid t c = true) (p : CoordinateEquation.Point d) :
    CoordinateEquation.isSolution t one (equation c one) p = true ↔
      (decode b c).Nonsingular (FieldCoordinates.decode b p.1) (FieldCoordinates.decode b p.2) := by
  letI := (valid_spec b ht c).mp hc
  exact (equation_spec b ht h1 c p).trans Affine.equation_iff_nonsingular

variable [DecidableEq K]

/-- The semantic bridge to a field-valued oracle needs the chosen basis.
The validity test and the equation rows themselves need no field elements. -/
noncomputable def onCode (o : RankOracle K) (c : Code d) : Option ℕ :=
  o.checked (decode b c) (valid t c) (valid_spec b ht c)

include ht in
theorem onCode_spec (o : RankOracle K) (c : Code d) (r : ℕ) :
    onCode b ht o c = some r ↔ (decode b c).IsElliptic ∧
      r = Module.finrank ℤ (decode b c).Point :=
  o.checked_spec _ _ _ r

include ht in
theorem onCode_encode (o : RankOracle K) (q : Query K) :
    onCode b ht o (encode b q.W) = some (o.compute q) := by
  rw [onCode_spec, decode_encode]
  exact ⟨q.elliptic, o.correct q⟩

end Coordinates

end HilbertTenth.WeierstrassTasks
