import Mathlib.Data.Rat.Encodable
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! # Executable streams of rational points

These streams allow repetitions. Decoding a single index never searches for a hit.
A decidable affine locus needs a supplied point for a total stream into the locus
itself, but adjoining an infinity point removes even that requirement.

For the group side of `GenusOneInput.Data`, take `stream := weierstrass W` and
`hex := weierstrass_surjective W`. No point of the torsor is required.
-/

namespace Plane.PointStream

open Encodable (encode decode encodek surjective_decode_getD)

/-- Decode a pair of reduced fractions, sending unused codes to the origin. -/
def plane (n : ℕ) : ℚ × ℚ := (decode n).getD (0, 0)

@[simp] theorem plane_encode (p : ℚ × ℚ) : plane (encode p) = p := by
  simp [plane]

theorem plane_surjective : Function.Surjective plane :=
  surjective_decode_getD _ (0, 0)

section Locus

variable {α : Type*} [Encodable α] (P : α → Prop) [DecidablePred P]

/-- The subtype decoder tests `P` and rejects unused codes. Return the given
witness `d` on either kind of failure, without choosing a witness from a proof. -/
def subtype (d : Subtype P) (n : ℕ) : Subtype P := (decode n).getD d

@[simp] theorem subtype_encode (d p : Subtype P) : subtype P d (encode p.val) = p := by
  change (decode (encode p)).getD d = p
  rw [encodek]
  rfl

theorem subtype_surjective (d : Subtype P) : Function.Surjective (subtype P d) :=
  surjective_decode_getD _ d

/-- `none` represents infinity. Reserving index zero hits it even if every
code decodes to a solution. The affine locus may also be empty. -/
def withInfinity : ℕ → Option (Subtype P)
  | 0 => none
  | n + 1 => decode n

@[simp] theorem withInfinity_zero : withInfinity P 0 = none := rfl

theorem withInfinity_encode {p : α} (h : P p) :
    withInfinity P (encode p + 1) = some ⟨p, h⟩ :=
  encodek (⟨p, h⟩ : Subtype P)

theorem withInfinity_surjective : Function.Surjective (withInfinity P)
  | none => ⟨0, withInfinity_zero P⟩
  | some p => ⟨encode p.val + 1, withInfinity_encode P p.property⟩

end Locus

section Weierstrass

variable (W : WeierstrassCurve.Affine ℚ)

/-- Test the equation and smoothness by arithmetic on the five rational
coefficients, not by constructing and evaluating formal polynomials. -/
@[instance_reducible]
def nonsingularDec : DecidablePred (fun p : ℚ × ℚ ↦ W.Nonsingular p.1 p.2) := fun p ↦
  letI : Decidable (W.Equation p.1 p.2) := decidable_of_iff _ (W.equation_iff ..).symm
  decidable_of_iff _ (W.nonsingular_iff ..).symm

/-- The actual Mathlib point type, including infinity. For a singular model
this enumerates only its nonsingular points, as required by the group law. -/
def weierstrass (n : ℕ) : W.Point :=
  letI := nonsingularDec W
  W.nonsingularPointEquiv.symm (withInfinity (fun p : ℚ × ℚ ↦ W.Nonsingular p.1 p.2) n)

@[simp] theorem weierstrass_zero : weierstrass W 0 = .zero := rfl

theorem weierstrass_encode {x y : ℚ} (h : W.Nonsingular x y) :
    weierstrass W (encode (x, y) + 1) = .some x y h := by
  let _ := nonsingularDec W
  unfold weierstrass
  rw [withInfinity_encode (fun p : ℚ × ℚ ↦ W.Nonsingular p.1 p.2) (p := (x, y)) h]
  rfl

theorem weierstrass_surjective : Function.Surjective (weierstrass W)
  | .zero => ⟨0, weierstrass_zero W⟩
  | .some x y h => ⟨encode (x, y) + 1, weierstrass_encode W h⟩

/-- On an elliptic curve *every* rational solution of the equation is hit. -/
theorem weierstrass_of_equation [W.IsElliptic] {x y : ℚ} (h : W.Equation x y) :
    weierstrass W (encode (x, y) + 1) = .mk h :=
  weierstrass_encode W (W.equation_iff_nonsingular.mp h)

end Weierstrass
end Plane.PointStream
