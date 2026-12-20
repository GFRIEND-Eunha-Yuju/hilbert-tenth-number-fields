import Plane.RawQuery

/-! # A certified executable integer query

The six proof fields are precisely the hypotheses of `Query.integer_query`.
The polynomial is computed from `t`, `f`, `S` and `c` alone. In particular the
residual set is not enumerated, and neither a query answer nor a degree bound
on the output is part of the input.
-/

namespace Plane.RawBridge
open MvPolynomial Plane.Clear Plane.Delete

/-- One set of factor data shared by the computation and its certificate.
`f` may, for instance, be supplied by `Box.ofCoeffs` on each branch. -/
structure Input (ι : Type*) where
  F : MvPolynomial (Fin 2) ℤ
  K : Set (ℚ × ℚ)
  t : Finset ι
  f : ι → MvPolynomial (Fin 2) ℚ
  S : ι → Finset ℚ
  c : ι → ℚ
  hK : K.Finite
  hZ : intPoints F = K ∪ ⋃ i ∈ t, points (f i)
  hcover : ∀ i ∈ t, (points (f i)).Finite → ∀ p ∈ points (f i), p.1 ∈ S i
  havoid : ∀ i ∈ t, ∀ s ∈ S i, eval ![s, c i] (f i) ≠ 0
  hd : ∑ i ∈ t, (f i).totalDegree ≤ F.totalDegree
  hS : ∀ i ∈ t, (S i).card ≤ Nat.choose ((f i).totalDegree - 1) 2 + 15

variable {ι : Type*}

/-- The actual executable polynomial, definitionally `RawQuery.transform`. -/
def Input.output (d : Input ι) : MvPolynomial (Fin 2) ℤ :=
  RawQuery.transform d.t d.f d.S d.c

/-- Detection, the empty-or-infinite promise and the degree budget for this same output. -/
theorem integer_query (d : Input ι) :
    ((intPoints d.F).Infinite ↔ (intPoints d.output).Nonempty) ∧
    ((intPoints d.output).Nonempty ↔ (intPoints d.output).Infinite) ∧
    d.output.totalDegree ≤ d.F.totalDegree * (16 + Nat.choose (d.F.totalDegree - 1) 2) := by
  rw [Input.output, RawQuery.transform_eq]
  exact Query.integer_query d.F d.K d.t d.f d.S d.c d.hK d.hZ d.hcover d.havoid d.hd d.hS

end Plane.RawBridge
