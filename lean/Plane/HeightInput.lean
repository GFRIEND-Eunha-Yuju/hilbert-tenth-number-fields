import Plane.HeightAdapter
import Plane.Decision

/-! # Integer equations as height branches

`Decision.Input` is `MvPolynomial (Fin 2) ℤ`. All numerical parameters come from
that equation, not from the ambient product or from a caller's choice of bounds.
Only the affine height estimate is external. We do not construct a model, compute
the genus, or infer an estimate from the genus. Never evaluate the large powers
in the positive-degree regression tests.
-/

namespace Plane.HeightInput

open HeightAdapter (overQ)

/-- The installed `totalDegree` already computes a supremum over the support. -/
def δ (f : Decision.Input) : ℕ := f.totalDegree

/-- The largest absolute integer coefficient, clamped below by one. -/
def M (f : Decision.Input) : ℕ := HeightAdapter.coeffBound f

theorem M_pos (f : Decision.Input) : 0 < M f := HeightAdapter.coeffBound_pos f

/-- In particular the convention on the empty support gives the least positive bound. -/
theorem M_le_iff (f : Decision.Input) (n : ℕ) :
    M f ≤ n ↔ 1 ≤ n ∧ ∀ m, (f.coeff m).natAbs ≤ n := by
  rw [M, HeightAdapter.coeffBound, max_le_iff, HeightAdapter.coeffNorm_le_iff]

/-- Use the existing degree-dependent constants, including their degree-zero shortcut. -/
def A (f : Decision.Input) : ℕ := HeightAdapter.A (δ f)
def B (f : Decision.Input) : ℕ := HeightAdapter.B (δ f)

/-- The remaining condition is on *every* rational affine zero of the given equation. -/
def Estimate (f : Decision.Input) : Prop :=
  HeightAdapter.AffineHeightInput (MvPolynomial.map (Int.castRingHom ℚ) f)
    (δ f) (Real.log (M f))

/-- Discharge the degree and coefficient premises, and retain the pointwise bound
required by `Branch.height`, rather than just correctness of a finite search. -/
theorem heightBound (f : Decision.Input) (h : Estimate f) :
    Box.HeightBound (overQ f) (A f) (B f) (M f) := by
  unfold Estimate at h
  rw [← HeightAdapter.overQ_eq_map] at h
  have hc := (HeightAdapter.coeffHeight_le_iff f (M f) (M_pos f)).mpr (le_max_right _ _)
  have bound := h (HeightAdapter.totalDegree_overQ f).le hc
  intro p hp
  have both := bound ![p.1, p.2] hp
  simp only [HeightAdapter.absoluteLogHeight_eq, HeightAdapter.affineBound_rat] at both
  exact max_le (both 0) (both 1)

/-- A direct constructor for an integer component. No free numerical arguments. -/
def branch (f : Decision.Input) (h : Estimate f) : Decision.Branch (overQ f) :=
  .height (A f) (B f) (M f) (M_pos f) (heightBound f h)

/-- The classifier actually uses the canonical search and returns a finite answer
for the original integer equation, evaluated at rational pairs. -/
theorem branch_spec (f : Decision.Input) (h : Estimate f) :
    (branch f h).solve.val = some (HeightAdapter.search f (δ f) (M f)) ∧
      Classify.Correct (Clear.intPoints f) (branch f h).solve.val :=
  ⟨rfl, HeightAdapter.search_auto_eq_rationalZeros f h⟩

/-- A factor in `Decision.ProductData` can be rational. Compute the parameters on
its cleared integer model, but give the classifier a branch indexed by the factor
itself. The estimate is required for that model, not for the full input product. -/
def factorBranch (g : Decision.Poly) (h : Estimate (Clear.clearDenoms g)) :
    Decision.Branch g :=
  let f := Clear.clearDenoms g
  .height (A f) (B f) (M f) (M_pos f) (by
    have he : Delete.points (overQ f) = Delete.points g := by
      rw [HeightAdapter.overQ_eq_map, Factor.points_map_int]
      exact Clear.intPoints_clearDenoms g
    intro p hp
    exact heightBound f h p (by rwa [he]))

-- Only inspect the small parameters. The table includes a spurious high exponent
-- with coefficient zero, and the largest absolute coefficient is negative before abs.
private def mixed : Decision.Input :=
  HeightAdapter.ofCoeffs {(3, 4), (6, 0), (0, 1), (20, 10)} fun i _ ↦
    if i = 20 then 0 else if i = 6 then -37 else 2

#guard (δ mixed, M mixed) == (7, 37)
#guard (let f := HeightAdapter.ofCoeffs ∅ (fun _ _ ↦ 0); (δ f, M f)) == (0, 1)
#guard M (Clear.clearDenoms (Box.ofCoeffs {(2, 3), (0, 0)}
  (fun i _ ↦ if i = 0 then -3/2 else 1/5))) == 15

#print axioms heightBound
#print axioms branch_spec
#print axioms factorBranch

end Plane.HeightInput
