import Plane.Decision
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Polynomial.Div

/-! # Rational points from two coordinate eliminants

The input geometry must supply necessary equations for both coordinates of every
rational zero. Neither a converse nor a list of rational zeros is required.
-/

namespace Plane.AxisGrid
open Polynomial Plane.Delete Plane.Classify

/-- Both signs are needed: fraction-ring representatives need not have positive denominator. -/
def signedDivisors (a : ℤ) : Finset ℤ :=
  (a.natAbs.divisors.image fun n : ℕ ↦ (n : ℤ)) ∪ (a.natAbs.divisors.image fun n : ℕ ↦ -(n : ℤ))

theorem mem_signedDivisors {a d : ℤ} (ha : a ≠ 0) (hd : d ∣ a) :
    d ∈ signedDivisors a := by
  have hm : d.natAbs ∈ a.natAbs.divisors := Nat.mem_divisors.mpr
    ⟨Int.natAbs_dvd_natAbs.mpr hd, Int.natAbs_ne_zero.mpr ha⟩
  apply Finset.mem_union.mpr
  rcases Int.natAbs_eq d with h | h
  · exact .inl (Finset.mem_image.mpr ⟨d.natAbs, hm, h.symm⟩)
  · exact .inr (Finset.mem_image.mpr ⟨d.natAbs, hm, h.symm⟩)

/-- Include zero separately; use the lowest *nonzero* coefficient for the numerator. -/
def intCandidates (p : ℤ[X]) : Finset ℚ :=
  insert 0 (((signedDivisors p.trailingCoeff).product (signedDivisors p.leadingCoeff)).image
    fun ab ↦ (ab.1 : ℚ) / (ab.2 : ℚ))

/-- Apply the numerator theorem after removing the entire power of `X` dividing `p`.
The quotient is needed only in the proof, not in the computation. -/
theorem num_dvd_trailingCoeff {p : ℤ[X]} {x : ℚ} (hx : x ≠ 0) (hr : aeval x p = 0) :
    IsFractionRing.num ℤ x ∣ p.trailingCoeff := by
  have hd : X ^ p.natTrailingDegree ∣ p := X_pow_dvd_iff.mpr fun _ h ↦
    coeff_eq_zero_of_lt_natTrailingDegree h
  obtain ⟨q, hq⟩ := hd
  have he : p.trailingCoeff = q.coeff 0 := by
    change p.coeff p.natTrailingDegree = _
    calc
      _ = (X ^ p.natTrailingDegree * q).coeff p.natTrailingDegree :=
        congrArg (fun t : ℤ[X] ↦ t.coeff p.natTrailingDegree) hq
      _ = q.coeff 0 := by simpa using coeff_X_pow_mul q p.natTrailingDegree 0
  rw [hq, map_mul, map_pow, aeval_X] at hr
  rw [he]
  exact num_dvd_of_is_root ((mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ hx))

theorem mem_intCandidates {p : ℤ[X]} (hp : p ≠ 0) {x : ℚ} (hr : aeval x p = 0) :
    x ∈ intCandidates p := by
  apply Finset.mem_insert.mpr
  by_cases hx : x = 0
  · exact .inl hx
  right
  refine Finset.mem_image.mpr ⟨(IsFractionRing.num ℤ x, (IsFractionRing.den ℤ x : ℤ)),
    Finset.mem_product.mpr ⟨mem_signedDivisors (trailingCoeff_nonzero_iff_nonzero.mpr hp)
      (num_dvd_trailingCoeff hx hr), mem_signedDivisors (leadingCoeff_ne_zero.mpr hp)
      (den_dvd_of_is_root hr)⟩, ?_⟩
  exact IsFractionRing.mk'_num_den' ℤ x

/-! ## Rational coefficients: the univariate counterpart of `Plane.Clear` -/

private def scale (p : ℚ[X]) : ℕ := ∏ i ∈ p.support, (p.coeff i).den

private def scaledCoeff (p : ℚ[X]) (i : ℕ) : ℤ :=
  (p.coeff i).num * ↑(∏ j ∈ p.support.erase i, (p.coeff j).den)

/-- A computable integral model with exactly the same support. -/
def clearDenoms (p : ℚ[X]) : ℤ[X] :=
  Polynomial.ofFinsupp <| AddMonoidAlgebra.ofCoeff ⟨p.support, scaledCoeff p, by
    intro i
    have hd : (∏ j ∈ p.support.erase i, (p.coeff j).den) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Rat.den_ne_zero _
    rw [mem_support_iff, scaledCoeff, mul_ne_zero_iff, Rat.num_ne_zero,
      and_iff_left (Int.natCast_ne_zero.mpr hd)]⟩

private theorem map_clearDenoms (p : ℚ[X]) :
    (clearDenoms p).map (algebraMap ℤ ℚ) = C (scale p : ℚ) * p := by
  apply Polynomial.ext
  intro i
  rw [coeff_map, coeff_C_mul]
  change (scaledCoeff p i : ℚ) = _
  by_cases hi : i ∈ p.support
  · unfold scaledCoeff scale
    rw [← Finset.mul_prod_erase p.support (fun j ↦ (p.coeff j).den) hi,
      Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
  · have hz : p.coeff i = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hi)
    simp [scaledCoeff, hz]

/-- A finite superset, valid even for nonzero constants and monomials. -/
def candidates (p : ℚ[X]) : Finset ℚ := intCandidates (clearDenoms p)

theorem mem_candidates {p : ℚ[X]} (hp : p ≠ 0) {x : ℚ} (hr : p.eval x = 0) :
    x ∈ candidates p := by
  have hn : clearDenoms p ≠ 0 := by
    apply support_nonempty.mp
    change p.support.Nonempty
    exact support_nonempty.mpr hp
  apply mem_intCandidates hn
  rw [aeval_def, ← eval_map, map_clearDenoms, eval_mul, hr, mul_zero]

/-- Optional first pass: remove extraneous fractions before forming the product. -/
def rationalRoots (p : ℚ[X]) : Finset ℚ :=
  (candidates p).filter fun x ↦ p.eval x = 0

theorem mem_rationalRoots {p : ℚ[X]} (hp : p ≠ 0) {x : ℚ} :
    x ∈ rationalRoots p ↔ p.eval x = 0 := by
  rw [rationalRoots, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨mem_candidates hp h, h⟩⟩

/-! ## From coordinate certificates to the original plane equation -/

/-- Only the forward implications are geometric obligations. -/
structure Certificate (f : Decision.Poly) where
  xPoly : ℚ[X]
  yPoly : ℚ[X]
  x_ne : xPoly ≠ 0
  y_ne : yPoly ≠ 0
  covers : ∀ z ∈ points f, xPoly.eval z.1 = 0 ∧ yPoly.eval z.2 = 0

/-- A root procedure may overapproximate and may be different on each axis. -/
structure RootProcedure where
  run : ℚ[X] → Finset ℚ
  complete : ∀ {p : ℚ[X]}, p ≠ 0 → ∀ {x : ℚ}, p.eval x = 0 → x ∈ run p

/-- The default needs no root-finding oracle. -/
def byDivisors : RootProcedure := ⟨rationalRoots, fun hp _ hr ↦ (mem_rationalRoots hp).mpr hr⟩

variable {f : Decision.Poly}

def grid (px py : ℚ[X]) (rx ry : RootProcedure) : Finset Point :=
  (rx.run px).product (ry.run py)

theorem subset_grid (c : Certificate f) (rx ry : RootProcedure) :
    points f ⊆ (grid c.xPoly c.yPoly rx ry : Set Point) := by
  intro z hz
  obtain ⟨hx, hy⟩ := c.covers z hz
  exact Finset.mem_product.mpr ⟨rx.complete c.x_ne hx, ry.complete c.y_ne hy⟩

/-- Evaluate the original polynomial, not just the two eliminants. -/
def searchWith (f : Decision.Poly) (px py : ℚ[X]) (rx ry : RootProcedure) : Finset Point :=
  (grid px py rx ry).filter fun z ↦ Box.evalSparse f z.1 z.2 = 0

theorem searchWith_eq_points (c : Certificate f) (rx ry : RootProcedure) :
    (searchWith f c.xPoly c.yPoly rx ry : Set Point) = points f :=
  (Decision.isolated f _ (subset_grid c rx ry)).property

/-- Executable from the three polynomials alone. Only completeness requires the certificate. -/
def search (f : Decision.Poly) (px py : ℚ[X]) : Finset Point :=
  searchWith f px py byDivisors byDivisors

theorem search_eq_points (c : Certificate f) :
    (search f c.xPoly c.yPoly : Set Point) = points f :=
  searchWith_eq_points c byDivisors byDivisors

/-- A finite branch for the existing classifier. -/
def solve (c : Certificate f) : Decision.Solved f :=
  ⟨some (search f c.xPoly c.yPoly), search_eq_points c⟩

/-! ## Executable sparse input and regression -/

/-- Make a univariate eliminant directly from a finite coefficient table. -/
def ofCoeffs (s : Finset ℕ) (a : ℕ → ℚ) : ℚ[X] :=
  Polynomial.ofFinsupp <| AddMonoidAlgebra.ofCoeff {
    support := s.filter fun n ↦ a n ≠ 0
    toFun := fun n ↦ if n ∈ s then a n else 0
    mem_support_toFun := by
      intro n
      by_cases h : n ∈ s <;> simp [h] }

/-- `X²(X + 1/2)` tests removal of a repeated zero; `Y(Y - 1/2)` has the opposite sign. -/
private def testX := ofCoeffs {2, 3} fun i ↦ if i = 2 then 1/2 else 1
private def testY := ofCoeffs {1, 2} fun i ↦ if i = 1 then -1/2 else 1

/-- `(X+Y)² + (X(2X+1))²` rejects the two off-diagonal combinations of roots. -/
private def testF := Box.ofCoeffs {(2,0), (1,1), (0,2), (3,0), (4,0)} fun i j ↦
  if i = 0 then 1 else if j = 1 ∨ i = 2 then 2 else 4

#guard rationalRoots (ofCoeffs {0} (fun _ ↦ 3)) == ∅
#guard rationalRoots (ofCoeffs {3} (fun _ ↦ -2)) == {0}
#guard (grid testX testY byDivisors byDivisors).card == 4
#guard search testF testX testY == {(0, 0), (-1/2, 1/2)}
#eval search testF testX testY
#print axioms mem_candidates
#print axioms searchWith_eq_points
#print axioms search_eq_points
#print axioms solve
end Plane.AxisGrid
