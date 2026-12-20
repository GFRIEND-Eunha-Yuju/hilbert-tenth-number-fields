import Plane.Delete
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Lattice

/-! # Avoiding finitely many vertical fibres

A nonzero value on each selected line makes its restriction a nonzero polynomial.
The second coordinates of all discarded points then form a finite forbidden set.
-/

namespace Plane.Avoid
open Plane.Delete MvPolynomial

variable (f : MvPolynomial (Fin 2) ℚ)

/-- Restrict `f` to the line `X = s`, leaving the ordinate indeterminate. -/
noncomputable def vertical (s : ℚ) : Polynomial ℚ :=
  eval₂Hom Polynomial.C ![Polynomial.C s, Polynomial.X] f

theorem eval_vertical (s y : ℚ) : (vertical f s).eval y = eval ![s, y] f := by
  let g : Fin 2 → Polynomial ℚ := ![Polynomial.C s, Polynomial.X]
  have he : (Polynomial.evalRingHom y).comp (eval₂Hom Polynomial.C g) = eval ![s, y] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      fin_cases i <;> simp [g]
  exact RingHom.congr_fun he f

/-- The ordinates on one selected line are roots of a nonzero univariate polynomial. -/
theorem finite_ordinates (s : ℚ) (h : ∃ y : ℚ, eval ![s, y] f ≠ 0) :
    {y : ℚ | eval ![s, y] f = 0}.Finite := by
  obtain ⟨y, hy⟩ := h
  have hn : vertical f s ≠ 0 := by
    intro hz
    apply hy
    rw [← eval_vertical, hz, Polynomial.eval_zero]
  simpa only [Polynomial.IsRoot.def, eval_vertical] using Polynomial.finite_setOfPred_isRoot hn

/-- Finiteness in the original affine coordinates, with no smoothness assumption. -/
theorem finite_fiber (s : ℚ) (h : ∃ y : ℚ, eval ![s, y] f ≠ 0) :
    {p ∈ points f | p.1 = s}.Finite := by
  apply ((finite_ordinates f s h).image (fun y ↦ (s, y))).subset
  rintro ⟨x, y⟩ ⟨hp, hx⟩
  change x = s at hx
  subst x
  exact ⟨y, hp, rfl⟩

variable (S : Finset ℚ) (h : ∀ s ∈ S, ∃ y : ℚ, eval ![s, y] f ≠ 0)
include h

/-- The entire set discarded by the cut is finite. -/
theorem finite_removed : {p ∈ points f | p.1 ∈ S}.Finite := by
  have hu : (⋃ s ∈ S, {p ∈ points f | p.1 = s}).Finite :=
    S.finite_toSet.biUnion (t := fun s ↦ {p ∈ points f | p.1 = s})
      fun s hs ↦ finite_fiber f s (h s hs)
  exact hu.subset fun p hp ↦ Set.mem_iUnion₂.mpr ⟨p.1, hp.2, hp.1, rfl⟩

/-- A single ordinate avoids every selected fibre, including when `S` is empty. -/
theorem exists_avoid : ∃ c : ℚ, ∀ s ∈ S, eval ![s, c] f ≠ 0 := by
  obtain ⟨c, hc⟩ := ((finite_removed f S h).image Prod.snd).exists_notMem
  exact ⟨c, fun s hs hz ↦ hc ⟨(s, c), ⟨hz, hs⟩, rfl⟩⟩

/-- Choose the cut parameter and certify nonemptiness off the selected lines. -/
theorem exists_cut_nonempty_iff :
    ∃ c : ℚ, (∀ s ∈ S, eval ![s, c] f ≠ 0) ∧
      ((points (cut f S c)).Nonempty ↔ ∃ p ∈ points f, p.1 ∉ S) := by
  obtain ⟨c, hc⟩ := exists_avoid f S h
  exact ⟨c, hc, cut_nonempty_iff f S c hc⟩

end Plane.Avoid
