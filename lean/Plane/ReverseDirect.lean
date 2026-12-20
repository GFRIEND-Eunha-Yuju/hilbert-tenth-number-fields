import Plane.Reverse

/-! # A direct, degree-preserving reduction from existence to infinitude

`B` is an available candidate pool, complete if the input locus is finite.
A single verified point selects the vertical line. Otherwise we return the
input itself; the forward deletion construction is not needed. -/

namespace Plane.Reverse
open MvPolynomial Plane.Classify Plane.Oracle

/-- Only the finite-case coverage is needed, even if `B` has spurious points. -/
def direct (F : Poly ℤ) (B : Finset Point) : Poly ℤ := transform (checked F B) F

theorem direct_iff (F : Poly ℤ) (B : Finset Point)
    (cover : (intZeros F).Finite → intZeros F ⊆ (B : Set Point)) :
    (intZeros F).Nonempty ↔ (intZeros (direct F B)).Infinite := by
  obtain ⟨sound, complete⟩ := checked_spec F B cover
  unfold direct transform
  split
  · rename_i h
    refine ⟨fun hn hf ↦ ?_, Set.Infinite.nonempty⟩
    have he := complete hf
    rw [h, Finset.coe_empty] at he
    exact hn.ne_empty he.symm
  · rename_i h
    have hn := Finset.coe_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    exact iff_of_true (hn.mono sound) line_infinite

theorem direct_degree (F : Poly ℤ) (B : Finset Point) (h : 0 < F.totalDegree) :
    (direct F B).totalDegree ≤ F.totalDegree := by
  unfold direct transform
  split
  · exact le_rfl
  · rw [line_eq_X, totalDegree_X]; exact h

/-- No hypothesis or information concerning the rank of a component occurs here. -/
theorem direct_spec (F : Poly ℤ) (B : Finset Point)
    (cover : (intZeros F).Finite → intZeros F ⊆ (B : Set Point)) :
    ((intZeros F).Nonempty ↔ (intZeros (direct F B)).Infinite) ∧
      (0 < F.totalDegree → (direct F B).totalDegree ≤ F.totalDegree) :=
  ⟨direct_iff F B cover, direct_degree F B⟩

end Plane.Reverse
