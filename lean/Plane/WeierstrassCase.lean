import Plane.AnalyticGenusOne
import Plane.PointStream

/-! # The affine equation of an elliptic curve over the rationals

The point type, group law, stream and punctured chart are concrete. The point at
infinity is deleted even when its dummy coordinates would be a genuine solution.
Finite generation, Mazur's bound, multiplication-fibre coverage and the analytic
premises are still inputs. No assumptions about a torsor or a normalization are
needed in this special case.
-/
namespace Plane.WeierstrassCase
open BSDRank Filter Topology

variable (W : WeierstrassCurve.Affine ℚ)

def locus : Set (ℚ × ℚ) := {p | W.Equation p.1 p.2}

def coords : W.Point → ℚ × ℚ
  | .zero => (0, 0)
  | .some x y _ => (x, y)

/-- Only infinity is deleted, and no singular affine points have to be put back. -/
def chart [W.IsElliptic] : Smooth.Chart (Set.univ : Set W.Point) (locus W) where
  E := {.zero}
  S := ∅
  push := coords W
  deleted := Set.subset_univ _
  singular := by simp
  bij := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | ⟨x,y,h⟩) hp
      · exact (hp.2 (by simp)).elim
      · exact ⟨W.equation_iff_nonsingular.mpr h, by simp⟩
    · rintro (_ | ⟨x,y,h⟩) hp (_ | ⟨s,t,k⟩) hq e
      · exact (hp.2 (by simp)).elim
      · exact (hp.2 (by simp)).elim
      · exact (hq.2 (by simp)).elim
      · change (x,y) = (s,t) at e
        cases e
        rfl
    · rintro ⟨x,y⟩ hp
      exact ⟨.some x y (W.equation_iff_nonsingular.mp hp.1), ⟨Set.mem_univ _, by simp⟩, rfl⟩

/-- No rank, torsion count or point stream is a field. -/
structure Data (W : WeierstrassCurve.Affine ℚ) (L : ℝ → ℝ) where
  pre : ℕ → W.Point → Finset W.Point
  w : Window
  cover : ∀ j : ℕ, 0 < j → ∀ y u : W.Point, j • u = y → u ∈ pre j y
  mazur : (AddCommGroup.torsion W.Point : Set W.Point).encard ≤ 16
  nonzero : ∃ k, iteratedDeriv k L 1 ≠ 0
  bsd : Module.finrank ℤ W.Point = sInf {k | iteratedDeriv k L 1 ≠ 0}
  boxes : ∀ s k, k ≤ s → k ≤ Module.finrank ℤ W.Point →
    (entry w k s).Covers (iteratedDeriv k L 1)
  shrink : Tendsto (fun s ↦ ((entry w (Module.finrank ℤ W.Point) s).width : ℝ)) atTop (𝓝 0)

variable {W} [AddGroup.FG W.Point] {L : ℝ → ℝ}

def Data.input (a : Data W L) : AnalyticGenusOne.Input W.Point L :=
  ⟨PointStream.weierstrass W, a.pre, a.w, PointStream.weierstrass_surjective W,
    a.cover, a.mazur, a.nonzero, a.bsd, a.boxes, a.shrink⟩

variable [W.IsElliptic]

/-- The zero-rank case needs no search for a base point. -/
def classify (a : Data W L) : {out : Classify.Answer // Classify.Correct (locus W) out} :=
  let r := AnalyticGenusOne.rank a.input
  if hz : r.val = 0 then
    ⟨some ((chart W).fill (KernelUnion.collect a.input.kernels)),
      (chart W).fill_eq (KernelUnion.collect_eq_univ_of_rank_zero a.mazur a.input.complete
        (r.property.symm.trans hz))⟩
  else
    ⟨none, (chart W).infinite_iff.mpr (by
      have hi := (RankFinite.rank_pos_iff_infinite W.Point).mp
        (r.property ▸ Nat.pos_of_ne_zero hz)
      exact Set.infinite_univ)⟩

theorem output_spec (a : Data W L) :
    match Classify.enumerate (classify a).val with
    | none => (locus W).Infinite
    | some xs => xs.Nodup ∧ ∀ p, p ∈ xs ↔ W.Equation p.1 p.2 :=
  (classify a).property.enumerate_spec

#print axioms chart
#print axioms classify
#print axioms output_spec
end Plane.WeierstrassCase
