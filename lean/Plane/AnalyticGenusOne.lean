import Plane.RankFromScan
import Plane.KernelUnion

/-! # From derivative windows and finite-fibre procedures to an affine answer

No rank, order, kernel size, torsor point or solubility bit is an input.  A single
finite-fibre procedure on the group supplies *all* multiplication kernels needed
for the torsion table, and division witnesses at the two different multipliers.
Correctness of the windows, arithmetic hypotheses, model and fibre coverage remain
external. No finite generation proof is used as a list of generators.
-/
namespace Plane.AnalyticGenusOne
open BSDRank Filter Topology

variable {G X : Type} [AddCommGroup G] [AddGroup.FG G]

/-- Data restricted to the group side; the analytic function appears only in proofs. -/
structure Input (G : Type) [AddCommGroup G] [AddGroup.FG G] (L : ℝ → ℝ) where
  stream : ℕ → G
  pre : ℕ → G → Finset G
  w : Window
  hex : Function.Surjective stream
  cover : ∀ j : ℕ, 0 < j → ∀ y u : G, j • u = y → u ∈ pre j y
  mazur : (AddCommGroup.torsion G : Set G).encard ≤ 16
  nonzero : ∃ k, iteratedDeriv k L 1 ≠ 0
  bsd : Module.finrank ℤ G = sInf {k | iteratedDeriv k L 1 ≠ 0}
  boxes : ∀ s k, k ≤ s → k ≤ Module.finrank ℤ G →
    (entry w k s).Covers (iteratedDeriv k L 1)
  shrink : Tendsto (fun s ↦ ((entry w (Module.finrank ℤ G) s).width : ℝ)) atTop (𝓝 0)

variable {L : ℝ → ℝ} (a : Input G L)

def Input.kernels (a : Input G L) (j : ℕ) : Finset G := a.pre j 0

theorem Input.complete (a : Input G L) : KernelUnion.Complete a.kernels :=
  fun j hj _ u hu ↦ a.cover j hj 0 u hu

theorem Input.witnesses (a : Input G L) {m : ℕ} (hm : 0 < m) (y : G) :
    (∃ u : G, m • u = y) → ∃ u ∈ a.pre m y, m • u = y := by
  rintro ⟨u, hu⟩
  exact ⟨u, a.cover m hm y u hu, hu⟩

variable [DecidableEq G]

/-- Rank estimation always uses two-division, regardless of the torsor's degree. -/
def rank (a : Input G L) : {r : ℕ // r = Module.finrank ℤ G} :=
  RankFromScan.recover (DescentBridge.sameByDivision 2 (a.pre 2)) a.stream
    (KernelUnion.kernelCard (KernelUnion.collect a.kernels) 2) a.w
    (DescentBridge.sameByDivision_correct (a.witnesses (by decide))) a.hex
    (KernelUnion.kernelCard_eq a.mazur a.complete (by decide)) a.nonzero a.bsd a.boxes a.shrink

variable [AddAction G X] [DecidableEq X] {f : Decision.Poly}

/-- The torsor multiplier can be any positive degree, including degrees above 16. -/
structure Fibre (G X : Type) [AddCommGroup G] [AddAction G X] where
  m : ℕ
  φ : X → G
  candidates : G → Finset X
  pos : 0 < m
  orbit : ∀ x : X, Function.Bijective fun u : G ↦ u +ᵥ x
  covariance : ∀ (u : G) (x : X), φ (u +ᵥ x) = φ x + m • u
  witnesses : ∀ y, (∃ x, φ x = y) → ∃ x ∈ candidates y, φ x = y

/-- The branch can be used directly as an entry of `Decision.ProductData.branch`. -/
def branch (a : Input G L) (e : Fibre G X)
    (d : Smooth.Chart (Set.univ : Set X) (Delete.points f)) : Decision.Branch f :=
  let r := rank a
  KernelUnion.branch d a.kernels a.mazur a.complete e.orbit e.m r.val a.stream (a.pre e.m)
    e.φ e.candidates e.pos r.property a.hex (a.witnesses e.pos) e.covariance e.witnesses

def solve (a : Input G L) (e : Fibre G X)
    (d : Smooth.Chart (Set.univ : Set X) (Delete.points f)) : Decision.Solved f :=
  (branch a e d).solve

theorem output_spec (a : Input G L) (e : Fibre G X)
    (d : Smooth.Chart (Set.univ : Set X) (Delete.points f)) :
    match Classify.enumerate (solve a e d).val with
    | none => (Delete.points f).Infinite
    | some xs => xs.Nodup ∧ ∀ p, p ∈ xs ↔ p ∈ Delete.points f :=
  (solve a e d).property.enumerate_spec

#print axioms rank
#print axioms branch
#print axioms output_spec
end Plane.AnalyticGenusOne
