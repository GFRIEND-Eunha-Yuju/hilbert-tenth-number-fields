import Plane.DescentBridge
import Plane.BSDRank
import Plane.RankBridge

/-! # Computing rank from a point stream and certified derivative windows

The arithmetic rank does not occur in the code of the search. It is used in the
proof that scanning representatives eventually gives a sharp lower bound. Only
the proof of termination uses the first successful stage as a measure.
-/
namespace Plane.RankFromScan
open Representative BSDRank Filter Topology
variable {G : Type*} [DecidableEq G]

theorem scan_mono (same : G → G → Bool) (stream : ℕ → G) :
    Monotone (scan same stream) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [scan, step]
  split
  · exact le_rfl
  · exact Finset.subset_insert _ _

/-- Lower estimates read the count, not the list of quotient labels. -/
def estimate (same : G → G → Bool) (stream : ℕ → G) (t n : ℕ) : ℕ :=
  Cosets.candidate t (scan same stream n).card

variable [AddCommGroup G] [AddGroup.FG G] {same : G → G → Bool} {stream : ℕ → G} {t : ℕ}

theorem estimates (hs : Correct 2 same) (hex : Function.Surjective stream)
    (ht : t = Nat.card (RankCover.killed G 2)) :
    (∀ n, estimate same stream t n ≤ Module.finrank ℤ G) ∧
    ∃ N, ∀ n ≥ N, estimate same stream t n = Module.finrank ℤ G := by
  let s := fromRank same stream 2 (Module.finrank ℤ G) t hs hex (by decide) rfl ht
  have hp : 0 < t := by
    have hi := (AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg G
        (by decide : (2 : ℕ) ≠ 0)).index_ne_zero
    rw [RankCover.index_eq G (by decide : (0 : ℕ) < 2), ← ht] at hi
    exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hi)
  have upper (n : ℕ) : estimate same stream t n ≤ Module.finrank ℤ G := by
    apply Cosets.candidate_le hp
    have sub := scan_mono same stream (le_max_left n s.steps)
    rw [DescentBridge.scan_stable s hs (le_max_right n s.steps)] at sub
    exact (Finset.card_le_card sub).trans s.size.le
  refine ⟨upper, s.steps, fun n hn ↦ le_antisymm (upper n) ?_⟩
  unfold estimate
  rw [DescentBridge.scan_stable s hs hn, s.size]
  exact Cosets.le_candidate hp le_rfl

/-- The test only inspects rational intervals. -/
private def first (test : ℕ → Bool) (h : ∃ n, test n = true) (i : ℕ)
    (hi : i ≤ Nat.find h) : {n : ℕ // test n = true} :=
  if ok : test i = true then ⟨i, ok⟩ else
    have lt : i < Nat.find h := lt_of_le_of_ne hi (fun he ↦ ok (he.symm ▸ Nat.find_spec h))
    first test h (i + 1) lt
termination_by Nat.find h - i
decreasing_by omega

/-- A total rank routine. The analytic function and its rank formula are ghost inputs.
The interval producer, enumeration, divisibility test and torsion count are real inputs. -/
def recover (same : G → G → Bool) (stream : ℕ → G) (t : ℕ) (w : Window)
    {L : ℝ → ℝ} (hs : Correct 2 same) (hex : Function.Surjective stream)
    (ht : t = Nat.card (RankCover.killed G 2))
    (nonzero : ∃ k, iteratedDeriv k L 1 ≠ 0)
    (bsd : Module.finrank ℤ G = sInf {k | iteratedDeriv k L 1 ≠ 0})
    (boxes : ∀ s k, k ≤ s → k ≤ Module.finrank ℤ G →
      (entry w k s).Covers (iteratedDeriv k L 1))
    (shrink : Tendsto (fun s ↦ ((entry w (Module.finrank ℤ G) s).width : ℝ)) atTop (𝓝 0)) :
    {r : ℕ // r = Module.finrank ℤ G} := by
  let j := estimate same stream t
  have attained : ∃ n, j n = Module.finrank ℤ G := by
    obtain ⟨n, hn⟩ := (estimates hs hex ht).2
    exact ⟨n, hn n le_rfl⟩
  have cert := rank_search (D := fun k ↦ iteratedDeriv k L 1) nonzero bsd
    (estimates hs hex ht).1 attained boxes shrink
  let n := first (fun s ↦ (sample w j s).bit) cert.2.1.exists 0 (Nat.zero_le _)
  exact ⟨order j n.val, cert.1 n.val n.property⟩

/-- The same actual scan supplies the lower estimates on the alternative Selmer route. -/
theorem selmer {S a : ℕ → ℕ → ℕ} (hs : Correct 2 same) (hex : Function.Surjective stream)
    (ht : t = Nat.card (RankCover.killed G 2))
    (positive : ∀ p, Nat.Prime p → ∀ k, 0 < k → 0 < a p k)
    (size : ∀ p, Nat.Prime p → ∀ k, 0 < k → S p k = p ^ (k * Module.finrank ℤ G) * a p k)
    (bounded : ∃ p, Nat.Prime p ∧ ∃ B, ∀ k, 0 < k → a p k ≤ B) :
    RankBridge.Agreement (Module.finrank ℤ G) S a (estimate same stream t) :=
  RankBridge.selmer_bridge (estimates hs hex ht).1 (estimates hs hex ht).2 positive size bounded

#print axioms estimates
#print axioms recover
#print axioms selmer
end Plane.RankFromScan
