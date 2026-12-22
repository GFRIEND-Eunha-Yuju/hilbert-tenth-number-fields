import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Lattice
import Mathlib.Order.Monotone.Basic

/-!
# Stabilization of primary torsion

The kernels of multiplication by `p ^ j` form an increasing chain. Each successor is
obtained by the same preimage operation, so one equality suffices for stabilization.
No primality assumption on `p` or finiteness assumption on the ambient group is needed.
-/

namespace HilbertTenth.PrimaryTorsion

variable (G : Type*) [AddCommGroup G] (p : ℕ)

/-- Elements killed by `p ^ j`, starting at the kernel of multiplication by one. -/
def level (j : ℕ) : Set G := {x | (p ^ j) • x = 0}

/-- The union of all the `p`-power torsion levels. -/
def primary : Set G := ⋃ j : ℕ, level G p j

@[simp] theorem mem_level {x : G} {j : ℕ} : x ∈ level G p j ↔ (p ^ j) • x = 0 := Iff.rfl

@[simp] theorem mem_primary {x : G} : x ∈ primary G p ↔ ∃ j : ℕ, (p ^ j) • x = 0 :=
  Set.mem_iUnion

theorem level_subset_primary (j : ℕ) : level G p j ⊆ primary G p :=
  Set.subset_iUnion (level G p) j

theorem level_mono : Monotone (level G p) := by
  refine monotone_nat_of_le_succ ?_
  intro j x hx
  rw [mem_level] at hx
  rw [mem_level, Nat.pow_succ, mul_nsmul, hx, nsmul_zero]

theorem level_succ (j : ℕ) : level G p (j + 1) = (fun x : G ↦ p • x) ⁻¹' level G p j := by
  ext x
  rw [Set.mem_preimage, mem_level, mem_level, Nat.pow_succ, mul_nsmul']

variable {G p} {j k : ℕ}

/-- Equality at two adjacent levels forces all subsequent levels to be identical. -/
theorem stable_of_eq_succ (h : level G p j = level G p (j + 1)) (hjk : j ≤ k) :
    level G p k = level G p j := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [level_succ, ih, ← level_succ, ← h]

theorem primary_eq_of_eq_succ (h : level G p j = level G p (j + 1)) :
    primary G p = level G p j := by
  refine Set.Subset.antisymm (Set.iUnion_subset ?_) (level_subset_primary G p j)
  intro k
  rcases le_total k j with hkj | hjk
  · exact level_mono G p hkj
  · exact (stable_of_eq_succ h hjk).subset

/-- Equal counts suffice when the larger level is finite, even without assuming
finiteness of the whole primary part. -/
theorem stable_of_ncard_eq_succ (hfin : (level G p (j + 1)).Finite)
    (h : (level G p j).ncard = (level G p (j + 1)).ncard) (hjk : j ≤ k) :
    level G p k = level G p j :=
  stable_of_eq_succ (Set.eq_of_subset_of_ncard_le (level_mono G p j.le_succ) h.ge hfin) hjk

theorem level_finite (h : (primary G p).Finite) (j : ℕ) : (level G p j).Finite :=
  h.subset (level_subset_primary G p j)

theorem ncard_mono (h : (primary G p).Finite) : Monotone fun j ↦ (level G p j).ncard :=
  fun _ k hjk ↦ Set.ncard_le_ncard (level_mono G p hjk) (level_finite h k)

/-- Uniform bound by the size of the primary part. -/
theorem ncard_le (h : (primary G p).Finite) (j : ℕ) :
    (level G p j).ncard ≤ (primary G p).ncard :=
  Set.ncard_le_ncard (level_subset_primary G p j) h

/-- Until the first equality, the count grows by at least one per step, from at least one. -/
theorem exists_eq_succ_of_finite (h : (primary G p).Finite) :
    ∃ j < (primary G p).ncard, level G p j = level G p (j + 1) := by
  by_contra hn
  have growth : ∀ k ≤ (primary G p).ncard, k < (level G p k).ncard := by
    intro k hk
    induction k with
    | zero => exact (Set.ncard_pos (level_finite h 0)).2 ⟨0, by simp⟩
    | succ k ih =>
      have step : (level G p k).ncard < (level G p (k + 1)).ncard := by
        refine lt_of_not_ge fun hle ↦ hn ⟨k, hk, ?_⟩
        exact Set.eq_of_subset_of_ncard_le (level_mono G p k.le_succ) hle (level_finite h _)
      exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih (Nat.le_of_succ_le hk))) step
  exact (not_lt_of_ge (ncard_le h _)) (growth _ le_rfl)

/-- A finite primary part is attained strictly before its cardinality and never changes. -/
theorem eventually_eq_primary (h : (primary G p).Finite) :
    ∃ N < (primary G p).ncard, ∀ j ≥ N, level G p j = primary G p := by
  obtain ⟨N, hN, he⟩ := exists_eq_succ_of_finite h
  exact ⟨N, hN, fun _ hj ↦ (stable_of_eq_succ he hj).trans (primary_eq_of_eq_succ he).symm⟩

theorem eventually_ncard_eq (h : (primary G p).Finite) :
    ∃ N : ℕ, ∀ j ≥ N, (level G p j).ncard = (primary G p).ncard := by
  obtain ⟨N, _, he⟩ := eventually_eq_primary h
  exact ⟨N, fun j hj ↦ congrArg Set.ncard (he j hj)⟩

end HilbertTenth.PrimaryTorsion
