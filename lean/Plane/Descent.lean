import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Basic

/-! # Two downstream steps in genus-one descent

The arithmetic input is a count identity, not a construction of Selmer groups.
The geometric input is an equivariant map on a possibly empty type of points.
Neither a bound on the primary part nor representatives or fibre tests are computed here.
-/

namespace Plane.Descent

section Counts

variable {p k r j S A : ℕ}

/-- A certified lower bound `j` is exact if the normalized count passes the strict test.
Only positivity of the base is needed for soundness. -/
theorem rank_eq_of_stop (hp : 0 < p) (hj : j ≤ r) (hA : 0 < A)
    (hcount : S = p ^ (k * r) * A) (hstop : S < p ^ (k * (j + 1))) : r = j := by
  apply Nat.le_antisymm _ hj
  apply Nat.le_of_not_gt
  intro h
  apply Nat.not_le_of_gt hstop
  calc
    p ^ (k * (j + 1)) ≤ p ^ (k * r) :=
      Nat.pow_le_pow_right hp (Nat.mul_le_mul_left k (Nat.succ_le_of_lt h))
    _ ≤ p ^ (k * r) * A := Nat.le_mul_of_pos_right _ hA
    _ = S := hcount.symm

/-- Here `N` counts Selmer elements and `T` counts torsion points. Exact multiplication
and a positive denominator rule out spurious successes from truncated division. -/
theorem rank_eq_of_quotient_stop {N T : ℕ} (hp : 0 < p) (hj : j ≤ r)
    (hT : 0 < T) (hA : 0 < A) (hcount : N = T * (p ^ (k * r) * A))
    (hstop : N / T < p ^ (k * (j + 1))) : r = j := by
  exact rank_eq_of_stop hp hj hA (by rw [hcount, Nat.mul_div_cancel_left _ hT]) hstop

/-- At the true rank the residual factor is the only obstruction to stopping. -/
theorem stop_iff_factor_lt (hp : 0 < p) (hcount : S = p ^ (k * r) * A) :
    S < p ^ (k * (r + 1)) ↔ A < p ^ k := by
  rw [hcount, Nat.mul_succ k r, Nat.pow_add]
  exact ⟨Nat.lt_of_mul_lt_mul_left, fun h => Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos hp)⟩

/-- For one fixed base, all positive levels `k ≥ B` pass at the true rank.
The bound need not be supplied to the search. -/
theorem stop_of_bounded {B : ℕ} (hp : 2 ≤ p) (hcount : S = p ^ (k * r) * A)
    (hbound : A ≤ B) (hk : B ≤ k) : S < p ^ (k * (r + 1)) := by
  apply (stop_iff_factor_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp) hcount).2
  exact Nat.lt_of_le_of_lt (Nat.le_trans hbound hk)
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp k))

/-- A bounded family gives a successful positive level, even if no data are given at zero. -/
theorem exists_stop_of_bounded {counts factors : ℕ → ℕ} {B : ℕ} (hp : 2 ≤ p)
    (hcount : ∀ k, 0 < k → counts k = p ^ (k * r) * factors k)
    (hbound : ∀ k, 0 < k → factors k ≤ B) :
    ∃ k : ℕ, 0 < k ∧ counts k < p ^ (k * (r + 1)) := by
  have hk := Nat.succ_pos B
  exact ⟨B + 1, hk, stop_of_bounded hp (hcount _ hk) (hbound _ hk) (Nat.le_succ B)⟩

/-- Apply the existence result directly to the raw Selmer and torsion counts. -/
theorem exists_quotient_stop_of_bounded {N T factors : ℕ → ℕ} {B : ℕ} (hp : 2 ≤ p)
    (hT : ∀ k, 0 < k → 0 < T k)
    (hcount : ∀ k, 0 < k → N k = T k * (p ^ (k * r) * factors k))
    (hbound : ∀ k, 0 < k → factors k ≤ B) :
    ∃ k : ℕ, 0 < k ∧ N k / T k < p ^ (k * (r + 1)) := by
  apply exists_stop_of_bounded (counts := fun k => N k / T k) hp _ hbound
  intro k hk
  change N k / T k = p ^ (k * r) * factors k
  rw [hcount k hk, Nat.mul_div_cancel_left _ (hT k hk)]

end Counts

section Fibres

variable {G X : Type*} [AddCommGroup G] [AddAction G X] {m : ℕ} {R : Finset G} {f : X → G}

/-- Representatives need only cover `G / mG`; duplicates of a class are harmless.
The action need not be transitive or free, and we do not assume that `X` is inhabited. -/
theorem nonempty_iff_rep_fibre
    (hcover : ∀ y : G, ∃ a ∈ R, ∃ t : G, y = a + m • t)
    (hequiv : ∀ (t : G) (x : X), f (t +ᵥ x) = f x + m • t) :
    Nonempty X ↔ ∃ a ∈ R, ∃ x : X, f x = a := by
  constructor
  · rintro ⟨x⟩
    obtain ⟨a, ha, t, ht⟩ := hcover (f x)
    refine ⟨a, ha, (-t) +ᵥ x, ?_⟩
    rw [hequiv, ht, add_assoc, ← nsmul_add, add_neg_cancel, nsmul_zero, add_zero]
  · rintro ⟨_, _, x, _⟩
    exact ⟨x⟩

/-- A finite decision procedure relative only to tests at the given representatives. -/
def decideNonemptyOfRepFibres
    (hcover : ∀ y : G, ∃ a ∈ R, ∃ t : G, y = a + m • t)
    (hequiv : ∀ (t : G) (x : X), f (t +ᵥ x) = f x + m • t)
    (test : ∀ a ∈ R, Decidable (∃ x : X, f x = a)) : Decidable (Nonempty X) := by
  letI : Decidable (∃ a, ∃ _ : a ∈ R, ∃ x : X, f x = a) :=
    @Finset.decidableDExistsFinset G R (fun a _ => ∃ x : X, f x = a) test
  refine decidable_of_iff (∃ a, ∃ _ : a ∈ R, ∃ x : X, f x = a) ?_
  rw [nonempty_iff_rep_fibre hcover hequiv]
  simp

end Fibres

end Plane.Descent
