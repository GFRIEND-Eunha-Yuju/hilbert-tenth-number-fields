import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs

/-!
# Selmer slopes from raw orders

The computation uses only the base and two consecutive orders. The factorization
and the stabilization of the two auxiliary orders are separate mathematical inputs.
-/

namespace HilbertTenth.SelmerSlope

/-- The observable slope, with no rank or auxiliary data needed at run time. -/
def slope (p : ℕ) (S : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.log p (S (k + 1)) - Nat.log p (S k)

/-- Raw order hypotheses. Exponent zero is allowed, so a trivial factor has order one. -/
structure Orders (p r : ℕ) (S T A : ℕ → ℕ) : Prop where
  prime : p.Prime
  factor : ∀ k, S k = p ^ (k * r) * T k * A k
  t_mono : Monotone T
  a_mono : Monotone A
  t_pow : ∀ k, ∃ i : ℕ, T k = p ^ i
  a_pow : ∀ k, ∃ j : ℕ, A k = p ^ j

namespace Orders

variable {p r : ℕ} {S T A : ℕ → ℕ}

/-- Positivity follows from the power witnesses; it need not be postulated. -/
theorem factors_pos (h : Orders p r S T A) (k : ℕ) : 0 < T k ∧ 0 < A k := by
  obtain ⟨i, ht⟩ := h.t_pow k
  obtain ⟨j, ha⟩ := h.a_pow k
  rw [ht, ha]
  exact ⟨Nat.pow_pos h.prime.pos, Nat.pow_pos h.prime.pos⟩

/-- The logarithm is exact here because all three factors are powers of the same base. -/
theorem log_order (h : Orders p r S T A) (k : ℕ) :
    Nat.log p (S k) = k * r + Nat.log p (T k) + Nat.log p (A k) := by
  obtain ⟨i, ht⟩ := h.t_pow k
  obtain ⟨j, ha⟩ := h.a_pow k
  rw [h.factor k, ht, ha, ← Nat.pow_add, ← Nat.pow_add]
  simp only [Nat.log_pow h.prime.one_lt]

/-- Monotonicity prevents truncation when splitting the natural-number difference. -/
theorem slope_eq (h : Orders p r S T A) (k : ℕ) :
    slope p S k = r + slope p T k + slope p A k := by
  have ht : Nat.log p (T k) ≤ Nat.log p (T (k + 1)) :=
    Nat.log_mono_right (h.t_mono k.le_succ)
  have ha : Nat.log p (A k) ≤ Nat.log p (A (k + 1)) :=
    Nat.log_mono_right (h.a_mono k.le_succ)
  unfold slope
  rw [h.log_order (k + 1), h.log_order k, Nat.succ_mul]
  omega

theorem rank_le_slope (h : Orders p r S T A) (k : ℕ) : r ≤ slope p S k := by
  rw [h.slope_eq k]
  exact (Nat.le_add_right r (slope p T k)).trans (Nat.le_add_right _ _)

/-- The rank is attained at any step where both factors are unchanged. -/
theorem slope_eq_rank_of_eq_succ (h : Orders p r S T A) {k : ℕ}
    (ht : T (k + 1) = T k) (ha : A (k + 1) = A k) : slope p S k = r := by
  rw [h.slope_eq k]
  simp [slope, ht, ha]

/-- Separate stabilization indices suffice; their maximum is a common threshold. -/
theorem eventually_slope_eq_rank (h : Orders p r S T A)
    (ht : ∃ m t : ℕ, ∀ k ≥ m, T k = t) (ha : ∃ n a : ℕ, ∀ k ≥ n, A k = a) :
    ∃ N : ℕ, ∀ k ≥ N, slope p S k = r := by
  obtain ⟨m, t, ht⟩ := ht
  obtain ⟨n, a, ha⟩ := ha
  refine ⟨max m n, fun k hk ↦ ?_⟩
  have hm := Nat.le_trans (Nat.le_max_left m n) hk
  have hn := Nat.le_trans (Nat.le_max_right m n) hk
  exact h.slope_eq_rank_of_eq_succ
    ((ht (k + 1) (Nat.le_succ_of_le hm)).trans (ht k hm).symm)
    ((ha (k + 1) (Nat.le_succ_of_le hn)).trans (ha k hn).symm)

end Orders

end HilbertTenth.SelmerSlope
