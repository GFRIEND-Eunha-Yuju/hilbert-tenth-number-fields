import HilbertTenth.PrimaryTorsion
import HilbertTenth.GroupOrder
import Mathlib.Data.Nat.Log
import Mathlib.Order.WellFounded

/-!
# Finiteness criteria for a primary torsion tower

Assume each level is finite, not that their union is finite. A single equality of
adjacent orders detects finiteness of the union, as does a uniform bound on the
orders. Only the logarithmic growth estimate needs a prime base.
-/

namespace HilbertTenth.PrimaryTorsion

variable {G : Type*} [AddCommGroup G] {p : ℕ}

/-- Equal orders of two successive finite kernels force the entire tower to stabilize. -/
theorem finite_iff_plateau (hf : ∀ k, (level G p k).Finite) :
    (primary G p).Finite ↔ ∃ k, (level G p k).ncard = (level G p (k + 1)).ncard := by
  constructor
  · intro h
    obtain ⟨k, _, he⟩ := exists_eq_succ_of_finite h
    exact ⟨k, congrArg Set.ncard he⟩
  · rintro ⟨k, he⟩
    have hk := (stable_of_ncard_eq_succ (hf (k + 1)) he k.le_succ).symm
    rw [primary_eq_of_eq_succ hk]
    exact hf k

/-- For an infinite union every inclusion is strict, even between nonadjacent levels. -/
theorem level_strictMono (hf : ∀ k, (level G p k).Finite) (hi : (primary G p).Infinite) :
    StrictMono (level G p) := by
  refine strictMono_nat_of_lt_succ fun k ↦ lt_of_le_of_ne (level_mono G p k.le_succ) ?_
  intro he
  exact hi ((finite_iff_plateau hf).mpr ⟨k, congrArg Set.ncard he⟩)

/-- Local finiteness turns strict inclusions into strict growth of the orders. -/
theorem ncard_strictMono (hf : ∀ k, (level G p k).Finite) (hi : (primary G p).Infinite) :
    StrictMono fun k ↦ (level G p k).ncard :=
  fun _ k hjk ↦ Set.ncard_lt_ncard (level_strictMono hf hi hjk) (hf k)

/-- If `B` bounds every order, strict growth would already contradict it at `B + 1`. -/
theorem finite_iff_bounded (hf : ∀ k, (level G p k).Finite) :
    (primary G p).Finite ↔ ∃ B : ℕ, ∀ k, (level G p k).ncard ≤ B := by
  constructor
  · exact fun h ↦ ⟨(primary G p).ncard, ncard_le h⟩
  · rintro ⟨B, hB⟩
    by_contra hi
    have hle : B + 1 ≤ (level G p (B + 1)).ncard := (ncard_strictMono hf hi).id_le (B + 1)
    exact Nat.not_succ_le_self B (hle.trans (hB _))

theorem plateau_iff_bounded (hf : ∀ k, (level G p k).Finite) :
    (∃ k, (level G p k).ncard = (level G p (k + 1)).ncard) ↔
      ∃ B : ℕ, ∀ k, (level G p k).ncard ≤ B :=
  (finite_iff_plateau hf).symm.trans (finite_iff_bounded hf)

/-- Consecutive orders are distinct powers of `p`, so taking logs loses no growth. -/
theorem log_step (hp : p.Prime) (hf : ∀ k, (level G p k).Finite)
    (hi : (primary G p).Infinite) (k : ℕ) :
    Nat.log p (level G p k).ncard + 1 ≤ Nat.log p (level G p (k + 1)).ncard := by
  have hlt : (level G p k).ncard < (level G p (k + 1)).ncard :=
    ncard_strictMono hf hi (Nat.lt_succ_self k)
  obtain ⟨i, he⟩ := level_ncard_eq_pow hp (hf k)
  obtain ⟨j, he1⟩ := level_ncard_eq_pow hp (hf (k + 1))
  rw [he, he1] at hlt ⊢
  rw [Nat.log_pow hp.one_lt, Nat.log_pow hp.one_lt]
  exact Nat.succ_le_of_lt (lt_of_not_ge fun h ↦ hlt.not_ge (Nat.pow_le_pow_right hp.pos h))

end HilbertTenth.PrimaryTorsion
