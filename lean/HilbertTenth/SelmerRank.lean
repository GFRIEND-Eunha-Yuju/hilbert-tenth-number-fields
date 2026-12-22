import HilbertTenth.FinitePrimaryFG
import HilbertTenth.KummerCount
import HilbertTenth.PrimaryCriterion
import HilbertTenth.RankDovetail
import HilbertTenth.SelmerSlope
import Plane.RankFromScan

/-!
# Rank from the orders in a family of short exact sequences

The middle groups and the maps occur only in the proof. In particular, neither a rank,
a preferred prime, nor a bound on a primary subgroup is an argument of the search.
The arithmetic construction of such a family is a separate problem.
-/

namespace HilbertTenth.SelmerRank

open PrimaryTorsion Plane

variable (G X : Type*) [AddCommGroup G] [AddCommGroup X]

/-- The actual quotient by multiples, not an abstract group of prescribed order. -/
abbrev ModPower (p k : ℕ) := G ⧸ (nsmulAddMonoidHom (α := G) (p ^ k)).range

/-- The observed order belongs to a finite middle group in the indicated exact sequence. -/
def AtLevel (p k n : ℕ) : Prop :=
  ∃ (S : Type) (_ : AddCommGroup S), Finite S ∧ n = Nat.card S ∧
    ∃ (i : ModPower G p k →+ S) (f : S →+ killed X p k),
      Function.Injective i ∧ Function.Surjective f ∧ i.range = f.ker

variable {G X} {p k n : ℕ} {orders : ℕ → ℕ → ℕ}

theorem AtLevel.finite (h : AtLevel G X p k n) : (level X p k).Finite := by
  obtain ⟨S, _, hS, _, _, f, _, hf, _⟩ := h
  have hf₁ : Finite (killed X p k) := KummerCount.finite_right f hf
  exact Set.finite_coe_iff.mp hf₁

variable [AddGroup.FG G]

theorem AtLevel.factor (h : AtLevel G X p k n) (hp : p.Prime) :
    n = p ^ (k * Module.finrank ℤ G) * (level G p k).ncard * (level X p k).ncard := by
  obtain ⟨S, _, hS, hn, i, f, hi, hf, hex⟩ := h
  rw [hn, KummerCount.card_eq i f hi hf hex]
  have hiq := RankCover.index_eq G (Nat.pow_pos hp.pos : 0 < p ^ k)
  rw [AddSubgroup.index_eq_card, ← pow_mul] at hiq
  exact congrArg (· * Nat.card (killed X p k)) hiq

/-- All right-hand levels are finite. The union need not be finite at this prime. -/
theorem order_laws (hp : p.Prime) (h : ∀ k, AtLevel G X p k (orders p k)) :
    SelmerSlope.Orders p (Module.finrank ℤ G) (orders p)
      (fun j => (level G p j).ncard) (fun j => (level X p j).ncard) where
  prime := hp
  factor k := (h k).factor hp
  t_mono := ncard_mono (primary_finite_of_fg G hp.pos)
  a_mono := fun _ j hij => Set.ncard_le_ncard (level_mono X p hij) (h j).finite
  t_pow k := level_ncard_eq_pow hp (level_finite_of_fg G hp.pos k)
  a_pow k := level_ncard_eq_pow hp (h k).finite

/-- Compute an upper estimate from two successive orders. -/
def upper (orders : ℕ → ℕ → ℕ) (p : ℕ) := SelmerSlope.slope p (orders p)

theorem tight_iff_finite (hp : p.Prime) (h : ∀ k, AtLevel G X p k (orders p k)) :
    (∃ k, 1 ≤ k ∧ upper orders p k = Module.finrank ℤ G) ↔ (primary X p).Finite := by
  have ho := order_laws hp h
  constructor
  · rintro ⟨k, _, he⟩
    by_contra hi
    have ha := log_step hp (fun j => (h j).finite) hi k
    unfold upper at he
    rw [ho.slope_eq] at he
    simp only [SelmerSlope.slope] at he
    omega
  · intro hf
    obtain ⟨i, hi⟩ := eventually_ncard_eq (primary_finite_of_fg G hp.pos)
    obtain ⟨j, hj⟩ := eventually_ncard_eq hf
    obtain ⟨m, hm⟩ := ho.eventually_slope_eq_rank ⟨i, _, hi⟩ ⟨j, _, hj⟩
    exact ⟨max 1 m, Nat.le_max_left _ _, hm _ (Nat.le_max_right _ _)⟩

variable [DecidableEq G] {same : G → G → Bool} {stream : ℕ → G} {t : ℕ}

/-- The termination condition for this particular search is also necessary. -/
theorem reaches_iff (h : ∀ p, p.Prime → ∀ k, AtLevel G X p k (orders p k))
    (hs : Representative.Correct 2 same) (he : Function.Surjective stream)
    (ht : t = Nat.card (RankCover.killed G 2)) :
    RankDovetail.Reaches (upper orders) (RankFromScan.estimate same stream t)
      (Module.finrank ℤ G) ↔ ∃ p : ℕ, p.Prime ∧ (primary X p).Finite := by
  constructor
  · intro hr
    obtain ⟨p, k, hp, hk, hu⟩ := hr.tight
    exact ⟨p, hp, (tight_iff_finite hp (h p hp)).mp ⟨k, hk, hu⟩⟩
  · rintro ⟨p, hp, hf⟩
    obtain ⟨k, hk, hu⟩ := (tight_iff_finite hp (h p hp)).mpr hf
    exact ⟨⟨p, k, hp, hk, hu⟩, (RankFromScan.estimates hs he ht).2⟩

theorem sound (h : ∀ p, p.Prime → ∀ k, AtLevel G X p k (orders p k))
    (hs : Representative.Correct 2 same) (he : Function.Surjective stream)
    (ht : t = Nat.card (RankCover.killed G 2)) :
    RankDovetail.Sound (upper orders) (RankFromScan.estimate same stream t)
      (Module.finrank ℤ G) where
  upper p k hp _ := (order_laws hp (h p hp)).rank_le_slope k
  lower := (RankFromScan.estimates hs he ht).1

/-- Runtime inputs: a table of orders, a congruence test, a stream, and the size of `G[2]`.
The remaining arguments are erased. -/
def compute (orders : ℕ → ℕ → ℕ) (same : G → G → Bool) (stream : ℕ → G) (t : ℕ)
    (h : ∀ p, p.Prime → ∀ k, AtLevel G X p k (orders p k))
    (hs : Representative.Correct 2 same) (he : Function.Surjective stream)
    (ht : t = Nat.card (RankCover.killed G 2))
    (hf : ∃ p : ℕ, p.Prime ∧ (primary X p).Finite) : ℕ :=
  RankDovetail.rank (upper orders) (RankFromScan.estimate same stream t)
    ⟨_, (reaches_iff h hs he ht).mpr hf⟩

theorem compute_eq (h : ∀ p, p.Prime → ∀ k, AtLevel G X p k (orders p k))
    (hs : Representative.Correct 2 same) (he : Function.Surjective stream)
    (ht : t = Nat.card (RankCover.killed G 2))
    (hf : ∃ p : ℕ, p.Prime ∧ (primary X p).Finite) :
    compute orders same stream t h hs he ht hf = Module.finrank ℤ G :=
  RankDovetail.rank_eq (sound h hs he ht) _

end HilbertTenth.SelmerRank
