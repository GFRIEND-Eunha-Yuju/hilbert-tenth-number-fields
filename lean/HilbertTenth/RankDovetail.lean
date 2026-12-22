import HilbertTenth.Foundations
import Mathlib.Data.Nat.Find

/-!
# Dovetailing rank bounds

Stage `s` tests the square `p, k ≤ s` against the current lower bound. Neither
monotonicity nor a known stabilisation time is required. `Reaches` justifies
termination; `Sound` separately justifies the answer. The executable search
gets neither a rank nor a distinguished prime as data.
-/

namespace HilbertTenth.RankDovetail

/-- No upper bound is required at a composite index or at exponent zero. -/
structure Sound (u : ℕ → ℕ → ℕ) (l : ℕ → ℕ) (r : ℕ) : Prop where
  upper : ∀ p k : ℕ, p.Prime → 1 ≤ k → r ≤ u p k
  lower : ∀ s, l s ≤ r

/-- One exact upper bound and eventual exactness of the lower bounds suffice. -/
structure Reaches (u : ℕ → ℕ → ℕ) (l : ℕ → ℕ) (r : ℕ) : Prop where
  tight : ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ u p k = r
  eventual : ∃ N, ∀ s ≥ N, l s = r

/-- A finite test, with `n` supplied by the lower approximation, not by the rank. -/
def Hit (u : ℕ → ℕ → ℕ) (s n : ℕ) : Prop :=
  ∃ p ≤ s, Nat.Prime p ∧ ∃ k ≤ s, 1 ≤ k ∧ u p k ≤ n

instance (u : ℕ → ℕ → ℕ) (s n : ℕ) : Decidable (Hit u s n) := by
  unfold Hit
  infer_instance

/-- `none` means to continue, so rank zero is a genuine possible answer. -/
def stage (u : ℕ → ℕ → ℕ) (l : ℕ → ℕ) (s : ℕ) : Option ℕ :=
  let n := l s
  if Hit u s n then some n else none

variable {u : ℕ → ℕ → ℕ} {l : ℕ → ℕ} {r s n : ℕ}

theorem stage_eq_some_iff : stage u l s = some n ↔ Hit u s (l s) ∧ l s = n := by
  by_cases h : Hit u s (l s) <;> simp [stage, h]

theorem stage_eq_none_iff : stage u l s = none ↔ ¬Hit u s (l s) := by
  by_cases h : Hit u s (l s) <;> simp [stage, h]

theorem stage_eq_none_iff_gap : stage u l s = none ↔
    ∀ p ≤ s, Nat.Prime p → ∀ k ≤ s, 1 ≤ k → l s < u p k := by
  rw [stage_eq_none_iff]
  simp [Hit]

/-- At a sound stage a hit is equivalent to *both* bounds being exact in the box. -/
theorem Sound.hit_iff (hs : Sound u l r) : Hit u s (l s) ↔
    l s = r ∧ ∃ p ≤ s, Nat.Prime p ∧ ∃ k ≤ s, 1 ≤ k ∧ u p k = r := by
  constructor
  · rintro ⟨p, hps, hp, k, hks, hk, h⟩
    have hu := hs.upper p k hp hk
    have hl := hs.lower s
    exact ⟨le_antisymm hl (hu.trans h), p, hps, hp, k, hks, hk,
      le_antisymm (h.trans hl) hu⟩
  · rintro ⟨hl, p, hps, hp, k, hks, hk, hu⟩
    exact ⟨p, hps, hp, k, hks, hk, (hu.trans hl.symm).le⟩

theorem stage_sound (hs : Sound u l r) (h : stage u l s = some n) : n = r := by
  obtain ⟨hit, e⟩ := stage_eq_some_iff.mp h
  exact e.symm.trans (hs.hit_iff.mp hit).1

/-- An explicit sufficient stage bound, used only in proofs. -/
theorem stage_of_tight {p k N : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hu : u p k = r)
    (hl : ∀ t ≥ N, l t = r) (hs : max (max p k) N ≤ s) : stage u l s = some r := by
  obtain ⟨hpk, hN⟩ := Nat.max_le.mp hs
  obtain ⟨hps, hks⟩ := Nat.max_le.mp hpk
  have e := hl s hN
  exact stage_eq_some_iff.mpr ⟨⟨p, hps, hp, k, hks, hk, (hu.trans e.symm).le⟩, e⟩

theorem eventually_stage (hr : Reaches u l r) : ∃ N, ∀ s ≥ N, stage u l s = some r := by
  obtain ⟨p, k, hp, hk, hu⟩ := hr.tight
  obtain ⟨N, hl⟩ := hr.eventual
  exact ⟨max (max p k) N, fun _ hs => stage_of_tight hp hk hu hl hs⟩

theorem exists_stage_iff (hs : Sound u l r) (hr : Reaches u l r) :
    (∃ s, stage u l s = some n) ↔ n = r := by
  constructor
  · rintro ⟨s, h⟩
    exact stage_sound hs h
  · rintro rfl
    obtain ⟨N, h⟩ := eventually_stage hr
    exact ⟨N, h N le_rfl⟩

private theorem exists_hit (hc : ∃ r, Reaches u l r) : ∃ s, Hit u s (l s) := by
  obtain ⟨_, hr⟩ := hc
  obtain ⟨N, h⟩ := eventually_stage hr
  exact ⟨N, (stage_eq_some_iff.mp (h N le_rfl)).1⟩

/-- `Nat.find` runs the decidable finite test from zero, not a choice of witness. -/
def firstStage (u : ℕ → ℕ → ℕ) (l : ℕ → ℕ) (hc : ∃ r, Reaches u l r) : ℕ :=
  Nat.find (exists_hit hc)

/-- Fuel-free search. The existential convergence certificate is proof-only. -/
def rank (u : ℕ → ℕ → ℕ) (l : ℕ → ℕ) (hc : ∃ r, Reaches u l r) : ℕ :=
  l (firstStage u l hc)

theorem firstStage_spec (hc : ∃ r, Reaches u l r) :
    stage u l (firstStage u l hc) = some (rank u l hc) :=
  stage_eq_some_iff.mpr ⟨Nat.find_spec (exists_hit hc), rfl⟩

theorem firstStage_min (hc : ∃ r, Reaches u l r) (hlt : s < firstStage u l hc) :
    stage u l s = none :=
  stage_eq_none_iff.mpr (Nat.find_min (exists_hit hc) hlt)

theorem firstStage_le (hc : ∃ r, Reaches u l r) (h : stage u l s = some n) :
    firstStage u l hc ≤ s :=
  Nat.find_min' (exists_hit hc) (stage_eq_some_iff.mp h).1

theorem rank_eq (hs : Sound u l r) (hc : ∃ t, Reaches u l t) : rank u l hc = r :=
  stage_sound hs (firstStage_spec hc)

section Oracle

variable {K : Type*} [CommRing K]

/-- Uniform bounds give the existing semantic oracle. `E.rank` occurs only in proofs. -/
def toRankOracle (u : EllipticCurveInput K → ℕ → ℕ → ℕ) (l : EllipticCurveInput K → ℕ → ℕ)
    (hs : ∀ E, Sound (u E) (l E) E.rank) (hr : ∀ E, Reaches (u E) (l E) E.rank) :
    RankOracle K where
  compute E := rank (u E) (l E) ⟨_, hr E⟩
  correct E := rank_eq (hs E) _

/-- Stability supplies a tight pair, not soundness at the other primes and exponents.
The stable prime and the threshold are used only to prove convergence. -/
def ofStability (S : ShaPrimaryStability K) (l : EllipticCurveInput K → ℕ → ℕ)
    (hs : ∀ E, Sound (S.selmerSlope E) (l E) E.rank)
    (hl : ∀ E, ∃ N, ∀ s ≥ N, l E s = E.rank) : RankOracle K :=
  toRankOracle S.selmerSlope l hs fun E =>
    { tight := by
        obtain ⟨N, hN⟩ := S.stable E
        exact ⟨S.stablePrime E, max 1 N, S.prime E, Nat.le_max_left _ _,
          hN _ (Nat.le_max_right _ _)⟩
      eventual := hl E }

end Oracle

end HilbertTenth.RankDovetail
