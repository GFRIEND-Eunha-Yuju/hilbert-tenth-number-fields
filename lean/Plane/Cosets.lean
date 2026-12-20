import Plane.Descent
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log

/-! # Exhausting a finite quotient and synchronizing with descent

The sample index can encode any increasing exhaustive height search. Only equality of
projected labels is used to count distinct classes. The rank search never enumerates
`univ`, nor does it inspect the true rank or the unknown stabilization bounds.
-/

namespace Plane.Cosets

variable {G Q : Type*} [DecidableEq Q]

/-- Count classes, not points. The same class may occur arbitrarily often. -/
def count (q : G → Q) (R : Finset G) : ℕ := (R.image q).card

def Covers (q : G → Q) (R : Finset G) : Prop := ∀ z, ∃ a ∈ R, q a = z

section Coverage
variable (q : G → Q) (samples : ℕ → Finset G)

theorem count_mono (hm : Monotone samples) : Monotone (fun s => count q (samples s)) :=
  fun _ _ h => Finset.card_le_card (Finset.image_subset_image (hm h))

/-- Finite induction synchronizes individual hitting times. No uniform bound is assumed. -/
theorem eventually_hits (hq : Function.Surjective q) (hm : Monotone samples)
    (hex : ∀ a, ∃ s, a ∈ samples s) (U : Finset Q) :
    ∃ s₀, ∀ s ≥ s₀, ∀ z ∈ U, ∃ a ∈ samples s, q a = z := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert z U _ ih =>
    obtain ⟨a, ha⟩ := hq z
    obtain ⟨i, hi⟩ := hex a
    obtain ⟨j, hj⟩ := ih
    refine ⟨max i j, fun s hs w hw => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨a, hm ((le_max_left _ _).trans hs) hi, ha⟩
    · exact hj s ((le_max_right _ _).trans hs) w hw

variable [Fintype Q]

theorem eventually_covers (hq : Function.Surjective q) (hm : Monotone samples)
    (hex : ∀ a, ∃ s, a ∈ samples s) : ∃ s₀, ∀ s ≥ s₀, Covers q (samples s) := by
  obtain ⟨n, hn⟩ := eventually_hits q samples hq hm hex Finset.univ
  exact ⟨n, fun s hs z => hn s hs z (Finset.mem_univ z)⟩

theorem count_eq_iff_covers (R : Finset G) : count q R = Fintype.card Q ↔ Covers q R := by
  constructor
  · intro h z
    have he : R.image q = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by rw [Finset.card_univ]; exact h.ge)
    exact Finset.mem_image.mp (he.symm ▸ Finset.mem_univ z : z ∈ R.image q)
  · intro h
    have he : R.image q = Finset.univ := Finset.eq_univ_iff_forall.mpr
      (fun z => Finset.mem_image.mpr (h z))
    rw [count, he, Finset.card_univ]

theorem count_ge_iff_covers (R : Finset G) : Fintype.card Q ≤ count q R ↔ Covers q R := by
  rw [← count_eq_iff_covers]
  exact ⟨fun h => le_antisymm (Finset.card_le_univ _) h, fun h => h.ge⟩

/-- Search the observed cardinalities for a supplied, certified target. The search uses
no preimage selection, no guessed height bound and no enumeration of quotient elements. -/
def firstCover (target : ℕ) (htarget : target = Fintype.card Q)
    (hq : Function.Surjective q) (hm : Monotone samples) (hex : ∀ a, ∃ s, a ∈ samples s) :
    {s : ℕ // Covers q (samples s) ∧ ∀ j, Covers q (samples j) → s ≤ j} := by
  have hit : ∃ s, count q (samples s) = target := by
    obtain ⟨n, hn⟩ := eventually_covers q samples hq hm hex
    exact ⟨n, ((count_eq_iff_covers q _).mpr (hn n le_rfl)).trans htarget.symm⟩
  refine ⟨Nat.find hit, (count_eq_iff_covers q _).mp ((Nat.find_spec hit).trans htarget), ?_⟩
  exact fun j hj => Nat.find_min' hit (((count_eq_iff_covers q _).mpr hj).trans htarget.symm)

end Coverage

section Fibres
variable [AddCommGroup G] {m : ℕ} {q : G → Q} {R : Finset G}

omit [DecidableEq Q] in
/-- For the fibre argument only the implication from equal labels is needed. -/
theorem representatives (hc : Covers q R)
    (hkernel : ∀ y a, q y = q a → ∃ t : G, y = a + m • t) :
    ∀ y : G, ∃ a ∈ R, ∃ t : G, y = a + m • t := by
  intro y
  obtain ⟨a, ha, he⟩ := hc (q y)
  exact ⟨a, ha, hkernel y a he.symm⟩

/-- Search for representatives, then call the existing finite fibre procedure.
The input tester is evaluated only on points of the successful sample. -/
def decideBySearch [Fintype Q] {X : Type*} [AddAction G X]
    (proj : G → Q) (samples : ℕ → Finset G) (target : ℕ) (ht : target = Fintype.card Q)
    (hq : Function.Surjective proj) (hm : Monotone samples) (hex : ∀ a, ∃ s, a ∈ samples s)
    (hkernel : ∀ y a, proj y = proj a → ∃ t : G, y = a + m • t)
    (f : X → G) (hequiv : ∀ (t : G) (x : X), f (t +ᵥ x) = f x + m • t)
    (test : ∀ a, Decidable (∃ x : X, f x = a)) : Decidable (Nonempty X) := by
  let s := firstCover proj samples target ht hq hm hex
  exact Descent.decideNonemptyOfRepFibres (representatives s.property.1 hkernel)
    hequiv (fun a _ => test a)

end Fibres

section Rank

/-- Floor logarithm with zero fallback, even when the sample is empty. -/
def candidate (t c : ℕ) : ℕ := Nat.log 2 (c / t)

variable {t c r j : ℕ}

theorem candidate_zero (h : c < t) : candidate t c = 0 := by
  rw [candidate, Nat.div_eq_of_lt h, Nat.log_zero_right]

theorem candidate_le (ht : 0 < t) (hc : c ≤ 2 ^ r * t) : candidate t c ≤ r := by
  have h := Nat.log_mono_right (b := 2) (Nat.div_le_div_right (c := t) hc)
  rw [Nat.mul_div_cancel _ ht, Nat.log_pow (by decide : 1 < 2)] at h
  exact h

theorem le_candidate (ht : 0 < t) (hj : 2 ^ j * t ≤ c) : j ≤ candidate t c :=
  Nat.le_log_of_pow_le (by decide) ((Nat.le_div_iff_mul_le ht).mpr hj)

theorem candidate_bounds (ht : 0 < t) (hlo : t ≤ c) (hhi : c ≤ 2 ^ r * t) :
    2 ^ candidate t c * t ≤ c ∧ candidate t c ≤ r := by
  have h : 1 ≤ c / t := (Nat.le_div_iff_mul_le ht).mpr (by simpa using hlo)
  exact ⟨(Nat.le_div_iff_mul_le ht).mp (Nat.pow_log_le_self 2 (Nat.ne_of_gt h)),
    candidate_le ht hhi⟩

variable [Fintype Q] (q : G → Q) (samples : ℕ → Finset G)

theorem count_upper (hcard : Fintype.card Q = 2 ^ r * t) (R : Finset G) :
    count q R ≤ 2 ^ r * t := (Finset.card_le_univ _).trans_eq hcard

theorem rank_lower (ht : 0 < t) (hcard : Fintype.card Q = 2 ^ r * t) (R : Finset G) :
    candidate t (count q R) ≤ r := candidate_le ht (count_upper q hcard R)

theorem eventually_rank (hq : Function.Surjective q) (hm : Monotone samples)
    (hex : ∀ a, ∃ s, a ∈ samples s) (ht : 0 < t) (hcard : Fintype.card Q = 2 ^ r * t) :
    ∃ n, ∀ s ≥ n, candidate t (count q (samples s)) = r := by
  obtain ⟨n, hn⟩ := eventually_covers q samples hq hm hex
  refine ⟨n, fun s hs => le_antisymm (rank_lower q ht hcard _) (le_candidate ht ?_)⟩
  exact (hcard.symm.trans ((count_eq_iff_covers q _).mpr (hn s hs)).symm).le

end Rank

section Search

/-- The executable search uses a single positive index for the sample and the descent level. -/
def Pass (c N T : ℕ → ℕ) (t s : ℕ) : Prop :=
  N (s + 1) / T (s + 1) < 2 ^ ((s + 1) * (candidate t (c (s + 1)) + 1))

instance (c N T : ℕ → ℕ) (t s : ℕ) : Decidable (Pass c N T t s) := by
  unfold Pass
  infer_instance

/-- Only streams and a positive torsion count are operational inputs. `hit` is erased. -/
def searchRank (c N T : ℕ → ℕ) (t : ℕ) (hit : ∃ s, Pass c N T t s) : ℕ :=
  candidate t (c (Nat.find hit + 1))

variable {r t : ℕ} {N T factors : ℕ → ℕ} [Fintype Q]
    (q : G → Q) (samples : ℕ → Finset G)

/-- One common positive level exists. The unknown residual bound is a proposition,
not an argument to the executable test. No residual-factor positivity is needed here. -/
theorem exists_pass (hq : Function.Surjective q) (hm : Monotone samples)
    (hex : ∀ a, ∃ s, a ∈ samples s) (ht : 0 < t) (hcard : Fintype.card Q = 2 ^ r * t)
    (hT : ∀ k, 0 < k → 0 < T k)
    (hcount : ∀ k, 0 < k → N k = T k * (2 ^ (k * r) * factors k))
    (hb : ∃ B, ∀ k, 0 < k → factors k ≤ B) :
    ∃ s, Pass (fun i => count q (samples i)) N T t s := by
  obtain ⟨n, hn⟩ := eventually_rank q samples hq hm hex ht hcard
  obtain ⟨B, hB⟩ := hb
  let s := max n B
  have hk := Nat.succ_pos s
  refine ⟨s, ?_⟩
  unfold Pass
  rw [hn (s + 1) ((le_max_left n B).trans (Nat.le_succ s)), hcount _ hk,
    Nat.mul_div_cancel_left _ (hT _ hk)]
  exact Descent.stop_of_bounded (by decide : 2 ≤ 2) rfl (hB _ hk)
    ((le_max_right n B).trans (Nat.le_succ s))

/-- Sound even if the first successful test precedes any known stabilization bound. -/
theorem searchRank_eq (ht : 0 < t) (hcard : Fintype.card Q = 2 ^ r * t)
    (hT : ∀ k, 0 < k → 0 < T k) (hpos : ∀ k, 0 < k → 0 < factors k)
    (hcount : ∀ k, 0 < k → N k = T k * (2 ^ (k * r) * factors k))
    (hit : ∃ s, Pass (fun i => count q (samples i)) N T t s) :
    searchRank (fun i => count q (samples i)) N T t hit = r := by
  have hk := Nat.succ_pos (Nat.find hit)
  exact (Descent.rank_eq_of_quotient_stop (by decide : 0 < 2)
    (rank_lower q ht hcard (samples (Nat.find hit + 1)))
    (hT _ hk) (hpos _ hk) (hcount _ hk) (Nat.find_spec hit)).symm

/-- End-to-end wrapper: take no termination witness from the caller. -/
def certifiedRank (t : ℕ) (N T : ℕ → ℕ)
    (hq : Function.Surjective q) (hm : Monotone samples) (hex : ∀ a, ∃ s, a ∈ samples s)
    (ht : 0 < t) (hcard : Fintype.card Q = 2 ^ r * t)
    (hT : ∀ k, 0 < k → 0 < T k) (hpos : ∀ k, 0 < k → 0 < factors k)
    (hcount : ∀ k, 0 < k → N k = T k * (2 ^ (k * r) * factors k))
    (hb : ∃ B, ∀ k, 0 < k → factors k ≤ B) : {j : ℕ // j = r} := by
  have hit := exists_pass q samples hq hm hex ht hcard hT hcount hb
  exact ⟨searchRank (fun i => count q (samples i)) N T t hit,
    searchRank_eq q samples ht hcard hT hpos hcount hit⟩

end Search
end Plane.Cosets
