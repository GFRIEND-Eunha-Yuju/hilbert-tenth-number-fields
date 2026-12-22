import HilbertTenth.SelmerRank
import HilbertTenth.TwoCosetTest

/-!
# Conditional rank and representatives modulo doubling over ℚ

The executable inputs are the rational model and the table of orders. The table must
come from the exact sequences of `SelmerRank.AtLevel` for the actual point group and
one fixed auxiliary group `X`. This does not construct those sequences or identify `X`
with a Tate–Shafarevich group. Finite generation and the existence of a prime with finite
primary subgroup are proof inputs, not search parameters.
-/

namespace HilbertTenth.RationalSelmer

open Plane

variable (W : WeierstrassCurve.Affine ℚ) (orders : ℕ → ℕ → ℕ)

/-- A bounded observation; `none` is not a rank-zero answer. -/
def stage : ℕ → Option ℕ :=
  RankDovetail.stage (SelmerRank.upper orders) (TwoCosetTest.estimate W)

variable [AddGroup.FG W.Point] {X : Type*} [AddCommGroup X]
  (h : ∀ p : ℕ, p.Prime → ∀ k, SelmerRank.AtLevel W.Point X p k (orders p k))
  (hf : ∃ p : ℕ, p.Prime ∧ (PrimaryTorsion.primary X p).Finite)

include h in
/-- A successful finite observation certifies both the rank and the existence of a
finite primary subgroup. Neither is assumed for this equivalence. -/
theorem exists_stage_iff {r : ℕ} :
    (∃ n, stage W orders n = some r) ↔
      r = Module.finrank ℤ W.Point ∧ ∃ p : ℕ, p.Prime ∧ (PrimaryTorsion.primary X p).Finite := by
  have hs := SelmerRank.sound h (TwoCosetTest.same_correct W)
    (PointStream.weierstrass_surjective W) (TwoCosetTest.twoCard_eq W)
  unfold stage TwoCosetTest.estimate
  constructor
  · rintro ⟨n, hn⟩
    have hit := (RankDovetail.stage_eq_some_iff.mp hn).1
    obtain ⟨p, _, hp, k, _, hk, he⟩ := (hs.hit_iff.mp hit).2
    exact ⟨RankDovetail.stage_sound hs hn, p, hp,
      (SelmerRank.tight_iff_finite hp (h p hp)).mp ⟨k, hk, he⟩⟩
  · rintro ⟨hr, hfin⟩
    have reaches := (SelmerRank.reaches_iff h (TwoCosetTest.same_correct W)
      (PointStream.weierstrass_surjective W) (TwoCosetTest.twoCard_eq W)).mpr hfin
    exact (RankDovetail.exists_stage_iff hs reaches).mpr hr

/-- Total search without a selected prime or a stabilization bound. -/
def compute : ℕ :=
  SelmerRank.compute orders (TwoCosetTest.same W) (PointStream.weierstrass W)
    (TwoCosetTest.twoCard W) h (TwoCosetTest.same_correct W)
    (PointStream.weierstrass_surjective W) (TwoCosetTest.twoCard_eq W) hf

theorem compute_eq : compute W orders h hf = Module.finrank ℤ W.Point :=
  SelmerRank.compute_eq h (TwoCosetTest.same_correct W)
    (PointStream.weierstrass_surjective W) (TwoCosetTest.twoCard_eq W) hf

/-- Scan to the first full table, not merely until the lower rank estimate is exact:
for rank zero that estimate can already be exact on the empty prefix. -/
def scan : Representative.Transversal 2 (TwoCosetTest.same W) (PointStream.weierstrass W)
    (2 ^ compute W orders h hf * TwoCosetTest.twoCard W) :=
  Representative.fromRank (TwoCosetTest.same W) (PointStream.weierstrass W)
    2 (compute W orders h hf) (TwoCosetTest.twoCard W) (TwoCosetTest.same_correct W)
    (PointStream.weierstrass_surjective W) (by decide) (compute_eq W orders h hf)
    (TwoCosetTest.twoCard_eq W)

/-- The target is the order of the actual left-hand group at `(p,k) = (2,1)`. -/
theorem scan_card : (scan W orders h hf).reps.card = Nat.card (SelmerRank.ModPower W.Point 2 1) := by
  rw [(scan W orders h hf).size, compute_eq, TwoCosetTest.twoCard_eq,
    ← RankCover.index_eq W.Point (by decide : 0 < (2 : ℕ)), AddSubgroup.index_eq_card]
  simp only [SelmerRank.ModPower, pow_one]

/-- Exactly one retained rational point per coset; the division point need not be unique. -/
theorem scan_unique (y : W.Point) :
    ∃! a : W.Point, a ∈ (scan W orders h hf).reps ∧ ∃ u : W.Point, 2 • u = y - a := by
  let s := scan W orders h hf
  obtain ⟨a, ha, u, hu⟩ := s.cover y
  refine ⟨a, ⟨ha, u, by rw [hu, add_sub_cancel_left]⟩, ?_⟩
  rintro b ⟨hb, v, hv⟩
  by_contra hne
  apply s.separated b hb a ha hne
  have hd : 2 • (u - v) = 2 • u - 2 • v :=
    map_sub (nsmulAddMonoidHom (α := W.Point) 2) u v
  exact ⟨u - v, by rw [hd, hv, hu, ← add_sub_assoc, sub_sub_cancel]⟩

/-- The returned stopping time is the exact threshold for equality of point sets. -/
theorem scan_eq_iff (n : ℕ) :
    Representative.scan (TwoCosetTest.same W) (PointStream.weierstrass W) n =
      (scan W orders h hf).reps ↔ (scan W orders h hf).steps ≤ n := by
  let s := scan W orders h hf
  constructor
  · intro he
    exact le_of_not_gt fun hn ↦ s.first n hn ((congrArg Finset.card he).trans s.size)
  · exact DescentBridge.scan_stable s (TwoCosetTest.same_correct W)

end HilbertTenth.RationalSelmer
