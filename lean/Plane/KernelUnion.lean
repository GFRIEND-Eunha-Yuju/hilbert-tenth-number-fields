import Plane.GenusOneInput
import Plane.Torsion

/-! # Computing rational torsion from small multiplication kernels

The arithmetic inputs are Mazur's *cardinality* bound and one-sided coverage of each
zero fibre for `1 ≤ j ≤ 16`. Neither soundness of candidates nor completeness of the
union is an input. Kernels overlap, so we deduplicate before counting. In rank zero
`Recovery.preimage` reuses this table; the descent multiplier need not kill the group.
-/

namespace Plane.KernelUnion

variable {G : Type*} [AddCommGroup G]

/-- No conditions on other indices or on extraneous entries. -/
def Complete (c : ℕ → Finset G) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ 16 → ∀ u : G, j • u = 0 → u ∈ c j

/-- `encard`, unlike `ncard` alone, excludes infinite torsion. Lagrange's theorem
is applied inside the torsion subgroup, not to the possibly infinite ambient group. -/
theorem order_bounds (h16 : (AddCommGroup.torsion G : Set G).encard ≤ 16)
    {u : G} (hu : u ∈ AddCommGroup.torsion G) : 0 < addOrderOf u ∧ addOrderOf u ≤ 16 := by
  obtain ⟨hfin, hcard⟩ := (Set.encard_le_coe_iff_finite_ncard_le
    (s := (AddCommGroup.torsion G : Set G)) (k := 16)).mp (by simpa using h16)
  rw [← Nat.card_coe_set_eq] at hcard
  exact ⟨addOrderOf_pos_iff.mpr ((AddCommGroup.mem_torsion G u).mp hu),
    ((AddCommGroup.torsion G).addOrderOf_le_card hfin hu).trans hcard⟩

private theorem torsion_of_killed {j : ℕ} (hj : 0 < j) {u : G} (hu : j • u = 0) :
    u ∈ AddCommGroup.torsion G := by
  rw [← Torsion.nsmul_mem_torsion_iff hj u, hu]
  exact (AddCommGroup.torsion G).zero_mem

variable [DecidableEq G] {c : ℕ → Finset G}

/-- Raw lists may repeat entries even within a single fibre. -/
theorem complete_of_lists (L : ℕ → List G)
    (h : ∀ j : ℕ, 0 < j → j ≤ 16 → ∀ u : G, j • u = 0 → u ∈ L j) :
    Complete (fun j ↦ (L j).toFinset) :=
  fun j hj hj' u hu ↦ List.mem_toFinset.mpr (h j hj hj' u hu)

/-- Only these sixteen candidate sets are queried. Recheck the actual equation. -/
def collect (c : ℕ → Finset G) : Finset G :=
  (Finset.Icc 1 16).biUnion fun j ↦ (c j).filter fun u ↦ j • u = 0

/-- Sound even for incomplete or noisy inputs, without the arithmetic bound. -/
theorem collect_subset_torsion (c : ℕ → Finset G) :
    (collect c : Set G) ⊆ (AddCommGroup.torsion G : Set G) := by
  intro u hu
  obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hu
  exact torsion_of_killed (Finset.mem_Icc.mp hj).1 (Finset.mem_filter.mp h).2

theorem card_collect_le_sixteen (c : ℕ → Finset G)
    (h16 : (AddCommGroup.torsion G : Set G).encard ≤ 16) : (collect c).card ≤ 16 := by
  have h := (Set.encard_le_encard (collect_subset_torsion c)).trans h16
  rw [← Set.ncard_coe_finset]
  exact ((Set.encard_le_coe_iff_finite_ncard_le (s := (collect c : Set G)) (k := 16)).mp
    (by simpa using h)).2

/-- Choose the actual order only in the proof, not in the computation. -/
theorem mem_collect_iff (h16 : (AddCommGroup.torsion G : Set G).encard ≤ 16)
    (hc : Complete c) (u : G) : u ∈ collect c ↔ u ∈ AddCommGroup.torsion G := by
  refine ⟨fun hu ↦ collect_subset_torsion c hu, fun hu ↦ ?_⟩
  obtain ⟨hpos, hle⟩ := order_bounds h16 hu
  have kill := addOrderOf_nsmul_eq_zero u
  exact Finset.mem_biUnion.mpr ⟨addOrderOf u, Finset.mem_Icc.mpr ⟨hpos, hle⟩,
    Finset.mem_filter.mpr ⟨hc _ hpos hle u kill, kill⟩⟩

theorem collect_eq_torsion (h16 : (AddCommGroup.torsion G : Set G).encard ≤ 16)
    (hc : Complete c) : (collect c : Set G) = (AddCommGroup.torsion G : Set G) :=
  Set.ext (mem_collect_iff h16 hc)

/-- Reuse the table for any multiplier, not just those used to construct it. -/
def kernelCard (s : Finset G) (m : ℕ) : ℕ := (s.filter fun u ↦ m • u = 0).card

private theorem kernelCard_of_cover (s : Finset G) (m : ℕ)
    (h : ∀ u : G, m • u = 0 → u ∈ s) : kernelCard s m = Nat.card (RankCover.killed G m) := by
  have he : (↑(s.filter fun u ↦ m • u = 0) : Set G) = (RankCover.killed G m : Set G) := by
    ext u
    change u ∈ s.filter (fun x ↦ m • x = 0) ↔ m • u = 0
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hu ↦ ⟨h u hu, hu⟩⟩
  unfold kernelCard
  rw [← Set.ncard_coe_finset, he]
  exact (Nat.card_coe_set_eq (RankCover.killed G m : Set G)).symm

/-- Supplies `GenusOneInput.Data.ht` at any rank for every positive `m`. -/
theorem kernelCard_eq (h16 : (AddCommGroup.torsion G : Set G).encard ≤ 16)
    (hc : Complete c) {m : ℕ} (hm : 0 < m) :
    kernelCard (collect c) m = Nat.card (RankCover.killed G m) :=
  kernelCard_of_cover _ _ fun u hu ↦ (mem_collect_iff h16 hc u).mpr (torsion_of_killed hm hu)

variable [AddGroup.FG G]

theorem collect_eq_univ_of_rank_zero (h16 : (AddCommGroup.torsion G : Set G).encard ≤ 16)
    (hc : Complete c) (hz : Module.finrank ℤ G = 0) : (collect c : Set G) = Set.univ := by
  let _ : Finite G := (RankFinite.rank_zero_iff_finite G).mp hz
  rw [collect_eq_torsion h16 hc]
  exact Set.eq_univ_of_forall fun u ↦
    (AddCommGroup.mem_torsion G u).mpr (isOfFinAddOrder_of_finite u)

/-- At rank zero this also covers `m = 0`, when the kernel is all of `G`. -/
theorem kernelCard_eq_of_rank_zero (h16 : (AddCommGroup.torsion G : Set G).encard ≤ 16)
    (hc : Complete c) (hz : Module.finrank ℤ G = 0) (m : ℕ) :
    kernelCard (collect c) m = Nat.card (RankCover.killed G m) := by
  apply kernelCard_of_cover
  intro u _
  exact Set.eq_univ_iff_forall.mp (collect_eq_univ_of_rank_zero h16 hc hz) u

/-- Use the *computed group order*, not the descent kernel size, as an annihilator.
The preimage constructor makes `Recovery.elements` return `s` without another scan. -/
private def fullRecovery (s : Finset G) (hs : (s : Set G) = Set.univ) :
    GenusOneInput.Recovery G := by
  have all : ∀ u : G, u ∈ s := Set.eq_univ_iff_forall.mp hs
  have hcard : s.card = Nat.card G := by rw [← Set.ncard_coe_finset, hs, Set.ncard_univ]
  exact .preimage s.card s (Finset.card_pos.mpr ⟨0, all 0⟩)
    (fun u ↦ by rw [hcard]; exact card_nsmul_eq_zero') (fun u _ ↦ all u)

/-- No order certificate or known exponent is required from the caller. -/
def recovery (c : ℕ → Finset G) (h16 : (AddCommGroup.torsion G : Set G).encard ≤ 16)
    (hc : Complete c) (hz : Module.finrank ℤ G = 0) : GenusOneInput.Recovery G :=
  fullRecovery (collect c) (collect_eq_univ_of_rank_zero h16 hc hz)

theorem recovery_elements (h16 : (AddCommGroup.torsion G : Set G).encard ≤ 16)
    (hc : Complete c) (hz : Module.finrank ℤ G = 0) (stream : ℕ → G)
    (hex : Function.Surjective stream) :
    letI : Finite G := (RankFinite.rank_zero_iff_finite G).mp hz
    ((recovery c h16 hc hz).elements stream hex).val = collect c := rfl

section Adapter

variable {G X : Type} [AddCommGroup G] [AddGroup.FG G] [AddAction G X]
  [DecidableEq G] [DecidableEq X] {f : Decision.Poly}

/-- One table supplies both `t` for the quotient scan and the zero-rank recovery.
All other inputs are exactly the orbit, rank, stream and witness data of `GenusOneInput`. -/
def branch (d : Smooth.Chart (Set.univ : Set X) (Delete.points f))
    (c : ℕ → Finset G) (h16 : (AddCommGroup.torsion G : Set G).encard ≤ 16) (hc : Complete c)
    (orbit : ∀ x : X, Function.Bijective fun u : G ↦ u +ᵥ x)
    (m r : ℕ) (stream : ℕ → G) (divs : G → Finset G) (φ : X → G) (fib : G → Finset X)
    (hm : 0 < m) (hr : r = Module.finrank ℤ G) (hex : Function.Surjective stream)
    (hd : ∀ y, (∃ u : G, m • u = y) → ∃ u ∈ divs y, m • u = y)
    (he : ∀ (u : G) (x : X), φ (u +ᵥ x) = φ x + m • u)
    (hf : ∀ a, (∃ x, φ x = a) → ∃ x ∈ fib a, φ x = a) : Decision.Branch f :=
  let s := collect c
  let D : GenusOneInput.Data G X :=
    ⟨orbit, m, r, kernelCard s m, stream, divs, φ, fib, hm, hr, kernelCard_eq h16 hc hm,
      hex, hd, he, hf⟩
  GenusOneInput.branch d D fun hz _ ↦
    fullRecovery s (collect_eq_univ_of_rank_zero h16 hc (hr.symm.trans hz))

end Adapter
end Plane.KernelUnion
