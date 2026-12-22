import HilbertTenth.RationalSelmer
import Mathlib.Algebra.Exact
import Mathlib.Algebra.Group.Shrink
import Mathlib.Data.Fintype.Shrink

/-!
# From a multiplication exact sequence to the Selmer rank search

Start with `G --[n]→ G --δ→ S --π→ X --[n]→ X`. The middle group may also
be cut down by pulling back a subgroup of `X` (e.g. a localization kernel).
Only the resulting finite groups need enumerations for the search. No arithmetic
construction of the long exact sequence or finiteness of a primary part is asserted.
-/

namespace HilbertTenth.SelmerExact

variable {G S X : Type*} [AddCommGroup G] [AddCommGroup S] [AddCommGroup X]
  {n p k : ℕ} {δ : G →+ S} {π : S →+ X}

/-- Exactness at the three interior terms, before taking a quotient or torsion. -/
structure Exact (n : ℕ) (δ : G →+ S) (π : S →+ X) : Prop where
  left : (nsmulAddMonoidHom (α := G) n).range = δ.ker
  middle : δ.range = π.ker
  right : π.range = (nsmulAddMonoidHom (α := X) n).ker

namespace Exact

theorem of_functionExact
    (hl : Function.Exact (nsmulAddMonoidHom (α := G) n) δ)
    (hm : Function.Exact δ π)
    (hr : Function.Exact π (nsmulAddMonoidHom (α := X) n)) : Exact n δ π :=
  ⟨(AddMonoidHom.exact_iff.mp hl).symm, (AddMonoidHom.exact_iff.mp hm).symm,
    (AddMonoidHom.exact_iff.mp hr).symm⟩

variable (h : Exact n δ π)

/-- The connecting map descends through the actual group of multiples. -/
def inclusion : G ⧸ (nsmulAddMonoidHom (α := G) n).range →+ S :=
  QuotientAddGroup.lift _ δ h.left.le

@[simp] theorem inclusion_mk (g : G) : h.inclusion (QuotientAddGroup.mk g) = δ g := rfl

theorem inclusion_injective : Function.Injective h.inclusion := by
  unfold inclusion
  rw [← AddMonoidHom.ker_eq_bot_iff, QuotientAddGroup.ker_lift, ← h.left,
    QuotientAddGroup.map_mk'_self]

theorem range_inclusion : h.inclusion.range = δ.range := by
  calc
    h.inclusion.range = (h.inclusion.comp (QuotientAddGroup.mk' _)).range := by
      rw [AddMonoidHom.range_comp, QuotientAddGroup.range_mk', ← AddMonoidHom.range_eq_map]
    _ = δ.range := rfl

/-- Restrict the target, not the source, of the second map. -/
def projection : S →+ (nsmulAddMonoidHom (α := X) n).ker :=
  π.codRestrict _ (fun s => h.right.le ⟨s, rfl⟩)

@[simp] theorem coe_projection (s : S) : (h.projection s : X) = π s := rfl

theorem projection_surjective : Function.Surjective h.projection := by
  intro x
  obtain ⟨s, hs⟩ := AddMonoidHom.mem_range.mp (h.right.ge x.property)
  exact ⟨s, Subtype.ext hs⟩

theorem range_eq_ker : h.inclusion.range = h.projection.ker := by
  rw [h.range_inclusion, h.middle, projection, AddMonoidHom.ker_codRestrict]

include h in
/-- This count does not require primality, finite generation or a splitting. -/
theorem finite_and_card_eq [Finite S] :
    Finite (G ⧸ (nsmulAddMonoidHom (α := G) n).range) ∧
    Finite (nsmulAddMonoidHom (α := X) n).ker ∧
    Nat.card S = Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) n).range) *
      Nat.card (nsmulAddMonoidHom (α := X) n).ker :=
  KummerCount.finite_and_card_eq h.inclusion h.projection h.inclusion_injective
    h.projection_surjective h.range_eq_ker

/-- `AtLevel` quantifies over small middle groups. Transport along a finite
indexing only in this proof, so the original `S` can live in any universe. -/
theorem atLevel [Finite S] (he : Exact (p ^ k) δ π) :
    SelmerRank.AtLevel G X p k (Nat.card S) := by
  let a : Shrink.{0} S ≃+ S := Shrink.addEquiv
  refine ⟨Shrink.{0} S, inferInstance, inferInstance, Nat.card_congr a.symm.toEquiv,
    a.symm.toAddMonoidHom.comp he.inclusion, he.projection.comp a.toAddMonoidHom,
    a.symm.injective.comp he.inclusion_injective, he.projection_surjective.comp a.surjective, ?_⟩
  ext y
  change (∃ q, a.symm (he.inclusion q) = y) ↔ a y ∈ he.projection.ker
  rw [← he.range_eq_ker, AddMonoidHom.mem_range]
  exact exists_congr fun _ => a.symm_apply_eq

include h in
/-- Pull the sequence back to any subgroup. For `A = loc.ker` the new middle
term is the kernel of `loc.comp π`; the ambient `S` need not be finite. -/
theorem comap (A : AddSubgroup X) :
    ∃ (d : G →+ A.comap π) (f : A.comap π →+ A), Exact n d f := by
  have hd (g : G) : δ g ∈ A.comap π := by
    have hz : π (δ g) = 0 := h.middle.le ⟨g, rfl⟩
    rw [AddSubgroup.mem_comap, hz]
    exact A.zero_mem
  let d := δ.codRestrict (A.comap π) hd
  let f := (π.restrict (A.comap π)).codRestrict A (fun s => s.property)
  refine ⟨d, f, ?_, ?_, ?_⟩
  · unfold d
    rw [AddMonoidHom.ker_codRestrict, h.left]
  · ext s
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, ← A.subtype_injective.eq_iff]
    change (∃ g, d g = s) ↔ (s : S) ∈ π.ker
    rw [← h.middle, AddMonoidHom.mem_range]
    exact exists_congr fun _ => (A.comap π).subtype_injective.eq_iff.symm
  · ext x
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← A.subtype_injective.eq_iff]
    change x ∈ f.range ↔ (x : X) ∈ (nsmulAddMonoidHom (α := X) n).ker
    rw [← h.right]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s.val, rfl⟩
    · rintro ⟨s, hs⟩
      exact ⟨⟨s, AddSubgroup.mem_comap.mpr (hs.symm ▸ x.property)⟩, Subtype.ext hs⟩

theorem atLevel_comap (he : Exact (p ^ k) δ π) (A : AddSubgroup X) [Finite (A.comap π)] :
    SelmerRank.AtLevel G A p k (Nat.card (A.comap π)) := by
  obtain ⟨_, _, ha⟩ := he.comap A
  exact ha.atLevel

/-- With a local condition, finiteness is required only for its kernel upstairs. -/
theorem atLevel_ker {L : Type*} [AddCommGroup L] (he : Exact (p ^ k) δ π)
    (loc : X →+ L) [hf : Finite (loc.comp π).ker] :
    SelmerRank.AtLevel G loc.ker p k (Nat.card (loc.comp π).ker) := by
  rw [← AddMonoidHom.comap_ker] at hf ⊢
  exact he.atLevel_comap loc.ker

end Exact

/-- At exponent zero the multiplier is one, so no arithmetic input is needed. -/
theorem atLevel_zero (G X : Type*) [AddCommGroup G] [AddCommGroup X] (p : ℕ) :
    SelmerRank.AtLevel G X p 0 1 := by
  have he : Exact (p ^ 0) (0 : G →+ Unit) (0 : Unit →+ X) := by
    apply Exact.of_functionExact
    · intro g
      exact iff_of_true rfl ⟨g, by simp⟩
    · intro u
      exact iff_of_true rfl ⟨0, Subsingleton.elim _ _⟩
    · intro x
      change (p ^ 0) • x = 0 ↔ ∃ _ : Unit, (0 : X) = x
      simp [eq_comm]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_unit] using he.atLevel

/-- Only positive prime powers are input levels. All the connecting maps
and the exactness proofs are in `Prop`, not part of the order computation. -/
def Family (G X : Type*) [AddCommGroup G] [AddCommGroup X]
    (M : Nat.Primes → ℕ+ → Type*) [∀ p k, AddCommGroup (M p k)] : Prop :=
  ∀ (p : Nat.Primes) (k : ℕ+), ∃ (d : G →+ M p k) (f : M p k →+ X),
    Exact (p.val ^ k.val) d f

/-- A fixed localization map gives the common right group and the varying
middle groups by kernels. Only the unrestricted exact sequences are needed. -/
theorem family_ker {L : Type*} [AddCommGroup L] (loc : X →+ L)
    {H : Nat.Primes → ℕ+ → Type*} [∀ p k, AddCommGroup (H p k)]
    (f : ∀ p k, H p k →+ X)
    (h : ∀ (p : Nat.Primes) (k : ℕ+), ∃ d : G →+ H p k, Exact (p.val ^ k.val) d (f p k)) :
    Family G loc.ker (fun p k => ↥(loc.comp (f p k)).ker) := by
  intro p k
  obtain ⟨_, he⟩ := h p k
  exact he.comap loc.ker

/-- Count the actual enumerated groups. The search ignores nonprime bases. -/
def orders (M : Nat.Primes → ℕ+ → Type*) [∀ p k, Fintype (M p k)] (p k : ℕ) : ℕ :=
  if hp : p.Prime then
    if hk : 0 < k then Fintype.card (M ⟨p, hp⟩ ⟨k, hk⟩) else 1
  else 1

theorem Family.atLevels {M : Nat.Primes → ℕ+ → Type*} [∀ p k, AddCommGroup (M p k)]
    [∀ p k, Fintype (M p k)] (h : Family G X M) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    SelmerRank.AtLevel G X p k (orders M p k) := by
  rw [orders, dif_pos hp]
  by_cases hk : 0 < k
  · rw [dif_pos hk, ← Nat.card_eq_fintype_card]
    obtain ⟨_, _, he⟩ := h ⟨p, hp⟩ ⟨k, hk⟩
    exact he.atLevel
  · rw [dif_neg hk, Nat.eq_zero_of_not_pos hk]
    exact atLevel_zero G X p

section Rational

open PrimaryTorsion

variable (W : WeierstrassCurve.Affine ℚ) (M : Nat.Primes → ℕ+ → Type*)
  [∀ p k, AddCommGroup (M p k)] [∀ p k, Fintype (M p k)] [AddGroup.FG W.Point]
  (h : Family W.Point X M) (hf : ∃ p : ℕ, p.Prime ∧ (primary X p).Finite)

include h in
/-- The bounded search does not need a finiteness hypothesis on a primary part. -/
theorem exists_stage_iff {r : ℕ} :
    (∃ s, RationalSelmer.stage W (orders M) s = some r) ↔
      r = Module.finrank ℤ W.Point ∧ ∃ p : ℕ, p.Prime ∧ (primary X p).Finite :=
  RationalSelmer.exists_stage_iff W (orders M) h.atLevels

/-- Total rank search on the point group from enumerations, not an order oracle. -/
def compute : ℕ := RationalSelmer.compute W (orders M) h.atLevels hf

theorem compute_eq : compute W M h hf = Module.finrank ℤ W.Point :=
  RationalSelmer.compute_eq W (orders M) h.atLevels hf

/-- Run the actual mod-two representative scan using these same counts. -/
def reps : Finset W.Point := (RationalSelmer.scan W (orders M) h.atLevels hf).reps

theorem reps_unique (y : W.Point) :
    ∃! a : W.Point, a ∈ reps W M h hf ∧ ∃ u : W.Point, 2 • u = y - a :=
  RationalSelmer.scan_unique W (orders M) h.atLevels hf y

end Rational

end HilbertTenth.SelmerExact
