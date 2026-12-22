import Plane.Cosets
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

/-! # Certifying an m-cover search from rank and rational m-torsion

For a finitely generated abelian group the expected number of classes is a theorem, not
an input. The quotient and a splitting of the torsion subgroup are used only in proofs.
The executable search inspects only the given representatives and their fibre tests.
-/

namespace Plane.RankCover

open Submodule

variable {G : Type*} [AddCommGroup G] {m r t : ℕ}

/-- The subgroup killed by `m`, not the full torsion subgroup. -/
abbrev killed (G : Type*) [AddCommGroup G] (m : ℕ) :=
  (nsmulAddMonoidHom (α := G) m).ker

private theorem range_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] (m : ℕ) :
    (nsmulAddMonoidHom (α := A × B) m).range =
      (nsmulAddMonoidHom (α := A) m).range.prod (nsmulAddMonoidHom (α := B) m).range := by
  ext ⟨a, b⟩
  rw [AddSubgroup.mem_prod, AddMonoidHom.mem_range, AddMonoidHom.mem_range,
    AddMonoidHom.mem_range]
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    exact ⟨⟨x, congrArg Prod.fst h⟩, ⟨y, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨(x, y), Prod.ext hx hy⟩

private theorem killed_card (G : Type*) [AddCommGroup G] (hm : 0 < m) :
    Nat.card (killed (torsion ℤ G) m) = Nat.card (killed G m) := by
  let i := (torsion ℤ G).subtype.toAddMonoidHom
  have hi : Function.Injective i := (torsion ℤ G).injective_subtype
  let f : killed (torsion ℤ G) m → killed G m := fun x ↦
    ⟨i x.val, show m • i x.val = 0 by
      rw [← map_nsmul, show m • x.val = 0 from x.property, map_zero]⟩
  apply Nat.card_congr (Equiv.ofBijective f _)
  constructor
  · intro _ _ h
    exact Subtype.ext (hi (congrArg (fun z : killed G m ↦ z.val) h))
  · intro x
    have hx : m • x.val = 0 := x.property
    have ht : x.val ∈ torsion ℤ G := by
      refine ⟨⟨(m : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hm.ne')⟩, ?_⟩
      change (m : ℤ) • x.val = 0
      simp [hx]
    let y : torsion ℤ G := ⟨x.val, ht⟩
    have hy : m • y = 0 := hi (by rw [map_nsmul, map_zero]; exact hx)
    exact ⟨⟨y, hy⟩, rfl⟩

variable [AddGroup.FG G]

/-- Compute the index by splitting off torsion *inside the proof* only. -/
theorem index_eq (G : Type*) [AddCommGroup G] [AddGroup.FG G] (hm : 0 < m) :
    (nsmulAddMonoidHom (α := G) m).range.index =
      m ^ Module.finrank ℤ G * Nat.card (killed G m) := by
  let : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let T := torsion ℤ G
  let : Finite T := Module.finite_of_fg_torsion T torsion_isTorsion
  letI : Module.Finite ℤ (G ⧸ T) := Module.Finite.quotient ℤ T
  letI : Module.IsTorsionFree ℤ (G ⧸ T) :=
    QuotientTorsion.instIsTorsionFree (R := ℤ) (M := G)
  have hrank : Module.finrank ℤ (G ⧸ T) = Module.finrank ℤ G :=
    congrArg Cardinal.toNat (rank_quotient_eq_of_le_torsion (show T ≤ torsion ℤ G from le_rfl))
  obtain ⟨s, hs⟩ := Module.projective_lifting_property T.mkQ LinearMap.id T.mkQ_surjective
  let e : (T × (G ⧸ T)) ≃+ G :=
    (lequivProdOfRightSplitExact T.injective_subtype
      (by rw [range_subtype, ker_mkQ]) hs).toAddEquiv
  have hi := AddSubgroup.index_map_equiv (nsmulAddMonoidHom (α := T × (G ⧸ T)) m).range e
  rw [AddEquiv.map_range_nsmulAddMonoidHom, range_prod, AddSubgroup.index_prod,
    AddSubgroup.index_range (f := nsmulAddMonoidHom (α := T) m),
    AddSubgroup.index_range_nsmul (G ⧸ T), hrank] at hi
  exact hi.trans ((congrArg (· * m ^ Module.finrank ℤ G) (killed_card G hm)).trans
    (Nat.mul_comm _ _))

/-- No two distinct members differ by an `m`-multiple. -/
def Separated (m : ℕ) (R : Finset G) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ¬ ∃ u : G, a = b + m • u

variable {R : Finset G}

/-- The cardinality and separation certificates imply coverage of the actual quotient.
No equality test on the quotient is needed by the program. -/
theorem representatives (hm : 0 < m) (hr : r = Module.finrank ℤ G)
    (ht : t = Nat.card (killed G m)) (hsep : Separated m R) (hsize : R.card = m ^ r * t) :
    ∀ y : G, ∃ a ∈ R, ∃ u : G, y = a + m • u := by
  classical
  let H := (nsmulAddMonoidHom (α := G) m).range
  let q := QuotientAddGroup.mk' H
  let : H.FiniteIndex := AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg G hm.ne'
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hk : ∀ y a, q y = q a → ∃ u : G, y = a + m • u := by
    intro y a h
    obtain ⟨z, hz, he⟩ := (QuotientAddGroup.mk'_eq_mk' H).mp h.symm
    obtain ⟨u, rfl⟩ := AddMonoidHom.mem_range.mp hz
    exact ⟨u, he.symm⟩
  have hi : Set.InjOn q (↑R : Set G) := by
    intro a ha b hb hab
    exact by_contra fun h ↦ hsep a ha b hb h (hk a b hab)
  apply Cosets.representatives _ hk
  apply (Cosets.count_eq_iff_covers q R).mp
  rw [Cosets.count, Finset.card_image_iff.mpr hi, hsize, hr, ht, ← index_eq G hm,
    AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]

variable {X : Type*} [AddAction G X] {f : X → G}

/-- This works even when the rational torsor has no points. -/
theorem nonempty_iff_fibre (hm : 0 < m) (hr : r = Module.finrank ℤ G)
    (ht : t = Nat.card (killed G m)) (hsep : Separated m R) (hsize : R.card = m ^ r * t)
    (hequiv : ∀ (u : G) (x : X), f (u +ᵥ x) = f x + m • u) :
    Nonempty X ↔ ∃ a ∈ R, ∃ x : X, f x = a :=
  Descent.nonempty_iff_rep_fibre (representatives hm hr ht hsep hsize) hequiv

/-- Direct adapter for certified, representative-dependent fibre decisions. -/
def decideNonempty (hm : 0 < m) (hr : r = Module.finrank ℤ G)
    (ht : t = Nat.card (killed G m)) (hsep : Separated m R) (hsize : R.card = m ^ r * t)
    (hequiv : ∀ (u : G) (x : X), f (u +ᵥ x) = f x + m • u)
    (test : ∀ a ∈ R, Decidable (∃ x : X, f x = a)) : Decidable (Nonempty X) :=
  Descent.decideNonemptyOfRepFibres (representatives hm hr ht hsep hsize) hequiv test

/-- Run a Boolean tester only on representatives. No quotient operations at runtime. -/
def run (R : Finset G) (test : ∀ a ∈ R, Bool) : Bool :=
  decide (∃ a ∈ R.attach, test a.val a.property = true)

theorem run_eq_true_iff (hm : 0 < m) (hr : r = Module.finrank ℤ G)
    (ht : t = Nat.card (killed G m)) (hsep : Separated m R) (hsize : R.card = m ^ r * t)
    (hequiv : ∀ (u : G) (x : X), f (u +ᵥ x) = f x + m • u)
    (test : ∀ a ∈ R, Bool)
    (spec : ∀ a (ha : a ∈ R), test a ha = true ↔ ∃ x : X, f x = a) :
    run R test = true ↔ Nonempty X := by
  rw [run, decide_eq_true_eq, nonempty_iff_fibre hm hr ht hsep hsize hequiv]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨a.val, a.property, (spec _ _).mp ha⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨a, ha⟩, Finset.mem_attach _ _, (spec a ha).mpr h⟩

/-- Finite candidate sets may contain false positives: recheck the equation. -/
def runCandidates [DecidableEq G] (R : Finset G) (f : X → G)
    (candidates : ∀ a ∈ R, Finset X) : Bool :=
  run R fun a ha ↦ decide (∃ x ∈ candidates a ha, f x = a)

/-- A complete finite search region for each representative suffices. Mere propositional
finiteness of the fibres would not provide such an enumeration. -/
theorem runCandidates_eq_true_iff [DecidableEq G] (hm : 0 < m)
    (hr : r = Module.finrank ℤ G) (ht : t = Nat.card (killed G m))
    (hsep : Separated m R) (hsize : R.card = m ^ r * t)
    (hequiv : ∀ (u : G) (x : X), f (u +ᵥ x) = f x + m • u)
    (candidates : ∀ a ∈ R, Finset X)
    (complete : ∀ a (ha : a ∈ R) (x : X), f x = a → x ∈ candidates a ha) :
    runCandidates R f candidates = true ↔ Nonempty X := by
  apply run_eq_true_iff hm hr ht hsep hsize hequiv
  intro a ha
  rw [decide_eq_true_eq]
  exact ⟨fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, complete a ha x hx, hx⟩⟩

end Plane.RankCover
