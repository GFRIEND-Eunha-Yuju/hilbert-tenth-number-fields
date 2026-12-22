import Mathlib.Algebra.AddTorsor.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Action.Basic
import Mathlib.Data.Fintype.Card

/-! # The pointwise algebra of the unpointed Picard map

`X` models geometric points of a torsor under the given abelian group `G`.
`AddTorsor` makes `X` nonempty, but neither a chosen origin nor a Galois-fixed
point is required. The fixed locus may be empty. This file does not construct a
Jacobian, a Picard scheme, or the descent of a morphism of schemes.
-/

namespace Plane.TorsorMap

variable {I G X : Type*} [Fintype I] [AddCommGroup G] [AddTorsor G X]

/-- Sum the displacements from the terms of `D`, counting repetitions. -/
def phi (D : I → X) (P : X) : G := ∑ i, (P -ᵥ D i)

/-- Translating the argument adds one copy of `t` per index. -/
theorem phi_vadd (D : I → X) (t : G) (P : X) :
    phi D (t +ᵥ P) = phi D P + Fintype.card I • t := by
  simp only [phi, vadd_vsub_assoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
  exact add_comm _ _

/-- Expansion in the coordinates of any auxiliary geometric point `B`. -/
theorem phi_eq_basepoint (D : I → X) (P B : X) :
    phi D P = Fintype.card I • (P -ᵥ B) - ∑ i, (D i -ᵥ B) := by
  calc
    phi D P = ∑ i, ((P -ᵥ B) - (D i -ᵥ B)) := by
      simp only [phi, vsub_sub_vsub_cancel_right]
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]

/-- The expansion is independent of the origin, even if neither origin is fixed. -/
theorem basepoint_independent (D : I → X) (P B B' : X) :
    Fintype.card I • (P -ᵥ B) - (∑ i, (D i -ᵥ B)) =
      Fintype.card I • (P -ᵥ B') - ∑ i, (D i -ᵥ B') :=
  (phi_eq_basepoint D P B).symm.trans (phi_eq_basepoint D P B')

/-- The value at `B` is generally not zero. -/
theorem phi_at_basepoint (D : I → X) (B : X) :
    phi D B = -∑ i, (D i -ᵥ B) := by
  rw [phi_eq_basepoint D B B, vsub_self, nsmul_zero, zero_sub]

/-- The base value and translation test in the morphism search determine the function. -/
theorem phi_unique (D : I → X) (B : X) {f : X → G}
    (hB : f B = -∑ i, (D i -ᵥ B))
    (h : ∀ (t : G) (P : X), f (t +ᵥ P) = f P + Fintype.card I • t) :
    f = phi D := by
  funext P
  have hP := h (P -ᵥ B) B
  rw [vsub_vadd, hB, ← phi_at_basepoint D B, ← phi_vadd, vsub_vadd] at hP
  exact hP

/-- Reindexing the family changes neither multiplicities nor the map. -/
theorem phi_reindex {J : Type*} [Fintype J] (D : I → X) (e : J ≃ I) (P : X) :
    phi (D ∘ e) P = phi D P :=
  Equiv.sum_comp e (fun i => P -ᵥ D i)

/-- Transport along a compatible pair of maps on the group and the torsor.
Compatibility with differences follows from compatibility with translations. -/
theorem map_phi {H Y : Type*} [AddCommGroup H] [AddTorsor H Y]
    (D : I → X) (a : G →+ H) (s : X → Y)
    (hs : ∀ (t : G) (P : X), s (t +ᵥ P) = a t +ᵥ s P) (P : X) :
    phi (s ∘ D) (s P) = a (phi D P) := by
  unfold phi
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply vadd_right_cancel (s (D i))
  rw [Function.comp_apply, vsub_vadd, ← hs, vsub_vadd]

section Galois

variable {Γ : Type*} [Group Γ] [MulAction Γ X] [DistribMulAction Γ G]

/-- A Galois element need only permute the family, not fix its individual terms. -/
theorem phi_smul_of_perm (D : I → X) (σ : Γ) (e : Equiv.Perm I)
    (hσ : ∀ (t : G) (P : X), σ • (t +ᵥ P) = (σ • t) +ᵥ (σ • P))
    (hD : ∀ i, σ • D i = D (e i)) (P : X) :
    phi D (σ • P) = σ • phi D P := by
  have h := map_phi D (DistribMulAction.toAddEquiv G σ).toAddMonoidHom
    (fun Q => σ • Q) hσ P
  have he : (fun Q : X => σ • Q) ∘ D = D ∘ e := funext hD
  rw [he, phi_reindex] at h
  exact h

/-- If the indices carry the action, their permutations are supplied by `MulAction`. -/
theorem phi_smul [MulAction Γ I] (D : I → X)
    (hact : ∀ (σ : Γ) (t : G) (P : X), σ • (t +ᵥ P) = (σ • t) +ᵥ (σ • P))
    (hD : ∀ (σ : Γ) (i : I), σ • D i = D (σ • i)) (σ : Γ) (P : X) :
    phi D (σ • P) = σ • phi D P :=
  phi_smul_of_perm D σ (MulAction.toPerm σ) (hact σ) (hD σ) P

/-- The image of a fixed point is fixed. No action on the indices needs to be chosen. -/
theorem phi_fixed (D : I → X)
    (hact : ∀ (σ : Γ) (t : G) (P : X), σ • (t +ᵥ P) = (σ • t) +ᵥ (σ • P))
    (hD : ∀ σ : Γ, ∃ e : Equiv.Perm I, ∀ i, σ • D i = D (e i))
    {P : X} (hP : ∀ σ : Γ, σ • P = P) : ∀ σ : Γ, σ • phi D P = phi D P := by
  intro σ
  obtain ⟨e, he⟩ := hD σ
  rw [← phi_smul_of_perm D σ e (hact σ) he P, hP σ]

end Galois

end Plane.TorsorMap
