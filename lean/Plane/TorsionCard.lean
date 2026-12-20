import Plane.Torsion
import Plane.BadCount

/-! # From the torsion preimage to the deletion budget

The table used by `BadCount.project` is constructed from `Torsion.B`. Only the
Jacobian torsion is assumed finite and bounded. No choice of a rational base point,
no injectivity of the projection and no disjointness of the tables are required.
-/

namespace Plane.TorsionCard

open Plane.Torsion Plane.BadCount

variable {G X : Type*} [AddCommGroup G] [AddAction G X] {m : ℕ} {φ : X → G}
variable (hm : 0 < m) (hφ : ∀ (T : G) (P : X), φ (T +ᵥ P) = φ P + m • T)
  (horbit : ∀ P : X, Function.Bijective fun T : G => T +ᵥ P)
  (hfin : (AddCommGroup.torsion G : Set G).Finite)

/-- Finiteness alone suffices to form the table, before applying the numerical bound. -/
theorem finite_preimage (hm : 0 < m)
    (hφ : ∀ (T : G) (P : X), φ (T +ᵥ P) = φ P + m • T)
    (horbit : ∀ P : X, Function.Bijective fun T : G => T +ᵥ P)
    (hfin : (AddCommGroup.torsion G : Set G).Finite) : (B φ).Finite := by
  rcases (B φ).eq_empty_or_nonempty with h | h
  · rw [h]
    exact Set.finite_empty
  · rw [← Set.encard_lt_top_iff, encard_B_of_nonempty hm hφ horbit h]
    exact hfin.encard_lt_top

/-- The actual finite table upstairs, without the exceptional points removed yet. -/
noncomputable def table := (finite_preimage hm hφ horbit hfin).toFinset

@[simp] theorem mem_table (P : X) :
    P ∈ table hm hφ horbit hfin ↔ φ P ∈ AddCommGroup.torsion G :=
  (finite_preimage hm hφ horbit hfin).mem_toFinset

/-- The table is empty or translation from any one of its entries identifies
it with the entire torsion subgroup. The map is not generally `φ`. -/
theorem table_empty_or_equiv :
    table hm hφ horbit hfin = ∅ ∨
    Nonempty (↥(table hm hφ horbit hfin) ≃ ↥(AddCommGroup.torsion G)) := by
  rcases (table hm hφ horbit hfin).eq_empty_or_nonempty with h | ⟨P, hP⟩
  · exact Or.inl h
  · have e : ↥(table hm hφ horbit hfin) ≃ ↥(B φ) :=
      Equiv.subtypeEquiv (Equiv.refl X) (fun Q => mem_table hm hφ horbit hfin Q)
    exact Or.inr ⟨e.trans (equivTorsion hm hφ horbit ((mem_table hm hφ horbit hfin P).mp hP))⟩

/-- This supplies the genus-one `h1` argument of `BadCount.totalDegree_prod_cut_le_of_model`. -/
theorem card_table_le_torsion :
    (table hm hφ horbit hfin).card ≤ (AddCommGroup.torsion G : Set G).ncard := by
  rcases table_empty_or_equiv hm hφ horbit hfin with h | he
  · simp [h]
  · obtain ⟨e⟩ := he
    rw [← Nat.card_coe_set_eq]
    exact le_of_eq (((Nat.card_coe_set_eq (↑(table hm hφ horbit hfin) : Set X)).trans
      (Set.ncard_coe_finset _)).symm.trans (Nat.card_congr e))

variable [DecidableEq X]

/-- Deletion of exceptional points and projection cannot increase the torsion budget. -/
theorem card_project_le_sixteen (E : Finset X) (push : X → ℚ × ℚ)
    (h16 : (AddCommGroup.torsion G : Set G).ncard ≤ 16) :
    (project (table hm hφ horbit hfin) E push).card ≤ 16 :=
  (card_project_le _ E push).trans ((card_table_le_torsion hm hφ horbit hfin).trans h16)

/-- The genus-one instance of the abscissa bound `hS` of `Plane.Query.integer_query`.
The singularity budget pays for the one-unit genus correction. -/
theorem card_abscissae_le_query (singular : Finset (ℚ × ℚ)) (E : Finset X)
    (push : X → ℚ × ℚ) (d : ℕ) (hs : singular.card + 1 ≤ Nat.choose (d - 1) 2)
    (h16 : (AddCommGroup.torsion G : Set G).ncard ≤ 16) :
    (abscissae singular (project (table hm hφ horbit hfin) E push)).card ≤
      Nat.choose (d - 1) 2 + 15 := by
  apply (card_abscissae_le _ _).trans
  have hp := card_project_le_sixteen hm hφ horbit hfin E push h16
  omega

end Plane.TorsionCard
