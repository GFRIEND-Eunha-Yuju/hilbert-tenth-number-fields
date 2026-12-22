import Mathlib.GroupTheory.Torsion
import Mathlib.Data.Set.Card

/-! # The torsion preimage in the one-query reduction

`G` models the rational Jacobian and `X` the possibly empty set of rational points.
Simple transitivity is stated at each point, without assuming `Nonempty X`.
The bound on rational torsion is an input, not a formalisation of Mazur's theorem.
-/

namespace Plane.Torsion

variable {G X : Type*} [AddCommGroup G]

/-- The inverse image of the torsion subgroup, including the fibre over zero. -/
def B (φ : X → G) : Set X := φ ⁻¹' (AddCommGroup.torsion G : Set G)

/-- A positive multiple is torsion exactly when the original element is torsion. -/
theorem nsmul_mem_torsion_iff {m : ℕ} (hm : 0 < m) (T : G) :
    m • T ∈ AddCommGroup.torsion G ↔ T ∈ AddCommGroup.torsion G := by
  rw [AddCommGroup.mem_torsion, AddCommGroup.mem_torsion]
  exact ⟨fun h => h.of_nsmul hm.ne', fun h => h.nsmul⟩

variable [AddAction G X] {φ : X → G} {m : ℕ}

/-- Translation from a point of `B` detects exactly the torsion translations. -/
theorem vadd_mem_B_iff (hm : 0 < m)
    (hφ : ∀ (T : G) (P : X), φ (T +ᵥ P) = φ P + m • T)
    {P₀ : X} (h₀ : P₀ ∈ B φ) (T : G) :
    T +ᵥ P₀ ∈ B φ ↔ T ∈ AddCommGroup.torsion G := by
  change φ P₀ ∈ AddCommGroup.torsion G at h₀
  change φ (T +ᵥ P₀) ∈ AddCommGroup.torsion G ↔ _
  rw [hφ, ← nsmul_mem_torsion_iff hm T]
  constructor
  · intro h
    simpa only [neg_add_cancel_left] using
      (AddCommGroup.torsion G).add_mem ((AddCommGroup.torsion G).neg_mem h₀) h
  · exact (AddCommGroup.torsion G).add_mem h₀

/-- The bijection with torsion is given by differences from `P₀`, not by `φ`. -/
noncomputable def equivTorsion (hm : 0 < m)
    (hφ : ∀ (T : G) (P : X), φ (T +ᵥ P) = φ P + m • T)
    (horbit : ∀ P : X, Function.Bijective fun T : G => T +ᵥ P)
    {P₀ : X} (h₀ : P₀ ∈ B φ) : ↥(B φ) ≃ ↥(AddCommGroup.torsion G) :=
  (Equiv.subtypeEquiv (p := fun T => T ∈ AddCommGroup.torsion G)
    (q := fun P => P ∈ B φ) (Equiv.ofBijective _ (horbit P₀))
    (fun T => (vadd_mem_B_iff hm hφ h₀ T).symm)).symm

/-- The inverse equivalence sends `T` to `P₀ + T` in right-action notation. -/
theorem equivTorsion_symm_apply (hm : 0 < m)
    (hφ : ∀ (T : G) (P : X), φ (T +ᵥ P) = φ P + m • T)
    (horbit : ∀ P : X, Function.Bijective fun T : G => T +ᵥ P)
    {P₀ : X} (h₀ : P₀ ∈ B φ) (T : AddCommGroup.torsion G) :
    ((equivTorsion hm hφ horbit h₀).symm T).val = T.val +ᵥ P₀ := rfl

/-- Exact cardinality in the nonempty case, with no finiteness assumption. -/
theorem encard_B_of_nonempty (hm : 0 < m)
    (hφ : ∀ (T : G) (P : X), φ (T +ᵥ P) = φ P + m • T)
    (horbit : ∀ P : X, Function.Bijective fun T : G => T +ᵥ P)
    (hne : (B φ).Nonempty) :
    (B φ).encard = (AddCommGroup.torsion G : Set G).encard := by
  obtain ⟨P₀, h₀⟩ := hne
  exact Set.encard_congr (equivTorsion hm hφ horbit h₀)

/-- `encard` counts infinite sets as infinity, so this bound also implies finiteness. -/
theorem encard_B_le_sixteen (hm : 0 < m)
    (hφ : ∀ (T : G) (P : X), φ (T +ᵥ P) = φ P + m • T)
    (horbit : ∀ P : X, Function.Bijective fun T : G => T +ᵥ P)
    (h16 : (AddCommGroup.torsion G : Set G).encard ≤ 16) :
    (B φ).encard ≤ 16 := by
  rcases (B φ).eq_empty_or_nonempty with h | h
  · simp [h]
  · rw [encard_B_of_nonempty hm hφ horbit h]
    exact h16

/-- A natural-number version with explicit finiteness, since `ncard` alone
assigns zero to an infinite set. -/
theorem finite_B_and_ncard_le_sixteen (hm : 0 < m)
    (hφ : ∀ (T : G) (P : X), φ (T +ᵥ P) = φ P + m • T)
    (horbit : ∀ P : X, Function.Bijective fun T : G => T +ᵥ P)
    (hfin : (AddCommGroup.torsion G : Set G).Finite)
    (h16 : (AddCommGroup.torsion G : Set G).ncard ≤ 16) :
    (B φ).Finite ∧ (B φ).ncard ≤ 16 := by
  rcases (B φ).eq_empty_or_nonempty with h | h
  · simp [h]
  · have he := encard_B_of_nonempty hm hφ horbit h
    refine ⟨Set.encard_lt_top_iff.mp (he.trans_lt hfin.encard_lt_top), ?_⟩
    unfold Set.ncard at h16 ⊢
    rw [he]
    exact h16

/-- A finite point set is entirely captured, even if empty. At each point the
orbit injection makes `G` finite. Equivariance and the torsion bound are unnecessary. -/
theorem B_eq_univ_of_finite [Finite X]
    (horbit : ∀ P : X, Function.Bijective fun T : G => T +ᵥ P) (φ : X → G) :
    B φ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro P
  let _ : Finite G := Finite.of_injective _ (horbit P).injective
  exact (AddCommGroup.mem_torsion G (φ P)).2 (isOfFinAddOrder_of_finite (φ P))

end Plane.Torsion
