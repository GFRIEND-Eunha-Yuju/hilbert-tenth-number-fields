import HilbertTenth.PrimaryTorsion
import Mathlib.GroupTheory.PGroup

/-!
# Orders of finite primary torsion levels

Only the kernel of multiplication by `p ^ k` needs to be finite, not the ambient group.
-/

namespace HilbertTenth.PrimaryTorsion

variable (G : Type*) [AddCommGroup G] (p k : ℕ)

/-- The subgroup killed by `p ^ k`, with the same carrier as `level G p k`. -/
def killed : AddSubgroup G :=
  (nsmulAddMonoidHom (α := G) (p ^ k)).ker

theorem coe_killed : (killed G p k : Set G) = level G p k := rfl

/-- A single exponent `k` witnesses the defining condition for every element. -/
theorem killed_isPGroup : IsPGroup p (Multiplicative (killed G p k)) := by
  intro x
  refine ⟨k, Multiplicative.toAdd.injective ?_⟩
  rw [toAdd_pow, toAdd_one]
  apply Subtype.ext
  exact x.toAdd.property

variable {G p k}

/-- A finite level has prime-power order, including order one at level zero. -/
theorem level_ncard_eq_pow (hp : p.Prime) (hfin : (level G p k).Finite) :
    ∃ i : ℕ, (level G p k).ncard = p ^ i := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Finite (Multiplicative (killed G p k)) := hfin.to_subtype
  change ∃ i : ℕ, Nat.card (Multiplicative (killed G p k)) = p ^ i
  exact IsPGroup.iff_card.mp (killed_isPGroup G p k)

end HilbertTenth.PrimaryTorsion
