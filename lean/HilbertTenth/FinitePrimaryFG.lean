import HilbertTenth.PrimaryTorsion
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Finiteness of primary torsion in a finitely generated abelian group

For positive `p`, every `p ^ j` is nonzero, so the entire union lies in the finite
integer torsion submodule. No primality assumption on `p` is needed.
-/

namespace HilbertTenth.PrimaryTorsion

variable (G : Type*) [AddCommGroup G] [AddGroup.FG G] {p : ℕ}

/-- The union of all `p`-power kernels is finite for any positive base. -/
theorem primary_finite_of_fg (hp : 0 < p) : (primary G p).Finite := by
  letI : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have hT : (Submodule.torsion ℤ G : Set G).Finite :=
    Set.finite_coe_iff.mp (Module.finite_of_fg_torsion (Submodule.torsion ℤ G)
      Submodule.torsion_isTorsion)
  apply hT.subset
  intro x hx
  obtain ⟨j, hj⟩ := (mem_primary G p).mp hx
  exact ⟨⟨(p ^ j : ℕ), mem_nonZeroDivisors_of_ne_zero
    (Int.natCast_ne_zero.mpr (pow_ne_zero j hp.ne'))⟩, (natCast_zsmul _ _).trans hj⟩

/-- Each level is finite, including the initial kernel at `j = 0`. -/
theorem level_finite_of_fg (hp : 0 < p) (j : ℕ) : (level G p j).Finite :=
  level_finite (primary_finite_of_fg G hp) j

end HilbertTenth.PrimaryTorsion
