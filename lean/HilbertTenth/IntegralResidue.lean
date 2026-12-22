import HilbertTenth.Foundations
import HilbertTenth.IntegralConductor
import HilbertTenth.JointResidue

/-!
# Effective membership from an integral conductor

The executable inputs are reduction into an enumerated finite ring with decidable
equality, and a finite set of generators. No membership test on the ambient ring
or subring is needed. The equality of kernels certifies the representation; it
is not used at runtime. In particular `Finite` alone is not an effective model.
-/

namespace HilbertTenth.IntegralResidue

variable {D R : Type*} [CommRing D] [Ring R]

/-- A concrete quotient model yields a reduction map. Alternatively, an independent
executable reduction can be supplied directly to `check` and certified by its kernel. -/
def reduce {a : D} (e : (D ⧸ Ideal.span {a}) ≃+* R) : D →+* R :=
  e.toRingHom.comp (Ideal.Quotient.mk _)

theorem ker_reduce {a : D} (e : (D ⧸ Ideal.span {a}) ≃+* R) :
    RingHom.ker (reduce e) = Ideal.span {a} := by
  ext x
  rw [RingHom.mem_ker]
  change e (Ideal.Quotient.mk (Ideal.span {a}) x) = 0 ↔ _
  rw [← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

variable [Fintype R] [DecidableEq R]

/-- Compute the image table once, then reduce each input and look up its residue. -/
def check (q : D →+* R) (generators : Finset D) : D → Bool :=
  let table := JointResidue.imageTable q generators
  JointResidue.check q (fun r ↦ decide (r ∈ table))

/-- Any actual principal modulus inside `A` works. Surjectivity onto the entire
coding ring is unnecessary: a faithful copy of the quotient suffices. -/
theorem check_correct_of_mul (A : FiniteGeneratedSubring D) {a : D}
    (ha : ∀ y : D, a * y ∈ A.carrier) (q : D →+* R) (hq : RingHom.ker q = Ideal.span {a})
    (x : D) : check q A.generators x = true ↔ x ∈ A.carrier := by
  have hker : (RingHom.ker q : Set D) ⊆ A.carrier := by
    rw [hq, ← IntegralConductor.le_conductor_iff, Ideal.span_le, Set.singleton_subset_iff]
    exact ha
  refine JointResidue.check_correct A.carrier q hker
    (fun r ↦ decide (r ∈ JointResidue.imageTable q A.generators)) ?_ x
  intro r
  rw [decide_eq_true_eq]
  change r ∈ (JointResidue.imageTable q A.generators : Set R) ↔ _
  rw [JointResidue.imageTable_eq_map A.carrier q A.generators A.generated, SetLike.mem_coe]

/-- Specialize to the uniform positive multiplier furnished by `IntegralConductor`.
Its positivity is needed for finiteness, not for this test given a finite model. -/
theorem check_correct (A : FiniteGeneratedSubring D) {c : ℕ}
    (hc : ∀ y : D, c • y ∈ A.carrier) (q : D →+* R)
    (hq : RingHom.ker q = Ideal.span {(c : D)}) (x : D) :
    check q A.generators x = true ↔ x ∈ A.carrier :=
  check_correct_of_mul A (a := (c : D))
    ((IntegralConductor.natCast_mem_conductor_iff A.carrier c).mpr hc) q hq x

/-- The finite presentation can be given directly as a ring equivalence from `D/cD`. -/
theorem check_equiv_correct (A : FiniteGeneratedSubring D) {c : ℕ}
    (hc : ∀ y : D, c • y ∈ A.carrier) (e : (D ⧸ Ideal.span {(c : D)}) ≃+* R) (x : D) :
    check (reduce e) A.generators x = true ↔ x ∈ A.carrier :=
  check_correct A hc (reduce e) (ker_reduce e) x

/-- A local decision procedure, without installing an instance on all subrings. -/
def decidableMem (A : FiniteGeneratedSubring D) {c : ℕ} (hc : ∀ y : D, c • y ∈ A.carrier)
    (q : D →+* R) (hq : RingHom.ker q = Ideal.span {(c : D)}) (x : D) : Decidable (x ∈ A.carrier) :=
  decidable_of_iff (check q A.generators x = true) (check_correct A hc q hq x)

end HilbertTenth.IntegralResidue
