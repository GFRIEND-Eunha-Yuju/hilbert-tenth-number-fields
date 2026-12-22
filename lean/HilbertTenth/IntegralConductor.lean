import HilbertTenth.Foundations
import HilbertTenth.JointResidue
import HilbertTenth.ResidueSaturation
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Integral conductors and finite residue lifts

For an order `A` in a ring `D` finite over `ℤ`, pointwise clearing makes the
**additive** quotient by `A` torsion. Its cardinality is a uniform denominator.
The resulting principal ideal is inside the conductor, not necessarily equal to it.
The uniform bound requires neither ring generation nor a domain. Characteristic zero
is used only to certify that the positive integer gives a nonzero ring element.

The existence of finite lifts is mathematical, not an algorithm for finding them.
With an enumerated quotient and representatives, `generatedLifts` uses
`ResidueSaturation` on the given generators. Correctness of the pair test
uses `JointResidue`, not an oracle for membership in `A`.
-/

namespace HilbertTenth.IntegralConductor

/-- A finitely generated abelian group modulo a subgroup meeting a positive
multiple of every element has finite quotient. -/
theorem finite_addQuotient_of_pointwise {G : Type*} [AddCommGroup G] [Module.Finite ℤ G]
    (H : AddSubgroup G) (h : ∀ x : G, ∃ m : ℕ, 0 < m ∧ m • x ∈ H) :
    Finite (G ⧸ H) := by
  letI : AddGroup.FG G := Module.Finite.iff_addGroup_fg.mp inferInstance
  apply AddCommGroup.finite_of_fg_torsion
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H y
  obtain ⟨m, hm, hx⟩ := h x
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, ?_⟩
  rw [← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr hx

variable {D : Type*} [CommRing D]

/-- The additive index itself works, including index one for the full ring. -/
theorem exists_uniform_denominator [Module.Finite ℤ D] (A : Subring D)
    (clear : ∀ x : D, ∃ m : ℕ, 0 < m ∧ m • x ∈ A) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : D, d • x ∈ A := by
  haveI : Finite (D ⧸ A.toAddSubgroup) := finite_addQuotient_of_pointwise A.toAddSubgroup clear
  exact ⟨A.toAddSubgroup.index, Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite,
    A.toAddSubgroup.nsmul_index_mem⟩

/-- The largest `D`-ideal contained in the subring, without a monogenicity assumption. -/
def conductor (A : Subring D) : Ideal D where
  carrier := {a | ∀ x : D, a * x ∈ A}
  zero_mem' x := by simp
  add_mem' ha hb x := by rw [add_mul]; exact A.add_mem (ha x) (hb x)
  smul_mem' r a ha x := by simpa only [smul_eq_mul, mul_assoc, mul_left_comm] using ha (r * x)

theorem conductor_subset (A : Subring D) : (conductor A : Set D) ⊆ A := by
  intro a ha
  simpa only [mul_one] using ha 1

theorem le_conductor_iff (I : Ideal D) (A : Subring D) :
    I ≤ conductor A ↔ (I : Set D) ⊆ A := by
  refine ⟨fun h _ hx ↦ conductor_subset A (h hx), ?_⟩
  exact fun h _ ha x ↦ h (I.mul_mem_right x ha)

theorem natCast_mem_conductor_iff (A : Subring D) (d : ℕ) :
    (d : D) ∈ conductor A ↔ ∀ x : D, d • x ∈ A := by
  change (∀ x : D, (d : D) * x ∈ A) ↔ _
  simp only [nsmul_eq_mul]

/-- Any ideal containing a positive integer has finite quotient, even if `D`
has zero divisors. -/
theorem finite_quotient_of_natCast_mem [Module.Finite ℤ D] (I : Ideal D)
    {d : ℕ} (hd : 0 < d) (hI : (d : D) ∈ I) : Finite (D ⧸ I) := by
  apply finite_addQuotient_of_pointwise I.toAddSubgroup
  intro x
  exact ⟨d, hd, by rw [nsmul_eq_mul]; exact I.mul_mem_right x hI⟩

/-- Contract a nonzero ideal of a domain integral over `ℤ`. Taking an absolute
value makes the integer positive. Its cast need not be nonzero in positive characteristic. -/
theorem exists_natCast_mem_of_ne_bot [IsDomain D] [Algebra.IsIntegral ℤ D]
    (I : Ideal D) (hI : I ≠ ⊥) : ∃ d : ℕ, 0 < d ∧ (d : D) ∈ I := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.under_ne_bot ℤ hI)
  refine ⟨z.natAbs, Int.natAbs_pos.mpr hz0, ?_⟩
  have hm := (Ideal.mem_under ℤ I).mp hz
  rcases Int.natAbs_eq z with h | h <;> rw [h] at hm
  · simpa using hm
  · simpa using I.neg_mem hm

/-- In a domain finite over `ℤ`, any nonzero ideal can be used as a finite
modulus. No choice of basis or freeness hypothesis is required. -/
theorem finite_quotient_of_ne_bot [IsDomain D] [Module.Finite ℤ D]
    (I : Ideal D) (hI : I ≠ ⊥) : Finite (D ⧸ I) := by
  obtain ⟨d, hd, h⟩ := exists_natCast_mem_of_ne_bot I hI
  exact finite_quotient_of_natCast_mem I hd h

/-- A nonzero principal modulus for the residue test, with the same `d` in all
four conclusions. This does not identify `dD` with the full conductor. -/
theorem exists_principal_conductor [Module.Finite ℤ D] [CharZero D] (A : Subring D)
    (clear : ∀ x : D, ∃ m : ℕ, 0 < m ∧ m • x ∈ A) :
    ∃ d : ℕ, 0 < d ∧ (∀ x : D, d • x ∈ A) ∧ Ideal.span {(d : D)} ≠ ⊥ ∧
      (Ideal.span {(d : D)} : Set D) ⊆ A ∧ Finite (D ⧸ Ideal.span {(d : D)}) := by
  obtain ⟨d, hd, h⟩ := exists_uniform_denominator A clear
  refine ⟨d, hd, h, ?_, ?_, finite_quotient_of_natCast_mem _ hd (Ideal.mem_span_singleton_self _)⟩
  · exact mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hd.ne')
  · rw [← le_conductor_iff, Ideal.span_le, Set.singleton_subset_iff]
    exact (natCast_mem_conductor_iff A d).mpr h

theorem conductor_ne_bot [Module.Finite ℤ D] [CharZero D] (A : Subring D)
    (clear : ∀ x : D, ∃ m : ℕ, 0 < m ∧ m • x ∈ A) : conductor A ≠ ⊥ := by
  obtain ⟨d, hd, h⟩ := exists_uniform_denominator A clear
  have hmem := (natCast_mem_conductor_iff A d).mpr h
  intro hbot
  rw [hbot, Ideal.mem_bot] at hmem
  exact Nat.cast_ne_zero.mpr hd.ne' hmem

theorem finite_quotient_conductor [Module.Finite ℤ D] (A : Subring D)
    (clear : ∀ x : D, ∃ m : ℕ, 0 < m ∧ m • x ∈ A) : Finite (D ⧸ conductor A) := by
  obtain ⟨d, hd, h⟩ := exists_uniform_denominator A clear
  exact finite_quotient_of_natCast_mem _ hd ((natCast_mem_conductor_iff A d).mpr h)

/-! ## Finite lifts and coordinate filtering -/

/-- One lift in `A` per represented residue, without any decidability assumptions. -/
theorem exists_residue_lifts (A : Subring D) (I : Ideal D) [Finite (D ⧸ I)] :
    ∃ s : Finset D, (s : Set D) ⊆ A ∧ Set.InjOn (Ideal.Quotient.mk I) (s : Set D) ∧
      Ideal.Quotient.mk I '' (s : Set D) = (A.map (Ideal.Quotient.mk I) : Set (D ⧸ I)) := by
  obtain ⟨t, ht, hi, he⟩ :=
    (Set.surjOn_image (Ideal.Quotient.mk I) (A : Set D)).exists_subset_injOn_image_eq
  have hf : t.Finite := Set.Finite.of_finite_image (Set.toFinite _) hi
  refine ⟨hf.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset, Subring.coe_map]
  exact ⟨ht, hi, he⟩

/-- Given representatives, lift a computed residue table without testing equality in `X`. -/
def liftTable {X R : Type*} (q : X → R) (rep : R → X) (hrep : Function.RightInverse rep q)
    (table : Finset R) : Finset X :=
  table.map ⟨rep, hrep.injective⟩

/-- Compose with the image-table equality from `JointResidue` or `ResidueSaturation`. -/
theorem image_liftTable {X R : Type*} (q : X → R) (rep : R → X)
    (hrep : Function.RightInverse rep q) (table : Finset R) :
    q '' (liftTable q rep hrep table : Set X) = (table : Set R) := by
  rw [liftTable, Finset.coe_map, Set.image_image]
  change (fun y ↦ q (rep y)) '' (table : Set R) = _
  simp only [hrep _, Set.image_id']

section Generated

variable {S : Type*} [Ring S] [Fintype S] [DecidableEq S]

/-- Lift the residues generated by `A` using a supplied section of reduction. -/
def generatedLifts (A : FiniteGeneratedSubring D) (q : D →+* S)
    (rep : S → D) (hrep : Function.RightInverse rep q) : Finset D :=
  liftTable q rep hrep (ResidueSaturation.saturate (A.generators.image q))

theorem image_generatedLifts (A : FiniteGeneratedSubring D) (q : D →+* S)
    (rep : S → D) (hrep : Function.RightInverse rep q) :
    q '' (generatedLifts A q rep hrep : Set D) = (A.carrier.map q : Set S) := by
  rw [generatedLifts, image_liftTable]
  ext r
  change r ∈ ResidueSaturation.saturate (A.generators.image q) ↔ r ∈ A.carrier.map q
  rw [ResidueSaturation.mem_saturate_image, Subring.mem_map, A.generated]

end Generated

/-- Compute the table once for both coordinates. Only codes need decidable equality. -/
def checkPair {X R : Type*} [DecidableEq R] (code : X → R) (lifts : Finset X) : X × X → Bool :=
  let table := lifts.image code
  fun p ↦ decide (code p.1 ∈ table ∧ code p.2 ∈ table)

variable {R : Type*} [DecidableEq R]

/-- Codes may use any effective representation of residues. For the quotient itself
use `code := Ideal.Quotient.mk I` and `hcode := fun _ _ ↦ Iff.rfl`. -/
theorem checkPair_correct (A : Subring D) (I : Ideal D) (hI : (I : Set D) ⊆ A)
    (code : D → R) (hcode : ∀ x y, code x = code y ↔ Ideal.Quotient.mk I x = Ideal.Quotient.mk I y)
    (lifts : Finset D)
    (hlifts : Ideal.Quotient.mk I '' (lifts : Set D) = (A.map (Ideal.Quotient.mk I) : Set (D ⧸ I)))
    (p : D × D) : checkPair code lifts p = true ↔ p.1 ∈ A ∧ p.2 ∈ A := by
  simp only [checkPair, decide_eq_true_eq, Finset.mem_image, hcode]
  let q := Ideal.Quotient.mk I
  change (q p.1 ∈ q '' (lifts : Set D) ∧ q p.2 ∈ q '' (lifts : Set D)) ↔ _
  rw [hlifts]
  exact (and_congr (JointResidue.mem_iff_mk_mem A I hI p.1)
    (JointResidue.mem_iff_mk_mem A I hI p.2)).symm

/-- End-to-end test from generators and arbitrary quotient representatives.
The image table and the lifts are computed, not correctness hypotheses. -/
theorem checkPair_generated_correct (A : FiniteGeneratedSubring D) (I : Ideal D)
    [Fintype (D ⧸ I)] [DecidableEq (D ⧸ I)] (hI : (I : Set D) ⊆ A.carrier)
    (rep : (D ⧸ I) → D) (hrep : Function.RightInverse rep (Ideal.Quotient.mk I)) (p : D × D) :
    checkPair (Ideal.Quotient.mk I) (generatedLifts A (Ideal.Quotient.mk I) rep hrep) p = true ↔
      p.1 ∈ A.carrier ∧ p.2 ∈ A.carrier :=
  checkPair_correct A.carrier I hI _ (fun _ _ ↦ Iff.rfl) _ (image_generatedLifts A _ rep hrep) p

/-- Restrict any complete ambient list, preserving the original predicate and
requiring both coordinates to lie in `A`. No equality test on `D` is used. -/
theorem filterPairs_complete (A : Subring D) (I : Ideal D) (hI : (I : Set D) ⊆ A)
    (code : D → R) (hcode : ∀ x y, code x = code y ↔ Ideal.Quotient.mk I x = Ideal.Quotient.mk I y)
    (lifts : Finset D)
    (hlifts : Ideal.Quotient.mk I '' (lifts : Set D) = (A.map (Ideal.Quotient.mk I) : Set (D ⧸ I)))
    {P : D × D → Prop} {xs : List (D × D)} (hxs : FiniteListComplete _ P xs) :
    FiniteListComplete _ (fun p ↦ P p ∧ p.1 ∈ A ∧ p.2 ∈ A) (xs.filter (checkPair code lifts)) := by
  intro p
  rw [← List.mem_iff_get, List.mem_filter, checkPair_correct A I hI code hcode lifts hlifts,
    List.mem_iff_get, ← hxs p]

end HilbertTenth.IntegralConductor
