import HilbertTenth.IntegralResidue
import HilbertTenth.ResidueSaturation
import Mathlib.Data.List.Dedup

/-!
# Restricting a complete ambient list to a generated subring

Both coordinates use the same reduction and the same computed table. Unlike
`IntegralConductor.filterPairs_complete`, the algorithm does not lift residues to
representatives in the source. The model need not be surjective: it suffices that
its kernel is contained in the subring. For a common modulus `I` take the quotient
map, or use an executable finite model `q` with `RingHom.ker q = I`.

The filter and the existence test require equality only on the finite target.
Removing duplicates from arbitrary input uses equality on the original points,
not their codes: distinct points may be congruent modulo the common ideal.
-/

namespace HilbertTenth.IntegralPairFilter

variable {D R : Type*} [CommRing D] [Ring R] [Fintype R] [DecidableEq R]

/-- The bounded saturation algorithm computes precisely the table used by
`IntegralResidue.check`, even for a non-surjective reduction. -/
theorem saturate_eq_imageTable (q : D →+* R) (s : Finset D) :
    ResidueSaturation.saturate (s.image q) = JointResidue.imageTable q s := by
  apply Finset.coe_injective
  rw [JointResidue.imageTable_eq_map _ q s rfl, RingHom.map_closure,
    ResidueSaturation.coe_saturate, Finset.coe_image]

/-- General kernel form of the single-coordinate test, not limited to principal ideals. -/
theorem check_correct_of_ker (A : FiniteGeneratedSubring D) (q : D →+* R)
    (hker : (RingHom.ker q : Set D) ⊆ A.carrier) (x : D) :
    IntegralResidue.check q A.generators x = true ↔ x ∈ A.carrier := by
  refine JointResidue.check_correct A.carrier q hker
    (fun r ↦ decide (r ∈ JointResidue.imageTable q A.generators)) ?_ x
  intro r
  rw [decide_eq_true_eq]
  change r ∈ (JointResidue.imageTable q A.generators : Set R) ↔ _
  rw [JointResidue.imageTable_eq_map A.carrier q A.generators A.generated, SetLike.mem_coe]

/-- Compute the table outside the loop over points. No choice of lifts is made. -/
def checkPair (q : D →+* R) (s : Finset D) : D × D → Bool :=
  let table := ResidueSaturation.saturate (s.image q)
  fun p ↦ decide (q p.1 ∈ table ∧ q p.2 ∈ table)

theorem checkPair_iff (q : D →+* R) (s : Finset D) (p : D × D) :
    checkPair q s p = true ↔
      IntegralResidue.check q s p.1 = true ∧ IntegralResidue.check q s p.2 = true := by
  simp only [checkPair, saturate_eq_imageTable, IntegralResidue.check, JointResidue.check,
    decide_eq_true_eq]

theorem checkPair_correct (A : FiniteGeneratedSubring D) (q : D →+* R)
    (hker : (RingHom.ker q : Set D) ⊆ A.carrier) (p : D × D) :
    checkPair q A.generators p = true ↔ p.1 ∈ A.carrier ∧ p.2 ∈ A.carrier := by
  rw [checkPair_iff, check_correct_of_ker A q hker, check_correct_of_ker A q hker]

/-- Preserve the order and multiplicities of all accepted ambient points. -/
def filter (q : D →+* R) (s : Finset D) (xs : List (D × D)) : List (D × D) :=
  xs.filter (checkPair q s)

/-- Compatibility only: if a legacy lift table is available, the two lists agree
entry for entry. In particular `IntegralConductor.image_generatedLifts` supplies
`hlifts` for the old representative-based construction. -/
theorem filter_eq_of_lifts (A : FiniteGeneratedSubring D) (q : D →+* R)
    (lifts : Finset D) (hlifts : q '' (lifts : Set D) = (A.carrier.map q : Set R))
    (xs : List (D × D)) :
    filter q A.generators xs = xs.filter (IntegralConductor.checkPair q lifts) := by
  have ht : ResidueSaturation.saturate (A.generators.image q) = lifts.image q := by
    apply Finset.coe_injective
    rw [saturate_eq_imageTable, JointResidue.imageTable_eq_map _ q _ A.generated,
      Finset.coe_image, hlifts]
  unfold filter checkPair IntegralConductor.checkPair
  rw [ht]

theorem filter_nodup (q : D →+* R) (s : Finset D) {xs : List (D × D)} (hx : xs.Nodup) :
    (filter q s xs).Nodup :=
  List.Nodup.filter _ hx

variable {P : D × D → Prop} {xs : List (D × D)}

theorem mem_filter (A : FiniteGeneratedSubring D) (q : D →+* R)
    (hker : (RingHom.ker q : Set D) ⊆ A.carrier) (p : D × D) :
    p ∈ filter q A.generators xs ↔ p ∈ xs ∧ p.1 ∈ A.carrier ∧ p.2 ∈ A.carrier := by
  rw [filter, List.mem_filter, checkPair_correct A q hker]

/-- Conjuncts are in the order required by `Theorem72Data.subringBridge`. -/
theorem filter_complete (A : FiniteGeneratedSubring D) (q : D →+* R)
    (hker : (RingHom.ker q : Set D) ⊆ A.carrier) (hxs : FiniteListComplete _ P xs) :
    FiniteListComplete _ (fun p ↦ p.1 ∈ A.carrier ∧ p.2 ∈ A.carrier ∧ P p)
      (filter q A.generators xs) := by
  intro p
  rw [← List.mem_iff_get, mem_filter A q hker, List.mem_iff_get, ← hxs p]
  exact ⟨fun ⟨hx, hy, hp⟩ ↦ ⟨hp, hx, hy⟩, fun ⟨hp, hx, hy⟩ ↦ ⟨hx, hy, hp⟩⟩

theorem filter_eq_nil_iff (A : FiniteGeneratedSubring D) (q : D →+* R)
    (hker : (RingHom.ker q : Set D) ⊆ A.carrier) (hxs : FiniteListComplete _ P xs) :
    filter q A.generators xs = [] ↔ ¬ ∃ p, p.1 ∈ A.carrier ∧ p.2 ∈ A.carrier ∧ P p := by
  rw [List.eq_nil_iff_forall_not_mem, not_exists]
  exact forall_congr' fun p ↦ not_congr (List.mem_iff_get.trans (filter_complete A q hker hxs p).symm)

/-- A decision-only consumer can stop at the first accepted pair. -/
theorem any_iff (A : FiniteGeneratedSubring D) (q : D →+* R)
    (hker : (RingHom.ker q : Set D) ⊆ A.carrier) (hxs : FiniteListComplete _ P xs) :
    xs.any (checkPair q A.generators) = true ↔ ∃ p, p.1 ∈ A.carrier ∧ p.2 ∈ A.carrier ∧ P p := by
  rw [List.any_eq_true]
  refine exists_congr fun p ↦ ?_
  rw [← List.mem_filter, List.mem_iff_get]
  exact (filter_complete A q hker hxs p).symm

def decideExists (A : FiniteGeneratedSubring D) (q : D →+* R)
    (hker : (RingHom.ker q : Set D) ⊆ A.carrier) (hxs : FiniteListComplete _ P xs) :
    Decidable (∃ p, p.1 ∈ A.carrier ∧ p.2 ∈ A.carrier ∧ P p) :=
  decidable_of_iff (xs.any (checkPair q A.generators) = true) (any_iff A q hker hxs)

/-- Feed a certified finite ambient search into the finite subring branch. The
system is not evaluated again and no decision procedure on `D` is needed. -/
def classifySystem (A : FiniteGeneratedSubring D) (q : D →+* R)
    (hker : (RingHom.ker q : Set D) ⊆ A.carrier) (system : List (PlaneEquation D))
    (ambient : FiniteSearchCertificate (fun p : D × D ↦ ∀ e ∈ system, e.eval p = 0)) :
    ClassificationOutput (D × D) (fun p ↦ p.1 ∈ A.carrier ∧ p.2 ∈ A.carrier ∧
      ∀ e ∈ system, e.eval p = 0) :=
  .finite (filter q A.generators ambient.candidates) (filter_complete A q hker ambient.complete)

section Dedup

variable [DecidableEq D]

/-- Discard repetitions of a point, never repetitions of a residue class. -/
def solve (q : D →+* R) (s : Finset D) (ys : List (D × D)) : List (D × D) :=
  (filter q s ys).dedup

theorem solve_nodup (q : D →+* R) (s : Finset D) (ys : List (D × D)) :
    (solve q s ys).Nodup := List.nodup_dedup _

theorem mem_solve (A : FiniteGeneratedSubring D) (q : D →+* R)
    (hker : (RingHom.ker q : Set D) ⊆ A.carrier) (p : D × D) :
    p ∈ solve q A.generators xs ↔ p ∈ xs ∧ p.1 ∈ A.carrier ∧ p.2 ∈ A.carrier := by
  rw [solve, List.mem_dedup, mem_filter A q hker]

theorem solve_complete (A : FiniteGeneratedSubring D) (q : D →+* R)
    (hker : (RingHom.ker q : Set D) ⊆ A.carrier) (hxs : FiniteListComplete _ P xs) :
    FiniteListComplete _ (fun p ↦ p.1 ∈ A.carrier ∧ p.2 ∈ A.carrier ∧ P p)
      (solve q A.generators xs) := by
  intro p
  rw [← List.mem_iff_get, solve, List.mem_dedup, List.mem_iff_get]
  exact filter_complete A q hker hxs p

theorem solve_eq_nil_iff (A : FiniteGeneratedSubring D) (q : D →+* R)
    (hker : (RingHom.ker q : Set D) ⊆ A.carrier) (hxs : FiniteListComplete _ P xs) :
    solve q A.generators xs = [] ↔ ¬ ∃ p, p.1 ∈ A.carrier ∧ p.2 ∈ A.carrier ∧ P p := by
  rw [solve, ← filter_eq_nil_iff A q hker hxs]
  simp only [List.eq_nil_iff_forall_not_mem, List.mem_dedup]

/-- Specialization to the actual common ideal quotient, with no lift, image table,
or membership oracle among the hypotheses. -/
theorem quotient_spec (A : FiniteGeneratedSubring D) (I : Ideal D)
    [Fintype (D ⧸ I)] [DecidableEq (D ⧸ I)] (hI : (I : Set D) ⊆ A.carrier)
    (hxs : FiniteListComplete _ P xs) :
    let ys := solve (Ideal.Quotient.mk I) A.generators xs
    ys.Nodup ∧ FiniteListComplete _ (fun p ↦ p.1 ∈ A.carrier ∧ p.2 ∈ A.carrier ∧ P p) ys ∧
      (ys = [] ↔ ¬ ∃ p, p.1 ∈ A.carrier ∧ p.2 ∈ A.carrier ∧ P p) := by
  have hk : (RingHom.ker (Ideal.Quotient.mk I) : Set D) ⊆ A.carrier := by rwa [Ideal.mk_ker]
  exact ⟨solve_nodup _ _ _, solve_complete A _ hk hxs, solve_eq_nil_iff A _ hk hxs⟩

end Dedup

end HilbertTenth.IntegralPairFilter
