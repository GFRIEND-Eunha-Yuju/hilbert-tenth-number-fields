import HilbertTenth.FiniteUnion
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Irreducible branches of a nonzero plane equation

Over any field (in particular a number field), we select one representative per
associate class of irreducible divisors. Multiplicities matter in the product
identity, not in the zero locus. Irreducibility here is over the coefficient
field, not absolute irreducibility.

`factorSet` and its list are classical specifications, not a factorization
algorithm. Independently, `covers_of_prod_associated` and `collect_correct_of_prod_associated`
accept an actual supplied factor list with multiplicities. Only the merge is
performed by `FiniteUnion.collect`; producing factors and solving the branches
remain separate computational tasks.
-/

namespace HilbertTenth.PolynomialFactors

open FiniteUnion (Point Answer Correct Covers solutions collect)

universe u

abbrev Poly (K : Type u) [Field K] := MvPolynomial (Fin 2) K

variable {K : Type u} [Field K] {f g : Poly K} {fs : List (Poly K)}

/-- Use exactly the coordinate convention of the original plane equation. -/
def zeros (f : Poly K) : Set (Point K) := (PlaneEquation.mk f).solutions

/-- Evaluation preserves association, and a product in a field vanishes iff a factor does. -/
theorem mem_zeros_of_prod_iff (h : Associated fs.prod f) (p : Point K) :
    p ∈ zeros f ↔ ∃ g ∈ fs, p ∈ zeros g := by
  let ev : Poly K →+* K := MvPolynomial.eval (fun i : Fin 2 => if i = 0 then p.1 else p.2)
  change ev f = 0 ↔ ∃ g ∈ fs, ev g = 0
  rw [← (h.map ev).eq_zero_iff, map_list_prod, List.prod_eq_zero_iff, List.mem_map]

/-- Supplied lists need neither normalization nor removal of repeated factors. -/
theorem covers_of_prod_associated (h : Associated fs.prod f) :
    Covers (zeros f) zeros ∅ fs := by
  intro p
  simpa only [Finset.notMem_empty, false_or] using mem_zeros_of_prod_iff h p

/-- A conditional correctness theorem about the actual list supplied to the merger.
No factorization oracle or choice of normalized representatives occurs in the computation. -/
theorem collect_correct_of_prod_associated [DecidableEq K] (solve : Poly K → Answer K)
    (h : Associated fs.prod f) (hirr : ∀ g ∈ fs, Irreducible g)
    (branch : ∀ g, Irreducible g → g ∣ f → Correct (zeros g) (solve g)) :
    Correct (zeros f) (collect solve ∅ fs) := by
  apply (covers_of_prod_associated h).correct
  intro g hg
  exact branch g (hirr g hg) (dvd_trans (List.dvd_prod hg) h.dvd)

section Representatives

open UniqueFactorizationMonoid

-- Keep this noncanonical normalization local; clients need no normalization instance.
attribute [local instance] UniqueFactorizationMonoid.normalizationMonoid

/-- Remove multiplicities only after normalizing associates. -/
noncomputable def factorSet (f : Poly K) : Finset (Poly K) := by
  classical
  exact (normalizedFactors f).toFinset

private theorem mem_factorSet : g ∈ factorSet f ↔ g ∈ normalizedFactors f := by
  classical
  exact Multiset.mem_toFinset

theorem irreducible_of_mem (hg : g ∈ factorSet f) : Irreducible g :=
  irreducible_of_normalized_factor g (mem_factorSet.mp hg)

theorem dvd_of_mem (hg : g ∈ factorSet f) : g ∣ f :=
  dvd_of_mem_normalizedFactors (mem_factorSet.mp hg)

/-- Finiteness is up to units: arbitrary scalar multiples are not extra branches. -/
theorem existsUnique_associated (hf : f ≠ 0) (hg : Irreducible g) (hd : g ∣ f) :
    ∃! q, q ∈ factorSet f ∧ Associated g q := by
  obtain ⟨q, hq, h⟩ := exists_mem_normalizedFactors_of_dvd hf hg hd
  refine ⟨q, ⟨mem_factorSet.mpr hq, h⟩, ?_⟩
  rintro r ⟨hr, hrq⟩
  exact normalizedFactors_eq_of_dvd f r (mem_factorSet.mp hr) q hq (hrq.symm.trans h).dvd

theorem factorSet_eq_empty_of_isUnit (hf : IsUnit f) : factorSet f = ∅ := by
  classical
  exact Multiset.toFinset_eq_empty.mpr (normalizedFactors_of_isUnit hf)

/-- Apply the product argument *before* discarding multiplicities. The nonzero
hypothesis is essential: the zero polynomial vanishes everywhere. -/
theorem mem_zeros_iff (hf : f ≠ 0) (p : Point K) :
    p ∈ zeros f ↔ ∃ g ∈ factorSet f, p ∈ zeros g := by
  have h : Associated (normalizedFactors f).toList.prod f := by
    rw [Multiset.prod_toList]
    exact prod_normalizedFactors hf
  simpa only [mem_factorSet, Multiset.mem_toList] using mem_zeros_of_prod_iff h p

end Representatives

theorem zeros_eq_iUnion (hf : f ≠ 0) : zeros f = ⋃ g ∈ factorSet f, zeros g := by
  ext p
  simp only [Set.mem_iUnion, exists_prop, mem_zeros_iff hf]

/-- A cover with no exceptions, including the empty cover for a unit. -/
theorem covers (hf : f ≠ 0) : Covers (zeros f) zeros ∅ (factorSet f).toList := by
  intro p
  simpa only [Finset.notMem_empty, false_or, Finset.mem_toList] using mem_zeros_iff hf p

/-- The singleton system form plugs directly into `FiniteUnion.classifySystem`. -/
theorem covers_singleton (hf : f ≠ 0) :
    Covers (solutions [PlaneEquation.mk f]) zeros ∅ (factorSet f).toList := by
  intro p
  simpa [solutions, zeros] using covers hf p

/-- All properties of the finite decomposition in one existential statement. -/
theorem exists_factor_cover (hf : f ≠ 0) :
    ∃ s : Finset (Poly K), (∀ g ∈ s, Irreducible g ∧ g ∣ f) ∧
      (∀ g, Irreducible g → g ∣ f → ∃! q, q ∈ s ∧ Associated g q) ∧
      (zeros f = ⋃ g ∈ s, zeros g) ∧ Covers (solutions [PlaneEquation.mk f]) zeros ∅ s.toList :=
  ⟨factorSet f, fun _ hg => ⟨irreducible_of_mem hg, dvd_of_mem hg⟩,
    fun _ hg hd => existsUnique_associated hf hg hd, zeros_eq_iUnion hf, covers_singleton hf⟩

end HilbertTenth.PolynomialFactors
