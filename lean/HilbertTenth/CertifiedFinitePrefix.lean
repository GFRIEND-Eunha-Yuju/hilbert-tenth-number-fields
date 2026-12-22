import HilbertTenth.Foundations

/-!
# Finite classification from a bounded enumeration certificate

Unlike `FiniteBranchCertificate`, this interface does not assume an exact oracle
answering whether a solution is missing from an arbitrary list.  It asks instead
for an explicit finite prefix of a surjective-style enumeration that covers every
solution.  Given that bound, filtering the prefix is a terminating, exact finite
classification.  Constructing the bound from the arithmetic/geometric input is a
separate proof obligation.
-/

namespace HilbertTenth

/-- A stream together with a finite-prefix coverage witness for a decidable locus.
The data `cutoff` is a certified bound: every solution occurs before it. -/
structure BoundedFiniteEnumeration {α : Type u} (Sol : α → Prop)
    [DecidablePred Sol] where
  stream : ℕ → α
  cutoff : ℕ
  cover_before : ∀ x, Sol x → ∃ i, i < cutoff ∧ stream i = x

namespace BoundedFiniteEnumeration

variable {α : Type u} {Sol : α → Prop}
variable [DecidablePred Sol]

/-- Filter the certified finite prefix by the solution predicate. -/
def candidates (c : BoundedFiniteEnumeration Sol) : List α :=
  ((List.range c.cutoff).map c.stream).filter (fun x => decide (Sol x))

/-- Prefix membership exactly captures the semantic solution predicate. -/
theorem mem_candidates_iff (c : BoundedFiniteEnumeration Sol) (x : α) :
    x ∈ c.candidates ↔ Sol x := by
  constructor
  · intro hx
    have hpair := List.mem_filter.mp hx
    exact of_decide_eq_true hpair.2
  · intro hx
    obtain ⟨i, hi, hix⟩ := c.cover_before x hx
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_map.mpr
      exact ⟨i, List.mem_range.mpr hi, hix⟩
    · simp [hx]

/-- A complete finite classification, assuming only the explicit prefix-cover
certificate.  No missing-point oracle is used by the resulting finite search. -/
def output (c : BoundedFiniteEnumeration Sol) :
    ClassificationOutput α Sol :=
  .finite c.candidates (by
    intro x
    exact (c.mem_candidates_iff x).symm.trans List.mem_iff_get)

/-- The resulting list is duplicate-free if the supplied stream is injective on
the scanned prefix. This condition is intentionally optional. -/
theorem candidates_nodup (c : BoundedFiniteEnumeration Sol)
    (hinj : ∀ i j, i < c.cutoff → j < c.cutoff →
      c.stream i = c.stream j → i = j) :
    c.candidates.Nodup := by
  rw [candidates]
  apply List.Nodup.filter
  apply (List.nodup_map_iff_inj_on _).2
  · intro i hi j hj hij
    have hri : i ∈ List.range c.cutoff := hi
    have hrj : j ∈ List.range c.cutoff := hj
    exact hinj i j (List.mem_range.mp hri) (List.mem_range.mp hrj) hij
  · exact List.nodup_range

end BoundedFiniteEnumeration

end HilbertTenth
