import HilbertTenth.Foundations
import HilbertTenth.FiniteDiscovery

/-!
# Certified algorithm contracts

This file is the first closure layer above the semantic interfaces.  A plain
`RelativeEquivalence` only stores two total functions; it does not state that
they are inverse procedures.  `CertifiedRelativeEquivalence` adds both inverse
laws.  `FiniteBranchCertificate` packages the already proved one-pass finite
search with its exactness certificate, so the finite branch produces an actual
`ClassificationOutput` rather than only an informal list.

The deep arithmetic reductions remain explicit inputs to the higher theorems.
-/

namespace HilbertTenth

universe u v w

/-- An equivalence of task objects with executable directions and both inverse
laws.  Totality is supplied by Lean's function type; the inverse laws are the
semantic correctness certificate for the two directions. -/
structure CertifiedRelativeEquivalence (A : Type u) (B : Type v) where
  forward : A → B
  backward : B → A
  left_inv : ∀ a, backward (forward a) = a
  right_inv : ∀ b, forward (backward b) = b

namespace CertifiedRelativeEquivalence

variable {A : Type u} {B : Type v} {C : Type w}

/-- Composition preserves both correctness certificates. -/
def trans (e₁ : CertifiedRelativeEquivalence A B)
    (e₂ : CertifiedRelativeEquivalence B C) :
    CertifiedRelativeEquivalence A C where
  forward := e₂.forward ∘ e₁.forward
  backward := e₁.backward ∘ e₂.backward
  left_inv := by
    intro a
    simp only [Function.comp_apply]
    calc
      e₁.backward (e₂.backward (e₂.forward (e₁.forward a))) =
          e₁.backward (e₁.forward a) := by
            rw [e₂.left_inv (e₁.forward a)]
      _ = a := e₁.left_inv a
  right_inv := by
    intro c
    simp only [Function.comp_apply]
    calc
      e₂.forward (e₁.forward (e₁.backward (e₂.backward c))) =
          e₂.forward (e₂.backward c) := by
            rw [e₁.right_inv (e₂.backward c)]
      _ = c := e₂.right_inv c

/-- Forgetting the inverse proofs recovers the older semantic interface. -/
def toRelative (e : CertifiedRelativeEquivalence A B) :
    RelativeEquivalence A B where
  forward := e.forward
  backward := e.backward

end CertifiedRelativeEquivalence

/-- The finite search input needed by the Nero finite branch.  The stream is a
complete enumeration, while `missing` is a certified exact test for whether the
current list omits a solution. -/
structure FiniteBranchCertificate {α : Type u} (Sol : α → Prop)
    [DecidableEq α] [DecidablePred Sol] where
  stream : ℕ → α
  finite : ({x | Sol x} : Set α).Finite
  onto : Function.Surjective stream
  missing : List α → Bool
  missing_spec : FiniteDiscovery.MoreSpec ({x | Sol x} : Set α) missing

namespace FiniteBranchCertificate

variable {α : Type u} {Sol : α → Prop}
variable [DecidableEq α] [DecidablePred Sol]

/-- The one-pass list produced by the terminating discovery procedure. -/
def candidates (c : FiniteBranchCertificate Sol) : List α := by
  letI : DecidablePred ({x | Sol x} : Set α) := by
    intro x
    exact inferInstanceAs (Decidable (Sol x))
  exact FiniteDiscovery.discover c.stream ({x | Sol x} : Set α) c.missing c.finite c.onto
    c.missing_spec

/-- Every candidate is a solution and every solution occurs in the output. -/
theorem mem_candidates_iff (c : FiniteBranchCertificate Sol) (x : α) :
    x ∈ c.candidates ↔ Sol x := by
  letI : DecidablePred ({x | Sol x} : Set α) := by
    intro y
    exact inferInstanceAs (Decidable (Sol y))
  simpa [candidates] using
    (FiniteDiscovery.mem_discover_iff c.stream ({x | Sol x} : Set α) c.missing
      c.finite c.onto c.missing_spec x)

/-- The output list is duplicate-free. -/
theorem candidates_nodup (c : FiniteBranchCertificate Sol) :
    c.candidates.Nodup := by
  letI : DecidablePred ({x | Sol x} : Set α) := by
    intro y
    exact inferInstanceAs (Decidable (Sol y))
  exact FiniteDiscovery.discover_nodup c.stream ({x | Sol x} : Set α) c.missing
    c.finite c.onto c.missing_spec

/-- The certified finite branch in the paper's output language. -/
def output (c : FiniteBranchCertificate Sol) : ClassificationOutput α Sol :=
  FiniteSearchCertificate.output {
    candidates := c.candidates
    complete := by
      intro x
      exact (c.mem_candidates_iff x).symm.trans List.mem_iff_get
  }

/-- The finite output contains exactly the semantic solution set. -/
theorem output_mem_iff (c : FiniteBranchCertificate Sol) (x : α) :
    x ∈ c.candidates ↔ Sol x := c.mem_candidates_iff x

end FiniteBranchCertificate

/-- Theorem 4.3 with certified, mutually inverse task reductions.  This is a
stronger assembly lemma than `theorem43_relative`; it still requires the two
arithmetic/geometric reductions as explicit data. -/
structure Theorem43CertifiedData (K : Type u) [CommRing K] where
  d2_to_d2plus :
    CertifiedRelativeEquivalence (D2Task K) (D2PlusTask K)
  d2plus_to_heightTorsor :
    CertifiedRelativeEquivalence (D2PlusTask K) (HeightTorsorTask K)

def theorem43_certified (K : Type u) [CommRing K]
    (d : Theorem43CertifiedData K) :
    CertifiedRelativeEquivalence (D2Task K) (HeightTorsorTask K) :=
  CertifiedRelativeEquivalence.trans d.d2_to_d2plus d.d2plus_to_heightTorsor

end HilbertTenth
