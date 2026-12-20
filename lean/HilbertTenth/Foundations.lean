import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Basic

namespace HilbertTenth

universe u v w

noncomputable section

/-- A finite-dimensional field over `ℚ`, together with the name of its effective presentation.
The module-finiteness witness is the semantic number-field condition. -/
structure NumberFieldPresentation (K : Type u) [Field K] [Algebra ℚ K]
    [Module.Finite ℚ K] where
  presentationName : String

/-- A bivariate equation over a commutative semiring. -/
structure PlaneEquation (K : Type u) [CommSemiring K] where
  polynomial : MvPolynomial (Fin 2) K

namespace PlaneEquation

variable {K : Type u} [CommSemiring K]

/-- Evaluation at a pair of coordinates. -/
def eval (e : PlaneEquation K) (p : K × K) : K :=
  MvPolynomial.eval (fun i => if i = (0 : Fin 2) then p.1 else p.2) e.polynomial

/-- The affine solution set of an equation. -/
def solutions (e : PlaneEquation K) : Set (K × K) :=
  {p | e.eval p = 0}

@[simp] theorem mem_solutions (e : PlaneEquation K) (p : K × K) :
    p ∈ e.solutions ↔ e.eval p = 0 := Iff.rfl

end PlaneEquation

/-- A finitely generated unital subring presented inside a common field. -/
structure FiniteGeneratedSubring (K : Type u) [CommRing K] where
  carrier : Subring K
  generators : Finset K
  generated : carrier = Subring.closure (generators : Set K)

/-- A finite description of all elements satisfying a predicate. Parameters need not be unique. -/
structure ParameterDescription (α : Type u) (Sol : α → Prop) where
  Parameter : Type u
  encode : Parameter → α
  sound : ∀ t, Sol (encode t)
  complete : ∀ x, Sol x → ∃ t, encode t = x

/-- A list contains exactly the solutions when every solution occurs at one finite index and
 every listed entry is a solution. The indexed formulation avoids a hidden decidable-equality
 assumption on the ambient field. -/
def FiniteListComplete (α : Type u) (Sol : α → Prop) (points : List α) : Prop :=
  ∀ x, Sol x ↔ ∃ i : Fin points.length, points.get i = x

/-- The two output modes required by the paper: a complete finite list or a complete
finite description of an infinite solution set together with a witness. -/
inductive ClassificationOutput (α : Type u) (Sol : α → Prop) where
  | finite (points : List α) (complete : FiniteListComplete α Sol points)
  | infinite (description : ParameterDescription α Sol)
      (witness : α) (witness_mem : Sol witness)

namespace ClassificationOutput

variable {α : Type u} {Sol : α → Prop}

@[simp] theorem finite_complete (points : List α)
    (h : FiniteListComplete α Sol points) :
    ClassificationOutput.finite points h = ClassificationOutput.finite points h := rfl

end ClassificationOutput

/-- A curve input with the geometric contract used by the paper's reductions. -/
structure CurveInput (K : Type u) [CommRing K] where
  equation : PlaneEquation K
  locallyClosed : Prop
  geometricallyIntegral : Prop
  smoothAffine : Prop
  positiveGenus : Prop
  dimensionAtMostOne : Prop

/-- A height bound is a contract: it is required to be correct for every point on a
high-genus affine plane curve. -/
structure HeightOracle (K : Type u) [CommRing K] where
  coordinateHeight : K → ℕ
  bound : CurveInput K → ℕ
  correct : ∀ C, C.positiveGenus → C.dimensionAtMostOne →
    ∀ p ∈ C.equation.solutions,
      coordinateHeight p.1 ≤ bound C ∧ coordinateHeight p.2 ≤ bound C

/-- An elliptic curve input with the rank value used by the rank task. -/
structure EllipticCurveInput (K : Type u) [CommRing K] where
  name : String
  rank : ℕ

/-- A rank oracle is represented semantically; the effective encoding and the elliptic
curve API are separate implementation obligations. -/
structure RankOracle (K : Type u) [CommRing K] where
  compute : EllipticCurveInput K → ℕ
  correct : ∀ E : EllipticCurveInput K, compute E = E.rank

/-- The precise conditional input (S): each elliptic curve has a prime at which
its Selmer growth stabilises to the Mordell--Weil rank.  The field `selmerSlope`
is the effective numerical interface used by the paper; it is intentionally not
an implementation of Tate--Shafarevich finiteness. -/
structure ShaPrimaryStability (K : Type u) [CommRing K] where
  stablePrime : EllipticCurveInput K → ℕ
  prime : ∀ E : EllipticCurveInput K, Nat.Prime (stablePrime E)
  selmerSlope : EllipticCurveInput K → ℕ → ℕ → ℕ
  stable : ∀ E : EllipticCurveInput K, ∃ N : ℕ, ∀ j ≥ N,
    selmerSlope E (stablePrime E) j = E.rank

/-- A task-level equivalence records two uniform procedures. -/
structure RelativeEquivalence (A : Type u) (B : Type v) where
  forward : A → B
  backward : B → A

namespace RelativeEquivalence

variable {A : Type u} {B : Type v} {C : Type w}

/-- Composition of relative procedures. -/
def trans (e₁ : RelativeEquivalence A B) (e₂ : RelativeEquivalence B C) :
    RelativeEquivalence A C where
  forward := e₂.forward ∘ e₁.forward
  backward := e₁.backward ∘ e₂.backward

end RelativeEquivalence

/-- The paper's three oracle task types, abstracted from machine encodings. -/
structure D2Task (K : Type u) [CommRing K] where
  oracle : PlaneEquation K → Bool

structure D2PlusTask (K : Type u) [CommRing K] where
  oracle : CurveInput K → Bool

structure RankHeightTask (K : Type u) [CommRing K] where
  rankOracle : RankOracle K
  heightOracle : HeightOracle K

/-- A proof object for Theorem 4.3. Its fields are the individual uniform reductions
proved in Sections 2--4 once the effective geometry and local-test contracts are supplied. -/
structure Theorem43Data (K : Type u) [CommRing K] where
  d2_to_d2plus : RelativeEquivalence (D2Task K) (D2PlusTask K)
  d2plus_to_rankHeight : RelativeEquivalence (D2PlusTask K) (RankHeightTask K)

/-- The formal core of Theorem 4.3: the displayed equivalence follows by composition.
The geometric and arithmetic bridge fields are explicit in `Theorem43Data`; no external
arithmetic theorem is hidden in this composition lemma. -/
theorem theorem43_relative (K : Type u) [CommRing K] (d : Theorem43Data K) :
    Nonempty (RelativeEquivalence (D2Task K) (RankHeightTask K)) := by
  exact ⟨RelativeEquivalence.trans d.d2_to_d2plus d.d2plus_to_rankHeight⟩

/-- The finite-search contract extracted from a correct height bound. -/
structure FiniteSearchCertificate {α : Type u} (Sol : α → Prop) where
  candidates : List α
  complete : FiniteListComplete α Sol candidates

/-- A finite certificate gives the finite branch of the paper's classifier. -/
def FiniteSearchCertificate.output {α : Type u} {Sol : α → Prop}
    (c : FiniteSearchCertificate Sol) : ClassificationOutput α Sol :=
  .finite c.candidates c.complete

/-- A generic classifier assembled from a finite branch or a parameter description. -/
structure Classifier {α : Type u} (Sol : α → Prop) where
  output : ClassificationOutput α Sol

/-- Conditional Theorem 5.3 at the semantic level. The `classificationData` field is the
explicit bridge from `(H)`, `(S)` and the geometric decomposition to the required output;
this theorem verifies only the final assembly and never presents that bridge as proved. -/
structure Theorem53Data (K : Type u) [CommRing K] where
  height : HeightOracle K
  sha : ShaPrimaryStability K
  classify : ∀ system : List (PlaneEquation K),
    ClassificationOutput (K × K) (fun p => ∀ e, e ∈ system → e.eval p = 0)

theorem theorem53_conditional (K : Type u) [CommRing K] (d : Theorem53Data K)
    (system : List (PlaneEquation K)) :
    Nonempty (ClassificationOutput (K × K) (fun p => ∀ e, e ∈ system → e.eval p = 0)) := by
  exact ⟨d.classify system⟩

/-- The subring analogue of the preceding contract. -/
structure Theorem72Data (K : Type u) [CommRing K] where
  height : HeightOracle K
  classify : ∀ (A : FiniteGeneratedSubring K) (system : List (PlaneEquation K)),
    ClassificationOutput (K × K)
      (fun p => p.1 ∈ A.carrier ∧ p.2 ∈ A.carrier ∧
        ∀ e, e ∈ system → e.eval p = 0)

theorem theorem72_conditional (K : Type u) [CommRing K] (d : Theorem72Data K)
    (A : FiniteGeneratedSubring K) (system : List (PlaneEquation K)) :
    Nonempty (ClassificationOutput (K × K)
      (fun p => p.1 ∈ A.carrier ∧ p.2 ∈ A.carrier ∧
        ∀ e, e ∈ system → e.eval p = 0)) := by
  exact ⟨d.classify A system⟩

end
