import Plane.Oracle
import Plane.Query

/-! # Reducing rational solvability to infinitude of one integer plane equation

`transform` inspects a finite set of **verified** points, not an oracle answer.
For the empty branch we use both parts of `Query.integer_query`: detection of
infinitude of the input and the empty-or-infinite promise on the query.
`checked` accepts an overapproximation, but its data must be available even
when the original locus is infinite; no finiteness decision is used here. -/

namespace Plane.Reverse
open MvPolynomial Plane.Classify Plane.Oracle

/-- An executable singleton with coefficient one, for both levels of a monomial. -/
private def unitAt {α R : Type} [DecidableEq α] [Semiring R] [Nontrivial R] (a : α) : α →₀ R :=
  ⟨{a}, fun b ↦ if a = b then 1 else 0, by
    intro b
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]⟩

/-- Explicit integer polynomial for the line `x = 0`. -/
def line : Poly ℤ :=
  AddMonoidAlgebra.ofCoeff (unitAt (unitAt (0 : Fin 2) : Fin 2 →₀ ℕ))

theorem line_eq_X : line = X (0 : Fin 2) := by
  have he : (unitAt (0 : Fin 2) : Fin 2 →₀ ℕ) = Finsupp.single 0 1 :=
    Finsupp.ext fun _ ↦ Finsupp.single_apply.symm
  apply MvPolynomial.ext
  intro m
  rw [coeff_X']
  change (if unitAt (0 : Fin 2) = m then (1 : ℤ) else 0) = _
  rw [he]

@[simp] theorem mem_line_iff (p : Point) : p ∈ intZeros line ↔ p.1 = 0 := by
  rw [line_eq_X]
  change eval₂ (Int.castRingHom ℚ) ![p.1, p.2] (X (0 : Fin 2)) = 0 ↔ _
  rw [eval₂_X]
  rfl

theorem line_infinite : (intZeros line).Infinite := by
  have hi : Function.Injective (fun y : ℚ ↦ ((0, y) : Point)) :=
    fun _ _ h ↦ congrArg Prod.snd h
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨y, rfl⟩
  exact (mem_line_iff _).mpr rfl

/-- Use the forward query `T` only in the absence of a verified point. -/
def transform (A : Finset Point) (T : Poly ℤ) : Poly ℤ :=
  if A = ∅ then T else line

/-- In the empty branch a nonempty finite input would contradict completeness.
In the other branch soundness alone supplies a point of the input. -/
theorem reverse_iff (F T : Poly ℤ) (A : Finset Point)
    (sound : (A : Set Point) ⊆ intZeros F)
    (complete : (intZeros F).Finite → (A : Set Point) = intZeros F)
    (detect : (intZeros F).Infinite ↔ (intZeros T).Nonempty)
    (promise : (intZeros T).Nonempty ↔ (intZeros T).Infinite) :
    (intZeros F).Nonempty ↔ (intZeros (transform A T)).Infinite := by
  unfold transform
  split
  · rename_i ha
    rw [← promise, ← detect]
    refine ⟨fun hn hf ↦ ?_, Set.Infinite.nonempty⟩
    have he := complete hf
    rw [ha, Finset.coe_empty] at he
    exact hn.ne_empty he.symm
  · rename_i ha
    have hn := Finset.coe_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr ha)
    exact iff_of_true (hn.mono sound) line_infinite

/-- The same rational evaluation as in `Oracle.answer`, without making a query. -/
def checked (F : Poly ℤ) (B : Finset Point) : Finset Point :=
  B.filter fun p ↦ eval₂ (Int.castRingHom ℚ) ![p.1, p.2] F = 0

theorem checked_spec (F : Poly ℤ) (B : Finset Point)
    (cover : (intZeros F).Finite → intZeros F ⊆ (B : Set Point)) :
    (checked F B : Set Point) ⊆ intZeros F ∧
    ((intZeros F).Finite → (checked F B : Set Point) = intZeros F) := by
  have hs : (checked F B : Set Point) ⊆ intZeros F := fun _ hp ↦ (Finset.mem_filter.mp hp).2
  exact ⟨hs, fun hf ↦ Set.Subset.antisymm hs fun _ hp ↦ Finset.mem_filter.mpr ⟨cover hf hp, hp⟩⟩

/-- Concrete instantiation: only the original finite-case pool coverage and the
forward algebraic certificate are needed. Neither query equivalence is assumed. -/
theorem integer_reverse {ι : Type*} (F : Poly ℤ) (B : Finset Point)
    (cover : (intZeros F).Finite → intZeros F ⊆ (B : Set Point))
    (K : Set Point) (t : Finset ι) (f : ι → Poly ℚ) (S : ι → Finset ℚ) (c : ι → ℚ)
    (hK : K.Finite) (hZ : intZeros F = K ∪ ⋃ i ∈ t, Delete.points (f i))
    (hcover : ∀ i ∈ t, (Delete.points (f i)).Finite → ∀ p ∈ Delete.points (f i), p.1 ∈ S i)
    (havoid : ∀ i ∈ t, ∀ s ∈ S i, eval ![s, c i] (f i) ≠ 0)
    (hd : ∑ i ∈ t, (f i).totalDegree ≤ F.totalDegree)
    (hS : ∀ i ∈ t, (S i).card ≤ Nat.choose ((f i).totalDegree - 1) 2 + 15) :
    (intZeros F).Nonempty ↔
      (intZeros (transform (checked F B) (Query.transform t f S c))).Infinite := by
  have hq := Query.integer_query F K t f S c hK hZ hcover havoid hd hS
  have ha := checked_spec F B cover
  exact reverse_iff F _ _ ha.1 ha.2 hq.1 hq.2.1

end Plane.Reverse
