import HilbertTenth.Foundations
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Set.Finite.Basic

/-!
# Executable classification of affine systems in two variables

`classify` starts with the whole plane and intersects with each row `a*x + b*y = c`.
The state stores no elimination history. A nonvertical line uses `x` as its parameter;
a vertical line uses `y`. Thus even a horizontal line has an injective parametrization.
`tryClassify` also recognizes the affine fragment of a list of `PlaneEquation`s by
total degree, distinguishing unsupported inputs from inconsistent systems.
Only the conversion to `ClassificationOutput` requires the field to be infinite.
-/

namespace HilbertTenth.LinearSystems

universe u

/-- Coefficients of `a*x + b*y = c`, with no nonvanishing requirement. -/
structure Row (K : Type u) where
  a : K
  b : K
  c : K
  deriving DecidableEq, Repr

/-- Both constructors describe genuine lines, never constant parametrizations. -/
inductive Line (K : Type u) where
  | graph (slope intercept : K)
  | vertical (x : K)
  deriving DecidableEq, Repr

/-- All possible intermediate and final solution sets. -/
inductive Shape (K : Type u) where
  | empty
  | point (q : K × K)
  | line (l : Line K)
  | plane
  deriving DecidableEq, Repr

variable {K : Type u} [Field K]

/-- A single input equation evaluated in the original coordinates. -/
def Row.Holds (r : Row K) (p : K × K) : Prop := r.a * p.1 + r.b * p.2 = r.c

instance [DecidableEq K] (r : Row K) (p : K × K) : Decidable (r.Holds p) := by
  unfold Row.Holds
  infer_instance

/-- Simultaneous satisfaction, including the vacuous empty list. -/
def Solves (rows : List (Row K)) (p : K × K) : Prop := ∀ r ∈ rows, r.Holds p

/-- The free coordinate is `t` in either chart. -/
def Line.param : Line K → K → K × K
  | .graph m k, t => (t, m * t + k)
  | .vertical x, t => (x, t)

theorem Line.param_injective (l : Line K) : Function.Injective l.param := by
  cases l with
  | graph _ _ => exact fun _ _ h ↦ congrArg Prod.fst h
  | vertical _ => exact fun _ _ h ↦ congrArg Prod.snd h

/-- The exact set represented by a tag and its data. -/
def Shape.Contains : Shape K → K × K → Prop
  | .empty, _ => False
  | .point q, p => q = p
  | .line l, p => ∃ t, l.param t = p
  | .plane, _ => True

theorem Shape.eq_empty_iff (s : Shape K) : s = .empty ↔ ¬ ∃ p, s.Contains p := by
  cases s with
  | empty => simp [Contains]
  | point q => exact iff_of_false (by nofun) (fun h ↦ h ⟨q, rfl⟩)
  | line l => exact iff_of_false (by nofun) (fun h ↦ h ⟨l.param 0, 0, rfl⟩)
  | plane => exact iff_of_false (by nofun) (fun h ↦ h ⟨(0, 0), trivial⟩)

/-- Substitution on a line gives one scalar equation `d*t = c`. -/
private def Row.restrict (r : Row K) : Line K → K × K
  | .graph m k => (r.a + r.b * m, r.c - r.b * k)
  | .vertical x => (r.b, r.c - r.a * x)

private theorem Row.restrict_spec (r : Row K) (l : Line K) (t : K) :
    (r.restrict l).1 * t = (r.restrict l).2 ↔ r.Holds (l.param t) := by
  cases l with
  | graph m k =>
    simp only [restrict, Holds, Line.param, eq_sub_iff_add_eq, add_mul, mul_add,
      mul_assoc, add_assoc]
  | vertical x =>
    simp only [restrict, Holds, Line.param, eq_sub_iff_add_eq, add_comm (r.b * t)]

private theorem solve_scalar {d : K} (hd : d ≠ 0) (t c : K) :
    d * t = c ↔ t = c / d := by rw [eq_div_iff hd, mul_comm]

section Elimination

variable [DecidableEq K]

/-- Solve a row on the plane. Test both coefficients before dividing. -/
private def Row.locus (r : Row K) : Shape K :=
  if r.b = 0 then
    if r.a = 0 then
      if r.c = 0 then .plane else .empty
    else .line (.vertical (r.c / r.a))
  else .line (.graph (-r.a / r.b) (r.c / r.b))

private theorem Row.locus_spec (r : Row K) (p : K × K) :
    r.locus.Contains p ↔ r.Holds p := by
  obtain ⟨x, y⟩ := p
  unfold locus
  by_cases hb : r.b = 0
  · rw [if_pos hb]
    by_cases ha : r.a = 0
    · rw [if_pos ha]
      by_cases hc : r.c = 0
      · simp [hc, Shape.Contains, Holds, ha, hb]
      · simp [hc, Shape.Contains, Holds, ha, hb, Ne.symm hc]
    · rw [if_neg ha]
      simp only [Shape.Contains, Line.param, Prod.mk.injEq, exists_eq_right, Holds, hb,
        zero_mul, add_zero, solve_scalar ha]
      exact eq_comm
  · rw [if_neg hb]
    simp only [Shape.Contains, Line.param, Prod.mk.injEq, exists_eq_left, Holds]
    rw [eq_comm (b := y), div_mul_eq_mul_div₀, ← add_div, neg_mul, neg_add_eq_sub,
      eq_div_iff hb, eq_sub_iff_add_eq, mul_comm y, add_comm (r.b * y)]

/-- If `d = 0`, the restriction is either redundant or inconsistent, not a point. -/
private def cutLine (l : Line K) (d c : K) : Shape K :=
  if d = 0 then
    if c = 0 then .line l else .empty
  else .point (l.param (c / d))

private theorem cutLine_spec (l : Line K) (d c : K) (p : K × K) :
    (cutLine l d c).Contains p ↔ ∃ t, l.param t = p ∧ d * t = c := by
  by_cases hd : d = 0
  · by_cases hc : c = 0
    · simp [cutLine, hd, hc, Shape.Contains]
    · simp [cutLine, hd, hc, Ne.symm hc, Shape.Contains]
  · simp [cutLine, hd, Shape.Contains, solve_scalar hd]

/-- Update an existing classification with one more equation. -/
def Shape.step (s : Shape K) (r : Row K) : Shape K :=
  match s with
  | .empty => .empty
  | .point q => if r.Holds q then .point q else .empty
  | .line l =>
    let dc := r.restrict l
    cutLine l dc.1 dc.2
  | .plane => r.locus

theorem Shape.step_correct (s : Shape K) (r : Row K) (p : K × K) :
    (s.step r).Contains p ↔ s.Contains p ∧ r.Holds p := by
  cases s with
  | empty => simp [step, Contains]
  | point q =>
    by_cases h : r.Holds q
    · simp only [step, if_pos h, Contains, iff_self_and]
      rintro rfl
      exact h
    · simp only [step, if_neg h, Contains, false_iff]
      rintro ⟨rfl, hp⟩
      exact h hp
  | line l =>
    simp only [step, cutLine_spec, Row.restrict_spec]
    constructor
    · rintro ⟨t, rfl, ht⟩
      exact ⟨⟨t, rfl⟩, ht⟩
    · rintro ⟨⟨t, rfl⟩, ht⟩
      exact ⟨t, rfl, ht⟩
  | plane => rw [step, Row.locus_spec, Contains, true_and]

/-- Constant equations act uniformly on *every* state, even after finding a point. -/
theorem Shape.step_constant (s : Shape K) (c : K) :
    s.step ⟨0, 0, c⟩ = if c = 0 then s else .empty := by
  cases s with
  | empty => simp [step]
  | point q => simp [step, Row.Holds, eq_comm]
  | line l => cases l <;> simp [step, Row.restrict, cutLine]
  | plane => simp [step, Row.locus]

/-- One pass, with a constant number of field elements in the accumulator. -/
def classify (rows : List (Row K)) : Shape K := rows.foldl Shape.step .plane

private theorem fold_correct (rows : List (Row K)) (s : Shape K) (p : K × K) :
    (rows.foldl Shape.step s).Contains p ↔ s.Contains p ∧ Solves rows p := by
  induction rows generalizing s with
  | nil => simp [Solves]
  | cons r rs ih =>
    simp only [List.foldl_cons, ih, Shape.step_correct, Solves, List.forall_mem_cons, and_assoc]

/-- Soundness and completeness for every input list and every point. -/
theorem classify_correct (rows : List (Row K)) (p : K × K) :
    (classify rows).Contains p ↔ Solves rows p := by
  simpa only [classify, Shape.Contains, true_and] using fold_correct rows .plane p

/-- Inconsistency is detected in both directions, including after a unique intersection. -/
theorem classify_eq_empty_iff (rows : List (Row K)) :
    classify rows = .empty ↔ ¬ ∃ p, Solves rows p := by
  simp only [Shape.eq_empty_iff, classify_correct]

/-- The plane occurs exactly for a list of identities, including the empty system. -/
theorem classify_eq_plane_iff (rows : List (Row K)) :
    classify rows = .plane ↔ ∀ r ∈ rows, r.a = 0 ∧ r.b = 0 ∧ r.c = 0 := by
  constructor
  · intro h r hr
    have hs (p : K × K) : r.Holds p :=
      (classify_correct rows p).mp (by rw [h]; trivial) r hr
    have hc : r.c = 0 := by simpa [Row.Holds] using (hs (0, 0)).symm
    exact ⟨by simpa [Row.Holds, hc] using hs (1, 0),
      by simpa [Row.Holds, hc] using hs (0, 1), hc⟩
  · induction rows with
    | nil => exact fun _ ↦ rfl
    | cons r rs ih =>
      rcases r with ⟨a, b, c⟩
      simp only [List.forall_mem_cons]
      rintro ⟨⟨rfl, rfl, rfl⟩, hrs⟩
      rw [classify, List.foldl_cons, Shape.step_constant, if_pos rfl]
      exact ih hrs

/-- The four postconditions, with the branch selected by the algorithm itself. -/
theorem classify_spec (rows : List (Row K)) :
    match classify rows with
    | .empty => ¬ ∃ p, Solves rows p
    | .point q => ∀ p, Solves rows p ↔ p = q
    | .line l => Function.Injective l.param ∧ {p | Solves rows p} = Set.range l.param
    | .plane => ∀ p, Solves rows p := by
  cases h : classify rows with
  | empty => exact (classify_eq_empty_iff rows).mp h
  | point q =>
    intro p
    rw [← classify_correct, h]
    exact eq_comm
  | line l =>
    refine ⟨l.param_injective, ?_⟩
    ext p
    rw [Set.mem_setOf_eq, ← classify_correct, h]
    rfl
  | plane =>
    intro p
    rw [← classify_correct, h]
    trivial

end Elimination

/-- Package a certified shape in the finite-list / infinite-description format. -/
def Shape.output [Infinite K] {Sol : K × K → Prop} (s : Shape K)
    (h : ∀ p, s.Contains p ↔ Sol p) : ClassificationOutput (K × K) Sol :=
  match s, h with
  | .empty, hs => .finite [] (by
      intro p
      rw [← hs p, ← List.mem_iff_get]
      simp [Contains])
  | .point q, hs => .finite [q] (by
      intro p
      rw [← hs p, ← List.mem_iff_get]
      simp [Contains, eq_comm])
  | .line l, hs =>
    .infinite
      { Parameter := K
        encode := l.param
        sound := fun t ↦ (hs _).mp ⟨t, rfl⟩
        complete := fun p hp ↦ (hs p).mpr hp
        infinite := Set.infinite_range_of_injective l.param_injective }
      (l.param 0) ((hs _).mp ⟨0, rfl⟩)
  | .plane, hs =>
    .infinite
      { Parameter := K × K
        encode := id
        sound := fun p ↦ (hs p).mp trivial
        complete := fun p _ ↦ ⟨p, rfl⟩
        infinite := Set.infinite_range_of_injective Function.injective_id }
      (0, 0) ((hs _).mp trivial)

/-- No supplied branch, rank, or witness is needed. -/
def output [DecidableEq K] [Infinite K] (rows : List (Row K)) :
    ClassificationOutput (K × K) (Solves rows) :=
  (classify rows).output (classify_correct rows)

section PlaneEquations

open MvPolynomial

-- As in Plane.LinearCase, make the singleton support explicit: `Finsupp.single`
-- itself has no executable implementation in this toolchain.
private def unitExp (i : Fin 2) : Fin 2 →₀ ℕ :=
  ⟨{i}, fun j ↦ if i = j then 1 else 0, by intro j; simp [eq_comm]⟩

private theorem unitExp_eq (i : Fin 2) : unitExp i = Finsupp.single i 1 := by
  ext j
  simp [unitExp, Finsupp.single_apply]

/-- Extract the linear coefficients and move the constant to the right hand side.
Use `tryClassify` on unrestricted input: this projection alone ignores higher terms. -/
def readRow (e : PlaneEquation K) : Row K :=
  ⟨e.polynomial.coeff (unitExp 0), e.polynomial.coeff (unitExp 1), -e.polynomial.coeff 0⟩

private theorem affine_support (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ 1) :
    f.support ⊆ {Finsupp.single 0 1, Finsupp.single 1 1, 0} := by
  intro m hm
  have hd : m.degree ≤ 1 := (le_totalDegree hm).trans hf
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with hz | ho
  · simp [(Finsupp.degree_eq_zero_iff m).mp hz]
  · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff m).mp ho
    fin_cases i <;> simp

/-- Total degree at most one suffices; no coefficient expansion is requested. -/
theorem readRow_spec (e : PlaneEquation K) (he : e.polynomial.totalDegree ≤ 1) (p : K × K) :
    (readRow e).Holds p ↔ e.eval p = 0 := by
  rw [PlaneEquation.eval, MvPolynomial.eval_eq', Finset.sum_subset (affine_support _ he)]
  · simp [readRow, Row.Holds, unitExp_eq, Finsupp.single_eq_single_iff, Fin.prod_univ_two,
      eq_neg_iff_add_eq_zero, add_assoc]
  · intro m _ hm
    rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]

variable [DecidableEq K]

/-- The row algorithm solves the original system, not just its projected rows. -/
theorem classify_plane_correct (sys : List (PlaneEquation K))
    (h : ∀ e ∈ sys, e.polynomial.totalDegree ≤ 1) (p : K × K) :
    (classify (sys.map readRow)).Contains p ↔ ∀ e ∈ sys, e.eval p = 0 := by
  rw [classify_correct, Solves, List.forall_mem_map]
  exact forall_congr' fun e ↦ forall_congr' fun he ↦ readRow_spec e (h e he) p

/-- `none` means non-affine input. A contradictory affine system returns `some`
with shape `.empty` and a proof in the original `PlaneEquation.eval` semantics. -/
def tryClassify (sys : List (PlaneEquation K)) :
    Option {s : Shape K // ∀ p, s.Contains p ↔ ∀ e ∈ sys, e.eval p = 0} :=
  if h : ∀ e ∈ sys, e.polynomial.totalDegree ≤ 1 then
    some ⟨classify (sys.map readRow), classify_plane_correct sys h⟩
  else none

theorem tryClassify_isSome (sys : List (PlaneEquation K)) :
    (tryClassify sys).isSome = true ↔ ∀ e ∈ sys, e.polynomial.totalDegree ≤ 1 := by
  unfold tryClassify
  split <;> simp_all

/-- Rejection of a nonlinear input is never an assertion of inconsistency. -/
theorem tryClassify_empty_iff (sys : List (PlaneEquation K)) :
    (tryClassify sys).map Subtype.val = some .empty ↔
      (∀ e ∈ sys, e.polynomial.totalDegree ≤ 1) ∧ ¬ ∃ p, ∀ e ∈ sys, e.eval p = 0 := by
  by_cases h : ∀ e ∈ sys, e.polynomial.totalDegree ≤ 1
  · simp only [tryClassify, dif_pos h, Option.map_some, Option.some.injEq]
    rw [Shape.eq_empty_iff, and_iff_right h]
    simp only [classify_plane_correct sys h]
  · simp [tryClassify, h]

/-- The affine fragment of the system output type used by `Theorem53Data.classify`. -/
def tryOutput [Infinite K] (sys : List (PlaneEquation K)) :
    Option (ClassificationOutput (K × K) (fun p ↦ ∀ e ∈ sys, e.eval p = 0)) :=
  (tryClassify sys).map fun sc ↦ sc.val.output sc.property

theorem tryOutput_isSome [Infinite K] (sys : List (PlaneEquation K)) :
    (tryOutput sys).isSome = true ↔ ∀ e ∈ sys, e.polynomial.totalDegree ≤ 1 := by
  rw [tryOutput, Option.isSome_map, tryClassify_isSome]

end PlaneEquations

end HilbertTenth.LinearSystems
