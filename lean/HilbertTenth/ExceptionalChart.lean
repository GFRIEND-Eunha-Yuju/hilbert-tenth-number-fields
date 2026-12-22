import HilbertTenth.Foundations
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Recovering affine solutions from a normalization chart

The input is pointwise data on two opens, not a map on exceptional fibres. Neither
finite table has to consist of solutions. In particular the downstairs table is
checked against the *original* polynomial, independently of any rational lifts.
Constructing a normalization and finding the finite candidate tables are separate tasks.
-/

namespace HilbertTenth

universe u v

/-- The maps and their inverse laws are required only after the two independent deletions.
`test` is an explicit Boolean test, certified against `PlaneEquation.eval`. -/
structure ExceptionalChart {K : Type u} [CommSemiring K] (e : PlaneEquation K)
    {α : Type v} (C : Set α) where
  bad : Finset α
  candidates : Finset (K × K)
  test : K × K → Bool
  test_spec : ∀ p, test p = true ↔ e.eval p = 0
  forward : ↥(C \ (bad : Set α)) → ↥(e.solutions \ (candidates : Set (K × K)))
  inverse : ↥(e.solutions \ (candidates : Set (K × K))) → ↥(C \ (bad : Set α))
  left_inv : Function.LeftInverse inverse forward
  right_inv : Function.RightInverse inverse forward

namespace ExceptionalChart

variable {K : Type u} [CommSemiring K] {e : PlaneEquation K}

section Chart

variable {α : Type v} {C : Set α} (d : ExceptionalChart e C)

/-- The surviving rational points upstairs. -/
abbrev source : Set α := C \ (d.bad : Set α)

/-- The finite table to add downstairs, without ever consulting the inverse map. -/
def exceptions : Finset (K × K) := d.candidates.filter fun p ↦ d.test p = true

@[simp] theorem mem_exceptions (p : K × K) :
    p ∈ d.exceptions ↔ p ∈ d.candidates ∧ p ∈ e.solutions := by
  rw [exceptions, Finset.mem_filter, d.test_spec, PlaneEquation.mem_solutions]

/-- Forget only the target proof; the domain of this map is still the open. -/
def point (q : d.source) : K × K := (d.forward q).val

theorem point_injective : Function.Injective d.point := by
  intro q r h
  exact d.left_inv.injective (Subtype.ext h)

theorem range_point : Set.range d.point = e.solutions \ (d.candidates : Set (K × K)) := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact (d.forward q).property
  · intro hp
    exact ⟨d.inverse ⟨p, hp⟩, congrArg Subtype.val (d.right_inv ⟨p, hp⟩)⟩

theorem disjoint : Disjoint (d.exceptions : Set (K × K)) (Set.range d.point) := by
  rw [d.range_point]
  exact Set.disjoint_left.mpr fun p hp h ↦ h.2 ((d.mem_exceptions p).mp hp).1

/-- No surjectivity on the missing fibres is assumed. -/
theorem solutions_eq : e.solutions = (d.exceptions : Set (K × K)) ∪ Set.range d.point := by
  rw [d.range_point]
  ext p
  simp only [Set.mem_union, Finset.mem_coe, mem_exceptions, Set.mem_diff]
  constructor
  · intro hp
    by_cases h : p ∈ d.candidates
    · exact Or.inl ⟨h, hp⟩
    · exact Or.inr ⟨hp, h⟩
  · exact fun h ↦ h.elim And.right And.left

/-- Any fibre relation agreeing with the chart on the open may be used here. -/
theorem no_lift_mem (R : α → K × K → Prop) (graph : ∀ q, R q.val (d.point q))
    {p : K × K} (hp : p ∈ e.solutions) (miss : ¬ ∃ a ∈ C, R a p) : p ∈ d.exceptions := by
  rw [d.solutions_eq] at hp
  rcases hp with h | ⟨q, rfl⟩
  · exact h
  · exact (miss ⟨q.val, q.property.1, graph q⟩).elim

theorem finite_open_iff : e.solutions.Finite ↔ d.source.Finite := by
  rw [d.solutions_eq, Set.finite_union, Set.finite_range_iff d.point_injective,
    Set.finite_coe_iff, and_iff_right d.exceptions.finite_toSet]

theorem infinite_open_iff : e.solutions.Infinite ↔ d.source.Infinite :=
  not_congr d.finite_open_iff

include d in
theorem finite_iff : e.solutions.Finite ↔ C.Finite :=
  d.finite_open_iff.trans ⟨fun h ↦ h.of_diff d.bad.finite_toSet,
    fun h ↦ h.subset fun _ hx ↦ hx.1⟩

include d in
theorem infinite_iff : e.solutions.Infinite ↔ C.Infinite := not_congr d.finite_iff

section Search

variable [DecidableEq K] [DecidablePred (· ∈ d.source)]

/-- A finite search upstairs may contain junk and omit the whole deleted locus. -/
def recover (s : Finset α) : Finset (K × K) :=
  d.exceptions ∪ (s.subtype (· ∈ d.source)).image d.point

theorem mem_recover (s : Finset α) (p : K × K) :
    p ∈ d.recover s ↔ p ∈ d.exceptions ∨ ∃ q : d.source, q.val ∈ s ∧ d.point q = p := by
  simp only [recover, Finset.mem_union, Finset.mem_image, Finset.mem_subtype]

theorem recover_sound (s : Finset α) : (d.recover s : Set (K × K)) ⊆ e.solutions := by
  intro p hp
  rcases (d.mem_recover s p).mp hp with he | ⟨q, _, rfl⟩
  · exact ((d.mem_exceptions p).mp he).2
  · exact (d.forward q).property.1

/-- Coverage of the open is both sufficient and necessary. -/
theorem recover_eq_iff (s : Finset α) :
    (d.recover s : Set (K × K)) = e.solutions ↔ d.source ⊆ (s : Set α) := by
  constructor
  · intro h a ha
    let q : d.source := ⟨a, ha⟩
    have hp : d.point q ∈ d.recover s := (Set.ext_iff.mp h _).mpr (d.forward q).property.1
    rcases (d.mem_recover s _).mp hp with he | ⟨r, hr, eq⟩
    · exact ((d.forward q).property.2 ((d.mem_exceptions _).mp he).1).elim
    · obtain rfl := d.point_injective eq
      exact hr
  · intro cover
    refine Set.Subset.antisymm (d.recover_sound s) ?_
    intro p hp
    rw [d.solutions_eq] at hp
    apply (d.mem_recover s p).mpr
    rcases hp with he | ⟨q, rfl⟩
    · exact Or.inl he
    · exact Or.inr ⟨q, cover q.property, rfl⟩

end Search
end Chart

section Output

-- Foundations puts a parameter type in the same universe as the points it describes.
variable {α : Type u} {C : Set α} (d : ExceptionalChart e C)

/-- Retain the original parameters away from `bad`, and add a separate finite summand.
No injectivity of the original parametrization is required. -/
def encode (r : ParameterDescription α (· ∈ C)) :
    ({t : r.Parameter // r.encode t ∉ d.bad} ⊕ ↥d.exceptions) → K × K
  | .inl t => d.point ⟨r.encode t.val, r.sound t.val, t.property⟩
  | .inr p => p.val

theorem range_encode (r : ParameterDescription α (· ∈ C)) :
    Set.range (d.encode r) = e.solutions := by
  ext p
  constructor
  · rintro ⟨t | x, rfl⟩
    · exact (d.forward ⟨r.encode t.val, r.sound t.val, t.property⟩).property.1
    · exact ((d.mem_exceptions _).mp x.property).2
  · intro hp
    rw [d.solutions_eq] at hp
    rcases hp with he | ⟨q, rfl⟩
    · exact ⟨.inr ⟨p, he⟩, rfl⟩
    · obtain ⟨t, ht⟩ := r.complete q.val q.property.1
      have h : r.encode t ∉ d.bad := by rw [ht]; exact q.property.2
      exact ⟨.inl ⟨t, h⟩, congrArg d.point (Subtype.ext ht)⟩

def transferDescription (r : ParameterDescription α (· ∈ C)) :
    ParameterDescription (K × K) (· ∈ e.solutions) where
  Parameter := {t : r.Parameter // r.encode t ∉ d.bad} ⊕ ↥d.exceptions
  encode := d.encode r
  sound := by
    intro t
    rw [← d.range_encode r]
    exact Set.mem_range_self t
  complete := by
    intro x hx
    exact (Set.ext_iff.mp (d.range_encode r) x).mpr hx
  infinite := by
    rw [d.range_encode r]
    exact d.infinite_iff.mpr r.infinite_solutions

/-- Semantic transport of both output modes. The old witness might be deleted, so in
the infinite branch we choose a surviving point, not an arbitrary lift downstairs. -/
noncomputable def transfer : ClassificationOutput α (· ∈ C) →
    ClassificationOutput (K × K) (· ∈ e.solutions) := by
  classical
  intro input
  cases input with
  | finite xs hx =>
    have cover : d.source ⊆ (xs.toFinset : Set α) := by
      intro a ha
      exact List.mem_toFinset.mpr (List.mem_iff_get.mpr ((hx a).mp ha.1))
    refine .finite (d.recover xs.toFinset).toList ?_
    intro p
    rw [← List.mem_iff_get, Finset.mem_toList]
    exact (Set.ext_iff.mp ((d.recover_eq_iff _).mpr cover) p).symm
  | infinite r _ _ =>
    have h := (r.infinite_solutions.diff d.bad.finite_toSet).nonempty
    let q : d.source := ⟨h.choose, h.choose_spec⟩
    exact .infinite (d.transferDescription r) (d.point q) (d.forward q).property.1

end Output
end ExceptionalChart
end HilbertTenth

namespace HilbertTenth.ExceptionalChart.IsolatedNode

open MvPolynomial

/-- `Y² + X² - X³ = 0`, with the independent variables ordered as `(X,Y)`. -/
noncomputable def equation : PlaneEquation ℚ :=
  ⟨X (1 : Fin 2) ^ 2 + X (0 : Fin 2) ^ 2 - X (0 : Fin 2) ^ 3⟩

@[simp] theorem eval_equation (p : ℚ × ℚ) :
    equation.eval p = p.2 ^ 2 + p.1 ^ 2 - p.1 ^ 3 := by
  simp [PlaneEquation.eval, equation]

theorem origin_mem : (0, 0) ∈ equation.solutions := by simp

/-- Both partial derivatives of the original polynomial vanish at the origin. -/
theorem origin_singular (i : Fin 2) :
    eval (fun _ ↦ (0 : ℚ)) (pderiv i equation.polynomial) = 0 := by
  simp [equation]

/-- The affine normalization parameter is the slope `t = Y / X` off the origin. -/
def param (t : ℚ) : ℚ × ℚ := (t ^ 2 + 1, t * (t ^ 2 + 1))

def slope (p : ℚ × ℚ) : ℚ := p.2 / p.1

theorem param_mem (t : ℚ) : param t ∈ equation.solutions := by
  rw [PlaneEquation.mem_solutions, eval_equation]
  simp only [param]
  ring

theorem param_fst_ne_zero (t : ℚ) : (param t).1 ≠ 0 :=
  (add_pos_of_nonneg_of_pos (sq_nonneg t) zero_lt_one).ne'

/-- Even the *whole* rational parameter line, before any deletions, misses this solution. -/
theorem origin_no_lift : ¬ ∃ t : ℚ, param t = (0, 0) := by
  rintro ⟨t, h⟩
  exact param_fst_ne_zero t (congrArg Prod.fst h)

theorem slope_param (t : ℚ) : slope (param t) = t :=
  mul_div_cancel_right₀ t (param_fst_ne_zero t)

theorem param_slope {p : ℚ × ℚ} (hp : p ∈ equation.solutions) (hne : p ≠ (0, 0)) :
    param (slope p) = p := by
  obtain ⟨x, y⟩ := p
  rw [PlaneEquation.mem_solutions, eval_equation] at hp
  change y ^ 2 + x ^ 2 - x ^ 3 = 0 at hp
  have hx : x ≠ 0 := by
    rintro rfl
    have hy : y = 0 := by simpa [sq_eq_zero_iff] using hp
    exact hne (Prod.ext rfl hy)
  have h : (y / x) ^ 2 + 1 = x := by
    rw [div_pow, div_add_one (pow_ne_zero 2 hx), sub_eq_zero.mp hp,
      pow_succ x 2, mul_div_cancel_left₀ _ (pow_ne_zero 2 hx)]
  simp only [param, slope, h, div_mul_cancel₀ _ hx]

/-- Include the spurious candidate `(0,1)` to exercise the polynomial filter. -/
def chart : ExceptionalChart equation (Set.univ : Set ℚ) where
  bad := ∅
  candidates := {(0, 0), (0, 1)}
  test p := decide (p.2 ^ 2 + p.1 ^ 2 - p.1 ^ 3 = 0)
  test_spec p := by rw [decide_eq_true_eq, eval_equation]
  forward t := ⟨param t.val, param_mem t.val, by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> exact param_fst_ne_zero t.val (congrArg Prod.fst h)⟩
  inverse p := ⟨slope p.val, Set.mem_univ _, by simp⟩
  left_inv t := Subtype.ext (slope_param t.val)
  right_inv p := Subtype.ext (param_slope p.property.1 (by
    intro h
    exact p.property.2 (by simp [h])))

theorem origin_retained : (0, 0) ∈ chart.exceptions := by
  apply chart.no_lift_mem (fun t p ↦ param t = p) (fun _ ↦ rfl) origin_mem
  rintro ⟨t, _, ht⟩
  exact origin_no_lift ⟨t, ht⟩

theorem exceptions_eq : chart.exceptions = {(0, 0)} := by
  ext p
  rw [Finset.mem_singleton]
  constructor
  · intro hp
    obtain ⟨hc, he⟩ := (chart.mem_exceptions p).mp hp
    rw [show chart.candidates = {(0, 0), (0, 1)} from rfl, Finset.mem_insert,
      Finset.mem_singleton] at hc
    rcases hc with h | rfl
    · exact h
    · simp at he
  · rintro rfl
    exact origin_retained

theorem range_point_eq : Set.range chart.point = Set.range param := by
  ext p
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t.val, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨⟨t, Set.mem_univ _, by simp [chart]⟩, ht⟩

theorem solutions_eq : equation.solutions = {(0, 0)} ∪ Set.range param := by
  rw [chart.solutions_eq, exceptions_eq, Finset.coe_singleton, range_point_eq]

theorem solutions_infinite : equation.solutions.Infinite :=
  chart.infinite_iff.mpr Set.infinite_univ

end HilbertTenth.ExceptionalChart.IsolatedNode
