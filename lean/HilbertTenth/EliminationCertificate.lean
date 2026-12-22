import HilbertTenth.Foundations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Dedup
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.RingTheory.Ideal.Operations

/-!
# Elimination certificates for finite systems over a field

The two power identities certify radical membership in the original equation ideal.
A nonzero scalar times a product of linear factors supplies finite coordinate lists;
only the original equations are tested on the product. No projection oracle is used.
Without splitting, `Polynomial.roots` still gives a semantic finiteness theorem.
-/

namespace HilbertTenth.EliminationCertificate

open Polynomial

abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 2) K

variable {K : Type*} [Field K]

/-- The coordinate convention of `HilbertTenth.PlaneEquation.eval`. -/
def coords (z : K × K) (i : Fin 2) : K := if i = 0 then z.1 else z.2

/-- Simultaneous vanishing of the input equations, not of the eliminants. -/
def zeros (F : Finset (Poly K)) : Set (K × K) :=
  {z | ∀ f ∈ F, MvPolynomial.eval (coords z) f = 0}

variable {F : Finset (Poly K)} {q : Poly K} {z : K × K}
variable {i : Fin 2} {p px py : K[X]} {m n : ℕ} {xs ys : List K}

theorem mem_zeros_iff : z ∈ zeros F ↔ ∀ f ∈ F, z ∈ (PlaneEquation.mk f).solutions := Iff.rfl

/-- Substitute the chosen coordinate variable for the univariate indeterminate. -/
noncomputable def onAxis (i : Fin 2) (p : K[X]) : Poly K :=
  p.eval₂ MvPolynomial.C (MvPolynomial.X i)

theorem eval_onAxis (v : Fin 2 → K) (i : Fin 2) (p : K[X]) :
    MvPolynomial.eval v (onAxis i p) = p.eval (v i) := by
  have h : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id K := by
    ext a
    exact MvPolynomial.eval_C a
  rw [onAxis, Polynomial.hom_eval₂, MvPolynomial.eval_X, h, Polynomial.eval₂_id]

/-- The multipliers need only be specified on the finite system. -/
theorem mem_span_of_combination (g : Poly K → Poly K) (h : q = ∑ f ∈ F, g f * f) :
    q ∈ Ideal.span (F : Set (Poly K)) := by
  rw [h]
  exact Ideal.sum_mem _ fun f hf ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span hf)

theorem mem_span_iff_combination : q ∈ Ideal.span (F : Set (Poly K)) ↔
    ∃ g : Poly K → Poly K, q = ∑ f ∈ F, g f * f := by
  constructor
  · intro h
    obtain ⟨g, _, hg⟩ := (Submodule.mem_span_finset (R := Poly K) (s := F) (x := q)).mp h
    exact ⟨g, hg.symm⟩
  · rintro ⟨g, hg⟩
    exact mem_span_of_combination g hg

theorem mem_radical_of_power_combination (g : Poly K → Poly K)
    (h : q ^ m = ∑ f ∈ F, g f * f) : q ∈ (Ideal.span (F : Set (Poly K))).radical :=
  ⟨m, mem_span_of_combination g h⟩

/-- A positive exponent can always be chosen, even for the unit ideal. -/
theorem mem_radical_iff_power_combination : q ∈ (Ideal.span (F : Set (Poly K))).radical ↔
    ∃ m : ℕ, 0 < m ∧ ∃ g : Poly K → Poly K, q ^ m = ∑ f ∈ F, g f * f := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, Nat.succ_pos n, mem_span_iff_combination.mp ?_⟩
    rw [pow_succ]
    exact Ideal.mul_mem_right _ _ hn
  · rintro ⟨m, _, g, h⟩
    exact mem_radical_of_power_combination g h

theorem eval_zero_of_mem_span (hz : z ∈ zeros F) (hq : q ∈ Ideal.span (F : Set (Poly K))) :
    MvPolynomial.eval (coords z) q = 0 := by
  obtain ⟨g, rfl⟩ := mem_span_iff_combination.mp hq
  rw [map_sum]
  exact Finset.sum_eq_zero fun f hf ↦ by rw [map_mul, hz f hf, mul_zero]

theorem root_of_mem_radical (hz : z ∈ zeros F)
    (hp : onAxis i p ∈ (Ideal.span (F : Set (Poly K))).radical) :
    p.eval (coords z i) = 0 := by
  obtain ⟨n, hn⟩ := hp
  have h := eval_zero_of_mem_span hz hn
  rw [map_pow, eval_onAxis] at h
  exact eq_zero_of_pow_eq_zero h

theorem covers_of_mem_radical (hx : onAxis 0 px ∈ (Ideal.span (F : Set (Poly K))).radical)
    (hy : onAxis 1 py ∈ (Ideal.span (F : Set (Poly K))).radical) (hz : z ∈ zeros F) :
    px.eval z.1 = 0 ∧ py.eval z.2 = 0 :=
  ⟨root_of_mem_radical hz hx, root_of_mem_radical hz hy⟩

theorem covers_of_mem_span (hx : onAxis 0 px ∈ Ideal.span (F : Set (Poly K)))
    (hy : onAxis 1 py ∈ Ideal.span (F : Set (Poly K))) (hz : z ∈ zeros F) :
    px.eval z.1 = 0 ∧ py.eval z.2 = 0 :=
  covers_of_mem_radical (Ideal.le_radical hx) (Ideal.le_radical hy) hz

/-- A polynomial identity, not a root-coverage hypothesis. The list may repeat roots;
its empty case represents nonzero constants. The scalar need not be one. -/
structure LinearFactors (p : K[X]) (xs : List K) : Prop where
  ne_zero : p ≠ 0
  factorization : ∃ c : K, p = C c * (xs.map fun a ↦ X - C a).prod

theorem LinearFactors.eval_eq_zero_iff (h : LinearFactors p xs) (x : K) :
    p.eval x = 0 ↔ x ∈ xs := by
  obtain ⟨hp, c, he⟩ := h
  have hc : c ≠ 0 := by
    rintro rfl
    simp [he] at hp
  rw [he, eval_mul, eval_C, eval_list_prod, mul_eq_zero, or_iff_right hc, List.prod_eq_zero_iff]
  simp [List.mem_map, sub_eq_zero]

theorem mem_candidates_of_mem_radical
    (hx : onAxis 0 px ∈ (Ideal.span (F : Set (Poly K))).radical)
    (hy : onAxis 1 py ∈ (Ideal.span (F : Set (Poly K))).radical)
    (fx : LinearFactors px xs) (fy : LinearFactors py ys) (hz : z ∈ zeros F) :
    z.1 ∈ xs ∧ z.2 ∈ ys := by
  obtain ⟨hxz, hyz⟩ := covers_of_mem_radical hx hy hz
  exact ⟨(fx.eval_eq_zero_iff _).mp hxz, (fy.eval_eq_zero_iff _).mp hyz⟩

theorem mem_candidates_of_combinations (gx gy : Poly K → Poly K)
    (hx : onAxis 0 px ^ m = ∑ f ∈ F, gx f * f) (hy : onAxis 1 py ^ n = ∑ f ∈ F, gy f * f)
    (fx : LinearFactors px xs) (fy : LinearFactors py ys) (hz : z ∈ zeros F) :
    z.1 ∈ xs ∧ z.2 ∈ ys :=
  mem_candidates_of_mem_radical (mem_radical_of_power_combination gx hx)
    (mem_radical_of_power_combination gy hy) fx fy hz

/-- Compute the same value as the ring homomorphism without compiling its ring structure. -/
def value (z : K × K) (f : Poly K) : K :=
  ∑ d ∈ f.support, f.coeff d * ∏ i ∈ d.support, coords z i ^ d i

theorem value_eq_eval (z : K × K) (f : Poly K) :
    value z f = MvPolynomial.eval (coords z) f := rfl

section Filter

variable [DecidableEq K]

/-- Retain precisely those candidate pairs that satisfy every original equation. -/
def filterGrid (F : Finset (Poly K)) (s t : Finset K) : Finset (K × K) :=
  (s ×ˢ t).filter fun z ↦ ∀ f ∈ F, value z f = 0

theorem mem_filterGrid {s t : Finset K} :
    z ∈ filterGrid F s t ↔ (z.1 ∈ s ∧ z.2 ∈ t) ∧ z ∈ zeros F := by
  simp only [filterGrid, Finset.mem_filter, Finset.mem_product, value_eq_eval, zeros,
    Set.mem_setOf_eq]

/-- The proof-only root multisets suffice even when the eliminants do not split over `K`. -/
theorem filterGrid_roots_eq_zeros (hpx : px ≠ 0) (hpy : py ≠ 0)
    (hx : onAxis 0 px ∈ (Ideal.span (F : Set (Poly K))).radical)
    (hy : onAxis 1 py ∈ (Ideal.span (F : Set (Poly K))).radical) :
    (filterGrid F px.roots.toFinset py.roots.toFinset : Set (K × K)) = zeros F := by
  ext z
  rw [Finset.mem_coe, mem_filterGrid]
  refine ⟨And.right, fun hz ↦ ⟨?_, hz⟩⟩
  simpa only [Multiset.mem_toFinset, Polynomial.mem_roots hpx, Polynomial.mem_roots hpy,
    Polynomial.IsRoot.def] using covers_of_mem_radical hx hy hz

theorem filterGrid_eq_zeros_of_mem_radical
    (hx : onAxis 0 px ∈ (Ideal.span (F : Set (Poly K))).radical)
    (hy : onAxis 1 py ∈ (Ideal.span (F : Set (Poly K))).radical)
    (fx : LinearFactors px xs) (fy : LinearFactors py ys) :
    (filterGrid F xs.toFinset ys.toFinset : Set (K × K)) = zeros F := by
  ext z
  rw [Finset.mem_coe, mem_filterGrid, List.mem_toFinset, List.mem_toFinset]
  exact ⟨And.right, fun hz ↦ ⟨mem_candidates_of_mem_radical hx hy fx fy hz, hz⟩⟩

/-- Direct certificate interface: two power identities and two factorizations. -/
theorem filterGrid_eq_zeros_of_combinations (gx gy : Poly K → Poly K)
    (hx : onAxis 0 px ^ m = ∑ f ∈ F, gx f * f) (hy : onAxis 1 py ^ n = ∑ f ∈ F, gy f * f)
    (fx : LinearFactors px xs) (fy : LinearFactors py ys) :
    (filterGrid F xs.toFinset ys.toFinset : Set (K × K)) = zeros F :=
  filterGrid_eq_zeros_of_mem_radical (mem_radical_of_power_combination gx hx)
    (mem_radical_of_power_combination gy hy) fx fy

/-- An executable list interface: remove multiplicities before enumerating the product. -/
def filterList (F : Finset (Poly K)) (xs ys : List K) : List (K × K) :=
  (xs.dedup ×ˢ ys.dedup).filter fun z ↦ decide (∀ f ∈ F, value z f = 0)

theorem filterList_nodup (F : Finset (Poly K)) (xs ys : List K) :
    (filterList F xs ys).Nodup :=
  List.Nodup.filter _ ((List.nodup_dedup xs).product (List.nodup_dedup ys))

theorem mem_filterList : z ∈ filterList F xs ys ↔ z ∈ filterGrid F xs.toFinset ys.toFinset := by
  rcases z with ⟨x, y⟩
  simp only [filterList, List.mem_filter, List.mem_product, List.mem_dedup, decide_eq_true_eq,
    filterGrid, Finset.mem_filter, Finset.mem_product, List.mem_toFinset]

theorem finiteListComplete_of_combinations (gx gy : Poly K → Poly K)
    (hx : onAxis 0 px ^ m = ∑ f ∈ F, gx f * f) (hy : onAxis 1 py ^ n = ∑ f ∈ F, gy f * f)
    (fx : LinearFactors px xs) (fy : LinearFactors py ys) :
    FiniteListComplete (K × K) (fun z ↦ z ∈ zeros F) (filterList F xs ys) := by
  intro z
  rw [← List.mem_iff_get, mem_filterList, ← Finset.mem_coe,
    filterGrid_eq_zeros_of_combinations gx gy hx hy fx fy]

/-- Feed the verified finite list to the number-field classification interface. -/
def classify (gx gy : Poly K → Poly K)
    (hx : onAxis 0 px ^ m = ∑ f ∈ F, gx f * f) (hy : onAxis 1 py ^ n = ∑ f ∈ F, gy f * f)
    (fx : LinearFactors px xs) (fy : LinearFactors py ys) :
    ClassificationOutput (K × K) (fun z ↦ z ∈ zeros F) :=
  .finite (filterList F xs ys) (finiteListComplete_of_combinations gx gy hx hy fx fy)

end Filter

/-- Finiteness itself needs neither decidable equality nor explicit factorizations. -/
theorem zeros_finite (hpx : px ≠ 0) (hpy : py ≠ 0)
    (hx : onAxis 0 px ∈ (Ideal.span (F : Set (Poly K))).radical)
    (hy : onAxis 1 py ∈ (Ideal.span (F : Set (Poly K))).radical) : (zeros F).Finite := by
  classical
  rw [← filterGrid_roots_eq_zeros hpx hpy hx hy]
  exact Finset.finite_toSet _

end HilbertTenth.EliminationCertificate
