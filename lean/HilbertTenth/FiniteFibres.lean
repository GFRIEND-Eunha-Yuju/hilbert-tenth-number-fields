import HilbertTenth.Foundations
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots

/-!
# Exact enumeration over finitely many vertical fibres

`fibre f x` substitutes the first coordinate of `f.polynomial`, leaving the second
as the univariate indeterminate. `rootList` is a mathematical witness only.
`search`, `RootCertificate.check`, `checkAll` and `solve?` are executable; none
extracts a list from `Polynomial.roots`. A checked fibre factorization need not
split completely. Only the global conclusion needs `CoversX`.
-/

namespace HilbertTenth.FiniteFibres

open Polynomial

universe u
variable {K : Type u} [Field K] [DecidableEq K]

/-! ## Computable specialization -/

/-- The supplied support is an upper bound: coefficients may cancel after substitution. -/
private def sparse (s : Finset ℕ) (a : ℕ → K) (hs : ∀ n, a n ≠ 0 → n ∈ s) : K[X] :=
  ⟨AddMonoidAlgebra.ofCoeff {
    support := s.filter fun n => a n ≠ 0
    toFun := a
    mem_support_toFun := by
      intro n
      rw [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨hs n h, h⟩⟩ }⟩

/-- `f(x,Y)` in `K[Y]` (written `K[X]` by Mathlib), grouped by the exponent of `Y`. -/
def fibre (f : PlaneEquation K) (x : K) : K[X] :=
  sparse (f.polynomial.support.image fun d => d 1)
    (fun n => ∑ d ∈ f.polynomial.support, if n = d 1 then f.polynomial.coeff d * x ^ d 0 else 0)
    (by
      intro n h
      by_contra hn
      apply h
      exact Finset.sum_eq_zero fun d hd => if_neg fun e => hn (Finset.mem_image.mpr ⟨d, hd, e.symm⟩))

theorem coeff_fibre (f : PlaneEquation K) (x : K) (n : ℕ) :
    (fibre f x).coeff n = ∑ d ∈ f.polynomial.support,
      if n = d 1 then f.polynomial.coeff d * x ^ d 0 else 0 := rfl

/-- This is a polynomial identity, not just equality of functions on a possibly finite field. -/
theorem fibre_eq_eval₂ (f : PlaneEquation K) (x : K) :
    fibre f x = MvPolynomial.eval₂ C (fun i => if i = (0 : Fin 2) then C x else X)
      f.polynomial := by
  ext n
  rw [coeff_fibre, MvPolynomial.eval₂_eq', finsetSum_coeff]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_two]
  change _ = (C (f.polynomial.coeff d) * (C x ^ d 0 * X ^ d 1)).coeff n
  rw [← mul_assoc, ← C_pow, ← map_mul, coeff_C_mul_X_pow]

@[simp] theorem eval_fibre (f : PlaneEquation K) (x y : K) :
    (fibre f x).eval y = f.eval (x, y) := by
  have hc : (evalRingHom y).comp C = RingHom.id K := by
    ext a
    exact eval_C
  rw [fibre_eq_eval₂, ← coe_evalRingHom, MvPolynomial.eval₂_comp_left, hc]
  have hv : (evalRingHom y) ∘ (fun i => if i = (0 : Fin 2) then C x else X) =
      (fun i => if i = (0 : Fin 2) then x else y) := by
    funext i
    by_cases h : i = 0 <;> simp [h]
  rw [hv, MvPolynomial.eval₂_id]
  rfl

/-! ## Mathematical root lists and the executable search -/

/-- For a zero polynomial this list is empty, hence the nonzero hypothesis below. -/
noncomputable def rootList (f : PlaneEquation K) (x : K) : List K := (fibre f x).roots.toList

theorem rootList_length_le (f : PlaneEquation K) (x : K) :
    (rootList f x).length ≤ (fibre f x).natDegree := by
  simpa only [rootList, Multiset.length_toList] using (card_roots' (fibre f x))

theorem mem_rootList {f : PlaneEquation K} {x : K} (h : fibre f x ≠ 0) (y : K) :
    y ∈ rootList f x ↔ f.eval (x, y) = 0 := by
  rw [rootList, Multiset.mem_toList, Polynomial.mem_roots h, IsRoot, eval_fibre]

/-- Extra candidates are allowed. Test each ordinate on its own fibre, then remove
repetitions arising from repeated abscissae or multiple roots. -/
def search (f : PlaneEquation K) (xs : List K) (ys : K → List K) : List (K × K) :=
  (xs.flatMap fun x =>
    let p := fibre f x
    ((ys x).filter fun y => decide (p.eval y = 0)).map fun y => (x, y)).dedup

theorem search_nodup (f : PlaneEquation K) (xs : List K) (ys : K → List K) :
    (search f xs ys).Nodup := List.nodup_dedup _

theorem mem_search (f : PlaneEquation K) (xs : List K) (ys : K → List K) (p : K × K) :
    p ∈ search f xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys p.1 ∧ p ∈ f.solutions := by
  rcases p with ⟨x, y⟩
  simp only [search, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq, eval_fibre, Prod.mk.injEq, PlaneEquation.mem_solutions]
  constructor
  · rintro ⟨_, hx, _, ⟨hy, hz⟩, rfl, rfl⟩
    exact ⟨hx, hy, hz⟩
  · rintro ⟨hx, hy, hz⟩
    exact ⟨x, hx, y, ⟨hy, hz⟩, rfl, rfl⟩

variable {f : PlaneEquation K} {xs : List K} {ys : K → List K}

/-- One-sided coverage of the univariate roots suffices. No assumption is needed off `xs`. -/
theorem mem_search_of_cover (hn : ∀ x ∈ xs, fibre f x ≠ 0)
    (hy : ∀ x ∈ xs, ∀ y ∈ rootList f x, y ∈ ys x) (p : K × K) :
    p ∈ search f xs ys ↔ p.1 ∈ xs ∧ p ∈ f.solutions := by
  rw [mem_search]
  refine ⟨fun h => ⟨h.1, h.2.2⟩, ?_⟩
  rintro ⟨hx, hp⟩
  exact ⟨hx, hy _ hx _ ((mem_rootList (hn _ hx) _).mpr hp), hp⟩

theorem mem_search_rootList (hn : ∀ x ∈ xs, fibre f x ≠ 0) (p : K × K) :
    p ∈ search f xs (rootList f) ↔ p.1 ∈ xs ∧ p ∈ f.solutions :=
  mem_search_of_cover hn (fun _ _ _ h => h) p

/-- Only first coordinates must be bounded upstream, not the solution pairs. -/
def CoversX (f : PlaneEquation K) (xs : List K) : Prop := ∀ p ∈ f.solutions, p.1 ∈ xs

theorem solutions_finite (hx : CoversX f xs) (hn : ∀ x ∈ xs, fibre f x ≠ 0) :
    f.solutions.Finite := by
  apply (search f xs (rootList f)).toFinset.finite_toSet.subset
  intro p hp
  exact List.mem_toFinset.mpr ((mem_search_rootList hn p).mpr ⟨hx p hp, hp⟩)

/-! ## Checking a univariate factorization

Use coefficient arrays for the linear-factor products: the general ring operations on
`Polynomial` would make the checker noncomputable. The identities below relate the
arrays to actual multiplication in `K[X]`.
-/

private def dense (n : ℕ) (v : Fin n → K) : K[X] := ⟨(List.ofFn v).toFinsupp⟩

private theorem dense_eq {n : ℕ} {v : Fin n → K} {p : K[X]} (hn : p.natDegree < n)
    (hv : ∀ i : Fin n, v i = p.coeff i) : dense n v = p := by
  change ofFn n v = p
  have he : v = toFn n p := funext hv
  rw [he, ofFn_comp_toFn_eq_id_of_natDegree_lt hn]

private theorem dense_const (a : K) : dense 1 (fun _ => a) = C a := by
  apply dense_eq
  · rw [natDegree_C]; exact Nat.zero_lt_one
  · intro i
    rw [coeff_C, if_pos (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))]

private def linearStep (a : K) (q : K[X]) : K[X] :=
  dense (q.natDegree + 2) fun i =>
    (match i.val with | 0 => 0 | n + 1 => q.coeff n) - a * q.coeff i.val

private theorem linearStep_eq (a : K) (q : K[X]) : linearStep a q = (X - C a) * q := by
  apply dense_eq
  · apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X_sub_C, add_comm 1]
    exact Nat.lt_succ_self _
  · rintro ⟨n, _⟩
    rw [sub_mul, coeff_sub, coeff_C_mul]
    cases n <;> simp [coeff_X_mul]

/-- A list of linear factors, with multiplicities, and a residual polynomial. A
nonconstant residual requires a proof, not an oracle decision about arbitrary fields.
Since `roots 0 = 0`, the checker below separately rejects the zero polynomial. -/
structure RootCertificate (K : Type u) [Field K] where
  roots : List K
  cofactor : K[X]
  cofactor_roots : cofactor.roots = 0

namespace RootCertificate

/-- Raw split input, including the constant-polynomial case `rs = []`. No proof
or factorization algorithm is required to construct it, even for a bad guess. -/
def split (a : K) (rs : List K) : RootCertificate K where
  roots := rs
  cofactor := dense 1 (fun _ => a)
  cofactor_roots := by rw [dense_const, roots_C]

/-- Reconstruct the claimed polynomial from the linear factors and the cofactor. -/
def expand (c : RootCertificate K) : K[X] := c.roots.foldr linearStep c.cofactor

theorem expand_eq (c : RootCertificate K) :
    c.expand = ((c.roots : Multiset K).map fun a => X - C a).prod * c.cofactor := by
  rw [expand, Multiset.map_coe, Multiset.prod_coe]
  induction c.roots with
  | nil => simp
  | cons a rs ih => rw [List.foldr_cons, linearStep_eq, ih, List.map_cons, List.prod_cons, mul_assoc]

/-- Check equality of polynomials, not just sample values. -/
def check (c : RootCertificate K) (p : K[X]) : Bool := decide (p.support.Nonempty ∧ p = c.expand)

theorem check_iff (c : RootCertificate K) (p : K[X]) :
    c.check p = true ↔ p ≠ 0 ∧ p = ((c.roots : Multiset K).map fun a => X - C a).prod * c.cofactor := by
  rw [check, decide_eq_true_eq, support_nonempty, expand_eq]

theorem check_split_iff (p : K[X]) (a : K) (rs : List K) :
    (split a rs).check p = true ↔ a ≠ 0 ∧ p = C a * (rs.map fun r => X - C r).prod := by
  have hc : (split a rs).cofactor = C a := dense_const a
  have hm : (rs.map fun r => X - C r).prod ≠ 0 := by
    simpa only [Multiset.map_coe, Multiset.prod_coe] using
      (monic_multisetProd_X_sub_C (rs : Multiset K)).ne_zero
  rw [check_iff, hc, mul_comm _ (C a), Multiset.map_coe, Multiset.prod_coe]
  change (p ≠ 0 ∧ p = C a * (rs.map fun r => X - C r).prod) ↔ _
  constructor
  · rintro ⟨hp, rfl⟩
    exact ⟨C_ne_zero.mp (left_ne_zero_of_mul hp), rfl⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨mul_ne_zero (C_ne_zero.mpr ha) hm, rfl⟩

/-- A successful check recovers the entire multiset, including repeated roots. -/
theorem check_spec {c : RootCertificate K} {p : K[X]} (h : c.check p = true) :
    p ≠ 0 ∧ p.roots = (c.roots : Multiset K) := by
  obtain ⟨hp, he⟩ := (check_iff c p).mp h
  refine ⟨hp, ?_⟩
  rw [he] at hp ⊢
  rw [roots_mul hp, roots_multiset_prod_X_sub_C, c.cofactor_roots, add_zero]

/-- Existence does not require splitting over `K`; it does not compute a factorization. -/
theorem exists_check_iff (p : K[X]) : (∃ c : RootCertificate K, c.check p = true) ↔ p ≠ 0 := by
  constructor
  · rintro ⟨c, h⟩
    exact (check_spec h).1
  · intro hp
    obtain ⟨q, hq, _, hr⟩ := exists_prod_multiset_X_sub_C_mul p
    refine ⟨⟨p.roots.toList, q, hr⟩, (check_iff _ _).mpr ⟨hp, ?_⟩⟩
    change p = ((p.roots.toList : Multiset K).map fun a => X - C a).prod * q
    rw [Multiset.coe_toList, hq]

end RootCertificate

/-! ## From checked fibres to the finite branch in `HilbertTenth.Foundations` -/

/-- Check only the fibres actually requested. -/
def checkAll (f : PlaneEquation K) (xs : List K) (cs : K → RootCertificate K) : Bool :=
  xs.all fun x => (cs x).check (fibre f x)

theorem checkAll_iff (f : PlaneEquation K) (xs : List K) (cs : K → RootCertificate K) :
    checkAll f xs cs = true ↔ ∀ x ∈ xs, (cs x).check (fibre f x) = true :=
  List.all_eq_true

/-- Characterize when there can be certificates, without turning existence into an algorithm. -/
theorem exists_checkAll_iff (f : PlaneEquation K) (xs : List K) :
    (∃ cs : K → RootCertificate K, checkAll f xs cs = true) ↔ ∀ x ∈ xs, fibre f x ≠ 0 := by
  constructor
  · rintro ⟨cs, hc⟩ x hx
    exact (RootCertificate.check_spec ((checkAll_iff _ _ _).mp hc x hx)).1
  · intro hn
    have h : ∀ x, ∃ c : RootCertificate K, x ∈ xs → c.check (fibre f x) = true := by
      intro x
      by_cases hx : x ∈ xs
      · obtain ⟨c, hc⟩ := (RootCertificate.exists_check_iff _).mpr (hn x hx)
        exact ⟨c, fun _ => hc⟩
      · exact ⟨RootCertificate.split 1 [], fun h => (hx h).elim⟩
    obtain ⟨cs, hc⟩ := Classical.axiomOfChoice h
    exact ⟨cs, (checkAll_iff _ _ _).mpr hc⟩

variable {cs : K → RootCertificate K} {ps : List (K × K)}

theorem mem_search_checked (hc : checkAll f xs cs = true) (p : K × K) :
    p ∈ search f xs (fun x => (cs x).roots) ↔ p.1 ∈ xs ∧ p ∈ f.solutions := by
  have h := (checkAll_iff _ _ _).mp hc
  refine mem_search_of_cover (fun x hx => (RootCertificate.check_spec (h x hx)).1) ?_ p
  intro x hx y hy
  rw [rootList, Multiset.mem_toList, (RootCertificate.check_spec (h x hx)).2] at hy
  exact hy

/-- `none` means invalid input, not an empty solution set. -/
def solve? (f : PlaneEquation K) (xs : List K) (cs : K → RootCertificate K) :
    Option (List (K × K)) :=
  if checkAll f xs cs then some (search f xs fun x => (cs x).roots) else none

theorem solve?_eq_some_iff : solve? f xs cs = some ps ↔
    checkAll f xs cs = true ∧ search f xs (fun x => (cs x).roots) = ps := by
  unfold solve?
  split <;> simp_all

/-- Exact result on the indicated vertical lines, whether or not they cover the plane locus. -/
theorem solve?_spec (h : solve? f xs cs = some ps) :
    ps.Nodup ∧ ∀ p, p ∈ ps ↔ p.1 ∈ xs ∧ p ∈ f.solutions := by
  obtain ⟨hc, rfl⟩ := solve?_eq_some_iff.mp h
  exact ⟨search_nodup _ _ _, mem_search_checked hc⟩

/-- The remaining global hypothesis concerns only the first projection. -/
theorem complete_of_solve? (hx : CoversX f xs) (h : solve? f xs cs = some ps) :
    FiniteListComplete (K × K) (fun p => p ∈ f.solutions) ps := by
  intro p
  rw [← List.mem_iff_get, (solve?_spec h).2 p]
  exact ⟨fun hp => ⟨hx p hp, hp⟩, And.right⟩

/-- Feed the computed list directly to `FiniteSearchCertificate.output`. -/
def finiteCertificate (f : PlaneEquation K) (xs : List K) (cs : K → RootCertificate K)
    (hx : CoversX f xs) (hc : checkAll f xs cs = true) :
    FiniteSearchCertificate (fun p => p ∈ f.solutions) where
  candidates := search f xs fun x => (cs x).roots
  complete := complete_of_solve? hx (solve?_eq_some_iff.mpr ⟨hc, rfl⟩)

end HilbertTenth.FiniteFibres
