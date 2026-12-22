import HilbertTenth.CoordinateEncode
import Mathlib.Algebra.Group.Even

/-!
# One bivariate equation for a finite system

For a fixed nonsquare `u` the form `a² - u b²` vanishes exactly at `(0, 0)`.
Pairing sublists of comparable sizes avoids squaring the entire accumulated result
once per input. The polynomial and rational-coordinate folds use the same tree.
Only the correctness proofs require a nonsquare certificate or a basis.
-/

namespace HilbertTenth.SingleEquation

open FieldCoordinates (Coord MulTable TableSpec)
open CoordinateEncode (decode decodeSystem encodeSystem)

/- The empty system vanishes everywhere. A singleton needs no squaring. -/
private def foldTree {A : Type*} (z : A) (op : A → A → A) : List A → A
  | [] => z
  | [a] => a
  | a :: b :: rest =>
    let xs := a :: b :: rest
    let n := xs.length / 2
    op (foldTree z op (xs.take n)) (foldTree z op (xs.drop n))
termination_by xs => xs.length
decreasing_by all_goals (simp; omega)

private theorem foldTree_iff {A : Type*} (z : A) (op : A → A → A) (P : A → Prop)
    (hz : P z) (hop : ∀ a b, P (op a b) ↔ P a ∧ P b) (xs : List A) :
    P (foldTree z op xs) ↔ ∀ a ∈ xs, P a := by
  induction xs using foldTree.induct with
  | case1 => simp [foldTree, hz]
  | case2 => simp [foldTree]
  | case3 a b rest xs n ihl ihr =>
    rw [foldTree, hop, ihl, ihr, ← List.forall_mem_append, List.take_append_drop]

private theorem foldTree_map {A B : Type*} (f : A → B) (z : A) (w : B)
    (op : A → A → A) (opB : B → B → B) (hz : f z = w)
    (hop : ∀ a b, f (op a b) = opB (f a) (f b)) (xs : List A) :
    f (foldTree z op xs) = foldTree w opB (xs.map f) := by
  induction xs using foldTree.induct with
  | case1 => simp [foldTree, hz]
  | case2 => simp [foldTree]
  | case3 a b rest xs n ihl ihr =>
    rw [foldTree, hop, ihl, ihr]
    conv_rhs => rw [List.map_cons, List.map_cons, foldTree]
    simp only [n, xs, List.map_take, List.map_drop, List.map_cons, List.length_cons,
      List.length_map]

section Polynomial

variable {K : Type*} [Field K]

/-- If the second coordinate were nonzero, the quotient would give a square root. -/
theorem form_eq_zero_iff {u : K} (hu : ¬ IsSquare u) (a b : K) :
    a ^ 2 - u * b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hb : b = 0 := by
      by_contra hne
      apply hu
      refine ⟨a / b, ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hne)]
      exact (sub_eq_zero.mp h).symm
    subst b
    exact ⟨sq_eq_zero_iff.mp (by simpa using h), rfl⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Combine two equations without adding variables. -/
noncomputable def combine (u : K) (F G : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  F ^ 2 - MvPolynomial.C u * G ^ 2

theorem eval_combine_eq_zero_iff {u : K} (hu : ¬ IsSquare u) (x : Fin 2 → K)
    (F G : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval x (combine u F G) = 0 ↔
      MvPolynomial.eval x F = 0 ∧ MvPolynomial.eval x G = 0 := by
  rw [combine, map_sub, map_pow, map_mul, MvPolynomial.eval_C, map_pow, form_eq_zero_iff hu]

/-- A finite list of bivariate polynomials becomes a single bivariate polynomial. -/
noncomputable def fold (u : K) (Fs : List (MvPolynomial (Fin 2) K)) : MvPolynomial (Fin 2) K :=
  foldTree 0 (combine u) Fs

@[simp] theorem fold_nil (u : K) : fold u [] = 0 := by simp [fold, foldTree]

@[simp] theorem fold_singleton (u : K) (F : MvPolynomial (Fin 2) K) : fold u [F] = F := by
  simp [fold, foldTree]

theorem eval_fold_eq_zero_iff {u : K} (hu : ¬ IsSquare u) (Fs : List (MvPolynomial (Fin 2) K))
    (x : Fin 2 → K) : MvPolynomial.eval x (fold u Fs) = 0 ↔
      ∀ F ∈ Fs, MvPolynomial.eval x F = 0 :=
  foldTree_iff 0 (combine u) (fun F => MvPolynomial.eval x F = 0)
    (map_zero _) (eval_combine_eq_zero_iff hu x) Fs

theorem exists_eval_fold_iff {u : K} (hu : ¬ IsSquare u) (Fs : List (MvPolynomial (Fin 2) K)) :
    (∃ x, MvPolynomial.eval x (fold u Fs) = 0) ↔ ∃ x, ∀ F ∈ Fs, MvPolynomial.eval x F = 0 :=
  exists_congr (eval_fold_eq_zero_iff hu Fs)

/-- Equality of loci, not just equivalence of nonemptiness. -/
theorem solutions_fold {u : K} (hu : ¬ IsSquare u) (Fs : List (MvPolynomial (Fin 2) K)) :
    (⟨fold u Fs⟩ : PlaneEquation K).solutions =
      {p | ∀ F ∈ Fs, p ∈ (⟨F⟩ : PlaneEquation K).solutions} := by
  ext p
  exact eval_fold_eq_zero_iff hu Fs (fun i => if i = 0 then p.1 else p.2)

/-- Enumerating any finite index type gives the same common zero set. -/
theorem solutions_fold_family {ι : Type*} [Fintype ι] {u : K} (hu : ¬ IsSquare u)
    (F : ι → MvPolynomial (Fin 2) K) :
    (⟨fold u (Finset.univ.toList.map F)⟩ : PlaneEquation K).solutions =
      {p | ∀ i, p ∈ (⟨F i⟩ : PlaneEquation K).solutions} := by
  rw [solutions_fold hu]
  simp only [List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_true_left]

/-- The system predicate used by the plane classification interface. -/
theorem solutions_fold_plane {u : K} (hu : ¬ IsSquare u) (es : List (PlaneEquation K)) :
    (⟨fold u (es.map PlaneEquation.polynomial)⟩ : PlaneEquation K).solutions =
      {p | ∀ e ∈ es, e.eval p = 0} := by
  rw [solutions_fold hu]
  simp only [List.forall_mem_map, PlaneEquation.mem_solutions]

end Polynomial

section Coordinates

variable {d : ℕ}

/-- Explicit products need no coordinates of `1`. The row `(0, 0, u)` is constant. -/
def combineCoord (t : MulTable d) (u : Coord d) (s r : CoordinateEquation d) :
    CoordinateEquation d :=
  CoordinateEncode.sub (CoordinateEncode.mul t s s)
    (CoordinateEncode.mul t ⟨[(0, 0, u)]⟩ (CoordinateEncode.mul t r r))

/-- Executable on raw coordinate equations; no field operations or basis at runtime. -/
def foldCoord (t : MulTable d) (u : Coord d) (ss : List (CoordinateEquation d)) :
    CoordinateEquation d :=
  foldTree ⟨[]⟩ (combineCoord t u) ss

@[simp] theorem foldCoord_nil (t : MulTable d) (u : Coord d) : foldCoord t u [] = ⟨[]⟩ := by
  simp [foldCoord, foldTree]

@[simp] theorem foldCoord_singleton (t : MulTable d) (u : Coord d) (s : CoordinateEquation d) :
    foldCoord t u [s] = s := by simp [foldCoord, foldTree]

variable {K : Type*} [Field K] [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K)
    {t : MulTable d} {one : Coord d}

private theorem decode_const (u : Coord d) :
    decode b ⟨[(0, 0, u)]⟩ = MvPolynomial.C (FieldCoordinates.decode b u) := by
  simp [decode, CoordinateEquation.decode, CoordinateEquation.decodeSparse, SparseEquation.decode]

theorem decode_combineCoord (ht : TableSpec b t) (u : Coord d) (s r : CoordinateEquation d) :
    decode b (combineCoord t u s r) =
      combine (FieldCoordinates.decode b u) (decode b s) (decode b r) := by
  simp only [combineCoord, CoordinateEncode.decode_sub, CoordinateEncode.decode_mul b ht,
    decode_const, combine, sq]

/-- Decoding commutes with compilation as polynomials, even for noncanonical tables. -/
theorem decode_foldCoord (ht : TableSpec b t) (u : Coord d) (ss : List (CoordinateEquation d)) :
    decode b (foldCoord t u ss) = fold (FieldCoordinates.decode b u) (decodeSystem b ss) := by
  refine foldTree_map (decode b) ⟨[]⟩ 0 (combineCoord t u) (combine (FieldCoordinates.decode b u))
    ?_ (decode_combineCoord b ht u) ss
  simp [decode, CoordinateEquation.decode, CoordinateEquation.decodeSparse, SparseEquation.decode]

theorem decode_foldCoord_encodeSystem (ht : TableSpec b t) (u : K)
    (Fs : List (MvPolynomial (Fin 2) K)) :
    decode b (foldCoord t (FieldCoordinates.encode b u) (encodeSystem b Fs)) = fold u Fs := by
  rw [decode_foldCoord b ht, FieldCoordinates.decode_encode,
    CoordinateEncode.decodeSystem_encodeSystem]

theorem solutions_foldCoord (ht : TableSpec b t) {u : Coord d}
    (hu : ¬ IsSquare (FieldCoordinates.decode b u)) (ss : List (CoordinateEquation d)) :
    (CoordinateEquation.decode b (foldCoord t u ss)).solutions =
      {p | ∀ F ∈ decodeSystem b ss, p ∈ (⟨F⟩ : PlaneEquation K).solutions} := by
  change (⟨decode b (foldCoord t u ss)⟩ : PlaneEquation K).solutions = _
  rw [decode_foldCoord b ht, solutions_fold hu]

/-- At every input point the single-equation bit equals the original conjunction. -/
theorem isSolution_foldCoord (ht : TableSpec b t) (h1 : FieldCoordinates.decode b one = 1)
    {u : Coord d} (hu : ¬ IsSquare (FieldCoordinates.decode b u))
    (ss : List (CoordinateEquation d)) (p : CoordinateEquation.Point d) :
    CoordinateEquation.isSolution t one (foldCoord t u ss) p =
      CoordinateEncode.testSystem t one ss p := by
  rw [Bool.eq_iff_iff, CoordinateEquation.isSolution_eq_true b ht h1,
    solutions_foldCoord b ht hu, CoordinateEncode.testSystem_iff b ht h1]
  rfl

theorem exists_isSolution_foldCoord_iff (ht : TableSpec b t)
    (h1 : FieldCoordinates.decode b one = 1) {u : Coord d}
    (hu : ¬ IsSquare (FieldCoordinates.decode b u)) (ss : List (CoordinateEquation d)) :
    (∃ p, CoordinateEquation.isSolution t one (foldCoord t u ss) p = true) ↔
      ∃ q : K × K, ∀ F ∈ decodeSystem b ss, q ∈ (⟨F⟩ : PlaneEquation K).solutions := by
  simp only [isSolution_foldCoord b ht h1 hu]
  exact CoordinateEncode.exists_testSystem_iff b ht h1 ss

end Coordinates
end HilbertTenth.SingleEquation
