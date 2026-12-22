import HilbertTenth.CoordinateEquation
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup

/-!
# Finite search on a square of rational coordinate vectors

`solve` uses only rational data. It removes repeated candidates before testing rows of
pairs; it does not construct the unfiltered square. `image_solve` identifies its decoded
image without any coverage hypothesis. Only a bound placing both coordinates of every
solution in the supplied list justifies the unrestricted finite `output`.
-/

namespace HilbertTenth.CoordinateGrid

open FieldCoordinates (Coord MulTable TableSpec)
open CoordinateEquation (Point decodePoint encodePoint)

variable {d : ℕ}

section Search

variable (t : MulTable d) (one : Coord d) (sys : List (CoordinateEquation d))
  (xs : List (Coord d))

/-- The empty system accepts every point. -/
def test (p : Point d) : Bool :=
  sys.all fun e => CoordinateEquation.isSolution t one e p

/-- Filter each row separately so only successful pairs are retained. -/
def solve : List (Point d) :=
  let ys := xs.dedup
  ys.flatMap fun x => (ys.filter fun y => test t one sys (x, y)).map (Prod.mk x)

theorem solve_eq_filter :
    solve t one sys xs = (xs.dedup ×ˢ xs.dedup).filter (test t one sys) := by
  simp only [solve, SProd.sprod, List.product, List.filter_flatMap, List.filter_map,
    Function.comp_def]

theorem solve_nodup : (solve t one sys xs).Nodup := by
  rw [solve_eq_filter]
  exact ((List.nodup_dedup xs).product (List.nodup_dedup xs)).filter _

theorem mem_solve (p : Point d) :
    p ∈ solve t one sys xs ↔ (p.1 ∈ xs ∧ p.2 ∈ xs) ∧ test t one sys p = true := by
  obtain ⟨x, y⟩ := p
  rw [solve_eq_filter, List.mem_filter, List.mem_product, List.mem_dedup, List.mem_dedup]

/-- Exact coordinate semantics, with no field or correctness assumptions. -/
theorem solve_eq :
    {p | p ∈ solve t one sys xs} = ({x | x ∈ xs} ×ˢ {y | y ∈ xs}) ∩
      {p | ∀ e ∈ sys, CoordinateEquation.isSolution t one e p = true} := by
  ext p
  rw [Set.mem_setOf_eq, mem_solve, test, List.all_eq_true]
  rfl

/-- A finite output entirely in coordinates, without a basis at runtime. -/
def coordOutput (cover : ∀ p, test t one sys p = true → p.1 ∈ xs ∧ p.2 ∈ xs) :
    ClassificationOutput (Point d) (fun p => test t one sys p = true) :=
  .finite (solve t one sys xs) (by
    intro p
    rw [← List.mem_iff_get, mem_solve]
    exact ⟨fun h => ⟨cover p h, h⟩, And.right⟩)

end Search

variable {K : Type*} [Field K] [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K)

/-- Membership in the square of the input list, expressed on field points. -/
def grid (xs : List (Coord d)) : Set (K × K) :=
  {p | FieldCoordinates.encode b p.1 ∈ xs ∧ FieldCoordinates.encode b p.2 ∈ xs}

/-- The predicate of `Theorem53Data.classify` for the decoded system. -/
def solutions (sys : List (CoordinateEquation d)) : Set (K × K) :=
  {p | ∀ e ∈ sys.map (CoordinateEquation.decode b), e.eval p = 0}

@[simp] theorem mem_solutions (sys : List (CoordinateEquation d)) (p : K × K) :
    p ∈ solutions b sys ↔ ∀ e ∈ sys, (CoordinateEquation.decode b e).eval p = 0 :=
  List.forall_mem_map

/-- An original polynomial system is recovered exactly, including the empty system. -/
@[simp] theorem solutions_encode (es : List (PlaneEquation K)) :
    solutions b (es.map (CoordinateEquation.encode b)) = {p | ∀ e ∈ es, e.eval p = 0} := by
  ext p
  rw [mem_solutions, List.forall_mem_map]
  simp only [CoordinateEquation.decode_encode, Set.mem_setOf_eq]

/-- Use the supplied basis representation directly. Constructing finite support by
filtering `Fin d` keeps this conversion executable when the basis is executable. -/
def readCoord (v : Coord d) : K :=
  b.repr.invFun ⟨Finset.univ.filter (fun i => v i ≠ 0), v, by simp⟩

theorem readCoord_eq_decode (v : Coord d) : readCoord b v = FieldCoordinates.decode b v := by
  apply (FieldCoordinates.encode b).injective
  rw [FieldCoordinates.encode_decode]
  funext i
  change b.repr (b.repr.symm _) i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Convert only the successful pairs. No equality test on `K` is needed. -/
def points (t : MulTable d) (one : Coord d) (sys : List (CoordinateEquation d))
    (xs : List (Coord d)) : List (K × K) :=
  (solve t one sys xs).map fun p => (readCoord b p.1, readCoord b p.2)

theorem points_eq_map (t : MulTable d) (one : Coord d) (sys : List (CoordinateEquation d))
    (xs : List (Coord d)) :
    points b t one sys xs = (solve t one sys xs).map (decodePoint b) := by
  simp only [points, readCoord_eq_decode]
  rfl

theorem points_nodup (t : MulTable d) (one : Coord d) (sys : List (CoordinateEquation d))
    (xs : List (Coord d)) : (points b t one sys xs).Nodup := by
  rw [points_eq_map]
  exact (solve_nodup t one sys xs).map (decodePoint b).injective

variable {t : MulTable d} {one : Coord d} (ht : TableSpec b t)
  (h1 : FieldCoordinates.decode b one = 1) (sys : List (CoordinateEquation d))
  (xs : List (Coord d))

include ht h1

theorem test_spec (p : Point d) :
    test t one sys p = true ↔ decodePoint b p ∈ solutions b sys := by
  simp only [test, List.all_eq_true, CoordinateEquation.isSolution_eq_true b ht h1,
    PlaneEquation.mem_solutions, mem_solutions]

/-- No coverage assumption: the decoded search is exactly the intersection. -/
theorem image_solve :
    decodePoint b '' {p | p ∈ solve t one sys xs} = grid b xs ∩ solutions b sys := by
  ext q
  rw [Set.mem_image_equiv]
  change encodePoint b q ∈ solve t one sys xs ↔ _
  rw [mem_solve, test_spec b ht h1, CoordinateEquation.decodePoint_encodePoint]
  rfl

theorem solve_eq_nil_iff :
    solve t one sys xs = [] ↔ grid b xs ∩ solutions b sys = ∅ := by
  rw [← image_solve b ht h1, Set.image_eq_empty, Set.eq_empty_iff_forall_notMem,
    List.eq_nil_iff_forall_not_mem]
  rfl

theorem mem_points (q : K × K) :
    q ∈ points b t one sys xs ↔ q ∈ grid b xs ∩ solutions b sys := by
  rw [points_eq_map, List.mem_map, ← image_solve b ht h1]
  rfl

variable (cover : solutions b sys ⊆ grid b xs)
include cover

theorem image_solve_of_cover :
    decodePoint b '' {p | p ∈ solve t one sys xs} = solutions b sys :=
  (image_solve b ht h1 sys xs).trans (Set.inter_eq_self_of_subset_right cover)

theorem complete : FiniteListComplete (K × K) (solutions b sys) (points b t one sys xs) := by
  intro q
  rw [← List.mem_iff_get, mem_points b ht h1, Set.inter_eq_self_of_subset_right cover]
  rfl

/-- Coverage is a bound on the original solutions, not a certificate for a proposed list. -/
def certificate : FiniteSearchCertificate (solutions b sys) :=
  ⟨points b t one sys xs, complete b ht h1 sys xs cover⟩

def output : ClassificationOutput (K × K) (solutions b sys) :=
  (certificate b ht h1 sys xs cover).output

end HilbertTenth.CoordinateGrid
