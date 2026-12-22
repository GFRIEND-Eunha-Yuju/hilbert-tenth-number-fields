import HilbertTenth.BoundedCoordinates
import HilbertTenth.SystemGrid
import HilbertTenth.TableTrace
import HilbertTenth.TableRadius
import HilbertTenth.RationalMatrix
import HilbertTenth.AbsoluteHeight

/-!
# Enumerating the common zeros from a height bound

The inputs used at run time are the structure constants in an integral-element
basis, the unit, sparse rows, and a natural bound. Neither the basis, a proposed
solution list, the trace inverse, nor any real data is an input to `solve`.
The bound is for **all** common zeros, not a test for the height of grid points.
-/
namespace HilbertTenth.HeightEnumeration

open FieldCoordinates (Coord MulTable TableSpec)
open CoordinateEquation (Point decodePoint)
open CoordinateEncode (decodeSystem encodeSystem)
open SystemGrid (zeros)
open BoundedCoordinates (Bounded)
open AbsoluteHeight (absoluteLogHeight)

variable {d : ℕ}

def dual (t : MulTable d) := RationalMatrix.inverse (TableTrace.traceTable t)

def candidates (t : MulTable d) (L : ℕ) : List (Coord d) :=
  BoundedCoordinates.box L (TableRadius.radius t) (dual t)

def solve (t : MulTable d) (one : Coord d) (sys : List (CoordinateEquation d)) (L : ℕ) :
    List (Point d) := CoordinateGrid.solve t one sys (candidates t L)

/-- The height oracle in the paper uses an absolute bound. -/
def solveAbsolute (t : MulTable d) (one : Coord d) (sys : List (CoordinateEquation d)) (N : ℕ) :
    List (Point d) := solve t one sys (d * N)

theorem nodup (t : MulTable d) (one : Coord d) (sys : List (CoordinateEquation d)) (L : ℕ) :
    (solve t one sys L).Nodup := CoordinateGrid.solve_nodup _ _ _ _

variable {K : Type*} [Field K] [NumberField K] (b : Module.Basis (Fin d) ℚ K)
  {t : MulTable d} {one : Coord d} (ht : TableSpec b t)
  (hb : ∀ i, IsIntegral ℤ (b i)) (h1 : FieldCoordinates.decode b one = 1)

include ht in
theorem dual_spec : Matrix.of (dual t) * Algebra.traceMatrix ℚ b = 1 := by
  rw [← TableTrace.traceTable_eq b ht]
  apply RationalMatrix.inverse_mul
  rw [TableTrace.traceTable_eq b ht]
  exact TraceRecovery.traceMatrix_det_ne_zero b

include ht hb in
theorem cover {S : Set (K × K)} {L : ℕ} (h : Bounded S L) :
    S ⊆ CoordinateGrid.grid b (candidates t L) :=
  BoundedCoordinates.cover b hb (TableRadius.norm_basis_le_radius ht) (dual_spec b ht) h

/-- Pointwise bound on both coordinates, normalized by field degree. -/
def AbsoluteBounded (S : Set (K × K)) (N : ℕ) : Prop :=
  ∀ p ∈ S, max (absoluteLogHeight p.1) (absoluteLogHeight p.2) ≤ (N : ℝ)

include b in
theorem relative_of_absolute {S : Set (K × K)} {N : ℕ} (h : AbsoluteBounded S N) :
    Bounded S (d * N) := by
  have hd : Module.finrank ℚ K = d := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  intro p hp
  obtain ⟨hx, hy⟩ := max_le_iff.mp (h p hp)
  rw [← hd]
  exact max_le (AbsoluteHeight.logHeight₁_le_nat hx) (AbsoluteHeight.logHeight₁_le_nat hy)

include ht hb h1

variable (sys : List (CoordinateEquation d)) {L N : ℕ}

theorem exact_image (h : Bounded (zeros (decodeSystem b sys)) L) :
    decodePoint b '' {p | p ∈ solve t one sys L} = zeros (decodeSystem b sys) :=
  SystemGrid.image_solve_of_cover b ht h1 sys _ (cover b ht hb h)

theorem empty_iff (h : Bounded (zeros (decodeSystem b sys)) L) :
    solve t one sys L = [] ↔ zeros (decodeSystem b sys) = ∅ := by
  rw [← exact_image b ht hb h1 sys h, Set.image_eq_empty, Set.eq_empty_iff_forall_notMem,
    List.eq_nil_iff_forall_not_mem]
  rfl

theorem exact_absolute (h : AbsoluteBounded (zeros (decodeSystem b sys)) N) :
    decodePoint b '' {p | p ∈ solveAbsolute t one sys N} = zeros (decodeSystem b sys) :=
  exact_image b ht hb h1 sys (relative_of_absolute b h)

theorem exact_original (Fs : List (MvPolynomial (Fin 2) K)) (h : AbsoluteBounded (zeros Fs) N) :
    decodePoint b '' {p | p ∈ solveAbsolute t one (encodeSystem b Fs) N} = zeros Fs :=
  SystemGrid.image_solve_encodeSystem_of_cover b ht h1 Fs _
    (cover b ht hb (relative_of_absolute b h))

theorem complete (h : Bounded (zeros (decodeSystem b sys)) L) :
    FiniteListComplete (K × K) (zeros (decodeSystem b sys))
      (CoordinateGrid.points b t one sys (candidates t L)) :=
  SystemGrid.complete b ht h1 sys _ (cover b ht hb h)

def output (h : Bounded (zeros (decodeSystem b sys)) L) :
    ClassificationOutput (K × K) (zeros (decodeSystem b sys)) :=
  SystemGrid.output b ht h1 sys _ (cover b ht hb h)

end HilbertTenth.HeightEnumeration
