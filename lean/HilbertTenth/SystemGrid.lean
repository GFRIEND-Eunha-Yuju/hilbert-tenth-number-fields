import HilbertTenth.CoordinateGrid
import HilbertTenth.CoordinateEncode

/-!
# Grid search for common zeros of bivariate polynomials

The semantic bridge needs only a basis. Correct multiplication and unit data identify
what the search returns on the grid; a bound covering the common zeros then suffices for
completeness. The search on supplied coordinate rows never needs to re-encode them.
-/

namespace HilbertTenth.SystemGrid

open FieldCoordinates (Coord MulTable TableSpec)
open CoordinateEncode (decodeSystem encodeSystem)
open CoordinateEquation (decodePoint)

/-- Simultaneous vanishing at a field point, with variables ordered as `(x, y)`. -/
def zeros {K : Type*} [CommSemiring K] (Fs : List (MvPolynomial (Fin 2) K)) : Set (K × K) :=
  {p | ∀ F ∈ Fs, MvPolynomial.eval (fun i : Fin 2 => if i = 0 then p.1 else p.2) F = 0}

@[simp] theorem mem_zeros {K : Type*} [CommSemiring K] (Fs : List (MvPolynomial (Fin 2) K))
    (p : K × K) : p ∈ zeros Fs ↔
      ∀ F ∈ Fs, MvPolynomial.eval (fun i : Fin 2 => if i = 0 then p.1 else p.2) F = 0 :=
  Iff.rfl

variable {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K)

theorem mem_solutions_iff (sys : List (CoordinateEquation d)) (p : K × K) :
    p ∈ CoordinateGrid.solutions b sys ↔ ∀ F ∈ decodeSystem b sys,
      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then p.1 else p.2) F = 0 := by
  simp only [CoordinateGrid.mem_solutions, decodeSystem, List.forall_mem_map,
    CoordinateEncode.decode, PlaneEquation.eval]

theorem solutions_decodeSystem (sys : List (CoordinateEquation d)) :
    CoordinateGrid.solutions b sys = zeros (decodeSystem b sys) := by
  ext p
  exact mem_solutions_iff b sys p

@[simp] theorem solutions_encodeSystem (Fs : List (MvPolynomial (Fin 2) K)) :
    CoordinateGrid.solutions b (encodeSystem b Fs) = zeros Fs := by
  rw [solutions_decodeSystem, CoordinateEncode.decodeSystem_encodeSystem]

theorem mem_solutions_encodeSystem_iff (Fs : List (MvPolynomial (Fin 2) K)) (p : K × K) :
    p ∈ CoordinateGrid.solutions b (encodeSystem b Fs) ↔ ∀ F ∈ Fs,
      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then p.1 else p.2) F = 0 := by
  rw [mem_solutions_iff, CoordinateEncode.decodeSystem_encodeSystem]

variable {t : MulTable d} {one : Coord d} (ht : TableSpec b t)
  (h1 : FieldCoordinates.decode b one = 1)

include ht h1

section Decoded

variable (sys : List (CoordinateEquation d)) (xs : List (Coord d))

/-- Exact even when the candidate list misses some solutions. -/
theorem image_solve :
    decodePoint b '' {p | p ∈ CoordinateGrid.solve t one sys xs} =
      CoordinateGrid.grid b xs ∩ zeros (decodeSystem b sys) := by
  rw [CoordinateGrid.image_solve b ht h1, solutions_decodeSystem]

variable (cover : zeros (decodeSystem b sys) ⊆ CoordinateGrid.grid b xs)
include cover

theorem image_solve_of_cover :
    decodePoint b '' {p | p ∈ CoordinateGrid.solve t one sys xs} = zeros (decodeSystem b sys) :=
  (image_solve b ht h1 sys xs).trans (Set.inter_eq_self_of_subset_right cover)

theorem mem_points_of_cover (p : K × K) :
    p ∈ CoordinateGrid.points b t one sys xs ↔ p ∈ zeros (decodeSystem b sys) := by
  rw [CoordinateGrid.mem_points b ht h1, solutions_decodeSystem,
    Set.inter_eq_self_of_subset_right cover]

theorem complete : FiniteListComplete (K × K) (zeros (decodeSystem b sys))
    (CoordinateGrid.points b t one sys xs) := by
  intro p
  rw [← List.mem_iff_get]
  exact (mem_points_of_cover b ht h1 sys xs cover p).symm

/-- Executable on the supplied rows; the decoded polynomials occur only in the specification. -/
def output : ClassificationOutput (K × K) (zeros (decodeSystem b sys)) :=
  .finite _ (complete b ht h1 sys xs cover)

end Decoded

section Original

variable (Fs : List (MvPolynomial (Fin 2) K)) (xs : List (Coord d))

theorem image_solve_encodeSystem :
    decodePoint b '' {p | p ∈ CoordinateGrid.solve t one (encodeSystem b Fs) xs} =
      CoordinateGrid.grid b xs ∩ zeros Fs := by
  rw [image_solve b ht h1, CoordinateEncode.decodeSystem_encodeSystem]

variable (cover : zeros Fs ⊆ CoordinateGrid.grid b xs)
include cover

/-- Only a bound on original polynomial zeros is needed, not a proposed answer list. -/
theorem image_solve_encodeSystem_of_cover :
    decodePoint b '' {p | p ∈ CoordinateGrid.solve t one (encodeSystem b Fs) xs} = zeros Fs :=
  (image_solve_encodeSystem b ht h1 Fs xs).trans (Set.inter_eq_self_of_subset_right cover)

theorem mem_points_encodeSystem_of_cover (p : K × K) :
    p ∈ CoordinateGrid.points b t one (encodeSystem b Fs) xs ↔ p ∈ zeros Fs := by
  rw [CoordinateGrid.mem_points b ht h1, solutions_encodeSystem,
    Set.inter_eq_self_of_subset_right cover]

theorem complete_encodeSystem : FiniteListComplete (K × K) (zeros Fs)
    (CoordinateGrid.points b t one (encodeSystem b Fs) xs) := by
  intro p
  rw [← List.mem_iff_get]
  exact (mem_points_encodeSystem_of_cover b ht h1 Fs xs cover p).symm

/-- Abstract polynomial input uses the noncomputable `encodeSystem`; use `output` on rows. -/
noncomputable def output_encodeSystem : ClassificationOutput (K × K) (zeros Fs) :=
  .finite _ (complete_encodeSystem b ht h1 Fs xs cover)

end Original

end HilbertTenth.SystemGrid
