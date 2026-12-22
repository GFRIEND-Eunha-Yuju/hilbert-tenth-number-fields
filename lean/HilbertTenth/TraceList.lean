import HilbertTenth.TraceBox
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn

/-!
# Executable lists of bounded trace candidates

Use the lexicographic order on lists of rational coordinates to enumerate the
finite set deterministically, without changing the order on functions elsewhere.
-/

namespace HilbertTenth.TraceList

open FieldCoordinates (Coord)

variable {d : ℕ}

/-- List the distinct trace candidates in lexicographic coordinate order. -/
def candidates (U : ℕ) (R : Fin d → ℕ) (M : Fin d → Fin d → ℚ) : List (Coord d) :=
  -- Resolve all comparison instances before specializing to the function type.
  let sort {α : Type} [LinearOrder α] (s : Finset α) := s.sort
  letI : LinearOrder (Coord d) := LinearOrder.lift' List.ofFn List.ofFn_injective
  sort (TraceBox.candidates U R M)

@[simp] theorem mem_candidates {U : ℕ} {R : Fin d → ℕ} {M : Fin d → Fin d → ℚ} {q : Coord d} :
    q ∈ candidates U R M ↔ q ∈ TraceBox.candidates U R M := by
  simp only [candidates, Finset.mem_sort]

@[simp] theorem nodup_candidates (U : ℕ) (R : Fin d → ℕ) (M : Fin d → Fin d → ℚ) :
    (candidates U R M).Nodup := by
  simp only [candidates, Finset.sort_nodup]

@[simp] theorem length_candidates (U : ℕ) (R : Fin d → ℕ) (M : Fin d → Fin d → ℚ) :
    (candidates U R M).length = (TraceBox.candidates U R M).card := by
  simp only [candidates, Finset.length_sort]

end HilbertTenth.TraceList
