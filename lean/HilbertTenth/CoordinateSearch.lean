import HilbertTenth.CoordinateEquation
import HilbertTenth.CoordinateStream
import HilbertTenth.InfiniteWitness

/-!
# Witnesses and exact enumeration for systems over a number field

The search runs on pairs of rational coordinate vectors. The table, the coordinates of one
and a list of bivariate equations are data; nonemptiness or infinitude is a proof, not a seed.
`solve` and `enumerate` transport these promises from the field. No equality test on `K`,
computable field decoder, search bound or decision procedure for existence is required.
Both adapters are macro-inlined so even a noncomputable basis disappears with the proofs
before the compiler checks the executable caller.
-/

namespace HilbertTenth.CoordinateSearch

open FieldCoordinates (Coord MulTable TableSpec)
open CoordinateEquation (Point decodePoint)

variable {d : ℕ}

section Coordinates

variable (t : MulTable d) (one : Coord d) (S : List (CoordinateEquation d))

/-- Simultaneous satisfaction. The empty system accepts every point. -/
def test (p : Point d) : Bool := S.all fun s ↦ CoordinateEquation.isSolution t one s p

/-- Search the entire coordinate plane for the first success, even for finite nonempty sets. -/
def witness (hex : ∃ p, test t one S p = true) : Point d :=
  CoordinateStream.witness (test t one S) hex

theorem witness_spec (hex : ∃ p, test t one S p = true) :
    test t one S (witness t one S hex) = true :=
  CoordinateStream.witness_spec (test t one S) hex

variable (hi : Set.Infinite {p | test t one S p = true})

/-- Skip repeated *points*, not merely repeated indices of the ambient stream. -/
def enumerateDistinct : ℕ → Point d :=
  InfiniteWitness.enumerateDistinct (CoordinateStream.point d) (CoordinateStream.point_surjective d)
    (fun p ↦ test t one S p = true) hi

theorem enumerateDistinct_injective : Function.Injective (enumerateDistinct t one S hi) :=
  InfiniteWitness.enumerateDistinct_injective (CoordinateStream.point d)
    (CoordinateStream.point_surjective d) (fun p ↦ test t one S p = true) hi

theorem range_enumerateDistinct :
    Set.range (enumerateDistinct t one S hi) = {p | test t one S p = true} :=
  InfiniteWitness.range_enumerateDistinct (CoordinateStream.point d)
    (CoordinateStream.point_surjective d) (fun p ↦ test t one S p = true) hi

/-- The computable code of any solution bounds its position after deduplication. -/
theorem enumerateDistinct_hits_by (p : Point d) (hp : test t one S p = true) :
    ∃ n ≤ CoordinateStream.pointCode p, enumerateDistinct t one S hi n = p := by
  have h := InfiniteWitness.enumerateDistinct_hits_by (CoordinateStream.point d)
    (CoordinateStream.point_surjective d) (fun q ↦ test t one S q = true) hi
    (i := CoordinateStream.pointCode p) (by rwa [CoordinateStream.point_code])
  rwa [CoordinateStream.point_code] at h

end Coordinates

variable {K : Type*} [Field K] [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K)

/-- The common zero set in the field, not a set of coordinate codes. -/
def solutions (S : List (CoordinateEquation d)) : Set (K × K) :=
  {z | ∀ s ∈ S, z ∈ (CoordinateEquation.decode b s).solutions}

/-- This specification covers arbitrary lists of plane equations. Encoding is not a search step. -/
theorem solutions_map_encode (system : List (PlaneEquation K)) :
    solutions b (system.map (CoordinateEquation.encode b)) = {z | ∀ e ∈ system, e.eval z = 0} := by
  simp only [solutions, List.forall_mem_map, CoordinateEquation.decode_encode,
    PlaneEquation.mem_solutions]

variable {t : MulTable d} {one : Coord d} (ht : TableSpec b t)
  (h1 : FieldCoordinates.decode b one = 1) (S : List (CoordinateEquation d))
include ht h1

theorem test_iff (p : Point d) :
    test t one S p = true ↔ decodePoint b p ∈ solutions b S := by
  simp only [test, List.all_eq_true, CoordinateEquation.isSolution_eq_true b ht h1,
    solutions, Set.mem_setOf_eq]

theorem image_test :
    Set.image (decodePoint b) {p | test t one S p = true} = solutions b S := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (test_iff b ht h1 S p).mp hp
  · intro hz
    obtain ⟨p, rfl⟩ := (decodePoint b).surjective z
    exact ⟨p, (test_iff b ht h1 S p).mpr hz, rfl⟩

theorem exists_test_iff : (∃ p, test t one S p = true) ↔ (solutions b S).Nonempty := by
  rw [← image_test b ht h1 S, Set.image_nonempty]
  rfl

theorem infinite_test_iff :
    Set.Infinite {p | test t one S p = true} ↔ (solutions b S).Infinite := by
  rw [← image_test b ht h1 S, Set.infinite_image_iff (decodePoint b).injective.injOn]

/-- A field-level nonemptiness proof suffices to compute a solution in coordinates. -/
@[macro_inline] def solve (hex : (solutions b S).Nonempty) : Point d :=
  witness t one S ((exists_test_iff b ht h1 S).mpr hex)

theorem solve_spec (hex : (solutions b S).Nonempty) :
    decodePoint b (solve b ht h1 S hex) ∈ solutions b S :=
  (test_iff b ht h1 S _).mp (witness_spec t one S _)

variable (hinf : (solutions b S).Infinite)

/-- A field-level infinitude proof suffices to compute all distinct solutions in coordinates. -/
@[macro_inline] def enumerate : ℕ → Point d :=
  enumerateDistinct t one S ((infinite_test_iff b ht h1 S).mpr hinf)

theorem enumerate_injective : Function.Injective (enumerate b ht h1 S hinf) :=
  enumerateDistinct_injective t one S _

theorem decode_enumerate_injective :
    Function.Injective (decodePoint b ∘ enumerate b ht h1 S hinf) :=
  (decodePoint b).injective.comp (enumerate_injective b ht h1 S hinf)

theorem range_decode_enumerate :
    Set.range (decodePoint b ∘ enumerate b ht h1 S hinf) = solutions b S := by
  rw [Set.range_comp, enumerate, range_enumerateDistinct, image_test b ht h1 S]

theorem enumerate_spec (n : ℕ) :
    decodePoint b (enumerate b ht h1 S hinf n) ∈ solutions b S := by
  rw [← range_decode_enumerate b ht h1 S hinf]
  exact ⟨n, rfl⟩

theorem enumerate_unique (z : K × K) (hz : z ∈ solutions b S) :
    ∃! n, decodePoint b (enumerate b ht h1 S hinf n) = z := by
  rw [← range_decode_enumerate b ht h1 S hinf] at hz
  obtain ⟨n, hn⟩ := hz
  exact ⟨n, hn, fun _ hm ↦ decode_enumerate_injective b ht h1 S hinf (hm.trans hn.symm)⟩

end HilbertTenth.CoordinateSearch
