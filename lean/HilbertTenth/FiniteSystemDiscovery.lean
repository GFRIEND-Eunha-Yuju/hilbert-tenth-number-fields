import HilbertTenth.FiniteDiscovery
import HilbertTenth.SystemGrid

/-!
# Finite discovery for a polynomial system over a number field

The executable input is a list of equations in rational coordinates, not a grid
or a list of solutions. The polynomial system `Fs` is identified by `hsys`:
use `rfl` for the decoded rows, or `CoordinateEncode.decodeSystem_encodeSystem`
for the specification of the original polynomials. Only a yes/no question about
missing points is needed in addition to the point test.
-/

namespace HilbertTenth.FiniteSystemDiscovery

open FieldCoordinates (Coord MulTable TableSpec)
open CoordinateEquation (Point decodePoint encodePoint)
open CoordinateEncode (decodeSystem)
open CoordinateGrid (test)
open SystemGrid (zeros)
open FiniteDiscovery (MoreSpec)

variable {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K)

/-- Convert rational pairs using the supplied basis, without deciding equality on `K`. -/
def readPoints (ls : List (Point d)) : List (K × K) :=
  ls.map fun p => (CoordinateGrid.readCoord b p.1, CoordinateGrid.readCoord b p.2)

theorem readPoints_eq_map (ls : List (Point d)) :
    readPoints b ls = ls.map (decodePoint b) := by
  simp only [readPoints, CoordinateGrid.readCoord_eq_decode]
  rfl

theorem mem_map_decode (ls : List (Point d)) (p : Point d) :
    decodePoint b p ∈ ls.map (decodePoint b) ↔ p ∈ ls := by
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, he⟩
    exact (decodePoint b).injective he ▸ hx
  · exact fun hp => ⟨p, hp, rfl⟩

/-- A coordinate query specified entirely by the field zeros it has not yet seen. -/
def DecodedMoreSpec (Fs : List (MvPolynomial (Fin 2) K))
    (more : List (Point d) → Bool) : Prop :=
  ∀ ls, more ls = true ↔ ∃ q ∈ zeros Fs, q ∉ ls.map (decodePoint b)

/-- Alternatively the supplied query can run on lists of field points. -/
def pullMore (fieldMore : List (K × K) → Bool) (ls : List (Point d)) : Bool :=
  fieldMore (readPoints b ls)

variable {t : MulTable d} {one : Coord d} (ht : TableSpec b t)
  (h1 : FieldCoordinates.decode b one = 1) (sys : List (CoordinateEquation d))
  {Fs : List (MvPolynomial (Fin 2) K)} (hsys : decodeSystem b sys = Fs)

include ht h1 hsys

theorem test_iff (p : Point d) :
    test t one sys p = true ↔ decodePoint b p ∈ zeros Fs := by
  rw [CoordinateGrid.test_spec b ht h1, SystemGrid.solutions_decodeSystem, hsys]

theorem image_test :
    Set.image (decodePoint b) {p | test t one sys p = true} = zeros Fs := by
  ext q
  obtain ⟨p, rfl⟩ := (decodePoint b).surjective q
  rw [Set.mem_image_equiv, Equiv.symm_apply_apply]
  exact test_iff b ht h1 sys hsys p

/-- In particular, only finiteness of actual field zeros is needed for termination. -/
theorem finite_iff : {p | test t one sys p = true}.Finite ↔ (zeros Fs).Finite := by
  rw [← image_test b ht h1 sys hsys, Set.finite_image_iff (decodePoint b).injective.injOn]

/-- This equivalence works for every list, including duplicates and non-solutions. -/
theorem missing_iff (ls : List (Point d)) :
    (∃ p, test t one sys p = true ∧ p ∉ ls) ↔
      ∃ q ∈ zeros Fs, q ∉ ls.map (decodePoint b) := by
  constructor
  · rintro ⟨p, hp, hn⟩
    exact ⟨decodePoint b p, (test_iff b ht h1 sys hsys p).mp hp,
      fun h => hn ((mem_map_decode b ls p).mp h)⟩
  · rintro ⟨q, hq, hn⟩
    obtain ⟨p, rfl⟩ := (decodePoint b).surjective q
    exact ⟨p, (test_iff b ht h1 sys hsys p).mpr hq,
      fun h => hn ((mem_map_decode b ls p).mpr h)⟩

theorem moreSpec_iff (more : List (Point d) → Bool) :
    MoreSpec {p | test t one sys p = true} more ↔ DecodedMoreSpec b Fs more := by
  exact ⟨fun h ls => (h ls).trans (missing_iff b ht h1 sys hsys ls),
    fun h ls => (h ls).trans (missing_iff b ht h1 sys hsys ls).symm⟩

/-- No restriction on the lists queried on the field side: every one lifts. -/
theorem fieldMore_iff (fieldMore : List (K × K) → Bool) :
    MoreSpec (zeros Fs) fieldMore ↔
      MoreSpec {p | test t one sys p = true} (pullMore b fieldMore) := by
  rw [moreSpec_iff b ht h1 sys hsys]
  constructor
  · intro h ls
    rw [pullMore, readPoints_eq_map]
    exact h _
  · intro h qs
    have e : (qs.map (encodePoint b)).map (decodePoint b) = qs := by
      simp [List.map_map, Function.comp_def]
    have hq := h (qs.map (encodePoint b))
    rw [pullMore, readPoints_eq_map, e] at hq
    exact hq

variable (more : List (Point d) → Bool) (hfin : (zeros Fs).Finite)
  (hm : MoreSpec {p | test t one sys p = true} more)

-- Inline the data path so that specializing `Fs` to the noncomputable
-- `decodeSystem b sys` leaves it only in types and erased proofs.
/-- The search runs on rational coordinates only. Finiteness is proof data. -/
@[macro_inline] def coordinates : List (Point d) :=
  (FiniteDiscovery.coordinateCertificate (test t one sys) more
    ((finite_iff b ht h1 sys hsys).mpr hfin) hm).candidates

theorem coordinates_nodup : (coordinates b ht h1 sys hsys more hfin hm).Nodup :=
  FiniteDiscovery.coordinateCertificate_nodup (test t one sys) more
    ((finite_iff b ht h1 sys hsys).mpr hfin) hm

theorem mem_coordinates (p : Point d) :
    p ∈ coordinates b ht h1 sys hsys more hfin hm ↔ decodePoint b p ∈ zeros Fs :=
  (FiniteDiscovery.mem_coordinateCertificate_iff (test t one sys) more
    ((finite_iff b ht h1 sys hsys).mpr hfin) hm p).trans (test_iff b ht h1 sys hsys p)

/-- Decode exactly the discovered points. -/
@[macro_inline] def points : List (K × K) :=
  readPoints b (coordinates b ht h1 sys hsys more hfin hm)

theorem points_eq_map : points b ht h1 sys hsys more hfin hm =
    (coordinates b ht h1 sys hsys more hfin hm).map (decodePoint b) :=
  readPoints_eq_map b _

theorem points_nodup : (points b ht h1 sys hsys more hfin hm).Nodup := by
  rw [points_eq_map]
  exact (coordinates_nodup b ht h1 sys hsys more hfin hm).map (decodePoint b).injective

theorem mem_points (q : K × K) :
    q ∈ points b ht h1 sys hsys more hfin hm ↔ q ∈ zeros Fs := by
  obtain ⟨p, rfl⟩ := (decodePoint b).surjective q
  rw [points_eq_map, mem_map_decode, mem_coordinates]

theorem complete : FiniteListComplete (K × K) (zeros Fs)
    (points b ht h1 sys hsys more hfin hm) := fun q =>
  (mem_points b ht h1 sys hsys more hfin hm q).symm.trans List.mem_iff_get

@[macro_inline] def certificate : FiniteSearchCertificate (zeros Fs) :=
  ⟨points b ht h1 sys hsys more hfin hm, complete b ht h1 sys hsys more hfin hm⟩

@[macro_inline] def output : ClassificationOutput (K × K) (zeros Fs) :=
  (certificate b ht h1 sys hsys more hfin hm).output

/-- Field-list variant of `output`. The caller supplies just one query, not both. -/
@[macro_inline] def outputOfFieldMore (fieldMore : List (K × K) → Bool) (hf : MoreSpec (zeros Fs) fieldMore) :
    ClassificationOutput (K × K) (zeros Fs) :=
  output b ht h1 sys hsys (pullMore b fieldMore) hfin
    ((fieldMore_iff b ht h1 sys hsys fieldMore).mp hf)

end HilbertTenth.FiniteSystemDiscovery
