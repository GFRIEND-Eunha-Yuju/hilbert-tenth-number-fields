import HilbertTenth.CertifiedContracts
import HilbertTenth.FiniteSystemDiscovery

/-!
# Certified finite branches from coordinate enumeration

This module adapts the existing finite discovery procedure to the certified
contract interface. It makes the exact finite-locus and missing-point-query
inputs explicit and then transports the coordinate certificate to field points.
It does not claim to construct the deep arithmetic inputs.
-/

namespace HilbertTenth
namespace FiniteSystemDiscovery

open CoordinateStream (point point_surjective)
open FiniteDiscovery (MoreSpec)

variable {d : ℕ}

/-- Package rational-coordinate discovery data as a certified finite branch.
The stream is the explicit surjective coordinate enumeration; finiteness and
the exact missing-point query remain explicit inputs. -/
def certifiedCoordinateBranch
    (test : CoordinateStream.Point d → Bool)
    (missing : List (CoordinateStream.Point d) → Bool)
    (hfin : {p | test p = true}.Finite)
    (hspec : MoreSpec {p | test p = true} missing) :
    FiniteBranchCertificate (fun p : CoordinateStream.Point d => test p = true) where
  stream := point d
  finite := hfin
  onto := point_surjective d
  missing := missing
  missing_spec := hspec

/-- The generic and existing coordinate certificates enumerate the same list. -/
theorem certifiedCoordinateBranch_candidates_eq
    (test : CoordinateStream.Point d → Bool)
    (missing : List (CoordinateStream.Point d) → Bool)
    (hfin : {p | test p = true}.Finite)
    (hspec : MoreSpec {p | test p = true} missing) :
    (certifiedCoordinateBranch test missing hfin hspec).candidates =
      (FiniteDiscovery.coordinateCertificate test missing hfin hspec).candidates := by
  rfl

/-- Membership in the packaged coordinate branch is exactly the test. -/
theorem mem_certifiedCoordinateBranch_iff
    (test : CoordinateStream.Point d → Bool)
    (missing : List (CoordinateStream.Point d) → Bool)
    (hfin : {p | test p = true}.Finite)
    (hspec : MoreSpec {p | test p = true} missing)
    (p : CoordinateStream.Point d) :
    p ∈ (certifiedCoordinateBranch test missing hfin hspec).candidates ↔
      test p = true := by
  rw [certifiedCoordinateBranch_candidates_eq test missing hfin hspec]
  exact FiniteDiscovery.mem_coordinateCertificate_iff test missing hfin hspec p

/-- The packaged coordinate output is duplicate-free. -/
theorem certifiedCoordinateBranch_nodup
    (test : CoordinateStream.Point d → Bool)
    (missing : List (CoordinateStream.Point d) → Bool)
    (hfin : {p | test p = true}.Finite)
    (hspec : MoreSpec {p | test p = true} missing) :
    (certifiedCoordinateBranch test missing hfin hspec).candidates.Nodup := by
  rw [certifiedCoordinateBranch_candidates_eq test missing hfin hspec]
  exact FiniteDiscovery.coordinateCertificate_nodup test missing hfin hspec

end FiniteSystemDiscovery
end HilbertTenth

namespace HilbertTenth.FiniteSystemDiscovery

open CoordinateStream (Point)
open CoordinateEquation (decodePoint)
open CoordinateGrid (test)
open SystemGrid (zeros)
open FiniteDiscovery (MoreSpec)

variable {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
variable (b : Module.Basis (Fin d) ℚ K)
variable {t : FieldCoordinates.MulTable d} {one : FieldCoordinates.Coord d}
variable (ht : FieldCoordinates.TableSpec b t)
variable (h1 : FieldCoordinates.decode b one = 1)
variable (sys : List (CoordinateEquation d))
variable {Fs : List (MvPolynomial (Fin 2) K)}
variable (hsys : CoordinateEncode.decodeSystem b sys = Fs)

/-- The certified coordinate branch for a presented polynomial system. Its
termination data and exact field-side missing-point query are transported through
the proved coordinate/field equivalence. -/
noncomputable def certifiedFieldBranch
    (hfin : (zeros Fs).Finite)
    (fieldMore : List (K × K) → Bool)
    (hm : MoreSpec (zeros Fs) fieldMore) :
    FiniteBranchCertificate (fun p : CoordinateEquation.Point d => test t one sys p = true) :=
  certifiedCoordinateBranch (test t one sys) (pullMore b fieldMore)
    ((FiniteSystemDiscovery.finite_iff b ht h1 sys hsys).mpr hfin)
    ((FiniteSystemDiscovery.fieldMore_iff b ht h1 sys hsys fieldMore).mp hm)

/-- Coordinate-list membership is equivalent to membership of the decoded field
point in the original polynomial zero set. -/
theorem certifiedFieldBranch_mem_iff
    (hfin : (zeros Fs).Finite)
    (fieldMore : List (K × K) → Bool)
    (hm : MoreSpec (zeros Fs) fieldMore)
    (p : CoordinateEquation.Point d) :
    p ∈ (certifiedFieldBranch b ht h1 sys hsys hfin fieldMore hm).candidates ↔
      decodePoint b p ∈ zeros Fs := by
  unfold certifiedFieldBranch
  rw [mem_certifiedCoordinateBranch_iff]
  exact FiniteSystemDiscovery.test_iff b ht h1 sys hsys p

/-- The field-point list obtained from the certified coordinate branch. -/
noncomputable def certifiedFieldCandidates
    (hfin : (zeros Fs).Finite)
    (fieldMore : List (K × K) → Bool)
    (hm : MoreSpec (zeros Fs) fieldMore) : List (K × K) :=
  ((certifiedFieldBranch b ht h1 sys hsys hfin fieldMore hm).candidates).map
    (decodePoint b)

/-- The certified field list is exactly the existing FiniteSystemDiscovery list,
not a second enumeration with a different order. -/
theorem certifiedFieldCandidates_eq_existing
    (hfin : (zeros Fs).Finite)
    (fieldMore : List (K × K) → Bool)
    (hm : MoreSpec (zeros Fs) fieldMore) :
    certifiedFieldCandidates b ht h1 sys hsys hfin fieldMore hm =
      points b ht h1 sys hsys (pullMore b fieldMore) hfin
        ((FiniteSystemDiscovery.fieldMore_iff b ht h1 sys hsys fieldMore).mp hm) := by
  unfold certifiedFieldCandidates certifiedFieldBranch
  rw [certifiedCoordinateBranch_candidates_eq]
  symm
  exact points_eq_map b ht h1 sys hsys (pullMore b fieldMore) hfin
    ((FiniteSystemDiscovery.fieldMore_iff b ht h1 sys hsys fieldMore).mp hm)

/-- The decoded field-point list contains exactly the polynomial zeros. -/
theorem certifiedFieldCandidates_mem_iff
    (hfin : (zeros Fs).Finite)
    (fieldMore : List (K × K) → Bool)
    (hm : MoreSpec (zeros Fs) fieldMore)
    (q : K × K) :
    q ∈ certifiedFieldCandidates b ht h1 sys hsys hfin fieldMore hm ↔ q ∈ zeros Fs := by
  rw [certifiedFieldCandidates, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (certifiedFieldBranch_mem_iff b ht h1 sys hsys hfin fieldMore hm p).mp hp
  · intro hq
    obtain ⟨p, rfl⟩ := (decodePoint b).surjective q
    exact ⟨p, (certifiedFieldBranch_mem_iff b ht h1 sys hsys hfin fieldMore hm p).mpr hq, rfl⟩

/-- The field-point output list is duplicate-free because decoding is injective. -/
theorem certifiedFieldCandidates_nodup
    (hfin : (zeros Fs).Finite)
    (fieldMore : List (K × K) → Bool)
    (hm : MoreSpec (zeros Fs) fieldMore) :
    (certifiedFieldCandidates b ht h1 sys hsys hfin fieldMore hm).Nodup := by
  exact ((certifiedFieldBranch b ht h1 sys hsys hfin fieldMore hm).candidates_nodup).map
    (decodePoint b).injective

/-- A complete finite classification output for this polynomial system. -/
noncomputable def certifiedFieldOutput
    (hfin : (zeros Fs).Finite)
    (fieldMore : List (K × K) → Bool)
    (hm : MoreSpec (zeros Fs) fieldMore) :
    ClassificationOutput (K × K) (fun q => q ∈ zeros Fs) :=
  .finite (certifiedFieldCandidates b ht h1 sys hsys hfin fieldMore hm) (by
    intro q
    exact (certifiedFieldCandidates_mem_iff b ht h1 sys hsys hfin fieldMore hm q).symm.trans
      List.mem_iff_get)

end HilbertTenth.FiniteSystemDiscovery
