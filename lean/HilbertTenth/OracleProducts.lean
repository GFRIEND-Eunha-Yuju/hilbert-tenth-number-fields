import HilbertTenth.CertifiedContracts

/-!
# Faithful oracle products for Theorem 4.3

The manuscript has two different target products:

* `(Height, Torsor₁)`, where the genus-one torsor-solubility task is queried;
* `(Height, Rank)`, where the Jacobian rank task is queried.

They must not be represented by one structure containing all three oracles.
This file gives the two product types and their conditional assembly lemmas.
The reductions themselves remain explicit data: this module does not construct
height, torsor, or rank algorithms.
-/

namespace HilbertTenth

universe u

/-- The height task occurring in the manuscript. -/
abbrev HeightTask (K : Type u) [CommRing K] := HeightOracle K

/-- The genus-one torsor-solubility task occurring in the manuscript. -/
abbrev TorsorTask₁ (K : Type u) [CommRing K] := GenusOneSolubilityOracle K

/-- The Jacobian rank task occurring in the manuscript. -/
abbrev RankTask (K : Type u) [CommRing K] := RankOracle K

/-- The first target product in Theorem 4.3. -/
structure HeightTorsorProduct (K : Type u) [CommRing K] where
  height : HeightTask K
  torsor : TorsorTask₁ K

/-- The second target product in Theorem 4.3. -/
structure HeightRankProduct (K : Type u) [CommRing K] where
  height : HeightTask K
  rank : RankTask K

/-- Theorem 4.3 data for the `(Height,Torsor₁)` branch. -/
structure Theorem43HeightTorsorData (K : Type u) [CommRing K] where
  d2_to_d2plus : RelativeEquivalence (D2Task K) (D2PlusTask K)
  d2plus_to_heightTorsor :
    RelativeEquivalence (D2PlusTask K) (HeightTorsorProduct K)

/-- Theorem 4.3 data for the `(Height,Rank)` branch. -/
structure Theorem43HeightRankData (K : Type u) [CommRing K] where
  d2_to_d2plus : RelativeEquivalence (D2Task K) (D2PlusTask K)
  d2plus_to_heightRank :
    RelativeEquivalence (D2PlusTask K) (HeightRankProduct K)

/-- Conditional assembly of the first displayed equivalence in Theorem 4.3. -/
theorem theorem43_height_torsor_relative (K : Type u) [CommRing K]
    (d : Theorem43HeightTorsorData K) :
    Nonempty (RelativeEquivalence (D2Task K) (HeightTorsorProduct K)) := by
  exact ⟨RelativeEquivalence.trans d.d2_to_d2plus d.d2plus_to_heightTorsor⟩

/-- Conditional assembly of the second displayed equivalence in Theorem 4.3. -/
theorem theorem43_height_rank_relative (K : Type u) [CommRing K]
    (d : Theorem43HeightRankData K) :
    Nonempty (RelativeEquivalence (D2Task K) (HeightRankProduct K)) := by
  exact ⟨RelativeEquivalence.trans d.d2_to_d2plus d.d2plus_to_heightRank⟩

/-- Certified data for the `(Height,Torsor₁)` branch. -/
structure Theorem43HeightTorsorCertifiedData (K : Type u) [CommRing K] where
  d2_to_d2plus :
    CertifiedRelativeEquivalence (D2Task K) (D2PlusTask K)
  d2plus_to_heightTorsor :
    CertifiedRelativeEquivalence (D2PlusTask K) (HeightTorsorProduct K)

/-- Certified data for the `(Height,Rank)` branch. -/
structure Theorem43HeightRankCertifiedData (K : Type u) [CommRing K] where
  d2_to_d2plus :
    CertifiedRelativeEquivalence (D2Task K) (D2PlusTask K)
  d2plus_to_heightRank :
    CertifiedRelativeEquivalence (D2PlusTask K) (HeightRankProduct K)

/-- Certified assembly of the first displayed equivalence in Theorem 4.3. -/
def theorem43_height_torsor_certified (K : Type u) [CommRing K]
    (d : Theorem43HeightTorsorCertifiedData K) :
    CertifiedRelativeEquivalence (D2Task K) (HeightTorsorProduct K) :=
  CertifiedRelativeEquivalence.trans d.d2_to_d2plus d.d2plus_to_heightTorsor

/-- Certified assembly of the second displayed equivalence in Theorem 4.3. -/
def theorem43_height_rank_certified (K : Type u) [CommRing K]
    (d : Theorem43HeightRankCertifiedData K) :
    CertifiedRelativeEquivalence (D2Task K) (HeightRankProduct K) :=
  CertifiedRelativeEquivalence.trans d.d2_to_d2plus d.d2plus_to_heightRank

end HilbertTenth
