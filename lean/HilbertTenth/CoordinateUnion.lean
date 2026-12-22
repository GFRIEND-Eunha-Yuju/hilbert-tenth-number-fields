import HilbertTenth.UnionClassification
import HilbertTenth.CoordinateStream
import HilbertTenth.CoordinateEncode
import HilbertTenth.CoordinateGrid

/-!
# Classifying a covered system in rational coordinates

The executable inputs are the multiplication table, the unit vector, the equations,
the component answers, the exceptions and the list of labels. The geometric interface
pulls coverage and local correctness back along the coordinate equivalence. It does
not ask for a stream, a decision procedure on the field, or a solution to start from.
-/

namespace HilbertTenth.CoordinateUnion

open FieldCoordinates (Coord MulTable TableSpec)
open CoordinateEquation (Point decodePoint)
open CoordinateEncode (testSystem)
open FiniteUnion (Answer Correct Covers solutions)
open UnionClassification (NodupOrFirst)

universe u v

variable {d : ℕ} {ι : Type v}

/-- The points actually listed or parametrized by an output. -/
def represented {α : Type u} {Sol : α → Prop} : ClassificationOutput α Sol → Set α
  | .finite xs _ => {p | p ∈ xs}
  | .infinite desc _ _ => Set.range desc.encode

theorem represented_eq {α : Type u} {Sol : α → Prop} (out : ClassificationOutput α Sol) :
    represented out = {p | Sol p} := by
  cases out with
  | finite xs h => exact Set.ext fun p => List.mem_iff_get.trans (h p).symm
  | infinite desc _ _ => exact desc.solutionSet_eq_range.symm

section Coordinates

variable (t : MulTable d) (one : Coord d) (sys : List (CoordinateEquation d))
  (P : ι → Set (Point d)) (solve : ι → Answer (Coord d)) (extra : Finset (Point d))
  (ids : List ι) (cover : Covers {p | testSystem t one sys p = true} P extra ids)
  (local_ok : ∀ i ∈ ids, Correct (P i) (solve i))

/-- Merge the finite answers or search the ambient plane with the actual system test. -/
def classify : ClassificationOutput (Point d) (fun p => testSystem t one sys p = true) :=
  UnionClassification.classify (Z := {p | testSystem t one sys p = true})
    (decideZ := fun p => inferInstanceAs (Decidable (testSystem t one sys p = true)))
    (CoordinateStream.point d) (CoordinateStream.point_surjective d) P solve extra ids cover local_ok

theorem classify_spec : NodupOrFirst (CoordinateStream.point d)
    (classify t one sys P solve extra ids cover local_ok) :=
  UnionClassification.classify_spec (Z := {p | testSystem t one sys p = true})
    (decideZ := fun p => inferInstanceAs (Decidable (testSystem t one sys p = true)))
    (CoordinateStream.point d) (CoordinateStream.point_surjective d) P solve extra ids cover local_ok

end Coordinates

variable {K : Type u} [Field K] [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K)

/-- The plane equations represented by the supplied rows. -/
noncomputable def polys (sys : List (CoordinateEquation d)) : List (PlaneEquation K) :=
  sys.map (CoordinateEquation.decode b)

@[simp] theorem polys_encode (es : List (PlaneEquation K)) :
    polys b (es.map (CoordinateEquation.encode b)) = es := by
  simp [polys, Function.comp_def]

@[simp] theorem polys_encodeSystem (Fs : List (MvPolynomial (Fin 2) K)) :
    polys b (CoordinateEncode.encodeSystem b Fs) = Fs.map PlaneEquation.mk := by
  simp [polys, CoordinateEncode.encodeSystem, CoordinateEncode.encode, Function.comp_def]

/-- Decoding a component answer preserves its tag and maps its points injectively. -/
noncomputable def decodeAnswer (a : Answer (Coord d)) : Answer K :=
  a.map (Finset.map (decodePoint b).toEmbedding)

theorem correct_decodeAnswer_iff (S : Set (K × K)) (a : Answer (Coord d)) :
    Correct S (decodeAnswer b a) ↔ Correct (decodePoint b ⁻¹' S) a := by
  cases a with
  | none =>
    change S.Infinite ↔ (decodePoint b ⁻¹' S).Infinite
    rw [← Set.infinite_image_iff (decodePoint b).injective.injOn,
      Set.image_preimage_eq S (decodePoint b).surjective]
  | some s =>
    change (↑(s.map (decodePoint b).toEmbedding) : Set (K × K)) = S ↔
      (s : Set (Point d)) = decodePoint b ⁻¹' S
    rw [Finset.coe_map, ← (Set.image_injective.mpr (decodePoint b).injective).eq_iff
      (a := (s : Set (Point d))), Set.image_preimage_eq S (decodePoint b).surjective]
    rfl

variable {t : MulTable d} {one : Coord d} (ht : TableSpec b t)
  (h1 : FieldCoordinates.decode b one = 1) (sys : List (CoordinateEquation d))

include ht h1 in
theorem test_iff (p : Point d) :
    testSystem t one sys p = true ↔ decodePoint b p ∈ solutions (polys b sys) :=
  CoordinateGrid.test_spec b ht h1 sys p

include ht h1 in
/-- The image of the finite list or of the entire parameter range, not just the witness. -/
theorem decode_represented
    (out : ClassificationOutput (Point d) (fun p => testSystem t one sys p = true)) :
    decodePoint b '' represented out = solutions (polys b sys) := by
  rw [represented_eq]
  ext q
  rw [Set.mem_image_equiv, Set.mem_setOf_eq, test_iff b ht h1, Equiv.apply_symm_apply]

/-- As in finite grid search, read only successful points through the basis representation. -/
def readPoint (p : Point d) : K × K :=
  (CoordinateGrid.readCoord b p.1, CoordinateGrid.readCoord b p.2)

theorem readPoint_eq : readPoint b = ⇑(decodePoint b) := by
  funext p
  simp only [readPoint, CoordinateGrid.readCoord_eq_decode, CoordinateEquation.decodePoint_apply]

/-- Transport both constructors, including the whole parameter map, without testing equality
on the field. Only this optional field-valued conversion needs the basis at runtime. -/
def decodeOutput (out : ClassificationOutput (Point d) (fun p => testSystem t one sys p = true)) :
    ClassificationOutput (K × K) (solutions (polys b sys)) :=
  match out with
  | .finite xs h => .finite (xs.map (readPoint b)) (by
      intro q
      rw [← List.mem_iff_get, List.mem_map, readPoint_eq,
        ← decode_represented b ht h1 sys (.finite xs h)]
      rfl)
  | .infinite desc w hw => .infinite {
      Parameter := ULift.{u} desc.Parameter
      encode z := readPoint b (desc.encode z.down)
      sound z := by
        rw [readPoint_eq]
        exact (test_iff b ht h1 sys _).mp (desc.sound z.down)
      complete q hq := by
        obtain ⟨p, rfl⟩ := (decodePoint b).surjective q
        obtain ⟨z, hz⟩ := desc.complete p ((test_iff b ht h1 sys p).mpr hq)
        exact ⟨⟨z⟩, by simp only [readPoint_eq, hz]⟩
      infinite := by
        rw [readPoint_eq]
        apply (desc.infinite.image (decodePoint b).injective.injOn).mono
        rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨⟨z⟩, rfl⟩
    } (readPoint b w) (by rw [readPoint_eq]; exact (test_iff b ht h1 sys w).mp hw)

theorem decodeOutput_spec (out : ClassificationOutput (Point d) (fun p => testSystem t one sys p = true))
    (h : NodupOrFirst (CoordinateStream.point d) out) :
    NodupOrFirst (decodePoint b ∘ CoordinateStream.point d) (decodeOutput b ht h1 sys out) := by
  cases out with
  | finite xs hx =>
    change (xs.map (readPoint b)).Nodup
    rw [readPoint_eq]
    exact List.Nodup.map (decodePoint b).injective h
  | infinite desc w hw =>
    obtain ⟨n, hn, hmin⟩ := h
    refine ⟨n, ?_, fun j hj hjS => hmin j hj ((test_iff b ht h1 sys _).mpr hjS)⟩
    change decodePoint b (CoordinateStream.point d n) = readPoint b w
    rw [hn, readPoint_eq]

section Geometry

variable (P : ι → Set (K × K)) (solve : ι → Answer (Coord d)) (extra : Finset (Point d))
  (ids : List ι)
  (cover : Covers (solutions (polys b sys)) P (extra.map (decodePoint b).toEmbedding) ids)
  (local_ok : ∀ i ∈ ids, Correct (P i) (decodeAnswer b (solve i)))

include ht h1 cover in
theorem pullback_cover : Covers {p | testSystem t one sys p = true}
    (fun i => decodePoint b ⁻¹' P i) extra ids := by
  intro p
  rw [Set.mem_setOf_eq, test_iff b ht h1, cover]
  exact or_congr (Finset.mem_map' (decodePoint b).toEmbedding) Iff.rfl

/-- Only field-side geometry is required. Even the basis is erased from this computation. -/
@[macro_inline] def classifyEncoded :
    ClassificationOutput (Point d) (fun p => testSystem t one sys p = true) :=
  classify t one sys (fun i => decodePoint b ⁻¹' P i) solve extra ids
    (pullback_cover b ht h1 sys P extra ids cover)
    (fun i hi => (correct_decodeAnswer_iff b _ _).mp (local_ok i hi))

theorem classifyEncoded_spec : NodupOrFirst (CoordinateStream.point d)
    (classifyEncoded b ht h1 sys P solve extra ids cover local_ok) :=
  classify_spec t one sys _ solve extra ids _ _

theorem decode_classifyEncoded :
    decodePoint b '' represented (classifyEncoded b ht h1 sys P solve extra ids cover local_ok) =
      solutions (polys b sys) :=
  decode_represented b ht h1 sys _

/-- Decoding after encoding a plane-equation list recovers exactly its common zeros. -/
theorem decode_classify_encode (es : List (PlaneEquation K))
    (hcov : Covers (solutions es) P (extra.map (decodePoint b).toEmbedding) ids) :
    decodePoint b '' represented (classifyEncoded b ht h1 (es.map (CoordinateEquation.encode b))
      P solve extra ids (by rwa [polys_encode]) local_ok) = solutions es := by
  rw [decode_classifyEncoded, polys_encode]

/-- For encoded polynomials, coverage and the conclusion both refer to the original system. -/
theorem decode_classify_encodeSystem (Fs : List (MvPolynomial (Fin 2) K))
    (hcov : Covers (solutions (Fs.map PlaneEquation.mk)) P (extra.map (decodePoint b).toEmbedding) ids) :
    decodePoint b '' represented (classifyEncoded b ht h1 (CoordinateEncode.encodeSystem b Fs)
      P solve extra ids (by rwa [polys_encodeSystem]) local_ok) =
      {q | ∀ F ∈ Fs, (⟨F⟩ : PlaneEquation K).eval q = 0} := by
  rw [decode_classifyEncoded, polys_encodeSystem]
  exact Set.ext fun _ => List.forall_mem_map

/-- The output type of `Theorem53Data.classify` for the decoded equations. -/
def classifySystem : ClassificationOutput (K × K) (fun q => ∀ e ∈ polys b sys, e.eval q = 0) :=
  decodeOutput b ht h1 sys (classifyEncoded b ht h1 sys P solve extra ids cover local_ok)

theorem classifySystem_spec : NodupOrFirst (decodePoint b ∘ CoordinateStream.point d)
    (classifySystem b ht h1 sys P solve extra ids cover local_ok) :=
  decodeOutput_spec b ht h1 sys _ (classifyEncoded_spec b ht h1 sys P solve extra ids cover local_ok)

end Geometry

end HilbertTenth.CoordinateUnion
