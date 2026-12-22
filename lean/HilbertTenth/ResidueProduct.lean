import HilbertTenth.Foundations
import HilbertTenth.JointResidue
import HilbertTenth.ResidueSaturation

/-!
# Membership from a finite family of residue maps

Map the generators into the dependent product **before** closing under ring operations.
All coordinates then have one common lift. Neither the source ring nor its subring needs
an equality or membership test. The intersection of the kernels is the exact condition
for this procedure to decide membership on all inputs.
-/

namespace HilbertTenth.ResidueProduct

variable {D ι : Type*} {T : ι → Type*} [Ring D] [∀ i, Ring (T i)]
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]

/-- A reusable table of tuples, computed solely from the maps and the generators. -/
def table (f : ∀ i, D →+* T i) (s : Finset D) : Finset (∀ i, T i) :=
  ResidueSaturation.saturate (s.image (Pi.ringHom f))

theorem table_eq_map (A : Subring D) (f : ∀ i, D →+* T i) (s : Finset D)
    (hgen : A = Subring.closure (s : Set D)) :
    (table f s : Set (∀ i, T i)) = A.map (Pi.ringHom f) := by
  ext y
  rw [Finset.mem_coe, table, ResidueSaturation.mem_saturate_image, SetLike.mem_coe,
    Subring.mem_map, hgen]

/-- Both finite closure algorithms give the same table for `JointResidue.checkJoint`. -/
theorem table_eq_imageTable (f : ∀ i, D →+* T i) (s : Finset D) :
    table f s = JointResidue.imageTable (Pi.ringHom f) s := by
  apply Finset.coe_injective
  rw [table_eq_map _ f s rfl, JointResidue.imageTable_eq_map _ _ s rfl]

/-- One witness, not one witness per coordinate. No kernel assumption is needed here. -/
theorem mem_table_iff (f : ∀ i, D →+* T i) (s : Finset D) (y : ∀ i, T i) :
    y ∈ table f s ↔ ∃ a ∈ Subring.closure (s : Set D), ∀ i, f i a = y i := by
  rw [← Finset.mem_coe, table_eq_map _ f s rfl, SetLike.mem_coe,
    JointResidue.mem_jointImage_iff]

/-- One lookup in the joint table. Partially apply to `f` and `s` to reuse the table. -/
def check (f : ∀ i, D →+* T i) (s : Finset D) : D → Bool :=
  JointResidue.checkJoint f (table f s)

theorem check_iff_common_lift (f : ∀ i, D →+* T i) (s : Finset D) (x : D) :
    check f s x = true ↔ ∃ a ∈ Subring.closure (s : Set D), ∀ i, f i a = f i x := by
  unfold check JointResidue.checkJoint JointResidue.check
  rw [decide_eq_true_iff, mem_table_iff]
  rfl

/-- Only the joint kernel is required to lie in the subring. -/
theorem check_correct (A : Subring D) (f : ∀ i, D →+* T i) (s : Finset D)
    (hgen : A = Subring.closure (s : Set D))
    (hker : ((⨅ i, RingHom.ker (f i) : Ideal D) : Set D) ⊆ A) (x : D) :
    check f s x = true ↔ x ∈ A :=
  JointResidue.checkJoint_correct A f hker _ (table_eq_map A f s hgen) x

/-- Necessity: every element of the joint kernel has the same tuple as zero. -/
theorem check_correct_iff (A : Subring D) (f : ∀ i, D →+* T i) (s : Finset D)
    (hgen : A = Subring.closure (s : Set D)) :
    (∀ x, check f s x = true ↔ x ∈ A) ↔
      ((⨅ i, RingHom.ker (f i) : Ideal D) : Set D) ⊆ A := by
  refine ⟨fun h => ?_, check_correct A f s hgen⟩
  rw [← Pi.ker_ringHom]
  intro x hx
  apply (h x).mp
  apply (check_iff_common_lift f s x).mpr
  refine ⟨0, (Subring.closure (s : Set D)).zero_mem, ?_⟩
  exact congrFun ((map_zero (Pi.ringHom f)).trans (RingHom.mem_ker.mp hx).symm)

/-- A local decision procedure; the hypotheses are proofs, not inputs to the computation. -/
def decidableMem (A : Subring D) (f : ∀ i, D →+* T i) (s : Finset D)
    (hgen : A = Subring.closure (s : Set D))
    (hker : ((⨅ i, RingHom.ker (f i) : Ideal D) : Set D) ⊆ A) (x : D) :
    Decidable (x ∈ A) :=
  decidable_of_iff (check f s x = true) (check_correct A f s hgen hker x)

/-- The membership component for the bundled presentation in `Theorem72Data`. -/
def decidableMemCarrier {K : Type*} [CommRing K] (A : FiniteGeneratedSubring K)
    (f : ∀ i, K →+* T i)
    (hker : ((⨅ i, RingHom.ker (f i) : Ideal K) : Set K) ⊆ A.carrier) (x : K) :
    Decidable (x ∈ A.carrier) :=
  decidableMem A.carrier f A.generators A.generated hker x

/-- Regression: the two projections have zero joint kernel. Both individual images
contain the requested coordinate of `(0,1)`, but the empty generating set produces
only constant pairs, so the joint check rejects it. -/
theorem separate_tests_insufficient (R : Type*) [Ring R] [Nontrivial R]
    [Fintype R] [DecidableEq R] :
    let f := Pi.evalRingHom (fun _ : Bool => R)
    let s : Finset (Bool → R) := ∅
    let A := Subring.closure (s : Set (Bool → R))
    let x : Bool → R := fun b => if b then 1 else 0
    ((⨅ i, RingHom.ker (f i) : Ideal (Bool → R)) : Set (Bool → R)) ⊆ A ∧
      (∀ i, f i x ∈ A.map (f i)) ∧ x ∉ A ∧ check f s x = false := by
  intro f s A x
  have hk : ((⨅ i, RingHom.ker (f i) : Ideal (Bool → R)) : Set (Bool → R)) ⊆ A := by
    rw [← Pi.ker_ringHom]
    intro z hz
    have he : z = 0 := RingHom.mem_ker.mp hz
    rw [he]
    exact A.zero_mem
  have hx : x ∉ A := by
    have he : Set.EqOn (f false) (f true) (s : Set (Bool → R)) := by simp [s, Set.EqOn]
    intro h
    exact zero_ne_one (RingHom.eqOn_set_closure he h : (0 : R) = 1)
  refine ⟨hk, ?_, hx, Bool.eq_false_iff.mpr (fun h => hx ((check_correct A f s rfl hk x).mp h))⟩
  intro i
  cases i
  · exact (A.map (f false)).zero_mem
  · exact (A.map (f true)).one_mem

end HilbertTenth.ResidueProduct
