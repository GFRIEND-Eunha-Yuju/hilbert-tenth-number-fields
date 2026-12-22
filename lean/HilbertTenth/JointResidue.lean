import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Finset.NAry
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Joint residue tests for subring membership

The maps in a family act on one element of the ambient ring. The residue table is
therefore the image under the product map, not the product of the individual images.
The pullback argument needs no finiteness. A finite table can be supplied directly
or computed once from generators when the target ring is effectively finite.
-/

namespace HilbertTenth.JointResidue

variable {D R : Type*} [Ring D] [Ring R]

/-- Pull back the image of a subring along a map whose kernel it contains. -/
theorem mem_iff_map_mem (A : Subring D) (f : D →+* R)
    (hker : (RingHom.ker f : Set D) ⊆ A) (x : D) :
    x ∈ A ↔ f x ∈ A.map f := by
  rw [RingHom.ker_eq] at hker
  change x ∈ A ↔ x ∈ (A.map f).comap f
  rw [Subring.comap_map_eq_self hker]

/-- Reduction modulo an ideal contained in `A`. Two-sidedness is automatic in a
commutative ring. -/
theorem mem_iff_mk_mem (A : Subring D) (I : Ideal D) [I.IsTwoSided]
    (hI : (I : Set D) ⊆ A) (x : D) :
    x ∈ A ↔ Ideal.Quotient.mk I x ∈ A.map (Ideal.Quotient.mk I) :=
  mem_iff_map_mem A (Ideal.Quotient.mk I) (by rwa [Ideal.mk_ker]) x

section Joint

variable {ι : Type*} {T : ι → Type*} [∀ i, Ring (T i)]

/-- The quantifier over the lift precedes the quantifier over coordinates. -/
theorem mem_jointImage_iff (A : Subring D) (f : ∀ i, D →+* T i) (y : ∀ i, T i) :
    y ∈ A.map (Pi.ringHom f) ↔ ∃ a ∈ A, ∀ i, f i a = y i := by
  rw [Subring.mem_map]
  exact ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, congrFun e⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, funext e⟩⟩

/-- Only the intersection of the kernels must be contained in `A`. -/
theorem mem_iff_joint_mem (A : Subring D) (f : ∀ i, D →+* T i)
    (hker : ((⨅ i, RingHom.ker (f i) : Ideal D) : Set D) ⊆ A) (x : D) :
    x ∈ A ↔ Pi.ringHom f x ∈ A.map (Pi.ringHom f) :=
  mem_iff_map_mem A (Pi.ringHom f) (by rwa [Pi.ker_ringHom]) x

/-- Simultaneous congruences modulo a family of ideals. No coprimality is needed. -/
theorem mem_iff_joint_mk_mem (A : Subring D) (I : ι → Ideal D) [∀ i, (I i).IsTwoSided]
    (hI : ((⨅ i, I i : Ideal D) : Set D) ⊆ A) (x : D) :
    x ∈ A ↔ Pi.ringHom (fun i => Ideal.Quotient.mk (I i)) x ∈
      A.map (Pi.ringHom fun i => Ideal.Quotient.mk (I i)) :=
  mem_iff_map_mem A _ (by rwa [Ideal.ker_Pi_Quotient_mk]) x

end Joint

/-- Lift a test on the residue ring, without a decision procedure on `D`. -/
def check (f : D →+* R) (test : R → Bool) (x : D) : Bool := test (f x)

theorem check_correct (A : Subring D) (f : D →+* R)
    (hker : (RingHom.ker f : Set D) ⊆ A) (test : R → Bool)
    (htest : ∀ y, test y = true ↔ y ∈ A.map f) (x : D) :
    check f test x = true ↔ x ∈ A :=
  (htest (f x)).trans (mem_iff_map_mem A f hker x).symm

section JointTable

variable {ι : Type*} {T : ι → Type*} [∀ i, Ring (T i)] [DecidableEq (∀ i, T i)]

/-- One lookup of the entire tuple. The table may be finite even when the target is not. -/
def checkJoint (f : ∀ i, D →+* T i) (table : Finset (∀ i, T i)) (x : D) : Bool :=
  check (Pi.ringHom f) (fun y => decide (y ∈ table)) x

theorem checkJoint_correct (A : Subring D) (f : ∀ i, D →+* T i)
    (hker : ((⨅ i, RingHom.ker (f i) : Ideal D) : Set D) ⊆ A)
    (table : Finset (∀ i, T i)) (htable : (table : Set (∀ i, T i)) = A.map (Pi.ringHom f))
    (x : D) : checkJoint f table x = true ↔ x ∈ A := by
  apply check_correct A (Pi.ringHom f) (by rwa [Pi.ker_ringHom])
  intro y
  rw [decide_eq_true_iff]
  change y ∈ (table : Set (∀ i, T i)) ↔ _
  rw [htable, SetLike.mem_coe]

end JointTable

section Construction

variable [DecidableEq R]

/-- One round of closing a finite set under the unital ring operations. -/
private def step (s : Finset R) : Finset R :=
  s ∪ insert 0 (insert 1 (s.image Neg.neg ∪
    (Finset.image₂ (· + ·) s s ∪ Finset.image₂ (· * ·) s s)))

private theorem step_subset_iff (s : Finset R) (t : Set R) :
    (step s : Set R) ⊆ t ↔ (s : Set R) ⊆ t ∧ 0 ∈ t ∧ 1 ∈ t ∧
      (∀ a ∈ s, -a ∈ t) ∧ (∀ a ∈ s, ∀ b ∈ s, a + b ∈ t) ∧
      (∀ a ∈ s, ∀ b ∈ s, a * b ∈ t) := by
  simp only [Set.subset_def, Finset.mem_coe, step, Finset.forall_mem_union,
    Finset.forall_mem_insert, Finset.forall_mem_image, Finset.forall_mem_image₂]

private theorem closure_step (s : Finset R) :
    Subring.closure (step s : Set R) = Subring.closure (s : Set R) := by
  let B := Subring.closure (s : Set R)
  have hs : (s : Set R) ⊆ B := Subring.subset_closure
  refine le_antisymm (Subring.closure_le.mpr ((step_subset_iff s B).mpr ?_))
    (Subring.closure_mono (show s ⊆ step s from Finset.subset_union_left))
  exact ⟨hs, B.zero_mem, B.one_mem, fun _ ha => B.neg_mem (hs ha),
    fun _ ha _ hb => B.add_mem (hs ha) (hs hb), fun _ ha _ hb => B.mul_mem (hs ha) (hs hb)⟩

private theorem stable (s : Finset R) (h : step s ⊆ s) :
    (s : Set R) = Subring.closure (s : Set R) := by
  obtain ⟨-, h0, h1, hn, ha, hm⟩ := (step_subset_iff s s).mp h
  refine Set.Subset.antisymm Subring.subset_closure ?_
  intro x hx
  induction hx using Subring.closure_induction with
  | mem _ h => exact h
  | zero => exact h0
  | one => exact h1
  | neg _ _ ih => exact hn _ ih
  | add _ _ _ _ ih ik => exact ha _ ih _ ik
  | mul _ _ _ _ ih ik => exact hm _ ih _ ik

/-- Stop at the first fixed point. Every recursive call adds at least one element. -/
private def saturate : ℕ → Finset R → Finset R
  | 0, s => s
  | n + 1, s =>
    let t := step s
    if t ⊆ s then s else saturate n t

variable [Fintype R]

private theorem saturate_spec (n : ℕ) (s : Finset R) (bound : Fintype.card R ≤ s.card + n) :
    (saturate n s : Set R) = Subring.closure (s : Set R) := by
  induction n generalizing s with
  | zero =>
    have full := s.card_eq_iff_eq_univ.mp (le_antisymm s.card_le_univ (by simpa using bound))
    rw [saturate, full, Finset.coe_univ, Subring.closure_univ, Subring.coe_top]
  | succ n ih =>
    simp only [saturate]
    split
    · exact stable s ‹step s ⊆ s›
    · rename_i h
      have growth : s.card < (step s).card := Finset.card_lt_card ⟨Finset.subset_union_left, h⟩
      rw [ih (step s) (by omega), closure_step]

/-- Compute the image of a generated subring using only the images of its generators.
For a family of maps use `imageTable (Pi.ringHom f) generators`. -/
def imageTable (f : D →+* R) (generators : Finset D) : Finset R :=
  saturate (Fintype.card R) (generators.image f)

theorem imageTable_eq_map (A : Subring D) (f : D →+* R) (generators : Finset D)
    (hgen : A = Subring.closure (generators : Set D)) :
    (imageTable f generators : Set R) = A.map f := by
  rw [imageTable, saturate_spec _ _ (Nat.le_add_left _ _), Finset.coe_image, hgen,
    RingHom.map_closure]

end Construction

/-- End-to-end check from generators, with no membership oracle or assumed image table. -/
theorem checkJoint_generators_correct {ι : Type*} {T : ι → Type*} [∀ i, Ring (T i)]
    [DecidableEq (∀ i, T i)] [Fintype (∀ i, T i)] (A : Subring D) (f : ∀ i, D →+* T i)
    (hker : ((⨅ i, RingHom.ker (f i) : Ideal D) : Set D) ⊆ A)
    (generators : Finset D) (hgen : A = Subring.closure (generators : Set D)) (x : D) :
    checkJoint f (imageTable (Pi.ringHom f) generators) x = true ↔ x ∈ A :=
  checkJoint_correct A f hker _ (imageTable_eq_map A _ generators hgen) x

end HilbertTenth.JointResidue
