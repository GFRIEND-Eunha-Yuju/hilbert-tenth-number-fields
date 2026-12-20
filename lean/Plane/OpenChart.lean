import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Set.Finite.Basic

/-! # Principal opens in finite fibre calculations

`base` represents the other equations of a fibre. One extra coordinate enforces a
nonvanishing condition. The maps below transport *supplied* exact solution lists;
no enumeration is inferred from abstract finiteness. They do not test equality,
choose representatives, or discard repeated entries. The final section clears
fractions only on their specified domains. This is a pointwise reduction, not an
implementation of polynomial elimination or a dimension test.
-/

namespace Plane.OpenChart

variable {X K : Type*} [Field K]

/-- The original fibre restricted to a principal open. -/
def principal (base : Set X) (d : X → K) : Set X := {x | x ∈ base ∧ d x ≠ 0}

/-- The equation-only description of the extra condition. -/
def equations (base : Set X) (d : X → K) : Set (X × K) :=
  {p | p.1 ∈ base ∧ d p.1 * p.2 = 1}

/-- Total on ambient points; only its restriction to the open is used as an inverse. -/
def liftPoint (d : X → K) (x : X) : X × K := (x, (d x)⁻¹)

variable {base : Set X} {d : X → K}

theorem project_mem {p : X × K} (hp : p ∈ equations base d) :
    p.1 ∈ principal base d := ⟨hp.1, left_ne_zero_of_mul_eq_one hp.2⟩

theorem lift_mem {x : X} (hx : x ∈ principal base d) :
    liftPoint d x ∈ equations base d := ⟨hx.1, mul_inv_cancel₀ hx.2⟩

theorem lift_project {p : X × K} (hp : p ∈ equations base d) :
    liftPoint d p.1 = p := Prod.ext rfl (inv_eq_of_mul_eq_one_right hp.2)

/-- Projection is bijective, not just surjective, even for an empty fibre. -/
def pointEquiv (base : Set X) (d : X → K) : ↥(equations base d) ≃ ↥(principal base d) where
  toFun p := ⟨p.val.1, project_mem p.property⟩
  invFun x := ⟨liftPoint d x.val, lift_mem x.property⟩
  left_inv p := Subtype.ext (lift_project p.property)
  right_inv _ := rfl

theorem unique_iff (base : Set X) (d : X → K) (x : X) :
    (∃! z, (x, z) ∈ equations base d) ↔ x ∈ principal base d := by
  constructor
  · rintro ⟨z, hz, _⟩
    exact project_mem hz
  · intro hx
    exact ⟨_, lift_mem hx, fun _ hz ↦ eq_inv_of_mul_eq_one_right hz.2⟩

theorem finite_iff (base : Set X) (d : X → K) :
    (equations base d).Finite ↔ (principal base d).Finite := by
  rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]
  exact (pointEquiv base d).finite_iff

theorem nonempty_iff (base : Set X) (d : X → K) :
    (equations base d).Nonempty ↔ (principal base d).Nonempty :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, project_mem hp⟩, fun ⟨x, hx⟩ ↦ ⟨liftPoint d x, lift_mem hx⟩⟩

/-- A sound and exhaustive raw list. No uniqueness requirement on its entries. -/
def Exact {Y : Type*} (S : Set Y) (xs : List Y) : Prop := ∀ y, y ∈ xs ↔ y ∈ S

abbrev Table {Y : Type*} (S : Set Y) := {xs : List Y // Exact S xs}

def project (ps : List (X × K)) : List X := ps.map Prod.fst

def recover (d : X → K) (xs : List X) : List (X × K) := xs.map (liftPoint d)

variable {ps : List (X × K)} {xs : List X}

theorem project_exact (h : Exact (equations base d) ps) :
    Exact (principal base d) (project ps) := by
  intro x
  constructor
  · intro hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact project_mem ((h p).mp hp)
  · intro hx
    exact List.mem_map.mpr ⟨_, (h _).mpr (lift_mem hx), rfl⟩

theorem recover_exact (h : Exact (principal base d) xs) :
    Exact (equations base d) (recover d xs) := by
  intro p
  constructor
  · intro hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact lift_mem ((h x).mp hx)
  · intro hp
    exact List.mem_map.mpr ⟨_, (h _).mpr (project_mem hp), lift_project hp⟩

@[simp] theorem project_recover (d : X → K) (xs : List X) : project (recover d xs) = xs := by
  simp [project, recover, List.map_map, Function.comp_def, liftPoint]

/-- Soundness alone is sufficient for this round trip. -/
theorem recover_project (h : ∀ p ∈ ps, p ∈ equations base d) :
    recover d (project ps) = ps := by
  rw [recover, project, List.map_map]
  exact (List.map_congr_left (g := id) fun p hp ↦ lift_project (h p hp)).trans
    (congrFun List.map_id_fun ps)

theorem project_nodup (h : ∀ p ∈ ps, p ∈ equations base d) (hn : ps.Nodup) :
    (project ps).Nodup := by
  apply hn.map_on
  intro p hp q hq he
  exact (lift_project (h p hp)).symm.trans
    ((congrArg (liftPoint d) he).trans (lift_project (h q hq)))

theorem recover_nodup (d : X → K) (hn : xs.Nodup) : (recover d xs).Nodup :=
  hn.map (fun _ _ h ↦ congrArg Prod.fst h)

/-- Executable in both directions, including order and multiplicities. -/
def tableEquiv (base : Set X) (d : X → K) :
    Table (equations base d) ≃ Table (principal base d) where
  toFun ps := ⟨project ps.val, project_exact ps.property⟩
  invFun xs := ⟨recover d xs.val, recover_exact xs.property⟩
  left_inv ps := Subtype.ext (recover_project fun p hp ↦ (ps.property p).mp hp)
  right_inv xs := Subtype.ext (project_recover d xs.val)

/-- A finite list of functions, possibly empty and possibly with repetitions. -/
def product (ds : List (X → K)) (x : X) : K := (ds.map (fun d ↦ d x)).prod

theorem product_ne_zero_iff (ds : List (X → K)) (x : X) :
    product ds x ≠ 0 ↔ ∀ d ∈ ds, d x ≠ 0 := by
  induction ds with
  | nil => simp [product]
  | cons d ds ih =>
    change d x * product ds x ≠ 0 ↔ _
    rw [mul_ne_zero_iff, ih, List.forall_mem_cons]

def guarded (base : Set X) (ds : List (X → K)) : Set X :=
  {x | x ∈ base ∧ ∀ d ∈ ds, d x ≠ 0}

theorem guarded_eq (base : Set X) (ds : List (X → K)) :
    guarded base ds = principal base (product ds) := by
  ext x
  exact and_congr_right fun _ ↦ (product_ne_zero_iff ds x).symm

/-- One auxiliary coordinate suffices for all the guards together. -/
theorem guarded_finite_iff (base : Set X) (ds : List (X → K)) :
    (equations base (product ds)).Finite ↔ (guarded base ds).Finite := by
  rw [guarded_eq, finite_iff]

/-- On the domain where all denominators are defined, impose `num / den = rhs`. -/
structure FractionEq (X K : Type*) where
  num : X → K
  den : X → K
  rhs : X → K

variable (base : Set X) (ds : List (X → K)) (fs : List (FractionEq X K))

def original : Set X :=
  {x | x ∈ guarded base ds ∧ ∀ f ∈ fs, f.den x ≠ 0 ∧ f.num x / f.den x = f.rhs x}

def cleared (base : Set X) (fs : List (FractionEq X K)) : Set X :=
  {x | x ∈ base ∧ ∀ f ∈ fs, f.num x = f.rhs x * f.den x}

def common (ds : List (X → K)) (fs : List (FractionEq X K)) : X → K :=
  product (ds ++ fs.map FractionEq.den)

def augmented : Set (X × K) := equations (cleared base fs) (common ds fs)

theorem original_eq : original base ds fs = principal (cleared base fs) (common ds fs) := by
  ext x
  change ((x ∈ base ∧ ∀ d ∈ ds, d x ≠ 0) ∧
    ∀ f ∈ fs, f.den x ≠ 0 ∧ f.num x / f.den x = f.rhs x) ↔
    (x ∈ base ∧ ∀ f ∈ fs, f.num x = f.rhs x * f.den x) ∧ common ds fs x ≠ 0
  rw [common, product_ne_zero_iff, List.forall_mem_append, List.forall_mem_map]
  constructor
  · rintro ⟨⟨hb, hd⟩, hf⟩
    exact ⟨⟨hb, fun f h ↦ (div_eq_iff (hf f h).1).mp (hf f h).2⟩, hd, fun f h ↦ (hf f h).1⟩
  · rintro ⟨⟨hb, he⟩, hd, hn⟩
    exact ⟨⟨hb, hd⟩, fun f h ↦ ⟨hn f h, (div_eq_iff (hn f h)).mpr (he f h)⟩⟩

/-- All original guards and fractions admit a unique common inverse exactly on the fibre. -/
theorem augmented_unique_iff (x : X) :
    (∃! z, (x, z) ∈ augmented base ds fs) ↔ x ∈ original base ds fs := by
  rw [original_eq, augmented, unique_iff]

def augmentedEquiv : ↥(augmented base ds fs) ≃ ↥(original base ds fs) :=
  (pointEquiv (cleared base fs) (common ds fs)).trans
    (Equiv.subtypeEquivRight fun x ↦ by rw [original_eq])

theorem augmented_finite_iff : (augmented base ds fs).Finite ↔ (original base ds fs).Finite := by
  rw [original_eq, augmented, finite_iff]

/-- The two directions retain the literal maps on raw lists, with no equality tests. -/
theorem augmented_project (h : Exact (augmented base ds fs) ps) :
    Exact (original base ds fs) (project ps) := by
  rw [original_eq]
  exact project_exact h

theorem augmented_recover (h : Exact (original base ds fs) xs) :
    Exact (augmented base ds fs) (recover (common ds fs) xs) := by
  rw [original_eq] at h
  exact recover_exact h

def augmentedTables : Table (augmented base ds fs) ≃ Table (original base ds fs) where
  toFun ps := ⟨project ps.val, augmented_project base ds fs ps.property⟩
  invFun xs := ⟨_, augmented_recover base ds fs xs.property⟩
  left_inv ps := Subtype.ext (recover_project (base := cleared base fs)
    fun p hp ↦ (ps.property p).mp hp)
  right_inv xs := Subtype.ext (project_recover _ xs.val)

end Plane.OpenChart
