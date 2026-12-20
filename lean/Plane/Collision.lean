import Plane.Smooth

/-! # Fixed points of an equivariant map with small geometric fibres

`X` and `Y` model geometric points (possibly of opens), not schemes. Rationality in
this model means being fixed by every supplied permutation. The caller must justify
this interpretation, equivariance, existence of geometric lifts and the two-point bound.
In particular we do not construct a projection or prove that a good centre exists.
-/

namespace Plane.Collision

variable {I X Y : Type*}

/-- An indexed family suffices: neither finiteness nor an enumeration of the group is used. -/
def fixed (σ : I → Equiv.Perm X) : Set X := {x | ∀ i, σ i x = x}

/-- Stability of an unordered pair permits the two entries to be interchanged. -/
def Stable (σ : I → Equiv.Perm X) (a b : X) : Prop :=
  ∀ i, (σ i a = a ∧ σ i b = b) ∨ (σ i a = b ∧ σ i b = a)

def NoCollision (σ : I → Equiv.Perm X) (f : X → Y) : Prop :=
  ∀ a b, a ≠ b → Stable σ a b → f a ≠ f b

/-- If two distinct lifts are known, they exhaust the fibre. Multiplicities play no role. -/
def AtMostTwo (f : X → Y) (y : Y) : Prop :=
  ∀ a b, a ≠ b → f a = y → f b = y → ∀ z, f z = y → z = a ∨ z = b

def Equivariant (σ : I → Equiv.Perm X) (τ : I → Equiv.Perm Y) (f : X → Y) : Prop :=
  ∀ i x, f (σ i x) = τ i (f x)

variable {σ : I → Equiv.Perm X} {τ : I → Equiv.Perm Y} {f : X → Y}
  {a b : X} {y : Y}

theorem singleton_fixed (h : ∀ i, σ i a ∈ ({a} : Set X)) : a ∈ fixed σ :=
  fun i ↦ Set.mem_singleton_iff.mp (h i)

/-- A stable pair is split or some permutation swaps the two members. In the latter
case neither is fixed, even though the pair as a whole is stable. -/
theorem pair_cases (hne : a ≠ b) (hs : Stable σ a b) :
    (a ∈ fixed σ ∧ b ∈ fixed σ) ∨
    (a ∉ fixed σ ∧ b ∉ fixed σ ∧ ∃ i, σ i a = b ∧ σ i b = a) := by
  by_cases h : ∃ i, σ i a = b ∧ σ i b = a
  · obtain ⟨i, ha, hb⟩ := h
    exact Or.inr ⟨fun h₁ ↦ hne ((h₁ i).symm.trans ha),
      fun h₂ ↦ hne (hb.symm.trans (h₂ i)), i, ha, hb⟩
  · have both := fun i ↦ (hs i).resolve_right (fun he ↦ h ⟨i, he⟩)
    exact Or.inl ⟨fun i ↦ (both i).1, fun i ↦ (both i).2⟩

theorem maps_fixed (eqv : Equivariant σ τ f) : Set.MapsTo f (fixed σ) (fixed τ) := by
  intro x hx i
  rw [← eqv, hx i]

theorem fibre_stable (eqv : Equivariant σ τ f) (hy : y ∈ fixed τ)
    (ha : f a = y) (i : I) : f (σ i a) = y := by
  rw [eqv, ha, hy i]

theorem unique_fixed (eqv : Equivariant σ τ f) (hy : y ∈ fixed τ)
    (ha : f a = y) (unique : ∀ x, f x = y → x = a) : a ∈ fixed σ := by
  apply singleton_fixed
  exact fun i ↦ Set.mem_singleton_iff.mpr (unique _ (fibre_stable eqv hy ha i))

/-- Two geometric lifts over a fixed target form a stable unordered pair. -/
theorem two_stable (eqv : Equivariant σ τ f) (hy : y ∈ fixed τ) (small : AtMostTwo f y)
    (hne : a ≠ b) (ha : f a = y) (hb : f b = y) : Stable σ a b := by
  intro i
  have exhaust := small a b hne ha hb
  have distinct : σ i a ≠ σ i b := (σ i).injective.ne hne
  rcases exhaust _ (fibre_stable eqv hy ha i) with h | h <;>
    rcases exhaust _ (fibre_stable eqv hy hb i) with k | k
  · exact (distinct (h.trans k.symm)).elim
  · exact Or.inl ⟨h, k⟩
  · exact Or.inr ⟨h, k⟩
  · exact (distinct (h.trans k.symm)).elim

/-- Conversely a stable collision always has fixed image, even without a fibre bound. -/
theorem collision_fixed (eqv : Equivariant σ τ f) (hs : Stable σ a b)
    (he : f a = f b) : f a ∈ fixed τ := by
  intro i
  rw [← eqv]
  rcases hs i with h | h
  · rw [h.1]
  · rw [h.1, he]

/-- No stable collision and a small nonempty fibre force geometric uniqueness,
not merely uniqueness among fixed lifts. -/
theorem unique_lift (eqv : Equivariant σ τ f) (free : NoCollision σ f)
    (hy : y ∈ fixed τ) (lift : ∃ x, f x = y) (small : AtMostTwo f y) :
    ∃ a, a ∈ fixed σ ∧ f a = y ∧ ∀ b, f b = y → b = a := by
  obtain ⟨x, hx⟩ := lift
  have unique : ∀ z, f z = y → z = x := by
    intro z hz
    by_contra hne
    exact free z x hne (two_stable eqv hy small hne hz hx) (hz.trans hx.symm)
  exact ⟨x, unique_fixed eqv hy hx unique, hx, unique⟩

/-- Only fibres over fixed targets require assumptions. The lifts in `cover` may be
arbitrary geometric points; asking for fixed lifts here would be circular. -/
theorem bijOn_fixed (eqv : Equivariant σ τ f) (free : NoCollision σ f)
    (cover : ∀ y ∈ fixed τ, ∃ x, f x = y) (small : ∀ y ∈ fixed τ, AtMostTwo f y) :
    Set.BijOn f (fixed σ) (fixed τ) := by
  refine ⟨maps_fixed eqv, ?_, ?_⟩
  · intro x hx z hz he
    by_contra hne
    exact free x z hne (fun i ↦ Or.inl ⟨hx i, hz i⟩) he
  · intro z hz
    obtain ⟨x, hx, he, _⟩ := unique_lift eqv free hz (cover z hz) (small z hz)
    exact ⟨x, hx, he⟩

/-- With the two-point bound, a stable collision obstructs either injectivity (split)
or surjectivity (swapped). Thus the exclusion is also necessary. -/
theorem noCollision_of_bijOn (eqv : Equivariant σ τ f)
    (small : ∀ y ∈ fixed τ, AtMostTwo f y) (bij : Set.BijOn f (fixed σ) (fixed τ)) :
    NoCollision σ f := by
  intro x z hne hs he
  have hy := collision_fixed eqv hs he
  rcases pair_cases hne hs with ⟨hx, hz⟩ | ⟨hx, hz, _⟩
  · exact hne (bij.injOn hx hz he)
  · obtain ⟨w, hw, hwe⟩ := bij.surjOn hy
    rcases small _ hy x z hne rfl he.symm w hwe with rfl | rfl
    · exact hx hw
    · exact hz hw

/-- Bridge to `Smooth`: these are fixed loci on the chosen opens, so there are no
additional deletions here. The forward function remains the supplied `f`. -/
def chart (eqv : Equivariant σ τ f) (free : NoCollision σ f)
    (cover : ∀ y ∈ fixed τ, ∃ x, f x = y) (small : ∀ y ∈ fixed τ, AtMostTwo f y) :
    Smooth.Chart (fixed σ) (fixed τ) where
  E := ∅
  S := ∅
  push := f
  deleted := by simp
  singular := by simp
  bij := by simpa using bijOn_fixed eqv free cover small

/-- Standard group-action specialisation. -/
theorem group_bijOn {G : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (eqv : ∀ (g : G) x, f (g • x) = g • f x)
    (free : NoCollision (MulAction.toPerm : G → Equiv.Perm X) f)
    (cover : ∀ y, (∀ g : G, g • y = y) → ∃ x, f x = y)
    (small : ∀ y, (∀ g : G, g • y = y) → AtMostTwo f y) :
    Set.BijOn f {x | ∀ g : G, g • x = x} {y | ∀ g : G, g • y = y} :=
  bijOn_fixed (σ := (MulAction.toPerm : G → Equiv.Perm X))
    (τ := (MulAction.toPerm : G → Equiv.Perm Y)) (f := f) eqv free cover small

/-- Single-involution specialisation; a forbidden pair may be swapped rather than split. -/
theorem involution_bijOn {s : X → X} {t : Y → Y} (hs : Function.Involutive s)
    (ht : Function.Involutive t) (eqv : ∀ x, f (s x) = t (f x))
    (free : ∀ x z, x ≠ z → ((s x = x ∧ s z = z) ∨ (s x = z ∧ s z = x)) → f x ≠ f z)
    (cover : ∀ y, t y = y → ∃ x, f x = y) (small : ∀ y, t y = y → AtMostTwo f y) :
    Set.BijOn f {x | s x = x} {y | t y = y} := by
  let ρ := fun _ : Unit ↦ hs.toPerm
  let υ := fun _ : Unit ↦ ht.toPerm
  have h := bijOn_fixed (σ := ρ) (τ := υ) (f := f) (fun _ ↦ eqv)
    (fun x z hn hp ↦ free x z hn (hp ())) (fun y hy ↦ cover y (hy ()))
    (fun y hy ↦ small y (hy ()))
  have hx : fixed ρ = {x | s x = x} := Set.ext fun _ ↦ ⟨fun a ↦ a (), fun a _ ↦ a⟩
  have hy : fixed υ = {y | t y = y} := Set.ext fun _ ↦ ⟨fun a ↦ a (), fun a _ ↦ a⟩
  rw [hx, hy] at h
  exact h

end Plane.Collision
