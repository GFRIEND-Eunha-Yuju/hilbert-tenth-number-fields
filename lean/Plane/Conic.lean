import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Abel

/-! # Rational points of a soluble nonsingular plane conic

The input to the positive branch is a nonzero rational zero of a ternary form.
We construct a rational family in the actual projective quotient, using the polar
form to fix the scale. Only injectivity is needed, not surjectivity onto the conic.
Deciding isotropy (for instance by Hasse–Minkowski) is external to this file.
-/

namespace Plane.Conic

/-- Homogeneous coordinates on the rational projective plane. -/
abbrev V := Fin 3 → ℚ

/-- Projective points admitting a nonzero isotropic representative. -/
def points (Q : QuadraticForm ℚ V) : Set (Projectivization ℚ V) :=
  {p | ∃ (x : V) (hx : x ≠ 0), Q x = 0 ∧ Projectivization.mk ℚ x hx = p}

variable (Q : QuadraticForm ℚ V) {v u z : V}

/-- The polar functional at the base point is nonzero, so it can be normalized to one. -/
theorem exists_unit_pairing (hQ : Q.Nondegenerate) (hv : v ≠ 0) :
    ∃ u : V, Q.polarBilin v u = 1 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by decide)
  have hB : Q.polarBilin.Nondegenerate := by
    rwa [QuadraticMap.nondegenerate_polar_iff]
  obtain ⟨w, hw⟩ : ∃ w : V, Q.polarBilin v w ≠ 0 := by
    by_contra! h
    exact hv (hB.1 v h)
  refine ⟨(Q.polarBilin v w)⁻¹ • w, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]

/-- The kernel of a functional on three coordinates cannot lie in the base line. -/
theorem exists_direction (hv : v ≠ 0) :
    ∃ z : V, Q.polarBilin v z = 0 ∧ z ∉ Submodule.span ℚ ({v} : Set V) := by
  let F := Q.polarBilin v
  have hr := F.range.finrank_le
  rw [Module.finrank_self] at hr
  have hdim := F.finrank_range_add_finrank_ker
  have hV : Module.finrank ℚ V = 3 := by simp [V]
  have hn : ¬ F.ker ≤ Submodule.span ℚ ({v} : Set V) := by
    intro h
    have hk := Submodule.finrank_mono h
    rw [finrank_span_singleton hv] at hk
    omega
  obtain ⟨z, hz, hout⟩ := Set.not_subset.mp hn
  exact ⟨z, LinearMap.mem_ker.mp hz, hout⟩

/-- For `y = u + t z`, the vector `y - Q(y) v` lies on the conic when the polar
pairing of `v` with `y` is one. The polar form here is not divided by two. -/
def param (v u z : V) (t : ℚ) : V :=
  (-Q (u + t • z)) • v + (u + t • z)

theorem param_isotropic (h0 : Q v = 0) (hu : Q.polarBilin v u = 1)
    (hz : Q.polarBilin v z = 0) (t : ℚ) : Q (param Q v u z t) = 0 := by
  have hy : Q.polarBilin v (u + t • z) = 1 := by rw [map_add, hu, map_smul, hz]; simp
  rw [param, QuadraticMap.map_add Q, Q.map_smul, h0, ← Q.polarBilin_apply_apply,
    map_smul Q.polarBilin, LinearMap.smul_apply, hy]
  simp

theorem param_normalized (h0 : Q v = 0) (hu : Q.polarBilin v u = 1)
    (hz : Q.polarBilin v z = 0) (t : ℚ) : Q.polarBilin v (param Q v u z t) = 1 := by
  have hvv : Q.polarBilin v v = 0 := by
    rw [Q.polarBilin_apply_apply, Q.polar_self, h0, smul_zero]
  rw [param, map_add, map_smul, hvv, smul_zero, zero_add, map_add, hu, map_smul, hz]
  simp

theorem param_ne_zero (h0 : Q v = 0) (hu : Q.polarBilin v u = 1)
    (hz : Q.polarBilin v z = 0) (t : ℚ) : param Q v u z t ≠ 0 := by
  intro h
  have he := param_normalized Q h0 hu hz t
  rw [h, map_zero] at he
  exact zero_ne_one he

/-- Equality of vectors would put `(s - t) z` in the span of `v`. -/
theorem param_injective (v u z : V) (hout : z ∉ Submodule.span ℚ ({v} : Set V)) :
    Function.Injective (param Q v u z) := by
  intro s t h
  by_contra hst
  apply hout
  apply (Submodule.smul_mem_iff _ (sub_ne_zero.mpr hst)).mp
  apply Submodule.mem_span_singleton.mpr
  refine ⟨-Q (u + t • z) - -Q (u + s • z), ?_⟩
  unfold param at h
  rw [sub_smul, sub_smul]
  calc
    _ = (-Q (u + t • z) • v + (u + t • z)) -
        (-Q (u + s • z) • v + (u + t • z)) := by abel
    _ = _ := by rw [← h]; abel

/-- Projective equality only gives a scalar multiple. Both representatives have
polar coordinate one, so the scalar must be one. -/
theorem projective_injective (h0 : Q v = 0) (hu : Q.polarBilin v u = 1)
    (hz : Q.polarBilin v z = 0) (hout : z ∉ Submodule.span ℚ ({v} : Set V)) :
    Function.Injective (fun t : ℚ ↦
      Projectivization.mk ℚ (param Q v u z t) (param_ne_zero Q h0 hu hz t)) := by
  intro s t h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mp h
  have hscale := congrArg (Q.polarBilin v) ha
  rw [map_smul, param_normalized Q h0 hu hz, param_normalized Q h0 hu hz,
    smul_eq_mul, mul_one] at hscale
  rw [hscale, one_smul] at ha
  exact param_injective Q v u z hout ha.symm

/-- A nonzero rational zero suffices; no auxiliary frame or infinitude input is needed. -/
theorem exists_embedding (hQ : Q.Nondegenerate) (hv : v ≠ 0) (h0 : Q v = 0) :
    ∃ f : ℚ ↪ Projectivization ℚ V, ∀ t, f t ∈ points Q := by
  obtain ⟨u, hu⟩ := exists_unit_pairing Q hQ hv
  obtain ⟨z, hz, hout⟩ := exists_direction Q hv
  refine ⟨⟨_, projective_injective Q h0 hu hz hout⟩, fun t ↦ ?_⟩
  exact ⟨_, param_ne_zero Q h0 hu hz t, param_isotropic Q h0 hu hz t, rfl⟩

theorem infinite_points (hQ : Q.Nondegenerate) (hv : v ≠ 0) (h0 : Q v = 0) :
    (points Q).Infinite := by
  obtain ⟨f, hf⟩ := exists_embedding Q hQ hv h0
  exact (Set.infinite_range_of_injective f.injective).mono (Set.range_subset_iff.mpr hf)

/-- Delete any finite set of projective points, not necessarily on the conic. -/
theorem infinite_sdiff (hQ : Q.Nondegenerate) (hv : v ≠ 0) (h0 : Q v = 0)
    {E : Set (Projectivization ℚ V)} (hE : E.Finite) : (points Q \ E).Infinite :=
  (infinite_points Q hQ hv h0).sdiff hE

/-- Interface to an external decision of rational isotropy, including the negative case. -/
theorem infinite_sdiff_iff (hQ : Q.Nondegenerate) {E : Set (Projectivization ℚ V)}
    (hE : E.Finite) : (points Q \ E).Infinite ↔ ∃ x : V, x ≠ 0 ∧ Q x = 0 := by
  constructor
  · intro h
    obtain ⟨_, ⟨x, hx, h0, _⟩, _⟩ := h.nonempty
    exact ⟨x, hx, h0⟩
  · rintro ⟨x, hx, h0⟩
    exact infinite_sdiff Q hQ hx h0 hE

/-- For the decision branch, a surviving point is equivalent to infinitely many. -/
theorem nonempty_sdiff_iff_infinite (hQ : Q.Nondegenerate) {E : Set (Projectivization ℚ V)}
    (hE : E.Finite) : (points Q \ E).Nonempty ↔ (points Q \ E).Infinite := by
  refine ⟨?_, Set.Infinite.nonempty⟩
  rintro ⟨_, ⟨x, hx, h0, _⟩, _⟩
  exact infinite_sdiff Q hQ hx h0 hE

end Plane.Conic
