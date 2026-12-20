import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Rational zeros on geometrically reducible hypersurfaces

An intersection of two factors is singular by Leibniz. At a base-field point,
vanishing of one factor implies vanishing of its conjugate. More generally, for an
irreducible polynomial becoming reducible over a Galois extension, we derive the
singularity directly, without assuming an orbit decomposition or choosing a second
vanishing factor. Only the Jacobian equations, not an algorithm to solve them,
are asserted here.
-/

namespace Plane.ConjugateSingular
open MvPolynomial

variable {ι k K : Type*} [Field k] [Field K]

/-- The affine hypersurface equation and all its first partials. -/
def Singular (F : MvPolynomial ι k) (x : ι → k) : Prop :=
  eval x F = 0 ∧ ∀ i, eval x (pderiv i F) = 0

variable {F : MvPolynomial ι k} {x : ι → k} {g h : MvPolynomial ι K}

/-- The Leibniz step at an arbitrary extension-valued point. -/
theorem eval₂_intersection (φ : k →+* K) (y : ι → K)
    (fac : MvPolynomial.map φ F = g * h) (hg : eval y g = 0) (hh : eval y h = 0) :
    eval₂ φ y F = 0 ∧ ∀ i, eval₂ φ y (pderiv i F) = 0 := by
  constructor
  · rw [eval₂_eq_eval_map, fac, map_mul, hg, zero_mul]
  · intro i
    rw [eval₂_eq_eval_map, ← pderiv_map, fac, pderiv_mul]
    simp only [map_add, map_mul, hg, hh, mul_zero, zero_mul, add_zero]

/-- Injectivity of the coefficient embedding brings all equations back downstairs. -/
theorem intersection (φ : k →+* K) (fac : MvPolynomial.map φ F = g * h)
    (hg : eval (φ ∘ x) g = 0) (hh : eval (φ ∘ x) h = 0) : Singular F x := by
  obtain ⟨hF, hd⟩ := eval₂_intersection φ (φ ∘ x) fac hg hh
  constructor
  · apply φ.injective
    rw [eval₂_comp, map_zero, hF]
  · intro i
    apply φ.injective
    rw [eval₂_comp, map_zero, hd i]

variable [Algebra k K]

/-- Coefficient conjugation commutes with evaluation at a base-field point. -/
theorem eval_conjugate (σ : K ≃ₐ[k] K) (x : ι → k) (g : MvPolynomial ι K) :
    eval (algebraMap k K ∘ x) (MvPolynomial.map σ.toRingEquiv.toRingHom g) =
      σ (eval (algebraMap k K ∘ x) g) := by
  have hx : σ.toRingEquiv.toRingHom ∘ (algebraMap k K ∘ x) = algebraMap k K ∘ x :=
    funext fun i ↦ σ.commutes (x i)
  exact (show σ.toRingEquiv.toRingHom (eval (algebraMap k K ∘ x) g) = _ by
    rw [map_eval, hx]).symm

/-- A cofactor is allowed. Only one vanishing assumption is needed; the product
must divide the polynomial (two separate divisibilities alone need not suffice). -/
theorem conjugate_pair (σ : K ≃ₐ[k] K)
    (fac : g * MvPolynomial.map σ.toRingEquiv.toRingHom g ∣ MvPolynomial.map (algebraMap k K) F)
    (hg : eval (algebraMap k K ∘ x) g = 0) : Singular F x := by
  obtain ⟨r, hr⟩ := fac
  rw [mul_assoc] at hr
  apply intersection (algebraMap k K) hr hg
  rw [map_mul, eval_conjugate, hg, map_zero, zero_mul]

/-- Find a prime through the given point by factoring a nonzero polynomial. -/
private theorem prime_through (G : MvPolynomial ι K) (y : ι → K) (hne : G ≠ 0)
    (hz : eval y G = 0) : ∃ p, Prime p ∧ p ∣ G ∧ eval y p = 0 := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hne rfl).elim
  | h₂ u hu => exact ((hu.map (eval y)).ne_zero hz).elim
  | h₃ a p ha hp ih =>
    rw [map_mul, mul_eq_zero] at hz
    rcases hz with h | h
    · exact ⟨p, hp, dvd_mul_right _ _, h⟩
    · obtain ⟨q, hq, hqa, hqy⟩ := ih ha h
      exact ⟨q, hq, dvd_mul_of_dvd_right hqa _, hqy⟩

private theorem fixed_base (σ : K ≃ₐ[k] K) (F : MvPolynomial ι k) :
    MvPolynomial.map σ.toRingEquiv.toRingHom (MvPolynomial.map (algebraMap k K) F) =
      MvPolynomial.map (algebraMap k K) F := by
  rw [map_map, show σ.toRingEquiv.toRingHom.comp (algebraMap k K) = algebraMap k K from
    RingHom.ext fun a ↦ σ.commutes a]

private theorem descend [IsGalois k K] (g : MvPolynomial ι K)
    (fixed : ∀ σ : K ≃ₐ[k] K, MvPolynomial.map σ.toRingEquiv.toRingHom g = g) :
    ∃ f : MvPolynomial ι k, MvPolynomial.map (algebraMap k K) f = g := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨n, _, rfl⟩ := mem_coeffs_iff.mp hc
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  exact (coeff_map σ.toRingEquiv.toRingHom g n).symm.trans
    (congrArg (fun q : MvPolynomial ι K ↦ q.coeff n) (fixed σ))

/-- If the cofactor misses the point, a prime through it must divide its own
conjugate. Normalising the cofactor by its value removes the scalar ambiguity. -/
private theorem fixed_normalized (σ : K ≃ₐ[k] K) (hp : Prime g)
    (fac : MvPolynomial.map (algebraMap k K) F = g * h)
    (hg : eval (algebraMap k K ∘ x) g = 0) (hh : eval (algebraMap k K ∘ x) h ≠ 0) :
    MvPolynomial.map σ.toRingEquiv.toRingHom (C (eval (algebraMap k K ∘ x) h)⁻¹ * h) =
      C (eval (algebraMap k K ∘ x) h)⁻¹ * h := by
  let τ := σ.toRingEquiv.toRingHom
  let y := algebraMap k K ∘ x
  have he : MvPolynomial.map τ g * MvPolynomial.map τ h = g * h := by
    rw [← map_mul, ← fac, fixed_base]
  have hd : g ∣ MvPolynomial.map τ g := by
    apply (hp.dvd_or_dvd (show g ∣ MvPolynomial.map τ g * MvPolynomial.map τ h by
      rw [he]; exact dvd_mul_right _ _)).resolve_right
    rintro ⟨q, hq⟩
    have hz : σ (eval y h) = 0 := by
      rw [← eval_conjugate, hq, map_mul, hg, zero_mul]
    exact hh (σ.injective (hz.trans (map_zero σ).symm))
  obtain ⟨u, hu⟩ := hd
  have hi : Irreducible (MvPolynomial.map τ g) :=
    (MulEquiv.irreducible_iff (mapEquiv ι σ.toRingEquiv)).mpr hp.irreducible
  obtain ⟨a, _, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp
    ((hi.isUnit_or_isUnit hu).resolve_left hp.not_isUnit)
  rw [hu, mul_assoc] at he
  have hc : C a * MvPolynomial.map τ h = h := mul_left_cancel₀ hp.ne_zero he
  have hv : a * σ (eval y h) = eval y h := by
    have ht := congrArg (eval (algebraMap k K ∘ x)) hc
    rw [map_mul, eval_C, eval_conjugate] at ht
    exact ht
  have hn : σ (eval y h) ≠ 0 := fun hz ↦ hh (σ.injective (hz.trans (map_zero σ).symm))
  have ha : (σ (eval y h))⁻¹ = (eval y h)⁻¹ * a := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_left_comm, mul_comm (σ (eval y h)) a, hv, inv_mul_cancel₀ hh]
  rw [map_mul, map_C, map_inv₀]
  change C (σ (eval y h))⁻¹ * MvPolynomial.map τ h = _
  rw [ha, map_mul, mul_assoc, hc]

/-- Over a possibly infinite Galois extension, irreducible downstairs and reducible
upstairs suffice. No factor, conjugate, gradient or smoothness data are inputs. -/
theorem singular_of_reducible (K : Type*) [Field K] [Algebra k K] [IsGalois k K]
    (hirr : Irreducible F) (hred : ¬ Irreducible (MvPolynomial.map (algebraMap k K) F))
    (hx : eval x F = 0) : Singular F x := by
  let φ := algebraMap k K
  let y := φ ∘ x
  have inj := MvPolynomial.map_injective (σ := ι) φ φ.injective
  have hn : MvPolynomial.map φ F ≠ 0 := fun hz ↦ hirr.ne_zero (inj (hz.trans (map_zero _).symm))
  have hz : eval y (MvPolynomial.map φ F) = 0 := by
    rw [← map_eval, hx, map_zero]
  obtain ⟨p, hp, ⟨q, fac⟩, hpz⟩ := prime_through _ _ hn hz
  by_cases hq : eval y q = 0
  · exact intersection φ fac hpz hq
  let a := eval y q
  let P := p * C a
  let Q := C a⁻¹ * q
  have decomp : MvPolynomial.map φ F = P * Q := by
    unfold P Q
    rw [fac, mul_assoc, ← mul_assoc (C a), ← map_mul, mul_inv_cancel₀ hq, map_one, one_mul]
  have qnz : Q ≠ 0 := fun he ↦ hn (by rw [decomp, he, mul_zero])
  have fq : ∀ σ : K ≃ₐ[k] K, MvPolynomial.map σ.toRingEquiv.toRingHom Q = Q :=
    fun σ ↦ fixed_normalized σ hp fac hpz hq
  have fp : ∀ σ : K ≃ₐ[k] K, MvPolynomial.map σ.toRingEquiv.toRingHom P = P := by
    intro σ
    apply mul_right_cancel₀ qnz
    rw [← fq σ, ← map_mul, ← decomp, fixed_base, decomp, fq σ]
  obtain ⟨u, hu⟩ := descend P fp
  obtain ⟨v, hv⟩ := descend Q fq
  have huv : F = u * v := inj (by rw [map_mul, hu, hv, decomp])
  rcases hirr.isUnit_or_isUnit huv with h | h
  · have hP : IsUnit P := hu ▸ h.map (MvPolynomial.map φ)
    exact (hp.not_isUnit (IsUnit.mul_iff.mp hP).1).elim
  · have hQ : IsUnit Q := hv ▸ h.map (MvPolynomial.map φ)
    have huq : IsUnit q := (IsUnit.mul_iff.mp hQ).2
    apply False.elim
    apply hred
    rw [fac]
    exact (irreducible_mul_isUnit huq).mpr hp.irreducible

/-- The two explicit partials in the plane over the rationals. -/
theorem rational_plane {f : MvPolynomial (Fin 2) ℚ} (hirr : Irreducible f)
    (hred : ¬ Irreducible (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) f))
    {v : Fin 2 → ℚ} (hv : eval v f = 0) :
    eval v (pderiv 0 f) = 0 ∧ eval v (pderiv 1 f) = 0 := by
  have hs := singular_of_reducible (AlgebraicClosure ℚ) hirr hred hv
  exact ⟨hs.2 0, hs.2 1⟩

/-- In affine pair coordinates, the rational zero set equals the Jacobian zero set.
Thus an exact list for the latter suffices, including points with no rational branch. -/
theorem rational_plane_locus (f : MvPolynomial (Fin 2) ℚ) (hirr : Irreducible f)
    (hred : ¬ Irreducible (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) f)) :
    {p : ℚ × ℚ | eval ![p.1, p.2] f = 0} =
    {p : ℚ × ℚ | eval ![p.1, p.2] f = 0 ∧ eval ![p.1, p.2] (pderiv 0 f) = 0 ∧
      eval ![p.1, p.2] (pderiv 1 f) = 0} := by
  ext p
  exact ⟨fun h ↦ ⟨h, rational_plane hirr hred h⟩, fun h ↦ h.1⟩

end Plane.ConjugateSingular
