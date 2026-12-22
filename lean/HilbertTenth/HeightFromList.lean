import HilbertTenth.CoordinateEquation
import HilbertTenth.IntegralHeight
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Log

/-!
# From a finite coordinate list to a relative height bound

The executable side needs just rational coordinates and natural bounds `R i` for the
complex images of the basis elements. Clear denominators once per coordinate, then
bound the projective pair `[D * x : D]`. No coprimality of the pair is required:
its finite-place product is at most one, not necessarily one. Rounding up in base two
avoids real arithmetic and retains logarithmic growth.

The final coverage step uses the supplied list; this does not find a complete list.
-/

namespace HilbertTenth.HeightFromList

open NumberField
open FieldCoordinates (Coord decode decode_eq_sum)
open CoordinateEquation (Point decodePoint)

variable {d : ℕ}

/-- A positive common denominator, without multiplying repeated denominators. -/
def commonDen (v : Coord d) : ℕ := Finset.univ.lcm fun i => (v i).den

/-- Signed coefficient after multiplication by a common denominator `D`. -/
def scaledCoeff (D : ℕ) (q : ℚ) : ℤ := ((D / q.den : ℕ) : ℤ) * q.num

/-- Uniform archimedean bound for both coordinates of the cleared projective pair. -/
def mass (R : Fin d → ℕ) (v : Coord d) : ℕ :=
  let D := commonDen v
  max D (∑ i, (scaledCoeff D (v i)).natAbs * R i)

/-- Integer bound for the relative (not degree-normalized) logarithmic height. -/
def coordBound (R : Fin d → ℕ) (v : Coord d) : ℕ := d * Nat.clog 2 (mass R v)

/-- Both affine coordinates share this bound. -/
def pointBound (R : Fin d → ℕ) (p : Point d) : ℕ :=
  max (coordBound R p.1) (coordBound R p.2)

/-- Maximum of all point bounds, with zero for the empty list. -/
def listBound (R : Fin d → ℕ) (ps : List (Point d)) : ℕ :=
  ps.foldl (fun a p => max a (pointBound R p)) 0

theorem commonDen_pos (v : Coord d) : 0 < commonDen v :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ => (v i).den_nz)

theorem den_dvd_commonDen (v : Coord d) (i : Fin d) : (v i).den ∣ commonDen v :=
  Finset.dvd_lcm (f := fun j => (v j).den) (Finset.mem_univ i)

theorem commonDen_le_mass (R : Fin d → ℕ) (v : Coord d) : commonDen v ≤ mass R v :=
  le_max_left _ _

theorem mass_pos (R : Fin d → ℕ) (v : Coord d) : 0 < mass R v :=
  (commonDen_pos v).trans_le (commonDen_le_mass R v)

@[simp] theorem listBound_nil (R : Fin d → ℕ) : listBound R [] = 0 := rfl

/-- The computed bound is the least common upper bound of the computed point bounds. -/
theorem listBound_le_iff {R : Fin d → ℕ} {ps : List (Point d)} {n : ℕ} :
    listBound R ps ≤ n ↔ ∀ p ∈ ps, pointBound R p ≤ n := by
  have aux (a : ℕ) : ps.foldl (fun u p => max u (pointBound R p)) a ≤ n ↔
      a ≤ n ∧ ∀ p ∈ ps, pointBound R p ≤ n := by
    induction ps generalizing a with
    | nil => simp
    | cons p ps ih => simp only [List.foldl_cons, ih, max_le_iff, List.forall_mem_cons, and_assoc]
  simpa only [listBound, Nat.zero_le, true_and] using aux 0

theorem pointBound_le_listBound (R : Fin d → ℕ) {ps : List (Point d)} {p : Point d}
    (hp : p ∈ ps) : pointBound R p ≤ listBound R ps :=
  listBound_le_iff.mp le_rfl p hp

section NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- An integral tuple has no finite-place contribution greater than one.
Each infinite place must still be counted with its local multiplicity. -/
theorem mulHeight_le_of_integral {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → K}
    {B : ℝ} (hx : x ≠ 0) (hi : ∀ i, IsIntegral ℤ (x i))
    (hB : ∀ i (σ : K →+* ℂ), ‖σ (x i)‖ ≤ B) :
    Height.mulHeight x ≤ B ^ Module.finrank ℚ K := by
  have hf : (∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) ≤ 1 := by
    classical
    rw [finprod_def]
    split
    · refine Finset.prod_le_one (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v.val x) ?_
      exact fun v _ => ciSup_le fun i => IntegralHeight.finitePlace_le_one (hi i) v
    · exact le_rfl
  have h₀ (v : InfinitePlace K) : 0 ≤ ⨆ i, v (x i) :=
    Real.iSup_nonneg_of_nonnegHomClass v.val x
  rw [NumberField.mulHeight_eq hx]
  refine (mul_le_of_le_one_right (Finset.prod_nonneg fun v _ => pow_nonneg (h₀ v) _) hf).trans ?_
  calc
    _ ≤ ∏ v : InfinitePlace K, B ^ v.mult := by
      refine Finset.prod_le_prod (fun v _ => pow_nonneg (h₀ v) _) fun v _ => ?_
      refine pow_le_pow_left₀ (h₀ v) (ciSup_le fun i => ?_) _
      rw [← v.norm_embedding_eq]
      exact hB i v.embedding
    _ = B ^ Module.finrank ℚ K := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

/-- Use the same archimedean maximum for the numerator and denominator, rather than
adding two logarithmic heights. -/
theorem mulHeight₁_le_of_scaled {x : K} {D B : ℕ} (hD : 0 < D) (hDB : D ≤ B)
    (hi : IsIntegral ℤ ((D : K) * x)) (hσ : ∀ σ : K →+* ℂ, ‖σ ((D : K) * x)‖ ≤ (B : ℝ)) :
    Height.mulHeight₁ x ≤ (B : ℝ) ^ Module.finrank ℚ K := by
  have hd : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  have hx : ![(D : K) * x, (D : K)] ≠ (0 : Fin 2 → K) := fun h => hd (congrFun h 1)
  rw [← mul_div_cancel_left₀ x hd, Height.mulHeight₁_div_eq_mulHeight]
  refine mulHeight_le_of_integral hx ?_ ?_
  · intro i
    fin_cases i
    · exact hi
    · simpa only [nsmul_eq_mul, mul_one] using (isIntegral_one : IsIntegral ℤ (1 : K)).nsmul D
  · intro i σ
    fin_cases i
    · exact hσ σ
    · change ‖σ (D : K)‖ ≤ (B : ℝ)
      rw [map_natCast, Complex.norm_natCast]
      exact Nat.cast_le.mpr hDB

theorem cast_scaledCoeff (D : ℕ) (q : ℚ) (hq : q.den ∣ D) :
    (scaledCoeff D q : K) = (D : K) * (q : K) := by
  have hd : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [scaledCoeff, Int.cast_mul, Int.cast_natCast, Rat.cast_def, ← mul_div_assoc,
    eq_div_iff hd, mul_right_comm, ← Nat.cast_mul, Nat.div_mul_cancel hq]

variable (b : Module.Basis (Fin d) ℚ K) {R : Fin d → ℕ}

/-- The signed coefficients reconstruct the actual scaled field element. -/
theorem scaled_decode (v : Coord d) :
    (commonDen v : K) * decode b v = ∑ i, (scaledCoeff (commonDen v) (v i) : K) * b i := by
  rw [decode_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Rat.smul_def, ← mul_assoc, cast_scaledCoeff _ _ (den_dvd_commonDen v i)]

theorem isIntegral_scaled_decode (hb : ∀ i, IsIntegral ℤ (b i)) (v : Coord d) :
    IsIntegral ℤ ((commonDen v : K) * decode b v) := by
  rw [scaled_decode]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [← zsmul_eq_mul]
  exact (hb i).zsmul _

theorem norm_scaled_decode_le (hR : ∀ i (σ : K →+* ℂ), ‖σ (b i)‖ ≤ (R i : ℝ))
    (v : Coord d) (σ : K →+* ℂ) : ‖σ ((commonDen v : K) * decode b v)‖ ≤ (mass R v : ℝ) := by
  rw [scaled_decode, map_sum]
  unfold mass
  refine le_trans ?_ (Nat.cast_le.mpr (le_max_right _ _))
  rw [Nat.cast_sum]
  apply norm_sum_le_of_le
  intro i _
  rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
    Int.cast_natCast, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (hR i σ) (Nat.cast_nonneg _)

/-- Bound on the relative multiplicative height, with the basis size as exponent. -/
theorem mulHeight₁_decode_le (hb : ∀ i, IsIntegral ℤ (b i))
    (hR : ∀ i (σ : K →+* ℂ), ‖σ (b i)‖ ≤ (R i : ℝ)) (v : Coord d) :
    Height.mulHeight₁ (decode b v) ≤ (mass R v : ℝ) ^ d := by
  have h := mulHeight₁_le_of_scaled (commonDen_pos v) (commonDen_le_mass R v)
    (isIntegral_scaled_decode b hb v) (norm_scaled_decode_le b hR v)
  rwa [Module.finrank_eq_card_basis b, Fintype.card_fin] at h

theorem logHeight₁_decode_le_log (hb : ∀ i, IsIntegral ℤ (b i))
    (hR : ∀ i (σ : K →+* ℂ), ‖σ (b i)‖ ≤ (R i : ℝ)) (v : Coord d) :
    Height.logHeight₁ (decode b v) ≤ (d : ℝ) * Real.log (mass R v) := by
  rw [Height.logHeight₁_eq_log_mulHeight₁, ← Real.log_pow]
  exact Real.log_le_log (Height.mulHeight₁_pos _) (mulHeight₁_decode_le b hb hR v)

theorem log_le_clog_two {n : ℕ} (hn : 0 < n) : Real.log (n : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
  have h₂ : Real.log 2 ≤ 1 := by
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  calc
    _ ≤ Real.log ((2 ^ Nat.clog 2 n : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr (Nat.le_pow_clog Nat.one_lt_two n))
    _ = (Nat.clog 2 n : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) h₂

/-- An executable natural bound derived from `v` itself, with no height oracle. -/
theorem logHeight₁_decode_le (hb : ∀ i, IsIntegral ℤ (b i))
    (hR : ∀ i (σ : K →+* ℂ), ‖σ (b i)‖ ≤ (R i : ℝ)) (v : Coord d) :
    Height.logHeight₁ (decode b v) ≤ (coordBound R v : ℝ) := by
  rw [coordBound, Nat.cast_mul]
  exact (logHeight₁_decode_le_log b hb hR v).trans
    (mul_le_mul_of_nonneg_left (log_le_clog_two (mass_pos R v)) (Nat.cast_nonneg _))

/-- The maximum of the two actual heights of every listed point is bounded. -/
theorem max_logHeight₁_le_listBound (hb : ∀ i, IsIntegral ℤ (b i))
    (hR : ∀ i (σ : K →+* ℂ), ‖σ (b i)‖ ≤ (R i : ℝ))
    {ps : List (Point d)} {p : Point d} (hp : p ∈ ps) :
    max (Height.logHeight₁ (decodePoint b p).1) (Height.logHeight₁ (decodePoint b p).2) ≤
      (listBound R ps : ℝ) := by
  have h := max_le_iff.mp (pointBound_le_listBound R hp)
  exact max_le ((logHeight₁_decode_le b hb hR p.1).trans (Nat.cast_le.mpr h.1))
    ((logHeight₁_decode_le b hb hR p.2).trans (Nat.cast_le.mpr h.2))

/-- A complete decoded list gives both relative logarithmic height bounds on the solution set. -/
theorem logHeight₁_le_of_complete (hb : ∀ i, IsIntegral ℤ (b i))
    (hR : ∀ i (σ : K →+* ℂ), ‖σ (b i)‖ ≤ (R i : ℝ))
    {ps : List (Point d)} {Sol : K × K → Prop}
    (hc : FiniteListComplete (K × K) Sol (ps.map (decodePoint b)))
    {x : K × K} (hx : Sol x) :
    Height.logHeight₁ x.1 ≤ (listBound R ps : ℝ) ∧ Height.logHeight₁ x.2 ≤ (listBound R ps : ℝ) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_iff_get.mpr ((hc x).mp hx))
  exact max_le_iff.mp (max_logHeight₁_le_listBound b hb hR hp)

/-- Natural-height contract for a complete finite list. Only the specification on the
left uses real ceilings; computing `listBound` requires no real-number operations. -/
theorem ceil_logHeight₁_le_of_complete (hb : ∀ i, IsIntegral ℤ (b i))
    (hR : ∀ i (σ : K →+* ℂ), ‖σ (b i)‖ ≤ (R i : ℝ))
    {ps : List (Point d)} {Sol : K × K → Prop}
    (hc : FiniteListComplete (K × K) Sol (ps.map (decodePoint b)))
    {x : K × K} (hx : Sol x) :
    ⌈Height.logHeight₁ x.1⌉₊ ≤ listBound R ps ∧ ⌈Height.logHeight₁ x.2⌉₊ ≤ listBound R ps := by
  rw [Nat.ceil_le, Nat.ceil_le]
  exact logHeight₁_le_of_complete b hb hR hc hx

end NumberField

end HilbertTenth.HeightFromList
