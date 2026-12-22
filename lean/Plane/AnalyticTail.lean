import Plane.BSDRank
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Effective tails and certified intervals for the analytic rank search

A nonnegative majorant with successive terms at most half the previous term
bounds the tail of a possibly signed series. The prefix ends *before* index `n`.
The second application is the explicit error bound for `A_{j,K}` in `arithmetic.tex`:
here the geometric sequence consists of bounds at **blocked** cutoffs, not Fourier
coefficients. The analytic integral estimate and finite quadrature errors remain inputs.
All cutoff, radius and interval computations use only naturals and rationals.
-/

namespace Plane.AnalyticTail

open Filter Topology Finset
open Plane.BSDRank

/-- No division by a sequence term, so a zero term causes no exceptional case. -/
structure HalfDecay (a : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ a n
  step : ∀ n, a (n + 1) ≤ a n * (1 / 2)

variable {a f : ℕ → ℝ}

/-- The first omitted term controls every subsequent term. -/
theorem HalfDecay.le_geom (ha : HalfDecay a) (n i : ℕ) :
    a (i + n) ≤ a n * (1 / 2 : ℝ) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add, pow_succ, ← mul_assoc]
    exact (ha.step (i + n)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

/-- Summability is a conclusion, not an extra premise on the series. -/
theorem HalfDecay.summable (ha : HalfDecay a) : Summable a := by
  have hg := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  apply Summable.of_nonneg_of_le ha.nonneg _ (hg.mul_left (a 0))
  intro i
  simpa using ha.le_geom 0 i

/-- Sharp for an exact geometric progression of ratio `1/2`. -/
theorem HalfDecay.tail_le (ha : HalfDecay a) (n : ℕ) :
    (∑' i, a (i + n)) ≤ 2 * a n := by
  have hg := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hs := (summable_nat_add_iff n).2 ha.summable
  calc
    _ ≤ ∑' i : ℕ, a n * (1 / 2 : ℝ) ^ i :=
      hs.tsum_le_tsum (ha.le_geom n) (hg.mul_left _)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

/-- A certified nonnegative remainder for an exact prefix. -/
theorem HalfDecay.remainder (ha : HalfDecay a) (n : ℕ) :
    (∑' i, a i) - ∑ i ∈ range n, a i ∈ Set.Icc (0 : ℝ) (2 * a n) := by
  rw [← ha.summable.sum_add_tsum_nat_add n, add_sub_cancel_left]
  exact ⟨tsum_nonneg fun i ↦ ha.nonneg (i + n), ha.tail_le n⟩

/-- Domination is needed only beyond the cutoff. The prefix can have either sign. -/
theorem HalfDecay.signed_tail (ha : HalfDecay a) (n : ℕ)
    (dom : ∀ i, |f (i + n)| ≤ a i) :
    |(∑' i, f i) - ∑ i ∈ range n, f i| ≤ 2 * a 0 := by
  have hd : ∀ i, ‖f (i + n)‖ ≤ a i := by simpa only [Real.norm_eq_abs] using dom
  have hn : Summable (fun i ↦ ‖f (i + n)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hd ha.summable
  have hf : Summable f := (summable_nat_add_iff n).1 (Summable.of_norm_bounded ha.summable hd)
  rw [← hf.sum_add_tsum_nat_add n, add_sub_cancel_left, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hd ha.summable).trans
    (by simpa using ha.tail_le 0))

/-- Dyadic radius `2^{-s}`; `s = 0` is allowed by the finite-window API. -/
def dyadic (s : ℕ) : ℚ := (1 / 2 : ℚ) ^ s

/-- Executable upper bound when `B` majorizes the zeroth term. -/
def tailBound (B : ℚ) (n : ℕ) : ℚ := 2 * (B * dyadic n)

/-- The computable radius controls the tail of every series dominated by `a`. -/
theorem HalfDecay.bound (ha : HalfDecay a) {B : ℚ} (hB : a 0 ≤ (B : ℝ))
    (dom : ∀ i, |f i| ≤ a i) (n : ℕ) :
    |(∑' i, f i) - ∑ i ∈ range n, f i| ≤ (tailBound B n : ℝ) := by
  have shift : HalfDecay (fun i ↦ a (i + n)) := by
    refine ⟨fun i ↦ ha.nonneg _, fun i ↦ ?_⟩
    simpa only [Nat.succ_add] using ha.step (i + n)
  refine (shift.signed_tail n (fun i ↦ dom (i + n))).trans ?_
  unfold tailBound dyadic
  push_cast
  simp only [zero_add]
  have t : a n ≤ a 0 * (1 / 2 : ℝ) ^ n := by simpa using ha.le_geom 0 n
  exact mul_le_mul_of_nonneg_left (t.trans (mul_le_mul_of_nonneg_right hB (by positivity)))
    (by norm_num)

/-- `Box` stores signed errors about a rational approximation. -/
def interval (c r : ℚ) : Box := ⟨c, -r, r⟩

theorem interval_covers {c r : ℚ} {x : ℝ} :
    (interval c r).Covers x ↔ |x - (c : ℝ)| ≤ (r : ℝ) := by
  simp only [Box.Covers, interval, Rat.cast_neg, abs_le]

theorem interval_width (c r : ℚ) : (interval c r).width = 2 * r := by
  simp only [Box.width, interval]; ring

/-- Add a certified prefix error, rather than assuming the finite sum is exact. -/
def seriesBox (B : ℚ) (n : ℕ) (c e : ℚ) : Box := interval c (tailBound B n + e)

theorem seriesBox_covers (ha : HalfDecay a) {B c e : ℚ} (hB : a 0 ≤ (B : ℝ))
    (dom : ∀ i, |f i| ≤ a i) (n : ℕ)
    (prefixErr : |(∑ i ∈ range n, f i) - (c : ℝ)| ≤ (e : ℝ)) :
    (seriesBox B n c e).Covers (∑' i, f i) := by
  rw [seriesBox, interval_covers, Rat.cast_add]
  exact (abs_sub_le _ _ _).trans (add_le_add (ha.bound hB dom n) prefixErr)

theorem dyadic_zero : Tendsto (fun n ↦ (dyadic n : ℝ)) atTop (𝓝 0) := by
  simp only [dyadic, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem seriesBox_width_zero (B : ℚ) (c e : ℕ → ℚ)
    (he : Tendsto (fun n ↦ (e n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((seriesBox B n (c n) (e n)).width : ℝ)) atTop (𝓝 0) := by
  simp only [seriesBox, interval_width, tailBound, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  simpa using ((((dyadic_zero.const_mul (B : ℝ)).const_mul 2).add he).const_mul 2)

/-! ## `arithmetic.tex`: blocking the rational truncation bound

For `h = ceil(sqrt N) ≥ 1` the factor `q = h/(h+1)` need not be at most `1/2`.
Even `q²` need not be. Bernoulli gives `q^h ≤ 1/2`; advance `K` by `h` at a time.
`scale h j` is the entire coefficient of `q^(2*K)`, including the factor two.
-/

def q (h : ℕ) : ℚ := (h : ℚ) / (h + 1 : ℚ)

def scale (h j : ℕ) : ℚ :=
  2 * (q h * (1 + q h) / (1 - q h) ^ 3) * (j.factorial : ℚ) * (h : ℚ) ^ (j + 1)

def paperBound (h j K : ℕ) : ℚ := scale h j * q h ^ (2 * K)

theorem q_nonneg (h : ℕ) : 0 ≤ q h := by unfold q; positivity

theorem q_lt_one (h : ℕ) : q h < 1 := by
  unfold q
  rw [div_lt_iff₀ (by positivity : (0 : ℚ) < h + 1)]
  linarith

theorem scale_nonneg (h j : ℕ) : 0 ≤ scale h j := by
  have hq := q_nonneg h
  have hp := sub_pos.mpr (q_lt_one h)
  unfold scale
  positivity

theorem paperBound_nonneg (h j K : ℕ) : 0 ≤ paperBound h j K :=
  mul_nonneg (scale_nonneg _ _) (pow_nonneg (q_nonneg _) _)

/-- The sum starts at zero in Lean; its zeroth term vanishes. -/
theorem square_geometric (h : ℕ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * (q h : ℝ) ^ n)
      ((q h : ℝ) * (1 + (q h : ℝ)) / (1 - (q h : ℝ)) ^ 3) := by
  have hn : (0 : ℝ) ≤ (q h : ℝ) := by exact_mod_cast q_nonneg h
  have hl : (q h : ℝ) < 1 := by exact_mod_cast q_lt_one h
  have hr : ‖(q h : ℝ)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hn]
  have h₁ := hasSum_choose_mul_geometric_of_norm_lt_one 1 hr
  have h₂ := hasSum_choose_mul_geometric_of_norm_lt_one 2 hr
  -- After dropping the zero term, use (n + 1)² = 2 * choose (n + 2) 2 - (n + 1).
  rw [← hasSum_nat_add_iff' 1, sum_range_one]
  convert! ((h₂.mul_left 2).sub h₁).mul_left (q h : ℝ) using 1
  · funext n
    rw [pow_succ (q h : ℝ) n, Nat.cast_choose_two, Nat.choose_one_right]
    push_cast
    ring
  · norm_num
    field_simp [ne_of_gt (sub_pos.mpr hl)]
    ring

/-- Identify the rational constant with the real series in the paper, leaving
the moment `j! h^(j+1)` as a factor, without asserting its integral formula. -/
theorem paperBound_eq_series (h j K : ℕ) :
    (paperBound h j K : ℝ) = 2 * (q h : ℝ) ^ (2 * K) *
      (∑' n : ℕ, (n : ℝ) ^ 2 * (q h : ℝ) ^ n) *
      ((j.factorial : ℝ) * (h : ℝ) ^ (j + 1)) := by
  rw [(square_geometric h).tsum_eq, paperBound, scale]
  push_cast
  ring

/-- The elementary exponential comparison used on both omitted pieces. -/
theorem exp_neg_inv_le_q {h : ℕ} (hh : 0 < h) :
    Real.exp (-(1 / (h : ℝ))) ≤ (q h : ℝ) := by
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  have hn : (0 : ℝ) ≤ (q h : ℝ) := by exact_mod_cast q_nonneg h
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / (h : ℝ))) hn)
  unfold q
  push_cast
  apply le_of_eq
  field_simp
  ring

/-- The union of the omitted regions suffices; no simultaneous condition
`K ≤ n` and `K ≤ t` is necessary. `4 / h ≤ c` is the only input about `c`. -/
theorem omitted_exp_le {h n K : ℕ} {t c : ℝ} (hh : 0 < h) (hn : 1 ≤ n) (ht : 1 ≤ t)
    (hc : 4 / (h : ℝ) ≤ c) (omitted : K ≤ n ∨ (K : ℝ) ≤ t) :
    Real.exp (-(c * n * t)) ≤ (q h : ℝ) ^ (2 * K) * (q h : ℝ) ^ n *
      Real.exp (-(t / (h : ℝ))) := by
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have en : (n : ℝ) ≤ n * t := le_mul_of_one_le_right (by positivity) ht
  have et : t ≤ n * t := le_mul_of_one_le_left (by linarith) hn'
  have ek : (K : ℝ) ≤ n * t := by
    rcases omitted with hk | hk
    · exact le_trans (by exact_mod_cast hk : (K : ℝ) ≤ n) en
    · exact hk.trans et
  have main : (2 * (K : ℝ) + n + t) / h ≤ c * n * t := by
    calc
      _ ≤ 4 * (n : ℝ) * t / h := div_le_div_of_nonneg_right (by linarith) hp.le
      _ = 4 / (h : ℝ) * n * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
        (by linarith)
  have decay := exp_neg_inv_le_q hh
  calc
    _ ≤ Real.exp (-((2 * (K : ℝ) + n + t) / h)) := Real.exp_le_exp.mpr (neg_le_neg main)
    _ = Real.exp (-(1 / (h : ℝ))) ^ (2 * K) * Real.exp (-(1 / (h : ℝ))) ^ n *
        Real.exp (-(t / (h : ℝ))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le decay _)
        (pow_le_pow_left₀ (Real.exp_pos _).le decay _) (by positivity)
        (pow_nonneg ((Real.exp_pos _).le.trans decay) _)) (Real.exp_pos _).le

/-- A pointwise bound on the absolute derivative integrand, including the
functional-equation prefactor `u` and a coefficient `b`. -/
theorem omitted_term_le {h n K : ℕ} {t c u b : ℝ} (hh : 0 < h) (hn : 1 ≤ n) (ht : 1 ≤ t)
    (hc : 4 / (h : ℝ) ≤ c) (omitted : K ≤ n ∨ (K : ℝ) ≤ t)
    (hu : |u| ≤ 2) (hb : |b| ≤ (n : ℝ) ^ 2) (j : ℕ) :
    |u * b * Real.exp (-(c * n * t)) * Real.log t ^ j| ≤
      2 * (q h : ℝ) ^ (2 * K) * ((n : ℝ) ^ 2 * (q h : ℝ) ^ n) *
      (t ^ j * Real.exp (-(t / (h : ℝ)))) := by
  have hl : Real.log t ≤ t := (Real.log_le_sub_one_of_pos (by linarith : 0 < t)).trans
    (by linarith)
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow,
    abs_of_nonneg (Real.log_nonneg ht)]
  have he := omitted_exp_le hh hn ht hc omitted
  have hb' := mul_le_mul hu hb (abs_nonneg _) (by norm_num)
  have hw := mul_le_mul hb' he (Real.exp_pos _).le (by positivity)
  have ht' := pow_le_pow_left₀ (Real.log_nonneg ht) hl j
  exact (mul_le_mul hw ht' (pow_nonneg (Real.log_nonneg ht) j)
    (le_trans (by positivity) hw)).trans_eq (by ring)

/-- Bernoulli, with positive denominator; no logarithm of a real is computed. -/
theorem q_pow_le_half {h : ℕ} (hh : 0 < h) : q h ^ h ≤ 1 / 2 := by
  have hp : (0 : ℚ) < h := by exact_mod_cast hh
  have b : (2 : ℚ) ≤ (1 + 1 / (h : ℚ)) ^ h := by
    have p : (0 : ℚ) ≤ 1 / (h : ℚ) := by positivity
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : (-2 : ℚ) ≤ 1 / (h : ℚ)) h)
    rw [mul_one_div, div_self hp.ne']
    norm_num
  have inv : (1 + 1 / (h : ℚ)) * q h = 1 := by
    unfold q
    field_simp
  have hb := mul_le_mul_of_nonneg_right b (pow_nonneg (q_nonneg h) h)
  rw [← mul_pow, inv, one_pow] at hb
  linarith

/-- The half ratio is derived for the paper's *bounds*, without assuming a
ratio for consecutive Fourier terms or for signed integral remainders. -/
theorem paper_step {h : ℕ} (hh : 0 < h) (j K : ℕ) :
    paperBound h j (K + h) ≤ paperBound h j K * (1 / 2) := by
  have small : q h ^ (2 * h) ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (q_nonneg h) (q_lt_one h).le (by omega : h ≤ 2 * h)).trans
      (q_pow_le_half hh)
  have split : paperBound h j (K + h) = paperBound h j K * q h ^ (2 * h) := by
    rw [paperBound, paperBound, mul_add, pow_add, mul_assoc]
  rw [split]
  exact mul_le_mul_of_nonneg_left small (paperBound_nonneg _ _ _)

theorem paper_halfDecay {h : ℕ} (hh : 0 < h) (j : ℕ) :
    HalfDecay (fun t ↦ (paperBound h j (h * t) : ℝ)) := by
  constructor
  · intro t
    exact_mod_cast paperBound_nonneg h j (h * t)
  · intro t
    rw [Nat.mul_succ]
    have hc : (paperBound h j (h * t + h) : ℝ) ≤ ((paperBound h j (h * t) * (1 / 2) : ℚ) : ℝ) :=
      Rat.cast_le.mpr (paper_step hh j (h * t))
    push_cast at hc
    exact hc

/-- Number of initial halvings needed to absorb a rational coefficient. -/
def overhead (B : ℚ) : ℕ := Nat.clog 2 ⌈B⌉₊

theorem overhead_spec (B : ℚ) : B * dyadic (overhead B) ≤ 1 := by
  have p : B ≤ (2 : ℚ) ^ overhead B := by
    refine (Nat.le_ceil B).trans ?_
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈B⌉₊
  rw [dyadic, one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
  exact p

/-- Start two powers below the target so that `K ≥ 2` even for small inputs. -/
def cutoff (h j s : ℕ) : ℕ := h * (overhead (scale h j) + (s + 2))

theorem cutoff_ge_two {h : ℕ} (hh : 0 < h) (j s : ℕ) : 2 ≤ cutoff h j s := by
  unfold cutoff
  exact le_trans (by omega : 2 ≤ overhead (scale h j) + (s + 2))
    (Nat.le_mul_of_pos_left _ hh)

/-- An explicit sufficient cutoff, uniform in the stage and derivative order. -/
theorem cutoff_spec {h : ℕ} (hh : 0 < h) (j s : ℕ) :
    paperBound h j (cutoff h j s) ≤ dyadic (s + 1) := by
  have first : paperBound h j 0 = scale h j := by simp [paperBound]
  have bs : ∀ t, paperBound h j (h * t) ≤ scale h j * dyadic t := by
    intro t
    have b := (paper_halfDecay hh j).le_geom 0 t
    simp only [Nat.add_zero, Nat.mul_zero, first] at b
    have hc : (paperBound h j (h * t) : ℝ) ≤ ((scale h j * dyadic t : ℚ) : ℝ) := by
      unfold dyadic
      push_cast
      exact b
    exact Rat.cast_le.mp hc
  unfold cutoff
  refine (bs _).trans ?_
  rw [dyadic, pow_add, ← mul_assoc]
  have hh' := overhead_spec (scale h j)
  unfold dyadic at hh'
  calc
    _ ≤ 1 * (1 / 2 : ℚ) ^ (s + 2) := mul_le_mul_of_nonneg_right hh' (by positivity)
    _ ≤ dyadic (s + 1) := by
      rw [one_mul, dyadic]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-! ## From three error estimates to `BSDRank.rank_search`

`D j` is the completed derivative, `A j K` the truncated integral with prefactor,
`R j K s` the exact rectangle sum and `C j K s` its rational approximation.
Only `C` and `h` enter the executable window. The analytic inequalities are inputs,
not postulates. Stage zero uses the same bounds as in the paper with `s = 0`.
-/

theorem budget (s : ℕ) : dyadic (s + 1) + dyadic (s + 2) + dyadic (s + 2) = dyadic s := by
  simp only [dyadic, pow_add]
  ring

/-- Half the radius for truncation and a quarter each for integration and evaluation. -/
theorem paper_covers {h : ℕ} (hh : 0 < h) (j s : ℕ) {x A R : ℝ} {c : ℚ}
    (truncErr : |x - A| ≤ (paperBound h j (cutoff h j s) : ℝ))
    (quadErr : |A - R| ≤ (dyadic (s + 2) : ℝ))
    (evalErr : |R - (c : ℝ)| ≤ (dyadic (s + 2) : ℝ)) :
    (interval c (dyadic s)).Covers x := by
  rw [interval_covers]
  have ht : |x - A| ≤ (dyadic (s + 1) : ℝ) :=
    truncErr.trans (Rat.cast_le.mpr (cutoff_spec hh j s))
  have total := (abs_sub_le x R (c : ℝ)).trans
    (add_le_add ((abs_sub_le x A R).trans (add_le_add ht quadErr)) evalErr)
  rwa [← Rat.cast_add, ← Rat.cast_add, budget] at total

/-- Each finite row uses its own derivative order in the cutoff. -/
def window (h : ℕ) (C : ℕ → ℕ → ℕ → ℚ) : Window :=
  fun s k ↦ interval (C k.val (cutoff h k.val s) s) (dyadic s)

theorem window_width (h : ℕ) (C : ℕ → ℕ → ℕ → ℚ) (j s : ℕ) :
    (entry (window h C) j s).width = 2 * dyadic s := by
  simp only [entry, window, interval_width]

/-- Width tends to zero even along changing orders, with no bound on the centres. -/
theorem window_shrinks (h : ℕ) (C : ℕ → ℕ → ℕ → ℚ) (j : ℕ → ℕ) :
    Tendsto (fun s ↦ ((entry (window h C) (j s) s).width : ℝ)) atTop (𝓝 0) := by
  simp only [window_width, Rat.cast_mul, Rat.cast_ofNat]
  simpa using dyadic_zero.const_mul 2

/-- The hypotheses concern only the individual analytic estimates at the selected
cutoffs. Coverage and the limit required by `rank_search` are both derived here. -/
theorem rank_from_estimates {h r : ℕ} (hh : 0 < h) {D : ℕ → ℝ} {j : ℕ → ℕ}
    (nonzero : ∃ k, D k ≠ 0) (rank_eq : r = sInf {k | D k ≠ 0})
    (lower : ∀ s, j s ≤ r) (attains : ∃ t, j t = r)
    (A : ℕ → ℕ → ℝ) (R : ℕ → ℕ → ℕ → ℝ) (C : ℕ → ℕ → ℕ → ℚ)
    (truncErr : ∀ k K, 2 ≤ K → |D k - A k K| ≤ (paperBound h k K : ℝ))
    (quadErr : ∀ k s, k ≤ s → let K := cutoff h k s
                              |A k K - R k K s| ≤ (dyadic (s + 2) : ℝ))
    (evalErr : ∀ k s, k ≤ s → let K := cutoff h k s
                              |R k K s - (C k K s : ℝ)| ≤ (dyadic (s + 2) : ℝ)) :
    (∀ fuel n, search (window h C) j fuel = some n → n = r) ∧
    ∃ F, ∀ fuel ≥ F, search (window h C) j fuel = some r := by
  have covers : ∀ s k, k ≤ s → k ≤ r → (entry (window h C) k s).Covers (D k) := by
    intro s k hks _
    simp only [entry, window, min_eq_left hks]
    exact paper_covers hh k s (truncErr k _ (cutoff_ge_two hh k s))
      (quadErr k s hks) (evalErr k s hks)
  exact (rank_search nonzero rank_eq lower attains covers
    (window_shrinks h C (fun _ ↦ r))).2.2

#print axioms HalfDecay.summable
#print axioms HalfDecay.tail_le
#print axioms HalfDecay.remainder
#print axioms HalfDecay.signed_tail
#print axioms HalfDecay.bound
#print axioms seriesBox_covers
#print axioms seriesBox_width_zero
#print axioms square_geometric
#print axioms paperBound_eq_series
#print axioms exp_neg_inv_le_q
#print axioms omitted_exp_le
#print axioms omitted_term_le
#print axioms q_pow_le_half
#print axioms paper_step
#print axioms cutoff_ge_two
#print axioms cutoff_spec
#print axioms paper_covers
#print axioms window_shrinks
#print axioms rank_from_estimates

end Plane.AnalyticTail
