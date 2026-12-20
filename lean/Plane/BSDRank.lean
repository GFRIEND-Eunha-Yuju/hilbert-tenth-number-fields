import Plane.AnalyticStop
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Finite derivative windows and conditional rank recovery

A row at stage `s` can supply only orders `0,…,s`. The executable search requests one
entry of that row, with rational bounds on the signed approximation error. It remembers
the best lower bound seen, so a single attainment suffices. Real derivatives, the rank
and the equality of arithmetic and analytic ranks occur only in the specification.
We neither evaluate an L-function nor establish the rank equality.
-/

namespace Plane.BSDRank

open Filter Topology

/-- `lo` and `hi` bound the signed error `true value - approx`, not its absolute value. -/
structure Box where
  approx : ℚ
  lo : ℚ
  hi : ℚ

namespace Box

/-- The arithmetic input, not an assumption about the output of the test. -/
def Covers (b : Box) (x : ℝ) : Prop :=
  (b.lo : ℝ) ≤ x - (b.approx : ℝ) ∧ x - (b.approx : ℝ) ≤ (b.hi : ℝ)

/-- A closed interval touching zero on either side fails the test. -/
def bit (b : Box) : Bool := decide (0 < b.approx + b.lo ∨ b.approx + b.hi < 0)

def width (b : Box) : ℚ := b.hi - b.lo

def center (b : Box) : ℚ := b.approx + (b.lo + b.hi) / 2

def radius (b : Box) : ℚ := b.width / 2

variable {b : Box} {x : ℝ}

/-- Sound even without any convergence assumption. -/
theorem bit_sound (h : b.Covers x) (hb : b.bit = true) : x ≠ 0 := by
  rw [bit, decide_eq_true_eq] at hb
  have he : (0 : ℝ) < ↑(b.approx + b.lo) ∨ (↑(b.approx + b.hi) : ℝ) < 0 := by
    exact_mod_cast hb
  rw [Rat.cast_add, Rat.cast_add] at he
  intro hx
  rcases he with he | he <;> linarith only [h.1, h.2, he, hx]

/-- Every sufficiently narrow enclosure of a nonzero value excludes zero. -/
theorem bit_of_narrow (h : b.Covers x) (hw : (b.width : ℝ) < |x|) : b.bit = true := by
  rw [bit, decide_eq_true_eq]
  rw [width, Rat.cast_sub, lt_abs] at hw
  have he : (0 : ℝ) < (b.approx : ℝ) + b.lo ∨ (b.approx : ℝ) + b.hi < 0 := by
    rcases hw with hw | hw
    · left; linarith only [h.2, hw]
    · right; linarith only [h.1, hw]
  exact_mod_cast he

/-- Eventual detection, not just one lucky approximation. No convergence rate is supplied. -/
theorem bit_live {u : ℕ → Box} (hx : x ≠ 0) (he : ∀ᶠ s in atTop, (u s).Covers x)
    (hw : Tendsto (fun s ↦ ((u s).width : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ s in atTop, (u s).bit = true := by
  exact (he.and ((tendsto_order.mp hw).2 _ (abs_pos.mpr hx))).mono
    fun _ h ↦ bit_of_narrow h.1 h.2

/-- Convert asymmetric signed errors to the midpoint format of `AnalyticStop`. -/
theorem enclosure (h : b.Covers x) : |x - (b.center : ℝ)| ≤ (b.radius : ℝ) := by
  unfold center radius width
  push_cast
  rw [abs_le]
  constructor <;> linarith only [h.1, h.2]

/-- The executable endpoint and midpoint tests agree exactly, including at zero. -/
theorem bit_iff (b : Box) : b.bit = true ↔ b.radius < |b.center| := by
  rw [bit, decide_eq_true_eq, lt_abs, radius, width, center]
  constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

end Box

/-- Only a finite row of derivative orders is available at any stage. -/
abbrev Window := (s : ℕ) → Fin (s + 1) → Box

/-- Read order `k` once it is in the window; earlier rows are irrelevant to its limit. -/
def entry (w : Window) (k s : ℕ) : Box := w s ⟨min k s, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Running maximum of the supplied lower bounds, including stage zero. -/
def peak (j : ℕ → ℕ) : ℕ → ℕ
  | 0 => j 0
  | s + 1 => max (peak j s) (j (s + 1))

/-- Clipping permits an early lower bound to exceed the current derivative window. -/
def order (j : ℕ → ℕ) (s : ℕ) : ℕ := min (peak j s) s

def sample (w : Window) (j : ℕ → ℕ) (s : ℕ) : Box := entry w (order j s) s

/-- Finite search using only the endpoint bit, not the unknown rank or true derivatives. -/
def search (w : Window) (j : ℕ → ℕ) (fuel : ℕ) : Option ℕ :=
  ((List.range fuel).find? fun s ↦ (sample w j s).bit).map (order j)

variable {j : ℕ → ℕ} {w : Window} {r : ℕ}

theorem order_le_stage (j : ℕ → ℕ) (s : ℕ) : order j s ≤ s := min_le_right _ _

theorem peak_le (lower : ∀ s, j s ≤ r) (s : ℕ) : peak j s ≤ r := by
  induction s with
  | zero => exact lower 0
  | succ s ih => exact max_le ih (lower _)

theorem order_le (lower : ∀ s, j s ≤ r) (s : ℕ) : order j s ≤ r :=
  (min_le_left _ _).trans (peak_le lower s)

/-- No monotonicity or eventual equality of the original `j` is needed. -/
theorem order_stable (lower : ∀ s, j s ≤ r) (attains : ∃ t, j t = r) :
    ∀ᶠ s in atTop, order j s = r := by
  obtain ⟨t, ht⟩ := attains
  have base : r ≤ peak j t := by
    rw [← ht]
    cases t with
    | zero => exact le_rfl
    | succ t => exact le_max_right _ _
  have later : ∀ s ≥ t, r ≤ peak j s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact base
    | succ s _ ih => exact ih.trans (le_max_left _ _)
  exact ((eventually_ge_atTop t).and (eventually_ge_atTop r)).mono fun s hs ↦
    le_antisymm (order_le lower s) (le_min (later s hs.1) hs.2)

/-- Exact agreement with the earlier finite search, for every fuel and arbitrary data. -/
theorem search_eq (w : Window) (j : ℕ → ℕ) (fuel : ℕ) :
    search w j fuel = AnalyticStop.search (order j) (fun s ↦ (sample w j s).center)
      (fun s ↦ (sample w j s).radius) fuel := by
  have bits : (fun s ↦ (sample w j s).bit) = AnalyticStop.excludesZero
      (fun s ↦ (sample w j s).center) (fun s ↦ (sample w j s).radius) := by
    funext s
    apply Bool.eq_iff_iff.mpr
    rw [Box.bit_iff, AnalyticStop.excludesZero, decide_eq_true_eq]
  rw [search, AnalyticStop.search, bits]

/-- Separate nonemptiness prevents the empty-set default of `sInf` from mimicking rank zero.
The only limit required is at the true order, not uniformly over the window. -/
theorem rank_search {D : ℕ → ℝ} (nonzero : ∃ k, D k ≠ 0)
    (rank_eq : r = sInf {k | D k ≠ 0}) (lower : ∀ s, j s ≤ r) (attains : ∃ t, j t = r)
    (boxes : ∀ s k, k ≤ s → k ≤ r → (entry w k s).Covers (D k))
    (shrink : Tendsto (fun s ↦ ((entry w r s).width : ℝ)) atTop (𝓝 0)) :
    (∀ s, (sample w j s).bit = true → order j s = r) ∧
    (∀ᶠ s in atTop, (sample w j s).bit = true) ∧
    (∀ fuel n, search w j fuel = some n → n = r) ∧
    ∃ F, ∀ fuel ≥ F, search w j fuel = some r := by
  have lead : D r ≠ 0 := by
    rw [rank_eq]
    exact Nat.sInf_mem (s := {k | D k ≠ 0}) nonzero
  have van : ∀ k < r, D k = 0 := by
    intro k hk
    by_contra hn
    exact (not_le_of_gt hk) (rank_eq.le.trans (Nat.sInf_le (s := {i | D i ≠ 0}) hn))
  have stable := order_stable lower attains
  have enc : ∀ s, (sample w j s).Covers (D (order j s)) :=
    fun s ↦ boxes s _ (order_le_stage j s) (order_le lower s)
  have widths : Tendsto (fun s ↦ ((sample w j s).width : ℝ)) atTop (𝓝 0) :=
    shrink.congr' (stable.mono fun s hs ↦ by simp only [sample, hs])
  have cert : AnalyticStop.Certified r D (order j) (fun s ↦ (sample w j s).center)
      (fun s ↦ (sample w j s).radius) := by
    refine ⟨order_le lower, stable, van, lead, fun s ↦ Box.enclosure (enc s), ?_⟩
    simpa [Box.radius] using widths.div_const 2
  refine ⟨?_, Box.bit_live lead ?_ widths, ?_, ?_⟩
  · intro s hs
    exact (order_le lower s).eq_or_lt.resolve_right fun hl ↦ Box.bit_sound (enc s) hs (van _ hl)
  · exact stable.mono fun s hs ↦ hs ▸ enc s
  · intro fuel n hn
    rw [search_eq] at hn
    exact AnalyticStop.search_sound cert hn
  · simpa only [search_eq] using AnalyticStop.search_terminates cert

/-- Specialisation to real iterated derivatives at the central point `1`.
The rank formula is an explicit premise, not a conclusion about BSD. -/
theorem derivative_rank {L : ℝ → ℝ} (nonzero : ∃ k, iteratedDeriv k L 1 ≠ 0)
    (rank_eq : r = sInf {k | iteratedDeriv k L 1 ≠ 0})
    (lower : ∀ s, j s ≤ r) (attains : ∃ t, j t = r)
    (boxes : ∀ s k, k ≤ s → k ≤ r → (entry w k s).Covers (iteratedDeriv k L 1))
    (shrink : Tendsto (fun s ↦ ((entry w r s).width : ℝ)) atTop (𝓝 0)) :
    (∀ fuel n, search w j fuel = some n → n = r) ∧
    ∃ F, ∀ fuel ≥ F, search w j fuel = some r :=
  (rank_search (D := fun k ↦ iteratedDeriv k L 1) nonzero rank_eq lower attains boxes shrink).2.2

#print axioms Box.bit_sound
#print axioms Box.bit_of_narrow
#print axioms Box.bit_live
#print axioms Box.enclosure
#print axioms Box.bit_iff
#print axioms order_le_stage
#print axioms peak_le
#print axioms order_le
#print axioms order_stable
#print axioms search_eq
#print axioms rank_search
#print axioms derivative_rank

end Plane.BSDRank
