import Plane.Executable

/-! # A duplicate-free exhaustion of the rational plane

`layer T` contains exactly the points of reduced radius `T`. Concatenation gives
compatible finite prefixes, so a point has one permanent index, even as the box grows.
`unrank` and `rank` are executable inverses, not choices of countability witnesses. For batches,
use `candidates` or `allFail` rather than computing each index separately.

The budget counts candidate points, not intermediate allocations or bit operations.
No bound on the heights of all solutions of an arbitrary polynomial is assumed.
-/

namespace Plane.BoxEnumeration

open MvPolynomial
open Executable (coordSize radius mem_box_iff)

/-! ## Sizes before and after removing duplicate fractions -/

/-- Two numerator-denominator rectangles before reduction, including the empty case. -/
def budget (T : ℕ) : ℕ := ((2 * T + 1) * T) ^ 2

theorem card_fractions_le (T : ℕ) : (Height.fractions T).card ≤ (2 * T + 1) * T := by
  unfold Height.fractions
  refine Finset.card_image_le.trans ?_
  change ((Finset.Icc (-(T : ℤ)) (T : ℤ)) ×ˢ (Finset.Icc 1 T)).card ≤ _
  rw [Finset.card_product, Int.card_Icc, Nat.card_Icc]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem card_box_le (T : ℕ) : (Height.box T).card ≤ budget T := by
  change (Height.fractions T ×ˢ Height.fractions T).card ≤ _
  rw [Finset.card_product, ← pow_two]
  exact Nat.pow_le_pow_left (card_fractions_le T) 2

theorem listing_length (s : Finset (ℚ × ℚ)) : (Classify.listing s).length = s.card := by
  simp only [Classify.listing, List.length_map, Finset.length_sort, Finset.card_map]

theorem listing_zerosInBox_length_le (f : MvPolynomial (Fin 2) ℚ) (T : ℕ) :
    (Classify.listing (Box.zerosInBox f T)).length ≤ budget T := by
  rw [listing_length, Box.zerosInBox]
  exact (Finset.card_filter_le _ _).trans (card_box_le T)

theorem listing_search_length_le (f : MvPolynomial (Fin 2) ℚ) (A B M : ℕ) :
    (Classify.listing (Box.search f A B M)).length ≤ budget (Height.bound A B M) :=
  listing_zerosInBox_length_le f _

/-! ## One layer per point, in lexicographic order within the layer -/

def layer (T : ℕ) : List (ℚ × ℚ) :=
  Classify.listing ((Height.box T).filter fun p ↦ radius p = T)

theorem mem_layer {p : ℚ × ℚ} {T : ℕ} : p ∈ layer T ↔ radius p = T := by
  rw [layer, Classify.mem_listing, Finset.mem_filter, mem_box_iff]
  exact ⟨And.right, fun h ↦ ⟨h.le, h⟩⟩

theorem existsUnique_layer (p : ℚ × ℚ) : ∃! T, p ∈ layer T :=
  ⟨radius p, mem_layer.mpr rfl, fun _ h ↦ (mem_layer.mp h).symm⟩

/-- All layers through `T`. Unlike sorting the whole box anew, this preserves old indices. -/
def candidates : ℕ → List (ℚ × ℚ)
  | 0 => layer 0
  | T + 1 => candidates T ++ layer (T + 1)

theorem mem_candidates {p : ℚ × ℚ} {T : ℕ} : p ∈ candidates T ↔ radius p ≤ T := by
  induction T with
  | zero => rw [candidates, mem_layer, Nat.le_zero]
  | succ T ih => rw [candidates, List.mem_append, ih, mem_layer, Nat.le_succ_iff]

theorem candidates_nodup (T : ℕ) : (candidates T).Nodup := by
  induction T with
  | zero => exact Classify.listing_nodup _
  | succ T ih =>
    rw [candidates]
    refine ih.append (Classify.listing_nodup _) ?_
    intro p hp hq
    have h := mem_candidates.mp hp
    rw [mem_layer] at hq
    omega

theorem candidates_prefix {T U : ℕ} (h : T ≤ U) : List.IsPrefix (candidates T) (candidates U) := by
  induction U, h using Nat.le_induction with
  | base => exact ⟨[], List.append_nil _⟩
  | succ U _ ih => rw [candidates]; exact ih.trans (List.prefix_append _ _)

theorem candidates_toFinset (T : ℕ) : (candidates T).toFinset = Height.box T := by
  ext p
  rw [List.mem_toFinset, mem_candidates, mem_box_iff]

theorem candidates_length (T : ℕ) : (candidates T).length = (Height.box T).card := by
  rw [← List.toFinset_card_of_nodup (candidates_nodup T), candidates_toFinset]

theorem candidates_length_le (T : ℕ) : (candidates T).length ≤ budget T :=
  (candidates_length T).le.trans (card_box_le T)

/-! ## Total indexing, with an explicit bound on the location of every point -/

/-- Every positive layer contains at least the new point `(T+1,0)`. -/
theorem le_candidates_length (T : ℕ) : T ≤ (candidates T).length := by
  induction T with
  | zero => exact Nat.zero_le _
  | succ T ih =>
    have hp : (((T + 1 : ℕ) : ℚ), 0) ∈ layer (T + 1) := by
      have hn (n : ℕ) : coordSize (n : ℚ) = max n 1 := by simp [coordSize]
      rw [mem_layer]
      change max (coordSize ((T + 1 : ℕ) : ℚ)) (coordSize 0) = T + 1
      rw [hn, show coordSize 0 = 1 by decide +kernel]
      omega
    rw [candidates, List.length_append]
    exact Nat.add_le_add ih (List.length_pos_of_mem hp)

/-- Try growing prefixes, stopping as soon as index `i` exists. Fuel is only a
termination bound: we need not materialize the entire box of radius `i+1`. -/
private def readIndex (i : ℕ) : (fuel T : ℕ) → i < T + fuel →
    {p : ℚ × ℚ // ∃ U, ∃ h : i < (candidates U).length, (candidates U)[i] = p}
  | 0, T, hi =>
    have h : i < (candidates T).length := lt_of_lt_of_le (by simpa using hi) (le_candidates_length T)
    ⟨(candidates T)[i], T, h, rfl⟩
  | n + 1, T, hi =>
    let xs := candidates T
    if h : i < xs.length then ⟨xs[i], T, h, rfl⟩
    else readIndex i n (T + 1) (by omega)

/-- Zero-based random access with no default value or repeated padding. -/
def unrank (i : ℕ) : ℚ × ℚ := (readIndex i i 1 (by omega)).val

theorem unrank_eq_getElem {i T : ℕ} (hi : i < (candidates T).length) :
    unrank i = (candidates T)[i] := by
  obtain ⟨U, hu, he⟩ := (readIndex i i 1 (by omega)).property
  unfold unrank
  rw [← he]
  rcases le_total U T with h | h
  · exact (candidates_prefix h).getElem hu
  · exact ((candidates_prefix h).getElem hi).symm

theorem unrank_injective : Function.Injective unrank := by
  intro i j hij
  let T := max i j + 1
  have hT := le_candidates_length T
  have hi : i < (candidates T).length := by omega
  have hj : j < (candidates T).length := by omega
  rw [unrank_eq_getElem hi, unrank_eq_getElem hj] at hij
  exact (candidates_nodup T).getElem_inj_iff.mp hij

/-- Find a point's permanent index using only its first complete prefix. -/
def rank (p : ℚ × ℚ) : ℕ := (candidates (radius p)).idxOf p

theorem unrank_rank (p : ℚ × ℚ) : unrank (rank p) = p := by
  have h : rank p < (candidates (radius p)).length :=
    List.idxOf_lt_length_of_mem (mem_candidates.mpr le_rfl)
  exact (unrank_eq_getElem h).trans (List.getElem_idxOf h)

theorem rank_unrank (i : ℕ) : rank (unrank i) = i :=
  unrank_injective (unrank_rank _)

/-- Both directions are computable; the inverse does not call `Classical.choose`. -/
def enumeration : ℕ ≃ (ℚ × ℚ) where
  toFun := unrank
  invFun := rank
  left_inv := rank_unrank
  right_inv := unrank_rank

theorem unrank_bijective : Function.Bijective unrank := enumeration.bijective

/-- The first `card (box T)` indices give exactly the box, in prefix order. -/
theorem range_map_unrank (T : ℕ) :
    (List.range (Height.box T).card).map unrank = candidates T := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, candidates_length]
  · intro i _ hi
    rw [List.getElem_map, List.getElem_range]
    exact unrank_eq_getElem hi

theorem mem_box_iff_rank_lt_card {p : ℚ × ℚ} {T : ℕ} :
    p ∈ Height.box T ↔ rank p < (Height.box T).card := by
  rw [mem_box_iff, ← mem_candidates, ← range_map_unrank, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [rank_unrank]
    exact List.mem_range.mp hi
  · intro h
    exact ⟨rank p, List.mem_range.mpr h, unrank_rank p⟩

theorem rank_lt_budget (p : ℚ × ℚ) : rank p < budget (radius p) :=
  lt_of_lt_of_le (mem_box_iff_rank_lt_card.mp (mem_box_iff.mpr le_rfl)) (card_box_le _)

/-! ## Exhaustive equation testing. A negative answer at one radius is local. -/

variable (f : MvPolynomial (Fin 2) ℚ)

/-- Each distinct candidate is tested at most once; stop on the first zero. -/
def allFail (T : ℕ) : Bool :=
  (candidates T).all fun p ↦ decide (Box.evalSparse f p.1 p.2 ≠ 0)

theorem allFail_iff (T : ℕ) : allFail f T = true ↔ Box.zerosInBox f T = ∅ := by
  rw [allFail, List.all_eq_true, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_candidates, decide_eq_true_eq, Box.mem_zerosInBox, mem_box_iff, not_and]
  rfl

/-- The direct list test agrees with testing every index in the exact finite range. -/
theorem allFail_iff_indices (T : ℕ) : allFail f T = true ↔
    ∀ i < (Height.box T).card, eval ![(unrank i).1, (unrank i).2] f ≠ 0 := by
  rw [allFail, ← range_map_unrank, List.all_map, List.all_eq_true]
  simp only [Function.comp_apply, List.mem_range, decide_eq_true_eq, Box.evalSparse_eq_eval]

theorem allFail_bound (A B M : ℕ) :
    allFail f (Height.bound A B M) = Box.isEmpty f A B M := by
  rw [Bool.eq_iff_iff, allFail_iff, Box.isEmpty, decide_eq_true_eq, Box.search]

theorem iUnion_zerosInBox :
    (⋃ T : ℕ, (↑(Box.zerosInBox f T) : Set (ℚ × ℚ))) = Delete.points f := by
  ext p
  simp only [Set.mem_iUnion, Finset.mem_coe, Box.mem_zerosInBox, mem_box_iff]
  exact ⟨fun ⟨_, _, hp⟩ ↦ hp, fun hp ↦ ⟨radius p, le_rfl, hp⟩⟩

theorem no_points_iff : Delete.points f = ∅ ↔ ∀ T, allFail f T = true := by
  rw [← iUnion_zerosInBox]
  simp only [Set.iUnion_eq_empty, allFail_iff, Finset.coe_eq_empty]

/-- Agreement with *all* future boxes is equivalent to exactness. Agreement with
just one later box does not suffice. -/
theorem exact_iff_stable (T : ℕ) :
    (↑(Box.zerosInBox f T) : Set (ℚ × ℚ)) = Delete.points f ↔
      ∀ U ≥ T, Box.zerosInBox f U = Box.zerosInBox f T := by
  constructor
  · intro h U hU
    apply Finset.coe_injective
    refine Eq.trans ?_ h.symm
    exact (Executable.zerosInBox_eq_points_iff f U).mpr fun p hp ↦
      ((Executable.zerosInBox_eq_points_iff f T).mp h p hp).trans hU
  · intro h
    apply (Executable.zerosInBox_eq_points_iff f T).mpr
    intro p hp
    have hm : p ∈ Box.zerosInBox f (max T (radius p)) :=
      Box.mem_zerosInBox.mpr ⟨mem_box_iff.mpr (le_max_right _ _), hp⟩
    rw [h _ (le_max_left _ _)] at hm
    exact mem_box_iff.mp (Box.mem_zerosInBox.mp hm).1

/-- This existential statement gives no algorithm for recognizing the last nonempty layer. -/
theorem finite_iff_eventually_stable : (Delete.points f).Finite ↔
    ∃ T, ∀ U ≥ T, Box.zerosInBox f U = Box.zerosInBox f T := by
  constructor
  · intro hf
    refine ⟨hf.toFinset.sup radius, (exact_iff_stable f _).mp ?_⟩
    apply (Executable.zerosInBox_eq_points_iff f _).mpr
    exact fun _ hp ↦ Finset.le_sup (hf.mem_toFinset.mpr hp)
  · rintro ⟨T, h⟩
    rw [← (exact_iff_stable f T).mpr h]
    exact Finset.finite_toSet _

/-! ## Regression: `25(x²+y²) = 1` first meets the search at radius five. -/

def smallCircle : MvPolynomial (Fin 2) ℚ :=
  Box.ofCoeffs {(2, 0), (0, 2), (0, 0)} (fun i j ↦ if i + j = 0 then -1 else 25)

theorem eval_smallCircle (x y : ℚ) :
    eval ![x, y] smallCircle = 25 * (x ^ 2 + y ^ 2) - 1 := by
  rw [smallCircle, Box.eval_ofCoeffs]
  norm_num [Finset.sum_insert]
  ring

/-- A nonzero rational at distance at most `1/5` from zero needs denominator at least five. -/
private theorem small_coord {x : ℚ} (hx : x ≠ 0) (hs : x ^ 2 ≤ 1 / 25) : 5 ≤ coordSize x := by
  have hn : 1 ≤ |x.num| := by
    have : 0 < |x.num| := abs_pos.mpr (Rat.num_ne_zero.mpr hx)
    omega
  have hn' : (1 : ℚ) ≤ |(x.num : ℚ)| := by exact_mod_cast hn
  have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have ha : |x| ≤ 1 / 5 := by rw [abs_le]; constructor <;> nlinarith
  have he : |(x.num : ℚ)| / (x.den : ℚ) = |x| := by
    simpa only [abs_div, abs_of_pos hd] using congrArg abs x.num_div_den
  have hb := (div_le_iff₀ hd).mp (he.le.trans ha)
  have hd' : (5 : ℚ) ≤ x.den := by linarith
  exact le_trans (show 5 ≤ x.den by exact_mod_cast hd') (le_max_right _ _)

/-- The threshold is proved independently of the finite regression checks below. -/
theorem allFail_smallCircle_iff (T : ℕ) : allFail smallCircle T = true ↔ T < 5 := by
  rw [allFail_iff, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    by_contra! hT
    apply h (1 / 5, 0)
    rw [Box.mem_zerosInBox, mem_box_iff]
    refine ⟨(show radius (1 / 5, 0) ≤ 5 by decide +kernel).trans hT, ?_⟩
    change eval ![(1 / 5 : ℚ), 0] smallCircle = 0
    norm_num [eval_smallCircle]
  · rintro hT ⟨x, y⟩ hp
    obtain ⟨hm, he⟩ := Box.mem_zerosInBox.mp hp
    obtain ⟨hx, hy⟩ := max_le_iff.mp (mem_box_iff.mp hm)
    change eval ![x, y] smallCircle = 0 at he
    rw [eval_smallCircle] at he
    by_cases h : x = 0
    · subst x
      have hne : y ≠ 0 := by intro h; rw [h] at he; norm_num at he
      exact (not_le.mpr hT) ((small_coord hne (by nlinarith)).trans hy)
    · exact (not_le.mpr hT) ((small_coord h (by nlinarith [sq_nonneg y])).trans hx)

#guard (candidates 0).isEmpty
#guard (List.range 49).map unrank == candidates 2
#guard unrank (rank (-1 / 5, 0)) == (-1 / 5, 0)
#guard rank (5, 5) == 1520
#guard allFail smallCircle 4
#guard !allFail smallCircle 5
#guard Classify.listing (Box.zerosInBox smallCircle 5) ==
  [(-1 / 5, 0), (0, -1 / 5), (0, 1 / 5), (1 / 5, 0)]
-- (radius, new points, total points, budget, zeros found)
#eval [0, 1, 2, 3, 4, 5].map fun T ↦
  (T, (layer T).length, (candidates T).length, budget T, (Box.zerosInBox smallCircle T).card)

end Plane.BoxEnumeration
