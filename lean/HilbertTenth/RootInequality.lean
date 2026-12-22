import HilbertTenth.SingleEquation
import HilbertTenth.Nonsquare
import HilbertTenth.FiniteDiscovery
import HilbertTenth.HeightFromList
import HilbertTenth.IntegralBasisBound
import HilbertTenth.TableRadius
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Removing a finite list of points from a bivariate root search

The norm test checks a supplied point. To ask D2 an existential question we
instead cover the complement by polynomial images of the plane. There is no
third variable and no hypothesis that the original equation has finite fibres.
All row operations use rational coordinates; a basis is used in the proofs.
-/

namespace HilbertTenth.RootInequality

open FieldCoordinates (Coord MulTable TableSpec)
open CoordinateEquation (Point decodePoint)

section Projection

variable {K : Type*} [Field K]

/-- The fibres of this linear coordinate are parallel affine hyperplanes. -/
def project (s : K) (p : K × K) : K := p.1 + s * p.2

/-- The chosen linear coordinate extends to an invertible linear change. -/
def shear (s : K) : (K × K) ≃ₗ[K] (K × K) where
  toFun p := (project s p, p.2)
  invFun v := (v.1 - s * v.2, v.2)
  left_inv p := by simp [project]
  right_inv v := by simp [project]
  map_add' p q := by ext <;> simp [project, mul_add]; ring
  map_smul' a p := by ext <;> simp [project]; ring

private def badSlope (p q : K × K) := (q.1 - p.1) / (p.2 - q.2)

private theorem collision {p q : K × K} {s : K} (hne : p ≠ q)
    (h : project s p = project s q) : s = badSlope p q := by
  unfold project at h
  have hd : p.2 - q.2 ≠ 0 := by
    intro he
    have hy := sub_eq_zero.mp he
    rw [hy] at h
    exact hne (Prod.ext (add_right_cancel h) hy)
  rw [badSlope, eq_div_iff hd]
  calc
    s * (p.2 - q.2) = (p.1 + s * p.2) - s * q.2 - p.1 := by ring
    _ = q.1 - p.1 := by rw [h, add_sub_cancel_right]

variable [CharZero K]

theorem missingNat (xs : List K) : ∃ n : ℕ, n ≤ xs.length ∧ (n : K) ∉ xs := by
  classical
  by_contra! hall
  have h := Finset.le_card_of_inj_on_range (s := xs.toFinset) (n := xs.length + 1)
    (fun i => (i : K)) (fun i hi => List.mem_toFinset.mpr (hall i (by omega)))
    (fun _ _ _ _ he => Nat.cast_injective he)
  have hle := List.toFinset_card_le xs
  omega

/-- For each *new* point one of the same `length + 1` slopes works.
The slope may depend on the point; the finite list of candidates does not. -/
theorem separate (B : List (K × K)) {p : K × K} (hp : p ∉ B) :
    ∃ n : ℕ, n ≤ B.length ∧ ∀ q ∈ B, project (n : K) p ≠ project (n : K) q := by
  obtain ⟨n, hn, hmiss⟩ := missingNat (B.map (badSlope p))
  refine ⟨n, by simpa using hn, ?_⟩
  intro q hq he
  have hne : p ≠ q := fun h => hp (h ▸ hq)
  exact hmiss (List.mem_map.mpr ⟨q, hq, (collision hne he).symm⟩)

end Projection

section Cover

variable {K : Type*} [Field K]

/-- A zero factor detects a forbidden projected coordinate. -/
def weight (s x : K) : List (K × K) → K
  | [] => 1
  | q :: qs => (x - project s q) * weight s x qs

theorem weight_ne_zero_iff (s x : K) (B : List (K × K)) :
    weight s x B ≠ 0 ↔ ∀ q ∈ B, x ≠ project s q := by
  induction B with
  | nil => simp [weight]
  | cons q qs ih => simp [weight, sub_ne_zero, ih]

/-- Put `z = c + Y * weight(s,X,B)` and undo the shear on `(X,z)`.
On a forbidden fibre we have `z = c`, irrespective of the input `Y`. -/
def chart (B : List (K × K)) (s c : K) (v : K × K) : K × K :=
  let z := c + v.2 * weight s v.1 B
  (v.1 - s * z, z)

theorem chart_avoids (B : List (K × K)) (s c : K) (hc : ∀ q ∈ B, c ≠ q.2)
    (v : K × K) : chart B s c v ∉ B := by
  intro hmem
  have hw : weight s v.1 B = 0 := by
    by_contra hn
    exact (weight_ne_zero_iff s v.1 B).mp hn _ hmem (by simp [chart, project])
  exact hc _ hmem (by simp [chart, hw])

/-- An explicit preimage, not an assumption about solubility of a query. -/
theorem lift_chart (B : List (K × K)) (s c : K) (p : K × K)
    (hsep : ∀ q ∈ B, project s p ≠ project s q) :
    chart B s c (project s p, (p.2 - c) / weight s (project s p) B) = p := by
  have hw := (weight_ne_zero_iff s (project s p) B).mpr hsep
  have hz : c + (p.2 - c) / weight s (project s p) B * weight s (project s p) B = p.2 := by
    rw [div_mul_cancel₀ _ hw]
    ring
  simp only [chart, hz]
  simp [project]

end Cover

section Rows

variable {d : ℕ}

def constRow (a : Coord d) : CoordinateEquation d := ⟨[(0, 0, a)]⟩
def xRow (one : Coord d) : CoordinateEquation d := ⟨[(1, 0, one)]⟩
def yRow (one : Coord d) : CoordinateEquation d := ⟨[(0, 1, one)]⟩

/-- The inequality is `exclude t one u q ≠ 0`, a quadratic in the original
variables, including for a point `q` which is not a root. -/
def exclude (t : MulTable d) (one u : Coord d) (q : Point d) : CoordinateEquation d :=
  SingleEquation.combineCoord t u
    (CoordinateEncode.sub (xRow one) (constRow q.1))
    (CoordinateEncode.sub (yRow one) (constRow q.2))

/-- Simultaneous root test and finite conjunction of norm inequalities. -/
def fresh (t : MulTable d) (one u : Coord d) (f : CoordinateEquation d)
    (B : List (Point d)) (p : Point d) : Bool :=
  CoordinateEquation.isSolution t one f p &&
    B.all fun q => !(CoordinateEquation.isSolution t one (exclude t one u q) p)

variable {K : Type*} [Field K] [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K)
    {t : MulTable d} {one u : Coord d}

/-- Semantics of an actual row table at an arbitrary field point. -/
private noncomputable def value (f : CoordinateEquation d) (p : K × K) :=
  (CoordinateEquation.decode b f).eval p

private theorem value_const (a : Coord d) (p : K × K) :
    value b (constRow a) p = FieldCoordinates.decode b a := by
  simp [value, constRow, CoordinateEquation.decode, CoordinateEquation.decodeSparse]

private theorem value_x (h1 : FieldCoordinates.decode b one = 1) (p : K × K) :
    value b (xRow one) p = p.1 := by
  simp [value, xRow, CoordinateEquation.decode, CoordinateEquation.decodeSparse, h1]

private theorem value_y (h1 : FieldCoordinates.decode b one = 1) (p : K × K) :
    value b (yRow one) p = p.2 := by
  simp [value, yRow, CoordinateEquation.decode, CoordinateEquation.decodeSparse, h1]

private theorem value_sub (f g : CoordinateEquation d) (p : K × K) :
    value b (CoordinateEncode.sub f g) p = value b f p - value b g p := by
  unfold value PlaneEquation.eval
  rw [← CoordinateEncode.decode, CoordinateEncode.decode_sub, map_sub]
  rfl

/-- Exact evaluation, before using any nonsquareness hypothesis. -/
theorem eval_exclude (ht : TableSpec b t) (h1 : FieldCoordinates.decode b one = 1)
    (u : Coord d) (q : Point d) (p : K × K) :
    (CoordinateEquation.decode b (exclude t one u q)).eval p =
      (p.1 - (decodePoint b q).1) ^ 2 -
        FieldCoordinates.decode b u * (p.2 - (decodePoint b q).2) ^ 2 := by
  unfold exclude PlaneEquation.eval
  rw [← CoordinateEncode.decode, SingleEquation.decode_combineCoord b ht,
    SingleEquation.combine, map_sub, map_pow, map_mul, MvPolynomial.eval_C, map_pow]
  change value b (CoordinateEncode.sub (xRow one) (constRow q.1)) p ^ 2 -
    FieldCoordinates.decode b u * value b (CoordinateEncode.sub (yRow one) (constRow q.2)) p ^ 2 = _
  rw [value_sub, value_sub, value_x b h1, value_y b h1, value_const, value_const]
  rfl

theorem exclude_ne_zero_iff (ht : TableSpec b t) (h1 : FieldCoordinates.decode b one = 1)
    (hu : ¬ IsSquare (FieldCoordinates.decode b u)) (q : Point d) (p : K × K) :
    (CoordinateEquation.decode b (exclude t one u q)).eval p ≠ 0 ↔ p ≠ decodePoint b q := by
  rw [eval_exclude b ht h1, ne_eq, SingleEquation.form_eq_zero_iff hu,
    sub_eq_zero, sub_eq_zero, ← Prod.ext_iff]

theorem fresh_iff (ht : TableSpec b t) (h1 : FieldCoordinates.decode b one = 1)
    (hu : ¬ IsSquare (FieldCoordinates.decode b u)) (f : CoordinateEquation d)
    (B : List (Point d)) (p : Point d) :
    fresh t one u f B p = true ↔
      decodePoint b p ∈ (CoordinateEquation.decode b f).solutions ∧ p ∉ B := by
  simp only [fresh, Bool.and_eq_true,
    List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    CoordinateEquation.isSolution_eq_true b ht h1, PlaneEquation.mem_solutions]
  apply and_congr_right'
  constructor
  · intro hall hp
    exact (exclude_ne_zero_iff b ht h1 hu p _).mp (hall p hp) rfl
  · intro hp q hq
    apply (exclude_ne_zero_iff b ht h1 hu q _).mpr
    intro he
    exact hp ((decodePoint b).injective he ▸ hq)

/-- Existence is semantic; the point-checker accepts the certified vector as data. -/
theorem exists_nonsquare [Module.Finite ℚ K] : ∃ u : Coord d, ¬ IsSquare (FieldCoordinates.decode b u) := by
  obtain ⟨n, _, hn⟩ := exists_prime_not_isSquare_of_finite K
  exact ⟨FieldCoordinates.encode b (n : K), by simpa using hn⟩

private theorem value_add (f g : CoordinateEquation d) (p : K × K) :
    value b (CoordinateEncode.add f g) p = value b f p + value b g p := by
  unfold value PlaneEquation.eval
  rw [← CoordinateEncode.decode, CoordinateEncode.decode_add, map_add]
  rfl

private theorem value_mul (ht : TableSpec b t) (f g : CoordinateEquation d) (p : K × K) :
    value b (CoordinateEncode.mul t f g) p = value b f p * value b g p := by
  unfold value PlaneEquation.eval
  rw [← CoordinateEncode.decode, CoordinateEncode.decode_mul b ht, map_mul]
  rfl

private theorem value_pow (ht : TableSpec b t) (h1 : FieldCoordinates.decode b one = 1)
    (f : CoordinateEquation d) (n : ℕ) (p : K × K) :
    value b (CoordinateEncode.pow t one f n) p = value b f p ^ n := by
  unfold value PlaneEquation.eval
  rw [← CoordinateEncode.decode, CoordinateEncode.decode_pow b ht h1, map_pow]
  rfl

/-- Compute the linear coordinate from the multiplication table. -/
def projectRow (t : MulTable d) (s : Coord d) (q : Point d) : Coord d :=
  FieldCoordinates.add q.1 (FieldCoordinates.mul t s q.2)

theorem decode_projectRow (ht : TableSpec b t) (s : Coord d) (q : Point d) :
    FieldCoordinates.decode b (projectRow t s q) =
      project (FieldCoordinates.decode b s) (decodePoint b q) := by
  rw [projectRow, FieldCoordinates.decode_add, FieldCoordinates.decode_mul b ht]
  rfl

/-- Product of the forbidden linear factors, compiled to two-variable rows. -/
def weightRows (t : MulTable d) (one s : Coord d) : List (Point d) → CoordinateEquation d
  | [] => constRow one
  | q :: qs => CoordinateEncode.mul t
      (CoordinateEncode.sub (xRow one) (constRow (projectRow t s q))) (weightRows t one s qs)

private theorem value_weightRows (ht : TableSpec b t) (h1 : FieldCoordinates.decode b one = 1)
    (s : Coord d) (B : List (Point d)) (p : K × K) :
    value b (weightRows t one s B) p =
      weight (FieldCoordinates.decode b s) p.1 (B.map (decodePoint b)) := by
  induction B with
  | nil => rw [weightRows, value_const, h1, List.map_nil, weight]
  | cons q qs ih =>
    rw [weightRows, value_mul b ht, value_sub, value_x b h1, value_const,
      decode_projectRow b ht, ih, List.map_cons, weight]

/-- Substitute two row expressions directly into each sparse monomial. -/
def substRows (t : MulTable d) (one : Coord d) (x y : CoordinateEquation d) :
    SparseEquation (Coord d) → CoordinateEquation d
  | [] => ⟨[]⟩
  | (i, j, a) :: rows => CoordinateEncode.add
      (CoordinateEncode.mul t
        (CoordinateEncode.mul t (constRow a) (CoordinateEncode.pow t one x i))
        (CoordinateEncode.pow t one y j)) (substRows t one x y rows)

theorem eval_substRows (ht : TableSpec b t) (h1 : FieldCoordinates.decode b one = 1)
    (x y : CoordinateEquation d) (rows : SparseEquation (Coord d)) (p : K × K) :
    (CoordinateEquation.decode b (substRows t one x y rows)).eval p =
      (CoordinateEquation.decode b ⟨rows⟩).eval
        ((CoordinateEquation.decode b x).eval p, (CoordinateEquation.decode b y).eval p) := by
  change value b (substRows t one x y rows) p = value b ⟨rows⟩ (value b x p, value b y p)
  induction rows with
  | nil =>
    simp [substRows, value, CoordinateEquation.decode, CoordinateEquation.decodeSparse]
  | cons r rows ih =>
    rcases r with ⟨i, j, a⟩
    rw [substRows, value_add, value_mul b ht, value_mul b ht, value_const,
      value_pow b ht h1, value_pow b ht h1, ih]
    simp only [value, CoordinateEquation.decode, CoordinateEquation.decodeSparse,
      SparseEquation.eval_decode, List.map_cons, SparseEquation.eval_cons]

/-- One bivariate D2 input. No test for a root occurs in its construction. -/
def query (t : MulTable d) (one : Coord d) (f : CoordinateEquation d)
    (B : List (Point d)) (s c : Coord d) : CoordinateEquation d :=
  let z := CoordinateEncode.add (constRow c)
    (CoordinateEncode.mul t (yRow one) (weightRows t one s B))
  let x := CoordinateEncode.sub (xRow one) (CoordinateEncode.mul t (constRow s) z)
  substRows t one x z f.rows

theorem eval_query (ht : TableSpec b t) (h1 : FieldCoordinates.decode b one = 1)
    (f : CoordinateEquation d) (B : List (Point d)) (s c : Coord d) (v : K × K) :
    (CoordinateEquation.decode b (query t one f B s c)).eval v =
      (CoordinateEquation.decode b f).eval
        (chart (B.map (decodePoint b)) (FieldCoordinates.decode b s) (FieldCoordinates.decode b c) v) := by
  unfold query
  rw [eval_substRows b ht h1]
  have hv (g : CoordinateEquation d) (w : K × K) :
      (CoordinateEquation.decode b g).eval w = value b g w := rfl
  simp only [hv, value_sub, value_x b h1, value_mul b ht, value_const,
    value_add, value_y b h1, value_weightRows b ht h1, chart]

end Rows

section Selection

/-- Bounded search; the zero fallback is never needed when a good index exists. -/
private def pick (ok : ℕ → Bool) (m : ℕ) : ℕ := ((List.range (m + 1)).find? ok).getD 0

private theorem pick_spec (ok : ℕ → Bool) (m : ℕ) (hex : ∃ n ≤ m, ok n = true) :
    pick ok m ≤ m ∧ ok (pick ok m) = true := by
  unfold pick
  cases h : (List.range (m + 1)).find? ok with
  | none =>
    obtain ⟨n, hn, he⟩ := hex
    have bad := List.find?_eq_none.mp h n (List.mem_range.mpr (Nat.lt_succ_of_le hn))
    simp [he] at bad
  | some n =>
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some h)), List.find?_some h⟩

variable {d : ℕ}

/-- A shift independent of the equation, the unknown root, and the slope. -/
def shift (one : Coord d) (B : List (Point d)) : Coord d :=
  (pick (fun n => B.all fun q => !(FieldCoordinates.eqb (n • one) q.2)) B.length) • one

/-- If the point is supplied we can also compute its separating slope. -/
def slope (t : MulTable d) (one : Coord d) (B : List (Point d)) (p : Point d) : ℕ :=
  pick (fun n => B.all fun q =>
    !(FieldCoordinates.eqb (projectRow t (n • one) p) (projectRow t (n • one) q))) B.length

variable {K : Type*} [Field K] [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K)
    {t : MulTable d} {one : Coord d}

theorem decode_nat (h1 : FieldCoordinates.decode b one = 1) (n : ℕ) :
    FieldCoordinates.decode b (n • one) = (n : K) := by
  rw [map_nsmul, h1, nsmul_eq_mul, mul_one]

theorem mem_decodePoints (B : List (Point d)) (p : Point d) :
    decodePoint b p ∈ B.map (decodePoint b) ↔ p ∈ B := by
  simp only [List.mem_map, (decodePoint b).injective.eq_iff, exists_eq_right]

variable [CharZero K]

theorem shift_spec (h1 : FieldCoordinates.decode b one = 1) (B : List (Point d)) :
    ∀ q ∈ B.map (decodePoint b), FieldCoordinates.decode b (shift one B) ≠ q.2 := by
  let ok (n : ℕ) := B.all fun q => !(FieldCoordinates.eqb (n • one) q.2)
  have spec (n : ℕ) : ok n = true ↔ ∀ q ∈ B, (n : K) ≠ (decodePoint b q).2 := by
    simp only [ok, List.all_eq_true, Bool.not_eq_true', FieldCoordinates.eqb_false_spec b,
      decode_nat b h1, CoordinateEquation.decodePoint_apply]
  obtain ⟨n, hn, hmiss⟩ := missingNat (B.map fun q => (decodePoint b q).2)
  have hex : ∃ n ≤ B.length, ok n = true := by
    refine ⟨n, by simpa using hn, (spec n).mpr ?_⟩
    intro q hq he
    exact hmiss (List.mem_map.mpr ⟨q, hq, he.symm⟩)
  intro v hv
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
  rw [shift, decode_nat b h1]
  exact (spec _).mp (pick_spec ok B.length hex).2 q hq

theorem slope_spec (ht : TableSpec b t) (h1 : FieldCoordinates.decode b one = 1)
    (B : List (Point d)) {p : Point d} (hp : p ∉ B) :
    slope t one B p ≤ B.length ∧ ∀ q ∈ B,
      projectRow t (slope t one B p • one) p ≠ projectRow t (slope t one B p • one) q := by
  let ok (n : ℕ) := B.all fun q =>
    !(FieldCoordinates.eqb (projectRow t (n • one) p) (projectRow t (n • one) q))
  have spec (n : ℕ) : ok n = true ↔ ∀ q ∈ B,
      projectRow t (n • one) p ≠ projectRow t (n • one) q := by
    simp only [ok, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      FieldCoordinates.eqb_eq_true_iff, ne_eq]
  obtain ⟨n, hn, hsep⟩ := separate (B.map (decodePoint b))
    (p := decodePoint b p) (mt (mem_decodePoints b B p).mp hp)
  have hex : ∃ n ≤ B.length, ok n = true := by
    refine ⟨n, by simpa using hn, (spec n).mpr ?_⟩
    intro q hq he
    have hc := congrArg (FieldCoordinates.decode b) he
    rw [decode_projectRow b ht, decode_projectRow b ht, decode_nat b h1] at hc
    exact hsep _ (List.mem_map_of_mem hq) hc
  exact ⟨(pick_spec ok B.length hex).1, (spec _).mp (pick_spec ok B.length hex).2⟩

end Selection

section Decision

variable {d : ℕ}

/-- A fixed list of at most `B.length + 1` calls to the ordinary bivariate
solubility oracle. No nonsquare, original root, or finiteness bound is required. -/
def hasNew (oracle : CoordinateEquation d → Bool) (t : MulTable d) (one : Coord d)
    (f : CoordinateEquation d) (B : List (Point d)) : Bool :=
  let c := shift one B
  (List.range (B.length + 1)).any fun n => oracle (query t one f B (n • one) c)

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    (b : Module.Basis (Fin d) ℚ K) {t : MulTable d} {one : Coord d}
    (ht : TableSpec b t) (h1 : FieldCoordinates.decode b one = 1)
    {oracle : CoordinateEquation d → Bool}
    (hD : ∀ g, oracle g = true ↔ ∃ v, v ∈ (CoordinateEquation.decode b g).solutions)

include ht h1 hD in
theorem hasNew_iff (f : CoordinateEquation d) (B : List (Point d)) :
    hasNew oracle t one f B = true ↔ ∃ p, p ∈ (CoordinateEquation.decode b f).solutions ∧
      p ∉ B.map (decodePoint b) := by
  simp only [hasNew, List.any_eq_true, List.mem_range, Nat.lt_succ_iff, hD,
    PlaneEquation.mem_solutions, eval_query b ht h1, decode_nat b h1]
  constructor
  · rintro ⟨n, _, v, hv⟩
    exact ⟨_, hv, chart_avoids _ (n : K) _ (shift_spec b h1 B) v⟩
  · rintro ⟨p, hp, hnew⟩
    obtain ⟨n, hn, hsep⟩ := separate _ hnew
    exact ⟨n, by simpa using hn, _, (congrArg (CoordinateEquation.decode b f).eval
      (lift_chart _ _ (FieldCoordinates.decode b (shift one B)) p hsep)).trans hp⟩

include ht h1 in
/-- Specialization to the project's ordinary D2 interface. -/
theorem d2_hasNew_iff (D : D2Task K) (f : CoordinateEquation d) (B : List (Point d)) :
    hasNew (fun g => D.oracle (CoordinateEquation.decode b g)) t one f B = true ↔
      ∃ p, p ∈ (CoordinateEquation.decode b f).solutions ∧ p ∉ B.map (decodePoint b) :=
  hasNew_iff b ht h1 (fun g => D.correct (CoordinateEquation.decode b g)) f B

include ht h1 in
/-- The original equation and forbidden list may also be given over the field.
Only this semantic wrapper needs a choice of encoding. -/
theorem d2_hasNew_encode_iff (D : D2Task K) (e : PlaneEquation K) (B : List (K × K)) :
    hasNew (fun g => D.oracle (CoordinateEquation.decode b g)) t one
      (CoordinateEquation.encode b e) (B.map (CoordinateEquation.encodePoint b)) = true ↔
      ∃ p, p ∈ e.solutions ∧ p ∉ B := by
  rw [d2_hasNew_iff b ht h1, CoordinateEquation.decode_encode, List.map_map]
  simp [Function.comp_def]

include ht h1 hD in
/-- This discharges, rather than assumes, the extra predicate required by
`FiniteDiscovery`. It is valid also for infinite loci and arbitrary input lists. -/
theorem moreSpec (f : CoordinateEquation d) :
    FiniteDiscovery.MoreSpec {p | CoordinateEquation.isSolution t one f p = true}
      (hasNew oracle t one f) := by
  intro B
  rw [hasNew_iff b ht h1 hD]
  constructor
  · rintro ⟨x, hx, hmiss⟩
    obtain ⟨p, rfl⟩ := (decodePoint b).surjective x
    exact ⟨p, (CoordinateEquation.isSolution_eq_true b ht h1 f p).mpr hx,
      mt (mem_decodePoints b B p).mpr hmiss⟩
  · rintro ⟨p, hp, hmiss⟩
    exact ⟨decodePoint b p, (CoordinateEquation.isSolution_eq_true b ht h1 f p).mp hp,
      mt (mem_decodePoints b B p).mp hmiss⟩

include ht h1 hD in
/-- The D2 query agrees with existence of a point passing the norm test.
The oracle does not need to compute a nonsquare. -/
theorem hasNew_iff_exists_fresh {u : Coord d} (hu : ¬ IsSquare (FieldCoordinates.decode b u))
    (f : CoordinateEquation d) (B : List (Point d)) :
    hasNew oracle t one f B = true ↔ ∃ p, fresh t one u f B p = true := by
  rw [moreSpec b ht h1 hD f B]
  simp only [Set.mem_setOf_eq, CoordinateEquation.isSolution_eq_true b ht h1,
    fresh_iff b ht h1 hu]

omit [CharZero K] in
include ht h1 in
theorem finite_test (f : CoordinateEquation d)
    (hf : (CoordinateEquation.decode b f).solutions.Finite) :
    {p | CoordinateEquation.isSolution t one f p = true}.Finite := by
  rw [← CoordinateEquation.image_isSolution b ht h1 f] at hf
  exact hf.of_finite_image (decodePoint b).injective.injOn

/-- A one-pass scan, conditional only on ordinary D2 and finiteness of the
original locus. In particular no height bound or list cardinality enters it. -/
def certificate (f : CoordinateEquation d) (hf : (CoordinateEquation.decode b f).solutions.Finite) :
    FiniteSearchCertificate (fun p => CoordinateEquation.isSolution t one f p = true) :=
  FiniteDiscovery.coordinateCertificate (CoordinateEquation.isSolution t one f)
    (hasNew oracle t one f) (finite_test b ht h1 f hf) (moreSpec b ht h1 hD f)

theorem certificate_nodup (f : CoordinateEquation d)
    (hf : (CoordinateEquation.decode b f).solutions.Finite) :
    (certificate b ht h1 hD f hf).candidates.Nodup :=
  FiniteDiscovery.coordinateCertificate_nodup _ _ _ _

/-- The exact interface required by `HeightFromList`, with both inclusions. -/
theorem certificate_complete (f : CoordinateEquation d)
    (hf : (CoordinateEquation.decode b f).solutions.Finite) :
    FiniteListComplete (K × K) (fun x => x ∈ (CoordinateEquation.decode b f).solutions)
      ((certificate b ht h1 hD f hf).candidates.map (decodePoint b)) := by
  intro x
  obtain ⟨p, rfl⟩ := (decodePoint b).surjective x
  rw [← List.mem_iff_get, mem_decodePoints, List.mem_iff_get,
    ← (certificate b ht h1 hD f hf).complete p]
  exact (CoordinateEquation.isSolution_eq_true b ht h1 f p).symm

/-- The scan really stops with a negative answer to the same query. -/
theorem certificate_done (f : CoordinateEquation d)
    (hf : (CoordinateEquation.decode b f).solutions.Finite) :
    hasNew oracle t one f (certificate b ht h1 hD f hf).candidates = false := by
  apply ((moreSpec b ht h1 hD f).done_iff _).mpr
  intro p hp
  exact List.mem_iff_get.mpr (((certificate b ht h1 hD f hf).complete p).mp hp)

/-- The bound is an integer computed from the multiplication table and the
list found by the scan. Correctness at logarithmic height requires integrality. -/
def finiteHeight (f : CoordinateEquation d) (hf : (CoordinateEquation.decode b f).solutions.Finite) :
    ℕ := HeightFromList.listBound (TableRadius.radius t) (certificate b ht h1 hD f hf).candidates

end Decision

section Height

variable {d : ℕ} {K : Type*} [Field K] [NumberField K]
    (b : Module.Basis (Fin d) ℚ K) {t : MulTable d} {one : Coord d}
    (ht : TableSpec b t) (h1 : FieldCoordinates.decode b one = 1)
    {oracle : CoordinateEquation d → Bool}
    (hD : ∀ g, oracle g = true ↔ ∃ v, v ∈ (CoordinateEquation.decode b g).solutions)

/-- No archimedean bound is an input: derive it from the multiplication table. -/
theorem finiteHeight_spec (hb : ∀ i, IsIntegral ℤ (b i)) (f : CoordinateEquation d)
    (hf : (CoordinateEquation.decode b f).solutions.Finite)
    {p : K × K} (hp : p ∈ (CoordinateEquation.decode b f).solutions) :
    ⌈Height.logHeight₁ p.1⌉₊ ≤ finiteHeight b ht h1 hD f hf ∧
      ⌈Height.logHeight₁ p.2⌉₊ ≤ finiteHeight b ht h1 hD f hf :=
  HeightFromList.ceil_logHeight₁_le_of_complete b hb (TableRadius.norm_basis_le_radius ht)
    (certificate_complete b ht h1 hD f hf) hp

/-- Field-level specialization. This uses a mathematical encoding, not an
algorithm to recover a presentation from an abstract number field. -/
noncomputable def d2FiniteHeight (D : D2Task K) (e : PlaneEquation K)
    (hf : e.solutions.Finite) : ℕ :=
  let a := IntegralBasisBound.integralBasis K
  finiteHeight a (FieldCoordinates.basisTable_spec a) (FieldCoordinates.decode_encode a 1)
    (oracle := fun g => D.oracle (CoordinateEquation.decode a g))
    (fun g => D.correct (CoordinateEquation.decode a g)) (CoordinateEquation.encode a e)
    (by rwa [CoordinateEquation.decode_encode])

/-- Finiteness of the original solution set suffices; no effectivity is
required of its proof. This does not infer finiteness from a genus label. -/
theorem d2FiniteHeight_spec (D : D2Task K) (e : PlaneEquation K) (hf : e.solutions.Finite)
    {p : K × K} (hp : p ∈ e.solutions) :
    ⌈Height.logHeight₁ p.1⌉₊ ≤ d2FiniteHeight D e hf ∧
      ⌈Height.logHeight₁ p.2⌉₊ ≤ d2FiniteHeight D e hf := by
  let a := IntegralBasisBound.integralBasis K
  exact finiteHeight_spec a (FieldCoordinates.basisTable_spec a)
    (FieldCoordinates.decode_encode a 1) (oracle := fun g => D.oracle (CoordinateEquation.decode a g))
    (fun g => D.correct (CoordinateEquation.decode a g)) (IntegralBasisBound.integralBasis_isIntegral K)
    (CoordinateEquation.encode a e) (by rwa [CoordinateEquation.decode_encode])
    (by rwa [CoordinateEquation.decode_encode])

end Height

#print axioms separate
#print axioms slope_spec
#print axioms fresh_iff
#print axioms d2_hasNew_encode_iff
#print axioms moreSpec
#print axioms certificate_complete
#print axioms d2FiniteHeight_spec

end HilbertTenth.RootInequality
