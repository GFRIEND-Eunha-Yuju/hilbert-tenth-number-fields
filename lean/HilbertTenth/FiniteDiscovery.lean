import HilbertTenth.CoordinateStream
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Basic

/-!
# Discovering all points of a finite locus

The only extra query is whether a solution is missing from the current list.
Neither a list of solutions, its cardinality nor a search bound is input data.
`stop` specifies the first complete prefix. `discover` scans once, carrying the
filtered list; its use of `stop` in the termination proof is erased.
-/

namespace HilbertTenth.FiniteDiscovery

universe u
variable {α : Type u}

/-- A Boolean test, not a function returning a new witness. -/
def MoreSpec (Z : Set α) (more : List α → Bool) : Prop :=
  ∀ ls, more ls = true ↔ ∃ x, x ∈ Z ∧ x ∉ ls

theorem MoreSpec.done_iff {Z : Set α} {more : List α → Bool}
    (hm : MoreSpec Z more) (ls : List α) :
    more ls = false ↔ ∀ x ∈ Z, x ∈ ls := by
  constructor
  · intro h x hx
    by_contra hmiss
    have ht := (hm ls).mpr ⟨x, hx, hmiss⟩
    rw [h] at ht
    cases ht
  · intro hall
    cases h : more ls with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hmiss⟩ := (hm ls).mp h
      exact (hmiss (hall x hx)).elim

variable (stream : ℕ → α) (Z : Set α)

/-- A bound exists in `Prop`; it is never extracted into the scan. -/
theorem finite_covered (hZ : Z.Finite) (onto : Function.Surjective stream) :
    ∃ n, ∀ x ∈ Z, ∃ i < n, stream i = x := by
  induction Z, hZ using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨i, hi⟩ := onto a
    refine ⟨max n (i + 1), ?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hs
    · exact ⟨i, Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right ..), hi⟩
    · obtain ⟨j, hj, he⟩ := hn x hs
      exact ⟨j, Nat.lt_of_lt_of_le hj (le_max_left ..), he⟩

variable [DecidableEq α] [DecidablePred Z]

/-- Prepend just the first occurrence of each passing point. -/
def step (ls : List α) (y : α) : List α :=
  if Z y ∧ y ∉ ls then y :: ls else ls

theorem mem_step_iff (ls : List α) (x y : α) :
    x ∈ step Z ls y ↔ x ∈ ls ∨ y ∈ Z ∧ y = x := by
  unfold step
  split
  · rename_i h
    rw [List.mem_cons]
    exact ⟨fun hx => hx.elim (fun e => .inr ⟨h.1, e.symm⟩) Or.inl,
      fun hx => hx.elim Or.inr (fun q => .inl q.2.symm)⟩
  · rename_i h
    refine ⟨Or.inl, ?_⟩
    rintro (hx | ⟨hy, rfl⟩)
    · exact hx
    · by_contra hn
      exact h ⟨hy, hn⟩

/-- The first `n` stream entries, filtered and deduplicated, newest first. -/
def scan : ℕ → List α
  | 0 => []
  | n + 1 => step Z (scan n) (stream n)

theorem scan_nodup (n : ℕ) : (scan stream Z n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [scan, step]
    split
    · rename_i h
      exact List.nodup_cons.mpr ⟨h.2, ih⟩
    · exact ih

theorem mem_scan_iff (n : ℕ) (x : α) :
    x ∈ scan stream Z n ↔ x ∈ Z ∧ ∃ i < n, stream i = x := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan, mem_step_iff, ih]
    constructor
    · rintro (⟨hx, i, hi, he⟩ | ⟨hx, rfl⟩)
      · exact ⟨hx, i, Nat.lt_succ_of_lt hi, he⟩
      · exact ⟨hx, n, Nat.lt_succ_self n, rfl⟩
    · rintro ⟨hx, i, hi, he⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact .inl ⟨hx, i, h, he⟩
      · exact .inr ⟨he.symm ▸ hx, he⟩

variable (more : List α → Bool) (hZ : Z.Finite) (onto : Function.Surjective stream)
  (hm : MoreSpec Z more)

include hm in
theorem done_scan_iff (n : ℕ) :
    more (scan stream Z n) = false ↔ ∀ x ∈ Z, ∃ i < n, stream i = x := by
  rw [hm.done_iff]
  exact ⟨fun h x hx => ((mem_scan_iff stream Z n x).mp (h x hx)).2,
    fun h x hx => (mem_scan_iff stream Z n x).mpr ⟨hx, h x hx⟩⟩

include hZ onto hm in
theorem exists_stop : ∃ n, more (scan stream Z n) = false := by
  obtain ⟨n, hn⟩ := finite_covered stream Z hZ onto
  exact ⟨n, (done_scan_iff stream Z more hm n).mpr hn⟩

/-- The least complete prefix length, including zero when the locus is empty. -/
def stop : ℕ := Nat.find (exists_stop stream Z more hZ onto hm)

theorem stop_spec : more (scan stream Z (stop stream Z more hZ onto hm)) = false :=
  Nat.find_spec (exists_stop stream Z more hZ onto hm)

theorem before_stop {n : ℕ} (hn : n < stop stream Z more hZ onto hm) :
    more (scan stream Z n) = true := by
  have h := Nat.find_min (exists_stop stream Z more hZ onto hm) hn
  cases he : more (scan stream Z n) with
  | true => rfl
  | false => exact (h he).elim

theorem stop_le_iff (n : ℕ) :
    stop stream Z more hZ onto hm ≤ n ↔ ∀ x ∈ Z, ∃ i < n, stream i = x := by
  constructor
  · intro h x hx
    obtain ⟨i, hi, he⟩ := (done_scan_iff stream Z more hm _).mp
      (stop_spec stream Z more hZ onto hm) x hx
    exact ⟨i, Nat.lt_of_lt_of_le hi h, he⟩
  · intro h
    exact Nat.find_min' (exists_stop stream Z more hZ onto hm)
      ((done_scan_iff stream Z more hm n).mpr h)

theorem stop_eq_zero_iff : stop stream Z more hZ onto hm = 0 ↔ Z = ∅ := by
  rw [← Nat.le_zero, stop_le_iff]
  simp [Set.eq_empty_iff_forall_notMem]

/-- Test before reading the next point. Both invariants and the decreasing
measure are proofs only: no preceding prefix is recomputed by this loop. -/
private def loop (n : ℕ) (ls : List α) (hs : ls = scan stream Z n)
    (hn : n ≤ stop stream Z more hZ onto hm) :
    {ys : List α // ys = scan stream Z (stop stream Z more hZ onto hm)} :=
  if h : more ls = false then
    have hle : stop stream Z more hZ onto hm ≤ n :=
      Nat.find_min' (exists_stop stream Z more hZ onto hm) (hs ▸ h)
    ⟨ls, hs.trans (congrArg (scan stream Z) (Nat.le_antisymm hn hle))⟩
  else
    have hlt : n < stop stream Z more hZ onto hm := by
      apply Nat.lt_of_le_of_ne hn
      intro he
      apply h
      rw [hs, he]
      exact stop_spec stream Z more hZ onto hm
    loop (n + 1) (step Z ls (stream n)) (by rw [hs, scan]) hlt
termination_by stop stream Z more hZ onto hm - n
decreasing_by omega

/-- One-pass execution. Start with no known solutions, even in the empty case. -/
def discover : List α :=
  (loop stream Z more hZ onto hm 0 [] rfl (Nat.zero_le _)).val

theorem discover_eq_scan :
    discover stream Z more hZ onto hm = scan stream Z (stop stream Z more hZ onto hm) :=
  (loop stream Z more hZ onto hm 0 [] rfl (Nat.zero_le _)).property

theorem discover_done : more (discover stream Z more hZ onto hm) = false := by
  rw [discover_eq_scan]
  exact stop_spec stream Z more hZ onto hm

theorem discover_nodup : (discover stream Z more hZ onto hm).Nodup := by
  rw [discover_eq_scan]
  exact scan_nodup stream Z _

theorem mem_discover_iff (x : α) : x ∈ discover stream Z more hZ onto hm ↔ x ∈ Z := by
  refine ⟨?_, (hm.done_iff _).mp (discover_done stream Z more hZ onto hm) x⟩
  rw [discover_eq_scan, mem_scan_iff]
  exact And.left

/-- Interface to the finite branch via `FiniteSearchCertificate.output`. -/
def certificate : FiniteSearchCertificate (fun x => x ∈ Z) where
  candidates := discover stream Z more hZ onto hm
  complete x := (mem_discover_iff stream Z more hZ onto hm x).symm.trans List.mem_iff_get

section Coordinates

open CoordinateStream (Point point point_surjective)

variable {d : ℕ} (test : Point d → Bool) (missing : List (Point d) → Bool)
  (hfin : {p | test p = true}.Finite) (hspec : MoreSpec {p | test p = true} missing)

/-- Rational coordinates need no abstract field equality, witness or grid. -/
def coordinateCertificate : FiniteSearchCertificate (fun p => test p = true) :=
  certificate (point d) (fun p => test p = true) missing hfin (point_surjective d) hspec

theorem coordinateCertificate_nodup :
    (coordinateCertificate test missing hfin hspec).candidates.Nodup :=
  discover_nodup (point d) (fun p => test p = true) missing hfin (point_surjective d) hspec

theorem mem_coordinateCertificate_iff (p : Point d) :
    p ∈ (coordinateCertificate test missing hfin hspec).candidates ↔ test p = true :=
  List.mem_iff_get.trans ((coordinateCertificate test missing hfin hspec).complete p).symm

end Coordinates
end HilbertTenth.FiniteDiscovery
