import Plane.RankCover

/-! # Streaming representatives for a known finite index

`Cosets.firstCover` locates a complete sample using quotient labels. Here the input is
instead a stream and a pairwise congruence test. The loop keeps the first point of each
class and stops immediately at the target size. Neither quotient labels nor the proof of
an eventual hit are evaluated by the loop. `RankCover` supplies the rank-based target.
-/

namespace Plane.Representative

variable {G : Type*} [DecidableEq G]

/-- Discard a point if a representative of its class was already seen. -/
def step (same : G → G → Bool) (R : Finset G) (a : G) : Finset G :=
  if ∃ b ∈ R, same a b = true then R else insert a R

/-- Specification of the state after reading exactly `n` entries, starting at index zero. -/
def scan (same : G → G → Bool) (stream : ℕ → G) : ℕ → Finset G
  | 0 => ∅
  | n + 1 => step same (scan same stream n) (stream n)

variable {same : G → G → Bool} {stream : ℕ → G} {target : ℕ}

/-- Exact state, including first stopping time. -/
structure Stop (same : G → G → Bool) (stream : ℕ → G) (target : ℕ) where
  steps : ℕ
  reps : Finset G
  state : reps = scan same stream steps
  size : reps.card = target
  first : ∀ j < steps, (scan same stream j).card ≠ target

/-- `Nat.find` appears only in proofs and the termination measure. No prefix is rescanned. -/
private def loop (same : G → G → Bool) (stream : ℕ → G) (target : ℕ)
    (hit : ∃ j, (scan same stream j).card = target)
    (n : ℕ) (R : Finset G) (hs : R = scan same stream n) (hn : n ≤ Nat.find hit) :
    Stop same stream target :=
  if h : R.card = target then
    ⟨n, R, hs, h, fun _ hj ↦ Nat.find_min hit (lt_of_lt_of_le hj hn)⟩
  else
    have hlt : n < Nat.find hit := lt_of_le_of_ne hn fun he ↦
      h (by rw [hs, he]; exact Nat.find_spec hit)
    loop same stream target hit (n + 1) (step same R (stream n))
      (by rw [hs, scan]) hlt
termination_by Nat.find hit - n
decreasing_by omega

/-- Public streaming primitive. `enumerate` below discharges the termination obligation. -/
def search (same : G → G → Bool) (stream : ℕ → G) (target : ℕ)
    (hit : ∃ j, (scan same stream j).card = target) : Stop same stream target :=
  loop same stream target hit 0 ∅ rfl (Nat.zero_le _)

section Labels
variable {Q : Type*} {q : G → Q}

/-- Labels are proof devices only. Each prefix retains exactly one point per seen label. -/
theorem invariant (hs : ∀ a b, same a b = true ↔ q a = q b) (stream : ℕ → G) (n : ℕ) :
    Set.InjOn q (↑(scan same stream n) : Set G) ∧
      ∀ i < n, ∃ b ∈ scan same stream n, q b = q (stream i) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan, step]
    split
    · rename_i h
      refine ⟨ih.1, fun i hi ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact ih.2 i hi
      · obtain ⟨b, hb, he⟩ := h
        exact ⟨b, hb, ((hs _ _).mp he).symm⟩
    · rename_i h
      have hn : stream n ∉ scan same stream n := fun ha ↦
        h ⟨_, ha, (hs _ _).mpr rfl⟩
      constructor
      · rw [Finset.coe_insert, Set.injOn_insert hn]
        refine ⟨ih.1, ?_⟩
        rintro ⟨b, hb, he⟩
        exact h ⟨b, hb, (hs _ _).mpr he.symm⟩
      · intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
        · obtain ⟨b, hb, he⟩ := ih.2 i hi
          exact ⟨b, Finset.mem_insert_of_mem hb, he⟩
        · exact ⟨_, Finset.mem_insert_self _ _, rfl⟩

/-- The synchronized stage is derived by finite exhaustion, not supplied as a bound. -/
theorem exists_hit [Finite Q] (hs : ∀ a b, same a b = true ↔ q a = q b)
    (hex : Function.Surjective (q ∘ stream)) (ht : target = Nat.card Q) :
    ∃ n, (scan same stream n).card = target := by
  classical
  let : Fintype Q := Fintype.ofFinite _
  obtain ⟨n, hn⟩ := Cosets.eventually_covers (q ∘ stream) Finset.range hex Finset.range_mono
    (fun i ↦ ⟨i + 1, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩)
  obtain ⟨hi, hseen⟩ := invariant hs stream n
  refine ⟨n, ?_⟩
  rw [← Finset.card_image_iff.mpr hi, ht, Nat.card_eq_fintype_card]
  apply (Cosets.count_eq_iff_covers q _).mpr
  intro z
  obtain ⟨i, hi, he⟩ := hn n le_rfl z
  obtain ⟨b, hb, hq⟩ := hseen i (Finset.mem_range.mp hi)
  exact ⟨b, hb, hq.trans he⟩

end Labels

variable [AddCommGroup G] {m : ℕ}

/-- The effective arithmetic input: a decision for divisibility of differences. -/
def Correct (m : ℕ) (same : G → G → Bool) : Prop :=
  ∀ a b, same a b = true ↔ ∃ u : G, a = b + m • u

/-- A minimal stopping prefix and a transversal, with no externally supplied cover. -/
structure Transversal (m : ℕ) (same : G → G → Bool) (stream : ℕ → G) (target : ℕ)
    extends Stop same stream target where
  separated : RankCover.Separated m reps
  cover : ∀ y : G, ∃ a ∈ reps, ∃ u : G, y = a + m • u

omit [DecidableEq G] in
private theorem same_iff_quotient_eq (hs : Correct m same) (a b : G) :
    same a b = true ↔ QuotientAddGroup.mk' (nsmulAddMonoidHom (α := G) m).range a =
      QuotientAddGroup.mk' (nsmulAddMonoidHom (α := G) m).range b := by
  rw [hs a b, eq_comm, QuotientAddGroup.mk'_eq_mk']
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨m • u, AddMonoidHom.mem_range.mpr ⟨u, rfl⟩, hu.symm⟩
  · rintro ⟨z, hz, he⟩
    obtain ⟨u, rfl⟩ := AddMonoidHom.mem_range.mp hz
    exact ⟨u, he.symm⟩

/-- A positive certified index suffices even without a finite generation hypothesis.
The input stream may repeat entries and need not have a known exhaustion rate. -/
def enumerate (same : G → G → Bool) (stream : ℕ → G) (target : ℕ)
    (hs : Correct m same) (hex : Function.Surjective stream) (hp : 0 < target)
    (ht : target = (nsmulAddMonoidHom (α := G) m).range.index) :
    Transversal m same stream target := by
  let H := (nsmulAddMonoidHom (α := G) m).range
  let q := QuotientAddGroup.mk' H
  have hc : target = Nat.card (G ⧸ H) := ht.trans H.index_eq_card
  let : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (hc ▸ hp.ne')
  have hq : ∀ a b, same a b = true ↔ q a = q b := same_iff_quotient_eq hs
  have hit := exists_hit hq ((QuotientAddGroup.mk'_surjective H).comp hex) hc
  let s := search same stream target hit
  have hi : Set.InjOn q (↑s.reps : Set G) := by
    rw [s.state]
    exact (invariant hq stream s.steps).1
  refine ⟨s, ?_, ?_⟩
  · intro a ha b hb hab hu
    exact hab (hi ha hb ((hq a b).mp ((hs a b).mpr hu)))
  · classical
    let : Fintype (G ⧸ H) := Fintype.ofFinite _
    apply Cosets.representatives (q := q) _ (fun y a he ↦ (hs y a).mp ((hq y a).mpr he))
    apply (Cosets.count_eq_iff_covers q _).mp
    rw [Cosets.count, Finset.card_image_iff.mpr hi, s.size, hc, Nat.card_eq_fintype_card]

/-- Obtain the target from rank and m-torsion alone; do not take an index formula as input. -/
def fromRank [AddGroup.FG G] (same : G → G → Bool) (stream : ℕ → G) (m r t : ℕ)
    (hs : Correct m same) (hex : Function.Surjective stream) (hm : 0 < m)
    (hr : r = Module.finrank ℤ G) (ht : t = Nat.card (RankCover.killed G m)) :
    Transversal m same stream (m ^ r * t) := by
  have he : m ^ r * t = (nsmulAddMonoidHom (α := G) m).range.index := by
    rw [hr, ht, RankCover.index_eq G hm]
  apply enumerate same stream _ hs hex _ he
  rw [he]
  exact Nat.pos_of_ne_zero (AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg G
    hm.ne').index_ne_zero

namespace Transversal

variable (s : Transversal m same stream target) {X : Type*} [AddAction G X] {f : X → G}

/-- Only the retained points need fibre tests. -/
theorem nonempty_iff_fibre (he : ∀ (u : G) (x : X), f (u +ᵥ x) = f x + m • u) :
    Nonempty X ↔ ∃ a ∈ s.reps, ∃ x : X, f x = a :=
  Descent.nonempty_iff_rep_fibre s.cover he

/-- An executable Boolean with the same dependent tester interface as `RankCover.run`. -/
def run (test : ∀ a ∈ s.reps, Bool) : Bool := RankCover.run s.reps test

theorem run_eq_true_iff (he : ∀ (u : G) (x : X), f (u +ᵥ x) = f x + m • u)
    (test : ∀ a ∈ s.reps, Bool)
    (spec : ∀ a (ha : a ∈ s.reps), test a ha = true ↔ ∃ x : X, f x = a) :
    s.run test = true ↔ Nonempty X := by
  rw [run, RankCover.run, decide_eq_true_eq, s.nonempty_iff_fibre he]
  simp only [Finset.mem_attach, true_and, spec, Subtype.exists]
  simp

end Transversal
end Plane.Representative
