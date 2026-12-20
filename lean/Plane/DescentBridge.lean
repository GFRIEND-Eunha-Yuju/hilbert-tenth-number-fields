import Plane.Representative

/-! # Finite division tests, stable representative tables and torsor fibres

A bounded attempt distinguishes an unfinished table from a negative answer. Its threshold
is the *first* stopping time of the streaming algorithm, not an extra input. In a torsor
at most one representative can work, and its fibre is a translate of the m-torsion.
The representatives themselves need not be torsion points.
-/

namespace Plane.DescentBridge

open Representative

variable {G X : Type*} [AddCommGroup G] {m target : ℕ}
  {same : G → G → Bool} {stream : ℕ → G} {f : X → G}

section Tables
variable [DecidableEq G]

/-- One finite search suffices to test whether two entries have the same class. -/
def sameByDivision (m : ℕ) (D : G → Finset G) (a b : G) : Bool :=
  decide (∃ u ∈ D (a - b), m • u = a - b)

/-- The finite lists may contain spurious points. Only one witness per soluble input
is required, not a complete enumeration of the kernel or a canonical division point. -/
theorem sameByDivision_correct {D : G → Finset G}
    (hd : ∀ y, (∃ u : G, m • u = y) → ∃ u ∈ D y, m • u = y) :
    Correct m (sameByDivision m D) := by
  intro a b
  rw [sameByDivision, decide_eq_true_eq]
  constructor
  · rintro ⟨u, _, hu⟩
    exact ⟨u, by rw [hu, add_comm, sub_add_cancel]⟩
  · rintro ⟨u, hu⟩
    exact hd _ ⟨u, by rw [hu, add_comm b, add_sub_cancel_right]⟩

variable (s : Transversal m same stream target)

/-- Not just stationary cardinality: all later scans return the very same points. -/
theorem scan_stable (hs : Correct m same) {n : ℕ} (hn : s.steps ≤ n) :
    scan same stream n = s.reps := by
  induction n, hn using Nat.le_induction with
  | base => exact s.state.symm
  | succ n _ ih =>
    obtain ⟨a, ha, hu⟩ := s.cover (stream n)
    rw [scan, ih, step, ite_eq_left (show ∃ b ∈ s.reps, same (stream n) b = true from
      ⟨a, ha, (hs _ _).mpr hu⟩)]

/-- A budget counts input entries. `none` means unfinished, never insoluble. -/
def probe (same : G → G → Bool) (stream : ℕ → G) (target fuel : ℕ)
    (f : X → G) (C : G → Finset X) : Option Bool :=
  let R := scan same stream fuel
  if R.card = target then some (RankCover.runCandidates R f (fun a _ ↦ C a)) else none

include s in
/-- The bounded and unbounded procedures agree exactly at and after the first hit. -/
theorem probe_eq (hs : Correct m same) (n : ℕ) (f : X → G) (C : G → Finset X) :
    probe same stream target n f C =
      if s.steps ≤ n then some (RankCover.runCandidates s.reps f (fun a _ ↦ C a)) else none := by
  unfold probe
  by_cases hn : s.steps ≤ n
  · rw [scan_stable s hs hn]
    simp only [s.size, ite_eq_left hn, ite_true]
  · simp only [ite_eq_right hn, ite_eq_right (s.first n (Nat.lt_of_not_ge hn))]

variable [AddAction G X]

/-- A candidate set need only contain a witness when the corresponding fibre is soluble.
The lists are required to work solely at the representatives that survive the scan. -/
theorem candidates_iff (he : ∀ (u : G) (x : X), f (u +ᵥ x) = f x + m • u)
    {C : G → Finset X}
    (hc : ∀ a ∈ s.reps, (∃ x, f x = a) → ∃ x ∈ C a, f x = a) :
    RankCover.runCandidates s.reps f (fun a _ ↦ C a) = true ↔ Nonempty X := by
  apply s.run_eq_true_iff he (fun a _ ↦ decide (∃ x ∈ C a, f x = a))
  intro a ha
  rw [decide_eq_true_eq]
  exact ⟨fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩, hc a ha⟩

/-- Exact specification for both Boolean answers at every finite budget. -/
theorem probe_some_iff (hs : Correct m same)
    (he : ∀ (u : G) (x : X), f (u +ᵥ x) = f x + m • u) {C : G → Finset X}
    (hc : ∀ a ∈ s.reps, (∃ x, f x = a) → ∃ x ∈ C a, f x = a) (n : ℕ) (b : Bool) :
    probe same stream target n f C = some b ↔ s.steps ≤ n ∧ (b = true ↔ Nonempty X) := by
  rw [probe_eq s hs]
  split
  · rename_i hn
    rw [← candidates_iff s he hc, Option.some.injEq, and_iff_right hn]
    cases b <;> cases RankCover.runCandidates s.reps f (fun a _ ↦ C a) <;> simp
  · rename_i hn
    simp [hn]

/-- Total procedure from rank, torsion count, a stream, and two finite candidate producers.
No Boolean oracle, target index, representative table or stopping bound is an input. -/
def solve [AddGroup.FG G] (m r t : ℕ) (stream : ℕ → G) (D : G → Finset G)
    (f : X → G) (C : G → Finset X) (hm : 0 < m) (hr : r = Module.finrank ℤ G)
    (ht : t = Nat.card (RankCover.killed G m)) (hex : Function.Surjective stream)
    (hd : ∀ y, (∃ u : G, m • u = y) → ∃ u ∈ D y, m • u = y)
    (he : ∀ (u : G) (x : X), f (u +ᵥ x) = f x + m • u)
    (hc : ∀ a, (∃ x, f x = a) → ∃ x ∈ C a, f x = a) :
    {b : Bool // b = true ↔ Nonempty X} :=
  let table := fromRank (sameByDivision m D) stream m r t (sameByDivision_correct hd) hex hm hr ht
  ⟨RankCover.runCandidates table.reps f (fun a _ ↦ C a),
    candidates_iff table he (fun a _ ↦ hc a)⟩

end Tables

section Fibres
variable [AddAction G X]

/-- No base point is assumed. Transitivity forces all images into one class if inhabited. -/
theorem unique_fibre_iff [DecidableEq G] (s : Transversal m same stream target)
    (he : ∀ (u : G) (x : X), f (u +ᵥ x) = f x + m • u)
    (ho : ∀ x : X, Function.Surjective fun u : G ↦ u +ᵥ x) :
    Nonempty X ↔ ∃! a : G, a ∈ s.reps ∧ ∃ x, f x = a := by
  rw [Descent.nonempty_iff_rep_fibre s.cover he]
  constructor
  · rintro ⟨a, ha, x, hx⟩
    refine ⟨a, ⟨ha, x, hx⟩, ?_⟩
    rintro b ⟨hb, y, hy⟩
    obtain ⟨u, rfl⟩ := ho x y
    exact by_contra fun h ↦ s.separated b hb a ha h
      ⟨u, hy.symm.trans ((he u x).trans (by rw [hx]))⟩
  · rintro ⟨a, ⟨ha, hex⟩, _⟩
    exact ⟨a, ha, hex⟩

/-- Translation by a point in the fibre identifies it with `G[m]`. Used only for proofs. -/
theorem fibre_equiv (he : ∀ (u : G) (x : X), f (u +ᵥ x) = f x + m • u)
    (ho : ∀ x : X, Function.Bijective fun u : G ↦ u +ᵥ x)
    {a : G} {x : X} (hx : f x = a) :
    Nonempty (↥(RankCover.killed G m) ≃ {y : X // f y = a}) := by
  refine ⟨Equiv.subtypeEquiv (p := fun u ↦ u ∈ RankCover.killed G m)
    (q := fun y ↦ f y = a) (Equiv.ofBijective _ (ho x)) ?_⟩
  intro u
  change m • u = 0 ↔ f (u +ᵥ x) = a
  rw [he, hx, add_eq_left]

/-- For finitely generated `G` and positive `m`, every rational fibre is finite.
Its exact size is zero or the cardinality of `G[m]`, not of the whole torsion group. -/
theorem finite_fibre [AddGroup.FG G] (hm : 0 < m)
    (he : ∀ (u : G) (x : X), f (u +ᵥ x) = f x + m • u)
    (ho : ∀ x : X, Function.Bijective fun u : G ↦ u +ᵥ x) (a : G) :
    Finite {y : X // f y = a} ∧
      (Nat.card {y : X // f y = a} = 0 ∨
       Nat.card {y : X // f y = a} = Nat.card (RankCover.killed G m)) := by
  by_cases h : ∃ x, f x = a
  · obtain ⟨x, hx⟩ := h
    obtain ⟨e⟩ := fibre_equiv he ho hx
    have hpos := (AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg G hm.ne').index_ne_zero
    rw [RankCover.index_eq G hm] at hpos
    let : Finite (RankCover.killed G m) := Nat.finite_of_card_ne_zero
      (fun hzero ↦ hpos (by rw [hzero, Nat.mul_zero]))
    exact ⟨Finite.of_equiv _ e, Or.inr (Nat.card_congr e.symm)⟩
  · let : IsEmpty {y : X // f y = a} := ⟨fun y ↦ h ⟨y.val, y.property⟩⟩
    exact ⟨inferInstance, Or.inl (by simp)⟩

end Fibres
end Plane.DescentBridge
