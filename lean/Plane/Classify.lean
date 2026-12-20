import Plane.Height
import Plane.Delete
import Mathlib.Data.Finset.Sort

/-! # Certified aggregation of rational affine loci

`none` denotes an infinite locus, not failure. `some ∅` is empty. The executable inputs
are the exceptional points, the finite list of branch labels, and a solver on labels.
Only listed labels need certificates. Neither disjointness nor distinct labels are required.
No procedure for finding the decomposition or the arithmetic certificates is assumed here.
-/

namespace Plane.Classify

abbrev Point := ℚ × ℚ
abbrev Answer := Option (Finset Point)

/-- Specification for a branch, or for the result of merging branches. -/
def Correct (Z : Set Point) : Answer → Prop
  | none => Z.Infinite
  | some s => (s : Set Point) = Z

/-- Raw finite lists may have repeated entries. -/
def fromList (xs : List Point) : Answer := some xs.toFinset

theorem fromList_correct {P : Set Point} {xs : List Point}
    (h : ∀ p, p ∈ xs ↔ p ∈ P) : Correct P (fromList xs) := by
  change (↑xs.toFinset : Set Point) = P
  ext p
  simpa using h p

/-- The alternative input certificate is a proof of infinitude, not mere nonemptiness. -/
theorem infinite_correct {P : Set Point} (h : P.Infinite) : Correct P none := h

/-- Finite unions remove overlaps. An infinite left branch short-circuits the recursion. -/
def collect {ι : Type*} (solve : ι → Answer) (extra : Finset Point) : List ι → Answer
  | [] => some extra
  | i :: is => match solve i with
    | none => none
    | some s => collect solve (s ∪ extra) is

variable {ι : Type*}

/-- Exact semantic union, with no decidability requirement on branch loci. -/
def locus (P : ι → Set Point) (extra : Finset Point) (ids : List ι) : Set Point :=
  {p | p ∈ extra ∨ ∃ i ∈ ids, p ∈ P i}

theorem collect_correct (P : ι → Set Point) (solve : ι → Answer)
    (extra : Finset Point) (ids : List ι)
    (local_ok : ∀ i ∈ ids, Correct (P i) (solve i)) :
    Correct (locus P extra ids) (collect solve extra ids) := by
  induction ids generalizing extra with
  | nil =>
    change (↑extra : Set Point) = locus P extra []
    ext p
    simp [locus]
  | cons i is ih =>
    have hi := local_ok i List.mem_cons_self
    rw [collect]
    cases he : solve i with
    | none =>
      rw [he] at hi
      change (P i).Infinite at hi
      exact hi.mono (fun p hp => Or.inr ⟨i, List.mem_cons_self, hp⟩)
    | some s =>
      rw [he] at hi
      change (s : Set Point) = P i at hi
      have hset : locus P extra (i :: is) = locus P (s ∪ extra) is := by
        ext p
        simp only [locus, Set.mem_ofPred_eq, List.mem_cons, Finset.mem_union]
        constructor
        · rintro (h | ⟨j, hj | hj, hp⟩)
          · exact Or.inl (Or.inr h)
          · subst j; exact Or.inl (Or.inl (show p ∈ (s : Set Point) from hi.symm ▸ hp))
          · exact Or.inr ⟨j, hj, hp⟩
        · rintro ((h | h) | ⟨j, hj, hp⟩)
          · exact Or.inr ⟨i, Or.inl rfl, hi ▸ (show p ∈ (s : Set Point) from h)⟩
          · exact Or.inl h
          · exact Or.inr ⟨j, Or.inr hj, hp⟩
      rw [hset]
      exact ih _ (fun j hj => local_ok j (List.mem_cons_of_mem _ hj))

/-- Certificate-bearing interface: all computational inputs remain explicit. -/
def classify (Z : Set Point) (P : ι → Set Point) (solve : ι → Answer)
    (extra : List Point) (ids : List ι)
    (cover : ∀ p, p ∈ Z ↔ p ∈ extra ∨ ∃ i ∈ ids, p ∈ P i)
    (local_ok : ∀ i ∈ ids, Correct (P i) (solve i)) : {r : Answer // Correct Z r} := by
  refine ⟨collect solve extra.toFinset ids, ?_⟩
  have h : Z = locus P extra.toFinset ids := by
    ext p
    simpa only [locus, Set.mem_ofPred_eq, List.mem_toFinset] using cover p
  rw [h]
  exact collect_correct P solve _ ids local_ok

/-- Specialization to the original affine zero set; `F` is a specification parameter. -/
def classifyPoints (F : MvPolynomial (Fin 2) ℚ) (P : ι → Set Point) (solve : ι → Answer)
    (extra : List Point) (ids : List ι)
    (cover : ∀ p, p ∈ Delete.points F ↔ p ∈ extra ∨ ∃ i ∈ ids, p ∈ P i)
    (local_ok : ∀ i ∈ ids, Correct (P i) (solve i)) :
    {r : Answer // Correct (Delete.points F) r} :=
  classify (Delete.points F) P solve extra ids cover local_ok

/-- A label paired with its own certified data. No solver on unlisted labels is needed. -/
abbrev Entry (P : ι → Set Point) := Σ i : ι, {r : Answer // Correct (P i) r}

/-- Accept a finite list of individually certified branches, including mixed kinds. -/
def run {P : ι → Set Point} (Z : Set Point) (extra : List Point) (bs : List (Entry P))
    (cover : ∀ p, p ∈ Z ↔ p ∈ extra ∨ ∃ b ∈ bs, p ∈ P b.1) :
    {r : Answer // Correct Z r} :=
  classify Z (fun b : Entry P => P b.1) (fun b => b.2.val) extra bs cover
    (fun b _ => b.2.property)

/-- Uniform version for an arbitrary input type. All data-producing maps are parameters;
the proof of coverage cannot supply any of the computational data. -/
def runFamily {Input : Type*} (Z : Input → Set Point) (P : Input → ι → Set Point)
    (extra : Input → List Point) (branches : ∀ f, List (Entry (P f)))
    (cover : ∀ f p, p ∈ Z f ↔ p ∈ extra f ∨ ∃ b ∈ branches f, p ∈ P f b.1)
    (f : Input) : {r : Answer // Correct (Z f) r} :=
  run (Z f) (extra f) (branches f) (cover f)

variable {Z : Set Point} {r : Answer}

theorem Correct.none_iff (h : Correct Z r) : r = none ↔ Z.Infinite := by
  cases r with
  | none => exact iff_of_true rfl h
  | some s =>
    change (s : Set Point) = Z at h
    subst Z
    exact iff_of_false (by simp) s.finite_toSet.not_infinite

theorem Correct.some_iff (h : Correct Z r) (s : Finset Point) :
    r = some s ↔ (s : Set Point) = Z := by
  cases r with
  | none =>
    change Z.Infinite at h
    exact iff_of_false (by simp) (fun he => h (he ▸ s.finite_toSet))
  | some t =>
    change (t : Set Point) = Z at h
    subst Z
    simp [eq_comm]

theorem Correct.finite_iff (h : Correct Z r) : Z.Finite ↔ ∃ s, r = some s := by
  rw [← Set.not_infinite, ← h.none_iff]
  cases r <;> simp

/-- A boolean test with the infinite case treated as nonempty. -/
def isEmpty (r : Answer) : Bool := decide (r = some ∅)

theorem Correct.empty_iff (h : Correct Z r) : isEmpty r = true ↔ Z = ∅ := by
  rw [isEmpty, decide_eq_true_eq, h.some_iff, Finset.coe_empty, eq_comm]

theorem Correct.nonempty_iff (h : Correct Z r) : isEmpty r = false ↔ Z.Nonempty := by
  rw [← Bool.not_eq_true, h.empty_iff, Set.nonempty_iff_ne_empty]

/-- A constructive decision procedure relative to the certified data. -/
def decideNonempty (a : {r : Answer // Correct Z r}) : Decidable Z.Nonempty :=
  decidable_of_iff (isEmpty a.val = false) a.property.nonempty_iff

/-- Use an actual computable ordering, not `Finset.toList` or a choice of enumeration. -/
def listing (s : Finset Point) : List Point :=
  ((s.map toLex.toEmbedding).sort (· ≤ ·)).map ofLex

theorem listing_nodup (s : Finset Point) : (listing s).Nodup :=
  (Finset.sort_nodup _ _).map ofLex.injective

theorem mem_listing (s : Finset Point) (p : Point) : p ∈ listing s ↔ p ∈ s := by
  simp [listing, Finset.mem_sort]

/-- `none` = infinite; `some []` = empty; otherwise a complete, duplicate-free list. -/
def enumerate (r : Answer) : Option (List Point) := r.map listing

theorem Correct.enumerate_spec (h : Correct Z r) :
    match enumerate r with
    | none => Z.Infinite
    | some xs => xs.Nodup ∧ ∀ p, p ∈ xs ↔ p ∈ Z := by
  cases r with
  | none => exact h
  | some s =>
    change (s : Set Point) = Z at h
    subst Z
    exact ⟨listing_nodup s, mem_listing s⟩

/-- Filter the executable height box by a supplied exact branch test. -/
def bounded (A B M : ℕ) (test : Point → Bool) : Answer :=
  some ((Height.box (Height.bound A B M)).filter (fun p => test p = true))

theorem bounded_correct {A B M : ℕ} {test : Point → Bool} (hM : 0 < M)
    (htest : ∀ p, test p = true ↔ p ∈ Z)
    (height : ∀ p ∈ Z, max (Height.logHeight p.1) (Height.logHeight p.2) ≤
      (A : ℝ) * (1 + Real.log M) + B) : Correct Z (bounded A B M test) := by
  change (↑((Height.box (Height.bound A B M)).filter (fun p => test p = true)) : Set Point) = Z
  ext p
  rw [Finset.mem_coe, Finset.mem_filter, htest]
  exact ⟨And.right, fun hp => ⟨Height.mem_box_of_max_logHeight_le hM (height p hp), hp⟩⟩

end Plane.Classify
