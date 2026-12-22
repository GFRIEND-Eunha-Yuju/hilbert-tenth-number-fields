import Plane.Avoid
import Plane.Box
import Plane.Reduction

/-! # Bounded executable choice of a common cut ordinate

The factors may have different sets of deleted abscissae. At most `∑ i ∈ t, |S i| * d i`
rational ordinates are forbidden, so the inclusive interval from zero to this sum suffices.
Roots are used only in proofs. The search tests rational values directly and stops on success.
-/

namespace Plane.Choice
open MvPolynomial Plane.Delete

/-- A bound on the sum of the two exponents of each term is a total degree bound. -/
theorem totalDegree_le_iff (f : MvPolynomial (Fin 2) ℚ) (d : ℕ) :
    f.totalDegree ≤ d ↔ ∀ m ∈ f.support, m 0 + m 1 ≤ d := by
  rw [totalDegree, Finset.sup_le_iff]
  refine forall_congr' fun m ↦ ?_
  rw [Finsupp.sum_fintype m (fun _ e ↦ e) (fun _ ↦ rfl), Fin.sum_univ_two]

/-- Evaluation of the first variable at a constant cannot increase total degree. -/
theorem natDegree_vertical_le (f : MvPolynomial (Fin 2) ℚ) (s : ℚ) :
    (Avoid.vertical f s).natDegree ≤ f.totalDegree := by
  let g : Fin 2 → Polynomial ℚ := ![Polynomial.C s, Polynomial.X]
  have hg : ∀ i, (g i).natDegree ≤ 1 := by
    intro i
    fin_cases i <;> simp [g]
  calc
    _ = (∑ m ∈ f.support, eval₂Hom Polynomial.C g (monomial m (f.coeff m))).natDegree := by
      rw [← map_sum, ← f.as_sum]
      rfl
    _ ≤ _ := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
      rw [eval₂Hom_monomial]
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add, Finsupp.prod]
      refine (Polynomial.natDegree_prod_le _ _).trans (le_trans ?_ (le_totalDegree hm))
      exact Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le.trans
        ((Nat.mul_le_mul_left (m i) (hg i)).trans_eq (Nat.mul_one _))

/-- Translate between the polynomial hypothesis and the witness used by `Plane.Avoid`. -/
theorem vertical_ne_zero_iff (f : MvPolynomial (Fin 2) ℚ) (s : ℚ) :
    Avoid.vertical f s ≠ 0 ↔ ∃ y : ℚ, eval ![s, y] f ≠ 0 := by
  constructor
  · intro hn
    obtain ⟨y, hy⟩ := (Polynomial.finite_setOf_isRoot hn).exists_notMem
    exact ⟨y, by rw [← Avoid.eval_vertical]; exact hy⟩
  · rintro ⟨y, hy⟩ he
    apply hy
    rw [← Avoid.eval_vertical, he, Polynomial.eval_zero]

/-- Scan in increasing order without allocating a list of all candidates. -/
private def scan (p : ℕ → Bool) (a : ℕ) : ℕ → Option ℕ
  | 0 => none
  | k + 1 => if p a then some a else scan p (a + 1) k

private theorem scan_sound {p : ℕ → Bool} {a k n : ℕ} (h : scan p a k = some n) :
    n < a + k ∧ p n = true := by
  induction k generalizing a with
  | zero => simp [scan] at h
  | succ k ih =>
    rw [scan] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨by omega, by assumption⟩
    · obtain ⟨hlt, hp⟩ := ih h
      exact ⟨by omega, hp⟩

private theorem scan_complete {p : ℕ → Bool} {a k n : ℕ} (ha : a ≤ n) (hk : n < a + k)
    (hn : p n = true) : (scan p a k).isSome = true := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    rw [scan]
    split
    · rfl
    · rename_i h
      have hne : a ≠ n := by rintro rfl; exact h hn
      exact ih (by omega) (by omega)

section Family
variable {ι : Type*} (t : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ)
  (S : ι → Finset ℚ) (d : ι → ℕ)

/-- Inclusive upper endpoint, not the number of tests. -/
def bound : ℕ := ∑ i ∈ t, (S i).card * d i

theorem bound_common (A : Finset ℚ) :
    bound t (fun _ ↦ A) d = A.card * ∑ i ∈ t, d i := (Finset.mul_sum _ _ _).symm

/-- One candidate must pass every factor and every selected abscissa for that factor. -/
def search : Option ℕ :=
  scan (fun n ↦ decide (∀ i ∈ t, ∀ s ∈ S i, Box.evalSparse (f i) s (n : ℚ) ≠ 0)) 0
    (bound t S d + 1)

/-- A reported value is valid even if the supplied degree bounds are too small. -/
theorem search_sound {n : ℕ} (he : search t f S d = some n) :
    n ≤ bound t S d ∧ ∀ i ∈ t, ∀ s ∈ S i, eval ![s, (n : ℚ)] (f i) ≠ 0 := by
  unfold search at he
  obtain ⟨hlt, hp⟩ := scan_sound he
  exact ⟨by omega, of_decide_eq_true hp⟩

variable (hn : ∀ i ∈ t, ∀ s ∈ S i, Avoid.vertical (f i) s ≠ 0)
  (hd : ∀ i ∈ t, (f i).totalDegree ≤ d i)
include hn hd

/-- Count distinct forbidden rational ordinates, then embed the natural candidates in `ℚ`. -/
theorem exists_in_range :
    ∃ n : ℕ, n ≤ bound t S d ∧ ∀ i ∈ t, ∀ s ∈ S i, eval ![s, (n : ℚ)] (f i) ≠ 0 := by
  let roots := fun i s ↦ (Avoid.vertical (f i) s).roots.toFinset
  let bad := t.biUnion fun i ↦ (S i).biUnion (roots i)
  have hcard : bad.card ≤ bound t S d := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i hi ↦ ?_)
    refine Finset.card_biUnion_le_card_mul _ _ _ fun s _ ↦ ?_
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      ((natDegree_vertical_le (f i) s).trans (hd i hi)))
  have hlt : bad.card < ((Finset.range (bound t S d + 1)).image (Nat.cast : ℕ → ℚ)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le hcard
  obtain ⟨q, hq, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨n, hmem, rfl⟩ := Finset.mem_image.mp hq
  refine ⟨n, Nat.le_of_lt_succ (Finset.mem_range.mp hmem), ?_⟩
  intro i hi s hs hz
  apply hgood
  refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨s, hs, ?_⟩⟩
  apply Multiset.mem_toFinset.mpr
  rw [Polynomial.mem_roots (hn i hi s hs), Polynomial.IsRoot.def, Avoid.eval_vertical]
  exact hz

theorem search_isSome : (search t f S d).isSome = true := by
  obtain ⟨n, hle, hgood⟩ := exists_in_range t f S d hn hd
  unfold search
  exact scan_complete (n := n) (Nat.zero_le n) (by omega) (decide_eq_true hgood)

/-- Total executable selector on certified input. The proofs are erased, with no fallback. -/
def selectNat : ℕ := (search t f S d).get (search_isSome t f S d hn hd)

theorem select_spec :
    selectNat t f S d hn hd ≤ bound t S d ∧
      ∀ i ∈ t, ∀ s ∈ S i, eval ![s, (selectNat t f S d hn hd : ℚ)] (f i) ≠ 0 :=
  search_sound t f S d (Option.some_get (search_isSome t f S d hn hd)).symm

/-- The selector supplies both finiteness of the removed fibres and avoidance. Coverage and
    the description of the original locus remain separate inputs to the reduction. -/
theorem one_query (F : MvPolynomial (Fin 2) ℚ) (K : Set (ℚ × ℚ)) (hK : K.Finite)
    (hZ : points F = K ∪ ⋃ i ∈ t, points (f i))
    (hcover : ∀ i ∈ t, (points (f i)).Finite → ∀ p ∈ points (f i), p.1 ∈ S i) :
    let c : ℚ := selectNat t f S d hn hd
    let G := ∏ i ∈ t, cut (f i) (S i) c
    ((points F).Infinite ↔ (points G).Nonempty) ∧
      ((points G).Nonempty ↔ (points G).Infinite) ∧ (points G = ∅ ∨ (points G).Infinite) := by
  let c : ℚ := selectNat t f S d hn hd
  have ha := (select_spec t f S d hn hd).2
  exact Reduction.one_query F K t f S (fun _ ↦ c) hK hZ
    (fun i hi ↦ Avoid.finite_removed _ _ fun s hs ↦ ⟨c, ha i hi s hs⟩) hcover ha

end Family

/-- Single-polynomial entry point; by default compute the degree from its support. -/
def searchOne (f : MvPolynomial (Fin 2) ℚ) (S : Finset ℚ) (d : ℕ := f.totalDegree) : Option ℕ :=
  search {()} (fun _ ↦ f) (fun _ ↦ S) (fun _ ↦ d)

/-- A successful singleton search gives the exact nonemptiness equivalence for `Delete.cut`. -/
theorem searchOne_success (f : MvPolynomial (Fin 2) ℚ) (S : Finset ℚ) (d : ℕ)
    (hn : ∀ s ∈ S, Avoid.vertical f s ≠ 0) (hd : f.totalDegree ≤ d) :
    ∃ n : ℕ, searchOne f S d = some n ∧ n ≤ S.card * d ∧
      (∀ s ∈ S, eval ![s, (n : ℚ)] f ≠ 0) ∧ {p ∈ points f | p.1 ∈ S}.Finite ∧
      ((points (cut f S n)).Nonempty ↔ ∃ p ∈ points f, p.1 ∉ S) := by
  have he := search_isSome {()} (fun _ ↦ f) (fun _ ↦ S) (fun _ ↦ d)
    (fun _ _ ↦ hn) (fun _ _ ↦ hd)
  obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨hle, ha⟩ := search_sound _ _ _ _ hn'
  have hc := ha () (Finset.mem_singleton_self _)
  exact ⟨n, hn', by simpa only [bound, Finset.sum_singleton] using hle, hc,
    Avoid.finite_removed f S (fun s hs ↦ ⟨n, hc s hs⟩), cut_nonempty_iff f S n hc⟩

end Plane.Choice
