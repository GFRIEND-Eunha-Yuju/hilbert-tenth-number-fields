import Plane.Degree

/-! # Counting the vertical fibres used by the one-query polynomial

The singular table and the projected torsion table need not be disjoint. Projection and
passage to first coordinates may both identify points. We assume the geometric singularity
bound and the arithmetic torsion bound separately, never a bound on the deletion set itself.
-/
namespace Plane.BadCount
open MvPolynomial Plane.Delete

/-- The actual deletion set, formed only after restoring the affine singular points. -/
def abscissae (singular projected : Finset (ℚ × ℚ)) : Finset ℚ :=
  (singular ∪ projected).image Prod.fst

theorem mem_abscissae (singular projected : Finset (ℚ × ℚ)) (x : ℚ) :
    x ∈ abscissae singular projected ↔
      (∃ p ∈ singular, p.1 = x) ∨ ∃ p ∈ projected, p.1 = x := by
  rw [abscissae, Finset.image_union, Finset.mem_union, Finset.mem_image, Finset.mem_image]

/-- Neither the union nor its image is counted with multiplicities. -/
theorem card_abscissae_le (singular projected : Finset (ℚ × ℚ)) :
    (abscissae singular projected).card ≤ singular.card + projected.card :=
  Finset.card_image_le.trans (Finset.card_union_le singular projected)

/-- The additive singularity bound also gives `g ≤ choose (d - 1) 2`, without truncation.
The conclusion is the `hS` inequality in `Degree.totalDegree_prod_cut_le_of_genus`. -/
theorem card_abscissae_le_genus (singular projected : Finset (ℚ × ℚ)) (d g : ℕ)
    (hs : singular.card + g ≤ Nat.choose (d - 1) 2) (hp : projected.card ≤ 16 * g) :
    (abscissae singular projected).card ≤ Nat.choose (d - 1) 2 - g + 16 * g :=
  (card_abscissae_le singular projected).trans (Nat.add_le_add (Nat.le_sub_of_add_le hs) hp)

section Model
variable {X : Type*} [DecidableEq X]

/-- `B` is the torsion preimage upstairs and `E` is the complement of the smooth open.
As in `Smooth.Chart.fill`, the values of `push` on `E` are never used. -/
def project (B E : Finset X) (push : X → ℚ × ℚ) : Finset (ℚ × ℚ) :=
  (B \ E).image push

theorem mem_abscissae_project (singular : Finset (ℚ × ℚ)) (B E : Finset X)
    (push : X → ℚ × ℚ) (x : ℚ) :
    x ∈ abscissae singular (project B E push) ↔
      (∃ p ∈ singular, p.1 = x) ∨ ∃ q ∈ B, q ∉ E ∧ (push q).1 = x := by
  rw [abscissae, Finset.image_union, project, Finset.image_image]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Function.comp_apply, and_assoc]

theorem card_project_le (B E : Finset X) (push : X → ℚ × ℚ) :
    (project B E push).card ≤ B.card :=
  Finset.card_image_le.trans (Finset.card_le_card Finset.sdiff_subset)

/-- Genus zero contributes no torsion table. In genus one the bound of sixteen is for
all of `B`, not for each fibre separately. -/
theorem card_project_le_of_cases (B E : Finset X) (push : X → ℚ × ℚ) (g : ℕ)
    (hg : g ≤ 1) (h0 : g = 0 → B = ∅) (h1 : g = 1 → B.card ≤ 16) :
    (project B E push).card ≤ 16 * g := by
  refine (card_project_le B E push).trans ?_
  rcases Nat.eq_zero_or_pos g with h | h
  · simp [h0 h]
  · have he : g = 1 := Nat.le_antisymm hg h
    simpa only [he, Nat.mul_one] using h1 he

end Model

variable {ι : Type*}

/-- The intermediate sum retains the genus correction for each factor. The final
comparison uses the numerical lemma of `Plane.Degree` rather than a bound on `t.card`. -/
theorem sum_degree_abscissae_le (t : Finset ι) (d g : ι → ℕ)
    (singular projected : ι → Finset (ℚ × ℚ)) (D : ℕ)
    (hd : (∑ i ∈ t, d i) ≤ D) (hg : ∀ i ∈ t, g i ≤ 1)
    (hs : ∀ i ∈ t, (singular i).card + g i ≤ Nat.choose (d i - 1) 2)
    (hp : ∀ i ∈ t, (projected i).card ≤ 16 * g i) :
    (∑ i ∈ t, d i * ((abscissae (singular i) (projected i)).card + 1)) ≤
      D * (16 + Nat.choose (D - 1) 2) := by
  let k := fun i ↦ Nat.choose (d i - 1) 2 - g i + 16 * g i
  calc
    _ ≤ ∑ i ∈ t, d i * (k i + 1) := Finset.sum_le_sum fun i hi ↦
      Nat.mul_le_mul_left _ (Nat.succ_le_succ
        (card_abscissae_le_genus _ _ _ _ (hs i hi) (hp i hi)))
    _ ≤ _ := by
      refine Degree.sum_degree_card_le t d k D hd ?_
      intro i hi
      have hgi := hg i hi
      have hsi := hs i hi
      dsimp only [k]
      omega

/-- Downstairs interface: the two affine tables and a budget for the retained degrees. -/
theorem totalDegree_prod_cut_le_of_sum_le (t : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ)
    (singular projected : ι → Finset (ℚ × ℚ)) (c : ι → ℚ) (g : ι → ℕ) (D : ℕ)
    (hd : (∑ i ∈ t, (f i).totalDegree) ≤ D) (hg : ∀ i ∈ t, g i ≤ 1)
    (hs : ∀ i ∈ t, (singular i).card + g i ≤ Nat.choose ((f i).totalDegree - 1) 2)
    (hp : ∀ i ∈ t, (projected i).card ≤ 16 * g i) :
    (∏ i ∈ t, cut (f i) (abscissae (singular i) (projected i)) (c i)).totalDegree ≤
      D * (16 + Nat.choose (D - 1) 2) :=
  (Degree.totalDegree_prod_cut_le t f (fun i ↦ abscissae (singular i) (projected i)) c).trans
    (sum_degree_abscissae_le t (fun i ↦ (f i).totalDegree) g singular projected D hd hg hs hp)

/-- Upstairs interface: distinct factors may have different smooth point types. The product
of the retained factors divides the nonzero input. No degree budget or abscissa count is
assumed separately. -/
theorem totalDegree_prod_cut_le_of_model {X : ι → Type*} [∀ i, DecidableEq (X i)]
    (F : MvPolynomial (Fin 2) ℚ) (t : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ)
    (singular : ι → Finset (ℚ × ℚ)) (B E : ∀ i, Finset (X i)) (push : ∀ i, X i → ℚ × ℚ)
    (c : ι → ℚ) (g : ι → ℕ) (D : ℕ) (hF : F ≠ 0) (hD : F.totalDegree ≤ D)
    (hdiv : (∏ i ∈ t, f i) ∣ F) (hg : ∀ i ∈ t, g i ≤ 1)
    (hs : ∀ i ∈ t, (singular i).card + g i ≤ Nat.choose ((f i).totalDegree - 1) 2)
    (h0 : ∀ i ∈ t, g i = 0 → B i = ∅) (h1 : ∀ i ∈ t, g i = 1 → (B i).card ≤ 16) :
    (∏ i ∈ t, cut (f i) (abscissae (singular i) (project (B i) (E i) (push i))) (c i)).totalDegree ≤
      D * (16 + Nat.choose (D - 1) 2) := by
  let S := fun i ↦ abscissae (singular i) (project (B i) (E i) (push i))
  refine Degree.totalDegree_prod_cut_le_of_genus F t f S c g D hF hD hdiv hg ?_ ?_
  · exact fun i hi ↦ (Nat.le_add_left _ _).trans (hs i hi)
  · intro i hi
    exact card_abscissae_le_genus _ _ _ _ (hs i hi)
      (card_project_le_of_cases (B i) (E i) (push i) _ (hg i hi) (h0 i hi) (h1 i hi))

end Plane.BadCount
