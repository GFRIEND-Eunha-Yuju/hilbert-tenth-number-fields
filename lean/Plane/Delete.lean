import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-! Deletion of finitely many vertical fibres and finite unions of rational plane loci. -/
namespace Plane.Delete
open MvPolynomial
noncomputable section

/-- Rational affine points in the original coordinates, including singular points. -/
def points (f : MvPolynomial (Fin 2) ℚ) : Set (ℚ × ℚ) :=
  {p | MvPolynomial.eval ![p.1, p.2] f = 0}

/-- Substitute `Y ↦ c + (∏ s ∈ S, (X - s)) * Y`, keeping `X` fixed. -/
def cut (f : MvPolynomial (Fin 2) ℚ) (S : Finset ℚ) (c : ℚ) : MvPolynomial (Fin 2) ℚ :=
  bind₁ ![X 0, C c + (∏ s ∈ S, (X 0 - C s)) * X 1] f

/-- The multiplier on the fibre over `x`. -/
def weight (S : Finset ℚ) (x : ℚ) : ℚ := ∏ s ∈ S, (x - s)

theorem weight_eq_zero_iff (S : Finset ℚ) (x : ℚ) : weight S x = 0 ↔ x ∈ S := by
  simp [weight, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem eval_cut (f : MvPolynomial (Fin 2) ℚ) (S : Finset ℚ) (c x y : ℚ) :
    eval ![x, y] (cut f S c) = eval ![x, c + weight S x * y] f := by
  let g : Fin 2 → MvPolynomial (Fin 2) ℚ :=
    ![X 0, C c + (∏ s ∈ S, (X 0 - C s)) * X 1]
  have hg : (fun i ↦ eval ![x, y] (g i)) = ![x, c + weight S x * y] := by
    funext i
    fin_cases i <;> simp [g, weight, map_prod]
  calc
    _ = eval (fun i ↦ eval ![x, y] (g i)) f := eval₂Hom_bind₁ (RingHom.id ℚ) ![x, y] g f
    _ = _ := by rw [hg]

/-- Send a point on the substituted curve to the original coordinates. -/
def forward (S : Finset ℚ) (c : ℚ) (p : ℚ × ℚ) : ℚ × ℚ :=
  (p.1, c + weight S p.1 * p.2)

/-- Recover the new ordinate. This is an inverse only off the discarded fibres. -/
def backward (S : Finset ℚ) (c : ℚ) (p : ℚ × ℚ) : ℚ × ℚ :=
  (p.1, (p.2 - c) / weight S p.1)

theorem forward_backward (S : Finset ℚ) (c : ℚ) (p : ℚ × ℚ) (hp : p.1 ∉ S) :
    forward S c (backward S c p) = p := by
  have hn := (weight_eq_zero_iff S p.1).not.mpr hp
  simp only [forward, backward, mul_div_cancel₀ _ hn, add_sub_cancel]

theorem backward_forward (S : Finset ℚ) (c : ℚ) (p : ℚ × ℚ) (hp : p.1 ∉ S) :
    backward S c (forward S c p) = p := by
  have hn := (weight_eq_zero_iff S p.1).not.mpr hp
  simp only [forward, backward, add_sub_cancel_left, mul_div_cancel_left₀ _ hn]

theorem mem_cut_iff (f : MvPolynomial (Fin 2) ℚ) (S : Finset ℚ) (c : ℚ) (p : ℚ × ℚ) :
    p ∈ points (cut f S c) ↔ forward S c p ∈ points f := by
  simp only [points, Set.mem_ofPred_eq, eval_cut, forward]

theorem fst_notMem (f : MvPolynomial (Fin 2) ℚ) (S : Finset ℚ) (c : ℚ)
    (h : ∀ s ∈ S, eval ![s, c] f ≠ 0) {p : ℚ × ℚ} (hp : p ∈ points (cut f S c)) :
    p.1 ∉ S := by
  intro hs
  apply h p.1 hs
  change eval ![p.1, p.2] (cut f S c) = 0 at hp
  rwa [eval_cut, (weight_eq_zero_iff S p.1).mpr hs, zero_mul, add_zero] at hp

/-- Exact correspondence with the complement of the discarded fibres. -/
def cutEquiv (f : MvPolynomial (Fin 2) ℚ) (S : Finset ℚ) (c : ℚ)
    (h : ∀ s ∈ S, eval ![s, c] f ≠ 0) :
    ↥(points (cut f S c)) ≃ ↥{p ∈ points f | p.1 ∉ S} where
  toFun p := ⟨forward S c p.val, (mem_cut_iff f S c _).mp p.property,
    fst_notMem f S c h (p := p.val) p.property⟩
  invFun p := ⟨backward S c p.val, (mem_cut_iff f S c _).mpr (by
    rw [forward_backward S c _ p.property.2]
    exact p.property.1)⟩
  left_inv p := Subtype.ext (backward_forward S c p.val (fst_notMem f S c h p.property))
  right_inv p := Subtype.ext (forward_backward S c p.val p.property.2)

theorem cut_nonempty_iff (f : MvPolynomial (Fin 2) ℚ) (S : Finset ℚ) (c : ℚ)
    (h : ∀ s ∈ S, MvPolynomial.eval ![s, c] f ≠ 0) :
    (points (cut f S c)).Nonempty ↔ ∃ p ∈ points f, p.1 ∉ S := by
  let e := cutEquiv f S c h
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨_, (e ⟨p, hp⟩).property⟩
  · rintro ⟨p, hp, hs⟩
    exact ⟨_, (e.symm ⟨p, hp, hs⟩).property⟩

theorem cut_infinite_iff (f : MvPolynomial (Fin 2) ℚ) (S : Finset ℚ) (c : ℚ)
    (h : ∀ s ∈ S, eval ![s, c] f ≠ 0) :
    (points (cut f S c)).Infinite ↔ {p ∈ points f | p.1 ∉ S}.Infinite := by
  rw [← Set.infinite_coe_iff, ← Set.infinite_coe_iff]
  exact (cutEquiv f S c h).infinite_iff

theorem mem_prod_iff {ι : Type*} (t : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ)
    (p : ℚ × ℚ) : p ∈ points (∏ i ∈ t, f i) ↔ ∃ i ∈ t, p ∈ points (f i) := by
  simp only [points, Set.mem_ofPred_eq, map_prod, Finset.prod_eq_zero_iff]

theorem prod_nonempty_iff {ι : Type*} (t : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ) :
    (points (∏ i ∈ t, f i)).Nonempty ↔ ∃ i ∈ t, (points (f i)).Nonempty := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨i, hi, hpi⟩ := (mem_prod_iff t f p).mp hp
    exact ⟨i, hi, p, hpi⟩
  · rintro ⟨i, hi, p, hp⟩
    exact ⟨p, (mem_prod_iff t f p).mpr ⟨i, hi, hp⟩⟩

end
end Plane.Delete
