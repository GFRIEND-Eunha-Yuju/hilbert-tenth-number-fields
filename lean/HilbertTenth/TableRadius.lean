import HilbertTenth.FieldCoordinates
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Floor

/-!
# Archimedean bounds from a rational multiplication table

For multiplication by `b i`, row `j` gives the coordinates of `b i * b j`.
Only the rational table is needed at runtime. A largest embedded basis element
is used in the proof, not in the computation of the bound.
-/

namespace HilbertTenth.TableRadius

open FieldCoordinates (MulTable TableSpec decode_eq_sum)

variable {d : ℕ}

/-- Sum of absolute values in one row, before rounding. -/
def rowSum (t : MulTable d) (i j : Fin d) : ℚ := ∑ k, |t i j k|

/-- Uniform natural bound for the images of `b i` under all complex embeddings. -/
def radius (t : MulTable d) (i : Fin d) : ℕ :=
  Finset.univ.sup fun j => ⌈rowSum t i j⌉₊

theorem rowSum_le_radius (t : MulTable d) (i j : Fin d) :
    rowSum t i j ≤ (radius t i : ℚ) := by
  refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
  exact Finset.le_sup (f := fun k => ⌈rowSum t i k⌉₊) (Finset.mem_univ j)

variable {K : Type*} [Field K] [Algebra ℚ K]
  {b : Module.Basis (Fin d) ℚ K} {t : MulTable d}

/-- A row indexed by a largest embedded basis element already suffices. -/
theorem norm_basis_le_rowSum (ht : TableSpec b t) (i j : Fin d) (σ : K →+* ℂ)
    (hj : ∀ k, ‖σ (b k)‖ ≤ ‖σ (b j)‖) : ‖σ (b i)‖ ≤ (rowSum t i j : ℝ) := by
  have hpos : 0 < ‖σ (b j)‖ :=
    norm_pos_iff.mpr (fun h => b.ne_zero j (σ.injective (h.trans (map_zero σ).symm)))
  have hcomp : σ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := Subsingleton.elim _ _
  have hq (q : ℚ) : σ (algebraMap ℚ K q) = (q : ℂ) := DFunLike.congr_fun hcomp q
  have he : σ (b i) * σ (b j) = ∑ k, (t i j k : ℂ) * σ (b k) := by
    rw [← map_mul, ← ht i j, decode_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, hq]
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  rw [← norm_mul, he]
  calc
    _ ≤ ∑ k, |(t i j k : ℝ)| * ‖σ (b j)‖ := by
      apply norm_sum_le_of_le
      intro k _
      rw [norm_mul, Complex.norm_ratCast]
      exact mul_le_mul_of_nonneg_left (hj k) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, rowSum, Rat.cast_sum]; simp only [Rat.cast_abs]

/-- Supplies `hR` for `TraceBox.encode_mem_candidates` with `R := radius t`.
The bound itself works for any rational basis, without an integrality hypothesis. -/
theorem norm_basis_le_radius (ht : TableSpec b t) (i : Fin d) (σ : K →+* ℂ) :
    ‖σ (b i)‖ ≤ (radius t i : ℝ) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun k => ‖σ (b k)‖)
    ⟨i, Finset.mem_univ i⟩
  refine (norm_basis_le_rowSum ht i j σ (fun k => hj k (Finset.mem_univ k))).trans ?_
  exact_mod_cast rowSum_le_radius t i j

end HilbertTenth.TableRadius
