import HilbertTenth.HeightPolynomial
import HilbertTenth.TraceList
import HilbertTenth.CoordinateGrid

/-!
# From an actual height bound to rational search coordinates

The integral numerator and its archimedean bound come from the **same** positive
integer denominator. `box` takes only finite data; the number field, embeddings,
and all real comparisons occur exclusively in the correctness proof. It is a
superset of the height ball, not an exact test for membership in that ball.
-/

namespace HilbertTenth.BoundedCoordinates

open FieldCoordinates (Coord encode)
variable {d : ℕ}

/-- Enumerate rational vectors using integer arithmetic and a rational matrix. -/
def box (L : ℕ) (R : Fin d → ℕ) (M : Fin d → Fin d → ℚ) : List (Coord d) :=
  TraceList.candidates (3 ^ L) R M

theorem nodup (L : ℕ) (R : Fin d → ℕ) (M : Fin d → Fin d → ℚ) :
    (box L R M).Nodup := TraceList.nodup_candidates _ _ _

variable {K : Type*} [Field K] [NumberField K]
  (b : Module.Basis (Fin d) ℚ K) {R : Fin d → ℕ} {M : Fin d → Fin d → ℚ}
  (hb : ∀ i, IsIntegral ℤ (b i))
  (hR : ∀ i (σ : K →+* ℂ), ‖σ (b i)‖ ≤ (R i : ℝ))
  (hM : Matrix.of M * Algebra.traceMatrix ℚ b = 1)

/-- Relative logarithmic height bound on both original field coordinates. -/
def Bounded (S : Set (K × K)) (L : ℕ) : Prop :=
  ∀ p ∈ S, max (Height.logHeight₁ p.1) (Height.logHeight₁ p.2) ≤ (L : ℝ)

include hb hR hM

theorem mem {a : K} {L : ℕ} (ha : Height.logHeight₁ a ≤ (L : ℝ)) :
    encode b a ∈ box L R M := by
  obtain ⟨c, hc, hcU, hca, hU⟩ := HeightPolynomial.exists_bounded_denominator ha
  apply TraceList.mem_candidates.mpr
  refine TraceBox.encode_mem_candidates b a hM hc hcU hca hb ?_ hR
  intro σ
  exact (hU σ).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))

theorem cover {S : Set (K × K)} {L : ℕ} (h : Bounded S L) :
    S ⊆ CoordinateGrid.grid b (box L R M) := by
  intro p hp
  obtain ⟨hx, hy⟩ := max_le_iff.mp (h p hp)
  exact ⟨mem b hb hR hM hx, mem b hb hR hM hy⟩

end HilbertTenth.BoundedCoordinates
