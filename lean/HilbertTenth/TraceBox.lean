import HilbertTenth.FieldCoordinates
import HilbertTenth.TraceBounds
import HilbertTenth.TraceRecovery
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat

/-!
# Finite search from bounded integer traces

The input matrix is a table of rational numbers. No inversion, choice of basis or
real arithmetic is needed to enumerate the candidates. The inverse property is
used only to prove coverage for an element of a number field.
-/

namespace HilbertTenth.TraceBox

open FieldCoordinates (Coord)

variable {d : ℕ}

/-- Inclusive bound on the absolute value of the `i`-th scaled trace. -/
def radius (U : ℕ) (R : Fin d → ℕ) (i : Fin d) : ℕ := 2 * d * U * R i

/-- Enumerate all signed integer vectors with the prescribed coordinate bounds. -/
def traceVectors (U : ℕ) (R : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  -- Use the executable integer order for the interval construction.
  letI : Preorder ℤ := Int.instLinearOrder.toPreorder
  Fintype.piFinset fun i => Finset.Icc (-(radius U R i : ℤ)) (radius U R i : ℤ)

/-- Multiply by the supplied inverse matrix, then undo the common scale. -/
def reconstruct (M : Fin d → Fin d → ℚ) (c : ℕ) (t : Fin d → ℤ) : Coord d :=
  TraceRecovery.recover (c : ℚ) (Matrix.of M) (fun i => (t i : ℚ))

@[simp] theorem reconstruct_apply (M : Fin d → Fin d → ℚ) (c : ℕ) (t : Fin d → ℤ)
    (j : Fin d) : reconstruct M c t j = (c : ℚ)⁻¹ * ∑ i, M j i * (t i : ℚ) := rfl

/-- Distinct coordinate vectors obtained using one common denominator in `[1,U]`. -/
def candidates (U : ℕ) (R : Fin d → ℕ) (M : Fin d → Fin d → ℚ) : Finset (Coord d) :=
  ((Finset.Icc 1 U).product (traceVectors U R)).image fun p => reconstruct M p.1 p.2

variable {U c : ℕ} {R : Fin d → ℕ} {M : Fin d → Fin d → ℚ} {t : Fin d → ℤ} {q : Coord d}

@[simp] theorem mem_traceVectors :
    t ∈ traceVectors U R ↔ ∀ i, -(radius U R i : ℤ) ≤ t i ∧ t i ≤ (radius U R i : ℤ) := by
  simp only [traceVectors, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Each admissible pair gives a candidate, even if other pairs give the same vector. -/
theorem reconstruct_mem_candidates (M : Fin d → Fin d → ℚ) (hc : 1 ≤ c) (hcU : c ≤ U)
    (ht : ∀ i, -(radius U R i : ℤ) ≤ t i ∧ t i ≤ (radius U R i : ℤ)) :
    reconstruct M c t ∈ candidates U R M :=
  Finset.mem_image.mpr ⟨(c, t), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨hc, hcU⟩, mem_traceVectors.mpr ht⟩, rfl⟩

/-- Exact membership uses the same `c` and `t` for every output coordinate. -/
theorem mem_candidates_iff :
    q ∈ candidates U R M ↔ ∃ c : ℕ, 1 ≤ c ∧ c ≤ U ∧ ∃ t : Fin d → ℤ,
      (∀ i, -(radius U R i : ℤ) ≤ t i ∧ t i ≤ (radius U R i : ℤ)) ∧
      ∀ j, q j = (c : ℚ)⁻¹ * ∑ i, M j i * (t i : ℚ) := by
  constructor
  · intro h
    obtain ⟨⟨c, t⟩, hp, he⟩ := Finset.mem_image.mp h
    obtain ⟨hc, ht⟩ := Finset.mem_product.mp hp
    obtain ⟨hc, hcU⟩ := Finset.mem_Icc.mp hc
    exact ⟨c, hc, hcU, t, mem_traceVectors.mp ht, fun j => congrFun he.symm j⟩
  · rintro ⟨c, hc, hcU, t, ht, hq⟩
    have he : q = reconstruct M c t := funext hq
    rw [he]
    exact reconstruct_mem_candidates M hc hcU ht

/-- For an integral basis family and a bounded integral multiple of `a`,
the actual coordinates occur in the search. The integer traces need not be supplied. -/
theorem encode_mem_candidates {K : Type*} [Field K] [NumberField K]
    (b : Module.Basis (Fin d) ℚ K) (a : K)
    (hM : Matrix.of M * Algebra.traceMatrix ℚ b = 1) (hc : 1 ≤ c) (hcU : c ≤ U)
    (hca : IsIntegral ℤ ((c : K) * a)) (hb : ∀ i, IsIntegral ℤ (b i))
    (hU : ∀ σ : K →+* ℂ, ‖σ ((c : K) * a)‖ ≤ 2 * (U : ℝ))
    (hR : ∀ i (σ : K →+* ℂ), ‖σ (b i)‖ ≤ (R i : ℝ)) :
    FieldCoordinates.encode b a ∈ candidates U R M := by
  obtain ⟨t, htrace, ht⟩ := TraceBounds.exists_int_trace_bounds b
    (R := fun i => (R i : ℝ)) hca hb hU hR
  have hcn : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
  have he : reconstruct M c t = FieldCoordinates.encode b a := by
    apply TraceRecovery.recover_eq b a hcn hM (t := fun i => (t i : ℚ))
    simpa only [map_natCast] using htrace
  rw [← he]
  apply reconstruct_mem_candidates M hc hcU
  intro i
  have hi := ht i
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at hi
  apply abs_le.mp
  unfold radius
  exact_mod_cast hi

end HilbertTenth.TraceBox
