import HilbertTenth.FieldCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Rational multiplication tables from a power basis

The input `c` is in ascending degree order, with `α^d = ∑ i, cᵢ α^i`.
For a monic polynomial `X^d + ∑ i, aᵢ X^i`, pass `-a` to `table`.
Only the proofs use the field and its basis. The executable recurrence shifts the
coordinates and reduces just the top term, without polynomial division.
-/

namespace HilbertTenth.PowerTable

open FieldCoordinates (Coord MulTable TableSpec decode decode_eq_sum)

variable {d : ℕ}

/-- Constant coefficient one, including when the basis consists only of `1`. -/
def one (d : ℕ) : Coord d := fun i ↦ if i.val = 0 then 1 else 0

/-- Multiply by the generator: shift up one place and replace the overflow by `c`. -/
def mulAlpha : {d : ℕ} → Coord d → Coord d → Coord d
  | 0, _, _ => 0
  | n + 1, c, x =>
    (Fin.cons 0 (fun i : Fin n ↦ x i.castSucc) : Coord (n + 1)) + x (Fin.last n) • c

private def coords (v : Vector ℚ d) : Coord d := fun i ↦ v[i.val]

private theorem coords_ofFn (x : Coord d) : coords (Vector.ofFn x) = x := by
  funext i
  simp [coords]

/-- Store each successive power as a dense vector so that later steps reuse its entries. -/
private def powers (c : Coord d) : (n : ℕ) → Vector (Vector ℚ d) (n + 1)
  | 0 => #v[Vector.ofFn (one d)]
  | n + 1 =>
    let p := powers c n
    p.push (Vector.ofFn (mulAlpha c (coords p[n])))

/-- Products with the same exponent sum share one row of the power cache. -/
def table (c : Coord d) : MulTable d :=
  let p := powers c (d + d - 2)
  fun i j ↦ coords p[i.val + j.val]

variable {K : Type*} [Field K] [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K)
  {α : K} (hb : ∀ i : Fin d, b i = α ^ i.val)

include hb

theorem decode_one : decode b (one d) = 1 := by
  cases d with
  | zero =>
    obtain ⟨i⟩ := b.index_nonempty
    exact Fin.elim0 i
  | succ n =>
    rw [decode_eq_sum, Fin.sum_univ_succ]
    simp [one, hb]

theorem decode_eq_power_sum (x : Coord d) :
    decode b x = ∑ i : Fin d, (x i : K) * α ^ i.val := by
  have hcast (q : ℚ) : algebraMap ℚ K q = (q : K) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) q
  simp only [decode_eq_sum, Algebra.smul_def, hcast, hb]

section Relation

variable {c : Coord d} (hc : α ^ d = ∑ i : Fin d, (c i : K) * α ^ i.val)

include hc

theorem decode_mulAlpha (x : Coord d) : decode b (mulAlpha c x) = decode b x * α := by
  have htop : decode b c = α ^ d := (decode_eq_power_sum b hb c).trans hc.symm
  cases d with
  | zero => simp [mulAlpha, decode_eq_sum]
  | succ n =>
    rw [mulAlpha, map_add, map_smul, htop, decode_eq_sum, Fin.sum_univ_succ,
      decode_eq_sum b x, Fin.sum_univ_castSucc (fun i : Fin (n + 1) ↦ x i • b i),
      add_mul, Finset.sum_mul]
    simp [hb, pow_succ]

private theorem decode_powers (n k : ℕ) (hk : k < n + 1) :
    decode b (coords (powers c n)[k]) = α ^ k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [powers, coords_ofFn, decode_one b hb]
  | succ n ih =>
    by_cases h : k < n + 1
    · rw [powers, Vector.getElem_push_lt h, ih]
    · obtain rfl : k = n + 1 := by omega
      rw [powers, Vector.getElem_push_eq, coords_ofFn, decode_mulAlpha b hb hc,
        ih n (Nat.lt_succ_self n), pow_succ]

/-- Supply `table c` and `one d` to the coordinate algorithms. -/
theorem table_spec : TableSpec b (table c) := by
  intro i j
  rw [hb i, hb j, ← pow_add]
  exact decode_powers b hb hc (d + d - 2) (i.val + j.val) (by omega)

end Relation

/-- Direct sign convention for the lower coefficients of a monic defining polynomial. -/
theorem table_spec_of_monic {a : Coord d}
    (ha : α ^ d + ∑ i : Fin d, (a i : K) * α ^ i.val = 0) :
    TableSpec b (table (-a)) := by
  apply table_spec b hb
  simpa only [Pi.neg_apply, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib] using
    eq_neg_of_add_eq_zero_left ha

end HilbertTenth.PowerTable
