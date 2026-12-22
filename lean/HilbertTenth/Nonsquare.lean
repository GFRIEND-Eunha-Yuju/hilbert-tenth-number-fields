import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# A rational prime that is not a square in a number field

If every prime had a square root, two distinct primes would give roots with
identical signs under all embeddings into an algebraic closure of ℚ. The trace
then shows that their product is rational. Its square cannot be the product of
two distinct primes. The resulting coefficient works in the binary form used
to combine equations without adding a variable.
-/

namespace HilbertTenth

private theorem nonsquare_prime_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : ¬ IsSquare (p * q) := by
  rintro ⟨z, hz⟩
  have hd : p ∣ z * z := hz ▸ dvd_mul_right p q
  have h : p ∣ z := (hp.dvd_mul.mp hd).elim id id
  have h₂ : p * p ∣ p * q := by rw [hz]; exact mul_dvd_mul h h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((mul_dvd_mul_iff_left hp.ne_zero).mp h₂))

local notation "Ω" => AlgebraicClosure ℚ

/-- The common value of all conjugates is the trace divided by their number. -/
private theorem rational_of_constant_embeddings {K : Type*} [Field K] [Algebra ℚ K]
    [Module.Finite ℚ K] (τ : K →ₐ[ℚ] Ω) (x : K) (hx : ∀ σ : K →ₐ[ℚ] Ω, σ x = τ x) :
    ∃ a : ℚ, algebraMap ℚ Ω a = τ x := by
  letI : Nonempty (K →ₐ[ℚ] Ω) := ⟨τ⟩
  let n := Fintype.card (K →ₐ[ℚ] Ω)
  have hn : n ≠ 0 := Fintype.card_pos.ne'
  refine ⟨Algebra.trace ℚ K x / (n : ℚ), ?_⟩
  rw [map_div₀, map_natCast, div_eq_iff (Nat.cast_ne_zero.mpr hn)]
  calc
    algebraMap ℚ Ω (Algebra.trace ℚ K x) = ∑ σ : K →ₐ[ℚ] Ω, σ x :=
      trace_eq_sum_embeddings Ω (K := ℚ) (x := x)
    _ = ∑ _σ : K →ₐ[ℚ] Ω, τ x := Finset.sum_congr rfl fun σ _ => hx σ
    _ = τ x * (n : Ω) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Finite rational algebras that are fields, in the presentation used by the main library. -/
theorem exists_prime_not_isSquare_of_finite (K : Type*) [Field K] [Algebra ℚ K]
    [Module.Finite ℚ K] : ∃ p : ℕ, p.Prime ∧ ¬ IsSquare (p : K) := by
  classical
  by_contra h
  have hs (p : Nat.Primes) : ∃ x : K, (p.val : K) = x * x := by
    by_contra hn
    exact h ⟨p.val, p.property, hn⟩
  let r (p : Nat.Primes) := Classical.choose (hs p)
  have hr (p : Nat.Primes) : (p.val : K) = r p * r p := Classical.choose_spec (hs p)
  let τ : K →ₐ[ℚ] Ω := IsAlgClosed.lift
  have hsign (p : Nat.Primes) (σ : K →ₐ[ℚ] Ω) :
      σ (r p) = τ (r p) ∨ σ (r p) = -τ (r p) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [pow_two, pow_two, ← map_mul σ, ← map_mul τ, ← hr p, map_natCast, map_natCast]
  let signs (p : Nat.Primes) : Set (K →ₐ[ℚ] Ω) := {σ | σ (r p) = τ (r p)}
  obtain ⟨p, q, hpq, he⟩ := Finite.exists_ne_map_eq_of_infinite signs
  have hprod (σ : K →ₐ[ℚ] Ω) : σ (r p * r q) = τ (r p * r q) := by
    have hi : σ (r p) = τ (r p) ↔ σ (r q) = τ (r q) := Set.ext_iff.mp he σ
    rw [map_mul, map_mul]
    by_cases hpos : σ (r p) = τ (r p)
    · rw [hpos, hi.mp hpos]
    · rw [(hsign p σ).resolve_left hpos, (hsign q σ).resolve_left (mt hi.mpr hpos), neg_mul_neg]
  obtain ⟨a, ha⟩ := rational_of_constant_embeddings τ (r p * r q) hprod
  apply nonsquare_prime_product p.property q.property (fun heq => hpq (Subtype.ext heq))
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨a, ?_⟩
  apply (algebraMap ℚ Ω).injective
  rw [map_natCast, map_mul, ha, ← map_mul τ, mul_mul_mul_comm, ← hr p, ← hr q,
    map_mul, map_natCast, map_natCast, Nat.cast_mul]

/-- A rational prime provides a nonsquare coefficient in every number field. -/
theorem exists_prime_not_isSquare (K : Type*) [Field K] [NumberField K] :
    ∃ p : ℕ, p.Prime ∧ ¬ IsSquare (p : K) :=
  exists_prime_not_isSquare_of_finite K

end HilbertTenth
