import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Counting a short exact sequence of additive groups

For the Kummer sequence take `Q = G/mG` and `A = X[m]`. The maps and their
exactness are inputs; no splitting or choice of finite presentations is required.
-/

namespace HilbertTenth.KummerCount

variable {Q S A : Type*} [AddGroup Q] [AddGroup S] [AddGroup A]

/-- The left endpoint embeds in the finite middle group. -/
theorem finite_left [Finite S] (i : Q →+ S) (hi : Function.Injective i) : Finite Q :=
  Finite.of_injective i hi

/-- The right endpoint, in particular `X[m]`, is a quotient of a finite group. -/
theorem finite_right [Finite S] (π : S →+ A) (hπ : Function.Surjective π) : Finite A :=
  Finite.of_surjective π hπ

/-- Count the kernel and the quotient separately. The `Nat.card` identity itself
also holds for infinite groups, where `Nat.card` is zero. -/
theorem card_eq (i : Q →+ S) (π : S →+ A) (hi : Function.Injective i)
    (hπ : Function.Surjective π) (hex : i.range = π.ker) :
    Nat.card S = Nat.card Q * Nat.card A := by
  have hker : Nat.card π.ker = Nat.card Q := by
    rw [← hex]
    exact Nat.card_congr (AddMonoidHom.ofInjective hi).symm.toEquiv
  have hquot : Nat.card (S ⧸ π.ker) = Nat.card A :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ).toEquiv
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker, hquot, hker, Nat.mul_comm]

/-- A finite middle group gives a factorization by actual finite endpoint orders. -/
theorem finite_and_card_eq [Finite S] (i : Q →+ S) (π : S →+ A) (hi : Function.Injective i)
    (hπ : Function.Surjective π) (hex : i.range = π.ker) :
    Finite Q ∧ Finite A ∧ Nat.card S = Nat.card Q * Nat.card A :=
  ⟨finite_left i hi, finite_right π hπ, card_eq i π hi hπ hex⟩

end HilbertTenth.KummerCount
