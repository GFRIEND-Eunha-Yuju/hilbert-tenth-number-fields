import HilbertTenth.Foundations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Find

/-!
# Executable streams of rational coordinates

The explicit codes below are right inverses, not canonicality requirements on the
stream. A Boolean test is run on the coordinates, not on elements of an abstract
field. Existence is used only to justify termination of a search through indices.
-/

namespace HilbertTenth.CoordinateStream

/-- Two rational coordinate vectors, in the same basis. -/
abbrev Point (d : ℕ) := (Fin d → ℚ) × (Fin d → ℚ)

/-! ## Binary coding

Separate even and odd bit positions. The empty bit string represents two zeros,
so a zero tail needs no padding or length tag. -/

private def splitBits : ℕ → ℕ × ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ × ℕ) (0, 0) fun b _ p => (Nat.bit b p.2, p.1)

private theorem splitBits_bit (b : Bool) (n : ℕ) :
    splitBits (Nat.bit b n) = (Nat.bit b (splitBits n).2, (splitBits n).1) := by
  unfold splitBits
  rw [Nat.binaryRec_eq b n (.inl rfl)]

private theorem halves_lt {a b : ℕ} (h : ¬ (a = 0 ∧ b = 0)) :
    a / 2 + b / 2 < a + b := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun e => h ⟨ha, e⟩
    exact Nat.add_lt_add_of_le_of_lt (Nat.div_le_self ..)
      (Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide))
  · exact Nat.add_lt_add_of_lt_of_le (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide))
      (Nat.div_le_self ..)

private def joinBits (a b : ℕ) : ℕ :=
  if h : a = 0 ∧ b = 0 then 0 else
    Nat.bit (a % 2 = 1) (Nat.bit (b % 2 = 1) (joinBits (a / 2) (b / 2)))
termination_by a + b
decreasing_by exact halves_lt h

private theorem splitBits_joinBits (a b : ℕ) : splitBits (joinBits a b) = (a, b) := by
  rw [joinBits]
  split
  · next h => obtain ⟨rfl, rfl⟩ := h; rfl
  · rw [splitBits_bit, splitBits_bit, splitBits_joinBits (a / 2) (b / 2)]
    exact Prod.ext (Nat.bit_decide_mod_two_eq_one_shiftRight_one a)
      (Nat.bit_decide_mod_two_eq_one_shiftRight_one b)
termination_by a + b
decreasing_by exact halves_lt (by assumption)

/-- The low bit selects the integer constructor. The remaining bits encode its
argument and the predecessor of the denominator. Unreduced codes denote zero. -/
private def rational (n : ℕ) : ℚ :=
  let p := splitBits (n / 2)
  let z := if n % 2 = 0 then Int.ofNat p.1 else Int.negSucc p.1
  if h : z.natAbs.gcd (p.2 + 1) = 1 then ⟨z, p.2 + 1, Nat.succ_ne_zero _, h⟩ else 0

private def rationalCode (q : ℚ) : ℕ :=
  match q.num with
  | .ofNat a => Nat.bit false (joinBits a (q.den - 1))
  | .negSucc a => Nat.bit true (joinBits a (q.den - 1))

private theorem rational_code (q : ℚ) : rational (rationalCode q) = q := by
  have h : q.num.natAbs.gcd q.den = 1 := q.reduced
  unfold rationalCode
  cases hz : q.num <;>
    simp only [rational, Nat.bit_div_two, Nat.bit_mod_two, splitBits_joinBits,
      Nat.sub_add_cancel q.den_pos, Bool.toNat_false, Bool.toNat_true, Nat.one_ne_zero,
      ite_false, ite_true, ← hz, dif_pos h]

/-! ## Public streams and explicit indices -/

/-- Stream of all length-`d` vectors. The last coordinate uses all remaining bits. -/
def vector : (d : ℕ) → ℕ → Fin d → ℚ
  | 0, _ => Fin.elim0
  | 1, n => fun _ => rational n
  | d + 2, n =>
    let p := splitBits n
    Fin.cons (rational p.1) (vector (d + 1) p.2)

/-- A computable index for a given vector, including the empty vector. -/
def vectorCode : {d : ℕ} → (Fin d → ℚ) → ℕ
  | 0, _ => 0
  | 1, x => rationalCode (x 0)
  | d + 2, x => joinBits (rationalCode (x 0)) (vectorCode (d := d + 1) (Fin.tail x))

variable {d : ℕ}

@[simp] theorem vector_code (x : Fin d → ℚ) : vector d (vectorCode x) = x := by
  induction d with
  | zero => exact funext fun i => Fin.elim0 i
  | succ d ih =>
    cases d with
    | zero =>
      funext i
      have hi : i = 0 := Fin.eq_zero i
      rw [hi, vectorCode, vector, rational_code]
    | succ d =>
      rw [vectorCode, vector, splitBits_joinBits]
      exact (congrArg₂ (Fin.cons (α := fun _ : Fin (d + 2) => ℚ))
        (rational_code (x 0)) (ih (Fin.tail x))).trans (Fin.cons_self_tail x)

theorem vector_surjective (d : ℕ) : Function.Surjective (vector d) :=
  fun x => ⟨vectorCode x, vector_code x⟩

/-- Stream of ordered pairs of coordinate vectors. -/
def point (d n : ℕ) : Point d :=
  let p := splitBits n
  (vector d p.1, vector d p.2)

/-- A computable index for any point, independent of a test. -/
def pointCode (p : Point d) : ℕ := joinBits (vectorCode p.1) (vectorCode p.2)

@[simp] theorem point_code (p : Point d) : point d (pointCode p) = p := by
  simp only [point, pointCode, splitBits_joinBits, vector_code]

theorem point_surjective (d : ℕ) : Function.Surjective (point d) :=
  fun p => ⟨pointCode p, point_code p⟩

/-! ## Search and total enumeration of a nonempty locus

Only `test` and the dimension are runtime inputs to the search. In particular,
`hex` is a proposition, not a supplied point, and no infinitude assumption is needed.
-/

variable (test : Point d → Bool) (hex : ∃ p, test p = true)

include hex in
theorem exists_index : ∃ n, test (point d n) = true := by
  obtain ⟨p, hp⟩ := hex
  exact ⟨pointCode p, by rw [point_code]; exact hp⟩

/-- The first passing index, by decidable search from zero. -/
def firstIndex : ℕ := Nat.find (exists_index test hex)

theorem firstIndex_spec : test (point d (firstIndex test hex)) = true :=
  Nat.find_spec (exists_index test hex)

theorem firstIndex_le {n : ℕ} (hn : test (point d n) = true) : firstIndex test hex ≤ n :=
  Nat.find_min' (exists_index test hex) hn

/-- Compute a passing point without taking one as data. -/
def witness : Point d := point d (firstIndex test hex)

@[simp] theorem witness_spec : test (witness test hex) = true := firstIndex_spec test hex

/-- Keep each passing candidate. A rejected index uses the first success instead.
Delay the fallback so looking up a passing index never needs to run the search. -/
def enumerate : ℕ → Point d :=
  let fallback := Thunk.mk fun _ => witness test hex
  fun n =>
    let p := point d n
    if test p then p else fallback.get

theorem enumerate_of_pass {n : ℕ} (hn : test (point d n) = true) :
    enumerate test hex n = point d n := if_pos hn

theorem enumerate_of_fail {n : ℕ} (hn : test (point d n) = false) :
    enumerate test hex n = witness test hex := if_neg (by rw [hn]; exact Bool.false_ne_true)

@[simp] theorem enumerate_sound (n : ℕ) : test (enumerate test hex n) = true := by
  cases hn : test (point d n) with
  | false => rw [enumerate_of_fail test hex hn, witness_spec test hex]
  | true => rw [enumerate_of_pass test hex hn, hn]

/-- Every passing point retains its explicit original index. -/
theorem enumerate_code (p : Point d) (hp : test p = true) :
    enumerate test hex (pointCode p) = p := by
  rw [enumerate_of_pass, point_code]
  rwa [point_code]

theorem enumerate_complete (p : Point d) (hp : test p = true) :
    ∃ n, enumerate test hex n = p := ⟨pointCode p, enumerate_code test hex p hp⟩

theorem range_enumerate : Set.range (enumerate test hex) = {p | test p = true} := by
  apply Set.ext
  intro p
  constructor
  · rintro ⟨n, rfl⟩
    exact enumerate_sound test hex n
  · exact enumerate_complete test hex p

/-- The same stream with the test certificate attached. -/
def passing (n : ℕ) : {p // test p = true} :=
  ⟨enumerate test hex n, enumerate_sound test hex n⟩

theorem passing_surjective : Function.Surjective (passing test hex) :=
  fun p => ⟨pointCode p.val, Subtype.ext (enumerate_code test hex p.val p.property)⟩

/-! ## Interface to the infinite branch of the classifier

For a number field, `decode` can apply the basis decoder to both coordinates.
Only this adapter needs the semantic decoder. It does not decide infinitude or
turn an abstract basis into executable field arithmetic. -/

universe u
variable {α : Type u} {Sol : α → Prop} (decode : Point d → α)
  (onto : Function.Surjective decode) (spec : ∀ p, test p = true ↔ Sol (decode p))
  (hinf : Set.Infinite {x | Sol x})

/-- Transport the enumeration along a surjective decoder with a correct test. -/
def description : ParameterDescription α Sol :=
  let e : ULift.{u} ℕ → α := fun t => decode (enumerate test hex t.down)
  have sound : ∀ t, Sol (e t) := fun t => (spec _).mp (enumerate_sound test hex t.down)
  have complete : ∀ x, Sol x → ∃ t, e t = x := by
    intro x hx
    obtain ⟨p, rfl⟩ := onto x
    exact ⟨⟨pointCode p⟩, congrArg decode (enumerate_code test hex p ((spec p).mpr hx))⟩
  have hr : Set.range e = {x | Sol x} := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨t, rfl⟩
      exact sound t
    · exact complete x
  ⟨ULift.{u} ℕ, e, sound, complete, by rw [hr]; exact hinf⟩

/-- Supply the certified infinite branch, including the computed witness. -/
def classify : ClassificationOutput α Sol :=
  .infinite (description test hex decode onto spec hinf) (decode (witness test hex))
    ((spec _).mp (witness_spec test hex))

end HilbertTenth.CoordinateStream
