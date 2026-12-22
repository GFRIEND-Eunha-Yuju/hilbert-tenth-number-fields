import HilbertTenth.CoordinateEncode
import HilbertTenth.PolynomialFactors

/-!
# Checked products of sparse bivariate equations

`check` uses only rational vectors, a multiplication table and the vector for one.
It compares coefficients, not values at a sample of points. It neither searches for
factors nor tests irreducibility. A scalar prefactor can be supplied as a constant
factor. The cover uses the input list itself, with no exceptional points.
-/

namespace HilbertTenth.FactorCertificate

open FieldCoordinates (Coord MulTable TableSpec)
open CoordinateEncode (decode decodeSystem)

variable {d : ℕ}

private def key (r : ℕ × ℕ × Coord d) : ℕ × ℕ := (r.1, r.2.1)

/-- Sum every occurrence of the requested exponent pair, including repeated rows. -/
def coeffAt (a : ℕ × ℕ) : SparseEquation (Coord d) → Coord d
  | [] => CoordinateEquation.zero d
  | r :: rs => if key r = a then FieldCoordinates.add r.2.2 (coeffAt a rs) else coeffAt a rs

/-- Only the keys are deduplicated; no degree bound or dense grid is needed. -/
def zeroCheck (s : CoordinateEquation d) : Bool :=
  (s.rows.map key).dedup.all fun a => CoordinateEquation.isZero (coeffAt a s.rows)

/-- Keep multiplicities in the product. The empty product is the constant one. -/
def product (t : MulTable d) (one : Coord d) : List (CoordinateEquation d) → CoordinateEquation d
  | [] => ⟨[(0, 0, one)]⟩
  | g :: gs => CoordinateEncode.mul t g (product t one gs)

/-- Check the exact identity `∏ gs = f` by summing like terms in the difference. -/
def check (t : MulTable d) (one : Coord d) (f : CoordinateEquation d)
    (gs : List (CoordinateEquation d)) : Bool :=
  zeroCheck (CoordinateEncode.sub (product t one gs) f)

private theorem coeffAt_of_absent (a : ℕ × ℕ) (rs : SparseEquation (Coord d))
    (ha : a ∉ rs.map key) : coeffAt a rs = CoordinateEquation.zero d := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.mem_cons, not_or] at ha
    rw [coeffAt, if_neg (Ne.symm ha.1), ih ha.2]

variable {K : Type*} [Field K] [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K)

/-- The exponent pair records the entire finitely supported exponent on `Fin 2`. -/
theorem decode_coeffAt (m : Fin 2 →₀ ℕ) (rs : SparseEquation (Coord d)) :
    FieldCoordinates.decode b (coeffAt (m 0, m 1) rs) =
      MvPolynomial.coeff m (decode b ⟨rs⟩) := by
  induction rs with
  | nil =>
    simp [coeffAt, decode, CoordinateEquation.decode, CoordinateEquation.decodeSparse,
      SparseEquation.decode]
  | cons r rs ih =>
    have he : Finsupp.single (0 : Fin 2) r.1 + Finsupp.single 1 r.2.1 = m ↔
        key r = (m 0, m 1) := by
      rw [Finsupp.ext_iff, Fin.forall_fin_two]
      simp [key]
    have hr : decode b ⟨r :: rs⟩ =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) r.1 + Finsupp.single 1 r.2.1)
          (FieldCoordinates.decode b r.2.2) + decode b ⟨rs⟩ := by
      simp only [decode, CoordinateEquation.decode, CoordinateEquation.decodeSparse,
        SparseEquation.decode, List.map_cons, List.sum_cons,
        MvPolynomial.C_mul_X_pow_eq_monomial, ← MvPolynomial.monomial_add_single]
    rw [hr, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial]
    by_cases h : key r = (m 0, m 1) <;> simp [coeffAt, he, h, FieldCoordinates.decode_add, ih]

/-- All unlisted coefficients vanish automatically. Listed ones can vanish by cancellation. -/
theorem zeroCheck_iff (s : CoordinateEquation d) : zeroCheck s = true ↔ decode b s = 0 := by
  obtain ⟨rs⟩ := s
  simp only [zeroCheck, List.all_eq_true, List.mem_dedup, CoordinateEquation.isZero_spec b]
  constructor
  · intro h
    apply MvPolynomial.ext
    intro m
    rw [MvPolynomial.coeff_zero, ← decode_coeffAt b m rs]
    by_cases ha : (m 0, m 1) ∈ rs.map key
    · exact h _ ha
    · rw [coeffAt_of_absent _ _ ha, CoordinateEquation.decode_zero]
  · rintro h ⟨i, j⟩ _
    let m : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
    have hm : (m 0, m 1) = (i, j) := by simp [m]
    rw [← hm, decode_coeffAt, h, MvPolynomial.coeff_zero]

variable {t : MulTable d} {one : Coord d} (ht : TableSpec b t)
  (h1 : FieldCoordinates.decode b one = 1)
include ht h1

theorem decode_product (gs : List (CoordinateEquation d)) :
    decode b (product t one gs) = (decodeSystem b gs).prod := by
  induction gs with
  | nil =>
    simp [product, decodeSystem, decode, CoordinateEquation.decode,
      CoordinateEquation.decodeSparse, SparseEquation.decode, h1]
  | cons g gs ih =>
    rw [product, CoordinateEncode.decode_mul b ht, ih]
    simp [decodeSystem]

/-- Soundness and completeness for exact polynomial equality, without a nonzero premise. -/
theorem check_iff (f : CoordinateEquation d) (gs : List (CoordinateEquation d)) :
    check t one f gs = true ↔ (decodeSystem b gs).prod = decode b f := by
  rw [check, zeroCheck_iff b, CoordinateEncode.decode_sub, decode_product b ht h1, sub_eq_zero]

variable {f : CoordinateEquation d} {gs : List (CoordinateEquation d)}

/-- Use the actual coordinate labels for `FiniteUnion.Covers.correct`. -/
theorem covers_of_check (h : check t one f gs = true) :
    FiniteUnion.Covers (CoordinateEquation.decode b f).solutions
      (fun g => (CoordinateEquation.decode b g).solutions) ∅ gs := by
  have he := Associated.of_eq ((check_iff b ht h1 f gs).mp h)
  intro p
  simpa [decodeSystem, PolynomialFactors.zeros, decode] using
    PolynomialFactors.covers_of_prod_associated he p

/-- The same cover for the executable singleton system, as used by `CoordinateUnion.classify`. -/
theorem coordinate_covers_of_check (h : check t one f gs = true) :
    FiniteUnion.Covers {p | CoordinateEncode.testSystem t one [f] p = true}
      (fun g => {p | CoordinateEquation.isSolution t one g p = true}) ∅ gs := by
  intro p
  simpa [CoordinateEncode.testSystem, CoordinateEquation.isSolution_eq_true b ht h1] using
    covers_of_check b ht h1 h (CoordinateEquation.decodePoint b p)

end HilbertTenth.FactorCertificate
