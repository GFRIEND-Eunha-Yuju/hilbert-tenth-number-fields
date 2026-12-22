import HilbertTenth.Foundations
import HilbertTenth.HeightMajorant

/-!
# Two independent tagged oracle interfaces

The response tags are checked even when both payloads are natural numbers.
The equivalences below only change the representation of supplied oracles.
In particular, neither interface obtains torsor solubility from rank.
-/

namespace HilbertTenth.TaggedProducts

universe u

/-- Exactly the two-coordinate contract of `HeightOracle.correct` at one query. -/
def HeightSpec {K : Type u} [CommRing K] (μ : K → ℕ) (F : CurveInput K) (n : ℕ) : Prop :=
  F.positiveGenus → F.dimensionAtMostOne → ∀ p ∈ F.equation.solutions,
    μ p.1 ≤ n ∧ μ p.2 ≤ n

namespace HeightRank

inductive Query (K : Type u) [CommRing K] where
  | height (F : CurveInput K)
  | rank (E : EllipticCurveInput K)

inductive Response where
  | height (n : ℕ)
  | rank (r : ℕ)

variable {K : Type u} [CommRing K]

def Spec (μ : K → ℕ) : Query K → Response → Prop
  | .height F, .height n => HeightSpec μ F n
  | .rank E, .rank r => r = E.rank
  | _, _ => False

@[ext] structure Oracle (K : Type u) [CommRing K] where
  coordinateHeight : K → ℕ
  ask : Query K → Response
  correct : ∀ q, Spec coordinateHeight q (ask q)

/-- Decode the actual payload, with no default value for a malformed reply. -/
private def readHeight {μ : K → ℕ} {F : CurveInput K} :
    {r : Response} → Spec μ (.height F) r →
      {n : ℕ // r = .height n ∧ HeightSpec μ F n}
  | .height n, h => ⟨n, rfl, h⟩
  | .rank _, h => False.elim h

private def readRank {μ : K → ℕ} {E : EllipticCurveInput K} :
    {r : Response} → Spec μ (.rank E) r → {n : ℕ // r = .rank n ∧ n = E.rank}
  | .height _, h => False.elim h
  | .rank n, h => ⟨n, rfl, h⟩

def Oracle.toHeight (o : Oracle K) : HeightOracle K where
  coordinateHeight := o.coordinateHeight
  bound F := (readHeight (o.correct (.height F))).val
  correct F := (readHeight (o.correct (.height F))).property.2

def Oracle.toRank (o : Oracle K) : RankOracle K where
  compute E := (readRank (o.correct (.rank E))).val
  correct E := (readRank (o.correct (.rank E))).property.2

theorem Oracle.height_reply (o : Oracle K) (F : CurveInput K) :
    o.ask (.height F) = .height (o.toHeight.bound F) ∧
      HeightSpec o.coordinateHeight F (o.toHeight.bound F) :=
  (readHeight (o.correct (.height F))).property

theorem Oracle.rank_reply (o : Oracle K) (E : EllipticCurveInput K) :
    o.ask (.rank E) = .rank (o.toRank.compute E) ∧ o.toRank.compute E = E.rank :=
  (readRank (o.correct (.rank E))).property

/-- Only a height oracle and a rank oracle are needed to answer these queries. -/
def combine (h : HeightOracle K) (r : RankOracle K) : Oracle K where
  coordinateHeight := h.coordinateHeight
  ask
    | .height F => .height (h.bound F)
    | .rank E => .rank (r.compute E)
  correct
    | .height F => h.correct F
    | .rank E => r.correct E

@[simp] theorem toHeight_combine (h : HeightOracle K) (r : RankOracle K) :
    (combine h r).toHeight = h := rfl

@[simp] theorem toRank_combine (h : HeightOracle K) (r : RankOracle K) :
    (combine h r).toRank = r := rfl

@[simp] theorem recombine (o : Oracle K) : combine o.toHeight o.toRank = o := by
  refine Oracle.ext rfl (funext ?_)
  intro q
  cases q with
  | height F => exact (o.height_reply F).1.symm
  | rank E => exact (o.rank_reply E).1.symm

def equiv (K : Type u) [CommRing K] : Oracle K ≃ HeightOracle K × RankOracle K where
  toFun o := (o.toHeight, o.toRank)
  invFun p := combine p.1 p.2
  left_inv := recombine
  right_inv _ := rfl

end HeightRank

namespace HeightTorsor

inductive Query (K : Type u) [CommRing K] where
  | height (F : CurveInput K)
  | torsor (T : GenusOneCurveInput K)

inductive Response where
  | height (n : ℕ)
  | torsor (b : Bool)

variable {K : Type u} [CommRing K]

def Spec (μ : K → ℕ) : Query K → Response → Prop
  | .height F, .height n => HeightSpec μ F n
  | .torsor T, .torsor b => b = true ↔ T.hasKPoint
  | _, _ => False

@[ext] structure Oracle (K : Type u) [CommRing K] where
  coordinateHeight : K → ℕ
  ask : Query K → Response
  correct : ∀ q, Spec coordinateHeight q (ask q)

private def readHeight {μ : K → ℕ} {F : CurveInput K} :
    {r : Response} → Spec μ (.height F) r →
      {n : ℕ // r = .height n ∧ HeightSpec μ F n}
  | .height n, h => ⟨n, rfl, h⟩
  | .torsor _, h => False.elim h

private def readTorsor {μ : K → ℕ} {T : GenusOneCurveInput K} :
    {r : Response} → Spec μ (.torsor T) r →
      {b : Bool // r = .torsor b ∧ (b = true ↔ T.hasKPoint)}
  | .height _, h => False.elim h
  | .torsor b, h => ⟨b, rfl, h⟩

def Oracle.toHeight (o : Oracle K) : HeightOracle K where
  coordinateHeight := o.coordinateHeight
  bound F := (readHeight (o.correct (.height F))).val
  correct F := (readHeight (o.correct (.height F))).property.2

def Oracle.toTorsor (o : Oracle K) : GenusOneSolubilityOracle K where
  decide T := (readTorsor (o.correct (.torsor T))).val
  correct T := (readTorsor (o.correct (.torsor T))).property.2

theorem Oracle.height_reply (o : Oracle K) (F : CurveInput K) :
    o.ask (.height F) = .height (o.toHeight.bound F) ∧
      HeightSpec o.coordinateHeight F (o.toHeight.bound F) :=
  (readHeight (o.correct (.height F))).property

theorem Oracle.torsor_reply (o : Oracle K) (T : GenusOneCurveInput K) :
    o.ask (.torsor T) = .torsor (o.toTorsor.decide T) ∧
      (o.toTorsor.decide T = true ↔ T.hasKPoint) :=
  (readTorsor (o.correct (.torsor T))).property

/-- The Boolean answer refers to the input equation, not to its Jacobian. -/
theorem Oracle.ask_torsor_true_iff (o : Oracle K) (T : GenusOneCurveInput K) :
    o.ask (.torsor T) = .torsor true ↔ ∃ p : K × K, p ∈ T.equation.solutions := by
  rw [(o.torsor_reply T).1, Response.torsor.injEq]
  exact (o.torsor_reply T).2

/-- This pairing has no rank argument. -/
def combine (h : HeightOracle K) (t : GenusOneSolubilityOracle K) : Oracle K where
  coordinateHeight := h.coordinateHeight
  ask
    | .height F => .height (h.bound F)
    | .torsor T => .torsor (t.decide T)
  correct
    | .height F => h.correct F
    | .torsor T => t.correct T

@[simp] theorem toHeight_combine (h : HeightOracle K) (t : GenusOneSolubilityOracle K) :
    (combine h t).toHeight = h := rfl

@[simp] theorem toTorsor_combine (h : HeightOracle K) (t : GenusOneSolubilityOracle K) :
    (combine h t).toTorsor = t := rfl

@[simp] theorem recombine (o : Oracle K) : combine o.toHeight o.toTorsor = o := by
  refine Oracle.ext rfl (funext ?_)
  intro q
  cases q with
  | height F => exact (o.height_reply F).1.symm
  | torsor T => exact (o.torsor_reply T).1.symm

def equiv (K : Type u) [CommRing K] :
    Oracle K ≃ HeightOracle K × GenusOneSolubilityOracle K where
  toFun o := (o.toHeight, o.toTorsor)
  invFun p := combine p.1 p.2
  left_inv := recombine
  right_inv _ := rfl

end HeightTorsor

section Bounds

open HeightMajorant

/-- The relative majorant, without evaluating its large integer powers. -/
noncomputable def relativeBound (d δ C : ℕ) (D : ℤ) : ℝ :=
  ((d * A d δ : ℕ) : ℝ) * (1 + Real.log (M C D)) + ((d * B d δ : ℕ) : ℝ)

/-- Apply the absolute estimate to the actual returned bound, then cover both coordinates. -/
theorem HeightSpec.relative_le {K : Type u} [CommRing K] {μ : K → ℕ}
    {F : CurveInput K} {n d δ C : ℕ} {D : ℤ} {H : ℝ} (hs : HeightSpec μ F n)
    (hg : F.positiveGenus) (hdim : F.dimensionAtMostOne) (hd : 0 < d)
    (hH : H ≤ Real.log C) (hC : 1 ≤ C) (hD : 1 ≤ D.natAbs)
    (habs : (n : ℝ) / (d : ℝ) ≤ affineBound d δ H D) :
    ∀ p ∈ F.equation.solutions, max (μ p.1 : ℝ) (μ p.2 : ℝ) ≤ relativeBound d δ C D := by
  intro p hp
  obtain ⟨hx, hy⟩ := hs hg hdim p hp
  have hn := relative_le_of_div_le hd hH hC hD habs
  exact (max_le (Nat.cast_le.mpr hx) (Nat.cast_le.mpr hy)).trans hn

variable {K : Type u} [Field K] [NumberField K] {F : CurveInput K} {δ C : ℕ} {H : ℝ}

/-- Only compare the oracle scale to logarithmic height on the curve being queried. -/
def CalibratedOn (μ : K → ℕ) (F : CurveInput K) : Prop :=
  ∀ p ∈ F.equation.solutions,
    Height.logHeight₁ p.1 ≤ (μ p.1 : ℝ) ∧ Height.logHeight₁ p.2 ≤ (μ p.2 : ℝ)

theorem HeightSpec.logHeight_le {μ : K → ℕ} {n : ℕ} (hs : HeightSpec μ F n)
    (hg : F.positiveGenus) (hdim : F.dimensionAtMostOne) (hcal : CalibratedOn μ F)
    (hH : H ≤ Real.log C) (hC : 1 ≤ C)
    (habs : (n : ℝ) / (Module.finrank ℚ K : ℝ) ≤
      affineBound (Module.finrank ℚ K) δ H (NumberField.discr K)) :
    ∀ p ∈ F.equation.solutions, max (Height.logHeight₁ p.1) (Height.logHeight₁ p.2) ≤
      relativeBound (Module.finrank ℚ K) δ C (NumberField.discr K) := by
  intro p hp
  obtain ⟨hx, hy⟩ := hcal p hp
  exact (max_le_max hx hy).trans (hs.relative_le hg hdim Module.finrank_pos hH hC
    (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) habs p hp)

theorem HeightRank.Oracle.logHeight_le (o : HeightRank.Oracle K)
    (hg : F.positiveGenus) (hdim : F.dimensionAtMostOne) (hcal : CalibratedOn o.coordinateHeight F)
    (hH : H ≤ Real.log C) (hC : 1 ≤ C)
    (habs : (o.toHeight.bound F : ℝ) / (Module.finrank ℚ K : ℝ) ≤
      affineBound (Module.finrank ℚ K) δ H (NumberField.discr K)) :
    ∀ p ∈ F.equation.solutions, max (Height.logHeight₁ p.1) (Height.logHeight₁ p.2) ≤
      relativeBound (Module.finrank ℚ K) δ C (NumberField.discr K) :=
  (o.height_reply F).2.logHeight_le hg hdim hcal hH hC habs

theorem HeightTorsor.Oracle.logHeight_le (o : HeightTorsor.Oracle K)
    (hg : F.positiveGenus) (hdim : F.dimensionAtMostOne) (hcal : CalibratedOn o.coordinateHeight F)
    (hH : H ≤ Real.log C) (hC : 1 ≤ C)
    (habs : (o.toHeight.bound F : ℝ) / (Module.finrank ℚ K : ℝ) ≤
      affineBound (Module.finrank ℚ K) δ H (NumberField.discr K)) :
    ∀ p ∈ F.equation.solutions, max (Height.logHeight₁ p.1) (Height.logHeight₁ p.2) ≤
      relativeBound (Module.finrank ℚ K) δ C (NumberField.discr K) :=
  (o.height_reply F).2.logHeight_le hg hdim hcal hH hC habs

end Bounds

end HilbertTenth.TaggedProducts
