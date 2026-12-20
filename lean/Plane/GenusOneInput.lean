import Plane.Decision
import Plane.FiniteWitness

/-! # Genus-one input without complete torsor fibres

First find actual points above coset representatives, stopping the representative scan at
`m ^ r * t` with `t = #G[m]`. At rank zero, and only after a hit, recover the finite group
and translate the verified points. The order of `G` need not equal `t`. No point, stream of
points of `X`, or decision of solubility is an input.
-/

namespace Plane.GenusOneInput

variable {G X : Type*} [AddCommGroup G]

/-- Alternative group-side certificates. In the second case only the zero preimage of
one annihilating multiplier is needed, not a division table for all targets. -/
inductive Recovery (G : Type*) [AddCommGroup G] where
  | order (n : ℕ) (hn : n = Nat.card G)
  | preimage (e : ℕ) (candidates : Finset G) (he : 0 < e)
      (kill : ∀ u : G, e • u = 0) (complete : ∀ u : G, e • u = 0 → u ∈ candidates)

/-- Use a kernel count as the order only when its multiplier kills the entire group.
The multiplier can be the descent multiplier itself or a separately certified exponent. -/
def Recovery.ofKernel (e t : ℕ) (ht : t = Nat.card (RankCover.killed G e))
    (kill : ∀ u : G, e • u = 0) : Recovery G :=
  .order t (ht.trans (Nat.card_congr (Equiv.ofBijective
    (fun u : RankCover.killed G e ↦ (u : G))
    ⟨fun _ _ h ↦ Subtype.ext h, fun u ↦ ⟨⟨u, kill u⟩, rfl⟩⟩)))

/-- In the order case the count, not a hidden enumeration of the finite type, stops the
stream. A complete zero preimage, when available, can be used directly. -/
def Recovery.elements [DecidableEq G] [Finite G] (stream : ℕ → G)
    (hex : Function.Surjective stream) : Recovery G → {s : Finset G // ∀ u : G, u ∈ s}
  | .order n hn => by
    have hcard : {u : G | True}.encard = n := by
      change (Set.univ : Set G).encard = n
      rw [← (Set.finite_univ (α := G)).cast_ncard_eq, Set.ncard_univ, hn]
    let s := FiniteWitness.enumerate stream (fun _ ↦ True) n hex hcard
    exact ⟨s.points, fun u ↦ (s.mem_iff u).mpr trivial⟩
  | .preimage _ candidates _ kill complete => ⟨candidates, fun u ↦ complete u (kill u)⟩

/-- The original descent data, except that both candidate procedures need only find
one witness on soluble inputs. Orbit bijectivity is conditional on an actual point. -/
structure Data (G X : Type*) [AddCommGroup G] [AddAction G X] where
  orbit : ∀ x : X, Function.Bijective fun u : G ↦ u +ᵥ x
  m : ℕ
  r : ℕ
  t : ℕ
  stream : ℕ → G
  divs : G → Finset G
  φ : X → G
  fib : G → Finset X
  hm : 0 < m
  hr : r = Module.finrank ℤ G
  ht : t = Nat.card (RankCover.killed G m)
  hex : Function.Surjective stream
  hd : ∀ y, (∃ u : G, m • u = y) → ∃ u ∈ divs y, m • u = y
  he : ∀ (u : G) (x : X), φ (u +ᵥ x) = φ x + m • u
  hc : ∀ a, (∃ x, φ x = a) → ∃ x ∈ fib a, φ x = a

variable [AddAction G X] [AddGroup.FG G] [DecidableEq G] [DecidableEq X]

/-- The quotient scan uses the kernel count even when it is smaller than the group order. -/
def Data.transversal (D : Data G X) :=
  Representative.fromRank (DescentBridge.sameByDivision D.m D.divs) D.stream D.m D.r D.t
    (DescentBridge.sameByDivision_correct D.hd) D.hex D.hm D.hr D.ht

/-- Retain actual witnesses rather than just the Boolean returned by the descent test. -/
def Data.seeds (D : Data G X) : Finset X :=
  D.transversal.reps.biUnion fun a ↦ (D.fib a).filter fun x ↦ D.φ x = a

theorem Data.seeds_nonempty_iff (D : Data G X) : D.seeds.Nonempty ↔ Nonempty X := by
  constructor
  · exact fun ⟨x, _⟩ ↦ ⟨x⟩
  · intro hx
    obtain ⟨a, ha, h⟩ := (D.transversal.nonempty_iff_fibre D.he).mp hx
    obtain ⟨x, hx, he⟩ := D.hc a h
    exact ⟨x, Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hx, he⟩⟩⟩

/-- At rank zero no group order certificate is needed in the empty case. Translating
all retained witnesses avoids choosing a point from an unordered finite set. -/
def Data.zeroPoints (D : Data G X) (hz : D.r = 0) (recover : Nonempty X → Recovery G) :
    {s : Finset X // (s : Set X) = Set.univ} := by
  let S := D.seeds
  if hs : S.Nonempty then
    letI : Finite G := (RankFinite.rank_zero_iff_finite G).mp (D.hr.symm.trans hz)
    let T := (recover (D.seeds_nonempty_iff.mp hs)).elements D.stream D.hex
    refine ⟨S.biUnion (fun x ↦ T.val.image (fun u ↦ u +ᵥ x)), Set.eq_univ_of_forall ?_⟩
    intro y
    obtain ⟨x, hx⟩ := hs
    obtain ⟨u, hu⟩ := (D.orbit x).surjective y
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨u, T.property u, hu⟩⟩
  else
    exact ⟨∅, Set.eq_univ_of_forall fun x ↦ (hs (D.seeds_nonempty_iff.mpr ⟨x⟩)).elim⟩

section DecisionAdapter

variable {G X : Type} [AddCommGroup G] [AddGroup.FG G] [AddAction G X]
  [DecidableEq G] [DecidableEq X] {f : Decision.Poly}

/-- Plug directly into `Decision.ProductData.branch`. At zero the recovered projective
list goes through the original chart, including its deleted and singular points. In the
positive branch the old zero-rank input is unreachable. -/
def branch (d : Smooth.Chart (Set.univ : Set X) (Delete.points f)) (D : Data G X)
    (recover : D.r = 0 → Nonempty X → Recovery G) : Decision.Branch f :=
  if hz : D.r = 0 then
    let s := D.zeroPoints hz (recover hz)
    .model d s.val s.property
  else
    .torsor d D.orbit D.m D.r D.t D.stream D.divs D.φ D.fib (fun h ↦ (hz h).elim)
      D.hm D.hr D.ht D.hex D.hd D.he D.hc

/-- Table-free counterpart of `Decision.genusOne` for the classifier's universe. -/
def genusOne (d : Smooth.Chart (Set.univ : Set X) (Delete.points f)) (D : Data G X)
    (recover : D.r = 0 → Nonempty X → Recovery G) : Decision.Solved f :=
  (branch d D recover).solve

end DecisionAdapter
end Plane.GenusOneInput
