import NovemberBridge.ReverseMiddleArrowTarget
import NovemberBridge.TwoLoopBudget
import MathIR.YM.SU2WilsonCubeDeficitSchedule

/-! # Two-sided (bidirectional) three-region loop: definitions and the weak-coupling target

Proofs are in `NovemberBridge.BidirectionalLoop`.

## (a) Order-theoretic squeeze

Each leg of the loop moves a bound from one node to the next. On a complete lattice `α` of
bounds, model the legs as monotone maps `α →o α`.

* `loopHolonomyHom fB fUV fA fIR = fIR ∘ fA ∘ fUV ∘ fB`: the forward turn `B → UV → A → IR → B`
  (the order-hom form of `ThreeRegionLoop.loopHolonomy`). It propagates **upper** bounds.
* `backwardHolonomyHom gIR gA gUV gB = gB ∘ gUV ∘ gA ∘ gIR`: the reverse turn
  `B → IR → A → UV → B`. It propagates **lower** bounds.
* `UpperSound F x`: `x ≤ u ⇒ x ≤ F u` (forward propagation of an upper bound on the true value
  `x` is sound). `LowerSound G x`: `l ≤ x ⇒ G l ≤ x`.

The proved squeeze: sound upper propagation puts `x ≤ gfp F`; sound lower propagation puts
`lfp G ≤ x`; if the two meet (`gfp F ≤ lfp G`) then `x = gfp F = lfp G` is determined, with no
induction started from either end. Contraction (Banach) version on `ℝ` as well.

## (b) Two-ended continuity in β

`GoodB` on `[0, β₁]` (strong coupling) and on `[β₂, ∞)` (weak coupling) plus one step size
`δ₀ > 0` on the compact gap `[β₁, β₂]` gives `GoodB` everywhere (generic lemma
`all_of_two_ends`). `ReverseMiddleArrowOn S` is the reverse arrow restricted to couplings in `S`.

## (c) The weak-coupling base case

* At a **fixed** lattice side there is none: `BidirectionalLoop.no_weakCoupling_base_fixedSide`
  (from `fixedSideDivergence`: `cubeDeficit L β → ∞`).
* `WeakCouplingBaseTwoLoop A κ β₂` (**open**): `GoodB (budget (twoLoopCap A)) κ β` for every
  `β ≥ β₂`, i.e. a base case along the two-loop cap, where the largest admissible box has fixed
  physical size `A / Λ_L` in two-loop units (asymptotic-freedom regime).
* `RCAt Adm t β`: some admissible side `L ≥ 2` has `β ≤ firstCrossing L t` (main's
  `MathIR.YM.SU2WilsonCubeDeficitSchedule`). This is the per-coupling clause inside main's
  `WilsonCubeSeedRCTarget.RCTarget`, with `Adm β L := L ≤ l ∧ mesh N · L ≤ ℓ` and
  `β = W.beta N p`. `RCAlongCap A t β₂` (**open**) is `RCAt (budget (twoLoopCap A)) t β` for all
  `β ≥ β₂`.

### What the weak-coupling end would need physically

`GoodB κ β` with `κ ≤ 1/200` forces a transfer-matrix gap `L · E ≥ log 2` in lattice units at
an admissible side `L` (`ThreeRegionLoop.gap_of_goodB`). Small-volume perturbation theory does
not give that: Lüscher's constant-mode Hamiltonian gives `L · E ≈ ε₁ g^{2/3}` with
`ε₁ ≤ 2.27` (`proofs/reports/su2-small-volume-gap-check.md`, numerical, leading order), so
`L · E ≥ log 2` in a small box needs `β ≲ 141`, and at the vendor couplings
(`β > 3.6 × 10⁵`) it fails by a factor of at least about 13. So no perturbative small-box base
case exists at weak coupling. A base case at the weak end has to sit in a box of physical size
`≳ 1/Λ`, which is why `WeakCouplingBaseTwoLoop` uses the two-loop cap: it is again a
statement about the crossover, not a perturbative input.

scope: "exploratory_research". classification: definitions + open target Props.
what_it_does_not_establish:
- Does NOT prove `WeakCouplingBaseTwoLoop` or `RCAlongCap` for any `A`, `κ ≤ 1/200`, `β₂`.
- Does NOT prove the small-volume numbers quoted above (they are numerical, leading order).
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.Bidirectional

open MathIR.YM.SU2WilsonBoxPurity MathIR.YM.CanonicalStrongCouplingMixing
open MathIR.YM.SU2WilsonCubeDeficitSchedule
open NovemberBridge.TwoChainEndpoint NovemberBridge.ThreeRegionLoop NovemberBridge.ReverseMiddle
open NovemberBridge.TwoLoopBudget

/-! ## (a) Bound propagation on a complete lattice -/

section Lattice

variable {α : Type*} [CompleteLattice α]

/-- Forward turn on bounds `B → UV → A → IR → B`, as a monotone map. -/
def loopHolonomyHom (fB fUV fA fIR : α →o α) : α →o α := fIR.comp (fA.comp (fUV.comp fB))

/-- Reverse turn on bounds `B → IR → A → UV → B`, as a monotone map. -/
def backwardHolonomyHom (gIR gA gUV gB : α →o α) : α →o α := gB.comp (gUV.comp (gA.comp gIR))

end Lattice

section Sound

variable {α : Type*} [LE α]

/-- Forward (upper-bound) propagation is sound at the true value `x`. -/
def UpperSound (F : α → α) (x : α) : Prop := ∀ u, x ≤ u → x ≤ F u

/-- Backward (lower-bound) propagation is sound at the true value `x`. -/
def LowerSound (G : α → α) (x : α) : Prop := ∀ l, l ≤ x → G l ≤ x

end Sound

/-! ## (b) Restricted reverse arrow -/

/-- The reverse middle arrow on a set `S` of couplings only. -/
def ReverseMiddleArrowOn (Adm : Admissible) (κw : ℝ) (r : ℕ) (ρ ε : ℝ) (n : ℕ) [NeZero n]
    [NeZero (2 * n)] (S : Set ℝ) : Prop :=
  ∀ β ∈ S, GoodB Adm κw β → GoodASharp Adm r ρ ε n β

/-! ## (c) Weak-coupling base case -/

/-- **Weak-coupling base along the two-loop cap (open).** For every `β ≥ β₂`, some even side
`4 ≤ L ≤ twoLoopCap A β` has `cubeDeficit L β ≤ κ`. -/
def WeakCouplingBaseTwoLoop (A κ β₂ : ℝ) : Prop :=
  ∀ β, β₂ ≤ β → GoodB (budget (twoLoopCap A)) κ β

/-- Per-coupling renormalisation-condition clause: an admissible side lies on the strong side of
its first crossing of `t`. -/
def RCAt (Adm : Admissible) (t β : ℝ) : Prop :=
  ∃ L : ℕ, 2 ≤ L ∧ Adm β L ∧ β ≤ firstCrossing L t

/-- **Renormalisation condition along the two-loop cap (open).** -/
def RCAlongCap (A t β₂ : ℝ) : Prop :=
  ∀ β, β₂ ≤ β → RCAt (budget (twoLoopCap A)) t β

end NovemberBridge.Bidirectional

end
