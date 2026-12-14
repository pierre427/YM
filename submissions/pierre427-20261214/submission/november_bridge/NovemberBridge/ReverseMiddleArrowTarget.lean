import NovemberBridge.ThreeRegionLoopTarget
import NovemberBridge.IRClaimSharpNoBudgetTarget

/-! # The reverse middle arrow `B → A` (open Prop)

In the three-region loop `UV → A → IR → B → UV` (`NovemberBridge.ThreeRegionLoopTarget`) the
middle arrow `A → B` is proved (`ThreeRegionLoop.goodB_of_goodA_IR`, through the matching
`TwoChainEndpoint.cubeDeficit_le_effDeficit` and the IR claim). This file states the reverse
arrow `B → A` at the **same coupling and the same admissibility predicate**, with the sharp
influence norm `IRSharp.influenceNorm` in place of the crude `dobrushinNorm`.

## Definitions

* `GoodASharp Adm r ρ ε n β`: `ThreeRegionLoop.GoodA` with `dobrushinNorm h ≤ θ` replaced by
  `influenceNorm h ≤ ρ`. No single-link oscillation budget, matching the proved sharp IR claim
  `IRSharp.IRClaimSharpNoBudget` (`IRSharp.NoBudget.irClaimSharpNoBudget_eventually`).
* `ReverseMiddleArrow Adm κw r ρ ε n` (**open**): `∀ β ≥ 0, GoodB Adm κw β → GoodASharp … β`.
* `ReverseMiddleArrowCrude Adm κw r θ ε n`: the same with the crude node `GoodA … θ`.
* `ConditionalRGLegSharp Adm κw r ρ ε n`: the sharp / no-budget analogue of
  `ThreeRegionLoop.ConditionalRGLeg`, written with the UV node `NodeUV β` as its hypothesis.

## Honest content of the equivalences (proved in `ReverseMiddleArrow.lean`)

The UV node is `NodeUV β := 0 ≤ β`; it carries no information beyond the coupling. So the
"conditional RG leg UV → A given the a-priori bound at B" and the "reverse middle arrow B → A
at the same β" are the **same proposition**:

* `ReverseMiddleArrowCrude ↔ ConditionalRGLeg` and `ReverseMiddleArrow ↔ ConditionalRGLegSharp`
  hold by unfolding (`Iff.rfl`), at identical `(Adm, κw, r, θ or ρ, ε, n)`. No constants move.
* Crude ⇒ sharp with `ρ = θ/2` (`influenceNorm ≤ dobrushinNorm / 2`). The converse does **not**
  follow from the definitions: `influenceNorm` does not control the single-link oscillation
  (an additive density has `influenceNorm = 0` and arbitrary `dobrushinNorm`). So the sharp arrow
  is the weaker requirement, and that is why it pairs with the IR claim that is actually proved.

So the open leg of the loop is exactly the reverse middle arrow. The decomposition relocates
the difficulty; it does not reduce it (cf. `ThreeRegionLoop.conditionalRGLeg_of_global`).

## Caution: node A has no locality content

`Represents` matches only `log Z` at the sides `M n`, `M (2n)` up to a free vacuum density `c`.
A constant density (`influenceNorm = 0`) is therefore a valid node-A witness exactly when the bare
cube deficit at side `M n` is at most `ε` (`ReverseMiddle.Degeneracy.goodASharp_of_deficit`), and
the arrow is, up to the constants `ε` versus `1/200 - δ + 17 ε`, **deficit improvement inside the
admissible window** (`Degeneracy.reverseMiddleArrow_of_deficitImprovement`,
`Degeneracy.deficitImprovement_of_reverseMiddleArrow`). Without a budget and with `κw ≤ 1/200` it
is a theorem for dyadic `n` (`Degeneracy.reverseMiddleArrow_noBudget_dyadic`); with a constant
budget it is false (`Degeneracy.not_reverseMiddleArrow_constBudget`). A locality-carrying node A
is `ReverseMiddle.GoodAStrong` (`NovemberBridge.ReverseMiddleArrowStrongTarget`).

scope: "exploratory_research". classification: definitions + open target Props.
what_it_does_not_establish:
- Does NOT prove `ReverseMiddleArrow` for any `(Adm, κw, r, ρ, ε, n)` with `0 ≤ κw`.
- Does NOT prove that the sharp arrow implies the crude one.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.ReverseMiddle

open MathIR.YM.SU2WilsonBoxPurity MathIR.YM.CanonicalStrongCouplingMixing
open NovemberBridge.TwoChainEndpoint NovemberBridge.ThreeRegionLoop NovemberBridge.IRSharp

/-- **Node A, sharp.** `ThreeRegionLoop.GoodA` with the sharp influence norm `influenceNorm h ≤ ρ`
in place of `dobrushinNorm h ≤ θ` (no single-link oscillation budget).

Caution: `Represents` is a `log Z` match with a free vacuum density, so a constant density is a
witness whenever `cubeDeficit (M n) β ≤ ε` (`Degeneracy.goodASharp_of_deficit`). The node carries
no locality content; see `GoodAStrong` for a measure-level version. -/
def GoodASharp (Adm : Admissible) (r : ℕ) (ρ ε : ℝ) (n : ℕ) [NeZero n] [NeZero (2 * n)]
    (β : ℝ) : Prop :=
  ∃ (M : ℕ) (h : LocalObs4D) (c : ℝ), 1 ≤ M ∧ Adm β (M * n) ∧ SuppInBox h r ∧
    influenceNorm h ≤ ρ ∧ Represents (M * n) β h n c ε ∧ Represents (M * (2 * n)) β h (2 * n) c ε

/-- **Reverse middle arrow `B → A` (open).** At every coupling `β ≥ 0`, the weak a-priori bound
`GoodB Adm κw β` at node B yields a blocked effective density at node A, at the same `β` and the
same admissibility, in the sharp regime `influenceNorm h ≤ ρ` with representation error `ε`.

Caution: by `Degeneracy.reverseMiddleArrow_of_deficitImprovement` and
`Degeneracy.deficitImprovement_of_reverseMiddleArrow` this is, up to constants, deficit
improvement within the admissible window (`GoodB κw β ⇒` small `cubeDeficit (M n) β` at an
admissible `M n`). The locality-carrying version is `ReverseMiddleArrowStrong`. -/
def ReverseMiddleArrow (Adm : Admissible) (κw : ℝ) (r : ℕ) (ρ ε : ℝ) (n : ℕ) [NeZero n]
    [NeZero (2 * n)] : Prop :=
  ∀ β, 0 ≤ β → GoodB Adm κw β → GoodASharp Adm r ρ ε n β

/-- The reverse middle arrow with the crude node `GoodA` (Dobrushin norm `≤ θ`). -/
def ReverseMiddleArrowCrude (Adm : Admissible) (κw : ℝ) (r : ℕ) (θ ε : ℝ) (n : ℕ) [NeZero n]
    [NeZero (2 * n)] : Prop :=
  ∀ β, 0 ≤ β → GoodB Adm κw β → GoodA Adm r θ ε n β

/-- **Sharp conditional RG leg** (UV → A given the a-priori bound at B), the sharp / no-budget
analogue of `ThreeRegionLoop.ConditionalRGLeg`. -/
def ConditionalRGLegSharp (Adm : Admissible) (κw : ℝ) (r : ℕ) (ρ ε : ℝ) (n : ℕ) [NeZero n]
    [NeZero (2 * n)] : Prop :=
  ∀ β, NodeUV β → GoodB Adm κw β → GoodASharp Adm r ρ ε n β

end NovemberBridge.ReverseMiddle

end
