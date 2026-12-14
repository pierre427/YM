import NovemberBridge.TwoChainEndpointTarget

/-! # Three-region loop: a bootstrap skeleton for the SU(2) lattice mass gap (open Props)

The loop is `UV → A → IR → B → UV`, with the matching `A ↔ B`.

* **UV.** The bare Wilson theory at coupling `β ≥ 0` on the lattice.
* **A.** A blocked effective local action at a middle scale: block factor `M`, coarse torus side
  `n`, a finite-range density `h` that represents the bare cubes of sides `M n` and `M (2n)`
  up to a vacuum term and error `ε` in `log Z` (`GoodA`).
* **IR.** The effective theory is in a Dobrushin regime, `dobrushinNorm h ≤ θ`; the IR claim
  (`TwoChainEndpoint.IRClaim r θ δ n`, β-independent) bounds its cube deficit by `1/200 - δ`.
* **B.** A middle-scale finite-size quantity is small: some admissible lattice side `L` has
  `cubeDeficit L β ≤ κ` (`GoodB Adm κ β`).

Legs:

* `A ↔ B` (proved: `TwoChainEndpoint.cubeDeficit_le_effDeficit`). The vacuum energy cancels in the
  deficit, so `cubeDeficit (M n) β ≤ effDeficit h n + 17 ε`.
* `A → IR → B` (open `IRClaim`, imported as a hypothesis). With the matching:
  `GoodA ∧ IRClaim ⇒ GoodB (1/200 - δ + 17 ε)`.
* `B → UV` (`FeedbackLeg`, new). A strong bound `κs` at `β` gives an a-priori bound with a worse
  constant `κw > κs` at every `β' ∈ [β, β + Δ β]`, at an admissible side.
* `UV → A` (`ConditionalRGLeg`, new). The RG step at `β'`, *conditional* on the a-priori bound
  `GoodB Adm κw β'`. It is weaker than the unconditional `UVClaim`, which assumes nothing.
* `UniformStep Δ` / `LocallyUniformStep Δ`: the coupling step is bounded below (globally, or on
  each compact `[0, B]`). The bootstrap only needs the local version.

One turn takes the weak constant `κw` back to `κs ≥ 1/200 - δ + 17 ε` with `κs < κw`
(`ThreeRegionLoop.improving`), at a larger coupling. See `ThreeRegionLoop.lean` for the induction.

## Admissible sides (the scale budget)

`Adm : ℝ → ℕ → Prop` says which lattice sides count at coupling `β`. Two choices matter:

* `noBudget`: every side. Then `GoodB noBudget κ β` (κ ≤ 1/200) is the *lattice* gap at coupling
  `β` in lattice units, uniform in the spatial volume. Already open for large `β`.
* `budget Λ`: even sides `4 ≤ L ≤ Λ β`. With `Λ β = Lphys / a(β)` this is a fixed physical window,
  and the bootstrap feeds the cutoff-uniform `CoreSeed` along a `Run`
  (`ThreeRegionLoop.coreSeed_of_budget_bootstrap`; the explicit extra hypothesis is
  `a_N · Λ(β_N) ≤ Lphys` eventually).

With a budget, `FeedbackLeg` is **proved** in `ThreeRegionLoop.feedbackLeg_budget`: at fixed even
side `L`, `|∂β cubeDeficit L β| ≤ 192 L^4` (exact derivative formula of `DobrushinCubeSeed` and
`|⟨½ tr U_p⟩| ≤ 1`), so `Δ β = (κw - κs)/(192 Λ(β)^4)` works, and it is locally uniform when
`Λ` is monotone. In the budgeted loop the only open legs are `ConditionalRGLeg` and `IRClaim`.

## Loop holonomy

Each leg moves a numerical bound from one node to the next. Model the legs as maps on bound
space `ℝ → ℝ`: `fUV` (UV → A: a-priori constant `κw` ↦ representation error `ε`), `fA` (A → IR:
`ε` ↦ the bound fed to the IR node), `fIR` (IR → B: ↦ deficit bound delivered at B), `fB`
(B → UV: `κs` ↦ `κw` at the shifted coupling). Starting at B, one turn is the composite
`loopHolonomy fB fUV fA fIR = fIR ∘ fA ∘ fUV ∘ fB`. In the concrete loop:
`fB κ = κ + 192 Λ^4 Δ` (Lipschitz feedback), `fUV` is the open RG map, and the matching
plus IR give `fIR (fA ε) = 1/200 - δ + 17 ε`. The bootstrap condition is
`loopHolonomy κs ≤ κs` (`Improves`: strict `<`). A **flat** loop (holonomy = identity, e.g. a
loop made of the `A ↔ B` re-expression alone, which is an equality of the same quantity up to
the vacuum constant) gives no gain (`ThreeRegionLoop.not_improves_of_flat`): the gain must come
from legs that are not re-expressions, here the IR contraction (`effDeficit ≤ 1/200 - δ`) and
the RG step that must produce an `ε ≪ δ` from the weak input `κw`.

## Honesty notes

* `ConditionalRGLeg` is open and carries the crossover, as `UVClaim` does. Its only extra input is
  a bound on one free-energy difference at one scale; that gives no pointwise (large-field)
  control. `ThreeRegionLoop.conditionalRGLeg_of_global` shows the global conclusion implies the
  leg (constant-density witness), so the decomposition relocates the difficulty.
* With `noBudget` and `κw ≤ 1/200` the RG leg is not needed: cube doubling at fixed `β`
  (`cubeDeficit_doubling_sharp`) already sharpens `κw` to `100 κw²`
  (`ThreeRegionLoop.goodB_noBudget_sharpen`). The RG leg has content only for `κw > 1/200`, or
  with a budget (doubling the side escapes the budget).
* The base case is grounded: `GoodB (budget Λ) κ 0` holds exactly (`cubeDeficit 4 0 = 0`), and
  `GoodB noBudget κ β` holds on the whole Dobrushin range `0 ≤ β < artanh(1/18)`
  (`DobrushinCubeSeed.exists_cubeDeficit_lt`).

## Compact 4D U(1): where the loop must break

4D compact U(1) Wilson theory has a (weakly first-order) transition at `β_c = 1.0111331(21)` (Arnold–Bunk–Lippert–Schilling, Nucl. Phys. B Proc. Suppl. 119 (2003) 864); above it the
photon is massless and the cube deficit does not become small at any side. All definitions here
are SU(2)-specific, so this is an argument, not a theorem. The U(1) analogs of `IRClaim`, the
`A ↔ B` matching and the Lipschitz feedback all hold (none uses the group beyond compactness and
`|½ tr| ≤ 1`; the Lipschitz constant only needs a bounded plaquette). So the U(1) failure must sit
in `ConditionalRGLeg`: for `β'` just above `β_c`, `GoodB κw β'` still holds at a fixed side by
continuity, but no finite-range density in a Dobrushin regime represents the U(1) cubes, because
that would force exponential clustering of block observables against the massless photon.
Read as a step size: the largest `Δ(β)` for which a whole turn succeeds tends to `0` as
`β ↑ β_c`, so `LocallyUniformStep` (and `UniformStep`) fails on `[0, β_c]`. In the unbudgeted loop
this also shows up in the feedback: if the side needed at `β` blows up near `β_c`, the
Lipschitz step `(κw - κs)/(192 L^4)` shrinks to `0`. For SU(2) the conjecture is that no such
`β_c` exists; the lattice side needed grows like `exp((3π²/11) β)`, which is locally bounded and
so compatible with `LocallyUniformStep` but not with a fixed-side `UniformStep`.

scope: "exploratory_research". classification: target statements (open Props) + definitions.
what_it_does_not_establish:
- Does NOT prove `ConditionalRGLeg`, `IRClaim`, or the unbudgeted `FeedbackLeg`.
- Does NOT prove the U(1) statements above.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.ThreeRegionLoop

open MathIR.YM.SU2WilsonBoxPurity MathIR.YM.CanonicalStrongCouplingMixing
open MathIR.YM.SU2WilsonPhysicalMixingAndGap (Link4D)
open MathIR.Bridge.CompactGroupOSInstantiation
open NovemberBridge.TwoChainEndpoint

/-- Admissible lattice sides at each coupling (the scale budget). -/
abbrev Admissible := ℝ → ℕ → Prop

/-- Every side is admissible: the lattice-units (fixed-`β`) version of the loop. -/
def noBudget : Admissible := fun _ _ => True

/-- Even sides `4 ≤ L ≤ Λ β`. With `Λ β = Lphys / a(β)` this is a physical window. -/
def budget (Λ : ℝ → ℝ) : Admissible := fun β L => Even L ∧ 4 ≤ L ∧ (L : ℝ) ≤ Λ β

/-- **Node UV.** The bare Wilson theory at coupling `β` (always present for `β ≥ 0`). -/
def NodeUV (β : ℝ) : Prop := 0 ≤ β

/-- **Node B.** Some admissible side `L ≥ 2` has `cubeDeficit L β ≤ κ`. -/
def GoodB (Adm : Admissible) (κ β : ℝ) : Prop :=
  ∃ L : ℕ, 2 ≤ L ∧ Adm β L ∧ cubeDeficit L β ≤ κ

/-- **Node A.** A blocked effective local action at coupling `β`: block factor `M ≥ 1` with
admissible bare side `M n`, a density `h` of range `≤ r` in the Dobrushin regime
`dobrushinNorm h ≤ θ`, representing the bare cubes of sides `M n` and `M (2n)` on the coarse tori
of sides `n`, `2n` with one vacuum density `c` and error `ε`. (The IR condition `θ` is carried by
the node so that `IRClaim` can be applied to `h`.)

Caution: `Represents` matches only `log Z` with a free vacuum density `c`. A constant density
(`dobrushinNorm = 0`) is a witness whenever `cubeDeficit (M n) β ≤ ε` (see
`conditionalRGLeg_of_global` and `ReverseMiddle.Degeneracy.goodASharp_of_deficit`), so this node
carries no locality content: legs into it are deficit statements within the budget. -/
def GoodA (Adm : Admissible) (r : ℕ) (θ ε : ℝ) (n : ℕ) [NeZero n] [NeZero (2 * n)] (β : ℝ) :
    Prop :=
  ∃ (M : ℕ) (h : LocalObs4D) (c : ℝ), 1 ≤ M ∧ Adm β (M * n) ∧ SuppInBox h r ∧
    dobrushinNorm h ≤ θ ∧ Represents (M * n) β h n c ε ∧ Represents (M * (2 * n)) β h (2 * n) c ε

/-- **Node IR.** The imported open IR claim (β-independent). -/
def NodeIR (r : ℕ) (θ δ : ℝ) (n : ℕ) [NeZero n] [NeZero (2 * n)] : Prop := IRClaim r θ δ n

/-- **Leg B → UV (feedback, open without a budget).** A strong deficit bound `κs` at `β` gives the
a-priori bound with worse constant `κw` at every `β' ∈ [β, β + Δ β]`. With `budget Λ`, `Λ`
monotone, it is proved (`ThreeRegionLoop.feedbackLeg_budget`). -/
def FeedbackLeg (Adm : Admissible) (κs κw : ℝ) (Δ : ℝ → ℝ) : Prop :=
  ∀ β, 0 ≤ β → GoodB Adm κs β → ∀ β', β ≤ β' → β' ≤ β + Δ β → GoodB Adm κw β'

/-- **Leg UV → A (conditional RG step, open).** At every coupling, the a-priori bound
`GoodB Adm κw β` yields a blocked effective action in the Dobrushin regime with error `ε`.
This is the crossover leg. -/
def ConditionalRGLeg (Adm : Admissible) (κw : ℝ) (r : ℕ) (θ ε : ℝ) (n : ℕ) [NeZero n]
    [NeZero (2 * n)] : Prop :=
  ∀ β, 0 ≤ β → GoodB Adm κw β → GoodA Adm r θ ε n β

/-- **Uniform step.** The coupling step is bounded below by one `δ₀ > 0` for all `β ≥ 0`. -/
def UniformStep (Δ : ℝ → ℝ) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ β, 0 ≤ β → δ₀ ≤ Δ β

/-- **Locally uniform step.** On each `[0, B]` the step is bounded below by some `δ₀ > 0`.
This is what the induction needs; it fails exactly when the step shrinks to `0` at a finite
coupling (a transition). -/
def LocallyUniformStep (Δ : ℝ → ℝ) : Prop :=
  ∀ B : ℝ, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ β, 0 ≤ β → β ≤ B → δ₀ ≤ Δ β

/-- One full turn of the loop at constant `κ`: `GoodB κ β ⇒ GoodB κ β'` on `[β, β + Δ β]`. -/
def TurnLeg (Adm : Admissible) (κ : ℝ) (Δ : ℝ → ℝ) : Prop :=
  ∀ β, 0 ≤ β → GoodB Adm κ β → ∀ β', β ≤ β' → β' ≤ β + Δ β → GoodB Adm κ β'

/-- **The three-region loop hypotheses.** Constants: strong `κs ≤ 1/200`, weak `κw > κs`, IR margin
`δ`, RG error `ε`, with `1/200 - δ + 17 ε ≤ κs` (one turn returns at most `κs`). -/
structure Loop (Adm : Admissible) (κs κw : ℝ) (Δ : ℝ → ℝ) (r : ℕ) (θ ε δ : ℝ) (n : ℕ)
    [NeZero n] [NeZero (2 * n)] : Prop where
  two_le_n : 2 ≤ n
  strong : κs ≤ 1/200
  improving : κs < κw
  margin : 1/200 - δ + 17 * ε ≤ κs
  base : GoodB Adm κs 0
  feedback : FeedbackLeg Adm κs κw Δ
  step : LocallyUniformStep Δ
  rg : ConditionalRGLeg Adm κw r θ ε n
  ir : IRClaim r θ δ n

/-! ## Loop holonomy -/

/-- One turn of the loop on bound space, starting and ending at B:
`B → UV` (`fB`), `UV → A` (`fUV`), `A → IR` (`fA`), `IR → B` (`fIR`). -/
def loopHolonomy (fB fUV fA fIR : ℝ → ℝ) : ℝ → ℝ := fun κ => fIR (fA (fUV (fB κ)))

/-- The bootstrap improvement condition: one turn strictly lowers the bound. -/
def Improves (H : ℝ → ℝ) (κ : ℝ) : Prop := H κ < κ

/-- A flat loop: the holonomy is the identity. -/
def Flat (H : ℝ → ℝ) : Prop := ∀ κ, H κ = κ

end NovemberBridge.ThreeRegionLoop

end
