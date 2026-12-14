import NovemberBridge.BidirectionalLoopTarget
import NovemberBridge.TwoLoopBudget

/-! # Cube-deficit seed: definitions and the open targets

Proofs are in `NovemberBridge.CubeDeficitCore`.

**Primary target (open).** `PrimaryTarget`: some `A < ∞` such that at every coupling `β ≥ 0`
an even side `4 ≤ L ≤ twoLoopCap A β` has `cubeDeficit L β ≤ 1/200`. It is
`∃ A, Bidirectional.WeakCouplingBaseTwoLoop A (1/200) 0` (`primaryTarget_iff_weakBase`).

**Seed bookkeeping.**
* `SeedSet β`: the admissible seeds, even `L ≥ 4` with `cubeDeficit L β ≤ 1/200`.
* `minSeed β := sInf (SeedSet β)` (`0` when the set is empty).
* `seedRatio β := minSeed β / twoLoopRate (max β 1)` (`0` when the set is empty).

**The split (proved equivalence `primaryTarget_iff_split`).**
`PrimaryTarget ↔ PointwiseSeed ∧ AsymptoticSeedRatioBounded`, where
* `PointwiseSeed`: for each `β ≥ 0` separately the seed set is nonempty (no uniformity;
  equivalent to the strict version `PointwiseStrictSeed`, `pointwiseSeed_iff_strict`);
* `AsymptoticSeedRatioBounded`: `seedRatio` is bounded on some ray `[β₁, ∞)` (weak coupling only;
  with the junk value `0` for empty seed sets it says nothing about existence).

Both are open. The two conditions are logically independent of each other in form: the first
has no quantitative content, the second no existence content.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.CubeDeficitCore

open MathIR.YM.SU2WilsonBoxPurity NovemberBridge.TwoLoopBudget

/-- Admissible seeds at coupling `β`: even sides `L ≥ 4` with `cubeDeficit L β ≤ 1/200`. -/
def SeedSet (β : ℝ) : Set ℕ := {L | Even L ∧ 4 ≤ L ∧ cubeDeficit L β ≤ 1/200}

/-- Minimal admissible seed side (`0` if there is none). -/
def minSeed (β : ℝ) : ℕ := sInf (SeedSet β)

/-- Minimal seed side in units of the two-loop correlation length (`0` if there is none). -/
def seedRatio (β : ℝ) : ℝ := (minSeed β : ℝ) / twoLoopRate (max β 1)

/-- **Primary target (open).** -/
def PrimaryTarget : Prop :=
  ∃ A : ℝ, ∀ β, 0 ≤ β → ∃ L : ℕ, Even L ∧ 4 ≤ L ∧ (L : ℝ) ≤ twoLoopCap A β ∧
    cubeDeficit L β ≤ 1/200

/-- **Pointwise seed (open).** For each coupling separately some even side `L ≥ 4` has
`cubeDeficit L β ≤ 1/200`. No uniformity in `β`. -/
def PointwiseSeed : Prop := ∀ β, 0 ≤ β → (SeedSet β).Nonempty

/-- Strict form of `PointwiseSeed` (equivalent, `pointwiseSeed_iff_strict`). -/
def PointwiseStrictSeed : Prop :=
  ∀ β, 0 ≤ β → ∃ L : ℕ, Even L ∧ 4 ≤ L ∧ cubeDeficit L β < 1/200

/-- **Asymptotic seed ratio bound (open).** On some weak-coupling ray the minimal seed is at most
a fixed multiple of the two-loop correlation length. -/
def AsymptoticSeedRatioBounded : Prop :=
  ∃ β₁ A : ℝ, ∀ β, β₁ ≤ β → seedRatio β ≤ A

end NovemberBridge.CubeDeficitCore

end
