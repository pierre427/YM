import NovemberBridge.IRClaimSharpTarget

/-! # Sharp IR/UV claims without the single-link oscillation budget

`IRClaimSharp r ρ L δ n` and `UVClaimSharp r ρ L …` carry a bound `Σ_{s ∈ supp h} linkOsc h s ≤ L`.
The budget is an artifact of the proof: the single-link (additive) part of `h` has
`influenceNorm = 0`, arbitrary oscillation and no deficit. This file states the claims without it.

* `IRClaimSharpNoBudget r ρ δ n`: every density of range `≤ r` with `influenceNorm h ≤ ρ` has
  `effDeficit h n ≤ 1/200 - δ`. **Proved** for `ρ < 1`, `n ≥ n₀(r, ρ, δ)` in
  `IRSharp.NoBudget.irClaimSharpNoBudget_eventually` (`NovemberBridge.IRClaimSharpNoBudget`).
* `UVClaimSharpNoBudget R r ρ ε Llo Lhi n`: `UVClaimSharp` without the oscillation clause.
  **Open.** It is the RG leg of the sharp route: reach `influenceNorm < 1` at range `r`.

scope: "exploratory_research". classification: definitions + open target Props.
what_it_does_not_establish:
- Does NOT prove `UVClaimSharpNoBudget` for any run.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.IRSharp

open Filter MathIR.YM.SU2WilsonBoxPurity MathIR.YM.CanonicalStrongCouplingMixing
open NovemberBridge.TwoChainEndpoint

/-- **Sharp IR claim without an oscillation budget.** Proved for `ρ < 1` and `n ≥ n₀(r, ρ, δ)`
in `IRSharp.NoBudget.irClaimSharpNoBudget_eventually`. -/
def IRClaimSharpNoBudget (r : ℕ) (ρ δ : ℝ) (n : ℕ) [NeZero n] [NeZero (2 * n)] : Prop :=
  ∀ h : LocalObs4D, SuppInBox h r → influenceNorm h ≤ ρ → effDeficit h n ≤ 1/200 - δ

/-- **Sharp UV claim without an oscillation budget (open).** `UVClaimSharp` with the clause
`Σ linkOsc h ≤ L` removed: the only regime condition on the effective density is
`influenceNorm h ≤ ρ`. -/
def UVClaimSharpNoBudget (R : Run) (r : ℕ) (ρ ε Llo Lhi : ℝ) (n : ℕ) [NeZero n]
    [NeZero (2 * n)] : Prop :=
  ∀ᶠ N in atTop, ∃ (M : ℕ) (h : LocalObs4D) (c : ℝ),
    1 ≤ M ∧ SuppInBox h r ∧ influenceNorm h ≤ ρ ∧
    Llo ≤ R.a N * ((M * n : ℕ) : ℝ) ∧ R.a N * ((M * n : ℕ) : ℝ) ≤ Lhi ∧
    Represents (M * n) (R.β N) h n c ε ∧ Represents (M * (2 * n)) (R.β N) h (2 * n) c ε

end NovemberBridge.IRSharp

end
