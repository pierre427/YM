import NovemberBridge.ReverseMiddleArrowTarget
import NovemberBridge.ThreeRegionLoop
import NovemberBridge.IRClaimSharpNoBudget
import NovemberBridge.IRClaimSharp

/-! # The reverse middle arrow is the open leg of the three-region loop

Definitions are in `NovemberBridge.ReverseMiddleArrowTarget`. This file proves:

## 1. The open leg is the reverse middle arrow

* `reverseMiddleArrowCrude_iff_conditionalRGLeg`, `reverseMiddleArrow_iff_conditionalRGLegSharp`:
  `Iff.rfl`. Same `(Adm, κw, r, θ/ρ, ε, n)`; no constant moves. The UV node is only `0 ≤ β`.
* `reverseMiddleArrow_of_conditionalRGLeg`: crude leg at `θ` ⇒ sharp arrow at `ρ = θ/2`
  (`influenceNorm_le_half_dobrushinNorm`). The converse is not claimed (see the Target file).
* `reverseMiddleArrow_mono`: weaker in `κw` (smaller), stronger in `ρ`, `ε` (larger).

## 2. Middle equivalence

* `goodB_of_goodASharp_IR` (proved arrow `A → B`): with `IRClaimSharpNoBudget r ρ δ n`,
  `GoodASharp ρ ε β ⇒ GoodB (1/200 - δ + 17 ε) β`.
* `middle_equiv`: under `ReverseMiddleArrow Adm κw r ρ ε n`, the IR claim and
  `1/200 - δ + 17 ε ≤ κw`, for every `β ≥ 0`: `GoodASharp ρ ε β ↔ GoodB κw β`.
* `reverseMiddleArrow_iff_middleEquiv`: given the IR claim and the same margin,
  `ReverseMiddleArrow ↔ (∀ β ≥ 0, GoodASharp β ↔ GoodB κw β)`. So, with the proved `A → B`, the
  whole leg is "make the middle arrow bidirectional".
* `middleEquiv_eventually`: the IR claim is discharged by
  `IRSharp.NoBudget.irClaimSharpNoBudget_eventually`. For every `r`, `ρ < 1`, `δ < 1/200` there is
  `n₀` such that for every coarse side `n ≥ n₀`, every `Adm`, `κw`, `ε` with
  `1/200 - δ + 17 ε ≤ κw`: `ReverseMiddleArrow ↔ middle equivalence`. No open hypothesis.
* `sharpen_of_reverseMiddleArrow`: the gain the arrow carries. `GoodB κw β ⇒ GoodB κs β` with
  `κs = 1/200 - δ + 17 ε`, at the same `β` and the same admissible sides.

**Constants, exactly.** The equivalence is between `GoodASharp` at `(ρ, ε)` and `GoodB` at one
constant `κw` satisfying `1/200 - δ + 17 ε ≤ κw`; going round `B → A → B` returns the constant
`1/200 - δ + 17 ε`, which is the shift. Admissibility is not shifted: the `A`-side witness has
bare side `M n` admissible at `β`, and `A → B` uses that same side. The coarse side `n` must be
`≥ n₀(r, ρ, δ)` for the IR claim, and `n ≥ 2`.

## 3. The budgeted bootstrap needs only the reverse arrow

* `turnLeg_of_reverseMiddleArrow`, `bootstrap_budget_of_reverseMiddleArrow`: with a monotone
  budget `Λ` (`4 ≤ Λ 0`), the proved Lipschitz feedback, the proved sharp IR claim and the margin,
  `ReverseMiddleArrow (budget Λ) κw r ρ ε n` alone gives `GoodB (budget Λ) κs β` for all `β ≥ 0`.
* `bootstrap_budget_of_reverseMiddleArrow_eventually`: the IR claim discharged for `n ≥ n₀`.

## Non-vacuity filters

* `not_reverseMiddleArrow_of_budget_lt`: with `budget Λ`, `Λ 0 < n` makes the arrow false (the
  base `GoodB (budget Λ) κw 0` holds but `A` needs side `M n ≤ Λ 0`). So item 3 needs
  `n₀ ≤ n ≤ Λ 0`.
* `reverseMiddleArrow_of_neg`: for `κw < 0` the arrow holds vacuously (`cubeDeficit ≥ 0`).
  `pos_of_margin`: the margin `1/200 - δ + 17 ε ≤ κw` with `δ < 1/200`, `ε ≥ 0` forces `κw > 0`,
  so the equivalence theorems never sit on that degenerate case.

scope: "exploratory_research". classification: proved composition; the arrow itself is open.
what_it_does_not_establish:
- Does NOT prove `ReverseMiddleArrow` (nor `ConditionalRGLeg`) for any `κw ≥ 0`.
- Does NOT prove that the sharp arrow implies the crude one.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.ReverseMiddle

open MathIR.YM.SU2WilsonBoxPurity MathIR.YM.CanonicalStrongCouplingMixing
open NovemberBridge.TwoChainEndpoint NovemberBridge.ThreeRegionLoop NovemberBridge.IRSharp

/-! ## 1. The open leg is the reverse middle arrow -/

/-- The crude reverse middle arrow is literally the conditional RG leg. -/
theorem reverseMiddleArrowCrude_iff_conditionalRGLeg {Adm : Admissible} {κw : ℝ} {r : ℕ}
    {θ ε : ℝ} {n : ℕ} [NeZero n] [NeZero (2 * n)] :
    ReverseMiddleArrowCrude Adm κw r θ ε n ↔ ConditionalRGLeg Adm κw r θ ε n :=
  Iff.rfl

/-- The sharp reverse middle arrow is literally the sharp conditional RG leg. -/
theorem reverseMiddleArrow_iff_conditionalRGLegSharp {Adm : Admissible} {κw : ℝ} {r : ℕ}
    {ρ ε : ℝ} {n : ℕ} [NeZero n] [NeZero (2 * n)] :
    ReverseMiddleArrow Adm κw r ρ ε n ↔ ConditionalRGLegSharp Adm κw r ρ ε n :=
  Iff.rfl

/-- Crude node A at `θ` gives sharp node A at `θ/2`. -/
theorem goodASharp_of_goodA {Adm : Admissible} {r : ℕ} {θ ε : ℝ} {n : ℕ} [NeZero n]
    [NeZero (2 * n)] {β : ℝ} (hA : GoodA Adm r θ ε n β) : GoodASharp Adm r (θ / 2) ε n β := by
  obtain ⟨M, h, c, hM, hAdm, hr, hθ, h1, h2⟩ := hA
  exact ⟨M, h, c, hM, hAdm, hr, (influenceNorm_le_half_dobrushinNorm h).trans (by linarith),
    h1, h2⟩

/-- The crude conditional RG leg at `θ` gives the sharp reverse arrow at `ρ = θ/2`. -/
theorem reverseMiddleArrow_of_conditionalRGLeg {Adm : Admissible} {κw : ℝ} {r : ℕ} {θ ε : ℝ}
    {n : ℕ} [NeZero n] [NeZero (2 * n)] (h : ConditionalRGLeg Adm κw r θ ε n) :
    ReverseMiddleArrow Adm κw r (θ / 2) ε n :=
  fun β hβ hB => goodASharp_of_goodA (h β hβ hB)

/-- `GoodB` is monotone in the constant. -/
theorem goodB_mono {Adm : Admissible} {κ κ' β : ℝ} (hκ : κ ≤ κ') (h : GoodB Adm κ β) :
    GoodB Adm κ' β := by
  obtain ⟨L, hL, hAdm, hD⟩ := h
  exact ⟨L, hL, hAdm, hD.trans hκ⟩

/-- `GoodASharp` is monotone in `ρ` and `ε`. -/
theorem goodASharp_mono {Adm : Admissible} {r : ℕ} {ρ ρ' ε ε' : ℝ} {n : ℕ} [NeZero n]
    [NeZero (2 * n)] {β : ℝ} (hρ : ρ ≤ ρ') (hε : ε ≤ ε') (h : GoodASharp Adm r ρ ε n β) :
    GoodASharp Adm r ρ' ε' n β := by
  obtain ⟨M, f, c, hM, hAdm, hr, hf, h1, h2⟩ := h
  exact ⟨M, f, c, hM, hAdm, hr, hf.trans hρ, h1.trans hε, h2.trans hε⟩

/-- The reverse arrow gets easier for a smaller input constant and larger `ρ`, `ε`. -/
theorem reverseMiddleArrow_mono {Adm : Admissible} {κw κw' : ℝ} {r : ℕ} {ρ ρ' ε ε' : ℝ}
    {n : ℕ} [NeZero n] [NeZero (2 * n)] (hκ : κw' ≤ κw) (hρ : ρ ≤ ρ') (hε : ε ≤ ε')
    (h : ReverseMiddleArrow Adm κw r ρ ε n) : ReverseMiddleArrow Adm κw' r ρ' ε' n :=
  fun β hβ hB => goodASharp_mono hρ hε (h β hβ (goodB_mono hκ hB))

/-! ## 2. Middle equivalence -/

/-- **Proved arrow `A → B`** (sharp): matching plus the sharp IR claim without budget. -/
theorem goodB_of_goodASharp_IR {Adm : Admissible} {r n : ℕ} [NeZero n] [NeZero (2 * n)]
    {ρ ε δ β : ℝ} (hn : 2 ≤ n) (hA : GoodASharp Adm r ρ ε n β)
    (hIR : IRClaimSharpNoBudget r ρ δ n) : GoodB Adm (1/200 - δ + 17 * ε) β := by
  obtain ⟨M, h, c, hM, hAdm, hr, hρ, h1, h2⟩ := hA
  refine ⟨M * n, hn.trans (Nat.le_mul_of_pos_left n hM), hAdm, ?_⟩
  have hT := cubeDeficit_le_effDeficit h1 h2
  have hI := hIR h hr hρ
  linarith

/-- **Middle equivalence.** With the reverse arrow, the sharp IR claim and the margin
`1/200 - δ + 17 ε ≤ κw`, node A (sharp, at `ρ, ε`) and node B (at `κw`) are equivalent at
every coupling. -/
theorem middle_equiv {Adm : Admissible} {κw : ℝ} {r n : ℕ} [NeZero n] [NeZero (2 * n)]
    {ρ ε δ : ℝ} (hn : 2 ≤ n) (hIR : IRClaimSharpNoBudget r ρ δ n)
    (hκ : 1/200 - δ + 17 * ε ≤ κw) (hRMA : ReverseMiddleArrow Adm κw r ρ ε n) :
    ∀ β, 0 ≤ β → (GoodASharp Adm r ρ ε n β ↔ GoodB Adm κw β) :=
  fun β hβ => ⟨fun hA => goodB_mono hκ (goodB_of_goodASharp_IR hn hA hIR), hRMA β hβ⟩

/-- **The reverse arrow is exactly the missing half of the middle equivalence.** -/
theorem reverseMiddleArrow_iff_middleEquiv {Adm : Admissible} {κw : ℝ} {r n : ℕ} [NeZero n]
    [NeZero (2 * n)] {ρ ε δ : ℝ} (hn : 2 ≤ n) (hIR : IRClaimSharpNoBudget r ρ δ n)
    (hκ : 1/200 - δ + 17 * ε ≤ κw) :
    ReverseMiddleArrow Adm κw r ρ ε n ↔
      ∀ β, 0 ≤ β → (GoodASharp Adm r ρ ε n β ↔ GoodB Adm κw β) :=
  ⟨middle_equiv hn hIR hκ, fun h β hβ => (h β hβ).mpr⟩

/-- **Middle equivalence with the IR claim discharged.** No open hypothesis: for coarse sides
`n ≥ n₀(r, ρ, δ)`, the reverse arrow is equivalent to the two-sided middle equivalence. -/
theorem middleEquiv_eventually (r : ℕ) {ρ δ : ℝ} (hρ : ρ < 1) (hδ : δ < 1 / 200) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n] [NeZero (2 * n)], n₀ ≤ n →
      ∀ (Adm : Admissible) (κw ε : ℝ), 1/200 - δ + 17 * ε ≤ κw →
        (ReverseMiddleArrow Adm κw r ρ ε n ↔
          ∀ β, 0 ≤ β → (GoodASharp Adm r ρ ε n β ↔ GoodB Adm κw β)) := by
  obtain ⟨n₀, hn₀⟩ := NoBudget.irClaimSharpNoBudget_eventually r hρ hδ
  refine ⟨max n₀ 2, fun n _ _ hn Adm κw ε hκ => ?_⟩
  exact reverseMiddleArrow_iff_middleEquiv (le_of_max_le_right hn)
    (hn₀ n (le_of_max_le_left hn)) hκ

/-- **The gain carried by the arrow.** Round trip `B → A → B` at fixed `β` and fixed sides
sharpens `κw` to `1/200 - δ + 17 ε`. -/
theorem sharpen_of_reverseMiddleArrow {Adm : Admissible} {κw : ℝ} {r n : ℕ} [NeZero n]
    [NeZero (2 * n)] {ρ ε δ β : ℝ} (hn : 2 ≤ n) (hβ : 0 ≤ β)
    (hIR : IRClaimSharpNoBudget r ρ δ n) (hRMA : ReverseMiddleArrow Adm κw r ρ ε n)
    (hB : GoodB Adm κw β) : GoodB Adm (1/200 - δ + 17 * ε) β :=
  goodB_of_goodASharp_IR hn (hRMA β hβ hB) hIR

/-! ## 3. The budgeted bootstrap needs only the reverse arrow -/

/-- Feedback + reverse arrow + sharp IR + margin give one full turn at the strong constant. -/
theorem turnLeg_of_reverseMiddleArrow {Adm : Admissible} {κs κw : ℝ} {Δ : ℝ → ℝ} {r n : ℕ}
    [NeZero n] [NeZero (2 * n)] {ρ ε δ : ℝ} (hn : 2 ≤ n) (hmargin : 1/200 - δ + 17 * ε ≤ κs)
    (hF : FeedbackLeg Adm κs κw Δ) (hRMA : ReverseMiddleArrow Adm κw r ρ ε n)
    (hIR : IRClaimSharpNoBudget r ρ δ n) : TurnLeg Adm κs Δ := by
  intro β hβ hB β' h1 h2
  exact goodB_mono hmargin
    (sharpen_of_reverseMiddleArrow hn (hβ.trans h1) hIR hRMA (hF β hβ hB β' h1 h2))

/-- **Budgeted bootstrap from the reverse arrow.** Monotone budget, proved feedback, sharp IR,
margin: `ReverseMiddleArrow (budget Λ)` gives `GoodB (budget Λ) κs β` at every `β ≥ 0`. -/
theorem bootstrap_budget_of_reverseMiddleArrow {Λ : ℝ → ℝ} (hΛ : Monotone Λ) (hΛ0 : 4 ≤ Λ 0)
    {κs κw : ℝ} {r n : ℕ} [NeZero n] [NeZero (2 * n)] {ρ ε δ : ℝ} (hn : 2 ≤ n)
    (hκs0 : 0 ≤ κs) (hκ : κs < κw) (hmargin : 1/200 - δ + 17 * ε ≤ κs)
    (hRMA : ReverseMiddleArrow (budget Λ) κw r ρ ε n) (hIR : IRClaimSharpNoBudget r ρ δ n) :
    ∀ β, 0 ≤ β → GoodB (budget Λ) κs β :=
  goodB_all_of_turn (goodB_budget_zero hΛ0 hκs0)
    (turnLeg_of_reverseMiddleArrow hn hmargin (feedbackLeg_budget hΛ) hRMA hIR)
    (locallyUniformStep_budget hΛ (by linarith) hκ)

/-- The budgeted bootstrap with the IR claim discharged: only the reverse arrow is assumed. -/
theorem bootstrap_budget_of_reverseMiddleArrow_eventually (r : ℕ) {ρ δ : ℝ} (hρ : ρ < 1)
    (hδ : δ < 1 / 200) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n] [NeZero (2 * n)], n₀ ≤ n →
      ∀ {Λ : ℝ → ℝ}, Monotone Λ → 4 ≤ Λ 0 → ∀ {κs κw ε : ℝ}, 0 ≤ κs → κs < κw →
        1/200 - δ + 17 * ε ≤ κs → ReverseMiddleArrow (budget Λ) κw r ρ ε n →
          ∀ β, 0 ≤ β → GoodB (budget Λ) κs β := by
  obtain ⟨n₀, hn₀⟩ := NoBudget.irClaimSharpNoBudget_eventually r hρ hδ
  refine ⟨max n₀ 2, fun n _ _ hn Λ hΛ hΛ0 κs κw ε hκs0 hκ hm hRMA => ?_⟩
  exact bootstrap_budget_of_reverseMiddleArrow hΛ hΛ0 (le_of_max_le_right hn) hκs0 hκ hm hRMA
    (hn₀ n (le_of_max_le_left hn))

/-! ## Non-vacuity filters -/

/-- **Excluded sector.** With `budget Λ` and `Λ 0 < n` the reverse arrow is false. -/
theorem not_reverseMiddleArrow_of_budget_lt {Λ : ℝ → ℝ} (hΛ0 : 4 ≤ Λ 0) {κw : ℝ}
    (hκw : 0 ≤ κw) {r n : ℕ} [NeZero n] [NeZero (2 * n)] {ρ ε : ℝ} (hlt : Λ 0 < n) :
    ¬ ReverseMiddleArrow (budget Λ) κw r ρ ε n := by
  intro hRMA
  obtain ⟨M, h, c, hM, hAdm, -⟩ := hRMA 0 le_rfl (goodB_budget_zero hΛ0 hκw)
  obtain ⟨-, -, hle⟩ := hAdm
  have : (n : ℝ) ≤ ((M * n : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left n hM
  linarith

/-- **Degenerate case.** For `κw < 0` the arrow holds vacuously: `GoodB κw β` is false. -/
theorem reverseMiddleArrow_of_neg {Adm : Admissible} {κw : ℝ} (hκw : κw < 0) {r : ℕ}
    {ρ ε : ℝ} {n : ℕ} [NeZero n] [NeZero (2 * n)] : ReverseMiddleArrow Adm κw r ρ ε n := by
  intro β hβ hB
  obtain ⟨L, hL, -, hD⟩ := hB
  have := cubeDeficit_nonneg hL hβ
  exact absurd (this.trans hD) (not_le.mpr hκw)

/-- The margin of the middle equivalence excludes the degenerate case. -/
theorem pos_of_margin {κw ε δ : ℝ} (hδ : δ < 1 / 200) (hε : 0 ≤ ε)
    (hκ : 1/200 - δ + 17 * ε ≤ κw) : 0 < κw := by
  linarith

end NovemberBridge.ReverseMiddle

end

#print axioms NovemberBridge.ReverseMiddle.reverseMiddleArrowCrude_iff_conditionalRGLeg
#print axioms NovemberBridge.ReverseMiddle.reverseMiddleArrow_iff_conditionalRGLegSharp
#print axioms NovemberBridge.ReverseMiddle.goodASharp_of_goodA
#print axioms NovemberBridge.ReverseMiddle.reverseMiddleArrow_of_conditionalRGLeg
#print axioms NovemberBridge.ReverseMiddle.goodB_mono
#print axioms NovemberBridge.ReverseMiddle.goodASharp_mono
#print axioms NovemberBridge.ReverseMiddle.reverseMiddleArrow_mono
#print axioms NovemberBridge.ReverseMiddle.goodB_of_goodASharp_IR
#print axioms NovemberBridge.ReverseMiddle.middle_equiv
#print axioms NovemberBridge.ReverseMiddle.reverseMiddleArrow_iff_middleEquiv
#print axioms NovemberBridge.ReverseMiddle.middleEquiv_eventually
#print axioms NovemberBridge.ReverseMiddle.sharpen_of_reverseMiddleArrow
#print axioms NovemberBridge.ReverseMiddle.turnLeg_of_reverseMiddleArrow
#print axioms NovemberBridge.ReverseMiddle.bootstrap_budget_of_reverseMiddleArrow
#print axioms NovemberBridge.ReverseMiddle.bootstrap_budget_of_reverseMiddleArrow_eventually
#print axioms NovemberBridge.ReverseMiddle.not_reverseMiddleArrow_of_budget_lt
#print axioms NovemberBridge.ReverseMiddle.reverseMiddleArrow_of_neg
#print axioms NovemberBridge.ReverseMiddle.pos_of_margin
