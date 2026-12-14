import NovemberBridge.HistoryFreeEnergyComparison
import MathIR.YM.CubeSeedSharpAllSides

/-! # (S1) + (S2) without the vendor history

The (S2) reduction in `HistoryFreeEnergyComparison` is stated about vendor `History` objects,
which are not grounded. Its cube-seed core, `cubeSeed_of_reference_and_comparison`, needs only
a Wilson family as data (periods, denominators, couplings) and our own `cubeDeficit`
(`MathIR.YM.SU2WilsonBoxPurity`). This file states (S1) + (S2) directly on an explicit coupling
schedule `β : ℕ → ℝ` and denominators `den : ℕ → ℕ`:
* the coupling does not depend on the period by construction, so (M1) does not arise;
* (S1): the cube of physical side `m` at the reference cutoff `K₀` has deficit at most `s₀`;
* (S2): along the schedule, the deficit at cutoff `N ≥ K₀` stays within `e` of the reference.

`cubeSeed_of_groundedTarget` feeds this to `cubeSeed_of_reference_and_comparison`.

**The target alone is satisfiable at constant strong coupling.**
`groundedTarget_of_constant_strong` proves it for the constant schedule `β ≤ 1/16000` with
dyadic denominators, from `dyadic_sharp_from_two`. That witness has a lattice gap at every
cutoff but describes no continuum Yang–Mills theory: the coupling never grows. Any grounded
statement of (S1) + (S2) must therefore carry an asymptotic-freedom clause. The minimal one is
`AsymptoticallyFree β` (the coupling tends to infinity), and the realistic one ties `β N` to
`log (den N)` at the one-loop rate. Neither is supplied here, and the vendor `MatchedRun` was
what carried it.

scope: "exploratory_research". classification: target statement + degenerate witness.
what_it_does_not_establish:
- Does NOT prove (S1) or (S2) for any asymptotically free schedule.
- Does NOT build the continuum limit. `HasMassGap` for the continuum still goes through the
  vendor wrapper.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.GroundedCubeSeedTarget

open Filter MathIR.YM.SU2WilsonBoxPurity

/-- (S1) + (S2) on an explicit, period-independent coupling schedule. -/
def Target (den : ℕ → ℕ) (β : ℕ → ℝ) (m K₀ : ℕ) (s₀ e : ℝ) : Prop :=
  cubeDeficit (m * den K₀) (β K₀) ≤ s₀ ∧
  (∀ N, K₀ ≤ N → |cubeDeficit (m * den N) (β N) - cubeDeficit (m * den K₀) (β K₀)| ≤ e) ∧
  s₀ + e ≤ 1/200

/-- Minimal asymptotic-freedom guard: the bare coupling grows without bound. -/
def AsymptoticallyFree (β : ℕ → ℝ) : Prop := Tendsto β atTop atTop

/-- The grounded target feeds the cube-seed composer for any Wilson family whose couplings
and denominators follow the schedule. -/
theorem cubeSeed_of_groundedTarget {g : YangMills.GaugeGroup} (W : YangMills.WilsonFamily g)
    {den : ℕ → ℕ} {β : ℕ → ℝ} (hβ : ∀ N p, W.beta N p = β N)
    (hden : ∀ N, (W.denominator N).val = den N)
    {J : ℕ → ℕ} (hJ : StrictMono J) {m : ℕ} (hm : 1 ≤ m) {K₀ : ℕ} {s₀ e : ℝ}
    (hT : Target den β m K₀ s₀ e) :
    ∃ᶠ j in atTop, ∃ᶠ N in atTop,
      let p := J j
      let l := (W.period p * W.denominator N).val
      ∃ L : ℕ, 2 ≤ L ∧ L ≤ l ∧ W.mesh N * (L : ℝ) ≤ (m : ℝ) ∧
        cubeDeficit L (W.beta N p) ≤ 1/200 := by
  obtain ⟨h1, h2, hb⟩ := hT
  refine HistoryFreeEnergyComparison.cubeSeed_of_reference_and_comparison W hJ hm
    (K₀ := K₀) (s₀ := s₀) (e := e) ?_ ?_ hb
  · intro p _
    rw [hβ, hden]; exact h1
  · intro p _ N hN
    rw [hβ, hβ, hden, hden]; exact h2 N hN

/-- **Degenerate witness.** At constant coupling `β ≤ 1/16000`, with dyadic denominators and
physical side `2`, the grounded target holds. -/
theorem groundedTarget_of_constant_strong {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1/16000)
    (hsmall : 3 * (73728 * β ^ 2) ≤ 1/200) (K₀ : ℕ) :
    Target (fun N => 2 ^ N) (fun _ => β) 2 K₀
      (73728 * β ^ 2) (2 * (73728 * β ^ 2)) := by
  have hb (N : ℕ) : 0 ≤ cubeDeficit (2 * 2 ^ N) β ∧
      cubeDeficit (2 * 2 ^ N) β ≤ 73728 * β ^ 2 := by
    have hd := MathIR.YM.CubeSeedSharpAllSides.dyadic_sharp_from_two h0 h1 N
    rw [mul_comm (2 ^ N) 2] at hd
    have hL : 2 ≤ 2 * 2 ^ N := by
      have := Nat.one_le_two_pow (n := N); omega
    exact ⟨cubeDeficit_nonneg hL h0, by linarith⟩
  refine ⟨(hb K₀).2, fun N _ => ?_, by linarith⟩
  have hN := hb N
  have hK := hb K₀
  rw [abs_le]
  constructor <;> linarith [hN.1, hN.2, hK.1, hK.2]

/-- The degenerate witness is not asymptotically free. -/
theorem constant_not_asymptoticallyFree (β : ℝ) : ¬ AsymptoticallyFree (fun _ : ℕ => β) := by
  intro h
  obtain ⟨N, hN⟩ := (h.eventually (eventually_gt_atTop β)).exists
  exact lt_irrefl _ hN

end NovemberBridge.GroundedCubeSeedTarget

end

#print axioms NovemberBridge.GroundedCubeSeedTarget.cubeSeed_of_groundedTarget
#print axioms NovemberBridge.GroundedCubeSeedTarget.groundedTarget_of_constant_strong
#print axioms NovemberBridge.GroundedCubeSeedTarget.constant_not_asymptoticallyFree
