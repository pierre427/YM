import NovemberBridge.ThreeRegionLoop

/-! # Two-loop size cap and the physical-scale clause of the budgeted loop

`ThreeRegionLoop.uniformGap_of_budget_loop` needs, besides the open RG and IR legs, a monotone
budget `Λ` with `4 ≤ Λ 0` and the run-scale clause `∀ᶠ N, a_N · Λ(β_N) ≤ Lphys`. This file
supplies concrete caps and says exactly what the run must satisfy for each.

## Conventions

SU(2), Wilson coupling `β = 4/g²`. `b₀ = 11/(24π²)`, `b₁ = 17/(96π⁴)` (Caswell, PRL 33 (1974) 244; Jones, NPB 75 (1974) 531), so
`1/(2 b₀ g²) = (3π²/11) β`, `b₀ g² = 11/(6π² β)`, `b₁/(2 b₀²) = 51/121`. The two-loop relation
`a Λ_L = exp(-1/(2b₀g²)) (b₀g²)^(-b₁/(2b₀²))` reads `1/(a Λ_L) = twoLoopRate β` with

  `twoLoopRate β = (6π²β/11)^(-51/121) · exp(3π²β/11)`

(`twoLoopRate_eq_rpow`; it is defined as `exp(kβ - p log(cβ))` to avoid `rpow`). The
`Run.oneLoop` field is the same `k = 3π²/11` as in `TwoChainEndpoint.Run`.

## Results

* Cap: `twoLoopCap A β = max 4 (A · twoLoopRate (max β 1))`, `A = Lphys / C` in use.
  `twoLoopCap_monotone` (global, as `feedbackLeg_budget` needs), `four_le_twoLoopCap`.
  On `β ≥ 1` it equals `max 4 (A · twoLoopRate β)`, and `twoLoopRate` is monotone there
  (`twoLoopRate_monotoneOn`).
* **Exactly what the run needs.** `TwoLoopUpper R C : ∀ᶠ N, a_N · twoLoopRate β_N ≤ C`
  (the mesh is at most the two-loop mesh up to a constant). `scale_of_twoLoopUpper`: it gives
  the clause for the cap `twoLoopCap (Lphys / C)`. `twoLoopUpper_of_scale`: conversely the clause
  for any `twoLoopCap A`, `A > 0`, gives `TwoLoopUpper R (Lphys / A)`. So the hypothesis is
  necessary and sufficient for a two-loop cap.
* **`Run` alone does not give it.** `Run.oneLoop` allows `o(β)` slack in `log a`.
  `slackRun` (`log a = log(cβ) - kβ`, a genuine `Run`) has `a_N · twoLoopCap A β_N → ∞`, so the
  clause fails for every `A > 0` and every `Lphys` (`not_scale_twoLoopCap_slackRun`).
  `exactTwoLoopRun` (`a = 1/twoLoopRate β`) is a `Run` with `TwoLoopUpper _ 1`, so the extra
  hypothesis is consistent with the `Run` fields.
* **What the slack does allow.** `etaCap η β = max 4 (exp((k - η) · max β 0))`, `0 < η ≤ k`.
  `scale_of_etaCap`: for **every** `Run` and every `Lphys > 0` the clause holds eventually; in fact
  `a_N · exp((k - η) β_N) → 0` (`tendsto_mul_exp_of_oneLoop`).
* Corollaries: `uniformGap_of_twoLoop_loop` (run hypothesis `TwoLoopUpper`) and
  `uniformGap_of_etaCap_loop` (no run hypothesis beyond `Run`). Both re-quantify `∃ Lphys` and
  state the gap in the run's own units; see the caution on `uniformGap_of_twoLoop_loop` and the
  fixed versions in `NovemberBridge.TwoLoopUniformGapFixed`.

## Which version the loop needs (argument, not a theorem)

The `η`-cap discharges the clause for free, but only because its admissible boxes shrink in
physical units: every admissible side has `a_N L ≤ a_N exp((k - η) β_N) → 0`. On the periodic
torus the cube deficit in a physically tiny box is not expected to be small (zero-mode counting,
see the honesty notes in `TwoChainEndpointTarget`), so `GoodB (budget (etaCap η)) κ β` with
`κ ≤ 1/200` is expected to fail at large `β`, and with it the `ConditionalRGLeg` hypothesis of
`uniformGap_of_etaCap_loop`. The two-loop cap keeps the largest admissible box at a fixed physical
size (`a_N · twoLoopCap ≍ Lphys` along `exactTwoLoopRun`), which is the window the loop is meant
to use. So the loop needs the two-loop cap, and the run needs `TwoLoopUpper`. The small-volume
statement is not proved in Lean.

scope: "exploratory_research". classification: proved budget lemmas + composition with open legs.
what_it_does_not_establish:
- Does NOT prove `ConditionalRGLeg` or `IRClaim` for either cap.
- Does NOT prove that a Wilson run (a mesh defined from the theory) satisfies `TwoLoopUpper`;
  `Run` is a schedule, and `TwoLoopUpper` is an assumption on it.
- Does NOT prove the small-volume obstruction used to prefer the two-loop cap.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.TwoLoopBudget

open Filter Topology
open NovemberBridge.TwoChainEndpoint NovemberBridge.ThreeRegionLoop

/-- One-loop exponent `k = 3π²/11 = 1/(2 b₀ g²) / β`. -/
def kOne : ℝ := 3 * Real.pi ^ 2 / 11

/-- Two-loop power `p = b₁/(2 b₀²) = 51/121`. -/
def pTwo : ℝ := 51 / 121

/-- `c = 6π²/11`, so that `c β = 1/(b₀ g²)`. -/
def cTwo : ℝ := 6 * Real.pi ^ 2 / 11

theorem kOne_pos : 0 < kOne := by unfold kOne; positivity

theorem cTwo_pos : 0 < cTwo := by unfold cTwo; positivity

theorem pTwo_pos : 0 < pTwo := by unfold pTwo; norm_num

theorem pTwo_lt_one : pTwo < 1 := by unfold pTwo; norm_num

theorem pTwo_le_kOne : pTwo ≤ kOne := by
  unfold pTwo kOne
  have := Real.pi_gt_three
  nlinarith

/-- `1/(a Λ_L)` at two loops: `exp(k β - p log(c β))`. -/
def twoLoopRate (β : ℝ) : ℝ := Real.exp (kOne * β - pTwo * Real.log (cTwo * β))

theorem twoLoopRate_pos (β : ℝ) : 0 < twoLoopRate β := Real.exp_pos _

/-- The `rpow` form `(6π²β/11)^(-51/121) · exp(3π²β/11)` for `β > 0`. -/
theorem twoLoopRate_eq_rpow {β : ℝ} (hβ : 0 < β) :
    twoLoopRate β =
      (6 * Real.pi ^ 2 / 11 * β) ^ (-(51 / 121 : ℝ)) * Real.exp (3 * Real.pi ^ 2 / 11 * β) := by
  have hc : 0 < 6 * Real.pi ^ 2 / 11 * β := mul_pos cTwo_pos hβ
  rw [Real.rpow_def_of_pos hc, ← Real.exp_add, twoLoopRate]
  congr 1
  unfold kOne pTwo cTwo
  ring

/-- `twoLoopRate` is monotone on `[1, ∞)` (it is already monotone from `p/k ≈ 0.16`). -/
theorem twoLoopRate_monotoneOn : MonotoneOn twoLoopRate (Set.Ici 1) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  unfold twoLoopRate
  apply Real.exp_le_exp.mpr
  have hlog : Real.log (cTwo * y) - Real.log (cTwo * x) ≤ y - x := by
    rw [Real.log_mul cTwo_pos.ne' hy0.ne', Real.log_mul cTwo_pos.ne' hx0.ne']
    have h1 : Real.log y - Real.log x = Real.log (y / x) := (Real.log_div hy0.ne' hx0.ne').symm
    have h2 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    have h3 : y / x - 1 ≤ y - x := by
      rw [div_sub_one hx0.ne', div_le_iff₀ hx0]
      nlinarith
    linarith
  have hk := pTwo_le_kOne
  have hp := pTwo_pos
  nlinarith

/-- **Two-loop cap.** `max 4 (A · twoLoopRate (max β 1))`. -/
def twoLoopCap (A : ℝ) (β : ℝ) : ℝ := max 4 (A * twoLoopRate (max β 1))

theorem twoLoopCap_monotone {A : ℝ} (hA : 0 ≤ A) : Monotone (twoLoopCap A) := by
  intro x y hxy
  unfold twoLoopCap
  refine max_le_max le_rfl (mul_le_mul_of_nonneg_left ?_ hA)
  exact twoLoopRate_monotoneOn (le_max_right x 1) (le_max_right y 1) (max_le_max hxy le_rfl)

theorem four_le_twoLoopCap (A β : ℝ) : 4 ≤ twoLoopCap A β := le_max_left _ _

theorem twoLoopCap_of_one_le {A β : ℝ} (hβ : 1 ≤ β) :
    twoLoopCap A β = max 4 (A * twoLoopRate β) := by
  simp [twoLoopCap, max_eq_left hβ]

/-- **The run hypothesis for a two-loop cap.** Eventually the mesh is at most `C` times the
two-loop mesh `1/twoLoopRate β`. -/
def TwoLoopUpper (R : Run) (C : ℝ) : Prop :=
  ∀ᶠ N in atTop, R.a N * twoLoopRate (R.β N) ≤ C

/-- **Sufficiency.** `TwoLoopUpper R C` gives the clause for `twoLoopCap (Lphys / C)`. -/
theorem scale_of_twoLoopUpper (R : Run) {C Lphys : ℝ} (hC : 0 < C) (hL : 0 < Lphys)
    (h : TwoLoopUpper R C) :
    ∀ᶠ N in atTop, R.a N * twoLoopCap (Lphys / C) (R.β N) ≤ Lphys := by
  have ha : ∀ᶠ N in atTop, R.a N < Lphys / 4 :=
    R.a_tendsto.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h, ha, R.af.eventually (eventually_ge_atTop 1)] with N hN haN hβ
  rw [twoLoopCap_of_one_le hβ, mul_max_of_nonneg _ _ (R.a_pos N).le]
  refine max_le (by linarith) ?_
  calc R.a N * (Lphys / C * twoLoopRate (R.β N))
      = Lphys / C * (R.a N * twoLoopRate (R.β N)) := by ring
    _ ≤ Lphys / C * C := mul_le_mul_of_nonneg_left hN (by positivity)
    _ = Lphys := by field_simp

/-- **Necessity.** The clause for any two-loop cap `twoLoopCap A`, `A > 0`, gives
`TwoLoopUpper R (Lphys / A)`. -/
theorem twoLoopUpper_of_scale (R : Run) {A Lphys : ℝ} (hA : 0 < A)
    (h : ∀ᶠ N in atTop, R.a N * twoLoopCap A (R.β N) ≤ Lphys) :
    TwoLoopUpper R (Lphys / A) := by
  filter_upwards [h, R.af.eventually (eventually_ge_atTop 1)] with N hN hβ
  rw [twoLoopCap_of_one_le hβ] at hN
  rw [le_div_iff₀ hA]
  have : R.a N * (A * twoLoopRate (R.β N)) ≤ Lphys :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (R.a_pos N).le).trans hN
  linarith [this]

/-! ## The one-loop slack -/

/-- Along a `Run`, `a_N · exp((k - η) β_N) → 0` for every `η > 0`. -/
theorem tendsto_mul_exp_of_oneLoop {β a : ℕ → ℝ} (ha : ∀ N, 0 < a N)
    (hβ : Tendsto β atTop atTop)
    (hone : Tendsto (fun N => (Real.log (a N) + kOne * β N) / β N) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N => a N * Real.exp ((kOne - η) * β N)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N => β N * ((Real.log (a N) + kOne * β N) / β N - η)) atTop atBot := by
    refine Tendsto.atTop_mul_neg (C := -η) (by linarith) hβ ?_
    simpa using hone.sub_const η
  refine (Real.tendsto_exp_atBot.comp hlim).congr' ?_
  filter_upwards [hβ.eventually (eventually_gt_atTop 0)] with N hN
  simp only [Function.comp_apply]
  rw [mul_sub, mul_div_cancel₀ _ hN.ne', ← Real.exp_log (ha N), ← Real.exp_add, Real.log_exp]
  congr 1
  ring

/-- **η-cap.** `max 4 (exp((k - η) · max β 0))`. -/
def etaCap (η : ℝ) (β : ℝ) : ℝ := max 4 (Real.exp ((kOne - η) * max β 0))

theorem etaCap_monotone {η : ℝ} (hη : η ≤ kOne) : Monotone (etaCap η) := by
  intro x y hxy
  refine max_le_max le_rfl (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_left (max_le_max hxy le_rfl) (by linarith)

theorem four_le_etaCap (η β : ℝ) : 4 ≤ etaCap η β := le_max_left _ _

/-- **The slack suffices for an η-cap**: for every `Run` and `Lphys > 0`, the clause holds
eventually. -/
theorem scale_of_etaCap (R : Run) {η Lphys : ℝ} (hη : 0 < η) (hL : 0 < Lphys) :
    ∀ᶠ N in atTop, R.a N * etaCap η (R.β N) ≤ Lphys := by
  have h1 : ∀ᶠ N in atTop, R.a N * Real.exp ((kOne - η) * R.β N) < Lphys :=
    (tendsto_mul_exp_of_oneLoop R.a_pos R.af (by simpa [kOne] using R.oneLoop) hη).eventually
      (gt_mem_nhds hL)
  have h2 : ∀ᶠ N in atTop, R.a N < Lphys / 4 :=
    R.a_tendsto.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1, h2, R.af.eventually (eventually_ge_atTop 0)] with N hN1 hN2 hβ
  unfold etaCap
  rw [max_eq_left hβ, mul_max_of_nonneg _ _ (R.a_pos N).le]
  exact max_le (by linarith) hN1.le

/-! ## Two witness runs: the slack is real, the hypothesis is consistent -/

theorem tendsto_succ_atTop : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

theorem tendsto_log_c_div : Tendsto (fun N : ℕ => Real.log (cTwo * ((N : ℝ) + 1)) / ((N : ℝ) + 1))
    atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 1 / (1 * x + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ => Real.log cTwo / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h3 := (h2.add h1).comp tendsto_succ_atTop
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards with N
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  simp only [Function.comp_apply, pow_one, one_mul, add_zero]
  rw [Real.log_mul cTwo_pos.ne' hN.ne', add_div]

/-- A run with `log a = q log(cβ) - kβ`, `β = N + 1`. -/
def twoLoopFamilyRun (q : ℝ) : Run where
  β := fun N => (N : ℝ) + 1
  a := fun N => Real.exp (q * Real.log (cTwo * ((N : ℝ) + 1)) - kOne * ((N : ℝ) + 1))
  a_pos := fun _ => Real.exp_pos _
  a_tendsto := by
    have hone : Tendsto (fun N : ℕ =>
        (Real.log (Real.exp (q * Real.log (cTwo * ((N : ℝ) + 1)) - kOne * ((N : ℝ) + 1))) +
          kOne * ((N : ℝ) + 1)) / ((N : ℝ) + 1)) atTop (𝓝 0) := by
      have := tendsto_log_c_div.const_mul q
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards with N
      rw [Real.log_exp]
      ring
    have := tendsto_mul_exp_of_oneLoop (fun _ => Real.exp_pos _) tendsto_succ_atTop hone kOne_pos
    simpa using this
  af := tendsto_succ_atTop
  oneLoop := by
    have := tendsto_log_c_div.const_mul q
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards with N
    rw [Real.log_exp, show 3 * Real.pi ^ 2 / 11 = kOne from rfl]
    ring

theorem twoLoopFamilyRun_rate (q : ℝ) (N : ℕ) :
    (twoLoopFamilyRun q).a N * twoLoopRate ((twoLoopFamilyRun q).β N) =
      Real.exp ((q - pTwo) * Real.log (cTwo * ((N : ℝ) + 1))) := by
  simp only [twoLoopFamilyRun, twoLoopRate]
  rw [← Real.exp_add]
  congr 1
  ring

/-- The run at the exact two-loop rate. -/
def exactTwoLoopRun : Run := twoLoopFamilyRun pTwo

/-- The extra hypothesis is consistent with the `Run` fields. -/
theorem twoLoopUpper_exactTwoLoopRun : TwoLoopUpper exactTwoLoopRun 1 := by
  filter_upwards with N
  rw [exactTwoLoopRun, twoLoopFamilyRun_rate, sub_self, zero_mul, Real.exp_zero]

/-- A `Run` whose `log a` exceeds the two-loop value by `(1 - p) log(cβ) = o(β)`. -/
def slackRun : Run := twoLoopFamilyRun 1

/-- **`Run` does not give the clause for a two-loop cap.** Along `slackRun`, for every `A > 0`
and every `Lphys`, the clause `a_N · twoLoopCap A β_N ≤ Lphys` fails frequently. -/
theorem not_scale_twoLoopCap_slackRun {A : ℝ} (hA : 0 < A) (Lphys : ℝ) :
    ¬ ∀ᶠ N in atTop, slackRun.a N * twoLoopCap A (slackRun.β N) ≤ Lphys := by
  intro h
  have hlog : Tendsto (fun N : ℕ => Real.log (cTwo * ((N : ℝ) + 1))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_succ_atTop.const_mul_atTop cTwo_pos)
  have hexp : Tendsto (fun N : ℕ => A * Real.exp ((1 - pTwo) * Real.log (cTwo * ((N : ℝ) + 1))))
      atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      (hlog.const_mul_atTop (by linarith [pTwo_lt_one]))).const_mul_atTop hA
  obtain ⟨N, hN1, hN2⟩ := (h.and (hexp.eventually (eventually_gt_atTop Lphys))).exists
  have hβ : (1 : ℝ) ≤ slackRun.β N := by
    show (1 : ℝ) ≤ (N : ℝ) + 1
    linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  rw [twoLoopCap_of_one_le hβ] at hN1
  have hge : A * Real.exp ((1 - pTwo) * Real.log (cTwo * ((N : ℝ) + 1))) ≤
      slackRun.a N * max 4 (A * twoLoopRate (slackRun.β N)) := by
    have := twoLoopFamilyRun_rate 1 N
    calc A * Real.exp ((1 - pTwo) * Real.log (cTwo * ((N : ℝ) + 1)))
        = slackRun.a N * (A * twoLoopRate (slackRun.β N)) := by
          rw [← this]; simp only [slackRun]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (slackRun.a_pos N).le
  linarith

/-! ## Corollaries: the budgeted loop with the clause discharged -/

open MathIR.YM.SU2WilsonBoxPurity MathIR.YM.CanonicalStrongCouplingMixing
open MathIR.YM.CanonicalTransferOperatorVacuum MathIR.YM.SU2PhysicalTransferEigenbasis
  MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.Bridge.CompactGroupOSInstantiation

/-- **Two-loop loop ⇒ uniform gap.** The run hypothesis is `TwoLoopUpper R C`; the budget is
`twoLoopCap (Lphys / C)`. The open legs are `ConditionalRGLeg` and `IRClaim` for that budget.

**Caution (audit 2026-12-11, F1).** Two packaging defects; prefer the fixed versions in
`NovemberBridge.TwoLoopUniformGapFixed`.
1. The conclusion re-quantifies `∃ Lphys`, shadowing the input. The witness is the input, but the
   statement does not say so. `uniformGap_twoLoop_same_Lphys` states it as
   `UniformPhysGap R Lphys` for the input `Lphys`.
2. `TwoLoopUpper` bounds the mesh from above only, and `Run` is a schedule. The conclusion
   `log 2 / Lphys ≤ E_k / a_N` gets weaker as `a_N` shrinks, so it does not by itself bound the
   mass in two-loop (Λ) units: `runUnits_insufficient` gives `TwoLoopUpper`-runs along which a
   run-unit bound of this form is compatible with `E_N · twoLoopRate β_N → 0`. The hypotheses
   themselves give more: the run-free lattice bound `latticeGap_twoLoopCap` /
   `latticeGap_twoLoopRate` (every excited energy `≥ log 2 / max 4 (A · twoLoopRate β)` at every
   `β ≥ 1`). The run form is a gap in Λ units only with the two-sided hypothesis
   `TwoLoopUpper` + `TwoLoopLower` (`physGap_twoSided`, `physGap_lambdaUnits`). -/
theorem uniformGap_of_twoLoop_loop (R : Run) {C Lphys : ℝ} (hC : 0 < C) (hLphys : 0 < Lphys)
    (hrun : TwoLoopUpper R C)
    {κs κw : ℝ} {r n : ℕ} [NeZero n] [NeZero (2 * n)] {θ ε δ : ℝ}
    (hn : 2 ≤ n) (hκs0 : 0 ≤ κs) (hκs : κs ≤ 1/200) (hκ : κs < κw)
    (hmargin : 1/200 - δ + 17 * ε ≤ κs)
    (hRG : ConditionalRGLeg (budget (twoLoopCap (Lphys / C))) κw r θ ε n)
    (hIR : IRClaim r θ δ n) :
    ∃ Lphys : ℝ, 0 < Lphys ∧ ∀ᶠ N in atTop, ∃ L : ℕ, 2 ≤ L ∧ ∃ hβ : 0 ≤ R.β N,
      ∀ (l : ℕ) [NeZero l], L ≤ l →
        ∀ V : PrincipalEigenpair (spatialTorus3D l) (R.β N),
          ∀ k : physPosIdx (spatialTorus3D l) hβ, k ≠ physZeroIdx (spatialTorus3D l) hβ V →
            Real.log 2 / Lphys ≤ physExcitationEnergy (spatialTorus3D l) hβ V k / R.a N :=
  uniformGap_of_budget_loop R (twoLoopCap_monotone (by positivity)) (four_le_twoLoopCap _ _)
    hLphys hn hκs0 hκs hκ hmargin hRG hIR (scale_of_twoLoopUpper R hC hLphys hrun)

/-- **η-cap loop ⇒ uniform gap**, with no run hypothesis beyond `Run`. See the module docstring:
the budget `etaCap η` only admits physically shrinking boxes, so the `ConditionalRGLeg` hypothesis
here is expected to be false at large `β` (not proved). -/
theorem uniformGap_of_etaCap_loop (R : Run) {η Lphys : ℝ} (hη : 0 < η) (hηk : η ≤ kOne)
    (hLphys : 0 < Lphys)
    {κs κw : ℝ} {r n : ℕ} [NeZero n] [NeZero (2 * n)] {θ ε δ : ℝ}
    (hn : 2 ≤ n) (hκs0 : 0 ≤ κs) (hκs : κs ≤ 1/200) (hκ : κs < κw)
    (hmargin : 1/200 - δ + 17 * ε ≤ κs)
    (hRG : ConditionalRGLeg (budget (etaCap η)) κw r θ ε n)
    (hIR : IRClaim r θ δ n) :
    ∃ Lphys : ℝ, 0 < Lphys ∧ ∀ᶠ N in atTop, ∃ L : ℕ, 2 ≤ L ∧ ∃ hβ : 0 ≤ R.β N,
      ∀ (l : ℕ) [NeZero l], L ≤ l →
        ∀ V : PrincipalEigenpair (spatialTorus3D l) (R.β N),
          ∀ k : physPosIdx (spatialTorus3D l) hβ, k ≠ physZeroIdx (spatialTorus3D l) hβ V →
            Real.log 2 / Lphys ≤ physExcitationEnergy (spatialTorus3D l) hβ V k / R.a N :=
  uniformGap_of_budget_loop R (etaCap_monotone hηk) (four_le_etaCap _ _)
    hLphys hn hκs0 hκs hκ hmargin hRG hIR (scale_of_etaCap R hη hLphys)

end NovemberBridge.TwoLoopBudget

#print axioms NovemberBridge.TwoLoopBudget.twoLoopRate_eq_rpow
#print axioms NovemberBridge.TwoLoopBudget.twoLoopRate_monotoneOn
#print axioms NovemberBridge.TwoLoopBudget.twoLoopCap_monotone
#print axioms NovemberBridge.TwoLoopBudget.scale_of_twoLoopUpper
#print axioms NovemberBridge.TwoLoopBudget.twoLoopUpper_of_scale
#print axioms NovemberBridge.TwoLoopBudget.tendsto_mul_exp_of_oneLoop
#print axioms NovemberBridge.TwoLoopBudget.etaCap_monotone
#print axioms NovemberBridge.TwoLoopBudget.scale_of_etaCap
#print axioms NovemberBridge.TwoLoopBudget.twoLoopUpper_exactTwoLoopRun
#print axioms NovemberBridge.TwoLoopBudget.not_scale_twoLoopCap_slackRun
#print axioms NovemberBridge.TwoLoopBudget.uniformGap_of_twoLoop_loop
#print axioms NovemberBridge.TwoLoopBudget.uniformGap_of_etaCap_loop
