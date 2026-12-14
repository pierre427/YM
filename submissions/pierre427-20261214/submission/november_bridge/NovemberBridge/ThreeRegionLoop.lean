import NovemberBridge.ThreeRegionLoopTarget
import NovemberBridge.TwoChainEndpoint
import NovemberBridge.DobrushinCubeSeed

/-! # Three-region loop: the bootstrap theorem

Definitions and open legs are in `NovemberBridge.ThreeRegionLoopTarget`. This file proves:

* `goodB_of_goodA_IR`: the composite `A → IR → B` with the proved matching `A ↔ B`
  (`TwoChainEndpoint.cubeDeficit_le_effDeficit`): `GoodA ∧ IRClaim ⇒ GoodB (1/200 - δ + 17 ε)`.
* `turnLeg_of_legs`: feedback + conditional RG + IR + margin ⇒ one full turn at constant `κs`.
* `goodB_all_of_turn`: base at `β = 0` + turn + `LocallyUniformStep` ⇒ `GoodB κs β` for every
  `β ≥ 0` (induction on `k` along `β ≤ k δ₀`). `bootstrap`: the same from the bundled `Loop`.
* `bootstrap_gap`: through `physicalGap_of_cubeDeficit_sharp`, a volume-uniform transfer-matrix
  gap `log 2/(a L)` at every `β ≥ 0`, with `L` admissible at `β`.
* **Proved feedback leg with a budget.** `cubeDeficit_lipschitz`:
  `cubeDeficit (2m) β' ≤ cubeDeficit (2m) β + 192 (2m)^4 (β' - β)`. Hence `feedbackLeg_budget`
  and `locallyUniformStep_budget` for monotone `Λ`. `bootstrap_budget`: with a monotone budget,
  `ConditionalRGLeg` and `IRClaim` alone give `GoodB (budget Λ) κs β` for all `β ≥ 0`
  (the base at `β = 0` is exact: `goodB_budget_zero`).
* Continuum: `coreSeed_of_budget_bootstrap`, `coreSeed_of_budget_loop`: with the explicit extra
  uniformity `a_N · Λ(β_N) ≤ Lphys` eventually, the budgeted bootstrap gives `CoreSeed R`, hence a
  gap uniform in the cutoff along the run (`uniformGap_of_budget_loop`).
* Grounding and non-circularity: `goodB_noBudget_dobrushin` (grounded base on the whole Dobrushin
  range), `feedbackLeg_of_global`, `conditionalRGLeg_of_global` (the global conclusion implies the
  open legs, so they are no stronger than it: relocation, not reduction),
  `goodB_noBudget_sharpen` (without a budget, `κw ≤ 1/200` makes the RG leg unnecessary),
  `not_improves_of_flat` (a flat holonomy gives no gain).

Non-circularity of the induction: the turn at `β` uses `GoodB` only at the earlier coupling
`k δ₀ < β'`; the base is at `β = 0` where the deficit is exactly `0` (budget) or on the Dobrushin
range (no budget); both are proved, not assumed. The legs are local in `β`.

scope: "exploratory_research". classification: proved composition of open Props.
what_it_does_not_establish:
- Does NOT prove `ConditionalRGLeg` or `IRClaim`.
- Does NOT prove the unbudgeted `FeedbackLeg`, nor the run-scale hypothesis `a_N Λ(β_N) ≤ Lphys`.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.ThreeRegionLoop

open Filter MeasureTheory
open MathIR.YM.SU2WilsonBoxPurity MathIR.YM.CanonicalStrongCouplingMixing
open MathIR.YM.SU2WilsonPhysicalMixingAndGap (Link4D)
open MathIR.Bridge.CompactGroupOSInstantiation
open NovemberBridge.TwoChainEndpoint
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
  (torusWilsonWeight torusWilsonZ torusWilsonExpect torusWilsonZ_pos
   torusPlaqHolonomy Orient4D card_orient4D)
open MathIR.YM.SU2PeriodicIntegerBoxGeometry (reducePlaq)
open MathIR.YM.SU2WilsonMeasureAndGauge (SU2)
open NovemberBridge.DobrushinCubeSeedNative (plaqMean originPlaq integrable_mul_weight
  continuous_halfTr_holonomy)

/-! ## Lipschitz bound in the coupling at fixed side -/

/-- A single-plaquette mean lies in `[-1, 1]`. -/
theorem abs_plaqMean_le_one (N : ℕ) [NeZero N] (β : ℝ) (p : MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.TorusPlaq N) :
    |plaqMean N β p| ≤ 1 := by
  unfold plaqMean torusWilsonExpect
  have hZ := torusWilsonZ_pos N β
  rw [abs_div, abs_of_pos hZ, div_le_one hZ]
  have hw : Integrable (torusWilsonWeight N β)
      (MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.prodHaar (MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.TorusLink N)) := by
    simpa using integrable_mul_weight (N := N) β (F := fun _ => (1:ℝ)) continuous_const
  have hpt : ∀ U : MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.TorusLink N → SU2,
      ‖SU2.halfTr (torusPlaqHolonomy U p) * torusWilsonWeight N β U‖ ≤ torusWilsonWeight N β U := by
    intro U
    have h2 : 0 < torusWilsonWeight N β U := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos h2]
    have h1 := MathIR.YM.SU2WilsonMeasureAndGauge.SU2.abs_halfTr_le_one (torusPlaqHolonomy U p)
    nlinarith
  have hbd := norm_integral_le_of_norm_le hw (Filter.Eventually.of_forall hpt)
  rw [Real.norm_eq_abs] at hbd
  exact hbd

/-- Uniform bound on the exact coupling derivative of the cube deficit. -/
theorem abs_deriv_cubeDeficit_le_uniform (m : ℕ) [NeZero m] (β : ℝ) :
    |16 * ((2*m : ℕ) : ℝ)^4 * ∑ o : Orient4D,
        (plaqMean m β (reducePlaq m 0 (originPlaq o)) -
          plaqMean (2*m) β (reducePlaq (2*m) 0 (originPlaq o)))| ≤ 192 * ((2*m : ℕ) : ℝ)^4 := by
  have hb (o : Orient4D) : |plaqMean m β (reducePlaq m 0 (originPlaq o)) -
      plaqMean (2*m) β (reducePlaq (2*m) 0 (originPlaq o))| ≤ 2 := by
    have h1 := abs_plaqMean_le_one m β (reducePlaq m 0 (originPlaq o))
    have h2 := abs_plaqMean_le_one (2*m) β (reducePlaq (2*m) 0 (originPlaq o))
    exact (abs_sub _ _).trans (by linarith)
  have hs := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun o _ => hb o)
  rw [Finset.sum_const, Finset.card_univ, card_orient4D, nsmul_eq_mul] at hs
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 16 * ((2*m : ℕ) : ℝ)^4)]
  calc _ ≤ 16 * ((2*m : ℕ) : ℝ)^4 * ((6:ℕ) * 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by push_cast; ring

/-- **Lipschitz feedback at fixed side.** For `m ≥ 2` and `β ≤ β'`,
`cubeDeficit (2m) β' ≤ cubeDeficit (2m) β + 192 (2m)^4 (β' - β)`. -/
theorem cubeDeficit_lipschitz {m : ℕ} [NeZero m] (hm : 2 ≤ m) {β β' : ℝ} (hββ' : β ≤ β') :
    cubeDeficit (2*m) β' ≤ cubeDeficit (2*m) β + 192 * ((2*m : ℕ) : ℝ)^4 * (β' - β) := by
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := cubeDeficit (2*m)) (a := β) (b := β')
    (fun t _ => (DobrushinCubeSeed.hasDerivAt_cubeDeficit m 0 hm t).hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_eq_abs]; exact abs_deriv_cubeDeficit_le_uniform m t)
    β' ⟨hββ', le_rfl⟩
  rw [Real.norm_eq_abs] at hmvt
  linarith [le_abs_self (cubeDeficit (2*m) β' - cubeDeficit (2*m) β)]

/-! ## Legs that are proved -/

/-- **Leg B → UV, proved with a monotone budget.** Step `Δ β = (κw - κs)/(192 Λ(β)^4)`. -/
theorem feedbackLeg_budget {Λ : ℝ → ℝ} (hΛ : Monotone Λ) {κs κw : ℝ} :
    FeedbackLeg (budget Λ) κs κw (fun β => (κw - κs) / (192 * Λ β ^ 4)) := by
  intro β _ hB β' hββ' hβ'
  obtain ⟨L, hL2, ⟨⟨m, hm⟩, hL4, hLΛ⟩, hD⟩ := hB
  have e : m + m = 2 * m := by ring
  rw [e] at hm
  subst hm
  have hm2 : 2 ≤ m := by omega
  haveI : NeZero m := ⟨by omega⟩
  have hLip := cubeDeficit_lipschitz hm2 hββ'
  have hΛpos : 0 < Λ β := by
    have : (4:ℝ) ≤ ((2*m : ℕ) : ℝ) := by exact_mod_cast hL4
    linarith
  have hL4' : ((2*m : ℕ) : ℝ)^4 ≤ Λ β ^ 4 := pow_le_pow_left₀ (by positivity) hLΛ 4
  refine ⟨2*m, hL2, ⟨⟨m, by ring⟩, hL4, hLΛ.trans (hΛ hββ')⟩, ?_⟩
  have hd : 0 ≤ β' - β := by linarith
  have hstep : β' - β ≤ (κw - κs) / (192 * Λ β ^ 4) := by linarith
  have hP : 0 < 192 * Λ β ^ 4 := by positivity
  have : 192 * ((2*m : ℕ) : ℝ)^4 * (β' - β) ≤ κw - κs := by
    calc 192 * ((2*m : ℕ) : ℝ)^4 * (β' - β) ≤ 192 * Λ β ^ 4 * (β' - β) := by gcongr
      _ ≤ 192 * Λ β ^ 4 * ((κw - κs) / (192 * Λ β ^ 4)) :=
          mul_le_mul_of_nonneg_left hstep hP.le
      _ = κw - κs := by field_simp
  linarith

/-- The budgeted feedback step is locally uniform when `Λ` is monotone and `Λ 0 > 0`. -/
theorem locallyUniformStep_budget {Λ : ℝ → ℝ} (hΛ : Monotone Λ) (hΛ0 : 0 < Λ 0) {κs κw : ℝ}
    (hκ : κs < κw) : LocallyUniformStep (fun β => (κw - κs) / (192 * Λ β ^ 4)) := by
  intro B
  have hM : 0 < max (Λ B) (Λ 0) := lt_max_of_lt_right hΛ0
  refine ⟨(κw - κs) / (192 * (max (Λ B) (Λ 0)) ^ 4),
    div_pos (by linarith) (mul_pos (by norm_num) (pow_pos hM 4)), fun β hβ hβB => ?_⟩
  have h1 : 0 < Λ β := hΛ0.trans_le (hΛ hβ)
  have h2 : Λ β ≤ max (Λ B) (Λ 0) := le_max_of_le_left (hΛ hβB)
  apply div_le_div_of_nonneg_left (by linarith) (mul_pos (by norm_num) (pow_pos h1 4))
  gcongr

/-- A uniform step is locally uniform. -/
theorem UniformStep.locallyUniform {Δ : ℝ → ℝ} (h : UniformStep Δ) : LocallyUniformStep Δ := by
  obtain ⟨δ₀, hδ₀, hle⟩ := h
  exact fun _ => ⟨δ₀, hδ₀, fun β hβ _ => hle β hβ⟩

/-- **Leg A → IR → B** (with the proved matching `A ↔ B`). -/
theorem goodB_of_goodA_IR {Adm : Admissible} {r n : ℕ} [NeZero n] [NeZero (2 * n)]
    {θ ε δ β : ℝ} (hn : 2 ≤ n) (hA : GoodA Adm r θ ε n β) (hIR : IRClaim r θ δ n) :
    GoodB Adm (1/200 - δ + 17 * ε) β := by
  obtain ⟨M, h, c, hM, hAdm, hr, hθ, h1, h2⟩ := hA
  refine ⟨M * n, hn.trans (Nat.le_mul_of_pos_left n hM), hAdm, ?_⟩
  have hT := cubeDeficit_le_effDeficit h1 h2
  have hI := hIR h hr hθ
  linarith

/-! ## The bootstrap -/

/-- Feedback + conditional RG + IR + margin give one full turn at the strong constant. -/
theorem turnLeg_of_legs {Adm : Admissible} {κs κw : ℝ} {Δ : ℝ → ℝ} {r n : ℕ} [NeZero n]
    [NeZero (2 * n)] {θ ε δ : ℝ} (hn : 2 ≤ n) (hmargin : 1/200 - δ + 17 * ε ≤ κs)
    (hF : FeedbackLeg Adm κs κw Δ) (hRG : ConditionalRGLeg Adm κw r θ ε n)
    (hIR : IRClaim r θ δ n) : TurnLeg Adm κs Δ := by
  intro β hβ hB β' h1 h2
  have hA := hRG β' (hβ.trans h1) (hF β hβ hB β' h1 h2)
  obtain ⟨L, hL, hAdm, hD⟩ := goodB_of_goodA_IR hn hA hIR
  exact ⟨L, hL, hAdm, hD.trans hmargin⟩

/-- **Induction along the coupling.** Base at `β = 0` + turn + locally uniform step ⇒ `GoodB`
at every `β ≥ 0`. -/
theorem goodB_all_of_turn {Adm : Admissible} {κ : ℝ} {Δ : ℝ → ℝ} (hbase : GoodB Adm κ 0)
    (hT : TurnLeg Adm κ Δ) (hLU : LocallyUniformStep Δ) : ∀ β, 0 ≤ β → GoodB Adm κ β := by
  intro β hβ
  obtain ⟨δ₀, hδ₀, hle⟩ := hLU β
  have key : ∀ k : ℕ, ∀ b, 0 ≤ b → b ≤ β → b ≤ k * δ₀ → GoodB Adm κ b := by
    intro k
    induction k with
    | zero =>
      intro b hb0 _ hbk
      simp only [Nat.cast_zero, zero_mul] at hbk
      have : b = 0 := le_antisymm hbk hb0
      subst this
      exact hbase
    | succ k ih =>
      intro b hb0 hbβ hbk
      by_cases hk : b ≤ k * δ₀
      · exact ih b hb0 hbβ hk
      · push Not at hk
        have hk0 : 0 ≤ (k:ℝ) * δ₀ := by positivity
        have hkβ : (k:ℝ) * δ₀ ≤ β := by linarith
        have hg := ih _ hk0 hkβ le_rfl
        refine hT _ hk0 hg b hk.le ?_
        have := hle _ hk0 hkβ
        push_cast at hbk
        linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (β / δ₀)
  exact key k β hβ le_rfl (by rw [div_le_iff₀ hδ₀] at hk; exact hk)

/-- **The bootstrap theorem.** The loop hypotheses give `GoodB Adm κs β` at every `β ≥ 0`. -/
theorem bootstrap {Adm : Admissible} {κs κw : ℝ} {Δ : ℝ → ℝ} {r n : ℕ} [NeZero n]
    [NeZero (2 * n)] {θ ε δ : ℝ} (H : Loop Adm κs κw Δ r θ ε δ n) :
    ∀ β, 0 ≤ β → GoodB Adm κs β :=
  goodB_all_of_turn H.base (turnLeg_of_legs H.two_le_n H.margin H.feedback H.rg H.ir) H.step

open MathIR.YM.CanonicalTransferOperatorVacuum MathIR.YM.SU2PhysicalTransferEigenbasis
  MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward in
/-- `GoodB κ β` with `κ ≤ 1/200` is a volume-uniform transfer-matrix gap at `β`. -/
theorem gap_of_goodB {Adm : Admissible} {κ β : ℝ} (hβ : 0 ≤ β) (hκ : κ ≤ 1/200)
    (hB : GoodB Adm κ β) :
    ∃ L : ℕ, 2 ≤ L ∧ Adm β L ∧ ∀ (l : ℕ) [NeZero l], L ≤ l → ∀ {a : ℝ}, 0 < a →
      ∀ V : PrincipalEigenpair (spatialTorus3D l) β,
        ∀ k : physPosIdx (spatialTorus3D l) hβ, k ≠ physZeroIdx (spatialTorus3D l) hβ V →
          Real.log 2 / (a * L) ≤ physExcitationEnergy (spatialTorus3D l) hβ V k / a := by
  obtain ⟨L, hL, hAdm, hD⟩ := hB
  exact ⟨L, hL, hAdm, fun l _ hl a ha V k hk =>
    physicalGap_of_cubeDeficit_sharp hL hl hβ ha (hD.trans hκ) V k hk⟩

open MathIR.YM.CanonicalTransferOperatorVacuum MathIR.YM.SU2PhysicalTransferEigenbasis
  MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward in
/-- **Bootstrap ⇒ gap at every coupling.** -/
theorem bootstrap_gap {Adm : Admissible} {κs κw : ℝ} {Δ : ℝ → ℝ} {r n : ℕ} [NeZero n]
    [NeZero (2 * n)] {θ ε δ : ℝ} (H : Loop Adm κs κw Δ r θ ε δ n) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ L : ℕ, 2 ≤ L ∧ Adm β L ∧ ∀ (l : ℕ) [NeZero l], L ≤ l → ∀ {a : ℝ}, 0 < a →
      ∀ V : PrincipalEigenpair (spatialTorus3D l) β,
        ∀ k : physPosIdx (spatialTorus3D l) hβ, k ≠ physZeroIdx (spatialTorus3D l) hβ V →
          Real.log 2 / (a * L) ≤ physExcitationEnergy (spatialTorus3D l) hβ V k / a :=
  gap_of_goodB hβ H.strong (bootstrap H β hβ)

/-! ## Budgeted loop: only the RG leg and the IR claim remain -/

/-- Exact base case for a budget: `cubeDeficit 4 0 = 0`. -/
theorem goodB_budget_zero {Λ : ℝ → ℝ} (hΛ0 : 4 ≤ Λ 0) {κ : ℝ} (hκ : 0 ≤ κ) :
    GoodB (budget Λ) κ 0 := by
  have h := DobrushinCubeSeed.cubeDeficit_zero 2 le_rfl
  norm_num at h
  refine ⟨4, by norm_num, ⟨⟨2, rfl⟩, le_rfl, by push_cast; linarith⟩, ?_⟩
  rw [h]; exact hκ

/-- The budgeted loop with the proved feedback leg.

Note: vacuous when `Λ 0 < n`. Then `hRG` is false (`SmallTorus.not_conditionalRGLeg_of_budget_lt`
in `NovemberBridge.SmallTorusExclusions`): `GoodB (budget Λ) κw 0` holds, but `GoodA` at `β = 0`
needs a bare side `M n ≤ Λ 0`. `SmallTorus.loop_budget'` states the hypothesis `n ≤ Λ 0`. -/
theorem loop_budget {Λ : ℝ → ℝ} (hΛ : Monotone Λ) (hΛ0 : 4 ≤ Λ 0) {κs κw : ℝ} {r n : ℕ}
    [NeZero n] [NeZero (2 * n)] {θ ε δ : ℝ} (hn : 2 ≤ n) (hκs0 : 0 ≤ κs) (hκs : κs ≤ 1/200)
    (hκ : κs < κw) (hmargin : 1/200 - δ + 17 * ε ≤ κs)
    (hRG : ConditionalRGLeg (budget Λ) κw r θ ε n) (hIR : IRClaim r θ δ n) :
    Loop (budget Λ) κs κw (fun β => (κw - κs) / (192 * Λ β ^ 4)) r θ ε δ n where
  two_le_n := hn
  strong := hκs
  improving := hκ
  margin := hmargin
  base := goodB_budget_zero hΛ0 hκs0
  feedback := feedbackLeg_budget hΛ
  step := locallyUniformStep_budget hΛ (by linarith) hκ
  rg := hRG
  ir := hIR

/-- **Budgeted bootstrap.** With a monotone budget, the conditional RG leg and the IR claim give
`GoodB (budget Λ) κs β` at every `β ≥ 0`. Vacuous when `Λ 0 < n` (see `loop_budget`);
`SmallTorus.bootstrap_budget'` states the hypothesis `n ≤ Λ 0`. -/
theorem bootstrap_budget {Λ : ℝ → ℝ} (hΛ : Monotone Λ) (hΛ0 : 4 ≤ Λ 0) {κs κw : ℝ} {r n : ℕ}
    [NeZero n] [NeZero (2 * n)] {θ ε δ : ℝ} (hn : 2 ≤ n) (hκs0 : 0 ≤ κs) (hκs : κs ≤ 1/200)
    (hκ : κs < κw) (hmargin : 1/200 - δ + 17 * ε ≤ κs)
    (hRG : ConditionalRGLeg (budget Λ) κw r θ ε n) (hIR : IRClaim r θ δ n) :
    ∀ β, 0 ≤ β → GoodB (budget Λ) κs β :=
  bootstrap (loop_budget hΛ hΛ0 hn hκs0 hκs hκ hmargin hRG hIR)

/-! ## Continuum (cutoff-uniform) version along a run -/

/-- With the explicit scale hypothesis `a_N · Λ(β_N) ≤ Lphys` eventually, a budgeted bootstrap at
`κ ≤ 1/200` gives the core seed along the run. -/
theorem coreSeed_of_budget_bootstrap (R : Run) {Λ : ℝ → ℝ} {κ Lphys : ℝ} (hLphys : 0 < Lphys)
    (hκ : κ ≤ 1/200) (hall : ∀ β, 0 ≤ β → GoodB (budget Λ) κ β)
    (hscale : ∀ᶠ N in atTop, R.a N * Λ (R.β N) ≤ Lphys) : CoreSeed R := by
  refine ⟨Lphys, hLphys, ?_⟩
  filter_upwards [hscale, R.af.eventually (eventually_ge_atTop 0)] with N hN hβ
  obtain ⟨L, hL, ⟨-, -, hLΛ⟩, hD⟩ := hall _ hβ
  exact ⟨L, hL, (mul_le_mul_of_nonneg_left hLΛ (R.a_pos N).le).trans hN, hD.trans hκ⟩

/-- **Budgeted loop ⇒ core seed** (the RG leg, the IR claim and the run-scale hypothesis). -/
theorem coreSeed_of_budget_loop (R : Run) {Λ : ℝ → ℝ} (hΛ : Monotone Λ) (hΛ0 : 4 ≤ Λ 0)
    {κs κw Lphys : ℝ} {r n : ℕ} [NeZero n] [NeZero (2 * n)] {θ ε δ : ℝ} (hLphys : 0 < Lphys)
    (hn : 2 ≤ n) (hκs0 : 0 ≤ κs) (hκs : κs ≤ 1/200) (hκ : κs < κw)
    (hmargin : 1/200 - δ + 17 * ε ≤ κs)
    (hRG : ConditionalRGLeg (budget Λ) κw r θ ε n) (hIR : IRClaim r θ δ n)
    (hscale : ∀ᶠ N in atTop, R.a N * Λ (R.β N) ≤ Lphys) : CoreSeed R :=
  coreSeed_of_budget_bootstrap R hLphys hκs
    (bootstrap_budget hΛ hΛ0 hn hκs0 hκs hκ hmargin hRG hIR) hscale

open MathIR.YM.CanonicalTransferOperatorVacuum MathIR.YM.SU2PhysicalTransferEigenbasis
  MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward in
/-- **Budgeted loop ⇒ gap uniform in the cutoff along the run.** -/
theorem uniformGap_of_budget_loop (R : Run) {Λ : ℝ → ℝ} (hΛ : Monotone Λ) (hΛ0 : 4 ≤ Λ 0)
    {κs κw Lphys : ℝ} {r n : ℕ} [NeZero n] [NeZero (2 * n)] {θ ε δ : ℝ} (hLphys : 0 < Lphys)
    (hn : 2 ≤ n) (hκs0 : 0 ≤ κs) (hκs : κs ≤ 1/200) (hκ : κs < κw)
    (hmargin : 1/200 - δ + 17 * ε ≤ κs)
    (hRG : ConditionalRGLeg (budget Λ) κw r θ ε n) (hIR : IRClaim r θ δ n)
    (hscale : ∀ᶠ N in atTop, R.a N * Λ (R.β N) ≤ Lphys) :
    ∃ Lphys : ℝ, 0 < Lphys ∧ ∀ᶠ N in atTop, ∃ L : ℕ, 2 ≤ L ∧ ∃ hβ : 0 ≤ R.β N,
      ∀ (l : ℕ) [NeZero l], L ≤ l →
        ∀ V : PrincipalEigenpair (spatialTorus3D l) (R.β N),
          ∀ k : physPosIdx (spatialTorus3D l) hβ, k ≠ physZeroIdx (spatialTorus3D l) hβ V →
            Real.log 2 / Lphys ≤ physExcitationEnergy (spatialTorus3D l) hβ V k / R.a N :=
  uniformGap_of_coreSeed R
    (coreSeed_of_budget_loop R hΛ hΛ0 hLphys hn hκs0 hκs hκ hmargin hRG hIR hscale)

/-! ## Grounding and non-circularity -/

/-- **Grounded base, no budget.** On the whole Dobrushin range every `κ > 0` is reached. -/
theorem goodB_noBudget_dobrushin {β κ : ℝ} (hβ0 : 0 ≤ β) (hβ : β < su2SharpDobrushinThreshold)
    (hκ : 0 < κ) : GoodB noBudget κ β := by
  obtain ⟨L, hL, h⟩ := DobrushinCubeSeed.exists_cubeDeficit_lt hβ0 hβ hκ
  exact ⟨L, hL, trivial, h.le⟩

/-- **Without a budget the RG leg is redundant below `1/200`.** Cube doubling at fixed `β`
sharpens `κ ≤ 1/200` to `100 κ²`. -/
theorem goodB_noBudget_sharpen {κ β : ℝ} (hβ : 0 ≤ β) (hκ : κ ≤ 1/200)
    (hB : GoodB noBudget κ β) : GoodB noBudget (100 * κ ^ 2) β := by
  obtain ⟨L, hL, -, hD⟩ := hB
  have h := cubeDeficit_doubling_sharp hL hβ (hD.trans hκ)
  have h0 := cubeDeficit_nonneg hL hβ
  refine ⟨2 * L, by omega, trivial, h.2.trans ?_⟩
  have := pow_le_pow_left₀ h0 hD 2
  linarith

/-- The global conclusion implies the feedback leg (any step, any weaker constant). -/
theorem feedbackLeg_of_global {Adm : Admissible} {κs κw : ℝ} {Δ : ℝ → ℝ}
    (h : ∀ β, 0 ≤ β → GoodB Adm κw β) : FeedbackLeg Adm κs κw Δ :=
  fun _ hβ _ β' h1 _ => h β' (hβ.trans h1)

/-- **The open RG leg is no stronger than the conclusion.** The global seed at `1/200` yields a
degenerate conditional RG leg: constant density (`θ = 0`, range `0`), coarse side `8`, error
`1/25600`. So the loop relocates the difficulty to `ConditionalRGLeg`; it does not reduce it. -/
theorem conditionalRGLeg_of_global {κw : ℝ} (h : ∀ β, 0 ≤ β → GoodB noBudget (1/200) β) :
    ConditionalRGLeg noBudget κw 0 0 (1/25600) 8 := by
  intro β hβ _
  obtain ⟨L, hL, -, hD⟩ := h β hβ
  set c := Real.log (partition (cube (L * 8)) β) / (8 : ℝ) ^ 4 with hc
  have hz (m : ℕ) [NeZero m] : Real.log (effZ (constObs 0) m) = 0 := by
    rw [effZ_const, mul_zero, Real.exp_zero, Real.log_one]
  refine ⟨L, constObs 0, c, by omega, trivial, suppInBox_const 0 0,
    (dobrushinNorm_const 0).le, ?_, ?_⟩
  · unfold Represents
    rw [hz]
    have : c * ((8 : ℕ) : ℝ) ^ 4 = Real.log (partition (cube (L * 8)) β) := by
      rw [hc]; push_cast; field_simp
    rw [this]
    norm_num
  · unfold Represents
    rw [hz]
    have hd := (cubeDeficit_dyadic_sharp hL hβ hD 3).2
    have h8 : 2 ^ 3 * L = L * 8 := by ring
    rw [h8] at hd
    have hdef : cubeDeficit (L * 8) β =
        16 * Real.log (partition (cube (L * 8)) β) -
          Real.log (partition (cube (L * (2 * 8))) β) := by
      change 16 * Real.log (partition (cube (L * 8)) β) -
        Real.log (partition (cube (2 * (L * 8))) β) = _
      rw [show 2 * (L * 8) = L * (2 * 8) by ring]
    have hnn := cubeDeficit_nonneg (show 2 ≤ L * 8 by omega) hβ
    have : c * (((2 * 8 : ℕ)) : ℝ) ^ 4 = 16 * Real.log (partition (cube (L * 8)) β) := by
      rw [hc]; push_cast; field_simp; norm_num
    rw [this, abs_le]
    norm_num at hd
    constructor <;> linarith

/-! ## Holonomy -/

/-- A flat loop gives no improvement. -/
theorem not_improves_of_flat {H : ℝ → ℝ} (hH : Flat H) (κ : ℝ) : ¬ Improves H κ := by
  unfold Improves
  rw [hH κ]
  exact lt_irrefl κ

/-- A loop of pure re-expressions (every leg the identity on bounds) is flat. -/
theorem loopHolonomy_id_flat : Flat (loopHolonomy id id id id) := fun _ => rfl

/-- The concrete turn as a holonomy: feedback `fB`, the RG map `fUV` (a-priori constant ↦ RG
error), then matching + IR `ε ↦ 1/200 - δ + 17 ε`. If it improves `κs`, the margin condition
of `Loop` holds with `ε = fUV (fB κs)`. -/
theorem margin_of_improves {fB fUV : ℝ → ℝ} {δ κs : ℝ}
    (h : Improves (loopHolonomy fB fUV id (fun ε => 1/200 - δ + 17 * ε)) κs) :
    1/200 - δ + 17 * fUV (fB κs) ≤ κs := le_of_lt h

end NovemberBridge.ThreeRegionLoop

end

#print axioms NovemberBridge.ThreeRegionLoop.abs_plaqMean_le_one
#print axioms NovemberBridge.ThreeRegionLoop.cubeDeficit_lipschitz
#print axioms NovemberBridge.ThreeRegionLoop.feedbackLeg_budget
#print axioms NovemberBridge.ThreeRegionLoop.locallyUniformStep_budget
#print axioms NovemberBridge.ThreeRegionLoop.UniformStep.locallyUniform
#print axioms NovemberBridge.ThreeRegionLoop.goodB_of_goodA_IR
#print axioms NovemberBridge.ThreeRegionLoop.turnLeg_of_legs
#print axioms NovemberBridge.ThreeRegionLoop.goodB_all_of_turn
#print axioms NovemberBridge.ThreeRegionLoop.bootstrap
#print axioms NovemberBridge.ThreeRegionLoop.gap_of_goodB
#print axioms NovemberBridge.ThreeRegionLoop.bootstrap_gap
#print axioms NovemberBridge.ThreeRegionLoop.goodB_budget_zero
#print axioms NovemberBridge.ThreeRegionLoop.loop_budget
#print axioms NovemberBridge.ThreeRegionLoop.bootstrap_budget
#print axioms NovemberBridge.ThreeRegionLoop.coreSeed_of_budget_bootstrap
#print axioms NovemberBridge.ThreeRegionLoop.coreSeed_of_budget_loop
#print axioms NovemberBridge.ThreeRegionLoop.uniformGap_of_budget_loop
#print axioms NovemberBridge.ThreeRegionLoop.goodB_noBudget_dobrushin
#print axioms NovemberBridge.ThreeRegionLoop.goodB_noBudget_sharpen
#print axioms NovemberBridge.ThreeRegionLoop.feedbackLeg_of_global
#print axioms NovemberBridge.ThreeRegionLoop.conditionalRGLeg_of_global
#print axioms NovemberBridge.ThreeRegionLoop.not_improves_of_flat
#print axioms NovemberBridge.ThreeRegionLoop.loopHolonomy_id_flat
#print axioms NovemberBridge.ThreeRegionLoop.margin_of_improves
