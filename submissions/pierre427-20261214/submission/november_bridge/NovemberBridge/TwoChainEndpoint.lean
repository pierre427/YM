import NovemberBridge.TwoChainEndpointTarget

/-! # Two-chain endpoint: UV claim + IR claim ⇒ core seed

Definitions and the open claims are in `NovemberBridge.TwoChainEndpointTarget`. This file proves:

* `cubeDeficit_le_effDeficit`: the endpoint transport. If an effective density represents the
  bare cubes of sides `M n` and `2 M n` to accuracy `ε` in `log Z`, with one vacuum-energy
  density, then `cubeDeficit (M n) β ≤ effDeficit h n + 17 ε`. The vacuum term cancels exactly
  because `16 n^4 = (2n)^4`.
* `coreSeed_of_two_chains` / `coreSeed_of_twoChainClosure`: `UVClaim ∧ IRClaim ∧ 17 ε ≤ δ ⇒
  CoreSeed`.
* `uniformGap_of_coreSeed`: `CoreSeed` gives, eventually along the run, a physical gap
  `≥ log 2 / Lphys` on every spatial torus of side at least the seed side, uniform in the cutoff
  (through `physicalGap_of_cubeDeficit_sharp`). `uniformGap_of_twoChainClosure` composes both.
* Non-triviality checks: `run_not_constant` (no constant schedule is a run, so the
  constant-strong-coupling witness is excluded), `exampleRun` (run hypotheses are consistent),
  `effDeficit_const` and `dobrushinNorm_const` (constant densities: zero deficit, zero norm),
  `cubeDeficit_le_of_const_witness` (a constant-density UV witness already requires the bare
  deficit to be at most `17 ε`), and `uvClaim_of_coreSeed` (the core statement itself yields a
  degenerate UV witness, so `UVClaim` is not weaker than the core).

scope: "exploratory_research". classification: proved composition of open Props.
what_it_does_not_establish:
- Does NOT prove `UVClaim` or `IRClaim`.
- Does NOT build a continuum limit. The gap is uniform in the cutoff, along the run.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.TwoChainEndpoint

open Filter MathIR.YM.SU2WilsonBoxPurity MathIR.YM.CanonicalStrongCouplingMixing
open MathIR.YM.SU2WilsonPhysicalMixingAndGap (Link4D)
open MathIR.Bridge.CompactGroupOSInstantiation

/-! ## Endpoint transport -/

/-- **Endpoint transport.** A representation of the bare cubes of sides `M n` and `M (2n)` by
the effective theory on coarse sides `n` and `2n` (same vacuum density `c`, error `ε`) bounds the
bare deficit by the effective deficit plus `17 ε`. -/
theorem cubeDeficit_le_effDeficit {M n : ℕ} [NeZero n] [NeZero (2 * n)] {β c ε : ℝ}
    {h : LocalObs4D} (h1 : Represents (M * n) β h n c ε)
    (h2 : Represents (M * (2 * n)) β h (2 * n) c ε) :
    cubeDeficit (M * n) β ≤ effDeficit h n + 17 * ε := by
  have e : 2 * (M * n) = M * (2 * n) := by ring
  change 16 * Real.log (partition (cube (M * n)) β) -
    Real.log (partition (cube (2 * (M * n))) β) ≤ _
  rw [e]
  unfold effDeficit
  unfold Represents at h1 h2
  rw [abs_le] at h1 h2
  push_cast at h2
  have hc : c * (2 * (n : ℝ)) ^ 4 = 16 * (c * (n : ℝ) ^ 4) := by ring
  rw [hc] at h2
  obtain ⟨h1l, h1r⟩ := h1
  obtain ⟨h2l, h2r⟩ := h2
  linarith

/-! ## Composition -/

/-- **UV claim + IR claim ⇒ core statement.** -/
theorem coreSeed_of_two_chains (R : Run) {r n : ℕ} [NeZero n] [NeZero (2 * n)]
    {θ ε δ Llo Lhi : ℝ} (hn : 2 ≤ n) (hεδ : 17 * ε ≤ δ)
    (hUV : UVClaim R r θ ε Llo Lhi n) (hIR : IRClaim r θ δ n) : CoreSeed R := by
  have hMn : ∀ M : ℕ, 1 ≤ M → 2 ≤ M * n := fun M hM =>
    hn.trans (Nat.le_mul_of_pos_left n hM)
  refine ⟨Lhi, ?_, ?_⟩
  · obtain ⟨N, M, h, c, hM, -, -, -, hhi, -, -⟩ := hUV.exists
    have h2 : (2 : ℝ) ≤ ((M * n : ℕ) : ℝ) := by exact_mod_cast hMn M hM
    have := R.a_pos N
    nlinarith
  · filter_upwards [hUV] with N hN
    obtain ⟨M, h, c, hM, hr, hθ, -, hhi, h1, h2⟩ := hN
    refine ⟨M * n, hMn M hM, hhi, ?_⟩
    have hT := cubeDeficit_le_effDeficit h1 h2
    have hI := hIR h hr hθ
    linarith

/-- The closure Prop yields the core statement. -/
theorem coreSeed_of_twoChainClosure (R : Run) (h : TwoChainClosure R) : CoreSeed R := by
  obtain ⟨r, n, _, _, θ, ε, δ, Llo, Lhi, hn, hεδ, hUV, hIR⟩ := h
  exact coreSeed_of_two_chains R hn hεδ hUV hIR

open MathIR.YM.CanonicalTransferOperatorVacuum MathIR.YM.SU2PhysicalTransferEigenbasis
  MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward in
/-- **Core seed ⇒ gap uniform in the cutoff.** Eventually along the run, every excited physical
energy on every spatial torus of side at least the seed side is at least `log 2 / Lphys`. -/
theorem uniformGap_of_coreSeed (R : Run) (hC : CoreSeed R) :
    ∃ Lphys : ℝ, 0 < Lphys ∧ ∀ᶠ N in atTop, ∃ L : ℕ, 2 ≤ L ∧ ∃ hβ : 0 ≤ R.β N,
      ∀ (l : ℕ) [NeZero l], L ≤ l →
        ∀ V : PrincipalEigenpair (spatialTorus3D l) (R.β N),
          ∀ k : physPosIdx (spatialTorus3D l) hβ, k ≠ physZeroIdx (spatialTorus3D l) hβ V →
            Real.log 2 / Lphys ≤ physExcitationEnergy (spatialTorus3D l) hβ V k / R.a N := by
  obtain ⟨Lphys, hpos, hev⟩ := hC
  refine ⟨Lphys, hpos, ?_⟩
  filter_upwards [hev, R.af.eventually (eventually_ge_atTop 0)] with N hN hβ
  obtain ⟨L, hL, haL, hD⟩ := hN
  refine ⟨L, hL, hβ, fun l _ hl V k hk => ?_⟩
  have hgap := physicalGap_of_cubeDeficit_sharp hL hl hβ (R.a_pos N) hD V k hk
  have haL0 : 0 < R.a N * (L : ℝ) := by
    have : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    exact mul_pos (R.a_pos N) this
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact (div_le_div_of_nonneg_left hlog haL0 haL).trans hgap

open MathIR.YM.CanonicalTransferOperatorVacuum MathIR.YM.SU2PhysicalTransferEigenbasis
  MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward in
/-- **Two chains ⇒ gap uniform in the cutoff.** -/
theorem uniformGap_of_twoChainClosure (R : Run) (h : TwoChainClosure R) :
    ∃ Lphys : ℝ, 0 < Lphys ∧ ∀ᶠ N in atTop, ∃ L : ℕ, 2 ≤ L ∧ ∃ hβ : 0 ≤ R.β N,
      ∀ (l : ℕ) [NeZero l], L ≤ l →
        ∀ V : PrincipalEigenpair (spatialTorus3D l) (R.β N),
          ∀ k : physPosIdx (spatialTorus3D l) hβ, k ≠ physZeroIdx (spatialTorus3D l) hβ V →
            Real.log 2 / Lphys ≤ physExcitationEnergy (spatialTorus3D l) hβ V k / R.a N :=
  uniformGap_of_coreSeed R (coreSeed_of_twoChainClosure R h)

/-! ## Non-triviality checks -/

/-- No run has a constant coupling schedule, so the constant-strong-coupling witness
`GroundedCubeSeedTarget.groundedTarget_of_constant_strong` cannot instantiate a run. -/
theorem run_not_constant (R : Run) (b : ℝ) : R.β ≠ fun _ => b := by
  intro h
  have := R.af
  rw [h] at this
  exact GroundedCubeSeedTarget.constant_not_asymptoticallyFree b this

/-- The run hypotheses are consistent: `β_N = N + 1` with `a_N = exp(-(3π²/11) β_N)`, the exact
one-loop rate. -/
def exampleRun : Run where
  β := fun N => (N : ℝ) + 1
  a := fun N => Real.exp (-(3 * Real.pi ^ 2 / 11 * ((N : ℝ) + 1)))
  a_pos := fun _ => Real.exp_pos _
  a_tendsto := by
    have hN : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hc : 0 < 3 * Real.pi ^ 2 / 11 := by positivity
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hN.const_mul_atTop hc))
  af := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  oneLoop := by
    have : (fun N : ℕ => (Real.log (Real.exp (-(3 * Real.pi ^ 2 / 11 * ((N : ℝ) + 1)))) +
        (3 * Real.pi ^ 2 / 11) * ((N : ℝ) + 1)) / ((N : ℝ) + 1)) = fun _ => 0 := by
      funext N
      rw [Real.log_exp]
      ring
    rw [this]
    exact tendsto_const_nhds

/-- The constant local density `κ`. -/
def constObs (κ : ℝ) : LocalObs4D where
  supp := ∅
  toFun := fun _ => κ
  depends_only := fun _ _ _ => rfl
  continuous_restrict := fun _ => continuous_const

theorem effZ_const (κ : ℝ) (n : ℕ) [NeZero n] :
    effZ (constObs κ) n = Real.exp ((n : ℝ) ^ 4 * κ) := by
  have hA : effAction (constObs κ) n = fun _ => (n : ℝ) ^ 4 * κ := by
    funext ω
    simp [effAction, constObs, Finset.sum_const, Finset.card_univ]
  rw [effZ, fvGibbsZ, tiltZ, hA]
  simp

/-- Constant densities have zero effective deficit. -/
theorem effDeficit_const (κ : ℝ) (n : ℕ) [NeZero n] [NeZero (2 * n)] :
    effDeficit (constObs κ) n = 0 := by
  rw [effDeficit, effZ_const, effZ_const, Real.log_exp, Real.log_exp]
  push_cast
  ring

/-- Constant densities have zero Dobrushin norm and any range. -/
theorem dobrushinNorm_const (κ : ℝ) : dobrushinNorm (constObs κ) = 0 := by
  simp [dobrushinNorm, constObs]

theorem suppInBox_const (κ : ℝ) (r : ℕ) : SuppInBox (constObs κ) r := by
  intro e he
  simp [constObs] at he

/-- **No free lunch from a degenerate interface.** If a constant density represents the bare
cubes to accuracy `ε`, the bare deficit is already at most `17 ε`. -/
theorem cubeDeficit_le_of_const_witness {M n : ℕ} [NeZero n] [NeZero (2 * n)] {β c ε κ : ℝ}
    (h1 : Represents (M * n) β (constObs κ) n c ε)
    (h2 : Represents (M * (2 * n)) β (constObs κ) (2 * n) c ε) :
    cubeDeficit (M * n) β ≤ 17 * ε := by
  have := cubeDeficit_le_effDeficit h1 h2
  rwa [effDeficit_const, zero_add] at this

instance instNeZeroTwoMulEight : NeZero (2 * 8) := ⟨by norm_num⟩

/-- **The UV claim is not weaker than the core.** The core statement yields a UV witness with
the constant density (`θ = 0`, range `0`), coarse side `8`, error `1/25600` and lower window
`0`. With `IRClaim` for constants (`effDeficit_const`), `UVClaim` is therefore equivalent to the
core statement: the split relocates the difficulty, it does not reduce it. -/
theorem uvClaim_of_coreSeed (R : Run) (hC : CoreSeed R) :
    ∃ Lhi : ℝ, UVClaim R 0 0 (1/25600) 0 Lhi 8 := by
  obtain ⟨Lphys, -, hev⟩ := hC
  refine ⟨8 * Lphys, ?_⟩
  filter_upwards [hev, R.af.eventually (eventually_ge_atTop 0)] with N hN hβ
  obtain ⟨L, hL, haL, hD⟩ := hN
  set c := Real.log (partition (cube (L * 8)) (R.β N)) / (8 : ℝ) ^ 4 with hc
  have hz (m : ℕ) [NeZero m] : Real.log (effZ (constObs 0) m) = 0 := by
    rw [effZ_const, mul_zero, Real.exp_zero, Real.log_one]
  refine ⟨L, constObs 0, c, by omega, suppInBox_const 0 0, (dobrushinNorm_const 0).le,
    ?_, ?_, ?_, ?_⟩
  · have := R.a_pos N
    positivity
  · push_cast
    linarith
  · unfold Represents
    rw [hz]
    have : c * ((8 : ℕ) : ℝ) ^ 4 = Real.log (partition (cube (L * 8)) (R.β N)) := by
      rw [hc]; push_cast; field_simp
    rw [this]
    norm_num
  · unfold Represents
    rw [hz]
    have hd := (cubeDeficit_dyadic_sharp hL hβ hD 3).2
    have h8 : 2 ^ 3 * L = L * 8 := by ring
    rw [h8] at hd
    have hdef : cubeDeficit (L * 8) (R.β N) =
        16 * Real.log (partition (cube (L * 8)) (R.β N)) -
          Real.log (partition (cube (L * (2 * 8))) (R.β N)) := by
      change 16 * Real.log (partition (cube (L * 8)) (R.β N)) -
        Real.log (partition (cube (2 * (L * 8))) (R.β N)) = _
      rw [show 2 * (L * 8) = L * (2 * 8) by ring]
    have hnn := cubeDeficit_nonneg (show 2 ≤ L * 8 by omega) hβ
    have : c * (((2 * 8 : ℕ)) : ℝ) ^ 4 =
        16 * Real.log (partition (cube (L * 8)) (R.β N)) := by
      rw [hc]; push_cast; field_simp; norm_num
    rw [this, abs_le]
    norm_num at hd
    constructor <;> linarith

end NovemberBridge.TwoChainEndpoint

end

#print axioms NovemberBridge.TwoChainEndpoint.cubeDeficit_le_effDeficit
#print axioms NovemberBridge.TwoChainEndpoint.coreSeed_of_two_chains
#print axioms NovemberBridge.TwoChainEndpoint.coreSeed_of_twoChainClosure
#print axioms NovemberBridge.TwoChainEndpoint.uniformGap_of_coreSeed
#print axioms NovemberBridge.TwoChainEndpoint.uniformGap_of_twoChainClosure
#print axioms NovemberBridge.TwoChainEndpoint.run_not_constant
#print axioms NovemberBridge.TwoChainEndpoint.exampleRun
#print axioms NovemberBridge.TwoChainEndpoint.effDeficit_const
#print axioms NovemberBridge.TwoChainEndpoint.dobrushinNorm_const
#print axioms NovemberBridge.TwoChainEndpoint.cubeDeficit_le_of_const_witness
#print axioms NovemberBridge.TwoChainEndpoint.uvClaim_of_coreSeed
