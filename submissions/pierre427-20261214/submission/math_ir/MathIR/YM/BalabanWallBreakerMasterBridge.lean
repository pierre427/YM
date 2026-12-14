/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanMultiScaleChartPropagationBridge
import MathIR.YM.BalabanBulkExteriorScreeningBridge
import MathIR.YM.BalabanMultiScaleAFSummabilityBridge
import MathIR.YM.BalabanBulkScreeningToRS7Bridge
import MathIR.YM.BalabanMultiScaleNonVacuousWitnessBridge
import MathIR.YM.BalabanMultiScaleIRMatchingBridge
import MathIR.YM.BalabanRestrictedScreeningToRS7Bridge
import MathIR.YM.BalabanStage15To17ContinuumOSBridge
import MathIR.YM.BalabanRS7ToGroundedMassGapBridge
import MathIR.YM.BalabanOttoReznikoffToRS7Bridge

/-!
# Wall-Breaker Master Bridge Anchor (`coord/s6-wall-breaker`, Rounds 1–6)

Unified top-level entry point composing all 10 audited Wall 1 (Multi-Scale UV RG Chart Propagation)
and Wall 2 (Gauge-Invariant Bulk Interior Screening → RS-7 → `GroundedMassGapTop`) bridge modules
built across Rounds 1–6 on exact `SU2WilsonMeasureAndGauge.SU2`, with **zero direct or transitive
imports** of any quarantined module (`BalabanAsymptoticFreedomToStrongCouplingBridge`,
`SU2MultiPointOSReconstructionAndClusteringBridge`,
`SU2TwoLoopAsymptoticFreedomLambdaScalingBridge`).

## What this module establishes

- **`wall1_multiscale_chart_ir_matching_and_continuum_os_anchor`:**
  Composes Round 1's volume-uniform large-`β` chart concentration onto
  `balabanFullCovariantLinkThreshold = 1 / 73728`
  (`eventually_uniform_coarseLinkDefect_fullCovariantThreshold`, with symmetric split `1 / 147456`)
  and Round 5's continuum OS reconstruction with spectral gap `M_phys > 0`
  (`wilson_continuum_os_gap_of_ir_matched_chart_budget`, with `hGapNorm` as an explicit lattice
  hypothesis).
- **`wall2_bulk_screening_rs7_and_grounded_mass_gap_anchor`:**
  Composes Round 2's pre-Gaussian separated-block mixed-difference cancellation
  (`separated_block_mixed_action_zero`), Round 4's bare-measure exterior mixing → RS-7 spectral
  exclusion (`bare_exterior_mix_to_rs7_spectral_exclusion`), and Round 5's
  `grounded_physicalMassGap_of_rs7_oneStep_running` (`PhysicalMassGap` + DS + soft-spectrum
  exclusion).
- **`wall_breaker_unconditional_leaves_anchor`:**
  Packages the four 100% unconditional / non-vacuous leaves proved across Rounds 1–6:
  1. `exists_nonvacuous_all_scales_rg_survival_and_chart_budget` (Round 3),
  2. `exists_nonvacuous_ir_matched_multiscale_chart_budget` (Round 4),
  3. `grounded_ir_transferGap_with_twoLoop_af_spacing` (Round 5, `0 < β < 1 / 7`, `L ≥ 3`), and
  4. `strong_coupling_window_le_otto_reznikoff_threshold` (Round 6, `0 < β < 1 / 7 ⇒ 9|β| < √3`).

## `what_it_does_not_establish` (Gate-C Honesty)

- This master anchor does **not** prove the 4D continuum `SU(2)` Yang–Mills mass gap
  unconditionally:
  - In Wall 1, deriving `hGapNorm`, the RG mass tower `m_tower`, and the per-scale chart-tail
    majorization `hB_dom` from the interacting 4D `SU(2)` path integral remains open.
  - In Wall 2, deriving `c_scr < 1 / 24` (`hMix`, `hscreen`), `hlate`, and `ScaleTransfer` /
    `OneStep + Running` across the intermediate-coupling window `β ∈ [1.5, 15]` remains open.
- Only `wall_breaker_unconditional_leaves_anchor` requires no open RG or screening hypotheses
  (assuming only the explicit strong-coupling range `0 < β < 1/7`, `L ≥ 3`, `Λ_lat > 0`, plus
  internal satisfiability witnesses).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped MatrixOrder BigOperators NNReal RealInnerProductSpace

namespace MathIR.YM.BalabanWallBreakerMasterBridge

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2AsymptoticFreedomMassScaling
open MathIR.YM.WilsonTropicalDobrushinClustering
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage2FreeGaussianRG (matCLM)
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage15SeparatedBlocks
open MathIR.YM.BalabanCoupledMultiBlockRGContraction
open MathIR.YM.BalabanSmallLargeFieldRG
open MathIR.YM.BalabanMultiScaleChartPropagationBridge
open MathIR.YM.BalabanBulkExteriorScreeningBridge
open MathIR.YM.BalabanMultiScaleNonVacuousWitnessBridge
open MathIR.YM.BalabanMultiScaleIRMatchingBridge
open MathIR.YM.BalabanRestrictedScreeningToRS7Bridge
open MathIR.YM.BalabanStage15To17ContinuumOSBridge
open MathIR.YM.BalabanRS7ToGroundedMassGapBridge
open MathIR.YM.BalabanOttoReznikoffToRS7Bridge
open MathIR.YM.WilsonContinuumLimitOSReconstruction
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OSContinuousSemigroupAndTightness
open MathIR.YM.SU2RS7FixedPhysicalCubeDobrushin
open MathIR.YM.WilsonLateTranslateSpectralExclusion
open MathIR.YM.GroundedMassGapTop

/-- **Master Anchor 1 (Wall 1: Chart Concentration + Non-Degenerate IR Witness + Continuum OS Gap):**
Composes Round 1's `N`-uniform large-`β` coarse-link defect tail onto `1 / 73728` with Round 5's
continuum OS reconstruction with spectral gap `M_phys > 0` (under the explicit lattice hypotheses). -/
theorem wall1_multiscale_chart_ir_matching_and_continuum_os_anchor
    {d s : ℕ} [NeZero s] (hs : 2 ≤ s) (hd : 2 ≤ d)
    {β_IR Λ_lat L_max C_sf C_lf c_P μ γ_poly a_KP g₀ : ℝ}
    (hβ_IR_ne : β_IR ≠ 0) (hβ_IR_lt : |β_IR| < wilson4DDobrushinThreshold)
    (hL_max : 0 < L_max)
    (hCsf : 0 ≤ C_sf) (hClf : 0 ≤ C_lf) (hcP : 0 < c_P)
    (hμ : 0 < μ) (ha : 0 < a_KP) (hγ : a_KP + Real.log μ < γ_poly)
    (hg0_pos : 0 < g₀) (hg0_le : g₀ ≤ kpCouplingThreshold C_sf C_lf c_P μ γ_poly a_KP)
    (h0_le : balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) 0 ≤ 1 / 2)
    (β m_lat : ℕ → ℝ) (n : ℕ → ℕ) (m_tower ε : ℕ → ℕ → ℝ)
    (hL : ∀ k : ℕ, (2 : ℝ) ^ (n k) * latSpacing2Loop Λ_lat (β k) ≤ L_max)
    (hUV : ∀ k : ℕ, m_tower k 0 = m_lat k)
    (hIR : ∀ k : ℕ, wilson4DLatticeMass β_IR ≤ m_tower k (n k))
    (hε_nn : ∀ k j : ℕ, 0 ≤ ε k j)
    (hε_le : ∀ k j : ℕ, ε k j ≤ balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j)
    (hstep : ∀ k : ℕ, ∀ j < n k, (1 - ε k j) * m_tower k (j + 1) ≤ 2 * m_tower k j)
    (B : MultiScaleChartTailBudget)
    (hB_dom : ∀ j, B.factor j * B.tail j ≤ balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j)
    (W : WilsonLatticeSequence) {α : Type*} [Countable α]
    (obsPair : ∀ k, α → α → List (Plaq (W.src k) (W.dst k)))
    (i₀ : α) (hVacLoop : ∀ k, obsPair k i₀ i₀ = [])
    (T_op : (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ))
    (hFix : T_op (Finsupp.single i₀ (1 : ℝ)) = Finsupp.single i₀ 1)
    (hSymm : ∀ k i j,
      wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k i j) =
      wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k j i))
    (hRP : ∀ k (c : α →₀ ℝ),
      0 ≤ kernelBilin (fun i j =>
        wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k i j)) c c)
    (hOpSymm : ∀ k (x y : α →₀ ℝ),
      let Kk := fun i j => wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k i j)
      kernelBilin Kk (T_op x) y = kernelBilin Kk x (T_op y))
    (hContr : ∀ k (x : α →₀ ℝ),
      let Kk := fun i j => wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k i j)
      kernelBilin Kk (T_op x) (T_op x) ≤ kernelBilin Kk x x)
    (hGapNorm : ∀ k (x : α →₀ ℝ),
      let M_phys :=
        (wilson4DLatticeMass β_IR *
          Real.exp (-2 * ∑' j, balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j)) / L_max
      let Kk := fun i j => wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k i j)
      let x₀ := Finsupp.single i₀ (1 : ℝ)
      let xc := x - kernelBilin Kk x₀ x • x₀
      kernelBilin Kk (T_op xc) (T_op xc) ≤ Real.exp (-2 * M_phys) * kernelBilin Kk xc xc) :
    (∀ᶠ β' : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (q : Block d N)
      (e : EL d s N q → SU2), e ∈ ExtSmall β' (β' ^ (1 / 8 : ℝ)) q →
      (0 < Fintype.card (FreeIdxB d s N q)) →
      ∀ (V_c : EuclideanSpace ℝ (FreeIdxB d s N q) → SU2) (L_V K : ℝ≥0),
      (∀ x y, qd (V_c x) (V_c y) ≤ (L_V : ℝ) * dist x y) →
      0 < K → L_V * ‖matCLM (CFC.sqrt ((Kq d s N q)⁻¹))‖₊ ≤ K →
      (∫ y, (1 - SU2.halfTr (V_c y)) ∂gaussE β' q e ≤ 1 / 147456) →
      let δ := deltaE d s β' (boxScale d s * β' ^ (1 / 8 : ℝ))
      let ε' := epsE d s β' (β' ^ (1 / 8 : ℝ))
      (locLawE β' q e {x | balabanFullCovariantLinkThreshold ≤ 1 - SU2.halfTr (V_c x)}).toReal ≤
        (Real.exp (2 * δ) / (1 - ε')) *
          (2 * Real.exp (-(1 / 147456 : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2))) + ε') ∧
    let M_phys :=
      (wilson4DLatticeMass β_IR *
        Real.exp (-2 * ∑' j, balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j)) / L_max
    0 < M_phys ∧
    (∀ J : ℕ, B.eps J ≤ B.eps 0 + ∑' j, balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j) ∧
    (∃ (φ : ℕ → ℕ) (K_lim : α → α → ℝ)
      (hSymm_lim : ∀ i j, K_lim i j = K_lim j i)
      (hRP_lim : ∀ c : α →₀ ℝ, 0 ≤ kernelBilin K_lim c c)
      (T : OSHilbert (limitOSForm K_lim hSymm_lim hRP_lim) →L[ℝ]
           OSHilbert (limitOSForm K_lim hSymm_lim hRP_lim)),
      let F := limitOSForm K_lim hSymm_lim hRP_lim
      let Ω := osToHilbert F (osMk F (Finsupp.single i₀ (1 : ℝ)))
      StrictMono φ ∧ ‖Ω‖ = 1 ∧ T Ω = Ω ∧
      (∀ ψ ∈ vacOrtho Ω, ‖T ψ‖ ≤ Real.exp (-M_phys) * ‖ψ‖) ∧
      (∀ (m_n : ℕ) (ψ φ' : OSHilbert F),
        |⟪ψ, (T ^ m_n) φ'⟫ - ⟪Ω, ψ⟫ * ⟪Ω, φ'⟫| ≤
          Real.exp (-M_phys * (m_n : ℝ)) * ‖vacSubtract Ω ψ‖ * ‖vacSubtract Ω φ'‖)) :=
  ⟨eventually_uniform_coarseLinkDefect_fullCovariantThreshold hs hd,
   wilson_continuum_os_gap_of_ir_matched_chart_budget hβ_IR_ne hβ_IR_lt hL_max
     hCsf hClf hcP hμ ha hγ hg0_pos hg0_le h0_le β m_lat n m_tower ε
     hL hUV hIR hε_nn hε_le hstep B hB_dom W obsPair i₀ hVacLoop T_op hFix
     hSymm hRP hOpSymm hContr hGapNorm⟩

/-- **Master Anchor 2 (Wall 2: Pre-Gaussian Factorization + RS-7 Spectral Exclusion + `PhysicalMassGap`):**
Composes Round 2's exact pre-Gaussian separated-block mixed-difference cancellation with Round 5's
`grounded_physicalMassGap_of_rs7_oneStep_running`. -/
theorem wall2_bulk_screening_rs7_and_grounded_mass_gap_anchor
    {d s N : ℕ} [NeZero s] [NeZero N]
    {β c_scr ℓ s_dissip β_IR : ℝ} {v : Block d N × Fin d → SU2} {q r : Block d N}
    (hSep : ¬ InCollar q r) (hc_pos : 0 < c_scr) (hc_lt : c_scr < 1 / 24)
    (hMix : ∀ U V : (Link d s N → SU2) → ℝ,
      Measurable U → Measurable V → IsTouchingExteriorTest q U → IsTouchingExteriorTest r V →
      ∀ F G : ℝ, (∀ W, |U W| ≤ F) → (∀ W, |V W| ≤ G) →
        |ProbabilityTheory.covariance U V (condLaw5 β v)| ≤ c_scr * F * G)
    (hℓ : 0 < ℓ) (hs_dissip : 0 < s_dissip) {L : ℕ} (hL : 2 ≤ L)
    (infl_core : CubeBoundaryPlaq L → ℝ)
    (hscreen : InteriorScreeningHypothesis L infl_core c_scr)
    (ν : Measure ℝ) [IsFiniteMeasure ν] {b : ℝ} (hb : b < 1)
    (hlate : ∀ t : ℕ,
      lowFreqDissip ν s_dissip (dsPhysicalMass (24 * c_scr) ℓ) t ≤
        b * totalDissip ν s_dissip t)
    {R θ : ℝ → ℝ} (hβ_IR_pos : 0 < β_IR) (hβ_IR_7 : 7 * β_IR < 1)
    (hO : OneStep R θ β_IR) (hR : Running R θ β_IR) :
    (∀ W₀₀ W₁₀ W₀₁ W₁₁ : Link d s N → SU2,
      (∀ ℓ', blk ℓ'.1 ≠ q → W₁₀ ℓ' = W₀₀ ℓ') →
      (∀ ℓ', blk ℓ'.1 ≠ q → W₁₁ ℓ' = W₀₁ ℓ') →
      (∀ ℓ', blk ℓ'.1 ≠ r → W₀₁ ℓ' = W₀₀ ℓ') →
      (∀ ℓ', blk ℓ'.1 ≠ r → W₁₁ ℓ' = W₁₀ ℓ') →
      (wilsonDev W₁₁ - wilsonDev W₁₀) - (wilsonDev W₀₁ - wilsonDev W₀₀) = 0) ∧
    PhysicalMassGap ∧
    DobrushinShlosmanCondition infl_core (24 * c_scr) ∧
    0 < dsPhysicalMass (24 * c_scr) ℓ ∧
    ν (Ioo (0 : ℝ) (dsPhysicalMass (24 * c_scr) ℓ)) = 0 :=
  ⟨fun W₀₀ W₁₀ W₀₁ W₁₁ hq₀ hq₁ hr₀ hr₁ =>
     separated_block_mixed_action_zero hSep W₀₀ W₁₀ W₀₁ W₁₁ hq₀ hq₁ hr₀ hr₁,
   grounded_physicalMassGap_of_rs7_oneStep_running hSep hc_pos hc_lt hMix hℓ hs_dissip hL
     infl_core hscreen ν hb hlate hβ_IR_pos hβ_IR_7 hO hR⟩

/-- **Master Anchor 3 (Unconditional & Non-Vacuous Leaves Across Rounds 1–6):**
Packages all four unconditional strong-coupling / internal non-vacuity leaves proved in
`coord/s6-wall-breaker`:
1. Concrete non-vacuous all-scale RG survival + chart-tail budget witness (Round 3),
2. Concrete non-degenerate IR-matched multi-scale chart-tail witness (Round 4),
3. Unconditional strong-coupling IR transfer gap + 2-loop AF spacing on `0 < β < 1/7` (Round 5),
4. Inclusion of the strong-coupling IR window `(0, 1/7)` inside the single-link Otto–Reznikoff
   Poincaré window `(0, √3/9)` (Round 6). -/
theorem wall_breaker_unconditional_leaves_anchor
    {β Λ_lat : ℝ} (hβ : 0 < β) (h7 : 7 * β < 1) (hΛ : 0 < Λ_lat)
    (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (∃ (g₀ : ℝ) (R m_gap ε : ℕ → ℝ) (B : MultiScaleChartTailBudget),
      0 < g₀ ∧ R 0 = 1 ∧ m_gap 0 = 1 ∧ B.eps 0 = 1 / 10 ∧
      Summable R ∧ Tendsto R atTop (𝓝 0) ∧
      0 < m_gap 0 * Real.exp (-2 * ∑' j, ε j) ∧
      (∀ k : ℕ, m_gap 0 * Real.exp (-2 * ∑' j, ε j) ≤ m_gap k) ∧
      (∀ J : ℕ, B.eps J ≤ B.eps 0 + ∑' j, balabanErr 1 1 1 (ymBeta0 2) (g₀ ^ 2) j)) ∧
    (∃ (β_IR g₀ L_max : ℝ) (β_seq m_lat : ℕ → ℝ) (B : MultiScaleChartTailBudget),
      0 < β_IR ∧ |β_IR| < wilson4DDobrushinThreshold ∧ 0 < g₀ ∧ 0 < L_max ∧ B.eps 0 = 1 / 10 ∧
      (∀ k : ℕ, 0 < latSpacing2Loop 1 (β_seq k)) ∧
      let M_phys :=
        (wilson4DLatticeMass β_IR *
          Real.exp (-2 * ∑' j, balabanErr 1 1 1 b0_SU2 (g₀ ^ 2) j)) / L_max
      0 < M_phys ∧
      (∀ k : ℕ, 0 < M_phys * latSpacing2Loop 1 (β_seq k) ∧
        M_phys * latSpacing2Loop 1 (β_seq k) ≤ m_lat k) ∧
      (∀ J : ℕ, B.eps J ≤ B.eps 0 + ∑' j, balabanErr 1 1 1 b0_SU2 (g₀ ^ 2) j)) ∧
    HasTransferGap L β (-Real.log (7 * β)) ∧
    0 < latSpacing2Loop Λ_lat β ∧
    Tendsto (latSpacing2Loop Λ_lat) atTop (𝓝 0) ∧
    9 * |β| < Real.sqrt 3 := by
  obtain ⟨g₀, R, m_gap, ε, B, hg0, _, hR0, hm0, hB0, hsum, htend, hpos, hle, hB⟩ :=
    exists_nonvacuous_all_scales_rg_survival_and_chart_budget
  obtain ⟨β_IR, g₀', L_max, β_seq, m_lat, B', hβIR, hβIRlt, hg0', _, hLmax, hB'0, ha', hM, hMle, hB'⟩ :=
    exists_nonvacuous_ir_matched_multiscale_chart_budget
  have hIR := grounded_ir_transferGap_with_twoLoop_af_spacing hβ h7 hΛ L hL
  exact ⟨⟨g₀, R, m_gap, ε, B, hg0, hR0, hm0, hB0, hsum, htend, hpos, hle, hB⟩,
    ⟨β_IR, g₀', L_max, β_seq, m_lat, B', hβIR, hβIRlt, hg0', hLmax, hB'0, ha', hM, hMle, hB'⟩,
    hIR.1, hIR.2.1, hIR.2.2,
    strong_coupling_window_le_otto_reznikoff_threshold hβ h7⟩

#print axioms wall1_multiscale_chart_ir_matching_and_continuum_os_anchor
#print axioms wall2_bulk_screening_rs7_and_grounded_mass_gap_anchor
#print axioms wall_breaker_unconditional_leaves_anchor

end MathIR.YM.BalabanWallBreakerMasterBridge
