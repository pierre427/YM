/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.SU2OttoReznikoffConcreteGibbsBridge
import MathIR.YM.BalabanRestrictedScreeningToRS7Bridge
import MathIR.YM.BalabanRS7ToGroundedMassGapBridge

/-!
# Otto–Reznikoff Concrete `SU(2)` Gibbs Differentiation → RS-7 Bridge (Wall 2, Round 6)

This module snaps the concrete `SU(2)` Otto–Reznikoff Gibbs differentiation and Poincaré gap engine
(`MathIR.YM.SU2OttoReznikoffConcreteGibbsBridge`) onto our Round 4–5 Wall 2 RS-7 and
`GroundedMassGapTop` bridges (`BalabanRestrictedScreeningToRS7Bridge`,
`BalabanRS7ToGroundedMassGapBridge`), all on the exact `SU2WilsonMeasureAndGauge.SU2` type:

1. `MathIR.YM.SU2OttoReznikoffConcreteGibbsBridge` (`law_of_total_variance_wilsonMeasure`,
   `wilsonMeasure_sweep_variance_telescoping`, `hasDerivAt_mixedHessian_wilsonAction_abs_le`,
   `su2_4d_strong_coupling_concrete_poincare_gap`,
   `su2_4d_small_field_linear_in_beta_concrete_poincare_gap`),
2. `MathIR.YM.BalabanRestrictedScreeningToRS7Bridge` (`bare_exterior_mix_to_rs7_spectral_exclusion`),
3. `MathIR.YM.BalabanRS7ToGroundedMassGapBridge` (`grounded_ir_transferGap_with_twoLoop_af_spacing`).

## What this module establishes

- **`strong_coupling_window_le_otto_reznikoff_threshold`:**
  Proves `0 < β → 7 * β < 1 → 9 * |β| < √3`, showing that `GroundedMassGapTop`'s strong-coupling
  IR window `(0, 1 / 7)` sits strictly inside the single-link Otto–Reznikoff Poincaré window
  `(0, √3 / 9)`.
- **`wilsonMeasure_ltv_and_sweep_telescoping_engine`:**
  Packages the exact Law of Total Variance (`law_of_total_variance_wilsonMeasure`), the Marton /
  Efron–Stein single-sweep telescoping variance identity (`wilsonMeasure_sweep_variance_telescoping`),
  and the exact mixed-Hessian bound (`|∇_{i,b} ∇_{j,a} (β H)| ≤ |β| * |sharedPlaqs P i j|`) on
  `wilsonMeasure (prodHaar (Fin N)) β P`.
- **`su2_strong_coupling_poincare_and_ir_transferGap`:**
  Pairs `su2_4d_strong_coupling_concrete_poincare_gap` (using `strong_coupling_window_le_otto_reznikoff_threshold`
  to discharge `9 * |β| < √3` from `0 < β < 1 / 7`) with `grounded_ir_transferGap_with_twoLoop_af_spacing`
  (`HasTransferGap L β (-log (7 * β))` + `latSpacing2Loop_pos` + `latSpacing2Loop_tendsto_zero`).
- **`su2_small_field_linear_beta_poincare_with_rs7_screening`:**
  Pairs the small-field linear-in-`β` Otto–Reznikoff concrete Poincaré gap
  (`γ_concrete = ((5 - α) * β - 4)^2 / (5 * β - 4) > 0` for `β ≥ 2`, `0 ≤ α < 5`, `4 / (5 - α) < β`)
  with `bare_exterior_mix_to_rs7_spectral_exclusion` (`c_scr < 1 / 24` → `DobrushinShlosmanCondition` +
  `dsPhysicalMass (24 * c_scr) ℓ > 0` + soft-spectrum exclusion `ν (Ioo 0 m_phys) = 0`).

## `what_it_does_not_establish` (Gate-C Honesty)

- Single-link Otto–Reznikoff (`9 * |β| < √3 ≈ 0.19245`) is a **strong-coupling baseline only**:
  past `β ≈ 1.01`, single-link `S³` Ricci curvature is overwhelmed by Wilson cosine non-convexity
  and 18 neighboring links (the 4D tangential spin-wave wall), so single-link Otto–Reznikoff does
  **not** prove `c_scr < 1 / 24` across `β ∈ [1.5, 15]` without coarse block-spin coarsening.
- In `su2_strong_coupling_poincare_and_ir_transferGap` and
  `su2_small_field_linear_beta_poincare_with_rs7_screening`, the sweep/contraction hypotheses
  (`hrec0`, `hrecS`, `hsingle_poinc`, `htail`) and RS-7 screening/dissipation hypotheses (`hMix`,
  `hscreen`, `hlate`) remain explicit conditional premises; this module does not prove an
  unconditional continuum 4D Yang–Mills mass gap.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped BigOperators

namespace MathIR.YM.BalabanOttoReznikoffToRS7Bridge

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2AsymptoticFreedomMassScaling
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.SU2OttoReznikoffConcreteGibbs
open MathIR.YM.SU24DBlockOttoReznikoffGapBridge
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage15SeparatedBlocks
open MathIR.YM.BalabanRestrictedScreeningToRS7Bridge
open MathIR.YM.BalabanRS7ToGroundedMassGapBridge
open MathIR.YM.SU2RS7FixedPhysicalCubeDobrushin
open MathIR.YM.WilsonLateTranslateSpectralExclusion
open MathIR.YM.GroundedMassGapTop

/-- **Theorem 1 (Inclusion of Strong-Coupling IR Window `(0, 1/7)` inside Otto–Reznikoff Window `(0, √3/9)`):**
Every `β` in `GroundedMassGapTop`'s IR window `0 < β < 1 / 7` automatically satisfies
`9 * |β| < √3` (since `81 / 49 < 3`). -/
theorem strong_coupling_window_le_otto_reznikoff_threshold {β : ℝ}
    (hβ : 0 < β) (h7 : 7 * β < 1) :
    9 * |β| < Real.sqrt 3 := by
  rw [abs_of_pos hβ]
  have hsq : (9 * β) ^ 2 < 3 := by nlinarith
  have h1 : Real.sqrt ((9 * β) ^ 2) < Real.sqrt 3 :=
    Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rwa [Real.sqrt_sq (by positivity)] at h1

/-- **Theorem 2 (Exact Law of Total Variance + Marton Sweep Telescoping + Mixed-Hessian Bound):**
Packages the three exact differential/variance identities of `SU2OttoReznikoffConcreteGibbsBridge`
on `wilsonMeasure (prodHaar (Fin N)) β P`. -/
theorem wilsonMeasure_ltv_and_sweep_telescoping_engine
    {V : Type*} {N : ℕ} {src dst : Fin N → V}
    (β : ℝ) (P : Finset (Plaq src dst)) (i j : Fin N) (U : Fin N → SU2)
    (a b : Fin 3 → ℝ)
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
    (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1)
    {F : (Fin N → SU2) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bd : ∀ W, |F W| ≤ M) :
    (probVariance (wilsonMeasure (prodHaar (Fin N)) β P) F =
      (∫ W, condVarLink β P i F W ∂(wilsonMeasure (prodHaar (Fin N)) β P)) +
      probVariance (wilsonMeasure (prodHaar (Fin N)) β P) (condExpectLink β P i F)) ∧
    (probVariance (wilsonMeasure (prodHaar (Fin N)) β P) F -
      probVariance (wilsonMeasure (prodHaar (Fin N)) β P) (fullSweep β P F) =
      ∑ k : Fin N,
        ∫ W, condVarLink β P k (partialSweep β P F k.val) W
          ∂(wilsonMeasure (prodHaar (Fin N)) β P)) ∧
    (|β * vec4Dot (su2SandwichTangent (U i) SU2.one b) (dStapleSum i j P U a)| ≤
      |β| * ((sharedPlaqs P i j).card : ℝ)) :=
  ⟨law_of_total_variance_wilsonMeasure β P i hF hF_bd,
   wilsonMeasure_sweep_variance_telescoping β P hF hF_bd,
   (hasDerivAt_mixedHessian_wilsonAction_abs_le β P i j U a b ha hb).2⟩

/-- **Theorem 3 (Strong-Coupling Baseline: Concrete Otto–Reznikoff Poincaré Gap + IR Transfer Gap):**
On `0 < β < 1 / 7` (automatically discharging `9 * |β| < √3` via
`strong_coupling_window_le_otto_reznikoff_threshold`), pairs
`su2_4d_strong_coupling_concrete_poincare_gap` with
`grounded_ir_transferGap_with_twoLoop_af_spacing` (exact Wilson `β_W = 4 / g²`). -/
theorem su2_strong_coupling_poincare_and_ir_transferGap
    {V : Type*} {N : ℕ} {src dst : Fin N → V}
    {β Λ_lat : ℝ} (hβ : 0 < β) (h7 : 7 * β < 1) (hΛ : 0 < Λ_lat)
    (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (P : Finset (Plaq src dst))
    (h4d : ∀ i : Fin N, (incidentPlaqs P i).card ≤ 6)
    {F : (Fin N → SU2) → ℝ} {M_bd : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M_bd)
    {g : Fin N → ℝ} {d : ℕ → Fin N → ℝ} {C_fin : ℝ}
    (hC_fin_nn : 0 ≤ C_fin) (hg_nn : ∀ j, 0 ≤ g j) (hd_nn : ∀ m j, 0 ≤ d m j)
    (hrec0 : ∀ j : Fin N,
      d 0 j ≤ g j + ∑ k : Fin N,
        if k.val < j.val then (su2OttoReznikoffKappa β P k j / Real.sqrt 3) * d 0 k else 0)
    (hrecS : ∀ (m : ℕ) (j : Fin N),
      d (m + 1) j ≤
        (∑ k : Fin N,
          if j.val < k.val then (su2OttoReznikoffKappa β P k j / Real.sqrt 3) * d m k else 0) +
        (∑ k : Fin N,
          if k.val < j.val then (su2OttoReznikoffKappa β P k j / Real.sqrt 3) * d (m + 1) k else 0))
    (hsingle_poinc : ∀ (m : ℕ) (i : Fin N),
      3 * ∫ U, condVarLink β P i (partialSweep β P ((fullSweep β P)^[m] F) i.val) U
        ∂(wilsonMeasure (prodHaar (Fin N)) β P) ≤ (d m i) ^ 2)
    (htail : ∀ m : ℕ,
      probVariance (wilsonMeasure (prodHaar (Fin N)) β P) ((fullSweep β P)^[m + 1] F) ≤
        C_fin * (9 * |β| / Real.sqrt 3) ^ 2 * ∑ j : Fin N, (d m j) ^ 2) :
    let γ : ℝ := 3 * (1 - 9 * |β| / Real.sqrt 3) ^ 2
    0 < γ ∧
    γ * probVariance (wilsonMeasure (prodHaar (Fin N)) β P) F ≤ ∑ j : Fin N, (g j) ^ 2 ∧
    HasTransferGap L β (-Real.log (7 * β)) ∧
    0 < latSpacing2Loop Λ_lat β ∧
    Tendsto (latSpacing2Loop Λ_lat) atTop (𝓝 0) := by
  have hOR := su2_4d_strong_coupling_concrete_poincare_gap β P h4d
    (strong_coupling_window_le_otto_reznikoff_threshold hβ h7)
    hF hF_bd hC_fin_nn hg_nn hd_nn hrec0 hrecS hsingle_poinc htail
  have hIR := grounded_ir_transferGap_with_twoLoop_af_spacing hβ h7 hΛ L hL
  exact ⟨hOR.1, hOR.2, hIR.1, hIR.2.1, hIR.2.2⟩

/-- **Theorem 4 (Small-Field Linear-in-`β` Otto–Reznikoff Poincaré Gap + RS-7 Soft-Spectrum Exclusion):**
Pairs `su2_4d_small_field_linear_in_beta_concrete_poincare_gap` with
`bare_exterior_mix_to_rs7_spectral_exclusion` (`c_scr < 1 / 24`). -/
theorem su2_small_field_linear_beta_poincare_with_rs7_screening
    {V : Type*} {N_link d s N_blk : ℕ} [NeZero s] [NeZero N_blk]
    {src dst : Fin N_link → V}
    (β α : ℝ) (P : Finset (Plaq src dst)) (z : Fin N_link → ℝ)
    (κ : Fin N_link → Fin N_link → ℝ)
    (hκ_diag : ∀ i, κ i i = 0) (hκ_sym : ∀ i j, κ i j = κ j i) (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hβ : 2 ≤ β) (hα0 : 0 ≤ α) (hα5 : α < 5)
    (hz : ∀ i, 5 * β ≤ z i) (hrow : ∀ i, ∑ j : Fin N_link, κ i j ≤ α * β)
    (hβ_thresh : 4 / (5 - α) < β)
    {F : (Fin N_link → SU2) → ℝ} {M_bd : ℝ} (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M_bd)
    {g : Fin N_link → ℝ} {d_sw : ℕ → Fin N_link → ℝ} {C_fin : ℝ}
    (hC_fin_nn : 0 ≤ C_fin) (hg_nn : ∀ j, 0 ≤ g j) (hd_nn : ∀ m j, 0 ≤ d_sw m j)
    (hrec0 : ∀ j : Fin N_link,
      d_sw 0 j ≤ g j + ∑ k : Fin N_link,
        if k.val < j.val then (κ k j / (5 * β - 4)) * d_sw 0 k else 0)
    (hrecS : ∀ (m : ℕ) (j : Fin N_link),
      d_sw (m + 1) j ≤
        (∑ k : Fin N_link, if j.val < k.val then (κ k j / (5 * β - 4)) * d_sw m k else 0) +
        (∑ k : Fin N_link, if k.val < j.val then (κ k j / (5 * β - 4)) * d_sw (m + 1) k else 0))
    (hsingle_poinc : ∀ (m : ℕ) (i : Fin N_link),
      (5 * β - 4) * ∫ U, condVarLink β P i (partialSweep β P ((fullSweep β P)^[m] F) i.val) U
        ∂(wilsonMeasure (prodHaar (Fin N_link)) β P) ≤ (d_sw m i) ^ 2)
    (htail : ∀ m : ℕ,
      probVariance (wilsonMeasure (prodHaar (Fin N_link)) β P) ((fullSweep β P)^[m + 1] F) ≤
        C_fin * (α * β / (5 * β - 4)) ^ 2 * ∑ j : Fin N_link, (d_sw m j) ^ 2)
    {c_scr ℓ s_dissip : ℝ} {v : Block d N_blk × Fin d → SU2} {q r : Block d N_blk}
    (hSep : ¬ InCollar q r) (hc_pos : 0 < c_scr) (hc_lt : c_scr < 1 / 24)
    (hMix : ∀ U V_obs : (Link d s N_blk → SU2) → ℝ,
      Measurable U → Measurable V_obs → IsTouchingExteriorTest q U → IsTouchingExteriorTest r V_obs →
      ∀ F_bd G_bd : ℝ, (∀ W, |U W| ≤ F_bd) → (∀ W, |V_obs W| ≤ G_bd) →
        |ProbabilityTheory.covariance U V_obs (condLaw5 β v)| ≤ c_scr * F_bd * G_bd)
    (hℓ : 0 < ℓ) (hs_dissip : 0 < s_dissip) {L : ℕ} (hL : 2 ≤ L)
    (infl_core : CubeBoundaryPlaq L → ℝ)
    (hscreen : InteriorScreeningHypothesis L infl_core c_scr)
    (ν : Measure ℝ) [IsFiniteMeasure ν] {b : ℝ} (hb : b < 1)
    (hlate : ∀ t : ℕ,
      lowFreqDissip ν s_dissip (dsPhysicalMass (24 * c_scr) ℓ) t ≤
        b * totalDissip ν s_dissip t) :
    let γ_concrete : ℝ := ((5 - α) * β - 4) ^ 2 / (5 * β - 4)
    0 < γ_concrete ∧
    γ_concrete * probVariance (wilsonMeasure (prodHaar (Fin N_link)) β P) F ≤ ∑ j : Fin N_link, (g j) ^ 2 ∧
    DobrushinShlosmanCondition infl_core (24 * c_scr) ∧
    0 < dsPhysicalMass (24 * c_scr) ℓ ∧
    ν (Ioo (0 : ℝ) (dsPhysicalMass (24 * c_scr) ℓ)) = 0 := by
  have hOR := su2_4d_small_field_linear_in_beta_concrete_poincare_gap β α P z κ
    hκ_diag hκ_sym hκ_nn hβ hα0 hα5 hz hrow hβ_thresh
    hF hF_bd hC_fin_nn hg_nn hd_nn hrec0 hrecS hsingle_poinc htail
  have hrs7 := bare_exterior_mix_to_rs7_spectral_exclusion hSep hc_pos hc_lt hMix hℓ hs_dissip hL
    infl_core hscreen ν hb hlate
  exact ⟨hOR.2.1, hOR.2.2.2, hrs7.1, hrs7.2.1, hrs7.2.2.1⟩

#print axioms strong_coupling_window_le_otto_reznikoff_threshold
#print axioms wilsonMeasure_ltv_and_sweep_telescoping_engine
#print axioms su2_strong_coupling_poincare_and_ir_transferGap
#print axioms su2_small_field_linear_beta_poincare_with_rs7_screening

end MathIR.YM.BalabanOttoReznikoffToRS7Bridge
