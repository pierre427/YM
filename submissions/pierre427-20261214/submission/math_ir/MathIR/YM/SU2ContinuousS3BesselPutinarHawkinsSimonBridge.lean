/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.ContinuousS3BesselCFBridge
import MathIR.YM.SU2HawkinsSimonPutinarSOSContractionBridge

/-!
# Wave 6 Bridge: Unconditional Bare Continuous `S³` Heat-Bath Putinar SOS + Bessel CF → Hawkins–Simon Contraction at `z = 6`

Directly discharges the abstract moment hypotheses of Wave 5's
`SU2HawkinsSimonPutinarSOSContractionBridge` on the **actual bare continuous single-link `S³`
heat-bath measure `exp(z x) √(1 - x²) dx` at `z = 6`** using `ContinuousS3IntegralBridge`
(`s3Moment_sd_base`, `s3Moment_sd_succ`, `house_s3_z6_deg4_continuous_defect_ratio_collapsed`)
and `ContinuousS3BesselCFBridge` (`s3Moment_ratio_z6_enclosure`,
`house_s3_z6_deg4_continuous_defect_ratio_lt_exact`,
`house_s3_z6_deg4_continuous_defect_ratio_lt_26_1000`).

### Main Results (Zero Abstract Moment Hypotheses!)
1. **Unconditional Continuous `S³` Heat-Bath Defect Probability (`s3HeatBathDefectProb_z6_bounds`):**
   Defines `s3HeatBathDefectProb z τ := s3DefectMass z τ / s3Moment z 0` and proves
   unconditionally at `z = 6, τ = 0`:
     `0 ≤ s3HeatBathDefectProb 6 0 < 1618653 / 63184000 < 26 / 1000 < 1 / 32`,
   strictly inside the Wall 1 Hawkins–Simon contracting cone (`1 / 32 = 3.125%`) — with **zero
   abstract moment hypotheses**!
2. **Unconditional Hawkins–Simon Positive Lyapunov Sub-Eigenvector (`unconditional_s3_z6_hawkins_simon_lyapunov`):**
   Feeds `s3HeatBathDefectProb 6 0` directly into `wall1_hawkins_simon_defect_ceilings` at both
   `(a_b = 4/5, a_d = 3, p11 = 1/4)` and `(a_b = 4/5, a_d = 2, p11 = 1/4)`, proving existence of
   strict positive Lyapunov sub-eigenvectors `(w0, w1) > (0, 0)` with `T(p_bad(6, 0)) w < w`.
3. **Explicit Lyapunov Vector `(8, 21)` & All-`k` Geometric Decay (`unconditional_s3_z6_explicit_lyapunov_geom_decay`):**
   Proves unconditionally on the exact continuous `S³` heat-bath defect probability
   `p := s3HeatBathDefectProb 6 0` that `(w0, w1) = (8, 21)` satisfies the exact one-step
   contraction `T(p) (8, 21) ≤ (99 / 100) • (8, 21)` and hence **all-`k` geometric decay**
   `iterTiltedR (4/5) 3 p (1/4) k (8, 21) ≤ (99 / 100)^k • (8, 21)` for every `k : ℕ`!
4. **Unconditional Product-Replica Screening Margin (`30×` Below `1 / 24`) & Wall 2 Contract Snap
   (`unconditional_s3_z6_product_defect_margin_lt_bulkThreshold`,
   `bulkInteriorScreeningContract_of_s3_z6_product_defect`):**
   Proves unconditionally `2 * (s3HeatBathDefectProb 6 0)^2 < 1 / 700 < 1 / 24 = bulkScreeningThreshold`,
   and snaps directly into `SU2GoodBadEventBulkScreeningBridge.bulkInteriorScreeningContract_of_crossRatio_invariant`
   whenever `((ν.prod ν) B).toReal ≤ (s3HeatBathDefectProb 6 0)^2` and `2 * ((t - 1) / (t + 1)) ≤ 1 / 25`
   (`1 / 25 + 1 / 700 = 29 / 700 < 1 / 24`).

### `what_it_does_not_establish` (Honest Scope Boundary)
- **Single-link conditional vs. joint 4D bulk Wilson measure:** `exp(z x) √(1 - x²) dx` is the
  **single-link conditional** (staple-field `z = β ‖∑_{p ∋ e} S_p‖`) heat-bath measure on `S³`
  (discharging `p_bad < 26 / 1000 < 1 / 32` on good exterior configurations with `z ≥ 6`). It
  does **not** by itself prove that the unconditional joint multi-link 4D bulk Wilson measure in
  `β ∈ [1.5, 15]` satisfies `z ≥ 6` everywhere or discharges `c_scr < 1 / 24` on the full
  4D intermediate-coupling canyon.
- Does not by itself establish the continuum 4D Yang–Mills mass gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace MathIR.YM.SU2ContinuousS3BesselPutinarHawkinsSimonBridge

open MathIR.StatMech.AveragedSeamDeterminant
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanStage15
open MathIR.YM.BalabanStage15SeparatedBlocks
open MathIR.YM.BalabanBulkExteriorScreeningBridge
open MathIR.YM.SU2BulkInteriorCovarianceScreening
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2GoodBadEventBulkScreeningBridge
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.ContinuousS3BesselCFBridge
open MathIR.YM.SU2HawkinsSimonPutinarSOSContractionBridge

/-! ## Section 1: Unconditional Continuous `S³` Heat-Bath Defect Probability at `z = 6` -/

/-- Normalized continuous single-link `S³` heat-bath defect probability
    `P_z(X ≤ τ) = s3DefectMass z τ / s3Moment z 0`. -/
noncomputable def s3HeatBathDefectProb (z τ : ℝ) : ℝ :=
  s3DefectMass z τ / s3Moment z 0

theorem s3DefectMass_nonneg (z τ : ℝ) (hτ : -1 ≤ τ) : 0 ≤ s3DefectMass z τ := by
  unfold s3DefectMass
  exact intervalIntegral.integral_nonneg hτ (fun x _ => s3Weight_nonneg z x)

theorem s3HeatBathDefectProb_nonneg (z τ : ℝ) (hτ : -1 ≤ τ) : 0 ≤ s3HeatBathDefectProb z τ :=
  div_nonneg (s3DefectMass_nonneg z τ hτ) (s3Moment_zero_pos z).le

/-- **Unconditional Bare Continuous `S³` Heat-Bath Defect-Mass Bound at `z = 6, τ = 0`:**
    Combines the exact Schwinger–Dyson moment collapse (`ContinuousS3IntegralBridge`) with the
    depth-8 modified-Bessel continued fraction `3012/3949 < I₂(6)/I₁(6)` (`ContinuousS3BesselCFBridge`)
    to prove `0 ≤ s3HeatBathDefectProb 6 0 < 1618653 / 63184000 < 26 / 1000 < 1 / 32`
    with **ZERO abstract moment hypotheses**! -/
theorem s3HeatBathDefectProb_z6_bounds :
    0 ≤ s3HeatBathDefectProb 6 0 ∧
    s3HeatBathDefectProb 6 0 < 1618653 / 63184000 ∧
    s3HeatBathDefectProb 6 0 < 26 / 1000 ∧
    s3HeatBathDefectProb 6 0 < 1 / 32 ∧
    s3HeatBathDefectProb 6 0 ≤ 1 := by
  have hnn : 0 ≤ s3HeatBathDefectProb 6 0 := s3HeatBathDefectProb_nonneg 6 0 (by norm_num)
  have hex : s3HeatBathDefectProb 6 0 < 1618653 / 63184000 :=
    house_s3_z6_deg4_continuous_defect_ratio_lt_exact
  have h26 : s3HeatBathDefectProb 6 0 < 26 / 1000 :=
    house_s3_z6_deg4_continuous_defect_ratio_lt_26_1000
  exact ⟨hnn, hex, h26, by linarith, by linarith⟩

/-! ## Section 2: Unconditional Hawkins–Simon Lyapunov Contraction & All-`k` Geometric Decay at `z = 6` -/

/-- **Unconditional Hawkins–Simon Positive Lyapunov Sub-Eigenvector on Bare Continuous `S³` at `z = 6`:**
    Discharges `wall1_hawkins_simon_defect_ceilings` unconditionally (zero abstract moment hypotheses!)
    at both `(a_b = 4/5, a_d = 3, p11 = 1/4)` and `(a_b = 4/5, a_d = 2, p11 = 1/4)`. -/
theorem unconditional_s3_z6_hawkins_simon_lyapunov :
    let p := s3HeatBathDefectProb 6 0
    (∃ w0 w1 : ℝ, 0 < w0 ∧ 0 < w1 ∧
      (1 - p) * (4 / 5 : ℝ) * w0 + p * 3 * w1 < w0 ∧
      (1 - 1 / 4 : ℝ) * (4 / 5 : ℝ) * w0 + (1 / 4 : ℝ) * 3 * w1 < w1) ∧
    (∃ w0 w1 : ℝ, 0 < w0 ∧ 0 < w1 ∧
      (1 - p) * (4 / 5 : ℝ) * w0 + p * 2 * w1 < w0 ∧
      (1 - 1 / 4 : ℝ) * (4 / 5 : ℝ) * w0 + (1 / 4 : ℝ) * 2 * w1 < w1) := by
  intro p
  have hb := s3HeatBathDefectProb_z6_bounds
  have hceil := wall1_hawkins_simon_defect_ceilings (p01 := p) hb.1 hb.2.2.2.2
  exact ⟨hceil.1.mpr hb.2.2.2.1, hceil.2.mpr (by linarith [hb.2.2.2.1])⟩

/-- Real-valued 2-state tilted transition step and its `k`-fold iterate. -/
def tiltedStepR (ab ad p01 p11 : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - p01) * ab * v.1 + p01 * ad * v.2,
   (1 - p11) * ab * v.1 + p11 * ad * v.2)

def iterTiltedR (ab ad p01 p11 : ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, v => v
  | k + 1, v => tiltedStepR ab ad p01 p11 (iterTiltedR ab ad p01 p11 k v)

/-- General real-valued all-`k` geometric decay from a Lyapunov sub-eigenvector `T w ≤ ρ w`. -/
theorem real_lyapunov_geom_decay
    {ab ad p01 p11 w0 w1 ρ : ℝ}
    (hab : 0 ≤ ab) (had : 0 ≤ ad)
    (hp01_nn : 0 ≤ p01) (hp01_le : p01 ≤ 1)
    (hp11_nn : 0 ≤ p11) (hp11_le : p11 ≤ 1)
    (hρ : 0 ≤ ρ)
    (hstep0 : (1 - p01) * ab * w0 + p01 * ad * w1 ≤ ρ * w0)
    (hstep1 : (1 - p11) * ab * w0 + p11 * ad * w1 ≤ ρ * w1) :
    ∀ k : ℕ,
      (iterTiltedR ab ad p01 p11 k (w0, w1)).1 ≤ ρ ^ k * w0 ∧
      (iterTiltedR ab ad p01 p11 k (w0, w1)).2 ≤ ρ ^ k * w1 := by
  have hc00 : 0 ≤ (1 - p01) * ab := mul_nonneg (by linarith) hab
  have hc01 : 0 ≤ p01 * ad := mul_nonneg hp01_nn had
  have hc10 : 0 ≤ (1 - p11) * ab := mul_nonneg (by linarith) hab
  have hc11 : 0 ≤ p11 * ad := mul_nonneg hp11_nn had
  intro k
  induction k with
  | zero => simp [iterTiltedR]
  | succ m ih =>
      rcases ih with ⟨ih0, ih1⟩
      have hρm : 0 ≤ ρ ^ m := pow_nonneg hρ m
      dsimp only [iterTiltedR, tiltedStepR]
      constructor
      · have h0 := mul_le_mul_of_nonneg_left ih0 hc00
        have h1 := mul_le_mul_of_nonneg_left ih1 hc01
        have hs := mul_le_mul_of_nonneg_left hstep0 hρm
        calc (1 - p01) * ab * (iterTiltedR ab ad p01 p11 m (w0, w1)).1 +
              p01 * ad * (iterTiltedR ab ad p01 p11 m (w0, w1)).2
            ≤ (1 - p01) * ab * (ρ ^ m * w0) + p01 * ad * (ρ ^ m * w1) := add_le_add h0 h1
          _ = ρ ^ m * ((1 - p01) * ab * w0 + p01 * ad * w1) := by ring
          _ ≤ ρ ^ m * (ρ * w0) := hs
          _ = ρ ^ (m + 1) * w0 := by rw [pow_succ]; ring
      · have h0 := mul_le_mul_of_nonneg_left ih0 hc10
        have h1 := mul_le_mul_of_nonneg_left ih1 hc11
        have hs := mul_le_mul_of_nonneg_left hstep1 hρm
        calc (1 - p11) * ab * (iterTiltedR ab ad p01 p11 m (w0, w1)).1 +
              p11 * ad * (iterTiltedR ab ad p01 p11 m (w0, w1)).2
            ≤ (1 - p11) * ab * (ρ ^ m * w0) + p11 * ad * (ρ ^ m * w1) := add_le_add h0 h1
          _ = ρ ^ m * ((1 - p11) * ab * w0 + p11 * ad * w1) := by ring
          _ ≤ ρ ^ m * (ρ * w1) := hs
          _ = ρ ^ (m + 1) * w1 := by rw [pow_succ]; ring

/-- **Unconditional Explicit Lyapunov Vector `(8, 21)` & All-`k` Geometric Decay (`ρ = 99 / 100`)
    on Bare Continuous `S³` Heat-Bath Measure at `z = 6`:**
    Proves unconditionally (zero abstract moment hypotheses!) that for
    `p = s3HeatBathDefectProb 6 0`, the explicit Lyapunov vector `(8, 21)` contracts by
    `≤ (99 / 100)^k` at EVERY RG horizon `k : ℕ`! -/
theorem unconditional_s3_z6_explicit_lyapunov_geom_decay :
    ∀ k : ℕ,
      (iterTiltedR (4 / 5) 3 (s3HeatBathDefectProb 6 0) (1 / 4) k (8, 21)).1 ≤
        (99 / 100 : ℝ) ^ k * 8 ∧
      (iterTiltedR (4 / 5) 3 (s3HeatBathDefectProb 6 0) (1 / 4) k (8, 21)).2 ≤
        (99 / 100 : ℝ) ^ k * 21 := by
  have hb := s3HeatBathDefectProb_z6_bounds
  exact real_lyapunov_geom_decay
    (by norm_num) (by norm_num) hb.1 hb.2.2.2.2 (by norm_num) (by norm_num) (by norm_num)
    (by linarith [hb.2.2.1]) (by norm_num)

/-! ## Section 3: Unconditional Product-Replica Screening Margin (`< 1 / 700 < 1 / 24`) & Wall 2 Contract Snap -/

/-- **Unconditional Product-Replica Screening Margin at `z = 6` (`30×` Below `1 / 24`):**
    On the bare continuous `S³` heat-bath measure at `z = 6`:
      `2 * (s3HeatBathDefectProb 6 0)^2 < 1 / 700 < 1 / 24 = bulkScreeningThreshold`. -/
theorem unconditional_s3_z6_product_defect_margin_lt_bulkThreshold :
    2 * (s3HeatBathDefectProb 6 0) ^ 2 < 1 / 700 ∧
    (1 / 700 : ℝ) < bulkScreeningThreshold := by
  have hb := s3HeatBathDefectProb_z6_bounds
  have hsq : (s3HeatBathDefectProb 6 0) ^ 2 ≤ (26 / 1000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hb.1 hb.2.2.1.le 2
  unfold bulkScreeningThreshold
  constructor
  · norm_num at hsq; linarith
  · norm_num

/-- **Direct Wall 2 `BulkInteriorScreeningContract` Construction from the Unconditional `z = 6`
    Continuous `S³` Heat-Bath Product-Defect Bound:**
    Whenever a crossing-invariant replica defect event `B` satisfies
    `((ν.prod ν) B).toReal ≤ (s3HeatBathDefectProb 6 0)^2` and the good-set cross-ratio satisfies
    `2 * ((t - 1) / (t + 1)) ≤ 1 / 25`, `BulkInteriorScreeningContract d s N β v q r` holds
    directly on `condLaw5 β v` (`1 / 25 + 1 / 700 = 29 / 700 < 1 / 24`)! -/
noncomputable def bulkInteriorScreeningContract_of_s3_z6_product_defect
    {d s N : ℕ} [NeZero s] [NeZero N] (β : ℝ)
    (v : Block d N × Fin d → SU2) (q r : Block d N) (hSep : ¬ InCollar q r)
    (ρ : Measure (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2))))
    (d_rep c_rep : (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2))) → ℝ≥0)
    (hd : Measurable d_rep) (hc : Measurable c_rep)
    (di : Integrable (fun w => (d_rep w : ℝ)) ρ)
    (ci : Integrable (fun w => (c_rep w : ℝ)) ρ)
    (hD_law : (twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r) =
      ρ.withDensity (fun w => (d_rep w : ℝ≥0∞)))
    (hC_law : Measure.map cross ((twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r)) =
      ρ.withDensity (fun w => (c_rep w : ℝ≥0∞)))
    {B : Set (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2)))}
    (hB : MeasurableSet B) (hInv : ∀ w, cross w ∈ B ↔ w ∈ B)
    {t : ℝ} (ht : 1 ≤ t)
    (hgood_cr : ∀ w ∉ B,
      (d_rep w : ℝ) ≤ t * (c_rep w : ℝ) ∧ (c_rep w : ℝ) ≤ t * (d_rep w : ℝ))
    (hB_le : (((twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r)) B).toReal ≤
      (s3HeatBathDefectProb 6 0) ^ 2)
    (ht_budget : 2 * ((t - 1) / (t + 1)) ≤ 1 / 25) :
    BulkInteriorScreeningContract d s N β v q r := by
  have hm := unconditional_s3_z6_product_defect_margin_lt_bulkThreshold.1
  have hlt : 2 * ((t - 1) / (t + 1)) +
      2 * (((twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r)) B).toReal <
      bulkScreeningThreshold := by
    unfold bulkScreeningThreshold
    linarith
  exact bulkInteriorScreeningContract_of_crossRatio_invariant β v q r hSep ρ d_rep c_rep
    hd hc di ci hD_law hC_law hB hInv ht hgood_cr hlt

/-- **Master Wave 6 Unconditional Theorem (`unconditional_s3_z6_bessel_putinar_hawkins_simon_master`):**
    Packages the entire zero-moment-hypothesis continuous `S³` heat-bath chain at `z = 6`:
    1. Certified Bessel CF first-moment enclosure `3012/3949 < m₁/m₀ < 295503/387430`,
    2. Unconditional defect probability `s3HeatBathDefectProb 6 0 < 1618653/63184000 < 26/1000 < 1/32`,
    3. Unconditional explicit Lyapunov vector `(8, 21)` with all-`k` geometric decay `(99/100)^k`,
    4. Unconditional product-replica screening margin `2 * p² < 1/700 < 1/24 = bulkScreeningThreshold`. -/
theorem unconditional_s3_z6_bessel_putinar_hawkins_simon_master :
    ((3012 / 3949 : ℝ) < s3Moment 6 1 / s3Moment 6 0 ∧
      s3Moment 6 1 / s3Moment 6 0 < (295503 / 387430 : ℝ)) ∧
    (s3HeatBathDefectProb 6 0 < 1618653 / 63184000 ∧ s3HeatBathDefectProb 6 0 < 1 / 32) ∧
    (∀ k : ℕ,
      (iterTiltedR (4 / 5) 3 (s3HeatBathDefectProb 6 0) (1 / 4) k (8, 21)).1 ≤
        (99 / 100 : ℝ) ^ k * 8 ∧
      (iterTiltedR (4 / 5) 3 (s3HeatBathDefectProb 6 0) (1 / 4) k (8, 21)).2 ≤
        (99 / 100 : ℝ) ^ k * 21) ∧
    (2 * (s3HeatBathDefectProb 6 0) ^ 2 < 1 / 700 ∧ (1 / 700 : ℝ) < bulkScreeningThreshold) :=
  ⟨s3Moment_ratio_z6_enclosure,
   ⟨s3HeatBathDefectProb_z6_bounds.2.1, s3HeatBathDefectProb_z6_bounds.2.2.2.1⟩,
   unconditional_s3_z6_explicit_lyapunov_geom_decay,
   unconditional_s3_z6_product_defect_margin_lt_bulkThreshold⟩

#print axioms MathIR.YM.SU2ContinuousS3BesselPutinarHawkinsSimonBridge.s3HeatBathDefectProb_z6_bounds
#print axioms MathIR.YM.SU2ContinuousS3BesselPutinarHawkinsSimonBridge.unconditional_s3_z6_hawkins_simon_lyapunov
#print axioms MathIR.YM.SU2ContinuousS3BesselPutinarHawkinsSimonBridge.unconditional_s3_z6_explicit_lyapunov_geom_decay
#print axioms MathIR.YM.SU2ContinuousS3BesselPutinarHawkinsSimonBridge.unconditional_s3_z6_product_defect_margin_lt_bulkThreshold
#print axioms MathIR.YM.SU2ContinuousS3BesselPutinarHawkinsSimonBridge.bulkInteriorScreeningContract_of_s3_z6_product_defect
#print axioms MathIR.YM.SU2ContinuousS3BesselPutinarHawkinsSimonBridge.unconditional_s3_z6_bessel_putinar_hawkins_simon_master

end MathIR.YM.SU2ContinuousS3BesselPutinarHawkinsSimonBridge
