/-
  MathIR/YM/SU2FixedSlicePressureAndExcitedTraceBridge.lean
  ---------------------------------------------------------
  Fixed-Slice Temporal Pressure Squeeze (`R → ∞`) and Explicit Doeblin Excited-Trace Bounds
  (`R ≥ 2`, `0 ≤ β`, NO `R = 1` premise; `seq 3556`, `seq 3569`, `seq 3572`, 2026-12-02;
  `leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero `admit`,
  zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  Companion report: `proofs/reports/YM_FIXED_SLICE_PRESSURE_EXCITED_TRACE_2026_12_02.md`.

  What IS formally proved (all KERNEL-CHECKED, built directly on the reviewed eigenbasis
  definitions in `SU2PhysicalTransferEigenbasisBridge.lean`, requiring NO `R = 1` premise):

  1. **Normalized Partition Sandwich (`R ≥ 2`, `0 ≤ β`):**
     - `normalized_seamGauge_sandwich`:
       `1 ≤ seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R ≤
         seamGaugeProjectedCyclicKernelIntegral S β 2 / E.r0 ^ 2`. The latter equals
       `∑' k : physPosIdx, (λ_k / E.r0)^2` by the eigenbasis partition identity at `R = 2`.
     - `kernelCMin_le_r0`, `seamGauge_le_kernelCMax_pow`, `normalized_seamGauge_two_le_exp_volume`:
       explicit spatial-volume and coupling upper bound
       `Z_2 / E.r0 ^ 2 ≤ (kernelCMax S β / kernelCMin S β)^2 = exp (4 * β * (|S.Plaq| + |S.Edge|))`.

  2. **Fixed-Slice Temporal Pressure Limit (`R → ∞`, `0 ≤ β`):**
     - `fixed_slice_normalized_log_div_squeeze`:
       `0 ≤ log(Z_R / E.r0^R) / R ≤ log(Z_2 / E.r0^2) / R` for all `R ≥ 2`.
     - `fixed_slice_normalized_log_div_tendsto_zero`:
       `Tendsto (fun R : ℕ+ => log(Z_R / E.r0^R) / R) atTop (𝓝 0)`.
     - `fixed_slice_pressure_tendsto_log_r0`:
       `Tendsto (fun R : ℕ+ => log(seamGaugeProjectedCyclicKernelIntegral S β R) / R) atTop (𝓝 (log E.r0))`.

  3. **Excited-Trace Identity & Doeblin `q^(R-2)` Exponential Decay (`R ≥ 2`, `0 ≤ β`):**
     - `physExcZ_eq_normalized_seamGauge_sub_one`:
       `excZ (physExcitationEnergy S hβ E) R (physZeroIdx S hβ E) = Z_R / E.r0 ^ R - 1`.
     - `doeblinContractionFactor_eq_one_sub_exp`:
       `q(S, β) := 1 - (kernelCMin S β / kernelCMax S β)^2 = 1 - exp (-4 * β * (|S.Plaq| + |S.Edge|))`.
     - `physExcZ_le_doeblin_pow_mul_excZ_two`:
       `0 ≤ Z_R / E.r0^R - 1 ≤ q(S, β)^(R - 2) * (Z_2 / E.r0^2 - 1) ≤ q(S, β)^(R - 2) * (Z_2 / E.r0^2)`.
     - `physExcZ_le_explicit_volume_coupling`:
       `0 ≤ Z_R / E.r0^R - 1 ≤ (1 - exp (-4 * β * (|S.Plaq| + |S.Edge|)))^(R - 2) * (exp (4 * β * (|S.Plaq| + |S.Edge|)) - 1)`.
     - `fixed_slice_log_normalized_le_doeblin` & `fixed_slice_normalized_seamGauge_tendsto_one`:
       `0 ≤ log(Z_R / E.r0^R) ≤ q(S, β)^(R - 2) * (Z_2 / E.r0^2 - 1)` and `Z_R / E.r0^R → 1` as `R → ∞`.

  classification: derived_lemma (fixed-slice temporal pressure squeeze and explicit volume/coupling
    excited-trace decay from the `R ≥ 2` physical transfer eigenbasis).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - **Fixed spatial slice only (`R → ∞` at fixed `S`):** Does NOT establish moving-volume limits
    (`R = L → ∞` jointly), thermodynamic-limit free energy density per 4D volume, or continuum
    extrapolation (`a → 0`).
  - **Exponential volume decay of the Doeblin gap:** At fixed `β > 0`, `1 - q(S, β) =
    exp(-4 * β * (|S.Plaq| + |S.Edge|))` decays exponentially in spatial volume (exponent
    proportional to `L³` on a 3D spatial torus `L³`), so the `q^(R-2)` bound is a finite-volume
    bound only and does NOT yield a volume-uniform spectral gap or a moving-volume winding bound.
  - **`R = 1` trace-class identity remains OPEN** and is neither assumed nor required here.
  - **Marked Wilson Gram (`H0`) & endpoint kernel terms:** Identifying `perGram` with the actual
    marked periodic Wilson Gram and controlling `t = 0` kernel terms remain separate open work.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PhysicalTransferEigenbasisBridge

set_option maxHeartbeats 400000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal RealInnerProductSpace
open MeasureTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2PhysicalTransferEigenbasis

namespace MathIR.YM.SU2FixedSlicePressureAndExcitedTrace

noncomputable section

variable (S : SpatialSlice)

-- ============================================================================
-- Section 1: Explicit Volume / Coupling Bounds on `E.r0`, `Z_R`, and Doeblin `q`
-- ============================================================================

/-- Explicit spatial-volume + coupling exponent `4 * β * (|S.Plaq| + |S.Edge|)`
(proportional to `β * L³` on a 3D spatial torus of side `L`). -/
def sliceVolumeCouplingExponent (β : ℝ) : ℝ :=
  4 * β * ((Fintype.card S.Plaq : ℝ) + (Fintype.card S.Edge : ℝ))

/-- Doeblin contraction factor `q(S, β) = 1 - (c_min / c_max)²`. -/
def doeblinContractionFactor (β : ℝ) : ℝ :=
  1 - (kernelCMin S β / kernelCMax S β) ^ 2

/-- Exact exponential formula for `(c_min / c_max)²` and `q(S, β)` with spatial volume
`|S.Plaq| + |S.Edge|` and coupling `β` displayed explicitly. -/
theorem doeblinContractionFactor_eq_one_sub_exp (β : ℝ) :
    (kernelCMin S β / kernelCMax S β) ^ 2 = Real.exp (-sliceVolumeCouplingExponent S β) ∧
    doeblinContractionFactor S β = 1 - Real.exp (-sliceVolumeCouplingExponent S β) := by
  have hratio : kernelCMin S β / kernelCMax S β =
      Real.exp (-2 * β * ((Fintype.card S.Plaq : ℝ) + (Fintype.card S.Edge : ℝ))) := by
    unfold kernelCMin kernelCMax
    rw [← Real.exp_sub]
    congr 1; ring
  have hsq : (kernelCMin S β / kernelCMax S β) ^ 2 = Real.exp (-sliceVolumeCouplingExponent S β) := by
    rw [hratio, sq, ← Real.exp_add]
    unfold sliceVolumeCouplingExponent
    congr 1; ring
  exact ⟨hsq, by unfold doeblinContractionFactor; rw [hsq]⟩

/-- Exact exponential formula for `(c_max / c_min)²`. -/
theorem kernelCMax_div_kernelCMin_sq_eq_exp (β : ℝ) :
    (kernelCMax S β / kernelCMin S β) ^ 2 = Real.exp (sliceVolumeCouplingExponent S β) := by
  have hratio : kernelCMax S β / kernelCMin S β =
      Real.exp (2 * β * ((Fintype.card S.Plaq : ℝ) + (Fintype.card S.Edge : ℝ))) := by
    unfold kernelCMin kernelCMax
    rw [← Real.exp_sub]
    congr 1; ring
  rw [hratio, sq, ← Real.exp_add]
  unfold sliceVolumeCouplingExponent
  congr 1; ring

lemma doeblinContractionFactor_bounds {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) :
    0 ≤ doeblinContractionFactor S β ∧ doeblinContractionFactor S β < 1 := by
  have hlt1 : doeblinContractionFactor S β < 1 :=
    (transferOpNorm_finite_volume_doeblin_gap hβ E).1
  have hratio_le : kernelCMin S β / kernelCMax S β ≤ 1 := by
    rw [div_le_one (kernelCMax_pos S β)]
    have h1 := wilsonTransferKernel_bounds S hβ (fun _ => 1) (fun _ => 1)
    linarith [h1.1, h1.2]
  have hnn : 0 ≤ kernelCMin S β / kernelCMax S β :=
    div_nonneg (kernelCMin_pos S β).le (kernelCMax_pos S β).le
  exact ⟨by unfold doeblinContractionFactor; nlinarith, hlt1⟩

/-- Lower bound `kernelCMin S β ≤ E.r0` for every `0 ≤ β` and `E : PrincipalEigenpair S β`,
proved directly from the constant gauge-invariant observable `1`. -/
theorem kernelCMin_le_r0 {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) :
    kernelCMin S β ≤ E.r0 := by
  let oneObs : BoundedMeasurableObs (SpatialConfig S) :=
    contToObs S (ContinuousMap.const (SpatialConfig S) (1 : ℝ))
  have hnorm1 : ‖obsToL2 S oneObs‖ = 1 := by
    have hsq : ‖obsToL2 S oneObs‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, obsToL2_inner]
      unfold l2Inner
      have h1U : ∀ U : SpatialConfig S, oneObs U = 1 := fun _ => rfl
      simp [h1U]
    nlinarith [norm_nonneg (obsToL2 S oneObs)]
  have hinner_ge : kernelCMin S β ≤ ⟪obsToL2 S oneObs, transferOpL2 S β (obsToL2 S oneObs)⟫ := by
    rw [transferOpL2_obsToL2, obsToL2_inner]
    unfold l2Inner
    have hpt : ∀ U : SpatialConfig S, kernelCMin S β ≤ oneObs U * (transferOp S β oneObs) U := by
      intro U
      have h1U : oneObs U = 1 := rfl
      rw [h1U, one_mul]
      change kernelCMin S β ≤ ∫ V : SpatialConfig S, wilsonTransferKernel S β U V * 1 ∂(sliceHaar S)
      have h1 : (∫ _ : SpatialConfig S, kernelCMin S β ∂(sliceHaar S)) = kernelCMin S β := by simp
      rw [← h1]
      refine integral_mono (integrable_const _) ?_ fun V => ?_
      · refine Integrable.of_bound
          ((((measurable_wilsonTransferKernel S β).comp (measurable_const.prodMk measurable_id)).mul
            measurable_const).aestronglyMeasurable)
          (kernelCMax S β) (Eventually.of_forall fun V => ?_)
        rw [mul_one, Real.norm_eq_abs, abs_of_pos (wilsonTransferKernel_pos S β U V)]
        exact (wilsonTransferKernel_bounds S hβ U V).2
      · rw [mul_one]
        exact (wilsonTransferKernel_bounds S hβ U V).1
    have hconst : (∫ _ : SpatialConfig S, kernelCMin S β ∂(sliceHaar S)) = kernelCMin S β := by simp
    rw [← hconst]
    refine integral_mono (integrable_const _) ?_ hpt
    obtain ⟨C, hC⟩ := (transferOp S β oneObs).bounded'
    refine Integrable.of_bound
      ((oneObs.measurable'.mul (transferOp S β oneObs).measurable').aestronglyMeasurable)
      C (Eventually.of_forall fun U => ?_)
    have h1U : oneObs U = 1 := rfl
    rw [h1U, one_mul, Real.norm_eq_abs]
    exact hC U
  have hcs : ⟪obsToL2 S oneObs, transferOpL2 S β (obsToL2 S oneObs)⟫ ≤ E.r0 := by
    calc ⟪obsToL2 S oneObs, transferOpL2 S β (obsToL2 S oneObs)⟫
        ≤ ‖obsToL2 S oneObs‖ * ‖transferOpL2 S β (obsToL2 S oneObs)‖ := real_inner_le_norm _ _
      _ ≤ ‖obsToL2 S oneObs‖ * (E.r0 * ‖obsToL2 S oneObs‖) :=
          mul_le_mul_of_nonneg_left (transferOpL2_norm_le_r0 S E (obsToL2 S oneObs)) (norm_nonneg _)
      _ = E.r0 := by rw [hnorm1]; ring
  exact hinner_ge.trans hcs

/-- Explicit upper bound `seamGaugeProjectedCyclicKernelIntegral S β R ≤ (kernelCMax S β) ^ R`
for every `0 ≤ β` and `R ≥ 2` (`[NeZero R]`). -/
theorem seamGauge_le_kernelCMax_pow {β : ℝ} (hβ : 0 ≤ β) (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    seamGaugeProjectedCyclicKernelIntegral S β R ≤ (kernelCMax S β) ^ R := by
  have habs : |β| = β := abs_of_nonneg hβ
  have hle_triv := seamGauge_le_trivialHolonomy_of_nonneg S hβ R hR
  refine hle_triv.trans ?_
  rw [← trivialHolonomyCyclicTraceIntegral_eq_kernelIntegral,
    trivialHolonomyCyclicTraceIntegral_eq_kernelTrace, kernelTrace]
  have hconst : (∫ _ : SpatialConfig S, (kernelCMax S β) ^ R ∂(sliceHaar S)) = (kernelCMax S β) ^ R := by
    simp
  rw [← hconst]
  refine integral_mono ?_ (integrable_const _) fun U => ?_
  · have hm : Measurable (fun U : SpatialConfig S => iterKernel S β R U U) :=
      (iterKernel_bounds_and_meas S β R (by omega)).1.comp (measurable_id.prodMk measurable_id)
    refine Integrable.of_bound hm.aestronglyMeasurable ((kernelCMax S β) ^ R)
      (Eventually.of_forall fun U => ?_)
    have hbd := (iterKernel_bounds_and_meas S β R (by omega)).2 U U
    rw [habs] at hbd
    have hpos : 0 < iterKernel S β R U U :=
      lt_of_lt_of_le (pow_pos (kernelCMin_pos S β) R) hbd.1
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    exact hbd.2
  · have hbd := (iterKernel_bounds_and_meas S β R (by omega)).2 U U
    rw [habs] at hbd
    exact hbd.2

/-- Explicit spatial-volume and coupling bound on the normalized `R = 2` Hilbert–Schmidt trace:
`seamGaugeProjectedCyclicKernelIntegral S β 2 / E.r0 ^ 2 ≤ (c_max / c_min)² = exp(4 β (|P| + |E|))`. -/
theorem normalized_seamGauge_two_le_exp_volume {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) :
    seamGaugeProjectedCyclicKernelIntegral S β 2 / E.r0 ^ 2 ≤
      (kernelCMax S β / kernelCMin S β) ^ 2 ∧
    seamGaugeProjectedCyclicKernelIntegral S β 2 / E.r0 ^ 2 ≤
      Real.exp (sliceVolumeCouplingExponent S β) := by
  have hnum : seamGaugeProjectedCyclicKernelIntegral S β 2 ≤ (kernelCMax S β) ^ 2 :=
    seamGauge_le_kernelCMax_pow S hβ 2 (by norm_num)
  have hden : (kernelCMin S β) ^ 2 ≤ E.r0 ^ 2 :=
    pow_le_pow_left₀ (kernelCMin_pos S β).le (kernelCMin_le_r0 S hβ E) 2
  have h1 : seamGaugeProjectedCyclicKernelIntegral S β 2 / E.r0 ^ 2 ≤
      (kernelCMax S β / kernelCMin S β) ^ 2 := by
    rw [div_pow]
    calc seamGaugeProjectedCyclicKernelIntegral S β 2 / E.r0 ^ 2
        ≤ (kernelCMax S β) ^ 2 / E.r0 ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg E.r0)
      _ ≤ (kernelCMax S β) ^ 2 / (kernelCMin S β) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (kernelCMin_pos S β) 2) hden
  exact ⟨h1, by rwa [kernelCMax_div_kernelCMin_sq_eq_exp S β] at h1⟩

-- ============================================================================
-- Section 2: Normalized Partition Sandwich & Fixed-Slice Temporal Pressure Squeeze
-- ============================================================================

/-- **Normalized Partition Sandwich (`R ≥ 2`, `0 ≤ β`, NO `R = 1` premise):**
For every `R ≥ 2`:
`1 ≤ seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R ≤ seamGaugeProjectedCyclicKernelIntegral S β 2 / E.r0 ^ 2`,
where `Z_2 / E.r0 ^ 2 = ∑' k : physPosIdx S hβ, (physEigenval S hβ k.1 / E.r0) ^ 2`. -/
theorem normalized_seamGauge_sandwich {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    1 ≤ seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R ∧
    seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R ≤
      seamGaugeProjectedCyclicKernelIntegral S β 2 / E.r0 ^ 2 := by
  have hZR := physZth_eq_normalized_seamGauge S hβ E R hR
  have hge1 : 1 ≤ seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R := by
    rw [← hZR.2.1]; exact hZR.2.2
  have hnormR := (normalized_seamGauge_eq_tsum_exp_neg_energy S hβ E R hR).1
  have hnorm2 := (normalized_seamGauge_eq_tsum_exp_neg_energy S hβ E 2 le_rfl).1
  have hsummR : Summable (fun k : physPosIdx S hβ => (physEigenval S hβ k.1 / E.r0) ^ R) := by
    refine ((seamGauge_eq_tsum_physEigenval_pow S hβ R hR).1.mul_right (E.r0 ^ R)⁻¹).congr fun k => ?_
    rw [div_pow, div_eq_mul_inv]
  have hsumm2 : Summable (fun k : physPosIdx S hβ => (physEigenval S hβ k.1 / E.r0) ^ 2) := by
    refine ((seamGauge_eq_tsum_physEigenval_pow S hβ 2 le_rfl).1.mul_right (E.r0 ^ 2)⁻¹).congr fun k => ?_
    rw [div_pow, div_eq_mul_inv]
  have hle2 : seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R ≤
      seamGaugeProjectedCyclicKernelIntegral S β 2 / E.r0 ^ 2 := by
    rw [hnormR, hnorm2]
    refine hsummR.tsum_le_tsum (fun k => ?_) hsumm2
    have hdiv_nn : 0 ≤ physEigenval S hβ k.1 / E.r0 := div_nonneg k.2.le E.r0_pos.le
    have hdiv_le1 : physEigenval S hβ k.1 / E.r0 ≤ 1 :=
      (div_le_one E.r0_pos).mpr ((physEigenval_zero_eq_r0 S hβ E).2 k.1)
    exact pow_le_pow_of_le_one hdiv_nn hdiv_le1 hR
  exact ⟨hge1, hle2⟩

/-- **Logarithmic Pressure Squeeze Inequality (`R ≥ 2`, `0 ≤ β`):**
`0 ≤ Real.log (Z_R / E.r0 ^ R) / R ≤ Real.log (Z_2 / E.r0 ^ 2) / R`. -/
theorem fixed_slice_normalized_log_div_squeeze {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    0 ≤ Real.log (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R) / (R : ℝ) ∧
    Real.log (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R) / (R : ℝ) ≤
      Real.log (seamGaugeProjectedCyclicKernelIntegral S β 2 / E.r0 ^ 2) / (R : ℝ) := by
  have hsand := normalized_seamGauge_sandwich S hβ E R hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hZR_pos : 0 < seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R :=
    lt_of_lt_of_le zero_lt_one hsand.1
  refine ⟨div_nonneg (Real.log_nonneg hsand.1) hR_pos.le,
    div_le_div_of_nonneg_right (Real.log_le_log hZR_pos hsand.2) hR_pos.le⟩

/-- **Fixed-Slice Normalized Log-Ratio Vanishes as `R → ∞` (`0 ≤ β`, NO `R = 1` premise):** -/
theorem fixed_slice_normalized_log_div_tendsto_zero {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) :
    Tendsto (fun R : ℕ+ =>
      Real.log (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ (R : ℕ)) / (R : ℝ))
      atTop (𝓝 0) := by
  set C : ℝ := Real.log (seamGaugeProjectedCyclicKernelIntegral S β 2 / E.r0 ^ 2)
  have hcast_atTop : Tendsto (fun R : ℕ+ => (R : ℕ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨⟨b + 1, Nat.succ_pos b⟩, fun a ha => ?_⟩
    have : b + 1 ≤ (a : ℕ) := ha
    omega
  have hC_tend : Tendsto (fun R : ℕ+ => C / (R : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun R : ℕ+ => ((R : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hcast_atTop)
    have hmul : Tendsto (fun R : ℕ+ => C * ((R : ℝ))⁻¹) atTop (𝓝 (C * 0)) :=
      hinv.const_mul C
    simpa only [div_eq_mul_inv, mul_zero] using hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ+)] with R hR
    exact (fixed_slice_normalized_log_div_squeeze S hβ E R hR).1
  · filter_upwards [eventually_ge_atTop (2 : ℕ+)] with R hR
    exact (fixed_slice_normalized_log_div_squeeze S hβ E R hR).2

/-- **MAIN THEOREM 1 (Fixed-Slice Temporal Pressure Limit `R → ∞`, `0 ≤ β`, NO `R = 1` premise):**
At every fixed spatial slice `S` and coupling `0 ≤ β`,
`Tendsto (fun R : ℕ+ => Real.log (seamGaugeProjectedCyclicKernelIntegral S β R) / (R : ℝ)) atTop (𝓝 (Real.log E.r0))`. -/
theorem fixed_slice_pressure_tendsto_log_r0 {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) :
    Tendsto (fun R : ℕ+ => Real.log (seamGaugeProjectedCyclicKernelIntegral S β R) / (R : ℝ))
      atTop (𝓝 (Real.log E.r0)) := by
  have h0 := fixed_slice_normalized_log_div_tendsto_zero S hβ E
  have hadd : Tendsto (fun R : ℕ+ =>
      Real.log (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ (R : ℕ)) / (R : ℝ) + Real.log E.r0)
      atTop (𝓝 (0 + Real.log E.r0)) :=
    h0.add tendsto_const_nhds
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ+)] with R hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast R.pos
  have hZR_ge1 : 1 ≤ seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ (R : ℕ) :=
    (normalized_seamGauge_sandwich S hβ E R hR).1
  have hZR_pos : 0 < seamGaugeProjectedCyclicKernelIntegral S β R := by
    have h1 := mul_pos (lt_of_lt_of_le zero_lt_one hZR_ge1) (pow_pos E.r0_pos R)
    rwa [div_mul_cancel₀ _ (pow_pos E.r0_pos R).ne'] at h1
  rw [Real.log_div hZR_pos.ne' (pow_pos E.r0_pos R).ne', Real.log_pow, sub_div,
    mul_div_cancel_left₀ _ hR_pos.ne', sub_add_cancel]

-- ============================================================================
-- Section 3: Excited-Trace Identity & Explicit Doeblin `q^(R-2)` Decay (`R ≥ 2`)
-- ============================================================================

/-- **Exact Excited-Trace Identity (`R ≥ 2`, `0 ≤ β`):**
`excZ (physExcitationEnergy S hβ E) R (physZeroIdx S hβ E) = Z_R / E.r0^R - 1 = ∑'_{k ≠ 0} (λ_k / E.r0)^R`. -/
theorem physExcZ_eq_normalized_seamGauge_sub_one {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    BridgeTwoMarkedThermalToVacuum.excZ (physExcitationEnergy S hβ E) (R : ℝ) (physZeroIdx S hβ E) =
      seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R - 1 ∧
    BridgeTwoMarkedThermalToVacuum.excZ (physExcitationEnergy S hβ E) (R : ℝ) (physZeroIdx S hβ E) =
      ∑' k : physPosIdx S hβ,
        if k = physZeroIdx S hβ E then (0 : ℝ) else (physEigenval S hβ k.1 / E.r0) ^ R := by
  classical
  have hZR := physZth_eq_normalized_seamGauge S hβ E R hR
  have hterm_eq : ∀ k : physPosIdx S hβ,
      Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E k)) = (physEigenval S hβ k.1 / E.r0) ^ R := by
    intro k
    unfold physExcitationEnergy
    have hpos : 0 < physEigenval S hβ k.1 / E.r0 := div_pos k.2 E.r0_pos
    have hexp : -((R : ℝ) * -Real.log (physEigenval S hβ k.1 / E.r0)) =
        (R : ℝ) * Real.log (physEigenval S hβ k.1 / E.r0) := by ring
    rw [hexp, mul_comm, Real.exp_mul, Real.exp_log hpos, Real.rpow_natCast]
  have h2 : BridgeTwoMarkedThermalToVacuum.excZ (physExcitationEnergy S hβ E) (R : ℝ)
      (physZeroIdx S hβ E) =
      ∑' k : physPosIdx S hβ,
        if k = physZeroIdx S hβ E then (0 : ℝ) else (physEigenval S hβ k.1 / E.r0) ^ R := by
    unfold BridgeTwoMarkedThermalToVacuum.excZ
    refine tsum_congr fun k => ?_
    split_ifs with hk
    · rfl
    · exact hterm_eq k
  have h1 : BridgeTwoMarkedThermalToVacuum.excZ (physExcitationEnergy S hβ E) (R : ℝ)
      (physZeroIdx S hβ E) = seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R - 1 := by
    rw [← hZR.2.1]
    unfold BridgeTwoMarkedThermalToVacuum.excZ BridgeTwoMarkedThermalToVacuum.Zth
    have hsumm_exc : Summable (fun k : physPosIdx S hβ =>
        if k = physZeroIdx S hβ E then (0 : ℝ)
        else Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E k))) :=
      hZR.1.of_nonneg_of_le (fun k => by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
        (fun k => by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl])
    have hsingle_summ : Summable (fun k : physPosIdx S hβ =>
        if k = physZeroIdx S hβ E then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {physZeroIdx S hβ E}) fun k hk =>
        if_neg (by simpa using hk)
    have hsingle_sum : (∑' k : physPosIdx S hβ, if k = physZeroIdx S hβ E then (1 : ℝ) else 0) = 1 := by
      rw [tsum_ite_eq]
    have hadd : (∑' k : physPosIdx S hβ,
          if k = physZeroIdx S hβ E then (0 : ℝ)
          else Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E k))) + 1 =
        ∑' k : physPosIdx S hβ, Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E k)) := by
      rw [← hsingle_sum, ← hsumm_exc.tsum_add hsingle_summ]
      refine tsum_congr fun k => ?_
      split_ifs with hk
      · subst hk
        dsimp only [physZeroIdx]
        rw [physExcitationEnergy_zero, mul_zero, neg_zero, Real.exp_zero, zero_add]
      · rw [add_zero]
    linarith
  exact ⟨h1, h2⟩

/-- **MAIN THEOREM 2 (Sharper Doeblin `q^(R-2)` Bound on the Excited Trace, `R ≥ 2`, `0 ≤ β`):**
With `q := doeblinContractionFactor S β = 1 - (c_min / c_max)² < 1`, for every `R ≥ 2`:
1. `0 ≤ Z_R / E.r0^R - 1`,
2. `Z_R / E.r0^R - 1 ≤ q^(R - 2) * (Z_2 / E.r0^2 - 1)`,
3. `Z_R / E.r0^R - 1 ≤ q^(R - 2) * (Z_2 / E.r0^2)`.
Requires NO `R = 1` premise. -/
theorem physExcZ_le_doeblin_pow_mul_excZ_two {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    0 ≤ seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R - 1 ∧
    seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R - 1 ≤
      doeblinContractionFactor S β ^ (R - 2) *
        (seamGaugeProjectedCyclicKernelIntegral S β 2 / E.r0 ^ 2 - 1) ∧
    seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R - 1 ≤
      doeblinContractionFactor S β ^ (R - 2) *
        (seamGaugeProjectedCyclicKernelIntegral S β 2 / E.r0 ^ 2) := by
  classical
  have hge1 := (normalized_seamGauge_sandwich S hβ E R hR).1
  have hq_nn : 0 ≤ doeblinContractionFactor S β := (doeblinContractionFactor_bounds S hβ E).1
  have hexcR := physExcZ_eq_normalized_seamGauge_sub_one S hβ E R hR
  have hexc2 := physExcZ_eq_normalized_seamGauge_sub_one S hβ E 2 le_rfl
  have hsummR_all : Summable (fun k : physPosIdx S hβ => (physEigenval S hβ k.1 / E.r0) ^ R) := by
    refine ((seamGauge_eq_tsum_physEigenval_pow S hβ R hR).1.mul_right (E.r0 ^ R)⁻¹).congr fun k => ?_
    rw [div_pow, div_eq_mul_inv]
  have hsumm2_all : Summable (fun k : physPosIdx S hβ => (physEigenval S hβ k.1 / E.r0) ^ 2) := by
    refine ((seamGauge_eq_tsum_physEigenval_pow S hβ 2 le_rfl).1.mul_right (E.r0 ^ 2)⁻¹).congr fun k => ?_
    rw [div_pow, div_eq_mul_inv]
  have hsummR_exc : Summable (fun k : physPosIdx S hβ =>
      if k = physZeroIdx S hβ E then (0 : ℝ) else (physEigenval S hβ k.1 / E.r0) ^ R) :=
    hsummR_all.of_nonneg_of_le
      (fun k => by split_ifs <;> [exact le_rfl; exact pow_nonneg (div_nonneg k.2.le E.r0_pos.le) R])
      (fun k => by split_ifs <;> [exact pow_nonneg (div_nonneg k.2.le E.r0_pos.le) R; exact le_rfl])
  have hsumm2_exc : Summable (fun k : physPosIdx S hβ =>
      if k = physZeroIdx S hβ E then (0 : ℝ) else (physEigenval S hβ k.1 / E.r0) ^ 2) :=
    hsumm2_all.of_nonneg_of_le
      (fun k => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
      (fun k => by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
  have hbound_exc2 : seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R - 1 ≤
      doeblinContractionFactor S β ^ (R - 2) *
        (seamGaugeProjectedCyclicKernelIntegral S β 2 / E.r0 ^ 2 - 1) := by
    rw [← hexcR.1, ← hexc2.1, hexcR.2, hexc2.2, ← tsum_mul_left]
    refine hsummR_exc.tsum_le_tsum (fun k => ?_) (hsumm2_exc.mul_left _)
    split_ifs with hk
    · simp
    · have hk0 : k.1 ≠ 0 := fun h => hk (Subtype.ext h)
      have hle_q : physEigenval S hβ k.1 / E.r0 ≤ doeblinContractionFactor S β := by
        unfold doeblinContractionFactor
        exact (div_le_iff₀ E.r0_pos).mpr
          (physEigenval_excited_le_doeblin S hβ E k.1 (Nat.pos_of_ne_zero hk0)).1
      have hsplit : R = (R - 2) + 2 := by omega
      have hpow_eq : (physEigenval S hβ k.1 / E.r0) ^ R =
          (physEigenval S hβ k.1 / E.r0) ^ (R - 2) * (physEigenval S hβ k.1 / E.r0) ^ 2 := by
        conv_lhs => rw [hsplit, pow_add]
      rw [hpow_eq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg k.2.le E.r0_pos.le) hle_q (R - 2)) (sq_nonneg _)
  have hbound_Z2 : seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R - 1 ≤
      doeblinContractionFactor S β ^ (R - 2) *
        (seamGaugeProjectedCyclicKernelIntegral S β 2 / E.r0 ^ 2) := by
    refine hbound_exc2.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hq_nn (R - 2))
  exact ⟨sub_nonneg.mpr hge1, hbound_exc2, hbound_Z2⟩

/-- **MAIN THEOREM 3 (Fully Explicit Volume & Coupling Excited-Trace Bound, `R ≥ 2`, `0 ≤ β`):**
Displays ALL spatial-volume (`|S.Plaq| + |S.Edge|`, proportional to `L³`) and coupling (`β`)
dependence explicitly:
`0 ≤ Z_R / E.r0^R - 1 ≤ (1 - exp(-4 β (|P| + |E|)))^(R - 2) * (exp(4 β (|P| + |E|)) - 1)`. -/
theorem physExcZ_le_explicit_volume_coupling {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    0 ≤ seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R - 1 ∧
    seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R - 1 ≤
      (1 - Real.exp (-sliceVolumeCouplingExponent S β)) ^ (R - 2) *
        (Real.exp (sliceVolumeCouplingExponent S β) - 1) := by
  have hdoeb := physExcZ_le_doeblin_pow_mul_excZ_two S hβ E R hR
  have hZ2 := (normalized_seamGauge_two_le_exp_volume S hβ E).2
  have hq_nn : 0 ≤ doeblinContractionFactor S β := (doeblinContractionFactor_bounds S hβ E).1
  have hq_eq : doeblinContractionFactor S β = 1 - Real.exp (-sliceVolumeCouplingExponent S β) :=
    (doeblinContractionFactor_eq_one_sub_exp S β).2
  refine ⟨hdoeb.1, ?_⟩
  rw [← hq_eq]
  exact hdoeb.2.1.trans (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hq_nn (R - 2)))

/-- **Exponential Decay of `Real.log (Z_R / E.r0 ^ R)` (`R ≥ 2`, `0 ≤ β`):**
`0 ≤ Real.log (Z_R / E.r0 ^ R) ≤ q(S, β)^(R - 2) * (Z_2 / E.r0 ^ 2 - 1)`. -/
theorem fixed_slice_log_normalized_le_doeblin {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    0 ≤ Real.log (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R) ∧
    Real.log (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R) ≤
      doeblinContractionFactor S β ^ (R - 2) *
        (seamGaugeProjectedCyclicKernelIntegral S β 2 / E.r0 ^ 2 - 1) := by
  have hge1 := (normalized_seamGauge_sandwich S hβ E R hR).1
  have hpos : 0 < seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R :=
    lt_of_lt_of_le zero_lt_one hge1
  have hlog_le : Real.log (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R) ≤
      seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R - 1 :=
    Real.log_le_sub_one_of_pos hpos
  exact ⟨Real.log_nonneg hge1,
    hlog_le.trans (physExcZ_le_doeblin_pow_mul_excZ_two S hβ E R hR).2.1⟩

/-- **Fixed-Slice Normalized Partition Ratio Converges Exponentially to `1` as `R → ∞`:** -/
theorem fixed_slice_normalized_seamGauge_tendsto_one {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) :
    Tendsto (fun R : ℕ+ => seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ (R : ℕ)) atTop (𝓝 1) := by
  set q : ℝ := doeblinContractionFactor S β
  set C : ℝ := seamGaugeProjectedCyclicKernelIntegral S β 2 / E.r0 ^ 2 - 1
  have hq := doeblinContractionFactor_bounds S hβ E
  have hcast_atTop : Tendsto (fun R : ℕ+ => (R : ℕ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨⟨b + 1, Nat.succ_pos b⟩, fun a ha => ?_⟩
    have : b + 1 ≤ (a : ℕ) := ha
    omega
  have hpow_tend : Tendsto (fun R : ℕ+ => q ^ ((R : ℕ) - 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2).comp ((tendsto_sub_atTop_nat 2).comp hcast_atTop)
  have hbound_tend : Tendsto (fun R : ℕ+ => q ^ ((R : ℕ) - 2) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hpow_tend.mul_const C
  have hsub_tend : Tendsto (fun R : ℕ+ =>
      seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ (R : ℕ) - 1) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℕ+)] with R hR
      exact (physExcZ_le_doeblin_pow_mul_excZ_two S hβ E R hR).1
    · filter_upwards [eventually_ge_atTop (2 : ℕ+)] with R hR
      exact (physExcZ_le_doeblin_pow_mul_excZ_two S hβ E R hR).2.1
  have h1 := hsub_tend.add (tendsto_const_nhds (x := (1 : ℝ)))
  simpa only [sub_add_cancel, zero_add] using h1

end

end MathIR.YM.SU2FixedSlicePressureAndExcitedTrace

#print axioms MathIR.YM.SU2FixedSlicePressureAndExcitedTrace.doeblinContractionFactor_eq_one_sub_exp
#print axioms MathIR.YM.SU2FixedSlicePressureAndExcitedTrace.kernelCMax_div_kernelCMin_sq_eq_exp
#print axioms MathIR.YM.SU2FixedSlicePressureAndExcitedTrace.kernelCMin_le_r0
#print axioms MathIR.YM.SU2FixedSlicePressureAndExcitedTrace.seamGauge_le_kernelCMax_pow
#print axioms MathIR.YM.SU2FixedSlicePressureAndExcitedTrace.normalized_seamGauge_two_le_exp_volume
#print axioms MathIR.YM.SU2FixedSlicePressureAndExcitedTrace.normalized_seamGauge_sandwich
#print axioms MathIR.YM.SU2FixedSlicePressureAndExcitedTrace.fixed_slice_normalized_log_div_squeeze
#print axioms MathIR.YM.SU2FixedSlicePressureAndExcitedTrace.fixed_slice_normalized_log_div_tendsto_zero
#print axioms MathIR.YM.SU2FixedSlicePressureAndExcitedTrace.fixed_slice_pressure_tendsto_log_r0
#print axioms MathIR.YM.SU2FixedSlicePressureAndExcitedTrace.physExcZ_eq_normalized_seamGauge_sub_one
#print axioms MathIR.YM.SU2FixedSlicePressureAndExcitedTrace.physExcZ_le_doeblin_pow_mul_excZ_two
#print axioms MathIR.YM.SU2FixedSlicePressureAndExcitedTrace.physExcZ_le_explicit_volume_coupling
#print axioms MathIR.YM.SU2FixedSlicePressureAndExcitedTrace.fixed_slice_log_normalized_le_doeblin
#print axioms MathIR.YM.SU2FixedSlicePressureAndExcitedTrace.fixed_slice_normalized_seamGauge_tendsto_one
