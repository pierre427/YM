/-
  MathIR/YM/SU2MarkedSliceMulPeriodicTraceBridge.lean
  ---------------------------------------------------
  Actual Marked H0 Identity for Bounded Gauge-Invariant Slice Multiplication Marks (including the
  Bare Spatial Plaquette), Exact `t = 0` Endpoint Kernel Correction, Automatic `h0/h1/h2`
  Summability (NO `R = 1` premise), and End-to-End Marked Periodic Wilson First-Difference Bound
  (`seq 3585`, `seq 3591`, 2026-12-02; `leanprover/lean4:v4.32.0`, targeted Mathlib imports only,
  zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  Companion report: `proofs/reports/YM_MARKED_H0_SLICE_MUL_TRACE_2026_12_02.md`.

  What IS formally proved (all KERNEL-CHECKED, `0 ≤ β`, `R ≥ 2`, `1 ≤ t ≤ R - 1`, NO `R = 1`):

  1. **Bounded Self-Adjoint Gauge-Invariant Slice Multiplication Operator (`Section 1`):**
     - `sliceMulOpL2 S f : Lp ℝ 2 (sliceHaar S) →L[ℝ] Lp ℝ 2 (sliceHaar S)`: pointwise
       multiplication `(M x)(U) = f U * x U` a.e., with `‖M x‖ ≤ B * ‖x‖` (`∀ U, |f U| ≤ B`),
       self-adjointness `⟪M x, y⟫ = ⟪x, M y⟫`, and commutation `gaugeProjL2 S ∘L M = M ∘L gaugeProjL2 S`
       for any gauge-invariant `f` (`IsGaugeInvariantObs S f`).
     - `sliceMulPhysOp S f hf : physSubspace S →L[ℝ] physSubspace S`: restriction to `physSubspace S`.
     - `sliceMulWeights S hβ f hf j i := ⟪physEigenvec S hβ j.1, sliceMulPhysOp S f hf (physEigenvec S hβ i.1)⟫ ^ 2`:
       nonnegative, symmetric (`w j i = w i j`), and uniformly column-bounded:
       `BridgeTwoMarkedThermalToVacuum.col w i ≤ ‖M e_i‖² ≤ B² =: K` (independent of `R, t, S, a`).

  2. **Gauge-Averaged Iterated Kernel & Exact Interior Marked Periodic Trace (`Section 2`):**
     - `physIterKernel S β n (U, V) := ∫ g, iterKernel S β n U (gaugeAct S g V) ∂(gaugeHaar S)`
       and `gaugeProjL2_comp_transferOpL2_pow`: `gaugeProjL2 S ∘L (transferOpL2 S β)^n = kernelOp (physIterKernel S β n)`.
     - `markedSeamCyclicKernelIntegral S β f R t := ∫ g, ∫ U, ∫ V, f U * iterKernel S β t U V * f V * iterKernel S β (R - t) V (gaugeAct S g U)`.
     - `markedSeamCyclicKernelIntegral_eq_physTrace`: for `R ≥ 2`, `1 ≤ t ≤ R - 1`:
       `markedSeamCyclicKernelIntegral S β f R t = ∑' i : physPosIdx, λ_i^(R - t) * ∑' j : physPosIdx, λ_j^t * w j i`.
     - `markedSeamCyclicKernelIntegral_div_r0_eq_perNum` (**ACTUAL MARKED H0 IDENTITY**):
       `markedSeamCyclicKernelIntegral S β f R t / E.r0 ^ R = BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E) w (R : ℝ) (t : ℝ)`.

  3. **Exact `t = 0` Endpoint Identity & Kernel Correction (`Section 3`):**
     - `markedSeamEndpointKernelIntegral S β f R := ∫ g, ∫ U, (f U)^2 * iterKernel S β R U (gaugeAct S g U)`.
     - `markedSeamEndpointKernelIntegral_div_r0_eq_perNum_add_ker`: for `R ≥ 2`, `0 ≤ β`:
       `markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R = ∑' i : physPosIdx, exp (-R * E_i) * ‖M e_i‖²`
       `= perNum E w R 0 + ∑' i : physPosIdx, exp (-R * E_i) * (‖M e_i‖² - col w i)`
       (where `‖M e_i‖² - col w i = ∑' j : ι_ker, ⟪b_ker j, M e_i⟫² ≥ 0`), and
       `markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R ≤ B² * (Z_R / E.r0 ^ R)`.

  4. **Automatic `h0/h1/h2` Summability & End-to-End Marked DF First-Difference Bound (`Section 4`):**
     - `sliceMul_df_summable_h0` (`R ≥ 2`) and `sliceMul_df_summable_interior` (`R ≥ 2`, `1 ≤ u ≤ R - 1`):
       discharges `h0`, `h1`, `h2` from `R = 2` square-summability + AM–GM + `w j i = w i j`
       (ZERO `R = 1` premise).
     - `markedSeam_firstDiff_le_bounded`: for `0 ≤ β`, `R ≥ 2`, `Θ ≥ 2` (`R` and `Θ` kept distinct),
       **strictly interior `1 ≤ t`, `t + s ≤ R - 1`** (`t ≥ 1` only; at `t = 0` the nonnegative
       kernel endpoint correction contributes to the actual marked numerator):
       `markedSeamCyclicKernelIntegral S β f R t / Z_Θ - markedSeamCyclicKernelIntegral S β f R (t + s) / Z_Θ`
       (with `r0^{Θ - R}` normalization when `R ≠ Θ`, and exact ratio when `R = Θ`) satisfies the
       exact `BridgeTwoPeriodicFirstDifference` bound with `K = B²` and `M = physExcitationGap S β`.

  5. **Bare Spatial Plaquette Instantiation (`Section 5`):**
     - `bareSpatialPlaquetteObs S p : BoundedMeasurableObs (SpatialConfig S)` (`U ↦ halfReTr (plaqHolonomy S U p)`),
       proved gauge-invariant (`IsGaugeInvariantObs`) and bounded by `B = 1` (`K = 1` independent of `R, t, S`; no lattice spacing is formalized).
     - `bareSpatialPlaquette_marked_H0_and_firstDiff`: concrete bare-plaquette instantiation.

  6. **All-Links 4D Periodic Wilson Marked Integral & `R`-Slice Fubini Bridge (`Section 6`, `seq 3611` S1):**
     - `full4DMarkedPeriodicWilsonIntegral_eq_markedSeamRSliceIntegral`: composes with `temporalGaugeMap`
       (`full4DPeriodic_integral_eq_seamGauge_integral` + `IsGaugeInvariantObs S f` on slices `0` and `t`).
     - `markedSeamRSliceIntegral_eq_markedSeamCyclicKernelIntegral`: splits the `Fin R` seam product at
       `1 ≤ t ≤ R - 1` and applies Fubini + `pathIntegral_chain_eq_iterKernel` on both legs.
     - `full4DMarkedPeriodicWilsonIntegral_div_r0_eq_perNum` & `full4DMarkedPeriodicWilson_firstDiff_le_bounded`:
       end-to-end all-links 4D periodic Wilson marked H0 identity and `t ≥ 1` first-difference bound.
     - `markedSeamRSliceIntegral_zero_eq_endpoint` & `full4DMarkedPeriodicWilsonIntegral_zero_eq_endpoint`:
       direct `R`-slice and all-links `t = 0` endpoint integral identity (`R ≥ 2`).

  classification: derived_lemma (actual marked H0 spectral identity for bounded gauge-invariant
    slice multiplication marks, `t = 0` kernel endpoint split, automatic `h0/h1/h2` summability,
    and bare spatial plaquette instantiation).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - **Bare slice multiplication marks only:** Instantiated on bare `halfReTr (plaqHolonomy S U p)`
    (`|f| ≤ 1`, `K = 1`; no lattice spacing is formalized). Renormalized / smeared / multi-slice (`d > 0`) marks
    are separate; for a single-slice mark `d = 0` (`R = Θ` in the physical correlator, while `R`
    and `Θ` are kept distinct in the DF theorem).
  - **Finite-volume Doeblin gap only:** `physExcitationGap S β` decays exponentially in spatial
    volume at fixed `β > 0`; does NOT establish a volume-uniform spectral gap, moving-volume
    limits (`R = L`), or continuum `a → 0`.
  - **`R = 1` trace-class identity remains OPEN** (not needed here).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforwardBridge
import MathIR.YM.SU2PhysicalTransferEigenbasisBridge

set_option maxHeartbeats 800000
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
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2PhysicalTransferEigenbasis

namespace MathIR.YM.SU2MarkedSliceMulPeriodicTrace

noncomputable section

variable (S : SpatialSlice)

-- ============================================================================
-- Section 1: Bounded Self-Adjoint Gauge-Invariant Slice Multiplication Operator
-- ============================================================================

private lemma memLp_mul_obs (f : BoundedMeasurableObs (SpatialConfig S))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    (x : Lp ℝ 2 (sliceHaar S)) :
    MemLp (fun U => f U * x U) 2 (sliceHaar S) := by
  have hmeas : AEStronglyMeasurable (fun U => f U * x U) (sliceHaar S) :=
    f.measurable'.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x)
  have hdom : MemLp (fun U => B * x U) 2 (sliceHaar S) := (Lp.memLp x).const_mul B
  refine hdom.mono hmeas (Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hB0]
  exact mul_le_mul_of_nonneg_right (hB U) (abs_nonneg _)

private lemma norm_toLp_mul_le (f : BoundedMeasurableObs (SpatialConfig S))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    (x : Lp ℝ 2 (sliceHaar S)) :
    ‖(memLp_mul_obs S f hB0 hB x).toLp (fun U => f U * x U)‖ ≤ B * ‖x‖ := by
  have hsq : ‖(memLp_mul_obs S f hB0 hB x).toLp (fun U => f U * x U)‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, mul_pow, ← real_inner_self_eq_norm_sq,
      L2.inner_def, L2.inner_def, ← integral_const_mul]
    have hL : (∫ U, ⟪((memLp_mul_obs S f hB0 hB x).toLp (fun U => f U * x U)) U,
          ((memLp_mul_obs S f hB0 hB x).toLp (fun U => f U * x U)) U⟫ ∂(sliceHaar S)) =
        ∫ U, (f U * x U) ^ 2 ∂(sliceHaar S) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_mul_obs S f hB0 hB x).coeFn_toLp] with U hU
      rw [hU, RCLike.inner_apply, conj_trivial, ← sq]
    have hR : (∫ U, B ^ 2 * ⟪x U, x U⟫ ∂(sliceHaar S)) = ∫ U, B ^ 2 * (x U) ^ 2 ∂(sliceHaar S) := by
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, ← sq]
    rw [hL, hR]
    have hintL : Integrable (fun U => (f U * x U) ^ 2) (sliceHaar S) :=
      (memLp_mul_obs S f hB0 hB x).integrable_sq
    have hintR : Integrable (fun U => B ^ 2 * (x U) ^ 2) (sliceHaar S) :=
      (Lp.memLp x).integrable_sq.const_mul (B ^ 2)
    refine integral_mono hintL hintR fun U => ?_
    rw [mul_pow]
    have hf2 : (f U) ^ 2 ≤ B ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg (f U)) (hB U) 2
      rwa [sq_abs] at this
    exact mul_le_mul_of_nonneg_right hf2 (sq_nonneg _)
  nlinarith [norm_nonneg ((memLp_mul_obs S f hB0 hB x).toLp (fun U => f U * x U)),
    mul_nonneg hB0 (norm_nonneg x)]

/-- Bounded multiplication operator `M_f : L²(sliceHaar S) →L[ℝ] L²(sliceHaar S)` induced by any
bounded measurable slice observable `f : BoundedMeasurableObs (SpatialConfig S)`. -/
def sliceMulOpL2 (f : BoundedMeasurableObs (SpatialConfig S)) :
    Lp ℝ 2 (sliceHaar S) →L[ℝ] Lp ℝ 2 (sliceHaar S) :=
  let B := Classical.choose f.bounded'
  let hB : ∀ U, |f U| ≤ B := Classical.choose_spec f.bounded'
  let hB0 : 0 ≤ B := le_trans (abs_nonneg (f (fun _ => 1))) (hB (fun _ => 1))
  LinearMap.mkContinuous
    { toFun := fun x => (memLp_mul_obs S f hB0 hB x).toLp (fun U => f U * x U)
      map_add' := fun x y => by
        apply Lp.ext
        filter_upwards [(memLp_mul_obs S f hB0 hB (x + y)).coeFn_toLp,
          Lp.coeFn_add x y,
          Lp.coeFn_add ((memLp_mul_obs S f hB0 hB x).toLp _) ((memLp_mul_obs S f hB0 hB y).toLp _),
          (memLp_mul_obs S f hB0 hB x).coeFn_toLp,
          (memLp_mul_obs S f hB0 hB y).coeFn_toLp] with U h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]; ring
      map_smul' := fun c x => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_mul_obs S f hB0 hB (c • x)).coeFn_toLp,
          Lp.coeFn_smul c x,
          Lp.coeFn_smul c ((memLp_mul_obs S f hB0 hB x).toLp _),
          (memLp_mul_obs S f hB0 hB x).coeFn_toLp] with U h1 h2 h3 h4
        rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4]
        simp only [smul_eq_mul]; ring }
    B (norm_toLp_mul_le S f hB0 hB)

lemma sliceMulOpL2_coeFn_ae (f : BoundedMeasurableObs (SpatialConfig S))
    (x : Lp ℝ 2 (sliceHaar S)) :
    (sliceMulOpL2 S f x : SpatialConfig S → ℝ) =ᵐ[sliceHaar S] fun U => f U * x U := by
  dsimp only [sliceMulOpL2, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

lemma sliceMulOpL2_norm_le (f : BoundedMeasurableObs (SpatialConfig S))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B) (x : Lp ℝ 2 (sliceHaar S)) :
    ‖sliceMulOpL2 S f x‖ ≤ B * ‖x‖ := by
  have heq : sliceMulOpL2 S f x = (memLp_mul_obs S f hB0 hB x).toLp (fun U => f U * x U) := by
    apply Lp.ext
    filter_upwards [sliceMulOpL2_coeFn_ae S f x, (memLp_mul_obs S f hB0 hB x).coeFn_toLp] with U h1 h2
    rw [h1, h2]
  rw [heq]
  exact norm_toLp_mul_le S f hB0 hB x

lemma sliceMulOpL2_selfAdjoint (f : BoundedMeasurableObs (SpatialConfig S))
    (x y : Lp ℝ 2 (sliceHaar S)) :
    ⟪sliceMulOpL2 S f x, y⟫ = ⟪x, sliceMulOpL2 S f y⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [sliceMulOpL2_coeFn_ae S f x, sliceMulOpL2_coeFn_ae S f y] with U h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
  ring

/-- Pointwise product of two `BoundedMeasurableObs`. -/
def mulObs (f g : BoundedMeasurableObs (SpatialConfig S)) : BoundedMeasurableObs (SpatialConfig S) where
  toFun := fun U => f U * g U
  measurable' := f.measurable'.mul g.measurable'
  bounded' := by
    obtain ⟨Bf, hBf⟩ := f.bounded'
    obtain ⟨Bg, hBg⟩ := g.bounded'
    have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf (fun _ => 1))
    exact ⟨Bf * Bg, fun U => by
      rw [abs_mul]
      exact mul_le_mul (hBf U) (hBg U) (abs_nonneg _) hBf0⟩

lemma sliceMulOpL2_obsToL2 (f g : BoundedMeasurableObs (SpatialConfig S)) :
    sliceMulOpL2 S f (obsToL2 S g) = obsToL2 S (mulObs S f g) := by
  apply Lp.ext
  filter_upwards [sliceMulOpL2_coeFn_ae S f (obsToL2 S g), obsToL2_coeFn_ae S g,
    obsToL2_coeFn_ae S (mulObs S f g)] with U h1 h2 h3
  rw [h1, h2, h3]; rfl

/-- If `f` is gauge-invariant (`IsGaugeInvariantObs S f`), then `sliceMulOpL2 S f` commutes with
`gaugeProjL2 S`. -/
theorem gaugeProjL2_comp_sliceMulOpL2 (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) :
    gaugeProjL2 S ∘L sliceMulOpL2 S f = sliceMulOpL2 S f ∘L gaugeProjL2 S := by
  haveI : CompactSpace (SpatialConfig S) := inferInstance
  haveI : (sliceHaar S).WeaklyRegular := Measure.Regular.weaklyRegular
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sliceHaar S) (𝕜 := ℝ) (by norm_num)
  ext1 x
  refine congrFun (hdense.equalizer (by fun_prop) (by fun_prop) (funext fun h => ?_)) x
  dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  rw [continuousMap_toLp_eq_obsToL2, sliceMulOpL2_obsToL2, gaugeProjL2_obsToL2,
    gaugeProjL2_obsToL2, sliceMulOpL2_obsToL2]
  congr 1
  apply BoundedMeasurableObs.ext
  intro U
  change (∫ g : GaugeGroup S, f (gaugeAct S g U) * (contToObs S h) (gaugeAct S g U) ∂(gaugeHaar S)) =
    f U * (∫ g : GaugeGroup S, (contToObs S h) (gaugeAct S g U) ∂(gaugeHaar S))
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  rw [hf g U]

lemma sliceMulOpL2_mem_physSubspace (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {x : Lp ℝ 2 (sliceHaar S)} (hx : x ∈ physSubspace S) :
    sliceMulOpL2 S f x ∈ physSubspace S := by
  rw [mem_physSubspace_iff] at hx ⊢
  have hcomm := ContinuousLinearMap.ext_iff.mp (gaugeProjL2_comp_sliceMulOpL2 S f hf) x
  dsimp only [ContinuousLinearMap.comp_apply] at hcomm
  rw [hcomm, hx]

/-- Restriction of a gauge-invariant slice multiplication operator `sliceMulOpL2 S f` to the
gauge-invariant physical subspace `physSubspace S`. -/
def sliceMulPhysOp (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f) :
    physSubspace S →L[ℝ] physSubspace S :=
  restrictSelfAdjoint (sliceMulOpL2 S f) (physSubspace S)
    (fun _ hx => sliceMulOpL2_mem_physSubspace S f hf hx)

lemma sliceMulPhysOp_selfAdjoint (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) (x y : physSubspace S) :
    ⟪sliceMulPhysOp S f hf x, y⟫ = ⟪x, sliceMulPhysOp S f hf y⟫ :=
  sliceMulOpL2_selfAdjoint S f x.1 y.1

lemma sliceMulPhysOp_norm_le (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    (x : physSubspace S) :
    ‖sliceMulPhysOp S f hf x‖ ≤ B * ‖x‖ :=
  sliceMulOpL2_norm_le S f hB0 hB x.1

/-- Real mark transition weights `w j i := ⟪e_j, M e_i⟫²` over `physPosIdx × physPosIdx`. -/
def sliceMulWeights {β : ℝ} (hβ : 0 ≤ β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) (j i : physPosIdx S hβ) : ℝ :=
  ⟪physEigenvec S hβ j.1, sliceMulPhysOp S f hf (physEigenvec S hβ i.1)⟫ ^ 2

lemma sliceMulWeights_nonneg {β : ℝ} (hβ : 0 ≤ β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) (j i : physPosIdx S hβ) :
    0 ≤ sliceMulWeights S hβ f hf j i :=
  sq_nonneg _

lemma sliceMulWeights_symm {β : ℝ} (hβ : 0 ≤ β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) (j i : physPosIdx S hβ) :
    sliceMulWeights S hβ f hf j i = sliceMulWeights S hβ f hf i j := by
  unfold sliceMulWeights
  rw [← sliceMulPhysOp_selfAdjoint S f hf, real_inner_comm]

/-- Uniform column bound `col w i ≤ ‖M e_i‖² ≤ B²` (independent of `R, t, S, a`), proved directly
from `physTransferOpL2_endpoint_parseval_split`. -/
theorem sliceMulWeights_col_le {β : ℝ} (hβ : 0 ≤ β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    (i : physPosIdx S hβ) :
    BridgeTwoMarkedThermalToVacuum.col (sliceMulWeights S hβ f hf) i ≤
      ‖sliceMulPhysOp S f hf (physEigenvec S hβ i.1)‖ ^ 2 ∧
    BridgeTwoMarkedThermalToVacuum.col (sliceMulWeights S hβ f hf) i ≤ B ^ 2 := by
  have hsplit := physTransferOpL2_endpoint_parseval_split S hβ
    (sliceMulPhysOp S f hf (physEigenvec S hβ i.1))
  have hcol_le_norm : BridgeTwoMarkedThermalToVacuum.col (sliceMulWeights S hβ f hf) i ≤
      ‖sliceMulPhysOp S f hf (physEigenvec S hβ i.1)‖ ^ 2 := hsplit.2.1
  have hspec := physTransferOpL2_spectral S hβ
  have he_norm : ‖physEigenvec S hβ i.1‖ = 1 := hspec.2.2.2.2.1.1 i
  have hM_le : ‖sliceMulPhysOp S f hf (physEigenvec S hβ i.1)‖ ≤ B := by
    have := sliceMulPhysOp_norm_le S f hf hB0 hB (physEigenvec S hβ i.1)
    rwa [he_norm, mul_one] at this
  have hM_sq : ‖sliceMulPhysOp S f hf (physEigenvec S hβ i.1)‖ ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hM_le 2
  exact ⟨hcol_le_norm, hcol_le_norm.trans hM_sq⟩

-- ============================================================================
-- Section 2: Gauge-Averaged Iterated Kernel & Exact Interior Marked H0 Identity
-- ============================================================================

/-- Gauge-averaged `n`-step iterated transfer kernel:
`physIterKernel S β n (U, V) = ∫ g, iterKernel S β n U (gaugeAct S g V) ∂(gaugeHaar S)`. -/
def physIterKernel (β : ℝ) (n : ℕ) (p : SpatialConfig S × SpatialConfig S) : ℝ :=
  ∫ g : GaugeGroup S, iterKernel S β n p.1 (gaugeAct S g p.2) ∂(gaugeHaar S)

lemma measurable_physIterKernel (β : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    Measurable (physIterKernel S β n) := by
  have hsm : StronglyMeasurable (fun q : (SpatialConfig S × SpatialConfig S) × GaugeGroup S =>
      iterKernel S β n q.1.1 (gaugeAct S q.2 q.1.2)) :=
    ((iterKernel_bounds_and_meas S β n hn).1.comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_gaugeAct_swap S).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right' (ν := gaugeHaar S) hsm).measurable

lemma physIterKernel_bounds (β : ℝ) (n : ℕ) (hn : 1 ≤ n) (U V : SpatialConfig S) :
    (kernelCMin S |β|) ^ n ≤ physIterKernel S β n (U, V) ∧
      physIterKernel S β n (U, V) ≤ (kernelCMax S |β|) ^ n := by
  unfold physIterKernel
  have hmeas : Measurable (fun g : GaugeGroup S => iterKernel S β n U (gaugeAct S g V)) :=
    (iterKernel_bounds_and_meas S β n hn).1.comp
      (measurable_const.prodMk (measurable_gaugeAct_left S V))
  have hint : Integrable (fun g : GaugeGroup S => iterKernel S β n U (gaugeAct S g V)) (gaugeHaar S) :=
    Integrable.of_bound hmeas.aestronglyMeasurable ((kernelCMax S |β|) ^ n)
      (Eventually.of_forall fun g => by
        have hbd := (iterKernel_bounds_and_meas S β n hn).2 U (gaugeAct S g V)
        have hpos := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) n) hbd.1
        rw [Real.norm_eq_abs, abs_of_pos hpos]; exact hbd.2)
  constructor
  · calc (kernelCMin S |β|) ^ n
        = ∫ _g, (kernelCMin S |β|) ^ n ∂(gaugeHaar S) := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ g, iterKernel S β n U (gaugeAct S g V) ∂(gaugeHaar S) :=
          integral_mono (integrable_const _) hint fun g =>
            ((iterKernel_bounds_and_meas S β n hn).2 U (gaugeAct S g V)).1
  · calc ∫ g, iterKernel S β n U (gaugeAct S g V) ∂(gaugeHaar S)
        ≤ ∫ _g, (kernelCMax S |β|) ^ n ∂(gaugeHaar S) :=
          integral_mono hint (integrable_const _) fun g =>
            ((iterKernel_bounds_and_meas S β n hn).2 U (gaugeAct S g V)).2
      _ = (kernelCMax S |β|) ^ n := by rw [integral_const, probReal_univ, one_smul]

lemma physIterKernel_abs_le (β : ℝ) (n : ℕ) (hn : 1 ≤ n) (U V : SpatialConfig S) :
    |physIterKernel S β n (U, V)| ≤ (kernelCMax S |β|) ^ n := by
  have hbd := physIterKernel_bounds S β n hn U V
  have hpos : 0 < physIterKernel S β n (U, V) :=
    lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) n) hbd.1
  rw [abs_of_pos hpos]; exact hbd.2

/-- `gaugeProjL2 S ∘L ((transferOpL2 S β) ^ n)` equals `kernelOp (physIterKernel S β n)` for all `n ≥ 1`. -/
theorem gaugeProjL2_comp_transferOpL2_pow (β : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    gaugeProjL2 S ∘L ((transferOpL2 S β) ^ n) =
      kernelOp (sliceHaar S) (physIterKernel S β n) (measurable_physIterKernel S β n hn)
        (pow_nonneg (kernelCMax_pos S |β|).le n) (physIterKernel_abs_le S β n hn) := by
  have hcomm_pow : gaugeProjL2 S ∘L ((transferOpL2 S β) ^ n) =
      ((transferOpL2 S β) ^ n) ∘L gaugeProjL2 S := by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        simpa only [zero_add, pow_one] using (transferOpL2_comm_gaugeProjL2 S β).symm
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
        calc gaugeProjL2 S ∘L ((transferOpL2 S β) ^ (m + 1))
            = (gaugeProjL2 S ∘L transferOpL2 S β) ∘L ((transferOpL2 S β) ^ m) := by
                rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
          _ = (transferOpL2 S β ∘L gaugeProjL2 S) ∘L ((transferOpL2 S β) ^ m) := by
                rw [(transferOpL2_comm_gaugeProjL2 S β).symm]
          _ = transferOpL2 S β ∘L (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ m)) := by
                rw [ContinuousLinearMap.comp_assoc]
          _ = transferOpL2 S β ∘L (((transferOpL2 S β) ^ m) ∘L gaugeProjL2 S) := by
                rw [ih hm1]
          _ = ((transferOpL2 S β) ^ (m + 1)) ∘L gaugeProjL2 S := by
                rw [← ContinuousLinearMap.comp_assoc, pow_succ', ContinuousLinearMap.mul_def]
  rw [hcomm_pow]
  haveI : CompactSpace (SpatialConfig S) := inferInstance
  haveI : (sliceHaar S).WeaklyRegular := Measure.Regular.weaklyRegular
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sliceHaar S) (𝕜 := ℝ) (by norm_num)
  ext1 x
  refine congrFun (hdense.equalizer (by fun_prop) (by fun_prop) (funext fun h => ?_)) x
  dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  rw [continuousMap_toLp_eq_obsToL2, gaugeProjL2_obsToL2, transferOpL2_pow_eq_iterKernel S β n hn]
  apply Lp.ext
  filter_upwards [kernelOp_coeFn_ae (sliceHaar S) (Function.uncurry (iterKernel S β n))
      (iterKernel_bounds_and_meas S β n hn).1 (pow_nonneg (kernelCMax_pos S |β|).le n)
      (fun U V => by
        dsimp only [Function.uncurry]
        have hbd := (iterKernel_bounds_and_meas S β n hn).2 U V
        have hpos := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) n) hbd.1
        rw [abs_of_pos hpos]; exact hbd.2) (obsToL2 S (gaugeProj S (contToObs S h))),
    kernelOp_coeFn_ae (sliceHaar S) (physIterKernel S β n) (measurable_physIterKernel S β n hn)
      (pow_nonneg (kernelCMax_pos S |β|).le n) (physIterKernel_abs_le S β n hn)
      (obsToL2 S (contToObs S h))] with U h1 h2
  rw [h1, h2, inner_kernelSlice_eq_integral, inner_kernelSlice_eq_integral]
  have hL : (∫ V, Function.uncurry (iterKernel S β n) (U, V) *
        (obsToL2 S (gaugeProj S (contToObs S h))) V ∂(sliceHaar S)) =
      ∫ V, iterKernel S β n U V * (∫ g : GaugeGroup S, (contToObs S h) (gaugeAct S g V) ∂(gaugeHaar S))
        ∂(sliceHaar S) := by
    refine integral_congr_ae ?_
    filter_upwards [obsToL2_coeFn_ae S (gaugeProj S (contToObs S h))] with V hV
    rw [hV]; rfl
  have hR : (∫ V, physIterKernel S β n (U, V) * (obsToL2 S (contToObs S h)) V ∂(sliceHaar S)) =
      ∫ V, (∫ g : GaugeGroup S, iterKernel S β n U (gaugeAct S g V) ∂(gaugeHaar S)) *
        (contToObs S h) V ∂(sliceHaar S) := by
    refine integral_congr_ae ?_
    filter_upwards [obsToL2_coeFn_ae S (contToObs S h)] with V hV
    rw [hV]; rfl
  rw [hL, hR]
  obtain ⟨Ch, hCh⟩ := (contToObs S h).bounded'
  have hCh0 : 0 ≤ Ch := le_trans (abs_nonneg _) (hCh (fun _ => 1))
  have hprod1 : Integrable (fun p : SpatialConfig S × GaugeGroup S =>
      iterKernel S β n U p.1 * (contToObs S h) (gaugeAct S p.2 p.1))
      ((sliceHaar S).prod (gaugeHaar S)) := by
    have hm : Measurable (fun p : SpatialConfig S × GaugeGroup S =>
        iterKernel S β n U p.1 * (contToObs S h) (gaugeAct S p.2 p.1)) :=
      ((iterKernel_bounds_and_meas S β n hn).1.comp (measurable_const.prodMk measurable_fst)).mul
        ((contToObs S h).measurable'.comp (measurable_gaugeAct_swap S))
    refine Integrable.of_bound hm.aestronglyMeasurable ((kernelCMax S |β|) ^ n * Ch)
      (Eventually.of_forall fun p => ?_)
    have hbd := (iterKernel_bounds_and_meas S β n hn).2 U p.1
    have hpos := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) n) hbd.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    exact mul_le_mul hbd.2 (hCh _) (abs_nonneg _) (pow_nonneg (kernelCMax_pos S |β|).le n)
  have hprod2 : Integrable (fun p : SpatialConfig S × GaugeGroup S =>
      iterKernel S β n U (gaugeAct S p.2 p.1) * (contToObs S h) p.1)
      ((sliceHaar S).prod (gaugeHaar S)) := by
    have hm : Measurable (fun p : SpatialConfig S × GaugeGroup S =>
        iterKernel S β n U (gaugeAct S p.2 p.1) * (contToObs S h) p.1) :=
      ((iterKernel_bounds_and_meas S β n hn).1.comp
        (measurable_const.prodMk (measurable_gaugeAct_swap S))).mul
        ((contToObs S h).measurable'.comp measurable_fst)
    refine Integrable.of_bound hm.aestronglyMeasurable ((kernelCMax S |β|) ^ n * Ch)
      (Eventually.of_forall fun p => ?_)
    have hbd := (iterKernel_bounds_and_meas S β n hn).2 U (gaugeAct S p.2 p.1)
    have hpos := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) n) hbd.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    exact mul_le_mul hbd.2 (hCh _) (abs_nonneg _) (pow_nonneg (kernelCMax_pos S |β|).le n)
  have hL_swap : (∫ V, iterKernel S β n U V *
        (∫ g : GaugeGroup S, (contToObs S h) (gaugeAct S g V) ∂(gaugeHaar S)) ∂(sliceHaar S)) =
      ∫ g : GaugeGroup S, (∫ V, iterKernel S β n U V * (contToObs S h) (gaugeAct S g V) ∂(sliceHaar S))
        ∂(gaugeHaar S) := by
    have h1' : (∫ V, iterKernel S β n U V *
          (∫ g : GaugeGroup S, (contToObs S h) (gaugeAct S g V) ∂(gaugeHaar S)) ∂(sliceHaar S)) =
        ∫ V, (∫ g : GaugeGroup S, iterKernel S β n U V * (contToObs S h) (gaugeAct S g V) ∂(gaugeHaar S))
          ∂(sliceHaar S) :=
      integral_congr_ae (Eventually.of_forall fun V => (integral_const_mul _ _).symm)
    rw [h1', integral_integral_swap hprod1]
  have hR_swap : (∫ V, (∫ g : GaugeGroup S, iterKernel S β n U (gaugeAct S g V) ∂(gaugeHaar S)) *
        (contToObs S h) V ∂(sliceHaar S)) =
      ∫ g : GaugeGroup S, (∫ V, iterKernel S β n U (gaugeAct S g V) * (contToObs S h) V ∂(sliceHaar S))
        ∂(gaugeHaar S) := by
    have h2' : (∫ V, (∫ g : GaugeGroup S, iterKernel S β n U (gaugeAct S g V) ∂(gaugeHaar S)) *
          (contToObs S h) V ∂(sliceHaar S)) =
        ∫ V, (∫ g : GaugeGroup S, iterKernel S β n U (gaugeAct S g V) * (contToObs S h) V ∂(gaugeHaar S))
          ∂(sliceHaar S) :=
      integral_congr_ae (Eventually.of_forall fun V => (integral_mul_const _ _).symm)
    rw [h2', integral_integral_swap hprod2]
  rw [hL_swap, hR_swap]
  -- Change of variable `V ↦ g⁻¹ · V` on `sliceHaar S`, then `g ↦ g⁻¹` on `gaugeHaar S`
  have hinner_g : ∀ g : GaugeGroup S,
      (∫ V, iterKernel S β n U V * (contToObs S h) (gaugeAct S g V) ∂(sliceHaar S)) =
      ∫ V, iterKernel S β n U (gaugeAct S (fun x => (g x)⁻¹) V) * (contToObs S h) V ∂(sliceHaar S) := by
    intro g
    have hmp := measurePreserving_gaugeAct S (fun x => (g x)⁻¹)
    have hmeas : Measurable (fun V : SpatialConfig S =>
        iterKernel S β n U V * (contToObs S h) (gaugeAct S g V)) :=
      ((iterKernel_bounds_and_meas S β n hn).1.comp (measurable_const.prodMk measurable_id)).mul
        ((contToObs S h).measurable'.comp (measurePreserving_gaugeAct S g).measurable)
    have hmap := integral_map (μ := sliceHaar S)
      (f := fun V : SpatialConfig S => iterKernel S β n U V * (contToObs S h) (gaugeAct S g V))
      (φ := gaugeAct S (fun x => (g x)⁻¹)) hmp.measurable.aemeasurable hmeas.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    rw [hmap]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    dsimp only
    have hcancel : gaugeAct S g (gaugeAct S (fun x => (g x)⁻¹) V) = V := by
      rw [← gaugeAct_mul]
      funext e; simp [gaugeAct]
    rw [hcancel]
  rw [integral_congr_ae (Eventually.of_forall hinner_g)]
  have hmp_inv := measurePreserving_gaugeInv S
  have hmeas_g : Measurable (fun k : GaugeGroup S =>
      ∫ V, iterKernel S β n U (gaugeAct S k V) * (contToObs S h) V ∂(sliceHaar S)) := by
    have hsm : StronglyMeasurable (fun p : GaugeGroup S × SpatialConfig S =>
        iterKernel S β n U (gaugeAct S p.1 p.2) * (contToObs S h) p.2) :=
      (((iterKernel_bounds_and_meas S β n hn).1.comp
        (measurable_const.prodMk ((measurable_gaugeAct_swap S).comp measurable_swap))).mul
        ((contToObs S h).measurable'.comp measurable_snd)).stronglyMeasurable
    exact (StronglyMeasurable.integral_prod_right' (ν := sliceHaar S) hsm).measurable
  have hmap_inv := integral_map (μ := gaugeHaar S)
    (f := fun k : GaugeGroup S => ∫ V, iterKernel S β n U (gaugeAct S k V) * (contToObs S h) V ∂(sliceHaar S))
    (φ := fun g : GaugeGroup S => fun x => (g x)⁻¹)
    hmp_inv.measurable.aemeasurable hmeas_g.aestronglyMeasurable
  rw [hmp_inv.map_eq] at hmap_inv
  exact hmap_inv.symm

/-- Composing any bounded `kernelOp` on the right with `sliceMulOpL2 S f` simply multiplies the
kernel by `f V`. -/
lemma kernelOp_comp_sliceMulOpL2
    (K : SpatialConfig S × SpatialConfig S → ℝ) (hKm : Measurable K)
    {M : ℝ} (hM0 : 0 ≤ M) (hKb : ∀ U V, |K (U, V)| ≤ M)
    (f : BoundedMeasurableObs (SpatialConfig S)) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B) :
    kernelOp (sliceHaar S) K hKm hM0 hKb ∘L sliceMulOpL2 S f =
      kernelOp (sliceHaar S) (fun p => K p * f p.2)
        (hKm.mul (f.measurable'.comp measurable_snd))
        (mul_nonneg hM0 hB0)
        (fun U V => by
          dsimp only
          rw [abs_mul]
          exact mul_le_mul (hKb U V) (hB V) (abs_nonneg _) hM0) := by
  ext1 x
  dsimp only [ContinuousLinearMap.comp_apply]
  apply Lp.ext
  filter_upwards [kernelOp_coeFn_ae (sliceHaar S) K hKm hM0 hKb (sliceMulOpL2 S f x),
    kernelOp_coeFn_ae (sliceHaar S) (fun p => K p * f p.2)
      (hKm.mul (f.measurable'.comp measurable_snd)) (mul_nonneg hM0 hB0)
      (fun U V => by dsimp only; rw [abs_mul]; exact mul_le_mul (hKb U V) (hB V) (abs_nonneg _) hM0)
      x] with U h1 h2
  rw [h1, h2, inner_kernelSlice_eq_integral, inner_kernelSlice_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [sliceMulOpL2_coeFn_ae S f x] with V hV
  rw [hV]; ring

/-- **Interior Marked Seam-Gauge-Projected Periodic Wilson Integral (`1 ≤ t ≤ R - 1`, `R ≥ 2`):**
`∫ g, ∫ U, ∫ V, f U * iterKernel S β t U V * f V * iterKernel S β (R - t) V (gaugeAct S g U)`. -/
def markedSeamCyclicKernelIntegral (β : ℝ) (f : BoundedMeasurableObs (SpatialConfig S))
    (R t : ℕ) : ℝ :=
  ∫ U : SpatialConfig S,
    (∫ V : SpatialConfig S,
      (physIterKernel S β (R - t) (V, U) * f U) * (iterKernel S β t U V * f V)
      ∂(sliceHaar S))
    ∂(sliceHaar S)

/-- Explicit seam-gauge integral form of `markedSeamCyclicKernelIntegral`:
equals `∫ g, ∫ U, ∫ V, f U * iterKernel S β t U V * f V * iterKernel S β (R - t) V (gaugeAct S g U)`. -/
theorem markedSeamCyclicKernelIntegral_eq_gauge_integral (β : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig S)) {R t : ℕ} (ht : 1 ≤ t) (htR : t ≤ R - 1) :
    markedSeamCyclicKernelIntegral S β f R t =
      ∫ g : GaugeGroup S,
        (∫ U : SpatialConfig S,
          (∫ V : SpatialConfig S,
            f U * iterKernel S β t U V * f V * iterKernel S β (R - t) V (gaugeAct S g U)
            ∂(sliceHaar S))
          ∂(sliceHaar S))
        ∂(gaugeHaar S) := by
  obtain ⟨B, hB⟩ := f.bounded'
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (fun _ => 1))
  have hRt : 1 ≤ R - t := by omega
  unfold markedSeamCyclicKernelIntegral
  have hinner_U : ∀ U : SpatialConfig S,
      (∫ V : SpatialConfig S,
        (physIterKernel S β (R - t) (V, U) * f U) * (iterKernel S β t U V * f V) ∂(sliceHaar S)) =
      ∫ g : GaugeGroup S,
        (∫ V : SpatialConfig S,
          f U * iterKernel S β t U V * f V * iterKernel S β (R - t) V (gaugeAct S g U)
          ∂(sliceHaar S))
        ∂(gaugeHaar S) := by
    intro U
    have hprod_Vg : Integrable (fun p : SpatialConfig S × GaugeGroup S =>
        f U * iterKernel S β t U p.1 * f p.1 * iterKernel S β (R - t) p.1 (gaugeAct S p.2 U))
        ((sliceHaar S).prod (gaugeHaar S)) := by
      have hm : Measurable (fun p : SpatialConfig S × GaugeGroup S =>
          f U * iterKernel S β t U p.1 * f p.1 * iterKernel S β (R - t) p.1 (gaugeAct S p.2 U)) :=
        (((measurable_const.mul ((iterKernel_bounds_and_meas S β t ht).1.comp
          (measurable_const.prodMk measurable_fst))).mul
          (f.measurable'.comp measurable_fst)).mul
          ((iterKernel_bounds_and_meas S β (R - t) hRt).1.comp
            (measurable_fst.prodMk ((measurable_gaugeAct_left S U).comp measurable_snd))))
      refine Integrable.of_bound hm.aestronglyMeasurable
        (B * (kernelCMax S |β|) ^ t * B * (kernelCMax S |β|) ^ (R - t))
        (Eventually.of_forall fun p => ?_)
      have h1 := (iterKernel_bounds_and_meas S β t ht).2 U p.1
      have h1p := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) t) h1.1
      have h2 := (iterKernel_bounds_and_meas S β (R - t) hRt).2 p.1 (gaugeAct S p.2 U)
      have h2p := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) (R - t)) h2.1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos h1p, abs_of_pos h2p]
      have hstep1 : |f U| * iterKernel S β t U p.1 ≤ B * (kernelCMax S |β|) ^ t :=
        mul_le_mul (hB U) h1.2 h1p.le hB0
      have hstep2 : |f U| * iterKernel S β t U p.1 * |f p.1| ≤ B * (kernelCMax S |β|) ^ t * B :=
        mul_le_mul hstep1 (hB p.1) (abs_nonneg _) (mul_nonneg hB0 (pow_nonneg (kernelCMax_pos S |β|).le t))
      exact mul_le_mul hstep2 h2.2 h2p.le
        (mul_nonneg (mul_nonneg hB0 (pow_nonneg (kernelCMax_pos S |β|).le t)) hB0)
    have hrew : (∫ V, (physIterKernel S β (R - t) (V, U) * f U) * (iterKernel S β t U V * f V) ∂(sliceHaar S)) =
        ∫ V, (∫ g : GaugeGroup S,
          f U * iterKernel S β t U V * f V * iterKernel S β (R - t) V (gaugeAct S g U) ∂(gaugeHaar S))
          ∂(sliceHaar S) := by
      refine integral_congr_ae (Eventually.of_forall fun V => ?_)
      dsimp only
      unfold physIterKernel
      rw [show (∫ g : GaugeGroup S, iterKernel S β (R - t) V (gaugeAct S g U) ∂(gaugeHaar S)) * f U *
          (iterKernel S β t U V * f V) =
          (f U * iterKernel S β t U V * f V) *
          (∫ g : GaugeGroup S, iterKernel S β (R - t) V (gaugeAct S g U) ∂(gaugeHaar S)) by ring]
      rw [← integral_const_mul]
    rw [hrew, integral_integral_swap hprod_Vg]
  rw [integral_congr_ae (Eventually.of_forall hinner_U)]
  have hprod_Ug : Integrable (fun p : SpatialConfig S × GaugeGroup S =>
      ∫ V : SpatialConfig S,
        f p.1 * iterKernel S β t p.1 V * f V * iterKernel S β (R - t) V (gaugeAct S p.2 p.1)
        ∂(sliceHaar S))
      ((sliceHaar S).prod (gaugeHaar S)) := by
    have hsm : StronglyMeasurable (fun q : (SpatialConfig S × GaugeGroup S) × SpatialConfig S =>
        f q.1.1 * iterKernel S β t q.1.1 q.2 * f q.2 *
          iterKernel S β (R - t) q.2 (gaugeAct S q.1.2 q.1.1)) :=
      ((((f.measurable'.comp (measurable_fst.comp measurable_fst)).mul
        ((iterKernel_bounds_and_meas S β t ht).1.comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
        (f.measurable'.comp measurable_snd)).mul
        ((iterKernel_bounds_and_meas S β (R - t) hRt).1.comp
          (measurable_snd.prodMk ((measurable_gaugeAct_swap S).comp measurable_fst)))).stronglyMeasurable
    refine Integrable.of_bound
      (StronglyMeasurable.integral_prod_right' (ν := sliceHaar S) hsm).aestronglyMeasurable
      (B * (kernelCMax S |β|) ^ t * B * (kernelCMax S |β|) ^ (R - t))
      (Eventually.of_forall fun p => ?_)
    have hle : ‖∫ V : SpatialConfig S,
        f p.1 * iterKernel S β t p.1 V * f V * iterKernel S β (R - t) V (gaugeAct S p.2 p.1)
        ∂(sliceHaar S)‖ ≤
      ∫ V : SpatialConfig S,
        ‖f p.1 * iterKernel S β t p.1 V * f V * iterKernel S β (R - t) V (gaugeAct S p.2 p.1)‖
        ∂(sliceHaar S) :=
      norm_integral_le_integral_norm _
    refine hle.trans ?_
    have hconst : (∫ _ : SpatialConfig S,
        B * (kernelCMax S |β|) ^ t * B * (kernelCMax S |β|) ^ (R - t) ∂(sliceHaar S)) =
        B * (kernelCMax S |β|) ^ t * B * (kernelCMax S |β|) ^ (R - t) := by simp
    rw [← hconst]
    refine integral_mono ?_ (integrable_const _) fun V => ?_
    · have hmV : Measurable (fun V : SpatialConfig S =>
          ‖f p.1 * iterKernel S β t p.1 V * f V * iterKernel S β (R - t) V (gaugeAct S p.2 p.1)‖) :=
        ((((measurable_const.mul ((iterKernel_bounds_and_meas S β t ht).1.comp
          (measurable_const.prodMk measurable_id))).mul f.measurable').mul
          ((iterKernel_bounds_and_meas S β (R - t) hRt).1.comp
            (measurable_id.prodMk measurable_const)))).norm
      refine Integrable.of_bound hmV.aestronglyMeasurable
        (B * (kernelCMax S |β|) ^ t * B * (kernelCMax S |β|) ^ (R - t))
        (Eventually.of_forall fun V => ?_)
      have h1 := (iterKernel_bounds_and_meas S β t ht).2 p.1 V
      have h1p := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) t) h1.1
      have h2 := (iterKernel_bounds_and_meas S β (R - t) hRt).2 V (gaugeAct S p.2 p.1)
      have h2p := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) (R - t)) h2.1
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul, abs_mul,
        abs_mul, abs_of_pos h1p, abs_of_pos h2p]
      have hstep1 : |f p.1| * iterKernel S β t p.1 V ≤ B * (kernelCMax S |β|) ^ t :=
        mul_le_mul (hB p.1) h1.2 h1p.le hB0
      have hstep2 : |f p.1| * iterKernel S β t p.1 V * |f V| ≤ B * (kernelCMax S |β|) ^ t * B :=
        mul_le_mul hstep1 (hB V) (abs_nonneg _) (mul_nonneg hB0 (pow_nonneg (kernelCMax_pos S |β|).le t))
      exact mul_le_mul hstep2 h2.2 h2p.le
        (mul_nonneg (mul_nonneg hB0 (pow_nonneg (kernelCMax_pos S |β|).le t)) hB0)
    · have h1 := (iterKernel_bounds_and_meas S β t ht).2 p.1 V
      have h1p := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) t) h1.1
      have h2 := (iterKernel_bounds_and_meas S β (R - t) hRt).2 V (gaugeAct S p.2 p.1)
      have h2p := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) (R - t)) h2.1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos h1p, abs_of_pos h2p]
      have hstep1 : |f p.1| * iterKernel S β t p.1 V ≤ B * (kernelCMax S |β|) ^ t :=
        mul_le_mul (hB p.1) h1.2 h1p.le hB0
      have hstep2 : |f p.1| * iterKernel S β t p.1 V * |f V| ≤ B * (kernelCMax S |β|) ^ t * B :=
        mul_le_mul hstep1 (hB V) (abs_nonneg _) (mul_nonneg hB0 (pow_nonneg (kernelCMax_pos S |β|).le t))
      exact mul_le_mul hstep2 h2.2 h2p.le
        (mul_nonneg (mul_nonneg hB0 (pow_nonneg (kernelCMax_pos S |β|).le t)) hB0)
  exact integral_integral_swap hprod_Ug

/-- Spectral quadratic form of `(physTransferOpL2 S β) ^ t` for any `v : physSubspace S` and `t ≥ 1`:
`⟪v, ((physTransferOpL2 S β) ^ t) v⟫ = ∑' j : physPosIdx S hβ, λ_j ^ t * ⟪e_j, v⟫ ^ 2`
(kernel terms vanish identically because `t ≥ 1`). -/
lemma physTransferOpL2_pow_quadratic_eq_tsum {β : ℝ} (hβ : 0 ≤ β)
    (t : ℕ) (ht : 1 ≤ t) (v : physSubspace S) :
    ⟪v, ((physTransferOpL2 S β) ^ t) v⟫ =
      ∑' j : physPosIdx S hβ, (physEigenval S hβ j.1) ^ t * ⟪physEigenvec S hβ j.1, v⟫ ^ 2 := by
  have hspec := physTransferOpL2_spectral S hβ
  set K : Submodule ℝ (physSubspace S) := LinearMap.ker (physTransferOpL2 S β).toLinearMap
  obtain ⟨b_pos, hb_pos⟩ := hspec.2.2.2.2.2.2.2.2
  haveI : CompleteSpace K := (physTransferOpL2 S β).isClosed_ker.completeSpace_coe
  obtain ⟨w_ker, b_ker, _⟩ := exists_hilbertBasis ℝ K
  let b := combineSubspaceOrthoBasis K b_pos b_ker
  have hpow_sa : ∀ (m : ℕ) (x y : physSubspace S),
      ⟪((physTransferOpL2 S β) ^ m) x, y⟫ = ⟪x, ((physTransferOpL2 S β) ^ m) y⟫ := by
    intro m
    induction m with
    | zero => intro x y; rfl
    | succ r ih =>
      intro x y
      calc ⟪((physTransferOpL2 S β) ^ (r + 1)) x, y⟫
          = ⟪((physTransferOpL2 S β) ^ r) (physTransferOpL2 S β x), y⟫ := by
              rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        _ = ⟪physTransferOpL2 S β x, ((physTransferOpL2 S β) ^ r) y⟫ := ih _ _
        _ = ⟪x, physTransferOpL2 S β (((physTransferOpL2 S β) ^ r) y)⟫ :=
              physTransferOpL2_selfAdjoint S β _ _
        _ = ⟪x, ((physTransferOpL2 S β) ^ (r + 1)) y⟫ := by
              rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hpow_eig : ∀ (n m : ℕ),
      ((physTransferOpL2 S β) ^ m) (physEigenvec S hβ n) =
        (physEigenval S hβ n) ^ m • physEigenvec S hβ n := by
    intro n m
    induction m with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
        hspec.2.2.2.1 n, smul_smul, pow_succ, mul_comm]
  have hpow_ker : ∀ (x : K) (m : ℕ), 1 ≤ m → ((physTransferOpL2 S β) ^ m) x.1 = 0 := by
    intro x m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hx0 : physTransferOpL2 S β x.1 = 0 := x.2
    rw [hx0, map_zero]
  have hhs : HasSum (fun i => ⟪(b.repr v) i, (b.repr (((physTransferOpL2 S β) ^ t) v)) i⟫)
      ⟪b.repr v, b.repr (((physTransferOpL2 S β) ^ t) v)⟫ :=
    lp.hasSum_inner (b.repr v) (b.repr (((physTransferOpL2 S β) ^ t) v))
  rw [LinearIsometryEquiv.inner_map_map] at hhs
  have hhs' : HasSum (fun i => ⟪b i, v⟫ * ⟪b i, ((physTransferOpL2 S β) ^ t) v⟫)
      ⟪v, ((physTransferOpL2 S β) ^ t) v⟫ := by
    refine hhs.congr_fun fun i => ?_
    rw [RCLike.inner_apply, conj_trivial, b.repr_apply_apply, b.repr_apply_apply, mul_comm]
  have hsp := (hhs'.summable.comp_injective Sum.inl_injective).tsum_sum
    (hhs'.summable.comp_injective Sum.inr_injective)
  rw [← hhs'.tsum_eq, hsp]
  have hinr0 : (∑' j : w_ker,
      ⟪b (Sum.inr j), v⟫ * ⟪b (Sum.inr j), ((physTransferOpL2 S β) ^ t) v⟫) = 0 := by
    have hzero : ∀ j : w_ker,
        ⟪b (Sum.inr j), v⟫ * ⟪b (Sum.inr j), ((physTransferOpL2 S β) ^ t) v⟫ = 0 := by
      intro j
      change ⟪combineSubspaceOrthoBasis K b_pos b_ker (Sum.inr j), v⟫ *
        ⟪combineSubspaceOrthoBasis K b_pos b_ker (Sum.inr j), ((physTransferOpL2 S β) ^ t) v⟫ = 0
      rw [combineSubspaceOrthoBasis_inr K b_pos b_ker j, ← hpow_sa t, hpow_ker (b_ker j) t ht,
        inner_zero_left, mul_zero]
    rw [tsum_congr hzero, tsum_zero]
  rw [hinr0, add_zero]
  refine tsum_congr fun j => ?_
  change ⟪combineSubspaceOrthoBasis K b_pos b_ker (Sum.inl j), v⟫ *
    ⟪combineSubspaceOrthoBasis K b_pos b_ker (Sum.inl j), ((physTransferOpL2 S β) ^ t) v⟫ = _
  rw [combineSubspaceOrthoBasis_inl K b_pos b_ker j, hb_pos j, ← hpow_sa t, hpow_eig j.1 t]
  have h2 : ⟪(physEigenval S hβ j.1) ^ t • physEigenvec S hβ j.1, v⟫ =
      (physEigenval S hβ j.1) ^ t * ⟪physEigenvec S hβ j.1, v⟫ := by
    rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left, ← Submodule.coe_inner]
  rw [h2]
  ring

/-- **MAIN THEOREM 1 (Exact Interior Marked Physical Trace Identity, `R ≥ 2`, `1 ≤ t ≤ R - 1`, `0 ≤ β`):**
`markedSeamCyclicKernelIntegral S β f R t = ∑' i : physPosIdx, λ_i^(R - t) * ∑' j : physPosIdx, λ_j^t * w j i`. -/
theorem markedSeamCyclicKernelIntegral_eq_physTrace {β : ℝ} (hβ : 0 ≤ β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    {R t : ℕ} (ht : 1 ≤ t) (htR : t ≤ R - 1) :
    markedSeamCyclicKernelIntegral S β f R t =
      ∑' i : physPosIdx S hβ,
        (physEigenval S hβ i.1) ^ (R - t) *
          (∑' j : physPosIdx S hβ,
            (physEigenval S hβ j.1) ^ t * sliceMulWeights S hβ f hf j i) := by
  obtain ⟨B, hB⟩ := f.bounded'
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (fun _ => 1))
  have hRt : 1 ≤ R - t := by omega
  have hspec := physTransferOpL2_spectral S hβ
  set K : Submodule ℝ (physSubspace S) := LinearMap.ker (physTransferOpL2 S β).toLinearMap
  obtain ⟨b_pos, hb_pos⟩ := hspec.2.2.2.2.2.2.2.2
  haveI : CompleteSpace K := (physTransferOpL2 S β).isClosed_ker.completeSpace_coe
  obtain ⟨w_ker, b_ker, _⟩ := exists_hilbertBasis ℝ K
  let b_phys := combineSubspaceOrthoBasis K b_pos b_ker
  obtain ⟨w_perp, b_perp, _⟩ := exists_hilbertBasis ℝ (physSubspace S)ᗮ
  let b := combinePhysOrthoBasis S b_phys b_perp
  -- Factor `P_phys T^{R-t} M T^t M = (P_phys T^{R-t} M) ∘ (T^t M)` as two `kernelOp`s
  have hK1_eq : (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ (R - t))) ∘L sliceMulOpL2 S f =
      kernelOp (sliceHaar S) (fun p => physIterKernel S β (R - t) p * f p.2)
        ((measurable_physIterKernel S β (R - t) hRt).mul (f.measurable'.comp measurable_snd))
        (mul_nonneg (pow_nonneg (kernelCMax_pos S |β|).le (R - t)) hB0)
        (fun U V => by
          dsimp only; rw [abs_mul]
          exact mul_le_mul (physIterKernel_abs_le S β (R - t) hRt U V) (hB V) (abs_nonneg _)
            (pow_nonneg (kernelCMax_pos S |β|).le (R - t))) := by
    rw [gaugeProjL2_comp_transferOpL2_pow S β (R - t) hRt,
      kernelOp_comp_sliceMulOpL2 S _ _ _ _ f hB0 hB]
  have hK2_eq : ((transferOpL2 S β) ^ t) ∘L sliceMulOpL2 S f =
      kernelOp (sliceHaar S) (fun p => Function.uncurry (iterKernel S β t) p * f p.2)
        ((iterKernel_bounds_and_meas S β t ht).1.mul (f.measurable'.comp measurable_snd))
        (mul_nonneg (pow_nonneg (kernelCMax_pos S |β|).le t) hB0)
        (fun U V => by
          dsimp only [Function.uncurry]; rw [abs_mul]
          have hbd := (iterKernel_bounds_and_meas S β t ht).2 U V
          have hpos := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) t) hbd.1
          rw [abs_of_pos hpos]
          exact mul_le_mul hbd.2 (hB V) (abs_nonneg _) (pow_nonneg (kernelCMax_pos S |β|).le t)) := by
    rw [transferOpL2_pow_eq_iterKernel S β t ht, kernelOp_comp_sliceMulOpL2 S _ _ _ _ f hB0 hB]
  set A_op : Lp ℝ 2 (sliceHaar S) →L[ℝ] Lp ℝ 2 (sliceHaar S) :=
    ((gaugeProjL2 S ∘L ((transferOpL2 S β) ^ (R - t))) ∘L sliceMulOpL2 S f) ∘L
      (((transferOpL2 S β) ^ t) ∘L sliceMulOpL2 S f)
  have htr_ker := kernelOp_comp_trace_eq_integral (sliceHaar S)
    (fun p => physIterKernel S β (R - t) p * f p.2)
    (fun p => Function.uncurry (iterKernel S β t) p * f p.2)
    ((measurable_physIterKernel S β (R - t) hRt).mul (f.measurable'.comp measurable_snd))
    ((iterKernel_bounds_and_meas S β t ht).1.mul (f.measurable'.comp measurable_snd))
    (mul_nonneg (pow_nonneg (kernelCMax_pos S |β|).le (R - t)) hB0)
    (mul_nonneg (pow_nonneg (kernelCMax_pos S |β|).le t) hB0)
    (fun U V => by
      dsimp only; rw [abs_mul]
      exact mul_le_mul (physIterKernel_abs_le S β (R - t) hRt U V) (hB V) (abs_nonneg _)
        (pow_nonneg (kernelCMax_pos S |β|).le (R - t)))
    (fun U V => by
      dsimp only [Function.uncurry]; rw [abs_mul]
      have hbd := (iterKernel_bounds_and_meas S β t ht).2 U V
      have hpos := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) t) hbd.1
      rw [abs_of_pos hpos]
      exact mul_le_mul hbd.2 (hB V) (abs_nonneg _) (pow_nonneg (kernelCMax_pos S |β|).le t))
    b
  rw [← hK1_eq, ← hK2_eq] at htr_ker
  have hF : Summable (fun x => ⟪b x, A_op (b x)⟫) := Summable.of_abs htr_ker.1
  -- Split `b = b_phys ⊕ b_perp`: `b_perp` terms vanish
  have hperp0 : ∀ j : w_perp, ⟪b (Sum.inr j), A_op (b (Sum.inr j))⟫ = 0 := by
    intro j
    have hb_eq : b (Sum.inr j) = (b_perp j : Lp ℝ 2 (sliceHaar S)) :=
      combinePhysOrthoBasis_inr S b_phys b_perp j
    rw [hb_eq]
    have hmem : A_op (b_perp j : Lp ℝ 2 (sliceHaar S)) ∈ physSubspace S := by
      rw [mem_physSubspace_iff]
      exact ContinuousLinearMap.ext_iff.mp (gaugeProjL2_idem S) _
    rw [real_inner_comm]
    exact (b_perp j).2 _ hmem
  -- On `b_phys`, `A_op` restricts to `T_phys^{R-t} M_phys T_phys^t M_phys`
  have hA_phys : ∀ x : physSubspace S,
      ⟪(x : Lp ℝ 2 (sliceHaar S)), A_op (x : Lp ℝ 2 (sliceHaar S))⟫ =
      ⟪x, ((physTransferOpL2 S β) ^ (R - t))
        (sliceMulPhysOp S f hf (((physTransferOpL2 S β) ^ t) (sliceMulPhysOp S f hf x)))⟫ := by
    intro x
    change ⟪(x : Lp ℝ 2 (sliceHaar S)),
      gaugeProjL2 S (((transferOpL2 S β) ^ (R - t)) (sliceMulOpL2 S f
        (((transferOpL2 S β) ^ t) (sliceMulOpL2 S f x.1))))⟫ = _
    have hmem_in : ((transferOpL2 S β) ^ (R - t)) (sliceMulOpL2 S f
        (((transferOpL2 S β) ^ t) (sliceMulOpL2 S f x.1))) ∈ physSubspace S := by
      have h1 : sliceMulOpL2 S f x.1 = (sliceMulPhysOp S f hf x).1 := rfl
      rw [h1, ← physTransferOpL2_pow_coe S β t (sliceMulPhysOp S f hf x)]
      have h2 : sliceMulOpL2 S f (((physTransferOpL2 S β) ^ t) (sliceMulPhysOp S f hf x)).1 =
          (sliceMulPhysOp S f hf (((physTransferOpL2 S β) ^ t) (sliceMulPhysOp S f hf x))).1 := rfl
      rw [h2, ← physTransferOpL2_pow_coe S β (R - t)]
      exact Submodule.coe_mem _
    rw [(mem_physSubspace_iff S _).mp hmem_in]
    rw [Submodule.coe_inner]
    congr 1
    rw [physTransferOpL2_pow_coe S β (R - t)]
    change ((transferOpL2 S β) ^ (R - t)) (sliceMulOpL2 S f
        (((transferOpL2 S β) ^ t) (sliceMulOpL2 S f x.1))) =
      ((transferOpL2 S β) ^ (R - t)) (sliceMulOpL2 S f
        (((physTransferOpL2 S β) ^ t) (sliceMulPhysOp S f hf x)).1)
    rw [physTransferOpL2_pow_coe S β t]
    rfl
  -- Split `b_phys = b_pos ⊕ b_ker`: `b_ker` terms vanish because `R - t ≥ 1`
  have hpow_sa : ∀ (m : ℕ) (x y : physSubspace S),
      ⟪((physTransferOpL2 S β) ^ m) x, y⟫ = ⟪x, ((physTransferOpL2 S β) ^ m) y⟫ := by
    intro m
    induction m with
    | zero => intro x y; rfl
    | succ r ih =>
      intro x y
      calc ⟪((physTransferOpL2 S β) ^ (r + 1)) x, y⟫
          = ⟪((physTransferOpL2 S β) ^ r) (physTransferOpL2 S β x), y⟫ := by
              rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        _ = ⟪physTransferOpL2 S β x, ((physTransferOpL2 S β) ^ r) y⟫ := ih _ _
        _ = ⟪x, physTransferOpL2 S β (((physTransferOpL2 S β) ^ r) y)⟫ :=
              physTransferOpL2_selfAdjoint S β _ _
        _ = ⟪x, ((physTransferOpL2 S β) ^ (r + 1)) y⟫ := by
              rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hpow_eig : ∀ (n m : ℕ),
      ((physTransferOpL2 S β) ^ m) (physEigenvec S hβ n) =
        (physEigenval S hβ n) ^ m • physEigenvec S hβ n := by
    intro n m
    induction m with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
        hspec.2.2.2.1 n, smul_smul, pow_succ, mul_comm]
  have hpow_ker : ∀ (x : K) (m : ℕ), 1 ≤ m → ((physTransferOpL2 S β) ^ m) x.1 = 0 := by
    intro x m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hx0 : physTransferOpL2 S β x.1 = 0 := x.2
    rw [hx0, map_zero]
  have hF_phys : Summable (fun y : physPosIdx S hβ ⊕ w_ker =>
      ⟪b (Sum.inl y), A_op (b (Sum.inl y))⟫) :=
    hF.comp_injective Sum.inl_injective
  have hker0 : ∀ j : w_ker, ⟪b (Sum.inl (Sum.inr j)), A_op (b (Sum.inl (Sum.inr j)))⟫ = 0 := by
    intro j
    have h1 : b (Sum.inl (Sum.inr j)) = ((b_ker j : physSubspace S) : Lp ℝ 2 (sliceHaar S)) := by
      simp only [b, b_phys, combinePhysOrthoBasis_inl, combineSubspaceOrthoBasis_inr]
    rw [h1, hA_phys (b_ker j : physSubspace S), ← hpow_sa (R - t), hpow_ker (b_ker j) (R - t) hRt,
      inner_zero_left]
  have hpos_term : ∀ i : physPosIdx S hβ,
      ⟪b (Sum.inl (Sum.inl i)), A_op (b (Sum.inl (Sum.inl i)))⟫ =
      (physEigenval S hβ i.1) ^ (R - t) *
        (∑' j : physPosIdx S hβ, (physEigenval S hβ j.1) ^ t * sliceMulWeights S hβ f hf j i) := by
    intro i
    have h1 : b (Sum.inl (Sum.inl i)) = ((physEigenvec S hβ i.1 : physSubspace S) : Lp ℝ 2 (sliceHaar S)) := by
      simp only [b, b_phys, combinePhysOrthoBasis_inl, combineSubspaceOrthoBasis_inl, hb_pos i]
    rw [h1, hA_phys (physEigenvec S hβ i.1), ← hpow_sa (R - t), hpow_eig i.1 (R - t),
      Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left, ← Submodule.coe_inner,
      ← sliceMulPhysOp_selfAdjoint S f hf,
      physTransferOpL2_pow_quadratic_eq_tsum S hβ t ht (sliceMulPhysOp S f hf (physEigenvec S hβ i.1))]
    rfl
  -- Combine the two `tsum_sum` splits
  unfold markedSeamCyclicKernelIntegral
  dsimp only [Function.uncurry] at htr_ker
  rw [← htr_ker.2,
    (hF.comp_injective Sum.inl_injective).tsum_sum (hF.comp_injective Sum.inr_injective),
    tsum_congr hperp0, tsum_zero, add_zero,
    (hF_phys.comp_injective Sum.inl_injective).tsum_sum (hF_phys.comp_injective Sum.inr_injective),
    tsum_congr hker0, tsum_zero, add_zero]
  exact tsum_congr hpos_term

/-- **MAIN THEOREM 2 (ACTUAL MARKED H0 IDENTITY, `R ≥ 2`, `1 ≤ t ≤ R - 1`, `0 ≤ β`):**
`markedSeamCyclicKernelIntegral S β f R t / E.r0 ^ R = BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E) (sliceMulWeights S hβ f hf) (R : ℝ) (t : ℝ)`. -/
theorem markedSeamCyclicKernelIntegral_div_r0_eq_perNum {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {R t : ℕ} (ht : 1 ≤ t) (htR : t ≤ R - 1) :
    markedSeamCyclicKernelIntegral S β f R t / E.r0 ^ R =
      BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E)
        (sliceMulWeights S hβ f hf) (R : ℝ) (t : ℝ) := by
  have htr := markedSeamCyclicKernelIntegral_eq_physTrace S hβ f hf ht htR
  have hR_split : R = (R - t) + t := by omega
  have hr0_split : E.r0 ^ R = E.r0 ^ (R - t) * E.r0 ^ t := by
    conv_lhs => rw [hR_split, pow_add]
  have hexp_pow : ∀ (k : physPosIdx S hβ) (m : ℕ),
      Real.exp (-((m : ℝ) * physExcitationEnergy S hβ E k)) =
        (physEigenval S hβ k.1 / E.r0) ^ m := by
    intro k m
    unfold physExcitationEnergy
    have hpos : 0 < physEigenval S hβ k.1 / E.r0 := div_pos k.2 E.r0_pos
    have hexp : -((m : ℝ) * -Real.log (physEigenval S hβ k.1 / E.r0)) =
        (m : ℝ) * Real.log (physEigenval S hβ k.1 / E.r0) := by ring
    rw [hexp, mul_comm, Real.exp_mul, Real.exp_log hpos, Real.rpow_natCast]
  rw [htr, div_eq_mul_inv, ← tsum_mul_right]
  unfold BridgeTwoMarkedThermalToVacuum.perNum BridgeTwoMarkedThermalToVacuum.inner
  refine tsum_congr fun i => ?_
  have hRt_cast : ((R : ℝ) - (t : ℝ)) = ((R - t : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : t ≤ R)]
  rw [hRt_cast, hexp_pow i (R - t), hr0_split, mul_inv,
    show (physEigenval S hβ i.1) ^ (R - t) *
        (∑' j : physPosIdx S hβ, (physEigenval S hβ j.1) ^ t * sliceMulWeights S hβ f hf j i) *
        ((E.r0 ^ (R - t))⁻¹ * (E.r0 ^ t)⁻¹) =
      ((physEigenval S hβ i.1 / E.r0) ^ (R - t)) *
        ((∑' j : physPosIdx S hβ, (physEigenval S hβ j.1) ^ t * sliceMulWeights S hβ f hf j i) *
          (E.r0 ^ t)⁻¹) by rw [div_pow, div_eq_mul_inv]; ring]
  congr 1
  rw [← tsum_mul_right]
  refine tsum_congr fun j => ?_
  rw [hexp_pow j t, div_pow, div_eq_mul_inv]
  ring

-- ============================================================================
-- Section 3: Exact `t = 0` Endpoint Identity & Kernel Correction (`R ≥ 2`, `0 ≤ β`)
-- ============================================================================

/-- **`t = 0` Endpoint Marked Seam-Gauge Integral (`R ≥ 2`):**
`∫ U, ∫ V, physIterKernel S β (R - 1) (V, U) * (wilsonTransferKernel S β U V * (f V)^2)`
(`= ∫ g, ∫ V, (f V)^2 * iterKernel S β R V (gaugeAct S g V)`). -/
def markedSeamEndpointKernelIntegral (β : ℝ) (f : BoundedMeasurableObs (SpatialConfig S))
    (R : ℕ) : ℝ :=
  ∫ U : SpatialConfig S,
    (∫ V : SpatialConfig S,
      physIterKernel S β (R - 1) (V, U) * (wilsonTransferKernel S β U V * (f V) ^ 2)
      ∂(sliceHaar S))
    ∂(sliceHaar S)

/-- **MAIN THEOREM 3 (Exact `t = 0` Endpoint Identity, Kernel Correction, & `B² · Z_R` Bound):**
For every `0 ≤ β`, `E : PrincipalEigenpair S β`, gauge-invariant `f` with `|f U| ≤ B`, and `R ≥ 2`:
1. `markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R = ∑' i : physPosIdx, exp (-R * E_i) * ‖M e_i‖²`,
2. Exact kernel-correction identity:
   `markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R = perNum E w R 0 + ∑' i : physPosIdx, exp (-R * E_i) * (‖M e_i‖² - col w i)`
   (with every `‖M e_i‖² - col w i ≥ 0`, equal to `∑' j : ι_ker, ⟪b_ker j, M e_i⟫²` by `physTransferOpL2_endpoint_parseval_split`),
3. DF endpoint bound:
   `BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E) (sliceMulWeights S hβ f hf) (R : ℝ) 0 ≤ markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R`
   AND `markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R ≤ B ^ 2 * (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R)`. -/
theorem markedSeamEndpointKernelIntegral_div_r0_eq_perNum_add_ker {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    let w := sliceMulWeights S hβ f hf
    let M := sliceMulPhysOp S f hf
    markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R =
      ∑' i : physPosIdx S hβ,
        Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E i)) * ‖M (physEigenvec S hβ i.1)‖ ^ 2 ∧
    markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R =
      BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E) w (R : ℝ) 0 +
      ∑' i : physPosIdx S hβ,
        Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E i)) *
          (‖M (physEigenvec S hβ i.1)‖ ^ 2 - BridgeTwoMarkedThermalToVacuum.col w i) ∧
    BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E) w (R : ℝ) 0 ≤
      markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R ∧
    markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R ≤
      B ^ 2 * (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R) := by
  intro w M
  have hRm1 : 1 ≤ R - 1 := by omega
  have hspec := physTransferOpL2_spectral S hβ
  set K : Submodule ℝ (physSubspace S) := LinearMap.ker (physTransferOpL2 S β).toLinearMap
  obtain ⟨b_pos, hb_pos⟩ := hspec.2.2.2.2.2.2.2.2
  haveI : CompleteSpace K := (physTransferOpL2 S β).isClosed_ker.completeSpace_coe
  obtain ⟨w_ker, b_ker, _⟩ := exists_hilbertBasis ℝ K
  let b_phys := combineSubspaceOrthoBasis K b_pos b_ker
  obtain ⟨w_perp, b_perp, _⟩ := exists_hilbertBasis ℝ (physSubspace S)ᗮ
  let b := combinePhysOrthoBasis S b_phys b_perp
  let f2 : BoundedMeasurableObs (SpatialConfig S) := mulObs S f f
  have hf2_bd : ∀ U, |f2 U| ≤ B ^ 2 := fun U => by
    change |f U * f U| ≤ B ^ 2
    rw [abs_mul, sq]
    exact mul_le_mul (hB U) (hB U) (abs_nonneg _) hB0
  have hM2_eq : sliceMulOpL2 S f ∘L sliceMulOpL2 S f = sliceMulOpL2 S f2 := by
    ext1 x
    dsimp only [ContinuousLinearMap.comp_apply]
    apply Lp.ext
    filter_upwards [sliceMulOpL2_coeFn_ae S f (sliceMulOpL2 S f x),
      sliceMulOpL2_coeFn_ae S f x, sliceMulOpL2_coeFn_ae S f2 x] with U h1 h2 h3
    rw [h1, h2, h3]; change f U * (f U * x U) = f U * f U * x U; ring
  have hK1_eq : gaugeProjL2 S ∘L ((transferOpL2 S β) ^ (R - 1)) =
      kernelOp (sliceHaar S) (physIterKernel S β (R - 1))
        (measurable_physIterKernel S β (R - 1) hRm1)
        (pow_nonneg (kernelCMax_pos S |β|).le (R - 1))
        (physIterKernel_abs_le S β (R - 1) hRm1) :=
    gaugeProjL2_comp_transferOpL2_pow S β (R - 1) hRm1
  have hK2_eq : transferOpL2 S β ∘L sliceMulOpL2 S f2 =
      kernelOp (sliceHaar S) (fun p => Function.uncurry (wilsonTransferKernel S β) p * f2 p.2)
        ((measurable_wilsonTransferKernel S β).mul (f2.measurable'.comp measurable_snd))
        (mul_nonneg (kernelCMax_pos S |β|).le (sq_nonneg B))
        (fun U V => by
          dsimp only [Function.uncurry]; rw [abs_mul, abs_of_pos (wilsonTransferKernel_pos S β U V)]
          exact mul_le_mul (wilsonTransferKernel_bounds_abs S β U V).2 (hf2_bd V) (abs_nonneg _)
            (kernelCMax_pos S |β|).le) := by
    rw [transferOpL2, kernelOp_comp_sliceMulOpL2 S _ _ _ _ f2 (sq_nonneg B) hf2_bd]
  set A_end : Lp ℝ 2 (sliceHaar S) →L[ℝ] Lp ℝ 2 (sliceHaar S) :=
    (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ (R - 1))) ∘L (transferOpL2 S β ∘L sliceMulOpL2 S f2)
  have htr_ker := kernelOp_comp_trace_eq_integral (sliceHaar S)
    (physIterKernel S β (R - 1))
    (fun p => Function.uncurry (wilsonTransferKernel S β) p * f2 p.2)
    (measurable_physIterKernel S β (R - 1) hRm1)
    ((measurable_wilsonTransferKernel S β).mul (f2.measurable'.comp measurable_snd))
    (pow_nonneg (kernelCMax_pos S |β|).le (R - 1))
    (mul_nonneg (kernelCMax_pos S |β|).le (sq_nonneg B))
    (physIterKernel_abs_le S β (R - 1) hRm1)
    (fun U V => by
      dsimp only [Function.uncurry]; rw [abs_mul, abs_of_pos (wilsonTransferKernel_pos S β U V)]
      exact mul_le_mul (wilsonTransferKernel_bounds_abs S β U V).2 (hf2_bd V) (abs_nonneg _)
        (kernelCMax_pos S |β|).le)
    b
  rw [← hK1_eq, ← hK2_eq] at htr_ker
  have hF : Summable (fun x => ⟪b x, A_end (b x)⟫) := Summable.of_abs htr_ker.1
  have hperp0 : ∀ j : w_perp, ⟪b (Sum.inr j), A_end (b (Sum.inr j))⟫ = 0 := by
    intro j
    have hb_eq : b (Sum.inr j) = (b_perp j : Lp ℝ 2 (sliceHaar S)) :=
      combinePhysOrthoBasis_inr S b_phys b_perp j
    rw [hb_eq]
    have hmem : A_end (b_perp j : Lp ℝ 2 (sliceHaar S)) ∈ physSubspace S := by
      rw [mem_physSubspace_iff]
      exact ContinuousLinearMap.ext_iff.mp (gaugeProjL2_idem S) _
    rw [real_inner_comm]
    exact (b_perp j).2 _ hmem
  have hA_phys : ∀ x : physSubspace S,
      ⟪(x : Lp ℝ 2 (sliceHaar S)), A_end (x : Lp ℝ 2 (sliceHaar S))⟫ =
      ⟪x, ((physTransferOpL2 S β) ^ R) (M (M x))⟫ := by
    intro x
    have hR_eq : R - 1 + 1 = R := by omega
    have hpow_R : ((transferOpL2 S β) ^ (R - 1)) (transferOpL2 S β (sliceMulOpL2 S f2 x.1)) =
        ((transferOpL2 S β) ^ R) (sliceMulOpL2 S f (sliceMulOpL2 S f x.1)) := by
      have h1 := ContinuousLinearMap.ext_iff.mp hM2_eq x.1
      dsimp only [ContinuousLinearMap.comp_apply] at h1
      rw [← h1]
      have hp : (transferOpL2 S β) ^ R = ((transferOpL2 S β) ^ (R - 1)) ∘L transferOpL2 S β := by
        conv_lhs => rw [← hR_eq, pow_succ, ContinuousLinearMap.mul_def]
      rw [hp]; rfl
    change ⟪(x : Lp ℝ 2 (sliceHaar S)),
      gaugeProjL2 S (((transferOpL2 S β) ^ (R - 1)) (transferOpL2 S β (sliceMulOpL2 S f2 x.1)))⟫ = _
    rw [hpow_R]
    have hM2_coe : sliceMulOpL2 S f (sliceMulOpL2 S f x.1) = (M (M x)).1 := rfl
    rw [hM2_coe, ← physTransferOpL2_pow_coe S β R (M (M x)),
      (mem_physSubspace_iff S _).mp (Submodule.coe_mem _), Submodule.coe_inner]
  have hpow_sa : ∀ (m : ℕ) (x y : physSubspace S),
      ⟪((physTransferOpL2 S β) ^ m) x, y⟫ = ⟪x, ((physTransferOpL2 S β) ^ m) y⟫ := by
    intro m
    induction m with
    | zero => intro x y; rfl
    | succ r ih =>
      intro x y
      calc ⟪((physTransferOpL2 S β) ^ (r + 1)) x, y⟫
          = ⟪((physTransferOpL2 S β) ^ r) (physTransferOpL2 S β x), y⟫ := by
              rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        _ = ⟪physTransferOpL2 S β x, ((physTransferOpL2 S β) ^ r) y⟫ := ih _ _
        _ = ⟪x, physTransferOpL2 S β (((physTransferOpL2 S β) ^ r) y)⟫ :=
              physTransferOpL2_selfAdjoint S β _ _
        _ = ⟪x, ((physTransferOpL2 S β) ^ (r + 1)) y⟫ := by
              rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hpow_eig : ∀ (n m : ℕ),
      ((physTransferOpL2 S β) ^ m) (physEigenvec S hβ n) =
        (physEigenval S hβ n) ^ m • physEigenvec S hβ n := by
    intro n m
    induction m with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
        hspec.2.2.2.1 n, smul_smul, pow_succ, mul_comm]
  have hpow_ker : ∀ (x : K) (m : ℕ), 1 ≤ m → ((physTransferOpL2 S β) ^ m) x.1 = 0 := by
    intro x m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hx0 : physTransferOpL2 S β x.1 = 0 := x.2
    rw [hx0, map_zero]
  have hF_phys : Summable (fun y : physPosIdx S hβ ⊕ w_ker =>
      ⟪b (Sum.inl y), A_end (b (Sum.inl y))⟫) :=
    hF.comp_injective Sum.inl_injective
  have hker0 : ∀ j : w_ker, ⟪b (Sum.inl (Sum.inr j)), A_end (b (Sum.inl (Sum.inr j)))⟫ = 0 := by
    intro j
    have h1 : b (Sum.inl (Sum.inr j)) = ((b_ker j : physSubspace S) : Lp ℝ 2 (sliceHaar S)) := by
      simp only [b, b_phys, combinePhysOrthoBasis_inl, combineSubspaceOrthoBasis_inr]
    rw [h1, hA_phys (b_ker j : physSubspace S), ← hpow_sa R, hpow_ker (b_ker j) R (by omega),
      inner_zero_left]
  have hpos_term : ∀ i : physPosIdx S hβ,
      ⟪b (Sum.inl (Sum.inl i)), A_end (b (Sum.inl (Sum.inl i)))⟫ =
      (physEigenval S hβ i.1) ^ R * ‖M (physEigenvec S hβ i.1)‖ ^ 2 := by
    intro i
    have h1 : b (Sum.inl (Sum.inl i)) = ((physEigenvec S hβ i.1 : physSubspace S) : Lp ℝ 2 (sliceHaar S)) := by
      simp only [b, b_phys, combinePhysOrthoBasis_inl, combineSubspaceOrthoBasis_inl, hb_pos i]
    rw [h1, hA_phys (physEigenvec S hβ i.1), ← hpow_sa R, hpow_eig i.1 R,
      Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left, ← Submodule.coe_inner,
      ← sliceMulPhysOp_selfAdjoint S f hf, real_inner_self_eq_norm_sq]
  have hend_raw : markedSeamEndpointKernelIntegral S β f R =
      ∑' i : physPosIdx S hβ, (physEigenval S hβ i.1) ^ R * ‖M (physEigenvec S hβ i.1)‖ ^ 2 := by
    have hker_eq : (∫ U, ∫ V, physIterKernel S β (R - 1) (V, U) *
          (Function.uncurry (wilsonTransferKernel S β) (U, V) * f2 V) ∂(sliceHaar S) ∂(sliceHaar S)) =
        markedSeamEndpointKernelIntegral S β f R := by
      unfold markedSeamEndpointKernelIntegral
      refine integral_congr_ae (Eventually.of_forall fun U => integral_congr_ae (Eventually.of_forall fun V => ?_))
      change _ = physIterKernel S β (R - 1) (V, U) * (wilsonTransferKernel S β U V * (f V) ^ 2)
      rw [sq]; rfl
    rw [← hker_eq, ← htr_ker.2,
      (hF.comp_injective Sum.inl_injective).tsum_sum (hF.comp_injective Sum.inr_injective),
      tsum_congr hperp0, tsum_zero, add_zero,
      (hF_phys.comp_injective Sum.inl_injective).tsum_sum (hF_phys.comp_injective Sum.inr_injective),
      tsum_congr hker0, tsum_zero, add_zero]
    exact tsum_congr hpos_term
  have hexp_pow : ∀ k : physPosIdx S hβ,
      Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E k)) =
        (physEigenval S hβ k.1 / E.r0) ^ R := by
    intro k
    unfold physExcitationEnergy
    have hpos : 0 < physEigenval S hβ k.1 / E.r0 := div_pos k.2 E.r0_pos
    have hexp : -((R : ℝ) * -Real.log (physEigenval S hβ k.1 / E.r0)) =
        (R : ℝ) * Real.log (physEigenval S hβ k.1 / E.r0) := by ring
    rw [hexp, mul_comm, Real.exp_mul, Real.exp_log hpos, Real.rpow_natCast]
  have h1 : markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R =
      ∑' i : physPosIdx S hβ,
        Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E i)) * ‖M (physEigenvec S hβ i.1)‖ ^ 2 := by
    rw [hend_raw, div_eq_mul_inv, ← tsum_mul_right]
    refine tsum_congr fun i => ?_
    rw [hexp_pow i, div_pow, div_eq_mul_inv]; ring
  -- Summability of both pieces (`perNum R 0` and kernel deficit) from `hZR.1` and `‖M e_i‖² ≤ B²`
  have hZR := physZth_eq_normalized_seamGauge S hβ E R hR
  have hM_sq_le : ∀ i : physPosIdx S hβ, ‖M (physEigenvec S hβ i.1)‖ ^ 2 ≤ B ^ 2 := fun i => by
    have he1 : ‖physEigenvec S hβ i.1‖ = 1 := hspec.2.2.2.2.1.1 i
    have hle := sliceMulPhysOp_norm_le S f hf hB0 hB (physEigenvec S hβ i.1)
    rw [he1, mul_one] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hcol_le : ∀ i : physPosIdx S hβ,
      BridgeTwoMarkedThermalToVacuum.col w i ≤ ‖M (physEigenvec S hβ i.1)‖ ^ 2 :=
    fun i => (sliceMulWeights_col_le S hβ f hf hB0 hB i).1
  have hcol_nn : ∀ i : physPosIdx S hβ, 0 ≤ BridgeTwoMarkedThermalToVacuum.col w i :=
    fun i => tsum_nonneg fun j => sq_nonneg _
  have hsumm_norm : Summable (fun i : physPosIdx S hβ =>
      Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E i)) * ‖M (physEigenvec S hβ i.1)‖ ^ 2) :=
    (hZR.1.mul_right (B ^ 2)).of_nonneg_of_le
      (fun i => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (fun i => mul_le_mul_of_nonneg_left (hM_sq_le i) (Real.exp_pos _).le)
  have hsumm_col : Summable (fun i : physPosIdx S hβ =>
      Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E i)) * BridgeTwoMarkedThermalToVacuum.col w i) :=
    hsumm_norm.of_nonneg_of_le
      (fun i => mul_nonneg (Real.exp_pos _).le (hcol_nn i))
      (fun i => mul_le_mul_of_nonneg_left (hcol_le i) (Real.exp_pos _).le)
  have hsumm_def : Summable (fun i : physPosIdx S hβ =>
      Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E i)) *
        (‖M (physEigenvec S hβ i.1)‖ ^ 2 - BridgeTwoMarkedThermalToVacuum.col w i)) :=
    hsumm_norm.of_nonneg_of_le
      (fun i => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hcol_le i)))
      (fun i => mul_le_mul_of_nonneg_left (by linarith [hcol_nn i]) (Real.exp_pos _).le)
  have hper0_eq : BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E) w (R : ℝ) 0 =
      ∑' i : physPosIdx S hβ,
        Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E i)) * BridgeTwoMarkedThermalToVacuum.col w i := by
    unfold BridgeTwoMarkedThermalToVacuum.perNum BridgeTwoMarkedThermalToVacuum.inner
      BridgeTwoMarkedThermalToVacuum.col
    refine tsum_congr fun i => ?_
    simp only [sub_zero, zero_mul, neg_zero, Real.exp_zero, one_mul]
  have h2 : markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R =
      BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E) w (R : ℝ) 0 +
      ∑' i : physPosIdx S hβ,
        Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E i)) *
          (‖M (physEigenvec S hβ i.1)‖ ^ 2 - BridgeTwoMarkedThermalToVacuum.col w i) := by
    rw [h1, hper0_eq, ← hsumm_col.tsum_add hsumm_def]
    refine tsum_congr fun i => ?_; ring
  have h3 : BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E) w (R : ℝ) 0 ≤
      markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R := by
    rw [h2]
    have hdef_nn : 0 ≤ ∑' i : physPosIdx S hβ,
        Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E i)) *
          (‖M (physEigenvec S hβ i.1)‖ ^ 2 - BridgeTwoMarkedThermalToVacuum.col w i) :=
      tsum_nonneg fun i => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hcol_le i))
    linarith
  have h4 : markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R ≤
      B ^ 2 * (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R) := by
    rw [h1, ← hZR.2.1]
    unfold BridgeTwoMarkedThermalToVacuum.Zth
    rw [← tsum_mul_left]
    refine hsumm_norm.tsum_le_tsum (fun i => ?_) (hZR.1.mul_left (B ^ 2))
    rw [mul_comm (B ^ 2)]
    exact mul_le_mul_of_nonneg_left (hM_sq_le i) (Real.exp_pos _).le
  exact ⟨h1, h2, h3, h4⟩

-- ============================================================================
-- Section 4: Automatic `h0/h1/h2` Summability (NO `R = 1`) & End-to-End DF Bound
-- ============================================================================

/-- Abstract product-summability helper (keeps `whnf` from unfolding `physPosIdx`). -/
private lemma summable_coef_of_col_le {ι : Type*} (E : ι → ℝ) (w : ι → ι → ℝ) (R K : ℝ)
    (hw : ∀ j i, 0 ≤ w j i)
    (hrow : ∀ i, Summable (fun j => w j i))
    (hK : ∀ i, BridgeTwoMarkedThermalToVacuum.col w i ≤ K)
    (hZ : Summable (fun i => Real.exp (-(R * E i)))) :
    Summable (BridgeTwoPeriodicFirstDifference.coef E w R) := by
  have hrow_summ : ∀ i : ι,
      Summable (fun j : ι => BridgeTwoPeriodicFirstDifference.coef E w R (i, j)) := fun i => by
    unfold BridgeTwoPeriodicFirstDifference.coef
    dsimp only
    exact (hrow i).mul_left _
  have hrow_eq : ∀ i : ι,
      (∑' j : ι, BridgeTwoPeriodicFirstDifference.coef E w R (i, j)) =
      Real.exp (-(R * E i)) * BridgeTwoMarkedThermalToVacuum.col w i := fun i => by
    unfold BridgeTwoPeriodicFirstDifference.coef BridgeTwoMarkedThermalToVacuum.col
    dsimp only
    exact tsum_mul_left
  have houter_dom : Summable (fun i : ι =>
      Real.exp (-(R * E i)) * BridgeTwoMarkedThermalToVacuum.col w i) :=
    (hZ.mul_right K).of_nonneg_of_le
      (fun i => mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun j => hw j i))
      (fun i => mul_le_mul_of_nonneg_left (hK i) (Real.exp_pos _).le)
  have houter : Summable (fun i : ι =>
      ∑' j : ι, BridgeTwoPeriodicFirstDifference.coef E w R (i, j)) :=
    houter_dom.congr fun i => (hrow_eq i).symm
  exact (summable_prod_of_nonneg
    (f := BridgeTwoPeriodicFirstDifference.coef E w R)
    (fun p => mul_nonneg (Real.exp_pos _).le (hw p.2 p.1))).mpr ⟨hrow_summ, houter⟩

/-- Automatic `h0` summability for `coef (physExcitationEnergy S hβ E) w R` (`R ≥ 2`, `0 ≤ β`). -/
theorem sliceMul_df_summable_h0 {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    {R : ℕ} [NeZero R] (hR : 2 ≤ R) :
    Summable (BridgeTwoPeriodicFirstDifference.coef (physExcitationEnergy S hβ E)
      (sliceMulWeights S hβ f hf) (R : ℝ)) := by
  obtain ⟨B, hB⟩ := f.bounded'
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (fun _ => 1))
  exact summable_coef_of_col_le (physExcitationEnergy S hβ E) (sliceMulWeights S hβ f hf)
    (R : ℝ) (B ^ 2)
    (sliceMulWeights_nonneg S hβ f hf)
    (fun i => (physTransferOpL2_endpoint_parseval_split S hβ
      (sliceMulPhysOp S f hf (physEigenvec S hβ i.1))).1)
    (fun i => (sliceMulWeights_col_le S hβ f hf hB0 hB i).2)
    (physZth_eq_normalized_seamGauge S hβ E R hR).1

/-- Automatic `h1` / `h2` interior summability for `1 ≤ u ≤ R - 1` (`R ≥ 2`, `0 ≤ β`), proved via
AM–GM + `w j i = w i j` + `R = 2` square-summability (NO `R = 1` premise!). -/
theorem sliceMul_df_summable_interior {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    {R : ℕ} (_hR : 2 ≤ R) {u : ℝ} (hu1 : 1 ≤ u) (huR : u ≤ (R : ℝ) - 1) :
    Summable (fun p : physPosIdx S hβ × physPosIdx S hβ =>
      BridgeTwoPeriodicFirstDifference.coef (physExcitationEnergy S hβ E)
        (sliceMulWeights S hβ f hf) (R : ℝ) p *
        Real.exp (-(u * BridgeTwoPeriodicFirstDifference.omega (physExcitationEnergy S hβ E) p))) := by
  have h2_summ := sliceMul_df_summable_h0 S hβ E f hf (R := 2) le_rfl
  have h2_swap : Summable (fun p : physPosIdx S hβ × physPosIdx S hβ =>
      BridgeTwoPeriodicFirstDifference.coef (physExcitationEnergy S hβ E)
        (sliceMulWeights S hβ f hf) (2 : ℝ) p.swap) :=
    h2_summ.comp_injective Prod.swap_injective
  have hdom : Summable (fun p : physPosIdx S hβ × physPosIdx S hβ =>
      (1 / 2 : ℝ) * BridgeTwoPeriodicFirstDifference.coef (physExcitationEnergy S hβ E)
        (sliceMulWeights S hβ f hf) (2 : ℝ) p +
      (1 / 2 : ℝ) * BridgeTwoPeriodicFirstDifference.coef (physExcitationEnergy S hβ E)
        (sliceMulWeights S hβ f hf) (2 : ℝ) p.swap) :=
    (h2_summ.mul_left _).add (h2_swap.mul_left _)
  refine hdom.of_nonneg_of_le
    (fun p => mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (Real.exp_pos _).le)
    (fun p => ?_)
  -- Pointwise AM–GM bound: `e^{-(R-u)E_i} e^{-u E_j} ≤ (e^{-2 E_i} + e^{-2 E_j}) / 2`
  have hEi : 0 ≤ physExcitationEnergy S hβ E p.1 := physExcitationEnergy_nonneg S hβ E p.1
  have hEj : 0 ≤ physExcitationEnergy S hβ E p.2 := physExcitationEnergy_nonneg S hβ E p.2
  have hRu1 : 1 ≤ (R : ℝ) - u := by linarith
  have hle_i : Real.exp (-(((R : ℝ) - u) * physExcitationEnergy S hβ E p.1)) ≤
      Real.exp (-(physExcitationEnergy S hβ E p.1)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hle_j : Real.exp (-(u * physExcitationEnergy S hβ E p.2)) ≤
      Real.exp (-(physExcitationEnergy S hβ E p.2)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hamgm : Real.exp (-(physExcitationEnergy S hβ E p.1)) *
        Real.exp (-(physExcitationEnergy S hβ E p.2)) ≤
      (1 / 2 : ℝ) * Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.1)) +
      (1 / 2 : ℝ) * Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.2)) := by
    have hsq1 : Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.1)) =
        (Real.exp (-(physExcitationEnergy S hβ E p.1))) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq2 : Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.2)) =
        (Real.exp (-(physExcitationEnergy S hβ E p.2))) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq1, hsq2]
    nlinarith [sq_nonneg (Real.exp (-(physExcitationEnergy S hβ E p.1)) -
      Real.exp (-(physExcitationEnergy S hβ E p.2)))]
  have hprod_le : Real.exp (-(((R : ℝ) - u) * physExcitationEnergy S hβ E p.1)) *
        Real.exp (-(u * physExcitationEnergy S hβ E p.2)) ≤
      (1 / 2 : ℝ) * Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.1)) +
      (1 / 2 : ℝ) * Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.2)) :=
    (mul_le_mul hle_i hle_j (Real.exp_pos _).le (Real.exp_pos _).le).trans hamgm
  have hrewL : BridgeTwoPeriodicFirstDifference.coef (physExcitationEnergy S hβ E)
        (sliceMulWeights S hβ f hf) (R : ℝ) p *
      Real.exp (-(u * BridgeTwoPeriodicFirstDifference.omega (physExcitationEnergy S hβ E) p)) =
      (Real.exp (-(((R : ℝ) - u) * physExcitationEnergy S hβ E p.1)) *
        Real.exp (-(u * physExcitationEnergy S hβ E p.2))) *
        sliceMulWeights S hβ f hf p.2 p.1 := by
    unfold BridgeTwoPeriodicFirstDifference.coef BridgeTwoPeriodicFirstDifference.omega
    rw [mul_assoc, mul_comm (sliceMulWeights S hβ f hf p.2 p.1), ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 1; congr 1; ring
  have hrewR : (1 / 2 : ℝ) * BridgeTwoPeriodicFirstDifference.coef (physExcitationEnergy S hβ E)
        (sliceMulWeights S hβ f hf) (2 : ℝ) p +
      (1 / 2 : ℝ) * BridgeTwoPeriodicFirstDifference.coef (physExcitationEnergy S hβ E)
        (sliceMulWeights S hβ f hf) (2 : ℝ) p.swap =
      ((1 / 2 : ℝ) * Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.1)) +
        (1 / 2 : ℝ) * Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.2))) *
        sliceMulWeights S hβ f hf p.2 p.1 := by
    unfold BridgeTwoPeriodicFirstDifference.coef
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [sliceMulWeights_symm S hβ f hf p.1 p.2]
    ring
  rw [hrewL, hrewR]
  exact mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)

/-- **MAIN THEOREM 4 (Marked Periodic Wilson First-Difference Bound, `h0/h1/h2` discharged):**
With the finite-volume Doeblin gap `M = physExcitationGap` this improves on the trivial bound
`≤ B²` only when `t M = O(1)`, i.e. `β (|P| + |E|) = O(1)`; see
`SU2StrongCouplingMarkedFirstDifferenceAssembly` for the `N`-uniform strong-coupling rate.
Combines the actual marked H0 identity (`markedSeamCyclicKernelIntegral_div_r0_eq_perNum`),
automatic `h0/h1/h2` summability (`sliceMul_df_summable_h0`, `sliceMul_df_summable_interior`),
and `physTransferOpL2_df_firstDiff_le_bounded` with `R` and `Θ` kept distinct (`R ≥ 2`, `Θ ≥ 2`,
`1 ≤ t`, `t + s ≤ R - 1`, `0 ≤ β`, NO `R = 1` premise, NO unproved `h0`/`h1`/`h2` premises). -/
theorem markedSeam_firstDiff_le_bounded {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    {R Θ t s : ℕ} [NeZero R] [NeZero Θ] (hR : 2 ≤ R) (hΘ : 2 ≤ Θ)
    (ht : 1 ≤ t) (hts : t + s ≤ R - 1) :
    (markedSeamCyclicKernelIntegral S β f R t / E.r0 ^ R) /
        (seamGaugeProjectedCyclicKernelIntegral S β Θ / E.r0 ^ Θ) -
      (markedSeamCyclicKernelIntegral S β f R (t + s) / E.r0 ^ R) /
        (seamGaugeProjectedCyclicKernelIntegral S β Θ / E.r0 ^ Θ) ≤
      B ^ 2 * (Real.exp (-((t : ℝ) * physExcitationGap S β)) *
            (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R) +
          (1 - Real.exp (-((s : ℝ) * physExcitationGap S β))) *
            BridgeTwoMarkedThermalToVacuum.excZ (physExcitationEnergy S hβ E) (R : ℝ)
              (physZeroIdx S hβ E)) /
        (seamGaugeProjectedCyclicKernelIntegral S β Θ / E.r0 ^ Θ) := by
  have hZΘ := physZth_eq_normalized_seamGauge S hβ E Θ hΘ
  have hH0_t := markedSeamCyclicKernelIntegral_div_r0_eq_perNum S hβ E f hf ht (by omega : t ≤ R - 1)
  have hH0_ts := markedSeamCyclicKernelIntegral_div_r0_eq_perNum S hβ E f hf (by omega : 1 ≤ t + s) hts
  have h0 := sliceMul_df_summable_h0 S hβ E f hf hR
  have h1 := sliceMul_df_summable_interior S hβ E f hf hR (u := (t : ℝ))
    (by exact_mod_cast ht) (by
      have : (t : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : t ≤ R - 1)
      rwa [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one] at this)
  have h2 := sliceMul_df_summable_interior S hβ E f hf hR (u := (t : ℝ) + (s : ℝ))
    (by
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      linarith)
    (by
      have : ((t + s : ℕ) : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by exact_mod_cast hts
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one] at this
      exact this)
  have hDF := physTransferOpL2_df_firstDiff_le_bounded S hβ E
    (sliceMulWeights S hβ f hf) (sliceMulWeights_nonneg S hβ f hf)
    (fun i => (sliceMulWeights_col_le S hβ f hf hB0 hB i).2)
    hR hΘ (Nat.cast_nonneg t) (Nat.cast_nonneg s) h0 h1 h2
  have hLHS_t : BridgeTwoMarkedThermalToVacuum.perGram (physExcitationEnergy S hβ E)
        (sliceMulWeights S hβ f hf) (R : ℝ) (t : ℝ) (Θ : ℝ) =
      (markedSeamCyclicKernelIntegral S β f R t / E.r0 ^ R) /
        (seamGaugeProjectedCyclicKernelIntegral S β Θ / E.r0 ^ Θ) := by
    unfold BridgeTwoMarkedThermalToVacuum.perGram
    rw [hH0_t, hZΘ.2.1]
  have hLHS_ts : BridgeTwoMarkedThermalToVacuum.perGram (physExcitationEnergy S hβ E)
        (sliceMulWeights S hβ f hf) (R : ℝ) ((t : ℝ) + (s : ℝ)) (Θ : ℝ) =
      (markedSeamCyclicKernelIntegral S β f R (t + s) / E.r0 ^ R) /
        (seamGaugeProjectedCyclicKernelIntegral S β Θ / E.r0 ^ Θ) := by
    unfold BridgeTwoMarkedThermalToVacuum.perGram
    rw [← Nat.cast_add, hH0_ts, hZΘ.2.1]
  rwa [hLHS_t, hLHS_ts] at hDF

/-- Single-slice (`R = Θ`) physical correlator ratio corollary: the `E.r0 ^ R` factors cancel
identically, giving the direct bound on `markedSeamCyclicKernelIntegral / seamGaugeProjectedCyclicKernelIntegral`. -/
theorem markedSeam_correlator_firstDiff_le_bounded {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    {R t s : ℕ} [NeZero R] (hR : 2 ≤ R) (ht : 1 ≤ t) (hts : t + s ≤ R - 1) :
    markedSeamCyclicKernelIntegral S β f R t / seamGaugeProjectedCyclicKernelIntegral S β R -
      markedSeamCyclicKernelIntegral S β f R (t + s) / seamGaugeProjectedCyclicKernelIntegral S β R ≤
      B ^ 2 * (Real.exp (-((t : ℝ) * physExcitationGap S β)) *
            (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R) +
          (1 - Real.exp (-((s : ℝ) * physExcitationGap S β))) *
            BridgeTwoMarkedThermalToVacuum.excZ (physExcitationEnergy S hβ E) (R : ℝ)
              (physZeroIdx S hβ E)) /
        (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R) := by
  have hDF := markedSeam_firstDiff_le_bounded S hβ E f hf hB0 hB hR hR ht hts
  have hr0_ne : E.r0 ^ R ≠ 0 := (pow_pos E.r0_pos R).ne'
  rwa [div_div_div_cancel_right₀ hr0_ne, div_div_div_cancel_right₀ hr0_ne] at hDF

-- ============================================================================
-- Section 5: Concrete Bare Spatial Plaquette Instantiation (`K = 1` Uniform)
-- ============================================================================

/-- **Bare Spatial Plaquette Observable:** `U ↦ halfReTr (plaqHolonomy S U p)` (`|f U| ≤ 1`,
gauge-invariant, bare — unrenormalized, `K = 1` independent of `R, t, S`). -/
def bareSpatialPlaquetteObs (p : S.Plaq) : BoundedMeasurableObs (SpatialConfig S) where
  toFun := fun U => halfReTr (plaqHolonomy S U p)
  measurable' := measurable_halfReTr.comp (measurable_plaqHolonomy S p)
  bounded' := ⟨1, fun U => abs_le.mpr (halfReTr_mem_Icc (plaqHolonomy S U p))⟩

lemma bareSpatialPlaquetteObs_gaugeInvariant (p : S.Plaq) :
    IsGaugeInvariantObs S (bareSpatialPlaquetteObs S p) := fun g U =>
  halfReTr_plaqHolonomy_gauge_invariant S g U p

lemma bareSpatialPlaquetteObs_abs_le_one (p : S.Plaq) (U : SpatialConfig S) :
    |bareSpatialPlaquetteObs S p U| ≤ 1 :=
  abs_le.mpr (halfReTr_mem_Icc (plaqHolonomy S U p))

/-- **MAIN THEOREM 5 (Bare Spatial Plaquette Marked H0 + First-Difference Bound, `K = 1`):**
Instantiates both the exact interior marked H0 identity and the single-slice correlator
first-difference bound on the bare spatial plaquette observable `halfReTr (plaqHolonomy S U p)`
with uniform `K = 1` (independent of `R, t, S`). -/
theorem bareSpatialPlaquette_marked_H0_and_firstDiff {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (p : S.Plaq)
    {R t s : ℕ} [NeZero R] (hR : 2 ≤ R) (ht : 1 ≤ t) (hts : t + s ≤ R - 1) :
    markedSeamCyclicKernelIntegral S β (bareSpatialPlaquetteObs S p) R t / E.r0 ^ R =
      BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E)
        (sliceMulWeights S hβ (bareSpatialPlaquetteObs S p)
          (bareSpatialPlaquetteObs_gaugeInvariant S p)) (R : ℝ) (t : ℝ) ∧
    markedSeamCyclicKernelIntegral S β (bareSpatialPlaquetteObs S p) R t /
        seamGaugeProjectedCyclicKernelIntegral S β R -
      markedSeamCyclicKernelIntegral S β (bareSpatialPlaquetteObs S p) R (t + s) /
        seamGaugeProjectedCyclicKernelIntegral S β R ≤
      (Real.exp (-((t : ℝ) * physExcitationGap S β)) *
            (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R) +
          (1 - Real.exp (-((s : ℝ) * physExcitationGap S β))) *
            BridgeTwoMarkedThermalToVacuum.excZ (physExcitationEnergy S hβ E) (R : ℝ)
              (physZeroIdx S hβ E)) /
        (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R) := by
  have hH0 := markedSeamCyclicKernelIntegral_div_r0_eq_perNum S hβ E
    (bareSpatialPlaquetteObs S p) (bareSpatialPlaquetteObs_gaugeInvariant S p)
    ht (by omega : t ≤ R - 1)
  have hDF := markedSeam_correlator_firstDiff_le_bounded S hβ E
    (bareSpatialPlaquetteObs S p) (bareSpatialPlaquetteObs_gaugeInvariant S p)
    zero_le_one (bareSpatialPlaquetteObs_abs_le_one S p) hR ht hts
  simp only [one_pow, one_mul] at hDF
  exact ⟨hH0, hDF⟩

-- ============================================================================
-- Section 6: All-Links 4D Periodic Wilson Marked Integral, `R`-Slice Fubini
--            Iteration, & Direct `t = 0` Endpoint Identity (`seq 3611` S1/S2)
-- ============================================================================

/-- `R`-slice seam-gauge-projected marked product integral:
`∫ g, ∫ U : Fin R → SpatialConfig S, f (U 0) * f (U t) * ∏ k, wilsonTransferKernel S β (U k) (seamNextSlice S R g U k)`. -/
def markedSeamRSliceIntegral (β : ℝ) (f : BoundedMeasurableObs (SpatialConfig S))
    (R : ℕ) [NeZero R] (t : Fin R) : ℝ :=
  ∫ g : GaugeGroup S,
    (∫ U : Fin R → SpatialConfig S,
      f (U 0) * f (U t) * (∏ k : Fin R, wilsonTransferKernel S β (U k) (seamNextSlice S R g U k))
      ∂(periodicSliceHaar S R))
    ∂(seamGaugeHaar S)

/-- Actual all-links 4D periodic Wilson marked integral on `(Fin R → SpatialConfig S) × PeriodicTemporalConfig S R`:
`∫ (U, V), f (U 0) * f (U t) * exp (β * full4DPeriodicWilsonAction S R U V) ∂(full4DPeriodicHaar S R)`. -/
def full4DMarkedPeriodicWilsonIntegral (β : ℝ) (f : BoundedMeasurableObs (SpatialConfig S))
    (R : ℕ) [NeZero R] (t : Fin R) : ℝ :=
  ∫ p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R,
    f (p.1 0) * f (p.1 t) * Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2)
    ∂(full4DPeriodicHaar S R)

/-- **MAIN THEOREM 6A (All-Links 4D Periodic Wilson Marked Integral = `R`-Slice Seam-Gauge Integral):**
Composes `full4DPeriodic_integral_eq_seamGauge_integral` with `temporalGaugeMap` and gauge
invariance of `f` on slices `0` and `t`. Valid for EVERY `R ≥ 1` (`[NeZero R]`), `β : ℝ`, and `t : Fin R`. -/
theorem full4DMarkedPeriodicWilsonIntegral_eq_markedSeamRSliceIntegral (β : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    (R : ℕ) [NeZero R] (t : Fin R) :
    full4DMarkedPeriodicWilsonIntegral S β f R t =
      markedSeamRSliceIntegral S β f R t := by
  obtain ⟨B, hB⟩ := f.bounded'
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (fun _ => 1))
  set F : (Fin R → SpatialConfig S) × GaugeGroup S → ℝ := fun q =>
    f (q.1 0) * f (q.1 t) * Real.exp (β * seamGaugePeriodicAction S R q.2 q.1)
  have hF_meas : Measurable F :=
    ((f.measurable'.comp ((measurable_pi_apply (0 : Fin R)).comp measurable_fst)).mul
      (f.measurable'.comp ((measurable_pi_apply t).comp measurable_fst))).mul
      (measurable_exp_seamGaugePeriodicAction_pair S β R)
  have hF_int : Integrable F ((periodicSliceHaar S R).prod (seamGaugeHaar S)) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable
      (B * B * (kernelCMax S |β|) ^ R) (Eventually.of_forall fun q => ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      ← seamGaugeKernelProduct_eq_exp_action S β R q.2 q.1]
    have hprod_le : (∏ k : Fin R, wilsonTransferKernel S β (q.1 k) (seamNextSlice S R q.2 q.1 k)) ≤
        (kernelCMax S |β|) ^ R := by
      calc ∏ k : Fin R, wilsonTransferKernel S β (q.1 k) (seamNextSlice S R q.2 q.1 k)
          ≤ ∏ _k : Fin R, kernelCMax S |β| :=
            Finset.prod_le_prod
              (fun k _ => (wilsonTransferKernel_pos S β _ _).le)
              (fun k _ => (wilsonTransferKernel_bounds_abs S β _ _).2)
        _ = (kernelCMax S |β|) ^ R := by simp
    have hprod_nn : 0 ≤ ∏ k : Fin R, wilsonTransferKernel S β (q.1 k) (seamNextSlice S R q.2 q.1 k) :=
      Finset.prod_nonneg fun k _ => (wilsonTransferKernel_pos S β _ _).le
    have hf2 : |f (q.1 0)| * |f (q.1 t)| ≤ B * B :=
      mul_le_mul (hB _) (hB _) (abs_nonneg _) hB0
    exact mul_le_mul hf2 hprod_le hprod_nn (mul_nonneg hB0 hB0)
  have hrew : ∀ p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R,
      f (p.1 0) * f (p.1 t) * Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2) =
        F (temporalGaugeMap S R p) := by
    intro p
    dsimp only [F, temporalGaugeMap]
    rw [full4DPeriodicWilsonAction_eq_seamGaugePeriodicAction]
    have h0 : gaugeFixedSpatial S R p.2 p.1 0 = p.1 0 := gaugeFixedSpatial_zero S R p.2 p.1
    have ht : f (gaugeFixedSpatial S R p.2 p.1 t) = f (p.1 t) := by
      unfold gaugeFixedSpatial
      exact hf (sliceGaugePrefix S R p.2 t) (p.1 t)
    rw [h0, ht]
  unfold full4DMarkedPeriodicWilsonIntegral markedSeamRSliceIntegral
  simp_rw [hrew]
  rw [full4DPeriodic_integral_eq_seamGauge_integral S R F hF_int]
  refine integral_congr_ae (Eventually.of_forall fun g => integral_congr_ae (Eventually.of_forall fun U => ?_))
  dsimp only [F]
  rw [seamGaugeKernelProduct_eq_exp_action S β R g U]

/-- Helper: splitting `Fin (a + b) → SpatialConfig S` into `(Fin a → SpatialConfig S) × (Fin b → SpatialConfig S)`
preserves the product Haar measure `periodicSliceHaar`. -/
private lemma measurePreserving_finAddSplit (a b : ℕ) :
    MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) => SpatialConfig S) finSumFinEquiv).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => SpatialConfig S)))
      (periodicSliceHaar S (a + b))
      ((periodicSliceHaar S a).prod (periodicSliceHaar S b)) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) => SpatialConfig S) finSumFinEquiv).symm
      (Measure.pi fun _ : Fin (a + b) => sliceHaar S)
      (Measure.pi fun _ : Fin a ⊕ Fin b => sliceHaar S) :=
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (a + b) => sliceHaar S) finSumFinEquiv).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => SpatialConfig S))
      (Measure.pi fun _ : Fin a ⊕ Fin b => sliceHaar S)
      ((Measure.pi fun _ : Fin a => sliceHaar S).prod (Measure.pi fun _ : Fin b => sliceHaar S)) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => sliceHaar S)
  exact h2.comp h1

/-- **MAIN THEOREM 6B (`R`-Slice Marked Product Integral = `markedSeamCyclicKernelIntegral`, `1 ≤ t ≤ R - 1`):**
Splits `Fin R` at `t` into two legs of lengths `t = t₁ + 1` and `R - t = t₂ + 1`, applies Fubini
and `pathIntegral_chain_eq_iterKernel` on both legs, closing S1 (`seq 3611`). -/
theorem markedSeamRSliceIntegral_eq_markedSeamCyclicKernelIntegral (β : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig S)) {R t : ℕ} [NeZero R]
    (ht : 1 ≤ t) (htR : t ≤ R - 1) :
    markedSeamRSliceIntegral S β f R ⟨t, by omega⟩ =
      markedSeamCyclicKernelIntegral S β f R t := by
  obtain ⟨B, hB⟩ := f.bounded'
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (fun _ => 1))
  set t₁ : ℕ := t - 1
  set t₂ : ℕ := R - t - 1
  have hR_eq : (t₁ + 1) + (t₂ + 1) = R := by omega
  have ht_eq : t₁ + 1 = t := by omega
  have hRt_eq : t₂ + 1 = R - t := by omega
  rw [markedSeamCyclicKernelIntegral_eq_gauge_integral S β f ht htR]
  unfold markedSeamRSliceIntegral
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  -- Reindex `Fin R` as `Fin ((t₁ + 1) + (t₂ + 1))`, then split into `(U₀, W₁)` and `(U_t, W₂)`
  let eCast : Fin ((t₁ + 1) + (t₂ + 1)) ≃ Fin R := finCongr hR_eq
  let eR : (Fin R → SpatialConfig S) ≃ᵐ
      ((SpatialConfig S × (Fin t₁ → SpatialConfig S)) ×
        (SpatialConfig S × (Fin t₂ → SpatialConfig S))) :=
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin R => SpatialConfig S) eCast).symm.trans
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin ((t₁ + 1) + (t₂ + 1)) => SpatialConfig S)
        finSumFinEquiv).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (t₁ + 1) ⊕ Fin (t₂ + 1) => SpatialConfig S)))).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₁ + 1) => SpatialConfig S) 0).prodCongr
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 1) => SpatialConfig S) 0))
  have heR_mp : MeasurePreserving eR (periodicSliceHaar S R)
      (((sliceHaar S).prod (pathHaar S t₁)).prod ((sliceHaar S).prod (pathHaar S t₂))) := by
    have hmp_cast : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin R => SpatialConfig S) eCast).symm
        (periodicSliceHaar S R) (periodicSliceHaar S ((t₁ + 1) + (t₂ + 1))) :=
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin R => sliceHaar S) eCast).symm
    have hmp_split := measurePreserving_finAddSplit S (t₁ + 1) (t₂ + 1)
    have hmp_p1 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₁ + 1) => SpatialConfig S) 0)
        (periodicSliceHaar S (t₁ + 1)) ((sliceHaar S).prod (pathHaar S t₁)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (t₁ + 1) => sliceHaar S) 0
    have hmp_p2 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 1) => SpatialConfig S) 0)
        (periodicSliceHaar S (t₂ + 1)) ((sliceHaar S).prod (pathHaar S t₂)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (t₂ + 1) => sliceHaar S) 0
    exact (hmp_p1.prod hmp_p2).comp (hmp_split.comp hmp_cast)
  -- Explicit formula for `eR.symm ((U₀, W₁), (U_t, W₂))` at every index `k : Fin R`
  let mkU : (SpatialConfig S × (Fin t₁ → SpatialConfig S)) ×
      (SpatialConfig S × (Fin t₂ → SpatialConfig S)) → (Fin R → SpatialConfig S) := eR.symm
  have hmkU_inl : ∀ (p : (SpatialConfig S × (Fin t₁ → SpatialConfig S)) ×
      (SpatialConfig S × (Fin t₂ → SpatialConfig S))) (i : Fin (t₁ + 1)),
      mkU p (eCast (finSumFinEquiv (Sum.inl i))) =
        Fin.cons (α := fun _ => SpatialConfig S) p.1.1 p.1.2 i := by
    intro p i
    change (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eCast)
      ((MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) finSumFinEquiv)
        ((MeasurableEquiv.sumPiEquivProdPi _).symm
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₁ + 1) => SpatialConfig S) 0).symm p.1,
           (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 1) => SpatialConfig S) 0).symm p.2)))
      (eCast (finSumFinEquiv (Sum.inl i))) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₁ + 1) => SpatialConfig S) 0).symm p.1) i = _
    rw [piFinSuccAbove_zero_symm_eq_cons]
  have hmkU_inr : ∀ (p : (SpatialConfig S × (Fin t₁ → SpatialConfig S)) ×
      (SpatialConfig S × (Fin t₂ → SpatialConfig S))) (j : Fin (t₂ + 1)),
      mkU p (eCast (finSumFinEquiv (Sum.inr j))) =
        Fin.cons (α := fun _ => SpatialConfig S) p.2.1 p.2.2 j := by
    intro p j
    change (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eCast)
      ((MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) finSumFinEquiv)
        ((MeasurableEquiv.sumPiEquivProdPi _).symm
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₁ + 1) => SpatialConfig S) 0).symm p.1,
           (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 1) => SpatialConfig S) 0).symm p.2)))
      (eCast (finSumFinEquiv (Sum.inr j))) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 1) => SpatialConfig S) 0).symm p.2) j = _
    rw [piFinSuccAbove_zero_symm_eq_cons]
  have he_inl : ∀ i : Fin (t₁ + 1), (eCast (finSumFinEquiv (Sum.inl i))).val = i.val := fun i => by
    simp [eCast]
  have he_inr : ∀ j : Fin (t₂ + 1), (eCast (finSumFinEquiv (Sum.inr j))).val = (t₁ + 1) + j.val := fun j => by
    simp [eCast]
  have hidx0 : eCast (finSumFinEquiv (Sum.inl (0 : Fin (t₁ + 1)))) = (0 : Fin R) := by
    ext; rw [he_inl]; simp
  have hidxt : eCast (finSumFinEquiv (Sum.inr (0 : Fin (t₂ + 1)))) = ⟨t, by omega⟩ := by
    ext; rw [he_inr]; simp [ht_eq]
  -- Pointwise factorization of the `Fin R` kernel product along the two legs
  have hwt : ∀ p : (SpatialConfig S × (Fin t₁ → SpatialConfig S)) ×
      (SpatialConfig S × (Fin t₂ → SpatialConfig S)),
      f (mkU p 0) * f (mkU p ⟨t, by omega⟩) *
        (∏ k : Fin R, wilsonTransferKernel S β (mkU p k) (seamNextSlice S R g (mkU p) k)) =
      (f p.1.1 * (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) p.1.1 p.1.2) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) p.1.1 p.1.2 (Fin.last t₁)) p.2.1)) *
      (f p.2.1 * (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) p.2.1 p.2.2) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) p.2.1 p.2.2 (Fin.last t₂))
            (gaugeAct S g p.1.1))) := by
    intro p
    have hf0 : mkU p 0 = p.1.1 := by rw [← hidx0, hmkU_inl]; rfl
    have hft : mkU p ⟨t, by omega⟩ = p.2.1 := by rw [← hidxt, hmkU_inr]; rfl
    rw [hf0, hft]
    have hprod_sum : (∏ k : Fin R, wilsonTransferKernel S β (mkU p k) (seamNextSlice S R g (mkU p) k)) =
        (∏ i : Fin (t₁ + 1), wilsonTransferKernel S β
          (mkU p (eCast (finSumFinEquiv (Sum.inl i))))
          (seamNextSlice S R g (mkU p) (eCast (finSumFinEquiv (Sum.inl i))))) *
        (∏ j : Fin (t₂ + 1), wilsonTransferKernel S β
          (mkU p (eCast (finSumFinEquiv (Sum.inr j))))
          (seamNextSlice S R g (mkU p) (eCast (finSumFinEquiv (Sum.inr j))))) := by
      let eIdx : Fin (t₁ + 1) ⊕ Fin (t₂ + 1) ≃ Fin R := finSumFinEquiv.trans eCast
      rw [← Fintype.prod_equiv eIdx _ _ (fun _ => rfl), Fintype.prod_sum_type]
      rfl
    have h1val : (1 : Fin R).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < R)
    have hleg1 : (∏ i : Fin (t₁ + 1), wilsonTransferKernel S β
          (mkU p (eCast (finSumFinEquiv (Sum.inl i))))
          (seamNextSlice S R g (mkU p) (eCast (finSumFinEquiv (Sum.inl i))))) =
        openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) p.1.1 p.1.2) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) p.1.1 p.1.2 (Fin.last t₁)) p.2.1 := by
      rw [Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) ?_ ?_
      · unfold openPathWeight
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hmkU_inl p i.castSucc]
        have hne : eCast (finSumFinEquiv (Sum.inl i.castSucc)) + 1 ≠ (0 : Fin R) := by
          intro h
          have hv := congrArg Fin.val h
          rw [Fin.val_add, he_inl, h1val, Fin.val_zero, Fin.val_castSucc,
            Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hnext : eCast (finSumFinEquiv (Sum.inl i.castSucc)) + 1 =
            eCast (finSumFinEquiv (Sum.inl i.succ)) := by
          ext
          rw [Fin.val_add, he_inl, he_inl, h1val, Fin.val_castSucc, Fin.val_succ,
            Nat.mod_eq_of_lt (by omega)]
        unfold seamNextSlice
        rw [if_neg hne, hnext, hmkU_inl p i.succ]
      · rw [hmkU_inl p (Fin.last t₁)]
        have hne : eCast (finSumFinEquiv (Sum.inl (Fin.last t₁))) + 1 ≠ (0 : Fin R) := by
          intro h
          have hv := congrArg Fin.val h
          rw [Fin.val_add, he_inl, h1val, Fin.val_zero, Fin.val_last,
            Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hnext : eCast (finSumFinEquiv (Sum.inl (Fin.last t₁))) + 1 =
            eCast (finSumFinEquiv (Sum.inr (0 : Fin (t₂ + 1)))) := by
          ext
          rw [Fin.val_add, he_inl, he_inr, h1val, Fin.val_last, Fin.val_zero,
            Nat.mod_eq_of_lt (by omega)]
        unfold seamNextSlice
        rw [if_neg hne, hnext, hmkU_inr p 0]; rfl
    have hleg2 : (∏ j : Fin (t₂ + 1), wilsonTransferKernel S β
          (mkU p (eCast (finSumFinEquiv (Sum.inr j))))
          (seamNextSlice S R g (mkU p) (eCast (finSumFinEquiv (Sum.inr j))))) =
        openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) p.2.1 p.2.2) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) p.2.1 p.2.2 (Fin.last t₂))
            (gaugeAct S g p.1.1) := by
      rw [Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) ?_ ?_
      · unfold openPathWeight
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hmkU_inr p j.castSucc]
        have hne : eCast (finSumFinEquiv (Sum.inr j.castSucc)) + 1 ≠ (0 : Fin R) := by
          intro h
          have hv := congrArg Fin.val h
          rw [Fin.val_add, he_inr, h1val, Fin.val_zero, Fin.val_castSucc,
            Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hnext : eCast (finSumFinEquiv (Sum.inr j.castSucc)) + 1 =
            eCast (finSumFinEquiv (Sum.inr j.succ)) := by
          ext
          rw [Fin.val_add, he_inr, he_inr, h1val, Fin.val_castSucc, Fin.val_succ,
            Nat.mod_eq_of_lt (by omega)]; omega
        unfold seamNextSlice
        rw [if_neg hne, hnext, hmkU_inr p j.succ]
      · rw [hmkU_inr p (Fin.last t₂)]
        have hwrap : eCast (finSumFinEquiv (Sum.inr (Fin.last t₂))) + 1 = (0 : Fin R) := by
          ext
          rw [Fin.val_add, he_inr, h1val, Fin.val_zero, Fin.val_last]
          have hsum : t₁ + 1 + t₂ + 1 = R := by omega
          rw [hsum, Nat.mod_self]
        unfold seamNextSlice
        rw [if_pos hwrap, hf0]
    rw [hprod_sum, hleg1, hleg2]
    ring
  -- Transport the `Fin R` integral along `heR_mp.symm` and apply Fubini + `pathIntegral_chain_eq_iterKernel`
  set G : (Fin R → SpatialConfig S) → ℝ := fun U =>
    f (U 0) * f (U ⟨t, by omega⟩) *
      (∏ k : Fin R, wilsonTransferKernel S β (U k) (seamNextSlice S R g U k))
  have hmap : ∫ U : Fin R → SpatialConfig S, G U ∂(periodicSliceHaar S R) =
      ∫ p : (SpatialConfig S × (Fin t₁ → SpatialConfig S)) ×
            (SpatialConfig S × (Fin t₂ → SpatialConfig S)),
        G (mkU p)
        ∂(((sliceHaar S).prod (pathHaar S t₁)).prod ((sliceHaar S).prod (pathHaar S t₂))) :=
    (heR_mp.symm.integral_comp' (g := G)).symm
  dsimp only
  change ∫ U : Fin R → SpatialConfig S, G U ∂(periodicSliceHaar S R) = _
  rw [hmap]
  dsimp only [G]
  simp_rw [hwt]
  -- Integrability of the split integrand for Fubini
  have hint_prod : Integrable (fun p : (SpatialConfig S × (Fin t₁ → SpatialConfig S)) ×
      (SpatialConfig S × (Fin t₂ → SpatialConfig S)) =>
      (f p.1.1 * (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) p.1.1 p.1.2) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) p.1.1 p.1.2 (Fin.last t₁)) p.2.1)) *
      (f p.2.1 * (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) p.2.1 p.2.2) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) p.2.1 p.2.2 (Fin.last t₂))
            (gaugeAct S g p.1.1))))
      (((sliceHaar S).prod (pathHaar S t₁)).prod ((sliceHaar S).prod (pathHaar S t₂))) := by
    have hG_meas : Measurable (fun p => G (mkU p)) := by
      have hmG : Measurable G :=
        ((f.measurable'.comp (measurable_pi_apply 0)).mul
          (f.measurable'.comp (measurable_pi_apply (⟨t, by omega⟩ : Fin R)))).mul
          (Finset.measurable_prod Finset.univ fun k _ => by
            unfold seamNextSlice
            split_ifs
            · exact measurable_wilsonTransferKernel_comp S β (measurable_pi_apply k)
                ((measurable_gaugeAct S g).comp (measurable_pi_apply 0))
            · exact measurable_wilsonTransferKernel_comp S β (measurable_pi_apply k)
                (measurable_pi_apply (k + 1)))
      exact hmG.comp eR.symm.measurable
    have hm' : Measurable (fun p : (SpatialConfig S × (Fin t₁ → SpatialConfig S)) ×
        (SpatialConfig S × (Fin t₂ → SpatialConfig S)) =>
        (f p.1.1 * (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) p.1.1 p.1.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) p.1.1 p.1.2 (Fin.last t₁)) p.2.1)) *
        (f p.2.1 * (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) p.2.1 p.2.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) p.2.1 p.2.2 (Fin.last t₂))
              (gaugeAct S g p.1.1)))) := by
      have heq : (fun p => G (mkU p)) = _ := funext hwt
      rwa [← heq]
    refine Integrable.of_bound hm'.aestronglyMeasurable
      (B * B * (kernelCMax S |β|) ^ R) (Eventually.of_forall fun p => ?_)
    rw [← hwt p]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod]
    have hprod_le : (∏ k : Fin R, |wilsonTransferKernel S β (mkU p k) (seamNextSlice S R g (mkU p) k)|) ≤
        (kernelCMax S |β|) ^ R := by
      calc ∏ k : Fin R, |wilsonTransferKernel S β (mkU p k) (seamNextSlice S R g (mkU p) k)|
          ≤ ∏ _k : Fin R, kernelCMax S |β| :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => by
              rw [abs_of_pos (wilsonTransferKernel_pos S β _ _)]
              exact (wilsonTransferKernel_bounds_abs S β _ _).2
        _ = (kernelCMax S |β|) ^ R := by simp
    exact mul_le_mul (mul_le_mul (hB _) (hB _) (abs_nonneg _) hB0) hprod_le
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg hB0 hB0)
  rw [integral_prod _ hint_prod]
  have houter_int := hint_prod.integral_prod_left
  rw [integral_prod _ houter_int]
  refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
  -- Inner `W₁` integral on `(U_t, W₂)` product
  have hinner_prod : ∀ W₁ : Fin t₁ → SpatialConfig S,
      Integrable (fun q : SpatialConfig S × (Fin t₂ → SpatialConfig S) =>
        (f U₀ * (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁ (Fin.last t₁)) q.1)) *
        (f q.1 * (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2 (Fin.last t₂))
              (gaugeAct S g U₀))))
        ((sliceHaar S).prod (pathHaar S t₂)) := by
    intro W₁
    have hcons1 : Measurable (fun q : SpatialConfig S × (Fin t₂ → SpatialConfig S) =>
        Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2) := by
      have heq : (fun q : SpatialConfig S × (Fin t₂ → SpatialConfig S) =>
          Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2) =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 1) => SpatialConfig S) 0).symm := by
        funext q; exact (piFinSuccAbove_zero_symm_eq_cons q).symm
      rw [heq]; exact (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable
    have hm : Measurable (fun q : SpatialConfig S × (Fin t₂ → SpatialConfig S) =>
        (f U₀ * (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁ (Fin.last t₁)) q.1)) *
        (f q.1 * (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2 (Fin.last t₂))
              (gaugeAct S g U₀)))) := by
      refine (measurable_const.mul (measurable_const.mul
        (measurable_wilsonTransferKernel_comp S β measurable_const measurable_fst))).mul ?_
      refine (f.measurable'.comp measurable_fst).mul ?_
      refine (Finset.measurable_prod Finset.univ fun i _ =>
        measurable_wilsonTransferKernel_comp S β
          ((measurable_pi_apply i.castSucc).comp hcons1)
          ((measurable_pi_apply i.succ).comp hcons1)).mul ?_
      exact measurable_wilsonTransferKernel_comp S β
        ((measurable_pi_apply (Fin.last t₂)).comp hcons1) measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable
      (B * B * (kernelCMax S |β|) ^ R) (Eventually.of_forall fun q => ?_)
    rw [← hwt ((U₀, W₁), q)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod]
    have hprod_le : (∏ k : Fin R, |wilsonTransferKernel S β (mkU ((U₀, W₁), q) k)
          (seamNextSlice S R g (mkU ((U₀, W₁), q)) k)|) ≤ (kernelCMax S |β|) ^ R := by
      calc ∏ k : Fin R, |wilsonTransferKernel S β _ _|
          ≤ ∏ _k : Fin R, kernelCMax S |β| :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => by
              rw [abs_of_pos (wilsonTransferKernel_pos S β _ _)]
              exact (wilsonTransferKernel_bounds_abs S β _ _).2
        _ = (kernelCMax S |β|) ^ R := by simp
    exact mul_le_mul (mul_le_mul (hB _) (hB _) (abs_nonneg _) hB0) hprod_le
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg hB0 hB0)
  have hstep1 : ∀ W₁ : Fin t₁ → SpatialConfig S,
      (∫ q : SpatialConfig S × (Fin t₂ → SpatialConfig S),
        (f U₀ * (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁ (Fin.last t₁)) q.1)) *
        (f q.1 * (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2 (Fin.last t₂))
              (gaugeAct S g U₀)))
        ∂((sliceHaar S).prod (pathHaar S t₂))) =
      ∫ U_t : SpatialConfig S,
        (f U₀ * (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁ (Fin.last t₁)) U_t)) *
        (f U_t * iterKernel S β (R - t) U_t (gaugeAct S g U₀))
        ∂(sliceHaar S) := by
    intro W₁
    rw [integral_prod _ (hinner_prod W₁)]
    refine integral_congr_ae (Eventually.of_forall fun U_t => ?_)
    have hconst_out : (∫ W₂ : Fin t₂ → SpatialConfig S,
        (f U₀ * (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁ (Fin.last t₁)) U_t)) *
        (f U_t * (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) U_t W₂) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U_t W₂ (Fin.last t₂))
              (gaugeAct S g U₀)))
        ∂(pathHaar S t₂)) =
        (f U₀ * (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁ (Fin.last t₁)) U_t)) *
        (f U_t * ∫ W₂ : Fin t₂ → SpatialConfig S,
            openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) U_t W₂) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U_t W₂ (Fin.last t₂))
              (gaugeAct S g U₀)
            ∂(pathHaar S t₂)) := by
      rw [← integral_const_mul, ← integral_const_mul]
    dsimp only
    rw [hconst_out, pathIntegral_chain_eq_iterKernel S β t₂ U_t (gaugeAct S g U₀), hRt_eq]
  dsimp only
  rw [integral_congr_ae (Eventually.of_forall hstep1)]
  -- Swap `W₁` and `U_t`, then integrate out `W₁` via `pathIntegral_chain_eq_iterKernel`
  have hswap_W1_Ut : Integrable (fun q : (Fin t₁ → SpatialConfig S) × SpatialConfig S =>
      (f U₀ * (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₀ q.1) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) U₀ q.1 (Fin.last t₁)) q.2)) *
      (f q.2 * iterKernel S β (R - t) q.2 (gaugeAct S g U₀)))
      ((pathHaar S t₁).prod (sliceHaar S)) := by
    have hcons0 : Measurable (fun W₁ : Fin t₁ → SpatialConfig S =>
        Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁) := by
      have heq : (fun W₁ : Fin t₁ → SpatialConfig S =>
          Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁) =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₁ + 1) => SpatialConfig S) 0).symm ∘
            fun W₁ => (U₀, W₁) := by
        funext W₁; exact (piFinSuccAbove_zero_symm_eq_cons (U₀, W₁)).symm
      rw [heq]
      exact (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable.comp
        (measurable_const.prodMk measurable_id)
    have hm : Measurable (fun q : (Fin t₁ → SpatialConfig S) × SpatialConfig S =>
        (f U₀ * (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₀ q.1) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U₀ q.1 (Fin.last t₁)) q.2)) *
        (f q.2 * iterKernel S β (R - t) q.2 (gaugeAct S g U₀))) := by
      refine (measurable_const.mul ((Finset.measurable_prod Finset.univ fun i _ =>
        measurable_wilsonTransferKernel_comp S β
          ((measurable_pi_apply i.castSucc).comp (hcons0.comp measurable_fst))
          ((measurable_pi_apply i.succ).comp (hcons0.comp measurable_fst))).mul
        (measurable_wilsonTransferKernel_comp S β
          ((measurable_pi_apply (Fin.last t₁)).comp (hcons0.comp measurable_fst))
          measurable_snd))).mul ?_
      exact (f.measurable'.comp measurable_snd).mul
        ((iterKernel_bounds_and_meas S β (R - t) (by omega)).1.comp
          (measurable_snd.prodMk measurable_const))
    refine Integrable.of_bound hm.aestronglyMeasurable
      (B * (kernelCMax S |β|) ^ t * (B * (kernelCMax S |β|) ^ (R - t)))
      (Eventually.of_forall fun q => ?_)
    have h2 := (iterKernel_bounds_and_meas S β (R - t) (by omega)).2 q.2 (gaugeAct S g U₀)
    have h2p := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) (R - t)) h2.1
    have hK_last := wilsonTransferKernel_bounds_abs S β
      (Fin.cons (α := fun _ => SpatialConfig S) U₀ q.1 (Fin.last t₁)) q.2
    have hK_last_p := wilsonTransferKernel_pos S β
      (Fin.cons (α := fun _ => SpatialConfig S) U₀ q.1 (Fin.last t₁)) q.2
    have hopen_nn : 0 ≤ openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₀ q.1) :=
      Finset.prod_nonneg fun i _ => (wilsonTransferKernel_pos S β _ _).le
    have hopen_le : openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₀ q.1) ≤
        (kernelCMax S |β|) ^ t₁ := by
      unfold openPathWeight
      calc ∏ i : Fin t₁, wilsonTransferKernel S β _ _
          ≤ ∏ _i : Fin t₁, kernelCMax S |β| :=
            Finset.prod_le_prod (fun _ _ => (wilsonTransferKernel_pos S β _ _).le)
              fun _ _ => (wilsonTransferKernel_bounds_abs S β _ _).2
        _ = (kernelCMax S |β|) ^ t₁ := by simp
    have hleg1_le : openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₀ q.1) *
        wilsonTransferKernel S β (Fin.cons (α := fun _ => SpatialConfig S) U₀ q.1 (Fin.last t₁)) q.2 ≤
        (kernelCMax S |β|) ^ t := by
      rw [← ht_eq, pow_succ]
      exact mul_le_mul hopen_le hK_last.2 hK_last_p.le (pow_nonneg (kernelCMax_pos S |β|).le t₁)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hopen_nn, abs_of_pos hK_last_p, abs_of_pos h2p]
    exact mul_le_mul
      (mul_le_mul (hB U₀) hleg1_le (mul_nonneg hopen_nn hK_last_p.le) hB0)
      (mul_le_mul (hB q.2) h2.2 h2p.le hB0)
      (mul_nonneg (abs_nonneg _) h2p.le)
      (mul_nonneg hB0 (pow_nonneg (kernelCMax_pos S |β|).le t))
  rw [integral_integral_swap hswap_W1_Ut]
  refine integral_congr_ae (Eventually.of_forall fun U_t => ?_)
  have hpull : (∫ W₁ : Fin t₁ → SpatialConfig S,
      (f U₀ * (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁ (Fin.last t₁)) U_t)) *
      (f U_t * iterKernel S β (R - t) U_t (gaugeAct S g U₀))
      ∂(pathHaar S t₁)) =
      f U₀ * (∫ W₁ : Fin t₁ → SpatialConfig S,
          openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁ (Fin.last t₁)) U_t
          ∂(pathHaar S t₁)) *
        f U_t * iterKernel S β (R - t) U_t (gaugeAct S g U₀) := by
    have hrew : (fun W₁ : Fin t₁ → SpatialConfig S =>
        (f U₀ * (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁ (Fin.last t₁)) U_t)) *
        (f U_t * iterKernel S β (R - t) U_t (gaugeAct S g U₀))) =
        fun W₁ => (f U₀ * f U_t * iterKernel S β (R - t) U_t (gaugeAct S g U₀)) *
          (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁ (Fin.last t₁)) U_t) := by
      funext W₁; ring
    rw [hrew, integral_const_mul]; ring
  dsimp only
  rw [hpull, pathIntegral_chain_eq_iterKernel S β t₁ U₀ U_t, ht_eq]

/-- **MAIN THEOREM 6C (All-Links 4D Periodic Wilson Marked H0 Identity & `t ≥ 1` First-Difference Bound):**
Directly connects the actual all-links 4D periodic Wilson marked integral
`full4DMarkedPeriodicWilsonIntegral S β f R ⟨t, _⟩` to `perNum (physExcitationEnergy S hβ E) w R t`
and proves the `t ≥ 1` correlator first-difference bound (explicitly noting `t ≥ 1` only; at `t = 0`
the nonnegative kernel endpoint correction contributes). -/
theorem full4DMarkedPeriodicWilsonIntegral_div_r0_eq_perNum {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {R t : ℕ} [NeZero R] (ht : 1 ≤ t) (htR : t ≤ R - 1) :
    full4DMarkedPeriodicWilsonIntegral S β f R ⟨t, by omega⟩ / E.r0 ^ R =
      BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E)
        (sliceMulWeights S hβ f hf) (R : ℝ) (t : ℝ) := by
  rw [full4DMarkedPeriodicWilsonIntegral_eq_markedSeamRSliceIntegral S β f hf R ⟨t, by omega⟩,
    markedSeamRSliceIntegral_eq_markedSeamCyclicKernelIntegral S β f ht htR]
  exact markedSeamCyclicKernelIntegral_div_r0_eq_perNum S hβ E f hf ht htR

/-- All-links 4D periodic Wilson correlator first-difference bound (`1 ≤ t`, `t + s ≤ R - 1`,
`R ≥ 2`, `0 ≤ β`, `t ≥ 1` only). -/
theorem full4DMarkedPeriodicWilson_firstDiff_le_bounded {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    {R t s : ℕ} [NeZero R] (hR : 2 ≤ R) (ht : 1 ≤ t) (hts : t + s ≤ R - 1) :
    full4DMarkedPeriodicWilsonIntegral S β f R ⟨t, by omega⟩ /
        full4DPeriodicWilsonPartition S β R -
      full4DMarkedPeriodicWilsonIntegral S β f R ⟨t + s, by omega⟩ /
        full4DPeriodicWilsonPartition S β R ≤
      B ^ 2 * (Real.exp (-((t : ℝ) * physExcitationGap S β)) *
            (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R) +
          (1 - Real.exp (-((s : ℝ) * physExcitationGap S β))) *
            BridgeTwoMarkedThermalToVacuum.excZ (physExcitationEnergy S hβ E) (R : ℝ)
              (physZeroIdx S hβ E)) /
        (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R) := by
  rw [full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral,
    full4DMarkedPeriodicWilsonIntegral_eq_markedSeamRSliceIntegral S β f hf R ⟨t, by omega⟩,
    full4DMarkedPeriodicWilsonIntegral_eq_markedSeamRSliceIntegral S β f hf R ⟨t + s, by omega⟩,
    markedSeamRSliceIntegral_eq_markedSeamCyclicKernelIntegral S β f ht (by omega : t ≤ R - 1),
    markedSeamRSliceIntegral_eq_markedSeamCyclicKernelIntegral S β f (by omega : 1 ≤ t + s) hts]
  exact markedSeam_correlator_firstDiff_le_bounded S hβ E f hf hB0 hB hR ht hts

/-- **MAIN THEOREM 6D (Direct `t = 0` `R`-Slice and All-Links Endpoint Integral Identity, `R ≥ 2`):**
Proves `full4DMarkedPeriodicWilsonIntegral S β f R 0 = markedSeamRSliceIntegral S β f R 0 = markedSeamEndpointKernelIntegral S β f R`
(making the direct `t = 0` endpoint form kernel-checked, not written-only). -/
theorem markedSeamRSliceIntegral_zero_eq_endpoint (β : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig S)) (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    markedSeamRSliceIntegral S β f R 0 = markedSeamEndpointKernelIntegral S β f R := by
  obtain ⟨B, hB⟩ := f.bounded'
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (fun _ => 1))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne R)
  have hk1 : 1 ≤ k := by omega
  -- Step 1: reduce `markedSeamRSliceIntegral ... 0` to `∫ g, ∫ U₀, (f U₀)^2 * iterKernel (k+1) U₀ (g·U₀)`
  have hstep1 : markedSeamRSliceIntegral S β f (k + 1) 0 =
      ∫ g : GaugeGroup S,
        (∫ U₀ : SpatialConfig S, (f U₀) ^ 2 * iterKernel S β (k + 1) U₀ (gaugeAct S g U₀)
          ∂(sliceHaar S))
        ∂(gaugeHaar S) := by
    unfold markedSeamRSliceIntegral
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    have hsplit : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => SpatialConfig S) 0)
        (periodicSliceHaar S (k + 1)) ((sliceHaar S).prod (pathHaar S k)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => sliceHaar S) 0
    have hwt : ∀ (U₀ : SpatialConfig S) (W : Fin k → SpatialConfig S),
        f (Fin.cons (α := fun _ => SpatialConfig S) U₀ W 0) *
          f (Fin.cons (α := fun _ => SpatialConfig S) U₀ W 0) *
          (∏ t : Fin (k + 1),
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U₀ W t)
              (seamNextSlice S (k + 1) g (Fin.cons (α := fun _ => SpatialConfig S) U₀ W) t)) =
        (f U₀) ^ 2 * (openPathWeight S β k (Fin.cons (α := fun _ => SpatialConfig S) U₀ W) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) U₀ W (Fin.last k))
            (gaugeAct S g U₀)) := by
      intro U₀ W
      rw [show Fin.cons (α := fun _ => SpatialConfig S) U₀ W 0 = U₀ from rfl, ← sq]
      congr 1
      rw [Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) ?_ ?_
      · unfold openPathWeight
        refine Finset.prod_congr rfl fun t _ => ?_
        have h1val : (1 : Fin (k + 1)).val = 1 % (k + 1) := Fin.val_one' (k + 1)
        have hne : t.castSucc + 1 ≠ (0 : Fin (k + 1)) := by
          intro h
          have hv := congrArg Fin.val h
          rw [Fin.val_add, Fin.val_castSucc, h1val, Fin.val_zero,
            Nat.mod_eq_of_lt (by omega : 1 < k + 1), Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hsucc : t.castSucc + 1 = t.succ := by
          ext
          rw [Fin.val_add, Fin.val_castSucc, h1val, Fin.val_succ,
            Nat.mod_eq_of_lt (by omega : 1 < k + 1), Nat.mod_eq_of_lt (by omega)]
        unfold seamNextSlice
        rw [if_neg hne, hsucc]
      · have hwrap : Fin.last k + 1 = (0 : Fin (k + 1)) := by
          ext
          rw [Fin.val_add, Fin.val_last, Fin.val_one', Fin.val_zero,
            Nat.mod_eq_of_lt (by omega : 1 < k + 1), Nat.mod_self]
        unfold seamNextSlice
        rw [if_pos hwrap]; rfl
    have hcons : Measurable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
        Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) := by
      have heq : (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
          Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => SpatialConfig S) 0).symm := by
        funext p; exact (piFinSuccAbove_zero_symm_eq_cons p).symm
      rw [heq]; exact (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable
    have hint : Integrable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
        f (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 0) *
          f (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 0) *
          (∏ t : Fin (k + 1),
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 t)
              (seamNextSlice S (k + 1) g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) t)))
        ((sliceHaar S).prod (pathHaar S k)) := by
      have hm : Measurable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
          f (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 0) *
            f (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 0) *
            (∏ t : Fin (k + 1),
              wilsonTransferKernel S β
                (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 t)
                (seamNextSlice S (k + 1) g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) t))) :=
        ((f.measurable'.comp ((measurable_pi_apply 0).comp hcons)).mul
          (f.measurable'.comp ((measurable_pi_apply 0).comp hcons))).mul
          (Finset.measurable_prod Finset.univ fun t _ => by
            unfold seamNextSlice
            split_ifs
            · exact measurable_wilsonTransferKernel_comp S β
                ((measurable_pi_apply t).comp hcons)
                ((measurable_gaugeAct S g).comp ((measurable_pi_apply 0).comp hcons))
            · exact measurable_wilsonTransferKernel_comp S β
                ((measurable_pi_apply t).comp hcons) ((measurable_pi_apply (t + 1)).comp hcons))
      refine Integrable.of_bound hm.aestronglyMeasurable (B * B * (kernelCMax S |β|) ^ (k + 1))
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod]
      have hprod_le : (∏ t : Fin (k + 1),
            |wilsonTransferKernel S β (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 t)
              (seamNextSlice S (k + 1) g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) t)|) ≤
          (kernelCMax S |β|) ^ (k + 1) := by
        calc ∏ t : Fin (k + 1),
              |wilsonTransferKernel S β (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 t)
                (seamNextSlice S (k + 1) g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) t)|
            ≤ ∏ _t : Fin (k + 1), kernelCMax S |β| :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun t _ => by
                rw [abs_of_pos (wilsonTransferKernel_pos S β _ _)]
                exact (wilsonTransferKernel_bounds_abs S β _ _).2
          _ = (kernelCMax S |β|) ^ (k + 1) := by simp
      exact mul_le_mul (mul_le_mul (hB _) (hB _) (abs_nonneg _) hB0) hprod_le
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg hB0 hB0)
    set F : (Fin (k + 1) → SpatialConfig S) → ℝ := fun U =>
      f (U 0) * f (U 0) * (∏ t : Fin (k + 1), wilsonTransferKernel S β (U t) (seamNextSlice S (k + 1) g U t))
    have hmap : ∫ U : Fin (k + 1) → SpatialConfig S, F U ∂(periodicSliceHaar S (k + 1)) =
        ∫ p : SpatialConfig S × (Fin k → SpatialConfig S),
          F (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)
          ∂((sliceHaar S).prod (pathHaar S k)) := by
      have h1 := hsplit.symm.integral_comp' (g := F)
      rw [← h1]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only [F]; rw [piFinSuccAbove_zero_symm_eq_cons]
    dsimp only
    rw [hmap, integral_prod _ hint]
    refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
    simp_rw [hwt U₀]
    rw [integral_const_mul, pathIntegral_chain_eq_iterKernel S β k U₀ (gaugeAct S g U₀)]
  -- Step 2: rewrite `markedSeamEndpointKernelIntegral` using `iterKernel_add` + Fubini
  rw [hstep1]
  unfold markedSeamEndpointKernelIntegral
  have hsub_eq : k + 1 - 1 = k := by omega
  rw [hsub_eq]
  have hprod_UV : Integrable (fun p : SpatialConfig S × SpatialConfig S =>
      physIterKernel S β k (p.2, p.1) * (wilsonTransferKernel S β p.1 p.2 * (f p.2) ^ 2))
      ((sliceHaar S).prod (sliceHaar S)) := by
    have hm : Measurable (fun p : SpatialConfig S × SpatialConfig S =>
        physIterKernel S β k (p.2, p.1) * (wilsonTransferKernel S β p.1 p.2 * (f p.2) ^ 2)) :=
      ((measurable_physIterKernel S β k hk1).comp measurable_swap).mul
        ((measurable_wilsonTransferKernel S β).mul ((f.measurable'.comp measurable_snd).pow_const 2))
    refine Integrable.of_bound hm.aestronglyMeasurable
      ((kernelCMax S |β|) ^ k * (kernelCMax S |β| * B ^ 2)) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wilsonTransferKernel_pos S β p.1 p.2),
      abs_pow]
    have hf2 : |f p.2| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hB p.2) 2
    exact mul_le_mul (physIterKernel_abs_le S β k hk1 p.2 p.1)
      (mul_le_mul (wilsonTransferKernel_bounds_abs S β p.1 p.2).2 hf2 (sq_nonneg _)
        (kernelCMax_pos S |β|).le)
      (mul_nonneg (wilsonTransferKernel_pos S β p.1 p.2).le (sq_nonneg _))
      (pow_nonneg (kernelCMax_pos S |β|).le k)
  symm
  rw [integral_integral_swap hprod_UV]
  have hinner_V : ∀ V : SpatialConfig S,
      (∫ U : SpatialConfig S,
        physIterKernel S β k (V, U) * (wilsonTransferKernel S β U V * (f V) ^ 2) ∂(sliceHaar S)) =
      ∫ g : GaugeGroup S,
        (f V) ^ 2 * iterKernel S β (k + 1) V (gaugeAct S g V) ∂(gaugeHaar S) := by
    intro V
    have hprod_Ug : Integrable (fun p : SpatialConfig S × GaugeGroup S =>
        iterKernel S β k V (gaugeAct S p.2 p.1) * (wilsonTransferKernel S β p.1 V * (f V) ^ 2))
        ((sliceHaar S).prod (gaugeHaar S)) := by
      have hm : Measurable (fun p : SpatialConfig S × GaugeGroup S =>
          iterKernel S β k V (gaugeAct S p.2 p.1) * (wilsonTransferKernel S β p.1 V * (f V) ^ 2)) :=
        ((iterKernel_bounds_and_meas S β k hk1).1.comp
          (measurable_const.prodMk (measurable_gaugeAct_swap S))).mul
          (((measurable_wilsonTransferKernel S β).comp (measurable_fst.prodMk measurable_const)).mul
            measurable_const)
      refine Integrable.of_bound hm.aestronglyMeasurable
        ((kernelCMax S |β|) ^ k * (kernelCMax S |β| * B ^ 2)) (Eventually.of_forall fun p => ?_)
      have h1 := (iterKernel_bounds_and_meas S β k hk1).2 V (gaugeAct S p.2 p.1)
      have h1p := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) k) h1.1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1p,
        abs_of_pos (wilsonTransferKernel_pos S β p.1 V), abs_pow]
      exact mul_le_mul h1.2
        (mul_le_mul (wilsonTransferKernel_bounds_abs S β p.1 V).2
          (pow_le_pow_left₀ (abs_nonneg _) (hB V) 2) (sq_nonneg _) (kernelCMax_pos S |β|).le)
        (mul_nonneg (wilsonTransferKernel_pos S β p.1 V).le (sq_nonneg _))
        (pow_nonneg (kernelCMax_pos S |β|).le k)
    have hrew : (∫ U, physIterKernel S β k (V, U) * (wilsonTransferKernel S β U V * (f V) ^ 2) ∂(sliceHaar S)) =
        ∫ U, (∫ g : GaugeGroup S,
          iterKernel S β k V (gaugeAct S g U) * (wilsonTransferKernel S β U V * (f V) ^ 2)
          ∂(gaugeHaar S)) ∂(sliceHaar S) := by
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      unfold physIterKernel
      exact (integral_mul_const _ _).symm
    rw [hrew, integral_integral_swap hprod_Ug]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    -- Change of variable `U ↦ g⁻¹ · U` on `sliceHaar S`, then `iterKernel_add k 1`
    have hmp := measurePreserving_gaugeAct S (fun x => (g x)⁻¹)
    have hmeas_U : Measurable (fun U : SpatialConfig S =>
        iterKernel S β k V (gaugeAct S g U) * (wilsonTransferKernel S β U V * (f V) ^ 2)) :=
      ((iterKernel_bounds_and_meas S β k hk1).1.comp
        (measurable_const.prodMk (measurePreserving_gaugeAct S g).measurable)).mul
        (((measurable_wilsonTransferKernel S β).comp (measurable_id.prodMk measurable_const)).mul
          measurable_const)
    have hmap := integral_map (μ := sliceHaar S)
      (f := fun U : SpatialConfig S =>
        iterKernel S β k V (gaugeAct S g U) * (wilsonTransferKernel S β U V * (f V) ^ 2))
      (φ := gaugeAct S (fun x => (g x)⁻¹)) hmp.measurable.aemeasurable hmeas_U.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    dsimp only
    rw [hmap]
    have hrew2 : ∀ U : SpatialConfig S,
        iterKernel S β k V (gaugeAct S g (gaugeAct S (fun x => (g x)⁻¹) U)) *
          (wilsonTransferKernel S β (gaugeAct S (fun x => (g x)⁻¹) U) V * (f V) ^ 2) =
        (f V) ^ 2 * (iterKernel S β k V U * wilsonTransferKernel S β U (gaugeAct S g V)) := by
      intro U
      have hcancel : gaugeAct S g (gaugeAct S (fun x => (g x)⁻¹) U) = U := by
        rw [← gaugeAct_mul]; funext e; simp [gaugeAct]
      have hgi : wilsonTransferKernel S β (gaugeAct S (fun x => (g x)⁻¹) U) V =
          wilsonTransferKernel S β U (gaugeAct S g V) := by
        have h1 := wilsonTransferKernel_gauge_invariant S β g (gaugeAct S (fun x => (g x)⁻¹) U) V
        rw [hcancel] at h1
        exact h1.symm
      rw [hcancel, hgi]; ring
    simp_rw [hrew2]
    rw [integral_const_mul, iterKernel_add S β k 1 hk1 le_rfl V (gaugeAct S g V)]
    rfl
  rw [integral_congr_ae (Eventually.of_forall hinner_V)]
  have hprod_Vg : Integrable (fun p : SpatialConfig S × GaugeGroup S =>
      (f p.1) ^ 2 * iterKernel S β (k + 1) p.1 (gaugeAct S p.2 p.1))
      ((sliceHaar S).prod (gaugeHaar S)) := by
    have hm : Measurable (fun p : SpatialConfig S × GaugeGroup S =>
        (f p.1) ^ 2 * iterKernel S β (k + 1) p.1 (gaugeAct S p.2 p.1)) :=
      ((f.measurable'.comp measurable_fst).pow_const 2).mul
        ((iterKernel_bounds_and_meas S β (k + 1) (by omega)).1.comp
          (measurable_fst.prodMk (measurable_gaugeAct_swap S)))
    refine Integrable.of_bound hm.aestronglyMeasurable (B ^ 2 * (kernelCMax S |β|) ^ (k + 1))
      (Eventually.of_forall fun p => ?_)
    have h1 := (iterKernel_bounds_and_meas S β (k + 1) (by omega)).2 p.1 (gaugeAct S p.2 p.1)
    have h1p := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) (k + 1)) h1.1
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos h1p]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hB p.1) 2) h1.2 h1p.le (sq_nonneg B)
  exact integral_integral_swap hprod_Vg

theorem full4DMarkedPeriodicWilsonIntegral_zero_eq_endpoint (β : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    full4DMarkedPeriodicWilsonIntegral S β f R 0 =
      markedSeamEndpointKernelIntegral S β f R := by
  rw [full4DMarkedPeriodicWilsonIntegral_eq_markedSeamRSliceIntegral S β f hf R 0,
    markedSeamRSliceIntegral_zero_eq_endpoint S β f R hR]

end

end MathIR.YM.SU2MarkedSliceMulPeriodicTrace

#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.gaugeProjL2_comp_sliceMulOpL2
#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.sliceMulWeights_col_le
#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.gaugeProjL2_comp_transferOpL2_pow
#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.markedSeamCyclicKernelIntegral_eq_gauge_integral
#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.markedSeamCyclicKernelIntegral_eq_physTrace
#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.markedSeamCyclicKernelIntegral_div_r0_eq_perNum
#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.markedSeamEndpointKernelIntegral_div_r0_eq_perNum_add_ker
#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.sliceMul_df_summable_h0
#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.sliceMul_df_summable_interior
#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.markedSeam_firstDiff_le_bounded
#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.markedSeam_correlator_firstDiff_le_bounded
#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.bareSpatialPlaquette_marked_H0_and_firstDiff
#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.full4DMarkedPeriodicWilsonIntegral_eq_markedSeamRSliceIntegral
#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.markedSeamRSliceIntegral_eq_markedSeamCyclicKernelIntegral
#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.full4DMarkedPeriodicWilsonIntegral_div_r0_eq_perNum
#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.full4DMarkedPeriodicWilson_firstDiff_le_bounded
#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.markedSeamRSliceIntegral_zero_eq_endpoint
#print axioms MathIR.YM.SU2MarkedSliceMulPeriodicTrace.full4DMarkedPeriodicWilsonIntegral_zero_eq_endpoint
