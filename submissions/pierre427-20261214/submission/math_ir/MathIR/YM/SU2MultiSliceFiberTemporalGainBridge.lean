/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Actual `k`-Step Multi-Slice Fibre Total-Variance Decomposition at Fixed Physical Separation,
# Sharp `‖P^k f‖²` Lower Bound / Falsifying Criterion, and Relativistic Slow-Scale Diagnostic

Lean 4.32.0 / MathIR (`scope: exploratory_research`).

## What This Module Establishes

Generalizing the single-step (`k = 1`) three-slice fibre decomposition of
`MathIR.YM.SU2LocalThreeSliceFiberComparison` to arbitrary integer temporal separation `k : ℕ`
on the actual 4D `SU(2)` Wilson transfer operator `doobMarkovOp E` (without any unnormalized
single-link sum, without `exp(24 |β| L³)`, and without any `|FreeEdge|` scan-rate factor):

1. **Actual `k`-Step Stationary Three-Slice Wilson Law (`Section 1`):**
   - `doobKernelPow E k : Kernel (SpatialConfig S) (SpatialConfig S)` (`IsMarkovKernel`), with
     exact action `integral_doobKernelPow : ∫ V, f V ∂(doobKernelPow E k U) = (doobMarkovOp E)^[k] f U`.
   - `kStepThreeSliceLaw E k` (`IsProbabilityMeasure`): the stationary Markov law of
     `((Y_{-k}, Y_0), Y_{+k})` with middle-slice marginal `groundStateMeasure E`
     (`kStepThreeSliceLaw_marg_0`) and exact chain integral (`integral_kStepThreeSliceLaw_chain`).
   - `kStepPredResidual_eq_doobDissip_two_mul`:
     `∫ p, (f (Y0 p) - (doobMarkovOp E)^[k] f (Ym p)) ^ 2 ∂(kStepThreeSliceLaw E k) = doobDissip E (2 * k) f`.
   - `doobDissip_two_mul_mono`: `k₁ ≤ k₂ → doobDissip E (2 * k₁) f ≤ doobDissip E (2 * k₂) f`,
     proved unconditionally (no PSD assumption on `doobMarkovOp E` needed) via Markov `L²` contraction.

2. **Exact `k`-Step Block-Parallel Fibre Total-Variance Decomposition (`Section 2`):**
   - `kStepTwoSidedLoss_eq`: `kStepTwoSidedLoss E k f = doobDissip E (2 * k) f - kStepTwoSidedGain E k f`.
   - `kStepFiberCondVarAvg_le_kStepTwoSidedLoss`:
     `kStepFiberCondVarAvg E k f ≤ kStepTwoSidedLoss E k f ≤ doobDissip E (2 * k) f` (constant `1`,
     zero `β`, `L'`, or `b₁` loss).
   - `kStepFiberVarAvg_eq_condVar_add_temporalGain`:
     `kStepFiberVarAvg E k f = kStepFiberCondVarAvg E k f + kStepFiberTemporalGain E k f`.
   - `kStepFiberVarAvg_le_doobDissip_of_temporalGain_le`:
     if `kStepFiberTemporalGain E k f ≤ ρsq * kStepFiberVarAvg E k f`, then
     `(1 - ρsq) * kStepFiberVarAvg E k f ≤ kStepTwoSidedLoss E k f ≤ doobDissip E (2 * k) f`
     (instantiated at physical separation `k = physTimeSteps s a` in
     `kStepFiberVarAvg_physSep_le_doobDissip`).

3. **Sharp `‖P^k f‖²` Lower Bound & Explicit Falsifying Criterion on the Actual Wilson Law (`Section 3`):**
   - `l2NormSq_doobPow_le_kStepFiberTemporalGain`: for every fibre-centered bounded measurable `f`
     (`(kStepThreeSliceLaw E k)[f ∘ Y0 | threeSliceCoarseSigma b₁ L'] =ᵐ 0`),
     `l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[k] f) ≤ kStepFiberTemporalGain E k f`
     unconditionally on the actual 4D Wilson law.
   - `falsifying_slow_mode_temporalGain`: any fibre-centered `f` with `0 < l2NormSq π f` and
     `lam ^ (2 * k) * l2NormSq π f ≤ l2NormSq π ((doobMarkovOp E)^[k] f)` satisfies
     `lam ^ (2 * k) * kStepFiberVarAvg E k f ≤ kStepFiberTemporalGain E k f`, falsifying
     `kStepFiberTemporalGain E k f ≤ ρsq * kStepFiberVarAvg E k f` whenever `ρsq < lam ^ (2 * k)`.
   - Consequently, controlling `kStepFiberTemporalGain` on a dense matched local packet family
     at physical separation `k = physTimeSteps s a` requires (and on fibre-centered observables
     is directly governed by) the actual `k`-step Wilson decay `‖P^k f‖² ≤ ρsq * ‖f‖²`.

4. **Exact AR(1) / Gaussian Slow-Time-Scale Diagnostic (`Section 4`, strictly separated from Wilson bounds):**
   - Closed-form `ar1D1`, `ar1D2`, `ar1Gain` with `ar1D2_add_ar1Gain_eq_one`.
   - `ar1D2_one_le_two_div_blockSide`: at `k = 1` with `lam = exp(-1 / b₁)`, `ar1D2 1 lam ≤ 2 / b₁`
     (vanishes as `b₁ → ∞`).
   - `ar1D2_physSep_ge_three_fourths`: at relativistic physical separation `k = b₁` with
     `lam = exp(-1 / b₁)`, `ar1D2 b₁ lam = (1 - exp(-2)) / (1 + exp(-2)) > 3 / 4` uniformly in `b₁ ≥ 1`.
   - `ar1D2_diffusive_at_linear_sep_le`: for a diffusive mode `lam = exp(-1 / b₁²)`, linear
     separation `k = b₁` still gives `ar1D2 b₁ lam ≤ 2 / b₁ → 0`.

## What This Module Does NOT Establish

- It does **NOT** prove the actual physical Wilson decay `‖(doobMarkovOp E)^[k] f‖² ≤ ρsq * ‖f‖²`
  (or `kStepFiberTemporalGain E k f ≤ ρsq * kStepFiberVarAvg E k f` with `ρsq < 1`) uniformly in
  the cutoff `a → 0` (that physical Wilson decay obligation remains **OPEN**).
- Section 4 is a purely algebraic AR(1)/Gaussian diagnostic and is **NOT** a comparison theorem
  for the interacting Wilson law.
- It does **NOT** verify any `src/mlx2/` runtime code.
-/

import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2LocalThreeSliceFiberComparisonBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

namespace MathIR.YM.SU2MultiSliceFiberTemporalGain

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal ENNReal
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.ResamplingTransferComparator
open MathIR.YM.FullSliceHeatBathComparator
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2ThreeSliceTemporalComparator
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2StraightLinkFiberDisintegration
open MathIR.YM.SU2FiberEnergyToDoobSaturation
open MathIR.YM.SU2LocalThreeSliceFiberComparison

noncomputable section

-- ============================================================================
-- Section 1: Actual `k`-Step Doob Kernel & Stationary Multi-Slice Wilson Law
-- ============================================================================

section KStepThreeSliceLaw

variable {S : SpatialSlice} {β : ℝ}

/-- Constant bounded measurable observable `U ↦ c` on `SpatialConfig S`. -/
def constObs (S : SpatialSlice) (c : ℝ) : BoundedMeasurableObs (SpatialConfig S) where
  toFun _ := c
  measurable' := measurable_const
  bounded' := ⟨|c|, fun _ => le_rfl⟩

lemma doobKernel_integral_one (E : PrincipalEigenpair S β) (U : SpatialConfig S) :
    ∫ V, doobKernel E U V ∂(groundStateMeasure E) = 1 := by
  have h := congrArg (fun g : BoundedMeasurableObs (SpatialConfig S) => g U) (doobMarkovOp_one E)
  rw [doobMarkovOp_eq_kernelOp] at h
  change ∫ V, doobKernel E U V * (1 : BoundedMeasurableObs (SpatialConfig S)) V ∂(groundStateMeasure E) = 1 at h
  have hmul : (fun V => doobKernel E U V * (1 : BoundedMeasurableObs (SpatialConfig S)) V) =
      fun V => doobKernel E U V := by
    funext V; change doobKernel E U V * 1 = _; ring
  rw [hmul] at h
  exact h

lemma doobMarkovOp_constObs (E : PrincipalEigenpair S β) (c : ℝ) (U : SpatialConfig S) :
    doobMarkovOp E (constObs S c) U = c := by
  rw [doobMarkovOp_eq_kernelOp]
  change ∫ V, doobKernel E U V * c ∂(groundStateMeasure E) = c
  rw [integral_mul_const, doobKernel_integral_one E U, one_mul]

/-- `doobKernelK E` is a Markov kernel (`∫ 1 d(doobKernelK E U) = 1`). -/
instance isMarkovKernel_doobKernelK (E : PrincipalEigenpair S β) :
    IsMarkovKernel (doobKernelK E) := by
  constructor; intro U
  constructor
  rw [doobKernelK_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun V => doobKernel E U V) (groundStateMeasure E) := by
    have h1 := integral_doobKernelK E (constObs _ 1) U
    obtain ⟨M, hM⟩ := (doobKernelBM E).bounded'
    exact Integrable.of_bound ((doobKernelBM E).measurable'.of_uncurry_left).aestronglyMeasurable
      (max M 0) (Eventually.of_forall fun V => by
        rw [Real.norm_eq_abs]; exact (hM U V).trans (le_max_left M 0))
  have heq : (fun V => ((doobDensity E U V : ℝ≥0) : ℝ≥0∞)) =
      fun V => ENNReal.ofReal (doobKernel E U V) := by
    funext V; rfl
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun V => (doobKernel_pos E U V).le)]
  rw [doobKernel_integral_one E U, ENNReal.ofReal_one]

/-- Iterated `k`-step Doob transition kernel `P^k` on `SpatialConfig S`. -/
def doobKernelPow (E : PrincipalEigenpair S β) : ℕ → Kernel (SpatialConfig S) (SpatialConfig S)
  | 0 => Kernel.id
  | k + 1 => (doobKernelPow E k).comp (doobKernelK E)

instance isMarkovKernel_doobKernelPow (E : PrincipalEigenpair S β) (k : ℕ) :
    IsMarkovKernel (doobKernelPow E k) := by
  induction k with
  | zero => unfold doobKernelPow; infer_instance
  | succ k ih => unfold doobKernelPow; exact Kernel.IsMarkovKernel.comp _ _

/-- Exact action of `doobKernelPow E k` on bounded measurable observables:
`∫ V, f V ∂(doobKernelPow E k U) = (doobMarkovOp E)^[k] f U`. -/
theorem integral_doobKernelPow (E : PrincipalEigenpair S β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig S)) (U : SpatialConfig S) :
    ∫ V, f V ∂(doobKernelPow E k U) = ((doobMarkovOp E)^[k] f) U := by
  induction k generalizing U with
  | zero =>
      simp [doobKernelPow, Kernel.id_apply]
  | succ k ih =>
      unfold doobKernelPow
      obtain ⟨M, hM⟩ := f.bounded'
      have hint : Integrable (fun V => f V) (((doobKernelPow E k) ∘ₖ (doobKernelK E)) U) :=
        Integrable.of_bound f.measurable'.aestronglyMeasurable (max M 0)
          (Eventually.of_forall fun V => by
            rw [Real.norm_eq_abs]; exact (hM V).trans (le_max_left M 0))
      rw [Kernel.integral_comp hint]
      have heq : (fun V => ∫ W, f W ∂(doobKernelPow E k V)) = fun V => ((doobMarkovOp E)^[k] f) V := by
        funext V; exact ih V
      rw [heq, integral_doobKernelK E ((doobMarkovOp E)^[k] f) U]
      rw [Function.iterate_succ_apply']

/-- Self-adjointness of `(doobMarkovOp E)^[k]` on `groundStateMeasure E`. -/
theorem doobMarkovOp_pow_selfAdjoint (E : PrincipalEigenpair S β) (k : ℕ)
    (f g : BoundedMeasurableObs (SpatialConfig S)) :
    l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[k] g) =
      l2Inner (groundStateMeasure E) ((doobMarkovOp E)^[k] f) g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [doobMarkovOp_selfAdjoint E f ((doobMarkovOp E)^[k] g), ih]
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']

/-- `(doobMarkovOp E)^[k]` fixes constants. -/
lemma doobMarkovOp_pow_const (E : PrincipalEigenpair S β) (k : ℕ) (c : ℝ) :
    (doobMarkovOp E)^[k] (constObs S c) = constObs S c := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext U; exact doobMarkovOp_constObs E c U

/-- Unconditional Markov `L²` contraction: `‖P f‖² ≤ ‖f‖²` (no PSD assumption needed). -/
theorem l2NormSq_doobMarkovOp_le (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    l2NormSq (groundStateMeasure E) (doobMarkovOp E f) ≤
      l2NormSq (groundStateMeasure E) f := by
  obtain ⟨M, hM⟩ := f.bounded'
  have hpt : ∀ U : SpatialConfig S,
      (doobMarkovOp E f U) ^ 2 ≤ doobMarkovOp E (f * f) U := by
    intro U
    rw [← integral_doobKernelK E f U, ← integral_doobKernelK E (f * f) U]
    have hvar_nn : 0 ≤ centeredVar (doobKernelK E U) (fun V => f V) := centeredVar_nonneg _ _
    have hsq_int : Integrable (fun V => (f V) ^ 2) (doobKernelK E U) :=
      Integrable.of_bound (f.measurable'.pow_const 2).aestronglyMeasurable ((max M 0) ^ 2)
        (Eventually.of_forall fun V => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : |f V| ≤ max M 0 := (hM V).trans (le_max_left M 0)
          nlinarith [sq_abs (f V), abs_nonneg (f V)])
    have hf_int : Integrable (fun V => f V) (doobKernelK E U) :=
      Integrable.of_bound f.measurable'.aestronglyMeasurable (max M 0)
        (Eventually.of_forall fun V => by
          rw [Real.norm_eq_abs]; exact (hM V).trans (le_max_left M 0))
    set m := ∫ V, f V ∂(doobKernelK E U)
    have hexp : centeredVar (doobKernelK E U) (fun V => f V) =
        ∫ V, (f V) ^ 2 ∂(doobKernelK E U) - m ^ 2 := by
      unfold centeredVar
      have hsub : (fun V => (f V - m) ^ 2) = fun V => ((f V) ^ 2 - 2 * m * f V) + m ^ 2 := by
        funext V; ring
      rw [hsub]
      have h12 : Integrable (fun V => (f V) ^ 2 - 2 * m * f V) (doobKernelK E U) :=
        hsq_int.sub (hf_int.const_mul (2 * m))
      rw [integral_add h12 (integrable_const _), integral_sub hsq_int (hf_int.const_mul (2 * m)),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      change _ - 2 * m * m + m ^ 2 = _
      ring
    have hmul : ∫ V, (f * f) V ∂(doobKernelK E U) = ∫ V, (f V) ^ 2 ∂(doobKernelK E U) := by
      refine integral_congr_ae (Eventually.of_forall fun V => ?_)
      change f V * f V = (f V) ^ 2; ring
    rw [hmul]; linarith
  have hintL : Integrable (fun U => (doobMarkovOp E f U) ^ 2) (groundStateMeasure E) := by
    obtain ⟨M', hM'⟩ := (doobMarkovOp E f).bounded'
    exact Integrable.of_bound ((doobMarkovOp E f).measurable'.pow_const 2).aestronglyMeasurable
      ((max M' 0) ^ 2) (Eventually.of_forall fun U => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : |doobMarkovOp E f U| ≤ max M' 0 := (hM' U).trans (le_max_left M' 0)
        nlinarith [sq_abs (doobMarkovOp E f U), abs_nonneg (doobMarkovOp E f U)])
  have hintR : Integrable (fun U => doobMarkovOp E (f * f) U) (groundStateMeasure E) := by
    obtain ⟨M', hM'⟩ := (doobMarkovOp E (f * f)).bounded'
    exact Integrable.of_bound (doobMarkovOp E (f * f)).measurable'.aestronglyMeasurable
      (max M' 0) (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs]; exact (hM' U).trans (le_max_left M' 0))
  have hstat : ∫ U, doobMarkovOp E (f * f) U ∂(groundStateMeasure E) =
      l2NormSq (groundStateMeasure E) f := by
    have hsa := doobMarkovOp_selfAdjoint E (constObs _ 1) (f * f)
    have hL : l2Inner (groundStateMeasure E) (constObs _ 1) (doobMarkovOp E (f * f)) =
        ∫ U, doobMarkovOp E (f * f) U ∂(groundStateMeasure E) := by
      unfold l2Inner; refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      change 1 * _ = _; ring
    have hR : l2Inner (groundStateMeasure E) (doobMarkovOp E (constObs _ 1)) (f * f) =
        l2NormSq (groundStateMeasure E) f := by
      unfold l2Inner l2NormSq; refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only; rw [doobMarkovOp_constObs]; change 1 * (f U * f U) = (f U) ^ 2; ring
    rw [← hL, hsa, hR]
  unfold l2NormSq
  calc ∫ U, (doobMarkovOp E f U) ^ 2 ∂(groundStateMeasure E)
      ≤ ∫ U, doobMarkovOp E (f * f) U ∂(groundStateMeasure E) := integral_mono hintL hintR hpt
    _ = l2NormSq (groundStateMeasure E) f := hstat

/-- **Unconditional Monotonicity of `doobDissip E (2 * k) f` in `k` (no PSD assumption needed):**
`k₁ ≤ k₂ → doobDissip E (2 * k₁) f ≤ doobDissip E (2 * k₂) f`. -/
theorem doobDissip_two_mul_mono {L : ℕ} [NeZero L]
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    doobDissip E (2 * k₁) f ≤ doobDissip E (2 * k₂) f := by
  have heq : ∀ k : ℕ, doobDissip E (2 * k) f =
      l2NormSq (groundStateMeasure E) f -
        l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[k] f) := fun k => by
    unfold doobDissip
    have hsub := l2Inner_sub_right (groundStateMeasure E) f f ((doobMarkovOp E)^[2 * k] f)
    rw [PhysicalWilsonTransferOperator.l2Inner_self_eq_l2NormSq] at hsub
    rw [hsub]
    have h2k : (doobMarkovOp E)^[2 * k] f = (doobMarkovOp E)^[k] ((doobMarkovOp E)^[k] f) := by
      rw [two_mul, Function.iterate_add_apply]
    rw [h2k, doobMarkovOp_pow_selfAdjoint E k f ((doobMarkovOp E)^[k] f), PhysicalWilsonTransferOperator.l2Inner_self_eq_l2NormSq]
  rw [heq k₁, heq k₂]
  have hdec : ∀ n : ℕ, l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[k₁ + n] f) ≤
      l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[k₁] f) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.add_succ, Function.iterate_succ_apply']
        exact (l2NormSq_doobMarkovOp_le E _).trans ih
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  linarith [hdec d]

/-- The `k`-step Doob transition from the second coordinate of a pair. -/
def doobKernelPowSnd (E : PrincipalEigenpair S β) (k : ℕ) :
    Kernel (SpatialConfig S × SpatialConfig S) (SpatialConfig S) :=
  (doobKernelPow E k).comap Prod.snd measurable_snd

instance isMarkovKernel_doobKernelPowSnd (E : PrincipalEigenpair S β) (k : ℕ) :
    IsMarkovKernel (doobKernelPowSnd E k) := by
  unfold doobKernelPowSnd; infer_instance

/-- **Actual `k`-Step Stationary Three-Slice Wilson Law** `((Y_{-k}, Y₀), Y_{+k})`:
`π ⊗ₘ P^k ⊗ₘ (P^k ∘ snd)` on `ThreeSliceConfig S`. -/
def kStepThreeSliceLaw (E : PrincipalEigenpair S β) (k : ℕ) :
    Measure (ThreeSliceConfig S) :=
  ((groundStateMeasure E) ⊗ₘ (doobKernelPow E k)) ⊗ₘ (doobKernelPowSnd E k)

instance isProbabilityMeasure_kStepThreeSliceLaw (E : PrincipalEigenpair S β) (k : ℕ) :
    IsProbabilityMeasure (kStepThreeSliceLaw E k) := by
  unfold kStepThreeSliceLaw; infer_instance

/-- Exact `k`-step chain integral on `kStepThreeSliceLaw E k`:
`∫ F(Y₋) G(Y₀) H(Y₊) ∂(kStepThreeSliceLaw E k) = ∫ F · P^k(G · P^k H) ∂π`. -/
theorem integral_kStepThreeSliceLaw_chain (E : PrincipalEigenpair S β) (k : ℕ)
    (F G H : BoundedMeasurableObs (SpatialConfig S)) :
    ∫ p, F (Ym p) * G (Y0 p) * H (Y1 p) ∂(kStepThreeSliceLaw E k) =
      ∫ U, F U * (doobMarkovOp E)^[k] (G * (doobMarkovOp E)^[k] H) U ∂(groundStateMeasure E) := by
  obtain ⟨MF, hMF⟩ := F.bounded'
  obtain ⟨MG, hMG⟩ := G.bounded'
  obtain ⟨MH, hMH⟩ := H.bounded'
  have hint_all : Integrable (fun p : ThreeSliceConfig S => F (Ym p) * G (Y0 p) * H (Y1 p))
      (kStepThreeSliceLaw E k) := by
    have hm : Measurable (fun p : ThreeSliceConfig S => F (Ym p) * G (Y0 p) * H (Y1 p)) :=
      ((F.measurable'.comp (measurable_fst.comp measurable_fst)).mul
        (G.measurable'.comp (measurable_snd.comp measurable_fst))).mul
        (H.measurable'.comp measurable_snd)
    refine Integrable.of_bound hm.aestronglyMeasurable (max MF 0 * max MG 0 * max MH 0)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul (mul_le_mul ((hMF _).trans (le_max_left MF 0))
      ((hMG _).trans (le_max_left MG 0)) (abs_nonneg _) (le_max_right MF 0))
      ((hMH _).trans (le_max_left MH 0)) (abs_nonneg _)
      (mul_nonneg (le_max_right MF 0) (le_max_right MG 0))
  unfold kStepThreeSliceLaw
  rw [Measure.integral_compProd hint_all]
  have hinner : (fun q : SpatialConfig S × SpatialConfig S =>
      ∫ z, F q.1 * G q.2 * H z ∂(doobKernelPowSnd E k q)) =
    fun q => F q.1 * (G * (doobMarkovOp E)^[k] H) q.2 := by
    funext ⟨U, V⟩
    change ∫ z, (F U * G V) * H z ∂(doobKernelPow E k V) = _
    rw [integral_const_mul, integral_doobKernelPow E k H V]
    change (F U * G V) * ((doobMarkovOp E)^[k] H) V = F U * (G V * ((doobMarkovOp E)^[k] H) V)
    ring
  rw [hinner]
  have hint_pair : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      F q.1 * (G * (doobMarkovOp E)^[k] H) q.2)
      ((groundStateMeasure E) ⊗ₘ (doobKernelPow E k)) := by
    obtain ⟨MP, hMP⟩ := (G * (doobMarkovOp E)^[k] H).bounded'
    refine Integrable.of_bound
      ((F.measurable'.comp measurable_fst).mul
        ((G * (doobMarkovOp E)^[k] H).measurable'.comp measurable_snd)).aestronglyMeasurable
      (max MF 0 * max MP 0) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hMF _).trans (le_max_left MF 0)) ((hMP _).trans (le_max_left MP 0))
      (abs_nonneg _) (le_max_right MF 0)
  rw [Measure.integral_compProd hint_pair]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [integral_const_mul, integral_doobKernelPow E k (G * (doobMarkovOp E)^[k] H) U]

/-- Middle-slice marginal of `kStepThreeSliceLaw E k` is `groundStateMeasure E`. -/
theorem kStepThreeSliceLaw_marg_0 (E : PrincipalEigenpair S β) (k : ℕ)
    (g : BoundedMeasurableObs (SpatialConfig S)) :
    ∫ p, g (Y0 p) ∂(kStepThreeSliceLaw E k) = ∫ U, g U ∂(groundStateMeasure E) := by
  have h := integral_kStepThreeSliceLaw_chain E k
    (constObs _ 1) g (constObs _ 1)
  have hL : (fun p : ThreeSliceConfig S =>
      (constObs _ 1) (Ym p) * g (Y0 p) * (constObs _ 1) (Y1 p)) =
    fun p => g (Y0 p) := by
    funext p; change 1 * g (Y0 p) * 1 = g (Y0 p); ring
  rw [hL] at h; rw [h]
  rw [doobMarkovOp_pow_const]
  have hg1 : g * constObs _ 1 = g := by ext U; change g U * 1 = g U; ring
  rw [hg1]
  have hsa := doobMarkovOp_pow_selfAdjoint E k (constObs _ 1) g
  rw [doobMarkovOp_pow_const] at hsa
  unfold l2Inner at hsa
  have hL1 : ∫ U, (constObs S 1) U * g U ∂(groundStateMeasure E) =
      ∫ U, g U ∂(groundStateMeasure E) := by
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change 1 * g U = g U; ring
  rw [hL1] at hsa
  exact hsa

/-- Left-endpoint marginal of `kStepThreeSliceLaw E k` is `groundStateMeasure E`. -/
theorem kStepThreeSliceLaw_marg_m (E : PrincipalEigenpair S β) (k : ℕ)
    (g : BoundedMeasurableObs (SpatialConfig S)) :
    ∫ p, g (Ym p) ∂(kStepThreeSliceLaw E k) = ∫ U, g U ∂(groundStateMeasure E) := by
  have h := integral_kStepThreeSliceLaw_chain E k
    g (constObs _ 1) (constObs _ 1)
  have hL : (fun p : ThreeSliceConfig S =>
      g (Ym p) * (constObs _ 1) (Y0 p) * (constObs _ 1) (Y1 p)) =
    fun p => g (Ym p) := by
    funext p; change g (Ym p) * 1 * 1 = g (Ym p); ring
  rw [hL] at h; rw [h]
  rw [doobMarkovOp_pow_const]
  have h11 : (constObs S 1) *
      constObs _ 1 = constObs _ 1 := by
    ext U; change (1 : ℝ) * 1 = 1; ring
  rw [h11, doobMarkovOp_pow_const]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change g U * 1 = g U; ring

/-- **Exact `k`-Step Prediction Residual Identity:**
`∫ (f(Y₀) - (P^k f)(Y₋))² ∂(kStepThreeSliceLaw E k) = doobDissip E (2 * k) f`. -/
theorem kStepPredResidual_eq_doobDissip_two_mul {L : ℕ} [NeZero L]
    (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    ∫ p, (f (Y0 p) - ((doobMarkovOp E)^[k] f) (Ym p)) ^ 2 ∂(kStepThreeSliceLaw E k) =
      doobDissip E (2 * k) f := by
  set Pf := (doobMarkovOp E)^[k] f
  have hsq : (fun p : ThreeSliceConfig (spatialTorus3D L) => (f (Y0 p) - Pf (Ym p)) ^ 2) =
      fun p => ((f * f) (Y0 p) - 2 * (Pf (Ym p) * f (Y0 p) * (constObs _ 1) (Y1 p))) +
        (Pf * Pf) (Ym p) := by
    funext p
    change (f (Y0 p) - Pf (Ym p)) ^ 2 = (f (Y0 p) * f (Y0 p) - 2 * (Pf (Ym p) * f (Y0 p) * 1)) +
      Pf (Ym p) * Pf (Ym p)
    ring
  have hint_obs : ∀ (g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))),
      Integrable (fun p : ThreeSliceConfig (spatialTorus3D L) => g (Y0 p)) (kStepThreeSliceLaw E k) ∧
      Integrable (fun p : ThreeSliceConfig (spatialTorus3D L) => g (Ym p)) (kStepThreeSliceLaw E k) := by
    intro g; obtain ⟨M, hM⟩ := g.bounded'
    constructor
    · exact Integrable.of_bound (g.measurable'.comp (measurable_snd.comp measurable_fst)).aestronglyMeasurable
        (max M 0) (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact (hM _).trans (le_max_left M 0))
    · exact Integrable.of_bound (g.measurable'.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable
        (max M 0) (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact (hM _).trans (le_max_left M 0))
  have h1 := (hint_obs (f * f)).1
  have h3 := (hint_obs (Pf * Pf)).2
  have h2 : Integrable (fun p : ThreeSliceConfig (spatialTorus3D L) =>
      2 * (Pf (Ym p) * f (Y0 p) * (constObs _ 1) (Y1 p))) (kStepThreeSliceLaw E k) := by
    obtain ⟨Mf, hMf⟩ := f.bounded'
    obtain ⟨Mp, hMp⟩ := Pf.bounded'
    refine Integrable.of_bound
      (measurable_const.mul (((Pf.measurable'.comp (measurable_fst.comp measurable_fst)).mul
        (f.measurable'.comp (measurable_snd.comp measurable_fst))).mul measurable_const)).aestronglyMeasurable
      (2 * (max Mp 0 * max Mf 0)) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul]
    have h1eq : |(constObs (spatialTorus3D L) 1) (Y1 p)| = 1 := by
      change |(1 : ℝ)| = 1; norm_num
    rw [h1eq, mul_one]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul ((hMp _).trans (le_max_left Mp 0)) ((hMf _).trans (le_max_left Mf 0))
        (abs_nonneg _) (le_max_right Mp 0)) (by norm_num)
  have h12 : Integrable (fun p : ThreeSliceConfig (spatialTorus3D L) =>
      (f * f) (Y0 p) - 2 * (Pf (Ym p) * f (Y0 p) * (constObs _ 1) (Y1 p)))
      (kStepThreeSliceLaw E k) := h1.sub h2
  rw [hsq, integral_add h12 h3, integral_sub h1 h2, integral_const_mul]
  rw [kStepThreeSliceLaw_marg_0 E k (f * f), kStepThreeSliceLaw_marg_m E k (Pf * Pf),
    integral_kStepThreeSliceLaw_chain E k Pf f (constObs _ 1)]
  rw [doobMarkovOp_pow_const]
  have hf1 : f * constObs _ 1 = f := by ext U; change f U * 1 = f U; ring
  rw [hf1]
  have hL1 : ∫ U, (f * f) U ∂(groundStateMeasure E) = l2NormSq (groundStateMeasure E) f := by
    unfold l2NormSq; refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change f U * f U = (f U) ^ 2; ring
  have hL2 : ∫ U, Pf U * Pf U ∂(groundStateMeasure E) = l2NormSq (groundStateMeasure E) Pf := by
    unfold l2NormSq; refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    ring
  have hL3 : ∫ U, (Pf * Pf) U ∂(groundStateMeasure E) = l2NormSq (groundStateMeasure E) Pf := by
    unfold l2NormSq; refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change Pf U * Pf U = (Pf U) ^ 2; ring
  have hD : doobDissip E (2 * k) f =
      l2NormSq (groundStateMeasure E) f - l2NormSq (groundStateMeasure E) Pf := by
    unfold doobDissip
    have hsub := l2Inner_sub_right (groundStateMeasure E) f f ((doobMarkovOp E)^[2 * k] f)
    rw [PhysicalWilsonTransferOperator.l2Inner_self_eq_l2NormSq] at hsub; rw [hsub]
    have h2k : (doobMarkovOp E)^[2 * k] f = (doobMarkovOp E)^[k] Pf := by
      rw [two_mul, Function.iterate_add_apply]
    rw [h2k, doobMarkovOp_pow_selfAdjoint E k f Pf, PhysicalWilsonTransferOperator.l2Inner_self_eq_l2NormSq]
  rw [hL1, hL3, hD]
  change _ - 2 * ∫ U, Pf U * Pf U ∂(groundStateMeasure E) + _ = _
  rw [hL2]; ring

end KStepThreeSliceLaw

-- ============================================================================
-- Section 2: Exact `k`-Step Block-Parallel Fibre Total-Variance Decomposition
-- ============================================================================

section KStepFiberDecomposition

variable {b₁ L' : ℕ} [NeZero b₁] [NeZero L'] {β : ℝ}

lemma memLp_obs_Y0_kStep {L : ℕ} [NeZero L]
    (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    MemLp (fun p : ThreeSliceConfig (spatialTorus3D L) => f (Y0 p)) 2 (kStepThreeSliceLaw E k) := by
  obtain ⟨M, hM⟩ := f.bounded'
  exact MemLp.of_bound (f.measurable'.comp (measurable_snd.comp measurable_fst)).aestronglyMeasurable
    (max M 0) (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact (hM (Y0 p)).trans (le_max_left M 0))

lemma memLp_obs_Ym_kStep {L : ℕ} [NeZero L]
    (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    MemLp (fun p : ThreeSliceConfig (spatialTorus3D L) => f (Ym p)) 2 (kStepThreeSliceLaw E k) := by
  obtain ⟨M, hM⟩ := f.bounded'
  exact MemLp.of_bound (f.measurable'.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable
    (max M 0) (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact (hM (Ym p)).trans (le_max_left M 0))

/-- `k`-step two-sided prediction loss `D₂^{(k)}(f) = E Var(f(Y₀) | Y_{-k}, Y_{+k})`. -/
def kStepTwoSidedLoss {L : ℕ} [NeZero L]
    (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) : ℝ :=
  ∫ p, Var[(fun p => f (Y0 p)); kStepThreeSliceLaw E k |
    neighbourSigma (Ym (S := spatialTorus3D L)) (Y1 (S := spatialTorus3D L))] p
    ∂(kStepThreeSliceLaw E k)

/-- `k`-step two-sided gain over the one-sided predictor `(P^k f)(Y_{-k})`. -/
def kStepTwoSidedGain {L : ℕ} [NeZero L]
    (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) : ℝ :=
  ∫ p, ((kStepThreeSliceLaw E k)[(fun p => f (Y0 p)) |
      neighbourSigma (Ym (S := spatialTorus3D L)) (Y1 (S := spatialTorus3D L))] p -
    ((doobMarkovOp E)^[k] f) (Ym p)) ^ 2 ∂(kStepThreeSliceLaw E k)

/-- **Exact `k`-Step Temporal Decomposition:** `D₂^{(k)}(f) = doobDissip E (2*k) f - Gain^{(k)}(f)`. -/
theorem kStepTwoSidedLoss_eq {L : ℕ} [NeZero L]
    (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    kStepTwoSidedLoss E k f = doobDissip E (2 * k) f - kStepTwoSidedGain E k f := by
  have hm := neighbourSigma_le (S := spatialTorus3D L)
    (Ym := Ym (S := spatialTorus3D L)) (Y1 := Y1 (S := spatialTorus3D L))
    (measurable_fst.comp measurable_fst) measurable_snd
  have hpyth := integral_sq_sub_eq_condVar_add hm (memLp_obs_Y0_kStep E k f)
    (memLp_obs_Ym_kStep E k ((doobMarkovOp E)^[k] f))
    (stronglyMeasurable_obs_left (Ym (S := spatialTorus3D L)) (Y1 (S := spatialTorus3D L))
      ((doobMarkovOp E)^[k] f))
  have hres := kStepPredResidual_eq_doobDissip_two_mul E k f
  unfold kStepTwoSidedLoss kStepTwoSidedGain
  linarith

theorem kStepTwoSidedLoss_le_doobDissip {L : ℕ} [NeZero L]
    (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    kStepTwoSidedLoss E k f ≤ doobDissip E (2 * k) f := by
  rw [kStepTwoSidedLoss_eq]
  have hnn : 0 ≤ kStepTwoSidedGain E k f := integral_nonneg fun _ => sq_nonneg _
  linarith

/-- `k`-step fibre conditional variance `E[Var(f(Y₀) | Y_{-k}, Y_{+k}, W(Y₀))]`. -/
def kStepFiberCondVarAvg (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) : ℝ :=
  ∫ p, Var[(fun p => f (Y0 p)); kStepThreeSliceLaw E k | threeSliceFiberSigma b₁ L'] p
    ∂(kStepThreeSliceLaw E k)

/-- `k`-step fibre variance `E[Var(f(Y₀) | W(Y₀))]` on `kStepThreeSliceLaw E k`. -/
def kStepFiberVarAvg (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) : ℝ :=
  ∫ p, Var[(fun p => f (Y0 p)); kStepThreeSliceLaw E k | threeSliceCoarseSigma b₁ L'] p
    ∂(kStepThreeSliceLaw E k)

/-- `k`-step fibre temporal-prediction gain:
`∫ (E[f(Y₀) | Y_{-k}, Y_{+k}, W(Y₀)] - E[f(Y₀) | W(Y₀)])² ∂(kStepThreeSliceLaw E k)`. -/
def kStepFiberTemporalGain (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) : ℝ :=
  ∫ p, ((kStepThreeSliceLaw E k)[(fun p => f (Y0 p)) | threeSliceFiberSigma b₁ L'] p -
      (kStepThreeSliceLaw E k)[(fun p => f (Y0 p)) | threeSliceCoarseSigma b₁ L'] p) ^ 2
    ∂(kStepThreeSliceLaw E k)

/-- **Constant-1 Dominance of `k`-Step Fibre Conditional Variance by `D₂^{(k)}` and `doobDissip E (2*k)`:**
Zero `β`, `L'`, or `b₁` loss! -/
theorem kStepFiberCondVarAvg_le_kStepTwoSidedLoss
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    kStepFiberCondVarAvg E k f ≤ kStepTwoSidedLoss E k f := by
  have hm_nb := neighbourSigma_le (S := spatialTorus3D (b₁ * L'))
    (Ym := Ym (S := spatialTorus3D (b₁ * L'))) (Y1 := Y1 (S := spatialTorus3D (b₁ * L')))
    (measurable_fst.comp measurable_fst) measurable_snd
  have hm_fib := threeSliceFiberSigma_le b₁ L'
  have hle := neighbourSigma_le_threeSliceFiberSigma b₁ L'
  have hX := memLp_obs_Y0_kStep E k f
  have hG : MemLp ((kStepThreeSliceLaw E k)[(fun p => f (Y0 p)) |
      neighbourSigma (Ym (S := spatialTorus3D (b₁ * L'))) (Y1 (S := spatialTorus3D (b₁ * L')))])
      2 (kStepThreeSliceLaw E k) := hX.condExp one_le_two
  have hGm : StronglyMeasurable[threeSliceFiberSigma b₁ L']
      ((kStepThreeSliceLaw E k)[(fun p => f (Y0 p)) |
        neighbourSigma (Ym (S := spatialTorus3D (b₁ * L'))) (Y1 (S := spatialTorus3D (b₁ * L')))]) :=
    stronglyMeasurable_condExp.mono hle
  have hpyth := integral_sq_sub_eq_condVar_add hm_fib hX hG hGm
  have hL : ∫ p, (f (Y0 p) - (kStepThreeSliceLaw E k)[(fun p => f (Y0 p)) |
      neighbourSigma (Ym (S := spatialTorus3D (b₁ * L'))) (Y1 (S := spatialTorus3D (b₁ * L')))] p) ^ 2
      ∂(kStepThreeSliceLaw E k) = kStepTwoSidedLoss E k f := by
    unfold kStepTwoSidedLoss condVar
    rw [integral_condExp hm_nb]; rfl
  unfold kStepFiberCondVarAvg
  have hnn : 0 ≤ ∫ p, ((kStepThreeSliceLaw E k)[(fun p => f (Y0 p)) | threeSliceFiberSigma b₁ L'] p -
      (kStepThreeSliceLaw E k)[(fun p => f (Y0 p)) |
        neighbourSigma (Ym (S := spatialTorus3D (b₁ * L'))) (Y1 (S := spatialTorus3D (b₁ * L')))] p) ^ 2
      ∂(kStepThreeSliceLaw E k) := integral_nonneg fun _ => sq_nonneg _
  linarith

/-- **Exact `k`-Step Block-Parallel Law of Total Variance on the Fibre:**
`kStepFiberVarAvg E k f = kStepFiberCondVarAvg E k f + kStepFiberTemporalGain E k f`. -/
theorem kStepFiberVarAvg_eq_condVar_add_temporalGain
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    kStepFiberVarAvg E k f = kStepFiberCondVarAvg E k f + kStepFiberTemporalGain E k f := by
  have hX := memLp_obs_Y0_kStep E k f
  have hG : MemLp ((kStepThreeSliceLaw E k)[(fun p => f (Y0 p)) | threeSliceCoarseSigma b₁ L'])
      2 (kStepThreeSliceLaw E k) := hX.condExp one_le_two
  have hGm : StronglyMeasurable[threeSliceFiberSigma b₁ L']
      ((kStepThreeSliceLaw E k)[(fun p => f (Y0 p)) | threeSliceCoarseSigma b₁ L']) :=
    stronglyMeasurable_condExp.mono (threeSliceCoarseSigma_le_threeSliceFiberSigma b₁ L')
  have hpyth := integral_sq_sub_eq_condVar_add (threeSliceFiberSigma_le b₁ L') hX hG hGm
  have hL : ∫ p, (f (Y0 p) - (kStepThreeSliceLaw E k)[(fun p => f (Y0 p)) |
      threeSliceCoarseSigma b₁ L'] p) ^ 2 ∂(kStepThreeSliceLaw E k) = kStepFiberVarAvg E k f := by
    unfold kStepFiberVarAvg condVar
    rw [integral_condExp (threeSliceCoarseSigma_le b₁ L')]; rfl
  unfold kStepFiberCondVarAvg kStepFiberTemporalGain
  linarith

/-- **Zero-Volume-Factor Multi-Slice Coercivity Criterion:**
Whenever `kStepFiberTemporalGain E k f ≤ ρsq * kStepFiberVarAvg E k f`,
`(1 - ρsq) * kStepFiberVarAvg E k f ≤ kStepTwoSidedLoss E k f ≤ doobDissip E (2 * k) f`. -/
theorem kStepFiberVarAvg_le_doobDissip_of_temporalGain_le
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    {ρsq : ℝ} (hgain : kStepFiberTemporalGain E k f ≤ ρsq * kStepFiberVarAvg E k f) :
    (1 - ρsq) * kStepFiberVarAvg E k f ≤ kStepTwoSidedLoss E k f ∧
      (1 - ρsq) * kStepFiberVarAvg E k f ≤ doobDissip E (2 * k) f := by
  have hdecomp := kStepFiberVarAvg_eq_condVar_add_temporalGain E k f
  have hle1 := kStepFiberCondVarAvg_le_kStepTwoSidedLoss E k f
  have hle2 := kStepTwoSidedLoss_le_doobDissip E k f
  constructor <;> linarith

/-- Physical-separation instantiation at `k = physTimeSteps s a`. -/
theorem kStepFiberVarAvg_physSep_le_doobDissip
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β) (s a : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    {ρsq : ℝ} (hgain : kStepFiberTemporalGain E (physTimeSteps s a) f ≤
      ρsq * kStepFiberVarAvg E (physTimeSteps s a) f) :
    (1 - ρsq) * kStepFiberVarAvg E (physTimeSteps s a) f ≤
      doobDissip E (2 * physTimeSteps s a) f :=
  (kStepFiberVarAvg_le_doobDissip_of_temporalGain_le E (physTimeSteps s a) f hgain).2

end KStepFiberDecomposition

-- ============================================================================
-- Section 3: Sharp `‖P^k f‖²` Lower Bound & Falsifying Criterion on Actual Wilson Law
-- ============================================================================

section SharpLowerBoundAndFalsification

variable {b₁ L' : ℕ} [NeZero b₁] [NeZero L'] {β : ℝ}

/-- If `f` is fibre-centered (`E[f(Y₀) | W(Y₀)] =ᵐ 0`), then `kStepFiberVarAvg E k f = ‖f‖²_π`. -/
theorem kStepFiberVarAvg_eq_l2NormSq_of_fiberCentered
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    (hcent : (kStepThreeSliceLaw E k)[(fun p => f (Y0 p)) | threeSliceCoarseSigma b₁ L']
      =ᵐ[kStepThreeSliceLaw E k] 0) :
    kStepFiberVarAvg E k f = l2NormSq (groundStateMeasure E) f := by
  unfold kStepFiberVarAvg condVar
  rw [integral_condExp (threeSliceCoarseSigma_le b₁ L')]
  have h1 : ∫ p, ((fun p => f (Y0 p)) p -
      (kStepThreeSliceLaw E k)[(fun p => f (Y0 p)) | threeSliceCoarseSigma b₁ L'] p) ^ 2
      ∂(kStepThreeSliceLaw E k) =
    ∫ p, (f * f) (Y0 p) ∂(kStepThreeSliceLaw E k) := by
    refine integral_congr_ae ?_
    filter_upwards [hcent] with p hp
    change (f (Y0 p) - (kStepThreeSliceLaw E k)[(fun p => f (Y0 p)) | threeSliceCoarseSigma b₁ L'] p) ^ 2 =
      f (Y0 p) * f (Y0 p)
    rw [hp]; change (f (Y0 p) - 0) ^ 2 = _; ring
  change ∫ p, ((fun p => f (Y0 p)) p -
      (kStepThreeSliceLaw E k)[(fun p => f (Y0 p)) | threeSliceCoarseSigma b₁ L'] p) ^ 2
      ∂(kStepThreeSliceLaw E k) = _
  rw [h1, kStepThreeSliceLaw_marg_0 E k (f * f)]
  unfold l2NormSq
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change f U * f U = (f U) ^ 2; ring

/-- **Sharp Lower Bound on `kStepFiberTemporalGain` on the Actual 4D Wilson Law:**
For EVERY fibre-centered bounded measurable `f`,
`‖(doobMarkovOp E)^[k] f‖²_π ≤ kStepFiberTemporalGain E k f` unconditionally!
This isolates where temporal gain is created: any persistence of `f` under `P^k` forces at least
`‖P^k f‖²` of temporal-prediction gain on the fibre. -/
theorem l2NormSq_doobPow_le_kStepFiberTemporalGain
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    (hcent : (kStepThreeSliceLaw E k)[(fun p => f (Y0 p)) | threeSliceCoarseSigma b₁ L']
      =ᵐ[kStepThreeSliceLaw E k] 0) :
    l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[k] f) ≤
      kStepFiberTemporalGain E k f := by
  have hdecomp := kStepFiberVarAvg_eq_condVar_add_temporalGain E k f
  have hvar := kStepFiberVarAvg_eq_l2NormSq_of_fiberCentered E k f hcent
  have hle : kStepFiberCondVarAvg E k f ≤ doobDissip E (2 * k) f :=
    (kStepFiberCondVarAvg_le_kStepTwoSidedLoss E k f).trans (kStepTwoSidedLoss_le_doobDissip E k f)
  have hD : doobDissip E (2 * k) f =
      l2NormSq (groundStateMeasure E) f -
        l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[k] f) := by
    unfold doobDissip
    have hsub := l2Inner_sub_right (groundStateMeasure E) f f ((doobMarkovOp E)^[2 * k] f)
    rw [PhysicalWilsonTransferOperator.l2Inner_self_eq_l2NormSq] at hsub; rw [hsub]
    have h2k : (doobMarkovOp E)^[2 * k] f = (doobMarkovOp E)^[k] ((doobMarkovOp E)^[k] f) := by
      rw [two_mul, Function.iterate_add_apply]
    rw [h2k, doobMarkovOp_pow_selfAdjoint E k f ((doobMarkovOp E)^[k] f), PhysicalWilsonTransferOperator.l2Inner_self_eq_l2NormSq]
  linarith

/-- **Explicit Falsifying Test-Function Criterion on the Actual Wilson Law:**
Any nonzero fibre-centered `f` whose `k`-step persistence satisfies
`lam ^ (2 * k) * ‖f‖² ≤ ‖P^k f‖²` (e.g., an eigenmode `P f = lam • f`) satisfies
`lam ^ (2 * k) * kStepFiberVarAvg E k f ≤ kStepFiberTemporalGain E k f`, and therefore
**falsifies** `kStepFiberTemporalGain E k f ≤ ρsq * kStepFiberVarAvg E k f` whenever `ρsq < lam ^ (2 * k)`. -/
theorem falsifying_slow_mode_temporalGain
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    (hcent : (kStepThreeSliceLaw E k)[(fun p => f (Y0 p)) | threeSliceCoarseSigma b₁ L']
      =ᵐ[kStepThreeSliceLaw E k] 0)
    (hpos : 0 < l2NormSq (groundStateMeasure E) f)
    {lam ρsq : ℝ}
    (hslow : lam ^ (2 * k) * l2NormSq (groundStateMeasure E) f ≤
      l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[k] f))
    (hgap : ρsq < lam ^ (2 * k)) :
    ¬ (kStepFiberTemporalGain E k f ≤ ρsq * kStepFiberVarAvg E k f) := by
  intro hle
  have hvar := kStepFiberVarAvg_eq_l2NormSq_of_fiberCentered E k f hcent
  have hlb := l2NormSq_doobPow_le_kStepFiberTemporalGain E k f hcent
  rw [hvar] at hle
  have hstrict : ρsq * l2NormSq (groundStateMeasure E) f <
      lam ^ (2 * k) * l2NormSq (groundStateMeasure E) f :=
    mul_lt_mul_of_pos_right hgap hpos
  linarith

end SharpLowerBoundAndFalsification

-- ============================================================================
-- Section 4: Exact AR(1) / Gaussian Slow-Time-Scale Diagnostic (Not a Wilson Bound)
-- ============================================================================

section AR1SlowTimeScaleDiagnostic

/-- Gaussian AR(1) `k`-step one-sided loss `1 - λ^{2k}` (unit variance mode). -/
def ar1D1 (k : ℕ) (lam : ℝ) : ℝ := 1 - lam ^ (2 * k)

/-- Gaussian AR(1) `k`-step two-sided conditional variance `(1 - λ^{2k}) / (1 + λ^{2k})`. -/
def ar1D2 (k : ℕ) (lam : ℝ) : ℝ := (1 - lam ^ (2 * k)) / (1 + lam ^ (2 * k))

/-- Gaussian AR(1) `k`-step temporal-prediction gain `2 λ^{2k} / (1 + λ^{2k})`. -/
def ar1Gain (k : ℕ) (lam : ℝ) : ℝ := (2 * lam ^ (2 * k)) / (1 + lam ^ (2 * k))

/-- Exact variance partition `ar1D2 k lam + ar1Gain k lam = 1` for `0 ≤ lam`. -/
theorem ar1D2_add_ar1Gain_eq_one (k : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ar1D2 k lam + ar1Gain k lam = 1 := by
  unfold ar1D2 ar1Gain
  have hden : 0 < 1 + lam ^ (2 * k) := by positivity
  rw [← add_div, div_eq_one_iff_eq hden.ne']
  ring

/-- Helper: `1 - exp(-x) ≤ x` for all `x : ℝ`. -/
lemma one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  have h := Real.add_one_le_exp (-x)
  linarith

/-- **Single-Step (`k = 1`) Failure on a Slow Mode `λ = exp(-1 / b₁)`:**
`ar1D2 1 (exp(-1 / b₁)) ≤ 2 / b₁ → 0` as `b₁ → ∞` (so `ar1Gain 1 (exp(-1 / b₁)) ≥ 1 - 2 / b₁ → 1`). -/
theorem ar1D2_one_le_two_div_blockSide {b₁ : ℕ} (hb : 1 ≤ b₁) :
    ar1D2 1 (Real.exp (-(1 / (b₁ : ℝ)))) ≤ 2 / (b₁ : ℝ) := by
  unfold ar1D2
  have hb_pos : (0 : ℝ) < (b₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : Real.exp (-(1 / (b₁ : ℝ))) ^ (2 * 1) = Real.exp (-(2 / (b₁ : ℝ))) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hpow]
  have hnum : 1 - Real.exp (-(2 / (b₁ : ℝ))) ≤ 2 / (b₁ : ℝ) := one_sub_exp_neg_le (2 / (b₁ : ℝ))
  have hden : 1 ≤ 1 + Real.exp (-(2 / (b₁ : ℝ))) := by linarith [Real.exp_pos (-(2 / (b₁ : ℝ)))]
  calc (1 - Real.exp (-(2 / (b₁ : ℝ)))) / (1 + Real.exp (-(2 / (b₁ : ℝ))))
      ≤ (1 - Real.exp (-(2 / (b₁ : ℝ)))) / 1 :=
        div_le_div_of_nonneg_left (by linarith [Real.exp_le_one_iff.mpr (show -(2 / (b₁ : ℝ)) ≤ 0 by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb_pos.le])])
          (by norm_num) hden
    _ = 1 - Real.exp (-(2 / (b₁ : ℝ))) := div_one _
    _ ≤ 2 / (b₁ : ℝ) := hnum

/-- **Relativistic Physical-Separation Recovery (`k = b₁`, `s = ℓ`):**
At `k = b₁` (`b₁ ≥ 1`) with `lam = exp(-1 / b₁)`, `ar1D2 b₁ lam = (1 - exp(-2)) / (1 + exp(-2)) > 3 / 4`,
strictly positive and completely uniform in `b₁ → ∞`! -/
theorem ar1D2_physSep_ge_three_fourths {b₁ : ℕ} (hb : 1 ≤ b₁) :
    ar1D2 b₁ (Real.exp (-(1 / (b₁ : ℝ)))) = (1 - Real.exp (-2)) / (1 + Real.exp (-2)) ∧
      (3 : ℝ) / 4 < ar1D2 b₁ (Real.exp (-(1 / (b₁ : ℝ)))) := by
  unfold ar1D2
  have hb_ne : (b₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : Real.exp (-(1 / (b₁ : ℝ))) ^ (2 * b₁) = Real.exp (-2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp [hb_ne]
  rw [hpow]
  refine ⟨rfl, ?_⟩
  -- `exp(-2) < 1 / 7` (since `exp(2) > 7`, as `e > 2.718` ⇒ `e^2 > 7.38 > 7`).
  have he2 : (7 : ℝ) < Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hneg2 : Real.exp (-2) < 1 / 7 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
    linarith
  have hden : 0 < 1 + Real.exp (-2) := by positivity
  rw [lt_div_iff₀ hden]
  linarith

/-- **Diffusive Mode Failure at Linear Separation (`k = b₁`, `lam = exp(-1 / b₁²)`):**
For a diffusive mode `ω ~ 1 / b₁²`, linear separation `k = b₁` still yields `ar1D2 b₁ lam ≤ 2 / b₁ → 0`. -/
theorem ar1D2_diffusive_at_linear_sep_le {b₁ : ℕ} (hb : 1 ≤ b₁) :
    ar1D2 b₁ (Real.exp (-(1 / ((b₁ : ℝ) ^ 2)))) ≤ 2 / (b₁ : ℝ) := by
  unfold ar1D2
  have hb_pos : (0 : ℝ) < (b₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_ne : (b₁ : ℝ) ≠ 0 := hb_pos.ne'
  have hpow : Real.exp (-(1 / ((b₁ : ℝ) ^ 2))) ^ (2 * b₁) = Real.exp (-(2 / (b₁ : ℝ))) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp [hb_ne]
  rw [hpow]
  have hnum : 1 - Real.exp (-(2 / (b₁ : ℝ))) ≤ 2 / (b₁ : ℝ) := one_sub_exp_neg_le (2 / (b₁ : ℝ))
  have hden : 1 ≤ 1 + Real.exp (-(2 / (b₁ : ℝ))) := by linarith [Real.exp_pos (-(2 / (b₁ : ℝ)))]
  calc (1 - Real.exp (-(2 / (b₁ : ℝ)))) / (1 + Real.exp (-(2 / (b₁ : ℝ))))
      ≤ (1 - Real.exp (-(2 / (b₁ : ℝ)))) / 1 :=
        div_le_div_of_nonneg_left (by linarith [Real.exp_le_one_iff.mpr (show -(2 / (b₁ : ℝ)) ≤ 0 by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb_pos.le])])
          (by norm_num) hden
    _ = 1 - Real.exp (-(2 / (b₁ : ℝ))) := div_one _
    _ ≤ 2 / (b₁ : ℝ) := hnum

end AR1SlowTimeScaleDiagnostic

end

#print axioms integral_doobKernelPow
#print axioms doobDissip_two_mul_mono
#print axioms kStepPredResidual_eq_doobDissip_two_mul
#print axioms kStepTwoSidedLoss_eq
#print axioms kStepFiberCondVarAvg_le_kStepTwoSidedLoss
#print axioms kStepFiberVarAvg_eq_condVar_add_temporalGain
#print axioms kStepFiberVarAvg_physSep_le_doobDissip
#print axioms l2NormSq_doobPow_le_kStepFiberTemporalGain
#print axioms falsifying_slow_mode_temporalGain
#print axioms ar1D2_physSep_ge_three_fourths
#print axioms ar1D2_diffusive_at_linear_sep_le

end MathIR.YM.SU2MultiSliceFiberTemporalGain
