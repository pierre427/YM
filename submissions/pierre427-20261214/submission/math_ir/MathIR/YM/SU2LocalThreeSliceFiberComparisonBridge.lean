/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Local Three-Slice Fibre Disintegration, Volume-Independent Random-Scan Comparison,
# and Exact Inverse Scan-Rate Obstruction

Lean 4.32.0 / MathIR (`scope: exploratory_research`).

## What This Module Establishes

On the actual stationary 4D `SU(2)` Wilson three-slice law `threeSliceLaw E` (with spatial torus
`spatialTorus3D (b₁ * L')`, coarse straight-link block-spin map `spatialBlockMap b₁ L'`, and
normalized vacuum fibre law `fiberCondLaw E W`), this module proves four kernel-checked results:

1. **Exact `ψ₀`-Free Three-Slice Fibre & Single-Link Disintegration (`Section 1` & `Section 2`):**
   - `threeSliceFiberCondLaw b₁ L' β U_prev U_next W` (`IsProbabilityMeasure`, zero `E.ψ0`
     dependence): the exact regular conditional law of the middle-slice free links `u_free` under
     `threeSliceLaw E` given both neighboring slices `(U_prev, U_next)` and coarse `W`
     (`threeSliceLaw_fiber_disintegration_testing`, `condExp_threeSliceLaw_fiber_eq_ae`).
   - `threeSliceSingleFreeCondLaw b₁ L' β U_prev U_next W e_f u_free` (`IsProbabilityMeasure`,
     zero `E.ψ0` dependence): the single-free-link conditional law on `threeSliceFiberCondLaw`.
   - **Exact smallest collar & volume- and block-independent Haar comparison (`Section 2`):**
     updating `u_free` at `e_f` changes at most `2` fine links (`freeEdgeAffectedFineEdges b₁ L' e_f`,
     or `1` fine link when `freeEdgeClosingOwner b₁ L' e_f = ∅`). Consequently:
     * `pinnedCentralSliceWeight_ratio_ge_of_agree_outside`:
       `exp(-12 |β| |A|) * pinnedCentralSliceWeight U_prev U_next U₀ ≤ pinnedCentralSliceWeight U_prev U_next U₀'`.
     * `threeSliceSingleFreeWeight_ratio_ge`:
       `exp(-24 |β|) * w(g₁) ≤ w(g₂)` (independent of `L'` and `b₁`).
     * `threeSliceSingleFreeCondLaw_depends_only_on_collar`: if two neighbor pairs agree on
       `freeEdgeAffectedFineEdges b₁ L' e_f` and two middle-slice free configurations produce
       identical holonomies on all spatial plaquettes touching `freeEdgeAffectedFineEdges b₁ L' e_f`
       (and identical links on `freeEdgeAffectedFineEdges b₁ L' e_f`), then their
       `threeSliceSingleFreeCondLaw` measures are equal.
     * `threeSliceSingleFreeCondVar_haar_comparison`:
       `exp(-24 |β|) * singleFreeHaarVar ≤ threeSliceSingleFreeCondVar ≤ exp(24 |β|) * singleFreeHaarVar`.

2. **Volume-Independent Local Comparison Beating `exp(24 |β| L³)` (`Section 3`):**
   - `singleFreeCondVar_le_threeSliceSingleFreeCondVar`: pointwise for every `(U_prev, U_next, W, u_free)`
     and every `e_f : FreeEdge b₁ L'`,
     `singleFreeCondVar E W e_f h u_free ≤ exp(48 |β|) * threeSliceSingleFreeCondVar b₁ L' β U_prev U_next W e_f h u_free`
     (completely independent of `L'` and `b₁`).
   - `randScan_dirichlet_le_twoSidedLoss_volUniform`: for `Nonempty (FreeEdge b₁ L')` and every
     bounded measurable `f` on `SpatialConfig (spatialTorus3D (b₁ * L'))`,
     `∫ W, l2Inner (fiberCondLaw E W) (fiberSliceObs b₁ L' f W) (fiberSliceObs b₁ L' f W - fiberRandScan E W (fiberSliceObs b₁ L' f W)) ∂(coarseMarginalLaw E) ≤ exp(48 |β|) * twoSidedLoss E f ≤ exp(48 |β|) * oneSidedLoss E f`.
   - `satFiberForm_two_le_twoSidedLoss_volUniform`:
     `∫ W, satFiberForm E W 2 (fiberSliceObs b₁ L' f W) ∂(coarseMarginalLaw E) ≤ 2 * exp(48 |β|) * twoSidedLoss E f ≤ 2 * exp(48 |β|) * oneSidedLoss E f`.
   - `oneSidedLoss_eq_doobDissip_two`: `oneSidedLoss E f = doobDissip E 2 f`.

3. **Exact Block-Parallel Law-of-Total-Variance Decomposition (`Section 4`):**
   - `threeSliceFiberCondVarAvg_le_twoSidedLoss`:
     `threeSliceFiberCondVarAvg E f ≤ twoSidedLoss E f ≤ oneSidedLoss E f` (constant `1`, zero `β`,
     `L'`, or `b₁` loss).
   - `fiberVarAvg_eq_threeSliceFiberCondVar_add_temporalGain`:
     `∫ W, centeredVar (fiberCondLaw E W) (fiberSliceObs b₁ L' f W) ∂(coarseMarginalLaw E) = threeSliceFiberCondVarAvg E f + fiberTemporalGain E f`.
   - `fiberVarAvg_le_twoSidedLoss_of_temporalGain_le`: if `fiberTemporalGain E f ≤ ρsq * fiberVarAvg`,
     then `(1 - ρsq) * fiberVarAvg ≤ twoSidedLoss E f ≤ oneSidedLoss E f`.

4. **Explicit Inverse Scan-Rate Obstruction (`Section 5`):**
   - `unnormalized_dirichlet_le_card_freeEdge_mul_twoSidedLoss`: pulling the volume-independent
     `fiberRandScan` bound back to the unnormalized `fiberHeatBathDirichlet` (needed by a fibre
     Poincaré inequality) multiplies by `Fintype.card (FreeEdge b₁ L') = 3 * (b₁ * L') ^ 3 - 3 * L' ^ 3`.
   - `unnormalized_dirichlet_inverse_scanRate_obstruction`: packages the exact `b₁ → ∞` divergence
     of `fiberHaarDirichlet` on `productMode Finset.univ χ` alongside the universal bound
     `twoSidedLoss E f ≤ oneSidedLoss E f = doobDissip E 2 f ≤ 2 * l2NormSq (groundStateMeasure E) f`.

## What This Module Does NOT Establish

- It does **NOT** prove a cutoff- or block-uniform bound `fiberTemporalGain E f ≤ ρsq * fiberVarAvg`
  with `ρsq < 1` (that temporal-prediction contraction on the fibre remains **OPEN**).
- It does **NOT** prove a gauge-fixed fibre Poincaré inequality on `fiberCondLaw E W` (tracked
  separately under `seq 3950`).
- It does **NOT** establish a continuum or physical-scale mass gap for 4D `SU(2)` Yang–Mills.
- It does **NOT** verify any `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2FiberProjectionHeatBathBridge
import MathIR.YM.SU2ThreeSlicePinnedDisintegrationBridge
import MathIR.YM.SU2ThreeSliceTemporalComparatorBridge

set_option maxHeartbeats 1200000
set_option autoImplicit false

namespace MathIR.YM.SU2LocalThreeSliceFiberComparison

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
open MathIR.YM.SU2PinnedSliceHGRRelay
open MathIR.YM.SU2ThreeSlicePinnedDisintegration
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2ThreeSliceTemporalComparator
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2VolumeUniformLocalDoobEscape
open MathIR.YM.SU2FirstScaleIncrementCoercivity
open MathIR.YM.SU2StraightLinkFiberDisintegration
open MathIR.YM.SU2StraightLinkFiberDirichlet
open MathIR.YM.SU2FiberEnergyToDoobSaturation
open MathIR.YM.SU2FiberProjectionHeatBath

noncomputable section

/-- Slice a bounded measurable observable `f` on `SpatialConfig (spatialTorus3D (b₁ * L'))`
onto the straight-link fibre `FreeConfig b₁ L'` at fixed coarse configuration `W`. -/
def fiberSliceObs (b₁ L' : ℕ) [NeZero b₁] [NeZero L']
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    (W : SpatialConfig (spatialTorus3D L')) : BoundedMeasurableObs (FreeConfig b₁ L') where
  toFun u_free := f (fiberCoordEquiv b₁ L' (W, u_free))
  measurable' := f.measurable'.comp
    ((fiberCoordEquiv b₁ L').measurable.comp (measurable_const.prodMk measurable_id))
  bounded' := by
    obtain ⟨M, hM⟩ := f.bounded'
    exact ⟨M, fun u => hM _⟩

/-- Generic measurability of `pinnedCentralSliceWeight` via `Finset.measurable_sum` (zero `whnf` overhead). -/
lemma measurable_pinnedCentralSliceWeight_comp {X : Type*} [MeasurableSpace X]
    (S : SpatialSlice) (β : ℝ)
    {g₁ g₂ g₃ : X → SpatialConfig S}
    (h₁ : Measurable g₁) (h₂ : Measurable g₂) (h₃ : Measurable g₃) :
    Measurable (fun x => pinnedCentralSliceWeight S β (g₁ x) (g₂ x) (g₃ x)) := by
  unfold pinnedCentralSliceWeight
  refine Real.continuous_exp.measurable.comp ?_
  refine ((measurable_const.mul ?_).add (measurable_const.mul ?_)).add (measurable_const.mul ?_)
  · unfold spatialWilsonAction
    refine Finset.measurable_sum _ fun p _ =>
      continuous_halfReTr.measurable.comp ((measurable_plaqHolonomy S p).comp h₃)
  · unfold interSliceKinetic
    refine Finset.measurable_sum _ fun e _ =>
      continuous_halfReTr.measurable.comp
        (((measurable_pi_apply e).comp h₁).mul (((measurable_pi_apply e).comp h₃).inv))
  · unfold interSliceKinetic
    refine Finset.measurable_sum _ fun e _ =>
      continuous_halfReTr.measurable.comp
        (((measurable_pi_apply e).comp h₃).mul (((measurable_pi_apply e).comp h₂).inv))

/-- `l2Inner μ h h = l2NormSq μ h` (`h u * h u = (h u) ^ 2`). -/
lemma l2Inner_self_eq_l2NormSq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h : BoundedMeasurableObs Ω) :
    l2Inner μ h h = l2NormSq μ h := by
  unfold l2Inner l2NormSq
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only; ring

-- ============================================================================
-- Section 1: Exact `ψ₀`-Free Three-Slice Fibre Disintegration
-- ============================================================================

section ThreeSliceFiberDisintegration

variable {b₁ L' : ℕ} [NeZero b₁] [NeZero L'] {β : ℝ}

/-- Parameter space `((U_prev, U_next), W)` for the three-slice fibre disintegration. -/
abbrev ThreeSliceFiberParam (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] : Type :=
  (SpatialConfig (spatialTorus3D (b₁ * L')) × SpatialConfig (spatialTorus3D (b₁ * L'))) ×
    SpatialConfig (spatialTorus3D L')

/-- Product Haar probability measure on `ThreeSliceFiberParam b₁ L'`. -/
def threeSliceFiberParamHaar (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] :
    Measure (ThreeSliceFiberParam b₁ L') :=
  ((sliceHaar (spatialTorus3D (b₁ * L'))).prod (sliceHaar (spatialTorus3D (b₁ * L')))).prod
    (sliceHaar (spatialTorus3D L'))

instance isProbabilityMeasure_threeSliceFiberParamHaar (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] :
    IsProbabilityMeasure (threeSliceFiberParamHaar b₁ L') := by
  unfold threeSliceFiberParamHaar; infer_instance

/-- Exact measurable equivalence splitting `ThreeSliceConfig (spatialTorus3D (b₁ * L'))` into
`(((U_prev, U_next), W), u_free)` via `fiberCoordEquiv b₁ L'`. -/
def threeSliceFiberEquiv (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] :
    ThreeSliceConfig (spatialTorus3D (b₁ * L')) ≃ᵐ
      ThreeSliceFiberParam b₁ L' × FreeConfig b₁ L' where
  toFun p :=
    let wu := (fiberCoordEquiv b₁ L').symm (Y0 p)
    (((Ym p, Y1 p), wu.1), wu.2)
  invFun q := ((q.1.1.1, fiberCoordEquiv b₁ L' (q.1.2, q.2)), q.1.1.2)
  left_inv p := by
    rcases p with ⟨⟨U_prev, U0⟩, U_next⟩
    change ((U_prev, fiberCoordEquiv b₁ L' ((fiberCoordEquiv b₁ L').symm U0)), U_next) = _
    rw [MeasurableEquiv.apply_symm_apply]
  right_inv q := by
    rcases q with ⟨⟨⟨U_prev, U_next⟩, W⟩, u_free⟩
    change (((U_prev, U_next), ((fiberCoordEquiv b₁ L').symm (fiberCoordEquiv b₁ L' (W, u_free))).1),
      ((fiberCoordEquiv b₁ L').symm (fiberCoordEquiv b₁ L' (W, u_free))).2) = _
    rw [MeasurableEquiv.symm_apply_apply]
  measurable_toFun := by
    have hY0 : Measurable (fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) =>
        (fiberCoordEquiv b₁ L').symm (Y0 p)) :=
      (fiberCoordEquiv b₁ L').symm.measurable.comp (measurable_snd.comp measurable_fst)
    exact ((((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_fst.comp hY0)).prodMk (measurable_snd.comp hY0))
  measurable_invFun := by
    have hU0 : Measurable (fun q : ThreeSliceFiberParam b₁ L' × FreeConfig b₁ L' =>
        fiberCoordEquiv b₁ L' (q.1.2, q.2)) :=
      (fiberCoordEquiv b₁ L').measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk hU0).prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_fst))

/-- `threeSliceFiberEquiv` preserves the Haar product measure. -/
theorem measurePreserving_threeSliceFiberEquiv (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] :
    MeasurePreserving (threeSliceFiberEquiv b₁ L')
      (threeSliceHaar (spatialTorus3D (b₁ * L')))
      ((threeSliceFiberParamHaar b₁ L').prod (freeHaar b₁ L')) := by
  have hmp_symm : MeasurePreserving (fiberCoordEquiv b₁ L').symm
      (sliceHaar (spatialTorus3D (b₁ * L')))
      ((sliceHaar (spatialTorus3D L')).prod (freeHaar b₁ L')) :=
    (measurePreserving_fiberCoordEquiv b₁ L').symm
  -- Compose product-swap/reassociation measure-preserving equivalences with `hmp_symm`.
  have h1 : MeasurePreserving
      (fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) =>
        ((Ym p, Y1 p), Y0 p))
      (threeSliceHaar (spatialTorus3D (b₁ * L')))
      (((sliceHaar (spatialTorus3D (b₁ * L'))).prod (sliceHaar (spatialTorus3D (b₁ * L')))).prod
        (sliceHaar (spatialTorus3D (b₁ * L')))) := by
    have hA := MeasureTheory.measurePreserving_prodAssoc
      (sliceHaar (spatialTorus3D (b₁ * L')))
      (sliceHaar (spatialTorus3D (b₁ * L')))
      (sliceHaar (spatialTorus3D (b₁ * L')))
    have hswap := (MeasurePreserving.id (sliceHaar (spatialTorus3D (b₁ * L')))).prod
      (Measure.measurePreserving_swap
        (μ := sliceHaar (spatialTorus3D (b₁ * L')))
        (ν := sliceHaar (spatialTorus3D (b₁ * L'))))
    have hassoc := (MeasureTheory.measurePreserving_prodAssoc
      (sliceHaar (spatialTorus3D (b₁ * L')))
      (sliceHaar (spatialTorus3D (b₁ * L')))
      (sliceHaar (spatialTorus3D (b₁ * L')))).symm
    have hcomp := (hassoc.comp hswap).comp hA
    have heq : (fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) => ((Ym p, Y1 p), Y0 p)) =
        (⇑MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap) ∘ ⇑MeasurableEquiv.prodAssoc := by
      funext ⟨⟨a, b⟩, c⟩; rfl
    rwa [heq]
  have h2 := ((MeasurePreserving.id
    ((sliceHaar (spatialTorus3D (b₁ * L'))).prod (sliceHaar (spatialTorus3D (b₁ * L'))))).prod hmp_symm).comp h1
  have h3 := (MeasureTheory.measurePreserving_prodAssoc
    ((sliceHaar (spatialTorus3D (b₁ * L'))).prod (sliceHaar (spatialTorus3D (b₁ * L'))))
    (sliceHaar (spatialTorus3D L'))
    (freeHaar b₁ L')).symm.comp h2
  have hfun : (⇑(threeSliceFiberEquiv b₁ L')) =
      ⇑MeasurableEquiv.prodAssoc.symm ∘ Prod.map id ⇑(fiberCoordEquiv b₁ L').symm ∘
        fun p => ((Ym p, Y1 p), Y0 p) := by
    funext ⟨⟨a, b⟩, c⟩; rfl
  rw [hfun]
  exact h3

/-- Projection `p ↦ ((U_prev, U_next), spatialBlockMap b₁ L' U₀)` from `ThreeSliceConfig`. -/
def threeSliceFiberProj (b₁ L' : ℕ) [NeZero b₁] [NeZero L']
    (p : ThreeSliceConfig (spatialTorus3D (b₁ * L'))) : ThreeSliceFiberParam b₁ L' :=
  ((Ym p, Y1 p), spatialBlockMap b₁ L' (Y0 p))

lemma threeSliceFiberProj_eq_fst (p : ThreeSliceConfig (spatialTorus3D (b₁ * L'))) :
    threeSliceFiberProj b₁ L' p = (threeSliceFiberEquiv b₁ L' p).1 := by
  unfold threeSliceFiberProj threeSliceFiberEquiv
  dsimp only [MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  congr 1
  exact (fiberCoordEquiv_symm_fst b₁ L' (Y0 p)).symm

lemma measurable_threeSliceFiberProj (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] :
    Measurable (threeSliceFiberProj b₁ L') := by
  have heq : threeSliceFiberProj b₁ L' = Prod.fst ∘ threeSliceFiberEquiv b₁ L' := by
    funext p; exact threeSliceFiberProj_eq_fst p
  rw [heq]
  exact measurable_fst.comp (threeSliceFiberEquiv b₁ L').measurable

/-- Sub-σ-algebra `σ(Y₋, Y₊, W(Y₀))` on `ThreeSliceConfig (spatialTorus3D (b₁ * L'))`. -/
@[implicit_reducible]
def threeSliceFiberSigma (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] :
    MeasurableSpace (ThreeSliceConfig (spatialTorus3D (b₁ * L'))) :=
  MeasurableSpace.comap (threeSliceFiberProj b₁ L') inferInstance

lemma threeSliceFiberSigma_le (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] :
    threeSliceFiberSigma b₁ L' ≤
      (inferInstance : MeasurableSpace (ThreeSliceConfig (spatialTorus3D (b₁ * L')))) :=
  (measurable_threeSliceFiberProj b₁ L').comap_le

lemma neighbourSigma_le_threeSliceFiberSigma (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] :
    neighbourSigma (Ym (S := spatialTorus3D (b₁ * L'))) (Y1 (S := spatialTorus3D (b₁ * L'))) ≤
      threeSliceFiberSigma b₁ L' := by
  have hfac : (fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) => (Ym p, Y1 p)) =
      Prod.fst ∘ threeSliceFiberProj b₁ L' := rfl
  unfold neighbourSigma threeSliceFiberSigma
  rw [hfac, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le

/-- Coarse-only sub-σ-algebra `σ(W(Y₀))` on `ThreeSliceConfig (spatialTorus3D (b₁ * L'))`. -/
@[implicit_reducible]
def threeSliceCoarseSigma (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] :
    MeasurableSpace (ThreeSliceConfig (spatialTorus3D (b₁ * L'))) :=
  MeasurableSpace.comap (fun p => spatialBlockMap b₁ L' (Y0 p)) inferInstance

lemma threeSliceCoarseSigma_le_threeSliceFiberSigma (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] :
    threeSliceCoarseSigma b₁ L' ≤ threeSliceFiberSigma b₁ L' := by
  have hfac : (fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) => spatialBlockMap b₁ L' (Y0 p)) =
      Prod.snd ∘ threeSliceFiberProj b₁ L' := rfl
  unfold threeSliceCoarseSigma threeSliceFiberSigma
  rw [hfac, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_snd.comap_le

lemma threeSliceCoarseSigma_le (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] :
    threeSliceCoarseSigma b₁ L' ≤
      (inferInstance : MeasurableSpace (ThreeSliceConfig (spatialTorus3D (b₁ * L')))) :=
  (threeSliceCoarseSigma_le_threeSliceFiberSigma b₁ L').trans (threeSliceFiberSigma_le b₁ L')

/-- **Exact `ψ₀`-free three-slice fibre weight** on `FreeConfig b₁ L'`:
`pinnedCentralSliceWeight (spatialTorus3D (b₁ * L')) β U_prev U_next (fiberCoordEquiv b₁ L' (W, u_free))`. -/
def threeSliceFiberWeight (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] (β : ℝ)
    (θ : ThreeSliceFiberParam b₁ L') (u_free : FreeConfig b₁ L') : ℝ :=
  pinnedCentralSliceWeight (spatialTorus3D (b₁ * L')) β θ.1.1 θ.1.2
    (fiberCoordEquiv b₁ L' (θ.2, u_free))

lemma threeSliceFiberWeight_pos (θ : ThreeSliceFiberParam b₁ L') (u_free : FreeConfig b₁ L') :
    0 < threeSliceFiberWeight b₁ L' β θ u_free :=
  pinnedCentralSliceWeight_pos _ _ _ _ _

lemma measurable_threeSliceFiberWeight_joint (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] (β : ℝ) :
    Measurable (fun q : ThreeSliceFiberParam b₁ L' × FreeConfig b₁ L' =>
      threeSliceFiberWeight b₁ L' β q.1 q.2) := by
  unfold threeSliceFiberWeight
  exact measurable_pinnedCentralSliceWeight_comp (spatialTorus3D (b₁ * L')) β
    (measurable_fst.comp (measurable_fst.comp measurable_fst))
    (measurable_snd.comp (measurable_fst.comp measurable_fst))
    ((fiberCoordEquiv b₁ L').measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

lemma measurable_threeSliceFiberWeight_fiber (θ : ThreeSliceFiberParam b₁ L') :
    Measurable (fun u_free : FreeConfig b₁ L' => threeSliceFiberWeight b₁ L' β θ u_free) := by
  unfold threeSliceFiberWeight
  exact measurable_pinnedCentralSliceWeight_comp (spatialTorus3D (b₁ * L')) β
    measurable_const measurable_const
    ((fiberCoordEquiv b₁ L').measurable.comp (measurable_const.prodMk measurable_id))

lemma threeSliceFiberWeight_le_upper (θ : ThreeSliceFiberParam b₁ L') (u_free : FreeConfig b₁ L') :
    threeSliceFiberWeight b₁ L' β θ u_free ≤
      Real.exp (|β| * (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ) +
        2 * |β| * (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ)) := by
  unfold threeSliceFiberWeight pinnedCentralSliceWeight
  apply Real.exp_le_exp.mpr
  have h1 : |spatialWilsonAction (spatialTorus3D (b₁ * L'))
      (fiberCoordEquiv b₁ L' (θ.2, u_free))| ≤
      (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ) := by
    unfold spatialWilsonAction
    calc |∑ p : (spatialTorus3D (b₁ * L')).Plaq,
            halfReTr (plaqHolonomy (spatialTorus3D (b₁ * L'))
              (fiberCoordEquiv b₁ L' (θ.2, u_free)) p)|
        ≤ ∑ p : (spatialTorus3D (b₁ * L')).Plaq,
            |halfReTr (plaqHolonomy (spatialTorus3D (b₁ * L'))
              (fiberCoordEquiv b₁ L' (θ.2, u_free)) p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : (spatialTorus3D (b₁ * L')).Plaq, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => abs_le.mpr (halfReTr_mem_Icc _)
      _ = (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ) := by simp
  have h2 : |interSliceKinetic (spatialTorus3D (b₁ * L')) θ.1.1
      (fiberCoordEquiv b₁ L' (θ.2, u_free))| ≤
      (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ) := by
    unfold interSliceKinetic
    calc |∑ e : (spatialTorus3D (b₁ * L')).Edge,
            halfReTr (θ.1.1 e * (fiberCoordEquiv b₁ L' (θ.2, u_free) e)⁻¹)|
        ≤ ∑ e : (spatialTorus3D (b₁ * L')).Edge,
            |halfReTr (θ.1.1 e * (fiberCoordEquiv b₁ L' (θ.2, u_free) e)⁻¹)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : (spatialTorus3D (b₁ * L')).Edge, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => abs_le.mpr (halfReTr_mem_Icc _)
      _ = (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ) := by simp
  have h3 : |interSliceKinetic (spatialTorus3D (b₁ * L'))
      (fiberCoordEquiv b₁ L' (θ.2, u_free)) θ.1.2| ≤
      (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ) := by
    unfold interSliceKinetic
    calc |∑ e : (spatialTorus3D (b₁ * L')).Edge,
            halfReTr (fiberCoordEquiv b₁ L' (θ.2, u_free) e * (θ.1.2 e)⁻¹)|
        ≤ ∑ e : (spatialTorus3D (b₁ * L')).Edge,
            |halfReTr (fiberCoordEquiv b₁ L' (θ.2, u_free) e * (θ.1.2 e)⁻¹)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : (spatialTorus3D (b₁ * L')).Edge, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => abs_le.mpr (halfReTr_mem_Icc _)
      _ = (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ) := by simp
  have hb1 : β * spatialWilsonAction (spatialTorus3D (b₁ * L'))
      (fiberCoordEquiv b₁ L' (θ.2, u_free)) ≤
      |β| * (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg β))
  have hb2 : β * interSliceKinetic (spatialTorus3D (b₁ * L')) θ.1.1
      (fiberCoordEquiv b₁ L' (θ.2, u_free)) ≤
      |β| * (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg β))
  have hb3 : β * interSliceKinetic (spatialTorus3D (b₁ * L'))
      (fiberCoordEquiv b₁ L' (θ.2, u_free)) θ.1.2 ≤
      |β| * (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg β))
  linarith

lemma threeSliceFiberWeight_ge_lower (θ : ThreeSliceFiberParam b₁ L') (u_free : FreeConfig b₁ L') :
    Real.exp (-(|β| * (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ) +
        2 * |β| * (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ))) ≤
      threeSliceFiberWeight b₁ L' β θ u_free := by
  unfold threeSliceFiberWeight pinnedCentralSliceWeight
  apply Real.exp_le_exp.mpr
  have h1 : |spatialWilsonAction (spatialTorus3D (b₁ * L'))
      (fiberCoordEquiv b₁ L' (θ.2, u_free))| ≤
      (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ) := by
    unfold spatialWilsonAction
    calc |∑ p : (spatialTorus3D (b₁ * L')).Plaq,
            halfReTr (plaqHolonomy (spatialTorus3D (b₁ * L'))
              (fiberCoordEquiv b₁ L' (θ.2, u_free)) p)|
        ≤ ∑ p : (spatialTorus3D (b₁ * L')).Plaq,
            |halfReTr (plaqHolonomy (spatialTorus3D (b₁ * L'))
              (fiberCoordEquiv b₁ L' (θ.2, u_free)) p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : (spatialTorus3D (b₁ * L')).Plaq, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => abs_le.mpr (halfReTr_mem_Icc _)
      _ = (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ) := by simp
  have h2 : |interSliceKinetic (spatialTorus3D (b₁ * L')) θ.1.1
      (fiberCoordEquiv b₁ L' (θ.2, u_free))| ≤
      (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ) := by
    unfold interSliceKinetic
    calc |∑ e : (spatialTorus3D (b₁ * L')).Edge,
            halfReTr (θ.1.1 e * (fiberCoordEquiv b₁ L' (θ.2, u_free) e)⁻¹)|
        ≤ ∑ e : (spatialTorus3D (b₁ * L')).Edge,
            |halfReTr (θ.1.1 e * (fiberCoordEquiv b₁ L' (θ.2, u_free) e)⁻¹)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : (spatialTorus3D (b₁ * L')).Edge, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => abs_le.mpr (halfReTr_mem_Icc _)
      _ = (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ) := by simp
  have h3 : |interSliceKinetic (spatialTorus3D (b₁ * L'))
      (fiberCoordEquiv b₁ L' (θ.2, u_free)) θ.1.2| ≤
      (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ) := by
    unfold interSliceKinetic
    calc |∑ e : (spatialTorus3D (b₁ * L')).Edge,
            halfReTr (fiberCoordEquiv b₁ L' (θ.2, u_free) e * (θ.1.2 e)⁻¹)|
        ≤ ∑ e : (spatialTorus3D (b₁ * L')).Edge,
            |halfReTr (fiberCoordEquiv b₁ L' (θ.2, u_free) e * (θ.1.2 e)⁻¹)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : (spatialTorus3D (b₁ * L')).Edge, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => abs_le.mpr (halfReTr_mem_Icc _)
      _ = (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ) := by simp
  have hb1 : -(|β| * (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ)) ≤
      β * spatialWilsonAction (spatialTorus3D (b₁ * L'))
        (fiberCoordEquiv b₁ L' (θ.2, u_free)) := by
    have := neg_abs_le (β * spatialWilsonAction (spatialTorus3D (b₁ * L'))
      (fiberCoordEquiv b₁ L' (θ.2, u_free)))
    rw [abs_mul] at this
    linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg β)]
  have hb2 : -(|β| * (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ)) ≤
      β * interSliceKinetic (spatialTorus3D (b₁ * L')) θ.1.1
        (fiberCoordEquiv b₁ L' (θ.2, u_free)) := by
    have := neg_abs_le (β * interSliceKinetic (spatialTorus3D (b₁ * L')) θ.1.1
      (fiberCoordEquiv b₁ L' (θ.2, u_free)))
    rw [abs_mul] at this
    linarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg β)]
  have hb3 : -(|β| * (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ)) ≤
      β * interSliceKinetic (spatialTorus3D (b₁ * L'))
        (fiberCoordEquiv b₁ L' (θ.2, u_free)) θ.1.2 := by
    have := neg_abs_le (β * interSliceKinetic (spatialTorus3D (b₁ * L'))
      (fiberCoordEquiv b₁ L' (θ.2, u_free)) θ.1.2)
    rw [abs_mul] at this
    linarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg β)]
  linarith

lemma integrable_threeSliceFiberWeight (θ : ThreeSliceFiberParam b₁ L') :
    Integrable (fun u_free => threeSliceFiberWeight b₁ L' β θ u_free) (freeHaar b₁ L') := by
  refine Integrable.of_bound (measurable_threeSliceFiberWeight_fiber (β := β) θ).aestronglyMeasurable
    (Real.exp (|β| * (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ) +
      2 * |β| * (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ)))
    (Eventually.of_forall fun u_free => ?_)
  rw [Real.norm_of_nonneg (threeSliceFiberWeight_pos θ u_free).le]
  exact threeSliceFiberWeight_le_upper θ u_free

/-- Exact `ψ₀`-free three-slice fibre partition function `Z₃(U_prev, U_next, W)`. -/
def threeSliceFiberZ (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] (β : ℝ)
    (θ : ThreeSliceFiberParam b₁ L') : ℝ :=
  ∫ u_free, threeSliceFiberWeight b₁ L' β θ u_free ∂(freeHaar b₁ L')

lemma threeSliceFiberZ_pos (θ : ThreeSliceFiberParam b₁ L') :
    0 < threeSliceFiberZ b₁ L' β θ := by
  unfold threeSliceFiberZ
  have hlb : Real.exp (-(|β| * (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ) +
        2 * |β| * (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ))) ≤
      ∫ u_free, threeSliceFiberWeight b₁ L' β θ u_free ∂(freeHaar b₁ L') := by
    calc _ = ∫ _u, Real.exp (-(|β| * (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ) +
                2 * |β| * (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ))) ∂(freeHaar b₁ L') := by
            simp [probReal_univ]
      _ ≤ _ := integral_mono (integrable_const _) (integrable_threeSliceFiberWeight θ)
            fun u => threeSliceFiberWeight_ge_lower θ u
  exact lt_of_lt_of_le (Real.exp_pos _) hlb

lemma measurable_threeSliceFiberZ (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] (β : ℝ) :
    Measurable (threeSliceFiberZ b₁ L' β) := by
  unfold threeSliceFiberZ
  exact (show StronglyMeasurable (Function.uncurry (threeSliceFiberWeight b₁ L' β)) from
    (measurable_threeSliceFiberWeight_joint b₁ L' β).stronglyMeasurable).integral_prod_right.measurable

/-- **Exact `ψ₀`-free three-slice fibre conditional probability law** on `FreeConfig b₁ L'`:
the normalized Haar density `threeSliceFiberWeight / threeSliceFiberZ`. -/
def threeSliceFiberCondLaw (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] (β : ℝ)
    (θ : ThreeSliceFiberParam b₁ L') : Measure (FreeConfig b₁ L') :=
  (freeHaar b₁ L').withDensity fun u_free =>
    ENNReal.ofReal (threeSliceFiberWeight b₁ L' β θ u_free / threeSliceFiberZ b₁ L' β θ)

instance isProbabilityMeasure_threeSliceFiberCondLaw (θ : ThreeSliceFiberParam b₁ L') :
    IsProbabilityMeasure (threeSliceFiberCondLaw b₁ L' β θ) := by
  constructor
  unfold threeSliceFiberCondLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun u_free => threeSliceFiberWeight b₁ L' β θ u_free /
      threeSliceFiberZ b₁ L' β θ) (freeHaar b₁ L') :=
    (integrable_threeSliceFiberWeight θ).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun u => div_nonneg (threeSliceFiberWeight_pos θ u).le
      (threeSliceFiberZ_pos θ).le)]
  rw [integral_div, show ∫ u, threeSliceFiberWeight b₁ L' β θ u ∂(freeHaar b₁ L') =
      threeSliceFiberZ b₁ L' β θ from rfl, div_self (threeSliceFiberZ_pos θ).ne', ENNReal.ofReal_one]

lemma integral_threeSliceFiberCondLaw (θ : ThreeSliceFiberParam b₁ L') {h : FreeConfig b₁ L' → ℝ} :
    ∫ u_free, h u_free ∂(threeSliceFiberCondLaw b₁ L' β θ) =
      ∫ u_free, (threeSliceFiberWeight b₁ L' β θ u_free / threeSliceFiberZ b₁ L' β θ) *
        h u_free ∂(freeHaar b₁ L') := by
  unfold threeSliceFiberCondLaw
  have hm : Measurable (fun u_free => ENNReal.ofReal
      (threeSliceFiberWeight b₁ L' β θ u_free / threeSliceFiberZ b₁ L' β θ)) :=
    ENNReal.measurable_ofReal.comp ((measurable_threeSliceFiberWeight_fiber θ).div_const _)
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal
    (div_nonneg (threeSliceFiberWeight_pos θ u).le (threeSliceFiberZ_pos θ).le)]

/-- Exact `threeSliceLaw E` disintegration onto `threeSliceFiberCondLaw`:
for every bounded measurable `F : ThreeSliceConfig → ℝ`,
`∫ p, F p ∂(threeSliceLaw E) = ∫ p, (∫ u_free, F (((Ym p, fiberCoordEquiv (W, u_free)), Y1 p)) ∂(threeSliceFiberCondLaw ...)) ∂(threeSliceLaw E)`. -/
theorem threeSliceLaw_fiber_disintegration_testing
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    {s : Set (ThreeSliceConfig (spatialTorus3D (b₁ * L')))}
    (hs : MeasurableSet[threeSliceFiberSigma b₁ L'] s)
    {F : ThreeSliceConfig (spatialTorus3D (b₁ * L')) → ℝ}
    (hFm : Measurable F) (hFb : ∃ M : ℝ, ∀ p, |F p| ≤ M) :
    ∫ p in s, (∫ u_free, F ((threeSliceFiberEquiv b₁ L').symm (threeSliceFiberProj b₁ L' p, u_free))
        ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p))) ∂(threeSliceLaw E) =
      ∫ p in s, F p ∂(threeSliceLaw E) := by
  classical
  rcases hs with ⟨t, ht, rfl⟩
  obtain ⟨M, hM⟩ := hFb
  set e := threeSliceFiberEquiv b₁ L'
  have hs_meas : MeasurableSet (threeSliceFiberProj b₁ L' ⁻¹' t) :=
    (measurable_threeSliceFiberProj b₁ L') ht
  -- Rewrite both sides via `integral_threeSliceLaw_eq_haar` and `measurePreserving_threeSliceFiberEquiv`.
  have hmp := measurePreserving_threeSliceFiberEquiv b₁ L'
  have h_inv_dens : ∀ q : ThreeSliceFiberParam b₁ L' × FreeConfig b₁ L',
      threeSliceDensity E (e.symm q) =
        threeSliceOuterFactor E q.1.1.1 q.1.1.2 * threeSliceFiberWeight b₁ L' β q.1 q.2 := by
    intro ⟨⟨⟨U_prev, U_next⟩, W⟩, u_free⟩
    rfl
  -- Measurability of the fibre conditional expectation
  have hG_m : Measurable (fun θ : ThreeSliceFiberParam b₁ L' =>
      ∫ u_free, F (e.symm (θ, u_free)) ∂(threeSliceFiberCondLaw b₁ L' β θ)) := by
    have heq : (fun θ : ThreeSliceFiberParam b₁ L' =>
        ∫ u_free, F (e.symm (θ, u_free)) ∂(threeSliceFiberCondLaw b₁ L' β θ)) =
      fun θ => (threeSliceFiberZ b₁ L' β θ)⁻¹ *
        ∫ u_free, threeSliceFiberWeight b₁ L' β θ u_free * F (e.symm (θ, u_free)) ∂(freeHaar b₁ L') := by
      ext θ
      rw [integral_threeSliceFiberCondLaw, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only; ring
    rw [heq]
    refine (measurable_threeSliceFiberZ b₁ L' β).inv.mul ?_
    exact (show StronglyMeasurable (Function.uncurry fun θ u_free =>
        threeSliceFiberWeight b₁ L' β θ u_free * F (e.symm (θ, u_free))) from
      ((measurable_threeSliceFiberWeight_joint b₁ L' β).mul
        (hFm.comp e.symm.measurable)).stronglyMeasurable).integral_prod_right.measurable
  -- Bound the RHS integrand via `threeSliceLaw_eq_withDensity_haar`.
  have hdens_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, threeSliceDensity E p ≤ C := by
    obtain ⟨Mψ, hMψ⟩ := E.ψ0.bounded'
    refine ⟨(E.r0 ^ 2)⁻¹ * (max Mψ 0) ^ 2 *
      Real.exp (2 * |β| * (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ) +
        2 * |β| * (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ)), by positivity, fun p => ?_⟩
    unfold threeSliceDensity threeSliceOuterFactor
    have hψ1 : E.ψ0 (Ym p) ≤ max Mψ 0 :=
      (le_abs_self _).trans ((hMψ (Ym p)).trans (le_max_left Mψ 0))
    have hψ2 : E.ψ0 (Y1 p) ≤ max Mψ 0 :=
      (le_abs_self _).trans ((hMψ (Y1 p)).trans (le_max_left Mψ 0))
    have hψprod : (E.r0 ^ 2)⁻¹ * E.ψ0 (Ym p) * E.ψ0 (Y1 p) ≤
        (E.r0 ^ 2)⁻¹ * (max Mψ 0) ^ 2 := by
      have h12 : E.ψ0 (Ym p) * E.ψ0 (Y1 p) ≤ (max Mψ 0) ^ 2 := by
        rw [sq]; exact mul_le_mul hψ1 hψ2 (E.ψ0_pos _).le (le_max_right Mψ 0)
      have hr : 0 ≤ (E.r0 ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
      calc (E.r0 ^ 2)⁻¹ * E.ψ0 (Ym p) * E.ψ0 (Y1 p)
          = (E.r0 ^ 2)⁻¹ * (E.ψ0 (Ym p) * E.ψ0 (Y1 p)) := by ring
        _ ≤ (E.r0 ^ 2)⁻¹ * (max Mψ 0) ^ 2 := mul_le_mul_of_nonneg_left h12 hr
    have hsp : ∀ U : SpatialConfig (spatialTorus3D (b₁ * L')),
        |spatialWilsonAction (spatialTorus3D (b₁ * L')) U| ≤
          (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ) := fun U => by
      unfold spatialWilsonAction
      calc |∑ pl : (spatialTorus3D (b₁ * L')).Plaq,
              halfReTr (plaqHolonomy (spatialTorus3D (b₁ * L')) U pl)|
          ≤ ∑ pl, |halfReTr (plaqHolonomy (spatialTorus3D (b₁ * L')) U pl)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _pl : (spatialTorus3D (b₁ * L')).Plaq, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => abs_le.mpr (halfReTr_mem_Icc _)
        _ = _ := by simp
    have hexp_outer : Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D (b₁ * L')) (Ym p) +
          (β / 2) * spatialWilsonAction (spatialTorus3D (b₁ * L')) (Y1 p)) ≤
        Real.exp (|β| * (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have ha : (β / 2) * spatialWilsonAction (spatialTorus3D (b₁ * L')) (Ym p) ≤
          (|β| / 2) * (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ) :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left (hsp (Ym p)) (by positivity))
      have hb : (β / 2) * spatialWilsonAction (spatialTorus3D (b₁ * L')) (Y1 p) ≤
          (|β| / 2) * (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ) :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left (hsp (Y1 p)) (by positivity))
      linarith
    have hw_le : pinnedCentralSliceWeight (spatialTorus3D (b₁ * L')) β (Ym p) (Y1 p) (Y0 p) ≤
        Real.exp (|β| * (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ) +
          2 * |β| * (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ)) := by
      have hq := threeSliceFiberWeight_le_upper (β := β) (e p).1 (e p).2
      have heq : threeSliceFiberWeight b₁ L' β (e p).1 (e p).2 =
          pinnedCentralSliceWeight (spatialTorus3D (b₁ * L')) β (Ym p) (Y1 p) (Y0 p) := by
        unfold threeSliceFiberWeight
        change pinnedCentralSliceWeight (spatialTorus3D (b₁ * L')) β (Ym p) (Y1 p)
          (fiberCoordEquiv b₁ L' ((fiberCoordEquiv b₁ L').symm (Y0 p))) = _
        simp only [MeasurableEquiv.apply_symm_apply]
      rwa [heq] at hq
    calc (E.r0 ^ 2)⁻¹ * E.ψ0 (Ym p) * E.ψ0 (Y1 p) *
          Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D (b₁ * L')) (Ym p) +
            (β / 2) * spatialWilsonAction (spatialTorus3D (b₁ * L')) (Y1 p)) *
          pinnedCentralSliceWeight (spatialTorus3D (b₁ * L')) β (Ym p) (Y1 p) (Y0 p)
        ≤ (E.r0 ^ 2)⁻¹ * (max Mψ 0) ^ 2 *
          Real.exp (|β| * (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ)) *
          Real.exp (|β| * (Fintype.card (spatialTorus3D (b₁ * L')).Plaq : ℝ) +
            2 * |β| * (Fintype.card (spatialTorus3D (b₁ * L')).Edge : ℝ)) := by
          refine mul_le_mul ?_ hw_le (pinnedCentralSliceWeight_pos _ _ _ _ _).le (by positivity)
          exact mul_le_mul hψprod hexp_outer (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  obtain ⟨Cd, hCd_nn, hCd⟩ := hdens_le
  -- Set up indicator form on `threeSliceLaw E` and rewrite via `threeSliceHaar`.
  rw [← integral_indicator hs_meas, ← integral_indicator hs_meas]
  rw [integral_threeSliceLaw_eq_haar E, integral_threeSliceLaw_eq_haar E]
  -- Push forward both Haar integrals via `hmp : MeasurePreserving e`.
  have hpush_L : ∫ p, threeSliceDensity E p *
      (threeSliceFiberProj b₁ L' ⁻¹' t).indicator
        (fun p => ∫ u_free, F (e.symm (threeSliceFiberProj b₁ L' p, u_free))
          ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p))) p
      ∂(threeSliceHaar (spatialTorus3D (b₁ * L'))) =
    ∫ q, threeSliceDensity E (e.symm q) *
      t.indicator (fun θ => ∫ u_free, F (e.symm (θ, u_free))
        ∂(threeSliceFiberCondLaw b₁ L' β θ)) q.1
      ∂((threeSliceFiberParamHaar b₁ L').prod (freeHaar b₁ L')) := by
    have hcomp := hmp.integral_comp' (g := fun q : ThreeSliceFiberParam b₁ L' × FreeConfig b₁ L' =>
      threeSliceDensity E (e.symm q) *
        t.indicator (fun θ => ∫ u_free, F (e.symm (θ, u_free))
          ∂(threeSliceFiberCondLaw b₁ L' β θ)) q.1)
    rw [← hcomp]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [MeasurableEquiv.symm_apply_apply]
    have hproj : threeSliceFiberProj b₁ L' p = (e p).1 := threeSliceFiberProj_eq_fst p
    by_cases hp : (e p).1 ∈ t
    · have hp' : p ∈ threeSliceFiberProj b₁ L' ⁻¹' t := by simpa [Set.mem_preimage, hproj] using hp
      rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp, hproj]
    · have hp' : p ∉ threeSliceFiberProj b₁ L' ⁻¹' t := by simpa [Set.mem_preimage, hproj] using hp
      rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]
  have hpush_R : ∫ p, threeSliceDensity E p *
      (threeSliceFiberProj b₁ L' ⁻¹' t).indicator F p
      ∂(threeSliceHaar (spatialTorus3D (b₁ * L'))) =
    ∫ q, threeSliceDensity E (e.symm q) *
      (if q.1 ∈ t then F (e.symm q) else 0)
      ∂((threeSliceFiberParamHaar b₁ L').prod (freeHaar b₁ L')) := by
    have hcomp := hmp.integral_comp' (g := fun q : ThreeSliceFiberParam b₁ L' × FreeConfig b₁ L' =>
      threeSliceDensity E (e.symm q) * (if q.1 ∈ t then F (e.symm q) else 0))
    rw [← hcomp]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [MeasurableEquiv.symm_apply_apply]
    have hproj : threeSliceFiberProj b₁ L' p = (e p).1 := threeSliceFiberProj_eq_fst p
    by_cases hp : (e p).1 ∈ t
    · have hp' : p ∈ threeSliceFiberProj b₁ L' ⁻¹' t := by simpa [Set.mem_preimage, hproj] using hp
      rw [Set.indicator_of_mem hp', if_pos hp]
    · have hp' : p ∉ threeSliceFiberProj b₁ L' ⁻¹' t := by simpa [Set.mem_preimage, hproj] using hp
      rw [Set.indicator_of_notMem hp', if_neg hp]
  rw [hpush_L, hpush_R]
  -- Apply Fubini (`integral_prod`) on both sides.
  have hIntL : Integrable (fun q : ThreeSliceFiberParam b₁ L' × FreeConfig b₁ L' =>
      threeSliceDensity E (e.symm q) *
        t.indicator (fun θ => ∫ u_free, F (e.symm (θ, u_free))
          ∂(threeSliceFiberCondLaw b₁ L' β θ)) q.1)
      ((threeSliceFiberParamHaar b₁ L').prod (freeHaar b₁ L')) := by
    have hmL : Measurable (fun q : ThreeSliceFiberParam b₁ L' × FreeConfig b₁ L' =>
        threeSliceDensity E (e.symm q) *
          t.indicator (fun θ => ∫ u_free, F (e.symm (θ, u_free))
            ∂(threeSliceFiberCondLaw b₁ L' β θ)) q.1) :=
      ((measurable_threeSliceDensity E).comp e.symm.measurable).mul
        ((hG_m.indicator ht).comp measurable_fst)
    refine Integrable.of_bound hmL.aestronglyMeasurable (Cd * max M 0)
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (threeSliceDensity_pos E _)]
    have hG_bd : |t.indicator (fun θ => ∫ u_free, F (e.symm (θ, u_free))
        ∂(threeSliceFiberCondLaw b₁ L' β θ)) q.1| ≤ max M 0 := by
      by_cases hq : q.1 ∈ t
      · rw [Set.indicator_of_mem hq]
        calc |∫ u_free, F (e.symm (q.1, u_free)) ∂(threeSliceFiberCondLaw b₁ L' β q.1)|
            ≤ ∫ u_free, |F (e.symm (q.1, u_free))| ∂(threeSliceFiberCondLaw b₁ L' β q.1) :=
                abs_integral_le_integral_abs
          _ ≤ ∫ _u_free, max M 0 ∂(threeSliceFiberCondLaw b₁ L' β q.1) := by
                refine integral_mono ?_ (integrable_const _) fun u => (hM _).trans (le_max_left M 0)
                exact Integrable.of_bound
                  (hFm.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))).abs.aestronglyMeasurable
                  (max M 0) (Eventually.of_forall fun u => by
                    rw [Real.norm_of_nonneg (abs_nonneg _)]
                    exact (hM _).trans (le_max_left M 0))
          _ = max M 0 := by simp [probReal_univ]
      · rw [Set.indicator_of_notMem hq, abs_zero]; exact le_max_right M 0
    exact mul_le_mul (hCd _) hG_bd (abs_nonneg _) hCd_nn
  have hIntR : Integrable (fun q : ThreeSliceFiberParam b₁ L' × FreeConfig b₁ L' =>
      threeSliceDensity E (e.symm q) * (if q.1 ∈ t then F (e.symm q) else 0))
      ((threeSliceFiberParamHaar b₁ L').prod (freeHaar b₁ L')) := by
    have hmR : Measurable (fun q : ThreeSliceFiberParam b₁ L' × FreeConfig b₁ L' =>
        threeSliceDensity E (e.symm q) * (if q.1 ∈ t then F (e.symm q) else 0)) :=
      ((measurable_threeSliceDensity E).comp e.symm.measurable).mul
        (Measurable.ite (measurable_fst ht) (hFm.comp e.symm.measurable) measurable_const)
    refine Integrable.of_bound hmR.aestronglyMeasurable (Cd * max M 0)
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (threeSliceDensity_pos E _)]
    have hF_bd : |if q.1 ∈ t then F (e.symm q) else 0| ≤ max M 0 := by
      split_ifs
      · exact (hM _).trans (le_max_left M 0)
      · rw [abs_zero]; exact le_max_right M 0
    exact mul_le_mul (hCd _) hF_bd (abs_nonneg _) hCd_nn
  rw [integral_prod _ hIntL, integral_prod _ hIntR]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  dsimp only
  by_cases hθ : θ ∈ t
  · simp only [Set.indicator_of_mem hθ, hθ, ↓reduceIte]
    have hL : ∫ u_free, threeSliceDensity E (e.symm (θ, u_free)) *
        (∫ v, F (e.symm (θ, v)) ∂(threeSliceFiberCondLaw b₁ L' β θ)) ∂(freeHaar b₁ L') =
      threeSliceOuterFactor E θ.1.1 θ.1.2 * threeSliceFiberZ b₁ L' β θ *
        ∫ v, F (e.symm (θ, v)) ∂(threeSliceFiberCondLaw b₁ L' β θ) := by
      calc _ = ∫ u_free, threeSliceOuterFactor E θ.1.1 θ.1.2 *
            threeSliceFiberWeight b₁ L' β θ u_free *
            (∫ v, F (e.symm (θ, v)) ∂(threeSliceFiberCondLaw b₁ L' β θ)) ∂(freeHaar b₁ L') := by
              refine integral_congr_ae (Eventually.of_forall fun u => ?_)
              dsimp only; rw [h_inv_dens]
        _ = (∫ u_free, threeSliceFiberWeight b₁ L' β θ u_free ∂(freeHaar b₁ L')) *
            (threeSliceOuterFactor E θ.1.1 θ.1.2 *
              ∫ v, F (e.symm (θ, v)) ∂(threeSliceFiberCondLaw b₁ L' β θ)) := by
              rw [← integral_mul_const]
              refine integral_congr_ae (Eventually.of_forall fun u => ?_)
              dsimp only; ring
        _ = _ := by unfold threeSliceFiberZ; ring
    rw [hL, integral_threeSliceFiberCondLaw]
    calc threeSliceOuterFactor E θ.1.1 θ.1.2 * threeSliceFiberZ b₁ L' β θ *
          ∫ u_free, (threeSliceFiberWeight b₁ L' β θ u_free / threeSliceFiberZ b₁ L' β θ) *
            F (e.symm (θ, u_free)) ∂(freeHaar b₁ L')
        = ∫ u_free, threeSliceOuterFactor E θ.1.1 θ.1.2 * threeSliceFiberZ b₁ L' β θ *
            ((threeSliceFiberWeight b₁ L' β θ u_free / threeSliceFiberZ b₁ L' β θ) *
              F (e.symm (θ, u_free))) ∂(freeHaar b₁ L') := (integral_const_mul _ _).symm
      _ = ∫ u_free, threeSliceDensity E (e.symm (θ, u_free)) *
            F (e.symm (θ, u_free)) ∂(freeHaar b₁ L') := by
            refine integral_congr_ae (Eventually.of_forall fun u => ?_)
            dsimp only
            rw [h_inv_dens]
            have hZne : threeSliceFiberZ b₁ L' β θ ≠ 0 := (threeSliceFiberZ_pos θ).ne'
            field_simp [hZne]
  · simp [hθ]

/-- **Exact a.e. identification of conditional expectation on `threeSliceLaw E` given `(Y₋, Y₊, W(Y₀))`:**
for any bounded measurable `f` on `SpatialConfig (spatialTorus3D (b₁ * L'))`,
`E[f(Y₀) | Y₋, Y₊, W(Y₀)] =ᵐ ∫ u_free, f (fiberCoordEquiv (W(Y₀), u_free)) ∂(threeSliceFiberCondLaw)`. -/
theorem condExp_threeSliceLaw_fiber_eq_ae
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    (threeSliceLaw E)[(fun p => f (Y0 p)) | threeSliceFiberSigma b₁ L'] =ᵐ[threeSliceLaw E]
      fun p => ∫ u_free, fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (Y0 p)) u_free
        ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p)) := by
  obtain ⟨M, hM⟩ := f.bounded'
  set g : ThreeSliceConfig (spatialTorus3D (b₁ * L')) → ℝ :=
    fun p => ∫ u_free, fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (Y0 p)) u_free
      ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p))
  have hgm_param : Measurable (fun θ : ThreeSliceFiberParam b₁ L' =>
      ∫ u_free, f (fiberCoordEquiv b₁ L' (θ.2, u_free)) ∂(threeSliceFiberCondLaw b₁ L' β θ)) := by
    have heq : (fun θ : ThreeSliceFiberParam b₁ L' =>
        ∫ u_free, f (fiberCoordEquiv b₁ L' (θ.2, u_free)) ∂(threeSliceFiberCondLaw b₁ L' β θ)) =
      fun θ => (threeSliceFiberZ b₁ L' β θ)⁻¹ *
        ∫ u_free, threeSliceFiberWeight b₁ L' β θ u_free *
          f (fiberCoordEquiv b₁ L' (θ.2, u_free)) ∂(freeHaar b₁ L') := by
      ext θ
      rw [integral_threeSliceFiberCondLaw, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only; ring
    rw [heq]
    refine (measurable_threeSliceFiberZ b₁ L' β).inv.mul ?_
    exact (show StronglyMeasurable (Function.uncurry fun θ u_free =>
        threeSliceFiberWeight b₁ L' β θ u_free * f (fiberCoordEquiv b₁ L' (θ.2, u_free))) from
      ((measurable_threeSliceFiberWeight_joint b₁ L' β).mul
        (f.measurable'.comp ((fiberCoordEquiv b₁ L').measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable).integral_prod_right.measurable
  have hgm : StronglyMeasurable[threeSliceFiberSigma b₁ L'] g := by
    have hcomp : g = (fun θ : ThreeSliceFiberParam b₁ L' =>
        ∫ u_free, f (fiberCoordEquiv b₁ L' (θ.2, u_free)) ∂(threeSliceFiberCondLaw b₁ L' β θ)) ∘
        threeSliceFiberProj b₁ L' := rfl
    rw [hcomp]
    exact (hgm_param.comp (comap_measurable (threeSliceFiberProj b₁ L'))).stronglyMeasurable
  have hg_int : Integrable g (threeSliceLaw E) := by
    refine Integrable.of_bound (hgm.mono (threeSliceFiberSigma_le b₁ L')).aestronglyMeasurable
      (max M 0) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    calc |g p| ≤ ∫ u_free, |f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 p), u_free))|
          ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p)) := abs_integral_le_integral_abs
      _ ≤ ∫ _u, max M 0 ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p)) := by
            refine integral_mono ?_ (integrable_const _) fun u => (hM _).trans (le_max_left M 0)
            exact Integrable.of_bound
              ((fiberSliceObs b₁ L' f _).measurable'.abs.aestronglyMeasurable) (max M 0)
              (Eventually.of_forall fun u => by
                rw [Real.norm_of_nonneg (abs_nonneg _)]; exact (hM _).trans (le_max_left M 0))
      _ = max M 0 := by simp [probReal_univ]
  have hf_int : Integrable (fun p => f (Y0 p)) (threeSliceLaw E) :=
    (memLp_obs_Y0 E f).integrable one_le_two
  refine (ae_eq_condExp_of_forall_setIntegral_eq (threeSliceFiberSigma_le b₁ L') hf_int
    (fun s _ _ => hg_int.integrableOn) (fun s hs _ => ?_) hgm.aestronglyMeasurable).symm
  exact threeSliceLaw_fiber_disintegration_testing E hs
    (f.measurable'.comp (measurable_snd.comp measurable_fst)) ⟨M, fun p => hM (Y0 p)⟩

end ThreeSliceFiberDisintegration

-- ============================================================================
-- Section 2: Smallest Collar & Single-Free-Link Three-Slice Law (`exp(24 |β|)`)
-- ============================================================================

section ThreeSliceSingleFreeCollar

variable {b₁ L' : ℕ} [NeZero b₁] [NeZero L'] {β : ℝ}

/-- Symmetry of `wilsonTransferKernel` in its two spatial-slice arguments. -/
lemma wilsonTransferKernel_symm' (S : SpatialSlice) (β : ℝ)
    (U V : SpatialConfig S) :
    wilsonTransferKernel S β U V = wilsonTransferKernel S β V U := by
  have hkin : interSliceKinetic S U V = interSliceKinetic S V U := by
    unfold interSliceKinetic
    refine Finset.sum_congr rfl fun e _ => ?_
    have hinv : (V e * (U e)⁻¹)⁻¹ = U e * (V e)⁻¹ := by group
    rw [← hinv, halfReTr_inv]
  unfold wilsonTransferKernel
  rw [hkin]; ring

/-- **Volume-Independent `pinnedCentralSliceWeight` Oscillation on Local Updates (`exp(-12 |β| |A|)`):**
If `U₀` and `U₀'` agree outside `A : Finset (spatialTorus3D L).Edge`, then
`exp(-12 |β| |A|) * pinnedCentralSliceWeight U_prev U_next U₀ ≤ pinnedCentralSliceWeight U_prev U_next U₀'`. -/
theorem pinnedCentralSliceWeight_ratio_ge_of_agree_outside {L : ℕ} [NeZero L] (β : ℝ)
    (A : Finset (spatialTorus3D L).Edge)
    (U_prev U_next U0 U0' : SpatialConfig (spatialTorus3D L))
    (hagree : ∀ e ∉ A, U0' e = U0 e) :
    Real.exp (-12 * |β| * (A.card : ℝ)) *
        pinnedCentralSliceWeight (spatialTorus3D L) β U_prev U_next U0 ≤
      pinnedCentralSliceWeight (spatialTorus3D L) β U_prev U_next U0' := by
  have h1 := wilsonTransferKernel_ratio_ge_of_agree_outside β A U_prev U0 U0' hagree
  have h2 := wilsonTransferKernel_ratio_ge_of_agree_outside β A U_next U0 U0' hagree
  rw [wilsonTransferKernel_symm' _ _ U_next U0, wilsonTransferKernel_symm' _ _ U_next U0'] at h2
  have hprod : Real.exp (-12 * |β| * (A.card : ℝ)) *
      (wilsonTransferKernel (spatialTorus3D L) β U_prev U0 *
        wilsonTransferKernel (spatialTorus3D L) β U0 U_next) ≤
      wilsonTransferKernel (spatialTorus3D L) β U_prev U0' *
        wilsonTransferKernel (spatialTorus3D L) β U0' U_next := by
    have hexp : Real.exp (-12 * |β| * (A.card : ℝ)) =
        Real.exp (-6 * |β| * (A.card : ℝ)) * Real.exp (-6 * |β| * (A.card : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-12 * |β| * (A.card : ℝ)) *
          (wilsonTransferKernel (spatialTorus3D L) β U_prev U0 *
            wilsonTransferKernel (spatialTorus3D L) β U0 U_next)
        = (Real.exp (-6 * |β| * (A.card : ℝ)) *
            wilsonTransferKernel (spatialTorus3D L) β U_prev U0) *
          (Real.exp (-6 * |β| * (A.card : ℝ)) *
            wilsonTransferKernel (spatialTorus3D L) β U0 U_next) := by rw [hexp]; ring
      _ ≤ _ := mul_le_mul h1 h2
          (mul_nonneg (Real.exp_pos _).le (wilsonTransferKernel_pos _ _ _ _).le)
          (wilsonTransferKernel_pos _ _ _ _).le
  rw [wilsonTransferKernel_mul_wilsonTransferKernel,
    wilsonTransferKernel_mul_wilsonTransferKernel] at hprod
  have hc_pos : 0 < Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D L) U_prev +
      (β / 2) * spatialWilsonAction (spatialTorus3D L) U_next) := Real.exp_pos _
  nlinarith

/-- Single-free-link three-slice conditional weight at `(θ, u_free, e_f)` as a function of `g : SU2Mat`. -/
def threeSliceSingleFreeWeight (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] (β : ℝ)
    (θ : ThreeSliceFiberParam b₁ L') (e_f : FreeEdge b₁ L') (u_free : FreeConfig b₁ L')
    (g : SU2Mat) : ℝ :=
  threeSliceFiberWeight b₁ L' β θ (Function.update u_free e_f g)

/-- Single-free-link three-slice partition function. -/
def threeSliceSingleFreeZ (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] (β : ℝ)
    (θ : ThreeSliceFiberParam b₁ L') (e_f : FreeEdge b₁ L') (u_free : FreeConfig b₁ L') : ℝ :=
  ∫ g, threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g ∂su2Haar

lemma threeSliceSingleFreeWeight_pos (θ : ThreeSliceFiberParam b₁ L')
    (e_f : FreeEdge b₁ L') (u_free : FreeConfig b₁ L') (g : SU2Mat) :
    0 < threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g :=
  threeSliceFiberWeight_pos θ _

lemma measurable_threeSliceSingleFreeWeight (θ : ThreeSliceFiberParam b₁ L')
    (e_f : FreeEdge b₁ L') (u_free : FreeConfig b₁ L') :
    Measurable (threeSliceSingleFreeWeight b₁ L' β θ e_f u_free) :=
  (measurable_threeSliceFiberWeight_fiber (β := β) θ).comp (measurable_update_free u_free e_f)

/-- **Volume- and `b₁`-Independent Single-Free-Link Three-Slice Weight Ratio (`exp(-24 |β|)`):**
Because updating `u_free` at `e_f` affects at most `2` fine edges (`freeEdgeAffectedFineEdges b₁ L' e_f`),
`exp(-24 |β|) * w(g₁) ≤ w(g₂)` uniformly in `L'`, `b₁`, `θ`, `u_free`, `e_f`, `g₁`, `g₂`. -/
theorem threeSliceSingleFreeWeight_ratio_ge (θ : ThreeSliceFiberParam b₁ L')
    (e_f : FreeEdge b₁ L') (u_free : FreeConfig b₁ L') (g₁ g₂ : SU2Mat) :
    Real.exp (-(24 * |β|)) * threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g₁ ≤
      threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g₂ := by
  unfold threeSliceSingleFreeWeight threeSliceFiberWeight
  have hagree : ∀ e ∉ freeEdgeAffectedFineEdges b₁ L' e_f,
      fiberCoordEquiv b₁ L' (θ.2, Function.update u_free e_f g₂) e =
        fiberCoordEquiv b₁ L' (θ.2, Function.update u_free e_f g₁) e := by
    intro e he
    rw [fiberCoordEquiv_update_agree_outside b₁ L' θ.2 u_free e_f g₂ he,
      fiberCoordEquiv_update_agree_outside b₁ L' θ.2 u_free e_f g₁ he]
  have hraw := pinnedCentralSliceWeight_ratio_ge_of_agree_outside β
    (freeEdgeAffectedFineEdges b₁ L' e_f) θ.1.1 θ.1.2 _ _ hagree
  have hcard : ((freeEdgeAffectedFineEdges b₁ L' e_f).card : ℝ) ≤ 2 := by
    exact_mod_cast freeEdgeAffectedFineEdges_card_le_two b₁ L' e_f
  have hexp : Real.exp (-(24 * |β|)) ≤
      Real.exp (-12 * |β| * ((freeEdgeAffectedFineEdges b₁ L' e_f).card : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [abs_nonneg β]
  exact (mul_le_mul_of_nonneg_right hexp (pinnedCentralSliceWeight_pos _ _ _ _ _).le).trans hraw

lemma integrable_threeSliceSingleFreeWeight (θ : ThreeSliceFiberParam b₁ L')
    (e_f : FreeEdge b₁ L') (u_free : FreeConfig b₁ L') :
    Integrable (threeSliceSingleFreeWeight b₁ L' β θ e_f u_free) su2Haar := by
  refine Integrable.of_bound (measurable_threeSliceSingleFreeWeight θ e_f u_free).aestronglyMeasurable
    (Real.exp (24 * |β|) * threeSliceSingleFreeWeight b₁ L' β θ e_f u_free 1)
    (Eventually.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (threeSliceSingleFreeWeight_pos θ e_f u_free g).le]
  have h := threeSliceSingleFreeWeight_ratio_ge (β := β) θ e_f u_free g 1
  have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (24 * |β|)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

lemma threeSliceSingleFreeZ_pos (θ : ThreeSliceFiberParam b₁ L')
    (e_f : FreeEdge b₁ L') (u_free : FreeConfig b₁ L') :
    0 < threeSliceSingleFreeZ b₁ L' β θ e_f u_free := by
  unfold threeSliceSingleFreeZ
  have hlb : Real.exp (-(24 * |β|)) * threeSliceSingleFreeWeight b₁ L' β θ e_f u_free 1 ≤
      ∫ g, threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g ∂su2Haar := by
    calc _ = ∫ _g, Real.exp (-(24 * |β|)) *
                threeSliceSingleFreeWeight b₁ L' β θ e_f u_free 1 ∂su2Haar := by
            simp [probReal_univ]
      _ ≤ _ := integral_mono (integrable_const _) (integrable_threeSliceSingleFreeWeight θ e_f u_free)
            fun g => threeSliceSingleFreeWeight_ratio_ge θ e_f u_free 1 g
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (threeSliceSingleFreeWeight_pos _ _ _ _)) hlb

/-- **Exact `ψ₀`-free single-free-link three-slice conditional law** on `SU2Mat`. -/
def threeSliceSingleFreeCondLaw (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] (β : ℝ)
    (θ : ThreeSliceFiberParam b₁ L') (e_f : FreeEdge b₁ L') (u_free : FreeConfig b₁ L') :
    Measure SU2Mat :=
  su2Haar.withDensity fun g =>
    ENNReal.ofReal (threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g /
      threeSliceSingleFreeZ b₁ L' β θ e_f u_free)

instance isProbabilityMeasure_threeSliceSingleFreeCondLaw (θ : ThreeSliceFiberParam b₁ L')
    (e_f : FreeEdge b₁ L') (u_free : FreeConfig b₁ L') :
    IsProbabilityMeasure (threeSliceSingleFreeCondLaw b₁ L' β θ e_f u_free) := by
  constructor
  unfold threeSliceSingleFreeCondLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := (integrable_threeSliceSingleFreeWeight (β := β) θ e_f u_free).div_const
    (threeSliceSingleFreeZ b₁ L' β θ e_f u_free)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun g => div_nonneg (threeSliceSingleFreeWeight_pos θ e_f u_free g).le
      (threeSliceSingleFreeZ_pos θ e_f u_free).le)]
  rw [integral_div, show ∫ g, threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g ∂su2Haar =
      threeSliceSingleFreeZ b₁ L' β θ e_f u_free from rfl,
    div_self (threeSliceSingleFreeZ_pos θ e_f u_free).ne', ENNReal.ofReal_one]

lemma integral_threeSliceSingleFreeCondLaw (θ : ThreeSliceFiberParam b₁ L')
    (e_f : FreeEdge b₁ L') (u_free : FreeConfig b₁ L') {φ : SU2Mat → ℝ} :
    ∫ g, φ g ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f u_free) =
      (threeSliceSingleFreeZ b₁ L' β θ e_f u_free)⁻¹ *
        ∫ g, threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g * φ g ∂su2Haar := by
  unfold threeSliceSingleFreeCondLaw
  have hm : Measurable (fun g => ENNReal.ofReal
      (threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g /
        threeSliceSingleFreeZ b₁ L' β θ e_f u_free)) :=
    ENNReal.measurable_ofReal.comp ((measurable_threeSliceSingleFreeWeight θ e_f u_free).div_const _)
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal
    (div_nonneg (threeSliceSingleFreeWeight_pos θ e_f u_free g).le
      (threeSliceSingleFreeZ_pos θ e_f u_free).le)]
  ring

lemma integral_singleFreeCondLaw' (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (e_f : FreeEdge b₁ L')
    (u_free : FreeConfig b₁ L') {φ : SU2Mat → ℝ} :
    ∫ g, φ g ∂(singleFreeCondLaw E W e_f u_free) =
      (singleFreeZ E W e_f u_free)⁻¹ *
        ∫ g, singleFreeWeight E W e_f u_free g * φ g ∂su2Haar := by
  unfold singleFreeCondLaw
  have hm : Measurable (fun g => ENNReal.ofReal
      (singleFreeWeight E W e_f u_free g / singleFreeZ E W e_f u_free)) :=
    ENNReal.measurable_ofReal.comp ((measurable_singleFreeWeight E W e_f u_free).div_const _)
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal
    (div_nonneg (singleFreeWeight_nonneg E W e_f u_free g)
      (singleFreeZ_pos E W e_f u_free).le)]
  ring

/-- **Exact Smallest-Collar Locality Theorem:**
The normalized single-free-link three-slice conditional law `threeSliceSingleFreeCondLaw`
depends ONLY on the neighbor links `(U_prev, U_next)` on `A = freeEdgeAffectedFineEdges b₁ L' e_f`
and on the spatial plaquettes touching `A` (all other temporal links and disjoint spatial
plaquettes cancel identically between numerator and partition function `Z`). -/
theorem threeSliceSingleFreeCondLaw_depends_only_on_collar
    (θ₁ θ₂ : ThreeSliceFiberParam b₁ L') (e_f : FreeEdge b₁ L')
    (u₁ u₂ : FreeConfig b₁ L')
    (h_prev : ∀ e ∈ freeEdgeAffectedFineEdges b₁ L' e_f, θ₁.1.1 e = θ₂.1.1 e)
    (h_next : ∀ e ∈ freeEdgeAffectedFineEdges b₁ L' e_f, θ₁.1.2 e = θ₂.1.2 e)
    (h_aff : ∀ g : SU2Mat, ∀ e ∈ freeEdgeAffectedFineEdges b₁ L' e_f,
      fiberCoordEquiv b₁ L' (θ₁.2, Function.update u₁ e_f g) e =
        fiberCoordEquiv b₁ L' (θ₂.2, Function.update u₂ e_f g) e)
    (h_plaq : ∀ g : SU2Mat, ∀ p ∈ affectedPlaqs (freeEdgeAffectedFineEdges b₁ L' e_f),
      plaqHolonomy (spatialTorus3D (b₁ * L'))
        (fiberCoordEquiv b₁ L' (θ₁.2, Function.update u₁ e_f g)) p =
      plaqHolonomy (spatialTorus3D (b₁ * L'))
        (fiberCoordEquiv b₁ L' (θ₂.2, Function.update u₂ e_f g)) p) :
    threeSliceSingleFreeCondLaw b₁ L' β θ₁ e_f u₁ =
      threeSliceSingleFreeCondLaw b₁ L' β θ₂ e_f u₂ := by
  classical
  set A := freeEdgeAffectedFineEdges b₁ L' e_f
  -- Show the ratio `w₁(g) / w₂(g)` is a positive constant `c` independent of `g : SU2Mat`.
  let c : ℝ := threeSliceSingleFreeWeight b₁ L' β θ₁ e_f u₁ 1 /
    threeSliceSingleFreeWeight b₁ L' β θ₂ e_f u₂ 1
  have hc_pos : 0 < c :=
    div_pos (threeSliceSingleFreeWeight_pos _ _ _ _) (threeSliceSingleFreeWeight_pos _ _ _ _)
  have hratio : ∀ g : SU2Mat,
      threeSliceSingleFreeWeight b₁ L' β θ₁ e_f u₁ g =
        c * threeSliceSingleFreeWeight b₁ L' β θ₂ e_f u₂ g := by
    intro g
    -- Equivalent to `w₁(g) / w₁(1) = w₂(g) / w₂(1)`.
    suffices hdiff :
        (β * spatialWilsonAction (spatialTorus3D (b₁ * L'))
            (fiberCoordEquiv b₁ L' (θ₁.2, Function.update u₁ e_f g)) +
          β * interSliceKinetic (spatialTorus3D (b₁ * L')) θ₁.1.1
            (fiberCoordEquiv b₁ L' (θ₁.2, Function.update u₁ e_f g)) +
          β * interSliceKinetic (spatialTorus3D (b₁ * L'))
            (fiberCoordEquiv b₁ L' (θ₁.2, Function.update u₁ e_f g)) θ₁.1.2) -
        (β * spatialWilsonAction (spatialTorus3D (b₁ * L'))
            (fiberCoordEquiv b₁ L' (θ₁.2, Function.update u₁ e_f 1)) +
          β * interSliceKinetic (spatialTorus3D (b₁ * L')) θ₁.1.1
            (fiberCoordEquiv b₁ L' (θ₁.2, Function.update u₁ e_f 1)) +
          β * interSliceKinetic (spatialTorus3D (b₁ * L'))
            (fiberCoordEquiv b₁ L' (θ₁.2, Function.update u₁ e_f 1)) θ₁.1.2) =
        (β * spatialWilsonAction (spatialTorus3D (b₁ * L'))
            (fiberCoordEquiv b₁ L' (θ₂.2, Function.update u₂ e_f g)) +
          β * interSliceKinetic (spatialTorus3D (b₁ * L')) θ₂.1.1
            (fiberCoordEquiv b₁ L' (θ₂.2, Function.update u₂ e_f g)) +
          β * interSliceKinetic (spatialTorus3D (b₁ * L'))
            (fiberCoordEquiv b₁ L' (θ₂.2, Function.update u₂ e_f g)) θ₂.1.2) -
        (β * spatialWilsonAction (spatialTorus3D (b₁ * L'))
            (fiberCoordEquiv b₁ L' (θ₂.2, Function.update u₂ e_f 1)) +
          β * interSliceKinetic (spatialTorus3D (b₁ * L')) θ₂.1.1
            (fiberCoordEquiv b₁ L' (θ₂.2, Function.update u₂ e_f 1)) +
          β * interSliceKinetic (spatialTorus3D (b₁ * L'))
            (fiberCoordEquiv b₁ L' (θ₂.2, Function.update u₂ e_f 1)) θ₂.1.2) by
      have hexp := congrArg Real.exp hdiff
      rw [Real.exp_sub, Real.exp_sub] at hexp
      have hw : ∀ (θ : ThreeSliceFiberParam b₁ L') (u : FreeConfig b₁ L') (x : SU2Mat),
          Real.exp (β * spatialWilsonAction (spatialTorus3D (b₁ * L'))
              (fiberCoordEquiv b₁ L' (θ.2, Function.update u e_f x)) +
            β * interSliceKinetic (spatialTorus3D (b₁ * L')) θ.1.1
              (fiberCoordEquiv b₁ L' (θ.2, Function.update u e_f x)) +
            β * interSliceKinetic (spatialTorus3D (b₁ * L'))
              (fiberCoordEquiv b₁ L' (θ.2, Function.update u e_f x)) θ.1.2) =
          threeSliceSingleFreeWeight b₁ L' β θ e_f u x := fun _ _ _ => rfl
      rw [hw, hw, hw, hw] at hexp
      have h1ne : threeSliceSingleFreeWeight b₁ L' β θ₁ e_f u₁ 1 ≠ 0 :=
        (threeSliceSingleFreeWeight_pos _ _ _ _).ne'
      have h2ne : threeSliceSingleFreeWeight b₁ L' β θ₂ e_f u₂ 1 ≠ 0 :=
        (threeSliceSingleFreeWeight_pos _ _ _ _).ne'
      rw [div_eq_div_iff h1ne h2ne] at hexp
      dsimp only [c]
      rw [div_mul_eq_mul_div, eq_div_iff h2ne]
      linarith
    -- Match spatial action difference, prev-kinetic difference, and next-kinetic difference separately.
    have hsp : spatialWilsonAction (spatialTorus3D (b₁ * L'))
          (fiberCoordEquiv b₁ L' (θ₁.2, Function.update u₁ e_f g)) -
        spatialWilsonAction (spatialTorus3D (b₁ * L'))
          (fiberCoordEquiv b₁ L' (θ₁.2, Function.update u₁ e_f 1)) =
        spatialWilsonAction (spatialTorus3D (b₁ * L'))
          (fiberCoordEquiv b₁ L' (θ₂.2, Function.update u₂ e_f g)) -
        spatialWilsonAction (spatialTorus3D (b₁ * L'))
          (fiberCoordEquiv b₁ L' (θ₂.2, Function.update u₂ e_f 1)) := by
      unfold spatialWilsonAction
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p ∈ affectedPlaqs A
      · rw [h_plaq g p hp, h_plaq 1 p hp]
      · have h1p : plaqHolonomy (spatialTorus3D (b₁ * L'))
            (fiberCoordEquiv b₁ L' (θ₁.2, Function.update u₁ e_f g)) p =
          plaqHolonomy (spatialTorus3D (b₁ * L'))
            (fiberCoordEquiv b₁ L' (θ₁.2, Function.update u₁ e_f 1)) p := by
          refine plaqHolonomy_eq_of_agree_outside_affected (A := A) (fun e heA => ?_) hp
          rw [fiberCoordEquiv_update_agree_outside b₁ L' θ₁.2 u₁ e_f g heA,
            fiberCoordEquiv_update_agree_outside b₁ L' θ₁.2 u₁ e_f 1 heA]
        have h2p : plaqHolonomy (spatialTorus3D (b₁ * L'))
            (fiberCoordEquiv b₁ L' (θ₂.2, Function.update u₂ e_f g)) p =
          plaqHolonomy (spatialTorus3D (b₁ * L'))
            (fiberCoordEquiv b₁ L' (θ₂.2, Function.update u₂ e_f 1)) p := by
          refine plaqHolonomy_eq_of_agree_outside_affected (A := A) (fun e heA => ?_) hp
          rw [fiberCoordEquiv_update_agree_outside b₁ L' θ₂.2 u₂ e_f g heA,
            fiberCoordEquiv_update_agree_outside b₁ L' θ₂.2 u₂ e_f 1 heA]
        rw [h1p, h2p, sub_self, sub_self]
    have hkin1 : interSliceKinetic (spatialTorus3D (b₁ * L')) θ₁.1.1
          (fiberCoordEquiv b₁ L' (θ₁.2, Function.update u₁ e_f g)) -
        interSliceKinetic (spatialTorus3D (b₁ * L')) θ₁.1.1
          (fiberCoordEquiv b₁ L' (θ₁.2, Function.update u₁ e_f 1)) =
        interSliceKinetic (spatialTorus3D (b₁ * L')) θ₂.1.1
          (fiberCoordEquiv b₁ L' (θ₂.2, Function.update u₂ e_f g)) -
        interSliceKinetic (spatialTorus3D (b₁ * L')) θ₂.1.1
          (fiberCoordEquiv b₁ L' (θ₂.2, Function.update u₂ e_f 1)) := by
      unfold interSliceKinetic
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e ∈ A
      · rw [h_prev e he, h_aff g e he, h_aff 1 e he]
      · rw [fiberCoordEquiv_update_agree_outside b₁ L' θ₁.2 u₁ e_f g he,
          fiberCoordEquiv_update_agree_outside b₁ L' θ₁.2 u₁ e_f 1 he,
          fiberCoordEquiv_update_agree_outside b₁ L' θ₂.2 u₂ e_f g he,
          fiberCoordEquiv_update_agree_outside b₁ L' θ₂.2 u₂ e_f 1 he, sub_self, sub_self]
    have hkin2 : interSliceKinetic (spatialTorus3D (b₁ * L'))
          (fiberCoordEquiv b₁ L' (θ₁.2, Function.update u₁ e_f g)) θ₁.1.2 -
        interSliceKinetic (spatialTorus3D (b₁ * L'))
          (fiberCoordEquiv b₁ L' (θ₁.2, Function.update u₁ e_f 1)) θ₁.1.2 =
        interSliceKinetic (spatialTorus3D (b₁ * L'))
          (fiberCoordEquiv b₁ L' (θ₂.2, Function.update u₂ e_f g)) θ₂.1.2 -
        interSliceKinetic (spatialTorus3D (b₁ * L'))
          (fiberCoordEquiv b₁ L' (θ₂.2, Function.update u₂ e_f 1)) θ₂.1.2 := by
      unfold interSliceKinetic
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e ∈ A
      · rw [h_next e he, h_aff g e he, h_aff 1 e he]
      · rw [fiberCoordEquiv_update_agree_outside b₁ L' θ₁.2 u₁ e_f g he,
          fiberCoordEquiv_update_agree_outside b₁ L' θ₁.2 u₁ e_f 1 he,
          fiberCoordEquiv_update_agree_outside b₁ L' θ₂.2 u₂ e_f g he,
          fiberCoordEquiv_update_agree_outside b₁ L' θ₂.2 u₂ e_f 1 he, sub_self, sub_self]
    have hb1 := congrArg (β * ·) hsp
    have hb2 := congrArg (β * ·) hkin1
    have hb3 := congrArg (β * ·) hkin2
    linarith
  -- Cancel the constant `c` between numerator and partition function `Z`.
  have hZ : threeSliceSingleFreeZ b₁ L' β θ₁ e_f u₁ =
      c * threeSliceSingleFreeZ b₁ L' β θ₂ e_f u₂ := by
    unfold threeSliceSingleFreeZ
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hratio)
  unfold threeSliceSingleFreeCondLaw
  exact congrArg (su2Haar.withDensity) (funext fun g => by
    rw [hratio g, hZ, mul_div_mul_left _ _ hc_pos.ne'])

/-- Pointwise density bounds `exp(-24 |β|) ≤ d(threeSliceSingleFreeCondLaw)/d(su2Haar) ≤ exp(24 |β|)`. -/
theorem threeSliceSingleFreeDensity_bounds (θ : ThreeSliceFiberParam b₁ L')
    (e_f : FreeEdge b₁ L') (u_free : FreeConfig b₁ L') (g : SU2Mat) :
    Real.exp (-(24 * |β|)) ≤
      threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g /
        threeSliceSingleFreeZ b₁ L' β θ e_f u_free ∧
    threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g /
        threeSliceSingleFreeZ b₁ L' β θ e_f u_free ≤
      Real.exp (24 * |β|) := by
  have hZpos := threeSliceSingleFreeZ_pos (β := β) θ e_f u_free
  constructor
  · rw [le_div_iff₀ hZpos]
    calc Real.exp (-(24 * |β|)) * threeSliceSingleFreeZ b₁ L' β θ e_f u_free
        = ∫ g', Real.exp (-(24 * |β|)) *
            threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g' ∂su2Haar := by
            unfold threeSliceSingleFreeZ; rw [integral_const_mul]
      _ ≤ ∫ _g', threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g ∂su2Haar := by
            refine integral_mono ((integrable_threeSliceSingleFreeWeight θ e_f u_free).const_mul _)
              (integrable_const _) fun g' => threeSliceSingleFreeWeight_ratio_ge θ e_f u_free g' g
      _ = threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g := by simp [probReal_univ]
  · rw [div_le_iff₀ hZpos]
    calc threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g
        = ∫ _g', threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g ∂su2Haar := by
            simp [probReal_univ]
      _ ≤ ∫ g', Real.exp (24 * |β|) *
            threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g' ∂su2Haar := by
            refine integral_mono (integrable_const _)
              ((integrable_threeSliceSingleFreeWeight θ e_f u_free).const_mul _) fun g' => ?_
            have h := threeSliceSingleFreeWeight_ratio_ge (β := β) θ e_f u_free g g'
            have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (24 * |β|)).le
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
            exact hmul
      _ = Real.exp (24 * |β|) * threeSliceSingleFreeZ b₁ L' β θ e_f u_free := by
            unfold threeSliceSingleFreeZ; rw [integral_const_mul]

/-- Single-free-link conditional variance under `threeSliceSingleFreeCondLaw`. -/
def threeSliceSingleFreeCondVar (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] (β : ℝ)
    (θ : ThreeSliceFiberParam b₁ L') (e_f : FreeEdge b₁ L')
    (h : FreeConfig b₁ L' → ℝ) (u_free : FreeConfig b₁ L') : ℝ :=
  centeredVar (threeSliceSingleFreeCondLaw b₁ L' β θ e_f u_free)
    (fun g => h (Function.update u_free e_f g))

/-- **Volume- and `b₁`-Independent Haar Variance Comparison on `threeSliceSingleFreeCondLaw`:**
`exp(-24 |β|) * singleFreeHaarVar ≤ threeSliceSingleFreeCondVar ≤ exp(24 |β|) * singleFreeHaarVar`. -/
theorem threeSliceSingleFreeCondVar_haar_comparison
    (θ : ThreeSliceFiberParam b₁ L') (e_f : FreeEdge b₁ L')
    {h : FreeConfig b₁ L' → ℝ} (hm : Measurable h) (hb : ∃ M : ℝ, ∀ u, |h u| ≤ M)
    (u_free : FreeConfig b₁ L') :
    Real.exp (-(24 * |β|)) * singleFreeHaarVar e_f h u_free ≤
      threeSliceSingleFreeCondVar b₁ L' β θ e_f h u_free ∧
    threeSliceSingleFreeCondVar b₁ L' β θ e_f h u_free ≤
      Real.exp (24 * |β|) * singleFreeHaarVar e_f h u_free := by
  obtain ⟨M, hM⟩ := hb
  set φ : SU2Mat → ℝ := fun g => h (Function.update u_free e_f g)
  have hφm : Measurable φ := hm.comp (measurable_update_free u_free e_f)
  have hφb : ∃ M' : ℝ, ∀ g, |φ g| ≤ M' := ⟨M, fun g => hM _⟩
  set ν := threeSliceSingleFreeCondLaw b₁ L' β θ e_f u_free
  set d : SU2Mat → ℝ := fun g =>
    threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g /
      threeSliceSingleFreeZ b₁ L' β θ e_f u_free
  have hdm : Measurable d := (measurable_threeSliceSingleFreeWeight θ e_f u_free).div_const _
  have hd_nn : ∀ g, 0 ≤ d g := fun g =>
    div_nonneg (threeSliceSingleFreeWeight_pos θ e_f u_free g).le
      (threeSliceSingleFreeZ_pos θ e_f u_free).le
  have hint_sq_haar : ∀ c : ℝ, Integrable (fun g => (φ g - c) ^ 2) su2Haar := fun c => by
    refine Integrable.of_bound (((hφm.sub measurable_const).pow_const 2).aestronglyMeasurable)
      ((max M 0 + |c|) ^ 2) (Eventually.of_forall fun g => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : |φ g - c| ≤ max M 0 + |c| :=
      by have h1 := abs_sub (φ g) c; have h2 : |φ g| ≤ max M 0 := (hM _).trans (le_max_left M 0); linarith
    nlinarith [sq_abs (φ g - c), abs_nonneg (φ g - c)]
  have hint_sq_d : ∀ c : ℝ, Integrable (fun g => d g * (φ g - c) ^ 2) su2Haar := fun c => by
    refine Integrable.of_bound ((hdm.mul ((hφm.sub measurable_const).pow_const 2)).aestronglyMeasurable)
      (Real.exp (24 * |β|) * (max M 0 + |c|) ^ 2) (Eventually.of_forall fun g => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hd_nn g) (sq_nonneg _))]
    have h1 : |φ g - c| ≤ max M 0 + |c| :=
      by have h1 := abs_sub (φ g) c; have h2 : |φ g| ≤ max M 0 := (hM _).trans (le_max_left M 0); linarith
    have hsq : (φ g - c) ^ 2 ≤ (max M 0 + |c|) ^ 2 := by
      nlinarith [sq_abs (φ g - c), abs_nonneg (φ g - c)]
    exact mul_le_mul (threeSliceSingleFreeDensity_bounds θ e_f u_free g).2 hsq
      (sq_nonneg _) (Real.exp_pos _).le
  have hint_nu : ∀ c : ℝ, ∫ g, (φ g - c) ^ 2 ∂ν = ∫ g, d g * (φ g - c) ^ 2 ∂su2Haar := fun c => by
    unfold ν
    rw [integral_threeSliceSingleFreeCondLaw, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only [d]; ring
  constructor
  · set m_ν := ∫ g, φ g ∂ν
    calc Real.exp (-(24 * |β|)) * singleFreeHaarVar e_f h u_free
        ≤ Real.exp (-(24 * |β|)) * ∫ g, (φ g - m_ν) ^ 2 ∂su2Haar :=
            mul_le_mul_of_nonneg_left (centeredVar_le_integral_sq_sub (μ := su2Haar) hφm hφb m_ν) (Real.exp_pos _).le
      _ = ∫ g, Real.exp (-(24 * |β|)) * (φ g - m_ν) ^ 2 ∂su2Haar := (integral_const_mul _ _).symm
      _ ≤ ∫ g, d g * (φ g - m_ν) ^ 2 ∂su2Haar :=
            integral_mono ((hint_sq_haar m_ν).const_mul _) (hint_sq_d m_ν) fun g =>
              mul_le_mul_of_nonneg_right (threeSliceSingleFreeDensity_bounds θ e_f u_free g).1
                (sq_nonneg _)
      _ = threeSliceSingleFreeCondVar b₁ L' β θ e_f h u_free := (hint_nu m_ν).symm
  · set m_H := ∫ g, φ g ∂su2Haar
    calc threeSliceSingleFreeCondVar b₁ L' β θ e_f h u_free
        ≤ ∫ g, (φ g - m_H) ^ 2 ∂ν := centeredVar_le_integral_sq_sub (μ := ν) hφm hφb m_H
      _ = ∫ g, d g * (φ g - m_H) ^ 2 ∂su2Haar := hint_nu m_H
      _ ≤ ∫ g, Real.exp (24 * |β|) * (φ g - m_H) ^ 2 ∂su2Haar :=
            integral_mono (hint_sq_d m_H) ((hint_sq_haar m_H).const_mul _) fun g =>
              mul_le_mul_of_nonneg_right (threeSliceSingleFreeDensity_bounds θ e_f u_free g).2
                (sq_nonneg _)
      _ = Real.exp (24 * |β|) * singleFreeHaarVar e_f h u_free := integral_const_mul _ _

end ThreeSliceSingleFreeCollar

-- ============================================================================
-- Section 3: Volume-Independent Local Comparison Beating `exp(24 |β| L³)`
-- ============================================================================

section VolumeIndependentComparison

variable {b₁ L' : ℕ} [NeZero b₁] [NeZero L'] {β : ℝ}

/-- **Pointwise Single-Link Vacuum-Fibre vs Three-Slice Variance Comparison (`exp(48 |β|)`):**
Completely independent of total spatial volume `L'` and block side `b₁`! -/
theorem singleFreeCondVar_le_threeSliceSingleFreeCondVar
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (θ : ThreeSliceFiberParam b₁ L') (e_f : FreeEdge b₁ L')
    {h : FreeConfig b₁ L' → ℝ} (hm : Measurable h) (hb : ∃ M : ℝ, ∀ u, |h u| ≤ M)
    (u_free : FreeConfig b₁ L') :
    singleFreeCondVar E θ.2 e_f h u_free ≤
      Real.exp (48 * |β|) * threeSliceSingleFreeCondVar b₁ L' β θ e_f h u_free := by
  have hvac := (singleFreeCondVar_haar_comparison E θ.2 e_f hm hb u_free).2
  have h3 := (threeSliceSingleFreeCondVar_haar_comparison (β := β) θ e_f hm hb u_free).1
  have hexp : Real.exp (24 * |β|) = Real.exp (48 * |β|) * Real.exp (-(24 * |β|)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc singleFreeCondVar E θ.2 e_f h u_free
      ≤ Real.exp (24 * |β|) * singleFreeHaarVar e_f h u_free := hvac
    _ = Real.exp (48 * |β|) * (Real.exp (-(24 * |β|)) * singleFreeHaarVar e_f h u_free) := by
          rw [hexp]; ring
    _ ≤ Real.exp (48 * |β|) * threeSliceSingleFreeCondVar b₁ L' β θ e_f h u_free :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

/-- Single-link disintegration inequality on `threeSliceFiberCondLaw`:
for every single free link `e_f`, the `threeSliceFiberCondLaw`-average of
`threeSliceSingleFreeCondVar` is at most the total fibre variance `centeredVar`. -/
lemma measurable_threeSliceSingleFreeZ_fiber (θ : ThreeSliceFiberParam b₁ L') (e_f : FreeEdge b₁ L') :
    Measurable (threeSliceSingleFreeZ b₁ L' β θ e_f) := by
  unfold threeSliceSingleFreeZ threeSliceSingleFreeWeight
  exact (show StronglyMeasurable (Function.uncurry fun u g =>
      threeSliceFiberWeight b₁ L' β θ (Function.update u e_f g)) from
    ((measurable_threeSliceFiberWeight_fiber θ).comp (measurable_update_pair e_f)).stronglyMeasurable).integral_prod_right.measurable

lemma measurable_threeSliceSingleFreeCondIntegral (θ : ThreeSliceFiberParam b₁ L')
    (e_f : FreeEdge b₁ L') {φ : FreeConfig b₁ L' → ℝ} (hφm : Measurable φ) :
    Measurable (fun u_free : FreeConfig b₁ L' =>
      ∫ g, φ (Function.update u_free e_f g) ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f u_free)) := by
  have heq : (fun u_free : FreeConfig b₁ L' =>
      ∫ g, φ (Function.update u_free e_f g) ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f u_free)) =
    fun u_free => (threeSliceSingleFreeZ b₁ L' β θ e_f u_free)⁻¹ *
      ∫ g, threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g *
        φ (Function.update u_free e_f g) ∂su2Haar := by
    ext u_free; exact integral_threeSliceSingleFreeCondLaw θ e_f u_free
  rw [heq]
  refine (measurable_threeSliceSingleFreeZ_fiber θ e_f).inv.mul ?_
  exact (show StronglyMeasurable (Function.uncurry fun u g =>
      threeSliceFiberWeight b₁ L' β θ (Function.update u e_f g) * φ (Function.update u e_f g)) from
    (((measurable_threeSliceFiberWeight_fiber θ).comp (measurable_update_pair e_f)).mul
      (hφm.comp (measurable_update_pair e_f))).stronglyMeasurable).integral_prod_right.measurable

lemma measurable_threeSliceSingleFreeCondVar_fiber (θ : ThreeSliceFiberParam b₁ L')
    (e_f : FreeEdge b₁ L') {h : FreeConfig b₁ L' → ℝ} (hm : Measurable h) :
    Measurable (fun u_free : FreeConfig b₁ L' =>
      threeSliceSingleFreeCondVar b₁ L' β θ e_f h u_free) := by
  have hmean_m := measurable_threeSliceSingleFreeCondIntegral (β := β) θ e_f hm
  have heq : (fun u_free => threeSliceSingleFreeCondVar b₁ L' β θ e_f h u_free) =
    fun u_free => (threeSliceSingleFreeZ b₁ L' β θ e_f u_free)⁻¹ *
      ∫ g, threeSliceSingleFreeWeight b₁ L' β θ e_f u_free g *
        (h (Function.update u_free e_f g) -
          ∫ x, h (Function.update u_free e_f x) ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f u_free)) ^ 2
        ∂su2Haar := by
    ext u_free; unfold threeSliceSingleFreeCondVar centeredVar
    exact integral_threeSliceSingleFreeCondLaw θ e_f u_free
  rw [heq]
  refine (measurable_threeSliceSingleFreeZ_fiber θ e_f).inv.mul ?_
  exact (show StronglyMeasurable (Function.uncurry fun u g =>
      threeSliceFiberWeight b₁ L' β θ (Function.update u e_f g) *
        (h (Function.update u e_f g) -
          ∫ x, h (Function.update u e_f x) ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f u)) ^ 2) from
    (((measurable_threeSliceFiberWeight_fiber θ).comp (measurable_update_pair e_f)).mul
      (((hm.comp (measurable_update_pair e_f)).sub
        (hmean_m.comp measurable_fst)).pow_const 2)).stronglyMeasurable).integral_prod_right.measurable

theorem threeSliceSingleFreeCondVar_avg_le_fiberCondVar
    (θ : ThreeSliceFiberParam b₁ L') (e_f : FreeEdge b₁ L')
    (h : BoundedMeasurableObs (FreeConfig b₁ L')) :
    ∫ u_free, threeSliceSingleFreeCondVar b₁ L' β θ e_f (fun u => h u) u_free
        ∂(threeSliceFiberCondLaw b₁ L' β θ) ≤
      centeredVar (threeSliceFiberCondLaw b₁ L' β θ) (fun u => h u) := by
  obtain ⟨M, hM⟩ := h.bounded'
  set μ_f := threeSliceFiberCondLaw b₁ L' β θ
  set m_h := ∫ u, h u ∂μ_f
  have hpt : ∀ u_free : FreeConfig b₁ L',
      threeSliceSingleFreeCondVar b₁ L' β θ e_f (fun u => h u) u_free ≤
        ∫ g, (h (Function.update u_free e_f g) - m_h) ^ 2
          ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f u_free) := fun u_free =>
    centeredVar_le_integral_sq_sub (μ := threeSliceSingleFreeCondLaw b₁ L' β θ e_f u_free)
      (h.measurable'.comp (measurable_update_free u_free e_f)) ⟨M, fun _ => hM _⟩ m_h
  have hdisint : ∫ u_free, (∫ g, (h (Function.update u_free e_f g) - m_h) ^ 2
        ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f u_free)) ∂μ_f =
      ∫ u_free, (h u_free - m_h) ^ 2 ∂μ_f := by
    set φ : FreeConfig b₁ L' → ℝ := fun u => (h u - m_h) ^ 2
    have hφm : Measurable φ := (h.measurable'.sub measurable_const).pow_const 2
    have hφb : ∀ u, |φ u| ≤ (max M 0 + |m_h|) ^ 2 := fun u => by
      dsimp only [φ]
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 : |h u - m_h| ≤ max M 0 + |m_h| := by
        have ha := abs_sub (h u) m_h
        have hb : |h u| ≤ max M 0 := (hM u).trans (le_max_left M 0)
        linarith
      nlinarith [sq_abs (h u - m_h), abs_nonneg (h u - m_h)]
    rw [integral_threeSliceFiberCondLaw, integral_threeSliceFiberCondLaw]
    have hmp := measurePreserving_singleFreeSplitEquiv (b₁ := b₁) (L' := L') e_f
    set eqv := singleFreeSplitEquiv (b₁ := b₁) (L' := L') e_f
    have hZ_other : ∀ (g : SU2Mat) (u_other : OtherFreeConfig e_f),
        threeSliceSingleFreeZ b₁ L' β θ e_f (eqv (g, u_other)) =
          ∫ x, threeSliceFiberWeight b₁ L' β θ (eqv (x, u_other)) ∂su2Haar := by
      intro g u_other; unfold threeSliceSingleFreeZ threeSliceSingleFreeWeight
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact congrArg (threeSliceFiberWeight b₁ L' β θ)
        (singleFreeSplitEquiv_eq_update e_f g x u_other)
    have hWmax : ∃ Wmax : ℝ, 0 ≤ Wmax ∧ ∀ u, threeSliceFiberWeight b₁ L' β θ u ≤ Wmax :=
      ⟨_, (Real.exp_pos _).le, fun u => threeSliceFiberWeight_le_upper θ u⟩
    obtain ⟨Wmax, hWmax_nn, hWmax⟩ := hWmax
    have hInt_L : Integrable (fun q : SU2Mat × OtherFreeConfig e_f =>
        (threeSliceFiberWeight b₁ L' β θ (eqv q) / threeSliceFiberZ b₁ L' β θ) *
          ∫ x, φ (Function.update (eqv q) e_f x)
            ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f (eqv q)))
        (su2Haar.prod (otherFreeHaar e_f)) := by
      refine Integrable.of_bound
        ((((measurable_threeSliceFiberWeight_fiber θ).comp eqv.measurable).div_const _).mul
          ((measurable_threeSliceSingleFreeCondIntegral (β := β) θ e_f hφm).comp eqv.measurable)).aestronglyMeasurable
        ((Wmax / threeSliceFiberZ b₁ L' β θ) * (max M 0 + |m_h|) ^ 2)
        (Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (threeSliceFiberWeight_pos θ _).le (threeSliceFiberZ_pos θ).le)]
      have hIbd : |∫ x, φ (Function.update (eqv q) e_f x)
          ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f (eqv q))| ≤ (max M 0 + |m_h|) ^ 2 := by
        calc _ ≤ ∫ x, |φ (Function.update (eqv q) e_f x)|
              ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f (eqv q)) := abs_integral_le_integral_abs
          _ ≤ ∫ _x, (max M 0 + |m_h|) ^ 2
              ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f (eqv q)) := by
                refine integral_mono ?_ (integrable_const _) fun x => hφb _
                exact Integrable.of_bound
                  (hφm.comp (measurable_update_free _ e_f)).abs.aestronglyMeasurable
                  ((max M 0 + |m_h|) ^ 2) (Eventually.of_forall fun x => by
                    rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hφb _)
          _ = (max M 0 + |m_h|) ^ 2 := by simp [probReal_univ]
      exact mul_le_mul (div_le_div_of_nonneg_right (hWmax _) (threeSliceFiberZ_pos θ).le)
        hIbd (abs_nonneg _) (div_nonneg hWmax_nn (threeSliceFiberZ_pos θ).le)
    have hInt_R : Integrable (fun q : SU2Mat × OtherFreeConfig e_f =>
        (threeSliceFiberWeight b₁ L' β θ (eqv q) / threeSliceFiberZ b₁ L' β θ) * φ (eqv q))
        (su2Haar.prod (otherFreeHaar e_f)) := by
      refine Integrable.of_bound
        ((((measurable_threeSliceFiberWeight_fiber θ).comp eqv.measurable).div_const _).mul
          (hφm.comp eqv.measurable)).aestronglyMeasurable
        ((Wmax / threeSliceFiberZ b₁ L' β θ) * (max M 0 + |m_h|) ^ 2)
        (Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (threeSliceFiberWeight_pos θ _).le (threeSliceFiberZ_pos θ).le)]
      exact mul_le_mul (div_le_div_of_nonneg_right (hWmax _) (threeSliceFiberZ_pos θ).le)
        (hφb _) (abs_nonneg _) (div_nonneg hWmax_nn (threeSliceFiberZ_pos θ).le)
    rw [← hmp.integral_comp' (g := fun u => (threeSliceFiberWeight b₁ L' β θ u / threeSliceFiberZ b₁ L' β θ) *
        ∫ x, φ (Function.update u e_f x) ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f u)),
      ← hmp.integral_comp' (g := fun u => (threeSliceFiberWeight b₁ L' β θ u / threeSliceFiberZ b₁ L' β θ) * φ u)]
    rw [integral_prod_symm _ hInt_L, integral_prod_symm _ hInt_R]
    refine integral_congr_ae (Eventually.of_forall fun u_other => ?_)
    dsimp only
    have hinner_eq : ∀ g : SU2Mat,
        ∫ x, φ (Function.update (eqv (g, u_other)) e_f x)
          ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f (eqv (g, u_other))) =
        (∫ x, threeSliceFiberWeight b₁ L' β θ (eqv (x, u_other)) ∂su2Haar)⁻¹ *
          ∫ x, threeSliceFiberWeight b₁ L' β θ (eqv (x, u_other)) *
            φ (eqv (x, u_other)) ∂su2Haar := by
      intro g
      rw [integral_threeSliceSingleFreeCondLaw, hZ_other g u_other]
      refine congrArg ((∫ x, threeSliceFiberWeight b₁ L' β θ (eqv (x, u_other)) ∂su2Haar)⁻¹ * ·) ?_
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hupd : Function.update (eqv (g, u_other)) e_f x = eqv (x, u_other) :=
        singleFreeSplitEquiv_eq_update e_f g x u_other
      unfold threeSliceSingleFreeWeight; dsimp only; rw [hupd]
    have hZ_o_pos : 0 < ∫ x, threeSliceFiberWeight b₁ L' β θ (eqv (x, u_other)) ∂su2Haar := by
      rw [← hZ_other 1 u_other]; exact threeSliceSingleFreeZ_pos θ e_f _
    calc ∫ g, (threeSliceFiberWeight b₁ L' β θ (eqv (g, u_other)) / threeSliceFiberZ b₁ L' β θ) *
            ∫ x, φ (Function.update (eqv (g, u_other)) e_f x)
              ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f (eqv (g, u_other))) ∂su2Haar
        = ∫ g, (threeSliceFiberWeight b₁ L' β θ (eqv (g, u_other)) / threeSliceFiberZ b₁ L' β θ) *
            ((∫ x, threeSliceFiberWeight b₁ L' β θ (eqv (x, u_other)) ∂su2Haar)⁻¹ *
              ∫ x, threeSliceFiberWeight b₁ L' β θ (eqv (x, u_other)) *
                φ (eqv (x, u_other)) ∂su2Haar) ∂su2Haar := by
            refine integral_congr_ae (Eventually.of_forall fun g => ?_)
            dsimp only; rw [hinner_eq g]
      _ = (∫ g, threeSliceFiberWeight b₁ L' β θ (eqv (g, u_other)) ∂su2Haar) *
            ((threeSliceFiberZ b₁ L' β θ)⁻¹ *
              ((∫ x, threeSliceFiberWeight b₁ L' β θ (eqv (x, u_other)) ∂su2Haar)⁻¹ *
                ∫ x, threeSliceFiberWeight b₁ L' β θ (eqv (x, u_other)) *
                  φ (eqv (x, u_other)) ∂su2Haar)) := by
            rw [← integral_mul_const]
            refine integral_congr_ae (Eventually.of_forall fun g => ?_)
            dsimp only; ring
      _ = (threeSliceFiberZ b₁ L' β θ)⁻¹ *
            ∫ x, threeSliceFiberWeight b₁ L' β θ (eqv (x, u_other)) *
              φ (eqv (x, u_other)) ∂su2Haar := by
            have hne := hZ_o_pos.ne'
            field_simp [hne]
      _ = ∫ g, (threeSliceFiberWeight b₁ L' β θ (eqv (g, u_other)) / threeSliceFiberZ b₁ L' β θ) *
            φ (eqv (g, u_other)) ∂su2Haar := by
            rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun g => ?_)
            dsimp only; ring
  calc ∫ u_free, threeSliceSingleFreeCondVar b₁ L' β θ e_f (fun u => h u) u_free ∂μ_f
      ≤ ∫ u_free, (∫ g, (h (Function.update u_free e_f g) - m_h) ^ 2
          ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f u_free)) ∂μ_f := by
        refine integral_mono ?_ ?_ hpt
        · refine Integrable.of_bound
            (measurable_threeSliceSingleFreeCondVar_fiber (β := β) θ e_f h.measurable').aestronglyMeasurable
            ((max M 0) ^ 2) (Eventually.of_forall fun u_free => ?_)
          unfold threeSliceSingleFreeCondVar
          rw [Real.norm_of_nonneg (centeredVar_nonneg _ _)]
          have h1 := centeredVar_le_integral_sq_sub
            (μ := threeSliceSingleFreeCondLaw b₁ L' β θ e_f u_free)
            (h.measurable'.comp (measurable_update_free u_free e_f)) ⟨M, fun _ => hM _⟩ 0
          have h2 : ∫ g, (h (Function.update u_free e_f g) - 0) ^ 2
              ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f u_free) ≤ (max M 0) ^ 2 := by
            calc _ ≤ ∫ _g, (max M 0) ^ 2 ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f u_free) := by
                  refine integral_mono ?_ (integrable_const _) fun g => ?_
                  · refine Integrable.of_bound
                      (((h.measurable'.comp (measurable_update_free u_free e_f)).sub measurable_const).pow_const 2).aestronglyMeasurable
                      ((max M 0) ^ 2) (Eventually.of_forall fun g => ?_)
                    rw [Real.norm_of_nonneg (sq_nonneg _), sub_zero]
                    have hg : |h (Function.update u_free e_f g)| ≤ max M 0 :=
                      (hM _).trans (le_max_left M 0)
                    nlinarith [sq_abs (h (Function.update u_free e_f g)),
                      abs_nonneg (h (Function.update u_free e_f g))]
                  · rw [sub_zero]
                    have hg : |h (Function.update u_free e_f g)| ≤ max M 0 :=
                      (hM _).trans (le_max_left M 0)
                    nlinarith [sq_abs (h (Function.update u_free e_f g)),
                      abs_nonneg (h (Function.update u_free e_f g))]
              _ = (max M 0) ^ 2 := by simp [probReal_univ]
          exact h1.trans h2
        · refine Integrable.of_bound
            (measurable_threeSliceSingleFreeCondIntegral (β := β) θ e_f
              ((h.measurable'.sub measurable_const).pow_const 2)).aestronglyMeasurable
            ((max M 0 + |m_h|) ^ 2) (Eventually.of_forall fun u_free => ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
          calc ∫ g, (h (Function.update u_free e_f g) - m_h) ^ 2
                ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f u_free)
              ≤ ∫ _g, (max M 0 + |m_h|) ^ 2
                  ∂(threeSliceSingleFreeCondLaw b₁ L' β θ e_f u_free) := by
                refine integral_mono ?_ (integrable_const _) fun g => ?_
                · refine Integrable.of_bound
                    (((h.measurable'.comp (measurable_update_free u_free e_f)).sub measurable_const).pow_const 2).aestronglyMeasurable
                    ((max M 0 + |m_h|) ^ 2) (Eventually.of_forall fun g => ?_)
                  rw [Real.norm_of_nonneg (sq_nonneg _)]
                  have h1 : |h (Function.update u_free e_f g) - m_h| ≤ max M 0 + |m_h| := by
                    have ha := abs_sub (h (Function.update u_free e_f g)) m_h
                    have hb : |h (Function.update u_free e_f g)| ≤ max M 0 :=
                      (hM _).trans (le_max_left M 0)
                    linarith
                  nlinarith [sq_abs (h (Function.update u_free e_f g) - m_h),
                    abs_nonneg (h (Function.update u_free e_f g) - m_h)]
                · have h1 : |h (Function.update u_free e_f g) - m_h| ≤ max M 0 + |m_h| := by
                    have ha := abs_sub (h (Function.update u_free e_f g)) m_h
                    have hb : |h (Function.update u_free e_f g)| ≤ max M 0 :=
                      (hM _).trans (le_max_left M 0)
                    linarith
                  nlinarith [sq_abs (h (Function.update u_free e_f g) - m_h),
                    abs_nonneg (h (Function.update u_free e_f g) - m_h)]
            _ = (max M 0 + |m_h|) ^ 2 := by simp [probReal_univ]
    _ = centeredVar μ_f (fun u => h u) := hdisint

/-- `oneSidedLoss E f = doobDissip E 2 f` (exact identity via self-adjointness of `doobMarkovOp E`). -/
theorem oneSidedLoss_eq_doobDissip_two {L : ℕ} [NeZero L]
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    oneSidedLoss E f = doobDissip E 2 f := by
  unfold oneSidedLoss doobDissip
  have hsub := l2Inner_sub_right (groundStateMeasure E) f f ((doobMarkovOp E)^[2] f)
  rw [l2Inner_self_eq_l2NormSq] at hsub
  rw [hsub]
  change l2NormSq (groundStateMeasure E) f - l2NormSq (groundStateMeasure E) (doobMarkovOp E f) =
    l2NormSq (groundStateMeasure E) f -
      l2Inner (groundStateMeasure E) f (doobMarkovOp E (doobMarkovOp E f))
  have hsa := doobMarkovOp_selfAdjoint E f (doobMarkovOp E f)
  rw [l2Inner_self_eq_l2NormSq] at hsa
  rw [hsa]

/-- Fibre two-sided conditional variance `E[Var(f(Y₀) | Y₋, Y₊, W(Y₀))]` on `threeSliceLaw E`. -/
def threeSliceFiberCondVarAvg (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) : ℝ :=
  ∫ p, Var[(fun p => f (Y0 p)); threeSliceLaw E | threeSliceFiberSigma b₁ L'] p
    ∂(threeSliceLaw E)

/-- **Exact Constant-1 Dominance of Fibre Two-Sided Conditional Variance by `twoSidedLoss`:**
`threeSliceFiberCondVarAvg E f ≤ twoSidedLoss E f ≤ oneSidedLoss E f` (ZERO `β`, `L'`, or `b₁` loss!). -/
theorem threeSliceFiberCondVarAvg_le_twoSidedLoss
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    threeSliceFiberCondVarAvg E f ≤ twoSidedLoss E f := by
  have hm_nb := neighbourSigma_le (S := spatialTorus3D (b₁ * L'))
    (vacuumThreeSliceLaw_threeSliceLaw E).meas_m (vacuumThreeSliceLaw_threeSliceLaw E).meas_1
  have hm_fib := threeSliceFiberSigma_le b₁ L'
  have hle := neighbourSigma_le_threeSliceFiberSigma b₁ L'
  have hX := memLp_obs_Y0 E f
  have hG : MemLp ((threeSliceLaw E)[(fun p => f (Y0 p)) |
      neighbourSigma (Ym (S := spatialTorus3D (b₁ * L'))) (Y1 (S := spatialTorus3D (b₁ * L')))])
      2 (threeSliceLaw E) := hX.condExp one_le_two
  have hGm : StronglyMeasurable[threeSliceFiberSigma b₁ L']
      ((threeSliceLaw E)[(fun p => f (Y0 p)) |
        neighbourSigma (Ym (S := spatialTorus3D (b₁ * L'))) (Y1 (S := spatialTorus3D (b₁ * L')))]) :=
    stronglyMeasurable_condExp.mono hle
  have hpyth := integral_sq_sub_eq_condVar_add hm_fib hX hG hGm
  have hL : ∫ p, (f (Y0 p) - (threeSliceLaw E)[(fun p => f (Y0 p)) |
      neighbourSigma (Ym (S := spatialTorus3D (b₁ * L'))) (Y1 (S := spatialTorus3D (b₁ * L'))) ] p) ^ 2
      ∂(threeSliceLaw E) = twoSidedLoss E f := by
    unfold twoSidedLoss condVar
    rw [integral_condExp hm_nb]
    rfl
  unfold threeSliceFiberCondVarAvg
  have hnn : 0 ≤ ∫ p, ((threeSliceLaw E)[(fun p => f (Y0 p)) | threeSliceFiberSigma b₁ L'] p -
      (threeSliceLaw E)[(fun p => f (Y0 p)) |
        neighbourSigma (Ym (S := spatialTorus3D (b₁ * L'))) (Y1 (S := spatialTorus3D (b₁ * L')))] p) ^ 2
      ∂(threeSliceLaw E) := integral_nonneg fun _ => sq_nonneg _
  linarith

/-- Exact integral formula for `threeSliceFiberCondVarAvg E f` in terms of `threeSliceFiberCondLaw`. -/
lemma threeSliceFiberCondVarAvg_eq_integral_centeredVar
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    threeSliceFiberCondVarAvg E f =
      ∫ p, centeredVar (threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p))
        (fun u_free => fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (Y0 p)) u_free)
        ∂(threeSliceLaw E) := by
  obtain ⟨M, hM⟩ := f.bounded'
  unfold threeSliceFiberCondVarAvg condVar
  rw [integral_condExp (threeSliceFiberSigma_le b₁ L')]
  have hce := condExp_threeSliceLaw_fiber_eq_ae E f
  have hstep1 : ∫ p, (f (Y0 p) -
      (threeSliceLaw E)[(fun p => f (Y0 p)) | threeSliceFiberSigma b₁ L'] p) ^ 2 ∂(threeSliceLaw E) =
    ∫ p, (f (Y0 p) - ∫ u_free, fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (Y0 p)) u_free
        ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p))) ^ 2 ∂(threeSliceLaw E) := by
    refine integral_congr_ae ?_
    filter_upwards [hce] with p hp
    rw [hp]
  change ∫ p, (f (Y0 p) - (threeSliceLaw E)[(fun p => f (Y0 p)) | threeSliceFiberSigma b₁ L'] p) ^ 2
      ∂(threeSliceLaw E) = _
  rw [hstep1]
  -- Apply `threeSliceLaw_fiber_disintegration_testing` on `s = Set.univ`.
  set meanF : ThreeSliceFiberParam b₁ L' → ℝ := fun θ =>
    ∫ u_free, f (fiberCoordEquiv b₁ L' (θ.2, u_free)) ∂(threeSliceFiberCondLaw b₁ L' β θ)
  have hm_meanF : Measurable meanF := by
    have heq : meanF = fun θ => (threeSliceFiberZ b₁ L' β θ)⁻¹ *
        ∫ u_free, threeSliceFiberWeight b₁ L' β θ u_free *
          f (fiberCoordEquiv b₁ L' (θ.2, u_free)) ∂(freeHaar b₁ L') := by
      ext θ; unfold meanF
      rw [integral_threeSliceFiberCondLaw, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only; ring
    rw [heq]
    refine (measurable_threeSliceFiberZ b₁ L' β).inv.mul ?_
    exact (show StronglyMeasurable (Function.uncurry fun θ u_free =>
        threeSliceFiberWeight b₁ L' β θ u_free * f (fiberCoordEquiv b₁ L' (θ.2, u_free))) from
      ((measurable_threeSliceFiberWeight_joint b₁ L' β).mul
        (f.measurable'.comp ((fiberCoordEquiv b₁ L').measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable).integral_prod_right.measurable
  have hmeanF_bd : ∀ θ, |meanF θ| ≤ max M 0 := fun θ => by
    unfold meanF
    calc |∫ u_free, f (fiberCoordEquiv b₁ L' (θ.2, u_free)) ∂(threeSliceFiberCondLaw b₁ L' β θ)|
        ≤ ∫ u_free, |f (fiberCoordEquiv b₁ L' (θ.2, u_free))| ∂(threeSliceFiberCondLaw b₁ L' β θ) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _u, max M 0 ∂(threeSliceFiberCondLaw b₁ L' β θ) := by
            refine integral_mono ?_ (integrable_const _) fun u => (hM _).trans (le_max_left M 0)
            exact Integrable.of_bound
              ((fiberSliceObs b₁ L' f θ.2).measurable'.abs.aestronglyMeasurable) (max M 0)
              (Eventually.of_forall fun u => by
                rw [Real.norm_of_nonneg (abs_nonneg _)]; exact (hM _).trans (le_max_left M 0))
      _ = max M 0 := by simp [probReal_univ]
  have hdis := threeSliceLaw_fiber_disintegration_testing E (s := Set.univ) MeasurableSet.univ
    (F := fun p => (f (Y0 p) - meanF (threeSliceFiberProj b₁ L' p)) ^ 2)
    (((f.measurable'.comp (measurable_snd.comp measurable_fst)).sub
      (hm_meanF.comp (measurable_threeSliceFiberProj b₁ L'))).pow_const 2)
    ⟨(2 * max M 0) ^ 2, fun p => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 : |f (Y0 p) - meanF (threeSliceFiberProj b₁ L' p)| ≤ 2 * max M 0 := by
        have ha := abs_sub (f (Y0 p)) (meanF (threeSliceFiberProj b₁ L' p))
        have hb : |f (Y0 p)| ≤ max M 0 := (hM (Y0 p)).trans (le_max_left M 0)
        linarith [hmeanF_bd (threeSliceFiberProj b₁ L' p)]
      nlinarith [sq_abs (f (Y0 p) - meanF (threeSliceFiberProj b₁ L' p)),
        abs_nonneg (f (Y0 p) - meanF (threeSliceFiberProj b₁ L' p))]⟩
  rw [Measure.restrict_univ] at hdis
  change ∫ p, (f (Y0 p) - meanF (threeSliceFiberProj b₁ L' p)) ^ 2 ∂(threeSliceLaw E) = _
  rw [← hdis]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  unfold centeredVar
  refine integral_congr_ae (Eventually.of_forall fun u_free => ?_)
  have hY0 : Y0 ((threeSliceFiberEquiv b₁ L').symm (threeSliceFiberProj b₁ L' p, u_free)) =
      fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 p), u_free) := rfl
  have hproj : threeSliceFiberProj b₁ L'
        ((threeSliceFiberEquiv b₁ L').symm (threeSliceFiberProj b₁ L' p, u_free)) =
      threeSliceFiberProj b₁ L' p := by
    rw [threeSliceFiberProj_eq_fst, MeasurableEquiv.apply_symm_apply]
  dsimp only
  rw [hY0, hproj]
  rfl

/-- Joint measurability of `U₀ ↦ singleFreeCondVar E (spatialBlockMap U₀) e_f (fiberSliceObs f) u_free(U₀)`. -/
lemma measurable_singleFreeCondVar_U0
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (e_f : FreeEdge b₁ L')
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    Measurable (fun U0 : SpatialConfig (spatialTorus3D (b₁ * L')) =>
      singleFreeCondVar E (spatialBlockMap b₁ L' U0) e_f
        (fun u => fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' U0) u)
        ((fiberCoordEquiv b₁ L').symm U0).2) := by
  have hm_upd : Measurable (fun q : SpatialConfig (spatialTorus3D (b₁ * L')) × SU2Mat =>
      fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' q.1,
        Function.update ((fiberCoordEquiv b₁ L').symm q.1).2 e_f q.2)) :=
    (fiberCoordEquiv b₁ L').measurable.comp
      (((measurable_spatialBlockMap b₁ L').comp measurable_fst).prodMk
        ((measurable_update_pair e_f).comp
          ((measurable_snd.comp ((fiberCoordEquiv b₁ L').symm.measurable.comp measurable_fst)).prodMk
            measurable_snd)))
  have hm_W : Measurable (fun q : SpatialConfig (spatialTorus3D (b₁ * L')) × SU2Mat =>
      singleFreeWeight E (spatialBlockMap b₁ L' q.1) e_f
        ((fiberCoordEquiv b₁ L').symm q.1).2 q.2) := by
    unfold singleFreeWeight; exact (E.ψ0.measurable'.comp hm_upd).pow_const 2
  have hm_Z : Measurable (fun U0 : SpatialConfig (spatialTorus3D (b₁ * L')) =>
      singleFreeZ E (spatialBlockMap b₁ L' U0) e_f ((fiberCoordEquiv b₁ L').symm U0).2) := by
    unfold singleFreeZ
    exact (show StronglyMeasurable (Function.uncurry fun U0 g =>
        singleFreeWeight E (spatialBlockMap b₁ L' U0) e_f
          ((fiberCoordEquiv b₁ L').symm U0).2 g) from
      hm_W.stronglyMeasurable).integral_prod_right.measurable
  have hm_mean : Measurable (fun U0 : SpatialConfig (spatialTorus3D (b₁ * L')) =>
      ∫ g, f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' U0,
          Function.update ((fiberCoordEquiv b₁ L').symm U0).2 e_f g))
        ∂(singleFreeCondLaw E (spatialBlockMap b₁ L' U0) e_f ((fiberCoordEquiv b₁ L').symm U0).2)) := by
    have heq : (fun U0 => ∫ g, f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' U0,
          Function.update ((fiberCoordEquiv b₁ L').symm U0).2 e_f g))
        ∂(singleFreeCondLaw E (spatialBlockMap b₁ L' U0) e_f ((fiberCoordEquiv b₁ L').symm U0).2)) =
      fun U0 => (singleFreeZ E (spatialBlockMap b₁ L' U0) e_f ((fiberCoordEquiv b₁ L').symm U0).2)⁻¹ *
        ∫ g, singleFreeWeight E (spatialBlockMap b₁ L' U0) e_f ((fiberCoordEquiv b₁ L').symm U0).2 g *
          f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' U0,
            Function.update ((fiberCoordEquiv b₁ L').symm U0).2 e_f g)) ∂su2Haar := by
      ext U0; exact integral_singleFreeCondLaw' E _ e_f _
    rw [heq]
    refine hm_Z.inv.mul ?_
    exact (show StronglyMeasurable (Function.uncurry fun U0 g =>
        singleFreeWeight E (spatialBlockMap b₁ L' U0) e_f ((fiberCoordEquiv b₁ L').symm U0).2 g *
          f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' U0,
            Function.update ((fiberCoordEquiv b₁ L').symm U0).2 e_f g))) from
      (hm_W.mul (f.measurable'.comp hm_upd)).stronglyMeasurable).integral_prod_right.measurable
  have heq : (fun U0 : SpatialConfig (spatialTorus3D (b₁ * L')) =>
      singleFreeCondVar E (spatialBlockMap b₁ L' U0) e_f
        (fun u => fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' U0) u)
        ((fiberCoordEquiv b₁ L').symm U0).2) =
    fun U0 => (singleFreeZ E (spatialBlockMap b₁ L' U0) e_f ((fiberCoordEquiv b₁ L').symm U0).2)⁻¹ *
      ∫ g, singleFreeWeight E (spatialBlockMap b₁ L' U0) e_f ((fiberCoordEquiv b₁ L').symm U0).2 g *
        (f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' U0,
            Function.update ((fiberCoordEquiv b₁ L').symm U0).2 e_f g)) -
          ∫ x, f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' U0,
              Function.update ((fiberCoordEquiv b₁ L').symm U0).2 e_f x))
            ∂(singleFreeCondLaw E (spatialBlockMap b₁ L' U0) e_f
              ((fiberCoordEquiv b₁ L').symm U0).2)) ^ 2 ∂su2Haar := by
    ext U0; unfold singleFreeCondVar centeredVar fiberSliceObs
    exact integral_singleFreeCondLaw' E _ e_f _
  rw [heq]
  refine hm_Z.inv.mul ?_
  exact (show StronglyMeasurable (Function.uncurry fun U0 g =>
      singleFreeWeight E (spatialBlockMap b₁ L' U0) e_f ((fiberCoordEquiv b₁ L').symm U0).2 g *
        (f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' U0,
            Function.update ((fiberCoordEquiv b₁ L').symm U0).2 e_f g)) -
          ∫ x, f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' U0,
              Function.update ((fiberCoordEquiv b₁ L').symm U0).2 e_f x))
            ∂(singleFreeCondLaw E (spatialBlockMap b₁ L' U0) e_f
              ((fiberCoordEquiv b₁ L').symm U0).2)) ^ 2) from
    (hm_W.mul (((f.measurable'.comp hm_upd).sub
      (hm_mean.comp measurable_fst)).pow_const 2)).stronglyMeasurable).integral_prod_right.measurable

/-- Joint measurability of `p ↦ threeSliceSingleFreeCondVar` on `ThreeSliceConfig`. -/
lemma measurable_threeSliceSingleFreeCondVar_p
    (e_f : FreeEdge b₁ L')
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    Measurable (fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) =>
      threeSliceSingleFreeCondVar b₁ L' β (threeSliceFiberProj b₁ L' p) e_f
        (fun u => fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (Y0 p)) u)
        ((fiberCoordEquiv b₁ L').symm (Y0 p)).2) := by
  have hm_u : Measurable (fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) =>
      ((fiberCoordEquiv b₁ L').symm (Y0 p)).2) :=
    measurable_snd.comp ((fiberCoordEquiv b₁ L').symm.measurable.comp (measurable_snd.comp measurable_fst))
  have hm_upd : Measurable (fun q : ThreeSliceConfig (spatialTorus3D (b₁ * L')) × SU2Mat =>
      Function.update ((fiberCoordEquiv b₁ L').symm (Y0 q.1)).2 e_f q.2) :=
    (measurable_update_pair e_f).comp ((hm_u.comp measurable_fst).prodMk measurable_snd)
  have hm_W : Measurable (fun q : ThreeSliceConfig (spatialTorus3D (b₁ * L')) × SU2Mat =>
      threeSliceSingleFreeWeight b₁ L' β (threeSliceFiberProj b₁ L' q.1) e_f
        ((fiberCoordEquiv b₁ L').symm (Y0 q.1)).2 q.2) := by
    unfold threeSliceSingleFreeWeight threeSliceFiberWeight threeSliceFiberProj
    dsimp only [Ym, Y1]
    exact measurable_pinnedCentralSliceWeight_comp (spatialTorus3D (b₁ * L')) β
      ((measurable_fst.comp measurable_fst).comp measurable_fst)
      (measurable_snd.comp measurable_fst)
      ((fiberCoordEquiv b₁ L').measurable.comp
        (((measurable_spatialBlockMap b₁ L').comp
          ((measurable_snd.comp measurable_fst).comp measurable_fst)).prodMk hm_upd))
  have hm_Z : Measurable (fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) =>
      threeSliceSingleFreeZ b₁ L' β (threeSliceFiberProj b₁ L' p) e_f
        ((fiberCoordEquiv b₁ L').symm (Y0 p)).2) := by
    unfold threeSliceSingleFreeZ
    exact (show StronglyMeasurable (Function.uncurry fun p g =>
        threeSliceSingleFreeWeight b₁ L' β (threeSliceFiberProj b₁ L' p) e_f
          ((fiberCoordEquiv b₁ L').symm (Y0 p)).2 g) from
      hm_W.stronglyMeasurable).integral_prod_right.measurable
  have hm_fupd : Measurable (fun q : ThreeSliceConfig (spatialTorus3D (b₁ * L')) × SU2Mat =>
      f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 q.1),
        Function.update ((fiberCoordEquiv b₁ L').symm (Y0 q.1)).2 e_f q.2))) :=
    f.measurable'.comp ((fiberCoordEquiv b₁ L').measurable.comp
      (((measurable_spatialBlockMap b₁ L').comp
        ((measurable_snd.comp measurable_fst).comp measurable_fst)).prodMk hm_upd))
  have hm_mean : Measurable (fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) =>
      ∫ g, f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 p),
          Function.update ((fiberCoordEquiv b₁ L').symm (Y0 p)).2 e_f g))
        ∂(threeSliceSingleFreeCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p) e_f
          ((fiberCoordEquiv b₁ L').symm (Y0 p)).2)) := by
    have heq : (fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) =>
        ∫ g, f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 p),
            Function.update ((fiberCoordEquiv b₁ L').symm (Y0 p)).2 e_f g))
          ∂(threeSliceSingleFreeCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p) e_f
            ((fiberCoordEquiv b₁ L').symm (Y0 p)).2)) =
      fun p => (threeSliceSingleFreeZ b₁ L' β (threeSliceFiberProj b₁ L' p) e_f
          ((fiberCoordEquiv b₁ L').symm (Y0 p)).2)⁻¹ *
        ∫ g, threeSliceSingleFreeWeight b₁ L' β (threeSliceFiberProj b₁ L' p) e_f
            ((fiberCoordEquiv b₁ L').symm (Y0 p)).2 g *
          f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 p),
            Function.update ((fiberCoordEquiv b₁ L').symm (Y0 p)).2 e_f g)) ∂su2Haar := by
      ext p; exact integral_threeSliceSingleFreeCondLaw _ e_f _
    rw [heq]
    refine hm_Z.inv.mul ?_
    exact (show StronglyMeasurable (Function.uncurry fun p g =>
        threeSliceSingleFreeWeight b₁ L' β (threeSliceFiberProj b₁ L' p) e_f
            ((fiberCoordEquiv b₁ L').symm (Y0 p)).2 g *
          f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 p),
            Function.update ((fiberCoordEquiv b₁ L').symm (Y0 p)).2 e_f g))) from
      (hm_W.mul hm_fupd).stronglyMeasurable).integral_prod_right.measurable
  have heq : (fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) =>
      threeSliceSingleFreeCondVar b₁ L' β (threeSliceFiberProj b₁ L' p) e_f
        (fun u => fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (Y0 p)) u)
        ((fiberCoordEquiv b₁ L').symm (Y0 p)).2) =
    fun p => (threeSliceSingleFreeZ b₁ L' β (threeSliceFiberProj b₁ L' p) e_f
        ((fiberCoordEquiv b₁ L').symm (Y0 p)).2)⁻¹ *
      ∫ g, threeSliceSingleFreeWeight b₁ L' β (threeSliceFiberProj b₁ L' p) e_f
          ((fiberCoordEquiv b₁ L').symm (Y0 p)).2 g *
        (f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 p),
            Function.update ((fiberCoordEquiv b₁ L').symm (Y0 p)).2 e_f g)) -
          ∫ x, f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 p),
              Function.update ((fiberCoordEquiv b₁ L').symm (Y0 p)).2 e_f x))
            ∂(threeSliceSingleFreeCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p) e_f
              ((fiberCoordEquiv b₁ L').symm (Y0 p)).2)) ^ 2 ∂su2Haar := by
    ext p; unfold threeSliceSingleFreeCondVar centeredVar fiberSliceObs
    exact integral_threeSliceSingleFreeCondLaw _ e_f _
  rw [heq]
  refine hm_Z.inv.mul ?_
  exact (show StronglyMeasurable (Function.uncurry fun p g =>
      threeSliceSingleFreeWeight b₁ L' β (threeSliceFiberProj b₁ L' p) e_f
          ((fiberCoordEquiv b₁ L').symm (Y0 p)).2 g *
        (f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 p),
            Function.update ((fiberCoordEquiv b₁ L').symm (Y0 p)).2 e_f g)) -
          ∫ x, f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 p),
              Function.update ((fiberCoordEquiv b₁ L').symm (Y0 p)).2 e_f x))
            ∂(threeSliceSingleFreeCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p) e_f
              ((fiberCoordEquiv b₁ L').symm (Y0 p)).2)) ^ 2) from
    (hm_W.mul ((hm_fupd.sub (hm_mean.comp measurable_fst)).pow_const 2)).stronglyMeasurable).integral_prod_right.measurable

/-- Universal variance bound `centeredVar μ φ ≤ (max M 0)²` when `|φ x| ≤ M`. -/
lemma centeredVar_le_max_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {φ : α → ℝ} (hφm : Measurable φ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M) :
    centeredVar μ φ ≤ (max M 0) ^ 2 := by
  have h1 := centeredVar_le_integral_sq_sub (μ := μ) hφm ⟨M, hM⟩ 0
  have h2 : ∫ x, (φ x - 0) ^ 2 ∂μ ≤ (max M 0) ^ 2 := by
    calc _ ≤ ∫ _x, (max M 0) ^ 2 ∂μ := by
          refine integral_mono ?_ (integrable_const _) fun x => ?_
          · refine Integrable.of_bound
              (((hφm.sub measurable_const).pow_const 2).aestronglyMeasurable) ((max M 0) ^ 2)
              (Eventually.of_forall fun x => ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _), sub_zero]
            have hx : |φ x| ≤ max M 0 := (hM x).trans (le_max_left M 0)
            nlinarith [sq_abs (φ x), abs_nonneg (φ x)]
          · rw [sub_zero]
            have hx : |φ x| ≤ max M 0 := (hM x).trans (le_max_left M 0)
            nlinarith [sq_abs (φ x), abs_nonneg (φ x)]
      _ = (max M 0) ^ 2 := by simp [probReal_univ]
  exact h1.trans h2

/-- **Single-Link Vacuum-Fibre Dirichlet Energy Bound by `threeSliceFiberCondVarAvg` (`exp(48 |β|)`):**
For every single free link `e_f : FreeEdge b₁ L'` and every bounded measurable `f`,
`∫ W, l2NormSq (fiberCondLaw E W) (h_W - hbProj E W e_f h_W) ∂(coarseMarginalLaw E) ≤ exp(48 |β|) * threeSliceFiberCondVarAvg E f`. -/
theorem singleFree_hbDeficit_avg_le_threeSliceFiberCondVarAvg
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (e_f : FreeEdge b₁ L')
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    ∫ W, l2NormSq (fiberCondLaw E W)
        (fiberSliceObs b₁ L' f W - hbProj E W e_f (fiberSliceObs b₁ L' f W))
        ∂(coarseMarginalLaw E) ≤
      Real.exp (48 * |β|) * threeSliceFiberCondVarAvg E f := by
  obtain ⟨M, hM⟩ := f.bounded'
  set G : SpatialConfig (spatialTorus3D (b₁ * L')) → ℝ := fun U0 =>
    singleFreeCondVar E (spatialBlockMap b₁ L' U0) e_f
      (fun u => fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' U0) u)
      ((fiberCoordEquiv b₁ L').symm U0).2
  have hGm : Measurable G := measurable_singleFreeCondVar_U0 E e_f f
  have hGb' : ∀ U0, |G U0| ≤ (max M 0) ^ 2 := fun U0 => by
    dsimp only [G, singleFreeCondVar]
    rw [abs_of_nonneg (centeredVar_nonneg _ _)]
    exact centeredVar_le_max_sq ((fiberSliceObs b₁ L' f _).measurable'.comp (measurable_update_free _ e_f))
      fun _ => hM _
  have hGb : ∃ MG : ℝ, ∀ U0, |G U0| ≤ MG := ⟨(max M 0) ^ 2, hGb'⟩
  have hstep1 : ∫ W, l2NormSq (fiberCondLaw E W)
        (fiberSliceObs b₁ L' f W - hbProj E W e_f (fiberSliceObs b₁ L' f W))
        ∂(coarseMarginalLaw E) =
      ∫ p, G (Y0 p) ∂(threeSliceLaw E) := by
    have h1 : ∀ W, l2NormSq (fiberCondLaw E W)
        (fiberSliceObs b₁ L' f W - hbProj E W e_f (fiberSliceObs b₁ L' f W)) =
      ∫ u_free, singleFreeCondVar E W e_f (fun u => fiberSliceObs b₁ L' f W u) u_free
        ∂(fiberCondLaw E W) := fun W =>
      (hbDeficit_eq_singleFreeCondVar E W e_f (fiberSliceObs b₁ L' f W)).2
    simp_rw [h1]
    have hdis := groundStateMeasure_disintegration_eq E ⟨G, hGm, hGb⟩
    have hmatch : ∫ W, (∫ u_free, singleFreeCondVar E W e_f (fun u => fiberSliceObs b₁ L' f W u) u_free
        ∂(fiberCondLaw E W)) ∂(coarseMarginalLaw E) =
      ∫ U0, G U0 ∂(groundStateMeasure E) := by
      change _ = ∫ U0, (⟨G, hGm, hGb⟩ : BoundedMeasurableObs _) U0 ∂(groundStateMeasure E)
      rw [hdis]
      refine integral_congr_ae (Eventually.of_forall fun W => ?_)
      refine integral_congr_ae (Eventually.of_forall fun u_free => ?_)
      change singleFreeCondVar E W e_f (fun u => fiberSliceObs b₁ L' f W u) u_free =
        singleFreeCondVar E (spatialBlockMap b₁ L' (fiberCoordEquiv b₁ L' (W, u_free))) e_f
          (fun u => fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (fiberCoordEquiv b₁ L' (W, u_free))) u)
          ((fiberCoordEquiv b₁ L').symm (fiberCoordEquiv b₁ L' (W, u_free))).2
      rw [spatialBlockMap_fiberCoordEquiv, MeasurableEquiv.symm_apply_apply]
    rw [hmatch]
    exact ((vacuumThreeSliceLaw_threeSliceLaw E).marg_0 ⟨G, hGm, hGb⟩).symm
  rw [hstep1]
  set H : ThreeSliceConfig (spatialTorus3D (b₁ * L')) → ℝ := fun p =>
    threeSliceSingleFreeCondVar b₁ L' β (threeSliceFiberProj b₁ L' p) e_f
      (fun u => fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (Y0 p)) u)
      ((fiberCoordEquiv b₁ L').symm (Y0 p)).2
  have hHm : Measurable H := measurable_threeSliceSingleFreeCondVar_p (β := β) e_f f
  have hHb' : ∀ p, |H p| ≤ (max M 0) ^ 2 := fun p => by
    dsimp only [H, threeSliceSingleFreeCondVar]
    rw [abs_of_nonneg (centeredVar_nonneg _ _)]
    exact centeredVar_le_max_sq ((fiberSliceObs b₁ L' f _).measurable'.comp (measurable_update_free _ e_f))
      fun _ => hM _
  have hHb : ∃ MH : ℝ, ∀ p, |H p| ≤ MH := ⟨(max M 0) ^ 2, hHb'⟩
  have hstep2 : ∫ p, G (Y0 p) ∂(threeSliceLaw E) ≤
      Real.exp (48 * |β|) * ∫ p, H p ∂(threeSliceLaw E) := by
    rw [← integral_const_mul]
    have hIntL : Integrable (fun p => G (Y0 p)) (threeSliceLaw E) :=
      Integrable.of_bound (hGm.comp (measurable_snd.comp measurable_fst)).aestronglyMeasurable
        ((max M 0) ^ 2) (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hGb' (Y0 p))
    have hIntR : Integrable H (threeSliceLaw E) :=
      Integrable.of_bound hHm.aestronglyMeasurable ((max M 0) ^ 2)
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hHb' p)
    refine integral_mono hIntL (hIntR.const_mul _) fun p => ?_
    exact singleFreeCondVar_le_threeSliceSingleFreeCondVar E (threeSliceFiberProj b₁ L' p) e_f
      (fiberSliceObs b₁ L' f _).measurable' (fiberSliceObs b₁ L' f _).bounded' _
  have hstep3 : ∫ p, H p ∂(threeSliceLaw E) ≤ threeSliceFiberCondVarAvg E f := by
    rw [threeSliceFiberCondVarAvg_eq_integral_centeredVar E f]
    have hdis := threeSliceLaw_fiber_disintegration_testing E (s := Set.univ) MeasurableSet.univ hHm hHb
    rw [Measure.restrict_univ] at hdis
    rw [← hdis]
    have hpt_avg : ∀ p,
        ∫ u_free, H ((threeSliceFiberEquiv b₁ L').symm (threeSliceFiberProj b₁ L' p, u_free))
          ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p)) ≤
        centeredVar (threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p))
          (fun u_free => fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (Y0 p)) u_free) := by
      intro p
      have heq : (fun u_free => H ((threeSliceFiberEquiv b₁ L').symm (threeSliceFiberProj b₁ L' p, u_free))) =
          fun u_free => threeSliceSingleFreeCondVar b₁ L' β (threeSliceFiberProj b₁ L' p) e_f
            (fun u => fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (Y0 p)) u) u_free := by
        ext u_free
        have hY0 : Y0 ((threeSliceFiberEquiv b₁ L').symm (threeSliceFiberProj b₁ L' p, u_free)) =
            fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 p), u_free) := rfl
        have hproj : threeSliceFiberProj b₁ L'
              ((threeSliceFiberEquiv b₁ L').symm (threeSliceFiberProj b₁ L' p, u_free)) =
            threeSliceFiberProj b₁ L' p := by
          rw [threeSliceFiberProj_eq_fst, MeasurableEquiv.apply_symm_apply]
        dsimp only [H]
        rw [hproj, hY0, spatialBlockMap_fiberCoordEquiv, MeasurableEquiv.symm_apply_apply]
      rw [heq]
      exact threeSliceSingleFreeCondVar_avg_le_fiberCondVar (threeSliceFiberProj b₁ L' p) e_f
        (fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (Y0 p)))
    refine integral_mono ?_ ?_ hpt_avg
    · have hmL : Measurable (fun p =>
          ∫ u_free, H ((threeSliceFiberEquiv b₁ L').symm (threeSliceFiberProj b₁ L' p, u_free))
            ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p))) := by
        have heq : (fun p =>
            ∫ u_free, H ((threeSliceFiberEquiv b₁ L').symm (threeSliceFiberProj b₁ L' p, u_free))
              ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p))) =
          fun p => (threeSliceFiberZ b₁ L' β (threeSliceFiberProj b₁ L' p))⁻¹ *
            ∫ u_free, threeSliceFiberWeight b₁ L' β (threeSliceFiberProj b₁ L' p) u_free *
              H ((threeSliceFiberEquiv b₁ L').symm (threeSliceFiberProj b₁ L' p, u_free))
              ∂(freeHaar b₁ L') := by
          ext p; rw [integral_threeSliceFiberCondLaw, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_); dsimp only; ring
        rw [heq]
        refine ((measurable_threeSliceFiberZ b₁ L' β).comp
          (measurable_threeSliceFiberProj b₁ L')).inv.mul ?_
        exact (show StronglyMeasurable (Function.uncurry fun p u_free =>
            threeSliceFiberWeight b₁ L' β (threeSliceFiberProj b₁ L' p) u_free *
              H ((threeSliceFiberEquiv b₁ L').symm (threeSliceFiberProj b₁ L' p, u_free))) from
          (((measurable_threeSliceFiberWeight_joint b₁ L' β).comp
              (((measurable_threeSliceFiberProj b₁ L').comp measurable_fst).prodMk measurable_snd)).mul
            (hHm.comp ((threeSliceFiberEquiv b₁ L').symm.measurable.comp
              (((measurable_threeSliceFiberProj b₁ L').comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable).integral_prod_right.measurable
      refine Integrable.of_bound hmL.aestronglyMeasurable ((max M 0) ^ 2)
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs]
      calc |∫ u_free, H ((threeSliceFiberEquiv b₁ L').symm (threeSliceFiberProj b₁ L' p, u_free))
              ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p))|
          ≤ ∫ u_free, |H ((threeSliceFiberEquiv b₁ L').symm (threeSliceFiberProj b₁ L' p, u_free))|
              ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p)) := abs_integral_le_integral_abs
        _ ≤ ∫ _u, (max M 0) ^ 2 ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p)) := by
              refine integral_mono ?_ (integrable_const _) fun u => hHb' _
              exact Integrable.of_bound
                (hHm.comp ((threeSliceFiberEquiv b₁ L').symm.measurable.comp
                  (measurable_const.prodMk measurable_id))).abs.aestronglyMeasurable
                ((max M 0) ^ 2) (Eventually.of_forall fun u => by
                  rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hHb' _)
        _ = (max M 0) ^ 2 := by simp [probReal_univ]
    · have hm_mean : Measurable (fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) =>
          ∫ u_free, fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (Y0 p)) u_free
            ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p))) := by
        have heq : (fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) =>
            ∫ u_free, fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (Y0 p)) u_free
              ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p))) =
          fun p => (threeSliceFiberZ b₁ L' β (threeSliceFiberProj b₁ L' p))⁻¹ *
            ∫ u_free, threeSliceFiberWeight b₁ L' β (threeSliceFiberProj b₁ L' p) u_free *
              f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 p), u_free)) ∂(freeHaar b₁ L') := by
          ext p; rw [integral_threeSliceFiberCondLaw, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          change (threeSliceFiberWeight b₁ L' β (threeSliceFiberProj b₁ L' p) u /
              threeSliceFiberZ b₁ L' β (threeSliceFiberProj b₁ L' p)) *
              f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 p), u)) = _
          ring
        rw [heq]
        refine ((measurable_threeSliceFiberZ b₁ L' β).comp
          (measurable_threeSliceFiberProj b₁ L')).inv.mul ?_
        exact (show StronglyMeasurable (Function.uncurry fun p u_free =>
            threeSliceFiberWeight b₁ L' β (threeSliceFiberProj b₁ L' p) u_free *
              f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 p), u_free))) from
          (((measurable_threeSliceFiberWeight_joint b₁ L' β).comp
              (((measurable_threeSliceFiberProj b₁ L').comp measurable_fst).prodMk measurable_snd)).mul
            (f.measurable'.comp ((fiberCoordEquiv b₁ L').measurable.comp
              (((measurable_spatialBlockMap b₁ L').comp
                ((measurable_snd.comp measurable_fst).comp measurable_fst)).prodMk measurable_snd)))).stronglyMeasurable).integral_prod_right.measurable
      have hm_cv : Measurable (fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) =>
          centeredVar (threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p))
            (fun u_free => fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (Y0 p)) u_free)) := by
        have heq : (fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) =>
            centeredVar (threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p))
              (fun u_free => fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (Y0 p)) u_free)) =
          fun p => (threeSliceFiberZ b₁ L' β (threeSliceFiberProj b₁ L' p))⁻¹ *
            ∫ u_free, threeSliceFiberWeight b₁ L' β (threeSliceFiberProj b₁ L' p) u_free *
              (f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 p), u_free)) -
                ∫ x, fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (Y0 p)) x
                  ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p))) ^ 2
              ∂(freeHaar b₁ L') := by
          ext p; unfold centeredVar
          rw [integral_threeSliceFiberCondLaw, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          change (threeSliceFiberWeight b₁ L' β (threeSliceFiberProj b₁ L' p) u /
              threeSliceFiberZ b₁ L' β (threeSliceFiberProj b₁ L' p)) *
              (f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 p), u)) -
                ∫ x, fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (Y0 p)) x
                  ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p))) ^ 2 = _
          ring
        rw [heq]
        refine ((measurable_threeSliceFiberZ b₁ L' β).comp
          (measurable_threeSliceFiberProj b₁ L')).inv.mul ?_
        exact (show StronglyMeasurable (Function.uncurry fun p u_free =>
            threeSliceFiberWeight b₁ L' β (threeSliceFiberProj b₁ L' p) u_free *
              (f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' (Y0 p), u_free)) -
                ∫ x, fiberSliceObs b₁ L' f (spatialBlockMap b₁ L' (Y0 p)) x
                  ∂(threeSliceFiberCondLaw b₁ L' β (threeSliceFiberProj b₁ L' p))) ^ 2) from
          (((measurable_threeSliceFiberWeight_joint b₁ L' β).comp
              (((measurable_threeSliceFiberProj b₁ L').comp measurable_fst).prodMk measurable_snd)).mul
            (((f.measurable'.comp ((fiberCoordEquiv b₁ L').measurable.comp
              (((measurable_spatialBlockMap b₁ L').comp
                ((measurable_snd.comp measurable_fst).comp measurable_fst)).prodMk measurable_snd))).sub
              (hm_mean.comp measurable_fst)).pow_const 2)).stronglyMeasurable).integral_prod_right.measurable
      refine Integrable.of_bound hm_cv.aestronglyMeasurable ((max M 0) ^ 2)
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (centeredVar_nonneg _ _)]
      exact centeredVar_le_max_sq (fiberSliceObs b₁ L' f _).measurable' fun _ => hM _
  exact hstep2.trans (mul_le_mul_of_nonneg_left hstep3 (Real.exp_pos _).le)

/-- Exact algebraic relation `⟨h, (I - fiberRandScan) h⟩ = |FreeEdge|⁻¹ * ⟨h, fiberH h⟩`. -/
lemma l2Inner_sub_fiberRandScan [Nonempty (FreeEdge b₁ L')]
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L'))
    (h : BoundedMeasurableObs (FreeConfig b₁ L')) :
    l2Inner (fiberCondLaw E W) h (h - fiberRandScan E W h) =
      (Fintype.card (FreeEdge b₁ L') : ℝ)⁻¹ *
        l2Inner (fiberCondLaw E W) h (fiberH E W h) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (FreeEdge b₁ L') : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hsub := l2Inner_sub_right (fiberCondLaw E W) h h (fiberRandScan E W h)
  have hsmul : l2Inner (fiberCondLaw E W) h (fiberRandScan E W h) =
      (Fintype.card (FreeEdge b₁ L') : ℝ)⁻¹ *
        ∑ e_f : FreeEdge b₁ L', l2Inner (fiberCondLaw E W) h (hbProj E W e_f h) := by
    unfold fiberRandScan
    have hc : l2Inner (fiberCondLaw E W) h
        ((1 / (Fintype.card (FreeEdge b₁ L') : ℝ)) • ∑ e_f : FreeEdge b₁ L', hbProj E W e_f h) =
        (1 / (Fintype.card (FreeEdge b₁ L') : ℝ)) *
          l2Inner (fiberCondLaw E W) h (∑ e_f : FreeEdge b₁ L', hbProj E W e_f h) := by
      unfold l2Inner
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      change h u * ((1 / (Fintype.card (FreeEdge b₁ L') : ℝ)) *
          (∑ e_f : FreeEdge b₁ L', hbProj E W e_f h) u) = _
      ring
    rw [hc, l2Inner_sum_right, one_div]
  have hH : l2Inner (fiberCondLaw E W) h (fiberH E W h) =
      (Fintype.card (FreeEdge b₁ L') : ℝ) * l2Inner (fiberCondLaw E W) h h -
        ∑ e_f : FreeEdge b₁ L', l2Inner (fiberCondLaw E W) h (hbProj E W e_f h) := by
    unfold fiberH
    rw [l2Inner_sum_right]
    have hterm : ∑ e_f : FreeEdge b₁ L', l2Inner (fiberCondLaw E W) h (h - hbProj E W e_f h) =
        ∑ e_f : FreeEdge b₁ L', (l2Inner (fiberCondLaw E W) h h -
          l2Inner (fiberCondLaw E W) h (hbProj E W e_f h)) :=
      Finset.sum_congr rfl fun e_f _ => l2Inner_sub_right _ _ _ _
    rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsub, hsmul, hH]
  field_simp [hcard_pos.ne']

theorem randScan_dirichlet_le_twoSidedLoss_volUniform [Nonempty (FreeEdge b₁ L')]
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    (hint_e : ∀ e_f : FreeEdge b₁ L', Integrable (fun W =>
      l2NormSq (fiberCondLaw E W)
        (fiberSliceObs b₁ L' f W - hbProj E W e_f (fiberSliceObs b₁ L' f W)))
      (coarseMarginalLaw E)) :
    ∫ W, l2Inner (fiberCondLaw E W) (fiberSliceObs b₁ L' f W)
        (fiberSliceObs b₁ L' f W - fiberRandScan E W (fiberSliceObs b₁ L' f W))
        ∂(coarseMarginalLaw E) ≤
      Real.exp (48 * |β|) * twoSidedLoss E f := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (FreeEdge b₁ L') : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  -- Rewrite the integrand as `(1 / |FreeEdge|) * ∑ e_f, l2NormSq (h_W - hbProj e_f h_W)`.
  have hpoint : ∀ W,
      l2Inner (fiberCondLaw E W) (fiberSliceObs b₁ L' f W)
        (fiberSliceObs b₁ L' f W - fiberRandScan E W (fiberSliceObs b₁ L' f W)) =
      (Fintype.card (FreeEdge b₁ L') : ℝ)⁻¹ *
        ∑ e_f : FreeEdge b₁ L',
          l2NormSq (fiberCondLaw E W)
            (fiberSliceObs b₁ L' f W - hbProj E W e_f (fiberSliceObs b₁ L' f W)) := by
    intro W
    have hH := fiberH_inner_eq_dirichlet E W (fiberSliceObs b₁ L' f W)
    have hRS := l2Inner_sub_fiberRandScan E W (fiberSliceObs b₁ L' f W)
    rw [hRS, hH]
    unfold fiberHeatBathDirichlet
    congr 1
    refine Finset.sum_congr rfl fun e_f _ => (hbDeficit_eq_singleFreeCondVar E W e_f _).2.symm
  simp_rw [hpoint]
  rw [integral_const_mul, integral_finsetSum _ fun e_f _ => hint_e e_f]
  have hsum : ∑ e_f : FreeEdge b₁ L',
      ∫ W, l2NormSq (fiberCondLaw E W)
        (fiberSliceObs b₁ L' f W - hbProj E W e_f (fiberSliceObs b₁ L' f W))
        ∂(coarseMarginalLaw E) ≤
      (Fintype.card (FreeEdge b₁ L') : ℝ) * (Real.exp (48 * |β|) * twoSidedLoss E f) := by
    calc _ ≤ ∑ _e_f : FreeEdge b₁ L', (Real.exp (48 * |β|) * twoSidedLoss E f) :=
          Finset.sum_le_sum fun e_f _ =>
            (singleFree_hbDeficit_avg_le_threeSliceFiberCondVarAvg E e_f f).trans
              (mul_le_mul_of_nonneg_left (threeSliceFiberCondVarAvg_le_twoSidedLoss E f)
                (Real.exp_pos _).le)
      _ = (Fintype.card (FreeEdge b₁ L') : ℝ) * (Real.exp (48 * |β|) * twoSidedLoss E f) := by
          simp
  calc (Fintype.card (FreeEdge b₁ L') : ℝ)⁻¹ *
        ∑ e_f : FreeEdge b₁ L',
          ∫ W, l2NormSq (fiberCondLaw E W)
            (fiberSliceObs b₁ L' f W - hbProj E W e_f (fiberSliceObs b₁ L' f W))
            ∂(coarseMarginalLaw E)
      ≤ (Fintype.card (FreeEdge b₁ L') : ℝ)⁻¹ *
          ((Fintype.card (FreeEdge b₁ L') : ℝ) * (Real.exp (48 * |β|) * twoSidedLoss E f)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
    _ = Real.exp (48 * |β|) * twoSidedLoss E f := by
        rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]

/-- **2-Step Saturated Form Bound:** `satFiberForm E W 2 h ≤ 2 * ⟨h, (I - fiberRandScan E W) h⟩`
(via the 2-line identity `‖h‖² - ‖P h‖² = 2 ⟨h, (I - P) h⟩ - ‖h - P h‖²`). -/
theorem satFiberForm_two_le_two_mul_randScan [Nonempty (FreeEdge b₁ L')]
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L'))
    (h : BoundedMeasurableObs (FreeConfig b₁ L')) :
    satFiberForm E W 2 h ≤
      2 * l2Inner (fiberCondLaw E W) h (h - fiberRandScan E W h) := by
  have hsat : satFiberForm E W 2 h =
      l2NormSq (fiberCondLaw E W) h - l2NormSq (fiberCondLaw E W) (fiberRandScan E W h) := by
    unfold satFiberForm
    change l2Inner (fiberCondLaw E W) h (h - fiberRandScan E W (fiberRandScan E W h)) = _
    have hsub := l2Inner_sub_right (fiberCondLaw E W) h h (fiberRandScan E W (fiberRandScan E W h))
    have hsa := fiberRandScan_selfAdjoint E W h (fiberRandScan E W h)
    rw [l2Inner_self_eq_l2NormSq] at hsub
    rw [l2Inner_self_eq_l2NormSq] at hsa
    linarith
  have hdiff_nn : 0 ≤ l2NormSq (fiberCondLaw E W) (h - fiberRandScan E W h) :=
    l2NormSq_nonneg _ _
  have hexpand : l2NormSq (fiberCondLaw E W) (h - fiberRandScan E W h) =
      l2NormSq (fiberCondLaw E W) h -
        2 * l2Inner (fiberCondLaw E W) h (fiberRandScan E W h) +
        l2NormSq (fiberCondLaw E W) (fiberRandScan E W h) := by
    rw [← l2Inner_self_eq_l2NormSq, ← l2Inner_self_eq_l2NormSq, ← l2Inner_self_eq_l2NormSq]
    unfold l2Inner
    have hsub : (fun u => ((h - fiberRandScan E W h) u) * ((h - fiberRandScan E W h) u)) =
        fun u => (h u * h u - 2 * (h u * fiberRandScan E W h u)) +
          fiberRandScan E W h u * fiberRandScan E W h u := by
      funext u; change (h u - fiberRandScan E W h u) * (h u - fiberRandScan E W h u) = _; ring
    rw [hsub]
    change ∫ u, ((h u * h u - 2 * (h u * fiberRandScan E W h u)) +
      fiberRandScan E W h u * fiberRandScan E W h u) ∂(fiberCondLaw E W) = _
    have hmul_int : ∀ a b : BoundedMeasurableObs (FreeConfig b₁ L'),
        Integrable (fun u => a u * b u) (fiberCondLaw E W) := fun a b => by
      obtain ⟨Ma, hMa⟩ := a.bounded'
      obtain ⟨Mb, hMb⟩ := b.bounded'
      refine Integrable.of_bound (a.measurable'.mul b.measurable').aestronglyMeasurable
        (max Ma 0 * max Mb 0) (Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hMa u).trans (le_max_left Ma 0)) ((hMb u).trans (le_max_left Mb 0))
        (abs_nonneg _) (le_max_right Ma 0)
    have h1 := hmul_int h h
    have h2 := (hmul_int h (fiberRandScan E W h)).const_mul 2
    have h3 := hmul_int (fiberRandScan E W h) (fiberRandScan E W h)
    have h12 : Integrable (fun u => h u * h u - 2 * (h u * fiberRandScan E W h u))
        (fiberCondLaw E W) := h1.sub h2
    rw [integral_add h12 h3, integral_sub h1 h2, integral_const_mul]
  have hlin : l2Inner (fiberCondLaw E W) h (h - fiberRandScan E W h) =
      l2NormSq (fiberCondLaw E W) h - l2Inner (fiberCondLaw E W) h (fiberRandScan E W h) := by
    rw [← l2Inner_self_eq_l2NormSq]
    exact l2Inner_sub_right (fiberCondLaw E W) h h (fiberRandScan E W h)
  linarith

/-- **Volume-Independent Comparison of `satFiberForm E W 2` (Beating `exp(24 |β| L³)`):**
`∫ W, satFiberForm E W 2 (fiberSliceObs f W) ∂(coarseMarginalLaw E) ≤ 2 * exp(48 |β|) * twoSidedLoss E f ≤ 2 * exp(48 |β|) * oneSidedLoss E f`. -/
theorem satFiberForm_two_le_twoSidedLoss_volUniform [Nonempty (FreeEdge b₁ L')]
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    (hint_sat : Integrable (fun W => satFiberForm E W 2 (fiberSliceObs b₁ L' f W))
      (coarseMarginalLaw E))
    (hint_e : ∀ e_f : FreeEdge b₁ L', Integrable (fun W =>
      l2NormSq (fiberCondLaw E W)
        (fiberSliceObs b₁ L' f W - hbProj E W e_f (fiberSliceObs b₁ L' f W)))
      (coarseMarginalLaw E)) :
    ∫ W, satFiberForm E W 2 (fiberSliceObs b₁ L' f W) ∂(coarseMarginalLaw E) ≤
      2 * Real.exp (48 * |β|) * twoSidedLoss E f := by
  have hint_rs : Integrable (fun W => l2Inner (fiberCondLaw E W) (fiberSliceObs b₁ L' f W)
      (fiberSliceObs b₁ L' f W - fiberRandScan E W (fiberSliceObs b₁ L' f W)))
      (coarseMarginalLaw E) := by
    have hpoint : (fun W => l2Inner (fiberCondLaw E W) (fiberSliceObs b₁ L' f W)
        (fiberSliceObs b₁ L' f W - fiberRandScan E W (fiberSliceObs b₁ L' f W))) =
      fun W => (Fintype.card (FreeEdge b₁ L') : ℝ)⁻¹ *
        ∑ e_f : FreeEdge b₁ L',
          l2NormSq (fiberCondLaw E W)
            (fiberSliceObs b₁ L' f W - hbProj E W e_f (fiberSliceObs b₁ L' f W)) := by
      ext W
      have hH := fiberH_inner_eq_dirichlet E W (fiberSliceObs b₁ L' f W)
      have hRS := l2Inner_sub_fiberRandScan E W (fiberSliceObs b₁ L' f W)
      rw [hRS, hH]; unfold fiberHeatBathDirichlet; congr 1
      refine Finset.sum_congr rfl fun e_f _ => (hbDeficit_eq_singleFreeCondVar E W e_f _).2.symm
    rw [hpoint]
    exact (integrable_finsetSum _ fun e_f _ => hint_e e_f).const_mul _
  calc ∫ W, satFiberForm E W 2 (fiberSliceObs b₁ L' f W) ∂(coarseMarginalLaw E)
      ≤ ∫ W, 2 * l2Inner (fiberCondLaw E W) (fiberSliceObs b₁ L' f W)
          (fiberSliceObs b₁ L' f W - fiberRandScan E W (fiberSliceObs b₁ L' f W))
          ∂(coarseMarginalLaw E) :=
        integral_mono hint_sat (hint_rs.const_mul 2) fun W =>
          satFiberForm_two_le_two_mul_randScan E W (fiberSliceObs b₁ L' f W)
    _ = 2 * ∫ W, l2Inner (fiberCondLaw E W) (fiberSliceObs b₁ L' f W)
          (fiberSliceObs b₁ L' f W - fiberRandScan E W (fiberSliceObs b₁ L' f W))
          ∂(coarseMarginalLaw E) := integral_const_mul _ _
    _ ≤ 2 * (Real.exp (48 * |β|) * twoSidedLoss E f) :=
        mul_le_mul_of_nonneg_left (randScan_dirichlet_le_twoSidedLoss_volUniform E f hint_e) (by norm_num)
    _ = 2 * Real.exp (48 * |β|) * twoSidedLoss E f := by ring

end VolumeIndependentComparison

-- ============================================================================
-- Section 4: Exact Block-Parallel Law-of-Total-Variance Decomposition
-- ============================================================================

section BlockParallelDecomposition

variable {b₁ L' : ℕ} [NeZero b₁] [NeZero L'] {β : ℝ}

/-- Average vacuum fibre variance `∫ W, Var_{μ_fib(·|W)}(f) ∂(coarseMarginalLaw E)`
expressed as `E[Var(f(Y₀) | W(Y₀))]` on `threeSliceLaw E`. -/
def fiberVarAvgThreeSlice (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) : ℝ :=
  ∫ p, Var[(fun p => f (Y0 p)); threeSliceLaw E | threeSliceCoarseSigma b₁ L'] p
    ∂(threeSliceLaw E)

/-- Fibre temporal-prediction gain:
`∫ (E[f(Y₀) | Y₋, Y₊, W(Y₀)] - E[f(Y₀) | W(Y₀)])² ∂(threeSliceLaw E)`. -/
def fiberTemporalGain (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) : ℝ :=
  ∫ p, ((threeSliceLaw E)[(fun p => f (Y0 p)) | threeSliceFiberSigma b₁ L'] p -
      (threeSliceLaw E)[(fun p => f (Y0 p)) | threeSliceCoarseSigma b₁ L'] p) ^ 2
    ∂(threeSliceLaw E)

/-- **Exact Block-Parallel Law of Total Variance on the Fibre:**
`fiberVarAvgThreeSlice E f = threeSliceFiberCondVarAvg E f + fiberTemporalGain E f`. -/
theorem fiberVarAvg_eq_threeSliceFiberCondVar_add_temporalGain
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    fiberVarAvgThreeSlice E f = threeSliceFiberCondVarAvg E f + fiberTemporalGain E f := by
  have hX := memLp_obs_Y0 E f
  have hG : MemLp ((threeSliceLaw E)[(fun p => f (Y0 p)) | threeSliceCoarseSigma b₁ L'])
      2 (threeSliceLaw E) := hX.condExp one_le_two
  have hGm : StronglyMeasurable[threeSliceFiberSigma b₁ L']
      ((threeSliceLaw E)[(fun p => f (Y0 p)) | threeSliceCoarseSigma b₁ L']) :=
    stronglyMeasurable_condExp.mono (threeSliceCoarseSigma_le_threeSliceFiberSigma b₁ L')
  have hpyth := integral_sq_sub_eq_condVar_add (threeSliceFiberSigma_le b₁ L') hX hG hGm
  have hL : ∫ p, (f (Y0 p) - (threeSliceLaw E)[(fun p => f (Y0 p)) | threeSliceCoarseSigma b₁ L'] p) ^ 2
      ∂(threeSliceLaw E) = fiberVarAvgThreeSlice E f := by
    unfold fiberVarAvgThreeSlice condVar
    rw [integral_condExp (threeSliceCoarseSigma_le b₁ L')]
    rfl
  unfold threeSliceFiberCondVarAvg fiberTemporalGain
  linarith

/-- **Zero-Loss Block-Parallel Coercivity Criterion:**
Whenever `fiberTemporalGain E f ≤ ρsq * fiberVarAvgThreeSlice E f`,
`(1 - ρsq) * fiberVarAvgThreeSlice E f ≤ twoSidedLoss E f ≤ oneSidedLoss E f`
(ZERO `exp(24 |β| L³)` loss, ZERO `|FreeEdge|` inverse scan-rate loss!). -/
theorem fiberVarAvg_le_twoSidedLoss_of_temporalGain_le
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    {ρsq : ℝ} (hgain : fiberTemporalGain E f ≤ ρsq * fiberVarAvgThreeSlice E f) :
    (1 - ρsq) * fiberVarAvgThreeSlice E f ≤ twoSidedLoss E f ∧
      (1 - ρsq) * fiberVarAvgThreeSlice E f ≤ oneSidedLoss E f := by
  have hdecomp := fiberVarAvg_eq_threeSliceFiberCondVar_add_temporalGain E f
  have hle1 := threeSliceFiberCondVarAvg_le_twoSidedLoss E f
  have hle2 := twoSidedLoss_le_oneSidedLoss E f
  constructor <;> linarith

end BlockParallelDecomposition

-- ============================================================================
-- Section 5: Explicit Inverse Scan-Rate Obstruction (`|FreeEdge b₁ L'|`)
-- ============================================================================

section InverseScanRateObstruction

variable {b₁ L' : ℕ} [NeZero b₁] [NeZero L'] {β : ℝ}

/-- Pulling `randScan_dirichlet_le_twoSidedLoss_volUniform` back to the unnormalized
`fiberHeatBathDirichlet` (which a fibre Poincaré inequality bounds from below) beats
`exp(24 |β| L³)` exponentially in `L³`, but incurs the explicit inverse scan-rate factor
`Fintype.card (FreeEdge b₁ L')`. -/
theorem unnormalized_dirichlet_le_card_freeEdge_mul_twoSidedLoss [Nonempty (FreeEdge b₁ L')]
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    (hint_e : ∀ e_f : FreeEdge b₁ L', Integrable (fun W =>
      l2NormSq (fiberCondLaw E W)
        (fiberSliceObs b₁ L' f W - hbProj E W e_f (fiberSliceObs b₁ L' f W)))
      (coarseMarginalLaw E)) :
    ∫ W, fiberHeatBathDirichlet E W (fun u => fiberSliceObs b₁ L' f W u)
        ∂(coarseMarginalLaw E) ≤
      (Fintype.card (FreeEdge b₁ L') : ℝ) * Real.exp (48 * |β|) * twoSidedLoss E f := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (FreeEdge b₁ L') : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ W, fiberHeatBathDirichlet E W (fun u => fiberSliceObs b₁ L' f W u) =
      (Fintype.card (FreeEdge b₁ L') : ℝ) *
        l2Inner (fiberCondLaw E W) (fiberSliceObs b₁ L' f W)
          (fiberSliceObs b₁ L' f W - fiberRandScan E W (fiberSliceObs b₁ L' f W)) := by
    intro W
    have hH := fiberH_inner_eq_dirichlet E W (fiberSliceObs b₁ L' f W)
    have hRS := l2Inner_sub_fiberRandScan E W (fiberSliceObs b₁ L' f W)
    rw [hRS, hH, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
  simp_rw [hpt]
  rw [integral_const_mul]
  have h := randScan_dirichlet_le_twoSidedLoss_volUniform E f hint_e
  calc (Fintype.card (FreeEdge b₁ L') : ℝ) * _
      ≤ (Fintype.card (FreeEdge b₁ L') : ℝ) * (Real.exp (48 * |β|) * twoSidedLoss E f) :=
        mul_le_mul_of_nonneg_left h hcard_pos.le
    _ = _ := by ring

/-- **Explicit Inverse Scan-Rate Obstruction (Exact `|FreeEdge|` Divergence Along `b₁ → ∞`):**
For any proposed `b₁`-independent constant `C : ℝ`, any `L' ≥ 1`, and any centered unit-variance
single-link character `χ`, there exists `b₁ ≥ 2` such that the unnormalized Haar Dirichlet sum on
the product mode `productMode Finset.univ χ` strictly exceeds `2 * C * ‖productMode‖²_{freeHaar}`
(while `twoSidedLoss E f ≤ oneSidedLoss E f = doobDissip E 2 f ≤ 2 * ‖f‖²_{groundStateMeasure E}`
for every bounded measurable `f`). -/
theorem unnormalized_dirichlet_inverse_scanRate_obstruction
    (L' : ℕ) [NeZero L'] {χ : SU2Mat → ℝ}
    (hχ_mean : ∫ g, χ g ∂su2Haar = 0) (hχ_sq : ∫ g, (χ g) ^ 2 ∂su2Haar = 1)
    (C : ℝ) :
    (∃ (b₁ : ℕ) (_ : NeZero b₁),
      2 * C * (∫ u_free, (productMode (b₁ := b₁) (L' := L') Finset.univ χ u_free) ^ 2
          ∂(freeHaar b₁ L')) <
        ∑ e_f : FreeEdge b₁ L',
          ∫ u_free, singleFreeHaarVar e_f (productMode Finset.univ χ) u_free ∂(freeHaar b₁ L')) ∧
    (∀ (b₁ : ℕ) [NeZero b₁] (β : ℝ) (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
        (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))),
      twoSidedLoss E f ≤ 2 * l2NormSq (groundStateMeasure E) f) := by
  constructor
  · exact highFreq_obstruction_unnormalized_sum_vs_bounded_dissip L' hχ_mean hχ_sq C
  · intro b₁ _ β E f
    calc twoSidedLoss E f
        ≤ oneSidedLoss E f := twoSidedLoss_le_oneSidedLoss E f
      _ = doobDissip E 2 f := oneSidedLoss_eq_doobDissip_two E f
      _ ≤ 2 * l2NormSq (groundStateMeasure E) f := doobDissip_le_two_mul_l2NormSq E 2 f

end InverseScanRateObstruction

end

#print axioms measurePreserving_threeSliceFiberEquiv
#print axioms threeSliceLaw_fiber_disintegration_testing
#print axioms condExp_threeSliceLaw_fiber_eq_ae
#print axioms pinnedCentralSliceWeight_ratio_ge_of_agree_outside
#print axioms threeSliceSingleFreeCondLaw_depends_only_on_collar
#print axioms threeSliceSingleFreeCondVar_haar_comparison
#print axioms singleFreeCondVar_le_threeSliceSingleFreeCondVar
#print axioms randScan_dirichlet_le_twoSidedLoss_volUniform
#print axioms satFiberForm_two_le_twoSidedLoss_volUniform
#print axioms fiberVarAvg_eq_threeSliceFiberCondVar_add_temporalGain
#print axioms fiberVarAvg_le_twoSidedLoss_of_temporalGain_le
#print axioms unnormalized_dirichlet_le_card_freeEdge_mul_twoSidedLoss

end MathIR.YM.SU2LocalThreeSliceFiberComparison
