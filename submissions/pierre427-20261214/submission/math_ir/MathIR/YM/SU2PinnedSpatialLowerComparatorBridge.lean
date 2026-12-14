/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Pinned Two-Neighbor Spatial Lower Comparator (`avgExteriorCondVar ≥ c_space · D₂`), Eight-Shift Tensorization, and Actual-Wilson Finite-Scale Baseline

Lean 4.32.0 / MathIR (`scope: exploratory_research`).

## What This Module Establishes

Uses the exact regular conditional disintegration of `threeSliceLaw E` onto the normalized pinned
central-slice law (`MathIR.YM.SU2ThreeSlicePinnedDisintegration`) to isolate the spatial half of
the lower comparator `avgExteriorCondVar E B m f ≥ c_space * twoSidedLoss E f`:

1. **Exact two-neighbor pinned conditional law & conditional-variance averaging identities:**
   - `twoNeighborPinnedMeasure S β U_prev U_next`: the normalized central-slice `SU(2)` Wilson
     Gibbs probability measure on `SpatialConfig S` with both complete neighboring time slices
     `(U_prev, U_next)` pinned (`IsProbabilityMeasure`).
   - `condExp_threeSliceLaw_neighbourSigma_eq_twoNeighborPinned_ae`: proves that
     `(threeSliceLaw E)[f ∘ Y0 | neighbourSigma Ym Y1] =ᵐ fun p => ∫ U0, f U0 ∂(twoNeighborPinnedMeasure S β (Ym p) (Y1 p))`.
   - `twoSidedLoss_eq_integral_twoNeighborPinned_var`: proves
     `twoSidedLoss E f = ∫ p, l2Var (twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)) f ∂(threeSliceLaw E)`.
   - `avgExteriorCondVar_eq_integral_pinnedEightShift`: proves
     `avgExteriorCondVar E B m f = ∫ p, pinnedEightShiftCondVar L β B m (Ym p) (Y1 p) f ∂(threeSliceLaw E)`.
   - `avgExteriorCondVar_ge_of_pinned_eightShift_tensorization`: any pinned-law eight-shift
     approximate tensorization bound `c_space * Var_pin(f) ≤ pinnedEightShiftCondVar(f)` lifts
     identically to `c_space * twoSidedLoss E f ≤ avgExteriorCondVar E B m f`.

2. **Literal RS-2 shift-patch geometry & HGR overlap analysis:**
   - `torusOverlappingBlock_noStraddlingPlaq`: for `B ≥ 4, m ≥ 1, L = 2 * m * B`, distinct coarse
     blocks `j₁ ≠ j₂` inside any shift class `s : ShiftClass` satisfy `NoStraddlingPlaq`.
     This supplies the geometric premise of the HGR relay for those blocks. The relay
     requires both adjacent conditional HGR bounds on the applicable law. An exterior
     collar fixed by the conditioning cannot serve as the random middle block.
   - `exists_shiftClass_mem_activeBlockEdges` & `activeBlockEdges_biUnion_eq_univ`: for
     `B ≥ 2, m ≥ 1, L = 2 * m * B`, every spatial edge `e : (spatialTorus3D L).Edge` belongs to
     `activeBlockEdges L B m s` for at least one shift class `s : ShiftClass` (`⋃_s A_s = univ`).

3. **Exact product-Haar cover tensorization & Holley–Stroock pinned-law comparison:**
   - `sliceHaar_var_le_sum_extCondVar_of_cover`: for any finite family `A : ι → Finset S.Edge`
     covering `Finset.univ`, proves exact product-Haar approximate tensorization
     `l2Var (sliceHaar S) f ≤ ∑ i, ∫ U, (f U - (sliceHaar S)[f | spatialExtSigma S (A i)] U)² ∂(sliceHaar S)`.
   - `l2Var_le_ratio_mul_sum_condVar_of_density_sandwich`: general Holley–Stroock density-ratio
     comparison (`W_min ≤ W ≤ W_max` ⇒ `Var_μ(f) ≤ (W_max / W_min) * ∑ i, E_μ[(f - μ[f | m_i])²]`,
     canceling the partition function `Z` identically).

4. **First actual-Wilson finite-scale spatial baseline (`c_space = (1/8) exp(-18 |β| L³)`):**
   - `pinnedCentralSliceWeight_sandwich_torus`: exact two-sided Wilson weight bound
     `exp(-9 |β| L³) ≤ pinnedCentralSliceWeight (spatialTorus3D L) β U_prev U_next U0 ≤ exp(9 |β| L³)`
     (and general `SpatialSlice` form `exp(-|β| (|Plaq| + 2 |Edge|)) ≤ W ≤ exp(|β| (|Plaq| + 2 |Edge|))`).
   - `pinnedEightShiftCondVar_ge_finiteScale`: unconditional pinned-law eight-shift tensorization
     `((1 / 8 : ℝ) * Real.exp (-18 * |β| * (L : ℝ) ^ 3)) * l2Var (twoNeighborPinnedMeasure ...) f ≤ pinnedEightShiftCondVar ... f`.
   - `avgExteriorCondVar_ge_twoSidedLoss_finiteScale`: lifts directly to the stationary law:
     `((1 / 8 : ℝ) * Real.exp (-18 * |β| * (L : ℝ) ^ 3)) * twoSidedLoss E f ≤ avgExteriorCondVar E B m f`
     for all `B ≥ 2, m ≥ 1, L = 2 * m * B` and every `β : ℝ`, `E`, `f`.

## What This Module Does NOT Establish

- It does **NOT** prove a cutoff-uniform (`L → ∞, β → ∞`) spatial constant `c_space > 0`; the
  actual-Wilson constant `(1/8) exp(-18 |β| L³)` proved here is a finite-scale baseline that
  degrades exponentially with volume `L³`. Cutoff-uniform `c_space` remains explicitly **OPEN**.
- It does **NOT** prove a cutoff-uniform temporal constant `c_time > 0` (`twoSidedLoss ≥ c_time D₁`).
- It does **NOT** duplicate Wave 7's filtration increment, fixed-period energy matching,
  chessboard escape, canonical-chain IMS, or Stage 16/17.
- It does **NOT** verify any `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2ThreeSlicePinnedDisintegrationBridge
import MathIR.YM.SU2ThreeSliceTemporalComparatorBridge

set_option maxHeartbeats 1200000
set_option autoImplicit false

namespace MathIR.YM.SU2PinnedSpatialLowerComparator

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.ResamplingTransferComparator
open MathIR.YM.FullSliceHeatBathComparator
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.BridgeOneColorFactorization
open MathIR.YM.SU2VacuumOverlappingBlockComparison
open MathIR.YM.SU2PinnedSliceHGRRelay
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2ThreeSlicePinnedDisintegration
open MathIR.YM.SU2ThreeSliceTemporalComparator

noncomputable section

private lemma integral_condVar_eq_integral_sq_sub {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀) {f : Ω → ℝ} :
    ∫ ω, Var[f; μ | m] ω ∂μ = ∫ ω, (f ω - μ[f | m] ω) ^ 2 ∂μ := by
  unfold condVar
  exact integral_condExp hm

-- ============================================================================
-- Section 1: Two-Neighbor Pinned Law & Conditional-Variance Averaging Identities
-- ============================================================================

section TwoNeighborPinnedLaw

variable (S : SpatialSlice) (β : ℝ)

/-- Spatial exterior projection on `SpatialConfig S` keeping all links outside `A : Finset S.Edge`. -/
def spatialExtProj (A : Finset S.Edge) (U : SpatialConfig S) :
    {e : S.Edge // e ∉ A} → SU2Mat :=
  fun e => U e.1

lemma measurable_spatialExtProj (A : Finset S.Edge) :
    Measurable (spatialExtProj S A) :=
  measurable_pi_lambda _ fun e => measurable_pi_apply e.1

/-- Spatial exterior σ-field `σ(U|_{Aᶜ})` on `SpatialConfig S`. -/
abbrev spatialExtSigma (A : Finset S.Edge) : MeasurableSpace (SpatialConfig S) :=
  MeasurableSpace.comap (spatialExtProj S A) inferInstance

lemma spatialExtSigma_le (A : Finset S.Edge) :
    spatialExtSigma S A ≤ (inferInstance : MeasurableSpace (SpatialConfig S)) :=
  (measurable_spatialExtProj S A).comap_le

/-- Partition function of the two-neighbor pinned central-slice `SU(2)` Wilson law on `SpatialConfig S`. -/
def twoNeighborPinnedZ (U_prev U_next : SpatialConfig S) : ℝ :=
  ∫ U0 : SpatialConfig S, pinnedCentralSliceWeight S β U_prev U_next U0 ∂(sliceHaar S)

/-- Normalized two-neighbor pinned central-slice `SU(2)` Wilson probability measure on `SpatialConfig S`. -/
def twoNeighborPinnedMeasure (U_prev U_next : SpatialConfig S) : Measure (SpatialConfig S) :=
  (sliceHaar S).withDensity fun U0 =>
    ENNReal.ofReal (pinnedCentralSliceWeight S β U_prev U_next U0 /
      twoNeighborPinnedZ S β U_prev U_next)

lemma continuous_pinnedWeight_slice (U_prev U_next : SpatialConfig S) :
    Continuous (fun U0 : SpatialConfig S => pinnedCentralSliceWeight S β U_prev U_next U0) :=
  continuous_pinnedCentralSliceWeight_comp S β continuous_const continuous_const continuous_id

lemma twoNeighborPinnedZ_pos (U_prev U_next : SpatialConfig S) :
    0 < twoNeighborPinnedZ S β U_prev U_next := by
  unfold twoNeighborPinnedZ
  have hcont := continuous_pinnedWeight_slice S β U_prev U_next
  haveI : Nonempty (SpatialConfig S) := ⟨fun _ => 1⟩
  obtain ⟨U0, _, hU0_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hmin_pos : 0 < pinnedCentralSliceWeight S β U_prev U_next U0 :=
    pinnedCentralSliceWeight_pos S β U_prev U_next U0
  have hint : Integrable (fun U => pinnedCentralSliceWeight S β U_prev U_next U) (sliceHaar S) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : pinnedCentralSliceWeight S β U_prev U_next U0 ≤
      ∫ U, pinnedCentralSliceWeight S β U_prev U_next U ∂(sliceHaar S) := by
    have hconst : ∫ _ : SpatialConfig S, pinnedCentralSliceWeight S β U_prev U_next U0 ∂(sliceHaar S) =
        pinnedCentralSliceWeight S β U_prev U_next U0 := by
      simp [integral_const, probReal_univ]
    rw [← hconst]
    exact integral_mono (integrable_const _) hint fun U => hU0_min (Set.mem_univ U)
  exact lt_of_lt_of_le hmin_pos hle

instance isProbabilityMeasure_twoNeighborPinnedMeasure (U_prev U_next : SpatialConfig S) :
    IsProbabilityMeasure (twoNeighborPinnedMeasure S β U_prev U_next) := by
  unfold twoNeighborPinnedMeasure
  set Z := twoNeighborPinnedZ S β U_prev U_next
  have hZ_pos : 0 < Z := twoNeighborPinnedZ_pos S β U_prev U_next
  have hcont := continuous_pinnedWeight_slice S β U_prev U_next
  have hint : Integrable (fun U => pinnedCentralSliceWeight S β U_prev U_next U) (sliceHaar S) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hnn : 0 ≤ᵐ[sliceHaar S] fun U => pinnedCentralSliceWeight S β U_prev U_next U / Z :=
    Eventually.of_forall fun U => div_nonneg (pinnedCentralSliceWeight_pos S β U_prev U_next U).le hZ_pos.le
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const Z) hnn, integral_div]
  change ENNReal.ofReal (Z / Z) = 1
  rw [div_self hZ_pos.ne', ENNReal.ofReal_one]

/-- Exact Bochner integral under `twoNeighborPinnedMeasure S β U_prev U_next`. -/
lemma integral_twoNeighborPinnedMeasure (U_prev U_next : SpatialConfig S)
    (g : SpatialConfig S → ℝ) :
    ∫ U0, g U0 ∂(twoNeighborPinnedMeasure S β U_prev U_next) =
      ∫ U0, (pinnedCentralSliceWeight S β U_prev U_next U0 /
        twoNeighborPinnedZ S β U_prev U_next) * g U0 ∂(sliceHaar S) := by
  have hw_m : Measurable (fun U0 : SpatialConfig S =>
      pinnedCentralSliceWeight S β U_prev U_next U0 / twoNeighborPinnedZ S β U_prev U_next) :=
    (continuous_pinnedWeight_slice S β U_prev U_next).measurable.div_const _
  have hEq : twoNeighborPinnedMeasure S β U_prev U_next =
      (sliceHaar S).withDensity (fun U0 =>
        ((Real.toNNReal (pinnedCentralSliceWeight S β U_prev U_next U0 /
          twoNeighborPinnedZ S β U_prev U_next) : ℝ≥0) : ℝ≥0∞)) := rfl
  rw [hEq, integral_withDensity_eq_integral_smul hw_m.real_toNNReal]
  refine integral_congr_ae (Eventually.of_forall fun U0 => ?_)
  have hnn : 0 ≤ pinnedCentralSliceWeight S β U_prev U_next U0 / twoNeighborPinnedZ S β U_prev U_next :=
    div_nonneg (pinnedCentralSliceWeight_pos S β U_prev U_next U0).le
      (twoNeighborPinnedZ_pos S β U_prev U_next).le
  simp [NNReal.smul_def, Real.coe_toNNReal _ hnn]

/-- Exact equality between the two-neighbor pinned measure and `activeSliceMeasure S β Finset.univ`
    pushed forward along `(activeExtEquiv S Finset.univ).symm`. -/
lemma twoNeighborPinnedMeasure_eq_activeSliceMeasure_univ
    (U_prev U_next : SpatialConfig S) (u_ext : {e : S.Edge // e ∉ (Finset.univ : Finset S.Edge)} → SU2Mat) :
    twoNeighborPinnedMeasure S β U_prev U_next =
      (activeSliceMeasure S β Finset.univ (U_prev, U_next, u_ext)).map
        (fun u_act => patchActiveExt S Finset.univ u_act u_ext) := by
  let e : SpatialConfig S ≃ᵐ (↥(Finset.univ : Finset S.Edge) → SU2Mat) :=
    { toFun := fun U i => U i.1
      invFun := fun u i => u ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_lambda _ fun i => measurable_pi_apply i.1
      measurable_invFun := measurable_pi_lambda _ fun i =>
        measurable_pi_apply (⟨i, Finset.mem_univ i⟩ : ↥(Finset.univ : Finset S.Edge)) }
  have hpatch_pt : ∀ u_act, patchActiveExt S Finset.univ u_act u_ext = e.symm u_act := by
    intro u_act; funext i
    rw [patchActiveExt_apply, dif_pos (Finset.mem_univ i)]
    rfl
  have hpatch_eq : (fun u_act => patchActiveExt S Finset.univ u_act u_ext) = e.symm :=
    funext hpatch_pt
  have hmp : MeasurePreserving e.symm (pinnedBlockHaar S Finset.univ) (sliceHaar S) := by
    unfold pinnedBlockHaar sliceHaar
    let e_idx : ↥(Finset.univ : Finset S.Edge) ≃ S.Edge :=
      { toFun := Subtype.val
        invFun := fun i => ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcong := measurePreserving_piCongrLeft (fun _ : S.Edge => su2Haar) e_idx
    exact hcong
  have hZ : twoNeighborPinnedZ S β U_prev U_next =
      activeSliceZ S β Finset.univ (U_prev, U_next, u_ext) := by
    unfold twoNeighborPinnedZ activeSliceZ
    rw [← hmp.integral_comp' (g := fun U0 => pinnedCentralSliceWeight S β U_prev U_next U0)]
    refine integral_congr_ae (Eventually.of_forall fun u_act => ?_)
    dsimp only
    rw [hpatch_pt u_act]
  rw [hpatch_eq]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply e.symm.measurable hs]
  unfold twoNeighborPinnedMeasure activeSliceMeasure
  rw [withDensity_apply _ hs, withDensity_apply _ (e.symm.measurable hs),
    ← lintegral_indicator hs, ← lintegral_indicator (e.symm.measurable hs),
    ← hmp.lintegral_comp_emb e.symm.measurableEmbedding]
  refine lintegral_congr fun u_act => ?_
  have hmem : u_act ∈ e.symm ⁻¹' s ↔ e.symm u_act ∈ s := Iff.rfl
  by_cases h : e.symm u_act ∈ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h), hpatch_pt u_act, hZ]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hm => h (hmem.mp hm))]

/-- `neighbourSigma Ym Y1` equals `sliceExtSigma S Finset.univ` (since `{e // e ∉ univ}` is empty). -/
lemma neighbourSigma_eq_sliceExtSigma_univ :
    neighbourSigma (Ym (S := S)) (Y1 (S := S)) = sliceExtSigma S Finset.univ := by
  have huniq : ∀ (a b : {e : S.Edge // e ∉ (Finset.univ : Finset S.Edge)} → SU2Mat), a = b := by
    intro a b; funext ⟨e, he⟩; exact absurd (Finset.mem_univ e) he
  let e_empty : {e : S.Edge // e ∉ (Finset.univ : Finset S.Edge)} → SU2Mat :=
    fun ⟨e, he⟩ => absurd (Finset.mem_univ e) he
  have h1 : sliceExtProj S Finset.univ =
      (fun q : SpatialConfig S × SpatialConfig S => (q.1, q.2, e_empty)) ∘
        (fun p : ThreeSliceConfig S => (Ym p, Y1 p)) := by
    funext p
    refine Prod.ext rfl (Prod.ext rfl (huniq _ _))
  have h2 : (fun p : ThreeSliceConfig S => (Ym p, Y1 p)) =
      (fun θ : ThreeSliceExtParam S Finset.univ => (θ.1, θ.2.1)) ∘ sliceExtProj S Finset.univ := rfl
  refine le_antisymm ?_ ?_
  · unfold neighbourSigma sliceExtSigma
    rw [h2, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comap_le)
  · unfold neighbourSigma sliceExtSigma
    rw [h1, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((measurable_fst.prodMk (measurable_snd.prodMk measurable_const)).comap_le)

/-- **Exact conditional expectation of `f(Y₀)` given `(Y₋, Y₊)` under `threeSliceLaw E`:**
    equals a.e. the integral of `f` under `twoNeighborPinnedMeasure S β (Ym p) (Y1 p)`. -/
theorem condExp_threeSliceLaw_neighbourSigma_eq_twoNeighborPinned_ae
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S)) :
    (threeSliceLaw E)[fun p => f (Y0 p) | neighbourSigma (Ym (S := S)) (Y1 (S := S))] =ᵐ[threeSliceLaw E]
      fun p => ∫ U0, f U0 ∂(twoNeighborPinnedMeasure S β (Ym p) (Y1 p)) := by
  rw [neighbourSigma_eq_sliceExtSigma_univ S]
  have hf_m : Measurable (fun p : ThreeSliceConfig S => f (Y0 p)) :=
    f.measurable'.comp (measurable_snd.comp measurable_fst)
  obtain ⟨M, hM⟩ := f.bounded'
  have hf_int : Integrable (fun p : ThreeSliceConfig S => f (Y0 p)) (threeSliceLaw E) :=
    Integrable.of_bound hf_m.aestronglyMeasurable M (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact hM (Y0 p))
  have hce := condExp_threeSliceLaw_eq_pinned_ae S β Finset.univ E hf_m hf_int
  refine hce.trans (Eventually.of_forall fun p => ?_)
  dsimp only
  unfold pinnedThreeSliceMeasure
  have hm_emb : Measurable (fun u_act : ↥(Finset.univ : Finset S.Edge) → SU2Mat =>
      (threeSliceSplitEquiv S Finset.univ).symm (u_act, sliceExtProj S Finset.univ p)) :=
    (threeSliceSplitEquiv S Finset.univ).symm.measurable.comp (measurable_id.prodMk measurable_const)
  rw [integral_map hm_emb.aemeasurable hf_m.aestronglyMeasurable]
  rw [twoNeighborPinnedMeasure_eq_activeSliceMeasure_univ S β (Ym p) (Y1 p)
      (sliceExtProj S Finset.univ p).2.2]
  have hm_patch : Measurable (fun u_act : ↥(Finset.univ : Finset S.Edge) → SU2Mat =>
      patchActiveExt S Finset.univ u_act (sliceExtProj S Finset.univ p).2.2) :=
    (activeExtEquiv S Finset.univ).symm.measurable.comp (measurable_id.prodMk measurable_const)
  rw [integral_map hm_patch.aemeasurable ((show Measurable (⇑f) from f.measurable').aestronglyMeasurable
    (μ := (activeSliceMeasure S β Finset.univ (Ym p, Y1 p, (sliceExtProj S Finset.univ p).2.2)).map
      (fun u_act => patchActiveExt S Finset.univ u_act (sliceExtProj S Finset.univ p).2.2)))]
  rfl

/-- Helper: `l2Var` of a bounded measurable observable under `twoNeighborPinnedMeasure` equals
    `∫ (f U0 - ∫ f)^2`. -/
lemma integrable_obs_twoNeighborPinned (U_prev U_next : SpatialConfig S)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    MemLp f 2 (twoNeighborPinnedMeasure S β U_prev U_next) := by
  obtain ⟨M, hM⟩ := f.bounded'
  exact MemLp.of_bound f.measurable'.aestronglyMeasurable M (Eventually.of_forall fun U => by
    rw [Real.norm_eq_abs]; exact hM U)

/-- Helper: exact `threeSliceLaw E` integration against `twoNeighborPinnedMeasure` for any
    bounded measurable `F : ThreeSliceConfig S → ℝ`. -/
theorem integral_threeSliceLaw_eq_integral_twoNeighborPinned
    (E : PrincipalEigenpair S β) {F : ThreeSliceConfig S → ℝ}
    (hF_m : Measurable F) (hF_int : Integrable F (threeSliceLaw E)) :
    ∫ p, F p ∂(threeSliceLaw E) =
      ∫ p, (∫ U0, F ((Ym p, U0), Y1 p) ∂(twoNeighborPinnedMeasure S β (Ym p) (Y1 p)))
        ∂(threeSliceLaw E) := by
  have htest := threeSliceLaw_disintegration_testing S β Finset.univ E hF_m hF_int MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at htest
  rw [← htest]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  unfold pinnedThreeSliceMeasure
  have hm_emb : Measurable (fun u_act : ↥(Finset.univ : Finset S.Edge) → SU2Mat =>
      (threeSliceSplitEquiv S Finset.univ).symm (u_act, sliceExtProj S Finset.univ p)) :=
    (threeSliceSplitEquiv S Finset.univ).symm.measurable.comp (measurable_id.prodMk measurable_const)
  rw [integral_map hm_emb.aemeasurable hF_m.aestronglyMeasurable]
  rw [twoNeighborPinnedMeasure_eq_activeSliceMeasure_univ S β (Ym p) (Y1 p)
      (sliceExtProj S Finset.univ p).2.2]
  have hm_patch : Measurable (fun u_act : ↥(Finset.univ : Finset S.Edge) → SU2Mat =>
      patchActiveExt S Finset.univ u_act (sliceExtProj S Finset.univ p).2.2) :=
    (activeExtEquiv S Finset.univ).symm.measurable.comp (measurable_id.prodMk measurable_const)
  have hF_slice : Measurable (fun U0 : SpatialConfig S => F ((Ym p, U0), Y1 p)) :=
    hF_m.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  rw [integral_map hm_patch.aemeasurable hF_slice.aestronglyMeasurable]
  rfl

/-- **Exact disintegration of `twoSidedLoss E f` onto `twoNeighborPinnedMeasure`:**
    `twoSidedLoss E f = ∫ p, l2Var (twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)) f ∂(threeSliceLaw E)`. -/
theorem twoSidedLoss_eq_integral_twoNeighborPinned_var
    {L : ℕ} [NeZero L] (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    twoSidedLoss E f =
      ∫ p, l2Var (twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)) f
        ∂(threeSliceLaw E) := by
  unfold twoSidedLoss
  have hne_le := neighbourSigma_le (S := spatialTorus3D L)
    (vacuumThreeSliceLaw_threeSliceLaw E).meas_m (vacuumThreeSliceLaw_threeSliceLaw E).meas_1
  have hvar_eq : ∫ p, Var[(fun p => f (Y0 p)); threeSliceLaw E |
        neighbourSigma (Ym (S := spatialTorus3D L)) (Y1 (S := spatialTorus3D L))] p
        ∂(threeSliceLaw E) =
      ∫ p, (f (Y0 p) - (threeSliceLaw E)[fun p => f (Y0 p) |
        neighbourSigma (Ym (S := spatialTorus3D L)) (Y1 (S := spatialTorus3D L))] p) ^ 2
        ∂(threeSliceLaw E) :=
    integral_condVar_eq_integral_sq_sub hne_le
  rw [hvar_eq]
  have hce := condExp_threeSliceLaw_neighbourSigma_eq_twoNeighborPinned_ae (spatialTorus3D L) β E f
  have hcongr : ∫ p, (f (Y0 p) - (threeSliceLaw E)[fun p => f (Y0 p) |
        neighbourSigma (Ym (S := spatialTorus3D L)) (Y1 (S := spatialTorus3D L))] p) ^ 2
        ∂(threeSliceLaw E) =
      ∫ p, (f (Y0 p) - ∫ U0, f U0 ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p))) ^ 2
        ∂(threeSliceLaw E) := by
    refine integral_congr_ae ?_
    filter_upwards [hce] with p hp
    rw [hp]
  rw [hcongr]
  -- Disintegrate `(f (Y0 p) - mean(Ym p, Y1 p))^2` over `U0` under `twoNeighborPinnedMeasure`.
  let μ_mean : ThreeSliceConfig (spatialTorus3D L) → ℝ := fun p =>
    ∫ U0, f U0 ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p))
  have hmean_m : Measurable μ_mean := by
    have heq : μ_mean = (fun θ => ∫ q, f (Y0 q) ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ θ)) ∘
        sliceExtProj (spatialTorus3D L) Finset.univ := by
      funext p
      dsimp only [μ_mean, Function.comp_apply]
      unfold pinnedThreeSliceMeasure
      have hm_emb : Measurable (fun u_act : ↥(Finset.univ : Finset (spatialTorus3D L).Edge) → SU2Mat =>
          (threeSliceSplitEquiv (spatialTorus3D L) Finset.univ).symm
            (u_act, sliceExtProj (spatialTorus3D L) Finset.univ p)) :=
        (threeSliceSplitEquiv (spatialTorus3D L) Finset.univ).symm.measurable.comp
          (measurable_id.prodMk measurable_const)
      have hf0 : Measurable (fun q : ThreeSliceConfig (spatialTorus3D L) => f (Y0 q)) :=
        f.measurable'.comp (measurable_snd.comp measurable_fst)
      rw [integral_map hm_emb.aemeasurable hf0.aestronglyMeasurable,
        twoNeighborPinnedMeasure_eq_activeSliceMeasure_univ (spatialTorus3D L) β (Ym p) (Y1 p)
          (sliceExtProj (spatialTorus3D L) Finset.univ p).2.2]
      have hm_patch : Measurable (fun u_act : ↥(Finset.univ : Finset (spatialTorus3D L).Edge) → SU2Mat =>
          patchActiveExt (spatialTorus3D L) Finset.univ u_act (sliceExtProj (spatialTorus3D L) Finset.univ p).2.2) :=
        (activeExtEquiv (spatialTorus3D L) Finset.univ).symm.measurable.comp
          (measurable_id.prodMk measurable_const)
      rw [integral_map hm_patch.aemeasurable (show Measurable (⇑f) from f.measurable').aestronglyMeasurable]
      rfl
    rw [heq]
    exact (measurable_integral_pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ
      (f.measurable'.comp (measurable_snd.comp measurable_fst))).comp
      (measurable_sliceExtProj (spatialTorus3D L) Finset.univ)
  let F : ThreeSliceConfig (spatialTorus3D L) → ℝ := fun p => (f (Y0 p) - μ_mean p) ^ 2
  have hF_m : Measurable F := ((f.measurable'.comp (measurable_snd.comp measurable_fst)).sub hmean_m).pow_const 2
  obtain ⟨M, hM⟩ := f.bounded'
  have hF_int : Integrable F (threeSliceLaw E) := by
    refine Integrable.of_bound hF_m.aestronglyMeasurable ((2 * M) ^ 2) (Eventually.of_forall fun p => ?_)
    have h1 : |f (Y0 p)| ≤ M := hM (Y0 p)
    have h2 : |μ_mean p| ≤ M := by
      have hnorm := norm_integral_le_integral_norm (f : SpatialConfig (spatialTorus3D L) → ℝ)
        (μ := twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p))
      have hle : ∫ U0, ‖f U0‖ ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)) ≤ M := by
        have hconst : ∫ _ : SpatialConfig (spatialTorus3D L), M
            ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)) = M := by
          simp [integral_const, probReal_univ]
        rw [← hconst]
        exact integral_mono ((integrable_obs_twoNeighborPinned (spatialTorus3D L) β (Ym p) (Y1 p) f).integrable one_le_two).norm
          (integrable_const M) fun U => by rw [Real.norm_eq_abs]; exact hM U
      have hnorm' : |μ_mean p| ≤ ∫ U0, ‖f U0‖ ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)) := by
        simpa [μ_mean, Real.norm_eq_abs] using hnorm
      exact hnorm'.trans hle
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |f (Y0 p) - μ_mean p| ≤ 2 * M := by
      calc |f (Y0 p) - μ_mean p| ≤ |f (Y0 p)| + |μ_mean p| := abs_sub _ _
        _ ≤ M + M := add_le_add h1 h2
        _ = 2 * M := by ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa [sq_abs] using hsq
  exact integral_threeSliceLaw_eq_integral_twoNeighborPinned (spatialTorus3D L) β E hF_m hF_int

/-- Exact conditional expectation under `twoNeighborPinnedMeasure S β U_prev U_next` given
    `spatialExtSigma S A`: equals a.e. the active-block pinned integral `activeSliceMeasure`. -/
theorem condExp_twoNeighborPinned_eq_activeSlice_ae
    (A : Finset S.Edge) (U_prev U_next : SpatialConfig S)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    (twoNeighborPinnedMeasure S β U_prev U_next)[f | spatialExtSigma S A] =ᵐ[twoNeighborPinnedMeasure S β U_prev U_next]
      fun U0 => ∫ u_act, f (patchActiveExt S A u_act (spatialExtProj S A U0))
        ∂(activeSliceMeasure S β A (U_prev, U_next, spatialExtProj S A U0)) := by
  set μ := twoNeighborPinnedMeasure S β U_prev U_next
  let g : ({e : S.Edge // e ∉ A} → SU2Mat) → ℝ := fun u_ext =>
    ∫ u_act, f (patchActiveExt S A u_act u_ext) ∂(activeSliceMeasure S β A (U_prev, U_next, u_ext))
  have hg_m : Measurable g := by
    have h1 : g = fun u_ext =>
        ∫ q, f (Y0 q) ∂(pinnedThreeSliceMeasure S β A (U_prev, U_next, u_ext)) := by
      funext u_ext
      dsimp only [g]
      unfold pinnedThreeSliceMeasure
      have hm_emb : Measurable (fun u_act : A → SU2Mat =>
          (threeSliceSplitEquiv S A).symm (u_act, (U_prev, U_next, u_ext))) :=
        (threeSliceSplitEquiv S A).symm.measurable.comp (measurable_id.prodMk measurable_const)
      have hf0 : Measurable (fun q : ThreeSliceConfig S => f (Y0 q)) :=
        f.measurable'.comp (measurable_snd.comp measurable_fst)
      rw [integral_map hm_emb.aemeasurable hf0.aestronglyMeasurable]
      rfl
    rw [h1]
    exact (measurable_integral_pinnedThreeSliceMeasure S β A
      (f.measurable'.comp (measurable_snd.comp measurable_fst))).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hg_lift_m : StronglyMeasurable[spatialExtSigma S A] (fun U0 => g (spatialExtProj S A U0)) :=
    (hg_m.comp (comap_measurable (spatialExtProj S A))).stronglyMeasurable
  obtain ⟨M, hM⟩ := f.bounded'
  have hg_bdd : ∀ U0, |g (spatialExtProj S A U0)| ≤ M := by
    intro U0
    have hnorm := norm_integral_le_integral_norm
      (fun u_act => f (patchActiveExt S A u_act (spatialExtProj S A U0)))
      (μ := activeSliceMeasure S β A (U_prev, U_next, spatialExtProj S A U0))
    have hle : ∫ u_act, ‖f (patchActiveExt S A u_act (spatialExtProj S A U0))‖
        ∂(activeSliceMeasure S β A (U_prev, U_next, spatialExtProj S A U0)) ≤ M := by
      have hconst : ∫ _ : A → SU2Mat, M
          ∂(activeSliceMeasure S β A (U_prev, U_next, spatialExtProj S A U0)) = M := by
        simp [integral_const, probReal_univ]
      rw [← hconst]
      have hint_u : Integrable (fun u_act => ‖f (patchActiveExt S A u_act (spatialExtProj S A U0))‖)
          (activeSliceMeasure S β A (U_prev, U_next, spatialExtProj S A U0)) := by
        have hm_u : Measurable (fun u_act : A → SU2Mat =>
            f (patchActiveExt S A u_act (spatialExtProj S A U0))) :=
          f.measurable'.comp ((activeExtEquiv S A).symm.measurable.comp (measurable_id.prodMk measurable_const))
        exact (Integrable.of_bound hm_u.aestronglyMeasurable M (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs]; exact hM _)).norm
      exact integral_mono hint_u (integrable_const M) fun u => by rw [Real.norm_eq_abs]; exact hM _
    have h1 : |g (spatialExtProj S A U0)| ≤
        ∫ u_act, ‖f (patchActiveExt S A u_act (spatialExtProj S A U0))‖
          ∂(activeSliceMeasure S β A (U_prev, U_next, spatialExtProj S A U0)) := by
      simpa [g, Real.norm_eq_abs] using hnorm
    exact h1.trans hle
  have hg_int : Integrable (fun U0 => g (spatialExtProj S A U0)) μ :=
    Integrable.of_bound (hg_lift_m.mono (spatialExtSigma_le S A)).aestronglyMeasurable M
      (Eventually.of_forall fun U0 => by rw [Real.norm_eq_abs]; exact hg_bdd U0)
  have hf_int : Integrable f μ := (integrable_obs_twoNeighborPinned S β U_prev U_next f).integrable one_le_two
  refine (ae_eq_condExp_of_forall_setIntegral_eq (spatialExtSigma_le S A) hf_int
    (fun s _ _ => hg_int.integrableOn) ?_ hg_lift_m.aestronglyMeasurable).symm
  intro s hs _
  have hs_all : MeasurableSet s := spatialExtSigma_le S A s hs
  rcases hs with ⟨B, hB, rfl⟩
  rw [← integral_indicator hs_all, ← integral_indicator hs_all,
    integral_twoNeighborPinnedMeasure S β U_prev U_next,
    integral_twoNeighborPinnedMeasure S β U_prev U_next]
  have hmp := (measurePreserving_activeExtEquiv S A).symm
  let Z0 := twoNeighborPinnedZ S β U_prev U_next
  let W : (A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat) → ℝ := fun q =>
    pinnedCentralSliceWeight S β U_prev U_next (patchActiveExt S A q.1 q.2)
  have hL : ∫ U0, (pinnedCentralSliceWeight S β U_prev U_next U0 / Z0) *
        (spatialExtProj S A ⁻¹' B).indicator (fun U0 => g (spatialExtProj S A U0)) U0 ∂(sliceHaar S) =
      ∫ q, (B.indicator g q.2) * (W q / Z0)
        ∂((pinnedBlockHaar S A).prod (Measure.pi fun _ : {e : S.Edge // e ∉ A} => su2Haar)) := by
    rw [← hmp.integral_comp' (g := fun U0 => (pinnedCentralSliceWeight S β U_prev U_next U0 / Z0) *
      (spatialExtProj S A ⁻¹' B).indicator (fun U0 => g (spatialExtProj S A U0)) U0)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    have hproj : spatialExtProj S A ((activeExtEquiv S A).symm q) = q.2 := by
      funext e; unfold spatialExtProj; change patchActiveExt S A q.1 q.2 e.1 = q.2 e
      rw [patchActiveExt_apply, dif_neg e.2]
    by_cases hq : q.2 ∈ B
    · have hm : (activeExtEquiv S A).symm q ∈ spatialExtProj S A ⁻¹' B := by
        change spatialExtProj S A ((activeExtEquiv S A).symm q) ∈ B; rwa [hproj]
      simp only [Set.indicator_of_mem hm, Set.indicator_of_mem hq, hproj]
      change (W q / Z0) * g q.2 = g q.2 * (W q / Z0); ring
    · have hm : (activeExtEquiv S A).symm q ∉ spatialExtProj S A ⁻¹' B := by
        change spatialExtProj S A ((activeExtEquiv S A).symm q) ∉ B; rwa [hproj]
      simp [hm, hq]
  have hR : ∫ U0, (pinnedCentralSliceWeight S β U_prev U_next U0 / Z0) *
        (spatialExtProj S A ⁻¹' B).indicator f U0 ∂(sliceHaar S) =
      ∫ q, (B.indicator (fun _ => (1 : ℝ)) q.2) * ((W q / Z0) * f (patchActiveExt S A q.1 q.2))
        ∂((pinnedBlockHaar S A).prod (Measure.pi fun _ : {e : S.Edge // e ∉ A} => su2Haar)) := by
    rw [← hmp.integral_comp' (g := fun U0 => (pinnedCentralSliceWeight S β U_prev U_next U0 / Z0) *
      (spatialExtProj S A ⁻¹' B).indicator f U0)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    have hproj : spatialExtProj S A ((activeExtEquiv S A).symm q) = q.2 := by
      funext e; unfold spatialExtProj; change patchActiveExt S A q.1 q.2 e.1 = q.2 e
      rw [patchActiveExt_apply, dif_neg e.2]
    by_cases hq : q.2 ∈ B
    · have hm : (activeExtEquiv S A).symm q ∈ spatialExtProj S A ⁻¹' B := by
        change spatialExtProj S A ((activeExtEquiv S A).symm q) ∈ B; rwa [hproj]
      simp only [Set.indicator_of_mem hm, Set.indicator_of_mem hq, one_mul]; rfl
    · have hm : (activeExtEquiv S A).symm q ∉ spatialExtProj S A ⁻¹' B := by
        change spatialExtProj S A ((activeExtEquiv S A).symm q) ∉ B; rwa [hproj]
      simp [hm, hq]
  rw [hL, hR]
  have hW_cont : Continuous W := by
    have hpatch : Continuous (fun q : (A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat) =>
        patchActiveExt S A q.1 q.2) := by
      refine continuous_pi fun e => ?_
      simp_rw [patchActiveExt_apply]
      by_cases h : e ∈ A
      · simp only [dif_pos h]; exact (continuous_apply (⟨e, h⟩ : A)).comp continuous_fst
      · simp only [dif_neg h]; exact (continuous_apply (⟨e, h⟩ : {e : S.Edge // e ∉ A})).comp continuous_snd
    exact continuous_pinnedCentralSliceWeight_comp S β continuous_const continuous_const hpatch
  obtain ⟨W_max, hW_max⟩ := isCompact_univ.exists_bound_of_continuousOn hW_cont.continuousOn
  have hZ0_pos : 0 < Z0 := twoNeighborPinnedZ_pos S β U_prev U_next
  have hL_int : Integrable (fun q : (A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat) =>
      B.indicator g q.2 * (W q / Z0))
      ((pinnedBlockHaar S A).prod (Measure.pi fun _ : {e : S.Edge // e ∉ A} => su2Haar)) := by
    have hm : Measurable (fun q : (A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat) =>
        B.indicator g q.2 * (W q / Z0)) :=
      ((hg_m.indicator hB).comp measurable_snd).mul (hW_cont.measurable.div_const Z0)
    refine Integrable.of_bound hm.aestronglyMeasurable (M * (W_max / Z0)) (Eventually.of_forall fun q => ?_)
    have hgq : |B.indicator g q.2| ≤ M := by
      by_cases hq : q.2 ∈ B
      · rw [Set.indicator_of_mem hq]
        have hproj : spatialExtProj S A (patchActiveExt S A (fun _ => 1) q.2) = q.2 := by
          funext e; unfold spatialExtProj; rw [patchActiveExt_apply, dif_neg e.2]
        simpa [hproj] using hg_bdd (patchActiveExt S A (fun _ => 1) q.2)
      · rw [Set.indicator_of_notMem hq, abs_zero]
        exact (abs_nonneg _).trans (hM (fun _ => 1))
    have hWq : |W q / Z0| ≤ W_max / Z0 := by
      rw [abs_div, abs_of_pos hZ0_pos]
      exact div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using hW_max q (Set.mem_univ q)) hZ0_pos.le
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hgq hWq (abs_nonneg _) ((abs_nonneg _).trans hgq)
  have hR_int : Integrable (fun q : (A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat) =>
      B.indicator (fun _ => (1 : ℝ)) q.2 * ((W q / Z0) * f (patchActiveExt S A q.1 q.2)))
      ((pinnedBlockHaar S A).prod (Measure.pi fun _ : {e : S.Edge // e ∉ A} => su2Haar)) := by
    have hm : Measurable (fun q : (A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat) =>
        B.indicator (fun _ => (1 : ℝ)) q.2 * ((W q / Z0) * f (patchActiveExt S A q.1 q.2))) :=
      (((measurable_const.indicator hB).comp measurable_snd).mul
        ((hW_cont.measurable.div_const Z0).mul (f.measurable'.comp (activeExtEquiv S A).symm.measurable)))
    refine Integrable.of_bound hm.aestronglyMeasurable ((W_max / Z0) * M) (Eventually.of_forall fun q => ?_)
    have hWq : |W q / Z0| ≤ W_max / Z0 := by
      rw [abs_div, abs_of_pos hZ0_pos]
      exact div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using hW_max q (Set.mem_univ q)) hZ0_pos.le
    have hfq : |f (patchActiveExt S A q.1 q.2)| ≤ M := hM _
    have hb1 : |B.indicator (fun _ => (1 : ℝ)) q.2| ≤ 1 := by
      by_cases hq : q.2 ∈ B <;> simp [hq]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |B.indicator (fun _ => (1 : ℝ)) q.2| * (|W q / Z0| * |f (patchActiveExt S A q.1 q.2)|)
        ≤ 1 * ((W_max / Z0) * M) :=
          mul_le_mul hb1 (mul_le_mul hWq hfq (abs_nonneg _) ((abs_nonneg _).trans hWq))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = (W_max / Z0) * M := one_mul _
  rw [integral_prod_symm _ hL_int, integral_prod_symm _ hR_int]
  refine integral_congr_ae (Eventually.of_forall fun u_ext => ?_)
  dsimp only
  by_cases hu : u_ext ∈ B
  · simp_rw [Set.indicator_of_mem hu, one_mul]
    rw [integral_const_mul]
    have hZ_act_pos : 0 < activeSliceZ S β A (U_prev, U_next, u_ext) :=
      activeSliceZ_pos S β A (U_prev, U_next, u_ext)
    have hg_eq : g u_ext = (activeSliceZ S β A (U_prev, U_next, u_ext))⁻¹ *
        ∫ u_act, W (u_act, u_ext) * f (patchActiveExt S A u_act u_ext) ∂(pinnedBlockHaar S A) := by
      have h1 : g u_ext = ∫ q, f (Y0 q) ∂(pinnedThreeSliceMeasure S β A (U_prev, U_next, u_ext)) := by
        dsimp only [g]; unfold pinnedThreeSliceMeasure
        have hm_emb : Measurable (fun u_act : A → SU2Mat =>
            (threeSliceSplitEquiv S A).symm (u_act, (U_prev, U_next, u_ext))) :=
          (threeSliceSplitEquiv S A).symm.measurable.comp (measurable_id.prodMk measurable_const)
        have hf0 : Measurable (fun q : ThreeSliceConfig S => f (Y0 q)) :=
          f.measurable'.comp (measurable_snd.comp measurable_fst)
        rw [integral_map hm_emb.aemeasurable hf0.aestronglyMeasurable]; rfl
      rw [h1, integral_pinnedThreeSliceMeasure S β A (U_prev, U_next, u_ext)
        (show Measurable (fun q : ThreeSliceConfig S => f (Y0 q)) from
          f.measurable'.comp (measurable_snd.comp measurable_fst))]
      have hpull : (fun u_act => (W (u_act, u_ext) / activeSliceZ S β A (U_prev, U_next, u_ext)) *
            f (patchActiveExt S A u_act u_ext)) =
          fun u_act => (activeSliceZ S β A (U_prev, U_next, u_ext))⁻¹ *
            (W (u_act, u_ext) * f (patchActiveExt S A u_act u_ext)) := by funext u_act; ring
      change ∫ u_act, (W (u_act, u_ext) / activeSliceZ S β A (U_prev, U_next, u_ext)) *
          f (patchActiveExt S A u_act u_ext) ∂(pinnedBlockHaar S A) = _
      rw [hpull, integral_const_mul]
    have hL2 : ∫ u_act, W (u_act, u_ext) / Z0 ∂(pinnedBlockHaar S A) =
        activeSliceZ S β A (U_prev, U_next, u_ext) / Z0 := by
      rw [integral_div]; rfl
    have hR2 : ∫ u_act, (W (u_act, u_ext) / Z0) * f (patchActiveExt S A u_act u_ext) ∂(pinnedBlockHaar S A) =
        Z0⁻¹ * ∫ u_act, W (u_act, u_ext) * f (patchActiveExt S A u_act u_ext) ∂(pinnedBlockHaar S A) := by
      have hp : (fun u_act => (W (u_act, u_ext) / Z0) * f (patchActiveExt S A u_act u_ext)) =
          fun u_act => Z0⁻¹ * (W (u_act, u_ext) * f (patchActiveExt S A u_act u_ext)) := by
        funext u_act; ring
      rw [hp, integral_const_mul]
    rw [hg_eq, hL2, hR2]
    field_simp [hZ_act_pos.ne', hZ0_pos.ne']
  · simp [hu]

/-- Pinned eight-shift exterior conditional variance on `twoNeighborPinnedMeasure (spatialTorus3D L) β U_prev U_next`. -/
def pinnedEightShiftCondVar (L : ℕ) [NeZero L] (β : ℝ) (B m : ℕ)
    (U_prev U_next : SpatialConfig (spatialTorus3D L))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) : ℝ :=
  (1 / 8 : ℝ) * ∑ s : ShiftClass,
    ∫ U0, Var[(f : SpatialConfig (spatialTorus3D L) → ℝ);
      twoNeighborPinnedMeasure (spatialTorus3D L) β U_prev U_next |
      spatialExtSigma (spatialTorus3D L) (activeBlockEdges L B m s)] U0
      ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β U_prev U_next)

/-- **Exact shift-by-shift averaging identity:**
    for each shift `s : ShiftClass`, the `threeSliceLaw E`-integrated exterior conditional variance
    equals the `threeSliceLaw E`-average of the pinned two-neighbor exterior conditional variance. -/
theorem integral_condVar_exteriorSigma_eq_integral_pinned
    {L B m : ℕ} [NeZero L] (s : ShiftClass)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    ∫ p, Var[(fun p => f (Y0 p)); threeSliceLaw E | exteriorSigma L B m s] p ∂(threeSliceLaw E) =
      ∫ p, (∫ U0, Var[(f : SpatialConfig (spatialTorus3D L) → ℝ);
        twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p) |
        spatialExtSigma (spatialTorus3D L) (activeBlockEdges L B m s)] U0
        ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)))
      ∂(threeSliceLaw E) := by
  let A := activeBlockEdges L B m s
  have hf0_m : Measurable (fun p : ThreeSliceConfig (spatialTorus3D L) => f (Y0 p)) :=
    f.measurable'.comp (measurable_snd.comp measurable_fst)
  have hf0_int : Integrable (fun p : ThreeSliceConfig (spatialTorus3D L) => f (Y0 p)) (threeSliceLaw E) :=
    (memLp_obs_Y0 E f).integrable one_le_two
  rw [integral_condVar_eq_integral_sq_sub (exteriorSigma_le L B m s)]
  have hce3 := condExp_threeSliceLaw_exteriorSigma_eq_pinned_ae β (B := B) (m := m) s E hf0_m hf0_int
  let g_ext : ThreeSliceConfig (spatialTorus3D L) → ℝ := fun p =>
    ∫ q, f (Y0 q) ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β A (exteriorProj L B m s p))
  have hcongr1 : ∫ p, (f (Y0 p) - (threeSliceLaw E)[fun p => f (Y0 p) | exteriorSigma L B m s] p) ^ 2
        ∂(threeSliceLaw E) =
      ∫ p, (f (Y0 p) - g_ext p) ^ 2 ∂(threeSliceLaw E) := by
    refine integral_congr_ae ?_
    filter_upwards [hce3] with p hp; rw [hp]
  rw [hcongr1]
  have hg_ext_m : Measurable g_ext :=
    (measurable_integral_pinnedThreeSliceMeasure (spatialTorus3D L) β A hf0_m).comp
      (measurable_exteriorProj L B m s)
  obtain ⟨M, hM⟩ := f.bounded'
  have hsq_m : Measurable (fun p => (f (Y0 p) - g_ext p) ^ 2) := (hf0_m.sub hg_ext_m).pow_const 2
  have hsq_int : Integrable (fun p => (f (Y0 p) - g_ext p) ^ 2) (threeSliceLaw E) := by
    refine Integrable.of_bound hsq_m.aestronglyMeasurable ((2 * M) ^ 2) (Eventually.of_forall fun p => ?_)
    have h1 : |f (Y0 p)| ≤ M := hM (Y0 p)
    have h2 : |g_ext p| ≤ M := by
      have hnorm := norm_integral_le_integral_norm (fun q => f (Y0 q))
        (μ := pinnedThreeSliceMeasure (spatialTorus3D L) β A (exteriorProj L B m s p))
      have hle : ∫ q, ‖f (Y0 q)‖ ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β A (exteriorProj L B m s p)) ≤ M := by
        have hconst : ∫ _ : ThreeSliceConfig (spatialTorus3D L), M
            ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β A (exteriorProj L B m s p)) = M := by
          simp [integral_const, probReal_univ]
        rw [← hconst]
        exact integral_mono (Integrable.of_bound hf0_m.aestronglyMeasurable M (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs]; exact hM (Y0 q))).norm (integrable_const M)
          fun q => by rw [Real.norm_eq_abs]; exact hM (Y0 q)
      exact le_trans (by simpa [g_ext, Real.norm_eq_abs] using hnorm) hle
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |f (Y0 p) - g_ext p| ≤ 2 * M := by
      calc |f (Y0 p) - g_ext p| ≤ |f (Y0 p)| + |g_ext p| := abs_sub _ _
        _ ≤ M + M := add_le_add h1 h2
        _ = 2 * M := by ring
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [integral_threeSliceLaw_eq_integral_twoNeighborPinned (spatialTorus3D L) β E hsq_m hsq_int]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [integral_condVar_eq_integral_sq_sub (spatialExtSigma_le (spatialTorus3D L) (activeBlockEdges L B m s))]
  have hce2 := condExp_twoNeighborPinned_eq_activeSlice_ae (spatialTorus3D L) β A (Ym p) (Y1 p) f
  refine integral_congr_ae ?_
  filter_upwards [hce2] with U0 hU0
  rw [hU0]
  congr 2
  dsimp only [g_ext]
  unfold pinnedThreeSliceMeasure
  have hm_emb : Measurable (fun u_act : A → SU2Mat =>
      (threeSliceSplitEquiv (spatialTorus3D L) A).symm (u_act, (Ym p, Y1 p, spatialExtProj (spatialTorus3D L) A U0))) :=
    (threeSliceSplitEquiv (spatialTorus3D L) A).symm.measurable.comp (measurable_id.prodMk measurable_const)
  change ∫ q, f (Y0 q) ∂((activeSliceMeasure (spatialTorus3D L) β A (Ym p, Y1 p, spatialExtProj (spatialTorus3D L) A U0)).map
      (fun u_act => (threeSliceSplitEquiv (spatialTorus3D L) A).symm
        (u_act, (Ym p, Y1 p, spatialExtProj (spatialTorus3D L) A U0)))) = _
  rw [integral_map hm_emb.aemeasurable hf0_m.aestronglyMeasurable]
  rfl

/-- **Exact eight-shift averaging identity:**
    `avgExteriorCondVar E B m f = ∫ p, pinnedEightShiftCondVar L β B m (Ym p) (Y1 p) f ∂(threeSliceLaw E)`. -/
theorem avgExteriorCondVar_eq_integral_pinnedEightShift
    {L B m : ℕ} [NeZero L] (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    avgExteriorCondVar E B m f =
      ∫ p, pinnedEightShiftCondVar L β B m (Ym p) (Y1 p) f ∂(threeSliceLaw E) := by
  unfold avgExteriorCondVar pinnedEightShiftCondVar
  rw [integral_const_mul]
  congr 1
  have hint_s : ∀ s : ShiftClass,
      Integrable (fun p : ThreeSliceConfig (spatialTorus3D L) =>
        ∫ U0, Var[(f : SpatialConfig (spatialTorus3D L) → ℝ);
          twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p) |
          spatialExtSigma (spatialTorus3D L) (activeBlockEdges L B m s)] U0
          ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)))
        (threeSliceLaw E) := by
    intro s
    -- Each shift term is bounded by `(2 M)^2` and measurable (equals the pinned integral of `(f - g_ext)^2`).
    let A := activeBlockEdges L B m s
    have hf0_m : Measurable (fun p : ThreeSliceConfig (spatialTorus3D L) => f (Y0 p)) :=
      f.measurable'.comp (measurable_snd.comp measurable_fst)
    let g_ext : ThreeSliceConfig (spatialTorus3D L) → ℝ := fun p =>
      ∫ q, f (Y0 q) ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β A (exteriorProj L B m s p))
    have hg_ext_m : Measurable g_ext :=
      (measurable_integral_pinnedThreeSliceMeasure (spatialTorus3D L) β A hf0_m).comp
        (measurable_exteriorProj L B m s)
    let F : ThreeSliceConfig (spatialTorus3D L) → ℝ := fun p => (f (Y0 p) - g_ext p) ^ 2
    have hF_m : Measurable F := (hf0_m.sub hg_ext_m).pow_const 2
    have hpoint : (fun p : ThreeSliceConfig (spatialTorus3D L) =>
        ∫ U0, Var[(f : SpatialConfig (spatialTorus3D L) → ℝ);
          twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p) |
          spatialExtSigma (spatialTorus3D L) A] U0
          ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p))) =
        fun p => ∫ q, F q ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ
          (sliceExtProj (spatialTorus3D L) Finset.univ p)) := by
      funext p
      rw [integral_condVar_eq_integral_sq_sub (spatialExtSigma_le (spatialTorus3D L) A)]
      have hce2 := condExp_twoNeighborPinned_eq_activeSlice_ae (spatialTorus3D L) β A (Ym p) (Y1 p) f
      have h1 : ∫ U0, (f U0 - (twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p))[f |
            spatialExtSigma (spatialTorus3D L) A] U0) ^ 2
            ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)) =
          ∫ U0, F ((Ym p, U0), Y1 p) ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)) := by
        refine integral_congr_ae ?_
        filter_upwards [hce2] with U0 hU0
        rw [hU0]
        dsimp only [F, g_ext]
        congr 2
        unfold pinnedThreeSliceMeasure
        have hm_emb : Measurable (fun u_act : A → SU2Mat =>
            (threeSliceSplitEquiv (spatialTorus3D L) A).symm
              (u_act, (Ym p, Y1 p, spatialExtProj (spatialTorus3D L) A U0))) :=
          (threeSliceSplitEquiv (spatialTorus3D L) A).symm.measurable.comp
            (measurable_id.prodMk measurable_const)
        change _ = ∫ q, f (Y0 q) ∂((activeSliceMeasure (spatialTorus3D L) β A
            (Ym p, Y1 p, spatialExtProj (spatialTorus3D L) A U0)).map
            (fun u_act => (threeSliceSplitEquiv (spatialTorus3D L) A).symm
              (u_act, (Ym p, Y1 p, spatialExtProj (spatialTorus3D L) A U0))))
        rw [integral_map hm_emb.aemeasurable hf0_m.aestronglyMeasurable]
        rfl
      rw [h1]
      unfold pinnedThreeSliceMeasure
      have hm_emb : Measurable (fun u_act : ↥(Finset.univ : Finset (spatialTorus3D L).Edge) → SU2Mat =>
          (threeSliceSplitEquiv (spatialTorus3D L) Finset.univ).symm
            (u_act, sliceExtProj (spatialTorus3D L) Finset.univ p)) :=
        (threeSliceSplitEquiv (spatialTorus3D L) Finset.univ).symm.measurable.comp
          (measurable_id.prodMk measurable_const)
      rw [integral_map hm_emb.aemeasurable hF_m.aestronglyMeasurable,
        twoNeighborPinnedMeasure_eq_activeSliceMeasure_univ (spatialTorus3D L) β (Ym p) (Y1 p)
          (sliceExtProj (spatialTorus3D L) Finset.univ p).2.2]
      have hm_patch : Measurable (fun u_act : ↥(Finset.univ : Finset (spatialTorus3D L).Edge) → SU2Mat =>
          patchActiveExt (spatialTorus3D L) Finset.univ u_act (sliceExtProj (spatialTorus3D L) Finset.univ p).2.2) :=
        (activeExtEquiv (spatialTorus3D L) Finset.univ).symm.measurable.comp
          (measurable_id.prodMk measurable_const)
      have hF_sl : Measurable (fun U0 => F ((Ym p, U0), Y1 p)) :=
        hF_m.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
      rw [integral_map hm_patch.aemeasurable hF_sl.aestronglyMeasurable]
      rfl
    rw [hpoint]
    obtain ⟨M, hM⟩ := f.bounded'
    have hm_int := (measurable_integral_pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ hF_m).comp
      (measurable_sliceExtProj (spatialTorus3D L) Finset.univ)
    refine Integrable.of_bound hm_int.aestronglyMeasurable ((2 * M) ^ 2) (Eventually.of_forall fun p => ?_)
    have hnn : 0 ≤ ∫ q, F q ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ
        (sliceExtProj (spatialTorus3D L) Finset.univ p)) :=
      integral_nonneg fun _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hconst : ∫ _ : ThreeSliceConfig (spatialTorus3D L), (2 * M) ^ 2
        ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ
          (sliceExtProj (spatialTorus3D L) Finset.univ p)) = (2 * M) ^ 2 := by
      simp [integral_const, probReal_univ]
    rw [← hconst]
    have hF_bdd : ∀ q, F q ≤ (2 * M) ^ 2 := by
      intro q
      have h1 : |f (Y0 q)| ≤ M := hM (Y0 q)
      have h2 : |g_ext q| ≤ M := by
        have hnorm := norm_integral_le_integral_norm (fun r => f (Y0 r))
          (μ := pinnedThreeSliceMeasure (spatialTorus3D L) β A (exteriorProj L B m s q))
        have hle : ∫ r, ‖f (Y0 r)‖ ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β A (exteriorProj L B m s q)) ≤ M := by
          have hc : ∫ _ : ThreeSliceConfig (spatialTorus3D L), M
              ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β A (exteriorProj L B m s q)) = M := by
            simp [integral_const, probReal_univ]
          rw [← hc]
          exact integral_mono (Integrable.of_bound hf0_m.aestronglyMeasurable M (Eventually.of_forall fun r => by
            rw [Real.norm_eq_abs]; exact hM (Y0 r))).norm (integrable_const M)
            fun r => by rw [Real.norm_eq_abs]; exact hM (Y0 r)
        have hn' : |g_ext q| ≤ ∫ r, ‖f (Y0 r)‖ ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β A (exteriorProj L B m s q)) := by
          simpa [g_ext, Real.norm_eq_abs] using hnorm
        exact hn'.trans hle
      have habs : |f (Y0 q) - g_ext q| ≤ 2 * M := by
        calc |f (Y0 q) - g_ext q| ≤ |f (Y0 q)| + |g_ext q| := abs_sub _ _
          _ ≤ M + M := add_le_add h1 h2
          _ = 2 * M := by ring
      simpa [F, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact integral_mono (Integrable.of_bound hF_m.aestronglyMeasurable ((2 * M) ^ 2)
      (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hF_bdd q))
      (integrable_const _) hF_bdd
  rw [integral_finsetSum _ fun s _ => hint_s s]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact integral_condVar_exteriorSigma_eq_integral_pinned β s E f

/-- **Lift from pinned eight-shift approximate tensorization to the stationary lower comparator:**
    If for every pair of pinned neighbors `(U_prev, U_next)`, the two-neighbor pinned law satisfies
    `c_space * Var_pin(f) ≤ pinnedEightShiftCondVar L β B m U_prev U_next f`, then
    `c_space * twoSidedLoss E f ≤ avgExteriorCondVar E B m f` on the stationary three-slice law. -/
theorem avgExteriorCondVar_ge_of_pinned_eightShift_tensorization
    {L B m : ℕ} [NeZero L] (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    {c_space : ℝ}
    (htens : ∀ U_prev U_next : SpatialConfig (spatialTorus3D L),
      c_space * l2Var (twoNeighborPinnedMeasure (spatialTorus3D L) β U_prev U_next) f ≤
        pinnedEightShiftCondVar L β B m U_prev U_next f) :
    c_space * twoSidedLoss E f ≤ avgExteriorCondVar E B m f := by
  rw [twoSidedLoss_eq_integral_twoNeighborPinned_var β E f,
    avgExteriorCondVar_eq_integral_pinnedEightShift β E f, ← integral_const_mul]
  -- Both sides are integrable (bounded by `(2 M)^2` on a probability measure).
  obtain ⟨M, hM⟩ := f.bounded'
  have hint_L : Integrable (fun p : ThreeSliceConfig (spatialTorus3D L) =>
      c_space * l2Var (twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)) f)
      (threeSliceLaw E) := by
    have hvar_int : Integrable (fun p : ThreeSliceConfig (spatialTorus3D L) =>
        l2Var (twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)) f)
        (threeSliceLaw E) := by
      have h1 : (fun p : ThreeSliceConfig (spatialTorus3D L) =>
          l2Var (twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)) f) =
          fun p => ∫ q, (f (Y0 q) - ∫ r, f (Y0 r) ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ
            (sliceExtProj (spatialTorus3D L) Finset.univ q))) ^ 2
            ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ
              (sliceExtProj (spatialTorus3D L) Finset.univ p)) := by
        funext p
        unfold l2Var l2Mean
        have hf0_m : Measurable (fun q : ThreeSliceConfig (spatialTorus3D L) => f (Y0 q)) :=
          f.measurable'.comp (measurable_snd.comp measurable_fst)
        have hmean_m : Measurable (fun q : ThreeSliceConfig (spatialTorus3D L) =>
            ∫ r, f (Y0 r) ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ
              (sliceExtProj (spatialTorus3D L) Finset.univ q))) :=
          (measurable_integral_pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ hf0_m).comp
            (measurable_sliceExtProj (spatialTorus3D L) Finset.univ)
        have hm_emb : Measurable (fun u_act : ↥(Finset.univ : Finset (spatialTorus3D L).Edge) → SU2Mat =>
            (threeSliceSplitEquiv (spatialTorus3D L) Finset.univ).symm
              (u_act, sliceExtProj (spatialTorus3D L) Finset.univ p)) :=
          (threeSliceSplitEquiv (spatialTorus3D L) Finset.univ).symm.measurable.comp
            (measurable_id.prodMk measurable_const)
        have hdiff_m : Measurable (fun q : ThreeSliceConfig (spatialTorus3D L) =>
            (f (Y0 q) - ∫ r, f (Y0 r) ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ
              (sliceExtProj (spatialTorus3D L) Finset.univ q))) ^ 2) :=
          (hf0_m.sub hmean_m).pow_const 2
        change _ = ∫ q, (f (Y0 q) - ∫ r, f (Y0 r) ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ
              (sliceExtProj (spatialTorus3D L) Finset.univ q))) ^ 2
            ∂((activeSliceMeasure (spatialTorus3D L) β Finset.univ
              (sliceExtProj (spatialTorus3D L) Finset.univ p)).map
                (fun u_act => (threeSliceSplitEquiv (spatialTorus3D L) Finset.univ).symm
                  (u_act, sliceExtProj (spatialTorus3D L) Finset.univ p)))
        rw [integral_map hm_emb.aemeasurable hdiff_m.aestronglyMeasurable,
          twoNeighborPinnedMeasure_eq_activeSliceMeasure_univ (spatialTorus3D L) β (Ym p) (Y1 p)
            (sliceExtProj (spatialTorus3D L) Finset.univ p).2.2]
        have hm_patch : Measurable (fun u_act : ↥(Finset.univ : Finset (spatialTorus3D L).Edge) → SU2Mat =>
            patchActiveExt (spatialTorus3D L) Finset.univ u_act (sliceExtProj (spatialTorus3D L) Finset.univ p).2.2) :=
          (activeExtEquiv (spatialTorus3D L) Finset.univ).symm.measurable.comp
            (measurable_id.prodMk measurable_const)
        have hdiff_f2 : Measurable (fun ω : SpatialConfig (spatialTorus3D L) =>
            (f ω - ∫ ω, f ω ∂((activeSliceMeasure (spatialTorus3D L) β Finset.univ
              (Ym p, Y1 p, (sliceExtProj (spatialTorus3D L) Finset.univ p).2.2)).map
                (fun u_act => patchActiveExt (spatialTorus3D L) Finset.univ u_act
                  (sliceExtProj (spatialTorus3D L) Finset.univ p).2.2))) ^ 2) :=
          ((show Measurable (⇑f) from f.measurable').sub measurable_const).pow_const 2
        rw [integral_map hm_patch.aemeasurable hdiff_f2.aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun u_act => ?_)
        dsimp only
        congr 2
        have hproj : sliceExtProj (spatialTorus3D L) Finset.univ
            ((threeSliceSplitEquiv (spatialTorus3D L) Finset.univ).symm
              (u_act, sliceExtProj (spatialTorus3D L) Finset.univ p)) =
            sliceExtProj (spatialTorus3D L) Finset.univ p := by
          change (threeSliceSplitEquiv (spatialTorus3D L) Finset.univ
            ((threeSliceSplitEquiv (spatialTorus3D L) Finset.univ).symm _)).2 = _
          rw [(threeSliceSplitEquiv (spatialTorus3D L) Finset.univ).apply_symm_apply]
        rw [hproj]
        unfold pinnedThreeSliceMeasure
        rw [integral_map hm_emb.aemeasurable hf0_m.aestronglyMeasurable,
          integral_map hm_patch.aemeasurable (show Measurable (⇑f) from f.measurable').aestronglyMeasurable]
        rfl
      rw [h1]
      have hf0_m : Measurable (fun q : ThreeSliceConfig (spatialTorus3D L) => f (Y0 q)) :=
        f.measurable'.comp (measurable_snd.comp measurable_fst)
      have hmean_m : Measurable (fun q : ThreeSliceConfig (spatialTorus3D L) =>
          ∫ r, f (Y0 r) ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ
            (sliceExtProj (spatialTorus3D L) Finset.univ q))) :=
        (measurable_integral_pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ hf0_m).comp
          (measurable_sliceExtProj (spatialTorus3D L) Finset.univ)
      have hm_all := (measurable_integral_pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ
        ((hf0_m.sub hmean_m).pow_const 2)).comp (measurable_sliceExtProj (spatialTorus3D L) Finset.univ)
      refine Integrable.of_bound hm_all.aestronglyMeasurable ((2 * M) ^ 2) (Eventually.of_forall fun p => ?_)
      rw [← congrFun h1 p, Real.norm_eq_abs, abs_of_nonneg (l2Var_nonneg _ _)]
      have hle : l2Var (twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)) f ≤ (2 * M) ^ 2 := by
        unfold l2Var l2Mean
        have hc : ∫ _ : SpatialConfig (spatialTorus3D L), (2 * M) ^ 2
            ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)) = (2 * M) ^ 2 := by
          simp [integral_const, probReal_univ]
        rw [← hc]
        have hbdd : ∀ U0, (f U0 - ∫ U, f U ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p))) ^ 2 ≤
            (2 * M) ^ 2 := by
          intro U0
          have h2 : |∫ U, f U ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p))| ≤ M := by
            have hn := norm_integral_le_integral_norm f
              (μ := twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p))
            have hleM : ∫ U, ‖f U‖ ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)) ≤ M := by
              have hcM : ∫ _ : SpatialConfig (spatialTorus3D L), M
                  ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)) = M := by
                simp [integral_const, probReal_univ]
              rw [← hcM]
              exact integral_mono ((integrable_obs_twoNeighborPinned (spatialTorus3D L) β (Ym p) (Y1 p) f).integrable one_le_two).norm
                (integrable_const M) fun U => by rw [Real.norm_eq_abs]; exact hM U
            exact le_trans (by simpa [Real.norm_eq_abs] using hn) hleM
          have habs : |f U0 - ∫ U, f U ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p))| ≤ 2 * M := by
            calc _ ≤ |f U0| + |∫ U, f U ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p))| := abs_sub _ _
              _ ≤ M + M := add_le_add (hM U0) h2
              _ = 2 * M := by ring
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
        exact integral_mono (Integrable.of_bound
          ((f.measurable'.sub measurable_const).pow_const 2).aestronglyMeasurable ((2 * M) ^ 2)
          (Eventually.of_forall fun U0 => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbdd U0))
          (integrable_const _) hbdd
      exact hle
    exact hvar_int.const_mul c_space
  have hint_R : Integrable (fun p : ThreeSliceConfig (spatialTorus3D L) =>
      pinnedEightShiftCondVar L β B m (Ym p) (Y1 p) f) (threeSliceLaw E) := by
    unfold pinnedEightShiftCondVar
    refine (integrable_finsetSum _ fun s _ => ?_).const_mul _
    -- Same boundedness/measurability proof via `avgExteriorCondVar_eq_integral_pinnedEightShift`.
    let A := activeBlockEdges L B m s
    have hf0_m : Measurable (fun p : ThreeSliceConfig (spatialTorus3D L) => f (Y0 p)) :=
      f.measurable'.comp (measurable_snd.comp measurable_fst)
    let g_ext : ThreeSliceConfig (spatialTorus3D L) → ℝ := fun p =>
      ∫ q, f (Y0 q) ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β A (exteriorProj L B m s p))
    have hg_ext_m : Measurable g_ext :=
      (measurable_integral_pinnedThreeSliceMeasure (spatialTorus3D L) β A hf0_m).comp
        (measurable_exteriorProj L B m s)
    let F : ThreeSliceConfig (spatialTorus3D L) → ℝ := fun p => (f (Y0 p) - g_ext p) ^ 2
    have hF_m : Measurable F := (hf0_m.sub hg_ext_m).pow_const 2
    have hpoint : (fun p : ThreeSliceConfig (spatialTorus3D L) =>
        ∫ U0, Var[(f : SpatialConfig (spatialTorus3D L) → ℝ);
          twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p) |
          spatialExtSigma (spatialTorus3D L) A] U0
          ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p))) =
        fun p => ∫ q, F q ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ
          (sliceExtProj (spatialTorus3D L) Finset.univ p)) := by
      funext p
      rw [integral_condVar_eq_integral_sq_sub (spatialExtSigma_le (spatialTorus3D L) A)]
      have hce2 := condExp_twoNeighborPinned_eq_activeSlice_ae (spatialTorus3D L) β A (Ym p) (Y1 p) f
      have h1 : ∫ U0, (f U0 - (twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p))[f |
            spatialExtSigma (spatialTorus3D L) A] U0) ^ 2
            ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)) =
          ∫ U0, F ((Ym p, U0), Y1 p) ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β (Ym p) (Y1 p)) := by
        refine integral_congr_ae ?_
        filter_upwards [hce2] with U0 hU0
        rw [hU0]; dsimp only [F, g_ext]; congr 2
        unfold pinnedThreeSliceMeasure
        have hm_emb : Measurable (fun u_act : A → SU2Mat =>
            (threeSliceSplitEquiv (spatialTorus3D L) A).symm
              (u_act, (Ym p, Y1 p, spatialExtProj (spatialTorus3D L) A U0))) :=
          (threeSliceSplitEquiv (spatialTorus3D L) A).symm.measurable.comp
            (measurable_id.prodMk measurable_const)
        change _ = ∫ q, f (Y0 q) ∂((activeSliceMeasure (spatialTorus3D L) β A
            (Ym p, Y1 p, spatialExtProj (spatialTorus3D L) A U0)).map
            (fun u_act => (threeSliceSplitEquiv (spatialTorus3D L) A).symm
              (u_act, (Ym p, Y1 p, spatialExtProj (spatialTorus3D L) A U0))))
        rw [integral_map hm_emb.aemeasurable hf0_m.aestronglyMeasurable]; rfl
      rw [h1]; unfold pinnedThreeSliceMeasure
      have hm_emb : Measurable (fun u_act : ↥(Finset.univ : Finset (spatialTorus3D L).Edge) → SU2Mat =>
          (threeSliceSplitEquiv (spatialTorus3D L) Finset.univ).symm
            (u_act, sliceExtProj (spatialTorus3D L) Finset.univ p)) :=
        (threeSliceSplitEquiv (spatialTorus3D L) Finset.univ).symm.measurable.comp
          (measurable_id.prodMk measurable_const)
      rw [integral_map hm_emb.aemeasurable hF_m.aestronglyMeasurable,
        twoNeighborPinnedMeasure_eq_activeSliceMeasure_univ (spatialTorus3D L) β (Ym p) (Y1 p)
          (sliceExtProj (spatialTorus3D L) Finset.univ p).2.2]
      have hm_patch : Measurable (fun u_act : ↥(Finset.univ : Finset (spatialTorus3D L).Edge) → SU2Mat =>
          patchActiveExt (spatialTorus3D L) Finset.univ u_act (sliceExtProj (spatialTorus3D L) Finset.univ p).2.2) :=
        (activeExtEquiv (spatialTorus3D L) Finset.univ).symm.measurable.comp
          (measurable_id.prodMk measurable_const)
      have hF_sl : Measurable (fun U0 => F ((Ym p, U0), Y1 p)) :=
        hF_m.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
      rw [integral_map hm_patch.aemeasurable hF_sl.aestronglyMeasurable]; rfl
    rw [hpoint]
    have hm_int := (measurable_integral_pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ hF_m).comp
      (measurable_sliceExtProj (spatialTorus3D L) Finset.univ)
    refine Integrable.of_bound hm_int.aestronglyMeasurable ((2 * M) ^ 2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    have hconst : ∫ _ : ThreeSliceConfig (spatialTorus3D L), (2 * M) ^ 2
        ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β Finset.univ
          (sliceExtProj (spatialTorus3D L) Finset.univ p)) = (2 * M) ^ 2 := by
      simp [integral_const, probReal_univ]
    rw [← hconst]
    have hF_bdd : ∀ q, F q ≤ (2 * M) ^ 2 := by
      intro q
      have h2 : |g_ext q| ≤ M := by
        have hnorm := norm_integral_le_integral_norm (fun r => f (Y0 r))
          (μ := pinnedThreeSliceMeasure (spatialTorus3D L) β A (exteriorProj L B m s q))
        have hle : ∫ r, ‖f (Y0 r)‖ ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β A (exteriorProj L B m s q)) ≤ M := by
          have hc : ∫ _ : ThreeSliceConfig (spatialTorus3D L), M
              ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β A (exteriorProj L B m s q)) = M := by
            simp [integral_const, probReal_univ]
          rw [← hc]
          exact integral_mono (Integrable.of_bound hf0_m.aestronglyMeasurable M (Eventually.of_forall fun r => by
            rw [Real.norm_eq_abs]; exact hM (Y0 r))).norm (integrable_const M)
            fun r => by rw [Real.norm_eq_abs]; exact hM (Y0 r)
        have hn' : |g_ext q| ≤ ∫ r, ‖f (Y0 r)‖ ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β A (exteriorProj L B m s q)) := by
          simpa [g_ext, Real.norm_eq_abs] using hnorm
        exact hn'.trans hle
      have habs : |f (Y0 q) - g_ext q| ≤ 2 * M := by
        calc _ ≤ |f (Y0 q)| + |g_ext q| := abs_sub _ _
          _ ≤ M + M := add_le_add (hM (Y0 q)) h2
          _ = 2 * M := by ring
      simpa [F, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact integral_mono (Integrable.of_bound hF_m.aestronglyMeasurable ((2 * M) ^ 2)
      (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hF_bdd q))
      (integrable_const _) hF_bdd
  exact integral_mono hint_L hint_R fun p => htens (Ym p) (Y1 p)

end TwoNeighborPinnedLaw

-- ============================================================================
-- Section 2: Literal Shift-Patch Geometry, 8-Shift Cover, & HGR Separation
-- ============================================================================

section ShiftPatchGeometry

/-- **Literal shift-patch HGR separation:**
    For `B ≥ 4, m ≥ 1, L = 2 * m * B`, any two distinct coarse blocks `j₁ ≠ j₂` inside a single
    shift class `s : ShiftClass` satisfy `NoStraddlingPlaq`, so the checked pinned central-slice
    HGR relay (`pinnedCentralSlice_condIndepL2`, `pinnedCentralSlice_hgrLe_relay`) applies
    directly across any separating collar `Q`. -/
theorem torusOverlappingBlock_noStraddlingPlaq {L B m : ℕ} [NeZero L]
    (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B) (s : ShiftClass)
    {j₁ j₂ : Fin m × Fin m × Fin m} (hne : j₁ ≠ j₂) :
    NoStraddlingPlaq (spatialTorus3D L)
      (torusOverlappingBlock L B m s j₁) (torusOverlappingBlock L B m s j₂) := by
  have hsep := torusOverlappingBlock_plaqSeparated hB hm hL s
  intro p ⟨hp1, hp2⟩
  unfold PlaqHits at hp1 hp2
  have hmem : ∀ (j : Fin m × Fin m × Fin m),
      ((spatialTorus3D L).p0 p ∈ torusOverlappingBlock L B m s j ∨
       (spatialTorus3D L).p1 p ∈ torusOverlappingBlock L B m s j ∨
       (spatialTorus3D L).p2 p ∈ torusOverlappingBlock L B m s j ∨
       (spatialTorus3D L).p3 p ∈ torusOverlappingBlock L B m s j) →
      ∃ k : Fin 4, plaqEdge (spatialTorus3D L) p k ∈ torusOverlappingBlock L B m s j := by
    intro j hj
    rcases hj with h0 | h1 | h2 | h3
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
  rcases hmem j₁ hp1 with ⟨k₁, hk₁⟩
  rcases hmem j₂ hp2 with ⟨k₂, hk₂⟩
  exact hne (hsep.2 p j₁ j₂ k₁ k₂ hk₁ hk₂)

/-- 1D covering lemma: for `B ≥ 2, m ≥ 1, L = 2 * m * B`, every coordinate `x : Fin L` belongs
    to some block `j : Fin m` of either shift `0` or shift `1`. -/
lemma exists_inBlock1D {L B m : ℕ} [NeZero L]
    (hB : 2 ≤ B) (_hm : 1 ≤ m) (hL : L = 2 * m * B) (x : Fin L) :
    ∃ (s : Fin 2) (j : Fin m), inBlock1D L B m s j x := by
  have h2B : 0 < 2 * B := by omega
  by_cases hlt : x.val % (2 * B) < 2 * B - 2
  · have hdiv : x.val / (2 * B) < m := by
      have hx : x.val < 2 * m * B := hL ▸ x.isLt
      have : x.val < (2 * B) * m := by linarith
      exact Nat.div_lt_of_lt_mul this
    refine ⟨0, ⟨x.val / (2 * B), hdiv⟩, ?_, ?_⟩
    · unfold shiftedCoord; simp [Nat.mod_eq_of_lt x.isLt]
    · unfold shiftedCoord; simpa [Nat.mod_eq_of_lt x.isLt] using hlt
  · have hge : 2 * B - 2 ≤ x.val % (2 * B) := Nat.le_of_not_lt hlt
    set y : ℕ := (x.val + B) % L
    have hy_lt : y < L := Nat.mod_lt _ (NeZero.pos L)
    have hy_div : y / (2 * B) < m := by
      have hy : y < (2 * B) * m := by linarith
      exact Nat.div_lt_of_lt_mul hy
    have hdvd : 2 * B ∣ L := ⟨m, by linarith⟩
    have hy_mod : y % (2 * B) = (x.val + B) % (2 * B) := Nat.mod_mod_of_dvd (x.val + B) hdvd
    have hy_mod_lt : y % (2 * B) < 2 * B - 2 := by
      rw [hy_mod]
      have hx_mod_lt : x.val % (2 * B) < 2 * B := Nat.mod_lt _ h2B
      have hadd : (x.val + B) % (2 * B) = (x.val % (2 * B) + B) % (2 * B) := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : B < 2 * B)]
      rw [hadd]
      have hsum_ge : 2 * B ≤ x.val % (2 * B) + B := by omega
      have hsum_lt : x.val % (2 * B) + B < 2 * B + (2 * B - 2) := by omega
      rw [Nat.mod_eq_sub_mod hsum_ge, Nat.mod_eq_of_lt (by omega)]
      omega
    refine ⟨1, ⟨y / (2 * B), hy_div⟩, ?_, ?_⟩
    · unfold shiftedCoord; simp [y]
    · unfold shiftedCoord; simpa [y] using hy_mod_lt

/-- **Exact 8-shift cover of `spatialTorus3D L`:**
    For `B ≥ 2, m ≥ 1, L = 2 * m * B`, every spatial edge `e` belongs to `activeBlockEdges L B m s`
    for at least one shift class `s : ShiftClass`. -/
theorem exists_shiftClass_mem_activeBlockEdges {L B m : ℕ} [NeZero L]
    (hB : 2 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B) (e : (spatialTorus3D L).Edge) :
    ∃ s : ShiftClass, e ∈ activeBlockEdges L B m s := by
  rcases exists_inBlock1D hB hm hL e.1.1 with ⟨sx, jx, hx⟩
  rcases exists_inBlock1D hB hm hL e.1.2.1 with ⟨sy, jy, hy⟩
  rcases exists_inBlock1D hB hm hL e.1.2.2 with ⟨sz, jz, hz⟩
  refine ⟨(sx, sy, sz), ?_⟩
  unfold activeBlockEdges
  rw [Finset.mem_biUnion]
  refine ⟨(jx, jy, jz), Finset.mem_univ _, ?_⟩
  unfold torusOverlappingBlock
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hx, hy, hz⟩

theorem activeBlockEdges_biUnion_eq_univ {L B m : ℕ} [NeZero L]
    (hB : 2 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B) :
    Finset.univ.biUnion (activeBlockEdges L B m) = Finset.univ := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact exists_shiftClass_mem_activeBlockEdges hB hm hL e

end ShiftPatchGeometry

-- ============================================================================
-- Section 3: Exact Product-Haar Cover Tensorization & Holley–Stroock Ratio Bound
-- ============================================================================

section ProductHaarTensorization

variable (S : SpatialSlice)

/-- Exact conditional expectation under `sliceHaar S` given `spatialExtSigma S A`:
    integrates out the active links `A` against `pinnedBlockHaar S A`. -/
lemma condExp_sliceHaar_eq_integral_active_ae (A : Finset S.Edge)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    (sliceHaar S)[f | spatialExtSigma S A] =ᵐ[sliceHaar S]
      fun U => ∫ u_act, f (patchActiveExt S A u_act (spatialExtProj S A U)) ∂(pinnedBlockHaar S A) := by
  let g : ({e : S.Edge // e ∉ A} → SU2Mat) → ℝ := fun u_ext =>
    ∫ u_act, f (patchActiveExt S A u_act u_ext) ∂(pinnedBlockHaar S A)
  have hg_m : Measurable g :=
    (show StronglyMeasurable (Function.uncurry fun (u_act : A → SU2Mat)
      (u_ext : {e : S.Edge // e ∉ A} → SU2Mat) => f (patchActiveExt S A u_act u_ext)) from
      (f.measurable'.comp (activeExtEquiv S A).symm.measurable).stronglyMeasurable).integral_prod_left.measurable
  have hg_lift_m : StronglyMeasurable[spatialExtSigma S A] (fun U => g (spatialExtProj S A U)) :=
    (hg_m.comp (comap_measurable (spatialExtProj S A))).stronglyMeasurable
  obtain ⟨M, hM⟩ := f.bounded'
  have hg_int : Integrable (fun U => g (spatialExtProj S A U)) (sliceHaar S) := by
    refine Integrable.of_bound (hg_lift_m.mono (spatialExtSigma_le S A)).aestronglyMeasurable M
      (Eventually.of_forall fun U => ?_)
    have hn := norm_integral_le_integral_norm
      (fun u_act => f (patchActiveExt S A u_act (spatialExtProj S A U))) (μ := pinnedBlockHaar S A)
    have hle : ∫ u_act, ‖f (patchActiveExt S A u_act (spatialExtProj S A U))‖ ∂(pinnedBlockHaar S A) ≤ M := by
      have hc : ∫ _ : A → SU2Mat, M ∂(pinnedBlockHaar S A) = M := by simp [integral_const, probReal_univ]
      rw [← hc]
      have hm_u : Measurable (fun u_act => f (patchActiveExt S A u_act (spatialExtProj S A U))) :=
        f.measurable'.comp ((activeExtEquiv S A).symm.measurable.comp (measurable_id.prodMk measurable_const))
      exact integral_mono (Integrable.of_bound hm_u.aestronglyMeasurable M (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]; exact hM _)).norm (integrable_const M)
        fun u => by rw [Real.norm_eq_abs]; exact hM _
    have hn' : ‖g (spatialExtProj S A U)‖ ≤
        ∫ u_act, ‖f (patchActiveExt S A u_act (spatialExtProj S A U))‖ ∂(pinnedBlockHaar S A) := by
      simpa [g] using hn
    exact hn'.trans hle
  have hf_int : Integrable f (sliceHaar S) :=
    Integrable.of_bound f.measurable'.aestronglyMeasurable M (Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs]; exact hM U)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (spatialExtSigma_le S A) hf_int
    (fun s _ _ => hg_int.integrableOn) ?_ hg_lift_m.aestronglyMeasurable).symm
  intro s hs _
  have hs_all : MeasurableSet s := spatialExtSigma_le S A s hs
  rcases hs with ⟨B, hB, rfl⟩
  rw [← integral_indicator hs_all, ← integral_indicator hs_all]
  have hmp := (measurePreserving_activeExtEquiv S A).symm
  rw [← hmp.integral_comp' (g := (spatialExtProj S A ⁻¹' B).indicator (fun U => g (spatialExtProj S A U))),
    ← hmp.integral_comp' (g := (spatialExtProj S A ⁻¹' B).indicator f)]
  have hproj : ∀ q : (A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat),
      spatialExtProj S A ((activeExtEquiv S A).symm q) = q.2 := by
    intro q; funext e; unfold spatialExtProj
    change patchActiveExt S A q.1 q.2 e.1 = q.2 e
    rw [patchActiveExt_apply, dif_neg e.2]
  have hL_int : Integrable (fun q : (A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat) =>
      (spatialExtProj S A ⁻¹' B).indicator (fun U => g (spatialExtProj S A U)) ((activeExtEquiv S A).symm q))
      ((pinnedBlockHaar S A).prod (Measure.pi fun _ : {e : S.Edge // e ∉ A} => su2Haar)) :=
    hmp.integrable_comp_of_integrable (hg_int.indicator hs_all)
  have hR_int : Integrable (fun q : (A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat) =>
      (spatialExtProj S A ⁻¹' B).indicator f ((activeExtEquiv S A).symm q))
      ((pinnedBlockHaar S A).prod (Measure.pi fun _ : {e : S.Edge // e ∉ A} => su2Haar)) :=
    hmp.integrable_comp_of_integrable (hf_int.indicator hs_all)
  rw [integral_prod_symm _ hL_int, integral_prod_symm _ hR_int]
  refine integral_congr_ae (Eventually.of_forall fun u_ext => ?_)
  dsimp only
  by_cases hu : u_ext ∈ B
  · have h1 : (fun u_act => (spatialExtProj S A ⁻¹' B).indicator (fun U => g (spatialExtProj S A U))
        ((activeExtEquiv S A).symm (u_act, u_ext))) = fun _ => g u_ext := by
      funext u_act
      have hm : (activeExtEquiv S A).symm (u_act, u_ext) ∈ spatialExtProj S A ⁻¹' B := by
        change spatialExtProj S A ((activeExtEquiv S A).symm (u_act, u_ext)) ∈ B
        rw [hproj]; exact hu
      rw [Set.indicator_of_mem hm, hproj]
    have h2 : (fun u_act => (spatialExtProj S A ⁻¹' B).indicator f
        ((activeExtEquiv S A).symm (u_act, u_ext))) = fun u_act => f (patchActiveExt S A u_act u_ext) := by
      funext u_act
      have hm : (activeExtEquiv S A).symm (u_act, u_ext) ∈ spatialExtProj S A ⁻¹' B := by
        change spatialExtProj S A ((activeExtEquiv S A).symm (u_act, u_ext)) ∈ B
        rw [hproj]; exact hu
      rw [Set.indicator_of_mem hm]; rfl
    rw [h1, h2, integral_const, probReal_univ, one_smul]
  · have h1 : (fun u_act => (spatialExtProj S A ⁻¹' B).indicator (fun U => g (spatialExtProj S A U))
        ((activeExtEquiv S A).symm (u_act, u_ext))) = fun _ => 0 := by
      funext u_act
      have hm : (activeExtEquiv S A).symm (u_act, u_ext) ∉ spatialExtProj S A ⁻¹' B := by
        change spatialExtProj S A ((activeExtEquiv S A).symm (u_act, u_ext)) ∉ B
        rw [hproj]; exact hu
      exact Set.indicator_of_notMem hm _
    have h2 : (fun u_act => (spatialExtProj S A ⁻¹' B).indicator f
        ((activeExtEquiv S A).symm (u_act, u_ext))) = fun _ => 0 := by
      funext u_act
      have hm : (activeExtEquiv S A).symm (u_act, u_ext) ∉ spatialExtProj S A ⁻¹' B := by
        change spatialExtProj S A ((activeExtEquiv S A).symm (u_act, u_ext)) ∉ B
        rw [hproj]; exact hu
      exact Set.indicator_of_notMem hm _
    rw [h1, h2]

/-- Two-set product-Haar tensorization step: for any `A, B : Finset S.Edge`,
    `E_Haar[(f - E[f | (A ∪ B)ᶜ])²] ≤ E_Haar[(f - E[f | Aᶜ])²] + E_Haar[(f - E[f | Bᶜ])²]`. -/
lemma sliceHaar_union_condVar_le (A B : Finset S.Edge)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    ∫ U, (f U - (sliceHaar S)[f | spatialExtSigma S (A ∪ B)] U) ^ 2 ∂(sliceHaar S) ≤
      ∫ U, (f U - (sliceHaar S)[f | spatialExtSigma S A] U) ^ 2 ∂(sliceHaar S) +
      ∫ U, (f U - (sliceHaar S)[f | spatialExtSigma S B] U) ^ 2 ∂(sliceHaar S) := by
  have hmAB_le_A : spatialExtSigma S (A ∪ B) ≤ spatialExtSigma S A := by
    have hcomp : spatialExtProj S (A ∪ B) =
        (fun u : {e : S.Edge // e ∉ A} → SU2Mat => fun e : {e : S.Edge // e ∉ A ∪ B} =>
          u ⟨e.1, fun hA => e.2 (Finset.mem_union_left B hA)⟩) ∘ spatialExtProj S A := rfl
    unfold spatialExtSigma
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((measurable_pi_lambda _ fun e => measurable_pi_apply _).comap_le)
  have hf_lp : MemLp (f : SpatialConfig S → ℝ) 2 (sliceHaar S) := by
    obtain ⟨M, hM⟩ := f.bounded'
    exact MemLp.of_bound f.measurable'.aestronglyMeasurable M (Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs]; exact hM U)
  set fA : SpatialConfig S → ℝ := (sliceHaar S)[f | spatialExtSigma S A]
  set fB : SpatialConfig S → ℝ := (sliceHaar S)[f | spatialExtSigma S B]
  set fAB : SpatialConfig S → ℝ := (sliceHaar S)[f | spatialExtSigma S (A ∪ B)]
  have hfA_lp : MemLp fA 2 (sliceHaar S) := hf_lp.condExp one_le_two
  have hfB_lp : MemLp fB 2 (sliceHaar S) := hf_lp.condExp one_le_two
  have hfAB_lp : MemLp fAB 2 (sliceHaar S) := hf_lp.condExp one_le_two
  -- Step 1: Pythagoras along `spatialExtSigma (A ∪ B) ≤ spatialExtSigma A`:
  -- `∫ (f - fAB)² = ∫ (f - fA)² + ∫ (fA - fAB)²`.
  have hpyth : ∫ U, (f U - fAB U) ^ 2 ∂(sliceHaar S) =
      ∫ U, (f U - fA U) ^ 2 ∂(sliceHaar S) + ∫ U, (fA U - fAB U) ^ 2 ∂(sliceHaar S) := by
    have h1 := integral_sq_sub_eq_condVar_add (spatialExtSigma_le S A) hf_lp hfAB_lp
      (stronglyMeasurable_condExp.mono hmAB_le_A)
    rw [integral_condVar_eq_integral_sq_sub (spatialExtSigma_le S A)] at h1
    exact h1
  rw [hpyth]
  refine add_le_add le_rfl ?_
  -- Step 2: Product-Haar commutation `E[fB | Aᶜ] =ᵐ fAB`, so `fA - fAB =ᵐ E[f - fB | Aᶜ]`.
  -- By Jensen / `L²`-contraction of conditional expectation, `∫ (fA - fAB)² ≤ ∫ (f - fB)²`!
  have hcomm : (sliceHaar S)[fB | spatialExtSigma S A] =ᵐ[sliceHaar S] fAB := by
    -- Show `fB` and `fAB` have the same `spatialExtSigma S A`-conditional expectation by direct Fubini
    -- on `patchActiveExt S A` and `patchActiveExt S B`, or even simpler:
    -- `fA` is `Aᶜ`-measurable, and `E[fA | Bᶜ] =ᵐ fAB`!
    -- Wait: check `fAB =ᵐ E[fB | Aᶜ]` directly via `ae_eq_condExp_of_forall_setIntegral_eq`:
    -- For any `Aᶜ`-measurable set `s`, `∫_s fAB = ∫_s fB`? NO: `s` is `Aᶜ`-measurable, not `(A ∪ B)ᶜ`-measurable!
    -- Instead, prove `E[fB | Aᶜ] =ᵐ fAB` by proving `E[fB | Aᶜ]` is `(A ∪ B)ᶜ`-measurable AND agrees with `fAB`!
    have hfB_eq := condExp_sliceHaar_eq_integral_active_ae S B f
    have hfAB_eq := condExp_sliceHaar_eq_integral_active_ae S (A ∪ B) f
    -- Define the explicit `Bᶜ`-only function `gB U := ∫ uB, f (patchActiveExt S B uB (ext_B U))`
    -- and the `(A ∪ B)ᶜ`-only function `gAB U := ∫ uAB, f (patchActiveExt S (A ∪ B) uAB (ext_AB U))`.
    -- Integrating `gB` over `A` (with `Aᶜ` fixed) integrates over `A` and `B`, i.e. over `A ∪ B`, yielding `gAB`!
    let gB_bm : BoundedMeasurableObs (SpatialConfig S) :=
      { toFun := fun U => ∫ uB, f (patchActiveExt S B uB (spatialExtProj S B U)) ∂(pinnedBlockHaar S B)
        measurable' :=
          ((show StronglyMeasurable (Function.uncurry fun (uB : B → SU2Mat)
            (u_ext : {e : S.Edge // e ∉ B} → SU2Mat) => f (patchActiveExt S B uB u_ext)) from
            (f.measurable'.comp (activeExtEquiv S B).symm.measurable).stronglyMeasurable).integral_prod_left.measurable).comp
            (measurable_spatialExtProj S B)
        bounded' := by
          obtain ⟨M, hM⟩ := f.bounded'
          refine ⟨M, fun U => ?_⟩
          have hn := norm_integral_le_integral_norm
            (fun uB => f (patchActiveExt S B uB (spatialExtProj S B U))) (μ := pinnedBlockHaar S B)
          have hc : ∫ _ : B → SU2Mat, M ∂(pinnedBlockHaar S B) = M := by simp [integral_const, probReal_univ]
          have hm_u : Measurable (fun uB => f (patchActiveExt S B uB (spatialExtProj S B U))) :=
            f.measurable'.comp ((activeExtEquiv S B).symm.measurable.comp (measurable_id.prodMk measurable_const))
          have hle : ∫ uB, ‖f (patchActiveExt S B uB (spatialExtProj S B U))‖ ∂(pinnedBlockHaar S B) ≤ M := by
            rw [← hc]
            exact integral_mono (Integrable.of_bound hm_u.aestronglyMeasurable M (Eventually.of_forall fun u => by
              rw [Real.norm_eq_abs]; exact hM _)).norm (integrable_const M)
              fun u => by rw [Real.norm_eq_abs]; exact hM _
          exact le_trans (by simpa [Real.norm_eq_abs] using hn) hle }
    have hce_congr : (sliceHaar S)[fB | spatialExtSigma S A] =ᵐ[sliceHaar S]
        (sliceHaar S)[gB_bm | spatialExtSigma S A] :=
      condExp_congr_ae hfB_eq
    have hce_gB := condExp_sliceHaar_eq_integral_active_ae S A gB_bm
    refine hce_congr.trans (hce_gB.trans (EventuallyEq.trans ?_ hfAB_eq.symm))
    refine Eventually.of_forall fun U => ?_
    -- Pointwise Fubini on `A` and `B`:
    -- `∫ uA, ∫ uB, f(patch_B(uB, ext_B(patch_A(uA, ext_A U)))) = ∫ uAB, f(patch_{A∪B}(uAB, ext_{A∪B} U))`!
    -- Split `A` into `(A \ B) ∪ (A ∩ B)` and `A ∪ B` into `(A \ B) ∪ B`!
    have hdisj_AB : Disjoint (A \ B) B := Finset.sdiff_disjoint
    have hunion_AB : (A \ B) ∪ B = A ∪ B := Finset.sdiff_union_self_eq_union
    have hdisj_A : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
    have hunion_A : (A \ B) ∪ (A ∩ B) = A := Finset.sdiff_union_inter A B
    let eA : (↥((A \ B) ∪ (A ∩ B)) → SU2Mat) ≃ᵐ (↥(A \ B) → SU2Mat) × (↥(A ∩ B) → SU2Mat) :=
      (MeasurableEquiv.piFinsetUnion (fun _ : S.Edge => SU2Mat) hdisj_A).symm
    have hmpA : MeasurePreserving eA (pinnedBlockHaar S ((A \ B) ∪ (A ∩ B)))
        ((pinnedBlockHaar S (A \ B)).prod (pinnedBlockHaar S (A ∩ B))) :=
      (measurePreserving_piFinsetUnion hdisj_A (fun _ : S.Edge => su2Haar)).symm
    let eAB : (↥((A \ B) ∪ B) → SU2Mat) ≃ᵐ (↥(A \ B) → SU2Mat) × (B → SU2Mat) :=
      (MeasurableEquiv.piFinsetUnion (fun _ : S.Edge => SU2Mat) hdisj_AB).symm
    have hmpAB : MeasurePreserving eAB (pinnedBlockHaar S ((A \ B) ∪ B))
        ((pinnedBlockHaar S (A \ B)).prod (pinnedBlockHaar S B)) :=
      (measurePreserving_piFinsetUnion hdisj_AB (fun _ : S.Edge => su2Haar)).symm
    -- Step A: Notice `patch_B(uB, ext_B(patch_A(uA, ext_A U)))` does NOT depend on `uA|_{A ∩ B}`!
    -- Helper for `MeasurableEquiv.piFinsetUnion` evaluation on disjoint finsets:
    have hpi_left : ∀ {X Y : Finset S.Edge} (hd : Disjoint X Y)
        (q : (X → SU2Mat) × (Y → SU2Mat)) (e : S.Edge) (he : e ∈ X) (hU : e ∈ X ∪ Y),
        (MeasurableEquiv.piFinsetUnion (fun _ : S.Edge => SU2Mat) hd q) ⟨e, hU⟩ = q.1 ⟨e, he⟩ := by
      intro X Y hd q e he hU
      have hsym : (Equiv.Finset.union X Y hd).symm ⟨e, hU⟩ = Sum.inl ⟨e, he⟩ :=
        (Equiv.symm_apply_eq _).mpr (Subtype.ext rfl)
      simp [MeasurableEquiv.piFinsetUnion, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, hsym]
      rfl
    have hpi_right : ∀ {X Y : Finset S.Edge} (hd : Disjoint X Y)
        (q : (X → SU2Mat) × (Y → SU2Mat)) (e : S.Edge) (he : e ∈ Y) (hU : e ∈ X ∪ Y),
        (MeasurableEquiv.piFinsetUnion (fun _ : S.Edge => SU2Mat) hd q) ⟨e, hU⟩ = q.2 ⟨e, he⟩ := by
      intro X Y hd q e he hU
      have hsym : (Equiv.Finset.union X Y hd).symm ⟨e, hU⟩ = Sum.inr ⟨e, he⟩ :=
        (Equiv.symm_apply_eq _).mpr (Subtype.ext rfl)
      simp [MeasurableEquiv.piFinsetUnion, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, hsym]
      rfl
    -- Rewrite RHS using `hunion_AB` and `hmpAB`:
    have hRHS_eq : ∫ uAB, f (patchActiveExt S (A ∪ B) uAB (spatialExtProj S (A ∪ B) U))
          ∂(pinnedBlockHaar S (A ∪ B)) =
        ∫ uS : ↥(A \ B) → SU2Mat, ∫ uB : B → SU2Mat,
          f (fun e => if hB : e ∈ B then uB ⟨e, hB⟩
            else if hS : e ∈ A \ B then uS ⟨e, hS⟩ else U e)
          ∂(pinnedBlockHaar S B) ∂(pinnedBlockHaar S (A \ B)) := by
      have hcast : ∀ (X : Finset S.Edge) (hX : X = A ∪ B),
          ∫ u, f (patchActiveExt S X u (spatialExtProj S X U)) ∂(pinnedBlockHaar S X) =
          ∫ u, f (patchActiveExt S (A ∪ B) u (spatialExtProj S (A ∪ B) U)) ∂(pinnedBlockHaar S (A ∪ B)) := by
        intro X hX; subst hX; rfl
      rw [← hcast ((A \ B) ∪ B) hunion_AB,
        ← hmpAB.symm.integral_comp' (g := fun u =>
          f (patchActiveExt S ((A \ B) ∪ B) u (spatialExtProj S ((A \ B) ∪ B) U)))]
      have hpt : ∀ q : (↥(A \ B) → SU2Mat) × (B → SU2Mat),
          patchActiveExt S ((A \ B) ∪ B) (eAB.symm q) (spatialExtProj S ((A \ B) ∪ B) U) =
            fun e => if hB : e ∈ B then q.2 ⟨e, hB⟩
              else if hS : e ∈ A \ B then q.1 ⟨e, hS⟩ else U e := by
        intro q; funext e
        rw [patchActiveExt_apply]
        by_cases hB : e ∈ B
        · have hU : e ∈ (A \ B) ∪ B := Finset.mem_union_right _ hB
          simp only [dif_pos hU, dif_pos hB]
          exact hpi_right hdisj_AB q e hB hU
        · by_cases hS : e ∈ A \ B
          · have hU : e ∈ (A \ B) ∪ B := Finset.mem_union_left _ hS
            simp only [dif_pos hU, dif_neg hB, dif_pos hS]
            exact hpi_left hdisj_AB q e hS hU
          · have hU : e ∉ (A \ B) ∪ B := by
              intro hmem
              rcases Finset.mem_union.mp hmem with h1 | h2
              · exact hS h1
              · exact hB h2
            simp only [dif_neg hU, dif_neg hB, dif_neg hS]; rfl
      have hcongr : (fun q : (↥(A \ B) → SU2Mat) × (B → SU2Mat) =>
          f (patchActiveExt S ((A \ B) ∪ B) (eAB.symm q) (spatialExtProj S ((A \ B) ∪ B) U))) =
          fun q => f (fun e => if hB : e ∈ B then q.2 ⟨e, hB⟩
            else if hS : e ∈ A \ B then q.1 ⟨e, hS⟩ else U e) := by
        funext q; rw [hpt q]
      change ∫ q, f (patchActiveExt S ((A \ B) ∪ B) (eAB.symm q) (spatialExtProj S ((A \ B) ∪ B) U)) ∂_ = _
      rw [hcongr]
      obtain ⟨M, hM⟩ := f.bounded'
      have hint_prod : Integrable (fun q : (↥(A \ B) → SU2Mat) × (B → SU2Mat) =>
          f (fun e => if hB : e ∈ B then q.2 ⟨e, hB⟩
            else if hS : e ∈ A \ B then q.1 ⟨e, hS⟩ else U e))
          ((pinnedBlockHaar S (A \ B)).prod (pinnedBlockHaar S B)) := by
        rw [← hcongr]
        have hm : Measurable (fun q : (↥(A \ B) → SU2Mat) × (B → SU2Mat) =>
            f (patchActiveExt S ((A \ B) ∪ B) (eAB.symm q) (spatialExtProj S ((A \ B) ∪ B) U))) := by
          have h1 : Measurable (fun u : ↥((A \ B) ∪ B) → SU2Mat =>
              patchActiveExt S ((A \ B) ∪ B) u (spatialExtProj S ((A \ B) ∪ B) U)) :=
            (activeExtEquiv S ((A \ B) ∪ B)).symm.measurable.comp (measurable_id.prodMk measurable_const)
          exact (f.measurable'.comp h1).comp eAB.symm.measurable
        exact Integrable.of_bound hm.aestronglyMeasurable M (Eventually.of_forall fun _ => by
          rw [Real.norm_eq_abs]; exact hM _)
      exact integral_prod _ hint_prod
    -- Rewrite LHS using `hunion_A` and `hmpA` (integrating out the unused `A ∩ B` coordinate = `1`!):
    have hLHS_eq : ∫ uA, gB_bm (patchActiveExt S A uA (spatialExtProj S A U)) ∂(pinnedBlockHaar S A) =
        ∫ uS : ↥(A \ B) → SU2Mat, ∫ uB : B → SU2Mat,
          f (fun e => if hB : e ∈ B then uB ⟨e, hB⟩
            else if hS : e ∈ A \ B then uS ⟨e, hS⟩ else U e)
          ∂(pinnedBlockHaar S B) ∂(pinnedBlockHaar S (A \ B)) := by
      have hcast : ∀ (X : Finset S.Edge) (hX : X = A),
          ∫ u, gB_bm (patchActiveExt S X u (spatialExtProj S X U)) ∂(pinnedBlockHaar S X) =
          ∫ u, gB_bm (patchActiveExt S A u (spatialExtProj S A U)) ∂(pinnedBlockHaar S A) := by
        intro X hX; subst hX; rfl
      rw [← hcast ((A \ B) ∪ (A ∩ B)) hunion_A,
        ← hmpA.symm.integral_comp' (g := fun u =>
          gB_bm (patchActiveExt S ((A \ B) ∪ (A ∩ B)) u (spatialExtProj S ((A \ B) ∪ (A ∩ B)) U)))]
      have hpt : ∀ q : (↥(A \ B) → SU2Mat) × (↥(A ∩ B) → SU2Mat),
          gB_bm (patchActiveExt S ((A \ B) ∪ (A ∩ B)) (eA.symm q)
            (spatialExtProj S ((A \ B) ∪ (A ∩ B)) U)) =
          ∫ uB : B → SU2Mat,
            f (fun e => if hB : e ∈ B then uB ⟨e, hB⟩
              else if hS : e ∈ A \ B then q.1 ⟨e, hS⟩ else U e)
            ∂(pinnedBlockHaar S B) := by
        intro q
        dsimp only [gB_bm]
        refine integral_congr_ae (Eventually.of_forall fun uB => ?_)
        dsimp only
        congr 1; funext e
        rw [patchActiveExt_apply]
        by_cases hB : e ∈ B
        · simp only [dif_pos hB]
        · simp only [dif_neg hB]
          unfold spatialExtProj
          rw [patchActiveExt_apply]
          by_cases hS : e ∈ A \ B
          · have hU : e ∈ (A \ B) ∪ (A ∩ B) := Finset.mem_union_left _ hS
            simp only [dif_pos hU, dif_pos hS]
            exact hpi_left hdisj_A q e hS hU
          · have hU : e ∉ (A \ B) ∪ (A ∩ B) := by
              intro hmem
              rw [hunion_A] at hmem
              exact hS (Finset.mem_sdiff.mpr ⟨hmem, hB⟩)
            simp only [dif_neg hU, dif_neg hS]
      obtain ⟨M, hM⟩ := gB_bm.bounded'
      have hint_A : Integrable (fun q : (↥(A \ B) → SU2Mat) × (↥(A ∩ B) → SU2Mat) =>
          gB_bm (patchActiveExt S ((A \ B) ∪ (A ∩ B)) (eA.symm q)
            (spatialExtProj S ((A \ B) ∪ (A ∩ B)) U)))
          ((pinnedBlockHaar S (A \ B)).prod (pinnedBlockHaar S (A ∩ B))) := by
        have hm : Measurable (fun q : (↥(A \ B) → SU2Mat) × (↥(A ∩ B) → SU2Mat) =>
            gB_bm (patchActiveExt S ((A \ B) ∪ (A ∩ B)) (eA.symm q)
              (spatialExtProj S ((A \ B) ∪ (A ∩ B)) U))) := by
          have h1 : Measurable (fun u : ↥((A \ B) ∪ (A ∩ B)) → SU2Mat =>
              patchActiveExt S ((A \ B) ∪ (A ∩ B)) u (spatialExtProj S ((A \ B) ∪ (A ∩ B)) U)) :=
            (activeExtEquiv S ((A \ B) ∪ (A ∩ B))).symm.measurable.comp (measurable_id.prodMk measurable_const)
          exact (gB_bm.measurable'.comp h1).comp eA.symm.measurable
        exact Integrable.of_bound hm.aestronglyMeasurable M (Eventually.of_forall fun _ => by
          rw [Real.norm_eq_abs]; exact hM _)
      change ∫ q, gB_bm (patchActiveExt S ((A \ B) ∪ (A ∩ B)) (eA.symm q)
          (spatialExtProj S ((A \ B) ∪ (A ∩ B)) U)) ∂_ = _
      rw [integral_prod _ hint_A]
      refine integral_congr_ae (Eventually.of_forall fun uS => ?_)
      simp_rw [hpt]
      rw [integral_const, probReal_univ, one_smul]
    exact hLHS_eq.trans hRHS_eq.symm
  -- Now `fA - fAB =ᵐ E[f - fB | Aᶜ]`, and `L²`-contraction of conditional expectation gives
  -- `∫ (fA - fAB)² ≤ ∫ (f - fB)²`!
  have hdiff_ce : (sliceHaar S)[fun U => f U - fB U | spatialExtSigma S A] =ᵐ[sliceHaar S]
      fun U => fA U - fAB U := by
    have hsub := condExp_sub (hf_lp.integrable one_le_two) (hfB_lp.integrable one_le_two)
      (spatialExtSigma S A)
    exact hsub.trans (Eventually.mono hcomm fun U hU => by simp [fA, hU])
  have hcongr_sq : ∫ U, (fA U - fAB U) ^ 2 ∂(sliceHaar S) =
      ∫ U, ((sliceHaar S)[fun U => f U - fB U | spatialExtSigma S A] U) ^ 2 ∂(sliceHaar S) := by
    refine integral_congr_ae ?_
    filter_upwards [hdiff_ce] with U hU; rw [hU]
  rw [hcongr_sq]
  -- `∫ (E[h | m])² ≤ ∫ h²` via `0 ≤ ∫ (h - E[h | m])² = ∫ h² - ∫ (E[h | m])²`.
  have hh_lp : MemLp (fun U => f U - fB U) 2 (sliceHaar S) := hf_lp.sub hfB_lp
  have hce_h_lp : MemLp ((sliceHaar S)[fun U => f U - fB U | spatialExtSigma S A]) 2 (sliceHaar S) :=
    hh_lp.condExp one_le_two
  have hproj := integral_sq_sub_eq_condVar_add (spatialExtSigma_le S A) hh_lp (memLp_const 0)
    stronglyMeasurable_const
  have hnn : 0 ≤ ∫ U, Var[fun U => f U - fB U; sliceHaar S | spatialExtSigma S A] U ∂(sliceHaar S) :=
    integral_nonneg_of_ae (condExp_nonneg (Eventually.of_forall fun _ => sq_nonneg _))
  have hsimp : ∫ U, (f U - fB U - 0) ^ 2 ∂(sliceHaar S) = ∫ U, (f U - fB U) ^ 2 ∂(sliceHaar S) := by
    congr 1; funext U; ring
  have hsimp2 : ∫ U, ((sliceHaar S)[fun U => f U - fB U | spatialExtSigma S A] U - 0) ^ 2 ∂(sliceHaar S) =
      ∫ U, ((sliceHaar S)[fun U => f U - fB U | spatialExtSigma S A] U) ^ 2 ∂(sliceHaar S) := by
    congr 1; funext U; ring
  rw [hsimp, hsimp2] at hproj
  linarith

/-- **Exact finite-cover tensorization on `sliceHaar S`:**
    For any finite family `A : ι → Finset S.Edge` covering `Finset.univ`,
    `l2Var (sliceHaar S) f ≤ ∑ i, ∫ U, (f U - (sliceHaar S)[f | spatialExtSigma S (A i)] U)² ∂(sliceHaar S)`. -/
theorem sliceHaar_var_le_sum_extCondVar_of_cover {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Finset S.Edge) (hcov : Finset.univ.biUnion A = Finset.univ)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    l2Var (sliceHaar S) f ≤
      ∑ i : ι, ∫ U, (f U - (sliceHaar S)[f | spatialExtSigma S (A i)] U) ^ 2 ∂(sliceHaar S) := by
  have hind : ∀ T : Finset ι,
      ∫ U, (f U - (sliceHaar S)[f | spatialExtSigma S (T.biUnion A)] U) ^ 2 ∂(sliceHaar S) ≤
        ∑ i ∈ T, ∫ U, (f U - (sliceHaar S)[f | spatialExtSigma S (A i)] U) ^ 2 ∂(sliceHaar S) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.biUnion_empty, Finset.sum_empty]
      -- `spatialExtSigma S ∅ = ⊤`, so `E[f | ⊤] =ᵐ f` and the integral is `0`.
      have htop : spatialExtSigma S ∅ = (inferInstance : MeasurableSpace (SpatialConfig S)) := by
        refine le_antisymm (spatialExtSigma_le S ∅) ?_
        have hinv : (id : SpatialConfig S → SpatialConfig S) =
            (fun u : {e : S.Edge // e ∉ (∅ : Finset S.Edge)} → SU2Mat =>
              fun e => u ⟨e, Finset.notMem_empty e⟩) ∘ spatialExtProj S ∅ := rfl
        have hle : MeasurableSpace.comap (id : SpatialConfig S → SpatialConfig S) inferInstance ≤
            spatialExtSigma S ∅ := by
          unfold spatialExtSigma
          rw [hinv, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono
            ((measurable_pi_lambda _ fun e => measurable_pi_apply _).comap_le)
        simpa [MeasurableSpace.comap_id] using hle
      have hf_int_h : Integrable (f : SpatialConfig S → ℝ) (sliceHaar S) := by
        obtain ⟨M, hM⟩ := f.bounded'
        exact Integrable.of_bound f.measurable'.aestronglyMeasurable M (Eventually.of_forall fun U => by
          rw [Real.norm_eq_abs]; exact hM U)
      have hce_top : (sliceHaar S)[(f : SpatialConfig S → ℝ) | spatialExtSigma S ∅] = f := by
        rw [htop]
        exact condExp_of_stronglyMeasurable le_rfl f.measurable'.stronglyMeasurable hf_int_h
      rw [hce_top]
      have hz : (fun U => (f U - f U) ^ 2) = fun _ => 0 := by funext U; ring
      rw [hz, integral_zero]
    | @insert a T ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (sliceHaar_union_condVar_le S (A a) (T.biUnion A) f).trans (add_le_add le_rfl ih)
  have hmain := hind Finset.univ
  rw [hcov] at hmain
  -- Show `∫ (f - E[f | spatialExtSigma S univ])² = l2Var (sliceHaar S) f` (since `spatialExtSigma S univ = ⊥`!).
  have hbot : spatialExtSigma S Finset.univ = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro s hs
    rcases hs with ⟨B, _, rfl⟩
    by_cases hne : (spatialExtProj S Finset.univ ⁻¹' B).Nonempty
    · rcases hne with ⟨U0, hU0⟩
      have heq : spatialExtProj S Finset.univ ⁻¹' B = Set.univ := by
        ext U; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        have hproj_eq : spatialExtProj S Finset.univ U = spatialExtProj S Finset.univ U0 := by
          funext ⟨e, he⟩; exact absurd (Finset.mem_univ e) he
        rwa [hproj_eq]
      rw [heq]; exact @MeasurableSet.univ _ ⊥
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact @MeasurableSet.empty _ ⊥
  have hce_bot : (sliceHaar S)[(f : SpatialConfig S → ℝ) | spatialExtSigma S Finset.univ] =
      fun _ => l2Mean (sliceHaar S) f := by
    rw [hbot, condExp_bot' (μ := sliceHaar S) (f := (f : SpatialConfig S → ℝ))]
    funext _; simp [l2Mean, probReal_univ]
  rw [hce_bot] at hmain
  exact hmain

/-- **Holley–Stroock ratio comparison for finite-cover approximate tensorization:**
    If `μ = ν.withDensity (ofReal (W / Z))` (`IsProbabilityMeasure μ`, `IsProbabilityMeasure ν`)
    with `0 < W_min ≤ W U ≤ W_max` everywhere, and `ν` satisfies
    `l2Var ν f ≤ ∑ i, ∫ (f - ν[f | m i])² dν`, then
    `l2Var μ f ≤ (W_max / W_min) * ∑ i, ∫ (f - μ[f | m i])² dμ`
    (the partition function `Z` cancels identically!). -/
theorem l2Var_le_ratio_mul_sum_condVar_of_density_sandwich
    {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {W : Ω → ℝ} {Z W_min W_max : ℝ}
    (hW_m : Measurable W) (hW_min_pos : 0 < W_min) (hZ_pos : 0 < Z)
    (hW_lo : ∀ ω, W_min ≤ W ω) (hW_hi : ∀ ω, W ω ≤ W_max)
    (hZ_eq : ∫ ω, W ω ∂ν = Z)
    (m : ι → MeasurableSpace Ω) (hm : ∀ i, m i ≤ (inferInstance : MeasurableSpace Ω))
    (f : BoundedMeasurableObs Ω)
    (hν_tens : l2Var ν f ≤ ∑ i : ι, ∫ ω, (f ω - ν[f | m i] ω) ^ 2 ∂ν) :
    let μ := ν.withDensity (fun ω => ENNReal.ofReal (W ω / Z))
    l2Var μ f ≤ (W_max / W_min) *
      ∑ i : ι, ∫ ω, (f ω - μ[f | m i] ω) ^ 2 ∂μ := by
  set μ : Measure Ω := ν.withDensity (fun ω => ENNReal.ofReal (W ω / Z))
  have hW_pos : ∀ ω, 0 < W ω := fun ω => lt_of_lt_of_le hW_min_pos (hW_lo ω)
  have hW_max_pos : 0 < W_max := by
    have hne : Nonempty Ω := by
      by_contra h; rw [not_nonempty_iff] at h
      exact zero_ne_one ((by simp [Set.eq_empty_of_isEmpty (Set.univ : Set Ω)] : ν Set.univ = 0).symm.trans measure_univ)
    rcases hne with ⟨ω0⟩
    exact lt_of_lt_of_le (hW_pos ω0) (hW_hi ω0)
  have hW_int : Integrable W ν :=
    Integrable.of_bound hW_m.aestronglyMeasurable W_max (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (hW_pos ω)]; exact hW_hi ω)
  haveI : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hnn : 0 ≤ᵐ[ν] fun ω => W ω / Z := Eventually.of_forall fun ω => div_nonneg (hW_pos ω).le hZ_pos.le
    rw [← ofReal_integral_eq_lintegral_ofReal (hW_int.div_const Z) hnn,
      integral_div, hZ_eq, div_self hZ_pos.ne', ENNReal.ofReal_one]
  have hμ_int : ∀ g : Ω → ℝ, ∫ ω, g ω ∂μ = ∫ ω, (W ω / Z) * g ω ∂ν := by
    intro g
    have hEq : μ = ν.withDensity (fun ω => ((Real.toNNReal (W ω / Z) : ℝ≥0) : ℝ≥0∞)) := rfl
    rw [hEq, integral_withDensity_eq_integral_smul (hW_m.div_const Z).real_toNNReal]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg (hW_pos ω).le hZ_pos.le)]
  obtain ⟨M, hM⟩ := f.bounded'
  have hf_lp_ν : MemLp (f : Ω → ℝ) 2 ν :=
    MemLp.of_bound f.measurable'.aestronglyMeasurable M (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hM ω)
  have hf_lp_μ : MemLp (f : Ω → ℝ) 2 μ :=
    MemLp.of_bound f.measurable'.aestronglyMeasurable M (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hM ω)
  -- Step 1: `l2Var μ f ≤ (W_max / Z) * l2Var ν f`.
  have hstep1 : l2Var μ f ≤ (W_max / Z) * l2Var ν f := by
    have hopt : l2Var μ f ≤ ∫ ω, (f ω - l2Mean ν f) ^ 2 ∂μ := by
      have hexp : ∀ ω, (f ω - l2Mean ν f) ^ 2 =
          (f ω - l2Mean μ f) ^ 2 + 2 * (l2Mean μ f - l2Mean ν f) * (f ω - l2Mean μ f) +
            (l2Mean μ f - l2Mean ν f) ^ 2 := fun ω => by ring
      have h1 : Integrable (fun ω => (f ω - l2Mean μ f) ^ 2) μ := by
        have h : Integrable (fun ω => (f ω - l2Mean μ f) * (f ω - l2Mean μ f)) μ :=
          (memLp_sub_const μ hf_lp_μ (l2Mean μ f)).integrable_mul (memLp_sub_const μ hf_lp_μ (l2Mean μ f))
        simpa [sq] using h
      have h2 : Integrable (fun ω => 2 * (l2Mean μ f - l2Mean ν f) * (f ω - l2Mean μ f)) μ :=
        ((memLp_sub_const μ hf_lp_μ (l2Mean μ f)).integrable one_le_two).const_mul _
      have h12 : Integrable (fun ω => (f ω - l2Mean μ f) ^ 2 +
          2 * (l2Mean μ f - l2Mean ν f) * (f ω - l2Mean μ f)) μ := h1.add h2
      have hzero : ∫ ω, (f ω - l2Mean μ f) ∂μ = 0 := by
        rw [integral_sub (hf_lp_μ.integrable one_le_two) (integrable_const _),
          integral_const, probReal_univ, one_smul]
        exact sub_self _
      have heq : ∫ ω, (f ω - l2Mean ν f) ^ 2 ∂μ =
          l2Var μ f + (l2Mean μ f - l2Mean ν f) ^ 2 := by
        simp_rw [hexp]
        rw [integral_add h12 (integrable_const _), integral_add h1 h2,
          integral_const_mul, hzero, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
        rfl
      linarith [sq_nonneg (l2Mean μ f - l2Mean ν f)]
    refine hopt.trans ?_
    rw [hμ_int]
    change ∫ ω, (W ω / Z) * (f ω - l2Mean ν f) ^ 2 ∂ν ≤
      (W_max / Z) * ∫ ω, (f ω - l2Mean ν f) ^ 2 ∂ν
    rw [← integral_const_mul]
    have hsq_int : Integrable (fun ω => (f ω - l2Mean ν f) ^ 2) ν := by
      have h : Integrable (fun ω => (f ω - l2Mean ν f) * (f ω - l2Mean ν f)) ν :=
        (memLp_sub_const ν hf_lp_ν (l2Mean ν f)).integrable_mul (memLp_sub_const ν hf_lp_ν (l2Mean ν f))
      simpa [sq] using h
    have hWsq_int : Integrable (fun ω => (W ω / Z) * (f ω - l2Mean ν f) ^ 2) ν := by
      have hm_sq : AEStronglyMeasurable (fun ω => (W ω / Z) * (f ω - l2Mean ν f) ^ 2) ν :=
        (hW_m.div_const Z).aestronglyMeasurable.mul hsq_int.aestronglyMeasurable
      refine (hsq_int.const_mul (W_max / Z)).mono' hm_sq (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (hW_pos ω).le hZ_pos.le) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hW_hi ω) hZ_pos.le) (sq_nonneg _)
    exact integral_mono hWsq_int (hsq_int.const_mul (W_max / Z)) fun ω =>
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hW_hi ω) hZ_pos.le) (sq_nonneg _)
  -- Step 2: For every `i : ι`, `∫ (f - ν[f | m i])² dν ≤ (Z / W_min) * ∫ (f - μ[f | m i])² dμ`.
  have hstep2 : ∀ i : ι,
      ∫ ω, (f ω - ν[f | m i] ω) ^ 2 ∂ν ≤ (Z / W_min) * ∫ ω, (f ω - μ[f | m i] ω) ^ 2 ∂μ := by
    intro i
    -- `μ[f | m i]` is `m i`-measurable and in `L²(μ)`, hence also in `L²(ν)` (since `W_min / Z ≤ dμ/dν`)!
    have hce_lp_μ : MemLp (μ[f | m i]) 2 μ := hf_lp_μ.condExp one_le_two
    have hce_lp_ν : MemLp (μ[f | m i]) 2 ν := by
      have hsq_μ : Integrable (fun ω => (μ[f | m i] ω) ^ 2) μ := by
        have h : Integrable (fun ω => μ[f | m i] ω * μ[f | m i] ω) μ := hce_lp_μ.integrable_mul hce_lp_μ
        simpa [sq] using h
      have hsq_μ' : Integrable (fun ω => (μ[f | m i] ω) ^ 2)
          (ν.withDensity (fun ω => ((Real.toNNReal (W ω / Z) : ℝ≥0) : ℝ≥0∞))) := hsq_μ
      have hWsq_ν : Integrable (fun ω => (W ω / Z) * (μ[f | m i] ω) ^ 2) ν := by
        have h1 := (integrable_withDensity_iff_integrable_smul₀ (hW_m.div_const Z).real_toNNReal.aemeasurable).mp hsq_μ'
        refine h1.congr (Eventually.of_forall fun ω => ?_)
        simp [NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg (hW_pos ω).le hZ_pos.le)]
      have hsq_ν : Integrable (fun ω => (μ[f | m i] ω) ^ 2) ν := by
        refine (hWsq_ν.const_mul (Z / W_min)).mono'
          ((stronglyMeasurable_condExp.mono (hm i)).pow 2).aestronglyMeasurable
          (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : 1 ≤ (Z / W_min) * (W ω / Z) := by
          have : (Z / W_min) * (W ω / Z) = W ω / W_min := by field_simp [hZ_pos.ne', hW_min_pos.ne']
          rw [this, one_le_div hW_min_pos]
          exact hW_lo ω
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (μ[f | m i] ω))
        simpa [mul_assoc] using h2
      exact (memLp_two_iff_integrable_sq (stronglyMeasurable_condExp.mono (hm i)).aestronglyMeasurable).mpr hsq_ν
    -- By `L²`-projection optimality under `ν`: `∫ (f - ν[f | m i])² dν ≤ ∫ (f - μ[f | m i])² dν`.
    have hopt_i : ∫ ω, (f ω - ν[f | m i] ω) ^ 2 ∂ν ≤ ∫ ω, (f ω - μ[f | m i] ω) ^ 2 ∂ν := by
      have hpy := integral_sq_sub_eq_condVar_add (hm i) hf_lp_ν hce_lp_ν stronglyMeasurable_condExp
      rw [integral_condVar_eq_integral_sq_sub (hm i)] at hpy
      have hnn : 0 ≤ ∫ ω, (ν[f | m i] ω - μ[f | m i] ω) ^ 2 ∂ν :=
        integral_nonneg fun _ => sq_nonneg _
      linarith
    refine hopt_i.trans ?_
    rw [hμ_int, ← integral_const_mul]
    have hdiff_sq_ν : Integrable (fun ω => (f ω - μ[f | m i] ω) ^ 2) ν := by
      have h : Integrable (fun ω => (f ω - μ[f | m i] ω) * (f ω - μ[f | m i] ω)) ν :=
        (hf_lp_ν.sub hce_lp_ν).integrable_mul (hf_lp_ν.sub hce_lp_ν)
      simpa [sq] using h
    have hdiff_sq_μ : Integrable (fun ω => (f ω - μ[f | m i] ω) ^ 2) μ := by
      have h : Integrable (fun ω => (f ω - μ[f | m i] ω) * (f ω - μ[f | m i] ω)) μ :=
        (hf_lp_μ.sub hce_lp_μ).integrable_mul (hf_lp_μ.sub hce_lp_μ)
      simpa [sq] using h
    have hdiff_sq_μ' : Integrable (fun ω => (f ω - μ[f | m i] ω) ^ 2)
        (ν.withDensity (fun ω => ((Real.toNNReal (W ω / Z) : ℝ≥0) : ℝ≥0∞))) := hdiff_sq_μ
    have hWdiff_ν : Integrable (fun ω => (W ω / Z) * (f ω - μ[f | m i] ω) ^ 2) ν := by
      have h1 := (integrable_withDensity_iff_integrable_smul₀ (hW_m.div_const Z).real_toNNReal.aemeasurable).mp hdiff_sq_μ'
      refine h1.congr (Eventually.of_forall fun ω => ?_)
      simp [NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg (hW_pos ω).le hZ_pos.le)]
    refine integral_mono hdiff_sq_ν (hWdiff_ν.const_mul (Z / W_min)) fun ω => ?_
    have h1 : 1 ≤ (Z / W_min) * (W ω / Z) := by
      have : (Z / W_min) * (W ω / Z) = W ω / W_min := by field_simp [hZ_pos.ne', hW_min_pos.ne']
      rw [this, one_le_div hW_min_pos]
      exact hW_lo ω
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (f ω - μ[f | m i] ω))
    simpa [mul_assoc] using h2
  -- Combine Step 1, `hν_tens`, and Step 2 (canceling `Z` identically!).
  have hsum : ∑ i : ι, ∫ ω, (f ω - ν[f | m i] ω) ^ 2 ∂ν ≤
      (Z / W_min) * ∑ i : ι, ∫ ω, (f ω - μ[f | m i] ω) ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hstep2 i
  have hcomb : l2Var μ f ≤ (W_max / Z) * ((Z / W_min) *
      ∑ i : ι, ∫ ω, (f ω - μ[f | m i] ω) ^ 2 ∂μ) :=
    hstep1.trans (mul_le_mul_of_nonneg_left (hν_tens.trans hsum) (div_nonneg hW_max_pos.le hZ_pos.le))
  have hcancel : (W_max / Z) * (Z / W_min) = W_max / W_min := by field_simp [hZ_pos.ne', hW_min_pos.ne']
  calc l2Var μ f
      ≤ (W_max / Z) * ((Z / W_min) * ∑ i : ι, ∫ ω, (f ω - μ[f | m i] ω) ^ 2 ∂μ) := hcomb
    _ = ((W_max / Z) * (Z / W_min)) * ∑ i : ι, ∫ ω, (f ω - μ[f | m i] ω) ^ 2 ∂μ := by ring
    _ = (W_max / W_min) * ∑ i : ι, ∫ ω, (f ω - μ[f | m i] ω) ^ 2 ∂μ := by rw [hcancel]

end ProductHaarTensorization

-- ============================================================================
-- Section 4: First Actual-Wilson Finite-Scale Spatial Lower Comparator Baseline
-- ============================================================================

section ActualWilsonFiniteScaleBaseline

/-- Exact two-sided bound on `pinnedCentralSliceWeight S β U_prev U_next U0` for any `SpatialSlice S`:
    `exp(-|β| (|Plaq| + 2 |Edge|)) ≤ W_pin ≤ exp(|β| (|Plaq| + 2 |Edge|))`. -/
theorem pinnedCentralSliceWeight_sandwich (S : SpatialSlice) (β : ℝ)
    (U_prev U_next U0 : SpatialConfig S) :
    Real.exp (-|β| * ((Fintype.card S.Plaq : ℝ) + 2 * (Fintype.card S.Edge : ℝ))) ≤
      pinnedCentralSliceWeight S β U_prev U_next U0 ∧
    pinnedCentralSliceWeight S β U_prev U_next U0 ≤
      Real.exp (|β| * ((Fintype.card S.Plaq : ℝ) + 2 * (Fintype.card S.Edge : ℝ))) := by
  have hact : |spatialWilsonAction S U0| ≤ (Fintype.card S.Plaq : ℝ) := by
    unfold spatialWilsonAction
    calc |∑ p : S.Plaq, halfReTr (plaqHolonomy S U0 p)|
        ≤ ∑ p : S.Plaq, |halfReTr (plaqHolonomy S U0 p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : S.Plaq, (1 : ℝ) := Finset.sum_le_sum fun p _ => abs_le.mpr (halfReTr_mem_Icc _)
      _ = (Fintype.card S.Plaq : ℝ) := by simp
  have hkin1 : |interSliceKinetic S U_prev U0| ≤ (Fintype.card S.Edge : ℝ) := by
    unfold interSliceKinetic
    calc |∑ e : S.Edge, halfReTr (U_prev e * (U0 e)⁻¹)|
        ≤ ∑ e : S.Edge, |halfReTr (U_prev e * (U0 e)⁻¹)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : S.Edge, (1 : ℝ) := Finset.sum_le_sum fun e _ => abs_le.mpr (halfReTr_mem_Icc _)
      _ = (Fintype.card S.Edge : ℝ) := by simp
  have hkin2 : |interSliceKinetic S U0 U_next| ≤ (Fintype.card S.Edge : ℝ) := by
    unfold interSliceKinetic
    calc |∑ e : S.Edge, halfReTr (U0 e * (U_next e)⁻¹)|
        ≤ ∑ e : S.Edge, |halfReTr (U0 e * (U_next e)⁻¹)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : S.Edge, (1 : ℝ) := Finset.sum_le_sum fun e _ => abs_le.mpr (halfReTr_mem_Icc _)
      _ = (Fintype.card S.Edge : ℝ) := by simp
  have hexp_abs : |β * spatialWilsonAction S U0 + β * interSliceKinetic S U_prev U0 +
      β * interSliceKinetic S U0 U_next| ≤
      |β| * ((Fintype.card S.Plaq : ℝ) + 2 * (Fintype.card S.Edge : ℝ)) := by
    calc |β * spatialWilsonAction S U0 + β * interSliceKinetic S U_prev U0 +
            β * interSliceKinetic S U0 U_next|
        ≤ |β * spatialWilsonAction S U0 + β * interSliceKinetic S U_prev U0| +
            |β * interSliceKinetic S U0 U_next| := abs_add_le _ _
      _ ≤ (|β * spatialWilsonAction S U0| + |β * interSliceKinetic S U_prev U0|) +
            |β * interSliceKinetic S U0 U_next| := add_le_add (abs_add_le _ _) le_rfl
      _ = |β| * |spatialWilsonAction S U0| + |β| * |interSliceKinetic S U_prev U0| +
            |β| * |interSliceKinetic S U0 U_next| := by simp [abs_mul]
      _ ≤ |β| * (Fintype.card S.Plaq : ℝ) + |β| * (Fintype.card S.Edge : ℝ) +
            |β| * (Fintype.card S.Edge : ℝ) := by
          gcongr
      _ = |β| * ((Fintype.card S.Plaq : ℝ) + 2 * (Fintype.card S.Edge : ℝ)) := by ring
  rcases abs_le.mp hexp_abs with ⟨hlo, hhi⟩
  unfold pinnedCentralSliceWeight
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr hhi⟩

/-- Exact two-sided bound on `spatialTorus3D L`: `exp(-9 |β| L³) ≤ W_pin ≤ exp(9 |β| L³)`. -/
theorem pinnedCentralSliceWeight_sandwich_torus (L : ℕ) [NeZero L] (β : ℝ)
    (U_prev U_next U0 : SpatialConfig (spatialTorus3D L)) :
    Real.exp (-9 * |β| * (L : ℝ) ^ 3) ≤
      pinnedCentralSliceWeight (spatialTorus3D L) β U_prev U_next U0 ∧
    pinnedCentralSliceWeight (spatialTorus3D L) β U_prev U_next U0 ≤
      Real.exp (9 * |β| * (L : ℝ) ^ 3) := by
  have h := pinnedCentralSliceWeight_sandwich (spatialTorus3D L) β U_prev U_next U0
  have hP : (Fintype.card (spatialTorus3D L).Plaq : ℝ) = 3 * (L : ℝ) ^ 3 := by
    change (Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) : ℝ) = 3 * (L : ℝ) ^ 3
    simp [Fintype.card_prod]; ring
  have hE : (Fintype.card (spatialTorus3D L).Edge : ℝ) = 3 * (L : ℝ) ^ 3 := by
    change (Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) : ℝ) = 3 * (L : ℝ) ^ 3
    simp [Fintype.card_prod]; ring
  rw [hP, hE] at h
  have h1 : -|β| * (3 * (L : ℝ) ^ 3 + 2 * (3 * (L : ℝ) ^ 3)) = -9 * |β| * (L : ℝ) ^ 3 := by ring
  have h2 : |β| * (3 * (L : ℝ) ^ 3 + 2 * (3 * (L : ℝ) ^ 3)) = 9 * |β| * (L : ℝ) ^ 3 := by ring
  rwa [h1, h2] at h

/-- **First actual-Wilson finite-scale baseline on the pinned two-neighbor law:**
    For `B ≥ 2, m ≥ 1, L = 2 * m * B`, every `β : ℝ`, every `(U_prev, U_next)`, and every
    bounded measurable `f`:
    `((1 / 8 : ℝ) * Real.exp (-18 * |β| * (L : ℝ) ^ 3)) * l2Var (twoNeighborPinnedMeasure ...) f ≤ pinnedEightShiftCondVar L β B m U_prev U_next f`. -/
theorem pinnedEightShiftCondVar_ge_finiteScale
    {L B m : ℕ} [NeZero L] (β : ℝ)
    (hB : 2 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B)
    (U_prev U_next : SpatialConfig (spatialTorus3D L))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    ((1 / 8 : ℝ) * Real.exp (-18 * |β| * (L : ℝ) ^ 3)) *
        l2Var (twoNeighborPinnedMeasure (spatialTorus3D L) β U_prev U_next) f ≤
      pinnedEightShiftCondVar L β B m U_prev U_next f := by
  have hcov := activeBlockEdges_biUnion_eq_univ hB hm hL
  have hhaar := sliceHaar_var_le_sum_extCondVar_of_cover (spatialTorus3D L)
    (activeBlockEdges L B m) hcov f
  have hs := l2Var_le_ratio_mul_sum_condVar_of_density_sandwich
    (sliceHaar (spatialTorus3D L))
    (W := fun U0 => pinnedCentralSliceWeight (spatialTorus3D L) β U_prev U_next U0)
    (Z := twoNeighborPinnedZ (spatialTorus3D L) β U_prev U_next)
    (W_min := Real.exp (-9 * |β| * (L : ℝ) ^ 3))
    (W_max := Real.exp (9 * |β| * (L : ℝ) ^ 3))
    (continuous_pinnedWeight_slice (spatialTorus3D L) β U_prev U_next).measurable
    (Real.exp_pos _)
    (twoNeighborPinnedZ_pos (spatialTorus3D L) β U_prev U_next)
    (fun U0 => (pinnedCentralSliceWeight_sandwich_torus L β U_prev U_next U0).1)
    (fun U0 => (pinnedCentralSliceWeight_sandwich_torus L β U_prev U_next U0).2)
    rfl
    (fun s : ShiftClass => spatialExtSigma (spatialTorus3D L) (activeBlockEdges L B m s))
    (fun s : ShiftClass => spatialExtSigma_le (spatialTorus3D L) (activeBlockEdges L B m s))
    f hhaar
  have hsum_eq : ∑ s : ShiftClass,
        ∫ U0, (f U0 - (twoNeighborPinnedMeasure (spatialTorus3D L) β U_prev U_next)[f |
          spatialExtSigma (spatialTorus3D L) (activeBlockEdges L B m s)] U0) ^ 2
          ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β U_prev U_next) =
      8 * pinnedEightShiftCondVar L β B m U_prev U_next f := by
    unfold pinnedEightShiftCondVar
    have hterms : ∀ s : ShiftClass,
        ∫ U0, (f U0 - (twoNeighborPinnedMeasure (spatialTorus3D L) β U_prev U_next)[f |
          spatialExtSigma (spatialTorus3D L) (activeBlockEdges L B m s)] U0) ^ 2
          ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β U_prev U_next) =
        ∫ U0, Var[(f : SpatialConfig (spatialTorus3D L) → ℝ);
          twoNeighborPinnedMeasure (spatialTorus3D L) β U_prev U_next |
          spatialExtSigma (spatialTorus3D L) (activeBlockEdges L B m s)] U0
          ∂(twoNeighborPinnedMeasure (spatialTorus3D L) β U_prev U_next) := fun s =>
      (integral_condVar_eq_integral_sq_sub
        (spatialExtSigma_le (spatialTorus3D L) (activeBlockEdges L B m s))).symm
    simp_rw [hterms]
    ring
  have hs' : l2Var (twoNeighborPinnedMeasure (spatialTorus3D L) β U_prev U_next) f ≤
      (Real.exp (9 * |β| * (L : ℝ) ^ 3) / Real.exp (-9 * |β| * (L : ℝ) ^ 3)) *
        (8 * pinnedEightShiftCondVar L β B m U_prev U_next f) := by
    rw [← hsum_eq]; exact hs
  rw [← Real.exp_sub] at hs'
  have hexp_eq : 9 * |β| * (L : ℝ) ^ 3 - -9 * |β| * (L : ℝ) ^ 3 = 18 * |β| * (L : ℝ) ^ 3 := by ring
  rw [hexp_eq] at hs'
  have hmul := mul_le_mul_of_nonneg_left hs'
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 8) (Real.exp_pos (-18 * |β| * (L : ℝ) ^ 3)).le)
  have hcancel : (1 / 8 : ℝ) * Real.exp (-18 * |β| * (L : ℝ) ^ 3) *
      (Real.exp (18 * |β| * (L : ℝ) ^ 3) * (8 * pinnedEightShiftCondVar L β B m U_prev U_next f)) =
      pinnedEightShiftCondVar L β B m U_prev U_next f := by
    have h1 : Real.exp (-18 * |β| * (L : ℝ) ^ 3) * Real.exp (18 * |β| * (L : ℝ) ^ 3) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc (1 / 8 : ℝ) * Real.exp (-18 * |β| * (L : ℝ) ^ 3) *
          (Real.exp (18 * |β| * (L : ℝ) ^ 3) * (8 * pinnedEightShiftCondVar L β B m U_prev U_next f))
        = (1 / 8 * 8) * (Real.exp (-18 * |β| * (L : ℝ) ^ 3) * Real.exp (18 * |β| * (L : ℝ) ^ 3)) *
            pinnedEightShiftCondVar L β B m U_prev U_next f := by ring
      _ = pinnedEightShiftCondVar L β B m U_prev U_next f := by rw [h1]; ring
  linarith

/-- **First actual-Wilson finite-scale spatial lower comparator on the stationary three-slice law:**
    For `B ≥ 2, m ≥ 1, L = 2 * m * B`, every `β : ℝ`, every principal eigenpair `E`, and every
    bounded measurable observable `f`:
    `((1 / 8 : ℝ) * Real.exp (-18 * |β| * (L : ℝ) ^ 3)) * twoSidedLoss E f ≤ avgExteriorCondVar E B m f`.
    (Finite-scale baseline; cutoff-uniform `c_space` remains explicitly **OPEN**.) -/
theorem avgExteriorCondVar_ge_twoSidedLoss_finiteScale
    {L B m : ℕ} [NeZero L] {β : ℝ}
    (hB : 2 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    ((1 / 8 : ℝ) * Real.exp (-18 * |β| * (L : ℝ) ^ 3)) * twoSidedLoss E f ≤
      avgExteriorCondVar E B m f :=
  avgExteriorCondVar_ge_of_pinned_eightShift_tensorization β E f
    (fun U_prev U_next => pinnedEightShiftCondVar_ge_finiteScale β hB hm hL U_prev U_next f)

end ActualWilsonFiniteScaleBaseline

end

-- Explicit axiom verification on all headline theorems
#print axioms condExp_threeSliceLaw_neighbourSigma_eq_twoNeighborPinned_ae
#print axioms twoSidedLoss_eq_integral_twoNeighborPinned_var
#print axioms condExp_twoNeighborPinned_eq_activeSlice_ae
#print axioms integral_condVar_exteriorSigma_eq_integral_pinned
#print axioms avgExteriorCondVar_eq_integral_pinnedEightShift
#print axioms avgExteriorCondVar_ge_of_pinned_eightShift_tensorization
#print axioms torusOverlappingBlock_noStraddlingPlaq
#print axioms exists_shiftClass_mem_activeBlockEdges
#print axioms activeBlockEdges_biUnion_eq_univ
#print axioms sliceHaar_var_le_sum_extCondVar_of_cover
#print axioms l2Var_le_ratio_mul_sum_condVar_of_density_sandwich
#print axioms pinnedCentralSliceWeight_sandwich
#print axioms pinnedCentralSliceWeight_sandwich_torus
#print axioms pinnedEightShiftCondVar_ge_finiteScale
#print axioms avgExteriorCondVar_ge_twoSidedLoss_finiteScale

end MathIR.YM.SU2PinnedSpatialLowerComparator
