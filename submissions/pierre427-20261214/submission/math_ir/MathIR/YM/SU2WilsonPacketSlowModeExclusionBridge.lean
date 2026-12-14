/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Observable-Sector Slow-Mode Test on Concrete Renormalized Wilson Plaquette Packets:
# Exact `Z₂` Center/Toron, `FiberGauge`, and `p = 0` Exclusions & Survivor-Overlap Bound

Lean 4.32.0 / MathIR (`scope: exploratory_research`).

## What This Module Establishes

Tests the slow-mode temporal-gain obstruction of `MathIR.YM.SU2MultiSliceFiberTemporalGain` on a
concrete microscopic Wilson observable sector — finite linear combinations of spatial plaquette
traces `plaqPacket c` and their coarse-grid spatial-difference (vacuum-subtracted) packets
`diffPlaqPacket c v_c` — together with their actual fibre-centered part
`fiberCenteredObs E f := f - fiberCondMeanObs E f` on the stationary 4D `SU(2)` Wilson law
`groundStateMeasure E` (`spatialTorus3D (b₁ * L')`, `β ≥ 0`):

1. **General Symmetry Invariance of `E.ψ0` and `groundStateMeasure E` (`Section 1`):**
   - `principalEigenpair_psi0_symm_invariant`: any measurable `sliceHaar`-preserving map `T`
     leaving `wilsonTransferKernel S β` invariant satisfies `E.ψ0 (T U) = E.ψ0 U` everywhere
     (`β ≥ 0`, proved via Doeblin fixed-point uniqueness).
   - `measurePreserving_groundStateMeasure_of_symm`: any such `T` preserves `groundStateMeasure E`.
   - `fiberCondMeanObs_symm_ae` & `l2Inner_fiberCentered_orthog_odd`: if `T` preserves
     `groundStateMeasure E` and intertwines `spatialBlockMap b₁ L'` with a coarse measurable map `T_c`
     (`spatialBlockMap b₁ L' (T U) = T_c (spatialBlockMap b₁ L' U)`), then for any `T`-even `f` and
     any `T`-odd `φ`, `l2Inner (groundStateMeasure E) (fiberCenteredObs E f) φ = 0` identically.

2. **Exact `Z₂` Center-Symmetry (Polyakov / Electric-Flux Toron) Exclusion (`Section 2`):**
   - `centerFlipDir L d U`: multiplies every link in direction `d : Fin 3` on the hyperplane
     `x_d = 0` by `su2NegOne = -I ∈ Z(SU(2))`.
   - Proves `plaqHolonomy_centerFlipDir` (every spatial plaquette crosses `x_d = 0` an even number
     of times), `measurePreserving_centerFlipDir`, `wilsonTransferKernel_centerFlipDir`,
     `psi0_centerFlipDir`, and exact coarse equivariance `spatialBlockMap_centerFlipDir`.
   - **`plaqPacket_fiberCentered_orthog_centerOdd`** and
     **`diffPlaqPacket_fiberCentered_orthog_centerOdd`**: BOTH `plaqPacket c` and its fibre-centered
     part `fiberCenteredObs E (plaqPacket c)` (and `fiberCenteredObs E (diffPlaqPacket c v)`) have
     **identically zero `L²(groundStateMeasure E)` overlap** with EVERY `Z₂`-center-odd mode `φ`
     (`φ (centerFlipDir (b₁ * L') d U) = - φ U`), excluding all electric-flux / Polyakov toron
     slow modes.

3. **Exact `FiberGauge` and Zero-Momentum (`p = 0`) Exclusions (`Section 3`):**
   - **`plaqPacket_fiberCentered_orthog_fiberGaugeOdd`**: `fiberCenteredObs E (plaqPacket c)` has
     identically zero `L²(π)` overlap with every `FiberGauge`-odd mode.
   - **`diffPlaqPacket_orthog_transInv`**: for any lattice shift `v : Fin L × Fin L × Fin L`, the
     vacuum-subtracted difference packet `diffPlaqPacket L c v` has identically zero `L²(π)`
     overlap with every `v`-translation-invariant (`p = 0`) mode `φ` (including the constant
     vacuum `1`). (Alignment note 2026-12-03: the Lean statement covers `diffPlaqPacket` itself,
     not its fibre-centered part.)

4. **Quantitative Survivor-Overlap Bound at `k ≈ s/a` & Falsification Criterion (`Section 4`):**
   - `survivor_eigenmode_bessel_lower`: for ANY normalized eigenmode `φ` (`l2NormSq π φ = 1`,
     `doobMarkovOp E φ = lam • φ`) and ANY bounded measurable `f`,
     `(l2Inner π f φ) ^ 2 * lam ^ (2 * k) ≤ l2NormSq π ((doobMarkovOp E)^[k] f)`.
   - `kStepTemporalGain_ge_survivor_overlap_sq`: for `f_fib := fiberCenteredObs E f`,
     `(l2Inner π f_fib φ) ^ 2 * lam ^ (2 * k) ≤ kStepFiberTemporalGain E k f_fib` unconditionally
     on the actual 4D Wilson law.
   - `survivor_overlap_le_of_kStep_dissip` & `survivor_slow_mode_falsifies_kStep_contraction`:
     links native first-difference contraction `(1 - ρsq) * ‖f_fib‖² ≤ doobDissip E (2 * k) f_fib`
     to `(l2Inner π f_fib φ) ^ 2 * lam ^ (2 * k) ≤ ρsq * ‖f_fib‖²`, and shows that any surviving
     `Z₂`-even, gauge-invariant, `p ≠ 0` eigenmode violating this bound falsifies both the
     native first-difference contraction and `kStepFiberTemporalGain E k f_fib ≤ ρsq * kStepFiberVarAvg E k f_fib`.
     (The Lean statements hold for any normalized eigenmode `φ`; "`Z₂`-even, gauge-invariant,
     `p ≠ 0`" names the sector the symmetry results leave open, not a hypothesis.)

## What This Module Does NOT Establish

- Symmetry does **NOT** exclude `Z₂`-even, gauge-invariant, nonzero-momentum (`p ≠ 0`) slow modes
  from `fiberCenteredObs E (diffPlaqPacket c v_c)`. Ruling out massless excitations in that
  surviving sector remains the core **OPEN** physical mass-gap obligation.
- It does **NOT** duplicate 4D slab HGR (`seq 3990`) or the single-block flat Hessian (`seq 3984`).
- It does **NOT** verify any `src/mlx2/` runtime code.
-/

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2MultiSliceFiberTemporalGainBridge
import MathIR.YM.SU2FiberGaugeFixedPoincareBridge

set_option maxHeartbeats 1200000
set_option autoImplicit false

namespace MathIR.YM.SU2WilsonPacketSlowModeExclusion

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
open MathIR.YM.SU2MultiSliceFiberTemporalGain
open MathIR.YM.SU2FiberGaugeFixedPoincare

noncomputable section

-- ============================================================================
-- Section 1: General Symmetry Invariance of `E.ψ0`, `groundStateMeasure E`,
--            and `fiberCenteredObs E f`
-- ============================================================================

section GeneralSymmetry

variable {S : SpatialSlice} {β : ℝ}

/-- **General Pointwise `E.ψ0` Symmetry-Invariance Theorem (`β ≥ 0`):**
Any measurable `sliceHaar`-preserving map `T : SpatialConfig S → SpatialConfig S` leaving
`wilsonTransferKernel S β` invariant satisfies `E.ψ0 (T U) = E.ψ0 U` everywhere. -/
theorem principalEigenpair_psi0_symm_invariant (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β)
    {T : SpatialConfig S → SpatialConfig S}
    (hTm : Measurable T) (hTmp : MeasurePreserving T (sliceHaar S) (sliceHaar S))
    (hTker : ∀ U V, wilsonTransferKernel S β (T U) (T V) = wilsonTransferKernel S β U V)
    (U : SpatialConfig S) :
    E.ψ0 (T U) = E.ψ0 U := by
  let ψ_T : BoundedMeasurableObs (SpatialConfig S) :=
    { toFun := fun V => E.ψ0 (T V)
      measurable' := E.ψ0.measurable'.comp hTm
      bounded' := by obtain ⟨M, hM⟩ := E.ψ0.bounded'; exact ⟨M, fun V => hM _⟩ }
  have heigen_T : ∀ V, transferOp S β ψ_T V = E.r0 * ψ_T V := by
    intro V
    unfold transferOp kernelOp
    change ∫ W, wilsonTransferKernel S β V W * E.ψ0 (T W) ∂(sliceHaar S) = E.r0 * E.ψ0 (T V)
    have hchg : ∫ W, wilsonTransferKernel S β V W * E.ψ0 (T W) ∂(sliceHaar S) =
        ∫ W', wilsonTransferKernel S β (T V) W' * E.ψ0 W' ∂(sliceHaar S) := by
      have h1 : ∀ W, wilsonTransferKernel S β V W * E.ψ0 (T W) =
          wilsonTransferKernel S β (T V) (T W) * E.ψ0 (T W) := fun W => by rw [hTker V W]
      simp_rw [h1]
      have hm_int : Measurable (fun W' : SpatialConfig S =>
          wilsonTransferKernel S β (T V) W' * E.ψ0 W') :=
        ((continuous_wilsonTransferKernel S β).comp (continuous_const.prodMk continuous_id)).measurable.mul
          E.ψ0.measurable'
      rw [← integral_map hTm.aemeasurable hm_int.aestronglyMeasurable, hTmp.map_eq]
    rw [hchg]
    exact congrArg (fun (obs : BoundedMeasurableObs (SpatialConfig S)) => obs (T V)) E.eigen
  let h : BoundedMeasurableObs (SpatialConfig S) :=
    { toFun := fun V => ψ_T V / E.ψ0 V
      measurable' := ψ_T.measurable'.div E.ψ0.measurable'
      bounded' := by
        obtain ⟨M, hM⟩ := E.ψ0.bounded'
        refine ⟨M / E.m_ψ, fun V => ?_⟩
        rw [abs_div, abs_of_pos (E.ψ0_pos V)]
        exact div_le_div₀ (le_trans (abs_nonneg _) (hM (T V))) (hM (T V)) E.m_ψ_pos (E.ψ0_lower V) }
  have hfix : ∀ V, doobMarkovOp E h V = h V := by
    intro V
    rw [doobMarkovOp_eq_kernelOp]
    change ∫ W, (wilsonTransferKernel S β V W / (E.r0 * E.ψ0 V * E.ψ0 W)) * h W
        ∂(groundStateMeasure E) = h V
    have hdens : ∫ W, (wilsonTransferKernel S β V W / (E.r0 * E.ψ0 V * E.ψ0 W)) * h W
          ∂(groundStateMeasure E) =
        ∫ W, (E.ψ0 W) ^ 2 * ((wilsonTransferKernel S β V W / (E.r0 * E.ψ0 V * E.ψ0 W)) * h W)
          ∂(sliceHaar S) := by
      unfold groundStateMeasure
      rw [integral_withDensity_eq_integral_toReal_smul
        (show Measurable (fun U => ENNReal.ofReal ((E.ψ0 U) ^ 2)) from
          (E.ψ0.measurable'.pow_const 2).ennreal_ofReal)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun W => ?_)
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
    rw [hdens]
    have hsimp2 : (fun W => (E.ψ0 W) ^ 2 * ((wilsonTransferKernel S β V W / (E.r0 * E.ψ0 V * E.ψ0 W)) * h W)) =
        fun W => (E.r0 * E.ψ0 V)⁻¹ * (wilsonTransferKernel S β V W * ψ_T W) := by
      funext W
      change (E.ψ0 W) ^ 2 * ((wilsonTransferKernel S β V W / (E.r0 * E.ψ0 V * E.ψ0 W)) * (ψ_T W / E.ψ0 W)) = _
      have hpos : E.ψ0 W ≠ 0 := (E.ψ0_pos W).ne'
      have hr0 : E.r0 ≠ 0 := E.r0_pos.ne'
      have hV : E.ψ0 V ≠ 0 := (E.ψ0_pos V).ne'
      field_simp
    rw [hsimp2, integral_const_mul]
    have hT : ∫ W, wilsonTransferKernel S β V W * ψ_T W ∂(sliceHaar S) = E.r0 * ψ_T V := heigen_T V
    rw [hT]
    change (E.r0 * E.ψ0 V)⁻¹ * (E.r0 * ψ_T V) = ψ_T V / E.ψ0 V
    have hr0 : E.r0 ≠ 0 := E.r0_pos.ne'
    have hV : E.ψ0 V ≠ 0 := (E.ψ0_pos V).ne'
    field_simp
  let c : ℝ := ∫ W, h W ∂(groundStateMeasure E)
  let hc_obs : BoundedMeasurableObs (SpatialConfig S) :=
    h - c • (1 : BoundedMeasurableObs (SpatialConfig S))
  have hc_obs_apply : ∀ W, hc_obs W = h W - c := fun W => by
    change h W - c * 1 = h W - c; ring
  have hvac : IsVacOrthoObs (groundStateMeasure E) hc_obs := by
    unfold IsVacOrthoObs
    have hpt : (fun W => hc_obs W) = fun W => h W - c := funext hc_obs_apply
    rw [hpt]
    have hint : Integrable (fun W => h W) (groundStateMeasure E) :=
      (memLp_boundedObs (μ := groundStateMeasure E) h).integrable one_le_two
    rw [integral_sub hint (integrable_const c), integral_const, probReal_univ, one_smul, sub_self]
  have hfix_c : doobMarkovOp E hc_obs = hc_obs := by
    ext V
    have hlin : doobMarkovOp E hc_obs =
        doobMarkovOp E h - doobMarkovOp E (c • (1 : BoundedMeasurableObs (SpatialConfig S))) :=
      map_sub (doobMarkovOp E) h (c • (1 : BoundedMeasurableObs (SpatialConfig S)))
    have hconst : doobMarkovOp E (c • (1 : BoundedMeasurableObs (SpatialConfig S))) =
        c • (1 : BoundedMeasurableObs (SpatialConfig S)) := by
      rw [map_smul, doobMarkovOp_one]
    rw [hlin, hconst]
    change doobMarkovOp E h V - c * 1 = h V - c * 1
    rw [hfix V]
  obtain ⟨hε_pos, _, hgap⟩ := doobMarkovOp_finite_volume_doeblin_gap hβ E
  have hcontr := hgap hc_obs hvac
  rw [hfix_c] at hcontr
  have hnorm_zero : l2Norm (groundStateMeasure E) hc_obs = 0 := by
    have hnn : 0 ≤ l2Norm (groundStateMeasure E) hc_obs := Real.sqrt_nonneg _
    nlinarith
  have hsq_zero : ∫ W, (hc_obs W) ^ 2 ∂(groundStateMeasure E) = 0 := by
    have h1 : Real.sqrt (∫ W, (hc_obs W) ^ 2 ∂(groundStateMeasure E)) = 0 := hnorm_zero
    have hnn : 0 ≤ ∫ W, (hc_obs W) ^ 2 ∂(groundStateMeasure E) := integral_nonneg fun _ => sq_nonneg _
    have hsq := congrArg (fun x => x ^ 2) h1
    rw [Real.sq_sqrt hnn] at hsq
    simpa using hsq
  have hae_eq : h =ᵐ[groundStateMeasure E] fun _ => c := by
    have hint_sq : Integrable (fun W => (hc_obs W) ^ 2) (groundStateMeasure E) :=
      (memLp_boundedObs (μ := groundStateMeasure E) hc_obs).integrable_sq
    have hzero_ae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).mp hsq_zero
    filter_upwards [hzero_ae] with W hW
    have hW' : (h W - c) ^ 2 = 0 := by simpa [hc_obs_apply W] using hW
    linarith [sq_eq_zero_iff.mp hW']
  have hall : ∀ V, h V = c := by
    intro V
    rw [← hfix V, doobMarkovOp_eq_kernelOp]
    change ∫ W, doobKernel E V W * h W ∂(groundStateMeasure E) = c
    have hcongr : ∫ W, doobKernel E V W * h W ∂(groundStateMeasure E) =
        ∫ W, doobKernel E V W * c ∂(groundStateMeasure E) := by
      refine integral_congr_ae ?_
      filter_upwards [hae_eq] with W hW; rw [hW]
    rw [hcongr, integral_mul_const, doobKernel_integral_one E V, one_mul]
  -- Determine `c = 1` via `∫ (ψ_T)^2 = ∫ (E.ψ0)^2 = 1` and `c > 0`.
  have hc_pos : 0 < c := by
    rw [← hall U]; exact div_pos (E.ψ0_pos (T U)) (E.ψ0_pos U)
  have hψT_eq : ∀ V, E.ψ0 (T V) = c * E.ψ0 V := fun V => by
    have := hall V; change E.ψ0 (T V) / E.ψ0 V = c at this
    exact (div_eq_iff (E.ψ0_pos V).ne').mp this
  have hnorm_T : ∫ V, (E.ψ0 (T V)) ^ 2 ∂(sliceHaar S) = 1 := by
    have hm : Measurable (fun V : SpatialConfig S => (E.ψ0 V) ^ 2) := E.ψ0.measurable'.pow_const 2
    rw [← integral_map hTm.aemeasurable hm.aestronglyMeasurable, hTmp.map_eq]
    exact E.norm_sq_eq_one
  have hnorm_c : ∫ V, (E.ψ0 (T V)) ^ 2 ∂(sliceHaar S) = c ^ 2 := by
    have hpt : (fun V => (E.ψ0 (T V)) ^ 2) = fun V => c ^ 2 * (E.ψ0 V) ^ 2 := by
      funext V; rw [hψT_eq V]; ring
    rw [hpt, integral_const_mul]; change c ^ 2 * l2NormSq (sliceHaar S) E.ψ0 = c ^ 2; rw [E.norm_sq_eq_one, mul_one]
  have hc_sq : c ^ 2 = 1 := by linarith
  have hc_one : c = 1 := by nlinarith
  rw [hψT_eq U, hc_one, one_mul]

/-- Any `sliceHaar`-preserving symmetry leaving `wilsonTransferKernel` invariant preserves `groundStateMeasure E`. -/
theorem measurePreserving_groundStateMeasure_of_symm (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β)
    {T : SpatialConfig S → SpatialConfig S}
    (hTm : Measurable T) (hTmp : MeasurePreserving T (sliceHaar S) (sliceHaar S))
    (hTker : ∀ U V, wilsonTransferKernel S β (T U) (T V) = wilsonTransferKernel S β U V) :
    MeasurePreserving T (groundStateMeasure E) (groundStateMeasure E) := by
  refine ⟨hTm, ?_⟩
  ext s hs
  rw [Measure.map_apply hTm hs]
  unfold groundStateMeasure
  rw [withDensity_apply _ (hTm hs), withDensity_apply _ hs]
  have hpsi : ∀ U, E.ψ0 (T U) = E.ψ0 U := principalEigenpair_psi0_symm_invariant hβ E hTm hTmp hTker
  have h_eq : ∫⁻ U in T ⁻¹' s, ENNReal.ofReal ((E.ψ0 U) ^ 2) ∂(sliceHaar S) =
      ∫⁻ U in T ⁻¹' s, ENNReal.ofReal ((E.ψ0 (T U)) ^ 2) ∂(sliceHaar S) := by
    refine setLIntegral_congr_fun (hTm hs) fun U _ => ?_
    rw [hpsi U]
  rw [h_eq]
  have hm : Measurable (fun U : SpatialConfig S => ENNReal.ofReal ((E.ψ0 U) ^ 2)) :=
    (E.ψ0.measurable'.pow_const 2).ennreal_ofReal
  rw [← setLIntegral_map hs hm hTm, hTmp.map_eq]

/-- **General Odd-Even Orthogonality under a `groundStateMeasure E`-Preserving Symmetry:**
If `T` preserves `groundStateMeasure E`, `f ∘ T =ᵐ f` (`T`-even), and `φ ∘ T =ᵐ -φ` (`T`-odd),
then `l2Inner (groundStateMeasure E) f φ = 0`. -/
theorem l2Inner_eq_zero_of_even_odd
    (E : PrincipalEigenpair S β)
    {T : SpatialConfig S → SpatialConfig S}
    (hTmp : MeasurePreserving T (groundStateMeasure E) (groundStateMeasure E))
    (f φ : BoundedMeasurableObs (SpatialConfig S))
    (heven : ∀ᵐ U ∂(groundStateMeasure E), f (T U) = f U)
    (hodd : ∀ᵐ U ∂(groundStateMeasure E), φ (T U) = -φ U) :
    l2Inner (groundStateMeasure E) f φ = 0 := by
  unfold l2Inner
  have hchg : ∫ U, f U * φ U ∂(groundStateMeasure E) =
      ∫ U, f (T U) * φ (T U) ∂(groundStateMeasure E) := by
    have hm : Measurable (fun U => f U * φ U) := f.measurable'.mul φ.measurable'
    rw [← integral_map hTmp.measurable.aemeasurable hm.aestronglyMeasurable, hTmp.map_eq]
  have hneg : ∫ U, f (T U) * φ (T U) ∂(groundStateMeasure E) =
      -(∫ U, f U * φ U ∂(groundStateMeasure E)) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [heven, hodd] with U hU1 hU2
    rw [hU1, hU2]; ring
  linarith

variable {b₁ L' : ℕ} [NeZero b₁] [NeZero L']

/-- Bounded measurable coarse conditional expectation observable `U ↦ fiberCondMean E f (spatialBlockMap U)`. -/
def fiberCondMeanObs (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))) where
  toFun U := fiberCondMean E f (spatialBlockMap b₁ L' U)
  measurable' := (measurable_fiberCondMean E f).comp (measurable_spatialBlockMap b₁ L')
  bounded' := by
    obtain ⟨M, hM⟩ := f.bounded'
    refine ⟨max M 0, fun U => ?_⟩
    unfold fiberCondMean
    calc |∫ u_free, f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' U, u_free))
            ∂(fiberCondLaw E (spatialBlockMap b₁ L' U))|
        ≤ ∫ u_free, |f (fiberCoordEquiv b₁ L' (spatialBlockMap b₁ L' U, u_free))|
            ∂(fiberCondLaw E (spatialBlockMap b₁ L' U)) := abs_integral_le_integral_abs
      _ ≤ ∫ _u, max M 0 ∂(fiberCondLaw E (spatialBlockMap b₁ L' U)) := by
            refine integral_mono ?_ (integrable_const _) fun u => (hM _).trans (le_max_left M 0)
            exact Integrable.of_bound
              ((fiberSliceObs b₁ L' f _).measurable'.abs.aestronglyMeasurable) (max M 0)
              (Eventually.of_forall fun u => by
                rw [Real.norm_of_nonneg (abs_nonneg _)]; exact (hM _).trans (le_max_left M 0))
      _ = max M 0 := by simp [probReal_univ]

/-- **Actual Fibre-Centered Observable:** `f_fib := f - fiberCondMeanObs E f`. -/
def fiberCenteredObs (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))) :=
  f - fiberCondMeanObs E f

/-- `fiberCenteredObs E f` has a.e. zero conditional expectation given `threeSliceCoarseSigma b₁ L'`
on `kStepThreeSliceLaw E k`. -/
theorem condExp_fiberCenteredObs_eq_zero_ae
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    (kStepThreeSliceLaw E k)[(fun p => fiberCenteredObs E f (Y0 p)) | threeSliceCoarseSigma b₁ L']
      =ᵐ[kStepThreeSliceLaw E k] 0 := by
  have hint : Integrable (fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) =>
      fiberCenteredObs E f (Y0 p)) (kStepThreeSliceLaw E k) :=
    (memLp_obs_Y0_kStep E k (fiberCenteredObs E f)).integrable one_le_two
  refine (ae_eq_condExp_of_forall_setIntegral_eq (threeSliceCoarseSigma_le b₁ L') hint
    (fun s _ _ => integrableOn_zero) (fun s hs _ => ?_) stronglyMeasurable_zero.aestronglyMeasurable).symm
  rcases hs with ⟨G_c, hG_c, rfl⟩
  rw [MeasureTheory.integral_zero]
  -- Indicator of `(spatialBlockMap ∘ Y0) ⁻¹' G_c` times `fiberCenteredObs E f (Y0 p)` integrates to 0.
  let ind : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))) :=
    { toFun := ((spatialBlockMap b₁ L') ⁻¹' G_c).indicator (fun U => fiberCenteredObs E f U)
      measurable' := (fiberCenteredObs E f).measurable'.indicator (hG_c.preimage (measurable_spatialBlockMap b₁ L'))
      bounded' := by
        obtain ⟨M, hM⟩ := (fiberCenteredObs E f).bounded'
        refine ⟨max M 0, fun U => ?_⟩
        by_cases hU : U ∈ (spatialBlockMap b₁ L') ⁻¹' G_c
        · rw [Set.indicator_of_mem hU]; exact (hM U).trans (le_max_left M 0)
        · rw [Set.indicator_of_notMem hU, abs_zero]; exact le_max_right M 0 }
  have hpre : MeasurableSet ((fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) =>
      spatialBlockMap b₁ L' (Y0 p)) ⁻¹' G_c) :=
    hG_c.preimage ((measurable_spatialBlockMap b₁ L').comp (measurable_snd.comp measurable_fst))
  rw [← integral_indicator hpre]
  have hmatch : ∫ p, ((fun p : ThreeSliceConfig (spatialTorus3D (b₁ * L')) =>
        spatialBlockMap b₁ L' (Y0 p)) ⁻¹' G_c).indicator
        (fun p => fiberCenteredObs E f (Y0 p)) p ∂(kStepThreeSliceLaw E k) =
      ∫ p, ind (Y0 p) ∂(kStepThreeSliceLaw E k) := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change ((fun p => spatialBlockMap b₁ L' (Y0 p)) ⁻¹' G_c).indicator
        (fun p => fiberCenteredObs E f (Y0 p)) p =
      ((spatialBlockMap b₁ L') ⁻¹' G_c).indicator (fun U => fiberCenteredObs E f U) (Y0 p)
    by_cases hp : spatialBlockMap b₁ L' (Y0 p) ∈ G_c
    · rw [Set.indicator_of_mem (show p ∈ _ from hp), Set.indicator_of_mem (show Y0 p ∈ _ from hp)]
    · rw [Set.indicator_of_notMem (show p ∉ _ from hp), Set.indicator_of_notMem (show Y0 p ∉ _ from hp)]
  rw [hmatch, kStepThreeSliceLaw_marg_0 E k ind]
  have hdis := groundStateMeasure_setIntegral_disintegration E hG_c (fiberCenteredObs E f)
  have h_ind_eq : ∫ U, ind U ∂(groundStateMeasure E) =
      ∫ U in (spatialBlockMap b₁ L') ⁻¹' G_c, fiberCenteredObs E f U ∂(groundStateMeasure E) := by
    rw [← integral_indicator (hG_c.preimage (measurable_spatialBlockMap b₁ L'))]
    rfl
  rw [h_ind_eq, hdis]
  symm
  refine setIntegral_eq_zero_of_forall_eq_zero fun W _ => ?_
  unfold fiberCondMean fiberCenteredObs fiberCondMeanObs
  change ∫ u_free, (f (fiberCoordEquiv b₁ L' (W, u_free)) -
      fiberCondMean E f (spatialBlockMap b₁ L' (fiberCoordEquiv b₁ L' (W, u_free)))) ∂(fiberCondLaw E W) = 0
  have hsub : (fun u_free => f (fiberCoordEquiv b₁ L' (W, u_free)) -
      fiberCondMean E f (spatialBlockMap b₁ L' (fiberCoordEquiv b₁ L' (W, u_free)))) =
    fun u_free => f (fiberCoordEquiv b₁ L' (W, u_free)) - fiberCondMean E f W := by
    funext u_free; rw [spatialBlockMap_fiberCoordEquiv]
  rw [hsub]
  have hint_f : Integrable (fun u_free => f (fiberCoordEquiv b₁ L' (W, u_free))) (fiberCondLaw E W) :=
    (memLp_boundedObs (μ := fiberCondLaw E W) (fiberSliceObs b₁ L' f W)).integrable one_le_two
  rw [integral_sub hint_f (integrable_const _), integral_const, probReal_univ, one_smul]
  unfold fiberCondMean; exact sub_self _

/-- **Equivariance of `fiberCondMeanObs` under Coarse-Intertwining Symmetries:**
If `T` preserves `groundStateMeasure E`, `T_c` is measurable with an inverse `T_c_inv` (e.g. an
involution or bijection), `spatialBlockMap b₁ L' (T U) = T_c (spatialBlockMap b₁ L' U)`, and
`f ∘ T = f`, then `fiberCondMeanObs E f (T U) =ᵐ[groundStateMeasure E] fiberCondMeanObs E f U`. -/
theorem fiberCondMeanObs_symm_ae
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    {T : SpatialConfig (spatialTorus3D (b₁ * L')) → SpatialConfig (spatialTorus3D (b₁ * L'))}
    {T_c : SpatialConfig (spatialTorus3D L') → SpatialConfig (spatialTorus3D L')}
    (hTmp : MeasurePreserving T (groundStateMeasure E) (groundStateMeasure E))
    (hTcm : Measurable T_c)
    (hinter : ∀ U, spatialBlockMap b₁ L' (T U) = T_c (spatialBlockMap b₁ L' U))
    (hT_inv : ∃ T_inv : SpatialConfig (spatialTorus3D (b₁ * L')) → SpatialConfig (spatialTorus3D (b₁ * L')),
      Measurable T_inv ∧ (∀ U, T_inv (T U) = U) ∧ (∀ U, T (T_inv U) = U))
    (hTc_inv : ∃ Tc_inv : SpatialConfig (spatialTorus3D L') → SpatialConfig (spatialTorus3D L'),
      Measurable Tc_inv ∧ (∀ W, Tc_inv (T_c W) = W) ∧ (∀ W, T_c (Tc_inv W) = W))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    (hf_even : ∀ U, f (T U) = f U) :
    (fun U => fiberCondMeanObs E f (T U)) =ᵐ[groundStateMeasure E]
      (fun U => fiberCondMeanObs E f U) := by
  obtain ⟨T_inv, hT_inv_m, hT_lr, hT_rl⟩ := hT_inv
  obtain ⟨Tc_inv, hTc_inv_m, hTc_lr, hTc_rl⟩ := hTc_inv
  -- Both `fiberCondMeanObs E f ∘ T` and `fiberCondMeanObs E f` are a.e. equal to `π[f | comap Φ₁]`.
  have hm_c : MeasurableSpace.comap (spatialBlockMap b₁ L') inferInstance ≤
      (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D (b₁ * L')))) :=
    (measurable_spatialBlockMap b₁ L').comap_le
  have hce1 := condExp_phi1_eq_fiberCondLaw_ae E f
  have hcomp_meas : StronglyMeasurable[MeasurableSpace.comap (spatialBlockMap b₁ L') inferInstance]
      (fun U => fiberCondMeanObs E f (T U)) := by
    have heq : (fun U => fiberCondMeanObs E f (T U)) =
        (fun W => fiberCondMean E f (T_c W)) ∘ spatialBlockMap b₁ L' := by
      funext U; change fiberCondMean E f (spatialBlockMap b₁ L' (T U)) = _; rw [hinter U]; rfl
    rw [heq]
    exact (((measurable_fiberCondMean E f).comp hTcm).comp
      (comap_measurable (spatialBlockMap b₁ L'))).stronglyMeasurable
  have hce2 : (groundStateMeasure E)[(fun U => f U) |
      MeasurableSpace.comap (spatialBlockMap b₁ L') inferInstance] =ᵐ[groundStateMeasure E]
      fun U => fiberCondMeanObs E f (T U) := by
    have hf_int : Integrable (fun U => f U) (groundStateMeasure E) :=
      (memLp_boundedObs (μ := groundStateMeasure E) f).integrable one_le_two
    have hg_int : Integrable (fun U => fiberCondMeanObs E f (T U)) (groundStateMeasure E) :=
      ((memLp_boundedObs (μ := groundStateMeasure E) (fiberCondMeanObs E f)).comp_measurePreserving hTmp).integrable one_le_two
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm_c hf_int
      (fun s _ _ => hg_int.integrableOn) (fun s hs _ => ?_) hcomp_meas.aestronglyMeasurable).symm
    rcases hs with ⟨G_c, hG_c, rfl⟩
    have hpre_Gc : MeasurableSet ((spatialBlockMap b₁ L') ⁻¹' G_c) :=
      hG_c.preimage (measurable_spatialBlockMap b₁ L')
    have hpre_img : T ⁻¹' ((spatialBlockMap b₁ L') ⁻¹' (Tc_inv ⁻¹' G_c)) =
        (spatialBlockMap b₁ L') ⁻¹' G_c := by
      ext U; simp only [Set.mem_preimage, hinter U, hTc_lr]
    have hGc' : MeasurableSet (Tc_inv ⁻¹' G_c) := hG_c.preimage hTc_inv_m
    let eT : SpatialConfig (spatialTorus3D (b₁ * L')) ≃ᵐ SpatialConfig (spatialTorus3D (b₁ * L')) :=
      { toFun := T, invFun := T_inv, left_inv := hT_lr, right_inv := hT_rl,
        measurable_toFun := hTmp.measurable, measurable_invFun := hT_inv_m }
    have hL : ∫ U in (spatialBlockMap b₁ L') ⁻¹' G_c, fiberCondMeanObs E f (T U) ∂(groundStateMeasure E) =
        ∫ U in (spatialBlockMap b₁ L') ⁻¹' (Tc_inv ⁻¹' G_c), fiberCondMeanObs E f U ∂(groundStateMeasure E) := by
      rw [← hpre_img]
      exact hTmp.setIntegral_preimage_emb eT.measurableEmbedding
        (fun U => fiberCondMeanObs E f U) ((spatialBlockMap b₁ L') ⁻¹' (Tc_inv ⁻¹' G_c))
    have hR : ∫ U in (spatialBlockMap b₁ L') ⁻¹' G_c, f U ∂(groundStateMeasure E) =
        ∫ U in (spatialBlockMap b₁ L') ⁻¹' (Tc_inv ⁻¹' G_c), f U ∂(groundStateMeasure E) := by
      have h1 : ∫ U in (spatialBlockMap b₁ L') ⁻¹' G_c, f U ∂(groundStateMeasure E) =
          ∫ U in (spatialBlockMap b₁ L') ⁻¹' G_c, f (T U) ∂(groundStateMeasure E) :=
        setIntegral_congr_fun hpre_Gc fun U _ => (hf_even U).symm
      rw [h1, ← hpre_img]
      exact hTmp.setIntegral_preimage_emb eT.measurableEmbedding
        (fun U => f U) ((spatialBlockMap b₁ L') ⁻¹' (Tc_inv ⁻¹' G_c))
    rw [hL, hR]
    have hce_set := setIntegral_condExp hm_c hf_int
      (show MeasurableSet[MeasurableSpace.comap (spatialBlockMap b₁ L') inferInstance]
        ((spatialBlockMap b₁ L') ⁻¹' (Tc_inv ⁻¹' G_c)) from ⟨Tc_inv ⁻¹' G_c, hGc', rfl⟩)
    rw [← hce_set]
    refine setIntegral_congr_ae (hGc'.preimage (measurable_spatialBlockMap b₁ L')) ?_
    filter_upwards [hce1] with U hU _
    exact hU.symm
  filter_upwards [hce1, hce2] with U h1 h2
  exact h2.symm.trans h1

/-- **General Fibre-Centered Symmetry Exclusion:**
If `T` preserves `groundStateMeasure E`, intertwines `spatialBlockMap b₁ L'` with a bijective
measurable `T_c`, `f` is `T`-even, and `φ` is `T`-odd, then `l2Inner π (fiberCenteredObs E f) φ = 0`. -/
theorem l2Inner_fiberCentered_orthog_odd
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    {T : SpatialConfig (spatialTorus3D (b₁ * L')) → SpatialConfig (spatialTorus3D (b₁ * L'))}
    {T_c : SpatialConfig (spatialTorus3D L') → SpatialConfig (spatialTorus3D L')}
    (hTmp : MeasurePreserving T (groundStateMeasure E) (groundStateMeasure E))
    (hTcm : Measurable T_c)
    (hinter : ∀ U, spatialBlockMap b₁ L' (T U) = T_c (spatialBlockMap b₁ L' U))
    (hT_inv : ∃ T_inv, Measurable T_inv ∧ (∀ U, T_inv (T U) = U) ∧ (∀ U, T (T_inv U) = U))
    (hTc_inv : ∃ Tc_inv, Measurable Tc_inv ∧ (∀ W, Tc_inv (T_c W) = W) ∧ (∀ W, T_c (Tc_inv W) = W))
    (f φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    (hf_even : ∀ U, f (T U) = f U)
    (hφ_odd : ∀ U, φ (T U) = -φ U) :
    l2Inner (groundStateMeasure E) (fiberCenteredObs E f) φ = 0 := by
  have hm_ae := fiberCondMeanObs_symm_ae E hTmp hTcm hinter hT_inv hTc_inv f hf_even
  refine l2Inner_eq_zero_of_even_odd E hTmp (fiberCenteredObs E f) φ ?_ (Eventually.of_forall hφ_odd)
  filter_upwards [hm_ae] with U hU
  change f (T U) - fiberCondMeanObs E f (T U) = f U - fiberCondMeanObs E f U
  rw [hf_even U, hU]

end GeneralSymmetry

-- ============================================================================
-- Section 2: Concrete Wilson Plaquette Packets & Exact `Z₂` Center/Toron Exclusion
-- ============================================================================

section CenterFlipExclusion

variable {L b₁ L' : ℕ} [NeZero L] [NeZero b₁] [NeZero L'] {β : ℝ}

/-- Concrete microscopic spatial plaquette Wilson packet `U ↦ ∑ p, c p * halfReTr (plaqHolonomy U p)`. -/
def plaqPacket (S : SpatialSlice) (c : S.Plaq → ℝ) : BoundedMeasurableObs (SpatialConfig S) where
  toFun U := ∑ p : S.Plaq, c p * halfReTr (plaqHolonomy S U p)
  measurable' := Finset.measurable_sum _ fun p _ =>
    measurable_const.mul (continuous_halfReTr.measurable.comp (measurable_plaqHolonomy S p))
  bounded' := by
    refine ⟨∑ p : S.Plaq, |c p|, fun U => ?_⟩
    calc |∑ p : S.Plaq, c p * halfReTr (plaqHolonomy S U p)|
        ≤ ∑ p : S.Plaq, |c p * halfReTr (plaqHolonomy S U p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : S.Plaq, |c p| := Finset.sum_le_sum fun p _ => by
            rw [abs_mul]
            calc |c p| * |halfReTr (plaqHolonomy S U p)| ≤ |c p| * 1 :=
                  mul_le_mul_of_nonneg_left (abs_le.mpr (halfReTr_mem_Icc _)) (abs_nonneg _)
              _ = |c p| := mul_one _

/-- Coordinate projection `x_d` on `Fin L × Fin L × Fin L`. -/
def coordOfSite (L : ℕ) [NeZero L] (d : Fin 3) (x : Fin L × Fin L × Fin L) : Fin L :=
  match d with
  | ⟨0, _⟩ => x.1
  | ⟨1, _⟩ => x.2.1
  | ⟨2, _⟩ => x.2.2

/-- **Hyperplane `Z₂` Center Flip `centerFlipDir L d`:**
Multiplies every link in direction `d` on the hyperplane `x_d = 0` by `su2NegOne = -I ∈ Z(SU(2))`. -/
def centerFlipDir (L : ℕ) [NeZero L] (d : Fin 3)
    (U : SpatialConfig (spatialTorus3D L)) : SpatialConfig (spatialTorus3D L) :=
  fun e => if e.2 = d ∧ coordOfSite L d e.1 = 0 then su2NegOne * U e else U e

lemma su2NegOne_mul_self : su2NegOne * su2NegOne = 1 :=
  MathIR.YM.BridgeOneSoftModes.negOne_mul_negOne

lemma centerFlipDir_involutive (L : ℕ) [NeZero L] (d : Fin 3)
    (U : SpatialConfig (spatialTorus3D L)) :
    centerFlipDir L d (centerFlipDir L d U) = U := by
  funext e; unfold centerFlipDir
  split_ifs
  · rw [← mul_assoc, su2NegOne_mul_self, one_mul]
  · rfl

lemma measurable_centerFlipDir (L : ℕ) [NeZero L] (d : Fin 3) :
    Measurable (centerFlipDir L d) := by
  rw [measurable_pi_iff]; intro e
  unfold centerFlipDir
  split_ifs
  · exact (continuous_const.mul continuous_id).measurable.comp (measurable_pi_apply e)
  · exact measurable_pi_apply e

lemma measurePreserving_centerFlipDir (L : ℕ) [NeZero L] (d : Fin 3) :
    MeasurePreserving (centerFlipDir L d)
      (sliceHaar (spatialTorus3D L)) (sliceHaar (spatialTorus3D L)) := by
  unfold sliceHaar
  have hcoord : ∀ e : (spatialTorus3D L).Edge,
      MeasurePreserving
        (fun g : SU2Mat => if e.2 = d ∧ coordOfSite L d e.1 = 0 then su2NegOne * g else g)
        su2Haar su2Haar := fun e => by
    split_ifs
    · exact measurePreserving_mul_left su2Haar su2NegOne
    · exact MeasurePreserving.id su2Haar
  exact MeasureTheory.measurePreserving_pi _ _ hcoord

/-- **Exact Plaquette Invariance under `centerFlipDir L d`:**
Every spatial plaquette crosses the hyperplane `x_d = 0` an even number of times (`0` or `2`),
so `plaqHolonomy (centerFlipDir L d U) p = plaqHolonomy U p` identically. -/
theorem plaqHolonomy_centerFlipDir (L : ℕ) [NeZero L] (d : Fin 3)
    (U : SpatialConfig (spatialTorus3D L)) (p : (spatialTorus3D L).Plaq) :
    plaqHolonomy (spatialTorus3D L) (centerFlipDir L d U) p =
      plaqHolonomy (spatialTorus3D L) U p := by
  have hpair : ∀ (a b c e : SU2Mat),
      (su2NegOne * a) * b * (su2NegOne * c)⁻¹ * e⁻¹ = a * b * c⁻¹ * e⁻¹ := fun a b c e => by
    rw [mul_inv_rev, su2NegOne_inv]
    calc (su2NegOne * a) * b * (c⁻¹ * su2NegOne) * e⁻¹
        = (a * b * c⁻¹) * (su2NegOne * su2NegOne) * e⁻¹ := by
            rw [su2NegOne_mul_comm a, mul_assoc a su2NegOne b, su2NegOne_mul_comm b,
              ← mul_assoc a b su2NegOne, mul_assoc (a * b) su2NegOne (c⁻¹ * su2NegOne),
              ← mul_assoc su2NegOne c⁻¹ su2NegOne, su2NegOne_mul_comm c⁻¹,
              mul_assoc c⁻¹ su2NegOne su2NegOne, ← mul_assoc (a * b) c⁻¹ (su2NegOne * su2NegOne)]
      _ = a * b * c⁻¹ * e⁻¹ := by rw [su2NegOne_mul_self, mul_one]
  have hpair2 : ∀ (a b c e : SU2Mat),
      a * (su2NegOne * b) * c⁻¹ * (su2NegOne * e)⁻¹ = a * b * c⁻¹ * e⁻¹ := fun a b c e => by
    rw [mul_inv_rev, su2NegOne_inv]
    calc a * (su2NegOne * b) * c⁻¹ * (e⁻¹ * su2NegOne)
        = (a * b * c⁻¹ * e⁻¹) * (su2NegOne * su2NegOne) := by
            rw [su2NegOne_mul_comm b, ← mul_assoc a b su2NegOne,
              mul_assoc (a * b) su2NegOne c⁻¹, su2NegOne_mul_comm c⁻¹,
              ← mul_assoc (a * b) c⁻¹ su2NegOne,
              mul_assoc (a * b * c⁻¹) su2NegOne (e⁻¹ * su2NegOne),
              ← mul_assoc su2NegOne e⁻¹ su2NegOne, su2NegOne_mul_comm e⁻¹,
              mul_assoc e⁻¹ su2NegOne su2NegOne,
              ← mul_assoc (a * b * c⁻¹) e⁻¹ (su2NegOne * su2NegOne)]
      _ = a * b * c⁻¹ * e⁻¹ := by rw [su2NegOne_mul_self, mul_one]
  rcases p with ⟨⟨x, y, z⟩, o⟩
  have heq : ∀ (e₀ e₁ e₂ e₃ : (spatialTorus3D L).Edge),
      e₀.2 = e₂.2 → (e₀.2 = d → coordOfSite L d e₀.1 = coordOfSite L d e₂.1) →
      e₁.2 = e₃.2 → (e₁.2 = d → coordOfSite L d e₁.1 = coordOfSite L d e₃.1) →
      centerFlipDir L d U e₀ * centerFlipDir L d U e₁ *
        (centerFlipDir L d U e₂)⁻¹ * (centerFlipDir L d U e₃)⁻¹ =
      U e₀ * U e₁ * (U e₂)⁻¹ * (U e₃)⁻¹ := by
    intro e₀ e₁ e₂ e₃ h02d h02c h13d h13c
    unfold centerFlipDir
    by_cases h0 : e₀.2 = d ∧ coordOfSite L d e₀.1 = 0
    · have h2 : e₂.2 = d ∧ coordOfSite L d e₂.1 = 0 :=
        ⟨h02d.symm.trans h0.1, (h02c h0.1).symm.trans h0.2⟩
      by_cases h1 : e₁.2 = d ∧ coordOfSite L d e₁.1 = 0
      · have h3 : e₃.2 = d ∧ coordOfSite L d e₃.1 = 0 :=
          ⟨h13d.symm.trans h1.1, (h13c h1.1).symm.trans h1.2⟩
        simp only [h0, h1, h2, h3]
        exact (hpair _ _ _ _).trans (hpair2 _ _ _ _)
      · have h3 : ¬ (e₃.2 = d ∧ coordOfSite L d e₃.1 = 0) :=
          fun h => h1 ⟨h13d.trans h.1, (h13c (h13d.trans h.1)).trans h.2⟩
        simp only [h0, h1, h2, h3, ↓reduceIte]
        exact hpair _ _ _ _
    · have h2 : ¬ (e₂.2 = d ∧ coordOfSite L d e₂.1 = 0) :=
        fun h => h0 ⟨h02d.trans h.1, (h02c (h02d.trans h.1)).trans h.2⟩
      by_cases h1 : e₁.2 = d ∧ coordOfSite L d e₁.1 = 0
      · have h3 : e₃.2 = d ∧ coordOfSite L d e₃.1 = 0 :=
          ⟨h13d.symm.trans h1.1, (h13c h1.1).symm.trans h1.2⟩
        simp only [h0, h1, h2, h3, ↓reduceIte]
        exact hpair2 _ _ _ _
      · have h3 : ¬ (e₃.2 = d ∧ coordOfSite L d e₃.1 = 0) :=
          fun h => h1 ⟨h13d.trans h.1, (h13c (h13d.trans h.1)).trans h.2⟩
        simp [h0, h1, h2, h3]
  unfold plaqHolonomy
  fin_cases o
  · refine heq _ _ _ _ rfl (fun hd => ?_) rfl (fun hd => ?_)
    · subst hd; rfl
    · subst hd; rfl
  · refine heq _ _ _ _ rfl (fun hd => ?_) rfl (fun hd => ?_)
    · subst hd; rfl
    · subst hd; rfl
  · refine heq _ _ _ _ rfl (fun hd => ?_) rfl (fun hd => ?_)
    · subst hd; rfl
    · subst hd; rfl

theorem wilsonTransferKernel_centerFlipDir (L : ℕ) [NeZero L] (β : ℝ) (d : Fin 3)
    (U V : SpatialConfig (spatialTorus3D L)) :
    wilsonTransferKernel (spatialTorus3D L) β (centerFlipDir L d U) (centerFlipDir L d V) =
      wilsonTransferKernel (spatialTorus3D L) β U V := by
  have hsp : ∀ W, spatialWilsonAction (spatialTorus3D L) (centerFlipDir L d W) =
      spatialWilsonAction (spatialTorus3D L) W := fun W => by
    unfold spatialWilsonAction
    refine Finset.sum_congr rfl fun p _ => by rw [plaqHolonomy_centerFlipDir]
  have hkin : interSliceKinetic (spatialTorus3D L) (centerFlipDir L d U) (centerFlipDir L d V) =
      interSliceKinetic (spatialTorus3D L) U V := by
    unfold interSliceKinetic centerFlipDir
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · congr 1
      rw [mul_inv_rev, su2NegOne_inv,
        su2NegOne_mul_comm (U e), mul_assoc (U e) su2NegOne ((V e)⁻¹ * su2NegOne),
        ← mul_assoc su2NegOne (V e)⁻¹ su2NegOne, su2NegOne_mul_comm (V e)⁻¹,
        mul_assoc (V e)⁻¹ su2NegOne su2NegOne, su2NegOne_mul_self, mul_one]
    · rfl
  unfold wilsonTransferKernel
  rw [hsp U, hsp V, hkin]

/-- **Exact `Z₂` Center-Flip Invariance of `E.ψ0` and `groundStateMeasure E` (`β ≥ 0`):** -/
theorem psi0_centerFlipDir (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (d : Fin 3) (U : SpatialConfig (spatialTorus3D L)) :
    E.ψ0 (centerFlipDir L d U) = E.ψ0 U :=
  principalEigenpair_psi0_symm_invariant hβ E (measurable_centerFlipDir L d)
    (measurePreserving_centerFlipDir L d) (wilsonTransferKernel_centerFlipDir L β d) U

theorem measurePreserving_groundStateMeasure_centerFlipDir (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (d : Fin 3) :
    MeasurePreserving (centerFlipDir L d) (groundStateMeasure E) (groundStateMeasure E) :=
  measurePreserving_groundStateMeasure_of_symm hβ E (measurable_centerFlipDir L d)
    (measurePreserving_centerFlipDir L d) (wilsonTransferKernel_centerFlipDir L β d)

/-- **Exact Equivariance of `spatialBlockMap b₁ L'` under `centerFlipDir`:**
`spatialBlockMap b₁ L' (centerFlipDir (b₁ * L') d U) = centerFlipDir L' d (spatialBlockMap b₁ L' U)`. -/
theorem spatialBlockMap_centerFlipDir (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] (d : Fin 3)
    (U : SpatialConfig (spatialTorus3D (b₁ * L'))) :
    spatialBlockMap b₁ L' (centerFlipDir (b₁ * L') d U) =
      centerFlipDir L' d (spatialBlockMap b₁ L' U) := by
  funext e_c
  rcases e_c with ⟨⟨X, Y, Z⟩, d'⟩
  -- Helper for segment product of length `n ≤ b₁` along direction `d'`.
  have hseg : ∀ (n : ℕ) (hn : n ≤ b₁),
      segProd (centerFlipDir (b₁ * L') d U) (scaleSite b₁ L' (X, Y, Z)) d' n =
        if d' = d ∧ coordOfSite L' d (X, Y, Z) = 0 ∧ 0 < n then
          su2NegOne * segProd U (scaleSite b₁ L' (X, Y, Z)) d' n
        else segProd U (scaleSite b₁ L' (X, Y, Z)) d' n := by
    intro n hn
    induction n with
    | zero => simp [segProd]
    | succ n ih =>
        simp only [segProd]
        rw [ih (Nat.le_of_succ_le hn)]
        have hb₁ : 0 < b₁ := Nat.pos_of_ne_zero (NeZero.ne b₁)
        have hL' : 0 < L' := Nat.pos_of_ne_zero (NeZero.ne L')
        -- Check whether the `n`-th step edge is on the `x_d = 0` hyperplane.
        have hstep_cond : (d' = d ∧ coordOfSite (b₁ * L') d
            (shiftSite (scaleSite b₁ L' (X, Y, Z)) d' n) = 0) ↔
            (d' = d ∧ coordOfSite L' d (X, Y, Z) = 0 ∧ n = 0) := by
          have haux : ∀ (x : Fin L'), scaleCoord b₁ L' x + Fin.ofNat (b₁ * L') n = 0 ↔ x = 0 ∧ n = 0 := by
            intro x
            constructor
            · intro h0
              have hval : (b₁ * x.val + n % (b₁ * L')) % (b₁ * L') = 0 := by
                have := congrArg Fin.val h0
                simpa [scaleCoord, Fin.ofNat, Fin.val_add, Fin.val_zero] using this
              have hn_lt : n < b₁ * L' := by nlinarith
              rw [Nat.mod_eq_of_lt hn_lt] at hval
              have hlt : b₁ * x.val + n < b₁ * L' := by nlinarith [x.isLt]
              rw [Nat.mod_eq_of_lt hlt] at hval
              exact ⟨Fin.ext (by simp only [Fin.val_zero]; nlinarith), by omega⟩
            · rintro ⟨rfl, rfl⟩
              apply Fin.ext; simp [scaleCoord, Fin.ofNat]
          constructor
          · rintro ⟨rfl, h0⟩
            refine ⟨rfl, ?_⟩
            fin_cases d'
            · exact (haux X).mp h0
            · exact (haux Y).mp h0
            · exact (haux Z).mp h0
          · rintro ⟨rfl, h0, rfl⟩
            refine ⟨rfl, ?_⟩
            fin_cases d'
            · exact (haux X).mpr ⟨h0, rfl⟩
            · exact (haux Y).mpr ⟨h0, rfl⟩
            · exact (haux Z).mpr ⟨h0, rfl⟩
        unfold centerFlipDir
        simp only [hstep_cond]
        by_cases hcond : d' = d ∧ coordOfSite L' d (X, Y, Z) = 0
        · rcases hcond with ⟨rfl, h0⟩
          by_cases hn0 : n = 0
          · subst hn0; simp [h0, segProd]
          · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
            simp only [h0, hn0, hpos, and_self, and_false, ↓reduceIte, Nat.succ_pos, mul_assoc]
        · have hnot1 : ¬ (d' = d ∧ coordOfSite L' d (X, Y, Z) = 0 ∧ 0 < n) := fun h => hcond ⟨h.1, h.2.1⟩
          have hnot2 : ¬ (d' = d ∧ coordOfSite L' d (X, Y, Z) = 0 ∧ n = 0) := fun h => hcond ⟨h.1, h.2.1⟩
          have hnot3 : ¬ (d' = d ∧ coordOfSite L' d (X, Y, Z) = 0 ∧ 0 < n + 1) := fun h => hcond ⟨h.1, h.2.1⟩
          simp only [hnot1, hnot2, hnot3, ↓reduceIte]
  have hb₁ : 0 < b₁ := Nat.pos_of_ne_zero (NeZero.ne b₁)
  change segProd (centerFlipDir (b₁ * L') d U) (scaleSite b₁ L' (X, Y, Z)) d' b₁ =
    centerFlipDir L' d (spatialBlockMap b₁ L' U) ((X, Y, Z), d')
  rw [hseg b₁ le_rfl]
  unfold centerFlipDir spatialBlockMap
  simp only [hb₁, and_true]

/-- **Headline Symmetry-Exclusion Theorem 1 (`Z₂` Center / Polyakov Toron Exclusion):**
On the actual 4D `SU(2)` Wilson law (`β ≥ 0`), EVERY `Z₂`-center-odd mode `φ`
(`φ (centerFlipDir (b₁ * L') d U) = - φ U`, i.e., every electric-flux / Polyakov toron slow mode)
has **identically zero `L²(groundStateMeasure E)` overlap** with BOTH `plaqPacket c` AND its
fibre-centered part `fiberCenteredObs E (plaqPacket c)`. -/
theorem plaqPacket_fiberCentered_orthog_centerOdd (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (d : Fin 3) (c : (spatialTorus3D (b₁ * L')).Plaq → ℝ)
    (φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    (hφ_odd : ∀ U, φ (centerFlipDir (b₁ * L') d U) = -φ U) :
    l2Inner (groundStateMeasure E) (plaqPacket (spatialTorus3D (b₁ * L')) c) φ = 0 ∧
      l2Inner (groundStateMeasure E) (fiberCenteredObs E (plaqPacket (spatialTorus3D (b₁ * L')) c)) φ = 0 := by
  have hmp := measurePreserving_groundStateMeasure_centerFlipDir hβ E d
  have hf_even : ∀ U, plaqPacket (spatialTorus3D (b₁ * L')) c (centerFlipDir (b₁ * L') d U) =
      plaqPacket (spatialTorus3D (b₁ * L')) c U := fun U => by
    unfold plaqPacket
    refine Finset.sum_congr rfl fun p _ => by rw [plaqHolonomy_centerFlipDir]
  constructor
  · exact l2Inner_eq_zero_of_even_odd E hmp _ φ (Eventually.of_forall hf_even) (Eventually.of_forall hφ_odd)
  · exact l2Inner_fiberCentered_orthog_odd E hmp (measurable_centerFlipDir L' d)
      (spatialBlockMap_centerFlipDir b₁ L' d)
      ⟨centerFlipDir (b₁ * L') d, measurable_centerFlipDir _ d,
        centerFlipDir_involutive _ d, centerFlipDir_involutive _ d⟩
      ⟨centerFlipDir L' d, measurable_centerFlipDir _ d,
        centerFlipDir_involutive _ d, centerFlipDir_involutive _ d⟩
      (plaqPacket (spatialTorus3D (b₁ * L')) c) φ hf_even hφ_odd

end CenterFlipExclusion

-- ============================================================================
-- Section 3: Exact `FiberGauge` and Zero-Momentum (`p = 0`) Exclusions
-- ============================================================================

section FiberGaugeAndTranslationExclusion

variable {L b₁ L' : ℕ} [NeZero L] [NeZero b₁] [NeZero L'] {β : ℝ}

/-- Plaquette packets are exact-pointwise gauge-invariant under `gaugeAct`. -/
lemma plaqPacket_gauge_invariant (S : SpatialSlice) (c : S.Plaq → ℝ)
    (g : GaugeGroup S) (U : SpatialConfig S) :
    plaqPacket S c (gaugeAct S g U) = plaqPacket S c U := by
  unfold plaqPacket
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [halfReTr_plaqHolonomy_gauge_invariant]

/-- **Headline Symmetry-Exclusion Theorem 2 (`FiberGauge` Exclusion):**
For any fibre gauge transformation `g : FiberGauge b₁ L'`, `fiberCenteredObs E (plaqPacket c)` has
identically zero `L²(groundStateMeasure E)` overlap with any `g`-odd mode `φ`. -/
theorem plaqPacket_fiberCentered_orthog_fiberGaugeOdd (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (g : FiberGauge b₁ L') (c : (spatialTorus3D (b₁ * L')).Plaq → ℝ)
    (φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    (hφ_odd : ∀ U, φ (gaugeAct (spatialTorus3D (b₁ * L')) g.1 U) = -φ U) :
    l2Inner (groundStateMeasure E) (fiberCenteredObs E (plaqPacket (spatialTorus3D (b₁ * L')) c)) φ = 0 := by
  have hmp : MeasurePreserving (gaugeAct (spatialTorus3D (b₁ * L')) g.1)
      (groundStateMeasure E) (groundStateMeasure E) :=
    measurePreserving_groundStateMeasure_of_symm hβ E
      (measurable_gaugeAct _ g.1) (measurePreserving_gaugeAct _ g.1)
      (wilsonTransferKernel_gauge_invariant _ β g.1)
  have hf_even : ∀ U, plaqPacket (spatialTorus3D (b₁ * L')) c
      (gaugeAct (spatialTorus3D (b₁ * L')) g.1 U) = plaqPacket (spatialTorus3D (b₁ * L')) c U :=
    fun U => plaqPacket_gauge_invariant _ c g.1 U
  have hinter : ∀ U, spatialBlockMap b₁ L' (gaugeAct (spatialTorus3D (b₁ * L')) g.1 U) =
      id (spatialBlockMap b₁ L' U) := fun U => spatialBlockMap_fiberGaugeAct b₁ L' g U
  exact l2Inner_fiberCentered_orthog_odd E hmp measurable_id hinter
    ⟨gaugeAct _ (fun x => (g.1 x)⁻¹), measurable_gaugeAct _ _,
      fun U => by funext e; unfold gaugeAct; group,
      fun U => by funext e; unfold gaugeAct; group⟩
    ⟨id, measurable_id, fun _ => rfl, fun _ => rfl⟩
    (plaqPacket (spatialTorus3D (b₁ * L')) c) φ hf_even hφ_odd

/-- Spatial translation on `spatialTorus3D L` by `v : Fin L × Fin L × Fin L`. -/
def translateSite (L : ℕ) [NeZero L] (v x : Fin L × Fin L × Fin L) : Fin L × Fin L × Fin L :=
  (x.1 + v.1, x.2.1 + v.2.1, x.2.2 + v.2.2)

def translateSlice (L : ℕ) [NeZero L] (v : Fin L × Fin L × Fin L)
    (U : SpatialConfig (spatialTorus3D L)) : SpatialConfig (spatialTorus3D L) :=
  fun e => U (translateSite L v e.1, e.2)

lemma measurable_translateSlice (L : ℕ) [NeZero L] (v : Fin L × Fin L × Fin L) :
    Measurable (translateSlice L v) := by
  rw [measurable_pi_iff]; intro e; exact measurable_pi_apply (translateSite L v e.1, e.2)

lemma measurePreserving_translateSlice (L : ℕ) [NeZero L] (v : Fin L × Fin L × Fin L) :
    MeasurePreserving (translateSlice L v)
      (sliceHaar (spatialTorus3D L)) (sliceHaar (spatialTorus3D L)) := by
  unfold sliceHaar translateSlice
  let e_equiv : (spatialTorus3D L).Edge ≃ (spatialTorus3D L).Edge :=
    { toFun := fun e => (translateSite L v e.1, e.2)
      invFun := fun e => ((e.1.1 - v.1, e.1.2.1 - v.2.1, e.1.2.2 - v.2.2), e.2)
      left_inv := fun ⟨⟨x, y, z⟩, d⟩ => by simp [translateSite]
      right_inv := fun ⟨⟨x, y, z⟩, d⟩ => by simp [translateSite] }
  have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : (spatialTorus3D L).Edge => su2Haar) e_equiv.symm
  have hfun : (fun (U : SpatialConfig (spatialTorus3D L)) (e : (spatialTorus3D L).Edge) =>
      U (translateSite L v e.1, e.2)) =
    ⇑(MeasurableEquiv.piCongrLeft (fun _ : (spatialTorus3D L).Edge => SU2Mat) e_equiv.symm) := by
    funext U e
    change U (translateSite L v e.1, e.2) =
      (Equiv.piCongrLeft (fun _ : (spatialTorus3D L).Edge => SU2Mat) e_equiv.symm) U e
    simp [Equiv.piCongrLeft_apply, e_equiv]
  rw [hfun]
  exact hmp

lemma wilsonTransferKernel_translateSlice (L : ℕ) [NeZero L] (β : ℝ) (v : Fin L × Fin L × Fin L)
    (U V : SpatialConfig (spatialTorus3D L)) :
    wilsonTransferKernel (spatialTorus3D L) β (translateSlice L v U) (translateSlice L v V) =
      wilsonTransferKernel (spatialTorus3D L) β U V := by
  let p_equiv : (spatialTorus3D L).Plaq ≃ (spatialTorus3D L).Plaq :=
    { toFun := fun p => (translateSite L v p.1, p.2)
      invFun := fun p => ((p.1.1 - v.1, p.1.2.1 - v.2.1, p.1.2.2 - v.2.2), p.2)
      left_inv := fun ⟨⟨x, y, z⟩, o⟩ => by simp [translateSite]
      right_inv := fun ⟨⟨x, y, z⟩, o⟩ => by simp [translateSite] }
  let e_equiv : (spatialTorus3D L).Edge ≃ (spatialTorus3D L).Edge :=
    { toFun := fun e => (translateSite L v e.1, e.2)
      invFun := fun e => ((e.1.1 - v.1, e.1.2.1 - v.2.1, e.1.2.2 - v.2.2), e.2)
      left_inv := fun ⟨⟨x, y, z⟩, d⟩ => by simp [translateSite]
      right_inv := fun ⟨⟨x, y, z⟩, d⟩ => by simp [translateSite] }
  have hplaq : ∀ W p, plaqHolonomy (spatialTorus3D L) (translateSlice L v W) p =
      plaqHolonomy (spatialTorus3D L) W (p_equiv p) := fun W ⟨⟨x, y, z⟩, o⟩ => by
    change plaqHolonomy (spatialTorus3D L) (translateSlice L v W) ((x, y, z), o) =
      plaqHolonomy (spatialTorus3D L) W (translateSite L v (x, y, z), o)
    unfold plaqHolonomy translateSlice translateSite spatialTorus3D
    fin_cases o <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, add_right_comm]
  have hsp : ∀ W, spatialWilsonAction (spatialTorus3D L) (translateSlice L v W) =
      spatialWilsonAction (spatialTorus3D L) W := fun W => by
    unfold spatialWilsonAction
    simp_rw [hplaq W]
    exact Fintype.sum_equiv p_equiv _ _ (fun _ => rfl)
  have hkin : interSliceKinetic (spatialTorus3D L) (translateSlice L v U) (translateSlice L v V) =
      interSliceKinetic (spatialTorus3D L) U V := by
    unfold interSliceKinetic translateSlice
    exact Fintype.sum_equiv e_equiv _ _ (fun _ => rfl)
  unfold wilsonTransferKernel
  rw [hsp U, hsp V, hkin]

theorem measurePreserving_groundStateMeasure_translateSlice (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (v : Fin L × Fin L × Fin L) :
    MeasurePreserving (translateSlice L v) (groundStateMeasure E) (groundStateMeasure E) :=
  measurePreserving_groundStateMeasure_of_symm hβ E (measurable_translateSlice L v)
    (measurePreserving_translateSlice L v) (wilsonTransferKernel_translateSlice L β v)

/-- **Concrete Renormalized (Vacuum-Subtracted) Spatial-Difference Plaquette Packet:**
`diffPlaqPacket L c v U := plaqPacket c U - plaqPacket c (translateSlice L v U)`. -/
def diffPlaqPacket (L : ℕ) [NeZero L] (c : (spatialTorus3D L).Plaq → ℝ)
    (v : Fin L × Fin L × Fin L) : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) where
  toFun U := plaqPacket (spatialTorus3D L) c U - plaqPacket (spatialTorus3D L) c (translateSlice L v U)
  measurable' := (plaqPacket _ c).measurable'.sub
    ((plaqPacket _ c).measurable'.comp (measurable_translateSlice L v))
  bounded' := by
    obtain ⟨M, hM⟩ := (plaqPacket (spatialTorus3D L) c).bounded'
    refine ⟨2 * max M 0, fun U => ?_⟩
    have ha := abs_sub (plaqPacket (spatialTorus3D L) c U)
      (plaqPacket (spatialTorus3D L) c (translateSlice L v U))
    have h1 : |plaqPacket (spatialTorus3D L) c U| ≤ max M 0 := (hM _).trans (le_max_left M 0)
    have h2 : |plaqPacket (spatialTorus3D L) c (translateSlice L v U)| ≤ max M 0 :=
      (hM _).trans (le_max_left M 0)
    linarith

/-- **Exact `p = 0` (Translation-Invariant) Exclusion for `diffPlaqPacket`:**
On the actual 4D `SU(2)` Wilson law (`β ≥ 0`), `diffPlaqPacket` has **identically zero `L²(π)` overlap**
with EVERY translation-invariant (`p = 0`) mode `φ` (including the constant vacuum `1`). -/
theorem diffPlaqPacket_orthog_transInv (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (c : (spatialTorus3D L).Plaq → ℝ) (v : Fin L × Fin L × Fin L)
    (φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    (hφ_inv : ∀ U, φ (translateSlice L v U) = φ U) :
    l2Inner (groundStateMeasure E) (diffPlaqPacket L c v) φ = 0 := by
  have hmp := measurePreserving_groundStateMeasure_translateSlice hβ E v
  unfold l2Inner diffPlaqPacket
  have hsub : (fun U => (plaqPacket (spatialTorus3D L) c U -
        plaqPacket (spatialTorus3D L) c (translateSlice L v U)) * φ U) =
      fun U => plaqPacket (spatialTorus3D L) c U * φ U -
        plaqPacket (spatialTorus3D L) c (translateSlice L v U) * φ (translateSlice L v U) := by
    funext U; rw [hφ_inv U]; ring
  change ∫ U, (plaqPacket (spatialTorus3D L) c U -
      plaqPacket (spatialTorus3D L) c (translateSlice L v U)) * φ U ∂(groundStateMeasure E) = 0
  rw [hsub]
  have h1 : Integrable (fun U => plaqPacket (spatialTorus3D L) c U * φ U) (groundStateMeasure E) :=
    (memLp_boundedObs (μ := groundStateMeasure E) (plaqPacket _ c)).integrable_mul
      (memLp_boundedObs (μ := groundStateMeasure E) φ)
  have h2 : Integrable (fun U => plaqPacket (spatialTorus3D L) c (translateSlice L v U) *
      φ (translateSlice L v U)) (groundStateMeasure E) :=
    ((memLp_boundedObs (μ := groundStateMeasure E) (plaqPacket _ c)).comp_measurePreserving hmp).integrable_mul
      ((memLp_boundedObs (μ := groundStateMeasure E) φ).comp_measurePreserving hmp)
  have hchg : ∫ U, plaqPacket (spatialTorus3D L) c (translateSlice L v U) *
        φ (translateSlice L v U) ∂(groundStateMeasure E) =
      ∫ U, plaqPacket (spatialTorus3D L) c U * φ U ∂(groundStateMeasure E) := by
    have hm : Measurable (fun U => plaqPacket (spatialTorus3D L) c U * φ U) :=
      (plaqPacket _ c).measurable'.mul φ.measurable'
    rw [← integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable, hmp.map_eq]
  rw [integral_sub h1 h2, hchg, sub_self]

/-- `diffPlaqPacket` also inherits exact `Z₂` center-odd (toron) exclusion! -/
theorem diffPlaqPacket_fiberCentered_orthog_centerOdd (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (d : Fin 3) (c : (spatialTorus3D (b₁ * L')).Plaq → ℝ)
    (v : Fin (b₁ * L') × Fin (b₁ * L') × Fin (b₁ * L'))
    (φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    (hφ_odd : ∀ U, φ (centerFlipDir (b₁ * L') d U) = -φ U) :
    l2Inner (groundStateMeasure E) (fiberCenteredObs E (diffPlaqPacket (b₁ * L') c v)) φ = 0 := by
  have hmp := measurePreserving_groundStateMeasure_centerFlipDir hβ E d
  have hcomm : ∀ U, plaqPacket (spatialTorus3D (b₁ * L')) c
      (translateSlice (b₁ * L') v (centerFlipDir (b₁ * L') d U)) =
      plaqPacket (spatialTorus3D (b₁ * L')) c (translateSlice (b₁ * L') v U) := fun U => by
    -- `plaqHolonomy (translateSlice v (centerFlipDir d U)) p = plaqHolonomy (centerFlipDir d U) (translate p) = plaqHolonomy U (translate p)`!
    unfold plaqPacket
    refine Finset.sum_congr rfl fun ⟨⟨x, y, z⟩, o⟩ _ => ?_
    have htr : ∀ W, plaqHolonomy (spatialTorus3D (b₁ * L')) (translateSlice (b₁ * L') v W) ((x, y, z), o) =
        plaqHolonomy (spatialTorus3D (b₁ * L')) W (translateSite (b₁ * L') v (x, y, z), o) := fun W => by
      unfold plaqHolonomy translateSlice translateSite spatialTorus3D
      fin_cases o <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, add_right_comm]
    rw [htr (centerFlipDir (b₁ * L') d U), plaqHolonomy_centerFlipDir, ← htr U]
  have hf_even : ∀ U, diffPlaqPacket (b₁ * L') c v (centerFlipDir (b₁ * L') d U) =
      diffPlaqPacket (b₁ * L') c v U := fun U => by
    change plaqPacket _ c (centerFlipDir _ d U) - plaqPacket _ c (translateSlice _ v (centerFlipDir _ d U)) =
      plaqPacket _ c U - plaqPacket _ c (translateSlice _ v U)
    have h1 : plaqPacket (spatialTorus3D (b₁ * L')) c (centerFlipDir (b₁ * L') d U) =
        plaqPacket (spatialTorus3D (b₁ * L')) c U := by
      unfold plaqPacket; refine Finset.sum_congr rfl fun p _ => by rw [plaqHolonomy_centerFlipDir]
    rw [h1, hcomm U]
  exact l2Inner_fiberCentered_orthog_odd E hmp (measurable_centerFlipDir L' d)
    (spatialBlockMap_centerFlipDir b₁ L' d)
    ⟨centerFlipDir (b₁ * L') d, measurable_centerFlipDir _ d,
      centerFlipDir_involutive _ d, centerFlipDir_involutive _ d⟩
    ⟨centerFlipDir L' d, measurable_centerFlipDir _ d,
      centerFlipDir_involutive _ d, centerFlipDir_involutive _ d⟩
    (diffPlaqPacket (b₁ * L') c v) φ hf_even hφ_odd

end FiberGaugeAndTranslationExclusion

-- ============================================================================
-- Section 4: Quantitative Survivor-Overlap Bound at `k ≈ s/a` & Falsification
-- ============================================================================

section SurvivorOverlapBound

variable {b₁ L' : ℕ} [NeZero b₁] [NeZero L'] {β : ℝ}

/-- Cauchy–Schwarz on `BoundedMeasurableObs` for `l2Inner` and `l2NormSq`. -/
lemma l2Inner_sq_le_l2NormSq_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : BoundedMeasurableObs Ω) :
    (l2Inner μ f g) ^ 2 ≤ l2NormSq μ f * l2NormSq μ g := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * l2NormSq μ g - 2 * t * l2Inner μ f g + l2NormSq μ f := by
    intro t
    have hnn : 0 ≤ ∫ x, (f x - t * g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have h1 : Integrable (fun x => (f x) ^ 2) μ := (memLp_boundedObs (μ := μ) f).integrable_sq
    have h2 : Integrable (fun x => (g x) ^ 2) μ := (memLp_boundedObs (μ := μ) g).integrable_sq
    have h3 : Integrable (fun x => f x * g x) μ :=
      (memLp_boundedObs (μ := μ) f).integrable_mul (memLp_boundedObs (μ := μ) g)
    have hexp : (fun x => (f x - t * g x) ^ 2) =
        fun x => ((t ^ 2 * (g x) ^ 2) - (2 * t * (f x * g x))) + (f x) ^ 2 := by
      funext x; ring
    rw [hexp] at hnn
    have h12 : Integrable (fun x => t ^ 2 * (g x) ^ 2 - 2 * t * (f x * g x)) μ :=
      (h2.const_mul (t ^ 2)).sub (h3.const_mul (2 * t))
    rw [integral_add h12 h1, integral_sub (h2.const_mul (t ^ 2)) (h3.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  by_cases hg : l2NormSq μ g = 0
  · rw [hg, mul_zero]
    by_contra hpos
    push Not at hpos
    have hne : l2Inner μ f g ≠ 0 := fun h0 => by rw [h0] at hpos; linarith
    have hq := hquad ((l2NormSq μ f + 1) / (2 * l2Inner μ f g))
    rw [hg, mul_zero, zero_sub] at hq
    have hsimp : 2 * ((l2NormSq μ f + 1) / (2 * l2Inner μ f g)) * l2Inner μ f g =
        l2NormSq μ f + 1 := by field_simp [hne]
    linarith
  · have hg_pos : 0 < l2NormSq μ g :=
      lt_of_le_of_ne (l2NormSq_nonneg μ g) (Ne.symm hg)
    have hq := hquad (l2Inner μ f g / l2NormSq μ g)
    have hmul := mul_nonneg hq hg_pos.le
    have hsimp : ((l2Inner μ f g / l2NormSq μ g) ^ 2 * l2NormSq μ g -
        2 * (l2Inner μ f g / l2NormSq μ g) * l2Inner μ f g + l2NormSq μ f) * l2NormSq μ g =
        l2NormSq μ f * l2NormSq μ g - (l2Inner μ f g) ^ 2 := by
      field_simp [hg]; ring
    linarith

lemma doobMarkovOp_pow_eigen {S : SpatialSlice}
    (E : PrincipalEigenpair S β) (k : ℕ)
    (φ : BoundedMeasurableObs (SpatialConfig S)) {lam : ℝ}
    (heig : doobMarkovOp E φ = lam • φ) :
    (doobMarkovOp E)^[k] φ = (lam ^ k) • φ := by
  induction k with
  | zero => ext U; change φ U = 1 * φ U; ring
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, heig, smul_smul, mul_comm, pow_succ']

/-- **Bessel Lower Bound on `‖P^k f‖²` from Any Surviving Normalized Eigenmode `φ`:**
`(l2Inner π f φ)² · lam^{2k} ≤ l2NormSq π ((doobMarkovOp E)^[k] f)`. -/
theorem survivor_eigenmode_bessel_lower {S : SpatialSlice}
    (E : PrincipalEigenpair S β) (k : ℕ)
    (f φ : BoundedMeasurableObs (SpatialConfig S)) {lam : ℝ}
    (hnorm : l2NormSq (groundStateMeasure E) φ = 1)
    (heig : doobMarkovOp E φ = lam • φ) :
    (l2Inner (groundStateMeasure E) f φ) ^ 2 * lam ^ (2 * k) ≤
      l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[k] f) := by
  have hcs := l2Inner_sq_le_l2NormSq_mul (groundStateMeasure E) ((doobMarkovOp E)^[k] f) φ
  rw [hnorm, mul_one] at hcs
  have hsa : l2Inner (groundStateMeasure E) ((doobMarkovOp E)^[k] f) φ =
      lam ^ k * l2Inner (groundStateMeasure E) f φ := by
    rw [← doobMarkovOp_pow_selfAdjoint E k f φ, doobMarkovOp_pow_eigen E k φ heig]
    unfold l2Inner; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change f U * (lam ^ k * φ U) = lam ^ k * (f U * φ U); ring
  rw [hsa, mul_pow, ← pow_mul, mul_comm k 2] at hcs
  linarith

/-- **Quantitative Survivor-Overlap Lower Bound on `kStepFiberTemporalGain`:**
For ANY bounded measurable `f` (e.g., `diffPlaqPacket`), its fibre-centered part
`f_fib := fiberCenteredObs E f`, and ANY surviving normalized eigenmode `φ` (`P φ = lam • φ`):
`(l2Inner π f_fib φ)² · lam^{2k} ≤ kStepFiberTemporalGain E k f_fib` unconditionally on the
actual 4D `SU(2)` Wilson law! -/
theorem kStepTemporalGain_ge_survivor_overlap_sq
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β) (k : ℕ)
    (f φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) {lam : ℝ}
    (hnorm : l2NormSq (groundStateMeasure E) φ = 1)
    (heig : doobMarkovOp E φ = lam • φ) :
    (l2Inner (groundStateMeasure E) (fiberCenteredObs E f) φ) ^ 2 * lam ^ (2 * k) ≤
      kStepFiberTemporalGain E k (fiberCenteredObs E f) := by
  have hbes := survivor_eigenmode_bessel_lower E k (fiberCenteredObs E f) φ hnorm heig
  have hgain := l2NormSq_doobPow_le_kStepFiberTemporalGain E k (fiberCenteredObs E f)
    (condExp_fiberCenteredObs_eq_zero_ae E k f)
  exact hbes.trans hgain

/-- **Quantitative Survivor-Overlap Upper Bound from Native First-Difference Contraction:**
If `(1 - ρsq) * ‖f_fib‖² ≤ doobDissip E (2 * k) f_fib`, then every surviving normalized eigenmode
`φ` (`P φ = lam • φ`) satisfies `(l2Inner π f_fib φ)² · lam^{2k} ≤ ρsq * ‖f_fib‖²`.
Conversely, any surviving `Z₂`-even, gauge-invariant, `p ≠ 0` eigenmode violating this bound
**falsifies** both the native first-difference contraction and
`kStepFiberTemporalGain E k f_fib ≤ ρsq * kStepFiberVarAvg E k f_fib`. -/
theorem survivor_overlap_le_of_kStep_dissip
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β) (k : ℕ)
    (f φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) {lam ρsq : ℝ}
    (hnorm : l2NormSq (groundStateMeasure E) φ = 1)
    (heig : doobMarkovOp E φ = lam • φ)
    (hdissip : (1 - ρsq) * l2NormSq (groundStateMeasure E) (fiberCenteredObs E f) ≤
      doobDissip E (2 * k) (fiberCenteredObs E f)) :
    (l2Inner (groundStateMeasure E) (fiberCenteredObs E f) φ) ^ 2 * lam ^ (2 * k) ≤
      ρsq * l2NormSq (groundStateMeasure E) (fiberCenteredObs E f) := by
  have hbes := survivor_eigenmode_bessel_lower E k (fiberCenteredObs E f) φ hnorm heig
  have hD : doobDissip E (2 * k) (fiberCenteredObs E f) =
      l2NormSq (groundStateMeasure E) (fiberCenteredObs E f) -
        l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[k] (fiberCenteredObs E f)) := by
    unfold doobDissip
    have hsub := l2Inner_sub_right (groundStateMeasure E) (fiberCenteredObs E f)
      (fiberCenteredObs E f) ((doobMarkovOp E)^[2 * k] (fiberCenteredObs E f))
    rw [PhysicalWilsonTransferOperator.l2Inner_self_eq_l2NormSq] at hsub; rw [hsub]
    have h2k : (doobMarkovOp E)^[2 * k] (fiberCenteredObs E f) =
        (doobMarkovOp E)^[k] ((doobMarkovOp E)^[k] (fiberCenteredObs E f)) := by
      rw [two_mul, Function.iterate_add_apply]
    rw [h2k, doobMarkovOp_pow_selfAdjoint E k (fiberCenteredObs E f)
      ((doobMarkovOp E)^[k] (fiberCenteredObs E f)),
      PhysicalWilsonTransferOperator.l2Inner_self_eq_l2NormSq]
  linarith

theorem survivor_slow_mode_falsifies_kStep_contraction
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β) (k : ℕ)
    (f φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) {lam ρsq : ℝ}
    (hnorm : l2NormSq (groundStateMeasure E) φ = 1)
    (heig : doobMarkovOp E φ = lam • φ)
    (hviol : ρsq * l2NormSq (groundStateMeasure E) (fiberCenteredObs E f) <
      (l2Inner (groundStateMeasure E) (fiberCenteredObs E f) φ) ^ 2 * lam ^ (2 * k)) :
    ¬ ((1 - ρsq) * l2NormSq (groundStateMeasure E) (fiberCenteredObs E f) ≤
        doobDissip E (2 * k) (fiberCenteredObs E f)) ∧
    ¬ (kStepFiberTemporalGain E k (fiberCenteredObs E f) ≤
        ρsq * kStepFiberVarAvg E k (fiberCenteredObs E f)) := by
  constructor
  · intro hdissip
    have hle := survivor_overlap_le_of_kStep_dissip E k f φ hnorm heig hdissip
    linarith
  · intro hgain
    have hvar := kStepFiberVarAvg_eq_l2NormSq_of_fiberCentered E k (fiberCenteredObs E f)
      (condExp_fiberCenteredObs_eq_zero_ae E k f)
    have hlb := kStepTemporalGain_ge_survivor_overlap_sq E k f φ hnorm heig
    rw [hvar] at hgain
    linarith

end SurvivorOverlapBound

end

#print axioms principalEigenpair_psi0_symm_invariant
#print axioms measurePreserving_groundStateMeasure_of_symm
#print axioms condExp_fiberCenteredObs_eq_zero_ae
#print axioms plaqHolonomy_centerFlipDir
#print axioms spatialBlockMap_centerFlipDir
#print axioms plaqPacket_fiberCentered_orthog_centerOdd
#print axioms plaqPacket_fiberCentered_orthog_fiberGaugeOdd
#print axioms diffPlaqPacket_orthog_transInv
#print axioms diffPlaqPacket_fiberCentered_orthog_centerOdd
#print axioms survivor_eigenmode_bessel_lower
#print axioms kStepTemporalGain_ge_survivor_overlap_sq
#print axioms survivor_overlap_le_of_kStep_dissip
#print axioms survivor_slow_mode_falsifies_kStep_contraction

end MathIR.YM.SU2WilsonPacketSlowModeExclusion
