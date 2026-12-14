/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# 3D Spatial-Gibbs Joint Reference Pushforward, Independent Refresh, and Exact Doob/Spatial-Gibbs Density

Lean 4.32.0 / MathIR (`scope: exploratory_research`).

## What This Module Establishes

For every 3D spatial torus `spatialTorus3D L` (`L ≥ 1`), every coupling `β : ℝ`,
every smearing depth `n : ℕ`, every smearing weight `α : ℝ`, and every principal
eigenpair `E : PrincipalEigenpair (spatialTorus3D L) β` of the temporal-gauge SU(2)
Wilson transfer operator:

1. **Actual 3D spatial Gibbs slice probability law (`spatialGibbsMeasure S β`):**
   - `spatialGibbsWeight S β U := Real.exp (β * spatialWilsonAction S U)`
   - `spatialGibbsZ S β := ∫ U, spatialGibbsWeight S β U ∂(sliceHaar S)` (`0 < spatialGibbsZ S β`)
   - `spatialGibbsDensity S β U := spatialGibbsWeight S β U / spatialGibbsZ S β`
   - `spatialGibbsMeasure S β := (sliceHaar S).withDensity (ENNReal.ofReal ∘ spatialGibbsDensity S β)`
     (`IsProbabilityMeasure`, exact Bochner change-of-measure `integral_spatialGibbsMeasure`,
     and explicit finite-volume two-sided bounds `exp(-6 |β| L³) ≤ spatialGibbsDensity ≤ exp(6 |β| L³)`).

2. **Joint reference pushforward & independent-refresh dynamics (`jointRefMeasure`, `indepRefreshOp`):**
   - `jointRefMeasure L β n α := (spatialGibbsMeasure (spatialTorus3D L) β).map (zeroModeFull n α)`
     (`IsProbabilityMeasure`).
   - `indepRefreshOp ν_ref g := (∫ y, g y ∂ν_ref) • 1` (the simplest reference dynamics on
     the joint pushforward).
   - `indepRefreshDirichlet ν_ref g := probVar ν_ref g - probVar ν_ref (indepRefreshOp ν_ref g)`
     is proved identically equal to `probVar ν_ref g` (`indepRefreshDirichlet_eq_probVar`,
     reference contraction `θ_ref = 0`, spectral gap `= 1`).

3. **Exact finite-volume Doob / spatial-Gibbs density and conditional-expectation pushforward:**
   - Exact slice-level Radon–Nikodym density of `groundStateMeasure E` relative to
     `spatialGibbsMeasure S β`:
     `doobToSpatialGibbsDensity E U := spatialGibbsZ S β * (E.ψ0 U)^2 / spatialGibbsWeight S β U`
     (`groundStateMeasure_eq_withDensity_spatialGibbs`, `integral_groundStateMeasure_eq_spatialGibbs`).
   - Exact finite-volume two-sided sandwich on `spatialTorus3D L`:
     `exp(-30 |β| L³) ≤ doobToSpatialGibbsDensity E U ≤ exp(30 |β| L³)`
     (`doobToSpatialGibbsDensity_sandwich`), lifting directly to
     `ENNReal.ofReal (exp(-30 |β| L³)) • spatialGibbsMeasure ≤ groundStateMeasure E ≤ ENNReal.ofReal (exp(30 |β| L³)) • spatialGibbsMeasure`
     and to the pushforward measures `jointRefMeasure` vs. `Measure.map (zeroModeFull n α) (groundStateMeasure E)`.
   - Exact conditional-expectation pushforward identity:
     with `μ_G := spatialGibbsMeasure (spatialTorus3D L) β` and
     `m_Z := MeasurableSpace.comap (zeroModeFull n α) inferInstance`,
     1. `map_groundState_real_eq_setIntegral_condExp`: for a measurable coordinate set, its
        Wilson probability is the integral of the conditional density over its preimage.
     2. `map_groundState_ac_jointRef`:
        `Measure.map (zeroModeFull n α) (groundStateMeasure E) ≪ jointRefMeasure L β n α`.
     3. `pushforwardDoobDensity_comp_ae_eq_condExp`:
        the Radon–Nikodym derivative
        `pushforwardDoobDensity E n α := (Measure.map (zeroModeFull n α) (groundStateMeasure E)).rnDeriv (jointRefMeasure L β n α)`
        satisfies
        `∀ᵐ U ∂μ_G, (pushforwardDoobDensity E n α (zeroModeFull n α U)).toReal = μ_G[doobToSpatialGibbsDensity E | m_Z] U`.

4. **Wiring into `ZeroModeH2` & isolation of the two open cutoff-uniform tests:**
   - `zeroModeH2_of_jointRef_density_and_dirichlet`: wires `jointRefMeasure L β n α` and
     `indepRefreshDirichlet` directly into `R2ZeroModeH2ChangeOfMeasureBridge.zeroModeH2_of_dirichlet_change_of_measure`.
   - **Open Test 1 (`JointRefMedianBandNoncollapse`):** at a given scale this assumes lower
     probability bounds on a supplied measurable set and its complement.
     `probVar_bandIndicator_ge_of_medianBand` gives the indicator variance bound `p_lo * p_hi`.
     A physically specified band and uniform probability bounds across cutoffs remain inputs.
   - **Open Test 2 (`JointRefTwoTimeDirichletComparison`):** explicit separate one-time upper
     density + matched two-time Dirichlet comparison against `indepRefreshDirichlet`
     (`probVar (jointRefMeasure L β n α)`).

## What This Module Does NOT Establish

- It does **not** prove cutoff-uniform (`a → 0⁺, L → ∞`) noncollapse (`JointRefMedianBandNoncollapse`)
  of `jointRefMeasure L β n α`.
- It does **not** prove cutoff-uniform one-time upper density `c_hi1` or matched two-time
  Dirichlet comparison `c_lo2` (`JointRefTwoTimeDirichletComparison`); the finite-volume
  density bounds proved here scale as `exp(±30 |β| L³)` and degrade exponentially with volume.
- It does **not** prove `sliceHaar ((zeroModeFull n α)⁻¹' toronVariety) = 0` or its Wilson lift
  (owned separately by `SU2WilsonToronNullSetBridge`).
- It does **not** establish a continuum limit or 4D SU(2) Yang–Mills mass gap, and makes no
  claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.R2ZeroModeH2ChangeOfMeasureBridge
import MathIR.YM.R2ZeroModeH2OddWitnessVarianceBridge

set_option maxHeartbeats 400000
set_option autoImplicit false

namespace MathIR.YM.SU2SpatialGibbsJointReference

open MeasureTheory Filter Topology
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.BridgeOneCentreEvenInvariance
open MathIR.YM.R2ZeroModeCoordinate
open MathIR.YM.R2ZeroModeH2
open MathIR.YM.R2Assembly
open MathIR.YM.R2ZeroModeSplitDischarge
open MathIR.YM.R2ZeroModeH2CoarseTransitionBridge
open MathIR.YM.R2ZeroModeH2CompressedOperatorBridge
open MathIR.YM.R2ZeroModeH2ChangeOfMeasureBridge
open MathIR.YM.R2ZeroModeH2OddWitnessVarianceBridge

noncomputable section

-- ============================================================================
-- Section 1: Actual 3D Spatial Gibbs Slice Probability Law
-- ============================================================================

section SpatialGibbs

variable (S : SpatialSlice) (β : ℝ)

/-- Unnormalized spatial Gibbs Boltzmann weight `exp(β · S_spatial(U))`. -/
def spatialGibbsWeight (U : SpatialConfig S) : ℝ :=
  Real.exp (β * spatialWilsonAction S U)

lemma spatialGibbsWeight_pos (U : SpatialConfig S) : 0 < spatialGibbsWeight S β U :=
  Real.exp_pos _

lemma continuous_spatialGibbsWeight : Continuous (spatialGibbsWeight S β) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_spatialWilsonAction S))

lemma measurable_spatialGibbsWeight : Measurable (spatialGibbsWeight S β) :=
  (continuous_spatialGibbsWeight S β).measurable

lemma spatialWilsonAction_abs_le (U : SpatialConfig S) :
    |spatialWilsonAction S U| ≤ (Fintype.card S.Plaq : ℝ) := by
  unfold spatialWilsonAction
  calc
    |∑ p : S.Plaq, halfReTr (plaqHolonomy S U p)|
        ≤ ∑ p : S.Plaq, |halfReTr (plaqHolonomy S U p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : S.Plaq, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        obtain ⟨h11, _, hnorm⟩ := su2Mat_entries (plaqHolonomy S U p)
        have htr : halfReTr (plaqHolonomy S U p) = ((plaqHolonomy S U p).val 0 0).re := by
          unfold halfReTr
          rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, h11]
          simp [Complex.add_re]
        rw [htr, abs_le]
        constructor <;> nlinarith [sq_nonneg ((plaqHolonomy S U p).val 0 0).im,
          sq_nonneg ((plaqHolonomy S U p).val 0 1).re,
          sq_nonneg ((plaqHolonomy S U p).val 0 1).im]
    _ = (Fintype.card S.Plaq : ℝ) := by simp

lemma spatialGibbsWeight_bounds (U : SpatialConfig S) :
    Real.exp (-|β| * (Fintype.card S.Plaq : ℝ)) ≤ spatialGibbsWeight S β U ∧
      spatialGibbsWeight S β U ≤ Real.exp (|β| * (Fintype.card S.Plaq : ℝ)) := by
  have habs := spatialWilsonAction_abs_le S U
  have hmul : |β * spatialWilsonAction S U| ≤ |β| * (Fintype.card S.Plaq : ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg β)
  have hle := abs_le.mp hmul
  unfold spatialGibbsWeight
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr hle.2⟩

lemma integrable_spatialGibbsWeight : Integrable (spatialGibbsWeight S β) (sliceHaar S) := by
  refine Integrable.of_bound (measurable_spatialGibbsWeight S β).aestronglyMeasurable
    (Real.exp (|β| * (Fintype.card S.Plaq : ℝ))) (Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (spatialGibbsWeight_pos S β U)]
  exact (spatialGibbsWeight_bounds S β U).2

/-- Partition function `Z_G(S, β) = ∫ exp(β · S_spatial(U)) dμ_slice(U)`. -/
def spatialGibbsZ : ℝ :=
  ∫ U, spatialGibbsWeight S β U ∂(sliceHaar S)

lemma spatialGibbsZ_bounds :
    Real.exp (-|β| * (Fintype.card S.Plaq : ℝ)) ≤ spatialGibbsZ S β ∧
      spatialGibbsZ S β ≤ Real.exp (|β| * (Fintype.card S.Plaq : ℝ)) := by
  unfold spatialGibbsZ
  constructor
  · calc
      Real.exp (-|β| * (Fintype.card S.Plaq : ℝ))
          = ∫ _U, Real.exp (-|β| * (Fintype.card S.Plaq : ℝ)) ∂(sliceHaar S) := by
              rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ U, spatialGibbsWeight S β U ∂(sliceHaar S) :=
            integral_mono (integrable_const _) (integrable_spatialGibbsWeight S β)
              fun U => (spatialGibbsWeight_bounds S β U).1
  · calc
      ∫ U, spatialGibbsWeight S β U ∂(sliceHaar S)
          ≤ ∫ _U, Real.exp (|β| * (Fintype.card S.Plaq : ℝ)) ∂(sliceHaar S) :=
            integral_mono (integrable_spatialGibbsWeight S β) (integrable_const _)
              fun U => (spatialGibbsWeight_bounds S β U).2
      _ = Real.exp (|β| * (Fintype.card S.Plaq : ℝ)) := by
            rw [integral_const, probReal_univ, one_smul]

lemma spatialGibbsZ_pos : 0 < spatialGibbsZ S β :=
  lt_of_lt_of_le (Real.exp_pos _) (spatialGibbsZ_bounds S β).1

/-- Normalized spatial Gibbs density `ρ_G(U) = exp(β S_spatial(U)) / Z_G(S, β)`. -/
def spatialGibbsDensity (U : SpatialConfig S) : ℝ :=
  spatialGibbsWeight S β U / spatialGibbsZ S β

lemma spatialGibbsDensity_pos (U : SpatialConfig S) : 0 < spatialGibbsDensity S β U :=
  div_pos (spatialGibbsWeight_pos S β U) (spatialGibbsZ_pos S β)

lemma measurable_spatialGibbsDensity : Measurable (spatialGibbsDensity S β) :=
  (measurable_spatialGibbsWeight S β).div_const _

lemma spatialGibbsDensity_bounds (U : SpatialConfig S) :
    Real.exp (-2 * |β| * (Fintype.card S.Plaq : ℝ)) ≤ spatialGibbsDensity S β U ∧
      spatialGibbsDensity S β U ≤ Real.exp (2 * |β| * (Fintype.card S.Plaq : ℝ)) := by
  have hw := spatialGibbsWeight_bounds S β U
  have hZ := spatialGibbsZ_bounds S β
  unfold spatialGibbsDensity
  constructor
  · have hstep : Real.exp (-|β| * (Fintype.card S.Plaq : ℝ)) /
        Real.exp (|β| * (Fintype.card S.Plaq : ℝ)) ≤
        spatialGibbsWeight S β U / spatialGibbsZ S β :=
      div_le_div₀ (Real.exp_pos _).le hw.1 (spatialGibbsZ_pos S β) hZ.2
    rw [← Real.exp_sub] at hstep
    convert hstep using 2
    ring
  · have hstep : spatialGibbsWeight S β U / spatialGibbsZ S β ≤
        Real.exp (|β| * (Fintype.card S.Plaq : ℝ)) /
        Real.exp (-|β| * (Fintype.card S.Plaq : ℝ)) :=
      div_le_div₀ (Real.exp_pos _).le hw.2 (Real.exp_pos _) hZ.1
    rw [← Real.exp_sub] at hstep
    convert hstep using 2
    ring

lemma integrable_spatialGibbsDensity : Integrable (spatialGibbsDensity S β) (sliceHaar S) := by
  unfold spatialGibbsDensity
  exact (integrable_spatialGibbsWeight S β).div_const _

lemma integral_spatialGibbsDensity :
    ∫ U, spatialGibbsDensity S β U ∂(sliceHaar S) = 1 := by
  unfold spatialGibbsDensity
  rw [integral_div]
  exact div_self (spatialGibbsZ_pos S β).ne'

/-- **Actual 3D Spatial Gibbs Slice Probability Measure:**
    `dμ_G = (exp(β S_spatial(U)) / Z_G) dμ_slice`. -/
def spatialGibbsMeasure : Measure (SpatialConfig S) :=
  (sliceHaar S).withDensity (fun U => ENNReal.ofReal (spatialGibbsDensity S β U))

instance isProbabilityMeasure_spatialGibbsMeasure :
    IsProbabilityMeasure (spatialGibbsMeasure S β) := by
  constructor
  rw [spatialGibbsMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_spatialGibbsDensity S β)
    (Eventually.of_forall fun U => (spatialGibbsDensity_pos S β U).le)]
  rw [integral_spatialGibbsDensity, ENNReal.ofReal_one]

/-- Exact change-of-measure formula for Bochner integrals against `spatialGibbsMeasure S β`. -/
theorem integral_spatialGibbsMeasure (f : SpatialConfig S → ℝ) :
    ∫ U, f U ∂(spatialGibbsMeasure S β) =
      ∫ U, spatialGibbsDensity S β U * f U ∂(sliceHaar S) := by
  unfold spatialGibbsMeasure
  have hmeas : Measurable (fun U => ENNReal.ofReal (spatialGibbsDensity S β U)) :=
    ENNReal.measurable_ofReal.comp (measurable_spatialGibbsDensity S β)
  have hlt : ∀ᵐ U ∂(sliceHaar S), ENNReal.ofReal (spatialGibbsDensity S β U) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp [ENNReal.toReal_ofReal (spatialGibbsDensity_pos S β U).le]

end SpatialGibbs

-- ============================================================================
-- Section 2: Joint Reference Pushforward & Independent Refresh Dynamics
-- ============================================================================

section JointRefAndRefresh

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Independent-Refresh Markov Operator** on any probability space `(Ω, ν_ref)`:
    `(R_ref g)(y) = ∫ g dν_ref` (constant function). -/
def indepRefreshOp (ν_ref : Measure Ω) [IsProbabilityMeasure ν_ref]
    (g : BoundedMeasurableObs Ω) : BoundedMeasurableObs Ω :=
  (∫ y, g y ∂ν_ref) • (1 : BoundedMeasurableObs Ω)

lemma indepRefreshOp_apply (ν_ref : Measure Ω) [IsProbabilityMeasure ν_ref]
    (g : BoundedMeasurableObs Ω) (y : Ω) :
    indepRefreshOp ν_ref g y = ∫ z, g z ∂ν_ref := by
  change (∫ z, g z ∂ν_ref) * 1 = ∫ z, g z ∂ν_ref
  rw [mul_one]

/-- Exact variance of `indepRefreshOp ν_ref g` under `ν_ref` is `0`. -/
theorem probVar_indepRefreshOp_eq_zero (ν_ref : Measure Ω) [IsProbabilityMeasure ν_ref]
    (g : BoundedMeasurableObs Ω) :
    probVar ν_ref (indepRefreshOp ν_ref g) = 0 := by
  unfold probVar
  have hmean : ∫ z, indepRefreshOp ν_ref g z ∂ν_ref = ∫ z, g z ∂ν_ref := by
    simp [indepRefreshOp_apply, integral_const, probReal_univ]
  rw [hmean]
  simp [indepRefreshOp_apply]

/-- **Independent-Refresh Reference Dirichlet Form:**
    `E_refresh(g) = Var_{ν_ref}(g) - Var_{ν_ref}(R_ref g)`. -/
def indepRefreshDirichlet (ν_ref : Measure Ω) [IsProbabilityMeasure ν_ref]
    (g : BoundedMeasurableObs Ω) : ℝ :=
  probVar ν_ref g - probVar ν_ref (indepRefreshOp ν_ref g)

/-- Exact identity: the independent-refresh Dirichlet form equals `probVar ν_ref g`
    (reference contraction `θ_ref = 0`, spectral gap `= 1`). -/
theorem indepRefreshDirichlet_eq_probVar (ν_ref : Measure Ω) [IsProbabilityMeasure ν_ref]
    (g : BoundedMeasurableObs Ω) :
    indepRefreshDirichlet ν_ref g = probVar ν_ref g := by
  unfold indepRefreshDirichlet
  rw [probVar_indepRefreshOp_eq_zero, sub_zero]

/-- **Actual Finite-Volume Joint Reference Measure:**
    pushforward of the 3D spatial Gibbs slice law under `zeroModeFull n α`. -/
def jointRefMeasure (L : ℕ) [NeZero L] (β : ℝ) (n : ℕ) (α : ℝ) :
    Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  Measure.map (zeroModeFull (L := L) n α) (spatialGibbsMeasure (spatialTorus3D L) β)

instance isProbabilityMeasure_jointRefMeasure (L : ℕ) [NeZero L] (β : ℝ) (n : ℕ) (α : ℝ) :
    IsProbabilityMeasure (jointRefMeasure L β n α) :=
  Measure.isProbabilityMeasure_map (measurable_zeroModeFull (L := L) n α).aemeasurable

/-- Independent-refresh operator specialized to `jointRefMeasure L β n α`. -/
def jointRefRefreshOp (L : ℕ) [NeZero L] (β : ℝ) (n : ℕ) (α : ℝ)
    (g : BoundedMeasurableObs ((Fin 3 → ℝ) × (Fin 3 → ℝ))) :
    BoundedMeasurableObs ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  indepRefreshOp (jointRefMeasure L β n α) g

/-- Independent-refresh Dirichlet form specialized to `jointRefMeasure L β n α`. -/
def jointRefRefreshDirichlet (L : ℕ) [NeZero L] (β : ℝ) (n : ℕ) (α : ℝ)
    (g : BoundedMeasurableObs ((Fin 3 → ℝ) × (Fin 3 → ℝ))) : ℝ :=
  indepRefreshDirichlet (jointRefMeasure L β n α) g

theorem jointRefRefreshDirichlet_eq_probVar (L : ℕ) [NeZero L] (β : ℝ) (n : ℕ) (α : ℝ)
    (g : BoundedMeasurableObs ((Fin 3 → ℝ) × (Fin 3 → ℝ))) :
    jointRefRefreshDirichlet L β n α g = probVar (jointRefMeasure L β n α) g :=
  indepRefreshDirichlet_eq_probVar (jointRefMeasure L β n α) g

end JointRefAndRefresh

-- ============================================================================
-- Section 3: Exact Doob / Spatial-Gibbs Density & Conditional-Expectation Pushforward
-- ============================================================================

section DoobSpatialGibbsDensity

/-- **Exact Slice-Level Density of `groundStateMeasure E` Relative to `spatialGibbsMeasure S β`:**
    `ρ_{Doob/G}(U) = (ψ₀(U))² / ρ_G(U) = Z_G(S, β) · (ψ₀(U))² / exp(β S_spatial(U))`. -/
def doobToSpatialGibbsDensity {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (U : SpatialConfig S) : ℝ :=
  spatialGibbsZ S β * (E.ψ0 U) ^ 2 / spatialGibbsWeight S β U

lemma doobToSpatialGibbsDensity_eq_div_density {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (U : SpatialConfig S) :
    doobToSpatialGibbsDensity E U = (E.ψ0 U) ^ 2 / spatialGibbsDensity S β U := by
  unfold doobToSpatialGibbsDensity spatialGibbsDensity
  have hZ : spatialGibbsZ S β ≠ 0 := (spatialGibbsZ_pos S β).ne'
  have hw : spatialGibbsWeight S β U ≠ 0 := (spatialGibbsWeight_pos S β U).ne'
  field_simp [hZ, hw]

lemma doobToSpatialGibbsDensity_pos {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (U : SpatialConfig S) :
    0 < doobToSpatialGibbsDensity E U := by
  unfold doobToSpatialGibbsDensity
  exact div_pos (mul_pos (spatialGibbsZ_pos S β) (sq_pos_of_pos (E.ψ0_pos U)))
    (spatialGibbsWeight_pos S β U)

lemma measurable_doobToSpatialGibbsDensity {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) :
    Measurable (doobToSpatialGibbsDensity E) := by
  unfold doobToSpatialGibbsDensity
  exact (measurable_const.mul (E.ψ0.measurable'.pow_const 2)).div
    (measurable_spatialGibbsWeight S β)

/-- **Exact Slice-Level Measure Identity:**
    `groundStateMeasure E = (spatialGibbsMeasure S β).withDensity (ENNReal.ofReal ∘ doobToSpatialGibbsDensity E)`. -/
theorem groundStateMeasure_eq_withDensity_spatialGibbs {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) :
    groundStateMeasure E =
      (spatialGibbsMeasure S β).withDensity
        (fun U => ENNReal.ofReal (doobToSpatialGibbsDensity E U)) := by
  unfold groundStateMeasure spatialGibbsMeasure
  have h1 : Measurable (fun U => ENNReal.ofReal (spatialGibbsDensity S β U)) :=
    ENNReal.measurable_ofReal.comp (measurable_spatialGibbsDensity S β)
  have h2 : Measurable (fun U => ENNReal.ofReal (doobToSpatialGibbsDensity E U)) :=
    ENNReal.measurable_ofReal.comp (measurable_doobToSpatialGibbsDensity E)
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs,
    setLIntegral_withDensity_eq_setLIntegral_mul _ h1 h2 hs]
  refine setLIntegral_congr_fun hs fun U _ => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (spatialGibbsDensity_pos S β U).le,
    doobToSpatialGibbsDensity_eq_div_density,
    mul_div_cancel₀ _ (spatialGibbsDensity_pos S β U).ne']

/-- Exact Bochner integral identity:
    `∫ U, f U ∂(groundStateMeasure E) = ∫ U, doobToSpatialGibbsDensity E U * f U ∂(spatialGibbsMeasure S β)`. -/
theorem integral_groundStateMeasure_eq_spatialGibbs {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (f : SpatialConfig S → ℝ) :
    ∫ U, f U ∂(groundStateMeasure E) =
      ∫ U, doobToSpatialGibbsDensity E U * f U ∂(spatialGibbsMeasure S β) := by
  rw [groundStateMeasure_eq_withDensity_spatialGibbs E]
  have hmeas : Measurable (fun U => ENNReal.ofReal (doobToSpatialGibbsDensity E U)) :=
    ENNReal.measurable_ofReal.comp (measurable_doobToSpatialGibbsDensity E)
  have hlt : ∀ᵐ U ∂(spatialGibbsMeasure S β),
      ENNReal.ofReal (doobToSpatialGibbsDensity E U) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp [ENNReal.toReal_ofReal (doobToSpatialGibbsDensity_pos E U).le]

/-- **Explicit Finite-Volume Two-Sided Sandwich on `spatialTorus3D L`:**
    `exp(-30 |β| L³) ≤ doobToSpatialGibbsDensity E U ≤ exp(30 |β| L³)`. -/
theorem doobToSpatialGibbsDensity_sandwich {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β) (U : SpatialConfig (spatialTorus3D L)) :
    Real.exp (-30 * |β| * (L : ℝ) ^ 3) ≤ doobToSpatialGibbsDensity E U ∧
      doobToSpatialGibbsDensity E U ≤ Real.exp (30 * |β| * (L : ℝ) ^ 3) := by
  have hpsi := psi0_sq_density_sandwich E U
  have hG := spatialGibbsDensity_bounds (spatialTorus3D L) β U
  have hcard : (Fintype.card (spatialTorus3D L).Plaq : ℝ) = 3 * (L : ℝ) ^ 3 := by
    have hp : Fintype.card (spatialTorus3D L).Plaq = 3 * L ^ 3 := by
      change Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring
    rw [hp]
    push_cast
    ring
  rw [hcard] at hG
  rw [doobToSpatialGibbsDensity_eq_div_density]
  constructor
  · have hstep : Real.exp (-24 * |β| * (L : ℝ) ^ 3) / Real.exp (2 * |β| * (3 * (L : ℝ) ^ 3)) ≤
        (E.ψ0 U) ^ 2 / spatialGibbsDensity (spatialTorus3D L) β U :=
      div_le_div₀ (sq_nonneg _) hpsi.1 (spatialGibbsDensity_pos _ _ _) hG.2
    rw [← Real.exp_sub] at hstep
    convert hstep using 2
    ring
  · have hstep : (E.ψ0 U) ^ 2 / spatialGibbsDensity (spatialTorus3D L) β U ≤
        Real.exp (24 * |β| * (L : ℝ) ^ 3) / Real.exp (-2 * |β| * (3 * (L : ℝ) ^ 3)) :=
      div_le_div₀ (Real.exp_pos _).le hpsi.2 (Real.exp_pos _) hG.1
    rw [← Real.exp_sub] at hstep
    convert hstep using 2
    ring

lemma integrable_doobToSpatialGibbsDensity {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    Integrable (doobToSpatialGibbsDensity E) (spatialGibbsMeasure (spatialTorus3D L) β) := by
  refine Integrable.of_bound (measurable_doobToSpatialGibbsDensity E).aestronglyMeasurable
    (Real.exp (30 * |β| * (L : ℝ) ^ 3)) (Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (doobToSpatialGibbsDensity_pos E U)]
  exact (doobToSpatialGibbsDensity_sandwich E U).2

/-- Finite-volume two-sided measure sandwich on slices:
    `exp(-30 |β| L³) • μ_G ≤ groundStateMeasure E ≤ exp(30 |β| L³) • μ_G`. -/
theorem groundStateMeasure_sandwich_spatialGibbs {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    ENNReal.ofReal (Real.exp (-30 * |β| * (L : ℝ) ^ 3)) •
        spatialGibbsMeasure (spatialTorus3D L) β ≤ groundStateMeasure E ∧
      groundStateMeasure E ≤
        ENNReal.ofReal (Real.exp (30 * |β| * (L : ℝ) ^ 3)) •
          spatialGibbsMeasure (spatialTorus3D L) β := by
  rw [groundStateMeasure_eq_withDensity_spatialGibbs E]
  constructor
  · refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs]
    calc
      ENNReal.ofReal (Real.exp (-30 * |β| * (L : ℝ) ^ 3)) *
          spatialGibbsMeasure (spatialTorus3D L) β s
          = ∫⁻ _U in s, ENNReal.ofReal (Real.exp (-30 * |β| * (L : ℝ) ^ 3))
              ∂(spatialGibbsMeasure (spatialTorus3D L) β) := by
              rw [setLIntegral_const]
      _ ≤ ∫⁻ U in s, ENNReal.ofReal (doobToSpatialGibbsDensity E U)
            ∂(spatialGibbsMeasure (spatialTorus3D L) β) :=
            setLIntegral_mono' hs fun U _ =>
              ENNReal.ofReal_le_ofReal (doobToSpatialGibbsDensity_sandwich E U).1
  · refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs]
    calc
      ∫⁻ U in s, ENNReal.ofReal (doobToSpatialGibbsDensity E U)
          ∂(spatialGibbsMeasure (spatialTorus3D L) β)
          ≤ ∫⁻ _U in s, ENNReal.ofReal (Real.exp (30 * |β| * (L : ℝ) ^ 3))
              ∂(spatialGibbsMeasure (spatialTorus3D L) β) :=
            setLIntegral_mono' hs fun U _ =>
              ENNReal.ofReal_le_ofReal (doobToSpatialGibbsDensity_sandwich E U).2
      _ = ENNReal.ofReal (Real.exp (30 * |β| * (L : ℝ) ^ 3)) *
            spatialGibbsMeasure (spatialTorus3D L) β s := by
            rw [setLIntegral_const]

/-- Finite-volume two-sided measure sandwich on the `zeroModeFull` pushforwards:
    `exp(-30 |β| L³) • jointRefMeasure ≤ map (zeroModeFull) (groundStateMeasure E) ≤ exp(30 |β| L³) • jointRefMeasure`. -/
theorem map_groundState_sandwich_jointRef {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    ENNReal.ofReal (Real.exp (-30 * |β| * (L : ℝ) ^ 3)) • jointRefMeasure L β n α ≤
        Measure.map (zeroModeFull (L := L) n α) (groundStateMeasure E) ∧
      Measure.map (zeroModeFull (L := L) n α) (groundStateMeasure E) ≤
        ENNReal.ofReal (Real.exp (30 * |β| * (L : ℝ) ^ 3)) • jointRefMeasure L β n α := by
  have hmeas := measurable_zeroModeFull (L := L) n α
  have hsand := groundStateMeasure_sandwich_spatialGibbs E
  constructor
  · refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.smul_apply, smul_eq_mul, jointRefMeasure,
      Measure.map_apply hmeas hs, Measure.map_apply hmeas hs]
    exact hsand.1 (zeroModeFull (L := L) n α ⁻¹' s)
  · refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.smul_apply, smul_eq_mul, jointRefMeasure,
      Measure.map_apply hmeas hs, Measure.map_apply hmeas hs]
    exact hsand.2 (zeroModeFull (L := L) n α ⁻¹' s)

/-- Absolute continuity of the Doob pushforward with respect to `jointRefMeasure`. -/
theorem map_groundState_ac_jointRef {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    Measure.map (zeroModeFull (L := L) n α) (groundStateMeasure E) ≪
      jointRefMeasure L β n α := by
  have hhi := (map_groundState_sandwich_jointRef E n α).2
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_
  have hle := hhi s
  rw [Measure.smul_apply, smul_eq_mul, hzero, mul_zero] at hle
  exact le_antisymm hle bot_le

/-- The pushforward Radon–Nikodym density `dν_Doob / dν_ref` on `(Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
def pushforwardDoobDensity {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ENNReal :=
  (Measure.map (zeroModeFull (L := L) n α) (groundStateMeasure E)).rnDeriv
    (jointRefMeasure L β n α)

theorem map_groundState_eq_withDensity_jointRef {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    Measure.map (zeroModeFull (L := L) n α) (groundStateMeasure E) =
      (jointRefMeasure L β n α).withDensity (pushforwardDoobDensity E n α) := by
  unfold pushforwardDoobDensity
  exact (Measure.withDensity_rnDeriv_eq _ _ (map_groundState_ac_jointRef E n α)).symm

/-- **Exact Conditional-Expectation Pushforward Identity (Set Integral Form):**
    For every measurable set `A ⊆ (Fin 3 → ℝ) × (Fin 3 → ℝ)`, with
    `m_Z := MeasurableSpace.comap (zeroModeFull n α) inferInstance`,
    `(Measure.map (zeroModeFull n α) (groundStateMeasure E)).real A =
      ∫ U in (zeroModeFull n α) ⁻¹' A, μ_G[doobToSpatialGibbsDensity E | m_Z] U ∂μ_G`. -/
theorem map_groundState_real_eq_setIntegral_condExp {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ)
    {A : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ))} (hA : MeasurableSet A) :
    (Measure.map (zeroModeFull (L := L) n α) (groundStateMeasure E)).real A =
      ∫ U in (zeroModeFull (L := L) n α) ⁻¹' A,
        (spatialGibbsMeasure (spatialTorus3D L) β)[doobToSpatialGibbsDensity E |
          MeasurableSpace.comap (zeroModeFull (L := L) n α) inferInstance] U
        ∂(spatialGibbsMeasure (spatialTorus3D L) β) := by
  set Z := zeroModeFull (L := L) n α
  set μ_G := spatialGibbsMeasure (spatialTorus3D L) β
  have hmeasZ : Measurable Z := measurable_zeroModeFull (L := L) n α
  have hm_le : MeasurableSpace.comap Z inferInstance ≤
      (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))) :=
    hmeasZ.comap_le
  have hpre_mZ : MeasurableSet[MeasurableSpace.comap Z inferInstance] (Z ⁻¹' A) := ⟨A, hA, rfl⟩
  have hpre : MeasurableSet (Z ⁻¹' A) := hmeasZ hA
  have hInt : Integrable (doobToSpatialGibbsDensity E) μ_G :=
    integrable_doobToSpatialGibbsDensity E
  rw [setIntegral_condExp hm_le hInt hpre_mZ]
  rw [Measure.real, Measure.map_apply hmeasZ hA,
    groundStateMeasure_eq_withDensity_spatialGibbs E, withDensity_apply _ hpre]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt.integrableOn
    (Eventually.of_forall fun U => (doobToSpatialGibbsDensity_pos E U).le)]
  exact ENNReal.toReal_ofReal (setIntegral_nonneg hpre fun U _ =>
    (doobToSpatialGibbsDensity_pos E U).le)

/-- **Exact Identification of Pushforward Radon–Nikodym Density with Conditional Expectation:**
    Under `μ_G = spatialGibbsMeasure (spatialTorus3D L) β`, the pullback of
    `pushforwardDoobDensity E n α` along `zeroModeFull n α` agrees `μ_G`-almost everywhere
    with the conditional expectation `μ_G[doobToSpatialGibbsDensity E | σ(zeroModeFull n α)]`. -/
theorem pushforwardDoobDensity_comp_ae_eq_condExp {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    (fun U => (pushforwardDoobDensity E n α (zeroModeFull (L := L) n α U)).toReal) =ᵐ[
        spatialGibbsMeasure (spatialTorus3D L) β]
      (spatialGibbsMeasure (spatialTorus3D L) β)[doobToSpatialGibbsDensity E |
        MeasurableSpace.comap (zeroModeFull (L := L) n α) inferInstance] := by
  set Z := zeroModeFull (L := L) n α
  set μ_G := spatialGibbsMeasure (spatialTorus3D L) β
  set ν_ref := jointRefMeasure L β n α
  set ν_Doob := Measure.map Z (groundStateMeasure E)
  have hmeasZ : Measurable Z := measurable_zeroModeFull (L := L) n α
  have hm_le : MeasurableSpace.comap Z inferInstance ≤
      (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))) :=
    hmeasZ.comap_le
  haveI : SigmaFinite (μ_G.trim hm_le) :=
    (inferInstance : IsFiniteMeasure (μ_G.trim hm_le)).toSigmaFinite
  have hInt_rho : Integrable (doobToSpatialGibbsDensity E) μ_G :=
    integrable_doobToSpatialGibbsDensity E
  have hrn_meas : Measurable (pushforwardDoobDensity E n α) :=
    Measure.measurable_rnDeriv ν_Doob ν_ref
  have hrn_toReal_meas : Measurable (fun y => (pushforwardDoobDensity E n α y).toReal) :=
    hrn_meas.ennreal_toReal
  have hrn_lt_top : ∀ᵐ y ∂ν_ref, pushforwardDoobDensity E n α y < ⊤ :=
    Measure.rnDeriv_lt_top ν_Doob ν_ref
  have hrn_int_ref : Integrable (fun y => (pushforwardDoobDensity E n α y).toReal) ν_ref := by
    have h1 := integrable_toReal_of_lintegral_ne_top hrn_meas.aemeasurable
      (by
        have hEq : ν_Doob = ν_ref.withDensity (pushforwardDoobDensity E n α) :=
          map_groundState_eq_withDensity_jointRef E n α
        have huniv : ∫⁻ y, pushforwardDoobDensity E n α y ∂ν_ref = ν_Doob Set.univ := by
          rw [hEq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        rw [huniv]
        exact measure_ne_top ν_Doob Set.univ)
    exact h1
  have hcomp_str : StronglyMeasurable[MeasurableSpace.comap Z inferInstance]
      (fun U => (pushforwardDoobDensity E n α (Z U)).toReal) :=
    hrn_toReal_meas.stronglyMeasurable.comp_measurable (comap_measurable Z)
  have hcomp_int : Integrable (fun U => (pushforwardDoobDensity E n α (Z U)).toReal) μ_G := by
    have hcomp_eq : (fun U => (pushforwardDoobDensity E n α (Z U)).toReal) =
        (fun y => (pushforwardDoobDensity E n α y).toReal) ∘ Z := rfl
    rw [hcomp_eq]
    exact hrn_int_ref.comp_measurable hmeasZ
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_le hInt_rho
    (fun s _ _ => hcomp_int.integrableOn) ?_ hcomp_str.aestronglyMeasurable
  intro s hs _
  rcases hs with ⟨A, hA, rfl⟩
  have hLHS : ∫ U in Z ⁻¹' A, (pushforwardDoobDensity E n α (Z U)).toReal ∂μ_G =
      ∫ y in A, (pushforwardDoobDensity E n α y).toReal ∂ν_ref := by
    exact (setIntegral_map hA hrn_toReal_meas.aestronglyMeasurable hmeasZ.aemeasurable).symm
  have hRHS_ref : ∫ y in A, (pushforwardDoobDensity E n α y).toReal ∂ν_ref = ν_Doob.real A := by
    have hEq : ν_Doob = ν_ref.withDensity (pushforwardDoobDensity E n α) :=
      map_groundState_eq_withDensity_jointRef E n α
    rw [Measure.real, hEq, withDensity_apply _ hA]
    have hlt_A : ∀ᵐ y ∂(ν_ref.restrict A), pushforwardDoobDensity E n α y < ⊤ :=
      ae_restrict_of_ae hrn_lt_top
    rw [integral_toReal hrn_meas.aemeasurable.restrict hlt_A]
  have hRHS_G : ν_Doob.real A = ∫ U in Z ⁻¹' A, doobToSpatialGibbsDensity E U ∂μ_G := by
    rw [map_groundState_real_eq_setIntegral_condExp E n α hA]
    exact setIntegral_condExp hm_le hInt_rho ⟨A, hA, rfl⟩
  rw [hLHS, hRHS_ref, hRHS_G]

end DoobSpatialGibbsDensity

-- ============================================================================
-- Section 4: Wiring into `ZeroModeH2` & Isolating the Two Open Cutoff-Uniform Tests
-- ============================================================================

section WiringAndOpenTests

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- **Wiring Theorem:** Plugs `jointRefMeasure L β n α` and its independent-refresh Dirichlet
    form (`θ_ref = 0`) directly into `zeroModeH2_of_dirichlet_change_of_measure`.
    Given a one-time marginal upper density bound `c_hi1 > 0` and a matched two-time Dirichlet
    lower comparison `c_lo2 > 0`, yields `ZeroModeH2 E (zeroModeCoordFull L n α) τ a (1 - c_lo2 / c_hi1)`
    with strict contraction `< 1`. -/
theorem zeroModeH2_of_jointRef_density_and_dirichlet
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ)
    {τ a c_hi1 c_lo2 : ℝ} (hc_hi1 : 0 < c_hi1) (hc_lo2 : 0 < c_lo2)
    (hMarg : Measure.map (zeroModeCoordFull L n α).toFun (groundStateMeasure E) ≤
      ENNReal.ofReal c_hi1 • jointRefMeasure L β n α)
    (hDir : ∀ g : BoundedMeasurableObs ((Fin 3 → ℝ) × (Fin 3 → ℝ)),
      c_lo2 * jointRefRefreshDirichlet L β n α g ≤
        coarseDirichlet2M E (zeroModeCoordFull L n α) ⌈τ / a⌉₊ g) :
    ZeroModeH2 E (zeroModeCoordFull L n α) τ a (1 - c_lo2 / c_hi1) ∧
      1 - c_lo2 / c_hi1 < 1 := by
  have hres := zeroModeH2_of_dirichlet_change_of_measure E (zeroModeCoordFull L n α)
    (jointRefMeasure L β n α) (θ_ref := 0) (by norm_num) hc_hi1 hc_lo2
    (jointRefRefreshDirichlet L β n α)
    (fun g => by rw [sub_zero, one_mul, jointRefRefreshDirichlet_eq_probVar])
    hMarg hDir
  simpa using hres

/-- **Isolated Open Cutoff-Uniform Test 1 (Reference Median-Band Noncollapse):**
    At scale `(L, β, n, α)`, the joint reference measure `jointRefMeasure L β n α` is
    `(p_lo, p_hi)`-noncollapsed on a measurable band `B` if both `B` and `Bᶜ` carry
    `jointRefMeasure`-probability at least `p_lo` and `p_hi`, respectively.
    (Verification of this predicate uniformly along a cutoff family `a → 0⁺, L → ∞` is OPEN.) -/
def JointRefMedianBandNoncollapse (L : ℕ) [NeZero L] (β : ℝ) (n : ℕ) (α : ℝ)
    (B : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ))) (p_lo p_hi : ℝ) : Prop :=
  MeasurableSet B ∧
    0 < p_lo ∧ 0 < p_hi ∧
    p_lo ≤ (jointRefMeasure L β n α).real B ∧
    p_hi ≤ (jointRefMeasure L β n α).real Bᶜ

/-- Indicator observable of a measurable band `B ⊆ (Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
def bandIndicatorObs (B : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ))) (hB : MeasurableSet B) :
    BoundedMeasurableObs ((Fin 3 → ℝ) × (Fin 3 → ℝ)) where
  toFun := B.indicator (fun _ => (1 : ℝ))
  measurable' := measurable_const.indicator hB
  bounded' := ⟨1, fun y => by
    by_cases hy : y ∈ B
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]⟩

/-- **Noncollapse Variance Lower Bound:**
    If `JointRefMedianBandNoncollapse L β n α B p_lo p_hi` holds, then the reference variance
    (and independent-refresh Dirichlet form) of `bandIndicatorObs B hB` is bounded below by
    `p_lo * p_hi > 0`. -/
theorem probVar_bandIndicator_ge_of_medianBand {B : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ))}
    {p_lo p_hi : ℝ} (n : ℕ) (α : ℝ)
    (hNC : JointRefMedianBandNoncollapse L β n α B p_lo p_hi) :
    p_lo * p_hi ≤ probVar (jointRefMeasure L β n α) (bandIndicatorObs B hNC.1) := by
  rcases hNC with ⟨hB, hp_lo_pos, hp_hi_pos, hp_lo, hp_hi⟩
  set ν := jointRefMeasure L β n α
  set g := bandIndicatorObs B hB
  set p : ℝ := ν.real B
  have hg_mean : ∫ y, g y ∂ν = p := by
    change ∫ y, B.indicator (1 : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ℝ) y ∂ν = ν.real B
    rw [integral_indicator_one hB]
  have hg_sq : ∀ y, (g y - p) ^ 2 = (1 - 2 * p) * g y + p ^ 2 := by
    intro y
    by_cases hy : y ∈ B
    · have : g y = 1 := Set.indicator_of_mem hy (fun _ => (1 : ℝ))
      rw [this]; ring
    · have : g y = 0 := Set.indicator_of_notMem hy (fun _ => (1 : ℝ))
      rw [this]; ring
  have hvar : probVar ν g = p * (1 - p) := by
    unfold probVar
    rw [hg_mean]
    simp_rw [hg_sq]
    rw [integral_add ((g.integrable ν).const_mul _) (integrable_const _),
      integral_const_mul, hg_mean, integral_const, probReal_univ, one_smul]
    ring
  have hcompl : ν.real Bᶜ = 1 - p := by
    rw [probReal_compl_eq_one_sub hB]
  rw [hvar]
  have h1mp : p_hi ≤ 1 - p := by linarith
  exact mul_le_mul hp_lo h1mp hp_hi_pos.le (le_trans hp_lo_pos.le hp_lo)

/-- **Isolated Open Cutoff-Uniform Test 2 (Matched One-Time Density + Two-Time Dirichlet Comparison):**
    Explicit interface recording the two separate analytical estimates needed to deduce
    `ZeroModeH2` via `jointRefMeasure L β n α`:
    1. One-time upper density bound `c_hi1 > 0` (`ν_Doob ≤ c_hi1 • ν_ref`),
    2. Matched two-time Dirichlet lower comparison `c_lo2 > 0`
       (`c_lo2 * probVar ν_ref g ≤ coarseDirichlet2M E (zeroModeCoordFull L n α) ⌈τ / a⌉₊ g`).
    (Finite-volume bounds exist with `c_hi1 = exp(30 |β| L³)`, proved above; cutoff-uniform
    `(c_hi1, c_lo2)` as `a → 0⁺, L → ∞` is OPEN.) -/
structure JointRefTwoTimeDirichletComparison
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α τ a : ℝ) where
  c_hi1 : ℝ
  c_lo2 : ℝ
  hc_hi1 : 0 < c_hi1
  hc_lo2 : 0 < c_lo2
  oneTime_upper : Measure.map (zeroModeCoordFull L n α).toFun (groundStateMeasure E) ≤
    ENNReal.ofReal c_hi1 • jointRefMeasure L β n α
  twoTime_dirichlet_lower : ∀ g : BoundedMeasurableObs ((Fin 3 → ℝ) × (Fin 3 → ℝ)),
    c_lo2 * probVar (jointRefMeasure L β n α) g ≤
      coarseDirichlet2M E (zeroModeCoordFull L n α) ⌈τ / a⌉₊ g

/-- Any witness to `JointRefTwoTimeDirichletComparison` immediately yields `ZeroModeH2`. -/
theorem zeroModeH2_of_jointRefTwoTimeDirichletComparison
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α τ a : ℝ)
    (H : JointRefTwoTimeDirichletComparison E n α τ a) :
    ZeroModeH2 E (zeroModeCoordFull L n α) τ a (1 - H.c_lo2 / H.c_hi1) ∧
      1 - H.c_lo2 / H.c_hi1 < 1 :=
  zeroModeH2_of_jointRef_density_and_dirichlet E n α H.hc_hi1 H.hc_lo2 H.oneTime_upper
    fun g => by rw [jointRefRefreshDirichlet_eq_probVar]; exact H.twoTime_dirichlet_lower g

end WiringAndOpenTests

-- ============================================================================
-- Axiom Audits
-- ============================================================================

#print axioms integral_spatialGibbsMeasure
#print axioms indepRefreshDirichlet_eq_probVar
#print axioms groundStateMeasure_eq_withDensity_spatialGibbs
#print axioms doobToSpatialGibbsDensity_sandwich
#print axioms map_groundState_sandwich_jointRef
#print axioms map_groundState_ac_jointRef
#print axioms map_groundState_real_eq_setIntegral_condExp
#print axioms pushforwardDoobDensity_comp_ae_eq_condExp
#print axioms zeroModeH2_of_jointRef_density_and_dirichlet
#print axioms probVar_bandIndicator_ge_of_medianBand
#print axioms zeroModeH2_of_jointRefTwoTimeDirichletComparison

end

end MathIR.YM.SU2SpatialGibbsJointReference
