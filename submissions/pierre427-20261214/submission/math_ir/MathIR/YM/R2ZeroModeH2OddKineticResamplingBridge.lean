/-
  MathIR/YM/R2ZeroModeH2OddKineticResamplingBridge.lean
  -----------------------------------------------------
  Bridge round 2, P1 H2 exact positive-time kinetic and resampling representations on the actual
  canonical 4D `SU(2)` Wilson transfer operator, exact Frobenius-norm and gauge-invariant
  link-increment upper bounds for `oddY2Obs 0 α` in terms of `interSliceDefect`, scale-free
  order-`a` trajectory criterion allowing vanishing variance `v(a) → 0`, and explicit quantitative
  divergence of the naive link-Lipschitz kinetic ratio bound on the actual Wilson time law,
  2026-12-02.
  `leanprover/lean4:v4.32.0`, Mathlib.

  Continues `R2ZeroModeH2OddWitnessVarianceBridge` on the actual canonical 4D `SU(2)` Wilson
  transfer operator `transferOpNorm E`, its Doob `h`-transformed Markov operator `doobMarkovOp E`,
  ground-state measure `groundStateMeasure E`, and genuinely `refl1Cfg`-odd witness `oddY2Obs n α`:

  1. **Exact Positive-Time Kinetic & Resampling Representations on the Actual Wilson Law:**
     * `oneStepJointExpect E F` and `twoStepJointExpect E F`: exact 1-step and 2-step stationary
       Wilson joint expectations on `Cfg × Cfg`.
     * `oneStep_dirichlet_eq_half_twoStep_diff_sq`:
       `l2NormSq (groundStateMeasure E) φ - l2NormSq (groundStateMeasure E) (doobMarkovOp E φ) =
         (1 / 2) * twoStepJointExpect E (fun U V => (φ U - φ V) ^ 2)`,
       and specialization `oddY2_cov_drop_eq_half_twoStep_diff_sq` composing directly with
       `oddY2_oneStep_dirichlet_eq_cov_drop`.
     * `oneStep_form_eq_half_oneStep_diff_sq`:
       `l2Inner (groundStateMeasure E) φ φ - l2Inner (groundStateMeasure E) φ (doobMarkovOp E φ) =
         (1 / 2) * oneStepJointExpect E (fun U V => (φ U - φ V) ^ 2)`.
     * `oneStep_dirichlet_le_oneStep_diff_sq` (unconditional for ALL `L ≥ 1, β : ℝ`, with NO
       positivity assumption on `doobMarkovOp E`):
       `l2NormSq (groundStateMeasure E) φ - l2NormSq (groundStateMeasure E) (doobMarkovOp E φ) ≤
         oneStepJointExpect E (fun U V => (φ U - φ V) ^ 2)`.
     * `oneStepJointExpect_eq_resampling` and `interSliceKinetic_resampling`:
       exact Haar right-translation resampling `V = fun e => g e * U e`, under which
       `interSliceKinetic (spatialTorus3D L) U (fun e => g e * U e) = ∑ e, halfRe (g e).val`
       depends ONLY on the link increment `g`.
     * `oddY2_oneStep_dirichlet_le_resampling`: specialization to `oddY2Obs n α`.

  2. **Exact Frobenius-Norm & Gauge-Invariant Link-Increment Bound for `oddY2Obs 0 α`:**
     * `matFrobSq X := ∑ i, ∑ j, ‖X i j‖ ^ 2` and `matFrob X := Real.sqrt (matFrobSq X)`.
     * Exact trace identity `matFrobSq_su2_sub`:
       `matFrobSq (A.val - B.val) = 4 * (1 - halfRe (A.val * star B.val))`.
     * Left and right unitary invariance (`matFrob_mul_left_unitary`, `matFrob_mul_right_unitary`),
       triangle inequality (`matFrob_triangle`), trace-difference bound
       `abs_halfRe_sub_le_frob`: `|halfRe X - halfRe Y| ≤ (1 / Real.sqrt 2) * matFrob (X - Y)`,
       and telescoping unitary product bound `matFrob_listProd_sub_le`.
     * `interSliceDefect U V := ∑ e, (1 - halfRe ((U e).val * star (V e).val))` with
       `0 ≤ interSliceDefect U V` and `interSliceDefect U V = 3 * (L : ℝ) ^ 3 - interSliceKinetic ...`.
     * Exact pointwise link-increment bound `oddY2Obs_zero_diff_sq_le_interSliceDefect`:
       `((oddY2Obs 0 α) U - (oddY2Obs 0 α) V) ^ 2 ≤ (24 / (L : ℝ)) * interSliceDefect U V`
       (tighter than `64 / L` via the `1 / √2` trace-to-Frobenius constant).
     * Gauge-invariant lift `oddY2Obs_zero_diff_sq_le_interSliceDefect_gauge` for arbitrary
       `h : GaugeGroup (spatialTorus3D L)`.
     * Unconditional integrated kinetic-defect bounds `oddY2Obs_zero_dirichlet_le_kineticDefect`
       (`≤ 72 * (L : ℝ) ^ 2 * meanKineticDefect E`) and its gauge-fixed version
       `oddY2Obs_zero_dirichlet_le_kineticDefect_gauge` for any measurable gauge-fixing map
       `h : Cfg → Cfg → GaugeGroup (spatialTorus3D L)`.

  3. **Scale-Free Order-`a` Relative Bound on the Pinned Trajectory (Allowing `v(a) → 0`):**
     * `oddY2Rayleigh E n α := (oddY2TimeCov E n α 0 - oddY2TimeCov E n α 2) / Var_π(oddY2Obs n α)`.
     * `oddY2Rayleigh_le_oneStep_resampling_ratio` and `oddY2Rayleigh_le_kineticDefect_div_var`.
     * `oddY2Rayleigh_tendsto_zero_of_scaleFree_resampling`: along any trajectory `(L_k, β_k, a_k)`
       with `a_k > 0` and any positive variance scale `v_k > 0` (explicitly allowed to vanish
       `v_k → 0`) satisfying `v_k ≤ Var_{ν_k}(oddY2Obs)` and
       `oneStepJointExpect E_k (diff^2) / (a_k * v_k) → 0`, we get `oddY2Rayleigh E_k / a_k → 0`.

  4. **Explicit Quantitative Failure of the Naive Lipschitz Kinetic Bound on the Actual Wilson Law:**
     * `naive_lipschitz_kinetic_bound_fails_continuum_ratio`: since `Var_π(oddY2Obs 0 α) ≤ 1`,
       the naive Lipschitz kinetic ratio bound is at least `72 * (L : ℝ) ^ 2 * meanKineticDefect E`.
       Along any trajectory where `meanKineticDefect E_k ≥ c / β_k` (`c > 0`) and
       `L_k ^ 2 / β_k → +∞` (which includes asymptotic freedom `β_k = O(log L_k)`), the naive
       Lipschitz kinetic ratio bound (both unnormalized and divided by any bounded `a_k ∈ (0, A]`)
       diverges to `+∞`. This upper estimate cannot establish uniform control of
       `D_1 / Var` for `oddY2Obs` on those trajectories.

  classification: derived_lemma; exact Wilson-law kinetic/resampling identities, Frobenius
  link-increment bounds, scale-free trajectory criterion, and quantitative obstruction to naive
  pointwise link-Lipschitz upper bounds on the actual 4D `SU(2)` Wilson transfer operator.
  Classical.  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT establish a cutoff-uniform `O(a)` upper bound or lower bound on `oddY2Rayleigh` at
    weak coupling `β → ∞`, nor does it prove spatial cancellation or construct a weak-coupling
    gauge-fixing map achieving `o(a)` Dirichlet ratio.
  - Does NOT prove or refute `ZeroModeH2` at weak coupling, does NOT construct a continuum limit,
    and does NOT prove a 4D `SU(2)` Yang–Mills mass gap.
  - Does NOT depend on Stage 10 / collar probability and does NOT equate Haar variance or lazy-mix
    with weak-coupling Wilson dynamics.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.R2ZeroModeH2OddWitnessVarianceBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

namespace MathIR.YM.R2ZeroModeH2OddKineticResamplingBridge

open MeasureTheory Filter Topology
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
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
open MathIR.YM.R2ZeroModeH2ToronNonDominationBridge
open MathIR.YM.R2ZeroModeH2TransverseBandBridge
open MathIR.YM.R2ZeroModeH2OrientRayleighBridge
open MathIR.YM.R2ZeroModeH2OddWitnessVarianceBridge
open MathIR.Bridge.CompactGroupOSInstantiation

noncomputable section

local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℂ

-- ============================================================================
-- Section 1: Exact Positive-Time Kinetic & Resampling Representations
--            on the Actual Wilson Law
-- ============================================================================

section KineticAndResampling

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- Stationary 1-step Wilson joint expectation on `Cfg × Cfg`:
    `E_{π, P}[F(U_0, U_1)] = ∫∫ r_0⁻¹ ψ_0(U) K(U, V) ψ_0(V) F(U, V) dμ_L(V) dμ_L(U)`. -/
def oneStepJointExpect (E : PrincipalEigenpair (spatialTorus3D L) β) (F : Cfg → Cfg → ℝ) : ℝ :=
  ∫ U, ∫ V, (E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
    E.ψ0 V * F U V ∂μL ∂μL

/-- Stationary 2-step Wilson joint expectation on `Cfg × Cfg`:
    `E_{π, P^2}[F(U_0, U_2)] = ∫∫ (r_0^2)⁻¹ ψ_0(U) K^{(2)}(U, V) ψ_0(V) F(U, V) dμ_L(V) dμ_L(U)`. -/
def twoStepJointExpect (E : PrincipalEigenpair (spatialTorus3D L) β) (F : Cfg → Cfg → ℝ) : ℝ :=
  ∫ U, ∫ V, ((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
    E.ψ0 V * F U V ∂μL ∂μL

private lemma oneStep_inner_integrable (E : PrincipalEigenpair (spatialTorus3D L) β)
    (U : Cfg) (f : BoundedMeasurableObs Cfg) :
    Integrable (fun V => (E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
      E.ψ0 V * f V) μL := by
  have hrew : (fun V => (E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
      E.ψ0 V * f V) =
      fun V => ((E.r0)⁻¹ * E.ψ0 U) *
        (wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 * f) V) := by
    funext V; change _ = ((E.r0)⁻¹ * E.ψ0 U) * (wilsonTransferKernel (spatialTorus3D L) β U V *
      (E.ψ0 V * f V)); ring
  rw [hrew]
  exact (kernelOp_integrable_right μL (wilsonTransferKernelBM (spatialTorus3D L) β)
    (E.ψ0 * f) U).const_mul _

private lemma oneStep_inner_eval (E : PrincipalEigenpair (spatialTorus3D L) β)
    (U : Cfg) (f : BoundedMeasurableObs Cfg) :
    ∫ V, (E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
        E.ψ0 V * f V ∂μL =
      (E.ψ0 U) ^ 2 * doobMarkovOp E f U := by
  have hrew : (fun V => (E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
      E.ψ0 V * f V) =
      fun V => ((E.r0)⁻¹ * E.ψ0 U) *
        (wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 * f) V) := by
    funext V; change _ = ((E.r0)⁻¹ * E.ψ0 U) * (wilsonTransferKernel (spatialTorus3D L) β U V *
      (E.ψ0 V * f V)); ring
  rw [hrew, integral_const_mul]
  change (E.r0)⁻¹ * E.ψ0 U * transferOp (spatialTorus3D L) β (E.ψ0 * f) U = _
  rw [doobMarkovOp_apply]
  have hr : E.r0 ≠ 0 := E.r0_pos.ne'
  have hψ : E.ψ0 U ≠ 0 := (E.ψ0_pos U).ne'
  field_simp [hr, hψ]

private lemma twoStep_inner_integrable (E : PrincipalEigenpair (spatialTorus3D L) β)
    (U : Cfg) (f : BoundedMeasurableObs Cfg) :
    Integrable (fun V => ((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
      E.ψ0 V * f V) μL := by
  rcases iterKernel_bounds_and_meas (spatialTorus3D L) β 2 (by omega) with ⟨hmeas, hbd⟩
  rcases (E.ψ0 * f).nonneg_bound with ⟨Mf, _, hMf⟩
  have hm : Measurable (fun V => ((E.r0) ^ 2)⁻¹ * E.ψ0 U *
      iterKernel (spatialTorus3D L) β 2 U V * E.ψ0 V * f V) := by
    have hrew : (fun V => ((E.r0) ^ 2)⁻¹ * E.ψ0 U *
        iterKernel (spatialTorus3D L) β 2 U V * E.ψ0 V * f V) =
        fun V => (((E.r0) ^ 2)⁻¹ * E.ψ0 U) *
          (iterKernel (spatialTorus3D L) β 2 U V * (E.ψ0 * f) V) := by
      funext V; change _ = (((E.r0) ^ 2)⁻¹ * E.ψ0 U) * (iterKernel (spatialTorus3D L) β 2 U V *
        (E.ψ0 V * f V)); ring
    rw [hrew]
    exact measurable_const.mul
      ((hmeas.comp (measurable_const.prodMk measurable_id)).mul (E.ψ0 * f).measurable')
  refine Integrable.of_bound hm.aestronglyMeasurable
    (|((E.r0) ^ 2)⁻¹ * E.ψ0 U| * ((kernelCMax (spatialTorus3D L) |β|) ^ 2 * Mf))
    (Eventually.of_forall fun V => ?_)
  have hrew : ((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V * E.ψ0 V * f V =
      (((E.r0) ^ 2)⁻¹ * E.ψ0 U) * (iterKernel (spatialTorus3D L) β 2 U V * (E.ψ0 * f) V) := by
    change _ = (((E.r0) ^ 2)⁻¹ * E.ψ0 U) * (iterKernel (spatialTorus3D L) β 2 U V *
      (E.ψ0 V * f V)); ring
  rw [hrew, Real.norm_eq_abs, abs_mul, abs_mul (iterKernel (spatialTorus3D L) β 2 U V)]
  have hkpos : 0 ≤ iterKernel (spatialTorus3D L) β 2 U V :=
    le_trans (pow_nonneg (kernelCMin_pos (spatialTorus3D L) |β|).le 2) (hbd U V).1
  rw [abs_of_nonneg hkpos]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hbd U V).2 (hMf V) (abs_nonneg _) (pow_nonneg (kernelCMax_pos _ _).le 2))
    (abs_nonneg _)

private lemma twoStep_inner_eval (E : PrincipalEigenpair (spatialTorus3D L) β)
    (U : Cfg) (f : BoundedMeasurableObs Cfg) :
    ∫ V, ((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
        E.ψ0 V * f V ∂μL =
      (E.ψ0 U) ^ 2 * doobMarkovOp E (doobMarkovOp E f) U := by
  have hrew : (fun V => ((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
      E.ψ0 V * f V) =
      fun V => (((E.r0) ^ 2)⁻¹ * E.ψ0 U) *
        (iterKernel (spatialTorus3D L) β 2 U V * (E.ψ0 * f) V) := by
    funext V; change _ = (((E.r0) ^ 2)⁻¹ * E.ψ0 U) * (iterKernel (spatialTorus3D L) β 2 U V *
      (E.ψ0 V * f V)); ring
  rw [hrew, integral_const_mul, ← transferOp_pow_eq_iterKernel (spatialTorus3D L) β 2 (by omega)]
  have hpow : (((transferOp (spatialTorus3D L) β) ^ 2) (E.ψ0 * f)) U =
      transferOp (spatialTorus3D L) β (transferOp (spatialTorus3D L) β (E.ψ0 * f)) U := by
    rw [sq]; rfl
  rw [hpow]
  have hT2 : transferOpNorm E (transferOpNorm E (E.ψ0 * f)) U =
      ((E.r0) ^ 2)⁻¹ * transferOp (spatialTorus3D L) β (transferOp (spatialTorus3D L) β (E.ψ0 * f)) U := by
    unfold transferOpNorm
    simp only [LinearMap.smul_apply, map_smul, BoundedMeasurableObs.coe_smul]
    ring
  have hdoob : transferOpNorm E (transferOpNorm E (E.ψ0 * f)) U =
      E.ψ0 U * doobMarkovOp E (doobMarkovOp E f) U := by
    rw [doobUnitary_intertwines, doobUnitary_intertwines]
    rfl
  have hstep : ((E.r0) ^ 2)⁻¹ * E.ψ0 U *
      transferOp (spatialTorus3D L) β (transferOp (spatialTorus3D L) β (E.ψ0 * f)) U =
      E.ψ0 U * (((E.r0) ^ 2)⁻¹ *
        transferOp (spatialTorus3D L) β (transferOp (spatialTorus3D L) β (E.ψ0 * f)) U) := by
    ring
  rw [hstep, ← hT2, hdoob]
  ring

/-- **Exact 1-Step Quadratic Form Identity:**
    `⟨φ, φ⟩_π - ⟨φ, P φ⟩_π = (1 / 2) * E_{π, P}[(φ(U_0) - φ(U_1))^2]`. -/
theorem oneStep_form_eq_half_oneStep_diff_sq
    (E : PrincipalEigenpair (spatialTorus3D L) β) (φ : BoundedMeasurableObs Cfg) :
    l2Inner (groundStateMeasure E) φ φ - l2Inner (groundStateMeasure E) φ (doobMarkovOp E φ) =
      (1 / 2 : ℝ) * oneStepJointExpect E (fun U V => (φ U - φ V) ^ 2) := by
  have hinner : ∀ U : Cfg,
      ∫ V, (E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
          E.ψ0 V * (φ U - φ V) ^ 2 ∂μL =
        (E.ψ0 U) ^ 2 * ((φ.pow 2) U - 2 * (φ U * doobMarkovOp E φ U) +
          doobMarkovOp E (φ.pow 2) U) := by
    intro U
    have hsplit : (fun V => (E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
        E.ψ0 V * (φ U - φ V) ^ 2) =
        fun V =>
          ((φ U) ^ 2 * ((E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
              E.ψ0 V * (1 : BoundedMeasurableObs Cfg) V) -
            (2 * φ U) * ((E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
              E.ψ0 V * φ V)) +
          ((E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
            E.ψ0 V * (φ.pow 2) V) := by
      funext V
      change _ = ((φ U) ^ 2 * (_ * 1) - (2 * φ U) * _) + (_ * (φ V) ^ 2)
      ring
    have hi1 := (oneStep_inner_integrable E U 1).const_mul ((φ U) ^ 2)
    have hi2 := (oneStep_inner_integrable E U φ).const_mul (2 * φ U)
    have hi12 : Integrable (fun V =>
        (φ U) ^ 2 * ((E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
            E.ψ0 V * (1 : BoundedMeasurableObs Cfg) V) -
          (2 * φ U) * ((E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
            E.ψ0 V * φ V)) μL := hi1.sub hi2
    have hi3 := oneStep_inner_integrable E U (φ.pow 2)
    rw [hsplit, integral_add hi12 hi3, integral_sub hi1 hi2,
      integral_const_mul, integral_const_mul,
      oneStep_inner_eval E U 1, oneStep_inner_eval E U φ, oneStep_inner_eval E U (φ.pow 2),
      doobMarkovOp_one]
    change (φ U) ^ 2 * ((E.ψ0 U) ^ 2 * 1) - 2 * φ U * ((E.ψ0 U) ^ 2 * doobMarkovOp E φ U) +
      (E.ψ0 U) ^ 2 * doobMarkovOp E (φ.pow 2) U =
      (E.ψ0 U) ^ 2 * ((φ U) ^ 2 - 2 * (φ U * doobMarkovOp E φ U) + doobMarkovOp E (φ.pow 2) U)
    ring
  unfold oneStepJointExpect
  simp_rw [hinner]
  have hobs_eq : (fun U => (E.ψ0 U) ^ 2 * ((φ.pow 2) U - 2 * (φ U * doobMarkovOp E φ U) +
      doobMarkovOp E (φ.pow 2) U)) =
      fun U => (E.ψ0 U) ^ 2 * (φ.pow 2 - (2 : ℝ) • (φ * doobMarkovOp E φ) +
        doobMarkovOp E (φ.pow 2)) U := by
    funext U
    change _ = (E.ψ0 U) ^ 2 * ((φ.pow 2) U - 2 * (φ U * doobMarkovOp E φ U) +
      doobMarkovOp E (φ.pow 2) U)
    rfl
  rw [hobs_eq, ← integral_groundStateMeasure E]
  have hI1 : Integrable (fun U => (φ.pow 2) U) (groundStateMeasure E) := (φ.pow 2).integrable _
  have hI2 : Integrable (fun U => ((2 : ℝ) • (φ * doobMarkovOp E φ)) U) (groundStateMeasure E) :=
    ((2 : ℝ) • (φ * doobMarkovOp E φ)).integrable _
  have hI12 : Integrable (fun U => (φ.pow 2) U - ((2 : ℝ) • (φ * doobMarkovOp E φ)) U)
      (groundStateMeasure E) := hI1.sub hI2
  have hI3 : Integrable (fun U => doobMarkovOp E (φ.pow 2) U) (groundStateMeasure E) :=
    (doobMarkovOp E (φ.pow 2)).integrable _
  have hadd : ∫ U, (φ.pow 2 - (2 : ℝ) • (φ * doobMarkovOp E φ) + doobMarkovOp E (φ.pow 2)) U
      ∂(groundStateMeasure E) =
      (∫ U, (φ.pow 2) U ∂(groundStateMeasure E)) -
      2 * (∫ U, φ U * doobMarkovOp E φ U ∂(groundStateMeasure E)) +
      (∫ U, doobMarkovOp E (φ.pow 2) U ∂(groundStateMeasure E)) := by
    have hfun : (fun U => (φ.pow 2 - (2 : ℝ) • (φ * doobMarkovOp E φ) +
        doobMarkovOp E (φ.pow 2)) U) =
        fun U => ((φ.pow 2) U - ((2 : ℝ) • (φ * doobMarkovOp E φ)) U) +
          doobMarkovOp E (φ.pow 2) U := rfl
    rw [hfun, integral_add hI12 hI3, integral_sub hI1 hI2]
    congr 1
    congr 1
    change ∫ U, 2 * (φ U * doobMarkovOp E φ U) ∂(groundStateMeasure E) = _
    rw [integral_const_mul]
  rw [hadd]
  have hstat : ∫ U, doobMarkovOp E (φ.pow 2) U ∂(groundStateMeasure E) =
      l2Inner (groundStateMeasure E) φ φ := by
    have h1 : ∫ U, doobMarkovOp E (φ.pow 2) U ∂(groundStateMeasure E) =
        l2Inner (groundStateMeasure E) 1 (doobMarkovOp E (φ.pow 2)) := by
      unfold l2Inner
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      change doobMarkovOp E (φ.pow 2) U = 1 * doobMarkovOp E (φ.pow 2) U
      ring
    rw [h1, doobMarkovOp_selfAdjoint, doobMarkovOp_one]
    unfold l2Inner
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change 1 * (φ U) ^ 2 = φ U * φ U
    ring
  have hnorm : ∫ U, (φ.pow 2) U ∂(groundStateMeasure E) = l2Inner (groundStateMeasure E) φ φ := by
    unfold l2Inner
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change (φ U) ^ 2 = φ U * φ U
    ring
  rw [hstat, hnorm]
  change l2Inner (groundStateMeasure E) φ φ - l2Inner (groundStateMeasure E) φ (doobMarkovOp E φ) =
    (1 / 2 : ℝ) * (l2Inner (groundStateMeasure E) φ φ -
      2 * l2Inner (groundStateMeasure E) φ (doobMarkovOp E φ) +
      l2Inner (groundStateMeasure E) φ φ)
  ring

/-- **Exact 2-Step Difference-Squared Identity for the One-Step Dirichlet Drop:**
    `‖φ‖²_π - ‖P φ‖²_π = (1 / 2) * E_{π, P^2}[(φ(U_0) - φ(U_2))^2]`. -/
theorem oneStep_dirichlet_eq_half_twoStep_diff_sq
    (E : PrincipalEigenpair (spatialTorus3D L) β) (φ : BoundedMeasurableObs Cfg) :
    l2NormSq (groundStateMeasure E) φ - l2NormSq (groundStateMeasure E) (doobMarkovOp E φ) =
      (1 / 2 : ℝ) * twoStepJointExpect E (fun U V => (φ U - φ V) ^ 2) := by
  have hinner : ∀ U : Cfg,
      ∫ V, ((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
          E.ψ0 V * (φ U - φ V) ^ 2 ∂μL =
        (E.ψ0 U) ^ 2 * ((φ.pow 2) U - 2 * (φ U * doobMarkovOp E (doobMarkovOp E φ) U) +
          doobMarkovOp E (doobMarkovOp E (φ.pow 2)) U) := by
    intro U
    have hsplit : (fun V => ((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
        E.ψ0 V * (φ U - φ V) ^ 2) =
        fun V =>
          ((φ U) ^ 2 * (((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
              E.ψ0 V * (1 : BoundedMeasurableObs Cfg) V) -
            (2 * φ U) * (((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
              E.ψ0 V * φ V)) +
          (((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
            E.ψ0 V * (φ.pow 2) V) := by
      funext V
      change _ = ((φ U) ^ 2 * (_ * 1) - (2 * φ U) * _) + (_ * (φ V) ^ 2)
      ring
    have hi1 := (twoStep_inner_integrable E U 1).const_mul ((φ U) ^ 2)
    have hi2 := (twoStep_inner_integrable E U φ).const_mul (2 * φ U)
    have hi12 : Integrable (fun V =>
        (φ U) ^ 2 * (((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
            E.ψ0 V * (1 : BoundedMeasurableObs Cfg) V) -
          (2 * φ U) * (((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
            E.ψ0 V * φ V)) μL := hi1.sub hi2
    have hi3 := twoStep_inner_integrable E U (φ.pow 2)
    rw [hsplit, integral_add hi12 hi3, integral_sub hi1 hi2,
      integral_const_mul, integral_const_mul,
      twoStep_inner_eval E U 1, twoStep_inner_eval E U φ, twoStep_inner_eval E U (φ.pow 2),
      doobMarkovOp_one, doobMarkovOp_one]
    change (φ U) ^ 2 * ((E.ψ0 U) ^ 2 * 1) -
      2 * φ U * ((E.ψ0 U) ^ 2 * doobMarkovOp E (doobMarkovOp E φ) U) +
      (E.ψ0 U) ^ 2 * doobMarkovOp E (doobMarkovOp E (φ.pow 2)) U =
      (E.ψ0 U) ^ 2 * ((φ U) ^ 2 - 2 * (φ U * doobMarkovOp E (doobMarkovOp E φ) U) +
        doobMarkovOp E (doobMarkovOp E (φ.pow 2)) U)
    ring
  unfold twoStepJointExpect
  simp_rw [hinner]
  have hobs_eq : (fun U => (E.ψ0 U) ^ 2 * ((φ.pow 2) U -
      2 * (φ U * doobMarkovOp E (doobMarkovOp E φ) U) +
      doobMarkovOp E (doobMarkovOp E (φ.pow 2)) U)) =
      fun U => (E.ψ0 U) ^ 2 * (φ.pow 2 - (2 : ℝ) • (φ * doobMarkovOp E (doobMarkovOp E φ)) +
        doobMarkovOp E (doobMarkovOp E (φ.pow 2))) U := by
    funext U
    change _ = (E.ψ0 U) ^ 2 * ((φ.pow 2) U - 2 * (φ U * doobMarkovOp E (doobMarkovOp E φ) U) +
      doobMarkovOp E (doobMarkovOp E (φ.pow 2)) U)
    rfl
  rw [hobs_eq, ← integral_groundStateMeasure E]
  have hI1 : Integrable (fun U => (φ.pow 2) U) (groundStateMeasure E) := (φ.pow 2).integrable _
  have hI2 : Integrable (fun U => ((2 : ℝ) • (φ * doobMarkovOp E (doobMarkovOp E φ))) U)
      (groundStateMeasure E) :=
    ((2 : ℝ) • (φ * doobMarkovOp E (doobMarkovOp E φ))).integrable _
  have hI12 : Integrable (fun U => (φ.pow 2) U -
      ((2 : ℝ) • (φ * doobMarkovOp E (doobMarkovOp E φ))) U) (groundStateMeasure E) :=
    hI1.sub hI2
  have hI3 : Integrable (fun U => doobMarkovOp E (doobMarkovOp E (φ.pow 2)) U)
      (groundStateMeasure E) :=
    (doobMarkovOp E (doobMarkovOp E (φ.pow 2))).integrable _
  have hadd : ∫ U, (φ.pow 2 - (2 : ℝ) • (φ * doobMarkovOp E (doobMarkovOp E φ)) +
      doobMarkovOp E (doobMarkovOp E (φ.pow 2))) U ∂(groundStateMeasure E) =
      (∫ U, (φ.pow 2) U ∂(groundStateMeasure E)) -
      2 * (∫ U, φ U * doobMarkovOp E (doobMarkovOp E φ) U ∂(groundStateMeasure E)) +
      (∫ U, doobMarkovOp E (doobMarkovOp E (φ.pow 2)) U ∂(groundStateMeasure E)) := by
    have hfun : (fun U => (φ.pow 2 - (2 : ℝ) • (φ * doobMarkovOp E (doobMarkovOp E φ)) +
        doobMarkovOp E (doobMarkovOp E (φ.pow 2))) U) =
        fun U => ((φ.pow 2) U - ((2 : ℝ) • (φ * doobMarkovOp E (doobMarkovOp E φ))) U) +
          doobMarkovOp E (doobMarkovOp E (φ.pow 2)) U := rfl
    rw [hfun, integral_add hI12 hI3, integral_sub hI1 hI2]
    congr 1
    congr 1
    change ∫ U, 2 * (φ U * doobMarkovOp E (doobMarkovOp E φ) U) ∂(groundStateMeasure E) = _
    rw [integral_const_mul]
  rw [hadd]
  have hmid : ∫ U, φ U * doobMarkovOp E (doobMarkovOp E φ) U ∂(groundStateMeasure E) =
      l2NormSq (groundStateMeasure E) (doobMarkovOp E φ) := by
    change l2Inner (groundStateMeasure E) φ (doobMarkovOp E (doobMarkovOp E φ)) = _
    rw [doobMarkovOp_selfAdjoint, l2Inner_self_eq_l2NormSq]
  have hstat : ∫ U, doobMarkovOp E (doobMarkovOp E (φ.pow 2)) U ∂(groundStateMeasure E) =
      l2NormSq (groundStateMeasure E) φ := by
    have h1 : ∫ U, doobMarkovOp E (doobMarkovOp E (φ.pow 2)) U ∂(groundStateMeasure E) =
        l2Inner (groundStateMeasure E) 1 (doobMarkovOp E (doobMarkovOp E (φ.pow 2))) := by
      unfold l2Inner
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      change doobMarkovOp E (doobMarkovOp E (φ.pow 2)) U =
        1 * doobMarkovOp E (doobMarkovOp E (φ.pow 2)) U
      ring
    rw [h1, doobMarkovOp_selfAdjoint, doobMarkovOp_one, doobMarkovOp_selfAdjoint, doobMarkovOp_one]
    unfold l2Inner l2NormSq
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change 1 * (φ U) ^ 2 = (φ U) ^ 2
    ring
  have hnorm : ∫ U, (φ.pow 2) U ∂(groundStateMeasure E) = l2NormSq (groundStateMeasure E) φ := rfl
  rw [hmid, hstat, hnorm]
  ring

/-- Direct specialization of `oneStep_dirichlet_eq_half_twoStep_diff_sq` to `oddY2Obs n α`,
    composing with `oddY2_oneStep_dirichlet_eq_cov_drop`. -/
theorem oddY2_cov_drop_eq_half_twoStep_diff_sq
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    oddY2TimeCov E n α 0 - oddY2TimeCov E n α 2 =
      (1 / 2 : ℝ) * twoStepJointExpect E (fun U V => ((oddY2Obs n α) U - (oddY2Obs n α) V) ^ 2) := by
  rw [← oddY2_oneStep_dirichlet_eq_cov_drop]
  exact oneStep_dirichlet_eq_half_twoStep_diff_sq E (oddY2Obs n α)

/-- **Unconditional One-Step Dirichlet Upper Bound via 1-Step Difference Squared:**
    Holds for EVERY `L ≥ 1`, `β : ℝ`, `E`, and bounded measurable `φ` (NO positivity assumption on
    `doobMarkovOp E` needed):
    `‖φ‖²_π - ‖P φ‖²_π = 2 ⟨φ, (I - P) φ⟩_π - ‖φ - P φ‖²_π ≤ E_{π, P}[(φ(U_0) - φ(U_1))^2]`. -/
theorem oneStep_dirichlet_le_oneStep_diff_sq
    (E : PrincipalEigenpair (spatialTorus3D L) β) (φ : BoundedMeasurableObs Cfg) :
    l2NormSq (groundStateMeasure E) φ - l2NormSq (groundStateMeasure E) (doobMarkovOp E φ) ≤
      oneStepJointExpect E (fun U V => (φ U - φ V) ^ 2) := by
  have hident : l2NormSq (groundStateMeasure E) φ -
      l2NormSq (groundStateMeasure E) (doobMarkovOp E φ) =
      2 * (l2Inner (groundStateMeasure E) φ φ -
        l2Inner (groundStateMeasure E) φ (doobMarkovOp E φ)) -
      l2NormSq (groundStateMeasure E) (φ - doobMarkovOp E φ) := by
    have hpt : (fun U => (φ U) ^ 2 - (doobMarkovOp E φ U) ^ 2) =
        fun U => 2 * (φ U * φ U - φ U * doobMarkovOp E φ U) -
          (φ U - doobMarkovOp E φ U) ^ 2 := by
      funext U; ring
    have hL : l2NormSq (groundStateMeasure E) φ -
        l2NormSq (groundStateMeasure E) (doobMarkovOp E φ) =
        ∫ U, ((φ U) ^ 2 - (doobMarkovOp E φ U) ^ 2) ∂(groundStateMeasure E) := by
      unfold l2NormSq
      have hp1 : Integrable (fun U => (φ U) ^ 2) (groundStateMeasure E) := (φ.pow 2).integrable _
      have hp2 : Integrable (fun U => (doobMarkovOp E φ U) ^ 2) (groundStateMeasure E) :=
        ((doobMarkovOp E φ).pow 2).integrable _
      rw [integral_sub hp1 hp2]
    have hR : 2 * (l2Inner (groundStateMeasure E) φ φ -
        l2Inner (groundStateMeasure E) φ (doobMarkovOp E φ)) -
        l2NormSq (groundStateMeasure E) (φ - doobMarkovOp E φ) =
        ∫ U, (2 * (φ U * φ U - φ U * doobMarkovOp E φ U) -
          (φ U - doobMarkovOp E φ U) ^ 2) ∂(groundStateMeasure E) := by
      unfold l2Inner l2NormSq
      have h1 : Integrable (fun U => φ U * φ U) (groundStateMeasure E) := (φ * φ).integrable _
      have h2 : Integrable (fun U => φ U * doobMarkovOp E φ U) (groundStateMeasure E) :=
        (φ * doobMarkovOp E φ).integrable _
      have h12 : Integrable (fun U => 2 * (φ U * φ U - φ U * doobMarkovOp E φ U))
          (groundStateMeasure E) := (h1.sub h2).const_mul 2
      have h3 : Integrable (fun U => (φ - doobMarkovOp E φ) U ^ 2) (groundStateMeasure E) :=
        ((φ - doobMarkovOp E φ).pow 2).integrable _
      rw [← integral_sub h1 h2, ← integral_const_mul, ← integral_sub h12 h3]
      rfl
    rw [hL, hR, hpt]
  rw [hident, oneStep_form_eq_half_oneStep_diff_sq]
  have hnn : 0 ≤ l2NormSq (groundStateMeasure E) (φ - doobMarkovOp E φ) :=
    l2NormSq_nonneg (groundStateMeasure E) _
  linarith

/-- Right-translation measurable equivalence `g ↦ (fun e => g e * U e)` on `Cfg`. -/
def rightMulCfgEquiv (U : Cfg) : Cfg ≃ᵐ Cfg where
  toFun g e := g e * U e
  invFun V e := V e * (U e)⁻¹
  left_inv g := by funext e; simp [mul_assoc]
  right_inv V := by funext e; simp [mul_assoc]
  measurable_toFun :=
    measurable_pi_lambda _ fun e => (measurable_pi_apply e).mul measurable_const
  measurable_invFun :=
    measurable_pi_lambda _ fun e => (measurable_pi_apply e).mul measurable_const

lemma measurePreserving_rightMulCfg (U : Cfg) :
    MeasurePreserving (rightMulCfgEquiv U) μL μL := by
  exact MeasureTheory.measurePreserving_pi
    (fun _ : (spatialTorus3D L).Edge => su2Haar)
    (fun _ : (spatialTorus3D L).Edge => su2Haar)
    (f := fun e g => g * U e)
    (fun e => measurePreserving_mul_right su2Haar (U e))

/-- **Exact Right-Translation Kinetic Resampling Identity:**
    Changing variables `V = fun e => g e * U e` preserves `sliceHaar`, giving
    `oneStepJointExpect E F` directly as an expectation over `(U, g)`. -/
theorem oneStepJointExpect_eq_resampling
    (E : PrincipalEigenpair (spatialTorus3D L) β) (F : Cfg → Cfg → ℝ) :
    oneStepJointExpect E F =
      ∫ U, ∫ g, (E.r0)⁻¹ * E.ψ0 U *
        wilsonTransferKernel (spatialTorus3D L) β U (fun e => g e * U e) *
        E.ψ0 (fun e => g e * U e) * F U (fun e => g e * U e) ∂μL ∂μL := by
  unfold oneStepJointExpect
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  exact ((measurePreserving_rightMulCfg U).integral_comp
    (rightMulCfgEquiv U).measurableEmbedding
    (fun V => (E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
      E.ψ0 V * F U V)).symm

/-- Exact kinetic term under right-translation resampling:
    `interSliceKinetic (spatialTorus3D L) U (fun e => g e * U e) = ∑ e, halfRe (g e).val`
    (depends ONLY on the link increment `g`). -/
theorem interSliceKinetic_resampling (U g : Cfg) :
    interSliceKinetic (spatialTorus3D L) U (fun e => g e * U e) =
      ∑ e : (spatialTorus3D L).Edge, halfRe (g e).val := by
  unfold interSliceKinetic
  refine Finset.sum_congr rfl fun e _ => ?_
  have hmul : U e * (g e * U e)⁻¹ = (g e)⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hmul, halfReTr_inv]
  rfl

/-- Specialization of `oneStep_dirichlet_le_oneStep_diff_sq` and `oneStepJointExpect_eq_resampling`
    to `oddY2Obs n α`. -/
theorem oddY2_oneStep_dirichlet_le_resampling
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    oddY2TimeCov E n α 0 - oddY2TimeCov E n α 2 ≤
        oneStepJointExpect E (fun U V => ((oddY2Obs n α) U - (oddY2Obs n α) V) ^ 2) ∧
      oneStepJointExpect E (fun U V => ((oddY2Obs n α) U - (oddY2Obs n α) V) ^ 2) =
        ∫ U, ∫ g, (E.r0)⁻¹ * E.ψ0 U *
          wilsonTransferKernel (spatialTorus3D L) β U (fun e => g e * U e) *
          E.ψ0 (fun e => g e * U e) *
          ((oddY2Obs n α) U - (oddY2Obs n α) (fun e => g e * U e)) ^ 2 ∂μL ∂μL := by
  refine ⟨?_, oneStepJointExpect_eq_resampling E _⟩
  rw [← oddY2_oneStep_dirichlet_eq_cov_drop]
  exact oneStep_dirichlet_le_oneStep_diff_sq E (oddY2Obs n α)

end KineticAndResampling

-- ============================================================================
-- Section 2: Exact Frobenius-Norm & Gauge-Invariant Link-Increment Bound
--            for `oddY2Obs 0 α` in Terms of `interSliceDefect`
-- ============================================================================

section FrobeniusAndKineticDefect

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- Squared Frobenius norm on `2 × 2` complex matrices:
    `matFrobSq X = ∑_{i, j} ‖X i j‖ ^ 2`. -/
def matFrobSq (X : Mat2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ‖X i j‖ ^ 2

/-- Frobenius norm on `2 × 2` complex matrices:
    `matFrob X = √(matFrobSq X)`. -/
def matFrob (X : Mat2) : ℝ :=
  Real.sqrt (matFrobSq X)

lemma matFrobSq_nonneg (X : Mat2) : 0 ≤ matFrobSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma matFrob_nonneg (X : Mat2) : 0 ≤ matFrob X :=
  Real.sqrt_nonneg _

lemma matFrob_sq (X : Mat2) : (matFrob X) ^ 2 = matFrobSq X :=
  Real.sq_sqrt (matFrobSq_nonneg X)

lemma matFrobSq_zero : matFrobSq (0 : Mat2) = 0 := by
  unfold matFrobSq; simp

lemma matFrob_zero : matFrob (0 : Mat2) = 0 := by
  unfold matFrob; rw [matFrobSq_zero, Real.sqrt_zero]

private lemma re_star_mul_self_eq_norm_sq (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Exact trace identity: `matFrobSq X = (Matrix.trace (star X * X)).re`. -/
lemma matFrobSq_eq_trace_re (X : Mat2) :
    matFrobSq X = (Matrix.trace (star X * X)).re := by
  unfold matFrobSq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Fin.sum_univ_two, Complex.add_re, re_star_mul_self_eq_norm_sq]
  ring

/-- **Exact `SU(2)` Frobenius-Trace Identity:**
    `matFrobSq (A.val - B.val) = 4 * (1 - halfRe (A.val * star B.val))`. -/
theorem matFrobSq_su2_sub (A B : SU2Mat) :
    matFrobSq (A.val - B.val) = 4 * (1 - halfRe (A.val * star B.val)) := by
  rw [matFrobSq_eq_trace_re]
  have hexp : star (A.val - B.val) * (A.val - B.val) =
      (1 : Mat2) + (1 : Mat2) - star A.val * B.val - star B.val * A.val := by
    rw [star_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, A.unitary_left, B.unitary_left]
    abel
  rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
    Complex.sub_re, Complex.sub_re, Complex.add_re]
  have htr1 : (Matrix.trace (1 : Mat2)).re = 2 := by
    simp [Matrix.trace]
  have htrBA : (Matrix.trace (star B.val * A.val)).re = 2 * halfRe (A.val * star B.val) := by
    rw [Matrix.trace_mul_comm]
    unfold halfRe; ring
  have htrAB : (Matrix.trace (star A.val * B.val)).re = 2 * halfRe (A.val * star B.val) := by
    have hstar : star (star B.val * A.val) = star A.val * B.val := by
      rw [star_mul, star_star]
    rw [← hstar]
    have htr_star : (Matrix.trace (star (star B.val * A.val))).re =
        (Matrix.trace (star B.val * A.val)).re := by
      have h : Matrix.trace (star (star B.val * A.val)) =
          star (Matrix.trace (star B.val * A.val)) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_apply, Fin.sum_univ_two, star_add]
      rw [h, RCLike.star_def, Complex.conj_re]
    rw [htr_star, htrBA]
  rw [htr1, htrAB, htrBA]
  ring

/-- Left unitary invariance of `matFrob`. -/
theorem matFrob_mul_left_unitary (U : SU2Mat) (X : Mat2) :
    matFrob (U.val * X) = matFrob X := by
  unfold matFrob
  congr 1
  rw [matFrobSq_eq_trace_re, matFrobSq_eq_trace_re, star_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (star U.val) U.val X, U.unitary_left, Matrix.one_mul]

/-- Right unitary invariance of `matFrob`. -/
theorem matFrob_mul_right_unitary (X : Mat2) (U : SU2Mat) :
    matFrob (X * U.val) = matFrob X := by
  unfold matFrob
  congr 1
  rw [matFrobSq_eq_trace_re, matFrobSq_eq_trace_re, star_mul, Matrix.mul_assoc,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc (star X * X) U.val (star U.val),
    U.unitary_right, Matrix.mul_one]

/-- Adjoint invariance of `matFrob`. -/
lemma matFrob_star (X : Mat2) : matFrob (star X) = matFrob X := by
  unfold matFrob matFrobSq
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.star_apply]

/-- Triangle inequality for `matFrob`. -/
theorem matFrob_triangle (X Y : Mat2) :
    matFrob (X + Y) ≤ matFrob X + matFrob Y := by
  have hnn : 0 ≤ matFrob X + matFrob Y := add_nonneg (matFrob_nonneg X) (matFrob_nonneg Y)
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have hcs : (∑ i : Fin 2, ∑ j : Fin 2, ‖X i j‖ * ‖Y i j‖) ^ 2 ≤
      matFrobSq X * matFrobSq Y := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2 × Fin 2))
      (fun p => ‖X p.1 p.2‖) (fun p => ‖Y p.1 p.2‖)
    simpa [matFrobSq, Fintype.sum_prod_type] using h
  have hcs' : ∑ i : Fin 2, ∑ j : Fin 2, ‖X i j‖ * ‖Y i j‖ ≤ matFrob X * matFrob Y := by
    have hlhs_nn : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖X i j‖ * ‖Y i j‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hrhs_nn : 0 ≤ matFrob X * matFrob Y := mul_nonneg (matFrob_nonneg X) (matFrob_nonneg Y)
    rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
    refine Real.sqrt_le_sqrt ?_
    rwa [mul_pow, matFrob_sq, matFrob_sq]
  have hsum : matFrobSq (X + Y) ≤
      matFrobSq X + 2 * (∑ i : Fin 2, ∑ j : Fin 2, ‖X i j‖ * ‖Y i j‖) + matFrobSq Y := by
    unfold matFrobSq
    have hpt : ∀ i j : Fin 2, ‖(X + Y) i j‖ ^ 2 ≤
        ‖X i j‖ ^ 2 + 2 * (‖X i j‖ * ‖Y i j‖) + ‖Y i j‖ ^ 2 := fun i j => by
      have htri : ‖X i j + Y i j‖ ≤ ‖X i j‖ + ‖Y i j‖ := norm_add_le _ _
      have hsq : ‖X i j + Y i j‖ ^ 2 ≤ (‖X i j‖ + ‖Y i j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      change ‖X i j + Y i j‖ ^ 2 ≤ _
      linarith
    calc ∑ i : Fin 2, ∑ j : Fin 2, ‖(X + Y) i j‖ ^ 2
        ≤ ∑ i : Fin 2, ∑ j : Fin 2, (‖X i j‖ ^ 2 + 2 * (‖X i j‖ * ‖Y i j‖) + ‖Y i j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = (∑ i : Fin 2, ∑ j : Fin 2, ‖X i j‖ ^ 2) +
          2 * (∑ i : Fin 2, ∑ j : Fin 2, ‖X i j‖ * ‖Y i j‖) +
          (∑ i : Fin 2, ∑ j : Fin 2, ‖Y i j‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  calc matFrobSq (X + Y)
      ≤ matFrobSq X + 2 * (matFrob X * matFrob Y) + matFrobSq Y := by linarith
    _ = (matFrob X + matFrob Y) ^ 2 := by
        rw [add_sq, matFrob_sq, matFrob_sq]; ring

/-- Sharp trace-difference to Frobenius bound:
    `|halfRe X - halfRe Y| ≤ (1 / Real.sqrt 2) * matFrob (X - Y)`. -/
theorem abs_halfRe_sub_le_frob (X Y : Mat2) :
    |halfRe X - halfRe Y| ≤ (1 / Real.sqrt 2) * matFrob (X - Y) := by
  have hrhs_nn : 0 ≤ (1 / Real.sqrt 2) * matFrob (X - Y) :=
    mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (matFrob_nonneg _)
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq hrhs_nn]
  refine Real.sqrt_le_sqrt ?_
  rw [sq_abs, mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), matFrob_sq]
  have hdiff : halfRe X - halfRe Y = ((X - Y) 0 0).re / 2 + ((X - Y) 1 1).re / 2 := by
    unfold halfRe
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Complex.add_re, Complex.sub_re]
    ring
  rw [hdiff]
  have h00 : ((X - Y) 0 0).re ^ 2 ≤ ‖(X - Y) 0 0‖ ^ 2 := by
    have h := Complex.abs_re_le_norm ((X - Y) 0 0)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have h11 : ((X - Y) 1 1).re ^ 2 ≤ ‖(X - Y) 1 1‖ ^ 2 := by
    have h := Complex.abs_re_le_norm ((X - Y) 1 1)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hdiag : ‖(X - Y) 0 0‖ ^ 2 + ‖(X - Y) 1 1‖ ^ 2 ≤ matFrobSq (X - Y) := by
    unfold matFrobSq
    simp only [Fin.sum_univ_two]
    nlinarith [sq_nonneg ‖(X - Y) 0 1‖, sq_nonneg ‖(X - Y) 1 0‖]
  nlinarith [sq_nonneg (((X - Y) 0 0).re - ((X - Y) 1 1).re)]

/-- Telescoping unitary product bound for two `SU2Mat` products of length 2. -/
lemma matFrob_su2_mul_sub (A B A' B' : SU2Mat) :
    matFrob (A.val * B.val - A'.val * B'.val) ≤
      matFrob (A.val - A'.val) + matFrob (B.val - B'.val) := by
  have hsplit : A.val * B.val - A'.val * B'.val =
      (A.val - A'.val) * B.val + A'.val * (B.val - B'.val) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [hsplit]
  calc matFrob ((A.val - A'.val) * B.val + A'.val * (B.val - B'.val))
      ≤ matFrob ((A.val - A'.val) * B.val) + matFrob (A'.val * (B.val - B'.val)) :=
        matFrob_triangle _ _
    _ = matFrob (A.val - A'.val) + matFrob (B.val - B'.val) := by
        rw [matFrob_mul_right_unitary, matFrob_mul_left_unitary]

/-- **Telescoping Unitary Product Bound:**
    for any two equal-length lists of `SU2Mat` elements,
    `matFrob (As.prod.val - Bs.prod.val) ≤ (List.zipWith (fun A B => matFrob (A.val - B.val)) As Bs).sum`. -/
theorem matFrob_listProd_sub_le :
    ∀ (As Bs : List SU2Mat), As.length = Bs.length →
      matFrob (As.prod.val - Bs.prod.val) ≤
        (List.zipWith (fun A B => matFrob (A.val - B.val)) As Bs).sum
  | [], [], _ => by
      simp [matFrob_zero]
  | a :: as, b :: bs, hlen => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.prod_cons, List.zipWith_cons_cons, List.sum_cons]
      have h1 : matFrob ((a * as.prod).val - (b * bs.prod).val) ≤
          matFrob (a.val - b.val) + matFrob (as.prod.val - bs.prod.val) :=
        matFrob_su2_mul_sub a as.prod b bs.prod
      have ih := matFrob_listProd_sub_le as bs hlen
      linarith
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

/-- Inter-slice kinetic defect:
    `interSliceDefect U V = ∑_e (1 - halfRe ((U e).val * star (V e).val))`. -/
def interSliceDefect (U V : Cfg) : ℝ :=
  ∑ e : (spatialTorus3D L).Edge, (1 - halfRe ((U e).val * star (V e).val))

lemma interSliceDefect_nonneg (U V : Cfg) : 0 ≤ interSliceDefect U V := by
  unfold interSliceDefect
  refine Finset.sum_nonneg fun e _ => ?_
  have h := matFrobSq_su2_sub (U e) (V e)
  have hnn := matFrobSq_nonneg ((U e).val - (V e).val)
  linarith

lemma interSliceDefect_le_six_cube (U V : Cfg) :
    interSliceDefect U V ≤ 6 * (L : ℝ) ^ 3 := by
  unfold interSliceDefect
  have hterm : ∀ e : (spatialTorus3D L).Edge,
      1 - halfRe ((U e).val * star (V e).val) ≤ 2 := fun e => by
    have hmul : (U e).val * star (V e).val = (U e * (V e)⁻¹).val := rfl
    rw [hmul]
    have habs := abs_le.mp (abs_halfRe_su2Mat_le_one (U e * (V e)⁻¹))
    linarith
  calc ∑ e : (spatialTorus3D L).Edge, (1 - halfRe ((U e).val * star (V e).val))
      ≤ ∑ _e : (spatialTorus3D L).Edge, (2 : ℝ) := Finset.sum_le_sum fun e _ => hterm e
    _ = 6 * (L : ℝ) ^ 3 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : Fintype.card (spatialTorus3D L).Edge = 3 * L ^ 3 := by
          change Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3
          simp only [Fintype.card_prod, Fintype.card_fin]
          ring
        rw [hcard]; push_cast; ring

/-- Exact identity `interSliceDefect U V = 3 * L^3 - interSliceKinetic (spatialTorus3D L) U V`. -/
theorem interSliceDefect_eq_sub_interSliceKinetic (U V : Cfg) :
    interSliceDefect U V = 3 * (L : ℝ) ^ 3 - interSliceKinetic (spatialTorus3D L) U V := by
  unfold interSliceDefect interSliceKinetic
  rw [Finset.sum_sub_distrib]
  have hcard : (∑ _e : (spatialTorus3D L).Edge, (1 : ℝ)) = 3 * (L : ℝ) ^ 3 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hc : Fintype.card (spatialTorus3D L).Edge = 3 * L ^ 3 := by
      change Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring
    rw [hc]; push_cast; ring
  rw [hcard]
  congr 1

private lemma list_map_range_sum (m : ℕ) (f : ℕ → ℝ) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private lemma matFrob_lineAtSU2_sub_le (d : Fin 3) (x : Fin L × Fin L × Fin L) (U V : Cfg) :
    matFrob ((lineAtSU2 d x U).val - (lineAtSU2 d x V).val) ≤
      ∑ t : Fin L, matFrob ((U (lineEdge d t.val (transU d x) (transV d x))).val -
        (V (lineEdge d t.val (transU d x) (transV d x))).val) := by
  open Fin.NatCast in
  unfold lineAtSU2
  have hzip := matFrob_listProd_sub_le
    ((List.range L).map fun k => U (lineEdge d ((coord x d).val + k) (transU d x) (transV d x)))
    ((List.range L).map fun k => V (lineEdge d ((coord x d).val + k) (transU d x) (transV d x)))
    (by simp)
  have hzip_eq : (List.zipWith (fun A B => matFrob (A.val - B.val))
      ((List.range L).map fun k => U (lineEdge d ((coord x d).val + k) (transU d x) (transV d x)))
      ((List.range L).map fun k => V (lineEdge d ((coord x d).val + k) (transU d x) (transV d x)))).sum =
      ∑ k ∈ Finset.range L, matFrob
        ((U (lineEdge d ((coord x d).val + k) (transU d x) (transV d x))).val -
         (V (lineEdge d ((coord x d).val + k) (transU d x) (transV d x))).val) := by
    rw [List.zipWith_map_left, List.zipWith_map_right]
    have hz : ∀ l : List ℕ, (List.zipWith (fun k k' => matFrob
        ((U (lineEdge d ((coord x d).val + k) (transU d x) (transV d x))).val -
         (V (lineEdge d ((coord x d).val + k') (transU d x) (transV d x))).val)) l l).sum =
        (l.map fun k => matFrob
          ((U (lineEdge d ((coord x d).val + k) (transU d x) (transV d x))).val -
           (V (lineEdge d ((coord x d).val + k) (transU d x) (transV d x))).val)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih => simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons, ih]
    rw [hz (List.range L), list_map_range_sum]
  rw [hzip_eq] at hzip
  refine hzip.trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv (Equiv.addLeft (coord x d)) _ _ fun k => ?_
  have hmod : (((coord x d).val + k.val : ℕ) : Fin L) = (((coord x d + k).val : ℕ) : Fin L) := by
    rw [Fin.cast_val_eq_self, Nat.cast_add, Fin.cast_val_eq_self, Fin.cast_val_eq_self]
  unfold lineEdge
  simp only [Equiv.coe_addLeft, hmod]

private lemma abs_oddCross0_sub_le (x : Fin L × Fin L × Fin L) (U V : Cfg) :
    |oddCross0 x U - oddCross0 x V| ≤
      Real.sqrt 2 * (matFrob ((lineAtSU2 0 x U).val - (lineAtSU2 0 x V).val) +
        matFrob ((lineAtSU2 1 x U).val - (lineAtSU2 1 x V).val)) := by
  unfold oddCross0
  rw [lineAt_linkField_eq_su2Val 0 x U, lineAt_linkField_eq_su2Val 1 x U,
      lineAt_linkField_eq_su2Val 0 x V, lineAt_linkField_eq_su2Val 1 x V]
  set A := lineAtSU2 0 x U
  set B := lineAtSU2 1 x U
  set A' := lineAtSU2 0 x V
  set B' := lineAtSU2 1 x V
  set a := halfRe A.val
  set b := halfRe B.val
  set c := halfRe (A.val * B.val) - halfRe (A.val * star B.val)
  set a' := halfRe A'.val
  set b' := halfRe B'.val
  set c' := halfRe (A'.val * B'.val) - halfRe (A'.val * star B'.val)
  have ha : |a| ≤ 1 := abs_halfRe_su2Mat_le_one A
  have hb : |b| ≤ 1 := abs_halfRe_su2Mat_le_one B
  have ha' : |a'| ≤ 1 := abs_halfRe_su2Mat_le_one A'
  have hb' : |b'| ≤ 1 := abs_halfRe_su2Mat_le_one B'
  have hc : |c| ≤ 2 := by
    have h1 : |halfRe (A.val * B.val)| ≤ 1 := abs_halfRe_su2Mat_le_one (A * B)
    have h2 : |halfRe (A.val * star B.val)| ≤ 1 := by
      have hstar : star B.val = B⁻¹.val := rfl
      rw [hstar]; exact abs_halfRe_su2Mat_le_one (A * B⁻¹)
    exact (abs_sub _ _).trans (by linarith)
  have hda : |a - a'| ≤ (1 / Real.sqrt 2) * matFrob (A.val - A'.val) :=
    abs_halfRe_sub_le_frob A.val A'.val
  have hdb : |b - b'| ≤ (1 / Real.sqrt 2) * matFrob (B.val - B'.val) :=
    abs_halfRe_sub_le_frob B.val B'.val
  have hdAB : |halfRe (A.val * B.val) - halfRe (A'.val * B'.val)| ≤
      (1 / Real.sqrt 2) * (matFrob (A.val - A'.val) + matFrob (B.val - B'.val)) :=
    (abs_halfRe_sub_le_frob _ _).trans
      (mul_le_mul_of_nonneg_left (matFrob_su2_mul_sub A B A' B')
        (one_div_nonneg.mpr (Real.sqrt_nonneg _)))
  have hdABs : |halfRe (A.val * star B.val) - halfRe (A'.val * star B'.val)| ≤
      (1 / Real.sqrt 2) * (matFrob (A.val - A'.val) + matFrob (B.val - B'.val)) := by
    have hstar : matFrob (A.val * star B.val - A'.val * star B'.val) ≤
        matFrob (A.val - A'.val) + matFrob (B.val - B'.val) := by
      have h1 := matFrob_su2_mul_sub A B⁻¹ A' B'⁻¹
      have hinv : matFrob (B⁻¹.val - B'⁻¹.val) = matFrob (B.val - B'.val) := by
        change matFrob (star B.val - star B'.val) = matFrob (B.val - B'.val)
        rw [← star_sub, matFrob_star]
      rw [hinv] at h1
      exact h1
    exact (abs_halfRe_sub_le_frob _ _).trans
      (mul_le_mul_of_nonneg_left hstar (one_div_nonneg.mpr (Real.sqrt_nonneg _)))
  have hdc : |c - c'| ≤
      (2 / Real.sqrt 2) * (matFrob (A.val - A'.val) + matFrob (B.val - B'.val)) := by
    have hrew : c - c' = (halfRe (A.val * B.val) - halfRe (A'.val * B'.val)) -
        (halfRe (A.val * star B.val) - halfRe (A'.val * star B'.val)) := by ring
    have h2 : (1 / Real.sqrt 2 : ℝ) * (matFrob (A.val - A'.val) + matFrob (B.val - B'.val)) +
        (1 / Real.sqrt 2) * (matFrob (A.val - A'.val) + matFrob (B.val - B'.val)) =
        (2 / Real.sqrt 2) * (matFrob (A.val - A'.val) + matFrob (B.val - B'.val)) := by ring
    rw [hrew]
    calc |(halfRe (A.val * B.val) - halfRe (A'.val * B'.val)) -
            (halfRe (A.val * star B.val) - halfRe (A'.val * star B'.val))|
        ≤ |halfRe (A.val * B.val) - halfRe (A'.val * B'.val)| +
          |halfRe (A.val * star B.val) - halfRe (A'.val * star B'.val)| := abs_sub _ _
      _ ≤ (2 / Real.sqrt 2) * (matFrob (A.val - A'.val) + matFrob (B.val - B'.val)) := by
          linarith
  have hident : 1 / 2 * a * b * c - 1 / 2 * a' * b' * c' =
      (1 / 2) * ((a - a') * b * c + a' * (b - b') * c + a' * b' * (c - c')) := by ring
  rw [hident, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have htri : |(a - a') * b * c + a' * (b - b') * c + a' * b' * (c - c')| ≤
      |a - a'| * |b| * |c| + |a'| * |b - b'| * |c| + |a'| * |b'| * |c - c'| := by
    calc |(a - a') * b * c + a' * (b - b') * c + a' * b' * (c - c')|
        ≤ |(a - a') * b * c + a' * (b - b') * c| + |a' * b' * (c - c')| := abs_add_le _ _
      _ ≤ |(a - a') * b * c| + |a' * (b - b') * c| + |a' * b' * (c - c')| := by
          linarith [abs_add_le ((a - a') * b * c) (a' * (b - b') * c)]
      _ = |a - a'| * |b| * |c| + |a'| * |b - b'| * |c| + |a'| * |b'| * |c - c'| := by
          simp only [abs_mul]
  have ht1 : |a - a'| * |b| * |c| ≤ 2 * |a - a'| := by
    have hbc : |b| * |c| ≤ 2 := by nlinarith [abs_nonneg b, abs_nonneg c]
    nlinarith [abs_nonneg (a - a')]
  have ht2 : |a'| * |b - b'| * |c| ≤ 2 * |b - b'| := by
    have hac : |a'| * |c| ≤ 2 := by nlinarith [abs_nonneg a', abs_nonneg c]
    nlinarith [abs_nonneg (b - b')]
  have ht3 : |a'| * |b'| * |c - c'| ≤ |c - c'| := by
    have hab' : |a'| * |b'| ≤ 1 := by nlinarith [abs_nonneg a', abs_nonneg b']
    nlinarith [abs_nonneg (c - c')]
  have h2sq : (2 / Real.sqrt 2 : ℝ) = Real.sqrt 2 := by
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcomb_eq : (1 / Real.sqrt 2 : ℝ) * matFrob (A.val - A'.val) +
      (1 / Real.sqrt 2) * matFrob (B.val - B'.val) +
      (1 / 2) * ((2 / Real.sqrt 2) * (matFrob (A.val - A'.val) + matFrob (B.val - B'.val))) =
      (2 / Real.sqrt 2) * (matFrob (A.val - A'.val) + matFrob (B.val - B'.val)) := by ring
  have hcomb : (1 / 2 : ℝ) * (2 * |a - a'| + 2 * |b - b'| + |c - c'|) ≤
      (2 / Real.sqrt 2) * (matFrob (A.val - A'.val) + matFrob (B.val - B'.val)) := by
    linarith
  rw [h2sq] at hcomb
  linarith

/-- **Exact Pointwise Link-Increment Bound for `oddY2Obs 0 α`:**
    For EVERY `L ≥ 1`, `α : ℝ`, and `U V : Cfg`:
    `((oddY2Obs 0 α) U - (oddY2Obs 0 α) V) ^ 2 ≤ (24 / (L : ℝ)) * interSliceDefect U V`. -/
theorem oddY2Obs_zero_diff_sq_le_interSliceDefect (α : ℝ) (U V : Cfg) :
    ((oddY2Obs (L := L) 0 α) U - (oddY2Obs (L := L) 0 α) V) ^ 2 ≤
      (24 / (L : ℝ)) * interSliceDefect U V := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  set δ : (spatialTorus3D L).Edge → ℝ := fun e => matFrob ((U e).val - (V e).val)
  have hsum0 : ∑ x : Fin L × Fin L × Fin L,
      ∑ t : Fin L, δ (lineEdge 0 t.val (transU 0 x) (transV 0 x)) =
      (L : ℝ) * ∑ x : Fin L × Fin L × Fin L, δ (x, (0 : Fin 3)) := by
    have hinner : ∀ x : Fin L × Fin L × Fin L,
        ∑ t : Fin L, δ (lineEdge 0 t.val (transU 0 x) (transV 0 x)) =
          ∑ t : Fin L, δ ((t, x.2.1, x.2.2), (0 : Fin 3)) := fun x =>
      Finset.sum_congr rfl fun t _ => by
        unfold lineEdge linePt transU transV
        simp [Fin.cast_val_eq_self]
    simp_rw [hinner]
    simp only [Fintype.sum_prod_type]
    have hconst :
        (∑ x1 : Fin L, ∑ x2 : Fin L, ∑ t : Fin L, δ ((t, x1, x2), (0 : Fin 3))) =
          ∑ t : Fin L, ∑ x1 : Fin L, ∑ x2 : Fin L, δ ((t, x1, x2), (0 : Fin 3)) := by
      have h1 : (∑ x1 : Fin L, ∑ x2 : Fin L, ∑ t : Fin L, δ ((t, x1, x2), (0 : Fin 3))) =
          ∑ x1 : Fin L, ∑ t : Fin L, ∑ x2 : Fin L, δ ((t, x1, x2), (0 : Fin 3)) :=
        Finset.sum_congr rfl fun x1 _ => Finset.sum_comm
      rw [h1, Finset.sum_comm]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum1 : ∑ x : Fin L × Fin L × Fin L,
      ∑ t : Fin L, δ (lineEdge 1 t.val (transU 1 x) (transV 1 x)) =
      (L : ℝ) * ∑ x : Fin L × Fin L × Fin L, δ (x, (1 : Fin 3)) := by
    have hinner : ∀ x : Fin L × Fin L × Fin L,
        ∑ t : Fin L, δ (lineEdge 1 t.val (transU 1 x) (transV 1 x)) =
          ∑ t : Fin L, δ ((x.1, t, x.2.2), (1 : Fin 3)) := fun x =>
      Finset.sum_congr rfl fun t _ => by
        unfold lineEdge linePt transU transV
        simp [Fin.cast_val_eq_self]
    simp_rw [hinner]
    simp only [Fintype.sum_prod_type]
    have hswap : ∀ (x0 : Fin L),
        (∑ _x1 : Fin L, ∑ x2 : Fin L, ∑ t : Fin L, δ ((x0, t, x2), (1 : Fin 3))) =
          (L : ℝ) * ∑ t : Fin L, ∑ x2 : Fin L, δ ((x0, t, x2), (1 : Fin 3)) := fun x0 => by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      rw [Finset.sum_comm]
    simp_rw [hswap, ← Finset.mul_sum]
  have hsum01_le : (∑ x : Fin L × Fin L × Fin L, δ (x, (0 : Fin 3))) +
      (∑ x : Fin L × Fin L × Fin L, δ (x, (1 : Fin 3))) ≤
      ∑ e : (spatialTorus3D L).Edge, δ e := by
    have hsplit : ∑ e : (spatialTorus3D L).Edge, δ e =
        (∑ x : Fin L × Fin L × Fin L, δ (x, (0 : Fin 3))) +
        (∑ x : Fin L × Fin L × Fin L, δ (x, (1 : Fin 3))) +
        (∑ x : Fin L × Fin L × Fin L, δ (x, (2 : Fin 3))) := by
      change ∑ p : (Fin L × Fin L × Fin L) × Fin 3, δ p = _
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, Finset.sum_add_distrib]
    have h2nn : 0 ≤ ∑ x : Fin L × Fin L × Fin L, δ (x, (2 : Fin 3)) :=
      Finset.sum_nonneg fun _ _ => matFrob_nonneg _
    linarith
  have habs_le : |(oddY2Obs (L := L) 0 α) U - (oddY2Obs (L := L) 0 α) V| ≤
      (Real.sqrt 2 / (L : ℝ) ^ 2) * ∑ e : (spatialTorus3D L).Edge, δ e := by
    rw [oddY2Obs_zero_eq_avg_oddCross0, oddY2Obs_zero_eq_avg_oddCross0, ← mul_sub,
      ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos hL_pos 3))]
    have hstep1 : |∑ x : Fin L × Fin L × Fin L, (oddCross0 x U - oddCross0 x V)| ≤
        Real.sqrt 2 * ((L : ℝ) * ∑ e : (spatialTorus3D L).Edge, δ e) := by
      calc |∑ x : Fin L × Fin L × Fin L, (oddCross0 x U - oddCross0 x V)|
          ≤ ∑ x : Fin L × Fin L × Fin L, |oddCross0 x U - oddCross0 x V| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : Fin L × Fin L × Fin L,
              Real.sqrt 2 * (matFrob ((lineAtSU2 0 x U).val - (lineAtSU2 0 x V).val) +
                matFrob ((lineAtSU2 1 x U).val - (lineAtSU2 1 x V).val)) :=
            Finset.sum_le_sum fun x _ => abs_oddCross0_sub_le x U V
        _ = Real.sqrt 2 * ((∑ x : Fin L × Fin L × Fin L,
              matFrob ((lineAtSU2 0 x U).val - (lineAtSU2 0 x V).val)) +
              (∑ x : Fin L × Fin L × Fin L,
                matFrob ((lineAtSU2 1 x U).val - (lineAtSU2 1 x V).val))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ Real.sqrt 2 * ((L : ℝ) * ∑ x : Fin L × Fin L × Fin L, δ (x, (0 : Fin 3)) +
              (L : ℝ) * ∑ x : Fin L × Fin L × Fin L, δ (x, (1 : Fin 3))) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            rw [← hsum0, ← hsum1]
            exact add_le_add
              (Finset.sum_le_sum fun x _ => matFrob_lineAtSU2_sub_le 0 x U V)
              (Finset.sum_le_sum fun x _ => matFrob_lineAtSU2_sub_le 1 x U V)
        _ ≤ Real.sqrt 2 * ((L : ℝ) * ∑ e : (spatialTorus3D L).Edge, δ e) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left hsum01_le hL_pos.le
    calc (1 / (L : ℝ) ^ 3) * |∑ x : Fin L × Fin L × Fin L, (oddCross0 x U - oddCross0 x V)|
        ≤ (1 / (L : ℝ) ^ 3) * (Real.sqrt 2 * ((L : ℝ) * ∑ e : (spatialTorus3D L).Edge, δ e)) :=
          mul_le_mul_of_nonneg_left hstep1 (one_div_nonneg.mpr (pow_nonneg hL_pos.le 3))
      _ = (Real.sqrt 2 / (L : ℝ) ^ 2) * ∑ e : (spatialTorus3D L).Edge, δ e := by
          field_simp [hL_pos.ne']
  have hcs : (∑ e : (spatialTorus3D L).Edge, δ e) ^ 2 ≤
      12 * (L : ℝ) ^ 3 * interSliceDefect U V := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (spatialTorus3D L).Edge)
      (fun _ => (1 : ℝ)) δ
    have hcard : (∑ _e : (spatialTorus3D L).Edge, (1 : ℝ) ^ 2) = 3 * (L : ℝ) ^ 3 := by
      simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hc : Fintype.card (spatialTorus3D L).Edge = 3 * L ^ 3 := by
        change Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3
        simp only [Fintype.card_prod, Fintype.card_fin]
        ring
      rw [hc]; push_cast; ring
    have hsq : ∑ e : (spatialTorus3D L).Edge, (δ e) ^ 2 = 4 * interSliceDefect U V := by
      unfold interSliceDefect
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      change (matFrob ((U e).val - (V e).val)) ^ 2 = _
      rw [matFrob_sq, matFrobSq_su2_sub]
    simp only [one_mul] at h
    rw [hcard, hsq] at h
    linarith
  have hsq_le := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq_le
  calc ((oddY2Obs (L := L) 0 α) U - (oddY2Obs (L := L) 0 α) V) ^ 2
      ≤ 2 / ((L : ℝ) ^ 2) ^ 2 * (∑ e : (spatialTorus3D L).Edge, δ e) ^ 2 := hsq_le
    _ ≤ 2 / ((L : ℝ) ^ 2) ^ 2 * (12 * (L : ℝ) ^ 3 * interSliceDefect U V) :=
        mul_le_mul_of_nonneg_left hcs (div_nonneg (by norm_num) (sq_nonneg _))
    _ = (24 / (L : ℝ)) * interSliceDefect U V := by
        field_simp [hL_pos.ne']
        ring

/-- Unconditional gauge invariance of `oddY2Obs n α` (independent of any eigenpair `E`). -/
theorem oddY2Obs_gaugeInvariant (n : ℕ) (α : ℝ)
    (h : GaugeGroup (spatialTorus3D L)) (V : Cfg) :
    (oddY2Obs (L := L) n α) (gaugeAct (spatialTorus3D L) h V) = (oddY2Obs (L := L) n α) V := by
  have hrefl_gauge : refl1Cfg (gaugeAct (spatialTorus3D L) h V) =
      gaugeAct (spatialTorus3D L) (fun x => h (refl1Site x)) (refl1Cfg V) := by
    funext ⟨⟨x0, x1, x2⟩, d⟩
    fin_cases d
    · rfl
    · change (h (x0, -x1 - 1, x2) * V ((x0, -x1 - 1, x2), 1) *
          (h (x0, (-x1 - 1) + 1, x2))⁻¹)⁻¹ =
        h (x0, -x1, x2) * (V ((x0, -x1 - 1, x2), 1))⁻¹ * (h (x0, -(x1 + 1), x2))⁻¹
      have h1 : (-x1 - 1 : Fin L) + 1 = -x1 := by abel
      have h2 : -(x1 + 1 : Fin L) = -x1 - 1 := by abel
      rw [h1, h2, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
    · rfl
  change (1 / 2 : ℝ) * (coordY2Obs (zeroModeFull n α (gaugeAct (spatialTorus3D L) h V)) -
      coordY2Obs (zeroModeFull n α (refl1Cfg (gaugeAct (spatialTorus3D L) h V)))) =
    (1 / 2 : ℝ) * (coordY2Obs (zeroModeFull n α V) -
      coordY2Obs (zeroModeFull n α (refl1Cfg V)))
  rw [hrefl_gauge, zeroModeFull_gaugeInvariant, zeroModeFull_gaugeInvariant]

/-- **Gauge-Invariant Lift of the Pointwise Link-Increment Bound:**
    for ANY spatial gauge transformation `h : GaugeGroup (spatialTorus3D L)`,
    `((oddY2Obs 0 α) U - (oddY2Obs 0 α) V) ^ 2 ≤
      (24 / (L : ℝ)) * interSliceDefect U (gaugeAct (spatialTorus3D L) h V)`. -/
theorem oddY2Obs_zero_diff_sq_le_interSliceDefect_gauge (α : ℝ)
    (h : GaugeGroup (spatialTorus3D L)) (U V : Cfg) :
    ((oddY2Obs (L := L) 0 α) U - (oddY2Obs (L := L) 0 α) V) ^ 2 ≤
      (24 / (L : ℝ)) * interSliceDefect U (gaugeAct (spatialTorus3D L) h V) := by
  rw [← oddY2Obs_gaugeInvariant 0 α h V]
  exact oddY2Obs_zero_diff_sq_le_interSliceDefect α U (gaugeAct (spatialTorus3D L) h V)

/-- Mean per-link kinetic defect under the actual stationary 1-step Wilson joint law:
    `meanKineticDefect E = (1 / (3 * L^3)) * E_{π, P}[interSliceDefect(U_0, U_1)]`. -/
def meanKineticDefect (E : PrincipalEigenpair (spatialTorus3D L) β) : ℝ :=
  (1 / (3 * (L : ℝ) ^ 3)) * oneStepJointExpect E interSliceDefect

lemma meanKineticDefect_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β) :
    0 ≤ meanKineticDefect E := by
  unfold meanKineticDefect oneStepJointExpect
  refine mul_nonneg (one_div_nonneg.mpr (by positivity)) ?_
  refine integral_nonneg fun U => integral_nonneg fun V => ?_
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr E.r0_pos.le) (E.ψ0_pos U).le)
      (wilsonTransferKernel_pos (spatialTorus3D L) β U V).le) (E.ψ0_pos V).le)
    (interSliceDefect_nonneg U V)

private lemma continuous_interSliceDefect :
    Continuous (Function.uncurry (interSliceDefect (L := L))) := by
  unfold Function.uncurry interSliceDefect
  refine continuous_finsetSum _ fun e _ => continuous_const.sub ?_
  have hU : Continuous (fun p : Cfg × Cfg => (p.1 e).val) :=
    (continuous_apply e).comp (continuous_linkField.comp continuous_fst)
  have hV : Continuous (fun p : Cfg × Cfg => star (p.2 e).val) :=
    ((continuous_apply e).comp (continuous_linkField.comp continuous_snd)).star
  exact continuous_halfRe.comp (hU.mul hV)

private lemma oneStepJointExpect_mono_of_bounded_meas
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    {F G : Cfg → Cfg → ℝ} {MF MG : ℝ}
    (hFm : Measurable (Function.uncurry F)) (hFb : ∀ U V, |F U V| ≤ MF)
    (hGm : Measurable (Function.uncurry G)) (hGb : ∀ U V, |G U V| ≤ MG)
    (hle : ∀ U V, F U V ≤ G U V) :
    oneStepJointExpect E F ≤ oneStepJointExpect E G := by
  rcases E.ψ0.nonneg_bound with ⟨Mψ, hMψ0, hMψ⟩
  have hMF0 : 0 ≤ MF := le_trans (abs_nonneg _) (hFb (fun _ => 1) (fun _ => 1))
  have hMG0 : 0 ≤ MG := le_trans (abs_nonneg _) (hGb (fun _ => 1) (fun _ => 1))
  set Cw : ℝ := (E.r0)⁻¹ * Mψ * kernelCMax (spatialTorus3D L) |β| * Mψ
  have hCw0 : 0 ≤ Cw := by
    have := kernelCMax_pos (spatialTorus3D L) |β|
    have := E.r0_pos
    positivity
  have hweight_bd : ∀ U V,
      |(E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V * E.ψ0 V| ≤ Cw := fun U V => by
    have hnn : 0 ≤ (E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V * E.ψ0 V :=
      mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr E.r0_pos.le) (E.ψ0_pos U).le)
        (wilsonTransferKernel_pos (spatialTorus3D L) β U V).le) (E.ψ0_pos V).le
    rw [abs_of_nonneg hnn]
    have hU : E.ψ0 U ≤ Mψ := (le_abs_self _).trans (hMψ U)
    have hV : E.ψ0 V ≤ Mψ := (le_abs_self _).trans (hMψ V)
    have hK : wilsonTransferKernel (spatialTorus3D L) β U V ≤ kernelCMax (spatialTorus3D L) |β| :=
      (wilsonTransferKernel_bounds_abs (spatialTorus3D L) β U V).2
    have h1 : (E.r0)⁻¹ * E.ψ0 U ≤ (E.r0)⁻¹ * Mψ :=
      mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr E.r0_pos.le)
    have h2 : (E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V ≤
        (E.r0)⁻¹ * Mψ * kernelCMax (spatialTorus3D L) |β| :=
      mul_le_mul h1 hK (wilsonTransferKernel_pos _ _ _ _).le (mul_nonneg (inv_nonneg.mpr E.r0_pos.le) hMψ0)
    exact mul_le_mul h2 hV (E.ψ0_pos V).le
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr E.r0_pos.le) hMψ0) (kernelCMax_pos _ _).le)
  have hweight_meas : Measurable (fun p : Cfg × Cfg =>
      (E.r0)⁻¹ * E.ψ0 p.1 * wilsonTransferKernel (spatialTorus3D L) β p.1 p.2 * E.ψ0 p.2) :=
    ((measurable_const.mul (E.ψ0.measurable'.comp measurable_fst)).mul
      (measurable_wilsonTransferKernel (spatialTorus3D L) β)).mul
      (E.ψ0.measurable'.comp measurable_snd)
  have hint_inner : ∀ (H : Cfg → Cfg → ℝ) (MH : ℝ),
      Measurable (Function.uncurry H) → (∀ U V, |H U V| ≤ MH) → 0 ≤ MH →
      (∀ U, Integrable (fun V => (E.r0)⁻¹ * E.ψ0 U *
        wilsonTransferKernel (spatialTorus3D L) β U V * E.ψ0 V * H U V) μL) ∧
      Integrable (fun U => ∫ V, (E.r0)⁻¹ * E.ψ0 U *
        wilsonTransferKernel (spatialTorus3D L) β U V * E.ψ0 V * H U V ∂μL) μL := by
    intro H MH hHm hHb hMH0
    have hjoint_m : Measurable (fun p : Cfg × Cfg =>
        (E.r0)⁻¹ * E.ψ0 p.1 * wilsonTransferKernel (spatialTorus3D L) β p.1 p.2 *
          E.ψ0 p.2 * H p.1 p.2) :=
      hweight_meas.mul hHm
    refine ⟨fun U => ?_, ?_⟩
    · refine Integrable.of_bound
        (hjoint_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Cw * MH) (Eventually.of_forall fun V => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hweight_bd U V) (hHb U V) (abs_nonneg _) hCw0
    · refine Integrable.of_bound
        hjoint_m.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (Cw * MH) (Eventually.of_forall fun U => ?_)
      calc ‖∫ V, (E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
              E.ψ0 V * H U V ∂μL‖
          ≤ ∫ V, ‖(E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
              E.ψ0 V * H U V‖ ∂μL := norm_integral_le_integral_norm _
        _ ≤ ∫ _V, (Cw * MH) ∂μL := by
            refine integral_mono ?_ (integrable_const _) fun V => ?_
            · exact (Integrable.of_bound
                (hjoint_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
                (Cw * MH) (Eventually.of_forall fun V' => by
                  dsimp only [Function.comp_apply, id_eq]
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul (hweight_bd U V') (hHb U V') (abs_nonneg _) hCw0)).norm
            · rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hweight_bd U V) (hHb U V) (abs_nonneg _) hCw0
        _ = Cw * MH := by rw [integral_const, probReal_univ, one_smul]
  obtain ⟨hFi, hFo⟩ := hint_inner F MF hFm hFb hMF0
  obtain ⟨hGi, hGo⟩ := hint_inner G MG hGm hGb hMG0
  unfold oneStepJointExpect
  refine integral_mono hFo hGo fun U => integral_mono (hFi U) (hGi U) fun V => ?_
  have hw_nn : 0 ≤ (E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V * E.ψ0 V :=
    mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr E.r0_pos.le) (E.ψ0_pos U).le)
      (wilsonTransferKernel_pos (spatialTorus3D L) β U V).le) (E.ψ0_pos V).le
  exact mul_le_mul_of_nonneg_left (hle U V) hw_nn

/-- **Unconditional Actual-Time-Law Kinetic-Defect Upper Bound for `oddY2Obs 0 α`:**
    `oddY2TimeCov E 0 α 0 - oddY2TimeCov E 0 α 2 ≤ 72 * (L : ℝ) ^ 2 * meanKineticDefect E`. -/
theorem oddY2Obs_zero_dirichlet_le_kineticDefect
    (E : PrincipalEigenpair (spatialTorus3D L) β) (α : ℝ) :
    oddY2TimeCov E 0 α 0 - oddY2TimeCov E 0 α 2 ≤
      72 * (L : ℝ) ^ 2 * meanKineticDefect E := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have h1 := (oddY2_oneStep_dirichlet_le_resampling E 0 α).1
  have hFm : Measurable (Function.uncurry fun U V : Cfg =>
      ((oddY2Obs (L := L) 0 α) U - (oddY2Obs (L := L) 0 α) V) ^ 2) :=
    ((((oddY2Obs 0 α).measurable'.comp measurable_fst).sub
      ((oddY2Obs 0 α).measurable'.comp measurable_snd)).pow_const 2)
  have hFb : ∀ U V : Cfg, |((oddY2Obs (L := L) 0 α) U - (oddY2Obs (L := L) 0 α) V) ^ 2| ≤ 4 := by
    intro U V
    rw [abs_of_nonneg (sq_nonneg _)]
    have hU := abs_oddY2Obs_le_one (L := L) 0 α U
    have hV := abs_oddY2Obs_le_one (L := L) 0 α V
    have hsub : |(oddY2Obs (L := L) 0 α) U - (oddY2Obs (L := L) 0 α) V| ≤ 2 :=
      (abs_sub _ _).trans (by linarith)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
    rw [sq_abs] at hsq
    linarith
  have hGm : Measurable (Function.uncurry fun U V : Cfg =>
      (24 / (L : ℝ)) * interSliceDefect U V) :=
    measurable_const.mul continuous_interSliceDefect.measurable
  have hGb : ∀ U V : Cfg, |(24 / (L : ℝ)) * interSliceDefect U V| ≤
      (24 / (L : ℝ)) * (6 * (L : ℝ) ^ 3) := fun U V => by
    rw [abs_of_nonneg (mul_nonneg (div_nonneg (by norm_num) hL_pos.le) (interSliceDefect_nonneg U V))]
    exact mul_le_mul_of_nonneg_left (interSliceDefect_le_six_cube U V)
      (div_nonneg (by norm_num) hL_pos.le)
  have h2 : oneStepJointExpect E (fun U V => ((oddY2Obs 0 α) U - (oddY2Obs 0 α) V) ^ 2) ≤
      oneStepJointExpect E (fun U V => (24 / (L : ℝ)) * interSliceDefect U V) :=
    oneStepJointExpect_mono_of_bounded_meas E hFm hFb hGm hGb
      (fun U V => oddY2Obs_zero_diff_sq_le_interSliceDefect α U V)
  have hpull : oneStepJointExpect E (fun U V => (24 / (L : ℝ)) * interSliceDefect U V) =
      (24 / (L : ℝ)) * oneStepJointExpect E interSliceDefect := by
    unfold oneStepJointExpect
    have hrew : ∀ U, (fun V => (E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
        E.ψ0 V * ((24 / (L : ℝ)) * interSliceDefect U V)) =
        fun V => (24 / (L : ℝ)) * ((E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
          E.ψ0 V * interSliceDefect U V) := fun U => by funext V; ring
    simp_rw [hrew, integral_const_mul]
  have hmean : (24 / (L : ℝ)) * oneStepJointExpect E interSliceDefect =
      72 * (L : ℝ) ^ 2 * meanKineticDefect E := by
    unfold meanKineticDefect
    field_simp [hL_pos.ne']
    ring
  linarith

private lemma measurable_one_sub_halfRe_su2 :
    Measurable (fun A : SU2Mat => 1 - halfRe A.val) :=
  (continuous_const.sub (continuous_halfRe.comp continuous_induced_dom)).measurable

/-- **Gauge-Fixed Actual-Time-Law Kinetic-Defect Upper Bound for `oddY2Obs 0 α`:**
    for ANY measurable gauge-fixing map `h : Cfg → Cfg → GaugeGroup (spatialTorus3D L)`,
    `oddY2TimeCov E 0 α 0 - oddY2TimeCov E 0 α 2 ≤
      (24 / (L : ℝ)) * oneStepJointExpect E (fun U V => interSliceDefect U (gaugeAct _ (h U V) V))`. -/
theorem oddY2Obs_zero_dirichlet_le_kineticDefect_gauge
    (E : PrincipalEigenpair (spatialTorus3D L) β) (α : ℝ)
    (h : Cfg → Cfg → GaugeGroup (spatialTorus3D L))
    (hh : Measurable (Function.uncurry h)) :
    oddY2TimeCov E 0 α 0 - oddY2TimeCov E 0 α 2 ≤
      (24 / (L : ℝ)) * oneStepJointExpect E
        (fun U V => interSliceDefect U (gaugeAct (spatialTorus3D L) (h U V) V)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have h1 := (oddY2_oneStep_dirichlet_le_resampling E 0 α).1
  have hFm : Measurable (Function.uncurry fun U V : Cfg =>
      ((oddY2Obs (L := L) 0 α) U - (oddY2Obs (L := L) 0 α) V) ^ 2) :=
    ((((oddY2Obs 0 α).measurable'.comp measurable_fst).sub
      ((oddY2Obs 0 α).measurable'.comp measurable_snd)).pow_const 2)
  have hFb : ∀ U V : Cfg, |((oddY2Obs (L := L) 0 α) U - (oddY2Obs (L := L) 0 α) V) ^ 2| ≤ 4 := by
    intro U V
    rw [abs_of_nonneg (sq_nonneg _)]
    have hU := abs_oddY2Obs_le_one (L := L) 0 α U
    have hV := abs_oddY2Obs_le_one (L := L) 0 α V
    have hsub : |(oddY2Obs (L := L) 0 α) U - (oddY2Obs (L := L) 0 α) V| ≤ 2 :=
      (abs_sub _ _).trans (by linarith)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
    rw [sq_abs] at hsq
    linarith
  have hGm : Measurable (Function.uncurry fun U V : Cfg =>
      (24 / (L : ℝ)) * interSliceDefect U (gaugeAct (spatialTorus3D L) (h U V) V)) := by
    have heq : (Function.uncurry fun U V : Cfg =>
        (24 / (L : ℝ)) * interSliceDefect U (gaugeAct (spatialTorus3D L) (h U V) V)) =
        fun p : Cfg × Cfg =>
          (24 / (L : ℝ)) * ∑ e : (spatialTorus3D L).Edge,
            (1 - halfRe (p.1 e * (gaugeAct (spatialTorus3D L) (h p.1 p.2) p.2 e)⁻¹).val) := by
      funext ⟨U, V⟩; rfl
    rw [heq]
    refine measurable_const.mul (Finset.measurable_sum _ fun e _ => ?_)
    have hU : Measurable (fun p : Cfg × Cfg => p.1 e) :=
      (measurable_pi_apply e).comp measurable_fst
    have hsrc : Measurable (fun p : Cfg × Cfg => h p.1 p.2 ((spatialTorus3D L).src e)) :=
      (measurable_pi_apply ((spatialTorus3D L).src e)).comp hh
    have hdst : Measurable (fun p : Cfg × Cfg => (h p.1 p.2 ((spatialTorus3D L).dst e))⁻¹) :=
      continuous_inv.measurable.comp ((measurable_pi_apply ((spatialTorus3D L).dst e)).comp hh)
    have hV : Measurable (fun p : Cfg × Cfg => p.2 e) :=
      (measurable_pi_apply e).comp measurable_snd
    have hmul1 : Measurable (fun p : Cfg × Cfg => h p.1 p.2 ((spatialTorus3D L).src e) * p.2 e) :=
      continuous_mul.measurable.comp (hsrc.prodMk hV)
    have hgV : Measurable (fun p : Cfg × Cfg =>
        gaugeAct (spatialTorus3D L) (h p.1 p.2) p.2 e) :=
      continuous_mul.measurable.comp (hmul1.prodMk hdst)
    have hprod : Measurable (fun p : Cfg × Cfg =>
        p.1 e * (gaugeAct (spatialTorus3D L) (h p.1 p.2) p.2 e)⁻¹) :=
      continuous_mul.measurable.comp (hU.prodMk (continuous_inv.measurable.comp hgV))
    exact measurable_one_sub_halfRe_su2.comp hprod
  have hGb : ∀ U V : Cfg,
      |(24 / (L : ℝ)) * interSliceDefect U (gaugeAct (spatialTorus3D L) (h U V) V)| ≤
        (24 / (L : ℝ)) * (6 * (L : ℝ) ^ 3) := fun U V => by
    rw [abs_of_nonneg (mul_nonneg (div_nonneg (by norm_num) hL_pos.le)
      (interSliceDefect_nonneg U _))]
    exact mul_le_mul_of_nonneg_left (interSliceDefect_le_six_cube U _)
      (div_nonneg (by norm_num) hL_pos.le)
  have h2 : oneStepJointExpect E (fun U V => ((oddY2Obs 0 α) U - (oddY2Obs 0 α) V) ^ 2) ≤
      oneStepJointExpect E (fun U V =>
        (24 / (L : ℝ)) * interSliceDefect U (gaugeAct (spatialTorus3D L) (h U V) V)) :=
    oneStepJointExpect_mono_of_bounded_meas E hFm hFb hGm hGb
      (fun U V => oddY2Obs_zero_diff_sq_le_interSliceDefect_gauge α (h U V) U V)
  have hpull : oneStepJointExpect E (fun U V =>
        (24 / (L : ℝ)) * interSliceDefect U (gaugeAct (spatialTorus3D L) (h U V) V)) =
      (24 / (L : ℝ)) * oneStepJointExpect E
        (fun U V => interSliceDefect U (gaugeAct (spatialTorus3D L) (h U V) V)) := by
    unfold oneStepJointExpect
    have hrew : ∀ U, (fun V => (E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
        E.ψ0 V * ((24 / (L : ℝ)) * interSliceDefect U (gaugeAct (spatialTorus3D L) (h U V) V))) =
        fun V => (24 / (L : ℝ)) * ((E.r0)⁻¹ * E.ψ0 U * wilsonTransferKernel (spatialTorus3D L) β U V *
          E.ψ0 V * interSliceDefect U (gaugeAct (spatialTorus3D L) (h U V) V)) := fun U => by
      funext V; ring
    simp_rw [hrew, integral_const_mul]
  linarith

end FrobeniusAndKineticDefect

-- ============================================================================
-- Section 3: Scale-Free Order-`a` Relative Bound on the Pinned Trajectory
--            (Allowing `v(a) → 0`)
-- ============================================================================

section ScaleFreeTrajectory

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- Pure-odd one-step Rayleigh ratio of `oddY2Obs n α` under the actual Wilson ground-state law:
    `oddY2Rayleigh E n α = (oddY2TimeCov 0 - oddY2TimeCov 2) / Var_π(oddY2Obs n α)`. -/
def oddY2Rayleigh (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) : ℝ :=
  (oddY2TimeCov E n α 0 - oddY2TimeCov E n α 2) /
    l2NormSq (groundStateMeasure E) (oddY2Obs n α)

lemma oddY2Rayleigh_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    0 ≤ oddY2Rayleigh E n α := by
  unfold oddY2Rayleigh
  rw [← oddY2_oneStep_dirichlet_eq_cov_drop]
  have hnum : 0 ≤ l2NormSq (groundStateMeasure E) (oddY2Obs n α) -
      l2NormSq (groundStateMeasure E) (doobMarkovOp E (oddY2Obs n α)) := by
    have h1 : l2NormSq (groundStateMeasure E) (oddY2Obs n α) =
        l2NormSq (sliceHaar (spatialTorus3D L)) (oddY2SoftVec E n α) :=
      l2NormSq_groundState_oddY2Obs_eq E n α
    have h2 : l2NormSq (groundStateMeasure E) (doobMarkovOp E (oddY2Obs n α)) =
        l2NormSq (sliceHaar (spatialTorus3D L)) (transferOpNorm E (oddY2SoftVec E n α)) := by
      rw [← l2Inner_self_eq_l2NormSq, ← doobUnitary_inner, ← doobUnitary_intertwines,
        l2Inner_self_eq_l2NormSq]
      rfl
    rw [h1, h2]
    exact oneStep_dirichlet_nonneg E (oddY2SoftVec E n α)
  exact div_nonneg hnum (oddY2Obs_var_pos E n α).le

/-- **Pure-Odd Rayleigh Upper Bound via 1-Step Resampling Ratio:**
    `oddY2Rayleigh E n α ≤ E_{π, P}[(oddY2Obs(U_0) - oddY2Obs(U_1))^2] / Var_π(oddY2Obs)`. -/
theorem oddY2Rayleigh_le_oneStep_resampling_ratio
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    oddY2Rayleigh E n α ≤
      oneStepJointExpect E (fun U V => ((oddY2Obs n α) U - (oddY2Obs n α) V) ^ 2) /
        l2NormSq (groundStateMeasure E) (oddY2Obs n α) := by
  unfold oddY2Rayleigh
  exact div_le_div_of_nonneg_right (oddY2_oneStep_dirichlet_le_resampling E n α).1
    (oddY2Obs_var_pos E n α).le

/-- **Pure-Odd Rayleigh Upper Bound via Kinetic Defect (`n = 0`):**
    `oddY2Rayleigh E 0 α ≤ (72 * (L : ℝ) ^ 2 * meanKineticDefect E) / Var_π(oddY2Obs 0 α)`. -/
theorem oddY2Rayleigh_le_kineticDefect_div_var
    (E : PrincipalEigenpair (spatialTorus3D L) β) (α : ℝ) :
    oddY2Rayleigh E 0 α ≤
      (72 * (L : ℝ) ^ 2 * meanKineticDefect E) /
        l2NormSq (groundStateMeasure E) (oddY2Obs 0 α) := by
  unfold oddY2Rayleigh
  exact div_le_div_of_nonneg_right (oddY2Obs_zero_dirichlet_le_kineticDefect E α)
    (oddY2Obs_var_pos E 0 α).le

/-- **Scale-Free Order-`a` Trajectory Criterion (Allowing `v_k → 0`):**
    Along any trajectory `(L_k, β_k, E_k, n_k, α_k, a_k)` with `a_k > 0` and ANY positive variance
    scale `v_k > 0` (explicitly allowed to vanish `v_k → 0`) satisfying
    `v_k ≤ Var_{ν_k}(oddY2Obs (n_k) (α_k))` and
    `E_{π_k, P_k}[(oddY2Obs(U_0) - oddY2Obs(U_1))^2] / (a_k * v_k) → 0`,
    we conclude `oddY2Rayleigh (E_k) (n_k) (α_k) / a_k → 0` (i.e. `D_1 / Var = o(a_k)`). -/
theorem oddY2Rayleigh_tendsto_zero_of_scaleFree_resampling
    (L : ℕ → ℕ) [∀ k, NeZero (L k)] (β : ℕ → ℝ)
    (E : ∀ k, PrincipalEigenpair (spatialTorus3D (L k)) (β k))
    (n : ℕ → ℕ) (α a v : ℕ → ℝ)
    (ha_pos : ∀ᶠ k in atTop, 0 < a k)
    (hv_pos : ∀ᶠ k in atTop, 0 < v k)
    (hv_le : ∀ᶠ k in atTop,
      v k ≤ l2NormSq (groundStateMeasure (E k)) (oddY2Obs (n k) (α k)))
    (hresamp : Tendsto (fun k =>
      oneStepJointExpect (E k)
        (fun U V => ((oddY2Obs (n k) (α k)) U - (oddY2Obs (n k) (α k)) V) ^ 2) /
        (a k * v k)) atTop (𝓝 0)) :
    Tendsto (fun k => oddY2Rayleigh (E k) (n k) (α k) / a k) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ hresamp
  · filter_upwards [ha_pos] with k hak
    exact div_nonneg (oddY2Rayleigh_nonneg (E k) (n k) (α k)) hak.le
  · filter_upwards [ha_pos, hv_pos, hv_le] with k hak hvk hvle
    have hnum_nn : 0 ≤ oneStepJointExpect (E k)
        (fun U V => ((oddY2Obs (n k) (α k)) U - (oddY2Obs (n k) (α k)) V) ^ 2) := by
      unfold oneStepJointExpect
      refine integral_nonneg fun U => integral_nonneg fun V => ?_
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (E k).r0_pos.le) ((E k).ψ0_pos U).le)
          (wilsonTransferKernel_pos (spatialTorus3D (L k)) (β k) U V).le) ((E k).ψ0_pos V).le)
        (sq_nonneg _)
    have hstep1 : oddY2Rayleigh (E k) (n k) (α k) ≤
        oneStepJointExpect (E k)
          (fun U V => ((oddY2Obs (n k) (α k)) U - (oddY2Obs (n k) (α k)) V) ^ 2) / v k := by
      calc oddY2Rayleigh (E k) (n k) (α k)
          ≤ oneStepJointExpect (E k)
              (fun U V => ((oddY2Obs (n k) (α k)) U - (oddY2Obs (n k) (α k)) V) ^ 2) /
              l2NormSq (groundStateMeasure (E k)) (oddY2Obs (n k) (α k)) :=
            oddY2Rayleigh_le_oneStep_resampling_ratio (E k) (n k) (α k)
        _ ≤ oneStepJointExpect (E k)
              (fun U V => ((oddY2Obs (n k) (α k)) U - (oddY2Obs (n k) (α k)) V) ^ 2) / v k :=
            div_le_div_of_nonneg_left hnum_nn hvk hvle
    have hstep2 := div_le_div_of_nonneg_right hstep1 hak.le
    rwa [div_div, mul_comm (v k) (a k)] at hstep2

end ScaleFreeTrajectory

-- ============================================================================
-- Section 4: Explicit Quantitative Failure of the Naive Lipschitz Kinetic Bound
--            on the Actual Wilson Time Law
-- ============================================================================

section NaiveLipschitzFailure

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- Since `|oddY2Obs n α U| ≤ 1` and `groundStateMeasure E` is a probability measure,
    `l2NormSq (groundStateMeasure E) (oddY2Obs n α) ≤ 1`. -/
lemma l2NormSq_oddY2Obs_le_one (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    l2NormSq (groundStateMeasure E) (oddY2Obs n α) ≤ 1 := by
  unfold l2NormSq
  calc ∫ U, ((oddY2Obs n α) U) ^ 2 ∂(groundStateMeasure E)
      ≤ ∫ _U, (1 : ℝ) ∂(groundStateMeasure E) := by
        refine integral_mono (((oddY2Obs n α).pow 2).integrable _) (integrable_const _) fun U => ?_
        have h := abs_oddY2Obs_le_one (L := L) n α U
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
        simpa [sq_abs] using hsq
    _ = 1 := by rw [integral_const, probReal_univ, one_smul]

/-- Lower bound on the naive Lipschitz kinetic ratio bound:
    `72 * L^2 * meanKineticDefect E ≤ (72 * L^2 * meanKineticDefect E) / Var_π(oddY2Obs 0 α)`. -/
lemma naive_lipschitz_kinetic_bound_ge_numerator
    (E : PrincipalEigenpair (spatialTorus3D L) β) (α : ℝ) :
    72 * (L : ℝ) ^ 2 * meanKineticDefect E ≤
      (72 * (L : ℝ) ^ 2 * meanKineticDefect E) /
        l2NormSq (groundStateMeasure E) (oddY2Obs 0 α) := by
  have hnum_nn : 0 ≤ 72 * (L : ℝ) ^ 2 * meanKineticDefect E :=
    mul_nonneg (by positivity) (meanKineticDefect_nonneg E)
  have hvar_pos : 0 < l2NormSq (groundStateMeasure E) (oddY2Obs 0 α) :=
    oddY2Obs_var_pos E 0 α
  have hvar_le : l2NormSq (groundStateMeasure E) (oddY2Obs 0 α) ≤ 1 :=
    l2NormSq_oddY2Obs_le_one E 0 α
  calc 72 * (L : ℝ) ^ 2 * meanKineticDefect E
      = (72 * (L : ℝ) ^ 2 * meanKineticDefect E) / 1 := (div_one _).symm
    _ ≤ (72 * (L : ℝ) ^ 2 * meanKineticDefect E) /
          l2NormSq (groundStateMeasure E) (oddY2Obs 0 α) :=
        div_le_div_of_nonneg_left hnum_nn hvar_pos hvar_le

/-- **Explicit Quantitative Failure of the Naive Lipschitz Kinetic Bound on the Actual Wilson Law:**
    Along ANY trajectory `(L_k, β_k, E_k, α_k, a_k)` where:
    - `meanKineticDefect (E k) ≥ c / β k` (`c > 0`, `β k > 0`) eventually,
    - `(L k : ℝ) ^ 2 / β k → +∞` (i.e. `β_k = o(L_k ^ 2)`, including asymptotic freedom
      `β_k = O(log L_k)`),
    1. the naive Lipschitz kinetic ratio bound `(72 * L_k^2 * meanKineticDefect E_k) / Var`
       diverges to `+∞`, AND
    2. for any bounded positive lattice spacing `0 < a_k ≤ A`, its `a_k`-normalized ratio also
       diverges to `+∞`.
    This particular upper estimate cannot certify an `O(a_k)` or `O(1)` bound on
    `oddY2Rayleigh` along those trajectories. -/
theorem naive_lipschitz_kinetic_bound_fails_continuum_ratio
    (L : ℕ → ℕ) [∀ k, NeZero (L k)] (β : ℕ → ℝ)
    (E : ∀ k, PrincipalEigenpair (spatialTorus3D (L k)) (β k))
    (α a : ℕ → ℝ) {c A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hβ_pos : ∀ᶠ k in atTop, 0 < β k)
    (hdefect_lb : ∀ᶠ k in atTop, c / β k ≤ meanKineticDefect (E k))
    (hL2_div_β : Tendsto (fun k => ((L k : ℝ) ^ 2) / β k) atTop atTop)
    (ha_bd : ∀ᶠ k in atTop, 0 < a k ∧ a k ≤ A) :
    Tendsto (fun k =>
      (72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k)) /
        l2NormSq (groundStateMeasure (E k)) (oddY2Obs 0 (α k))) atTop atTop ∧
    Tendsto (fun k =>
      ((72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k)) /
        l2NormSq (groundStateMeasure (E k)) (oddY2Obs 0 (α k))) / a k) atTop atTop := by
  have hscaled : Tendsto (fun k => (72 * c) * (((L k : ℝ) ^ 2) / β k)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) hL2_div_β
  have hpart1 : Tendsto (fun k =>
      (72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k)) /
        l2NormSq (groundStateMeasure (E k)) (oddY2Obs 0 (α k))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hscaled
    filter_upwards [hβ_pos, hdefect_lb] with k _hβp hdef
    have h1 : (72 * c) * (((L k : ℝ) ^ 2) / β k) ≤ 72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k) := by
      have hmul : 72 * (L k : ℝ) ^ 2 * (c / β k) ≤ 72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k) :=
        mul_le_mul_of_nonneg_left hdef (by positivity)
      have heq : (72 * c) * (((L k : ℝ) ^ 2) / β k) = 72 * (L k : ℝ) ^ 2 * (c / β k) := by ring
      linarith
    exact h1.trans (naive_lipschitz_kinetic_bound_ge_numerator (E k) (α k))
  have hscaled2 : Tendsto (fun k => (72 * c / A) * (((L k : ℝ) ^ 2) / β k)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) hL2_div_β
  have hpart2 : Tendsto (fun k =>
      ((72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k)) /
        l2NormSq (groundStateMeasure (E k)) (oddY2Obs 0 (α k))) / a k) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hscaled2
    filter_upwards [hβ_pos, hdefect_lb, ha_bd] with k _hβp hdef ⟨hak_pos, hak_le⟩
    have h1 : (72 * c) * (((L k : ℝ) ^ 2) / β k) ≤
        (72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k)) /
          l2NormSq (groundStateMeasure (E k)) (oddY2Obs 0 (α k)) := by
      have hmul : 72 * (L k : ℝ) ^ 2 * (c / β k) ≤ 72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k) :=
        mul_le_mul_of_nonneg_left hdef (by positivity)
      have heq : (72 * c) * (((L k : ℝ) ^ 2) / β k) = 72 * (L k : ℝ) ^ 2 * (c / β k) := by ring
      exact (by linarith : (72 * c) * (((L k : ℝ) ^ 2) / β k) ≤ _).trans
        (naive_lipschitz_kinetic_bound_ge_numerator (E k) (α k))
    have hnum_nn : 0 ≤ (72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k)) /
        l2NormSq (groundStateMeasure (E k)) (oddY2Obs 0 (α k)) :=
      div_nonneg (mul_nonneg (by positivity) (meanKineticDefect_nonneg (E k)))
        (oddY2Obs_var_pos (E k) 0 (α k)).le
    have hstep1 : ((72 * c) * (((L k : ℝ) ^ 2) / β k)) / A ≤
        ((72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k)) /
          l2NormSq (groundStateMeasure (E k)) (oddY2Obs 0 (α k))) / A :=
      div_le_div_of_nonneg_right h1 hA.le
    have hstep2 : ((72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k)) /
          l2NormSq (groundStateMeasure (E k)) (oddY2Obs 0 (α k))) / A ≤
        ((72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k)) /
          l2NormSq (groundStateMeasure (E k)) (oddY2Obs 0 (α k))) / a k :=
      div_le_div_of_nonneg_left hnum_nn hak_pos hak_le
    have heq : (72 * c / A) * (((L k : ℝ) ^ 2) / β k) =
        ((72 * c) * (((L k : ℝ) ^ 2) / β k)) / A := by ring
    linarith
  exact ⟨hpart1, hpart2⟩

end NaiveLipschitzFailure

end

-- ============================================================================
-- Axiom Audit
-- ============================================================================

#print axioms oneStep_form_eq_half_oneStep_diff_sq
#print axioms oneStep_dirichlet_eq_half_twoStep_diff_sq
#print axioms oddY2_cov_drop_eq_half_twoStep_diff_sq
#print axioms oneStep_dirichlet_le_oneStep_diff_sq
#print axioms oneStepJointExpect_eq_resampling
#print axioms interSliceKinetic_resampling
#print axioms oddY2_oneStep_dirichlet_le_resampling
#print axioms matFrobSq_su2_sub
#print axioms matFrob_mul_left_unitary
#print axioms matFrob_mul_right_unitary
#print axioms matFrob_triangle
#print axioms abs_halfRe_sub_le_frob
#print axioms matFrob_listProd_sub_le
#print axioms interSliceDefect_eq_sub_interSliceKinetic
#print axioms oddY2Obs_zero_diff_sq_le_interSliceDefect
#print axioms oddY2Obs_gaugeInvariant
#print axioms oddY2Obs_zero_diff_sq_le_interSliceDefect_gauge
#print axioms oddY2Obs_zero_dirichlet_le_kineticDefect
#print axioms oddY2Obs_zero_dirichlet_le_kineticDefect_gauge
#print axioms oddY2Rayleigh_le_oneStep_resampling_ratio
#print axioms oddY2Rayleigh_le_kineticDefect_div_var
#print axioms oddY2Rayleigh_tendsto_zero_of_scaleFree_resampling
#print axioms naive_lipschitz_kinetic_bound_fails_continuum_ratio

end MathIR.YM.R2ZeroModeH2OddKineticResamplingBridge
