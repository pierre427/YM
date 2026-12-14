/-
  MathIR/YM/SU2ThreeSliceWeightedIMSGradientBridge.lean
  -----------------------------------------------------
  P0 (2026-12-02): Weighted IMS Gradient Reduction for `F = liftedEigenObs f r` on Actual
  `K = pathShiftSym E`, Small-Jump vs Buffer-Crossing Split for `collarRampSliceObs` /
  `centeredCollarRampObs`, Exact `(c_cmp, 1 - r²)` Scale Comparison & Killed-Chain Link,
  and Exterior Measurability / Directional Asymmetry Guardrails (`leanprover/lean4:v4.32.0`,
  targeted Mathlib imports only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED on actual `sliceHaar (spatialTorus3D L)`,
  `VacuumThreeSliceLawWitness.threeSliceLaw E`, `CanonicalTransferOperatorVacuum.groundStateMeasure E`,
  `doobMarkovOp E`, `SU2ThreeSliceBadExteriorVariance.exteriorSigma L B m s`,
  `SU2ThreeSlicePathShiftKilledBridge`, `SU2ThreeSliceTwoShiftVarianceBridge`,
  `SU2ThreeSliceSoftCutoffIMSBridge`, and `SU2ActualKilledLambdaAndCenteredCollar`):

  1. **Section 1 — Bound on `∫ F² · Γ_K(liftMid χ₀) dμ₃` to 1-Step and 2-Step Doob
     Integrals Weighted by `f²`:** The two-step term uses a one-step cutoff jump and weights it one slice earlier.
     - `twoSliceLaw E := (groundStateMeasure E) ⊗ₘ (doobKernelK E)` (probability measure,
       iterated integral identity `integral_twoSliceLaw_eq_iterated`, and exact reversibility
       `integral_twoSliceLaw_swap`).
     - `doobSqGrad E χ₀ U := ∫ V, (χ₀ V - χ₀ U)² ∂(doobKernelK E U)` as a `BoundedMeasurableObs Cfg`,
       with `doobSqGrad_eq_integral` and `doobSqGrad_nonneg`.
     - `oneStepWeightedGrad E χ₀ f := ∫ q, (f q.1)² * (χ₀ q.2 - χ₀ q.1)² ∂(twoSliceLaw E)`,
       with exact `doobSqGrad` identity (`oneStepWeightedGrad_eq_doobSqGrad`) and reversibility
       (`integral_twoSliceLaw_snd_sq_grad_eq`).
     - `twoStepWeightedGrad E χ₀ f := ∫ p, (f p.1.1)² * (χ₀ p.1.2 - χ₀ p.2)² ∂(threeSliceLaw E)`,
       with exact Doob-pushed identity
       `twoStepWeightedGrad_eq_doobMarkovOp_mul_doobSqGrad :
         twoStepWeightedGrad E χ₀ f = ∫ U0, doobMarkovOp E (f * f) U0 * doobSqGrad E χ₀ U0 ∂π`,
       and exact time-reversal identity (`integral_threeSliceLaw_rev_twoStep_eq`).
     - **Sharp Convex Cauchy–Schwarz Reduction (`integral_sq_mul_carreDuChampK_liftMid_le`)**:
       using the exact identity
       `(1 + 2 * ℓ) * (a² + ℓ * b² + ℓ * c²) - (a + ℓ * (b + c))² = ℓ (a - b)² + ℓ (a - c)² + ℓ² (b - c)² ≥ 0`,
       proves for `ℓ = liftedEigenval r > 0`:
       `∫ p, (liftedEigenObs f r p)² * carreDuChampK E (liftMid χ₀) p ∂μ₃ ≤
         ((1 + ℓ) / (2 * (1 + 2 * ℓ))) * oneStepWeightedGrad E χ₀ f +
         (ℓ / (2 * (1 + 2 * ℓ))) * twoStepWeightedGrad E χ₀ f`,
       whose coefficients sum to `1 / 2` (exact equality on constant `f`), together with the
       unified `groundStateMeasure E` form weighted by `f²` and `P(f²)`
       (`integral_sq_mul_carreDuChampK_liftMid_le_groundState`) and eigenfunction properties
       (`sq_mul_le_doobMarkovOp_sq_of_eigen`, `integral_doobMarkovOp_sq_eq_l2NormSq`).

  2. **Section 2 — Small-Jump vs Buffer-Crossing Split for `collarRampSliceObs` /
     `centeredCollarRampObs`:**
     - `plaqDefect q U := 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q)` and the
       transition-band pair set
       `collarTransitionPair P_ext ε₁ ε₂` (at least one endpoint in `B_supp_slice` and at least
       one endpoint outside `B_inner_slice`).
     - **Exact support-activation lemma (`collarRampSliceObs_sub_sq_eq_zero_of_notMem_transition`)**:
       `(χ₀ V - χ₀ U)² = 0` whenever both `U, V ∈ B_inner_slice` or both `U, V ∉ B_supp_slice`.
     - Split at any jump threshold `δ > 0` into `smallJumpPair P_ext ε₁ ε₂ δ` (Lipschitz bound
       `≤ (maxPlaqDefect V - maxPlaqDefect U)² / (ε₂ - ε₁)²`) and `largeJumpPair P_ext ε₁ ε₂ δ`
       (indicator bound `≤ 1`), proving the pointwise decomposition
       `collarRampSliceObs_sub_sq_le_small_add_large` and exact plaquette union bound
       `abs_maxPlaqDefect_sub_le_max_plaqDefect_sub` / `largeJumpPair_indicator_le_sum_plaq`.
     - Integrated small-jump / large-crossing upper bounds for `oneStepWeightedGrad`,
       `twoStepWeightedGrad`, and `∫ F² * carreDuChampK E (collarRampObs P_ext ε₁ ε₂) dμ₃`,
       plus plaquette-summed crossing bounds and specialization to `centeredCollarRampObs`.

  3. **Section 3 — Exact Comparison at Scale `c_cmp * (1 - r²) * ‖f‖₂²` & Isolated Sufficient
     Local Wilson Estimates:**
     - Isolates `weightedSmallJumpMoment` and `weightedLargeCrossingMass` on the transition pair set built from `B_supp_slice` and the inner plateau, using
       `P_ext`. The point carrying the weight can lie outside the support. The estimates retain exact `1 - r²` everywhere (never replacing `1 - r²` by `a`).
     - Proves direct plug-in into:
       - `rel_badExteriorCondVar_le_of_softCutoff_ims`
         (`rel_badExteriorCondVar_le_of_weighted_collarRamp` and
         `rel_badExteriorCondVar_le_of_weighted_collarRamp_estimates`), and
       - `killedLambdaK_support_ims_mass_bound`
         (`killedLambdaK_collarRamp_mass_bound_of_weighted_split` and
         `killedLambdaK_collarRamp_mass_bound_of_local_estimates`),
       plus the combined closed-form conditional-variance ratio bound when
       `1 - ℓ + γ_kill ≤ killedLambdaK E (B_supp s)` (`rel_badExteriorCondVar_le_of_killed_and_local_estimates`).

  4. **Section 4 — Exterior Measurability & Directional Asymmetry Guardrail:**
     - `dirGradFwd E χ` and `dirGradBwd E χ` as `BoundedMeasurableObs Cfg3`, with integral
       representations, nonnegativity, exact middle-slice evaluation, and exact decomposition
       `carreDuChampK_eq_half_dirGradFwd_add_dirGradBwd :
         carreDuChampK E χ p = (1 / 2) * (dirGradFwd E χ p + dirGradBwd E χ p)`.
     - Time-reversal intertwining `pathShiftFwd_revTripleObs` and
       `dirGradFwd_revTriple_of_revSymm`, with `integral_sq_mul_dirGradFwd_eq_dirGradBwd_of_revSymm`,
       proving that for `revSymm` cutoffs `χ` (including `liftMid χ₀`,
       `collarRampObs`, and `centeredCollarRampObs`) and `revSymm` observables `F` (including
       `liftedEigenObs f r`), the forward and backward integrated weighted gradients are identical:
       `∫ F² * dirGradFwd E χ dμ₃ = ∫ F² * dirGradBwd E χ dμ₃ = ∫ F² * carreDuChampK E χ dμ₃`.
     - Contrasts with the general non-`revSymm` / asymmetric exterior-measurable soft-cutoff bound
       `badCondVar_le_eight_ims_of_softCutoff_general` (factor `8` instead of `4`, explicitly
       splitting into `dirGradFwd` and `dirGradBwd`).

  classification: derived_lemma (weighted IMS gradient reduction to 1-step and 2-step `f²`-weighted
    Doob integrals, small-jump vs buffer-crossing split with plaquette union bound, exact
    `(c_cmp, 1 - r²)` relative criterion & killed-chain plug-in, and exterior measurability /
    directional asymmetry guardrails).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT prove the isolated local Wilson small-jump second-moment bound or weighted
    buffer-crossing bound (`weightedSmallJumpMoment / (ε₂ - ε₁)² ≤ η₁ * c_cmp * (1 - r²) * ‖f‖₂²`
    and `weightedLargeCrossingMass ≤ η₂ * c_cmp * (1 - r²) * ‖f‖₂²`) for 4D SU(2) Wilson gauge theory.
  - Does NOT prove a cutoff-uniform lower comparator `c_cmp(a)` or a killed-chain lower bound
    `killedLambdaK E B_supp > 1 - ℓ`.
  - Does NOT replace `1 - r²` by `a` or treat a generic upper bound on an auxiliary majorant as
    an obstruction to the actual ramp.
  - Does NOT prove the continuum 4D Yang–Mills mass gap (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Probability.CondVar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.BridgeOneColorFactorization
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2VacuumOverlappingBlockComparison
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2WilsonExteriorLowerComparator
open MathIR.YM.SU2ThreeSlicePathShiftKilledBridge
open MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge
open MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction
open MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar
open MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge

namespace MathIR.YM.SU2ThreeSliceWeightedIMSGradient

noncomputable section

variable {L B m : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "Cfg3" => ThreeSliceConfig (spatialTorus3D L)

private lemma integrable_prod_groundState_of_bound (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Φ : Cfg → Cfg → ℝ) (hmeas : Measurable (Function.uncurry Φ))
    {M : ℝ} (hbd : ∀ U V, |Φ U V| ≤ M) :
    Integrable (Function.uncurry Φ)
      ((groundStateMeasure E).prod (groundStateMeasure E)) :=
  Integrable.of_bound hmeas.aestronglyMeasurable M
    (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs, Function.uncurry] using hbd p.1 p.2)

-- ============================================================================
-- Section 1: Exact Reduction of ∫ F² · Γ_K(liftMid χ₀) dμ₃ to 1-Step and
--            2-Step Doob Integrals Weighted by f²
-- ============================================================================

section WeightedGradientReduction

/-- Two-slice stationary Doob law `(groundStateMeasure E) ⊗ₘ (doobKernelK E)` on `Cfg × Cfg`. -/
def twoSliceLaw (E : PrincipalEigenpair (spatialTorus3D L) β) : Measure (Cfg × Cfg) :=
  (groundStateMeasure E) ⊗ₘ (doobKernelK E)

instance isFiniteMeasure_twoSliceLaw (E : PrincipalEigenpair (spatialTorus3D L) β) :
    IsFiniteMeasure (twoSliceLaw E) := by
  unfold twoSliceLaw; infer_instance

instance isProbabilityMeasure_twoSliceLaw (E : PrincipalEigenpair (spatialTorus3D L) β) :
    IsProbabilityMeasure (twoSliceLaw E) := by
  have h1 : ∫ _q, (1 : ℝ) ∂(twoSliceLaw E) = 1 := by
    unfold twoSliceLaw
    rw [Measure.integral_compProd (integrable_const (1 : ℝ))]
    have hinner : ∀ U : Cfg, ∫ _V, (1 : ℝ) ∂(doobKernelK E U) = 1 := fun U => by
      rw [integral_const, probReal_univ, one_smul]
    simp_rw [hinner]
    rw [integral_const, probReal_univ, one_smul]
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h1
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h1⟩

/-- Exact iterated-integral formula for `twoSliceLaw E` against `groundStateMeasure E`. -/
lemma integral_twoSliceLaw_eq_iterated (E : PrincipalEigenpair (spatialTorus3D L) β)
    (H : BoundedMeasurableObs (Cfg × Cfg)) :
    ∫ q, H q ∂(twoSliceLaw E) =
      ∫ U, ∫ V, doobKernel E U V * H (U, V)
        ∂(groundStateMeasure E) ∂(groundStateMeasure E) := by
  unfold twoSliceLaw
  rw [Measure.integral_compProd (H.integrable _)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  let gObs : BoundedMeasurableObs Cfg :=
    { toFun := fun V => H (U, V)
      measurable' := H.measurable'.comp (measurable_const.prodMk measurable_id)
      bounded' := by
        rcases H.bounded' with ⟨M, hM⟩
        exact ⟨M, fun V => hM (U, V)⟩ }
  have hU := integral_doobKernelK E gObs U
  rw [doobMarkovOp_eq_kernelOp] at hU
  exact hU

/-- **Exact Reversibility of `twoSliceLaw E`:**
    `∫ q, H (q.2, q.1) ∂(twoSliceLaw E) = ∫ q, H q ∂(twoSliceLaw E)`. -/
theorem integral_twoSliceLaw_swap (E : PrincipalEigenpair (spatialTorus3D L) β)
    (H : BoundedMeasurableObs (Cfg × Cfg)) :
    ∫ q, H (q.2, q.1) ∂(twoSliceLaw E) = ∫ q, H q ∂(twoSliceLaw E) := by
  let Hswap : BoundedMeasurableObs (Cfg × Cfg) :=
    { toFun := fun q => H (q.2, q.1)
      measurable' := H.measurable'.comp (measurable_snd.prodMk measurable_fst)
      bounded' := by
        rcases H.bounded' with ⟨M, hM⟩
        exact ⟨M, fun q => hM (q.2, q.1)⟩ }
  change ∫ q, Hswap q ∂(twoSliceLaw E) = ∫ q, H q ∂(twoSliceLaw E)
  rw [integral_twoSliceLaw_eq_iterated E Hswap, integral_twoSliceLaw_eq_iterated E H]
  rcases (doobKernelBM E).nonneg_bound with ⟨MK, hMK0, hMK⟩
  rcases H.nonneg_bound with ⟨MH, _, hMH⟩
  have hswap :
      ∫ U, (∫ V, doobKernel E U V * H (V, U) ∂(groundStateMeasure E)) ∂(groundStateMeasure E) =
        ∫ V, (∫ U, doobKernel E U V * H (V, U) ∂(groundStateMeasure E)) ∂(groundStateMeasure E) := by
    refine integral_integral_swap ?_
    refine integrable_prod_groundState_of_bound E (fun U V => doobKernel E U V * H (V, U)) ?_
      (M := MK * MH) ?_
    · exact (doobKernelBM E).measurable'.mul (H.measurable'.comp (measurable_snd.prodMk measurable_fst))
    · intro U V
      rw [abs_mul]
      exact mul_le_mul (hMK U V) (hMH (V, U)) (abs_nonneg _) hMK0
  change ∫ U, (∫ V, doobKernel E U V * H (V, U) ∂(groundStateMeasure E)) ∂(groundStateMeasure E) = _
  rw [hswap]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [doobKernel_symm E U V]

/-- Conditional 1-step squared jump of `χ₀ : BoundedMeasurableObs Cfg` under `doobKernelK E`:
    `doobSqGrad E χ₀ U = P(χ₀²)(U) - 2 χ₀(U) P(χ₀)(U) + χ₀(U)² = ∫ V, (χ₀ V - χ₀ U)² ∂(doobKernelK E U)`. -/
def doobSqGrad (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ₀ : BoundedMeasurableObs Cfg) : BoundedMeasurableObs Cfg :=
  doobMarkovOp E (χ₀ * χ₀) - (2 : ℝ) • (χ₀ * doobMarkovOp E χ₀) + χ₀ * χ₀

lemma doobSqGrad_apply (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ₀ : BoundedMeasurableObs Cfg) (U : Cfg) :
    doobSqGrad E χ₀ U =
      doobMarkovOp E (χ₀ * χ₀) U - 2 * χ₀ U * doobMarkovOp E χ₀ U + (χ₀ U) ^ 2 := by
  change doobMarkovOp E (χ₀ * χ₀) U - 2 * (χ₀ U * doobMarkovOp E χ₀ U) + χ₀ U * χ₀ U = _
  ring

/-- Exact integral representation:
    `doobSqGrad E χ₀ U = ∫ V, (χ₀ V - χ₀ U)² ∂(doobKernelK E U)`. -/
theorem doobSqGrad_eq_integral (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ₀ : BoundedMeasurableObs Cfg) (U : Cfg) :
    doobSqGrad E χ₀ U = ∫ V, (χ₀ V - χ₀ U) ^ 2 ∂(doobKernelK E U) := by
  let g1 : BoundedMeasurableObs Cfg := χ₀ * χ₀
  let g2 : BoundedMeasurableObs Cfg := (-2 * χ₀ U) • χ₀
  have hexp : (fun V : Cfg => (χ₀ V - χ₀ U) ^ 2) = fun V => (g1 + g2) V + (χ₀ U) ^ 2 := by
    funext V
    change (χ₀ V - χ₀ U) ^ 2 = (χ₀ V * χ₀ V + (-2 * χ₀ U) * χ₀ V) + (χ₀ U) ^ 2
    ring
  rw [hexp, integral_add ((g1 + g2).integrable _) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  have h12 : ∫ V, (g1 + g2) V ∂(doobKernelK E U) =
      doobMarkovOp E (χ₀ * χ₀) U + (-2 * χ₀ U) * doobMarkovOp E χ₀ U := by
    change ∫ V, (g1 V + g2 V) ∂(doobKernelK E U) = _
    rw [integral_add (g1.integrable _) (g2.integrable _)]
    have hg1 : ∫ V, g1 V ∂(doobKernelK E U) = doobMarkovOp E (χ₀ * χ₀) U :=
      integral_doobKernelK E (χ₀ * χ₀) U
    have hg2 : ∫ V, g2 V ∂(doobKernelK E U) = (-2 * χ₀ U) * doobMarkovOp E χ₀ U := by
      change ∫ V, (-2 * χ₀ U) * χ₀ V ∂(doobKernelK E U) = _
      rw [integral_const_mul, integral_doobKernelK]
    rw [hg1, hg2]
  rw [h12, doobSqGrad_apply]
  ring

theorem doobSqGrad_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ₀ : BoundedMeasurableObs Cfg) (U : Cfg) :
    0 ≤ doobSqGrad E χ₀ U := by
  rw [doobSqGrad_eq_integral]
  exact integral_nonneg fun _ => sq_nonneg _

/-- 1-step `f²`-weighted cutoff gradient on `twoSliceLaw E`:
    `oneStepWeightedGrad E χ₀ f = ∫ q, (f q.1)² * (χ₀ q.2 - χ₀ q.1)² ∂(twoSliceLaw E)`. -/
def oneStepWeightedGrad (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ₀ f : BoundedMeasurableObs Cfg) : ℝ :=
  ∫ q, (f q.1) ^ 2 * (χ₀ q.2 - χ₀ q.1) ^ 2 ∂(twoSliceLaw E)

/-- 2-step `f²`-weighted cutoff gradient on `threeSliceLaw E`:
    `twoStepWeightedGrad E χ₀ f = ∫ p, (f p.1.1)² * (χ₀ p.1.2 - χ₀ p.2)² ∂(threeSliceLaw E)`. -/
def twoStepWeightedGrad (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ₀ f : BoundedMeasurableObs Cfg) : ℝ :=
  ∫ p, (f p.1.1) ^ 2 * (χ₀ p.1.2 - χ₀ p.2) ^ 2 ∂(threeSliceLaw E)

lemma oneStepWeightedGrad_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ₀ f : BoundedMeasurableObs Cfg) :
    0 ≤ oneStepWeightedGrad E χ₀ f :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma twoStepWeightedGrad_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ₀ f : BoundedMeasurableObs Cfg) :
    0 ≤ twoStepWeightedGrad E χ₀ f :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Helper: construct `(f q.1)² * (χ₀ q.2 - χ₀ q.1)²` as a `BoundedMeasurableObs (Cfg × Cfg)`. -/
private def oneStepPairGradObs (χ₀ f : BoundedMeasurableObs Cfg) :
    BoundedMeasurableObs (Cfg × Cfg) where
  toFun q := (f q.1) ^ 2 * (χ₀ q.2 - χ₀ q.1) ^ 2
  measurable' :=
    ((f.measurable'.comp measurable_fst).pow_const 2).mul
      (((χ₀.measurable'.comp measurable_snd).sub (χ₀.measurable'.comp measurable_fst)).pow_const 2)
  bounded' := by
    rcases f.nonneg_bound with ⟨Mf, hMf0, hMf⟩
    rcases χ₀.nonneg_bound with ⟨Mχ, hMχ0, hMχ⟩
    refine ⟨Mf ^ 2 * (2 * Mχ) ^ 2, fun q => ?_⟩
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hf2 : (f q.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf q.1
      nlinarith [sq_abs (f q.1), abs_nonneg (f q.1)]
    have hχ2 : (χ₀ q.2 - χ₀ q.1) ^ 2 ≤ (2 * Mχ) ^ 2 := by
      have habs : |χ₀ q.2 - χ₀ q.1| ≤ 2 * Mχ := by
        calc |χ₀ q.2 - χ₀ q.1| ≤ |χ₀ q.2| + |χ₀ q.1| := abs_sub _ _
          _ ≤ Mχ + Mχ := add_le_add (hMχ q.2) (hMχ q.1)
          _ = 2 * Mχ := by ring
      nlinarith [sq_abs (χ₀ q.2 - χ₀ q.1), abs_nonneg (χ₀ q.2 - χ₀ q.1)]
    exact mul_le_mul hf2 hχ2 (sq_nonneg _) (sq_nonneg _)

/-- Exact reduction of `oneStepWeightedGrad` to `groundStateMeasure E` via `doobSqGrad`. -/
theorem oneStepWeightedGrad_eq_doobSqGrad (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ₀ f : BoundedMeasurableObs Cfg) :
    oneStepWeightedGrad E χ₀ f =
      ∫ U, (f U) ^ 2 * doobSqGrad E χ₀ U ∂(groundStateMeasure E) := by
  unfold oneStepWeightedGrad
  change ∫ q, oneStepPairGradObs χ₀ f q ∂(twoSliceLaw E) = _
  unfold twoSliceLaw
  rw [Measure.integral_compProd ((oneStepPairGradObs χ₀ f).integrable _)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change ∫ V, (f U) ^ 2 * (χ₀ V - χ₀ U) ^ 2 ∂(doobKernelK E U) = (f U) ^ 2 * doobSqGrad E χ₀ U
  rw [integral_const_mul, doobSqGrad_eq_integral]

/-- **Exact 1-Step Reversibility Symmetry:**
    `∫ q, (f q.2)² * (χ₀ q.2 - χ₀ q.1)² ∂(twoSliceLaw E) = oneStepWeightedGrad E χ₀ f`. -/
theorem integral_twoSliceLaw_snd_sq_grad_eq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ₀ f : BoundedMeasurableObs Cfg) :
    ∫ q, (f q.2) ^ 2 * (χ₀ q.2 - χ₀ q.1) ^ 2 ∂(twoSliceLaw E) =
      oneStepWeightedGrad E χ₀ f := by
  have hswap := integral_twoSliceLaw_swap E (oneStepPairGradObs χ₀ f)
  have heq : (fun q : Cfg × Cfg => (f q.2) ^ 2 * (χ₀ q.2 - χ₀ q.1) ^ 2) =
      fun q => oneStepPairGradObs χ₀ f (q.2, q.1) := by
    funext q
    change (f q.2) ^ 2 * (χ₀ q.2 - χ₀ q.1) ^ 2 = (f q.2) ^ 2 * (χ₀ q.1 - χ₀ q.2) ^ 2
    ring
  rw [heq, hswap]
  rfl

/-- Exact marginal reduction from `threeSliceLaw E` to `twoSliceLaw E` for `(Um, U0)` observables. -/
lemma integral_threeSliceLaw_of_fst_pair (E : PrincipalEigenpair (spatialTorus3D L) β)
    (H : BoundedMeasurableObs (Cfg × Cfg)) :
    ∫ p, H p.1 ∂(threeSliceLaw E) = ∫ q, H q ∂(twoSliceLaw E) := by
  let H3 : BoundedMeasurableObs Cfg3 :=
    { toFun := fun p => H p.1
      measurable' := H.measurable'.comp measurable_fst
      bounded' := by
        rcases H.bounded' with ⟨M, hM⟩
        exact ⟨M, fun p => hM p.1⟩ }
  change ∫ p, H3 p ∂(threeSliceLaw E) = _
  unfold threeSliceLaw twoSliceLaw
  rw [Measure.integral_compProd (H3.integrable _)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change ∫ _Up, H q ∂(doobKernelSnd E q) = H q
  rw [doobKernelSnd_apply, integral_const, probReal_univ, one_smul]

/-- Exact marginal reduction from `threeSliceLaw E` to `twoSliceLaw E` for `(U0, Up)` observables
    (by `revTriple` invariance + `twoSliceLaw` reversibility). -/
lemma integral_threeSliceLaw_of_snd_pair (E : PrincipalEigenpair (spatialTorus3D L) β)
    (H : BoundedMeasurableObs (Cfg × Cfg)) :
    ∫ p, H (p.1.2, p.2) ∂(threeSliceLaw E) = ∫ q, H q ∂(twoSliceLaw E) := by
  let H3 : BoundedMeasurableObs Cfg3 :=
    { toFun := fun p => H (p.1.2, p.2)
      measurable' := H.measurable'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      bounded' := by
        rcases H.bounded' with ⟨M, hM⟩
        exact ⟨M, fun p => hM (p.1.2, p.2)⟩ }
  have hrev := integral_revTriple E H3
  have hL : ∫ p, revTripleObs H3 p ∂(threeSliceLaw E) = ∫ q, H (q.2, q.1) ∂(twoSliceLaw E) := by
    let Hswap : BoundedMeasurableObs (Cfg × Cfg) :=
      { toFun := fun q => H (q.2, q.1)
        measurable' := H.measurable'.comp (measurable_snd.prodMk measurable_fst)
        bounded' := by
          rcases H.bounded' with ⟨M, hM⟩
          exact ⟨M, fun q => hM (q.2, q.1)⟩ }
    exact integral_threeSliceLaw_of_fst_pair E Hswap
  change ∫ p, H3 p ∂(threeSliceLaw E) = _
  rw [← hrev, hL, integral_twoSliceLaw_swap E H]

/-- **Exact 2-Step Doob-Pushed Identity:**
    `twoStepWeightedGrad E χ₀ f = ∫ U0, doobMarkovOp E (f * f) U0 * doobSqGrad E χ₀ U0 ∂π`. -/
theorem twoStepWeightedGrad_eq_doobMarkovOp_mul_doobSqGrad
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ₀ f : BoundedMeasurableObs Cfg) :
    twoStepWeightedGrad E χ₀ f =
      ∫ U0, doobMarkovOp E (f * f) U0 * doobSqGrad E χ₀ U0 ∂(groundStateMeasure E) := by
  let H : BoundedMeasurableObs Cfg3 :=
    { toFun := fun p => (f p.1.1) ^ 2 * (χ₀ p.1.2 - χ₀ p.2) ^ 2
      measurable' :=
        ((f.measurable'.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
          (((χ₀.measurable'.comp (measurable_snd.comp measurable_fst)).sub
            (χ₀.measurable'.comp measurable_snd)).pow_const 2)
      bounded' := by
        rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
        rcases χ₀.nonneg_bound with ⟨Mχ, _, hMχ⟩
        refine ⟨Mf ^ 2 * (2 * Mχ) ^ 2, fun p => ?_⟩
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hf2 : (f p.1.1) ^ 2 ≤ Mf ^ 2 := by
          have h := hMf p.1.1; nlinarith [sq_abs (f p.1.1), abs_nonneg (f p.1.1)]
        have hχ2 : (χ₀ p.1.2 - χ₀ p.2) ^ 2 ≤ (2 * Mχ) ^ 2 := by
          have habs : |χ₀ p.1.2 - χ₀ p.2| ≤ 2 * Mχ :=
            (abs_sub _ _).trans (by linarith [hMχ p.1.2, hMχ p.2])
          nlinarith [sq_abs (χ₀ p.1.2 - χ₀ p.2), abs_nonneg (χ₀ p.1.2 - χ₀ p.2)]
        exact mul_le_mul hf2 hχ2 (sq_nonneg _) (sq_nonneg _) }
  unfold twoStepWeightedGrad
  change ∫ p, H p ∂(threeSliceLaw E) = _
  rw [integral_threeSliceLaw_eq_iterated E H]
  let π := groundStateMeasure E
  change ∫ Um, ∫ U0, ∫ Up, doobKernel E Um U0 * doobKernel E U0 Up * H ((Um, U0), Up) ∂π ∂π ∂π = _
  have hinner : ∀ Um U0 : Cfg,
      ∫ Up, doobKernel E Um U0 * doobKernel E U0 Up * H ((Um, U0), Up) ∂π =
        doobKernel E Um U0 * (f Um) ^ 2 * doobSqGrad E χ₀ U0 := by
    intro Um U0
    have hrew : (fun Up : Cfg => doobKernel E Um U0 * doobKernel E U0 Up * H ((Um, U0), Up)) =
        fun Up => (doobKernel E Um U0 * (f Um) ^ 2) *
          (doobKernel E U0 Up * (χ₀ Up - χ₀ U0) ^ 2) := by
      funext Up
      change doobKernel E Um U0 * doobKernel E U0 Up * ((f Um) ^ 2 * (χ₀ U0 - χ₀ Up) ^ 2) = _
      ring
    rw [hrew, integral_const_mul]
    congr 1
    let gU0 : BoundedMeasurableObs Cfg :=
      { toFun := fun Up => (χ₀ Up - χ₀ U0) ^ 2
        measurable' := (χ₀.measurable'.sub measurable_const).pow_const 2
        bounded' := by
          rcases χ₀.nonneg_bound with ⟨Mχ, _, hMχ⟩
          refine ⟨(2 * Mχ) ^ 2, fun Up => ?_⟩
          rw [abs_of_nonneg (sq_nonneg _)]
          have habs : |χ₀ Up - χ₀ U0| ≤ 2 * Mχ :=
            (abs_sub _ _).trans (by linarith [hMχ Up, hMχ U0])
          nlinarith [sq_abs (χ₀ Up - χ₀ U0), abs_nonneg (χ₀ Up - χ₀ U0)] }
    have hK := integral_doobKernelK E gU0 U0
    rw [doobMarkovOp_eq_kernelOp] at hK
    change ((kernelOp (groundStateMeasure E) (doobKernelBM E)) gU0) U0 = doobSqGrad E χ₀ U0
    rw [← hK, doobSqGrad_eq_integral]
    rfl
  simp_rw [hinner]
  rcases (doobKernelBM E).nonneg_bound with ⟨MK, hMK0, hMK⟩
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  rcases (doobSqGrad E χ₀).nonneg_bound with ⟨MG, _, hMG⟩
  have hswap :
      ∫ Um, (∫ U0, doobKernel E Um U0 * (f Um) ^ 2 * doobSqGrad E χ₀ U0 ∂π) ∂π =
        ∫ U0, (∫ Um, doobKernel E Um U0 * (f Um) ^ 2 * doobSqGrad E χ₀ U0 ∂π) ∂π := by
    refine integral_integral_swap ?_
    refine integrable_prod_groundState_of_bound E
      (fun Um U0 => doobKernel E Um U0 * (f Um) ^ 2 * doobSqGrad E χ₀ U0) ?_
      (M := MK * Mf ^ 2 * MG) ?_
    · exact ((doobKernelBM E).measurable'.mul
        ((f.measurable'.comp measurable_fst).pow_const 2)).mul
        ((doobSqGrad E χ₀).measurable'.comp measurable_snd)
    · intro Um U0
      rw [abs_mul, abs_mul]
      have hf2 : |(f Um) ^ 2| ≤ Mf ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h := hMf Um; nlinarith [sq_abs (f Um), abs_nonneg (f Um)]
      have h12 : |doobKernel E Um U0| * |(f Um) ^ 2| ≤ MK * Mf ^ 2 :=
        mul_le_mul (hMK Um U0) hf2 (abs_nonneg _) hMK0
      exact mul_le_mul h12 (hMG U0) (abs_nonneg _) (mul_nonneg hMK0 (sq_nonneg _))
  rw [hswap]
  refine integral_congr_ae (Eventually.of_forall fun U0 => ?_)
  have hrew2 : (fun Um : Cfg => doobKernel E Um U0 * (f Um) ^ 2 * doobSqGrad E χ₀ U0) =
      fun Um => (doobKernel E U0 Um * (f * f) Um) * doobSqGrad E χ₀ U0 := by
    funext Um
    rw [doobKernel_symm E Um U0]
    change doobKernel E U0 Um * (f Um) ^ 2 * doobSqGrad E χ₀ U0 =
      doobKernel E U0 Um * (f Um * f Um) * doobSqGrad E χ₀ U0
    ring
  dsimp only
  rw [hrew2, integral_mul_const]
  congr 1
  rw [doobMarkovOp_eq_kernelOp]
  rfl

/-- Time-reversal identity for the opposite 2-step term:
    `∫ p, (f p.2)² * (χ₀ p.1.2 - χ₀ p.1.1)² ∂(threeSliceLaw E) = twoStepWeightedGrad E χ₀ f`. -/
theorem integral_threeSliceLaw_rev_twoStep_eq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ₀ f : BoundedMeasurableObs Cfg) :
    ∫ p, (f p.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.1.1) ^ 2 ∂(threeSliceLaw E) =
      twoStepWeightedGrad E χ₀ f := by
  let H : BoundedMeasurableObs Cfg3 :=
    { toFun := fun p => (f p.1.1) ^ 2 * (χ₀ p.1.2 - χ₀ p.2) ^ 2
      measurable' :=
        ((f.measurable'.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
          (((χ₀.measurable'.comp (measurable_snd.comp measurable_fst)).sub
            (χ₀.measurable'.comp measurable_snd)).pow_const 2)
      bounded' := by
        rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
        rcases χ₀.nonneg_bound with ⟨Mχ, _, hMχ⟩
        refine ⟨Mf ^ 2 * (2 * Mχ) ^ 2, fun p => ?_⟩
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hf2 : (f p.1.1) ^ 2 ≤ Mf ^ 2 := by
          have h := hMf p.1.1; nlinarith [sq_abs (f p.1.1), abs_nonneg (f p.1.1)]
        have hχ2 : (χ₀ p.1.2 - χ₀ p.2) ^ 2 ≤ (2 * Mχ) ^ 2 := by
          have habs : |χ₀ p.1.2 - χ₀ p.2| ≤ 2 * Mχ :=
            (abs_sub _ _).trans (by linarith [hMχ p.1.2, hMχ p.2])
          nlinarith [sq_abs (χ₀ p.1.2 - χ₀ p.2), abs_nonneg (χ₀ p.1.2 - χ₀ p.2)]
        exact mul_le_mul hf2 hχ2 (sq_nonneg _) (sq_nonneg _) }
  exact integral_revTriple E H

/-- **Sharp Weight-Optimized Convex Cauchy–Schwarz Inequality for `liftedEigenObs`:**
    For `ℓ > 0` and any `a, b, c : ℝ`,
    `((a + ℓ * (b + c)) / (1 + 2 * ℓ))² ≤ (a² + ℓ * b² + ℓ * c²) / (1 + 2 * ℓ)`.
    Exact algebraic slack: `(ℓ (a - b)² + ℓ (a - c)² + ℓ² (b - c)²) / (1 + 2 * ℓ)² ≥ 0`. -/
lemma sq_liftedEigen_le_convex {ℓ : ℝ} (hℓ : 0 < ℓ) (a b c : ℝ) :
    ((a + ℓ * (b + c)) / (1 + 2 * ℓ)) ^ 2 ≤ (a ^ 2 + ℓ * b ^ 2 + ℓ * c ^ 2) / (1 + 2 * ℓ) := by
  have hden : 0 < 1 + 2 * ℓ := by linarith
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hden) hden]
  have hslack : 0 ≤ (1 + 2 * ℓ) * (ℓ * (a - b) ^ 2 + ℓ * (a - c) ^ 2 + ℓ ^ 2 * (b - c) ^ 2) :=
    mul_nonneg hden.le (add_nonneg (add_nonneg (mul_nonneg hℓ.le (sq_nonneg _))
      (mul_nonneg hℓ.le (sq_nonneg _))) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  linarith

/-- Pointwise sharp upper bound on `(liftedEigenObs f r p)² * carreDuChampK E (liftMid χ₀) p`. -/
lemma sq_liftedEigenObs_mul_carreDuChampK_liftMid_le
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ₀ f : BoundedMeasurableObs Cfg) (r : ℝ) (p : Cfg3) :
    (liftedEigenObs f r p) ^ 2 * carreDuChampK E (liftMid χ₀) p ≤
      (1 / (4 * (1 + 2 * liftedEigenval r))) *
        (((f p.1.2) ^ 2 + liftedEigenval r * (f p.1.1) ^ 2 + liftedEigenval r * (f p.2) ^ 2) *
          ((χ₀ p.1.2 - χ₀ p.1.1) ^ 2 + (χ₀ p.1.2 - χ₀ p.2) ^ 2)) := by
  rcases p with ⟨⟨Um, U0⟩, Up⟩
  rw [liftedEigenObs_apply, carreDuChampK_liftMid]
  set ℓ := liftedEigenval r
  have hℓ : 0 < ℓ := liftedEigenval_pos r
  have hden : 0 < 1 + 2 * ℓ := one_add_two_liftedEigenval_pos r
  have hcs := sq_liftedEigen_le_convex hℓ (f U0) (f Um) (f Up)
  have hgrad_nn : 0 ≤ (1 / 4 : ℝ) * ((χ₀ U0 - χ₀ Um) ^ 2 + (χ₀ U0 - χ₀ Up) ^ 2) :=
    mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hmul := mul_le_mul_of_nonneg_right hcs hgrad_nn
  calc ((f U0 + ℓ * (f Um + f Up)) / (1 + 2 * ℓ)) ^ 2 *
        ((1 / 4 : ℝ) * ((χ₀ U0 - χ₀ Um) ^ 2 + (χ₀ U0 - χ₀ Up) ^ 2))
      ≤ ((f U0) ^ 2 + ℓ * (f Um) ^ 2 + ℓ * (f Up) ^ 2) / (1 + 2 * ℓ) *
        ((1 / 4 : ℝ) * ((χ₀ U0 - χ₀ Um) ^ 2 + (χ₀ U0 - χ₀ Up) ^ 2)) := hmul
    _ = (1 / (4 * (1 + 2 * ℓ))) *
        (((f U0) ^ 2 + ℓ * (f Um) ^ 2 + ℓ * (f Up) ^ 2) *
          ((χ₀ U0 - χ₀ Um) ^ 2 + (χ₀ U0 - χ₀ Up) ^ 2)) := by
        field_simp [hden.ne']

/-- **HEADLINE SECTION 1 REDUCTION (`integral_sq_mul_carreDuChampK_liftMid_le`):**
    For any bounded measurable middle-slice cutoff `χ₀`, any `f`, and `ℓ = liftedEigenval r > 0`:
    ```
    ∫ p, (liftedEigenObs f r p)² * carreDuChampK E (liftMid χ₀) p ∂μ₃
      ≤ ((1 + ℓ) / (2 * (1 + 2 * ℓ))) * oneStepWeightedGrad E χ₀ f
        + (ℓ / (2 * (1 + 2 * ℓ))) * twoStepWeightedGrad E χ₀ f
    ```
    The two coefficients are positive and sum to `1 / 2` (exact equality on constant `f`). -/
theorem integral_sq_mul_carreDuChampK_liftMid_le
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ₀ f : BoundedMeasurableObs Cfg) (r : ℝ) :
    let ℓ := liftedEigenval r
    ∫ p, (liftedEigenObs f r p) ^ 2 * carreDuChampK E (liftMid χ₀) p ∂(threeSliceLaw E) ≤
      ((1 + ℓ) / (2 * (1 + 2 * ℓ))) * oneStepWeightedGrad E χ₀ f +
        (ℓ / (2 * (1 + 2 * ℓ))) * twoStepWeightedGrad E χ₀ f := by
  intro ℓ
  have hden : 0 < 1 + 2 * ℓ := one_add_two_liftedEigenval_pos r
  -- Helper for integrability of each bounded measurable summand.
  have hmk : ∀ (a b c : BoundedMeasurableObs Cfg) (projA projB projC : Cfg3 → Cfg),
      Measurable projA → Measurable projB → Measurable projC →
      Integrable (fun p : Cfg3 => (a (projA p)) ^ 2 * (b (projB p) - c (projC p)) ^ 2)
        (threeSliceLaw E) := by
    intro a b c pA pB pC hpA hpB hpC
    rcases a.nonneg_bound with ⟨Ma, _, hMa⟩
    rcases b.nonneg_bound with ⟨Mb, _, hMb⟩
    rcases c.nonneg_bound with ⟨Mc, _, hMc⟩
    have hmeas : Measurable (fun p : Cfg3 => (a (pA p)) ^ 2 * (b (pB p) - c (pC p)) ^ 2) :=
      ((a.measurable'.comp hpA).pow_const 2).mul
        (((b.measurable'.comp hpB).sub (c.measurable'.comp hpC)).pow_const 2)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Ma ^ 2 * (Mb + Mc) ^ 2)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have ha2 : (a (pA p)) ^ 2 ≤ Ma ^ 2 := by
      have h := hMa (pA p); nlinarith [sq_abs (a (pA p)), abs_nonneg (a (pA p))]
    have hbc2 : (b (pB p) - c (pC p)) ^ 2 ≤ (Mb + Mc) ^ 2 := by
      have habs : |b (pB p) - c (pC p)| ≤ Mb + Mc :=
        (abs_sub _ _).trans (add_le_add (hMb (pB p)) (hMc (pC p)))
      nlinarith [sq_abs (b (pB p) - c (pC p)), abs_nonneg (b (pB p) - c (pC p))]
    exact mul_le_mul ha2 hbc2 (sq_nonneg _) (sq_nonneg _)
  have hm1 : Measurable (fun p : Cfg3 => p.1.1) := measurable_fst.comp measurable_fst
  have hm0 : Measurable (fun p : Cfg3 => p.1.2) := measurable_snd.comp measurable_fst
  have hmp : Measurable (fun p : Cfg3 => p.2) := measurable_snd
  have hi1 := hmk f χ₀ χ₀ _ _ _ hm0 hm0 hm1
  have hi2 := hmk f χ₀ χ₀ _ _ _ hm0 hm0 hmp
  have hi3 := hmk f χ₀ χ₀ _ _ _ hm1 hm0 hm1
  have hi4 := hmk f χ₀ χ₀ _ _ _ hmp hm0 hmp
  have hi5 := hmk f χ₀ χ₀ _ _ _ hm1 hm0 hmp
  have hi6 := hmk f χ₀ χ₀ _ _ _ hmp hm0 hm1
  have hLHS_int : Integrable (fun p : Cfg3 =>
      (liftedEigenObs f r p) ^ 2 * carreDuChampK E (liftMid χ₀) p) (threeSliceLaw E) :=
    ((liftedEigenObs f r * liftedEigenObs f r * carreDuChampK E (liftMid χ₀)).integrable _).congr
      (Eventually.of_forall fun p => by
        change (liftedEigenObs f r p * liftedEigenObs f r p) * _ = _; ring)
  let RHSfun : Cfg3 → ℝ := fun p =>
    (1 / (4 * (1 + 2 * ℓ))) *
      ((((f p.1.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.1.1) ^ 2 + (f p.1.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.2) ^ 2) +
        (ℓ * ((f p.1.1) ^ 2 * (χ₀ p.1.2 - χ₀ p.1.1) ^ 2) +
          ℓ * ((f p.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.2) ^ 2))) +
        (ℓ * ((f p.1.1) ^ 2 * (χ₀ p.1.2 - χ₀ p.2) ^ 2) +
          ℓ * ((f p.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.1.1) ^ 2)))
  have hRHS_int : Integrable RHSfun (threeSliceLaw E) :=
    (((hi1.add hi2).add ((hi3.const_mul ℓ).add (hi4.const_mul ℓ))).add
      ((hi5.const_mul ℓ).add (hi6.const_mul ℓ))).const_mul _
  have hmono : ∫ p, (liftedEigenObs f r p) ^ 2 * carreDuChampK E (liftMid χ₀) p ∂(threeSliceLaw E) ≤
      ∫ p, RHSfun p ∂(threeSliceLaw E) := by
    refine integral_mono hLHS_int hRHS_int fun p => ?_
    have hpt := sq_liftedEigenObs_mul_carreDuChampK_liftMid_le E χ₀ f r p
    have halg : (1 / (4 * (1 + 2 * ℓ))) *
        (((f p.1.2) ^ 2 + ℓ * (f p.1.1) ^ 2 + ℓ * (f p.2) ^ 2) *
          ((χ₀ p.1.2 - χ₀ p.1.1) ^ 2 + (χ₀ p.1.2 - χ₀ p.2) ^ 2)) = RHSfun p := by
      simp only [RHSfun]; ring
    linarith
  -- Evaluate each of the 6 integrals explicitly.
  have he1 : ∫ p, (f p.1.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.1.1) ^ 2 ∂(threeSliceLaw E) =
      oneStepWeightedGrad E χ₀ f := by
    let P2 : BoundedMeasurableObs (Cfg × Cfg) :=
      { toFun := fun q => (f q.2) ^ 2 * (χ₀ q.2 - χ₀ q.1) ^ 2
        measurable' := ((f.measurable'.comp measurable_snd).pow_const 2).mul
          (((χ₀.measurable'.comp measurable_snd).sub (χ₀.measurable'.comp measurable_fst)).pow_const 2)
        bounded' := by
          rcases (oneStepPairGradObs χ₀ f).bounded' with ⟨M, hM⟩
          refine ⟨M, fun q => ?_⟩
          have h := hM (q.2, q.1)
          change |(f q.2) ^ 2 * (χ₀ q.1 - χ₀ q.2) ^ 2| ≤ M at h
          have hsq : (χ₀ q.2 - χ₀ q.1) ^ 2 = (χ₀ q.1 - χ₀ q.2) ^ 2 := by ring
          rwa [hsq] }
    have h := integral_threeSliceLaw_of_fst_pair E P2
    change ∫ p, P2 p.1 ∂(threeSliceLaw E) = _
    rw [h]
    exact integral_twoSliceLaw_snd_sq_grad_eq E χ₀ f
  have he2 : ∫ p, (f p.1.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.2) ^ 2 ∂(threeSliceLaw E) =
      oneStepWeightedGrad E χ₀ f := by
    have hrew : (fun p : Cfg3 => (f p.1.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.2) ^ 2) =
        fun p => oneStepPairGradObs χ₀ f (p.1.2, p.2) := by
      funext p
      change (f p.1.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.2) ^ 2 = (f p.1.2) ^ 2 * (χ₀ p.2 - χ₀ p.1.2) ^ 2
      ring
    rw [hrew]
    exact integral_threeSliceLaw_of_snd_pair E (oneStepPairGradObs χ₀ f)
  have he3 : ∫ p, (f p.1.1) ^ 2 * (χ₀ p.1.2 - χ₀ p.1.1) ^ 2 ∂(threeSliceLaw E) =
      oneStepWeightedGrad E χ₀ f :=
    integral_threeSliceLaw_of_fst_pair E (oneStepPairGradObs χ₀ f)
  have he4 : ∫ p, (f p.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.2) ^ 2 ∂(threeSliceLaw E) =
      oneStepWeightedGrad E χ₀ f := by
    let P2 : BoundedMeasurableObs (Cfg × Cfg) :=
      { toFun := fun q => (f q.2) ^ 2 * (χ₀ q.1 - χ₀ q.2) ^ 2
        measurable' := ((f.measurable'.comp measurable_snd).pow_const 2).mul
          (((χ₀.measurable'.comp measurable_fst).sub (χ₀.measurable'.comp measurable_snd)).pow_const 2)
        bounded' := by
          rcases (oneStepPairGradObs χ₀ f).bounded' with ⟨M, hM⟩
          exact ⟨M, fun q => hM (q.2, q.1)⟩ }
    have h := integral_threeSliceLaw_of_snd_pair E P2
    change ∫ p, P2 (p.1.2, p.2) ∂(threeSliceLaw E) = _
    rw [h]
    have hrew : (fun q : Cfg × Cfg => P2 q) = fun q => (f q.2) ^ 2 * (χ₀ q.2 - χ₀ q.1) ^ 2 := by
      funext q
      change (f q.2) ^ 2 * (χ₀ q.1 - χ₀ q.2) ^ 2 = _
      ring
    rw [hrew]
    exact integral_twoSliceLaw_snd_sq_grad_eq E χ₀ f
  have he5 : ∫ p, (f p.1.1) ^ 2 * (χ₀ p.1.2 - χ₀ p.2) ^ 2 ∂(threeSliceLaw E) =
      twoStepWeightedGrad E χ₀ f := rfl
  have he6 : ∫ p, (f p.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.1.1) ^ 2 ∂(threeSliceLaw E) =
      twoStepWeightedGrad E χ₀ f :=
    integral_threeSliceLaw_rev_twoStep_eq E χ₀ f
  have hRHS_eval : ∫ p, RHSfun p ∂(threeSliceLaw E) =
      ((1 + ℓ) / (2 * (1 + 2 * ℓ))) * oneStepWeightedGrad E χ₀ f +
        (ℓ / (2 * (1 + 2 * ℓ))) * twoStepWeightedGrad E χ₀ f := by
    have hi12 : Integrable (fun p : Cfg3 =>
        (f p.1.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.1.1) ^ 2 + (f p.1.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.2) ^ 2)
        (threeSliceLaw E) := hi1.add hi2
    have hi34 : Integrable (fun p : Cfg3 =>
        ℓ * ((f p.1.1) ^ 2 * (χ₀ p.1.2 - χ₀ p.1.1) ^ 2) +
          ℓ * ((f p.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.2) ^ 2))
        (threeSliceLaw E) := (hi3.const_mul ℓ).add (hi4.const_mul ℓ)
    have hi56 : Integrable (fun p : Cfg3 =>
        ℓ * ((f p.1.1) ^ 2 * (χ₀ p.1.2 - χ₀ p.2) ^ 2) +
          ℓ * ((f p.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.1.1) ^ 2))
        (threeSliceLaw E) := (hi5.const_mul ℓ).add (hi6.const_mul ℓ)
    have hi1234 : Integrable (fun p : Cfg3 =>
        ((f p.1.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.1.1) ^ 2 + (f p.1.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.2) ^ 2) +
          (ℓ * ((f p.1.1) ^ 2 * (χ₀ p.1.2 - χ₀ p.1.1) ^ 2) +
            ℓ * ((f p.2) ^ 2 * (χ₀ p.1.2 - χ₀ p.2) ^ 2)))
        (threeSliceLaw E) := hi12.add hi34
    simp only [RHSfun]
    rw [integral_const_mul,
      integral_add hi1234 hi56,
      integral_add hi12 hi34,
      integral_add hi1 hi2,
      integral_add (hi3.const_mul ℓ) (hi4.const_mul ℓ),
      integral_add (hi5.const_mul ℓ) (hi6.const_mul ℓ),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      he1, he2, he3, he4, he5, he6]
    field_simp [hden.ne']
    ring
  linarith

/-- Unified `groundStateMeasure E` form of `integral_sq_mul_carreDuChampK_liftMid_le`,
    weighted by the convex-like combination of `f²` and `P(f²)` against `doobSqGrad E χ₀`. -/
theorem integral_sq_mul_carreDuChampK_liftMid_le_groundState
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ₀ f : BoundedMeasurableObs Cfg) (r : ℝ) :
    let ℓ := liftedEigenval r
    ∫ p, (liftedEigenObs f r p) ^ 2 * carreDuChampK E (liftMid χ₀) p ∂(threeSliceLaw E) ≤
      ∫ U, (((1 + ℓ) / (2 * (1 + 2 * ℓ))) * (f U) ^ 2 +
            (ℓ / (2 * (1 + 2 * ℓ))) * doobMarkovOp E (f * f) U) *
          doobSqGrad E χ₀ U ∂(groundStateMeasure E) := by
  intro ℓ
  have h := integral_sq_mul_carreDuChampK_liftMid_le E χ₀ f r
  rw [oneStepWeightedGrad_eq_doobSqGrad, twoStepWeightedGrad_eq_doobMarkovOp_mul_doobSqGrad] at h
  have hi1 : Integrable (fun U => (f U) ^ 2 * doobSqGrad E χ₀ U) (groundStateMeasure E) :=
    ((f * f * doobSqGrad E χ₀).integrable _).congr
      (Eventually.of_forall fun U => by change (f U * f U) * _ = _; ring)
  have hi2 : Integrable (fun U => doobMarkovOp E (f * f) U * doobSqGrad E χ₀ U)
      (groundStateMeasure E) :=
    (doobMarkovOp E (f * f) * doobSqGrad E χ₀).integrable _
  have hcomb :
      ((1 + ℓ) / (2 * (1 + 2 * ℓ))) * (∫ U, (f U) ^ 2 * doobSqGrad E χ₀ U ∂(groundStateMeasure E)) +
        (ℓ / (2 * (1 + 2 * ℓ))) *
          (∫ U, doobMarkovOp E (f * f) U * doobSqGrad E χ₀ U ∂(groundStateMeasure E)) =
      ∫ U, (((1 + ℓ) / (2 * (1 + 2 * ℓ))) * (f U) ^ 2 +
            (ℓ / (2 * (1 + 2 * ℓ))) * doobMarkovOp E (f * f) U) *
          doobSqGrad E χ₀ U ∂(groundStateMeasure E) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun U => by ring)
  linarith

/-- Stationarity of the pushed `f²`-weight: `∫ doobMarkovOp E (f * f) ∂π = ‖f‖₂²`. -/
lemma integral_doobMarkovOp_sq_eq_l2NormSq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) :
    ∫ U, doobMarkovOp E (f * f) U ∂(groundStateMeasure E) = l2NormSq (groundStateMeasure E) f := by
  have h := doobMarkovOp_selfAdjoint E 1 (f * f)
  rw [doobMarkovOp_one] at h
  unfold l2Inner at h
  unfold l2NormSq
  have h1 : ∫ U, (1 : BoundedMeasurableObs Cfg) U * doobMarkovOp E (f * f) U ∂(groundStateMeasure E) =
      ∫ U, doobMarkovOp E (f * f) U ∂(groundStateMeasure E) :=
    integral_congr_ae (Eventually.of_forall fun U => by change 1 * _ = _; ring)
  have h2 : ∫ U, (1 : BoundedMeasurableObs Cfg) U * (f * f) U ∂(groundStateMeasure E) =
      ∫ U, (f U) ^ 2 ∂(groundStateMeasure E) :=
    integral_congr_ae (Eventually.of_forall fun U => by change 1 * (f U * f U) = (f U) ^ 2; ring)
  linarith

/-- Jensen / Cauchy–Schwarz pointwise lower bound for eigenfunctions `P f = r • f`:
    `(r * f U)² ≤ doobMarkovOp E (f * f) U`. -/
lemma sq_mul_le_doobMarkovOp_sq_of_eigen (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hf : ∀ U, doobMarkovOp E f U = r * f U) (U : Cfg) :
    (r * f U) ^ 2 ≤ doobMarkovOp E (f * f) U := by
  have hnn : 0 ≤ ∫ V, (f V - r * f U) ^ 2 ∂(doobKernelK E U) :=
    integral_nonneg fun _ => sq_nonneg _
  let g1 : BoundedMeasurableObs Cfg := f * f
  let g2 : BoundedMeasurableObs Cfg := (-2 * (r * f U)) • f
  have hexp : (fun V : Cfg => (f V - r * f U) ^ 2) = fun V => (g1 + g2) V + (r * f U) ^ 2 := by
    funext V
    change (f V - r * f U) ^ 2 = (f V * f V + (-2 * (r * f U)) * f V) + (r * f U) ^ 2
    ring
  rw [hexp, integral_add ((g1 + g2).integrable _) (integrable_const _),
    integral_const, probReal_univ, one_smul] at hnn
  have h12 : ∫ V, (g1 + g2) V ∂(doobKernelK E U) =
      doobMarkovOp E (f * f) U - 2 * (r * f U) ^ 2 := by
    change ∫ V, (g1 V + g2 V) ∂(doobKernelK E U) = _
    rw [integral_add (g1.integrable _) (g2.integrable _)]
    have hg1 : ∫ V, g1 V ∂(doobKernelK E U) = doobMarkovOp E (f * f) U :=
      integral_doobKernelK E (f * f) U
    have hg2 : ∫ V, g2 V ∂(doobKernelK E U) = (-2 * (r * f U)) * (r * f U) := by
      change ∫ V, (-2 * (r * f U)) * f V ∂(doobKernelK E U) = _
      rw [integral_const_mul, integral_doobKernelK, hf U]
    rw [hg1, hg2]
    ring
  rw [h12] at hnn
  linarith

end WeightedGradientReduction

-- ============================================================================
-- Section 2: Small-Jump vs Buffer-Crossing Split for collarRampSliceObs
-- ============================================================================

section SmallJumpVsBufferCrossing

/-- Single-plaquette Wilson defect `1 - halfReTr (plaqHolonomy U q)`. -/
def plaqDefect (q : (spatialTorus3D L).Plaq) (U : Cfg) : ℝ :=
  1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q)

lemma measurable_plaqDefect' (q : (spatialTorus3D L).Plaq) :
    Measurable (plaqDefect (L := L) q) := by
  unfold plaqDefect
  have hhol : Measurable (fun U : Cfg => plaqHolonomy (spatialTorus3D L) U q) := by
    unfold plaqHolonomy
    exact (((measurable_pi_apply ((spatialTorus3D L).p0 q)).mul
      (measurable_pi_apply ((spatialTorus3D L).p1 q))).mul
      (continuous_inv.measurable.comp (measurable_pi_apply ((spatialTorus3D L).p2 q)))).mul
      (continuous_inv.measurable.comp (measurable_pi_apply ((spatialTorus3D L).p3 q)))
  exact measurable_const.sub (measurable_halfReTr.comp hhol)

/-- Single-slice bad set for a finite plaquette set `P_ext` at threshold `ε`:
    `sliceBadSet P_ext ε = (wilsonPlaqSetGoodSlice L P_ext ε)ᶜ`. -/
def sliceBadSet (P_ext : Finset (spatialTorus3D L).Plaq) (ε : ℝ) : Set Cfg :=
  (wilsonPlaqSetGoodSlice L (P_ext : Set (spatialTorus3D L).Plaq) ε)ᶜ

lemma measurableSet_sliceBadSet (P_ext : Finset (spatialTorus3D L).Plaq) (ε : ℝ) :
    MeasurableSet (sliceBadSet P_ext ε) := by
  unfold sliceBadSet
  refine MeasurableSet.compl ?_
  have hset : wilsonPlaqSetGoodSlice L (P_ext : Set (spatialTorus3D L).Plaq) ε =
      ⋂ q ∈ (P_ext : Set (spatialTorus3D L).Plaq), {U : Cfg | plaqDefect q U ≤ ε} := by
    ext U; simp [wilsonPlaqSetGoodSlice, plaqDefect]
  rw [hset]
  exact MeasurableSet.biInter (Set.to_countable _) fun q _ =>
    measurableSet_le (measurable_plaqDefect' q) measurable_const

lemma collarRampSliceObs_eq_zero_of_notMem_sliceBadSet
    {P_ext : Finset (spatialTorus3D L).Plaq} {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂)
    {U : Cfg} (hU : U ∉ sliceBadSet P_ext ε₁) :
    collarRampSliceObs P_ext ε₁ ε₂ U = 0 := by
  simp only [sliceBadSet, Set.mem_compl_iff, not_not, wilsonPlaqSetGoodSlice,
    Set.mem_setOf_eq, Finset.mem_coe] at hU
  exact unitRamp_eq_zero_of_le hε (maxPlaqDefect_le_of_forall hε0 hU)

lemma collarRampSliceObs_eq_one_of_mem_sliceBadSet
    {P_ext : Finset (spatialTorus3D L).Plaq} {ε₁ ε₂ : ℝ} (hε : ε₁ < ε₂)
    {U : Cfg} (hU : U ∈ sliceBadSet P_ext ε₂) :
    collarRampSliceObs P_ext ε₁ ε₂ U = 1 := by
  simp only [sliceBadSet, Set.mem_compl_iff, wilsonPlaqSetGoodSlice,
    Set.mem_setOf_eq, Finset.mem_coe, not_forall, not_le] at hU
  rcases hU with ⟨q, hq, hgt⟩
  exact unitRamp_eq_one_of_le hε (hgt.le.trans (le_maxPlaqDefect_of_mem hq U))

/-- The collar-transition pair band: at least one endpoint lies in the outer support
    `B_supp_slice = sliceBadSet P_ext ε₁`, and at least one endpoint lies outside the inner
    plateau `B_inner_slice = sliceBadSet P_ext ε₂`. -/
def collarTransitionPair (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ) :
    Set (Cfg × Cfg) :=
  {q | (q.1 ∈ sliceBadSet P_ext ε₁ ∨ q.2 ∈ sliceBadSet P_ext ε₁) ∧
       (q.1 ∉ sliceBadSet P_ext ε₂ ∨ q.2 ∉ sliceBadSet P_ext ε₂)}

lemma measurableSet_collarTransitionPair (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ) :
    MeasurableSet (collarTransitionPair P_ext ε₁ ε₂) := by
  have h1 := measurableSet_sliceBadSet P_ext ε₁
  have h2 := measurableSet_sliceBadSet P_ext ε₂
  have heq : collarTransitionPair P_ext ε₁ ε₂ =
      ((Prod.fst ⁻¹' sliceBadSet P_ext ε₁) ∪ (Prod.snd ⁻¹' sliceBadSet P_ext ε₁)) ∩
      ((Prod.fst ⁻¹' (sliceBadSet P_ext ε₂)ᶜ) ∪ (Prod.snd ⁻¹' (sliceBadSet P_ext ε₂)ᶜ)) := by
    ext q; simp [collarTransitionPair]
  rw [heq]
  exact ((h1.preimage measurable_fst).union (h1.preimage measurable_snd)).inter
    ((h2.compl.preimage measurable_fst).union (h2.compl.preimage measurable_snd))

/-- **Exact Support-Activation Lemma:**
    `(collarRampSliceObs P_ext ε₁ ε₂ V - collarRampSliceObs P_ext ε₁ ε₂ U)² = 0`
    whenever `(U, V) ∉ collarTransitionPair P_ext ε₁ ε₂`
    (i.e. both endpoints are below `ε₁`, or both endpoints are above `ε₂`). -/
theorem collarRampSliceObs_sub_sq_eq_zero_of_notMem_transition
    {P_ext : Finset (spatialTorus3D L).Plaq} {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂)
    {U V : Cfg} (hnot : (U, V) ∉ collarTransitionPair P_ext ε₁ ε₂) :
    (collarRampSliceObs P_ext ε₁ ε₂ V - collarRampSliceObs P_ext ε₁ ε₂ U) ^ 2 = 0 := by
  simp only [collarTransitionPair, Set.mem_setOf_eq, not_and_or, not_or, not_not] at hnot
  rcases hnot with ⟨hU1, hV1⟩ | ⟨hU2, hV2⟩
  · rw [collarRampSliceObs_eq_zero_of_notMem_sliceBadSet hε0 hε hU1,
      collarRampSliceObs_eq_zero_of_notMem_sliceBadSet hε0 hε hV1]
    ring
  · rw [collarRampSliceObs_eq_one_of_mem_sliceBadSet hε hU2,
      collarRampSliceObs_eq_one_of_mem_sliceBadSet hε hV2]
    ring

/-- Small-jump subset of `collarTransitionPair`: `|maxPlaqDefect V - maxPlaqDefect U| ≤ δ`. -/
def smallJumpPair (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ) : Set (Cfg × Cfg) :=
  collarTransitionPair P_ext ε₁ ε₂ ∩
    {q | |maxPlaqDefect P_ext q.2 - maxPlaqDefect P_ext q.1| ≤ δ}

/-- Large-jump (buffer-crossing) subset of `collarTransitionPair`:
    `δ < |maxPlaqDefect V - maxPlaqDefect U|`. -/
def largeJumpPair (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ) : Set (Cfg × Cfg) :=
  collarTransitionPair P_ext ε₁ ε₂ ∩
    {q | δ < |maxPlaqDefect P_ext q.2 - maxPlaqDefect P_ext q.1|}

lemma measurableSet_smallJumpPair (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ) :
    MeasurableSet (smallJumpPair P_ext ε₁ ε₂ δ) := by
  refine (measurableSet_collarTransitionPair P_ext ε₁ ε₂).inter ?_
  exact measurableSet_le
    (((measurable_maxPlaqDefect P_ext).comp measurable_snd).sub
      ((measurable_maxPlaqDefect P_ext).comp measurable_fst)).abs
    measurable_const

lemma measurableSet_largeJumpPair (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ) :
    MeasurableSet (largeJumpPair P_ext ε₁ ε₂ δ) := by
  refine (measurableSet_collarTransitionPair P_ext ε₁ ε₂).inter ?_
  exact measurableSet_lt measurable_const
    (((measurable_maxPlaqDefect P_ext).comp measurable_snd).sub
      ((measurable_maxPlaqDefect P_ext).comp measurable_fst)).abs

/-- **Pointwise Small-Jump vs Large-Crossing Decomposition for `collarRampSliceObs`:**
    For `0 ≤ ε₁ < ε₂` and any jump threshold `δ : ℝ`:
    - on `smallJumpPair`, `(χ₀ V - χ₀ U)² ≤ (maxPlaqDefect V - maxPlaqDefect U)² / (ε₂ - ε₁)²`;
    - on `largeJumpPair`, `(χ₀ V - χ₀ U)² ≤ 1`;
    - outside `collarTransitionPair`, `(χ₀ V - χ₀ U)² = 0`. -/
theorem collarRampSliceObs_sub_sq_le_small_add_large
    {P_ext : Finset (spatialTorus3D L).Plaq} {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂)
    (δ : ℝ) (U V : Cfg) :
    (collarRampSliceObs P_ext ε₁ ε₂ V - collarRampSliceObs P_ext ε₁ ε₂ U) ^ 2 ≤
      (smallJumpPair P_ext ε₁ ε₂ δ).indicator
          (fun q => (maxPlaqDefect P_ext q.2 - maxPlaqDefect P_ext q.1) ^ 2 / (ε₂ - ε₁) ^ 2)
          (U, V) +
        (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) (U, V) := by
  by_cases htr : (U, V) ∈ collarTransitionPair P_ext ε₁ ε₂
  · by_cases hsm : |maxPlaqDefect P_ext V - maxPlaqDefect P_ext U| ≤ δ
    · have hmem_s : (U, V) ∈ smallJumpPair P_ext ε₁ ε₂ δ := ⟨htr, hsm⟩
      have hnot_l : (U, V) ∉ largeJumpPair P_ext ε₁ ε₂ δ := fun h => not_lt.mpr hsm h.2
      rw [Set.indicator_of_mem hmem_s, Set.indicator_of_notMem hnot_l, add_zero]
      have hpos : 0 < ε₂ - ε₁ := by linarith
      have habs : |collarRampSliceObs P_ext ε₁ ε₂ V - collarRampSliceObs P_ext ε₁ ε₂ U| ≤
          |maxPlaqDefect P_ext V - maxPlaqDefect P_ext U| / (ε₂ - ε₁) :=
        abs_unitRamp_sub_le hε (maxPlaqDefect P_ext V) (maxPlaqDefect P_ext U)
      have hsq := sq_le_sq'
        (by linarith [abs_nonneg (collarRampSliceObs P_ext ε₁ ε₂ V - collarRampSliceObs P_ext ε₁ ε₂ U),
          div_nonneg (abs_nonneg (maxPlaqDefect P_ext V - maxPlaqDefect P_ext U)) hpos.le])
        habs
      rw [sq_abs, div_pow, sq_abs] at hsq
      exact hsq
    · have hgt : δ < |maxPlaqDefect P_ext V - maxPlaqDefect P_ext U| := not_le.mp hsm
      have hmem_l : (U, V) ∈ largeJumpPair P_ext ε₁ ε₂ δ := ⟨htr, hgt⟩
      have hnot_s : (U, V) ∉ smallJumpPair P_ext ε₁ ε₂ δ := fun h => hsm h.2
      rw [Set.indicator_of_notMem hnot_s, Set.indicator_of_mem hmem_l, zero_add]
      have hU0 : 0 ≤ collarRampSliceObs P_ext ε₁ ε₂ U := unitRamp_nonneg ε₁ ε₂ _
      have hU1 : collarRampSliceObs P_ext ε₁ ε₂ U ≤ 1 := unitRamp_le_one ε₁ ε₂ _
      have hV0 : 0 ≤ collarRampSliceObs P_ext ε₁ ε₂ V := unitRamp_nonneg ε₁ ε₂ _
      have hV1 : collarRampSliceObs P_ext ε₁ ε₂ V ≤ 1 := unitRamp_le_one ε₁ ε₂ _
      nlinarith
  · rw [collarRampSliceObs_sub_sq_eq_zero_of_notMem_transition hε0 hε htr]
    have hnot_s : (U, V) ∉ smallJumpPair P_ext ε₁ ε₂ δ := fun h => htr h.1
    have hnot_l : (U, V) ∉ largeJumpPair P_ext ε₁ ε₂ δ := fun h => htr h.1
    rw [Set.indicator_of_notMem hnot_s, Set.indicator_of_notMem hnot_l, add_zero]

/-- Elementary `max`-Lipschitz inequality: `|max a b - max c d| ≤ max |a - c| |b - d|`. -/
private lemma abs_max_sub_max_le (a b c d : ℝ) :
    |max a b - max c d| ≤ max |a - c| |b - d| := by
  rw [abs_le]
  constructor
  · have h1 : c ≤ max a b + max |a - c| |b - d| := by
      linarith [le_max_left a b, le_max_left |a - c| |b - d|, neg_abs_le (a - c)]
    have h2 : d ≤ max a b + max |a - c| |b - d| := by
      linarith [le_max_right a b, le_max_right |a - c| |b - d|, neg_abs_le (b - d)]
    linarith [max_le h1 h2]
  · have h1 : a ≤ max c d + max |a - c| |b - d| := by
      linarith [le_max_left c d, le_max_left |a - c| |b - d|, le_abs_self (a - c)]
    have h2 : b ≤ max c d + max |a - c| |b - d| := by
      linarith [le_max_right c d, le_max_right |a - c| |b - d|, le_abs_self (b - d)]
    linarith [max_le h1 h2]

/-- **Exact Plaquette-Wise Jump Control:**
    `|maxPlaqDefect P_ext V - maxPlaqDefect P_ext U| ≤ P_ext.fold max 0 (fun q => |plaqDefect q V - plaqDefect q U|)`. -/
theorem abs_maxPlaqDefect_sub_le_max_plaqDefect_sub
    (P_ext : Finset (spatialTorus3D L).Plaq) (U V : Cfg) :
    |maxPlaqDefect P_ext V - maxPlaqDefect P_ext U| ≤
      P_ext.fold max (0 : ℝ) (fun q => |plaqDefect q V - plaqDefect q U|) := by
  classical
  unfold maxPlaqDefect plaqDefect
  induction P_ext using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.fold_insert ha, Finset.fold_insert ha, Finset.fold_insert ha]
      exact (abs_max_sub_max_le _ _ _ _).trans (max_le_max le_rfl ih)

/-- If `0 ≤ δ < |maxPlaqDefect P_ext V - maxPlaqDefect P_ext U|`, then some single plaquette
    `q ∈ P_ext` has `|plaqDefect q V - plaqDefect q U| > δ`. -/
theorem exists_plaq_jump_gt_of_maxPlaqDefect_jump_gt
    {P_ext : Finset (spatialTorus3D L).Plaq} {U V : Cfg} {δ : ℝ} (hδ : 0 ≤ δ)
    (hgt : δ < |maxPlaqDefect P_ext V - maxPlaqDefect P_ext U|) :
    ∃ q ∈ P_ext, δ < |plaqDefect q V - plaqDefect q U| := by
  classical
  have hle := abs_maxPlaqDefect_sub_le_max_plaqDefect_sub P_ext U V
  have hfold_gt : δ < P_ext.fold max (0 : ℝ) (fun q => |plaqDefect q V - plaqDefect q U|) :=
    lt_of_lt_of_le hgt hle
  by_contra hno
  push Not at hno
  have hfold_le : ∀ (s : Finset (spatialTorus3D L).Plaq),
      (∀ q ∈ s, |plaqDefect q V - plaqDefect q U| ≤ δ) →
      s.fold max (0 : ℝ) (fun q => |plaqDefect q V - plaqDefect q U|) ≤ δ := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using hδ
    | @insert a t ha ih =>
        intro ht
        rw [Finset.fold_insert ha]
        exact max_le (ht a (Finset.mem_insert_self a t))
          (ih (fun q hq => ht q (Finset.mem_insert_of_mem hq)))
  linarith [hfold_le P_ext hno]

/-- Single-plaquette jump-exceeding pair event on `collarTransitionPair`. -/
def plaqCrossingPair (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (q : (spatialTorus3D L).Plaq) : Set (Cfg × Cfg) :=
  collarTransitionPair P_ext ε₁ ε₂ ∩ {p | δ < |plaqDefect q p.2 - plaqDefect q p.1|}

lemma measurableSet_plaqCrossingPair (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (q : (spatialTorus3D L).Plaq) :
    MeasurableSet (plaqCrossingPair P_ext ε₁ ε₂ δ q) :=
  (measurableSet_collarTransitionPair P_ext ε₁ ε₂).inter
    (measurableSet_lt measurable_const
      (((measurable_plaqDefect' q).comp measurable_snd).sub
        ((measurable_plaqDefect' q).comp measurable_fst)).abs)

/-- **Pointwise Plaquette Union Bound on `largeJumpPair`:**
    For `0 ≤ δ`, `1_{largeJumpPair} ≤ ∑ q ∈ P_ext, 1_{plaqCrossingPair q}`. -/
theorem largeJumpPair_indicator_le_sum_plaq
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (p : Cfg × Cfg) :
    (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) p ≤
      ∑ q ∈ P_ext, (plaqCrossingPair P_ext ε₁ ε₂ δ q).indicator (fun _ => (1 : ℝ)) p := by
  by_cases hp : p ∈ largeJumpPair P_ext ε₁ ε₂ δ
  · rw [Set.indicator_of_mem hp]
    rcases exists_plaq_jump_gt_of_maxPlaqDefect_jump_gt hδ hp.2 with ⟨q₀, hq₀, hgt₀⟩
    have hmem : p ∈ plaqCrossingPair P_ext ε₁ ε₂ δ q₀ := ⟨hp.1, hgt₀⟩
    calc (1 : ℝ)
        = (plaqCrossingPair P_ext ε₁ ε₂ δ q₀).indicator (fun _ => (1 : ℝ)) p :=
          (Set.indicator_of_mem hmem (fun _ => (1 : ℝ))).symm
      _ ≤ ∑ q ∈ P_ext, (plaqCrossingPair P_ext ε₁ ε₂ δ q).indicator (fun _ => (1 : ℝ)) p :=
          Finset.single_le_sum (f := fun q => (plaqCrossingPair P_ext ε₁ ε₂ δ q).indicator
            (fun _ => (1 : ℝ)) p)
            (fun q _ => Set.indicator_nonneg (fun _ _ => by norm_num) p) hq₀
  · rw [Set.indicator_of_notMem hp]
    exact Finset.sum_nonneg fun q _ => Set.indicator_nonneg (fun _ _ => by norm_num) p

/-- Boundedness of `maxPlaqDefect P_ext U`: `0 ≤ maxPlaqDefect P_ext U ≤ 2`. -/
lemma maxPlaqDefect_nonneg (P_ext : Finset (spatialTorus3D L).Plaq) (U : Cfg) :
    0 ≤ maxPlaqDefect P_ext U := by
  classical
  unfold maxPlaqDefect
  induction P_ext using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact ih.trans (le_max_right _ _)

lemma maxPlaqDefect_le_two (P_ext : Finset (spatialTorus3D L).Plaq) (U : Cfg) :
    maxPlaqDefect P_ext U ≤ 2 := by
  refine maxPlaqDefect_le_of_forall (by norm_num) fun q _ => ?_
  have hbd := (halfReTr_mem_Icc (plaqHolonomy (spatialTorus3D L) U q)).1
  linarith

/-- 1-step `f²`-weighted small-jump second moment on `smallJumpPair P_ext ε₁ ε₂ δ`. -/
def oneStepSmallJumpMoment (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (f : BoundedMeasurableObs Cfg) : ℝ :=
  ∫ q, (f q.1) ^ 2 *
    (smallJumpPair P_ext ε₁ ε₂ δ).indicator
      (fun p => (maxPlaqDefect P_ext p.2 - maxPlaqDefect P_ext p.1) ^ 2) q
    ∂(twoSliceLaw E)

/-- 1-step `f²`-weighted large-crossing mass on `largeJumpPair P_ext ε₁ ε₂ δ`. -/
def oneStepLargeCrossingMass (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (f : BoundedMeasurableObs Cfg) : ℝ :=
  ∫ q, (f q.1) ^ 2 * (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) q
    ∂(twoSliceLaw E)

/-- 2-step `f²`-weighted small-jump second moment on `smallJumpPair P_ext ε₁ ε₂ δ`. -/
def twoStepSmallJumpMoment (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (f : BoundedMeasurableObs Cfg) : ℝ :=
  ∫ p, (f p.1.1) ^ 2 *
    (smallJumpPair P_ext ε₁ ε₂ δ).indicator
      (fun q => (maxPlaqDefect P_ext q.2 - maxPlaqDefect P_ext q.1) ^ 2) (p.1.2, p.2)
    ∂(threeSliceLaw E)

/-- 2-step `f²`-weighted large-crossing mass on `largeJumpPair P_ext ε₁ ε₂ δ`. -/
def twoStepLargeCrossingMass (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (f : BoundedMeasurableObs Cfg) : ℝ :=
  ∫ p, (f p.1.1) ^ 2 * (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) (p.1.2, p.2)
    ∂(threeSliceLaw E)

lemma oneStepSmallJumpMoment_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ) (f : BoundedMeasurableObs Cfg) :
    0 ≤ oneStepSmallJumpMoment E P_ext ε₁ ε₂ δ f :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)

lemma oneStepLargeCrossingMass_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ) (f : BoundedMeasurableObs Cfg) :
    0 ≤ oneStepLargeCrossingMass E P_ext ε₁ ε₂ δ f :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => by norm_num) _)

lemma twoStepSmallJumpMoment_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ) (f : BoundedMeasurableObs Cfg) :
    0 ≤ twoStepSmallJumpMoment E P_ext ε₁ ε₂ δ f :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)

lemma twoStepLargeCrossingMass_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ) (f : BoundedMeasurableObs Cfg) :
    0 ≤ twoStepLargeCrossingMass E P_ext ε₁ ε₂ δ f :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => by norm_num) _)

/-- **Integrated 1-Step Small-Jump / Large-Crossing Upper Bound:**
    `oneStepWeightedGrad E (collarRampSliceObs P_ext ε₁ ε₂) f ≤ oneStepSmallJumpMoment / (ε₂ - ε₁)² + oneStepLargeCrossingMass`. -/
theorem oneStepWeightedGrad_collarRamp_le_split
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂)
    (δ : ℝ) (f : BoundedMeasurableObs Cfg) :
    oneStepWeightedGrad E (collarRampSliceObs P_ext ε₁ ε₂) f ≤
      oneStepSmallJumpMoment E P_ext ε₁ ε₂ δ f / (ε₂ - ε₁) ^ 2 +
        oneStepLargeCrossingMass E P_ext ε₁ ε₂ δ f := by
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  have hpos : 0 < (ε₂ - ε₁) ^ 2 := sq_pos_of_pos (by linarith)
  have hi_s : Integrable (fun q : Cfg × Cfg =>
      (f q.1) ^ 2 * (smallJumpPair P_ext ε₁ ε₂ δ).indicator
        (fun p => (maxPlaqDefect P_ext p.2 - maxPlaqDefect P_ext p.1) ^ 2) q) (twoSliceLaw E) := by
    have hm : Measurable (fun q : Cfg × Cfg =>
        (f q.1) ^ 2 * (smallJumpPair P_ext ε₁ ε₂ δ).indicator
          (fun p => (maxPlaqDefect P_ext p.2 - maxPlaqDefect P_ext p.1) ^ 2) q) :=
      ((f.measurable'.comp measurable_fst).pow_const 2).mul
        (((((measurable_maxPlaqDefect P_ext).comp measurable_snd).sub
          ((measurable_maxPlaqDefect P_ext).comp measurable_fst)).pow_const 2).indicator
          (measurableSet_smallJumpPair P_ext ε₁ ε₂ δ))
    refine Integrable.of_bound hm.aestronglyMeasurable (Mf ^ 2 * 4) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))]
    have hf2 : (f q.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf q.1; nlinarith [sq_abs (f q.1), abs_nonneg (f q.1)]
    have hΔ2 : (smallJumpPair P_ext ε₁ ε₂ δ).indicator
        (fun p => (maxPlaqDefect P_ext p.2 - maxPlaqDefect P_ext p.1) ^ 2) q ≤ 4 := by
      by_cases hq : q ∈ smallJumpPair P_ext ε₁ ε₂ δ
      · rw [Set.indicator_of_mem hq]
        have h1 := maxPlaqDefect_nonneg P_ext q.1
        have h2 := maxPlaqDefect_le_two P_ext q.1
        have h3 := maxPlaqDefect_nonneg P_ext q.2
        have h4 := maxPlaqDefect_le_two P_ext q.2
        nlinarith
      · rw [Set.indicator_of_notMem hq]; norm_num
    exact mul_le_mul hf2 hΔ2 (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) (sq_nonneg _)
  have hi_l : Integrable (fun q : Cfg × Cfg =>
      (f q.1) ^ 2 * (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) q) (twoSliceLaw E) := by
    have hm : Measurable (fun q : Cfg × Cfg =>
        (f q.1) ^ 2 * (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) q) :=
      ((f.measurable'.comp measurable_fst).pow_const 2).mul
        (measurable_const.indicator (measurableSet_largeJumpPair P_ext ε₁ ε₂ δ))
    refine Integrable.of_bound hm.aestronglyMeasurable (Mf ^ 2) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ => by norm_num) _))]
    have hf2 : (f q.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf q.1; nlinarith [sq_abs (f q.1), abs_nonneg (f q.1)]
    have h1 : (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) q ≤ 1 := by
      by_cases hq : q ∈ largeJumpPair P_ext ε₁ ε₂ δ
      · rw [Set.indicator_of_mem hq]
      · rw [Set.indicator_of_notMem hq]; norm_num
    have h0 : 0 ≤ (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) q :=
      Set.indicator_nonneg (fun _ _ => by norm_num) q
    nlinarith
  have hmono : oneStepWeightedGrad E (collarRampSliceObs P_ext ε₁ ε₂) f ≤
      ∫ q, ((f q.1) ^ 2 * (smallJumpPair P_ext ε₁ ε₂ δ).indicator
          (fun p => (maxPlaqDefect P_ext p.2 - maxPlaqDefect P_ext p.1) ^ 2) q / (ε₂ - ε₁) ^ 2 +
        (f q.1) ^ 2 * (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) q)
      ∂(twoSliceLaw E) := by
    refine integral_mono ((oneStepPairGradObs (collarRampSliceObs P_ext ε₁ ε₂) f).integrable _)
      ((hi_s.div_const _).add hi_l) fun q => ?_
    have hpt := collarRampSliceObs_sub_sq_le_small_add_large (P_ext := P_ext) hε0 hε δ q.1 q.2
    have hmul := mul_le_mul_of_nonneg_left hpt (sq_nonneg (f q.1))
    have hind : (smallJumpPair P_ext ε₁ ε₂ δ).indicator
        (fun p => (maxPlaqDefect P_ext p.2 - maxPlaqDefect P_ext p.1) ^ 2 / (ε₂ - ε₁) ^ 2) q =
        (smallJumpPair P_ext ε₁ ε₂ δ).indicator
          (fun p => (maxPlaqDefect P_ext p.2 - maxPlaqDefect P_ext p.1) ^ 2) q / (ε₂ - ε₁) ^ 2 := by
      by_cases hq : q ∈ smallJumpPair P_ext ε₁ ε₂ δ
      · simp [Set.indicator_of_mem hq]
      · simp [Set.indicator_of_notMem hq]
    rw [hind] at hmul
    have hrew : (f q.1) ^ 2 *
        ((smallJumpPair P_ext ε₁ ε₂ δ).indicator
            (fun p => (maxPlaqDefect P_ext p.2 - maxPlaqDefect P_ext p.1) ^ 2) q / (ε₂ - ε₁) ^ 2 +
          (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) q) =
        (f q.1) ^ 2 * (smallJumpPair P_ext ε₁ ε₂ δ).indicator
            (fun p => (maxPlaqDefect P_ext p.2 - maxPlaqDefect P_ext p.1) ^ 2) q / (ε₂ - ε₁) ^ 2 +
          (f q.1) ^ 2 * (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) q := by
      ring
    linarith
  rw [integral_add (hi_s.div_const _) hi_l, integral_div] at hmono
  exact hmono

/-- **Integrated 2-Step Small-Jump / Large-Crossing Upper Bound:**
    `twoStepWeightedGrad E (collarRampSliceObs P_ext ε₁ ε₂) f ≤ twoStepSmallJumpMoment / (ε₂ - ε₁)² + twoStepLargeCrossingMass`. -/
theorem twoStepWeightedGrad_collarRamp_le_split
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂)
    (δ : ℝ) (f : BoundedMeasurableObs Cfg) :
    twoStepWeightedGrad E (collarRampSliceObs P_ext ε₁ ε₂) f ≤
      twoStepSmallJumpMoment E P_ext ε₁ ε₂ δ f / (ε₂ - ε₁) ^ 2 +
        twoStepLargeCrossingMass E P_ext ε₁ ε₂ δ f := by
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  have hproj : Measurable (fun p : Cfg3 => (p.1.2, p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hi_L : Integrable (fun p : Cfg3 =>
      (f p.1.1) ^ 2 * (collarRampSliceObs P_ext ε₁ ε₂ p.1.2 - collarRampSliceObs P_ext ε₁ ε₂ p.2) ^ 2)
      (threeSliceLaw E) := by
    have hm : Measurable (fun p : Cfg3 =>
        (f p.1.1) ^ 2 * (collarRampSliceObs P_ext ε₁ ε₂ p.1.2 -
          collarRampSliceObs P_ext ε₁ ε₂ p.2) ^ 2) :=
      ((f.measurable'.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
        ((((collarRampSliceObs P_ext ε₁ ε₂).measurable'.comp (measurable_snd.comp measurable_fst)).sub
          ((collarRampSliceObs P_ext ε₁ ε₂).measurable'.comp measurable_snd)).pow_const 2)
    refine Integrable.of_bound hm.aestronglyMeasurable (Mf ^ 2 * 4) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hf2 : (f p.1.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf p.1.1; nlinarith [sq_abs (f p.1.1), abs_nonneg (f p.1.1)]
    have hχ2 : (collarRampSliceObs P_ext ε₁ ε₂ p.1.2 - collarRampSliceObs P_ext ε₁ ε₂ p.2) ^ 2 ≤ 4 := by
      change (unitRamp ε₁ ε₂ (maxPlaqDefect P_ext p.1.2) -
        unitRamp ε₁ ε₂ (maxPlaqDefect P_ext p.2)) ^ 2 ≤ 4
      have h1 := unitRamp_nonneg ε₁ ε₂ (maxPlaqDefect P_ext p.1.2)
      have h2 := unitRamp_le_one ε₁ ε₂ (maxPlaqDefect P_ext p.1.2)
      have h3 := unitRamp_nonneg ε₁ ε₂ (maxPlaqDefect P_ext p.2)
      have h4 := unitRamp_le_one ε₁ ε₂ (maxPlaqDefect P_ext p.2)
      nlinarith
    exact mul_le_mul hf2 hχ2 (sq_nonneg _) (sq_nonneg _)
  have hi_s : Integrable (fun p : Cfg3 =>
      (f p.1.1) ^ 2 * (smallJumpPair P_ext ε₁ ε₂ δ).indicator
        (fun q => (maxPlaqDefect P_ext q.2 - maxPlaqDefect P_ext q.1) ^ 2) (p.1.2, p.2))
      (threeSliceLaw E) := by
    have hm : Measurable (fun p : Cfg3 =>
        (f p.1.1) ^ 2 * (smallJumpPair P_ext ε₁ ε₂ δ).indicator
          (fun q => (maxPlaqDefect P_ext q.2 - maxPlaqDefect P_ext q.1) ^ 2) (p.1.2, p.2)) :=
      ((f.measurable'.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
        ((((((measurable_maxPlaqDefect P_ext).comp measurable_snd).sub
          ((measurable_maxPlaqDefect P_ext).comp measurable_fst)).pow_const 2).indicator
          (measurableSet_smallJumpPair P_ext ε₁ ε₂ δ)).comp hproj)
    refine Integrable.of_bound hm.aestronglyMeasurable (Mf ^ 2 * 4) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))]
    have hf2 : (f p.1.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf p.1.1; nlinarith [sq_abs (f p.1.1), abs_nonneg (f p.1.1)]
    have hΔ2 : (smallJumpPair P_ext ε₁ ε₂ δ).indicator
        (fun q => (maxPlaqDefect P_ext q.2 - maxPlaqDefect P_ext q.1) ^ 2) (p.1.2, p.2) ≤ 4 := by
      by_cases hq : (p.1.2, p.2) ∈ smallJumpPair P_ext ε₁ ε₂ δ
      · rw [Set.indicator_of_mem hq]
        have h1 := maxPlaqDefect_nonneg P_ext p.1.2
        have h2 := maxPlaqDefect_le_two P_ext p.1.2
        have h3 := maxPlaqDefect_nonneg P_ext p.2
        have h4 := maxPlaqDefect_le_two P_ext p.2
        nlinarith
      · rw [Set.indicator_of_notMem hq]; norm_num
    exact mul_le_mul hf2 hΔ2 (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) (sq_nonneg _)
  have hi_l : Integrable (fun p : Cfg3 =>
      (f p.1.1) ^ 2 * (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) (p.1.2, p.2))
      (threeSliceLaw E) := by
    have hm : Measurable (fun p : Cfg3 =>
        (f p.1.1) ^ 2 * (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) (p.1.2, p.2)) :=
      ((f.measurable'.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
        ((measurable_const.indicator (measurableSet_largeJumpPair P_ext ε₁ ε₂ δ)).comp hproj)
    refine Integrable.of_bound hm.aestronglyMeasurable (Mf ^ 2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ => by norm_num) _))]
    have hf2 : (f p.1.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf p.1.1; nlinarith [sq_abs (f p.1.1), abs_nonneg (f p.1.1)]
    have h1 : (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) (p.1.2, p.2) ≤ 1 := by
      by_cases hq : (p.1.2, p.2) ∈ largeJumpPair P_ext ε₁ ε₂ δ
      · rw [Set.indicator_of_mem hq]
      · rw [Set.indicator_of_notMem hq]; norm_num
    have h0 : 0 ≤ (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) (p.1.2, p.2) :=
      Set.indicator_nonneg (fun _ _ => by norm_num) (p.1.2, p.2)
    nlinarith
  have hmono : twoStepWeightedGrad E (collarRampSliceObs P_ext ε₁ ε₂) f ≤
      ∫ p, ((f p.1.1) ^ 2 * (smallJumpPair P_ext ε₁ ε₂ δ).indicator
          (fun q => (maxPlaqDefect P_ext q.2 - maxPlaqDefect P_ext q.1) ^ 2) (p.1.2, p.2) /
            (ε₂ - ε₁) ^ 2 +
        (f p.1.1) ^ 2 * (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) (p.1.2, p.2))
      ∂(threeSliceLaw E) := by
    refine integral_mono hi_L ((hi_s.div_const _).add hi_l) fun p => ?_
    have hpt := collarRampSliceObs_sub_sq_le_small_add_large (P_ext := P_ext) hε0 hε δ p.1.2 p.2
    have hsq_comm : (collarRampSliceObs P_ext ε₁ ε₂ p.1.2 - collarRampSliceObs P_ext ε₁ ε₂ p.2) ^ 2 =
        (collarRampSliceObs P_ext ε₁ ε₂ p.2 - collarRampSliceObs P_ext ε₁ ε₂ p.1.2) ^ 2 := by ring
    rw [hsq_comm]
    have hmul := mul_le_mul_of_nonneg_left hpt (sq_nonneg (f p.1.1))
    have hind : (smallJumpPair P_ext ε₁ ε₂ δ).indicator
        (fun q => (maxPlaqDefect P_ext q.2 - maxPlaqDefect P_ext q.1) ^ 2 / (ε₂ - ε₁) ^ 2)
          (p.1.2, p.2) =
        (smallJumpPair P_ext ε₁ ε₂ δ).indicator
          (fun q => (maxPlaqDefect P_ext q.2 - maxPlaqDefect P_ext q.1) ^ 2) (p.1.2, p.2) /
          (ε₂ - ε₁) ^ 2 := by
      by_cases hq : (p.1.2, p.2) ∈ smallJumpPair P_ext ε₁ ε₂ δ
      · simp [Set.indicator_of_mem hq]
      · simp [Set.indicator_of_notMem hq]
    rw [hind] at hmul
    have hrew : (f p.1.1) ^ 2 *
        ((smallJumpPair P_ext ε₁ ε₂ δ).indicator
            (fun q => (maxPlaqDefect P_ext q.2 - maxPlaqDefect P_ext q.1) ^ 2) (p.1.2, p.2) /
              (ε₂ - ε₁) ^ 2 +
          (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) (p.1.2, p.2)) =
        (f p.1.1) ^ 2 * (smallJumpPair P_ext ε₁ ε₂ δ).indicator
            (fun q => (maxPlaqDefect P_ext q.2 - maxPlaqDefect P_ext q.1) ^ 2) (p.1.2, p.2) /
              (ε₂ - ε₁) ^ 2 +
          (f p.1.1) ^ 2 * (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) (p.1.2, p.2) := by
      ring
    linarith
  rw [integral_add (hi_s.div_const _) hi_l, integral_div] at hmono
  exact hmono

/-- **Integrated Plaquette Union Bound on 1-Step Crossing Mass:**
    `oneStepLargeCrossingMass ≤ ∑ q ∈ P_ext, ∫ p, (f p.1)² * 1_{plaqCrossingPair q} p ∂(twoSliceLaw E)`. -/
theorem oneStepLargeCrossingMass_le_sum_plaq
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (f : BoundedMeasurableObs Cfg) :
    oneStepLargeCrossingMass E P_ext ε₁ ε₂ δ f ≤
      ∑ q ∈ P_ext, ∫ p, (f p.1) ^ 2 *
        (plaqCrossingPair P_ext ε₁ ε₂ δ q).indicator (fun _ => (1 : ℝ)) p ∂(twoSliceLaw E) := by
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  have hi_l : Integrable (fun p : Cfg × Cfg =>
      (f p.1) ^ 2 * (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) p) (twoSliceLaw E) := by
    have hm : Measurable (fun p : Cfg × Cfg =>
        (f p.1) ^ 2 * (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) p) :=
      ((f.measurable'.comp measurable_fst).pow_const 2).mul
        (measurable_const.indicator (measurableSet_largeJumpPair P_ext ε₁ ε₂ δ))
    refine Integrable.of_bound hm.aestronglyMeasurable (Mf ^ 2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ => by norm_num) _))]
    have hf2 : (f p.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf p.1; nlinarith [sq_abs (f p.1), abs_nonneg (f p.1)]
    have h1 : (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) p ≤ 1 := by
      by_cases hp : p ∈ largeJumpPair P_ext ε₁ ε₂ δ
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; norm_num
    have h0 : 0 ≤ (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) p :=
      Set.indicator_nonneg (fun _ _ => by norm_num) p
    nlinarith
  have hi_q : ∀ q ∈ P_ext, Integrable (fun p : Cfg × Cfg =>
      (f p.1) ^ 2 * (plaqCrossingPair P_ext ε₁ ε₂ δ q).indicator (fun _ => (1 : ℝ)) p)
      (twoSliceLaw E) := by
    intro q _
    have hm : Measurable (fun p : Cfg × Cfg =>
        (f p.1) ^ 2 * (plaqCrossingPair P_ext ε₁ ε₂ δ q).indicator (fun _ => (1 : ℝ)) p) :=
      ((f.measurable'.comp measurable_fst).pow_const 2).mul
        (measurable_const.indicator (measurableSet_plaqCrossingPair P_ext ε₁ ε₂ δ q))
    refine Integrable.of_bound hm.aestronglyMeasurable (Mf ^ 2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ => by norm_num) _))]
    have hf2 : (f p.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf p.1; nlinarith [sq_abs (f p.1), abs_nonneg (f p.1)]
    have h1 : (plaqCrossingPair P_ext ε₁ ε₂ δ q).indicator (fun _ => (1 : ℝ)) p ≤ 1 := by
      by_cases hp : p ∈ plaqCrossingPair P_ext ε₁ ε₂ δ q
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; norm_num
    have h0 : 0 ≤ (plaqCrossingPair P_ext ε₁ ε₂ δ q).indicator (fun _ => (1 : ℝ)) p :=
      Set.indicator_nonneg (fun _ _ => by norm_num) p
    nlinarith
  rw [← integral_finsetSum P_ext hi_q]
  refine integral_mono hi_l (integrable_finsetSum P_ext hi_q) fun p => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (largeJumpPair_indicator_le_sum_plaq P_ext ε₁ ε₂ hδ p) (sq_nonneg _)

/-- **Integrated Plaquette Union Bound on 2-Step Crossing Mass:**
    `twoStepLargeCrossingMass ≤ ∑ q ∈ P_ext, ∫ p, (f p.1.1)² * 1_{plaqCrossingPair q} (p.1.2, p.2) ∂μ₃`. -/
theorem twoStepLargeCrossingMass_le_sum_plaq
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (f : BoundedMeasurableObs Cfg) :
    twoStepLargeCrossingMass E P_ext ε₁ ε₂ δ f ≤
      ∑ q ∈ P_ext, ∫ p, (f p.1.1) ^ 2 *
        (plaqCrossingPair P_ext ε₁ ε₂ δ q).indicator (fun _ => (1 : ℝ)) (p.1.2, p.2)
        ∂(threeSliceLaw E) := by
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  have hproj : Measurable (fun p : Cfg3 => (p.1.2, p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hi_l : Integrable (fun p : Cfg3 =>
      (f p.1.1) ^ 2 * (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) (p.1.2, p.2))
      (threeSliceLaw E) := by
    have hm : Measurable (fun p : Cfg3 =>
        (f p.1.1) ^ 2 * (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) (p.1.2, p.2)) :=
      ((f.measurable'.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
        ((measurable_const.indicator (measurableSet_largeJumpPair P_ext ε₁ ε₂ δ)).comp hproj)
    refine Integrable.of_bound hm.aestronglyMeasurable (Mf ^ 2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ => by norm_num) _))]
    have hf2 : (f p.1.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf p.1.1; nlinarith [sq_abs (f p.1.1), abs_nonneg (f p.1.1)]
    have h1 : (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) (p.1.2, p.2) ≤ 1 := by
      by_cases hp : (p.1.2, p.2) ∈ largeJumpPair P_ext ε₁ ε₂ δ
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; norm_num
    have h0 : 0 ≤ (largeJumpPair P_ext ε₁ ε₂ δ).indicator (fun _ => (1 : ℝ)) (p.1.2, p.2) :=
      Set.indicator_nonneg (fun _ _ => by norm_num) (p.1.2, p.2)
    nlinarith
  have hi_q : ∀ q ∈ P_ext, Integrable (fun p : Cfg3 =>
      (f p.1.1) ^ 2 * (plaqCrossingPair P_ext ε₁ ε₂ δ q).indicator (fun _ => (1 : ℝ)) (p.1.2, p.2))
      (threeSliceLaw E) := by
    intro q _
    have hm : Measurable (fun p : Cfg3 =>
        (f p.1.1) ^ 2 *
          (plaqCrossingPair P_ext ε₁ ε₂ δ q).indicator (fun _ => (1 : ℝ)) (p.1.2, p.2)) :=
      ((f.measurable'.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
        ((measurable_const.indicator (measurableSet_plaqCrossingPair P_ext ε₁ ε₂ δ q)).comp hproj)
    refine Integrable.of_bound hm.aestronglyMeasurable (Mf ^ 2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ => by norm_num) _))]
    have hf2 : (f p.1.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf p.1.1; nlinarith [sq_abs (f p.1.1), abs_nonneg (f p.1.1)]
    have h1 : (plaqCrossingPair P_ext ε₁ ε₂ δ q).indicator (fun _ => (1 : ℝ)) (p.1.2, p.2) ≤ 1 := by
      by_cases hp : (p.1.2, p.2) ∈ plaqCrossingPair P_ext ε₁ ε₂ δ q
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; norm_num
    have h0 : 0 ≤ (plaqCrossingPair P_ext ε₁ ε₂ δ q).indicator (fun _ => (1 : ℝ)) (p.1.2, p.2) :=
      Set.indicator_nonneg (fun _ _ => by norm_num) (p.1.2, p.2)
    nlinarith
  rw [← integral_finsetSum P_ext hi_q]
  refine integral_mono hi_l (integrable_finsetSum P_ext hi_q) fun p => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (largeJumpPair_indicator_le_sum_plaq P_ext ε₁ ε₂ hδ (p.1.2, p.2)) (sq_nonneg _)

/-- Combined `ℓ`-weighted small-jump second moment for `F = liftedEigenObs f r` and `collarRampObs`:
    `((1 + ℓ) / (2 * (1 + 2 * ℓ))) * oneStepSmallJumpMoment + (ℓ / (2 * (1 + 2 * ℓ))) * twoStepSmallJumpMoment`. -/
def weightedSmallJumpMoment (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (f : BoundedMeasurableObs Cfg) (r : ℝ) : ℝ :=
  let ℓ := liftedEigenval r
  ((1 + ℓ) / (2 * (1 + 2 * ℓ))) * oneStepSmallJumpMoment E P_ext ε₁ ε₂ δ f +
    (ℓ / (2 * (1 + 2 * ℓ))) * twoStepSmallJumpMoment E P_ext ε₁ ε₂ δ f

/-- Combined `ℓ`-weighted large-crossing mass for `F = liftedEigenObs f r` and `collarRampObs`:
    `((1 + ℓ) / (2 * (1 + 2 * ℓ))) * oneStepLargeCrossingMass + (ℓ / (2 * (1 + 2 * ℓ))) * twoStepLargeCrossingMass`. -/
def weightedLargeCrossingMass (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (f : BoundedMeasurableObs Cfg) (r : ℝ) : ℝ :=
  let ℓ := liftedEigenval r
  ((1 + ℓ) / (2 * (1 + 2 * ℓ))) * oneStepLargeCrossingMass E P_ext ε₁ ε₂ δ f +
    (ℓ / (2 * (1 + 2 * ℓ))) * twoStepLargeCrossingMass E P_ext ε₁ ε₂ δ f

lemma weightedSmallJumpMoment_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (f : BoundedMeasurableObs Cfg) (r : ℝ) :
    0 ≤ weightedSmallJumpMoment E P_ext ε₁ ε₂ δ f r := by
  unfold weightedSmallJumpMoment
  have hℓ : 0 < liftedEigenval r := liftedEigenval_pos r
  have hden : 0 < 2 * (1 + 2 * liftedEigenval r) := by linarith
  exact add_nonneg
    (mul_nonneg (div_nonneg (by linarith) hden.le) (oneStepSmallJumpMoment_nonneg E P_ext ε₁ ε₂ δ f))
    (mul_nonneg (div_nonneg hℓ.le hden.le) (twoStepSmallJumpMoment_nonneg E P_ext ε₁ ε₂ δ f))

lemma weightedLargeCrossingMass_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (f : BoundedMeasurableObs Cfg) (r : ℝ) :
    0 ≤ weightedLargeCrossingMass E P_ext ε₁ ε₂ δ f r := by
  unfold weightedLargeCrossingMass
  have hℓ : 0 < liftedEigenval r := liftedEigenval_pos r
  have hden : 0 < 2 * (1 + 2 * liftedEigenval r) := by linarith
  exact add_nonneg
    (mul_nonneg (div_nonneg (by linarith) hden.le) (oneStepLargeCrossingMass_nonneg E P_ext ε₁ ε₂ δ f))
    (mul_nonneg (div_nonneg hℓ.le hden.le) (twoStepLargeCrossingMass_nonneg E P_ext ε₁ ε₂ δ f))

/-- **HEADLINE SECTION 2 BOUND (`integral_sq_mul_carreDuChampK_collarRampObs_le`):**
    Combines Section 1's sharp convex Cauchy–Schwarz reduction with Section 2's small-jump vs
    buffer-crossing split for `collarRampObs P_ext ε₁ ε₂`:
    ```
    ∫ p, (liftedEigenObs f r p)² * carreDuChampK E (collarRampObs P_ext ε₁ ε₂) p ∂μ₃
      ≤ weightedSmallJumpMoment E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁)²
        + weightedLargeCrossingMass E P_ext ε₁ ε₂ δ f r
    ``` -/
theorem integral_sq_mul_carreDuChampK_collarRampObs_le
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂)
    (δ : ℝ) (f : BoundedMeasurableObs Cfg) (r : ℝ) :
    ∫ p, (liftedEigenObs f r p) ^ 2 * carreDuChampK E (collarRampObs P_ext ε₁ ε₂) p
        ∂(threeSliceLaw E) ≤
      weightedSmallJumpMoment E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 +
        weightedLargeCrossingMass E P_ext ε₁ ε₂ δ f r := by
  set ℓ := liftedEigenval r
  have hℓ : 0 < ℓ := liftedEigenval_pos r
  have hden : 0 < 2 * (1 + 2 * ℓ) := by linarith
  have hc1 : 0 ≤ (1 + ℓ) / (2 * (1 + 2 * ℓ)) := div_nonneg (by linarith) hden.le
  have hc2 : 0 ≤ ℓ / (2 * (1 + 2 * ℓ)) := div_nonneg hℓ.le hden.le
  have hred := integral_sq_mul_carreDuChampK_liftMid_le E (collarRampSliceObs P_ext ε₁ ε₂) f r
  have h1 := oneStepWeightedGrad_collarRamp_le_split E P_ext hε0 hε δ f
  have h2 := twoStepWeightedGrad_collarRamp_le_split E P_ext hε0 hε δ f
  have hm1 := mul_le_mul_of_nonneg_left h1 hc1
  have hm2 := mul_le_mul_of_nonneg_left h2 hc2
  unfold weightedSmallJumpMoment weightedLargeCrossingMass collarRampObs
  have halg :
      ((1 + ℓ) / (2 * (1 + 2 * ℓ))) *
          (oneStepSmallJumpMoment E P_ext ε₁ ε₂ δ f / (ε₂ - ε₁) ^ 2 +
            oneStepLargeCrossingMass E P_ext ε₁ ε₂ δ f) +
        (ℓ / (2 * (1 + 2 * ℓ))) *
          (twoStepSmallJumpMoment E P_ext ε₁ ε₂ δ f / (ε₂ - ε₁) ^ 2 +
            twoStepLargeCrossingMass E P_ext ε₁ ε₂ δ f) =
      (((1 + ℓ) / (2 * (1 + 2 * ℓ))) * oneStepSmallJumpMoment E P_ext ε₁ ε₂ δ f +
          (ℓ / (2 * (1 + 2 * ℓ))) * twoStepSmallJumpMoment E P_ext ε₁ ε₂ δ f) /
        (ε₂ - ε₁) ^ 2 +
      (((1 + ℓ) / (2 * (1 + 2 * ℓ))) * oneStepLargeCrossingMass E P_ext ε₁ ε₂ δ f +
          (ℓ / (2 * (1 + 2 * ℓ))) * twoStepLargeCrossingMass E P_ext ε₁ ε₂ δ f) := by
    ring
  linarith

/-- Specialization of `integral_sq_mul_carreDuChampK_collarRampObs_le` to
    `centeredCollarRampObs L B m s j rad ε₁ ε₂` (`centeredCollarExteriorPlaqs L B m s j rad`). -/
theorem integral_sq_mul_carreDuChampK_centeredCollarRampObs_le
    (E : PrincipalEigenpair (spatialTorus3D L) β) (s : ShiftClass)
    (j : Fin m × Fin m × Fin m) (rad : ℕ)
    {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂)
    (δ : ℝ) (f : BoundedMeasurableObs Cfg) (r : ℝ) :
    ∫ p, (liftedEigenObs f r p) ^ 2 *
        carreDuChampK E (centeredCollarRampObs L B m s j rad ε₁ ε₂) p ∂(threeSliceLaw E) ≤
      weightedSmallJumpMoment E (centeredCollarExteriorPlaqs L B m s j rad) ε₁ ε₂ δ f r /
          (ε₂ - ε₁) ^ 2 +
        weightedLargeCrossingMass E (centeredCollarExteriorPlaqs L B m s j rad) ε₁ ε₂ δ f r :=
  integral_sq_mul_carreDuChampK_collarRampObs_le E (centeredCollarExteriorPlaqs L B m s j rad)
    hε0 hε δ f r

end SmallJumpVsBufferCrossing

-- ============================================================================
-- Section 3: Exact Comparison at Scale c_cmp * (1 - r²) * ‖f‖₂² & Isolated
--            Sufficient Local Wilson Estimates
-- ============================================================================

section ScaleComparisonAndKilledLink

/-- **Direct Scale Bound from Isolated Local Wilson Estimates:**
    Retains exact `1 - r²` everywhere (never substituting `a`). -/
theorem integral_sq_mul_carreDuChampK_collarRampObs_le_of_local_estimates
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂)
    (δ : ℝ) (f : BoundedMeasurableObs Cfg) (r c_cmp η₁ η₂ : ℝ)
    (hSmall : weightedSmallJumpMoment E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 ≤
      η₁ * c_cmp * (1 - r ^ 2) * l2NormSq (groundStateMeasure E) f)
    (hCross : weightedLargeCrossingMass E P_ext ε₁ ε₂ δ f r ≤
      η₂ * c_cmp * (1 - r ^ 2) * l2NormSq (groundStateMeasure E) f) :
    ∫ p, (liftedEigenObs f r p) ^ 2 * carreDuChampK E (collarRampObs P_ext ε₁ ε₂) p
        ∂(threeSliceLaw E) ≤
      (η₁ + η₂) * c_cmp * (1 - r ^ 2) * l2NormSq (groundStateMeasure E) f := by
  have h := integral_sq_mul_carreDuChampK_collarRampObs_le E P_ext hε0 hε δ f r
  linarith

/-- Shift-averaged weighted small-jump ratio `((1/8) ∑_s weightedSmallJumpMoment) / ‖f‖₂²`. -/
def avgWeightedSmallJumpRatio (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : ShiftClass → Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (f : BoundedMeasurableObs Cfg) (r : ℝ) : ℝ :=
  ((1 / 8 : ℝ) * ∑ s : ShiftClass, weightedSmallJumpMoment E (P_ext s) ε₁ ε₂ δ f r) /
    l2NormSq (groundStateMeasure E) f

/-- Shift-averaged weighted large-crossing ratio `((1/8) ∑_s weightedLargeCrossingMass) / ‖f‖₂²`. -/
def avgWeightedLargeCrossingRatio (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : ShiftClass → Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (f : BoundedMeasurableObs Cfg) (r : ℝ) : ℝ :=
  ((1 / 8 : ℝ) * ∑ s : ShiftClass, weightedLargeCrossingMass E (P_ext s) ε₁ ε₂ δ f r) /
    l2NormSq (groundStateMeasure E) f

/-- Shift-averaged Carré du Champ ratio upper bound in terms of small-jump and crossing ratios. -/
theorem avgCarreDuChampRatio_collarRamp_le
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : ShiftClass → Finset (spatialTorus3D L).Plaq)
    {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂) (δ : ℝ)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hf_pos : 0 < l2NormSq (groundStateMeasure E) f) :
    avgCarreDuChampRatio E (fun s => collarRampObs (P_ext s) ε₁ ε₂) f r ≤
      avgWeightedSmallJumpRatio E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 +
        avgWeightedLargeCrossingRatio E P_ext ε₁ ε₂ δ f r := by
  unfold avgCarreDuChampRatio avgWeightedSmallJumpRatio avgWeightedLargeCrossingRatio
  have hsum :
      ∑ s : ShiftClass,
          ∫ p, (liftedEigenObs f r p) ^ 2 * carreDuChampK E (collarRampObs (P_ext s) ε₁ ε₂) p
            ∂(threeSliceLaw E) ≤
        ∑ s : ShiftClass,
          (weightedSmallJumpMoment E (P_ext s) ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 +
            weightedLargeCrossingMass E (P_ext s) ε₁ ε₂ δ f r) :=
    Finset.sum_le_sum fun s _ =>
      integral_sq_mul_carreDuChampK_collarRampObs_le E (P_ext s) hε0 hε δ f r
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at hsum
  have h8 : (0 : ℝ) ≤ 1 / 8 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hsum h8
  have hdiv := div_le_div_of_nonneg_right hmul hf_pos.le
  have hpos : (ε₂ - ε₁) ^ 2 ≠ 0 := (sq_pos_of_pos (by linarith)).ne'
  have hnorm : l2NormSq (groundStateMeasure E) f ≠ 0 := hf_pos.ne'
  have hrhs :
      (1 / 8 : ℝ) *
          ((∑ s : ShiftClass, weightedSmallJumpMoment E (P_ext s) ε₁ ε₂ δ f r) / (ε₂ - ε₁) ^ 2 +
            ∑ s : ShiftClass, weightedLargeCrossingMass E (P_ext s) ε₁ ε₂ δ f r) /
          l2NormSq (groundStateMeasure E) f =
        ((1 / 8 : ℝ) * ∑ s : ShiftClass, weightedSmallJumpMoment E (P_ext s) ε₁ ε₂ δ f r) /
            l2NormSq (groundStateMeasure E) f / (ε₂ - ε₁) ^ 2 +
          ((1 / 8 : ℝ) * ∑ s : ShiftClass, weightedLargeCrossingMass E (P_ext s) ε₁ ε₂ δ f r) /
            l2NormSq (groundStateMeasure E) f := by
    field_simp [hpos, hnorm]
  linarith

/-- **HEADLINE SECTION 3 RELATIVE CONDITIONAL-VARIANCE CRITERION (Explicit Ratios):**
    Plugs `avgCarreDuChampRatio_collarRamp_le` directly into `rel_badExteriorCondVar_le_of_softCutoff_ims`
    for an 8-shift family of exterior plaquette finsets `P_ext s` (`0 ≤ ε₁ < ε₂`, `δ : ℝ`). -/
theorem rel_badExteriorCondVar_le_of_weighted_collarRamp
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : ShiftClass → Finset (spatialTorus3D L).Plaq)
    (hP_ext : ∀ s, ∀ q ∈ P_ext s, ∀ k : Fin 4,
      plaqEdge (spatialTorus3D L) q k ∉ activeBlockEdges L B m s)
    {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂) (δ : ℝ)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    (hf_pos : 0 < l2NormSq (groundStateMeasure E) f)
    {c_cmp : ℝ} (hc_pos : 0 < c_cmp)
    (hCmp : c_cmp * (l2NormSq (groundStateMeasure E) f -
        l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) ≤
      avgExteriorCondVar E B m f) :
    let ℓ := liftedEigenval r
    let Good_inner : ShiftClass → Set Cfg3 :=
      fun s => wilsonPlaqSetGoodExterior L (P_ext s : Set (spatialTorus3D L).Plaq) ε₂
    let B_supp : ShiftClass → Set Cfg3 :=
      fun s => (wilsonPlaqSetGoodExterior L (P_ext s : Set (spatialTorus3D L).Plaq) ε₁)ᶜ
    let χ : ShiftClass → BoundedMeasurableObs Cfg3 :=
      fun s => collarRampObs (P_ext s) ε₁ ε₂
    avgBadExteriorCondVar E B m Good_inner f / avgExteriorCondVar E B m f ≤
      (4 * (1 + 2 * ℓ) ^ 2 / c_cmp) *
        ((1 / ((1 + r) * (2 + 1 / ℓ))) * avgSoftMassRatioOnSupport E B_supp χ f r +
          (1 / (1 - r ^ 2)) *
            (avgWeightedSmallJumpRatio E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 +
              avgWeightedLargeCrossingRatio E P_ext ε₁ ε₂ δ f r)) := by
  intro ℓ Good_inner B_supp χ
  have hGood_meas : ∀ s, MeasurableSet[exteriorSigma L B m s] (Good_inner s) := fun s =>
    measurableSet_wilsonPlaqSetGoodExterior L B m ε₂ s (fun q hq => hP_ext s q (Finset.mem_coe.mp hq))
  have hBsupp_meas : ∀ s, MeasurableSet (B_supp s) := fun s =>
    (exteriorSigma_le L B m s _ (measurableSet_wilsonPlaqSetGoodExterior L B m ε₁ s
      (fun q hq => hP_ext s q (Finset.mem_coe.mp hq)))).compl
  have hχ_meas : ∀ s, Measurable[exteriorSigma L B m s] (fun p => χ s p) := fun s =>
    measurable_exteriorSigma_collarRampObs (B := B) (m := m) s (P_ext s) (hP_ext s) ε₁ ε₂
  have hχ_rev : ∀ s p, χ s (revTriple p) = χ s p := fun s p =>
    collarRampObs_revSymm (P_ext s) ε₁ ε₂ p
  have hχ_ge : ∀ s, ∀ p ∈ (Good_inner s)ᶜ, 1 ≤ |χ s p| := fun s p hp => by
    rw [collarRampObs_eq_one_of_mem_bad hε hp]; norm_num
  have hχ_supp : ∀ s, ∀ p, p ∉ B_supp s → χ s p = 0 := fun s p hp => by
    have hgood : p ∈ wilsonPlaqSetGoodExterior L (P_ext s : Set (spatialTorus3D L).Plaq) ε₁ := by
      simpa [B_supp] using hp
    exact collarRampObs_eq_zero_of_mem_good hε0 hε hgood
  have hbase := rel_badExteriorCondVar_le_of_softCutoff_ims (B := B) (m := m) E
    Good_inner hGood_meas B_supp hBsupp_meas χ hχ_meas hχ_rev hχ_ge hχ_supp
    f r hr0 hr1 hf hf_pos hc_pos hCmp
  have hgrad := avgCarreDuChampRatio_collarRamp_le E P_ext hε0 hε δ f r hf_pos
  have hden_pos : 0 < 1 + 2 * ℓ := one_add_two_liftedEigenval_pos r
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hpref_nn : 0 ≤ 4 * (1 + 2 * ℓ) ^ 2 / c_cmp := by positivity
  have hinv_nn : 0 ≤ 1 / (1 - r ^ 2) := by positivity
  have hstep :
      (1 / (1 - r ^ 2)) * avgCarreDuChampRatio E χ f r ≤
        (1 / (1 - r ^ 2)) *
          (avgWeightedSmallJumpRatio E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 +
            avgWeightedLargeCrossingRatio E P_ext ε₁ ε₂ δ f r) :=
    mul_le_mul_of_nonneg_left hgrad hinv_nn
  have hmul := mul_le_mul_of_nonneg_left
    (add_le_add_right hstep ((1 / ((1 + r) * (2 + 1 / ℓ))) * avgSoftMassRatioOnSupport E B_supp χ f r))
    hpref_nn
  linarith

/-- **HEADLINE SECTION 3 RELATIVE CRITERION UNDER ISOLATED LOCAL WILSON ESTIMATES:**
    Under the isolated shift-averaged (or per-shift) local Wilson bounds at scale
    `c_cmp * (1 - r²)`:
    - `avgWeightedSmallJumpRatio / (ε₂ - ε₁)² ≤ η₁ * c_cmp * (1 - r²)`,
    - `avgWeightedLargeCrossingRatio ≤ η₂ * c_cmp * (1 - r²)`,
    the `c_cmp * (1 - r²)` factor cancels identically in the gradient term! -/
theorem rel_badExteriorCondVar_le_of_weighted_collarRamp_estimates
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : ShiftClass → Finset (spatialTorus3D L).Plaq)
    (hP_ext : ∀ s, ∀ q ∈ P_ext s, ∀ k : Fin 4,
      plaqEdge (spatialTorus3D L) q k ∉ activeBlockEdges L B m s)
    {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂) (δ : ℝ)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    (hf_pos : 0 < l2NormSq (groundStateMeasure E) f)
    {c_cmp η₁ η₂ : ℝ} (hc_pos : 0 < c_cmp)
    (hCmp : c_cmp * (l2NormSq (groundStateMeasure E) f -
        l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) ≤
      avgExteriorCondVar E B m f)
    (hSmall : avgWeightedSmallJumpRatio E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 ≤
      η₁ * c_cmp * (1 - r ^ 2))
    (hCross : avgWeightedLargeCrossingRatio E P_ext ε₁ ε₂ δ f r ≤
      η₂ * c_cmp * (1 - r ^ 2)) :
    let ℓ := liftedEigenval r
    let Good_inner : ShiftClass → Set Cfg3 :=
      fun s => wilsonPlaqSetGoodExterior L (P_ext s : Set (spatialTorus3D L).Plaq) ε₂
    let B_supp : ShiftClass → Set Cfg3 :=
      fun s => (wilsonPlaqSetGoodExterior L (P_ext s : Set (spatialTorus3D L).Plaq) ε₁)ᶜ
    let χ : ShiftClass → BoundedMeasurableObs Cfg3 :=
      fun s => collarRampObs (P_ext s) ε₁ ε₂
    avgBadExteriorCondVar E B m Good_inner f / avgExteriorCondVar E B m f ≤
      (4 * (1 + 2 * ℓ) ^ 2 / c_cmp) *
        ((1 / ((1 + r) * (2 + 1 / ℓ))) * avgSoftMassRatioOnSupport E B_supp χ f r) +
      4 * (1 + 2 * ℓ) ^ 2 * (η₁ + η₂) := by
  intro ℓ Good_inner B_supp χ
  have h := rel_badExteriorCondVar_le_of_weighted_collarRamp (B := B) (m := m) E P_ext hP_ext
    hε0 hε δ f r hr0 hr1 hf hf_pos hc_pos hCmp
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hden_pos : 0 < 1 + 2 * ℓ := one_add_two_liftedEigenval_pos r
  have hpref_nn : 0 ≤ 4 * (1 + 2 * ℓ) ^ 2 / c_cmp := by positivity
  have hinv_nn : 0 ≤ 1 / (1 - r ^ 2) := by positivity
  have hsum : avgWeightedSmallJumpRatio E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 +
      avgWeightedLargeCrossingRatio E P_ext ε₁ ε₂ δ f r ≤ (η₁ + η₂) * c_cmp * (1 - r ^ 2) := by
    linarith
  have hstep :
      (4 * (1 + 2 * ℓ) ^ 2 / c_cmp) *
        ((1 / (1 - r ^ 2)) *
          (avgWeightedSmallJumpRatio E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 +
            avgWeightedLargeCrossingRatio E P_ext ε₁ ε₂ δ f r)) ≤
      4 * (1 + 2 * ℓ) ^ 2 * (η₁ + η₂) := by
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hinv_nn) hpref_nn
    have halg : (4 * (1 + 2 * ℓ) ^ 2 / c_cmp) *
        ((1 / (1 - r ^ 2)) * ((η₁ + η₂) * c_cmp * (1 - r ^ 2))) =
        4 * (1 + 2 * ℓ) ^ 2 * (η₁ + η₂) := by
      field_simp [hc_pos.ne', h1mr2_pos.ne']
    linarith
  have hdist :
      (4 * (1 + 2 * ℓ) ^ 2 / c_cmp) *
        ((1 / ((1 + r) * (2 + 1 / ℓ))) * avgSoftMassRatioOnSupport E B_supp χ f r +
          (1 / (1 - r ^ 2)) *
            (avgWeightedSmallJumpRatio E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 +
              avgWeightedLargeCrossingRatio E P_ext ε₁ ε₂ δ f r)) =
      (4 * (1 + 2 * ℓ) ^ 2 / c_cmp) *
        ((1 / ((1 + r) * (2 + 1 / ℓ))) * avgSoftMassRatioOnSupport E B_supp χ f r) +
      (4 * (1 + 2 * ℓ) ^ 2 / c_cmp) *
        ((1 / (1 - r ^ 2)) *
          (avgWeightedSmallJumpRatio E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 +
            avgWeightedLargeCrossingRatio E P_ext ε₁ ε₂ δ f r)) := by
    ring
  linarith

/-- **Direct Plug-In into Wave-7 `killedLambdaK_support_ims_mass_bound`:**
    When `killedLambdaK E B_supp > 1 - ℓ` on `B_supp = (wilsonPlaqSetGoodExterior L P_ext ε₁)ᶜ`,
    the eigenfunction-weighted soft mass on `B_supp` is bounded directly by the small-jump +
    large-crossing budget divided by the killed-chain margin `killedLambdaK E B_supp - (1 - ℓ)`. -/
theorem killedLambdaK_collarRamp_mass_bound_of_weighted_split
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂)
    (δ : ℝ) (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    (hMargin : 1 - liftedEigenval r <
      killedLambdaK E (wilsonPlaqSetGoodExterior L (P_ext : Set (spatialTorus3D L).Plaq) ε₁)ᶜ) :
    let B_supp := (wilsonPlaqSetGoodExterior L (P_ext : Set (spatialTorus3D L).Plaq) ε₁)ᶜ
    ∫ p, (collarRampObs P_ext ε₁ ε₂ p * liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E) ≤
      (weightedSmallJumpMoment E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 +
        weightedLargeCrossingMass E P_ext ε₁ ε₂ δ f r) /
      (killedLambdaK E B_supp - (1 - liftedEigenval r)) := by
  intro B_supp
  have hpos : 0 < killedLambdaK E B_supp - (1 - liftedEigenval r) := by linarith
  have hsupp : ∀ p, p ∉ B_supp → collarRampObs P_ext ε₁ ε₂ p = 0 := fun p hp => by
    have hgood : p ∈ wilsonPlaqSetGoodExterior L (P_ext : Set (spatialTorus3D L).Plaq) ε₁ := by
      simpa [B_supp] using hp
    exact collarRampObs_eq_zero_of_mem_good hε0 hε hgood
  have hkill := killedLambdaK_support_ims_mass_bound E B_supp (collarRampObs P_ext ε₁ ε₂)
    (liftedEigenObs f r) (liftedEigenval r) hsupp (pathShiftSym_liftedEigenObs E f r hf)
  have hgrad := integral_sq_mul_carreDuChampK_collarRampObs_le E P_ext hε0 hε δ f r
  rw [le_div_iff₀ hpos]
  nlinarith

/-- Specialization of `killedLambdaK_collarRamp_mass_bound_of_weighted_split` under the isolated
    local Wilson estimates at scale `c_cmp * (1 - r²) * ‖f‖₂²`. -/
theorem killedLambdaK_collarRamp_mass_bound_of_local_estimates
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂)
    (δ : ℝ) (f : BoundedMeasurableObs Cfg) (r c_cmp η₁ η₂ : ℝ)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    (hMargin : 1 - liftedEigenval r <
      killedLambdaK E (wilsonPlaqSetGoodExterior L (P_ext : Set (spatialTorus3D L).Plaq) ε₁)ᶜ)
    (hSmall : weightedSmallJumpMoment E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 ≤
      η₁ * c_cmp * (1 - r ^ 2) * l2NormSq (groundStateMeasure E) f)
    (hCross : weightedLargeCrossingMass E P_ext ε₁ ε₂ δ f r ≤
      η₂ * c_cmp * (1 - r ^ 2) * l2NormSq (groundStateMeasure E) f) :
    let B_supp := (wilsonPlaqSetGoodExterior L (P_ext : Set (spatialTorus3D L).Plaq) ε₁)ᶜ
    ∫ p, (collarRampObs P_ext ε₁ ε₂ p * liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E) ≤
      ((η₁ + η₂) * c_cmp * (1 - r ^ 2) * l2NormSq (groundStateMeasure E) f) /
        (killedLambdaK E B_supp - (1 - liftedEigenval r)) := by
  intro B_supp
  have hpos : 0 < killedLambdaK E B_supp - (1 - liftedEigenval r) := by linarith
  have h := killedLambdaK_collarRamp_mass_bound_of_weighted_split E P_ext hε0 hε δ f r hf hMargin
  have hnum : weightedSmallJumpMoment E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 +
      weightedLargeCrossingMass E P_ext ε₁ ε₂ δ f r ≤
      (η₁ + η₂) * c_cmp * (1 - r ^ 2) * l2NormSq (groundStateMeasure E) f := by linarith
  exact h.trans (div_le_div_of_nonneg_right hnum hpos.le)

/-- **Combined Wave-7 + Wave-8 Closed-Form Relative Conditional-Variance Bound:**
    When a uniform killed-chain margin `1 - ℓ + γ_kill ≤ killedLambdaK E (B_supp s)` (`γ_kill > 0`)
    holds alongside the isolated local Wilson estimates at scale `c_cmp * (1 - r²)`, BOTH the
    soft-mass term and the IMS gradient term are controlled in closed form. -/
theorem rel_badExteriorCondVar_le_of_killed_and_local_estimates
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : ShiftClass → Finset (spatialTorus3D L).Plaq)
    (hP_ext : ∀ s, ∀ q ∈ P_ext s, ∀ k : Fin 4,
      plaqEdge (spatialTorus3D L) q k ∉ activeBlockEdges L B m s)
    {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂) (δ : ℝ)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    (hf_pos : 0 < l2NormSq (groundStateMeasure E) f)
    {c_cmp γ_kill η₁ η₂ : ℝ} (hc_pos : 0 < c_cmp) (hγ_pos : 0 < γ_kill)
    (hCmp : c_cmp * (l2NormSq (groundStateMeasure E) f -
        l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) ≤
      avgExteriorCondVar E B m f)
    (hKill : ∀ s, 1 - liftedEigenval r + γ_kill ≤
      killedLambdaK E (wilsonPlaqSetGoodExterior L (P_ext s : Set (spatialTorus3D L).Plaq) ε₁)ᶜ)
    (hSmall : avgWeightedSmallJumpRatio E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 ≤
      η₁ * c_cmp * (1 - r ^ 2))
    (hCross : avgWeightedLargeCrossingRatio E P_ext ε₁ ε₂ δ f r ≤
      η₂ * c_cmp * (1 - r ^ 2)) :
    let ℓ := liftedEigenval r
    let Good_inner : ShiftClass → Set Cfg3 :=
      fun s => wilsonPlaqSetGoodExterior L (P_ext s : Set (spatialTorus3D L).Plaq) ε₂
    avgBadExteriorCondVar E B m Good_inner f / avgExteriorCondVar E B m f ≤
      4 * (1 + 2 * ℓ) ^ 2 * ((1 - ℓ) / γ_kill + 1) * (η₁ + η₂) := by
  intro ℓ Good_inner
  let B_supp : ShiftClass → Set Cfg3 :=
    fun s => (wilsonPlaqSetGoodExterior L (P_ext s : Set (spatialTorus3D L).Plaq) ε₁)ᶜ
  let χ : ShiftClass → BoundedMeasurableObs Cfg3 :=
    fun s => collarRampObs (P_ext s) ε₁ ε₂
  have hbase := rel_badExteriorCondVar_le_of_weighted_collarRamp_estimates (B := B) (m := m) E
    P_ext hP_ext hε0 hε δ f r hr0 hr1 hf hf_pos hc_pos hCmp hSmall hCross
  have hℓ_pos : 0 < ℓ := liftedEigenval_pos r
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith
  -- Bound avgSoftMassRatioOnSupport via killedLambdaK_support_ims_mass_bound on each shift.
  have hmass_shift : ∀ s : ShiftClass,
      ∫ p in B_supp s, (χ s p * liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E) ≤
        (weightedSmallJumpMoment E (P_ext s) ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 +
          weightedLargeCrossingMass E (P_ext s) ε₁ ε₂ δ f r) / γ_kill := by
    intro s
    have hB_meas : MeasurableSet (B_supp s) :=
      (exteriorSigma_le L B m s _ (measurableSet_wilsonPlaqSetGoodExterior L B m ε₁ s
        (fun q hq => hP_ext s q (Finset.mem_coe.mp hq)))).compl
    have hsupp : ∀ p, p ∉ B_supp s → χ s p = 0 := fun p hp => by
      have hgood : p ∈ wilsonPlaqSetGoodExterior L (P_ext s : Set (spatialTorus3D L).Plaq) ε₁ := by
        simpa [B_supp] using hp
      exact collarRampObs_eq_zero_of_mem_good hε0 hε hgood
    rw [← integral_mul_sq_eq_setIntegral_support (threeSliceLaw E) hB_meas (χ s)
      (liftedEigenObs f r) hsupp]
    have hmar : 1 - ℓ < killedLambdaK E (B_supp s) := by linarith [hKill s]
    have hk := killedLambdaK_collarRamp_mass_bound_of_weighted_split E (P_ext s) hε0 hε δ f r hf hmar
    have hnum_nn : 0 ≤ weightedSmallJumpMoment E (P_ext s) ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 +
        weightedLargeCrossingMass E (P_ext s) ε₁ ε₂ δ f r :=
      add_nonneg (div_nonneg (weightedSmallJumpMoment_nonneg E (P_ext s) ε₁ ε₂ δ f r) (sq_nonneg _))
        (weightedLargeCrossingMass_nonneg E (P_ext s) ε₁ ε₂ δ f r)
    exact hk.trans (div_le_div_of_nonneg_left hnum_nn hγ_pos (by linarith [hKill s]))
  have hmass_avg : avgSoftMassRatioOnSupport E B_supp χ f r ≤
      ((η₁ + η₂) * c_cmp * (1 - r ^ 2)) / γ_kill := by
    unfold avgSoftMassRatioOnSupport
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset ShiftClass)) => hmass_shift s
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div] at hsum
    have h8 : (0 : ℝ) ≤ 1 / 8 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hsum h8
    have hdiv := div_le_div_of_nonneg_right hmul hf_pos.le
    have hrew :
        ((1 / 8 : ℝ) *
            (((∑ s : ShiftClass, weightedSmallJumpMoment E (P_ext s) ε₁ ε₂ δ f r) / (ε₂ - ε₁) ^ 2 +
              ∑ s : ShiftClass, weightedLargeCrossingMass E (P_ext s) ε₁ ε₂ δ f r) / γ_kill)) /
          l2NormSq (groundStateMeasure E) f =
        (avgWeightedSmallJumpRatio E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 +
          avgWeightedLargeCrossingRatio E P_ext ε₁ ε₂ δ f r) / γ_kill := by
      unfold avgWeightedSmallJumpRatio avgWeightedLargeCrossingRatio
      have hpos : (ε₂ - ε₁) ^ 2 ≠ 0 := (sq_pos_of_pos (by linarith)).ne'
      field_simp [hpos, hf_pos.ne', hγ_pos.ne']
    have hle2 : (avgWeightedSmallJumpRatio E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 +
        avgWeightedLargeCrossingRatio E P_ext ε₁ ε₂ δ f r) / γ_kill ≤
        ((η₁ + η₂) * c_cmp * (1 - r ^ 2)) / γ_kill :=
      div_le_div_of_nonneg_right (by linarith) hγ_pos.le
    linarith
  have hcancel := one_sub_liftedEigenval_div_one_sub_sq hr1.ne (by linarith)
  have hpref1_nn : 0 ≤ (4 * (1 + 2 * ℓ) ^ 2 / c_cmp) * (1 / ((1 + r) * (2 + 1 / ℓ))) := by
    positivity
  have hterm1 :
      (4 * (1 + 2 * ℓ) ^ 2 / c_cmp) *
        ((1 / ((1 + r) * (2 + 1 / ℓ))) * avgSoftMassRatioOnSupport E B_supp χ f r) ≤
      4 * (1 + 2 * ℓ) ^ 2 * ((1 - ℓ) / γ_kill) * (η₁ + η₂) := by
    have hmul := mul_le_mul_of_nonneg_left hmass_avg hpref1_nn
    have halg :
        ((4 * (1 + 2 * ℓ) ^ 2 / c_cmp) * (1 / ((1 + r) * (2 + 1 / ℓ)))) *
          (((η₁ + η₂) * c_cmp * (1 - r ^ 2)) / γ_kill) =
        4 * (1 + 2 * ℓ) ^ 2 * ((1 - ℓ) / γ_kill) * (η₁ + η₂) := by
      have h1r : (1 + r) * (2 + 1 / ℓ) ≠ 0 := by positivity
      have hsub : 1 - ℓ = (1 - r ^ 2) / ((1 + r) * (2 + 1 / ℓ)) := by
        have hmul_c := congrArg (fun x => x * (1 - r ^ 2)) hcancel
        change 1 - liftedEigenval r = (1 - r ^ 2) / ((1 + r) * (2 + 1 / liftedEigenval r))
        have h1r' : (1 + r) * (2 + 1 / liftedEigenval r) ≠ 0 := h1r
        field_simp [h1mr2_pos.ne', h1r'] at hmul_c ⊢
        linarith
      rw [hsub]
      field_simp [hc_pos.ne', hγ_pos.ne', h1r]
    linarith
  linarith

end ScaleComparisonAndKilledLink

-- ============================================================================
-- Section 4: Exterior Measurability & Directional Asymmetry Guardrail
-- ============================================================================

section DirectionalAsymmetryGuardrail

/-- Forward directional gradient squared `Γ_S(χ)(p) = (1/2) * (S(χ²)(p) - 2 χ(p) S(χ)(p) + χ(p)²)`. -/
def dirGradFwd (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : BoundedMeasurableObs Cfg3) : BoundedMeasurableObs Cfg3 :=
  (1 / 2 : ℝ) • (pathShiftFwd E (χ * χ) - (2 : ℝ) • (χ * pathShiftFwd E χ) + χ * χ)

/-- Backward directional gradient squared `Γ_{S*}(χ)(p) = (1/2) * (S*(χ²)(p) - 2 χ(p) S*(χ)(p) + χ(p)²)`. -/
def dirGradBwd (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : BoundedMeasurableObs Cfg3) : BoundedMeasurableObs Cfg3 :=
  (1 / 2 : ℝ) • (pathShiftBwd E (χ * χ) - (2 : ℝ) • (χ * pathShiftBwd E χ) + χ * χ)

lemma dirGradFwd_apply (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    dirGradFwd E χ p =
      (1 / 2 : ℝ) * (pathShiftFwd E (χ * χ) p - 2 * χ p * pathShiftFwd E χ p + (χ p) ^ 2) := by
  change (1 / 2 : ℝ) * (pathShiftFwd E (χ * χ) p - 2 * (χ p * pathShiftFwd E χ p) + χ p * χ p) = _
  ring

lemma dirGradBwd_apply (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    dirGradBwd E χ p =
      (1 / 2 : ℝ) * (pathShiftBwd E (χ * χ) p - 2 * χ p * pathShiftBwd E χ p + (χ p) ^ 2) := by
  change (1 / 2 : ℝ) * (pathShiftBwd E (χ * χ) p - 2 * (χ p * pathShiftBwd E χ p) + χ p * χ p) = _
  ring

theorem dirGradFwd_eq_integral (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    dirGradFwd E χ p =
      (1 / 2 : ℝ) * ∫ V, (χ ((p.1.2, p.2), V) - χ p) ^ 2 ∂(doobKernelK E p.2) := by
  rw [dirGradFwd_apply, integral_fwd_sub_sq]

theorem dirGradBwd_eq_integral (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    dirGradBwd E χ p =
      (1 / 2 : ℝ) * ∫ W, (χ ((W, p.1.1), p.1.2) - χ p) ^ 2 ∂(doobKernelK E p.1.1) := by
  rw [dirGradBwd_apply, integral_bwd_sub_sq]

theorem dirGradFwd_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    0 ≤ dirGradFwd E χ p := by
  rw [dirGradFwd_eq_integral]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)

theorem dirGradBwd_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    0 ≤ dirGradBwd E χ p := by
  rw [dirGradBwd_eq_integral]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)

/-- **Exact Directional Decomposition of `carreDuChampK`:**
    `carreDuChampK E χ p = (1 / 2) * (dirGradFwd E χ p + dirGradBwd E χ p)`. -/
theorem carreDuChampK_eq_half_dirGradFwd_add_dirGradBwd
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    carreDuChampK E χ p = (1 / 2 : ℝ) * (dirGradFwd E χ p + dirGradBwd E χ p) := by
  rw [carreDuChampK_apply, dirGradFwd_apply, dirGradBwd_apply,
    pathShiftSym_apply, pathShiftSym_apply]
  ring

/-- Middle-slice evaluation of `dirGradFwd` and `dirGradBwd`. -/
lemma dirGradFwd_liftMid (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ₀ : BoundedMeasurableObs Cfg) (Um U0 Up : Cfg) :
    dirGradFwd E (liftMid χ₀) ((Um, U0), Up) = (1 / 2 : ℝ) * (χ₀ Up - χ₀ U0) ^ 2 := by
  rw [dirGradFwd_eq_integral]
  change (1 / 2 : ℝ) * ∫ _V, (χ₀ Up - χ₀ U0) ^ 2 ∂(doobKernelK E Up) = _
  rw [integral_const, probReal_univ, one_smul]

lemma dirGradBwd_liftMid (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ₀ : BoundedMeasurableObs Cfg) (Um U0 Up : Cfg) :
    dirGradBwd E (liftMid χ₀) ((Um, U0), Up) = (1 / 2 : ℝ) * (χ₀ Um - χ₀ U0) ^ 2 := by
  rw [dirGradBwd_eq_integral]
  change (1 / 2 : ℝ) * ∫ _W, (χ₀ Um - χ₀ U0) ^ 2 ∂(doobKernelK E Um) = _
  rw [integral_const, probReal_univ, one_smul]

lemma liftMid_revSymm (χ₀ : BoundedMeasurableObs Cfg) (p : Cfg3) :
    liftMid χ₀ (revTriple p) = liftMid χ₀ p := rfl

/-- Exact time-reversal intertwining between `pathShiftFwd` and `pathShiftBwd`:
    `pathShiftFwd E (revTripleObs G) p = pathShiftBwd E G (revTriple p)`. -/
theorem pathShiftFwd_revTripleObs (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    pathShiftFwd E (revTripleObs G) p = pathShiftBwd E G (revTriple p) := by
  rcases p with ⟨⟨Um, U0⟩, Up⟩
  rw [pathShiftFwd_eq_integral_doobKernelK, pathShiftBwd_eq_integral_doobKernelK]
  rfl

/-- Time-reversal intertwining of `dirGradFwd` and `dirGradBwd` for `revSymm` cutoffs. -/
theorem dirGradFwd_revTriple_of_revSymm (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : BoundedMeasurableObs Cfg3) (hχ_rev : ∀ p, χ (revTriple p) = χ p) (p : Cfg3) :
    dirGradFwd E χ (revTriple p) = dirGradBwd E χ p := by
  have hrev_eq : revTripleObs χ = χ := by ext q; exact hχ_rev q
  have hrev_sq : revTripleObs (χ * χ) = χ * χ := by
    ext q; change χ (revTriple q) * χ (revTriple q) = χ q * χ q; rw [hχ_rev q]
  rw [dirGradFwd_apply, dirGradBwd_apply, hχ_rev p]
  have h1 := pathShiftFwd_revTripleObs E χ (revTriple p)
  have h2 := pathShiftFwd_revTripleObs E (χ * χ) (revTriple p)
  rw [hrev_eq, revTriple_involutive] at h1
  rw [hrev_sq, revTriple_involutive] at h2
  rw [h1, h2]

/-- **Exact Symmetry of Forward and Backward Integrated Weighted Gradients for `revSymm` Cutoffs:**
    Whenever both `F` and `χ` are time-reversal symmetric (e.g., `F = liftedEigenObs f r` and
    `χ = liftMid χ₀`, `collarRampObs`, or `centeredCollarRampObs`),
    `∫ F² * dirGradFwd E χ dμ₃ = ∫ F² * dirGradBwd E χ dμ₃ = ∫ F² * carreDuChampK E χ dμ₃`. -/
theorem integral_sq_mul_dirGradFwd_eq_dirGradBwd_of_revSymm
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ F : BoundedMeasurableObs Cfg3)
    (hχ_rev : ∀ p, χ (revTriple p) = χ p)
    (hF_rev : ∀ p, F (revTriple p) = F p) :
    (∫ p, (F p) ^ 2 * dirGradFwd E χ p ∂(threeSliceLaw E) =
      ∫ p, (F p) ^ 2 * dirGradBwd E χ p ∂(threeSliceLaw E)) ∧
    (∫ p, (F p) ^ 2 * dirGradFwd E χ p ∂(threeSliceLaw E) =
      ∫ p, (F p) ^ 2 * carreDuChampK E χ p ∂(threeSliceLaw E)) := by
  let G : BoundedMeasurableObs Cfg3 := (F * F) * dirGradFwd E χ
  have hrev := integral_revTriple E G
  have hL : ∫ p, revTripleObs G p ∂(threeSliceLaw E) =
      ∫ p, (F p) ^ 2 * dirGradBwd E χ p ∂(threeSliceLaw E) := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change (F (revTriple p) * F (revTriple p)) * dirGradFwd E χ (revTriple p) = _
    rw [hF_rev p, dirGradFwd_revTriple_of_revSymm E χ hχ_rev p]
    ring
  have hR : ∫ p, G p ∂(threeSliceLaw E) =
      ∫ p, (F p) ^ 2 * dirGradFwd E χ p ∂(threeSliceLaw E) := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change (F p * F p) * dirGradFwd E χ p = _; ring
  have heq : ∫ p, (F p) ^ 2 * dirGradFwd E χ p ∂(threeSliceLaw E) =
      ∫ p, (F p) ^ 2 * dirGradBwd E χ p ∂(threeSliceLaw E) := by
    linarith
  refine ⟨heq, ?_⟩
  have hcarre : ∫ p, (F p) ^ 2 * carreDuChampK E χ p ∂(threeSliceLaw E) =
      (1 / 2 : ℝ) *
        ((∫ p, (F p) ^ 2 * dirGradFwd E χ p ∂(threeSliceLaw E)) +
          ∫ p, (F p) ^ 2 * dirGradBwd E χ p ∂(threeSliceLaw E)) := by
    have hrew : (fun p => (F p) ^ 2 * carreDuChampK E χ p) =
        fun p => (1 / 2 : ℝ) * (((F * F) * dirGradFwd E χ) p + ((F * F) * dirGradBwd E χ) p) := by
      funext p
      rw [carreDuChampK_eq_half_dirGradFwd_add_dirGradBwd]
      change (F p) ^ 2 * _ = (1 / 2 : ℝ) * ((F p * F p) * _ + (F p * F p) * _)
      ring
    rw [hrew, integral_const_mul,
      integral_add (((F * F) * dirGradFwd E χ).integrable _)
        (((F * F) * dirGradBwd E χ).integrable _)]
    have h1 : ∫ p, ((F * F) * dirGradFwd E χ) p ∂(threeSliceLaw E) =
        ∫ p, (F p) ^ 2 * dirGradFwd E χ p ∂(threeSliceLaw E) :=
      integral_congr_ae (Eventually.of_forall fun p => by change (F p * F p) * _ = _; ring)
    have h2 : ∫ p, ((F * F) * dirGradBwd E χ) p ∂(threeSliceLaw E) =
        ∫ p, (F p) ^ 2 * dirGradBwd E χ p ∂(threeSliceLaw E) :=
      integral_congr_ae (Eventually.of_forall fun p => by change (F p * F p) * _ = _; ring)
    rw [h1, h2]
  linarith

/-- Concrete specialization to `collarRampObs P_ext ε₁ ε₂` and `liftedEigenObs f r`
    (equally valid for `centeredCollarRampObs`): zero directional asymmetry. -/
theorem integral_sq_mul_dirGrad_collarRampObs_eq
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ)
    (f : BoundedMeasurableObs Cfg) (r : ℝ) :
    (∫ p, (liftedEigenObs f r p) ^ 2 * dirGradFwd E (collarRampObs P_ext ε₁ ε₂) p ∂(threeSliceLaw E) =
      ∫ p, (liftedEigenObs f r p) ^ 2 * dirGradBwd E (collarRampObs P_ext ε₁ ε₂) p ∂(threeSliceLaw E)) ∧
    (∫ p, (liftedEigenObs f r p) ^ 2 * dirGradFwd E (collarRampObs P_ext ε₁ ε₂) p ∂(threeSliceLaw E) =
      ∫ p, (liftedEigenObs f r p) ^ 2 * carreDuChampK E (collarRampObs P_ext ε₁ ε₂) p ∂(threeSliceLaw E)) :=
  integral_sq_mul_dirGradFwd_eq_dirGradBwd_of_revSymm E (collarRampObs P_ext ε₁ ε₂)
    (liftedEigenObs f r) (collarRampObs_revSymm P_ext ε₁ ε₂) (liftedEigenObs_revSymm f r)

/-- **General (Potentially Asymmetric / Non-`revSymm`) Exterior-Measurable Soft-Cutoff IMS Bound:**
    When `χ` is `exteriorSigma L B m s`-measurable WITHOUT assuming time-reversal symmetry `revSymm`
    (for instance, a directional cutoff depending differently on `(Um, U0)` and `(U0, Up)`), the
    proof uses the general factor-8 bound from
    `exteriorCondVar_le_eight_dirichletK`, and the IMS gradient splits into the average of the
    forward (`dirGradFwd`) and backward (`dirGradBwd`) weighted directional gradients. -/
theorem badCondVar_le_eight_ims_of_softCutoff_general
    (E : PrincipalEigenpair (spatialTorus3D L) β) (s : ShiftClass)
    (B_inner B_supp : Set Cfg3) (hB_inner : MeasurableSet B_inner) (hB_supp : MeasurableSet B_supp)
    (χ : BoundedMeasurableObs Cfg3)
    (hχ_meas : Measurable[exteriorSigma L B m s] (fun p => χ p))
    (hχ_ge : ∀ p ∈ B_inner, 1 ≤ |χ p|)
    (hχ_supp : ∀ p, p ∉ B_supp → χ p = 0)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hf : ∀ U, doobMarkovOp E f U = r * f U) :
    ∫ p in B_inner, Var[(fun q => liftedEigenObs f r q); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E) ≤
      8 * ((1 - liftedEigenval r) *
          (∫ p in B_supp, (χ p * liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E)) +
        (1 / 2 : ℝ) *
          ((∫ p, (liftedEigenObs f r p) ^ 2 * dirGradFwd E χ p ∂(threeSliceLaw E)) +
            ∫ p, (liftedEigenObs f r p) ^ 2 * dirGradBwd E χ p ∂(threeSliceLaw E))) := by
  let F := liftedEigenObs f r
  have hstep1 := setIntegral_condVar_le_integral_condVar_mul_of_softCutoff (μ := threeSliceLaw E)
    (exteriorSigma_le L B m s) hB_inner χ F hχ_meas hχ_ge
  have hstep2 := exteriorCondVar_le_eight_dirichletK (B := B) (m := m) E s (χ * F)
  have hstep3 := dirichletK_mul_eigenObs_le_carreDuChamp E χ F
    (liftedEigenval r) (pathShiftSym_liftedEigenObs E f r hf)
  rw [integral_mul_sq_eq_setIntegral_support (threeSliceLaw E) hB_supp χ F hχ_supp] at hstep3
  have hcarre : ∫ p, (F p) ^ 2 * carreDuChampK E χ p ∂(threeSliceLaw E) =
      (1 / 2 : ℝ) *
        ((∫ p, (F p) ^ 2 * dirGradFwd E χ p ∂(threeSliceLaw E)) +
          ∫ p, (F p) ^ 2 * dirGradBwd E χ p ∂(threeSliceLaw E)) := by
    have hrew : (fun p => (F p) ^ 2 * carreDuChampK E χ p) =
        fun p => (1 / 2 : ℝ) * (((F * F) * dirGradFwd E χ) p + ((F * F) * dirGradBwd E χ) p) := by
      funext p
      rw [carreDuChampK_eq_half_dirGradFwd_add_dirGradBwd]
      change (F p) ^ 2 * _ = (1 / 2 : ℝ) * ((F p * F p) * _ + (F p * F p) * _)
      ring
    rw [hrew, integral_const_mul,
      integral_add (((F * F) * dirGradFwd E χ).integrable _)
        (((F * F) * dirGradBwd E χ).integrable _)]
    have h1 : ∫ p, ((F * F) * dirGradFwd E χ) p ∂(threeSliceLaw E) =
        ∫ p, (F p) ^ 2 * dirGradFwd E χ p ∂(threeSliceLaw E) :=
      integral_congr_ae (Eventually.of_forall fun p => by change (F p * F p) * _ = _; ring)
    have h2 : ∫ p, ((F * F) * dirGradBwd E χ) p ∂(threeSliceLaw E) =
        ∫ p, (F p) ^ 2 * dirGradBwd E χ p ∂(threeSliceLaw E) :=
      integral_congr_ae (Eventually.of_forall fun p => by change (F p * F p) * _ = _; ring)
    rw [h1, h2]
  linarith

end DirectionalAsymmetryGuardrail

end

end MathIR.YM.SU2ThreeSliceWeightedIMSGradient

#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.integral_twoSliceLaw_swap
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.doobSqGrad_eq_integral
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.oneStepWeightedGrad_eq_doobSqGrad
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.integral_twoSliceLaw_snd_sq_grad_eq
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.twoStepWeightedGrad_eq_doobMarkovOp_mul_doobSqGrad
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.integral_threeSliceLaw_rev_twoStep_eq
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.integral_sq_mul_carreDuChampK_liftMid_le
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.integral_sq_mul_carreDuChampK_liftMid_le_groundState
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.collarRampSliceObs_sub_sq_eq_zero_of_notMem_transition
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.collarRampSliceObs_sub_sq_le_small_add_large
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.abs_maxPlaqDefect_sub_le_max_plaqDefect_sub
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.largeJumpPair_indicator_le_sum_plaq
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.oneStepWeightedGrad_collarRamp_le_split
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.twoStepWeightedGrad_collarRamp_le_split
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.oneStepLargeCrossingMass_le_sum_plaq
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.twoStepLargeCrossingMass_le_sum_plaq
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.integral_sq_mul_carreDuChampK_collarRampObs_le
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.integral_sq_mul_carreDuChampK_centeredCollarRampObs_le
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.integral_sq_mul_carreDuChampK_collarRampObs_le_of_local_estimates
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.avgCarreDuChampRatio_collarRamp_le
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.rel_badExteriorCondVar_le_of_weighted_collarRamp
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.rel_badExteriorCondVar_le_of_weighted_collarRamp_estimates
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.killedLambdaK_collarRamp_mass_bound_of_weighted_split
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.killedLambdaK_collarRamp_mass_bound_of_local_estimates
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.rel_badExteriorCondVar_le_of_killed_and_local_estimates
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.carreDuChampK_eq_half_dirGradFwd_add_dirGradBwd
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.pathShiftFwd_revTripleObs
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.dirGradFwd_revTriple_of_revSymm
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.integral_sq_mul_dirGradFwd_eq_dirGradBwd_of_revSymm
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.integral_sq_mul_dirGrad_collarRampObs_eq
#print axioms MathIR.YM.SU2ThreeSliceWeightedIMSGradient.badCondVar_le_eight_ims_of_softCutoff_general
