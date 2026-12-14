/-
  MathIR/YM/SU2ThreeSlicePathShiftKilledBridge.lean
  -------------------------------------------------
  P0 (2026-12-02): Symmetrized Wilson Triple Path-Shift Operator `K = (S + S*)/2`,
  Lifted Eigenfunction `F` with Exact Conditional-Variance Scaling, Exact Localization
  Identity, Killed Variational Eigenvalue `killedLambdaK`, and Middle-Slice Pullback
  Guardrails (`seq 3825` / `seq 3827`, `leanprover/lean4:v4.32.0`, targeted Mathlib imports
  only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero warnings,
  standard axioms `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED on actual `sliceHaar (spatialTorus3D L)`,
  `VacuumThreeSliceLawWitness.threeSliceLaw E`, `CanonicalTransferOperatorVacuum.groundStateMeasure E`,
  `doobMarkovOp E`, and `SU2ThreeSliceBadExteriorVariance.exteriorSigma L B m s`):

  1. **Section 1 — Actual Symmetrized Wilson Triple Shift Operator `K = (S + S*)/2` & Marginal Energy Identity:**
     - `pathShiftFwd E G` (`S G`), `pathShiftBwd E G` (`S* G`), and `pathShiftSym E G` (`K G`)
       as `BoundedMeasurableObs (ThreeSliceConfig (spatialTorus3D L))`, with exact equivalence
       to integration against `doobKernelK E`.
     - Markov/order/linearity properties: `pathShiftFwd_one`, `pathShiftBwd_one`,
       `pathShiftSym_one`, `pathShiftSym_add`, `pathShiftSym_smul`, `pathShiftSym_nonneg`.
     - **`l2Inner_pathShiftFwd_eq_pathShiftBwd`**: exact adjointness on `threeSliceLaw E`,
       `∫ p, F p * pathShiftFwd E G p ∂(threeSliceLaw E) = ∫ p, pathShiftBwd E F p * G p ∂(threeSliceLaw E)`.
     - **`pathShiftSym_selfAdjoint`** and **`integral_pathShiftSym`** (stationarity).
     - `dirichletK E G := ∫ p, G p * (G p - pathShiftSym E G p) ∂(threeSliceLaw E)` with
       `dirichletK_nonneg`.
     - **Exact marginal energy identity (`dirichletK_liftMid_eq`)**:
       for `liftMid f ((Um, U0), Up) := f U0`,
       `pathShiftSym_liftMid : pathShiftSym E (liftMid f) ((Um, U0), Up) = (1 / 2) * (f Um + f Up)` and
       `dirichletK E (liftMid f) = l2Inner (groundStateMeasure E) f f - l2Inner (groundStateMeasure E) f (doobMarkovOp E f)`.

  2. **Section 2 — Lifted Eigenfunction `F`, Eigenvalue `ℓ`, and Exact Conditional-Variance Scaling (`seq 3825`):**
     - `liftedEigenval r := (r + Real.sqrt (r ^ 2 + 8)) / 4`, with `liftedEigenval_pos`,
       `one_add_two_liftedEigenval_pos`, `liftedEigenval_quad : 2 * ℓ^2 - r * ℓ - 1 = 0`, and
       `one_sub_liftedEigenval_eq : 1 - ℓ = (1 - r) / (2 + 1 / ℓ)`.
     - `liftedEigenObs f r ((Um, U0), Up) := (f U0 + ℓ * (f Um + f Up)) / (1 + 2 * ℓ)`.
     - **`pathShiftSym_liftedEigenObs`**: if `∀ U, doobMarkovOp E f U = r * f U`, then
       `∀ p, pathShiftSym E (liftedEigenObs f r) p = liftedEigenval r * liftedEigenObs f r p`.
     - **`condVar_liftedEigenObs_ae`**: for every shift class `s`,
       `Var[liftedEigenObs f r; threeSliceLaw E | exteriorSigma L B m s] =ᵐ[threeSliceLaw E]
         fun p => (1 / (1 + 2 * liftedEigenval r) ^ 2) * Var[f ∘ Y0; threeSliceLaw E | exteriorSigma L B m s] p`.
     - **`badAndTotalCondVar_liftedEigenObs_ratio_eq`**: both bad-exterior and total exterior
       conditional-variance integrals scale by `(1 / (1 + 2 * ℓ)^2)`, preserving the ratio identically.

  3. **Section 3 — Exact Localization Identity, Killed Variational Infimum, & Indicator Upper Test (`seq 3825` & `seq 3827`):**
     - `restrictObs B hB G` (`1_B · G`) and `indThreeSliceObs B hB` (`1_B`).
     - **`dirichletK_restrict_eigenObs`** and **`dirichletK_restrict_liftedEigenObs`**:
       `dirichletK E (restrictObs B hB F) = (1 - ℓ) * (∫ p in B, (F p)^2 ∂μ) + ∫ p in B, F p * pathShiftSym E (restrictObs Bᶜ hB.compl F) p ∂μ`.
     - `killedLambdaK E B`, with `killedLambdaK_nonneg`, `killedLambdaK_le_rayleigh`, and
       `killedLambdaK_le_indicator`.
     - **Exact `β = 0` check (`dirichletK_indicator_beta_zero`)**: at `β = 0`, for any middle-slice
       pullback `B = Y0 ⁻¹' B_slice`, `dirichletK E (indThreeSliceObs B hB) = μL.real B_slice * (1 - μL.real B_slice)`
       and (when `0 < μL.real B_slice`) `killedLambdaK E B ≤ 1 - μL.real B_slice`.

  4. **Section 4 — Guardrails on Middle-Slice Pullbacks `B = Y0 ⁻¹' B_slice` (`seq 3827`):**
     - **`pathShiftSym_ind_middleSlice`**:
       `pathShiftSym E (indThreeSliceObs (Y0 ⁻¹' B_slice) hB) ((Um, U0), Up) = (1 / 2) * (B_slice.indicator 1 Um + B_slice.indicator 1 Up)`.
     - **`worstCase_offDiag_prob_eq_one`**: whenever `B_slice.Nonempty` and `B_sliceᶜ.Nonempty`,
       there exist `p ∈ B` with `pathShiftSym E (indThreeSliceObs Bᶜ _) p = 1` and `q ∈ Bᶜ` with
       `pathShiftSym E (indThreeSliceObs B _) q = 1` (both worst-case off-diagonal probabilities of `K` equal `1`).
     - **`dirichletK_ind_middleSlice_eq_and_le`**: exact one-step Dirichlet identity (general `β : ℝ`),
       `dirichletK E (indThreeSliceObs B hB) ≤ (groundStateMeasure E).real B_sliceᶜ`, and (when
       `0 < (groundStateMeasure E).real B_slice`)
       `killedLambdaK E B ≤ (groundStateMeasure E).real B_sliceᶜ / (groundStateMeasure E).real B_slice`.

  classification: derived_lemma (frozen `seq 3825` / `seq 3827` killed-chain path-shift operator
    interface, lifted eigenfunction scaling, exact localization identity, killed variational
    infimum, `β = 0` check, and middle-slice pullback guardrails).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Formalizes the exact frozen `seq 3825` / `seq 3827` killed-chain interface and guardrails;
    bounding the boundary term `⟨1_B F, K(1_{Bᶜ} F)⟩` and comparing to `TotalExteriorVar`
    remain separate downstream steps.
  - Does NOT prove a uniform weak-coupling lower bound on `killedLambdaK E B` or a cutoff-uniform
    spectral gap for 4D Yang–Mills (`scope: "exploratory_research"`).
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
import MathIR.YM.SU2WilsonExteriorLowerComparatorBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2VacuumOverlappingBlockComparison
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2WilsonBadExteriorEscape

namespace MathIR.YM.SU2ThreeSlicePathShiftKilledBridge

noncomputable section

variable {L B m : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)
local notation "Cfg3" => ThreeSliceConfig (spatialTorus3D L)

private lemma integral_indicator_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Set Ω) (hS : MeasurableSet S) :
    ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real S := by
  rw [integral_indicator hS, integral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply_univ, ← measureReal_def]

-- ============================================================================
-- Section 1: Actual Symmetrized Wilson Triple Shift Operator K = (S + S*)/2
--            & Marginal Energy Identity
-- ============================================================================

section PathShiftOperator

/-- The Doob transition kernel `doobKernelK E U` is a probability measure for every `U`. -/
instance isProbabilityMeasure_doobKernelK (E : PrincipalEigenpair (spatialTorus3D L) β) (U : Cfg) :
    IsProbabilityMeasure (doobKernelK E U) := by
  have h1 := integral_doobKernelK E (1 : BoundedMeasurableObs Cfg) U
  rw [doobMarkovOp_one] at h1
  have hL : ∫ V, (1 : BoundedMeasurableObs Cfg) V ∂(doobKernelK E U) =
      (doobKernelK E U).real Set.univ := by
    change ∫ _, (1 : ℝ) ∂(doobKernelK E U) = _
    rw [integral_const, smul_eq_mul, mul_one]
  rw [hL, measureReal_def] at h1
  change (doobKernelK E U Set.univ).toReal = 1 at h1
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h1⟩

/-- Exact reduction of `∫ V, (r₀)⁻¹ (ψ₀ U)⁻¹ K(U, V) ψ₀(V) g(V) ∂μL` to `∫ V, g(V) ∂(doobKernelK E U)`. -/
lemma integral_wilsonDoobWeight_eq_doobKernelK (E : PrincipalEigenpair (spatialTorus3D L) β)
    (U : Cfg) (g : BoundedMeasurableObs Cfg) :
    ∫ V, (E.r0)⁻¹ * (E.ψ0 U)⁻¹ * wilsonTransferKernel (spatialTorus3D L) β U V *
        E.ψ0 V * g V ∂μL =
      ∫ V, g V ∂(doobKernelK E U) := by
  rw [integral_doobKernelK, doobMarkovOp_apply]
  change _ = (E.r0 * E.ψ0 U)⁻¹ *
    ∫ V, wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 V * g V) ∂μL
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  rw [mul_inv]
  ring

/-- Slice a `BoundedMeasurableObs Cfg3` at fixed `(U0, Up)` in the last slot. -/
def sliceFwdObs (G : BoundedMeasurableObs Cfg3) (U0 Up : Cfg) : BoundedMeasurableObs Cfg where
  toFun V := G ((U0, Up), V)
  measurable' := G.measurable'.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
  bounded' := by
    rcases G.bounded' with ⟨M, hM⟩
    exact ⟨M, fun V => hM ((U0, Up), V)⟩

/-- Slice a `BoundedMeasurableObs Cfg3` at fixed `(Um, U0)` in the first slot. -/
def sliceBwdObs (G : BoundedMeasurableObs Cfg3) (Um U0 : Cfg) : BoundedMeasurableObs Cfg where
  toFun W := G ((W, Um), U0)
  measurable' := G.measurable'.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  bounded' := by
    rcases G.bounded' with ⟨M, hM⟩
    exact ⟨M, fun W => hM ((W, Um), U0)⟩

/-- Forward path-shift operator `S G` on `ThreeSliceConfig (spatialTorus3D L)`. -/
def pathShiftFwd (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : BoundedMeasurableObs Cfg3) : BoundedMeasurableObs Cfg3 where
  toFun p :=
    ∫ V, (E.r0)⁻¹ * (E.ψ0 p.2)⁻¹ * wilsonTransferKernel (spatialTorus3D L) β p.2 V *
      E.ψ0 V * G ((p.1.2, p.2), V) ∂μL
  measurable' := by
    have hjoint : Measurable (fun q : Cfg3 × Cfg =>
        (E.r0)⁻¹ * (E.ψ0 q.1.2)⁻¹ * wilsonTransferKernel (spatialTorus3D L) β q.1.2 q.2 *
          E.ψ0 q.2 * G ((q.1.1.2, q.1.2), q.2)) := by
      have h1 : Measurable (fun q : Cfg3 × Cfg => (E.ψ0 q.1.2)⁻¹) :=
        (E.ψ0.measurable'.comp (measurable_snd.comp measurable_fst)).inv
      have h2 : Measurable (fun q : Cfg3 × Cfg =>
          wilsonTransferKernel (spatialTorus3D L) β q.1.2 q.2) := by
        change Measurable (Function.uncurry (wilsonTransferKernel (spatialTorus3D L) β) ∘
          fun q : Cfg3 × Cfg => (q.1.2, q.2))
        exact (measurable_wilsonTransferKernel (spatialTorus3D L) β).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have h3 : Measurable (fun q : Cfg3 × Cfg => E.ψ0 q.2) :=
        E.ψ0.measurable'.comp measurable_snd
      have h4 : Measurable (fun q : Cfg3 × Cfg => G ((q.1.1.2, q.1.2), q.2)) :=
        G.measurable'.comp
          ((((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk
            (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      exact (((measurable_const.mul h1).mul h2).mul h3).mul h4
    exact hjoint.stronglyMeasurable.integral_prod_right.measurable
  bounded' := by
    rcases G.nonneg_bound with ⟨M, _, hM⟩
    refine ⟨M, fun p => ?_⟩
    have heq := integral_wilsonDoobWeight_eq_doobKernelK E p.2 (sliceFwdObs G p.1.2 p.2)
    change |∫ V, (E.r0)⁻¹ * (E.ψ0 p.2)⁻¹ * wilsonTransferKernel (spatialTorus3D L) β p.2 V *
      E.ψ0 V * (sliceFwdObs G p.1.2 p.2) V ∂μL| ≤ M
    rw [heq]
    calc
      |∫ V, sliceFwdObs G p.1.2 p.2 V ∂(doobKernelK E p.2)|
          ≤ ∫ V, |sliceFwdObs G p.1.2 p.2 V| ∂(doobKernelK E p.2) := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun V => sliceFwdObs G p.1.2 p.2 V)
      _ ≤ ∫ _V, M ∂(doobKernelK E p.2) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const M) (Eventually.of_forall fun V => hM ((p.1.2, p.2), V))
      _ = M := by rw [integral_const, probReal_univ, one_smul]

/-- Backward path-shift operator `S* G` on `ThreeSliceConfig (spatialTorus3D L)`. -/
def pathShiftBwd (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : BoundedMeasurableObs Cfg3) : BoundedMeasurableObs Cfg3 where
  toFun p :=
    ∫ W, (E.r0)⁻¹ * (E.ψ0 p.1.1)⁻¹ * wilsonTransferKernel (spatialTorus3D L) β p.1.1 W *
      E.ψ0 W * G ((W, p.1.1), p.1.2) ∂μL
  measurable' := by
    have hjoint : Measurable (fun q : Cfg3 × Cfg =>
        (E.r0)⁻¹ * (E.ψ0 q.1.1.1)⁻¹ * wilsonTransferKernel (spatialTorus3D L) β q.1.1.1 q.2 *
          E.ψ0 q.2 * G ((q.2, q.1.1.1), q.1.1.2)) := by
      have h1 : Measurable (fun q : Cfg3 × Cfg => (E.ψ0 q.1.1.1)⁻¹) :=
        (E.ψ0.measurable'.comp ((measurable_fst.comp measurable_fst).comp measurable_fst)).inv
      have h2 : Measurable (fun q : Cfg3 × Cfg =>
          wilsonTransferKernel (spatialTorus3D L) β q.1.1.1 q.2) := by
        change Measurable (Function.uncurry (wilsonTransferKernel (spatialTorus3D L) β) ∘
          fun q : Cfg3 × Cfg => (q.1.1.1, q.2))
        exact (measurable_wilsonTransferKernel (spatialTorus3D L) β).comp
          (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd)
      have h3 : Measurable (fun q : Cfg3 × Cfg => E.ψ0 q.2) :=
        E.ψ0.measurable'.comp measurable_snd
      have h4 : Measurable (fun q : Cfg3 × Cfg => G ((q.2, q.1.1.1), q.1.1.2)) :=
        G.measurable'.comp
          ((measurable_snd.prodMk ((measurable_fst.comp measurable_fst).comp measurable_fst)).prodMk
            ((measurable_snd.comp measurable_fst).comp measurable_fst))
      exact (((measurable_const.mul h1).mul h2).mul h3).mul h4
    exact hjoint.stronglyMeasurable.integral_prod_right.measurable
  bounded' := by
    rcases G.nonneg_bound with ⟨M, _, hM⟩
    refine ⟨M, fun p => ?_⟩
    have heq := integral_wilsonDoobWeight_eq_doobKernelK E p.1.1 (sliceBwdObs G p.1.1 p.1.2)
    change |∫ W, (E.r0)⁻¹ * (E.ψ0 p.1.1)⁻¹ * wilsonTransferKernel (spatialTorus3D L) β p.1.1 W *
      E.ψ0 W * (sliceBwdObs G p.1.1 p.1.2) W ∂μL| ≤ M
    rw [heq]
    calc
      |∫ W, sliceBwdObs G p.1.1 p.1.2 W ∂(doobKernelK E p.1.1)|
          ≤ ∫ W, |sliceBwdObs G p.1.1 p.1.2 W| ∂(doobKernelK E p.1.1) := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun W => sliceBwdObs G p.1.1 p.1.2 W)
      _ ≤ ∫ _W, M ∂(doobKernelK E p.1.1) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const M) (Eventually.of_forall fun W => hM ((W, p.1.1), p.1.2))
      _ = M := by rw [integral_const, probReal_univ, one_smul]

/-- Symmetrized path-shift Markov operator `K = (S + S*) / 2` on `ThreeSliceConfig (spatialTorus3D L)`. -/
def pathShiftSym (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : BoundedMeasurableObs Cfg3) : BoundedMeasurableObs Cfg3 :=
  (1 / 2 : ℝ) • (pathShiftFwd E G + pathShiftBwd E G)

lemma pathShiftSym_apply (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    pathShiftSym E G p = (1 / 2 : ℝ) * (pathShiftFwd E G p + pathShiftBwd E G p) := rfl

/-- Exact representation of `pathShiftFwd E G` as integration against `doobKernelK E`. -/
lemma pathShiftFwd_eq_integral_doobKernelK (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    pathShiftFwd E G p = ∫ V, G ((p.1.2, p.2), V) ∂(doobKernelK E p.2) :=
  integral_wilsonDoobWeight_eq_doobKernelK E p.2 (sliceFwdObs G p.1.2 p.2)

/-- Exact representation of `pathShiftBwd E G` as integration against `doobKernelK E`. -/
lemma pathShiftBwd_eq_integral_doobKernelK (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    pathShiftBwd E G p = ∫ W, G ((W, p.1.1), p.1.2) ∂(doobKernelK E p.1.1) :=
  integral_wilsonDoobWeight_eq_doobKernelK E p.1.1 (sliceBwdObs G p.1.1 p.1.2)

lemma pathShiftFwd_eq_integral_groundState (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    pathShiftFwd E G p =
      ∫ V, doobKernel E p.2 V * G ((p.1.2, p.2), V) ∂(groundStateMeasure E) := by
  rw [pathShiftFwd_eq_integral_doobKernelK]
  have h := integral_doobKernelK E (sliceFwdObs G p.1.2 p.2) p.2
  rw [doobMarkovOp_eq_kernelOp] at h
  exact h

lemma pathShiftBwd_eq_integral_groundState (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    pathShiftBwd E G p =
      ∫ W, doobKernel E p.1.1 W * G ((W, p.1.1), p.1.2) ∂(groundStateMeasure E) := by
  rw [pathShiftBwd_eq_integral_doobKernelK]
  have h := integral_doobKernelK E (sliceBwdObs G p.1.1 p.1.2) p.1.1
  rw [doobMarkovOp_eq_kernelOp] at h
  exact h

theorem pathShiftFwd_one (E : PrincipalEigenpair (spatialTorus3D L) β) :
    pathShiftFwd E 1 = 1 := by
  ext p
  rw [pathShiftFwd_eq_integral_doobKernelK]
  change ∫ _, (1 : ℝ) ∂(doobKernelK E p.2) = 1
  rw [integral_const, probReal_univ, one_smul]

theorem pathShiftBwd_one (E : PrincipalEigenpair (spatialTorus3D L) β) :
    pathShiftBwd E 1 = 1 := by
  ext p
  rw [pathShiftBwd_eq_integral_doobKernelK]
  change ∫ _, (1 : ℝ) ∂(doobKernelK E p.1.1) = 1
  rw [integral_const, probReal_univ, one_smul]

theorem pathShiftSym_one (E : PrincipalEigenpair (spatialTorus3D L) β) :
    pathShiftSym E 1 = 1 := by
  ext p
  rw [pathShiftSym_apply, pathShiftFwd_one, pathShiftBwd_one]
  change (1 / 2 : ℝ) * (1 + 1) = 1
  ring

theorem pathShiftFwd_add (E : PrincipalEigenpair (spatialTorus3D L) β)
    (F G : BoundedMeasurableObs Cfg3) :
    pathShiftFwd E (F + G) = pathShiftFwd E F + pathShiftFwd E G := by
  ext p
  rw [pathShiftFwd_eq_integral_doobKernelK]
  change ∫ V, (sliceFwdObs F p.1.2 p.2 V + sliceFwdObs G p.1.2 p.2 V) ∂(doobKernelK E p.2) =
    pathShiftFwd E F p + pathShiftFwd E G p
  rw [integral_add ((sliceFwdObs F p.1.2 p.2).integrable _) ((sliceFwdObs G p.1.2 p.2).integrable _),
    pathShiftFwd_eq_integral_doobKernelK, pathShiftFwd_eq_integral_doobKernelK]
  rfl

theorem pathShiftBwd_add (E : PrincipalEigenpair (spatialTorus3D L) β)
    (F G : BoundedMeasurableObs Cfg3) :
    pathShiftBwd E (F + G) = pathShiftBwd E F + pathShiftBwd E G := by
  ext p
  rw [pathShiftBwd_eq_integral_doobKernelK]
  change ∫ W, (sliceBwdObs F p.1.1 p.1.2 W + sliceBwdObs G p.1.1 p.1.2 W) ∂(doobKernelK E p.1.1) =
    pathShiftBwd E F p + pathShiftBwd E G p
  rw [integral_add ((sliceBwdObs F p.1.1 p.1.2).integrable _) ((sliceBwdObs G p.1.1 p.1.2).integrable _),
    pathShiftBwd_eq_integral_doobKernelK, pathShiftBwd_eq_integral_doobKernelK]
  rfl

theorem pathShiftSym_add (E : PrincipalEigenpair (spatialTorus3D L) β)
    (F G : BoundedMeasurableObs Cfg3) :
    pathShiftSym E (F + G) = pathShiftSym E F + pathShiftSym E G := by
  ext p
  rw [pathShiftSym_apply, pathShiftFwd_add, pathShiftBwd_add]
  change (1 / 2 : ℝ) * ((pathShiftFwd E F p + pathShiftFwd E G p) +
      (pathShiftBwd E F p + pathShiftBwd E G p)) =
    pathShiftSym E F p + pathShiftSym E G p
  rw [pathShiftSym_apply, pathShiftSym_apply]
  ring

theorem pathShiftFwd_smul (E : PrincipalEigenpair (spatialTorus3D L) β)
    (c : ℝ) (G : BoundedMeasurableObs Cfg3) :
    pathShiftFwd E (c • G) = c • pathShiftFwd E G := by
  ext p
  rw [pathShiftFwd_eq_integral_doobKernelK]
  change ∫ V, c * G ((p.1.2, p.2), V) ∂(doobKernelK E p.2) = c * pathShiftFwd E G p
  rw [integral_const_mul, pathShiftFwd_eq_integral_doobKernelK]

theorem pathShiftBwd_smul (E : PrincipalEigenpair (spatialTorus3D L) β)
    (c : ℝ) (G : BoundedMeasurableObs Cfg3) :
    pathShiftBwd E (c • G) = c • pathShiftBwd E G := by
  ext p
  rw [pathShiftBwd_eq_integral_doobKernelK]
  change ∫ W, c * G ((W, p.1.1), p.1.2) ∂(doobKernelK E p.1.1) = c * pathShiftBwd E G p
  rw [integral_const_mul, pathShiftBwd_eq_integral_doobKernelK]

theorem pathShiftSym_smul (E : PrincipalEigenpair (spatialTorus3D L) β)
    (c : ℝ) (G : BoundedMeasurableObs Cfg3) :
    pathShiftSym E (c • G) = c • pathShiftSym E G := by
  ext p
  rw [pathShiftSym_apply, pathShiftFwd_smul, pathShiftBwd_smul]
  change (1 / 2 : ℝ) * (c * pathShiftFwd E G p + c * pathShiftBwd E G p) =
    c * pathShiftSym E G p
  rw [pathShiftSym_apply]
  ring

theorem pathShiftSym_sub (E : PrincipalEigenpair (spatialTorus3D L) β)
    (F G : BoundedMeasurableObs Cfg3) :
    pathShiftSym E (F - G) = pathShiftSym E F - pathShiftSym E G := by
  have hsub : F - G = F + (-1 : ℝ) • G := by
    ext p; change F p - G p = F p + (-1 : ℝ) * G p; ring
  rw [hsub, pathShiftSym_add, pathShiftSym_smul]
  ext p
  change pathShiftSym E F p + (-1 : ℝ) * pathShiftSym E G p =
    pathShiftSym E F p - pathShiftSym E G p
  ring

theorem pathShiftFwd_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    {G : BoundedMeasurableObs Cfg3} (hG : ∀ p, 0 ≤ G p) (p : Cfg3) :
    0 ≤ pathShiftFwd E G p := by
  rw [pathShiftFwd_eq_integral_doobKernelK]
  exact integral_nonneg fun V => hG ((p.1.2, p.2), V)

theorem pathShiftBwd_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    {G : BoundedMeasurableObs Cfg3} (hG : ∀ p, 0 ≤ G p) (p : Cfg3) :
    0 ≤ pathShiftBwd E G p := by
  rw [pathShiftBwd_eq_integral_doobKernelK]
  exact integral_nonneg fun W => hG ((W, p.1.1), p.1.2)

theorem pathShiftSym_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    {G : BoundedMeasurableObs Cfg3} (hG : ∀ p, 0 ≤ G p) (p : Cfg3) :
    0 ≤ pathShiftSym E G p := by
  rw [pathShiftSym_apply]
  exact mul_nonneg (by norm_num) (add_nonneg (pathShiftFwd_nonneg E hG p) (pathShiftBwd_nonneg E hG p))

/-- Expansion of `∫ p, H p ∂(threeSliceLaw E)` as a 3-fold iterated integral against
    `groundStateMeasure E` with explicit Doob densities. -/
lemma integral_threeSliceLaw_eq_iterated (E : PrincipalEigenpair (spatialTorus3D L) β)
    (H : BoundedMeasurableObs Cfg3) :
    ∫ p, H p ∂(threeSliceLaw E) =
      ∫ Um, ∫ U0, ∫ Up,
        doobKernel E Um U0 * doobKernel E U0 Up * H ((Um, U0), Up)
        ∂(groundStateMeasure E) ∂(groundStateMeasure E) ∂(groundStateMeasure E) := by
  unfold threeSliceLaw
  rw [Measure.integral_compProd (H.integrable _)]
  have h1 : ∀ q : Cfg × Cfg,
      ∫ Up, H (q, Up) ∂(doobKernelSnd E q) =
        ∫ Up, doobKernel E q.2 Up * H (q, Up) ∂(groundStateMeasure E) := by
    intro q
    rw [doobKernelSnd_apply]
    have hq := integral_doobKernelK E (sliceFwdObs H q.1 q.2) q.2
    rw [doobMarkovOp_eq_kernelOp] at hq
    exact hq
  simp_rw [h1]
  have hint_pair : Integrable
      (fun q : Cfg × Cfg => ∫ Up, doobKernel E q.2 Up * H (q, Up) ∂(groundStateMeasure E))
      ((groundStateMeasure E) ⊗ₘ (doobKernelK E)) := by
    rcases (doobKernelBM E).nonneg_bound with ⟨MK, hMK0, hMK⟩
    rcases H.nonneg_bound with ⟨MH, _, hMH⟩
    have hmeas : Measurable (fun q : Cfg × Cfg =>
        ∫ Up, doobKernel E q.2 Up * H (q, Up) ∂(groundStateMeasure E)) := by
      have hjoint : Measurable (fun r : (Cfg × Cfg) × Cfg =>
          doobKernel E r.1.2 r.2 * H (r.1, r.2)) :=
        ((doobKernelBM E).measurable'.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul H.measurable'
      exact hjoint.stronglyMeasurable.integral_prod_right.measurable
    refine Integrable.of_bound hmeas.aestronglyMeasurable (MK * MH) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs]
    calc
      |∫ Up, doobKernel E q.2 Up * H (q, Up) ∂(groundStateMeasure E)|
          ≤ ∫ Up, |doobKernel E q.2 Up * H (q, Up)| ∂(groundStateMeasure E) := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun Up => doobKernel E q.2 Up * H (q, Up))
      _ ≤ ∫ _Up, MK * MH ∂(groundStateMeasure E) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const _) (Eventually.of_forall fun Up => ?_)
            dsimp only
            rw [abs_mul]
            exact mul_le_mul (hMK q.2 Up) (hMH (q, Up)) (abs_nonneg _) hMK0
      _ = MK * MH := by rw [integral_const, probReal_univ, one_smul]
  rw [Measure.integral_compProd hint_pair]
  refine integral_congr_ae (Eventually.of_forall fun Um => ?_)
  let gObs : BoundedMeasurableObs Cfg :=
    { toFun := fun U0 => ∫ Up, doobKernel E U0 Up * H ((Um, U0), Up) ∂(groundStateMeasure E)
      measurable' := by
        have hjoint : Measurable (fun r : Cfg × Cfg =>
            doobKernel E r.1 r.2 * H ((Um, r.1), r.2)) :=
          (doobKernelBM E).measurable'.mul
            (H.measurable'.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
        exact hjoint.stronglyMeasurable.integral_prod_right.measurable
      bounded' := by
        rcases (doobKernelBM E).nonneg_bound with ⟨MK, hMK0, hMK⟩
        rcases H.nonneg_bound with ⟨MH, _, hMH⟩
        refine ⟨MK * MH, fun U0 => ?_⟩
        calc
          |∫ Up, doobKernel E U0 Up * H ((Um, U0), Up) ∂(groundStateMeasure E)|
              ≤ ∫ Up, |doobKernel E U0 Up * H ((Um, U0), Up)| ∂(groundStateMeasure E) := by
                simpa [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (fun Up => doobKernel E U0 Up * H ((Um, U0), Up))
          _ ≤ ∫ _Up, MK * MH ∂(groundStateMeasure E) := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                  (integrable_const _) (Eventually.of_forall fun Up => ?_)
                dsimp only
                rw [abs_mul]
                exact mul_le_mul (hMK U0 Up) (hMH ((Um, U0), Up)) (abs_nonneg _) hMK0
          _ = MK * MH := by rw [integral_const, probReal_univ, one_smul] }
  have h2 := integral_doobKernelK E gObs Um
  rw [doobMarkovOp_eq_kernelOp] at h2
  change ∫ U0, gObs U0 ∂(doobKernelK E Um) = _
  rw [h2]
  refine integral_congr_ae (Eventually.of_forall fun U0 => ?_)
  change doobKernel E Um U0 * (∫ Up, doobKernel E U0 Up * H ((Um, U0), Up) ∂(groundStateMeasure E)) =
    ∫ Up, doobKernel E Um U0 * doobKernel E U0 Up * H ((Um, U0), Up) ∂(groundStateMeasure E)
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun Up => by ring)

/-- Helper: integrability of a bounded measurable function on `Cfg × Cfg` under `π ⊗ π`. -/
private lemma integrable_prod_groundState_of_bound (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Φ : Cfg → Cfg → ℝ) (hmeas : Measurable (Function.uncurry Φ))
    {M : ℝ} (hbd : ∀ U V, |Φ U V| ≤ M) :
    Integrable (Function.uncurry Φ)
      ((groundStateMeasure E).prod (groundStateMeasure E)) :=
  Integrable.of_bound hmeas.aestronglyMeasurable M
    (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs, Function.uncurry] using hbd p.1 p.2)

/-- **Exact Adjointness on `threeSliceLaw E`:**
    `∫ p, F p * pathShiftFwd E G p ∂(threeSliceLaw E) = ∫ p, pathShiftBwd E F p * G p ∂(threeSliceLaw E)`. -/
theorem l2Inner_pathShiftFwd_eq_pathShiftBwd (E : PrincipalEigenpair (spatialTorus3D L) β)
    (F G : BoundedMeasurableObs Cfg3) :
    ∫ p, F p * pathShiftFwd E G p ∂(threeSliceLaw E) =
      ∫ p, pathShiftBwd E F p * G p ∂(threeSliceLaw E) := by
  let π := groundStateMeasure E
  rcases (doobKernelBM E).nonneg_bound with ⟨MK, hMK0, hMK⟩
  rcases F.nonneg_bound with ⟨MF, hMF0, hMF⟩
  rcases G.nonneg_bound with ⟨MG, _, hMG⟩
  let Φ : Cfg → Cfg → Cfg → Cfg → ℝ := fun Um U0 Up V =>
    doobKernel E Um U0 * doobKernel E U0 Up * doobKernel E Up V *
      F ((Um, U0), Up) * G ((U0, Up), V)
  have hΦ_bd : ∀ Um U0 Up V, |Φ Um U0 Up V| ≤ MK ^ 3 * MF * MG := by
    intro Um U0 Up V
    simp only [Φ, abs_mul]
    have h1 := hMK Um U0
    have h2 := hMK U0 Up
    have h3 := hMK Up V
    have h4 := hMF ((Um, U0), Up)
    have h5 := hMG ((U0, Up), V)
    have h12 : |doobKernel E Um U0| * |doobKernel E U0 Up| ≤ MK * MK :=
      mul_le_mul h1 h2 (abs_nonneg _) hMK0
    have h123 : |doobKernel E Um U0| * |doobKernel E U0 Up| * |doobKernel E Up V| ≤ MK ^ 3 := by
      calc
        |doobKernel E Um U0| * |doobKernel E U0 Up| * |doobKernel E Up V|
            ≤ MK * MK * MK := mul_le_mul h12 h3 (abs_nonneg _) (mul_nonneg hMK0 hMK0)
        _ = MK ^ 3 := by ring
    have h1234 :
        |doobKernel E Um U0| * |doobKernel E U0 Up| * |doobKernel E Up V| * |F ((Um, U0), Up)| ≤
          MK ^ 3 * MF :=
      mul_le_mul h123 h4 (abs_nonneg _) (pow_nonneg hMK0 3)
    exact mul_le_mul h1234 h5 (abs_nonneg _) (mul_nonneg (pow_nonneg hMK0 3) hMF0)
  have hΦ_meas_all : Measurable (fun q : ((Cfg × Cfg) × Cfg) × Cfg =>
      Φ q.1.1.1 q.1.1.2 q.1.2 q.2) := by
    have hk1 : Measurable (fun q : ((Cfg × Cfg) × Cfg) × Cfg => doobKernel E q.1.1.1 q.1.1.2) := by
      change Measurable (Function.uncurry (doobKernel E) ∘
        fun q : ((Cfg × Cfg) × Cfg) × Cfg => (q.1.1.1, q.1.1.2))
      exact (doobKernelBM E).measurable'.comp (measurable_fst.comp measurable_fst)
    have hk2 : Measurable (fun q : ((Cfg × Cfg) × Cfg) × Cfg => doobKernel E q.1.1.2 q.1.2) := by
      change Measurable (Function.uncurry (doobKernel E) ∘
        fun q : ((Cfg × Cfg) × Cfg) × Cfg => (q.1.1.2, q.1.2))
      exact (doobKernelBM E).measurable'.comp
        (((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk
          (measurable_snd.comp measurable_fst))
    have hk3 : Measurable (fun q : ((Cfg × Cfg) × Cfg) × Cfg => doobKernel E q.1.2 q.2) := by
      change Measurable (Function.uncurry (doobKernel E) ∘
        fun q : ((Cfg × Cfg) × Cfg) × Cfg => (q.1.2, q.2))
      exact (doobKernelBM E).measurable'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hf : Measurable (fun q : ((Cfg × Cfg) × Cfg) × Cfg => F ((q.1.1.1, q.1.1.2), q.1.2)) :=
      F.measurable'.comp measurable_fst
    have hg : Measurable (fun q : ((Cfg × Cfg) × Cfg) × Cfg => G ((q.1.1.2, q.1.2), q.2)) :=
      G.measurable'.comp
        ((((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    exact (((hk1.mul hk2).mul hk3).mul hf).mul hg
  have hLHS : ∫ p, F p * pathShiftFwd E G p ∂(threeSliceLaw E) =
      ∫ Um, ∫ U0, ∫ Up, ∫ V, Φ Um U0 Up V ∂π ∂π ∂π ∂π := by
    change ∫ p, (F * pathShiftFwd E G) p ∂(threeSliceLaw E) = _
    rw [integral_threeSliceLaw_eq_iterated E (F * pathShiftFwd E G)]
    refine integral_congr_ae (Eventually.of_forall fun Um => ?_)
    refine integral_congr_ae (Eventually.of_forall fun U0 => ?_)
    refine integral_congr_ae (Eventually.of_forall fun Up => ?_)
    change doobKernel E Um U0 * doobKernel E U0 Up *
        (F ((Um, U0), Up) * pathShiftFwd E G ((Um, U0), Up)) = _
    rw [pathShiftFwd_eq_integral_groundState, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    simp only [Φ]
    ring
  have hRHS : ∫ p, pathShiftBwd E F p * G p ∂(threeSliceLaw E) =
      ∫ U0, ∫ Up, ∫ V, ∫ Um, Φ Um U0 Up V ∂π ∂π ∂π ∂π := by
    change ∫ p, (pathShiftBwd E F * G) p ∂(threeSliceLaw E) = _
    rw [integral_threeSliceLaw_eq_iterated E (pathShiftBwd E F * G)]
    refine integral_congr_ae (Eventually.of_forall fun U0 => ?_)
    refine integral_congr_ae (Eventually.of_forall fun Up => ?_)
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    change doobKernel E U0 Up * doobKernel E Up V *
        (pathShiftBwd E F ((U0, Up), V) * G ((U0, Up), V)) = _
    rw [pathShiftBwd_eq_integral_groundState, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun Um => ?_)
    simp only [Φ]
    rw [doobKernel_symm E U0 Um]
    ring
  rw [hLHS, hRHS]
  have hswap1 :
      ∫ Um, (∫ U0, (∫ Up, ∫ V, Φ Um U0 Up V ∂π ∂π) ∂π) ∂π =
        ∫ U0, (∫ Um, (∫ Up, ∫ V, Φ Um U0 Up V ∂π ∂π) ∂π) ∂π := by
    refine integral_integral_swap ?_
    refine integrable_prod_groundState_of_bound E
      (fun Um U0 => ∫ Up, ∫ V, Φ Um U0 Up V ∂π ∂π) ?_ (M := MK ^ 3 * MF * MG) ?_
    · exact hΦ_meas_all.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable
    · intro Um U0
      calc
        |∫ Up, ∫ V, Φ Um U0 Up V ∂π ∂π|
            ≤ ∫ Up, |∫ V, Φ Um U0 Up V ∂π| ∂π := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun Up => ∫ V, Φ Um U0 Up V ∂π)
        _ ≤ ∫ Up, ∫ V, |Φ Um U0 Up V| ∂π ∂π := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) ?_
                (Eventually.of_forall fun Up => by
                  simpa [Real.norm_eq_abs] using
                    norm_integral_le_integral_norm (fun V => Φ Um U0 Up V))
              have hmV : Measurable (fun r : Cfg × Cfg => |Φ Um U0 r.1 r.2|) :=
                (hΦ_meas_all.comp
                  (((measurable_const.prodMk measurable_const).prodMk measurable_fst).prodMk
                    measurable_snd)).abs
              refine Integrable.of_bound hmV.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
                (MK ^ 3 * MF * MG) (Eventually.of_forall fun Up => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
              calc
                ∫ V, |Φ Um U0 Up V| ∂π ≤ ∫ _V, MK ^ 3 * MF * MG ∂π :=
                  integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                    (integrable_const _) (Eventually.of_forall fun V => hΦ_bd Um U0 Up V)
                _ = MK ^ 3 * MF * MG := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ _Up, ∫ _V, MK ^ 3 * MF * MG ∂π ∂π := by
              refine integral_mono_of_nonneg
                (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
                (integrable_const _) (Eventually.of_forall fun Up => ?_)
              exact integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                (integrable_const _) (Eventually.of_forall fun V => hΦ_bd Um U0 Up V)
        _ = MK ^ 3 * MF * MG := by
              simp only [integral_const, probReal_univ, one_smul]
  rw [hswap1]
  refine integral_congr_ae (Eventually.of_forall fun U0 => ?_)
  have hswap2 :
      ∫ Um, (∫ Up, (∫ V, Φ Um U0 Up V ∂π) ∂π) ∂π =
        ∫ Up, (∫ Um, (∫ V, Φ Um U0 Up V ∂π) ∂π) ∂π := by
    refine integral_integral_swap ?_
    refine integrable_prod_groundState_of_bound E
      (fun Um Up => ∫ V, Φ Um U0 Up V ∂π) ?_ (M := MK ^ 3 * MF * MG) ?_
    · have hm : Measurable (fun r : (Cfg × Cfg) × Cfg => Φ r.1.1 U0 r.1.2 r.2) := by
        change Measurable ((fun q : ((Cfg × Cfg) × Cfg) × Cfg => Φ q.1.1.1 q.1.1.2 q.1.2 q.2) ∘
          fun r : (Cfg × Cfg) × Cfg => (((r.1.1, U0), r.1.2), r.2))
        exact hΦ_meas_all.comp
          ((((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk
            (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      exact hm.stronglyMeasurable.integral_prod_right.measurable
    · intro Um Up
      calc
        |∫ V, Φ Um U0 Up V ∂π| ≤ ∫ V, |Φ Um U0 Up V| ∂π := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun V => Φ Um U0 Up V)
        _ ≤ ∫ _V, MK ^ 3 * MF * MG ∂π :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                (integrable_const _) (Eventually.of_forall fun V => hΦ_bd Um U0 Up V)
        _ = MK ^ 3 * MF * MG := by rw [integral_const, probReal_univ, one_smul]
  dsimp only
  rw [hswap2]
  refine integral_congr_ae (Eventually.of_forall fun Up => ?_)
  refine integral_integral_swap ?_
  refine integrable_prod_groundState_of_bound E
    (fun Um V => Φ Um U0 Up V) ?_ (M := MK ^ 3 * MF * MG) (fun Um V => hΦ_bd Um U0 Up V)
  change Measurable ((fun q : ((Cfg × Cfg) × Cfg) × Cfg => Φ q.1.1.1 q.1.1.2 q.1.2 q.2) ∘
    fun r : Cfg × Cfg => (((r.1, U0), Up), r.2))
  exact hΦ_meas_all.comp
    (((measurable_fst.prodMk measurable_const).prodMk measurable_const).prodMk measurable_snd)

/-- **Self-Adjointness of `pathShiftSym E` on `threeSliceLaw E`.** -/
theorem pathShiftSym_selfAdjoint (E : PrincipalEigenpair (spatialTorus3D L) β)
    (F G : BoundedMeasurableObs Cfg3) :
    ∫ p, F p * pathShiftSym E G p ∂(threeSliceLaw E) =
      ∫ p, pathShiftSym E F p * G p ∂(threeSliceLaw E) := by
  have h1 := l2Inner_pathShiftFwd_eq_pathShiftBwd E F G
  have h2 := l2Inner_pathShiftFwd_eq_pathShiftBwd E G F
  have hL : ∫ p, F p * pathShiftSym E G p ∂(threeSliceLaw E) =
      (1 / 2 : ℝ) * (∫ p, F p * pathShiftFwd E G p ∂(threeSliceLaw E) +
        ∫ p, F p * pathShiftBwd E G p ∂(threeSliceLaw E)) := by
    have hrew : (fun p => F p * pathShiftSym E G p) =
        fun p => (1 / 2 : ℝ) * ((F * pathShiftFwd E G) p + (F * pathShiftBwd E G) p) := by
      funext p; rw [pathShiftSym_apply]; change F p * _ = (1 / 2 : ℝ) * (F p * _ + F p * _); ring
    rw [hrew, integral_const_mul,
      integral_add ((F * pathShiftFwd E G).integrable _) ((F * pathShiftBwd E G).integrable _)]
    rfl
  have hR : ∫ p, pathShiftSym E F p * G p ∂(threeSliceLaw E) =
      (1 / 2 : ℝ) * (∫ p, pathShiftFwd E F p * G p ∂(threeSliceLaw E) +
        ∫ p, pathShiftBwd E F p * G p ∂(threeSliceLaw E)) := by
    have hrew : (fun p => pathShiftSym E F p * G p) =
        fun p => (1 / 2 : ℝ) * ((pathShiftFwd E F * G) p + (pathShiftBwd E F * G) p) := by
      funext p; rw [pathShiftSym_apply]; change _ * G p = (1 / 2 : ℝ) * (_ * G p + _ * G p); ring
    rw [hrew, integral_const_mul,
      integral_add ((pathShiftFwd E F * G).integrable _) ((pathShiftBwd E F * G).integrable _)]
    rfl
  have h2' : ∫ p, F p * pathShiftBwd E G p ∂(threeSliceLaw E) =
      ∫ p, pathShiftFwd E F p * G p ∂(threeSliceLaw E) := by
    have hcomm1 : (fun p => F p * pathShiftBwd E G p) = fun p => pathShiftBwd E G p * F p := by
      funext p; ring
    have hcomm2 : (fun p => pathShiftFwd E F p * G p) = fun p => G p * pathShiftFwd E F p := by
      funext p; ring
    rw [hcomm1, hcomm2, ← h2]
  rw [hL, hR, h1, h2']
  ring

/-- **Stationarity of `pathShiftFwd E` on `threeSliceLaw E`.** -/
theorem integral_pathShiftFwd (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : BoundedMeasurableObs Cfg3) :
    ∫ p, pathShiftFwd E G p ∂(threeSliceLaw E) = ∫ p, G p ∂(threeSliceLaw E) := by
  have h := l2Inner_pathShiftFwd_eq_pathShiftBwd E 1 G
  rw [pathShiftBwd_one] at h
  simpa [BoundedMeasurableObs.coe_one, one_mul] using h

/-- **Stationarity of `pathShiftSym E` on `threeSliceLaw E`.** -/
theorem integral_pathShiftSym (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : BoundedMeasurableObs Cfg3) :
    ∫ p, pathShiftSym E G p ∂(threeSliceLaw E) = ∫ p, G p ∂(threeSliceLaw E) := by
  have h := pathShiftSym_selfAdjoint E 1 G
  rw [pathShiftSym_one] at h
  simpa [BoundedMeasurableObs.coe_one, one_mul] using h

/-- The `K`-Dirichlet form on `threeSliceLaw E`:
    `dirichletK E G = ∫ p, G p * (G p - pathShiftSym E G p) ∂(threeSliceLaw E)`. -/
def dirichletK (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : BoundedMeasurableObs Cfg3) : ℝ :=
  ∫ p, G p * (G p - pathShiftSym E G p) ∂(threeSliceLaw E)

/-- Nonnegativity of `dirichletK E G`: `0 ≤ dirichletK E G`. -/
theorem dirichletK_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : BoundedMeasurableObs Cfg3) :
    0 ≤ dirichletK E G := by
  have hpt : ∀ p : Cfg3,
      0 ≤ (G * G) p - 2 * (G * pathShiftFwd E G) p + pathShiftFwd E (G * G) p := by
    intro p
    have hnn : 0 ≤ ∫ V, (G p - G ((p.1.2, p.2), V)) ^ 2 ∂(doobKernelK E p.2) :=
      integral_nonneg fun _ => sq_nonneg _
    let g1 : BoundedMeasurableObs Cfg := (-2 * G p) • sliceFwdObs G p.1.2 p.2
    let g2 : BoundedMeasurableObs Cfg := sliceFwdObs (G * G) p.1.2 p.2
    have hexp : (fun V : Cfg => (G p - G ((p.1.2, p.2), V)) ^ 2) =
        fun V => (G p) ^ 2 + (g1 + g2) V := by
      funext V
      change (G p - G ((p.1.2, p.2), V)) ^ 2 =
        (G p) ^ 2 + ((-2 * G p) * G ((p.1.2, p.2), V) +
          (G ((p.1.2, p.2), V) * G ((p.1.2, p.2), V)))
      ring
    rw [hexp, integral_add (integrable_const _) ((g1 + g2).integrable _),
      integral_const, probReal_univ, one_smul] at hnn
    have h12 : ∫ V, (g1 + g2) V ∂(doobKernelK E p.2) =
        (-2 * G p) * pathShiftFwd E G p + pathShiftFwd E (G * G) p := by
      change ∫ V, (g1 V + g2 V) ∂(doobKernelK E p.2) = _
      rw [integral_add (g1.integrable _) (g2.integrable _)]
      have hg1 : ∫ V, g1 V ∂(doobKernelK E p.2) = (-2 * G p) * pathShiftFwd E G p := by
        change ∫ V, (-2 * G p) * sliceFwdObs G p.1.2 p.2 V ∂(doobKernelK E p.2) = _
        rw [integral_const_mul]
        congr 1
        exact (pathShiftFwd_eq_integral_doobKernelK E G p).symm
      have hg2 : ∫ V, g2 V ∂(doobKernelK E p.2) = pathShiftFwd E (G * G) p :=
        (pathShiftFwd_eq_integral_doobKernelK E (G * G) p).symm
      rw [hg1, hg2]
    rw [h12] at hnn
    change 0 ≤ G p * G p - 2 * (G p * pathShiftFwd E G p) + pathShiftFwd E (G * G) p
    linarith
  have hint : 0 ≤ ∫ p, ((G * G) p - 2 * (G * pathShiftFwd E G) p +
      pathShiftFwd E (G * G) p) ∂(threeSliceLaw E) :=
    integral_nonneg hpt
  have h1 : Integrable (fun p => (G * G) p - 2 * (G * pathShiftFwd E G) p) (threeSliceLaw E) :=
    ((G * G).integrable _).sub (((G * pathShiftFwd E G).integrable _).const_mul 2)
  rw [integral_add h1 ((pathShiftFwd E (G * G)).integrable _),
    integral_sub ((G * G).integrable _) (((G * pathShiftFwd E G).integrable _).const_mul 2),
    integral_const_mul, integral_pathShiftFwd] at hint
  have hfwd_le : ∫ p, G p * pathShiftFwd E G p ∂(threeSliceLaw E) ≤
      ∫ p, G p * G p ∂(threeSliceLaw E) := by
    change ∫ p, (G * pathShiftFwd E G) p ∂(threeSliceLaw E) ≤
      ∫ p, (G * G) p ∂(threeSliceLaw E)
    linarith
  have hbwd_eq : ∫ p, G p * pathShiftBwd E G p ∂(threeSliceLaw E) =
      ∫ p, G p * pathShiftFwd E G p ∂(threeSliceLaw E) := by
    have h := l2Inner_pathShiftFwd_eq_pathShiftBwd E G G
    have hcomm : (fun p => G p * pathShiftBwd E G p) = fun p => pathShiftBwd E G p * G p := by
      funext p; ring
    rw [hcomm, ← h]
  have hsym_eq : ∫ p, G p * pathShiftSym E G p ∂(threeSliceLaw E) =
      ∫ p, G p * pathShiftFwd E G p ∂(threeSliceLaw E) := by
    have hrew : (fun p => G p * pathShiftSym E G p) =
        fun p => (1 / 2 : ℝ) * ((G * pathShiftFwd E G) p + (G * pathShiftBwd E G) p) := by
      funext p; rw [pathShiftSym_apply]; change G p * _ = (1 / 2 : ℝ) * (G p * _ + G p * _); ring
    rw [hrew, integral_const_mul,
      integral_add ((G * pathShiftFwd E G).integrable _) ((G * pathShiftBwd E G).integrable _)]
    change (1 / 2 : ℝ) * (∫ p, G p * pathShiftFwd E G p ∂(threeSliceLaw E) +
      ∫ p, G p * pathShiftBwd E G p ∂(threeSliceLaw E)) = _
    rw [hbwd_eq]
    ring
  unfold dirichletK
  have hrew : (fun p => G p * (G p - pathShiftSym E G p)) =
      fun p => (G * G) p - (G * pathShiftSym E G) p := by
    funext p; change G p * (G p - pathShiftSym E G p) = G p * G p - G p * pathShiftSym E G p; ring
  rw [hrew, integral_sub ((G * G).integrable _) ((G * pathShiftSym E G).integrable _)]
  change ∫ p, G p * G p ∂(threeSliceLaw E) - ∫ p, G p * pathShiftSym E G p ∂(threeSliceLaw E) ≥ 0
  rw [hsym_eq]
  linarith

/-- Lift a single-slice observable `f` to the middle slice `Y0` of `ThreeSliceConfig`. -/
def liftMid (f : BoundedMeasurableObs Cfg) : BoundedMeasurableObs Cfg3 where
  toFun p := f (Y0 p)
  measurable' := f.measurable'.comp (measurable_snd.comp measurable_fst)
  bounded' := by
    rcases f.bounded' with ⟨M, hM⟩
    exact ⟨M, fun p => hM (Y0 p)⟩

lemma liftMid_apply (f : BoundedMeasurableObs Cfg) (p : Cfg3) :
    liftMid f p = f (Y0 p) := rfl

lemma pathShiftFwd_liftMid (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) (p : Cfg3) :
    pathShiftFwd E (liftMid f) p = f p.2 := by
  rw [pathShiftFwd_eq_integral_doobKernelK]
  change ∫ _V, f p.2 ∂(doobKernelK E p.2) = f p.2
  rw [integral_const, probReal_univ, one_smul]

lemma pathShiftBwd_liftMid (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) (p : Cfg3) :
    pathShiftBwd E (liftMid f) p = f p.1.1 := by
  rw [pathShiftBwd_eq_integral_doobKernelK]
  change ∫ _W, f p.1.1 ∂(doobKernelK E p.1.1) = f p.1.1
  rw [integral_const, probReal_univ, one_smul]

/-- **Action of `pathShiftSym E` on middle-slice lifts:**
    `K(f ∘ Y0)((Um, U0), Up) = (1 / 2) * (f Um + f Up)`. -/
theorem pathShiftSym_liftMid (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) (p : Cfg3) :
    pathShiftSym E (liftMid f) p = (1 / 2 : ℝ) * (f p.1.1 + f p.2) := by
  rw [pathShiftSym_apply, pathShiftFwd_liftMid, pathShiftBwd_liftMid]
  ring

/-- **Exact Marginal Energy Identity:**
    `dirichletK E (liftMid f) = ⟨f, f⟩_π - ⟨f, P f⟩_π`. -/
theorem dirichletK_liftMid_eq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) :
    dirichletK E (liftMid f) =
      l2Inner (groundStateMeasure E) f f -
        l2Inner (groundStateMeasure E) f (doobMarkovOp E f) := by
  have hlaw := vacuumThreeSliceLaw_threeSliceLaw E
  let h0Obs : BoundedMeasurableObs Cfg3 := liftMid (f * f)
  let hmObs : BoundedMeasurableObs Cfg3 :=
    { toFun := fun p => f (Y0 p) * f (Ym p)
      measurable' := (f.measurable'.comp (measurable_snd.comp measurable_fst)).mul
        (f.measurable'.comp (measurable_fst.comp measurable_fst))
      bounded' := by
        rcases f.nonneg_bound with ⟨M, hM0, hM⟩
        exact ⟨M * M, fun p => by rw [abs_mul]; exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM0⟩ }
  let h1Obs : BoundedMeasurableObs Cfg3 :=
    { toFun := fun p => f (Y0 p) * f (Y1 p)
      measurable' := (f.measurable'.comp (measurable_snd.comp measurable_fst)).mul
        (f.measurable'.comp measurable_snd)
      bounded' := by
        rcases f.nonneg_bound with ⟨M, hM0, hM⟩
        exact ⟨M * M, fun p => by rw [abs_mul]; exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM0⟩ }
  unfold dirichletK
  have hrew : (fun p : Cfg3 => liftMid f p * (liftMid f p - pathShiftSym E (liftMid f) p)) =
      fun p => h0Obs p - ((1 / 2 : ℝ) • (hmObs + h1Obs)) p := by
    funext p
    rw [pathShiftSym_liftMid]
    change f (Y0 p) * (f (Y0 p) - (1 / 2 : ℝ) * (f (Ym p) + f (Y1 p))) =
      f (Y0 p) * f (Y0 p) - (1 / 2 : ℝ) * (f (Y0 p) * f (Ym p) + f (Y0 p) * f (Y1 p))
    ring
  rw [hrew, integral_sub (h0Obs.integrable (threeSliceLaw E))
      (((1 / 2 : ℝ) • (hmObs + h1Obs)).integrable (threeSliceLaw E))]
  have hhalf : ∫ p, ((1 / 2 : ℝ) • (hmObs + h1Obs)) p ∂(threeSliceLaw E) =
      (1 / 2 : ℝ) * (∫ p, hmObs p ∂(threeSliceLaw E) + ∫ p, h1Obs p ∂(threeSliceLaw E)) := by
    change ∫ p, (1 / 2 : ℝ) * (hmObs p + h1Obs p) ∂(threeSliceLaw E) = _
    rw [integral_const_mul,
      integral_add (hmObs.integrable (threeSliceLaw E)) (h1Obs.integrable (threeSliceLaw E))]
  rw [hhalf]
  have h0_eq : ∫ p, h0Obs p ∂(threeSliceLaw E) = l2Inner (groundStateMeasure E) f f :=
    hlaw.marg_0 (f * f)
  have hm_eq : ∫ p, hmObs p ∂(threeSliceLaw E) =
      l2Inner (groundStateMeasure E) f (doobMarkovOp E f) := hlaw.step_0m f f
  have h1_eq : ∫ p, h1Obs p ∂(threeSliceLaw E) =
      l2Inner (groundStateMeasure E) f (doobMarkovOp E f) := hlaw.step_01 f f
  rw [h0_eq, hm_eq, h1_eq]
  ring

end PathShiftOperator

-- ============================================================================
-- Section 2: Lifted Eigenfunction F, Eigenvalue ℓ, & Exact Conditional-Variance Scaling
-- ============================================================================

section LiftedEigenfunction

/-- Exact lifted eigenvalue `ℓ(r) = (r + √(r² + 8)) / 4` of `K = (S + S*)/2`. -/
def liftedEigenval (r : ℝ) : ℝ :=
  (r + Real.sqrt (r ^ 2 + 8)) / 4

theorem liftedEigenval_pos (r : ℝ) : 0 < liftedEigenval r := by
  unfold liftedEigenval
  have hlt : r ^ 2 < r ^ 2 + 8 := by linarith
  have hsqrt : |r| < Real.sqrt (r ^ 2 + 8) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg r) hlt
  have hneg : -r ≤ |r| := neg_le_abs r
  linarith

theorem one_add_two_liftedEigenval_pos (r : ℝ) : 0 < 1 + 2 * liftedEigenval r := by
  linarith [liftedEigenval_pos r]

/-- Characteristic quadratic equation `2 ℓ² - r ℓ - 1 = 0`. -/
theorem liftedEigenval_quad (r : ℝ) :
    2 * (liftedEigenval r) ^ 2 - r * liftedEigenval r - 1 = 0 := by
  unfold liftedEigenval
  have hsq : (Real.sqrt (r ^ 2 + 8)) ^ 2 = r ^ 2 + 8 :=
    Real.sq_sqrt (by positivity)
  nlinarith [hsq]

/-- Exact spectral-gap relation `1 - ℓ(r) = (1 - r) / (2 + 1 / ℓ(r))`. -/
theorem one_sub_liftedEigenval_eq (r : ℝ) :
    1 - liftedEigenval r = (1 - r) / (2 + 1 / liftedEigenval r) := by
  have hpos : 0 < liftedEigenval r := liftedEigenval_pos r
  have hne : liftedEigenval r ≠ 0 := hpos.ne'
  have hden : 0 < 2 + 1 / liftedEigenval r := by positivity
  have hquad := liftedEigenval_quad r
  rw [eq_div_iff hden.ne']
  field_simp [hne]
  linarith

/-- Lifted three-slice observable `F((Um, U0), Up) = (f U0 + ℓ (f Um + f Up)) / (1 + 2 ℓ)`. -/
def liftedEigenObs (f : BoundedMeasurableObs Cfg) (r : ℝ) : BoundedMeasurableObs Cfg3 where
  toFun p := (f (Y0 p) + liftedEigenval r * (f (Ym p) + f (Y1 p))) / (1 + 2 * liftedEigenval r)
  measurable' := by
    have h0 : Measurable (fun p : Cfg3 => f (Y0 p)) :=
      f.measurable'.comp (measurable_snd.comp measurable_fst)
    have hm : Measurable (fun p : Cfg3 => f (Ym p)) :=
      f.measurable'.comp (measurable_fst.comp measurable_fst)
    have h1 : Measurable (fun p : Cfg3 => f (Y1 p)) :=
      f.measurable'.comp measurable_snd
    exact (h0.add (measurable_const.mul (hm.add h1))).div_const _
  bounded' := by
    rcases f.nonneg_bound with ⟨M, _, hM⟩
    have hℓ := liftedEigenval_pos r
    have hden := one_add_two_liftedEigenval_pos r
    refine ⟨M, fun p => ?_⟩
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    calc
      |f (Y0 p) + liftedEigenval r * (f (Ym p) + f (Y1 p))|
          ≤ |f (Y0 p)| + |liftedEigenval r * (f (Ym p) + f (Y1 p))| := abs_add_le _ _
      _ = |f (Y0 p)| + liftedEigenval r * |f (Ym p) + f (Y1 p)| := by
            rw [abs_mul, abs_of_pos hℓ]
      _ ≤ M + liftedEigenval r * (|f (Ym p)| + |f (Y1 p)|) := by
            gcongr
            · exact hM (Y0 p)
            · exact abs_add_le _ _
      _ ≤ M + liftedEigenval r * (M + M) := by
            gcongr
            · exact hM (Ym p)
            · exact hM (Y1 p)
      _ = M * (1 + 2 * liftedEigenval r) := by ring

lemma liftedEigenObs_apply (f : BoundedMeasurableObs Cfg) (r : ℝ) (p : Cfg3) :
    liftedEigenObs f r p =
      (f (Y0 p) + liftedEigenval r * (f (Ym p) + f (Y1 p))) / (1 + 2 * liftedEigenval r) := rfl

/-- **Exact Eigenfunction Theorem for `K = (S + S*)/2`:**
    If `doobMarkovOp E f = r • f`, then `pathShiftSym E (liftedEigenObs f r) = liftedEigenval r • liftedEigenObs f r`. -/
theorem pathShiftSym_liftedEigenObs (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hf : ∀ U, doobMarkovOp E f U = r * f U) (p : Cfg3) :
    pathShiftSym E (liftedEigenObs f r) p = liftedEigenval r * liftedEigenObs f r p := by
  set ℓ := liftedEigenval r
  have hden : (1 + 2 * ℓ) ≠ 0 := (one_add_two_liftedEigenval_pos r).ne'
  have hquad : 2 * ℓ ^ 2 - r * ℓ - 1 = 0 := liftedEigenval_quad r
  have hfwd : pathShiftFwd E (liftedEigenObs f r) p =
      (f p.2 + ℓ * (f p.1.2 + r * f p.2)) / (1 + 2 * ℓ) := by
    rw [pathShiftFwd_eq_integral_doobKernelK]
    have hrew : (fun V : Cfg => liftedEigenObs f r ((p.1.2, p.2), V)) =
        fun V => (1 + 2 * ℓ)⁻¹ * ((f p.2 + ℓ * f p.1.2) + ℓ * f V) := by
      funext V
      rw [liftedEigenObs_apply]
      change (f p.2 + ℓ * (f p.1.2 + f V)) / (1 + 2 * ℓ) = _
      ring
    rw [hrew, integral_const_mul,
      integral_add (integrable_const _) ((f.integrable _).const_mul ℓ),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_doobKernelK, hf p.2]
    ring
  have hbwd : pathShiftBwd E (liftedEigenObs f r) p =
      (f p.1.1 + ℓ * (r * f p.1.1 + f p.1.2)) / (1 + 2 * ℓ) := by
    rw [pathShiftBwd_eq_integral_doobKernelK]
    have hrew : (fun W : Cfg => liftedEigenObs f r ((W, p.1.1), p.1.2)) =
        fun W => (1 + 2 * ℓ)⁻¹ * ((f p.1.1 + ℓ * f p.1.2) + ℓ * f W) := by
      funext W
      rw [liftedEigenObs_apply]
      change (f p.1.1 + ℓ * (f W + f p.1.2)) / (1 + 2 * ℓ) = _
      ring
    rw [hrew, integral_const_mul,
      integral_add (integrable_const _) ((f.integrable _).const_mul ℓ),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_doobKernelK, hf p.1.1]
    ring
  rw [pathShiftSym_apply, hfwd, hbwd, liftedEigenObs_apply]
  change (1 / 2 : ℝ) *
      ((f p.2 + ℓ * (f p.1.2 + r * f p.2)) / (1 + 2 * ℓ) +
        (f p.1.1 + ℓ * (r * f p.1.1 + f p.1.2)) / (1 + 2 * ℓ)) =
    ℓ * ((f p.1.2 + ℓ * (f p.1.1 + f p.2)) / (1 + 2 * ℓ))
  field_simp [hden]
  have hq : (2 * ℓ ^ 2 - r * ℓ - 1) * (f p.1.1 + f p.2) = 0 := by rw [hquad, zero_mul]
  linarith

/-- Helper: affine scaling and `m₁`-measurable shift of conditional variance `Var[c * X + Z | m₁]`. -/
lemma condVar_const_mul_add_measurable_ae {Ω : Type*} {m₁ m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] (hm : m₁ ≤ m₀)
    {X Z : Ω → ℝ} (hX : Integrable X μ) (hZ : Integrable Z μ)
    (hZm : StronglyMeasurable[m₁] Z) (c : ℝ) :
    Var[(fun ω => c * X ω + Z ω); μ | m₁] =ᵐ[μ]
      fun ω => c ^ 2 * Var[X; μ | m₁] ω := by
  unfold condVar
  have hce_add : μ[fun ω => c * X ω + Z ω | m₁] =ᵐ[μ]
      fun ω => μ[fun ω => c * X ω | m₁] ω + μ[Z | m₁] ω :=
    condExp_add (hX.const_mul c) hZ m₁
  have hce_mul : μ[fun ω => c * X ω | m₁] =ᵐ[μ] fun ω => c * μ[X | m₁] ω := by
    change μ[c • X | m₁] =ᵐ[μ] c • μ[X | m₁]
    exact condExp_smul c X m₁
  have hce_Z : μ[Z | m₁] = Z := condExp_of_stronglyMeasurable hm hZm hZ
  have hsq : (fun ω => (c * X ω + Z ω - μ[fun ω => c * X ω + Z ω | m₁] ω) ^ 2) =ᵐ[μ]
      fun ω => c ^ 2 * (X ω - μ[X | m₁] ω) ^ 2 := by
    filter_upwards [hce_add, hce_mul] with ω h1 h2
    rw [h1, h2, hce_Z]
    ring
  have hsmul : μ[fun ω => c ^ 2 * (X ω - μ[X | m₁] ω) ^ 2 | m₁] =ᵐ[μ]
      fun ω => c ^ 2 * μ[fun ω => (X ω - μ[X | m₁] ω) ^ 2 | m₁] ω := by
    change μ[c ^ 2 • (fun ω => (X ω - μ[X | m₁] ω) ^ 2) | m₁] =ᵐ[μ]
      c ^ 2 • μ[fun ω => (X ω - μ[X | m₁] ω) ^ 2 | m₁]
    exact condExp_smul (c ^ 2) (fun ω => (X ω - μ[X | m₁] ω) ^ 2) m₁
  exact (condExp_congr_ae hsq).trans hsmul

/-- **Exact Conditional-Variance Scaling for `liftedEigenObs f r`:**
    Because `f(Ym)` and `f(Y1)` are `exteriorSigma L B m s`-measurable, the conditional variance
    scales by the exact constant `(1 / (1 + 2 * liftedEigenval r) ^ 2)` for every shift class `s`. -/
theorem condVar_liftedEigenObs_ae (E : PrincipalEigenpair (spatialTorus3D L) β)
    (s : ShiftClass) (f : BoundedMeasurableObs Cfg) (r : ℝ) :
    Var[(fun p => liftedEigenObs f r p); threeSliceLaw E | exteriorSigma L B m s] =ᵐ[threeSliceLaw E]
      fun p => (1 / (1 + 2 * liftedEigenval r) ^ 2) *
        Var[(fun q => f (Y0 q)); threeSliceLaw E | exteriorSigma L B m s] p := by
  set c : ℝ := (1 + 2 * liftedEigenval r)⁻¹
  let Zobs : BoundedMeasurableObs Cfg3 :=
    { toFun := fun p => (liftedEigenval r / (1 + 2 * liftedEigenval r)) * (f (Ym p) + f (Y1 p))
      measurable' := measurable_const.mul
        ((f.measurable'.comp (measurable_fst.comp measurable_fst)).add
          (f.measurable'.comp measurable_snd))
      bounded' := by
        rcases f.nonneg_bound with ⟨M, _, hM⟩
        refine ⟨|liftedEigenval r / (1 + 2 * liftedEigenval r)| * (M + M), fun p => ?_⟩
        rw [abs_mul]
        gcongr
        exact (abs_add_le _ _).trans (add_le_add (hM _) (hM _)) }
  have hfun : (fun p => liftedEigenObs f r p) = fun p => c * f (Y0 p) + Zobs p := by
    funext p
    rw [liftedEigenObs_apply]
    change (f (Y0 p) + liftedEigenval r * (f (Ym p) + f (Y1 p))) / (1 + 2 * liftedEigenval r) =
      c * f (Y0 p) + (liftedEigenval r / (1 + 2 * liftedEigenval r)) * (f (Ym p) + f (Y1 p))
    simp only [c]
    ring
  have hX : Integrable (fun p : Cfg3 => f (Y0 p)) (threeSliceLaw E) :=
    (liftMid f).integrable (threeSliceLaw E)
  have hZ : Integrable (fun p : Cfg3 => Zobs p) (threeSliceLaw E) :=
    Zobs.integrable (threeSliceLaw E)
  have hproj_meas : Measurable[exteriorSigma L B m s] (exteriorProj L B m s) :=
    Measurable.of_comap_le le_rfl
  have hYm_meas : Measurable[exteriorSigma L B m s] (Ym (S := spatialTorus3D L)) := by
    change Measurable[exteriorSigma L B m s] (Prod.fst ∘ exteriorProj L B m s)
    exact measurable_fst.comp hproj_meas
  have hY1_meas : Measurable[exteriorSigma L B m s] (Y1 (S := spatialTorus3D L)) := by
    change Measurable[exteriorSigma L B m s] ((Prod.fst ∘ Prod.snd) ∘ exteriorProj L B m s)
    exact (measurable_fst.comp measurable_snd).comp hproj_meas
  have hZm : StronglyMeasurable[exteriorSigma L B m s] (fun p : Cfg3 => Zobs p) := by
    have hfYm : Measurable[exteriorSigma L B m s] (fun p : Cfg3 => f (Ym p)) := by
      change Measurable[exteriorSigma L B m s] (f ∘ Ym (S := spatialTorus3D L))
      exact f.measurable'.comp hYm_meas
    have hfY1 : Measurable[exteriorSigma L B m s] (fun p : Cfg3 => f (Y1 p)) := by
      change Measurable[exteriorSigma L B m s] (f ∘ Y1 (S := spatialTorus3D L))
      exact f.measurable'.comp hY1_meas
    exact (measurable_const.mul (hfYm.add hfY1)).stronglyMeasurable
  rw [hfun]
  have h := condVar_const_mul_add_measurable_ae (exteriorSigma_le L B m s) hX hZ hZm c
  filter_upwards [h] with p hp
  rw [hp]
  simp only [c, one_div, inv_pow]

/-- **Exact Preservation of Bad-to-Total Conditional-Variance Ratio (`seq 3825`):**
    Both `∫ p in (Good s)ᶜ, Var[F | 𝒢_s]` and `∫ p, Var[F | 𝒢_s]` scale by the identical positive
    factor `1 / (1 + 2 * ℓ)^2`, so their ratio is identical for `F = liftedEigenObs f r` and `f ∘ Y0`. -/
theorem badAndTotalCondVar_liftedEigenObs_ratio_eq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (s : ShiftClass) (Good : ShiftClass → Set Cfg3)
    (f : BoundedMeasurableObs Cfg) (r : ℝ) :
    (∫ p in (Good s)ᶜ,
        Var[(fun p => liftedEigenObs f r p); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E) =
      (1 / (1 + 2 * liftedEigenval r) ^ 2) *
        ∫ p in (Good s)ᶜ,
          Var[(fun q => f (Y0 q)); threeSliceLaw E | exteriorSigma L B m s] p
          ∂(threeSliceLaw E)) ∧
    (∫ p,
        Var[(fun p => liftedEigenObs f r p); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E) =
      (1 / (1 + 2 * liftedEigenval r) ^ 2) *
        ∫ p,
          Var[(fun q => f (Y0 q)); threeSliceLaw E | exteriorSigma L B m s] p
          ∂(threeSliceLaw E)) ∧
    ((∫ p in (Good s)ᶜ,
        Var[(fun p => liftedEigenObs f r p); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E)) /
      (∫ p,
        Var[(fun p => liftedEigenObs f r p); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E)) =
      (∫ p in (Good s)ᶜ,
        Var[(fun q => f (Y0 q)); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E)) /
      (∫ p,
        Var[(fun q => f (Y0 q)); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E))) := by
  have hae := condVar_liftedEigenObs_ae (L := L) (B := B) (m := m) E s f r
  have hbad :
      ∫ p in (Good s)ᶜ,
          Var[(fun p => liftedEigenObs f r p); threeSliceLaw E | exteriorSigma L B m s] p
          ∂(threeSliceLaw E) =
        (1 / (1 + 2 * liftedEigenval r) ^ 2) *
          ∫ p in (Good s)ᶜ,
            Var[(fun q => f (Y0 q)); threeSliceLaw E | exteriorSigma L B m s] p
            ∂(threeSliceLaw E) := by
    rw [integral_congr_ae (ae_restrict_of_ae hae), integral_const_mul]
  have htot :
      ∫ p,
          Var[(fun p => liftedEigenObs f r p); threeSliceLaw E | exteriorSigma L B m s] p
          ∂(threeSliceLaw E) =
        (1 / (1 + 2 * liftedEigenval r) ^ 2) *
          ∫ p,
            Var[(fun q => f (Y0 q)); threeSliceLaw E | exteriorSigma L B m s] p
            ∂(threeSliceLaw E) := by
    rw [integral_congr_ae hae, integral_const_mul]
  refine ⟨hbad, htot, ?_⟩
  rw [hbad, htot]
  have hc : (1 / (1 + 2 * liftedEigenval r) ^ 2 : ℝ) ≠ 0 := by
    have hpos := one_add_two_liftedEigenval_pos r
    positivity
  exact mul_div_mul_left _ _ hc

end LiftedEigenfunction

-- ============================================================================
-- Section 3: Exact Localization Identity, Killed Variational Infimum,
--            & Indicator Upper Test
-- ============================================================================

section KilledVariational

/-- Restriction `1_B · G` of a bounded measurable observable `G` to a measurable set `B`. -/
def restrictObs {Ω : Type*} [MeasurableSpace Ω] (S : Set Ω) (hS : MeasurableSet S)
    (G : BoundedMeasurableObs Ω) : BoundedMeasurableObs Ω where
  toFun := S.indicator G
  measurable' := G.measurable'.indicator hS
  bounded' := by
    rcases G.nonneg_bound with ⟨M, hM0, hM⟩
    refine ⟨M, fun x => ?_⟩
    by_cases hx : x ∈ S
    · simp [hx, hM x]
    · simp [hx, hM0]

lemma restrictObs_apply {Ω : Type*} [MeasurableSpace Ω] (S : Set Ω) (hS : MeasurableSet S)
    (G : BoundedMeasurableObs Ω) (x : Ω) :
    restrictObs S hS G x = S.indicator G x := rfl

lemma restrictObs_add_compl {Ω : Type*} [MeasurableSpace Ω] (S : Set Ω) (hS : MeasurableSet S)
    (G : BoundedMeasurableObs Ω) :
    restrictObs S hS G + restrictObs Sᶜ hS.compl G = G := by
  ext x
  change S.indicator G x + Sᶜ.indicator G x = G x
  by_cases hx : x ∈ S <;> simp [hx]

/-- Indicator observable `1_B` on `ThreeSliceConfig (spatialTorus3D L)`. -/
def indThreeSliceObs (S : Set Cfg3) (hS : MeasurableSet S) : BoundedMeasurableObs Cfg3 :=
  indObs S hS

lemma indThreeSliceObs_apply (S : Set Cfg3) (hS : MeasurableSet S) (p : Cfg3) :
    indThreeSliceObs S hS p = S.indicator (fun _ => (1 : ℝ)) p := rfl

/-- **Exact Localization Identity (`seq 3825`):**
    For any `K`-eigenfunction `F` with `pathShiftSym E F = ℓ • F` and any measurable `S : Set Cfg3`,
    `dirichletK E (1_S F) = (1 - ℓ) * ∫_S F² dμ + ∫_S F * K(1_{Sᶜ} F) dμ`. -/
theorem dirichletK_restrict_eigenObs (E : PrincipalEigenpair (spatialTorus3D L) β)
    (S : Set Cfg3) (hS : MeasurableSet S)
    (F : BoundedMeasurableObs Cfg3) (ℓ : ℝ)
    (hF : ∀ p, pathShiftSym E F p = ℓ * F p) :
    dirichletK E (restrictObs S hS F) =
      (1 - ℓ) * (∫ p in S, (F p) ^ 2 ∂(threeSliceLaw E)) +
        ∫ p in S, F p * pathShiftSym E (restrictObs Sᶜ hS.compl F) p ∂(threeSliceLaw E) := by
  have hsplit : pathShiftSym E (restrictObs S hS F) + pathShiftSym E (restrictObs Sᶜ hS.compl F) =
      pathShiftSym E F := by
    rw [← pathShiftSym_add, restrictObs_add_compl]
  have hK_res : ∀ p, pathShiftSym E (restrictObs S hS F) p =
      ℓ * F p - pathShiftSym E (restrictObs Sᶜ hS.compl F) p := by
    intro p
    have hp : pathShiftSym E (restrictObs S hS F) p +
        pathShiftSym E (restrictObs Sᶜ hS.compl F) p = ℓ * F p := by
      have := congrArg (fun H : BoundedMeasurableObs Cfg3 => H p) hsplit
      simpa [hF p] using this
    linarith
  unfold dirichletK
  have hrew : (fun p : Cfg3 =>
        restrictObs S hS F p * (restrictObs S hS F p - pathShiftSym E (restrictObs S hS F) p)) =
      S.indicator (fun p => (1 - ℓ) * (F p) ^ 2 +
        F p * pathShiftSym E (restrictObs Sᶜ hS.compl F) p) := by
    funext p
    by_cases hp : p ∈ S
    · simp only [restrictObs_apply, Set.indicator_of_mem hp, hK_res p]
      ring
    · simp only [restrictObs_apply, Set.indicator_of_notMem hp, zero_mul]
  rw [hrew, integral_indicator hS]
  have hint1 : IntegrableOn (fun p : Cfg3 => (1 - ℓ) * (F p) ^ 2) S (threeSliceLaw E) := by
    have hsq : (fun p : Cfg3 => (1 - ℓ) * (F p) ^ 2) = fun p => (1 - ℓ) * (F * F) p := by
      funext p; change _ = (1 - ℓ) * (F p * F p); ring
    rw [hsq]
    exact (((F * F).integrable _).const_mul _).integrableOn
  have hint2 : IntegrableOn
      (fun p : Cfg3 => F p * pathShiftSym E (restrictObs Sᶜ hS.compl F) p) S (threeSliceLaw E) :=
    ((F * pathShiftSym E (restrictObs Sᶜ hS.compl F)).integrable _).integrableOn
  rw [integral_add hint1 hint2, integral_const_mul]

/-- Corollary: exact localization identity for the lifted eigenfunction `F = liftedEigenObs f r`. -/
theorem dirichletK_restrict_liftedEigenObs (E : PrincipalEigenpair (spatialTorus3D L) β)
    (S : Set Cfg3) (hS : MeasurableSet S)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hf : ∀ U, doobMarkovOp E f U = r * f U) :
    dirichletK E (restrictObs S hS (liftedEigenObs f r)) =
      (1 - liftedEigenval r) * (∫ p in S, (liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E)) +
        ∫ p in S, liftedEigenObs f r p *
          pathShiftSym E (restrictObs Sᶜ hS.compl (liftedEigenObs f r)) p ∂(threeSliceLaw E) :=
  dirichletK_restrict_eigenObs E S hS (liftedEigenObs f r) (liftedEigenval r)
    (pathShiftSym_liftedEigenObs E f r hf)

/-- Killed variational eigenvalue of `K` on `S : Set Cfg3`. -/
def killedLambdaK (E : PrincipalEigenpair (spatialTorus3D L) β) (S : Set Cfg3) : ℝ :=
  sInf {q : ℝ | ∃ G : BoundedMeasurableObs Cfg3,
    (∀ p, p ∉ S → G p = 0) ∧
    0 < ∫ p, (G p) ^ 2 ∂(threeSliceLaw E) ∧
    q = dirichletK E G / ∫ p, (G p) ^ 2 ∂(threeSliceLaw E)}

theorem killedLambdaK_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β) (S : Set Cfg3) :
    0 ≤ killedLambdaK E S := by
  unfold killedLambdaK
  refine Real.sInf_nonneg fun q hq => ?_
  rcases hq with ⟨G, _, hpos, rfl⟩
  exact div_nonneg (dirichletK_nonneg E G) hpos.le

theorem killedLambdaK_le_rayleigh (E : PrincipalEigenpair (spatialTorus3D L) β) (S : Set Cfg3)
    (G : BoundedMeasurableObs Cfg3) (hsupp : ∀ p, p ∉ S → G p = 0)
    (hpos : 0 < ∫ p, (G p) ^ 2 ∂(threeSliceLaw E)) :
    killedLambdaK E S ≤ dirichletK E G / ∫ p, (G p) ^ 2 ∂(threeSliceLaw E) := by
  unfold killedLambdaK
  refine csInf_le ⟨0, fun q hq => ?_⟩ ⟨G, hsupp, hpos, rfl⟩
  rcases hq with ⟨H, _, hHpos, rfl⟩
  exact div_nonneg (dirichletK_nonneg E H) hHpos.le

/-- **Indicator Upper Test (`seq 3827`):**
    If `0 < (threeSliceLaw E).real S`, then `killedLambdaK E S ≤ dirichletK E 1_S / μ(S)`. -/
theorem killedLambdaK_le_indicator (E : PrincipalEigenpair (spatialTorus3D L) β)
    (S : Set Cfg3) (hS : MeasurableSet S) (hpos : 0 < (threeSliceLaw E).real S) :
    killedLambdaK E S ≤
      dirichletK E (indThreeSliceObs S hS) / (threeSliceLaw E).real S := by
  have hsq : ∫ p, (indThreeSliceObs S hS p) ^ 2 ∂(threeSliceLaw E) = (threeSliceLaw E).real S := by
    have hrew : (fun p : Cfg3 => (indThreeSliceObs S hS p) ^ 2) = S.indicator (fun _ => (1 : ℝ)) := by
      funext p
      by_cases hp : p ∈ S <;> simp [indThreeSliceObs_apply, hp]
    rw [hrew, integral_indicator_one _ S hS]
  have hsupp : ∀ p, p ∉ S → indThreeSliceObs S hS p = 0 := by
    intro p hp; simp [indThreeSliceObs_apply, hp]
  have h := killedLambdaK_le_rayleigh E S (indThreeSliceObs S hS) hsupp (by rw [hsq]; exact hpos)
  rwa [hsq] at h

/-- At `β = 0`, `wilsonTransferKernel S 0 U V = 1` identically. -/
lemma wilsonTransferKernel_beta_zero (U V : Cfg) :
    wilsonTransferKernel (spatialTorus3D L) 0 U V = 1 := by
  unfold wilsonTransferKernel
  simp

/-- At `β = 0`, every `PrincipalEigenpair (spatialTorus3D L) 0` has `E.ψ0 = 1` and `E.r0 = 1`. -/
lemma principalEigenpair_beta_zero (E : PrincipalEigenpair (spatialTorus3D L) 0) :
    (∀ U, E.ψ0 U = 1) ∧ E.r0 = 1 := by
  set c : ℝ := ∫ V, E.ψ0 V ∂μL
  have hconst : ∀ U, E.ψ0 U = c / E.r0 := by
    intro U
    have heig := congrArg (fun H : BoundedMeasurableObs Cfg => H U) E.eigen
    change ∫ V, wilsonTransferKernel (spatialTorus3D L) 0 U V * E.ψ0 V ∂μL = E.r0 * E.ψ0 U at heig
    simp_rw [wilsonTransferKernel_beta_zero, one_mul] at heig
    have hr0 : E.r0 ≠ 0 := E.r0_pos.ne'
    field_simp [hr0]
    linarith
  have hnorm := E.norm_sq_eq_one
  unfold l2NormSq at hnorm
  simp_rw [hconst] at hnorm
  rw [integral_const, probReal_univ, one_smul] at hnorm
  have hpos_val : 0 < c / E.r0 := by
    have h0 := E.ψ0_pos (fun _ => 1)
    rwa [hconst] at h0
  have hval_one : c / E.r0 = 1 := by nlinarith
  have hψ1 : ∀ U, E.ψ0 U = 1 := fun U => by rw [hconst U, hval_one]
  have hc1 : c = 1 := by
    change ∫ V, E.ψ0 V ∂μL = 1
    simp_rw [hψ1]
    rw [integral_const, probReal_univ, one_smul]
  have hr1 : E.r0 = 1 := by
    rw [hc1, one_div] at hval_one
    exact inv_eq_one.mp hval_one
  exact ⟨hψ1, hr1⟩

/-- **Exact `β = 0` Check (`dirichletK_indicator_beta_zero`):**
    At `β = 0`, for any measurable `B_slice : Set Cfg` and its middle-slice pullback
    `B = Y0 ⁻¹' B_slice`, `dirichletK E 1_B = μL.real B_slice * (1 - μL.real B_slice)`, and
    whenever `0 < μL.real B_slice`, `killedLambdaK E B ≤ 1 - μL.real B_slice`. -/
theorem dirichletK_indicator_beta_zero (E : PrincipalEigenpair (spatialTorus3D L) 0)
    (B_slice : Set Cfg) (hBs : MeasurableSet B_slice) :
    let B : Set Cfg3 := Y0 ⁻¹' B_slice
    let hB : MeasurableSet B := (measurable_snd.comp measurable_fst) hBs
    dirichletK E (indThreeSliceObs B hB) =
      (sliceHaar (spatialTorus3D L)).real B_slice *
        (1 - (sliceHaar (spatialTorus3D L)).real B_slice) ∧
    (0 < (sliceHaar (spatialTorus3D L)).real B_slice →
      killedLambdaK E B ≤ 1 - (sliceHaar (spatialTorus3D L)).real B_slice) := by
  intro B hB
  rcases principalEigenpair_beta_zero E with ⟨hψ1, hr1⟩
  have hind_eq : indThreeSliceObs B hB = liftMid (indObs B_slice hBs) := by
    ext p; by_cases hp : Y0 p ∈ B_slice <;> simp [indThreeSliceObs_apply, liftMid_apply, indObs_apply, B, hp]
  have hπ_eq : groundStateMeasure E = μL := by
    unfold groundStateMeasure
    have h1 : (fun U : Cfg => ENNReal.ofReal ((E.ψ0 U) ^ 2)) = 1 := by
      funext U; rw [hψ1 U]; norm_num
    rw [h1, withDensity_one]
  have hP_ind : ∀ U, doobMarkovOp E (indObs B_slice hBs) U =
      (sliceHaar (spatialTorus3D L)).real B_slice := by
    intro U
    rw [doobMarkovOp_apply]
    change (E.r0 * E.ψ0 U)⁻¹ *
      ∫ V, wilsonTransferKernel (spatialTorus3D L) 0 U V * (E.ψ0 V * indObs B_slice hBs V) ∂μL = _
    simp only [hψ1, hr1, wilsonTransferKernel_beta_zero, one_mul, inv_one, indObs_apply]
    exact integral_indicator_one μL B_slice hBs
  have hdir : dirichletK E (indThreeSliceObs B hB) =
      (sliceHaar (spatialTorus3D L)).real B_slice *
        (1 - (sliceHaar (spatialTorus3D L)).real B_slice) := by
    rw [hind_eq, dirichletK_liftMid_eq]
    unfold l2Inner
    rw [hπ_eq]
    have h1 : ∫ U, indObs B_slice hBs U * indObs B_slice hBs U ∂μL =
        (sliceHaar (spatialTorus3D L)).real B_slice := by
      have hrew : (fun U => indObs B_slice hBs U * indObs B_slice hBs U) =
          B_slice.indicator (fun _ => (1 : ℝ)) := by
        funext U; by_cases hU : U ∈ B_slice <;> simp [indObs_apply, hU]
      rw [hrew, integral_indicator_one μL B_slice hBs]
    have h2 : ∫ U, indObs B_slice hBs U * doobMarkovOp E (indObs B_slice hBs) U ∂μL =
        (sliceHaar (spatialTorus3D L)).real B_slice *
          (sliceHaar (spatialTorus3D L)).real B_slice := by
      simp_rw [hP_ind, indObs_apply]
      rw [integral_mul_const, integral_indicator_one μL B_slice hBs]
    rw [h1, h2]
    ring
  refine ⟨hdir, fun hpos => ?_⟩
  have hlaw := vacuumThreeSliceLaw_threeSliceLaw E
  have hB_meas : (threeSliceLaw E).real B = (sliceHaar (spatialTorus3D L)).real B_slice := by
    have hm0 := hlaw.marg_0 (indObs B_slice hBs)
    rw [hπ_eq] at hm0
    have hL : ∫ p, indObs B_slice hBs (Y0 p) ∂(threeSliceLaw E) = (threeSliceLaw E).real B := by
      have hrew : (fun p : Cfg3 => indObs B_slice hBs (Y0 p)) = B.indicator (fun _ => (1 : ℝ)) := by
        funext p; by_cases hp : Y0 p ∈ B_slice <;> simp [indObs_apply, B, hp]
      rw [hrew, integral_indicator_one _ B hB]
    have hR : ∫ U, indObs B_slice hBs U ∂μL = (sliceHaar (spatialTorus3D L)).real B_slice := by
      simp_rw [indObs_apply]
      exact integral_indicator_one μL B_slice hBs
    rw [hL, hR] at hm0
    exact hm0
  have hle := killedLambdaK_le_indicator E B hB (by rw [hB_meas]; exact hpos)
  rw [hdir, hB_meas] at hle
  have hdiv : (sliceHaar (spatialTorus3D L)).real B_slice *
      (1 - (sliceHaar (spatialTorus3D L)).real B_slice) /
      (sliceHaar (spatialTorus3D L)).real B_slice =
      1 - (sliceHaar (spatialTorus3D L)).real B_slice :=
    mul_div_cancel_left₀ (1 - (sliceHaar (spatialTorus3D L)).real B_slice) hpos.ne'
  rwa [hdiv] at hle

end KilledVariational

-- ============================================================================
-- Section 4: Guardrails on Middle-Slice Pullbacks B = Y0 ⁻¹' B_slice (seq 3827)
-- ============================================================================

section MiddleSliceGuardrails

/-- **Exact Action of `K` on Middle-Slice Pullback Indicators:**
    For `B = Y0 ⁻¹' B_slice`, `K(1_B)((Um, U0), Up) = (1 / 2) * (1_{B_slice}(Um) + 1_{B_slice}(Up))`. -/
theorem pathShiftSym_ind_middleSlice (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set Cfg) (hBs : MeasurableSet B_slice) (p : Cfg3) :
    pathShiftSym E (indThreeSliceObs (Y0 ⁻¹' B_slice) ((measurable_snd.comp measurable_fst) hBs)) p =
      (1 / 2 : ℝ) * (B_slice.indicator (fun _ => (1 : ℝ)) p.1.1 +
        B_slice.indicator (fun _ => (1 : ℝ)) p.2) := by
  have hind : indThreeSliceObs (Y0 ⁻¹' B_slice) ((measurable_snd.comp measurable_fst) hBs) =
      liftMid (indObs B_slice hBs) := by
    ext q; by_cases hq : Y0 q ∈ B_slice <;> simp [indThreeSliceObs_apply, liftMid_apply, indObs_apply, hq]
  rw [hind, pathShiftSym_liftMid]
  rfl

/-- **Exact `seq 3827` Guardrail — Worst-Case Off-Diagonal Probabilities Equal `1`:**
    Whenever `B_slice.Nonempty` and `B_sliceᶜ.Nonempty`, for `B = Y0 ⁻¹' B_slice`:
    - there exists `p ∈ B` with `pathShiftSym E (indThreeSliceObs Bᶜ _) p = 1`, AND
    - there exists `q ∈ Bᶜ` with `pathShiftSym E (indThreeSliceObs B _) q = 1`. -/
theorem worstCase_offDiag_prob_eq_one (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set Cfg) (hBs : MeasurableSet B_slice)
    (hne : B_slice.Nonempty) (hne_compl : B_sliceᶜ.Nonempty) :
    let B : Set Cfg3 := Y0 ⁻¹' B_slice
    let hB : MeasurableSet B := (measurable_snd.comp measurable_fst) hBs
    (∃ p ∈ B, pathShiftSym E (indThreeSliceObs Bᶜ hB.compl) p = 1) ∧
    (∃ q ∈ Bᶜ, pathShiftSym E (indThreeSliceObs B hB) q = 1) := by
  intro B hB
  rcases hne with ⟨U_in, hU_in⟩
  rcases hne_compl with ⟨U_out, hU_out⟩
  refine ⟨⟨((U_out, U_in), U_out), hU_in, ?_⟩, ⟨((U_in, U_out), U_in), hU_out, ?_⟩⟩
  · have hsym := pathShiftSym_ind_middleSlice E B_sliceᶜ hBs.compl ((U_out, U_in), U_out)
    have hobs : indThreeSliceObs Bᶜ hB.compl =
        indThreeSliceObs (Y0 ⁻¹' B_sliceᶜ) ((measurable_snd.comp measurable_fst) hBs.compl) := rfl
    rw [hobs, hsym]
    simp [Set.indicator_of_mem hU_out]
    ring
  · have hsym := pathShiftSym_ind_middleSlice E B_slice hBs ((U_in, U_out), U_in)
    rw [hsym]
    simp [Set.indicator_of_mem hU_in]
    ring

/-- **Middle-Slice Pullback Energy Identity & Indicator Upper Bound (`seq 3827`):**
    For `B = Y0 ⁻¹' B_slice` and general `β : ℝ`:
    1. `dirichletK E 1_B = ⟨1_{B_slice}, 1_{B_slice}⟩_π - ⟨1_{B_slice}, P(1_{B_slice})⟩_π`,
    2. `dirichletK E 1_B ≤ π(B_sliceᶜ)`,
    3. whenever `0 < π(B_slice)`, `killedLambdaK E B ≤ π(B_sliceᶜ) / π(B_slice)`. -/
theorem dirichletK_ind_middleSlice_eq_and_le (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set Cfg) (hBs : MeasurableSet B_slice) :
    let B : Set Cfg3 := Y0 ⁻¹' B_slice
    let hB : MeasurableSet B := (measurable_snd.comp measurable_fst) hBs
    (dirichletK E (indThreeSliceObs B hB) =
      l2Inner (groundStateMeasure E) (indObs B_slice hBs) (indObs B_slice hBs) -
        l2Inner (groundStateMeasure E) (indObs B_slice hBs)
          (doobMarkovOp E (indObs B_slice hBs))) ∧
    dirichletK E (indThreeSliceObs B hB) ≤ (groundStateMeasure E).real B_sliceᶜ ∧
    (0 < (groundStateMeasure E).real B_slice →
      killedLambdaK E B ≤
        (groundStateMeasure E).real B_sliceᶜ / (groundStateMeasure E).real B_slice) := by
  intro B hB
  have hind : indThreeSliceObs B hB = liftMid (indObs B_slice hBs) := by
    ext p; by_cases hp : Y0 p ∈ B_slice <;> simp [indThreeSliceObs_apply, liftMid_apply, indObs_apply, B, hp]
  have heq : dirichletK E (indThreeSliceObs B hB) =
      l2Inner (groundStateMeasure E) (indObs B_slice hBs) (indObs B_slice hBs) -
        l2Inner (groundStateMeasure E) (indObs B_slice hBs)
          (doobMarkovOp E (indObs B_slice hBs)) := by
    rw [hind, dirichletK_liftMid_eq]
  have h1_sub : (1 : BoundedMeasurableObs Cfg) = indObs B_slice hBs + indObs B_sliceᶜ hBs.compl := by
    ext U; by_cases hU : U ∈ B_slice <;> simp [indObs_apply, hU]
  have hP1 : doobMarkovOp E (indObs B_slice hBs) +
      doobMarkovOp E (indObs B_sliceᶜ hBs.compl) = 1 := by
    rw [← map_add, ← h1_sub, doobMarkovOp_one]
  have hP_le_one : ∀ U, doobMarkovOp E (indObs B_slice hBs) U ≤ 1 := by
    intro U
    have hsum : doobMarkovOp E (indObs B_slice hBs) U +
        doobMarkovOp E (indObs B_sliceᶜ hBs.compl) U = 1 :=
      congrArg (fun H : BoundedMeasurableObs Cfg => H U) hP1
    have hnn := doobMarkovOp_nonneg E (indObs_nonneg B_sliceᶜ hBs.compl) U
    linarith
  have hle : dirichletK E (indThreeSliceObs B hB) ≤ (groundStateMeasure E).real B_sliceᶜ := by
    rw [heq]
    have hdiff : l2Inner (groundStateMeasure E) (indObs B_slice hBs) (indObs B_slice hBs) -
          l2Inner (groundStateMeasure E) (indObs B_slice hBs)
            (doobMarkovOp E (indObs B_slice hBs)) =
        l2Inner (groundStateMeasure E) (indObs B_slice hBs)
          (doobMarkovOp E (indObs B_sliceᶜ hBs.compl)) := by
      unfold l2Inner
      change ∫ U, (indObs B_slice hBs * indObs B_slice hBs) U ∂(groundStateMeasure E) -
          ∫ U, (indObs B_slice hBs * doobMarkovOp E (indObs B_slice hBs)) U ∂(groundStateMeasure E) = _
      rw [← integral_sub ((indObs B_slice hBs * indObs B_slice hBs).integrable _)
        ((indObs B_slice hBs * doobMarkovOp E (indObs B_slice hBs)).integrable _)]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      have hU : doobMarkovOp E (indObs B_slice hBs) U +
          doobMarkovOp E (indObs B_sliceᶜ hBs.compl) U = 1 :=
        congrArg (fun H : BoundedMeasurableObs Cfg => H U) hP1
      change indObs B_slice hBs U * indObs B_slice hBs U -
          indObs B_slice hBs U * doobMarkovOp E (indObs B_slice hBs) U =
        indObs B_slice hBs U * doobMarkovOp E (indObs B_sliceᶜ hBs.compl) U
      by_cases hmem : U ∈ B_slice
      · simp only [indObs_apply, Set.indicator_of_mem hmem]
        linarith
      · simp only [indObs_apply, Set.indicator_of_notMem hmem, zero_mul, sub_self]
    rw [hdiff, doobMarkovOp_selfAdjoint]
    unfold l2Inner
    have hrew : (fun U => doobMarkovOp E (indObs B_slice hBs) U * indObs B_sliceᶜ hBs.compl U) =
        B_sliceᶜ.indicator (fun U => doobMarkovOp E (indObs B_slice hBs) U) := by
      funext U
      by_cases hU : U ∈ B_sliceᶜ <;> simp [indObs_apply, hU]
    rw [hrew, integral_indicator hBs.compl]
    calc
      ∫ U in B_sliceᶜ, doobMarkovOp E (indObs B_slice hBs) U ∂(groundStateMeasure E)
          ≤ ∫ _U in B_sliceᶜ, (1 : ℝ) ∂(groundStateMeasure E) := by
            refine integral_mono_of_nonneg
              (Eventually.of_forall fun U => doobMarkovOp_nonneg E (indObs_nonneg B_slice hBs) U)
              (integrable_const _) (Eventually.of_forall fun U => hP_le_one U)
      _ = (groundStateMeasure E).real B_sliceᶜ := by
            rw [← integral_indicator hBs.compl]
            exact integral_indicator_one (groundStateMeasure E) B_sliceᶜ hBs.compl
  refine ⟨heq, hle, fun hpos => ?_⟩
  have hlaw := vacuumThreeSliceLaw_threeSliceLaw E
  have hB_meas : (threeSliceLaw E).real B = (groundStateMeasure E).real B_slice := by
    have hm0 := hlaw.marg_0 (indObs B_slice hBs)
    have hL : ∫ p, indObs B_slice hBs (Y0 p) ∂(threeSliceLaw E) = (threeSliceLaw E).real B := by
      have hrew : (fun p : Cfg3 => indObs B_slice hBs (Y0 p)) = B.indicator (fun _ => (1 : ℝ)) := by
        funext p; by_cases hp : Y0 p ∈ B_slice <;> simp [indObs_apply, B, hp]
      rw [hrew, integral_indicator_one _ B hB]
    have hR : ∫ U, indObs B_slice hBs U ∂(groundStateMeasure E) =
        (groundStateMeasure E).real B_slice := by
      simp_rw [indObs_apply]
      exact integral_indicator_one (groundStateMeasure E) B_slice hBs
    rw [hL, hR] at hm0
    exact hm0
  calc
    killedLambdaK E B
        ≤ dirichletK E (indThreeSliceObs B hB) / (threeSliceLaw E).real B :=
          killedLambdaK_le_indicator E B hB (by rw [hB_meas]; exact hpos)
    _ ≤ (groundStateMeasure E).real B_sliceᶜ / (groundStateMeasure E).real B_slice := by
          rw [hB_meas]
          exact div_le_div_of_nonneg_right hle hpos.le

end MiddleSliceGuardrails

end

end MathIR.YM.SU2ThreeSlicePathShiftKilledBridge

#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.l2Inner_pathShiftFwd_eq_pathShiftBwd
#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.pathShiftSym_selfAdjoint
#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.integral_pathShiftSym
#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.dirichletK_nonneg
#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.dirichletK_liftMid_eq
#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.one_sub_liftedEigenval_eq
#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.pathShiftSym_liftedEigenObs
#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.condVar_liftedEigenObs_ae
#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.badAndTotalCondVar_liftedEigenObs_ratio_eq
#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.dirichletK_restrict_eigenObs
#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.dirichletK_restrict_liftedEigenObs
#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.killedLambdaK_nonneg
#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.killedLambdaK_le_rayleigh
#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.killedLambdaK_le_indicator
#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.dirichletK_indicator_beta_zero
#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.pathShiftSym_ind_middleSlice
#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.worstCase_offDiag_prob_eq_one
#print axioms MathIR.YM.SU2ThreeSlicePathShiftKilledBridge.dirichletK_ind_middleSlice_eq_and_le
