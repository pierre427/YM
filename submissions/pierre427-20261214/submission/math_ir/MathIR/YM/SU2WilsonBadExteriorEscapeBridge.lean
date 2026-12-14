/-
  MathIR/YM/SU2WilsonBadExteriorEscapeBridge.lean
  -----------------------------------------------
  P0 #1 (2026-12-02): Exact Middle-Slice Reduction, Two-Step Conditional Escape & Hitting
  Inequality on the Actual 4D `SU(2)` Wilson Stationary Law, Per-Scale Kernel-Ratio Instantiation
  with Explicit Volume-Exponential Constant `c_vol = 36`, and Quantitative Volume-Loss Blowup
  Identifying the First Two Unproved Wilson Inequalities (U1/U2)
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero `admit`,
  zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED on actual `VacuumThreeSliceLawWitness.threeSliceLaw E`,
  `CanonicalTransferOperatorVacuum.groundStateMeasure E`, `doobMarkovOp E`,
  `R2ZeroModeH2OddKineticResamplingBridge.twoStepJointExpect E`, and
  `SU2ThreeSliceBadExteriorVariance.wilsonGoodExterior L B m ε`):

  1. **Section 1 — Exact Middle-Slice Reduction of `wilsonGoodExterior` on `threeSliceLaw E`:**
     - `wilsonGoodSlice L B m ε s` and `wilsonBadSlice L B m ε s := (wilsonGoodSlice L B m ε s)ᶜ`.
     - `wilsonGoodExterior_eq_preimage_wilsonGoodSlice`:
       `wilsonGoodExterior L B m ε s = Y0 ⁻¹' (wilsonGoodSlice L B m ε s)`.
     - `measurableSet_wilsonGoodSlice` and `measurableSet_wilsonBadSlice`.
     - `weightedBadMass_wilson_eq_groundState_setIntegral`:
       `weightedBadMass E (wilsonGoodExterior L B m ε) f s =
         ∫ U in wilsonBadSlice L B m ε s, (f U) ^ 2 ∂(groundStateMeasure E)`.
     - `badProb_wilson_eq_groundState_measure`:
       `(threeSliceLaw E).real (wilsonGoodExterior L B m ε s)ᶜ =
         (groundStateMeasure E).real (wilsonBadSlice L B m ε s)`.

  2. **Section 2 — Exact Two-Step Conditional Escape & Hitting Identity on the Actual Wilson Law:**
     - `indObs G hG : BoundedMeasurableObs Cfg` (indicator of measurable `G`, valued in `[0, 1]`).
     - `twoStepEscapeProb E G hG U := ((doobMarkovOp E)^[2] (indObs G hG)) U` and
       `twoStepHitProb E G hG V := ((doobMarkovOp E)^[2] (indObs Gᶜ hG.compl)) V`.
     - `iterKernel_two_symm` and `twoStepJointExpect_symm` (exact Fubini symmetry of `twoStepJointExpect E`).
     - `twoStepJointExpect_indicator_left_right` and `twoStepJointExpect_indicator_right_left`:
       exact evaluation of indicator-weighted `twoStepJointExpect E` in terms of `((doobMarkovOp E)^[2])`.
     - `groundState_badMass_escape_hit_ineq`: for EVERY measurable `G : Set Cfg` and EVERY
       `f : BoundedMeasurableObs Cfg`,
       `∫ U in Gᶜ, (f U) ^ 2 * twoStepEscapeProb E G hG U ∂(groundStateMeasure E) ≤
         2 * (l2NormSq (groundStateMeasure E) f - l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) +
         2 * ∫ V in G, (f V) ^ 2 * twoStepHitProb E G hG V ∂(groundStateMeasure E)`.
     - `hasBadEscapeBound_wilson_of_twoStep_escape_hit` (and low-energy / fixed-physical-time
       corollaries `avgWeightedBadProb_wilson_le_of_twoStep_escape_hit`,
       `avgBadExteriorCondVar_wilson_le_of_twoStep_escape_hit`,
       `avgBadExteriorCondVar_wilson_fixedPhysicalTime_of_twoStep_escape_hit`):
       if `∀ s, ∀ U ∈ wilsonBadSlice L B m ε s, p_min ≤ twoStepEscapeProb ... U` (U2) and
       `∀ s, ∀ V ∈ wilsonGoodSlice L B m ε s, twoStepHitProb ... V ≤ q_max` (U1),
       then `HasBadEscapeBound E (wilsonGoodExterior L B m ε) (2 / p_min) q_max` holds.

  3. **Section 3 — Actual Per-Scale Wilson Instantiation & Explicit Volume-Exponential Loss (`c_vol = 36`):**
     - `twoStepProb_ge_exp_volume_mul_measure`:
       `Real.exp (-36 * |β| * (L : ℝ) ^ 3) * (groundStateMeasure E).real A ≤ ((doobMarkovOp E)^[2] (indObs A hA)) U`.
     - `twoStepProb_le_exp_volume_mul_measure`:
       `((doobMarkovOp E)^[2] (indObs A hA)) V ≤ Real.exp (36 * |β| * (L : ℝ) ^ 3) * (groundStateMeasure E).real A`.
     - `wilson_perScale_hasBadEscapeBound` and `wilson_perScale_escape_bound`:
       if `0 < p_good_min ≤ (groundStateMeasure E).real (wilsonGoodSlice ... s)` and
       `(groundStateMeasure E).real (wilsonBadSlice ... s) ≤ p_bad_max` for all `s`, then
       `avgWeightedBadProb E (wilsonGoodExterior L B m ε) f ≤
         (2 * Real.exp (36 * |β| * (L : ℝ) ^ 3) / p_good_min) *
           (γ + Real.exp (36 * |β| * (L : ℝ) ^ 3) * p_bad_max)`.

  4. **Section 4 — Quantitative Volume-Loss Blowup & First Two Unproved Wilson Inequalities (U1/U2):**
     - `wilson_perScale_escape_prefactor_blowup` and `wilson_perScale_escape_prefactor_blowup_of_inv_L`:
       for any fixed physical energy `E_max > 0`, any `p_good_min ∈ (0, 1]`, and any trajectory
       `(L_k, β_k, a_k)` with `Real.exp (36 * |β_k| * L_k ^ 3) * a_k → +∞` (in particular
       `a_k = 1 / L_k` with `|β_k| ≥ β₀ > 0` and `L_k → ∞`), the per-scale escape prefactor
       `(2 * Real.exp (36 * |β_k| * L_k ^ 3) / p_good_min) * (2 * E_max * a_k)` diverges to `+∞`
       (hence exceeds `1` eventually, making the kernel-ratio escape bound vacuous).
     - Exact first two unproved Wilson inequalities identified by Section 2:
       - **(U1) Cutoff-uniform hitting bound:** `sup_{V ∈ G_s} twoStepHitProb E G_s V ≤ q_max`
         with `q_max / p_min → 0`.
       - **(U2) Sub-`1/a` escape bound:** `inf_{U ∈ B_s} twoStepEscapeProb E G_s U ≥ p_min`
         with `a / p_min → 0`.
       Note that for the global all-exterior event `wilsonGoodSlice` (`∀ q` exterior plaquettes
       `≤ ε`), `twoStepEscapeProb` is a full-slice survival probability over `O(L^3)` plaquettes;
       if a cutoff-uniform escape bound is sought, this motivates block-localized or collar-localized
       bad events rather than the global all-exterior bad event.

  5. **Section 5 — Localized Conditional Least-Squares Predictor Inequality & Relative Endpoint
       (Cleanly Separated from Sections 2–3):**
     - `condVar_le_condExp_sub_sq_ae`: for any `m₁`-measurable `Z ∈ L²`,
       `Var[X; μ | m₁] ≤ᵐ[μ] μ[(X - Z)² | m₁]`.
     - `badExteriorCondVar_le_predResidual` and `avgBadExteriorCondVar_le_avgPredResidual`:
       using the `exteriorSigma L B m s`-measurable one-step predictor `Z(p) = (doobMarkovOp E f) p.1.1`,
       `∫ p in (Good s)ᶜ, Var(f(Y₀) | 𝒢_s) d(threeSliceLaw E) ≤
         ∫ p in (Good s)ᶜ, (f(Y₀) - (P f)(Y₋))² d(threeSliceLaw E)`.
     - `integral_predResidual_eq_oneStep_dirichlet`:
       exact unweighted prediction-residual identity at the Dirichlet scale,
       `∫ p, (f(Y₀) - (P f)(Y₋))² d(threeSliceLaw E) = ‖f‖₂² - ‖P f‖₂²`.
     - `avgBadExteriorCondVar_le_rel_of_predResidual_and_lowerComparator`:
       combines a localized prediction-residual fraction `η_res` with the missing lower comparator
       `c_cmp * (‖f‖₂² - ‖P f‖₂²) ≤ avgExteriorCondVar E B m f` (`0 < c_cmp`) to yield the exact
       relative endpoint `avgBadExteriorCondVar E B m Good f ≤ (η_res / c_cmp) * avgExteriorCondVar E B m f`.

  classification: derived_lemma (exact middle-slice reduction, two-step escape/hitting inequality
    on the actual 4D `SU(2)` Wilson law, per-scale kernel-ratio instantiation with `c_vol = 36`,
    quantitative volume-loss blowup identifying U1/U2, and localized conditional least-squares
    predictor inequality with exact Dirichlet-scale residual identity and relative endpoint).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT prove cutoff-uniform (U1) hitting or (U2) escape bounds at weak coupling `β(a) → ∞`
    for the 4D `SU(2)` Wilson transfer operator.
  - Does NOT prove `p_good_min > 0` or `p_bad_max → 0` for `wilsonGoodSlice` at weak coupling.
  - Does NOT prove the localized prediction-residual fraction `η_res` or the lower comparator
    `c_cmp * (‖f‖₂² - ‖P f‖₂²) ≤ avgExteriorCondVar E B m f` at weak coupling.
  - Does NOT prove the continuum 4D Yang–Mills mass gap (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CondVar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2LowEnergyBadExteriorNonconcentrationBridge
import MathIR.YM.R2ZeroModeH2OddKineticResamplingBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Topology
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.BridgeOneColorFactorization
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2LowEnergyBadExteriorNonconcentration
open MathIR.YM.R2ZeroModeH2OddWitnessVarianceBridge
open MathIR.YM.R2ZeroModeH2OddKineticResamplingBridge

namespace MathIR.YM.SU2WilsonBadExteriorEscape

noncomputable section

-- ============================================================================
-- Section 1: Exact Middle-Slice Reduction of `wilsonGoodExterior` on `threeSliceLaw E`
-- ============================================================================

section MiddleSliceReduction

variable {L B m : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)

/-- Middle-slice small-field Wilson good-exterior event for shift class `s`:
    every spatial plaquette whose 4 edges lie outside `activeBlockEdges L B m s`
    satisfies `1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q) ≤ ε`. -/
def wilsonGoodSlice (L B m : ℕ) [NeZero L] (ε : ℝ) (s : ShiftClass) :
    Set (SpatialConfig (spatialTorus3D L)) :=
  {U | ∀ q : (spatialTorus3D L).Plaq,
    (∀ k : Fin 4, plaqEdge (spatialTorus3D L) q k ∉ activeBlockEdges L B m s) →
    1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q) ≤ ε}

/-- Middle-slice bad-exterior event: complement of `wilsonGoodSlice L B m ε s`. -/
def wilsonBadSlice (L B m : ℕ) [NeZero L] (ε : ℝ) (s : ShiftClass) :
    Set (SpatialConfig (spatialTorus3D L)) :=
  (wilsonGoodSlice L B m ε s)ᶜ

/-- Exact preimage reduction of `wilsonGoodExterior` to `wilsonGoodSlice` via `Y0`. -/
lemma wilsonGoodExterior_eq_preimage_wilsonGoodSlice (L B m : ℕ) [NeZero L] (ε : ℝ)
    (s : ShiftClass) :
    wilsonGoodExterior L B m ε s = Y0 ⁻¹' (wilsonGoodSlice L B m ε s) := rfl

/-- `wilsonGoodSlice L B m ε s` is Borel measurable on `SpatialConfig (spatialTorus3D L)`. -/
lemma measurableSet_wilsonGoodSlice (L B m : ℕ) [NeZero L] (ε : ℝ) (s : ShiftClass) :
    MeasurableSet (wilsonGoodSlice L B m ε s) := by
  have hset : wilsonGoodSlice L B m ε s =
      ⋂ q ∈ {q : (spatialTorus3D L).Plaq |
          ∀ k : Fin 4, plaqEdge (spatialTorus3D L) q k ∉ activeBlockEdges L B m s},
        {U : SpatialConfig (spatialTorus3D L) |
          1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q) ≤ ε} := by
    ext U; simp [wilsonGoodSlice]
  rw [hset]
  refine MeasurableSet.biInter (Set.to_countable _) fun q _ => ?_
  have hcont : Continuous (fun U : SpatialConfig (spatialTorus3D L) =>
      1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q)) :=
    continuous_const.sub (continuous_halfReTr.comp (continuous_plaqHolonomy (spatialTorus3D L) q))
  exact (isClosed_le hcont continuous_const).measurableSet

/-- `wilsonBadSlice L B m ε s` is Borel measurable on `SpatialConfig (spatialTorus3D L)`. -/
lemma measurableSet_wilsonBadSlice (L B m : ℕ) [NeZero L] (ε : ℝ) (s : ShiftClass) :
    MeasurableSet (wilsonBadSlice L B m ε s) :=
  (measurableSet_wilsonGoodSlice L B m ε s).compl

/-- **Exact Middle-Slice Reduction of `weightedBadMass` for `wilsonGoodExterior`:**
    `weightedBadMass E (wilsonGoodExterior L B m ε) f s =
      ∫ U in wilsonBadSlice L B m ε s, (f U) ^ 2 ∂(groundStateMeasure E)`. -/
theorem weightedBadMass_wilson_eq_groundState_setIntegral
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ) (ε : ℝ)
    (f : BoundedMeasurableObs Cfg) (s : ShiftClass) :
    weightedBadMass E (wilsonGoodExterior L B m ε) f s =
      ∫ U in wilsonBadSlice L B m ε s, (f U) ^ 2 ∂(groundStateMeasure E) := by
  have hbad_meas : MeasurableSet (wilsonBadSlice L B m ε s) :=
    measurableSet_wilsonBadSlice L B m ε s
  have hext_meas : MeasurableSet (wilsonGoodExterior L B m ε s)ᶜ :=
    (exteriorSigma_le L B m s _ (measurableSet_wilsonGoodExterior L B m ε s)).compl
  obtain ⟨M, hM⟩ := f.bounded'
  let h : BoundedMeasurableObs Cfg :=
    { toFun := (wilsonBadSlice L B m ε s).indicator (fun U => (f U) ^ 2)
      measurable' := (f.measurable'.pow_const 2).indicator hbad_meas
      bounded' := ⟨M ^ 2, fun U => by
        by_cases hU : U ∈ wilsonBadSlice L B m ε s
        · simp only [Set.indicator_of_mem hU]
          rw [abs_of_nonneg (sq_nonneg (f U))]
          have h1 := hM U
          rw [← sq_abs (f U)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        · simp only [Set.indicator_of_notMem hU, abs_zero]
          exact sq_nonneg M⟩ }
  have hY0 := integral_threeSliceLaw_Y0 E h
  have hLHS : ∫ p, h (Y0 p) ∂(threeSliceLaw E) =
      weightedBadMass E (wilsonGoodExterior L B m ε) f s := by
    unfold weightedBadMass
    rw [← integral_indicator hext_meas]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have hmem : p ∈ (wilsonGoodExterior L B m ε s)ᶜ ↔ Y0 p ∈ wilsonBadSlice L B m ε s := Iff.rfl
    by_cases hp : p ∈ (wilsonGoodExterior L B m ε s)ᶜ
    · have hp' : Y0 p ∈ wilsonBadSlice L B m ε s := hmem.mp hp
      change (wilsonBadSlice L B m ε s).indicator (fun U => (f U) ^ 2) (Y0 p) = _
      rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp]
    · have hp' : Y0 p ∉ wilsonBadSlice L B m ε s := fun h' => hp (hmem.mpr h')
      change (wilsonBadSlice L B m ε s).indicator (fun U => (f U) ^ 2) (Y0 p) = _
      rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]
  have hRHS : ∫ U, h U ∂(groundStateMeasure E) =
      ∫ U in wilsonBadSlice L B m ε s, (f U) ^ 2 ∂(groundStateMeasure E) := by
    change ∫ U, (wilsonBadSlice L B m ε s).indicator (fun U => (f U) ^ 2) U
        ∂(groundStateMeasure E) = _
    exact integral_indicator hbad_meas
  rw [← hLHS, hY0, hRHS]

/-- **Exact Middle-Slice Reduction of Bad-Exterior Probability:**
    `(threeSliceLaw E).real (wilsonGoodExterior L B m ε s)ᶜ =
      (groundStateMeasure E).real (wilsonBadSlice L B m ε s)`. -/
theorem badProb_wilson_eq_groundState_measure
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ) (ε : ℝ) (s : ShiftClass) :
    (threeSliceLaw E).real (wilsonGoodExterior L B m ε s)ᶜ =
      (groundStateMeasure E).real (wilsonBadSlice L B m ε s) := by
  have h := weightedBadMass_wilson_eq_groundState_setIntegral E B m ε (1 : BoundedMeasurableObs Cfg) s
  unfold weightedBadMass at h
  have h1 : (fun p : ThreeSliceConfig (spatialTorus3D L) =>
      ((1 : BoundedMeasurableObs Cfg) (Y0 p)) ^ 2) = fun _ => (1 : ℝ) := by
    funext _; change (1 : ℝ) ^ 2 = 1; ring
  have h2 : (fun U : Cfg => ((1 : BoundedMeasurableObs Cfg) U) ^ 2) = fun _ => (1 : ℝ) := by
    funext _; change (1 : ℝ) ^ 2 = 1; ring
  rw [h1, h2, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  exact h

end MiddleSliceReduction

-- ============================================================================
-- Section 2: Exact Two-Step Conditional Escape & Hitting Identity on the
--            Actual Wilson Law
-- ============================================================================

section TwoStepEscapeHit

variable {L B m : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- Bounded measurable indicator observable `1_G` for any measurable set `G`. -/
def indObs {Ω : Type*} [MeasurableSpace Ω] (G : Set Ω) (hG : MeasurableSet G) :
    BoundedMeasurableObs Ω where
  toFun := G.indicator (fun _ => (1 : ℝ))
  measurable' := measurable_const.indicator hG
  bounded' := ⟨1, fun x => by
    by_cases hx : x ∈ G
    · simp [hx]
    · simp [hx]⟩

lemma indObs_apply {Ω : Type*} [MeasurableSpace Ω] (G : Set Ω) (hG : MeasurableSet G) (x : Ω) :
    indObs G hG x = G.indicator (fun _ => (1 : ℝ)) x := rfl

lemma indObs_nonneg {Ω : Type*} [MeasurableSpace Ω] (G : Set Ω) (hG : MeasurableSet G) (x : Ω) :
    0 ≤ indObs G hG x := by
  by_cases hx : x ∈ G <;> simp [indObs_apply, hx]

lemma indObs_le_one {Ω : Type*} [MeasurableSpace Ω] (G : Set Ω) (hG : MeasurableSet G) (x : Ω) :
    indObs G hG x ≤ 1 := by
  by_cases hx : x ∈ G <;> simp [indObs_apply, hx]

/-- Exact 2-step conditional escape probability from `U` into `G` under `doobMarkovOp E`. -/
def twoStepEscapeProb (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : Set Cfg) (hG : MeasurableSet G) (U : Cfg) : ℝ :=
  ((doobMarkovOp E)^[2] (indObs G hG)) U

/-- Exact 2-step conditional hitting probability of `Gᶜ` from `V` under `doobMarkovOp E`. -/
def twoStepHitProb (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : Set Cfg) (hG : MeasurableSet G) (V : Cfg) : ℝ :=
  ((doobMarkovOp E)^[2] (indObs Gᶜ hG.compl)) V

/-- Exact symmetry of the 2-step Wilson transfer kernel `iterKernel S β 2`. -/
lemma iterKernel_two_symm (S : SpatialSlice) (β : ℝ) (U V : SpatialConfig S) :
    iterKernel S β 2 U V = iterKernel S β 2 V U := by
  change ∫ W, wilsonTransferKernel S β U W * wilsonTransferKernel S β W V ∂(sliceHaar S) =
    ∫ W, wilsonTransferKernel S β V W * wilsonTransferKernel S β W U ∂(sliceHaar S)
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  dsimp only
  rw [wilsonTransferKernel_symm S β U W, wilsonTransferKernel_symm S β W V, mul_comm]

/-- Joint integrability of the 2-step Wilson weight times any bounded measurable `F : Cfg → Cfg → ℝ`
    on the product Haar measure `Measure.prod μL μL`. -/
private lemma twoStepWeight_mul_integrable_prod (E : PrincipalEigenpair (spatialTorus3D L) β)
    (F : Cfg → Cfg → ℝ) (hF_meas : Measurable (Function.uncurry F))
    {M : ℝ} (_hM : 0 ≤ M) (hF_bd : ∀ U V, |F U V| ≤ M) :
    Integrable (fun p : Cfg × Cfg =>
      ((E.r0) ^ 2)⁻¹ * E.ψ0 p.1 * iterKernel (spatialTorus3D L) β 2 p.1 p.2 *
        E.ψ0 p.2 * F p.1 p.2) (Measure.prod μL μL) := by
  rcases iterKernel_bounds_and_meas (spatialTorus3D L) β 2 (by omega) with ⟨hk_meas, hk_bd⟩
  rcases E.ψ0.nonneg_bound with ⟨Mψ, hMψ_nn, hMψ⟩
  have hmeas : Measurable (fun p : Cfg × Cfg =>
      ((E.r0) ^ 2)⁻¹ * E.ψ0 p.1 * iterKernel (spatialTorus3D L) β 2 p.1 p.2 *
        E.ψ0 p.2 * F p.1 p.2) :=
    ((((measurable_const.mul (E.ψ0.measurable'.comp measurable_fst)).mul hk_meas).mul
      (E.ψ0.measurable'.comp measurable_snd)).mul hF_meas)
  have hC_bd : ∀ p : Cfg × Cfg,
      ‖((E.r0) ^ 2)⁻¹ * E.ψ0 p.1 * iterKernel (spatialTorus3D L) β 2 p.1 p.2 *
        E.ψ0 p.2 * F p.1 p.2‖ ≤
      ((E.r0) ^ 2)⁻¹ * Mψ * (kernelCMax (spatialTorus3D L) |β|) ^ 2 * Mψ * M := by
    intro p
    rw [Real.norm_eq_abs]
    have hr_nn : 0 ≤ ((E.r0) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    have hk_nn : 0 ≤ iterKernel (spatialTorus3D L) β 2 p.1 p.2 :=
      le_trans (pow_nonneg (kernelCMin_pos (spatialTorus3D L) |β|).le 2) (hk_bd p.1 p.2).1
    have hψ1_nn : 0 ≤ E.ψ0 p.1 := (E.ψ0_pos p.1).le
    have hψ2_nn : 0 ≤ E.ψ0 p.2 := (E.ψ0_pos p.2).le
    have hw_nn : 0 ≤ ((E.r0) ^ 2)⁻¹ * E.ψ0 p.1 * iterKernel (spatialTorus3D L) β 2 p.1 p.2 *
        E.ψ0 p.2 := by positivity
    rw [abs_mul, abs_of_nonneg hw_nn]
    have hψ1_le : E.ψ0 p.1 ≤ Mψ := by
      have := hMψ p.1; rwa [abs_of_nonneg hψ1_nn] at this
    have hψ2_le : E.ψ0 p.2 ≤ Mψ := by
      have := hMψ p.2; rwa [abs_of_nonneg hψ2_nn] at this
    have hk_le : iterKernel (spatialTorus3D L) β 2 p.1 p.2 ≤
        (kernelCMax (spatialTorus3D L) |β|) ^ 2 := (hk_bd p.1 p.2).2
    have h1 : ((E.r0) ^ 2)⁻¹ * E.ψ0 p.1 ≤ ((E.r0) ^ 2)⁻¹ * Mψ :=
      mul_le_mul_of_nonneg_left hψ1_le hr_nn
    have h2 : ((E.r0) ^ 2)⁻¹ * E.ψ0 p.1 * iterKernel (spatialTorus3D L) β 2 p.1 p.2 ≤
        ((E.r0) ^ 2)⁻¹ * Mψ * (kernelCMax (spatialTorus3D L) |β|) ^ 2 :=
      mul_le_mul h1 hk_le hk_nn (mul_nonneg hr_nn hMψ_nn)
    have h3 : ((E.r0) ^ 2)⁻¹ * E.ψ0 p.1 * iterKernel (spatialTorus3D L) β 2 p.1 p.2 * E.ψ0 p.2 ≤
        ((E.r0) ^ 2)⁻¹ * Mψ * (kernelCMax (spatialTorus3D L) |β|) ^ 2 * Mψ :=
      mul_le_mul h2 hψ2_le hψ2_nn (by positivity)
    exact mul_le_mul h3 (hF_bd p.1 p.2) (abs_nonneg _) (by positivity)
  exact Integrable.of_bound hmeas.aestronglyMeasurable _ (Eventually.of_forall hC_bd)

/-- Exact inner evaluation of the 2-step Wilson integral kernel:
    `∫ V, (r0²)⁻¹ ψ0(U) K^{(2)}(U, V) ψ0(V) g(V) dμ_L(V) = (ψ0(U))² * ((P^[2]) g)(U)`. -/
private lemma twoStep_inner_eval_obs (E : PrincipalEigenpair (spatialTorus3D L) β)
    (U : Cfg) (g : BoundedMeasurableObs Cfg) :
    ∫ V, ((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
        E.ψ0 V * g V ∂μL =
      (E.ψ0 U) ^ 2 * ((doobMarkovOp E)^[2] g) U := by
  have hrew : (fun V => ((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
      E.ψ0 V * g V) =
      fun V => (((E.r0) ^ 2)⁻¹ * E.ψ0 U) *
        (iterKernel (spatialTorus3D L) β 2 U V * (E.ψ0 * g) V) := by
    funext V
    change _ = (((E.r0) ^ 2)⁻¹ * E.ψ0 U) * (iterKernel (spatialTorus3D L) β 2 U V *
      (E.ψ0 V * g V))
    ring
  rw [hrew, integral_const_mul, ← transferOp_pow_eq_iterKernel (spatialTorus3D L) β 2 (by omega)]
  have hpow : (((transferOp (spatialTorus3D L) β) ^ 2) (E.ψ0 * g)) U =
      transferOp (spatialTorus3D L) β (transferOp (spatialTorus3D L) β (E.ψ0 * g)) U := by
    rw [sq]; rfl
  rw [hpow]
  have hT2 : transferOpNorm E (transferOpNorm E (E.ψ0 * g)) U =
      ((E.r0) ^ 2)⁻¹ * transferOp (spatialTorus3D L) β (transferOp (spatialTorus3D L) β (E.ψ0 * g)) U := by
    unfold transferOpNorm
    simp only [LinearMap.smul_apply, map_smul, BoundedMeasurableObs.coe_smul]
    ring
  have hdoob : transferOpNorm E (transferOpNorm E (E.ψ0 * g)) U =
      E.ψ0 U * ((doobMarkovOp E)^[2] g) U := by
    rw [doobUnitary_intertwines, doobUnitary_intertwines]
    rfl
  have hstep : ((E.r0) ^ 2)⁻¹ * E.ψ0 U *
      transferOp (spatialTorus3D L) β (transferOp (spatialTorus3D L) β (E.ψ0 * g)) U =
      E.ψ0 U * (((E.r0) ^ 2)⁻¹ *
        transferOp (spatialTorus3D L) β (transferOp (spatialTorus3D L) β (E.ψ0 * g)) U) := by
    ring
  rw [hstep, ← hT2, hdoob]
  ring

/-- **Exact Symmetry of `twoStepJointExpect E`:**
    for every bounded measurable `F : Cfg → Cfg → ℝ`,
    `twoStepJointExpect E F = twoStepJointExpect E (fun U V => F V U)`. -/
theorem twoStepJointExpect_symm (E : PrincipalEigenpair (spatialTorus3D L) β)
    (F : Cfg → Cfg → ℝ) (hF_meas : Measurable (Function.uncurry F))
    {M : ℝ} (hM : 0 ≤ M) (hF_bd : ∀ U V, |F U V| ≤ M) :
    twoStepJointExpect E F = twoStepJointExpect E (fun U V => F V U) := by
  unfold twoStepJointExpect
  have hint := twoStepWeight_mul_integrable_prod E F hF_meas hM hF_bd
  rw [MeasureTheory.integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [iterKernel_two_symm (spatialTorus3D L) β U V]
  ring

/-- **Exact Left-Right Indicator Evaluation on `twoStepJointExpect E`:**
    for measurable `A, B : Set Cfg` and `F : BoundedMeasurableObs Cfg`,
    `twoStepJointExpect E (fun U V => A.indicator F U * B.indicator (fun _ => 1) V) =
      ∫ U in A, F U * ((doobMarkovOp E)^[2] (indObs B hB)) U ∂(groundStateMeasure E)`. -/
theorem twoStepJointExpect_indicator_left_right
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (A B : Set Cfg) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (F : BoundedMeasurableObs Cfg) :
    twoStepJointExpect E (fun U V => A.indicator F U * B.indicator (fun _ => (1 : ℝ)) V) =
      ∫ U in A, F U * ((doobMarkovOp E)^[2] (indObs B hB)) U ∂(groundStateMeasure E) := by
  unfold twoStepJointExpect
  have hinner : ∀ U : Cfg,
      ∫ V, ((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
          E.ψ0 V * (A.indicator F U * B.indicator (fun _ => (1 : ℝ)) V) ∂μL =
        (E.ψ0 U) ^ 2 * (A.indicator F U * ((doobMarkovOp E)^[2] (indObs B hB)) U) := by
    intro U
    have hrew : (fun V => ((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
        E.ψ0 V * (A.indicator F U * B.indicator (fun _ => (1 : ℝ)) V)) =
        fun V => A.indicator F U *
          (((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
            E.ψ0 V * (indObs B hB) V) := by
      funext V
      change _ = A.indicator F U *
        (((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
          E.ψ0 V * B.indicator (fun _ => (1 : ℝ)) V)
      ring
    rw [hrew, integral_const_mul, twoStep_inner_eval_obs E U (indObs B hB)]
    ring
  simp_rw [hinner]
  let g : BoundedMeasurableObs Cfg :=
    { toFun := fun U => A.indicator F U * ((doobMarkovOp E)^[2] (indObs B hB)) U
      measurable' := (F.measurable'.indicator hA).mul ((doobMarkovOp E)^[2] (indObs B hB)).measurable'
      bounded' := by
        obtain ⟨MF, hMF_nn, hMF⟩ := F.nonneg_bound
        obtain ⟨MG, hMG_nn, hMG⟩ := ((doobMarkovOp E)^[2] (indObs B hB)).nonneg_bound
        refine ⟨MF * MG, fun U => ?_⟩
        rw [abs_mul]
        have hA_le : |A.indicator F U| ≤ MF := by
          by_cases hU : U ∈ A
          · rw [Set.indicator_of_mem hU]; exact hMF U
          · rw [Set.indicator_of_notMem hU, abs_zero]; exact hMF_nn
        exact mul_le_mul hA_le (hMG U) (abs_nonneg _) hMF_nn }
  have hgs := integral_groundStateMeasure E g
  change ∫ U, (E.ψ0 U) ^ 2 * g U ∂μL = _
  rw [← hgs, ← integral_indicator hA]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change A.indicator F U * ((doobMarkovOp E)^[2] (indObs B hB)) U =
    A.indicator (fun U => F U * ((doobMarkovOp E)^[2] (indObs B hB)) U) U
  by_cases hU : U ∈ A <;> simp [hU]

/-- **Exact Right-Left Indicator Evaluation on `twoStepJointExpect E`:**
    by symmetry of `twoStepJointExpect E`,
    `twoStepJointExpect E (fun U V => A.indicator (fun _ => 1) U * B.indicator F V) =
      ∫ V in B, F V * ((doobMarkovOp E)^[2] (indObs A hA)) V ∂(groundStateMeasure E)`. -/
theorem twoStepJointExpect_indicator_right_left
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (A B : Set Cfg) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (F : BoundedMeasurableObs Cfg) :
    twoStepJointExpect E (fun U V => A.indicator (fun _ => (1 : ℝ)) U * B.indicator F V) =
      ∫ V in B, F V * ((doobMarkovOp E)^[2] (indObs A hA)) V ∂(groundStateMeasure E) := by
  obtain ⟨MF, hMF_nn, hMF⟩ := F.nonneg_bound
  have hmeas : Measurable (Function.uncurry
      (fun U V : Cfg => A.indicator (fun _ => (1 : ℝ)) U * B.indicator F V)) :=
    ((measurable_const.indicator hA).comp measurable_fst).mul
      ((F.measurable'.indicator hB).comp measurable_snd)
  have hbd : ∀ U V : Cfg, |A.indicator (fun _ => (1 : ℝ)) U * B.indicator F V| ≤ MF := by
    intro U V
    rw [abs_mul]
    have h1 : |A.indicator (fun _ => (1 : ℝ)) U| ≤ 1 := by
      by_cases hU : U ∈ A <;> simp [hU]
    have h2 : |B.indicator F V| ≤ MF := by
      by_cases hV : V ∈ B
      · rw [Set.indicator_of_mem hV]; exact hMF V
      · rw [Set.indicator_of_notMem hV, abs_zero]; exact hMF_nn
    calc |A.indicator (fun _ => (1 : ℝ)) U| * |B.indicator F V|
        ≤ 1 * MF := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = MF := one_mul MF
  rw [twoStepJointExpect_symm E _ hmeas hMF_nn hbd]
  have hcomm : (fun U V : Cfg => A.indicator (fun _ => (1 : ℝ)) V * B.indicator F U) =
      fun U V => B.indicator F U * A.indicator (fun _ => (1 : ℝ)) V := by
    funext U V; ring
  rw [hcomm]
  exact twoStepJointExpect_indicator_left_right E B A hB hA F

/-- Helper: monotonicity of `twoStepJointExpect E` for bounded measurable integrands. -/
private lemma twoStepJointExpect_mono (E : PrincipalEigenpair (spatialTorus3D L) β)
    (F₁ F₂ : Cfg → Cfg → ℝ)
    (hF1_meas : Measurable (Function.uncurry F₁)) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hF1_bd : ∀ U V, |F₁ U V| ≤ M₁)
    (hF2_meas : Measurable (Function.uncurry F₂)) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hF2_bd : ∀ U V, |F₂ U V| ≤ M₂)
    (hle : ∀ U V, F₁ U V ≤ F₂ U V) :
    twoStepJointExpect E F₁ ≤ twoStepJointExpect E F₂ := by
  have hint1 := twoStepWeight_mul_integrable_prod E F₁ hF1_meas hM₁ hF1_bd
  have hint2 := twoStepWeight_mul_integrable_prod E F₂ hF2_meas hM₂ hF2_bd
  unfold twoStepJointExpect
  rw [← MeasureTheory.integral_prod _ hint1, ← MeasureTheory.integral_prod _ hint2]
  refine integral_mono hint1 hint2 fun p => ?_
  have hw_nn : 0 ≤ ((E.r0) ^ 2)⁻¹ * E.ψ0 p.1 * iterKernel (spatialTorus3D L) β 2 p.1 p.2 *
      E.ψ0 p.2 := by
    have hk_nn : 0 ≤ iterKernel (spatialTorus3D L) β 2 p.1 p.2 :=
      le_trans (pow_nonneg (kernelCMin_pos (spatialTorus3D L) |β|).le 2)
        ((iterKernel_bounds_and_meas (spatialTorus3D L) β 2 (by omega)).2 p.1 p.2).1
    have hψ1 : 0 ≤ E.ψ0 p.1 := (E.ψ0_pos p.1).le
    have hψ2 : 0 ≤ E.ψ0 p.2 := (E.ψ0_pos p.2).le
    positivity
  exact mul_le_mul_of_nonneg_left (hle p.1 p.2) hw_nn

/-- Helper: additivity of `twoStepJointExpect E` for bounded measurable integrands. -/
private lemma twoStepJointExpect_add (E : PrincipalEigenpair (spatialTorus3D L) β)
    (F₁ F₂ : Cfg → Cfg → ℝ)
    (hF1_meas : Measurable (Function.uncurry F₁)) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hF1_bd : ∀ U V, |F₁ U V| ≤ M₁)
    (hF2_meas : Measurable (Function.uncurry F₂)) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hF2_bd : ∀ U V, |F₂ U V| ≤ M₂) :
    twoStepJointExpect E (fun U V => F₁ U V + F₂ U V) =
      twoStepJointExpect E F₁ + twoStepJointExpect E F₂ := by
  have hint1 := twoStepWeight_mul_integrable_prod E F₁ hF1_meas hM₁ hF1_bd
  have hint2 := twoStepWeight_mul_integrable_prod E F₂ hF2_meas hM₂ hF2_bd
  have hsum_meas : Measurable (Function.uncurry (fun U V => F₁ U V + F₂ U V)) :=
    hF1_meas.add hF2_meas
  have hsum_bd : ∀ U V, |F₁ U V + F₂ U V| ≤ M₁ + M₂ := fun U V =>
    (abs_add_le _ _).trans (add_le_add (hF1_bd U V) (hF2_bd U V))
  have hint12 := twoStepWeight_mul_integrable_prod E (fun U V => F₁ U V + F₂ U V)
    hsum_meas (add_nonneg hM₁ hM₂) hsum_bd
  unfold twoStepJointExpect
  rw [← MeasureTheory.integral_prod _ hint12, ← MeasureTheory.integral_prod _ hint1,
    ← MeasureTheory.integral_prod _ hint2, ← integral_add hint1 hint2]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  ring

/-- Helper: scalar multiplication of `twoStepJointExpect E`. -/
private lemma twoStepJointExpect_const_mul (E : PrincipalEigenpair (spatialTorus3D L) β)
    (c : ℝ) (F : Cfg → Cfg → ℝ) :
    twoStepJointExpect E (fun U V => c * F U V) = c * twoStepJointExpect E F := by
  unfold twoStepJointExpect
  have h1 : ∀ U : Cfg,
      ∫ V, ((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
          E.ψ0 V * (c * F U V) ∂μL =
        c * ∫ V, ((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
          E.ψ0 V * F U V ∂μL := by
    intro U
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    ring
  simp_rw [h1, integral_const_mul]

/-- **Exact Actual-Wilson Escape/Hitting Inequality:**
    For EVERY measurable `G : Set Cfg` and EVERY `f : BoundedMeasurableObs Cfg`,
    `∫ U in Gᶜ, (f U) ^ 2 * twoStepEscapeProb E G hG U ∂(groundStateMeasure E) ≤
      2 * (l2NormSq (groundStateMeasure E) f - l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) +
      2 * ∫ V in G, (f V) ^ 2 * twoStepHitProb E G hG V ∂(groundStateMeasure E)`. -/
theorem groundState_badMass_escape_hit_ineq
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : Set Cfg) (hG : MeasurableSet G) (f : BoundedMeasurableObs Cfg) :
    ∫ U in Gᶜ, (f U) ^ 2 * twoStepEscapeProb E G hG U ∂(groundStateMeasure E) ≤
      2 * (l2NormSq (groundStateMeasure E) f -
          l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) +
      2 * ∫ V in G, (f V) ^ 2 * twoStepHitProb E G hG V ∂(groundStateMeasure E) := by
  obtain ⟨M, hM_nn, hM⟩ := f.nonneg_bound
  have hG_c : MeasurableSet Gᶜ := hG.compl
  let F_lhs : Cfg → Cfg → ℝ :=
    fun U V => Gᶜ.indicator (fun x => (f x) ^ 2) U * G.indicator (fun _ => (1 : ℝ)) V
  let F_diff_bg : Cfg → Cfg → ℝ :=
    fun U V => Gᶜ.indicator (fun _ => (1 : ℝ)) U * G.indicator (fun _ => (1 : ℝ)) V *
      (f U - f V) ^ 2
  let F_diff_gb : Cfg → Cfg → ℝ :=
    fun U V => G.indicator (fun _ => (1 : ℝ)) U * Gᶜ.indicator (fun _ => (1 : ℝ)) V *
      (f U - f V) ^ 2
  let F_diff : Cfg → Cfg → ℝ := fun U V => (f U - f V) ^ 2
  let F_hit : Cfg → Cfg → ℝ :=
    fun U V => Gᶜ.indicator (fun _ => (1 : ℝ)) U * G.indicator (fun x => (f x) ^ 2) V
  have hmeas_lhs : Measurable (Function.uncurry F_lhs) :=
    (((f.measurable'.pow_const 2).indicator hG_c).comp measurable_fst).mul
      ((measurable_const.indicator hG).comp measurable_snd)
  have hbd_lhs : ∀ U V, |F_lhs U V| ≤ M ^ 2 := fun U V => by
    by_cases hU : U ∈ Gᶜ <;> by_cases hV : V ∈ G <;> simp [F_lhs, hU, hV, sq_nonneg M]
    rw [← sq_abs (f U)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM U) 2
  have hmeas_diff : Measurable (Function.uncurry F_diff) :=
    ((f.measurable'.comp measurable_fst).sub (f.measurable'.comp measurable_snd)).pow_const 2
  have hbd_diff : ∀ U V, |F_diff U V| ≤ (2 * M) ^ 2 := fun U V => by
    change |(f U - f V) ^ 2| ≤ (2 * M) ^ 2
    rw [abs_of_nonneg (sq_nonneg (f U - f V))]
    have h1 : |f U - f V| ≤ 2 * M := by
      calc |f U - f V| ≤ |f U| + |f V| := abs_sub _ _
        _ ≤ M + M := add_le_add (hM U) (hM V)
        _ = 2 * M := by ring
    rw [← sq_abs (f U - f V)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hmeas_bg : Measurable (Function.uncurry F_diff_bg) :=
    (((measurable_const.indicator hG_c).comp measurable_fst).mul
      ((measurable_const.indicator hG).comp measurable_snd)).mul hmeas_diff
  have hbd_bg : ∀ U V, |F_diff_bg U V| ≤ (2 * M) ^ 2 := fun U V => by
    by_cases hU : U ∈ Gᶜ <;> by_cases hV : V ∈ G <;>
      simp [F_diff_bg, hU, hV, sq_nonneg (2 * M)]
    simpa [F_diff] using hbd_diff U V
  have hmeas_gb : Measurable (Function.uncurry F_diff_gb) :=
    (((measurable_const.indicator hG).comp measurable_fst).mul
      ((measurable_const.indicator hG_c).comp measurable_snd)).mul hmeas_diff
  have hbd_gb : ∀ U V, |F_diff_gb U V| ≤ (2 * M) ^ 2 := fun U V => by
    by_cases hU : U ∈ G <;> by_cases hV : V ∈ Gᶜ <;>
      simp [F_diff_gb, hU, hV, sq_nonneg (2 * M)]
    simpa [F_diff] using hbd_diff U V
  have hmeas_hit : Measurable (Function.uncurry F_hit) :=
    ((measurable_const.indicator hG_c).comp measurable_fst).mul
      (((f.measurable'.pow_const 2).indicator hG).comp measurable_snd)
  have hbd_hit : ∀ U V, |F_hit U V| ≤ M ^ 2 := fun U V => by
    by_cases hU : U ∈ Gᶜ <;> by_cases hV : V ∈ G <;> simp [F_hit, hU, hV, sq_nonneg M]
    rw [← sq_abs (f V)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM V) 2
  -- Step 1: Pointwise bound `F_lhs ≤ 2 * F_diff_bg + 2 * F_hit`
  have hpt1 : ∀ U V, F_lhs U V ≤ 2 * F_diff_bg U V + 2 * F_hit U V := by
    intro U V
    by_cases hU : U ∈ Gᶜ <;> by_cases hV : V ∈ G
    · simp only [F_lhs, F_diff_bg, F_hit, Set.indicator_of_mem hU, Set.indicator_of_mem hV]
      nlinarith [sq_nonneg (f U - 2 * f V)]
    · simp [F_lhs, F_diff_bg, F_hit, hU, hV]
    · simp [F_lhs, F_diff_bg, F_hit, hU, hV]
    · simp [F_lhs, F_diff_bg, F_hit, hU, hV]
  have hstep1 : twoStepJointExpect E F_lhs ≤
      2 * twoStepJointExpect E F_diff_bg + 2 * twoStepJointExpect E F_hit := by
    have hmeas_2bg : Measurable (Function.uncurry (fun U V => 2 * F_diff_bg U V)) :=
      measurable_const.mul hmeas_bg
    have hmeas_2hit : Measurable (Function.uncurry (fun U V => 2 * F_hit U V)) :=
      measurable_const.mul hmeas_hit
    have hbd_2bg : ∀ U V, |2 * F_diff_bg U V| ≤ 2 * (2 * M) ^ 2 := fun U V => by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hbd_bg U V) (by norm_num)
    have hbd_2hit : ∀ U V, |2 * F_hit U V| ≤ 2 * M ^ 2 := fun U V => by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hbd_hit U V) (by norm_num)
    have hmono := twoStepJointExpect_mono E F_lhs (fun U V => 2 * F_diff_bg U V + 2 * F_hit U V)
      hmeas_lhs (sq_nonneg M) hbd_lhs
      (hmeas_2bg.add hmeas_2hit)
      (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg (2 * M)))
        (mul_nonneg (by norm_num) (sq_nonneg M)))
      (fun U V => (abs_add_le _ _).trans (add_le_add (hbd_2bg U V) (hbd_2hit U V)))
      hpt1
    have hadd := twoStepJointExpect_add E
      (fun U V => 2 * F_diff_bg U V) (fun U V => 2 * F_hit U V)
      hmeas_2bg (mul_nonneg (by norm_num) (sq_nonneg (2 * M))) hbd_2bg
      hmeas_2hit (mul_nonneg (by norm_num) (sq_nonneg M)) hbd_2hit
    rw [hadd, twoStepJointExpect_const_mul, twoStepJointExpect_const_mul] at hmono
    exact hmono
  -- Step 2: Symmetry `twoStepJointExpect E F_diff_bg = twoStepJointExpect E F_diff_gb`
  --         and disjointness `F_diff_bg + F_diff_gb ≤ F_diff`
  have hsymm : twoStepJointExpect E F_diff_bg = twoStepJointExpect E F_diff_gb := by
    rw [twoStepJointExpect_symm E F_diff_bg hmeas_bg (sq_nonneg (2 * M)) hbd_bg]
    have heq : (fun U V => F_diff_bg V U) = F_diff_gb := by
      funext U V
      simp only [F_diff_bg, F_diff_gb]
      ring
    rw [heq]
  have hpt2 : ∀ U V, F_diff_bg U V + F_diff_gb U V ≤ F_diff U V := by
    intro U V
    by_cases hU : U ∈ G <;> by_cases hV : V ∈ G
    · have hUc : U ∉ Gᶜ := fun h => h hU
      have hVc : V ∉ Gᶜ := fun h => h hV
      simp [F_diff_bg, F_diff_gb, F_diff, hU, hV, hUc, hVc, sq_nonneg]
    · have hUc : U ∉ Gᶜ := fun h => h hU
      have hVc : V ∈ Gᶜ := hV
      simp [F_diff_bg, F_diff_gb, F_diff, hU, hV, hUc, hVc]
    · have hUc : U ∈ Gᶜ := hU
      have hVc : V ∉ Gᶜ := fun h => h hV
      simp [F_diff_bg, F_diff_gb, F_diff, hU, hV, hUc, hVc]
    · have hUc : U ∈ Gᶜ := hU
      have hVc : V ∈ Gᶜ := hV
      simp [F_diff_bg, F_diff_gb, F_diff, hU, hV, hUc, hVc, sq_nonneg]
  have hstep2 : 2 * twoStepJointExpect E F_diff_bg ≤ twoStepJointExpect E F_diff := by
    have hadd := twoStepJointExpect_add E F_diff_bg F_diff_gb hmeas_bg (sq_nonneg (2 * M)) hbd_bg
      hmeas_gb (sq_nonneg (2 * M)) hbd_gb
    have hmono := twoStepJointExpect_mono E (fun U V => F_diff_bg U V + F_diff_gb U V) F_diff
      (hmeas_bg.add hmeas_gb)
      (add_nonneg (sq_nonneg (2 * M)) (sq_nonneg (2 * M)))
      (fun U V => (abs_add_le _ _).trans (add_le_add (hbd_bg U V) (hbd_gb U V)))
      hmeas_diff (sq_nonneg (2 * M)) hbd_diff hpt2
    rw [hadd, ← hsymm] at hmono
    linarith
  -- Step 3: Evaluate LHS via `twoStepJointExpect_indicator_left_right`,
  --         F_hit via `twoStepJointExpect_indicator_right_left`,
  --         and F_diff via `oneStep_dirichlet_eq_half_twoStep_diff_sq`.
  have hLHS_eq : twoStepJointExpect E F_lhs =
      ∫ U in Gᶜ, (f U) ^ 2 * twoStepEscapeProb E G hG U ∂(groundStateMeasure E) :=
    twoStepJointExpect_indicator_left_right E Gᶜ G hG_c hG (f.pow 2)
  have hHit_eq : twoStepJointExpect E F_hit =
      ∫ V in G, (f V) ^ 2 * twoStepHitProb E G hG V ∂(groundStateMeasure E) :=
    twoStepJointExpect_indicator_right_left E Gᶜ G hG_c hG (f.pow 2)
  have hDir := oneStep_dirichlet_eq_half_twoStep_diff_sq E f
  rw [hLHS_eq, hHit_eq] at hstep1
  change l2NormSq (groundStateMeasure E) f - l2NormSq (groundStateMeasure E) (doobMarkovOp E f) =
    (1 / 2 : ℝ) * twoStepJointExpect E F_diff at hDir
  linarith

/-- **Route B Deduction from Two-Step Escape (U2) and Hitting (U1) on `wilsonGoodSlice`:**
    If `0 < p_min`, `0 ≤ q_max`, and for every shift class `s : ShiftClass`:
    - **(U2)** `∀ U ∈ wilsonBadSlice L B m ε s, p_min ≤ twoStepEscapeProb E (wilsonGoodSlice L B m ε s) _ U`,
    - **(U1)** `∀ V ∈ wilsonGoodSlice L B m ε s, twoStepHitProb E (wilsonGoodSlice L B m ε s) _ V ≤ q_max`,
    then `HasBadEscapeBound E (wilsonGoodExterior L B m ε) (2 / p_min) q_max` holds. -/
theorem hasBadEscapeBound_wilson_of_twoStep_escape_hit
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ) (ε : ℝ)
    {p_min q_max : ℝ} (hp : 0 < p_min) (hq : 0 ≤ q_max)
    (hEsc : ∀ s : ShiftClass, ∀ U ∈ wilsonBadSlice L B m ε s,
      p_min ≤ twoStepEscapeProb E (wilsonGoodSlice L B m ε s)
        (measurableSet_wilsonGoodSlice L B m ε s) U)
    (hHit : ∀ s : ShiftClass, ∀ V ∈ wilsonGoodSlice L B m ε s,
      twoStepHitProb E (wilsonGoodSlice L B m ε s)
        (measurableSet_wilsonGoodSlice L B m ε s) V ≤ q_max) :
    HasBadEscapeBound E (wilsonGoodExterior L B m ε) (2 / p_min) q_max := by
  intro f
  have hper : ∀ s : ShiftClass,
      weightedBadMass E (wilsonGoodExterior L B m ε) f s ≤
        (2 / p_min) * ((l2NormSq (groundStateMeasure E) f -
            l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) +
          q_max * l2NormSq (groundStateMeasure E) f) := by
    intro s
    set Gs := wilsonGoodSlice L B m ε s
    have hGs : MeasurableSet Gs := measurableSet_wilsonGoodSlice L B m ε s
    have h1 := groundState_badMass_escape_hit_ineq E Gs hGs f
    have hLHS_lo :
        p_min * weightedBadMass E (wilsonGoodExterior L B m ε) f s ≤
          ∫ U in Gsᶜ, (f U) ^ 2 * twoStepEscapeProb E Gs hGs U ∂(groundStateMeasure E) := by
      rw [weightedBadMass_wilson_eq_groundState_setIntegral E B m ε f s, ← integral_const_mul]
      have hint1 : IntegrableOn (fun U => p_min * (f U) ^ 2) Gsᶜ (groundStateMeasure E) :=
        (((f.pow 2).integrable (groundStateMeasure E)).const_mul p_min).integrableOn
      have hint2 : IntegrableOn (fun U => (f U) ^ 2 * twoStepEscapeProb E Gs hGs U) Gsᶜ
          (groundStateMeasure E) :=
        (((f.pow 2) * ((doobMarkovOp E)^[2] (indObs Gs hGs))).integrable
          (groundStateMeasure E)).integrableOn
      refine setIntegral_mono_on hint1 hint2 hGs.compl fun U hU => ?_
      have he : p_min ≤ twoStepEscapeProb E Gs hGs U := hEsc s U hU
      calc p_min * (f U) ^ 2 = (f U) ^ 2 * p_min := by ring
        _ ≤ (f U) ^ 2 * twoStepEscapeProb E Gs hGs U :=
            mul_le_mul_of_nonneg_left he (sq_nonneg _)
    have hHit_hi :
        ∫ V in Gs, (f V) ^ 2 * twoStepHitProb E Gs hGs V ∂(groundStateMeasure E) ≤
          q_max * l2NormSq (groundStateMeasure E) f := by
      have hint1 : IntegrableOn (fun V => (f V) ^ 2 * twoStepHitProb E Gs hGs V) Gs
          (groundStateMeasure E) :=
        (((f.pow 2) * ((doobMarkovOp E)^[2] (indObs Gsᶜ hGs.compl))).integrable
          (groundStateMeasure E)).integrableOn
      have hint2 : IntegrableOn (fun V => q_max * (f V) ^ 2) Gs (groundStateMeasure E) :=
        (((f.pow 2).integrable (groundStateMeasure E)).const_mul q_max).integrableOn
      have hstep : ∫ V in Gs, (f V) ^ 2 * twoStepHitProb E Gs hGs V ∂(groundStateMeasure E) ≤
          ∫ V in Gs, q_max * (f V) ^ 2 ∂(groundStateMeasure E) := by
        refine setIntegral_mono_on hint1 hint2 hGs fun V hV => ?_
        have hh : twoStepHitProb E Gs hGs V ≤ q_max := hHit s V hV
        calc (f V) ^ 2 * twoStepHitProb E Gs hGs V
            ≤ (f V) ^ 2 * q_max := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
          _ = q_max * (f V) ^ 2 := by ring
      have hset : ∫ V in Gs, q_max * (f V) ^ 2 ∂(groundStateMeasure E) ≤
          q_max * l2NormSq (groundStateMeasure E) f := by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ hq
        exact setIntegral_le_integral ((f.pow 2).integrable (groundStateMeasure E))
          (Eventually.of_forall fun _ => sq_nonneg _)
      exact hstep.trans hset
    have hmul_le :
        p_min * weightedBadMass E (wilsonGoodExterior L B m ε) f s ≤
          2 * ((l2NormSq (groundStateMeasure E) f -
              l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) +
            q_max * l2NormSq (groundStateMeasure E) f) := by
      linarith
    have hdiv := (le_div_iff₀ hp).mpr (by linarith :
      weightedBadMass E (wilsonGoodExterior L B m ε) f s * p_min ≤
        2 * ((l2NormSq (groundStateMeasure E) f -
            l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) +
          q_max * l2NormSq (groundStateMeasure E) f))
    simpa [div_mul_eq_mul_div] using hdiv
  have hsum : ∑ s : ShiftClass, weightedBadMass E (wilsonGoodExterior L B m ε) f s ≤
      8 * ((2 / p_min) * ((l2NormSq (groundStateMeasure E) f -
          l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) +
        q_max * l2NormSq (groundStateMeasure E) f)) := by
    calc ∑ s : ShiftClass, weightedBadMass E (wilsonGoodExterior L B m ε) f s
        ≤ ∑ _s : ShiftClass,
            ((2 / p_min) * ((l2NormSq (groundStateMeasure E) f -
                l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) +
              q_max * l2NormSq (groundStateMeasure E) f)) :=
          Finset.sum_le_sum fun s _ => hper s
      _ = 8 * ((2 / p_min) * ((l2NormSq (groundStateMeasure E) f -
            l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) +
          q_max * l2NormSq (groundStateMeasure E) f)) := by
          simp [ShiftClass]
  linarith

/-- Low-energy weighted bad-exterior probability bound from two-step escape (U2) and hitting (U1). -/
theorem avgWeightedBadProb_wilson_le_of_twoStep_escape_hit
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ) (ε : ℝ)
    {p_min q_max γ : ℝ} (hp : 0 < p_min) (hq : 0 ≤ q_max)
    (hEsc : ∀ s : ShiftClass, ∀ U ∈ wilsonBadSlice L B m ε s,
      p_min ≤ twoStepEscapeProb E (wilsonGoodSlice L B m ε s)
        (measurableSet_wilsonGoodSlice L B m ε s) U)
    (hHit : ∀ s : ShiftClass, ∀ V ∈ wilsonGoodSlice L B m ε s,
      twoStepHitProb E (wilsonGoodSlice L B m ε s)
        (measurableSet_wilsonGoodSlice L B m ε s) V ≤ q_max)
    {f : BoundedMeasurableObs Cfg}
    (hLE : IsLowEnergyDirichlet E γ f)
    (hf_pos : 0 < l2NormSq (groundStateMeasure E) f) :
    avgWeightedBadProb E (wilsonGoodExterior L B m ε) f ≤ (2 / p_min) * (γ + q_max) :=
  avgWeightedBadProb_le_of_escape_bound E (wilsonGoodExterior L B m ε)
    (div_nonneg (by norm_num) hp.le)
    (hasBadEscapeBound_wilson_of_twoStep_escape_hit E B m ε hp hq hEsc hHit)
    hLE hf_pos

/-- Low-energy bad-exterior conditional-variance bound from two-step escape (U2) and hitting (U1). -/
theorem avgBadExteriorCondVar_wilson_le_of_twoStep_escape_hit
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ) (ε : ℝ)
    {p_min q_max γ : ℝ} (hp : 0 < p_min) (hq : 0 ≤ q_max)
    (hEsc : ∀ s : ShiftClass, ∀ U ∈ wilsonBadSlice L B m ε s,
      p_min ≤ twoStepEscapeProb E (wilsonGoodSlice L B m ε s)
        (measurableSet_wilsonGoodSlice L B m ε s) U)
    (hHit : ∀ s : ShiftClass, ∀ V ∈ wilsonGoodSlice L B m ε s,
      twoStepHitProb E (wilsonGoodSlice L B m ε s)
        (measurableSet_wilsonGoodSlice L B m ε s) V ≤ q_max)
    {f : BoundedMeasurableObs Cfg}
    (hLE : IsLowEnergyDirichlet E γ f) :
    avgBadExteriorCondVar E B m (wilsonGoodExterior L B m ε) f ≤
      (2 / p_min) * (γ + q_max) * l2NormSq (groundStateMeasure E) f :=
  avgBadExteriorCondVar_wilson_le_of_escape_bound E B m ε
    (div_nonneg (by norm_num) hp.le)
    (hasBadEscapeBound_wilson_of_twoStep_escape_hit E B m ε hp hq hEsc hHit)
    hLE

/-- Fixed-physical-time specialization (`γ = 1 - exp(-2 E_max a) ≤ 2 E_max a`) of
    `avgBadExteriorCondVar_wilson_le_of_twoStep_escape_hit`. -/
theorem avgBadExteriorCondVar_wilson_fixedPhysicalTime_of_twoStep_escape_hit
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ) (ε : ℝ)
    {p_min q_max E_max a : ℝ} (hp : 0 < p_min) (hq : 0 ≤ q_max)
    (hEsc : ∀ s : ShiftClass, ∀ U ∈ wilsonBadSlice L B m ε s,
      p_min ≤ twoStepEscapeProb E (wilsonGoodSlice L B m ε s)
        (measurableSet_wilsonGoodSlice L B m ε s) U)
    (hHit : ∀ s : ShiftClass, ∀ V ∈ wilsonGoodSlice L B m ε s,
      twoStepHitProb E (wilsonGoodSlice L B m ε s)
        (measurableSet_wilsonGoodSlice L B m ε s) V ≤ q_max)
    {f : BoundedMeasurableObs Cfg}
    (hLE : IsLowEnergyDirichlet E (1 - Real.exp (-2 * E_max * a)) f) :
    avgBadExteriorCondVar E B m (wilsonGoodExterior L B m ε) f ≤
      (2 / p_min) * (2 * E_max * a + q_max) * l2NormSq (groundStateMeasure E) f :=
  routeB_fixedPhysicalTime_scaling E B m (wilsonGoodExterior L B m ε)
    (fun s => measurableSet_wilsonGoodExterior L B m ε s)
    (div_nonneg (by norm_num) hp.le)
    (hasBadEscapeBound_wilson_of_twoStep_escape_hit E B m ε hp hq hEsc hHit)
    hLE

end TwoStepEscapeHit

-- ============================================================================
-- Section 3: Actual Per-Scale Wilson Instantiation & Explicit Volume-Exponential
--            Loss (`c_vol = 36`)
-- ============================================================================

section PerScaleWilsonInstantiation

variable {L B m : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

private lemma card_plaq_add_edge_torus_escape :
    (Fintype.card (spatialTorus3D L).Plaq : ℝ) + (Fintype.card (spatialTorus3D L).Edge : ℝ) =
      6 * (L : ℝ) ^ 3 := by
  have hp : Fintype.card (spatialTorus3D L).Plaq = 3 * L ^ 3 := by
    change Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have he : Fintype.card (spatialTorus3D L).Edge = 3 * L ^ 3 := by
    change Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hp, he]
  push_cast
  ring

/-- Two-sided kernel ratio sandwich for the 2-step Doob transition density relative to `groundStateMeasure E`:
    `exp(-36 |β| L^3) ≤ K^{(2)}(U, V) / (r0² ψ0(U) ψ0(V)) ≤ exp(36 |β| L^3)`
    (in fact the lower bound is `exp(-24 |β| L^3) ≥ exp(-36 |β| L^3)` and the upper bound is
    `exp(36 |β| L^3)` via `cmin / cmax ≤ (∫ ψ0)² ≤ 1`). -/
private lemma twoStep_density_ratio_sandwich
    (E : PrincipalEigenpair (spatialTorus3D L) β) (U V : Cfg) :
    Real.exp (-36 * |β| * (L : ℝ) ^ 3) ≤
        iterKernel (spatialTorus3D L) β 2 U V / ((E.r0) ^ 2 * E.ψ0 U * E.ψ0 V) ∧
      iterKernel (spatialTorus3D L) β 2 U V / ((E.r0) ^ 2 * E.ψ0 U * E.ψ0 V) ≤
        Real.exp (36 * |β| * (L : ℝ) ^ 3) := by
  let S := spatialTorus3D L
  set cmin := kernelCMin S |β|
  set cmax := kernelCMax S |β|
  have hcmin : 0 < cmin := kernelCMin_pos S |β|
  have hcmax : 0 < cmax := kernelCMax_pos S |β|
  set I1 : ℝ := ∫ W, E.ψ0 W ∂μL
  have hI1_pos : 0 < I1 := by
    have hle : E.m_ψ ≤ I1 := by
      calc E.m_ψ = ∫ _W, E.m_ψ ∂μL := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ I1 := integral_mono (integrable_const _) (E.ψ0.integrable μL) E.ψ0_lower
    exact lt_of_lt_of_le E.m_ψ_pos hle
  have heig_lo : ∀ X, cmin * I1 ≤ E.r0 * E.ψ0 X := fun X => by
    have heq : E.r0 * E.ψ0 X = ∫ W, wilsonTransferKernel S β X W * E.ψ0 W ∂μL :=
      (congrArg (fun h : BoundedMeasurableObs Cfg => h X) E.eigen).symm
    rw [heq, ← integral_const_mul]
    exact integral_mono ((E.ψ0.integrable μL).const_mul cmin)
      (kernelOp_integrable_right μL (wilsonTransferKernelBM S β) E.ψ0 X)
      fun W => mul_le_mul_of_nonneg_right (wilsonTransferKernel_bounds_abs S β X W).1
        (E.ψ0_pos W).le
  have heig_hi : ∀ X, E.r0 * E.ψ0 X ≤ cmax * I1 := fun X => by
    have heq : E.r0 * E.ψ0 X = ∫ W, wilsonTransferKernel S β X W * E.ψ0 W ∂μL :=
      (congrArg (fun h : BoundedMeasurableObs Cfg => h X) E.eigen).symm
    rw [heq, ← integral_const_mul]
    exact integral_mono (kernelOp_integrable_right μL (wilsonTransferKernelBM S β) E.ψ0 X)
      ((E.ψ0.integrable μL).const_mul cmax)
      fun W => mul_le_mul_of_nonneg_right (wilsonTransferKernel_bounds_abs S β X W).2
        (E.ψ0_pos W).le
  -- `cmin ≤ E.r0` by integrating `heig_lo` over `X`
  have hr0_lo : cmin ≤ E.r0 := by
    have hint : cmin * I1 ≤ E.r0 * I1 := by
      calc cmin * I1 = ∫ _X, cmin * I1 ∂μL := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ X, E.r0 * E.ψ0 X ∂μL :=
            integral_mono (integrable_const _) ((E.ψ0.integrable μL).const_mul E.r0) heig_lo
        _ = E.r0 * I1 := integral_const_mul _ _
    exact le_of_mul_le_mul_right hint hI1_pos
  -- `I1 ^ 2 ≤ 1` from `0 ≤ ∫ (ψ0 - I1)²` and `∫ ψ0² = 1`
  have hI1_sq_le : I1 ^ 2 ≤ 1 := by
    have hnn : 0 ≤ ∫ W, (E.ψ0 W - I1) ^ 2 ∂μL := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun W => (E.ψ0 W - I1) ^ 2) =
        fun W => ((E.ψ0 W) ^ 2 - (2 * I1) * E.ψ0 W) + I1 ^ 2 := by
      funext W; ring
    have h1 : Integrable (fun W => (E.ψ0 W) ^ 2) μL := (E.ψ0.pow 2).integrable μL
    have h2 : Integrable (fun W => (2 * I1) * E.ψ0 W) μL := (E.ψ0.integrable μL).const_mul _
    have h12 : Integrable (fun W => (E.ψ0 W) ^ 2 - (2 * I1) * E.ψ0 W) μL := h1.sub h2
    rw [hexp, integral_add h12 (integrable_const _), integral_sub h1 h2,
      integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
    have hnorm : ∫ W, (E.ψ0 W) ^ 2 ∂μL = 1 := E.norm_sq_eq_one
    change 0 ≤ (∫ W, (E.ψ0 W) ^ 2 ∂μL) - (2 * I1) * I1 + I1 ^ 2 at hnn
    rw [hnorm] at hnn
    linarith
  -- `cmin / cmax ≤ I1 ^ 2` from `1 = ∫ ψ0² ≤ (cmax / cmin * I1) * ∫ ψ0`
  have hI1_sq_ge : cmin / cmax ≤ I1 ^ 2 := by
    have hψ_ub : ∀ W, E.ψ0 W ≤ (cmax / cmin) * I1 := fun W => by
      have h1 : cmin * E.ψ0 W ≤ cmax * I1 :=
        (mul_le_mul_of_nonneg_right hr0_lo (E.ψ0_pos W).le).trans (heig_hi W)
      rw [div_mul_eq_mul_div, le_div_iff₀ hcmin]
      linarith
    have h1 : (1 : ℝ) ≤ (cmax / cmin) * I1 ^ 2 := by
      calc (1 : ℝ) = ∫ W, (E.ψ0 W) ^ 2 ∂μL := E.norm_sq_eq_one.symm
        _ ≤ ∫ W, ((cmax / cmin) * I1) * E.ψ0 W ∂μL := by
            refine integral_mono ((E.ψ0.pow 2).integrable μL)
              ((E.ψ0.integrable μL).const_mul _) fun W => ?_
            have hW := hψ_ub W
            have hpos := (E.ψ0_pos W).le
            nlinarith
        _ = (cmax / cmin) * I1 ^ 2 := by rw [integral_const_mul]; ring
    have hpos_rat : 0 < cmax / cmin := div_pos hcmax hcmin
    have hmul : (cmin / cmax) * 1 ≤ (cmin / cmax) * ((cmax / cmin) * I1 ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg hcmin.le hcmax.le)
    have hcancel : (cmin / cmax) * ((cmax / cmin) * I1 ^ 2) = I1 ^ 2 := by
      field_simp [hcmin.ne', hcmax.ne']
    linarith
  -- Denominator sandwich: `cmin² * (cmin / cmax) ≤ (E.r0)² * ψ0(U) * ψ0(V) ≤ cmax²`
  have hden_pos : 0 < (E.r0) ^ 2 * E.ψ0 U * E.ψ0 V := by
    have := E.r0_pos; have := E.ψ0_pos U; have := E.ψ0_pos V; positivity
  have hden_eq : (E.r0) ^ 2 * E.ψ0 U * E.ψ0 V = (E.r0 * E.ψ0 U) * (E.r0 * E.ψ0 V) := by ring
  have hden_hi : (E.r0) ^ 2 * E.ψ0 U * E.ψ0 V ≤ cmax ^ 2 := by
    rw [hden_eq]
    calc (E.r0 * E.ψ0 U) * (E.r0 * E.ψ0 V)
        ≤ (cmax * I1) * (cmax * I1) :=
          mul_le_mul (heig_hi U) (heig_hi V) (mul_nonneg E.r0_pos.le (E.ψ0_pos V).le)
            (mul_nonneg hcmax.le hI1_pos.le)
      _ = cmax ^ 2 * I1 ^ 2 := by ring
      _ ≤ cmax ^ 2 * 1 := mul_le_mul_of_nonneg_left hI1_sq_le (sq_nonneg cmax)
      _ = cmax ^ 2 := mul_one _
  have hden_lo : cmin ^ 2 * (cmin / cmax) ≤ (E.r0) ^ 2 * E.ψ0 U * E.ψ0 V := by
    rw [hden_eq]
    calc cmin ^ 2 * (cmin / cmax)
        ≤ cmin ^ 2 * I1 ^ 2 := mul_le_mul_of_nonneg_left hI1_sq_ge (sq_nonneg cmin)
      _ = (cmin * I1) * (cmin * I1) := by ring
      _ ≤ (E.r0 * E.ψ0 U) * (E.r0 * E.ψ0 V) :=
          mul_le_mul (heig_lo U) (heig_lo V) (mul_nonneg hcmin.le hI1_pos.le)
            (mul_nonneg E.r0_pos.le (E.ψ0_pos U).le)
  have hk_bd := (iterKernel_bounds_and_meas S β 2 (by omega)).2 U V
  have hexp_hi : (cmax / cmin) ^ 3 = Real.exp (36 * |β| * (L : ℝ) ^ 3) := by
    change (kernelCMax (spatialTorus3D L) |β| / kernelCMin (spatialTorus3D L) |β|) ^ 3 = _
    unfold kernelCMin kernelCMax
    rw [card_plaq_add_edge_torus_escape, ← Real.exp_sub, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hexp_lo24 : (cmin / cmax) ^ 2 = Real.exp (-24 * |β| * (L : ℝ) ^ 3) := by
    change (kernelCMin (spatialTorus3D L) |β| / kernelCMax (spatialTorus3D L) |β|) ^ 2 = _
    unfold kernelCMin kernelCMax
    rw [card_plaq_add_edge_torus_escape, ← Real.exp_sub, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hvol_nn : 0 ≤ |β| * (L : ℝ) ^ 3 := mul_nonneg (abs_nonneg β) (by positivity)
  constructor
  · have h24 : Real.exp (-36 * |β| * (L : ℝ) ^ 3) ≤ Real.exp (-24 * |β| * (L : ℝ) ^ 3) := by
      apply Real.exp_le_exp.mpr
      linarith
    have hdiv_lo : (cmin / cmax) ^ 2 ≤
        iterKernel S β 2 U V / ((E.r0) ^ 2 * E.ψ0 U * E.ψ0 V) := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hcmax) hden_pos]
      exact mul_le_mul_of_nonneg_left hden_hi (sq_nonneg cmin) |>.trans
        (mul_le_mul_of_nonneg_right hk_bd.1 (sq_nonneg cmax) |>.trans_eq (by ring))
    rw [hexp_lo24] at hdiv_lo
    exact h24.trans hdiv_lo
  · rw [← hexp_hi]
    have hlo_pos : 0 < cmin ^ 2 * (cmin / cmax) := mul_pos (sq_pos_of_pos hcmin) (div_pos hcmin hcmax)
    have hdiv_hi : iterKernel S β 2 U V / ((E.r0) ^ 2 * E.ψ0 U * E.ψ0 V) ≤
        cmax ^ 2 / (cmin ^ 2 * (cmin / cmax)) := by
      rw [div_le_div_iff₀ hden_pos hlo_pos]
      exact (mul_le_mul_of_nonneg_right hk_bd.2 hlo_pos.le).trans
        (mul_le_mul_of_nonneg_left hden_lo (sq_nonneg cmax))
    have hsimp : cmax ^ 2 / (cmin ^ 2 * (cmin / cmax)) = (cmax / cmin) ^ 3 := by
      field_simp [hcmin.ne', hcmax.ne']
    linarith

/-- Exact representation of `((doobMarkovOp E)^[2] (indObs A hA)) U` as an integral over `V`
    of the 2-step density ratio times `(E.ψ0 V)^2 * (indObs A hA V)`. -/
private lemma twoStep_indObs_eq_ratio_integral
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (A : Set Cfg) (hA : MeasurableSet A) (U : Cfg) :
    ((doobMarkovOp E)^[2] (indObs A hA)) U =
      ∫ V, (iterKernel (spatialTorus3D L) β 2 U V / ((E.r0) ^ 2 * E.ψ0 U * E.ψ0 V)) *
        ((E.ψ0 V) ^ 2 * indObs A hA V) ∂μL := by
  have hev := twoStep_inner_eval_obs E U (indObs A hA)
  have hψU_ne : E.ψ0 U ≠ 0 := (E.ψ0_pos U).ne'
  have hr0_ne : E.r0 ≠ 0 := E.r0_pos.ne'
  have hψU2_ne : (E.ψ0 U) ^ 2 ≠ 0 := pow_ne_zero 2 hψU_ne
  have hmul : ((doobMarkovOp E)^[2] (indObs A hA)) U =
      ((E.ψ0 U) ^ 2)⁻¹ *
        ∫ V, ((E.r0) ^ 2)⁻¹ * E.ψ0 U * iterKernel (spatialTorus3D L) β 2 U V *
          E.ψ0 V * indObs A hA V ∂μL := by
    rw [hev, ← mul_assoc, inv_mul_cancel₀ hψU2_ne, one_mul]
  rw [hmul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  have hψV_ne : E.ψ0 V ≠ 0 := (E.ψ0_pos V).ne'
  field_simp [hψU_ne, hψV_ne, hr0_ne]

/-- Integrability of the 2-step density ratio times `(E.ψ0 V)^2 * indObs A hA V` on `μL`. -/
private lemma twoStep_ratio_mul_indObs_integrable
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (A : Set Cfg) (hA : MeasurableSet A) (U : Cfg) :
    Integrable (fun V =>
      (iterKernel (spatialTorus3D L) β 2 U V / ((E.r0) ^ 2 * E.ψ0 U * E.ψ0 V)) *
        ((E.ψ0 V) ^ 2 * indObs A hA V)) μL := by
  have hr_ne : E.r0 ≠ 0 := E.r0_pos.ne'
  have hψU_ne : E.ψ0 U ≠ 0 := (E.ψ0_pos U).ne'
  have hfun : (fun V : Cfg =>
      (iterKernel (spatialTorus3D L) β 2 U V / ((E.r0) ^ 2 * E.ψ0 U * E.ψ0 V)) *
        ((E.ψ0 V) ^ 2 * indObs A hA V)) =
      fun V => ((E.r0) ^ 2 * E.ψ0 U)⁻¹ *
        (iterKernel (spatialTorus3D L) β 2 U V * (E.ψ0 * indObs A hA) V) := by
    funext V
    have hψV_ne : E.ψ0 V ≠ 0 := (E.ψ0_pos V).ne'
    change _ = ((E.r0) ^ 2 * E.ψ0 U)⁻¹ *
      (iterKernel (spatialTorus3D L) β 2 U V * (E.ψ0 V * indObs A hA V))
    field_simp [hr_ne, hψU_ne, hψV_ne]
  rw [hfun]
  rcases iterKernel_bounds_and_meas (spatialTorus3D L) β 2 (by omega) with ⟨hmeas, hbd⟩
  rcases (E.ψ0 * indObs A hA).nonneg_bound with ⟨Mf, _, hMf⟩
  have hm : Measurable (fun V : Cfg =>
      iterKernel (spatialTorus3D L) β 2 U V * (E.ψ0 * indObs A hA) V) :=
    (hmeas.comp (measurable_const.prodMk measurable_id)).mul (E.ψ0 * indObs A hA).measurable'
  have hint : Integrable (fun V : Cfg =>
      iterKernel (spatialTorus3D L) β 2 U V * (E.ψ0 * indObs A hA) V) μL := by
    refine Integrable.of_bound hm.aestronglyMeasurable
      ((kernelCMax (spatialTorus3D L) |β|) ^ 2 * Mf) (Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hkpos : 0 ≤ iterKernel (spatialTorus3D L) β 2 U V :=
      le_trans (pow_nonneg (kernelCMin_pos (spatialTorus3D L) |β|).le 2) (hbd U V).1
    rw [abs_of_nonneg hkpos]
    exact mul_le_mul (hbd U V).2 (hMf V) (abs_nonneg _)
      (pow_nonneg (kernelCMax_pos (spatialTorus3D L) |β|).le 2)
  exact hint.const_mul _

/-- **Actual Per-Scale Wilson Two-Step Lower Bound (`c_vol = 36`):**
    For EVERY `L ≥ 1`, `β : ℝ`, `E : PrincipalEigenpair (spatialTorus3D L) β`,
    measurable `A : Set Cfg`, and `U : Cfg`:
    `exp(-36 |β| L^3) * (groundStateMeasure E).real A ≤ ((doobMarkovOp E)^[2] (indObs A hA)) U`. -/
theorem twoStepProb_ge_exp_volume_mul_measure
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (A : Set Cfg) (hA : MeasurableSet A) (U : Cfg) :
    Real.exp (-36 * |β| * (L : ℝ) ^ 3) * (groundStateMeasure E).real A ≤
      ((doobMarkovOp E)^[2] (indObs A hA)) U := by
  rw [twoStep_indObs_eq_ratio_integral E A hA U]
  have hmeas_eq : (groundStateMeasure E).real A =
      ∫ V, (E.ψ0 V) ^ 2 * indObs A hA V ∂μL := by
    rw [← integral_groundStateMeasure E (indObs A hA)]
    change (groundStateMeasure E).real A =
      ∫ V, A.indicator (fun _ => (1 : ℝ)) V ∂(groundStateMeasure E)
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  rw [hmeas_eq, ← integral_const_mul]
  have hint_lhs : Integrable (fun V =>
      Real.exp (-36 * |β| * (L : ℝ) ^ 3) * ((E.ψ0 V) ^ 2 * indObs A hA V)) μL := by
    have h1 : Integrable (fun V => ((E.ψ0.pow 2) * indObs A hA) V) μL :=
      ((E.ψ0.pow 2) * indObs A hA).integrable μL
    exact h1.const_mul _
  refine integral_mono hint_lhs (twoStep_ratio_mul_indObs_integrable E A hA U) fun V => ?_
  exact mul_le_mul_of_nonneg_right (twoStep_density_ratio_sandwich E U V).1
    (mul_nonneg (sq_nonneg _) (indObs_nonneg A hA V))

/-- **Actual Per-Scale Wilson Two-Step Upper Bound (`c_vol = 36`):**
    For EVERY `L ≥ 1`, `β : ℝ`, `E : PrincipalEigenpair (spatialTorus3D L) β`,
    measurable `A : Set Cfg`, and `V : Cfg`:
    `((doobMarkovOp E)^[2] (indObs A hA)) V ≤ exp(36 |β| L^3) * (groundStateMeasure E).real A`. -/
theorem twoStepProb_le_exp_volume_mul_measure
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (A : Set Cfg) (hA : MeasurableSet A) (V : Cfg) :
    ((doobMarkovOp E)^[2] (indObs A hA)) V ≤
      Real.exp (36 * |β| * (L : ℝ) ^ 3) * (groundStateMeasure E).real A := by
  rw [twoStep_indObs_eq_ratio_integral E A hA V]
  have hmeas_eq : (groundStateMeasure E).real A =
      ∫ W, (E.ψ0 W) ^ 2 * indObs A hA W ∂μL := by
    rw [← integral_groundStateMeasure E (indObs A hA)]
    change (groundStateMeasure E).real A =
      ∫ W, A.indicator (fun _ => (1 : ℝ)) W ∂(groundStateMeasure E)
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  rw [hmeas_eq, ← integral_const_mul]
  have hint_rhs : Integrable (fun W =>
      Real.exp (36 * |β| * (L : ℝ) ^ 3) * ((E.ψ0 W) ^ 2 * indObs A hA W)) μL := by
    have h1 : Integrable (fun W => ((E.ψ0.pow 2) * indObs A hA) W) μL :=
      ((E.ψ0.pow 2) * indObs A hA).integrable μL
    exact h1.const_mul _
  refine integral_mono (twoStep_ratio_mul_indObs_integrable E A hA V) hint_rhs fun W => ?_
  exact mul_le_mul_of_nonneg_right (twoStep_density_ratio_sandwich E V W).2
    (mul_nonneg (sq_nonneg _) (indObs_nonneg A hA W))

/-- **Actual Per-Scale Wilson `HasBadEscapeBound` Instantiation (`c_vol = 36`):**
    Assuming `0 < p_good_min ≤ (groundStateMeasure E).real (wilsonGoodSlice L B m ε s)` and
    `(groundStateMeasure E).real (wilsonBadSlice L B m ε s) ≤ p_bad_max` for all `s`,
    the actual 4D `SU(2)` Wilson transfer operator unconditionally satisfies `HasBadEscapeBound`
    with `C_esc = 2 * exp(36 |β| L^3) / p_good_min` and `η = exp(36 |β| L^3) * p_bad_max`. -/
theorem wilson_perScale_hasBadEscapeBound
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ) (ε : ℝ)
    {p_good_min p_bad_max : ℝ} (hpg : 0 < p_good_min) (hpb : 0 ≤ p_bad_max)
    (hGood : ∀ s : ShiftClass,
      p_good_min ≤ (groundStateMeasure E).real (wilsonGoodSlice L B m ε s))
    (hBad : ∀ s : ShiftClass,
      (groundStateMeasure E).real (wilsonBadSlice L B m ε s) ≤ p_bad_max) :
    HasBadEscapeBound E (wilsonGoodExterior L B m ε)
      (2 * Real.exp (36 * |β| * (L : ℝ) ^ 3) / p_good_min)
      (Real.exp (36 * |β| * (L : ℝ) ^ 3) * p_bad_max) := by
  have hp_min_pos : 0 < Real.exp (-36 * |β| * (L : ℝ) ^ 3) * p_good_min :=
    mul_pos (Real.exp_pos _) hpg
  have hq_max_nn : 0 ≤ Real.exp (36 * |β| * (L : ℝ) ^ 3) * p_bad_max :=
    mul_nonneg (Real.exp_pos _).le hpb
  have hEsc : ∀ s : ShiftClass, ∀ U ∈ wilsonBadSlice L B m ε s,
      Real.exp (-36 * |β| * (L : ℝ) ^ 3) * p_good_min ≤
        twoStepEscapeProb E (wilsonGoodSlice L B m ε s)
          (measurableSet_wilsonGoodSlice L B m ε s) U := by
    intro s U _
    have h1 := twoStepProb_ge_exp_volume_mul_measure E (wilsonGoodSlice L B m ε s)
      (measurableSet_wilsonGoodSlice L B m ε s) U
    exact (mul_le_mul_of_nonneg_left (hGood s) (Real.exp_pos _).le).trans h1
  have hHit : ∀ s : ShiftClass, ∀ V ∈ wilsonGoodSlice L B m ε s,
      twoStepHitProb E (wilsonGoodSlice L B m ε s)
        (measurableSet_wilsonGoodSlice L B m ε s) V ≤
        Real.exp (36 * |β| * (L : ℝ) ^ 3) * p_bad_max := by
    intro s V _
    have h1 := twoStepProb_le_exp_volume_mul_measure E (wilsonGoodSlice L B m ε s)ᶜ
      (measurableSet_wilsonGoodSlice L B m ε s).compl V
    exact h1.trans (mul_le_mul_of_nonneg_left (hBad s) (Real.exp_pos _).le)
  have hHB := hasBadEscapeBound_wilson_of_twoStep_escape_hit E B m ε hp_min_pos hq_max_nn hEsc hHit
  have hrew : 2 / (Real.exp (-36 * |β| * (L : ℝ) ^ 3) * p_good_min) =
      2 * Real.exp (36 * |β| * (L : ℝ) ^ 3) / p_good_min := by
    have hexp_neg : Real.exp (-36 * |β| * (L : ℝ) ^ 3) =
        (Real.exp (36 * |β| * (L : ℝ) ^ 3))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1; ring
    rw [hexp_neg]
    have hne1 : Real.exp (36 * |β| * (L : ℝ) ^ 3) ≠ 0 := (Real.exp_pos _).ne'
    have hne2 : p_good_min ≠ 0 := hpg.ne'
    field_simp [hne1, hne2]
  rwa [hrew] at hHB

/-- **Actual Per-Scale Wilson Escape Bound (`c_vol = 36`):**
    On `IsLowEnergyDirichlet E γ f` with `0 < l2NormSq (groundStateMeasure E) f`:
    `avgWeightedBadProb E (wilsonGoodExterior L B m ε) f ≤
      (2 * exp(36 |β| L^3) / p_good_min) * (γ + exp(36 |β| L^3) * p_bad_max)`. -/
theorem wilson_perScale_escape_bound
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ) (ε : ℝ)
    {p_good_min p_bad_max γ : ℝ} (hpg : 0 < p_good_min) (hpb : 0 ≤ p_bad_max)
    (hGood : ∀ s : ShiftClass,
      p_good_min ≤ (groundStateMeasure E).real (wilsonGoodSlice L B m ε s))
    (hBad : ∀ s : ShiftClass,
      (groundStateMeasure E).real (wilsonBadSlice L B m ε s) ≤ p_bad_max)
    {f : BoundedMeasurableObs Cfg}
    (hLE : IsLowEnergyDirichlet E γ f)
    (hf_pos : 0 < l2NormSq (groundStateMeasure E) f) :
    avgWeightedBadProb E (wilsonGoodExterior L B m ε) f ≤
      (2 * Real.exp (36 * |β| * (L : ℝ) ^ 3) / p_good_min) *
        (γ + Real.exp (36 * |β| * (L : ℝ) ^ 3) * p_bad_max) :=
  avgWeightedBadProb_le_of_escape_bound E (wilsonGoodExterior L B m ε)
    (div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hpg.le)
    (wilson_perScale_hasBadEscapeBound E B m ε hpg hpb hGood hBad)
    hLE hf_pos

end PerScaleWilsonInstantiation

-- ============================================================================
-- Section 4: Quantitative Volume-Loss Blowup & Exact Statement of the First
--            Unproved Wilson Inequalities (U1/U2)
-- ============================================================================

section VolumeLossBlowup

/-- **Quantitative Volume-Loss Blowup of the Per-Scale Wilson Escape Prefactor:**
    For any fixed physical energy `E_max > 0`, any `p_good_min ∈ (0, 1]`, and any continuum
    trajectory `(L_k, β_k, a_k)` with `exp(36 |β_k| L_k^3) * a_k → +∞`:
    the per-scale escape prefactor
    `(2 * exp(36 |β_k| L_k^3) / p_good_min) * (2 * E_max * a_k)` diverges to `+∞`
    (and in particular eventually exceeds `1`, making the kernel-ratio escape bound vacuous
    at fixed physical energy). -/
theorem wilson_perScale_escape_prefactor_blowup
    {E_max p_good_min : ℝ} (hE : 0 < E_max) (hpg_pos : 0 < p_good_min) (hpg_le : p_good_min ≤ 1)
    (L_k : ℕ → ℕ) (β_k a_k : ℕ → ℝ)
    (ha_pos : ∀ k, 0 < a_k k)
    (hdiv : Tendsto (fun k => Real.exp (36 * |β_k k| * (L_k k : ℝ) ^ 3) * a_k k) atTop atTop) :
    Tendsto (fun k =>
      (2 * Real.exp (36 * |β_k k| * (L_k k : ℝ) ^ 3) / p_good_min) * (2 * E_max * a_k k))
      atTop atTop := by
  have hconst_pos : 0 < 4 * E_max := by linarith
  have hscaled : Tendsto (fun k =>
      (4 * E_max) * (Real.exp (36 * |β_k k| * (L_k k : ℝ) ^ 3) * a_k k)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hconst_pos hdiv
  refine Filter.tendsto_atTop_mono (fun k => ?_) hscaled
  have hpos : 0 < Real.exp (36 * |β_k k| * (L_k k : ℝ) ^ 3) * a_k k :=
    mul_pos (Real.exp_pos _) (ha_pos k)
  have hinv : 1 ≤ p_good_min⁻¹ := (one_le_inv₀ hpg_pos).mpr hpg_le
  have hrew : (2 * Real.exp (36 * |β_k k| * (L_k k : ℝ) ^ 3) / p_good_min) * (2 * E_max * a_k k) =
      p_good_min⁻¹ * ((4 * E_max) * (Real.exp (36 * |β_k k| * (L_k k : ℝ) ^ 3) * a_k k)) := by
    field_simp [hpg_pos.ne']
    ring
  rw [hrew]
  have hterm_nn : 0 ≤ (4 * E_max) * (Real.exp (36 * |β_k k| * (L_k k : ℝ) ^ 3) * a_k k) :=
    mul_nonneg hconst_pos.le hpos.le
  calc (4 * E_max) * (Real.exp (36 * |β_k k| * (L_k k : ℝ) ^ 3) * a_k k)
      = 1 * ((4 * E_max) * (Real.exp (36 * |β_k k| * (L_k k : ℝ) ^ 3) * a_k k)) := (one_mul _).symm
    _ ≤ p_good_min⁻¹ * ((4 * E_max) * (Real.exp (36 * |β_k k| * (L_k k : ℝ) ^ 3) * a_k k)) :=
        mul_le_mul_of_nonneg_right hinv hterm_nn

/-- Concrete specialization: whenever `a_k = 1 / L_k`, `L_k → ∞` (with `1 ≤ L_k`), and
    `|β_k| ≥ β₀ > 0`, we have `exp(36 |β_k| L_k^3) * a_k → +∞`, and hence the per-scale escape
    prefactor diverges to `+∞`. -/
theorem wilson_perScale_escape_prefactor_blowup_of_inv_L
    {E_max p_good_min β₀ : ℝ} (hE : 0 < E_max) (hpg_pos : 0 < p_good_min) (hpg_le : p_good_min ≤ 1)
    (hβ₀ : 0 < β₀)
    (L_k : ℕ → ℕ) (β_k : ℕ → ℝ)
    (hL_pos : ∀ k, 1 ≤ L_k k)
    (hL_top : Tendsto L_k atTop atTop)
    (hβ_lo : ∀ k, β₀ ≤ |β_k k|) :
    Tendsto (fun k =>
      (2 * Real.exp (36 * |β_k k| * (L_k k : ℝ) ^ 3) / p_good_min) *
        (2 * E_max * (1 / (L_k k : ℝ))))
      atTop atTop := by
  have ha_pos : ∀ k, 0 < (1 : ℝ) / (L_k k : ℝ) := fun k => by
    have hLk : (0 : ℝ) < (L_k k : ℝ) := Nat.cast_pos.mpr (by have := hL_pos k; omega)
    exact one_div_pos.mpr hLk
  have hdiv : Tendsto (fun k =>
      Real.exp (36 * |β_k k| * (L_k k : ℝ) ^ 3) * (1 / (L_k k : ℝ))) atTop atTop := by
    have hL_real : Tendsto (fun k => (L_k k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hL_top
    have hlin : Tendsto (fun k => (36 * β₀) * (L_k k : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) hL_real
    refine Filter.tendsto_atTop_mono (fun k => ?_) hlin
    have hLk_ge1 : (1 : ℝ) ≤ (L_k k : ℝ) := by exact_mod_cast hL_pos k
    have hLk_pos : (0 : ℝ) < (L_k k : ℝ) := by linarith
    have hexp_ge : 36 * |β_k k| * (L_k k : ℝ) ^ 3 + 1 ≤
        Real.exp (36 * |β_k k| * (L_k k : ℝ) ^ 3) := Real.add_one_le_exp _
    have hβ_term : 36 * β₀ * (L_k k : ℝ) ^ 3 ≤ 36 * |β_k k| * (L_k k : ℝ) ^ 3 := by
      have h1 : 36 * β₀ ≤ 36 * |β_k k| := by linarith [hβ_lo k]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hsq : (L_k k : ℝ) ≤ (L_k k : ℝ) ^ 2 := by nlinarith
    have h3 : (36 * β₀) * (L_k k : ℝ) * (L_k k : ℝ) ≤
        Real.exp (36 * |β_k k| * (L_k k : ℝ) ^ 3) := by
      have hL3 : (L_k k : ℝ) ^ 2 ≤ (L_k k : ℝ) ^ 3 := by nlinarith
      nlinarith
    rw [mul_one_div, le_div_iff₀ hLk_pos]
    exact h3
  exact wilson_perScale_escape_prefactor_blowup hE hpg_pos hpg_le L_k β_k
    (fun k => 1 / (L_k k : ℝ)) ha_pos hdiv

end VolumeLossBlowup

-- ============================================================================
-- Section 5: Localized Conditional Least-Squares Predictor Inequality,
--            Exact Dirichlet-Scale Residual Identity, and Relative Endpoint
--            (Cleanly Separated from Sections 2–3)
-- ============================================================================

section LocalizedPredictorAndRelativeEndpoint

variable {L B m : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)

/-- **Conditional Least-Squares Predictor Inequality:**
    For any sub-σ-algebra `m₁ ≤ m₀`, any `X ∈ L²(μ)`, and any `m₁`-measurable `Z ∈ L²(μ)`,
    `Var[X; μ | m₁] ≤ᵐ[μ] μ[(X - Z)² | m₁]`. -/
theorem condVar_le_condExp_sub_sq_ae {Ω : Type*} {m₁ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] (hm : m₁ ≤ m₀) {X Z : Ω → ℝ}
    (hX : MemLp X 2 μ) (hZ_meas : StronglyMeasurable[m₁] Z) (hZ : MemLp Z 2 μ) :
    Var[X; μ | m₁] ≤ᵐ[μ] μ[fun ω => (X ω - Z ω) ^ 2 | m₁] := by
  unfold condVar
  set H : Ω → ℝ := μ[X | m₁]
  set D : Ω → ℝ := fun ω => X ω - H ω
  set B : Ω → ℝ := fun ω => H ω - Z ω
  have hIntX : Integrable X μ := hX.integrable one_le_two
  have hIntH : Integrable H μ := integrable_condExp
  have hH2 : MemLp H 2 μ := hX.condExp one_le_two
  have hHm : StronglyMeasurable[m₁] H := stronglyMeasurable_condExp
  have hD2 : MemLp D 2 μ := hX.sub hH2
  have hB2 : MemLp B 2 μ := hH2.sub hZ
  have hBm : StronglyMeasurable[m₁] B := hHm.sub hZ_meas
  have hXZ2 : MemLp (fun ω => X ω - Z ω) 2 μ := hX.sub hZ
  have hIntXZSq : Integrable (fun ω => (X ω - Z ω) ^ 2) μ := hXZ2.integrable_sq
  have hIntVar : Integrable (fun ω => (D ω) ^ 2) μ := hD2.integrable_sq
  have hCrossInt : Integrable (fun ω => 2 * (B ω * D ω)) μ :=
    (hB2.integrable_mul hD2).const_mul 2
  have hBiasInt : Integrable (fun ω => (B ω) ^ 2) μ := hB2.integrable_sq
  have hD_eq : D = X - H := rfl
  have hxe_zero : μ[D | m₁] =ᵐ[μ] 0 := by
    rw [hD_eq]
    filter_upwards [condExp_sub hIntX hIntH m₁,
      condExp_condExp_of_le le_rfl hm (f := X)] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply] at h1 ⊢
    linarith
  have hCrossZero : μ[B * D | m₁] =ᵐ[μ] 0 := by
    have hmul := condExp_mul_of_stronglyMeasurable_left hBm
      (hB2.integrable_mul hD2) (hD2.integrable one_le_two)
    filter_upwards [hmul, hxe_zero] with ω h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, mul_zero]
  have h2CrossZero : μ[fun ω => 2 * (B ω * D ω) | m₁] =ᵐ[μ] 0 := by
    have hsmul : (fun ω => 2 * (B ω * D ω)) = (2 : ℝ) • (B * D) := by
      funext ω; simp [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [hsmul]
    filter_upwards [condExp_smul (2 : ℝ) (B * D) m₁, hCrossZero] with ω h1 h2
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2, mul_zero]
  have hpt : (fun ω => (X ω - Z ω) ^ 2) - (fun ω => (D ω) ^ 2) =
      (fun ω => 2 * (B ω * D ω)) + (fun ω => (B ω) ^ 2) := by
    funext ω; simp only [Pi.sub_apply, Pi.add_apply, D, B]; ring
  have hdiff := condExp_sub hIntXZSq hIntVar m₁
  have hadd := condExp_add hCrossInt hBiasInt m₁
  have hbias_nn : 0 ≤ᵐ[μ] μ[fun ω => (B ω) ^ 2 | m₁] :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _)
  filter_upwards [hdiff, hadd, h2CrossZero, hbias_nn] with ω hd ha hc0 hb
  have hpt_ce : μ[(fun ω => (X ω - Z ω) ^ 2) - (fun ω => (D ω) ^ 2) | m₁] ω =
      μ[(fun ω => 2 * (B ω * D ω)) + (fun ω => (B ω) ^ 2) | m₁] ω := by
    rw [hpt]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hd ha hc0 hb
  change μ[fun ω => (D ω) ^ 2 | m₁] ω ≤ μ[fun ω => (X ω - Z ω) ^ 2 | m₁] ω
  linarith

private lemma memLp_obs_Ym (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs Cfg) :
    MemLp (fun p : ThreeSliceConfig (spatialTorus3D L) => g p.1.1) 2 (threeSliceLaw E) := by
  obtain ⟨M, _, hM⟩ := g.nonneg_bound
  have hmeas : Measurable (fun p : ThreeSliceConfig (spatialTorus3D L) => g p.1.1) :=
    g.measurable'.comp (measurable_fst.comp measurable_fst)
  refine MemLp.of_bound hmeas.aestronglyMeasurable M (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact hM p.1.1

private lemma stronglyMeasurable_obs_Ym_exteriorSigma (B m : ℕ) (s : ShiftClass)
    (g : BoundedMeasurableObs Cfg) :
    StronglyMeasurable[exteriorSigma L B m s]
      (fun p : ThreeSliceConfig (spatialTorus3D L) => g p.1.1) := by
  have hproj : Measurable[exteriorSigma L B m s] (exteriorProj L B m s) :=
    Measurable.of_comap_le le_rfl
  have hcomp : (fun p : ThreeSliceConfig (spatialTorus3D L) => g p.1.1) =
      (fun r => g r.1) ∘ exteriorProj L B m s := rfl
  rw [hcomp]
  exact ((g.measurable'.comp measurable_fst).comp hproj).stronglyMeasurable

/-- **Localized Conditional Least-Squares Predictor Inequality on `threeSliceLaw E`:**
    For any `exteriorSigma L B m s`-measurable `Good s` and any `f : BoundedMeasurableObs Cfg`,
    `∫ p in (Good s)ᶜ, Var(f(Y₀) | 𝒢_s) d(threeSliceLaw E) ≤
      ∫ p in (Good s)ᶜ, (f (Y0 p) - doobMarkovOp E f p.1.1) ^ 2 ∂(threeSliceLaw E)`. -/
theorem badExteriorCondVar_le_predResidual
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ) (s : ShiftClass)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (hGood : MeasurableSet[exteriorSigma L B m s] (Good s))
    (f : BoundedMeasurableObs Cfg) :
    ∫ p in (Good s)ᶜ, Var[(fun p => f (Y0 p)); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E) ≤
      ∫ p in (Good s)ᶜ, (f (Y0 p) - doobMarkovOp E f p.1.1) ^ 2 ∂(threeSliceLaw E) := by
  have hZ_meas := stronglyMeasurable_obs_Ym_exteriorSigma (L := L) B m s (doobMarkovOp E f)
  have hZ_lp := memLp_obs_Ym E (doobMarkovOp E f)
  have hX_lp := memLp_obs_Y0 E f
  have hae := condVar_le_condExp_sub_sq_ae (exteriorSigma_le L B m s) hX_lp hZ_meas hZ_lp
  have hle : ∫ p in (Good s)ᶜ,
        Var[(fun p => f (Y0 p)); threeSliceLaw E | exteriorSigma L B m s] p ∂(threeSliceLaw E) ≤
      ∫ p in (Good s)ᶜ,
        (threeSliceLaw E)[fun p => (f (Y0 p) - doobMarkovOp E f p.1.1) ^ 2 | exteriorSigma L B m s] p
          ∂(threeSliceLaw E) :=
    integral_mono_ae
      (integrable_condVar_obs (L := L) (B := B) (m := m) E s f).integrableOn
      integrable_condExp.integrableOn
      (ae_restrict_of_ae hae)
  have hresInt : Integrable (fun p : ThreeSliceConfig (spatialTorus3D L) =>
      (f (Y0 p) - doobMarkovOp E f p.1.1) ^ 2) (threeSliceLaw E) :=
    (hX_lp.sub hZ_lp).integrable_sq
  have hce := setIntegral_condExp (exteriorSigma_le L B m s) hresInt hGood.compl
  rwa [hce] at hle

/-- **Shift-Averaged Localized Predictor Residual Upper Bound:**
    averaging `badExteriorCondVar_le_predResidual` over all 8 shift classes `s : ShiftClass`. -/
theorem avgBadExteriorCondVar_le_avgPredResidual
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (hGood : ∀ s, MeasurableSet[exteriorSigma L B m s] (Good s))
    (f : BoundedMeasurableObs Cfg) :
    avgBadExteriorCondVar E B m Good f ≤
      (1 / 8 : ℝ) * ∑ s : ShiftClass,
        ∫ p in (Good s)ᶜ, (f (Y0 p) - doobMarkovOp E f p.1.1) ^ 2 ∂(threeSliceLaw E) := by
  unfold avgBadExteriorCondVar
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact Finset.sum_le_sum fun s _ => badExteriorCondVar_le_predResidual E B m s Good (hGood s) f

/-- **Exact Unweighted Prediction-Residual Identity at the Dirichlet Scale:**
    `∫ p, (f (Y0 p) - doobMarkovOp E f p.1.1) ^ 2 ∂(threeSliceLaw E) =
      l2NormSq (groundStateMeasure E) f - l2NormSq (groundStateMeasure E) (doobMarkovOp E f)`. -/
theorem integral_predResidual_eq_oneStep_dirichlet
    (E : PrincipalEigenpair (spatialTorus3D L) β) (f : BoundedMeasurableObs Cfg) :
    ∫ p, (f (Y0 p) - doobMarkovOp E f p.1.1) ^ 2 ∂(threeSliceLaw E) =
      l2NormSq (groundStateMeasure E) f - l2NormSq (groundStateMeasure E) (doobMarkovOp E f) := by
  have hX_lp := memLp_obs_Y0 E f
  have hZ_lp := memLp_obs_Ym E (doobMarkovOp E f)
  have hI1 : Integrable (fun p : ThreeSliceConfig (spatialTorus3D L) => (f (Y0 p)) ^ 2)
      (threeSliceLaw E) := hX_lp.integrable_sq
  have hI2 : Integrable (fun p : ThreeSliceConfig (spatialTorus3D L) =>
      2 * (doobMarkovOp E f p.1.1 * f (Y0 p))) (threeSliceLaw E) :=
    (hZ_lp.integrable_mul hX_lp).const_mul 2
  have hI3 : Integrable (fun p : ThreeSliceConfig (spatialTorus3D L) =>
      (doobMarkovOp E f p.1.1) ^ 2) (threeSliceLaw E) := hZ_lp.integrable_sq
  have hexp : (fun p : ThreeSliceConfig (spatialTorus3D L) =>
      (f (Y0 p) - doobMarkovOp E f p.1.1) ^ 2) =
      fun p => ((f (Y0 p)) ^ 2 - 2 * (doobMarkovOp E f p.1.1 * f (Y0 p))) +
        (doobMarkovOp E f p.1.1) ^ 2 := by
    funext p; ring
  have hI12 : Integrable (fun p : ThreeSliceConfig (spatialTorus3D L) =>
      (f (Y0 p)) ^ 2 - 2 * (doobMarkovOp E f p.1.1 * f (Y0 p))) (threeSliceLaw E) :=
    hI1.sub hI2
  have hsplit : ∫ p, (f (Y0 p) - doobMarkovOp E f p.1.1) ^ 2 ∂(threeSliceLaw E) =
      (∫ p, (f (Y0 p)) ^ 2 ∂(threeSliceLaw E)) -
      2 * (∫ p, doobMarkovOp E f p.1.1 * f (Y0 p) ∂(threeSliceLaw E)) +
      (∫ p, (doobMarkovOp E f p.1.1) ^ 2 ∂(threeSliceLaw E)) := by
    rw [hexp, integral_add hI12 hI3, integral_sub hI1 hI2, integral_const_mul]
  -- Term 1: `∫ f(Y0)² = ‖f‖₂²`
  have ht1 : ∫ p, (f (Y0 p)) ^ 2 ∂(threeSliceLaw E) = l2NormSq (groundStateMeasure E) f :=
    integral_threeSliceLaw_Y0_sq E f
  -- Term 2: `∫ (P f)(Y₋) * f(Y0) = ‖P f‖₂²`
  have ht2 : ∫ p, doobMarkovOp E f p.1.1 * f (Y0 p) ∂(threeSliceLaw E) =
      l2NormSq (groundStateMeasure E) (doobMarkovOp E f) := by
    have hch := integral_threeSliceLaw_chain E (doobMarkovOp E f) f 1
    rw [doobMarkovOp_one, mul_one_obs] at hch
    have hL : (fun p : ThreeSliceConfig (spatialTorus3D L) =>
        doobMarkovOp E f p.1.1 * f p.1.2 * (1 : BoundedMeasurableObs Cfg) p.2) =
        fun p => doobMarkovOp E f p.1.1 * f (Y0 p) := by
      funext p; change doobMarkovOp E f p.1.1 * f (Y0 p) * 1 = _; ring
    have hR : (fun x : Cfg => doobMarkovOp E f x * doobMarkovOp E f x) =
        fun x => (doobMarkovOp E f x) ^ 2 := by
      funext x; ring
    rw [hL, hR] at hch
    exact hch
  -- Term 3: `∫ (P f)(Y₋)² = ‖P f‖₂²`
  have ht3 : ∫ p, (doobMarkovOp E f p.1.1) ^ 2 ∂(threeSliceLaw E) =
      l2NormSq (groundStateMeasure E) (doobMarkovOp E f) := by
    have hch := integral_threeSliceLaw_chain E ((doobMarkovOp E f).pow 2) 1 1
    rw [doobMarkovOp_one, mul_one_obs, doobMarkovOp_one] at hch
    have hL : (fun p : ThreeSliceConfig (spatialTorus3D L) =>
        ((doobMarkovOp E f).pow 2) p.1.1 * (1 : BoundedMeasurableObs Cfg) p.1.2 *
          (1 : BoundedMeasurableObs Cfg) p.2) =
        fun p => (doobMarkovOp E f p.1.1) ^ 2 := by
      funext p; change (doobMarkovOp E f p.1.1) ^ 2 * 1 * 1 = _; ring
    have hR : (fun x : Cfg => ((doobMarkovOp E f).pow 2) x * (1 : BoundedMeasurableObs Cfg) x) =
        fun x => (doobMarkovOp E f x) ^ 2 := by
      funext x; change (doobMarkovOp E f x) ^ 2 * 1 = _; ring
    rw [hL, hR] at hch
    exact hch
  rw [hsplit, ht1, ht2, ht3]
  ring

/-- **Explicit Relative Endpoint & Missing Lower Comparator:**
    If the shift-averaged localized prediction residual satisfies
      `(1/8) ∑_s ∫_{(Good s)ᶜ} (f(Y₀) - (P f)(Y₋))² d(threeSliceLaw E) ≤ η_res * (‖f‖₂² - ‖P f‖₂²)`
    and the lower comparator
      `c_cmp * (‖f‖₂² - ‖P f‖₂²) ≤ avgExteriorCondVar E B m f` (`0 < c_cmp`)
    holds, then the exact relative endpoint holds:
      `avgBadExteriorCondVar E B m Good f ≤ (η_res / c_cmp) * avgExteriorCondVar E B m f`. -/
theorem avgBadExteriorCondVar_le_rel_of_predResidual_and_lowerComparator
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (hGood : ∀ s, MeasurableSet[exteriorSigma L B m s] (Good s))
    {η_res c_cmp : ℝ} (hη : 0 ≤ η_res) (hc : 0 < c_cmp)
    {f : BoundedMeasurableObs Cfg}
    (hRes : (1 / 8 : ℝ) * ∑ s : ShiftClass,
        ∫ p in (Good s)ᶜ, (f (Y0 p) - doobMarkovOp E f p.1.1) ^ 2 ∂(threeSliceLaw E) ≤
      η_res * (l2NormSq (groundStateMeasure E) f -
        l2NormSq (groundStateMeasure E) (doobMarkovOp E f)))
    (hCmp : c_cmp * (l2NormSq (groundStateMeasure E) f -
        l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) ≤
      avgExteriorCondVar E B m f) :
    avgBadExteriorCondVar E B m Good f ≤
      (η_res / c_cmp) * avgExteriorCondVar E B m f := by
  have h1 := (avgBadExteriorCondVar_le_avgPredResidual E B m Good hGood f).trans hRes
  have hD_le : l2NormSq (groundStateMeasure E) f -
      l2NormSq (groundStateMeasure E) (doobMarkovOp E f) ≤
      avgExteriorCondVar E B m f / c_cmp := by
    rw [le_div_iff₀ hc]
    linarith
  calc avgBadExteriorCondVar E B m Good f
      ≤ η_res * (l2NormSq (groundStateMeasure E) f -
          l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) := h1
    _ ≤ η_res * (avgExteriorCondVar E B m f / c_cmp) := mul_le_mul_of_nonneg_left hD_le hη
    _ = (η_res / c_cmp) * avgExteriorCondVar E B m f := by ring

end LocalizedPredictorAndRelativeEndpoint

end

end MathIR.YM.SU2WilsonBadExteriorEscape

#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.wilsonGoodExterior_eq_preimage_wilsonGoodSlice
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.measurableSet_wilsonGoodSlice
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.measurableSet_wilsonBadSlice
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.weightedBadMass_wilson_eq_groundState_setIntegral
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.badProb_wilson_eq_groundState_measure
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.twoStepJointExpect_symm
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.twoStepJointExpect_indicator_left_right
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.twoStepJointExpect_indicator_right_left
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.groundState_badMass_escape_hit_ineq
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.hasBadEscapeBound_wilson_of_twoStep_escape_hit
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.avgWeightedBadProb_wilson_le_of_twoStep_escape_hit
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.avgBadExteriorCondVar_wilson_le_of_twoStep_escape_hit
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.avgBadExteriorCondVar_wilson_fixedPhysicalTime_of_twoStep_escape_hit
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.twoStepProb_ge_exp_volume_mul_measure
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.twoStepProb_le_exp_volume_mul_measure
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.wilson_perScale_hasBadEscapeBound
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.wilson_perScale_escape_bound
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.wilson_perScale_escape_prefactor_blowup
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.wilson_perScale_escape_prefactor_blowup_of_inv_L
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.condVar_le_condExp_sub_sq_ae
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.badExteriorCondVar_le_predResidual
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.avgBadExteriorCondVar_le_avgPredResidual
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.integral_predResidual_eq_oneStep_dirichlet
#print axioms MathIR.YM.SU2WilsonBadExteriorEscape.avgBadExteriorCondVar_le_rel_of_predResidual_and_lowerComparator
