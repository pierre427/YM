/-
  MathIR/YM/SU2LowEnergyBadExteriorNonconcentrationBridge.lean
  ------------------------------------------------------------
  P0 #1 (2026-12-02): Low-Energy Bad-Exterior Nonconcentration Bridge, Cutoff-Uniform
  Sufficient Criteria (L²→L⁴ Hypercontractivity and Dynamical Escape Rate), and Exact
  Metastable & Volume-Exponential Obstructions on the Stationary Three-Slice Wilson Law
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero `admit`,
  zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED on actual `VacuumThreeSliceLawWitness.threeSliceLaw E`,
  `CanonicalTransferOperatorVacuum.doobMarkovOp E`, `groundStateMeasure E`, and
  `SU2ThreeSliceBadExteriorVariance.wilsonGoodExterior L B m ε`):

  1. **Squared-Eigenfunction Weighted Bad-Exterior Probability & Exact Variance Bridge:**
     - `weightedBadMass E Good f s := ∫ p in (Good s)ᶜ, (f (Y0 p)) ^ 2 ∂(threeSliceLaw E)`,
       `weightedBadProb E Good f s := weightedBadMass E Good f s / l2NormSq (groundStateMeasure E) f`,
       `avgWeightedBadProb E Good f := (1 / 8) * ∑ s : ShiftClass, weightedBadProb E Good f s`.
     - `weightedBadMass_nonneg`, `weightedBadMass_le_l2NormSq`, `weightedBadProb_nonneg`,
       `weightedBadProb_le_one`, `avgWeightedBadProb_nonneg`, `avgWeightedBadProb_le_one`.
     - `badExteriorCondVar_le_weightedBadMass`: for any `exteriorSigma L B m s`-measurable `Good s`,
       `∫ p in (Good s)ᶜ, Var(f(Y₀) | 𝒢_s) d(threeSliceLaw E) ≤ weightedBadMass E Good f s`.
     - `avgBadExteriorCondVar_le_avgWeightedBadProb_mul_normSq` and its specialization
       `avgBadExteriorCondVar_wilson_le_avgWeightedBadProb` to `wilsonGoodExterior L B m ε`.

  2. **Low-Energy Sectors at Fixed Physical Time:**
     - `IsLowEnergyRange E M θ f`: `∃ g, (∀ U, f U = (doobMarkovOp E)^[M] g U) ∧ θ² · ‖g‖₂² ≤ ‖f‖₂²`.
     - `IsLowEnergyDirichlet E γ f`: `‖f‖₂² - ‖P f‖₂² ≤ γ · ‖f‖₂²`.
     - `eigenfunction_mem_isLowEnergyRange` and `eigenfunction_mem_isLowEnergyDirichlet`.

  3. **Cutoff-Uniform Sufficient Criteria for Low-Energy Bad-Exterior Nonconcentration
       (Exact Three-Slice Joint Law & Fixed-Physical-Time Scaling):**
     - **Route A (`L² → L⁴` Hypercontractivity at `M` steps):**
       `HasL2ToL4Hypercontractivity E M C₄` yields:
       - `weightedBadProb_le_of_hypercontractive`:
         `weightedBadProb E Good f s ≤ (C₄ / θ)² · √(μ.real (Good s)ᶜ)`,
       - `avgWeightedBadProb_le_of_hypercontractive`:
         `avgWeightedBadProb E Good f ≤ (C₄ / θ)² · √(avgBadExteriorProb E Good)`,
       - `avgBadExteriorCondVar_le_of_hypercontractive`,
         `avgBadExteriorCondVar_wilson_le_of_hypercontractive`, and
         `routeA_fixedPhysicalTime_scaling` (`θ = exp(-E_max · τ)` at fixed physical time
         with prefactor `C₄² · exp(2 E_max τ) · √(avgBadExteriorProb E Good)`).
         A cutoff application must supply the low-energy range and hypercontractivity at the
         chosen step count, using the actual elapsed time `τ = M · a`.
     - **Route B (Dynamical Escape Rate / Localized Dirichlet-Boundary Criterion on the Exact
       Three-Slice Joint Law `threeSliceLaw E`):**
       `HasBadEscapeBound E Good C_esc η` (stated directly on the joint three-slice integral
       `weightedBadMass E Good f s`, with no middle-slice reduction) yields on
       `IsLowEnergyDirichlet E γ`:
       - `avgWeightedBadProb_le_of_escape_bound`: `avgWeightedBadProb E Good f ≤ C_esc · (γ + η)`,
       - `avgBadExteriorCondVar_le_of_escape_bound`,
         `avgBadExteriorCondVar_wilson_le_of_escape_bound`, and
         `routeB_fixedPhysicalTime_scaling` (for `γ = 1 - exp(-2 E_max a) ≤ 2 E_max a` at
         lattice spacing `a ≥ 0`, giving prefactor `C_esc · (2 E_max a + η)`).
         A uniform bound below one follows if the limit superior of this prefactor is below one.

  4. **Exact Obstructions:**
     - **Obstruction 1 (`metastable_low_energy_concentrates_on_bad`):**
       Explicit 2-state reversible Markov chain on `Bool` (`true = Bad`, `false = Good`) with
       stationary bad probability `δ ∈ (0, 1/2)`. For ANY `δ ∈ (0, 1/2)`, ANY Dirichlet ceiling
       `γ > 0`, ANY `M : ℕ`, and ANY `θ ∈ (0, 1)`, there exists a valid sticky transition rate
       `ε ∈ (0, 1 - δ)` whose centered eigenfunction `f_B` satisfies `1 - λ² ≤ γ` and `θ ≤ λ^M`,
       YET its squared-eigenfunction weighted probability on `Bad` is identically `1 - δ → 1` as
       `δ → 0`. Rarity and low energy alone therefore do not imply squared-eigenfunction
       nonconcentration in an arbitrary reversible chain. The example concerns a state event.
     - **Finite-volume bound (`doobMarkovOp_sup_le_exp_volume_l2` & `hasL2ToL4Hypercontractivity_finiteVolume_exp_volume`):**
       On the actual finite-volume 4D `SU(2)` Wilson transfer operator, `wilsonTransferKernel_bounds_abs`
       and `psi0_sq_density_sandwich` prove unconditionally
       `|doobMarkovOp E g U| ≤ exp(24 |β| L³) · √(l2NormSq (groundStateMeasure E) g)` and hence
       `HasL2ToL4Hypercontractivity E (M + 1) (exp(24 |β| L³))`. This establishes finite-volume
       ultracontractivity/hypercontractivity. The explicit upper bound `exp(24 |β| L³)` grows
       exponentially with `|β| L³` (`finiteVolume_hypercontractivity_const_blowup`).
       The optimal constant is undetermined.

  classification: derived_lemma (weighted bad-exterior variance bridge, cutoff-uniform
    hypercontractivity and dynamical-escape criteria, metastable counterexample, and
    finite-volume Wilson ultracontractivity bound).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT prove cutoff-uniform `HasL2ToL4Hypercontractivity` or `HasBadEscapeBound`
    at weak coupling `β(a) → ∞` for the 4D `SU(2)` Wilson transfer operator.
  - The variance estimates are relative to the squared observable norm. Turning them into
    estimates relative to total exterior conditional variance requires another comparison
    or a directly relative estimate.
  - Does NOT prove a uniform bad-exterior probability bound `avgBadExteriorProb → 0` at weak coupling.
  - Does NOT prove the continuum 4D Yang–Mills mass gap (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Probability.CondVar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2ThreeSliceBadExteriorVarianceBridge
import MathIR.YM.R2ZeroModeH2OddWitnessVarianceBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.R2ZeroModeH2OddWitnessVarianceBridge

namespace MathIR.YM.SU2LowEnergyBadExteriorNonconcentration

noncomputable section

-- ============================================================================
-- Section 1: Squared-Eigenfunction Weighted Bad-Exterior Probability &
--            Exact Variance Bridge
-- ============================================================================

section WeightedBadExteriorBridge

variable {L B m : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)

/-- Squared-observable mass on the bad exterior `(Good s)ᶜ` under `threeSliceLaw E`. -/
def weightedBadMass (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (f : BoundedMeasurableObs Cfg) (s : ShiftClass) : ℝ :=
  ∫ p in (Good s)ᶜ, (f (Y0 p)) ^ 2 ∂(threeSliceLaw E)

/-- Squared-observable weighted bad-exterior probability for shift class `s`:
    `weightedBadMass E Good f s / l2NormSq (groundStateMeasure E) f`. -/
def weightedBadProb (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (f : BoundedMeasurableObs Cfg) (s : ShiftClass) : ℝ :=
  weightedBadMass E Good f s / l2NormSq (groundStateMeasure E) f

/-- Shift-averaged squared-observable weighted bad-exterior probability over all 8 shift classes. -/
def avgWeightedBadProb (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (f : BoundedMeasurableObs Cfg) : ℝ :=
  (1 / 8 : ℝ) * ∑ s : ShiftClass, weightedBadProb E Good f s

/-- Central-slice marginal identity on `threeSliceLaw E`:
    `∫ h(Y₀) d(threeSliceLaw E) = ∫ h d(groundStateMeasure E)`. -/
lemma integral_threeSliceLaw_Y0 (E : PrincipalEigenpair (spatialTorus3D L) β)
    (h : BoundedMeasurableObs Cfg) :
    ∫ p, h (Y0 p) ∂(threeSliceLaw E) = ∫ U, h U ∂(groundStateMeasure E) := by
  have hch := integral_threeSliceLaw_chain E 1 h 1
  rw [doobMarkovOp_one, mul_one_obs] at hch
  have hL : (fun p : ThreeSliceConfig (spatialTorus3D L) =>
      (1 : BoundedMeasurableObs Cfg) p.1.1 * h p.1.2 * (1 : BoundedMeasurableObs Cfg) p.2) =
      fun p => h (Y0 p) := by
    funext p
    change (1 : ℝ) * h (Y0 p) * 1 = h (Y0 p)
    ring
  have hR : (fun x : Cfg => (1 : BoundedMeasurableObs Cfg) x * doobMarkovOp E h x) =
      fun x => doobMarkovOp E h x := by
    funext x
    change (1 : ℝ) * doobMarkovOp E h x = doobMarkovOp E h x
    ring
  rw [hL, hR, integral_doobMarkovOp] at hch
  exact hch

/-- Central-slice `L²` identity on `threeSliceLaw E`:
    `∫ (f(Y₀))² d(threeSliceLaw E) = l2NormSq (groundStateMeasure E) f`. -/
lemma integral_threeSliceLaw_Y0_sq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) :
    ∫ p, (f (Y0 p)) ^ 2 ∂(threeSliceLaw E) = l2NormSq (groundStateMeasure E) f := by
  simpa [l2NormSq] using integral_threeSliceLaw_Y0 E (f.pow 2)

/-- Central-slice `L⁴` identity on `threeSliceLaw E`:
    `∫ (f(Y₀))⁴ d(threeSliceLaw E) = ∫ (f U)⁴ d(groundStateMeasure E)`. -/
lemma integral_threeSliceLaw_Y0_pow_four (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) :
    ∫ p, (f (Y0 p)) ^ 4 ∂(threeSliceLaw E) = ∫ U, (f U) ^ 4 ∂(groundStateMeasure E) := by
  simpa using integral_threeSliceLaw_Y0 E (f.pow 4)

lemma weightedBadMass_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (f : BoundedMeasurableObs Cfg) (s : ShiftClass) :
    0 ≤ weightedBadMass E Good f s :=
  setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)

lemma weightedBadMass_le_l2NormSq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (f : BoundedMeasurableObs Cfg) (s : ShiftClass) :
    weightedBadMass E Good f s ≤ l2NormSq (groundStateMeasure E) f := by
  unfold weightedBadMass
  rw [← integral_threeSliceLaw_Y0_sq E f]
  have hint : Integrable (fun p : ThreeSliceConfig (spatialTorus3D L) => (f (Y0 p)) ^ 2)
      (threeSliceLaw E) := (memLp_obs_Y0 E f).integrable_sq
  exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)

lemma weightedBadProb_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (f : BoundedMeasurableObs Cfg) (s : ShiftClass) :
    0 ≤ weightedBadProb E Good f s :=
  div_nonneg (weightedBadMass_nonneg E Good f s) (l2NormSq_nonneg (groundStateMeasure E) f)

lemma weightedBadProb_le_one (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (f : BoundedMeasurableObs Cfg) (s : ShiftClass) :
    weightedBadProb E Good f s ≤ 1 := by
  unfold weightedBadProb
  have hnn : 0 ≤ l2NormSq (groundStateMeasure E) f := l2NormSq_nonneg (groundStateMeasure E) f
  rcases hnn.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).mpr (weightedBadMass_le_l2NormSq E Good f s)

lemma avgWeightedBadProb_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (f : BoundedMeasurableObs Cfg) :
    0 ≤ avgWeightedBadProb E Good f := by
  unfold avgWeightedBadProb
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ => weightedBadProb_nonneg E Good f s)

lemma avgWeightedBadProb_le_one (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (f : BoundedMeasurableObs Cfg) :
    avgWeightedBadProb E Good f ≤ 1 := by
  unfold avgWeightedBadProb
  have hsum : ∑ s : ShiftClass, weightedBadProb E Good f s ≤ 8 := by
    calc ∑ s : ShiftClass, weightedBadProb E Good f s
        ≤ ∑ _s : ShiftClass, (1 : ℝ) :=
          Finset.sum_le_sum fun s _ => weightedBadProb_le_one E Good f s
      _ = 8 := by simp [ShiftClass]
  linarith

/-- Pointwise a.e. domination of conditional variance by conditional second moment:
    `Var[X; μ | m₁] ≤ᵐ[μ] μ[X² | m₁]`. -/
lemma condVar_le_condExp_sq_ae {Ω : Type*} {m₁ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] (hm : m₁ ≤ m₀) {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Var[X; μ | m₁] ≤ᵐ[μ] μ[fun ω => (X ω) ^ 2 | m₁] := by
  unfold condVar
  set H : Ω → ℝ := μ[X | m₁]
  set D : Ω → ℝ := fun ω => X ω - H ω
  have hIntSq : Integrable (fun ω => (X ω) ^ 2) μ := hX.integrable_sq
  have hIntX : Integrable X μ := hX.integrable one_le_two
  have hIntH : Integrable H μ := integrable_condExp
  have hH2 : MemLp H 2 μ := hX.condExp one_le_two
  have hHm : StronglyMeasurable[m₁] H := stronglyMeasurable_condExp
  have hD2 : MemLp D 2 μ := hX.sub hH2
  have hIntVar : Integrable (fun ω => (D ω) ^ 2) μ := hD2.integrable_sq
  have hCrossInt : Integrable (fun ω => 2 * (H ω * D ω)) μ :=
    (hH2.integrable_mul hD2).const_mul 2
  have hBiasInt : Integrable (fun ω => (H ω) ^ 2) μ := hH2.integrable_sq
  have hD_eq : D = X - H := rfl
  have hxe_zero : μ[D | m₁] =ᵐ[μ] 0 := by
    rw [hD_eq]
    filter_upwards [condExp_sub hIntX hIntH m₁,
      condExp_condExp_of_le le_rfl hm (f := X)] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply] at h1 ⊢
    linarith
  have hCrossZero : μ[H * D | m₁] =ᵐ[μ] 0 := by
    have hmul := condExp_mul_of_stronglyMeasurable_left hHm
      (hH2.integrable_mul hD2) (hD2.integrable one_le_two)
    filter_upwards [hmul, hxe_zero] with ω h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, mul_zero]
  have h2CrossZero : μ[fun ω => 2 * (H ω * D ω) | m₁] =ᵐ[μ] 0 := by
    have hsmul : (fun ω => 2 * (H ω * D ω)) = (2 : ℝ) • (H * D) := by
      funext ω; simp [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [hsmul]
    filter_upwards [condExp_smul (2 : ℝ) (H * D) m₁, hCrossZero] with ω h1 h2
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2, mul_zero]
  have hpt : (fun ω => (X ω) ^ 2) - (fun ω => (D ω) ^ 2) =
      (fun ω => 2 * (H ω * D ω)) + (fun ω => (H ω) ^ 2) := by
    funext ω; simp only [Pi.sub_apply, Pi.add_apply, D]; ring
  have hdiff := condExp_sub hIntSq hIntVar m₁
  have hadd := condExp_add hCrossInt hBiasInt m₁
  have hbias_nn : 0 ≤ᵐ[μ] μ[fun ω => (H ω) ^ 2 | m₁] :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _)
  filter_upwards [hdiff, hadd, h2CrossZero, hbias_nn] with ω hd ha hc0 hb
  have hpt_ce : μ[(fun ω => (X ω) ^ 2) - (fun ω => (D ω) ^ 2) | m₁] ω =
      μ[(fun ω => 2 * (H ω * D ω)) + (fun ω => (H ω) ^ 2) | m₁] ω := by
    rw [hpt]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hd ha hc0 hb
  change μ[fun ω => (D ω) ^ 2 | m₁] ω ≤ μ[fun ω => (X ω) ^ 2 | m₁] ω
  linarith

/-- **Single-shift-class variance-to-weighted-mass bridge:**
    For any `exteriorSigma L B m s`-measurable `Good s`,
    `∫_{(Good s)ᶜ} Var(f(Y₀) | 𝒢_s) d(threeSliceLaw E) ≤ weightedBadMass E Good f s`. -/
theorem badExteriorCondVar_le_weightedBadMass (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B m : ℕ) (s : ShiftClass)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (hGood : MeasurableSet[exteriorSigma L B m s] (Good s))
    (f : BoundedMeasurableObs Cfg) :
    ∫ p in (Good s)ᶜ, Var[(fun p => f (Y0 p)); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E) ≤
      weightedBadMass E Good f s := by
  have hae := condVar_le_condExp_sq_ae (exteriorSigma_le L B m s) (memLp_obs_Y0 E f)
  have hle : ∫ p in (Good s)ᶜ,
        Var[(fun p => f (Y0 p)); threeSliceLaw E | exteriorSigma L B m s] p ∂(threeSliceLaw E) ≤
      ∫ p in (Good s)ᶜ,
        (threeSliceLaw E)[fun p => (f (Y0 p)) ^ 2 | exteriorSigma L B m s] p
          ∂(threeSliceLaw E) :=
    integral_mono_ae
      (integrable_condVar_obs (L := L) (B := B) (m := m) E s f).integrableOn
      integrable_condExp.integrableOn
      (ae_restrict_of_ae hae)
  have hsqInt : Integrable (fun p : ThreeSliceConfig (spatialTorus3D L) => (f (Y0 p)) ^ 2)
      (threeSliceLaw E) := (memLp_obs_Y0 E f).integrable_sq
  have hce := setIntegral_condExp (exteriorSigma_le L B m s) hsqInt hGood.compl
  simpa [weightedBadMass, hce] using hle

/-- **Shift-averaged variance-to-weighted-probability bridge:**
    For any family of `exteriorSigma L B m s`-measurable good events `Good s`,
    `avgBadExteriorCondVar E B m Good f ≤ avgWeightedBadProb E Good f * l2NormSq (groundStateMeasure E) f`. -/
theorem avgBadExteriorCondVar_le_avgWeightedBadProb_mul_normSq
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (hGood : ∀ s, MeasurableSet[exteriorSigma L B m s] (Good s))
    (f : BoundedMeasurableObs Cfg) :
    avgBadExteriorCondVar E B m Good f ≤
      avgWeightedBadProb E Good f * l2NormSq (groundStateMeasure E) f := by
  unfold avgBadExteriorCondVar avgWeightedBadProb weightedBadProb
  have hnn : 0 ≤ l2NormSq (groundStateMeasure E) f := l2NormSq_nonneg (groundStateMeasure E) f
  rcases hnn.eq_or_lt with h0 | hpos
  · have hzero : ∀ s : ShiftClass,
        ∫ p in (Good s)ᶜ, Var[(fun p => f (Y0 p)); threeSliceLaw E | exteriorSigma L B m s] p
          ∂(threeSliceLaw E) ≤ 0 := fun s => by
      have h1 := badExteriorCondVar_le_weightedBadMass E B m s Good (hGood s) f
      have h2 := weightedBadMass_le_l2NormSq E Good f s
      linarith
    have hsum : ∑ s : ShiftClass,
        ∫ p in (Good s)ᶜ, Var[(fun p => f (Y0 p)); threeSliceLaw E | exteriorSigma L B m s] p
          ∂(threeSliceLaw E) ≤ 0 :=
      Finset.sum_nonpos fun s _ => hzero s
    rw [← h0, mul_zero]
    linarith
  · have hsum : ∑ s : ShiftClass,
        ∫ p in (Good s)ᶜ, Var[(fun p => f (Y0 p)); threeSliceLaw E | exteriorSigma L B m s] p
          ∂(threeSliceLaw E) ≤
        ∑ s : ShiftClass, weightedBadMass E Good f s :=
      Finset.sum_le_sum fun s _ => badExteriorCondVar_le_weightedBadMass E B m s Good (hGood s) f
    have hrew : (1 / 8 : ℝ) * (∑ s : ShiftClass,
          weightedBadMass E Good f s / l2NormSq (groundStateMeasure E) f) *
          l2NormSq (groundStateMeasure E) f =
        (1 / 8 : ℝ) * ∑ s : ShiftClass, weightedBadMass E Good f s := by
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      exact div_mul_cancel₀ _ hpos.ne'
    rw [hrew]
    linarith

/-- **Specialization to the concrete small-field Wilson good-exterior event `wilsonGoodExterior`:**
    `avgBadExteriorCondVar E B m (wilsonGoodExterior L B m ε) f ≤
      avgWeightedBadProb E (wilsonGoodExterior L B m ε) f * l2NormSq (groundStateMeasure E) f`. -/
theorem avgBadExteriorCondVar_wilson_le_avgWeightedBadProb
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ) (ε : ℝ)
    (f : BoundedMeasurableObs Cfg) :
    avgBadExteriorCondVar E B m (wilsonGoodExterior L B m ε) f ≤
      avgWeightedBadProb E (wilsonGoodExterior L B m ε) f *
        l2NormSq (groundStateMeasure E) f :=
  avgBadExteriorCondVar_le_avgWeightedBadProb_mul_normSq E B m (wilsonGoodExterior L B m ε)
    (fun s => measurableSet_wilsonGoodExterior L B m ε s) f

end WeightedBadExteriorBridge

-- ============================================================================
-- Section 2: Low-Energy Sectors at Fixed Physical Time
-- ============================================================================

section LowEnergySectors

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)

/-- Range-based low-energy sector at `M` transfer steps:
    `f = P^M g` with `θ² · ‖g‖₂² ≤ ‖f‖₂²`. -/
def IsLowEnergyRange (E : PrincipalEigenpair (spatialTorus3D L) β) (M : ℕ) (θ : ℝ)
    (f : BoundedMeasurableObs Cfg) : Prop :=
  ∃ g : BoundedMeasurableObs Cfg,
    (∀ U, f U = (doobMarkovOp E)^[M] g U) ∧
    θ ^ 2 * l2NormSq (groundStateMeasure E) g ≤ l2NormSq (groundStateMeasure E) f

/-- One-step Dirichlet low-energy sector:
    `‖f‖₂² - ‖P f‖₂² ≤ γ · ‖f‖₂²`. -/
def IsLowEnergyDirichlet (E : PrincipalEigenpair (spatialTorus3D L) β) (γ : ℝ)
    (f : BoundedMeasurableObs Cfg) : Prop :=
  l2NormSq (groundStateMeasure E) f - l2NormSq (groundStateMeasure E) (doobMarkovOp E f) ≤
    γ * l2NormSq (groundStateMeasure E) f

lemma doobMarkovOp_iterate_smul (E : PrincipalEigenpair (spatialTorus3D L) β)
    (M : ℕ) (c : ℝ) (f : BoundedMeasurableObs Cfg) :
    (doobMarkovOp E)^[M] (c • f) = c • (doobMarkovOp E)^[M] f := by
  induction M with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

lemma doobMarkovOp_iterate_eigen (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) {lam : ℝ}
    (heig : ∀ U, doobMarkovOp E f U = lam * f U) (M : ℕ) :
    ∀ U, (doobMarkovOp E)^[M] f U = lam ^ M * f U := by
  have h1 : doobMarkovOp E f = lam • f := by
    ext U; exact heig U
  have hM : (doobMarkovOp E)^[M] f = (lam ^ M) • f := by
    induction M with
    | zero =>
      ext U; change f U = 1 * f U; ring
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, h1, smul_smul, pow_succ]
  intro U
  have hU := congrArg (fun h : BoundedMeasurableObs Cfg => h U) hM
  simpa using hU

lemma l2NormSq_smul_obs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (c : ℝ) (f : BoundedMeasurableObs Ω) :
    l2NormSq μ (c • f) = c ^ 2 * l2NormSq μ f := by
  unfold l2NormSq
  have heq : (fun x : Ω => ((c • f) x) ^ 2) = fun x => c ^ 2 * (f x) ^ 2 := by
    funext x
    change (c * f x) ^ 2 = c ^ 2 * (f x) ^ 2
    ring
  rw [heq, integral_const_mul]

/-- Every eigenfunction `P f = lam · f` with `0 < θ ≤ |lam|^M` belongs to `IsLowEnergyRange E M θ`. -/
theorem eigenfunction_mem_isLowEnergyRange (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) {lam θ : ℝ} {M : ℕ}
    (heig : ∀ U, doobMarkovOp E f U = lam * f U)
    (hθ_pos : 0 < θ) (hθ : θ ≤ |lam| ^ M) :
    IsLowEnergyRange E M θ f := by
  have hlamM_ne : lam ^ M ≠ 0 := by
    intro h0
    have habs : |lam| ^ M = 0 := by rw [← abs_pow, h0, abs_zero]
    linarith
  refine ⟨(lam ^ M)⁻¹ • f, ?_, ?_⟩
  · intro U
    rw [doobMarkovOp_iterate_smul]
    change f U = (lam ^ M)⁻¹ * (doobMarkovOp E)^[M] f U
    rw [doobMarkovOp_iterate_eigen E f heig M U, ← mul_assoc, inv_mul_cancel₀ hlamM_ne, one_mul]
  · rw [l2NormSq_smul_obs]
    have hsq : θ ^ 2 ≤ (lam ^ M) ^ 2 := by
      have h1 : θ ^ 2 ≤ (|lam| ^ M) ^ 2 := pow_le_pow_left₀ hθ_pos.le hθ 2
      have h2 : (|lam| ^ M) ^ 2 = (lam ^ M) ^ 2 := by rw [← abs_pow, sq_abs]
      linarith
    have hinv_le : θ ^ 2 * ((lam ^ M)⁻¹) ^ 2 ≤ 1 := by
      have hpos : 0 < (lam ^ M) ^ 2 := sq_pos_of_ne_zero hlamM_ne
      rw [inv_pow, ← div_eq_mul_inv, div_le_one hpos]
      exact hsq
    calc θ ^ 2 * (((lam ^ M)⁻¹) ^ 2 * l2NormSq (groundStateMeasure E) f)
        = (θ ^ 2 * ((lam ^ M)⁻¹) ^ 2) * l2NormSq (groundStateMeasure E) f := by ring
      _ ≤ 1 * l2NormSq (groundStateMeasure E) f :=
          mul_le_mul_of_nonneg_right hinv_le (l2NormSq_nonneg (groundStateMeasure E) f)
      _ = l2NormSq (groundStateMeasure E) f := one_mul _

/-- Every eigenfunction `P f = lam · f` with `1 - lam² ≤ γ` belongs to `IsLowEnergyDirichlet E γ`. -/
theorem eigenfunction_mem_isLowEnergyDirichlet (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) {lam γ : ℝ}
    (heig : ∀ U, doobMarkovOp E f U = lam * f U) (hγ : 1 - lam ^ 2 ≤ γ) :
    IsLowEnergyDirichlet E γ f := by
  unfold IsLowEnergyDirichlet
  have h1 : doobMarkovOp E f = lam • f := by ext U; exact heig U
  rw [h1, l2NormSq_smul_obs]
  have hnn : 0 ≤ l2NormSq (groundStateMeasure E) f := l2NormSq_nonneg (groundStateMeasure E) f
  nlinarith

end LowEnergySectors

-- ============================================================================
-- Section 3: Cutoff-Uniform Sufficient Criteria (Route A: L²→L⁴ Hypercontractivity;
--            Route B: Dynamical Escape Rate)
-- ============================================================================

section CutoffUniformCriteria

variable {L B m : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)

/-- **Route A Hypothesis (`L² → L⁴` Hypercontractivity at `M` steps):**
    `∫ (P^M g)⁴ dπ ≤ C₄⁴ · (‖g‖₂²)²` for all bounded measurable `g`. -/
def HasL2ToL4Hypercontractivity (E : PrincipalEigenpair (spatialTorus3D L) β)
    (M : ℕ) (C₄ : ℝ) : Prop :=
  ∀ g : BoundedMeasurableObs Cfg,
    ∫ U, ((doobMarkovOp E)^[M] g U) ^ 4 ∂(groundStateMeasure E) ≤
      C₄ ^ 4 * (l2NormSq (groundStateMeasure E) g) ^ 2

/-- Cauchy–Schwarz on `threeSliceLaw E` bounding `weightedBadMass` by `√(∫ f⁴ dπ) · √(μ(Bad))`. -/
lemma weightedBadMass_le_sqrt_l4_mul_sqrt_prob
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (s : ShiftClass) (hGood : MeasurableSet (Good s))
    (f : BoundedMeasurableObs Cfg) :
    weightedBadMass E Good f s ≤
      Real.sqrt (∫ U, (f U) ^ 4 ∂(groundStateMeasure E)) *
        Real.sqrt ((threeSliceLaw E).real (Good s)ᶜ) := by
  set W : ThreeSliceConfig (spatialTorus3D L) → ℝ := fun p => (f (Y0 p)) ^ 2
  set Ind : ThreeSliceConfig (spatialTorus3D L) → ℝ := (Good s)ᶜ.indicator (fun _ => (1 : ℝ))
  obtain ⟨M, hM⟩ := f.bounded'
  have hW_meas : Measurable W :=
    (f.measurable'.comp (measurable_snd.comp measurable_fst)).pow_const 2
  have hW_lp : MemLp W 2 (threeSliceLaw E) := by
    refine MemLp.of_bound hW_meas.aestronglyMeasurable (M ^ 2)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := hM (Y0 p)
    change (f (Y0 p)) ^ 2 ≤ M ^ 2
    rw [← sq_abs (f (Y0 p))]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hInd_lp : MemLp Ind 2 (threeSliceLaw E) := by
    refine MemLp.of_bound
      ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator hGood.compl) 1
      (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ (Good s)ᶜ <;> simp [Ind, hp]
  have hrew : weightedBadMass E Good f s = ∫ p, W p * Ind p ∂(threeSliceLaw E) := by
    unfold weightedBadMass
    rw [← integral_indicator hGood.compl]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ (Good s)ᶜ <;> simp [W, Ind, hp]
  have hW2 : Integrable (fun p => (W p) ^ 2) (threeSliceLaw E) := hW_lp.integrable_sq
  have hI2 : Integrable (fun p => (Ind p) ^ 2) (threeSliceLaw E) := hInd_lp.integrable_sq
  have hWI : Integrable (fun p => W p * Ind p) (threeSliceLaw E) := hW_lp.integrable_mul hInd_lp
  have hW2_eq : ∫ p, (W p) ^ 2 ∂(threeSliceLaw E) = ∫ U, (f U) ^ 4 ∂(groundStateMeasure E) := by
    have hp4 : (fun p : ThreeSliceConfig (spatialTorus3D L) => (W p) ^ 2) =
        fun p => (f (Y0 p)) ^ 4 := by
      funext p; simp only [W]; ring
    rw [hp4, integral_threeSliceLaw_Y0_pow_four]
  have hI2_eq : ∫ p, (Ind p) ^ 2 ∂(threeSliceLaw E) = (threeSliceLaw E).real (Good s)ᶜ := by
    have heq : (fun p => (Ind p) ^ 2) = Ind := by
      funext p; by_cases hp : p ∈ (Good s)ᶜ <;> simp [Ind, hp]
    rw [heq, integral_indicator hGood.compl, setIntegral_const, smul_eq_mul, mul_one]
  set A := ∫ U, (f U) ^ 4 ∂(groundStateMeasure E)
  set Bval := weightedBadMass E Good f s
  set Cval := (threeSliceLaw E).real (Good s)ᶜ
  have hA_nn : 0 ≤ A := integral_nonneg fun U => by positivity
  have hB_nn : 0 ≤ Bval := weightedBadMass_nonneg E Good f s
  have hquad : ∀ t : ℝ, 0 ≤ Cval * (t * t) + (-2 * Bval) * t + A := by
    intro t
    have hnn : 0 ≤ ∫ p, (W p - t * Ind p) ^ 2 ∂(threeSliceLaw E) :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun p => (W p - t * Ind p) ^ 2) =
        fun p => ((W p) ^ 2 + (-2 * t) * (W p * Ind p)) + (t * t) * (Ind p) ^ 2 := by
      funext p; ring
    have h12 : Integrable (fun p => (W p) ^ 2 + (-2 * t) * (W p * Ind p)) (threeSliceLaw E) :=
      hW2.add (hWI.const_mul (-2 * t))
    have h3 : Integrable (fun p => (t * t) * (Ind p) ^ 2) (threeSliceLaw E) :=
      hI2.const_mul (t * t)
    have hint1 : ∫ p, ((W p) ^ 2 + (-2 * t) * (W p * Ind p)) + (t * t) * (Ind p) ^ 2
          ∂(threeSliceLaw E) =
        (∫ p, (W p) ^ 2 ∂(threeSliceLaw E) +
          (-2 * t) * ∫ p, W p * Ind p ∂(threeSliceLaw E)) +
        (t * t) * ∫ p, (Ind p) ^ 2 ∂(threeSliceLaw E) := by
      rw [integral_add h12 h3, integral_add hW2 (hWI.const_mul (-2 * t)),
        integral_const_mul, integral_const_mul]
    rw [hexp, hint1, hW2_eq, hI2_eq, ← hrew] at hnn
    linarith
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  have hsq : Bval ^ 2 ≤ A * Cval := by nlinarith
  calc Bval = Real.sqrt (Bval ^ 2) := (Real.sqrt_sq hB_nn).symm
    _ ≤ Real.sqrt (A * Cval) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt A * Real.sqrt Cval := Real.sqrt_mul hA_nn Cval

/-- **Route A (Single Shift Class):**
    Under `HasL2ToL4Hypercontractivity E M C₄` and `IsLowEnergyRange E M θ f`,
    `weightedBadProb E Good f s ≤ (C₄ / θ)² · √(μ.real (Good s)ᶜ)`. -/
theorem weightedBadProb_le_of_hypercontractive
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (s : ShiftClass) (hGood : MeasurableSet (Good s))
    {M : ℕ} {C₄ θ : ℝ} (_hC4 : 0 ≤ C₄) (hθ : 0 < θ)
    (hHC : HasL2ToL4Hypercontractivity E M C₄)
    {f : BoundedMeasurableObs Cfg}
    (hLE : IsLowEnergyRange E M θ f)
    (hf_pos : 0 < l2NormSq (groundStateMeasure E) f) :
    weightedBadProb E Good f s ≤
      (C₄ / θ) ^ 2 * Real.sqrt ((threeSliceLaw E).real (Good s)ᶜ) := by
  obtain ⟨g, hfg, hnorm⟩ := hLE
  have hl4 : ∫ U, (f U) ^ 4 ∂(groundStateMeasure E) ≤
      C₄ ^ 4 * (l2NormSq (groundStateMeasure E) g) ^ 2 := by
    have heq : (fun U => (f U) ^ 4) = fun U => ((doobMarkovOp E)^[M] g U) ^ 4 := by
      funext U; rw [hfg U]
    rw [heq]
    exact hHC g
  have hsqrt_l4 : Real.sqrt (∫ U, (f U) ^ 4 ∂(groundStateMeasure E)) ≤
      C₄ ^ 2 * l2NormSq (groundStateMeasure E) g := by
    have hrhs : C₄ ^ 4 * (l2NormSq (groundStateMeasure E) g) ^ 2 =
        (C₄ ^ 2 * l2NormSq (groundStateMeasure E) g) ^ 2 := by ring
    calc Real.sqrt (∫ U, (f U) ^ 4 ∂(groundStateMeasure E))
        ≤ Real.sqrt ((C₄ ^ 2 * l2NormSq (groundStateMeasure E) g) ^ 2) := by
          rw [← hrhs]; exact Real.sqrt_le_sqrt hl4
      _ = C₄ ^ 2 * l2NormSq (groundStateMeasure E) g :=
          Real.sqrt_sq (mul_nonneg (sq_nonneg C₄) (l2NormSq_nonneg (groundStateMeasure E) g))
  have hsqrt_f : Real.sqrt (∫ U, (f U) ^ 4 ∂(groundStateMeasure E)) ≤
      (C₄ / θ) ^ 2 * l2NormSq (groundStateMeasure E) f := by
    have h1 : θ ^ 2 * Real.sqrt (∫ U, (f U) ^ 4 ∂(groundStateMeasure E)) ≤
        C₄ ^ 2 * l2NormSq (groundStateMeasure E) f := by
      calc θ ^ 2 * Real.sqrt (∫ U, (f U) ^ 4 ∂(groundStateMeasure E))
          ≤ θ ^ 2 * (C₄ ^ 2 * l2NormSq (groundStateMeasure E) g) :=
            mul_le_mul_of_nonneg_left hsqrt_l4 (sq_nonneg θ)
        _ = C₄ ^ 2 * (θ ^ 2 * l2NormSq (groundStateMeasure E) g) := by ring
        _ ≤ C₄ ^ 2 * l2NormSq (groundStateMeasure E) f :=
            mul_le_mul_of_nonneg_left hnorm (sq_nonneg C₄)
    have hθ2 : 0 < θ ^ 2 := sq_pos_of_pos hθ
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hθ2]
    linarith
  unfold weightedBadProb
  rw [div_le_iff₀ hf_pos]
  calc weightedBadMass E Good f s
      ≤ Real.sqrt (∫ U, (f U) ^ 4 ∂(groundStateMeasure E)) *
          Real.sqrt ((threeSliceLaw E).real (Good s)ᶜ) :=
        weightedBadMass_le_sqrt_l4_mul_sqrt_prob E Good s hGood f
    _ ≤ ((C₄ / θ) ^ 2 * l2NormSq (groundStateMeasure E) f) *
          Real.sqrt ((threeSliceLaw E).real (Good s)ᶜ) :=
        mul_le_mul_of_nonneg_right hsqrt_f (Real.sqrt_nonneg _)
    _ = (C₄ / θ) ^ 2 * Real.sqrt ((threeSliceLaw E).real (Good s)ᶜ) *
          l2NormSq (groundStateMeasure E) f := by ring

/-- Finite-sum concavity of `Real.sqrt` on the 8 shift classes:
    `(1/8) ∑ s, √(p s) ≤ √((1/8) ∑ s, p s)` for `∀ s, 0 ≤ p s`. -/
lemma avg_sqrt_shiftClass_le_sqrt_avg (p : ShiftClass → ℝ) (hp : ∀ s, 0 ≤ p s) :
    (1 / 8 : ℝ) * ∑ s : ShiftClass, Real.sqrt (p s) ≤
      Real.sqrt ((1 / 8 : ℝ) * ∑ s : ShiftClass, p s) := by
  have hcs : (∑ s : ShiftClass, Real.sqrt (p s)) ^ 2 ≤ 8 * ∑ s : ShiftClass, p s := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ShiftClass)
      (fun _ => (1 : ℝ)) (fun s => Real.sqrt (p s))
    have h1 : (∑ s : ShiftClass, (1 : ℝ) * Real.sqrt (p s)) = ∑ s : ShiftClass, Real.sqrt (p s) := by
      simp
    have h2 : (∑ _s : ShiftClass, (1 : ℝ) ^ 2) = 8 := by simp [ShiftClass]
    have h3 : (∑ s : ShiftClass, Real.sqrt (p s) ^ 2) = ∑ s : ShiftClass, p s := by
      refine Finset.sum_congr rfl fun s _ => Real.sq_sqrt (hp s)
    rw [h1, h2, h3] at hsq
    exact hsq
  have hnn : 0 ≤ (1 / 8 : ℝ) * ∑ s : ShiftClass, Real.sqrt (p s) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ => Real.sqrt_nonneg _)
  have hsq_le : ((1 / 8 : ℝ) * ∑ s : ShiftClass, Real.sqrt (p s)) ^ 2 ≤
      (1 / 8 : ℝ) * ∑ s : ShiftClass, p s := by
    nlinarith
  calc (1 / 8 : ℝ) * ∑ s : ShiftClass, Real.sqrt (p s)
      = Real.sqrt (((1 / 8 : ℝ) * ∑ s : ShiftClass, Real.sqrt (p s)) ^ 2) :=
        (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((1 / 8 : ℝ) * ∑ s : ShiftClass, p s) := Real.sqrt_le_sqrt hsq_le

/-- **Route A (Shift-Averaged Weighted Probability):**
    Under `HasL2ToL4Hypercontractivity E M C₄` and `IsLowEnergyRange E M θ f`,
    `avgWeightedBadProb E Good f ≤ (C₄ / θ)² · √(avgBadExteriorProb E Good)`. -/
theorem avgWeightedBadProb_le_of_hypercontractive
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (hGood : ∀ s, MeasurableSet (Good s))
    {M : ℕ} {C₄ θ : ℝ} (hC4 : 0 ≤ C₄) (hθ : 0 < θ)
    (hHC : HasL2ToL4Hypercontractivity E M C₄)
    {f : BoundedMeasurableObs Cfg}
    (hLE : IsLowEnergyRange E M θ f)
    (hf_pos : 0 < l2NormSq (groundStateMeasure E) f) :
    avgWeightedBadProb E Good f ≤
      (C₄ / θ) ^ 2 * Real.sqrt (avgBadExteriorProb E Good) := by
  unfold avgWeightedBadProb avgBadExteriorProb
  have hsum : ∑ s : ShiftClass, weightedBadProb E Good f s ≤
      (C₄ / θ) ^ 2 * ∑ s : ShiftClass, Real.sqrt ((threeSliceLaw E).real (Good s)ᶜ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ =>
      weightedBadProb_le_of_hypercontractive E Good s (hGood s) hC4 hθ hHC hLE hf_pos
  have havg := avg_sqrt_shiftClass_le_sqrt_avg
    (fun s => (threeSliceLaw E).real (Good s)ᶜ) (fun _ => ENNReal.toReal_nonneg)
  calc (1 / 8 : ℝ) * ∑ s : ShiftClass, weightedBadProb E Good f s
      ≤ (1 / 8 : ℝ) * ((C₄ / θ) ^ 2 *
          ∑ s : ShiftClass, Real.sqrt ((threeSliceLaw E).real (Good s)ᶜ)) := by
        linarith
    _ = (C₄ / θ) ^ 2 * ((1 / 8 : ℝ) *
          ∑ s : ShiftClass, Real.sqrt ((threeSliceLaw E).real (Good s)ᶜ)) := by ring
    _ ≤ (C₄ / θ) ^ 2 * Real.sqrt ((1 / 8 : ℝ) *
          ∑ s : ShiftClass, (threeSliceLaw E).real (Good s)ᶜ) :=
        mul_le_mul_of_nonneg_left havg (sq_nonneg _)

/-- **Route A (Full Conditional-Variance Bridge):**
    Under `HasL2ToL4Hypercontractivity E M C₄` and `IsLowEnergyRange E M θ f`,
    `avgBadExteriorCondVar E B m Good f ≤ (C₄ / θ)² · √(avgBadExteriorProb E Good) · ‖f‖₂²`. -/
theorem avgBadExteriorCondVar_le_of_hypercontractive
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (hGood : ∀ s, MeasurableSet[exteriorSigma L B m s] (Good s))
    {M : ℕ} {C₄ θ : ℝ} (hC4 : 0 ≤ C₄) (hθ : 0 < θ)
    (hHC : HasL2ToL4Hypercontractivity E M C₄)
    {f : BoundedMeasurableObs Cfg}
    (hLE : IsLowEnergyRange E M θ f) :
    avgBadExteriorCondVar E B m Good f ≤
      (C₄ / θ) ^ 2 * Real.sqrt (avgBadExteriorProb E Good) *
        l2NormSq (groundStateMeasure E) f := by
  have h1 := avgBadExteriorCondVar_le_avgWeightedBadProb_mul_normSq E B m Good hGood f
  have hnn : 0 ≤ l2NormSq (groundStateMeasure E) f := l2NormSq_nonneg (groundStateMeasure E) f
  rcases hnn.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero] at h1 ⊢
    exact h1
  · have h2 := avgWeightedBadProb_le_of_hypercontractive E Good
      (fun s => exteriorSigma_le L B m s (Good s) (hGood s)) hC4 hθ hHC hLE hpos
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hpos.le)

/-- **Route A specialized to `wilsonGoodExterior L B m ε`.** -/
theorem avgBadExteriorCondVar_wilson_le_of_hypercontractive
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ) (ε : ℝ)
    {M : ℕ} {C₄ θ : ℝ} (hC4 : 0 ≤ C₄) (hθ : 0 < θ)
    (hHC : HasL2ToL4Hypercontractivity E M C₄)
    {f : BoundedMeasurableObs Cfg}
    (hLE : IsLowEnergyRange E M θ f) :
    avgBadExteriorCondVar E B m (wilsonGoodExterior L B m ε) f ≤
      (C₄ / θ) ^ 2 * Real.sqrt (avgBadExteriorProb E (wilsonGoodExterior L B m ε)) *
        l2NormSq (groundStateMeasure E) f :=
  avgBadExteriorCondVar_le_of_hypercontractive E B m (wilsonGoodExterior L B m ε)
    (fun s => measurableSet_wilsonGoodExterior L B m ε s) hC4 hθ hHC hLE

/-- **Route A Fixed-Physical-Time Scaling (`τ = M · a`, `θ = exp(-E_max · τ)`):**
    This pointwise estimate substitutes `θ = exp(-E_max · τ)` in the supplied low-energy range.
    For a cutoff family at target time `t > 0`, one may choose `M = ceil(t/a)` and use
    the elapsed time `τ = M · a ∈ [t,t+a)`. If the low-energy range and a uniform
    hypercontractivity bound hold at those step counts, and the average bad-exterior probability
    tends to zero, the prefactor tends to zero. -/
theorem routeA_fixedPhysicalTime_scaling
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (hGood : ∀ s, MeasurableSet[exteriorSigma L B m s] (Good s))
    {M : ℕ} {C₄ E_max τ : ℝ} (hC4 : 0 ≤ C₄)
    (hHC : HasL2ToL4Hypercontractivity E M C₄)
    {f : BoundedMeasurableObs Cfg}
    (hLE : IsLowEnergyRange E M (Real.exp (-E_max * τ)) f) :
    avgBadExteriorCondVar E B m Good f ≤
      C₄ ^ 2 * Real.exp (2 * E_max * τ) * Real.sqrt (avgBadExteriorProb E Good) *
        l2NormSq (groundStateMeasure E) f := by
  have h1 := avgBadExteriorCondVar_le_of_hypercontractive E B m Good hGood hC4
    (Real.exp_pos (-E_max * τ)) hHC hLE
  have hrew : (C₄ / Real.exp (-E_max * τ)) ^ 2 = C₄ ^ 2 * Real.exp (2 * E_max * τ) := by
    rw [div_pow, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; push_cast; ring
  rwa [hrew] at h1

/-- **Route B Hypothesis (Dynamical Escape-Rate / Localized Dirichlet-Boundary Criterion):**
    Independent of `L⁴/L²` hypercontractivity and stated directly on the exact three-slice joint
    law `threeSliceLaw E` (via `weightedBadMass E Good f s`, without any middle-slice reduction):
    the shift-averaged squared mass on bad exteriors is controlled by the one-step Dirichlet form
    plus a small remainder `η · ‖f‖₂²`. -/
def HasBadEscapeBound (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (C_esc η : ℝ) : Prop :=
  ∀ f : BoundedMeasurableObs Cfg,
    (1 / 8 : ℝ) * ∑ s : ShiftClass, weightedBadMass E Good f s ≤
      C_esc * ((l2NormSq (groundStateMeasure E) f -
          l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) +
        η * l2NormSq (groundStateMeasure E) f)

/-- **Route B (Shift-Averaged Weighted Probability):**
    Under `HasBadEscapeBound E Good C_esc η` (`0 ≤ C_esc`) and `IsLowEnergyDirichlet E γ f`
    (`0 < ‖f‖₂²`), `avgWeightedBadProb E Good f ≤ C_esc · (γ + η)`. -/
theorem avgWeightedBadProb_le_of_escape_bound
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    {C_esc η γ : ℝ} (hC : 0 ≤ C_esc)
    (hEsc : HasBadEscapeBound E Good C_esc η)
    {f : BoundedMeasurableObs Cfg}
    (hLE : IsLowEnergyDirichlet E γ f)
    (hf_pos : 0 < l2NormSq (groundStateMeasure E) f) :
    avgWeightedBadProb E Good f ≤ C_esc * (γ + η) := by
  unfold IsLowEnergyDirichlet at hLE
  have h1 := hEsc f
  have h2 : (1 / 8 : ℝ) * ∑ s : ShiftClass, weightedBadMass E Good f s ≤
      C_esc * (γ + η) * l2NormSq (groundStateMeasure E) f := by
    calc (1 / 8 : ℝ) * ∑ s : ShiftClass, weightedBadMass E Good f s
        ≤ C_esc * ((l2NormSq (groundStateMeasure E) f -
            l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) +
          η * l2NormSq (groundStateMeasure E) f) := h1
      _ ≤ C_esc * (γ * l2NormSq (groundStateMeasure E) f +
            η * l2NormSq (groundStateMeasure E) f) :=
          mul_le_mul_of_nonneg_left (by linarith [hLE]) hC
      _ = C_esc * (γ + η) * l2NormSq (groundStateMeasure E) f := by ring
  have hrew : avgWeightedBadProb E Good f * l2NormSq (groundStateMeasure E) f =
      (1 / 8 : ℝ) * ∑ s : ShiftClass, weightedBadMass E Good f s := by
    unfold avgWeightedBadProb weightedBadProb
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ => div_mul_cancel₀ _ hf_pos.ne'
  have h3 : avgWeightedBadProb E Good f * l2NormSq (groundStateMeasure E) f ≤
      C_esc * (γ + η) * l2NormSq (groundStateMeasure E) f := by
    rwa [hrew]
  exact le_of_mul_le_mul_right h3 hf_pos

/-- **Route B (Full Conditional-Variance Bridge):**
    Under `HasBadEscapeBound E Good C_esc η` (`0 ≤ C_esc`) and `IsLowEnergyDirichlet E γ f`,
    `avgBadExteriorCondVar E B m Good f ≤ C_esc · (γ + η) · ‖f‖₂²`. -/
theorem avgBadExteriorCondVar_le_of_escape_bound
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (hGood : ∀ s, MeasurableSet[exteriorSigma L B m s] (Good s))
    {C_esc η γ : ℝ} (hC : 0 ≤ C_esc)
    (hEsc : HasBadEscapeBound E Good C_esc η)
    {f : BoundedMeasurableObs Cfg}
    (hLE : IsLowEnergyDirichlet E γ f) :
    avgBadExteriorCondVar E B m Good f ≤
      C_esc * (γ + η) * l2NormSq (groundStateMeasure E) f := by
  have h1 := avgBadExteriorCondVar_le_avgWeightedBadProb_mul_normSq E B m Good hGood f
  have hnn : 0 ≤ l2NormSq (groundStateMeasure E) f := l2NormSq_nonneg (groundStateMeasure E) f
  rcases hnn.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero] at h1 ⊢
    exact h1
  · have h2 := avgWeightedBadProb_le_of_escape_bound E Good hC hEsc hLE hpos
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hpos.le)

/-- **Route B specialized to `wilsonGoodExterior L B m ε`.** -/
theorem avgBadExteriorCondVar_wilson_le_of_escape_bound
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ) (ε : ℝ)
    {C_esc η γ : ℝ} (hC : 0 ≤ C_esc)
    (hEsc : HasBadEscapeBound E (wilsonGoodExterior L B m ε) C_esc η)
    {f : BoundedMeasurableObs Cfg}
    (hLE : IsLowEnergyDirichlet E γ f) :
    avgBadExteriorCondVar E B m (wilsonGoodExterior L B m ε) f ≤
      C_esc * (γ + η) * l2NormSq (groundStateMeasure E) f :=
  avgBadExteriorCondVar_le_of_escape_bound E B m (wilsonGoodExterior L B m ε)
    (fun s => measurableSet_wilsonGoodExterior L B m ε s) hC hEsc hLE

/-- **Route B Fixed-Physical-Time Scaling (`γ = 1 - exp(-2 E_max a) ≤ 2 E_max a`):**
    At lattice spacing `a ≥ 0` and physical energy ceiling `E_max ≥ 0`, any observable in the
    low-energy Dirichlet sector `IsLowEnergyDirichlet E (1 - exp(-2 E_max a))` (in particular any
    eigenfunction with `exp(-E_max a) ≤ |λ|`) satisfies
    `avgBadExteriorCondVar E B m Good f ≤ C_esc · (2 E_max a + η) · ‖f‖₂²`.
    For example, `C_esc · a → 0` and `limsup (C_esc · η) < 1` suffice for a uniform
    prefactor below one. To get convergence to zero under the former condition, require
    `C_esc · η → 0`. -/
theorem routeB_fixedPhysicalTime_scaling
    (E : PrincipalEigenpair (spatialTorus3D L) β) (B m : ℕ)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (hGood : ∀ s, MeasurableSet[exteriorSigma L B m s] (Good s))
    {C_esc η E_max a : ℝ} (hC : 0 ≤ C_esc)
    (hEsc : HasBadEscapeBound E Good C_esc η)
    {f : BoundedMeasurableObs Cfg}
    (hLE : IsLowEnergyDirichlet E (1 - Real.exp (-2 * E_max * a)) f) :
    avgBadExteriorCondVar E B m Good f ≤
      C_esc * (2 * E_max * a + η) * l2NormSq (groundStateMeasure E) f := by
  have hexp : 1 - Real.exp (-2 * E_max * a) ≤ 2 * E_max * a := by
    have h1 : -2 * E_max * a + 1 ≤ Real.exp (-2 * E_max * a) := Real.add_one_le_exp _
    linarith
  have h1 := avgBadExteriorCondVar_le_of_escape_bound E B m Good hGood hC hEsc hLE
  have hnn : 0 ≤ l2NormSq (groundStateMeasure E) f := l2NormSq_nonneg (groundStateMeasure E) f
  have h2 : C_esc * ((1 - Real.exp (-2 * E_max * a)) + η) ≤ C_esc * (2 * E_max * a + η) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hnn)

end CutoffUniformCriteria

-- ============================================================================
-- Section 4: Exact Obstructions
--            (1) Metastable Low-Energy Counterexample
--            (2) Finite-Volume Wilson L²→L^∞ Ultracontractivity & Volume Blowup
-- ============================================================================

section ExactObstructions

-- ----------------------------------------------------------------------------
-- 4.1 Obstruction 1: Explicit 2-State Metastable Low-Energy Counterexample
-- ----------------------------------------------------------------------------

/-- Stationary distribution on `Bool` (`true = Bad` with weight `δ`, `false = Good` with `1 - δ`). -/
def twoStatePi (δ : ℝ) : Bool → ℝ :=
  fun b => if b then δ else 1 - δ

/-- Sticky 2-state transition matrix reversible w.r.t. `twoStatePi δ`:
    `P(true, false) = ε`, `P(false, true) = ε · δ / (1 - δ)`. -/
def twoStateP (δ ε : ℝ) : Bool → Bool → ℝ
  | true, true => 1 - ε
  | true, false => ε
  | false, true => ε * δ / (1 - δ)
  | false, false => 1 - ε * δ / (1 - δ)

/-- Markov operator action on `Bool → ℝ`. -/
def twoStateApply (P : Bool → Bool → ℝ) (f : Bool → ℝ) (x : Bool) : ℝ :=
  ∑ y : Bool, P x y * f y

/-- Stationary `L²` norm squared on `Bool`. -/
def twoStateNormSq (π : Bool → ℝ) (f : Bool → ℝ) : ℝ :=
  ∑ x : Bool, π x * (f x) ^ 2

/-- Centered bad-event eigenfunction `f_B(true) = 1 - δ`, `f_B(false) = -δ`. -/
def twoStateBadObs (δ : ℝ) : Bool → ℝ :=
  fun b => if b then 1 - δ else -δ

lemma twoStatePi_sum (δ : ℝ) : ∑ x : Bool, twoStatePi δ x = 1 := by
  simp [twoStatePi]

lemma twoStateP_row_sum (δ ε : ℝ) (x : Bool) :
    ∑ y : Bool, twoStateP δ ε x y = 1 := by
  cases x <;> simp [twoStateP]

lemma twoStateP_nonneg {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 - δ) (x y : Bool) :
    0 ≤ twoStateP δ ε x y := by
  have h1mδ : 0 < 1 - δ := by linarith
  have hfrac_nn : 0 ≤ ε * δ / (1 - δ) := div_nonneg (mul_nonneg hε0.le hδ0.le) h1mδ.le
  have hfrac_le : ε * δ / (1 - δ) ≤ 1 := by
    rw [div_le_one h1mδ]
    nlinarith
  cases x <;> cases y <;> simp only [twoStateP] <;> linarith

lemma twoStateP_reversible {δ ε : ℝ} (hδ1 : δ < 1) (x y : Bool) :
    twoStatePi δ x * twoStateP δ ε x y = twoStatePi δ y * twoStateP δ ε y x := by
  have hne : 1 - δ ≠ 0 := by linarith
  cases x <;> cases y <;> simp only [twoStatePi, twoStateP, ↓reduceIte, Bool.false_eq_true] <;>
    field_simp [hne]

lemma twoStateBadObs_mean_zero (δ : ℝ) :
    ∑ x : Bool, twoStatePi δ x * twoStateBadObs δ x = 0 := by
  simp [twoStatePi, twoStateBadObs]; ring

lemma twoStateBadObs_normSq (δ : ℝ) :
    twoStateNormSq (twoStatePi δ) (twoStateBadObs δ) = δ * (1 - δ) := by
  simp [twoStateNormSq, twoStatePi, twoStateBadObs]; ring

lemma twoStateBadObs_eigen {δ ε : ℝ} (hδ1 : δ < 1) (x : Bool) :
    twoStateApply (twoStateP δ ε) (twoStateBadObs δ) x =
      (1 - ε / (1 - δ)) * twoStateBadObs δ x := by
  have hne : 1 - δ ≠ 0 := by linarith
  cases x <;> simp only [twoStateApply, Fintype.sum_bool, twoStateP, twoStateBadObs,
    ↓reduceIte, Bool.false_eq_true] <;> field_simp [hne] <;> ring

lemma twoStateBadObs_iterate_eigen {δ ε : ℝ} (hδ1 : δ < 1) (M : ℕ) (x : Bool) :
    (twoStateApply (twoStateP δ ε))^[M] (twoStateBadObs δ) x =
      (1 - ε / (1 - δ)) ^ M * twoStateBadObs δ x := by
  induction M generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ∑ y : Bool, twoStateP δ ε x y *
        ((twoStateApply (twoStateP δ ε))^[k] (twoStateBadObs δ) y) = _
    simp_rw [ih]
    have hpull : (∑ y : Bool, twoStateP δ ε x y *
          ((1 - ε / (1 - δ)) ^ k * twoStateBadObs δ y)) =
        (1 - ε / (1 - δ)) ^ k * twoStateApply (twoStateP δ ε) (twoStateBadObs δ) x := by
      unfold twoStateApply
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hpull, twoStateBadObs_eigen hδ1 x, pow_succ']
    ring

lemma twoStateBadObs_weightedBadProb {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (twoStatePi δ true * (twoStateBadObs δ true) ^ 2) /
      twoStateNormSq (twoStatePi δ) (twoStateBadObs δ) = 1 - δ := by
  rw [twoStateBadObs_normSq]
  simp only [twoStatePi, twoStateBadObs, ↓reduceIte]
  have hne1 : δ ≠ 0 := hδ0.ne'
  have hne2 : 1 - δ ≠ 0 := by linarith
  field_simp [hne1, hne2]

private lemma one_sub_pow_ge_one_sub_mul (t : ℝ) (ht1 : t ≤ 1) (M : ℕ) :
    1 - (M : ℝ) * t ≤ (1 - t) ^ M := by
  induction M with
  | zero => simp
  | succ k ih =>
    have h1t : 0 ≤ 1 - t := by linarith
    have hstep : (1 - (k : ℝ) * t) * (1 - t) ≤ (1 - t) ^ k * (1 - t) :=
      mul_le_mul_of_nonneg_right ih h1t
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hkt : 0 ≤ (k : ℝ) * t ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg t)
    rw [pow_succ, hcast]
    nlinarith

/-- **Obstruction 1 — Explicit Metastable Low-Energy Counterexample:**
    For ANY bad-event probability `δ ∈ (0, 1/2)`, ANY Dirichlet ceiling `γ > 0`, ANY time step
    `M : ℕ`, and ANY range threshold `θ ∈ (0, 1)`, there exists a valid reversible stochastic
    Markov matrix `P = twoStateP δ ε` (`0 < ε < 1 - δ`) with stationary bad probability
    `π(true) = δ` whose centered eigenfunction `f_B = twoStateBadObs δ` satisfies:
    1. `0 < λ < 1` (`λ = 1 - ε / (1 - δ)`),
    2. one-step Dirichlet ratio `1 - λ² ≤ γ` (and `‖f_B‖₂² - ‖P f_B‖₂² ≤ γ · ‖f_B‖₂²`),
    3. `M`-step eigenvalue `θ ≤ λ^M`,
    4. YET its squared-eigenfunction weighted probability on `Bad = {true}` is identically `1 - δ`
       (which tends to `1` as `δ → 0`). -/
theorem metastable_low_energy_concentrates_on_bad
    {δ γ θ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hγ : 0 < γ)
    (M : ℕ) (_hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 - δ ∧
      (∀ x y, 0 ≤ twoStateP δ ε x y) ∧
      (∀ x, ∑ y : Bool, twoStateP δ ε x y = 1) ∧
      (∀ x y, twoStatePi δ x * twoStateP δ ε x y = twoStatePi δ y * twoStateP δ ε y x) ∧
      (∑ x : Bool, twoStatePi δ x * twoStateBadObs δ x = 0) ∧
      (0 < twoStateNormSq (twoStatePi δ) (twoStateBadObs δ)) ∧
      (∀ x, twoStateApply (twoStateP δ ε) (twoStateBadObs δ) x =
        (1 - ε / (1 - δ)) * twoStateBadObs δ x) ∧
      (1 - (1 - ε / (1 - δ)) ^ 2 ≤ γ) ∧
      (twoStateNormSq (twoStatePi δ) (twoStateBadObs δ) -
        twoStateNormSq (twoStatePi δ) (twoStateApply (twoStateP δ ε) (twoStateBadObs δ)) ≤
          γ * twoStateNormSq (twoStatePi δ) (twoStateBadObs δ)) ∧
      (θ ≤ (1 - ε / (1 - δ)) ^ M) ∧
      ((twoStatePi δ true * (twoStateBadObs δ true) ^ 2) /
        twoStateNormSq (twoStatePi δ) (twoStateBadObs δ) = 1 - δ) := by
  set t : ℝ := min (1 / 2) (min (γ / 2) ((1 - θ) / ((M : ℝ) + 1)))
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have ht_pos : 0 < t := by
    refine lt_min (by norm_num) (lt_min (by linarith) (div_pos (by linarith) hM1))
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_γ : t ≤ γ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_θ : t ≤ (1 - θ) / ((M : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have h1mδ : 0 < 1 - δ := by linarith
  set ε : ℝ := t * (1 - δ)
  have hε0 : 0 < ε := mul_pos ht_pos h1mδ
  have hε1 : ε < 1 - δ := by nlinarith
  have hdiv : ε / (1 - δ) = t := mul_div_cancel_right₀ t h1mδ.ne'
  have hdir : 1 - (1 - ε / (1 - δ)) ^ 2 ≤ γ := by
    rw [hdiv]
    nlinarith [sq_nonneg t]
  have hpow : θ ≤ (1 - ε / (1 - δ)) ^ M := by
    rw [hdiv]
    have hbern := one_sub_pow_ge_one_sub_mul t (by linarith) M
    have hMt : (M : ℝ) * t ≤ 1 - θ := by
      have h1 : ((M : ℝ) + 1) * t ≤ 1 - θ := by
        rwa [le_div_iff₀' hM1] at ht_le_θ
      nlinarith
    linarith
  have hnorm_pos : 0 < twoStateNormSq (twoStatePi δ) (twoStateBadObs δ) := by
    rw [twoStateBadObs_normSq]
    exact mul_pos hδ0 h1mδ
  have hdir_form :
      twoStateNormSq (twoStatePi δ) (twoStateBadObs δ) -
        twoStateNormSq (twoStatePi δ) (twoStateApply (twoStateP δ ε) (twoStateBadObs δ)) ≤
        γ * twoStateNormSq (twoStatePi δ) (twoStateBadObs δ) := by
    have hPnorm :
        twoStateNormSq (twoStatePi δ) (twoStateApply (twoStateP δ ε) (twoStateBadObs δ)) =
          (1 - ε / (1 - δ)) ^ 2 * twoStateNormSq (twoStatePi δ) (twoStateBadObs δ) := by
      unfold twoStateNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [twoStateBadObs_eigen (by linarith) x]
      ring
    rw [hPnorm]
    nlinarith
  refine ⟨ε, hε0, hε1, twoStateP_nonneg hδ0 hδ1 hε0 hε1, twoStateP_row_sum δ ε,
    twoStateP_reversible (by linarith), twoStateBadObs_mean_zero δ, hnorm_pos,
    twoStateBadObs_eigen (by linarith), hdir, hdir_form, hpow,
    twoStateBadObs_weightedBadProb hδ0 (by linarith)⟩

-- ----------------------------------------------------------------------------
-- 4.2 Obstruction 2: Actual Finite-Volume Wilson L²→L^∞ Ultracontractivity
--                    and Volume-Exponential Blowup
-- ----------------------------------------------------------------------------

section FiniteVolumeWilsonUltracontractivity

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

private lemma card_plaq_add_edge_torus' :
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

/-- `L¹ ≤ L²` Cauchy–Schwarz on a probability measure for nonnegative bounded measurable functions. -/
private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : BoundedMeasurableObs Ω) :
    ∫ x, |h x| ∂μ ≤ Real.sqrt (∫ x, (h x) ^ 2 ∂μ) := by
  have h1 : Integrable (fun x => |h x|) μ := (h.integrable μ).abs
  have h2 : Integrable (fun x => (h x) ^ 2) μ := (h.pow 2).integrable μ
  set Bval := ∫ x, |h x| ∂μ
  set Aval := ∫ x, (h x) ^ 2 ∂μ
  have hA_nn : 0 ≤ Aval := integral_nonneg fun _ => sq_nonneg _
  have hB_nn : 0 ≤ Bval := integral_nonneg fun _ => abs_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ 1 * (t * t) + (-2 * Bval) * t + Aval := by
    intro t
    have hnn : 0 ≤ ∫ x, (|h x| - t) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x => (|h x| - t) ^ 2) =
        fun x => ((h x) ^ 2 + (-2 * t) * |h x|) + (t * t) := by
      funext x
      have habs : |h x| ^ 2 = (h x) ^ 2 := sq_abs _
      nlinarith
    have h12 : Integrable (fun x => (h x) ^ 2 + (-2 * t) * |h x|) μ :=
      h2.add (h1.const_mul (-2 * t))
    have hint : ∫ x, ((h x) ^ 2 + (-2 * t) * |h x|) + (t * t) ∂μ =
        (Aval + (-2 * t) * Bval) + t * t := by
      rw [integral_add h12 (integrable_const _), integral_add h2 (h1.const_mul (-2 * t)),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [hexp, hint] at hnn
    linarith
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  have hsq : Bval ^ 2 ≤ Aval := by nlinarith
  calc Bval = Real.sqrt (Bval ^ 2) := (Real.sqrt_sq hB_nn).symm
    _ ≤ Real.sqrt Aval := Real.sqrt_le_sqrt hsq

/-- **Finite-Volume Wilson `L² → L^∞` Ultracontractivity Bound:**
    For EVERY `L ≥ 1`, `β : ℝ`, `E : PrincipalEigenpair (spatialTorus3D L) β`,
    `g : BoundedMeasurableObs Cfg`, and `U : Cfg`,
    `|doobMarkovOp E g U| ≤ exp(24 |β| L³) · √(l2NormSq (groundStateMeasure E) g)`. -/
theorem doobMarkovOp_sup_le_exp_volume_l2
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs Cfg) (U : Cfg) :
    |doobMarkovOp E g U| ≤
      Real.exp (24 * |β| * (L : ℝ) ^ 3) * Real.sqrt (l2NormSq (groundStateMeasure E) g) := by
  let S := spatialTorus3D L
  set cmin := kernelCMin S |β|
  set cmax := kernelCMax S |β|
  have hcmin : 0 < cmin := kernelCMin_pos S |β|
  have hcmax : 0 < cmax := kernelCMax_pos S |β|
  have hexp_hi : (cmax / cmin) ^ 2 = Real.exp (24 * |β| * (L : ℝ) ^ 3) := by
    change (kernelCMax (spatialTorus3D L) |β| / kernelCMin (spatialTorus3D L) |β|) ^ 2 = _
    unfold kernelCMin kernelCMax
    rw [card_plaq_add_edge_torus', ← Real.exp_sub, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hexp_lo : (cmin / cmax) ^ 2 = Real.exp (-24 * |β| * (L : ℝ) ^ 3) := by
    change (kernelCMin (spatialTorus3D L) |β| / kernelCMax (spatialTorus3D L) |β|) ^ 2 = _
    unfold kernelCMin kernelCMax
    rw [card_plaq_add_edge_torus', ← Real.exp_sub, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hpsi_lo : ∀ W, cmin / cmax ≤ E.ψ0 W := by
    intro W
    have hsq : (cmin / cmax) ^ 2 ≤ (E.ψ0 W) ^ 2 := by
      rw [hexp_lo]
      exact (psi0_sq_density_sandwich E W).1
    have hnn1 : 0 ≤ cmin / cmax := div_nonneg hcmin.le hcmax.le
    have hnn2 : 0 ≤ E.ψ0 W := (E.ψ0_pos W).le
    nlinarith
  have hI1_lo : cmin / cmax ≤ ∫ W, E.ψ0 W ∂μL := by
    calc cmin / cmax = ∫ _W, (cmin / cmax) ∂μL := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ W, E.ψ0 W ∂μL := integral_mono (integrable_const _) (E.ψ0.integrable μL) hpsi_lo
  have hden_lo : cmin * (cmin / cmax) ≤ E.r0 * E.ψ0 U := by
    have heq : E.r0 * E.ψ0 U = ∫ W, wilsonTransferKernel S β U W * E.ψ0 W ∂μL :=
      (congrArg (fun h : BoundedMeasurableObs Cfg => h U) E.eigen).symm
    have h1 : cmin * ∫ W, E.ψ0 W ∂μL ≤ E.r0 * E.ψ0 U := by
      rw [heq, ← integral_const_mul]
      exact integral_mono ((E.ψ0.integrable μL).const_mul cmin)
        (kernelOp_integrable_right μL (wilsonTransferKernelBM S β) E.ψ0 U)
        fun W => mul_le_mul_of_nonneg_right (wilsonTransferKernel_bounds_abs S β U W).1
          (E.ψ0_pos W).le
    exact (mul_le_mul_of_nonneg_left hI1_lo hcmin.le).trans h1
  have hfac_le : (E.r0 * E.ψ0 U)⁻¹ * cmax ≤ Real.exp (24 * |β| * (L : ℝ) ^ 3) := by
    rw [← hexp_hi]
    have hden_pos : 0 < E.r0 * E.ψ0 U := mul_pos E.r0_pos (E.ψ0_pos U)
    have hlo_pos : 0 < cmin * (cmin / cmax) := mul_pos hcmin (div_pos hcmin hcmax)
    have hinv : (E.r0 * E.ψ0 U)⁻¹ ≤ (cmin * (cmin / cmax))⁻¹ :=
      inv_anti₀ hlo_pos hden_lo
    have hmul : (E.r0 * E.ψ0 U)⁻¹ * cmax ≤ (cmin * (cmin / cmax))⁻¹ * cmax :=
      mul_le_mul_of_nonneg_right hinv hcmax.le
    have hsimp : (cmin * (cmin / cmax))⁻¹ * cmax = (cmax / cmin) ^ 2 := by
      field_simp [hcmin.ne', hcmax.ne']
    linarith
  have hden_pos : 0 < E.r0 * E.ψ0 U := mul_pos E.r0_pos (E.ψ0_pos U)
  have hstep1 : |doobMarkovOp E g U| ≤
      (E.r0 * E.ψ0 U)⁻¹ * (cmax * ∫ V, |(E.ψ0 * g) V| ∂μL) := by
    rw [doobMarkovOp_apply, abs_mul, abs_of_pos (inv_pos.mpr hden_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hden_pos).le
    change |∫ V, wilsonTransferKernel S β U V * (E.ψ0 * g) V ∂μL| ≤ _
    have habs : |∫ V, wilsonTransferKernel S β U V * (E.ψ0 * g) V ∂μL| ≤
        ∫ V, |wilsonTransferKernel S β U V * (E.ψ0 * g) V| ∂μL :=
      abs_integral_le_integral_abs
    have hpt : ∫ V, |wilsonTransferKernel S β U V * (E.ψ0 * g) V| ∂μL ≤
        ∫ V, cmax * |(E.ψ0 * g) V| ∂μL := by
      refine integral_mono
        (kernelOp_integrable_right μL (wilsonTransferKernelBM S β) (E.ψ0 * g) U).abs
        (((E.ψ0 * g).integrable μL).abs.const_mul cmax) fun V => ?_
      rw [abs_mul, abs_of_pos (wilsonTransferKernel_pos S β U V)]
      exact mul_le_mul_of_nonneg_right (wilsonTransferKernel_bounds_abs S β U V).2 (abs_nonneg _)
    rw [integral_const_mul] at hpt
    exact habs.trans hpt
  have hcs : ∫ V, |(E.ψ0 * g) V| ∂μL ≤ Real.sqrt (l2NormSq (groundStateMeasure E) g) := by
    have hunit : ∫ V, ((E.ψ0 * g) V) ^ 2 ∂μL = l2NormSq (groundStateMeasure E) g := by
      rw [← l2Inner_self_eq_l2NormSq, ← doobUnitary_inner E g g, l2Inner_self_eq_l2NormSq]
      rfl
    rw [← hunit]
    exact integral_abs_le_sqrt_integral_sq μL (E.ψ0 * g)
  have hstep2 : (E.r0 * E.ψ0 U)⁻¹ * (cmax * ∫ V, |(E.ψ0 * g) V| ∂μL) ≤
      Real.exp (24 * |β| * (L : ℝ) ^ 3) * Real.sqrt (l2NormSq (groundStateMeasure E) g) := by
    calc (E.r0 * E.ψ0 U)⁻¹ * (cmax * ∫ V, |(E.ψ0 * g) V| ∂μL)
        = ((E.r0 * E.ψ0 U)⁻¹ * cmax) * ∫ V, |(E.ψ0 * g) V| ∂μL := by ring
      _ ≤ Real.exp (24 * |β| * (L : ℝ) ^ 3) * ∫ V, |(E.ψ0 * g) V| ∂μL :=
          mul_le_mul_of_nonneg_right hfac_le (integral_nonneg fun _ => abs_nonneg _)
      _ ≤ Real.exp (24 * |β| * (L : ℝ) ^ 3) * Real.sqrt (l2NormSq (groundStateMeasure E) g) :=
          mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le
  exact hstep1.trans hstep2

/-- `L²` contraction for arbitrary iterates `(doobMarkovOp E)^[M]`. -/
lemma doobMarkovOp_iterate_l2NormSq_le (E : PrincipalEigenpair (spatialTorus3D L) β)
    (M : ℕ) (g : BoundedMeasurableObs Cfg) :
    l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[M] g) ≤
      l2NormSq (groundStateMeasure E) g := by
  induction M with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 := doobMarkovOp_l2_contraction E ((doobMarkovOp E)^[k] g)
    have hsq : l2NormSq (groundStateMeasure E) (doobMarkovOp E ((doobMarkovOp E)^[k] g)) ≤
        l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[k] g) := by
      unfold l2Norm at h1
      have hsq' := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt (l2NormSq_nonneg _ _), Real.sq_sqrt (l2NormSq_nonneg _ _)] at hsq'
      exact hsq'
    exact hsq.trans ih

/-- **Finite-Volume Wilson `L² → L⁴` Hypercontractivity at `M + 1` Steps (Non-Uniform):**
    Every `PrincipalEigenpair (spatialTorus3D L) β` satisfies `HasL2ToL4Hypercontractivity`
    at `M + 1` steps with constant `C₄(L, β) = exp(24 |β| L³)`. -/
theorem hasL2ToL4Hypercontractivity_finiteVolume_exp_volume
    (E : PrincipalEigenpair (spatialTorus3D L) β) (M : ℕ) :
    HasL2ToL4Hypercontractivity E (M + 1) (Real.exp (24 * |β| * (L : ℝ) ^ 3)) := by
  intro g
  set C := Real.exp (24 * |β| * (L : ℝ) ^ 3)
  set h := (doobMarkovOp E)^[M + 1] g
  have hC_nn : 0 ≤ C := (Real.exp_pos _).le
  have hpt : ∀ U, (h U) ^ 4 ≤
      C ^ 4 * (l2NormSq (groundStateMeasure E) g) ^ 2 := by
    intro U
    have hdef : h U = doobMarkovOp E ((doobMarkovOp E)^[M] g) U := by
      simp only [h, Function.iterate_succ_apply']
    rw [hdef]
    have hsup := doobMarkovOp_sup_le_exp_volume_l2 E ((doobMarkovOp E)^[M] g) U
    have hcon : Real.sqrt (l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[M] g)) ≤
        Real.sqrt (l2NormSq (groundStateMeasure E) g) :=
      Real.sqrt_le_sqrt (doobMarkovOp_iterate_l2NormSq_le E M g)
    have habs : |doobMarkovOp E ((doobMarkovOp E)^[M] g) U| ≤
        C * Real.sqrt (l2NormSq (groundStateMeasure E) g) :=
      hsup.trans (mul_le_mul_of_nonneg_left hcon hC_nn)
    have hpow4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
    have h1 : |doobMarkovOp E ((doobMarkovOp E)^[M] g) U| ^ 4 =
        (doobMarkovOp E ((doobMarkovOp E)^[M] g) U) ^ 4 := by
      have hsq : |doobMarkovOp E ((doobMarkovOp E)^[M] g) U| ^ 2 =
          (doobMarkovOp E ((doobMarkovOp E)^[M] g) U) ^ 2 := sq_abs _
      calc |doobMarkovOp E ((doobMarkovOp E)^[M] g) U| ^ 4
          = (|doobMarkovOp E ((doobMarkovOp E)^[M] g) U| ^ 2) ^ 2 := by ring
        _ = ((doobMarkovOp E ((doobMarkovOp E)^[M] g) U) ^ 2) ^ 2 := by rw [hsq]
        _ = (doobMarkovOp E ((doobMarkovOp E)^[M] g) U) ^ 4 := by ring
    have h2 : (C * Real.sqrt (l2NormSq (groundStateMeasure E) g)) ^ 4 =
        C ^ 4 * (l2NormSq (groundStateMeasure E) g) ^ 2 := by
      have hsq : Real.sqrt (l2NormSq (groundStateMeasure E) g) ^ 2 =
          l2NormSq (groundStateMeasure E) g := Real.sq_sqrt (l2NormSq_nonneg _ _)
      calc (C * Real.sqrt (l2NormSq (groundStateMeasure E) g)) ^ 4
          = C ^ 4 * (Real.sqrt (l2NormSq (groundStateMeasure E) g) ^ 2) ^ 2 := by ring
        _ = C ^ 4 * (l2NormSq (groundStateMeasure E) g) ^ 2 := by rw [hsq]
    linarith
  have hint : Integrable (fun U => (h U) ^ 4) (groundStateMeasure E) :=
    (h.pow 4).integrable (groundStateMeasure E)
  calc ∫ U, (h U) ^ 4 ∂(groundStateMeasure E)
      ≤ ∫ _U, (C ^ 4 * (l2NormSq (groundStateMeasure E) g) ^ 2) ∂(groundStateMeasure E) :=
        integral_mono hint (integrable_const _) hpt
    _ = C ^ 4 * (l2NormSq (groundStateMeasure E) g) ^ 2 := by
        rw [integral_const, probReal_univ, one_smul]

omit [NeZero L] in
/-- **Growth of the Explicit Ultracontractivity Upper Bound:**
    The explicit finite-volume upper bound `exp(24 |β| L³)` exceeds every prescribed cutoff-uniform ceiling `R`
    whenever `max R 0 < 24 |β| L³` (in particular as `|β| L³ → ∞`). -/
theorem finiteVolume_hypercontractivity_const_blowup (R : ℝ)
    (hbig : max R 0 < 24 * |β| * (L : ℝ) ^ 3) :
    R < Real.exp (24 * |β| * (L : ℝ) ^ 3) := by
  have h1 : 24 * |β| * (L : ℝ) ^ 3 + 1 ≤ Real.exp (24 * |β| * (L : ℝ) ^ 3) :=
    Real.add_one_le_exp _
  have h2 : R ≤ max R 0 := le_max_left _ _
  linarith

end FiniteVolumeWilsonUltracontractivity

end ExactObstructions

end

end MathIR.YM.SU2LowEnergyBadExteriorNonconcentration

#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.badExteriorCondVar_le_weightedBadMass
#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.avgBadExteriorCondVar_le_avgWeightedBadProb_mul_normSq
#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.avgBadExteriorCondVar_wilson_le_avgWeightedBadProb
#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.eigenfunction_mem_isLowEnergyRange
#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.eigenfunction_mem_isLowEnergyDirichlet
#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.weightedBadProb_le_of_hypercontractive
#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.avgWeightedBadProb_le_of_hypercontractive
#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.avgBadExteriorCondVar_le_of_hypercontractive
#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.avgBadExteriorCondVar_wilson_le_of_hypercontractive
#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.routeA_fixedPhysicalTime_scaling
#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.avgWeightedBadProb_le_of_escape_bound
#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.avgBadExteriorCondVar_le_of_escape_bound
#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.avgBadExteriorCondVar_wilson_le_of_escape_bound
#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.routeB_fixedPhysicalTime_scaling
#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.metastable_low_energy_concentrates_on_bad
#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.doobMarkovOp_sup_le_exp_volume_l2
#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.hasL2ToL4Hypercontractivity_finiteVolume_exp_volume
#print axioms MathIR.YM.SU2LowEnergyBadExteriorNonconcentration.finiteVolume_hypercontractivity_const_blowup
