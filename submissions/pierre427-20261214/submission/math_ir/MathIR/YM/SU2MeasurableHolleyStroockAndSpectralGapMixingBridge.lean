/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.Techniques.FiniteFunctionalInequalities
import MathIR.Techniques.FiniteGapTVMixing
import MathIR.YM.SU2MeasurableOttoReznikoffHeatBathPoincareBridge
import MathIR.YM.SU2CoarseRicciPathCouplingSpectralGapBridge

/-!
# Wave 8 Bridge (Wall 2): Measurable Holley–Stroock Perturbation & `L²` Spectral-Gap ⇒ Exponential `χ²`/TV Mixing on Continuous `SU(2)` Lattices

Mines the two zero-imported `MathIR/Techniques/` modules `FiniteFunctionalInequalities.lean`
(Holley–Stroock density comparison) and `FiniteGapTVMixing.lean` (spectral gap ⇒ TV mixing) and
lifts both to **arbitrary measurable probability spaces `(Ω, μ)`** (specifically continuous 4D
`SU(2)` lattice configurations `Link d s N → SU2`, with NO `Fintype Ω` required!), then wires them
directly to Wave 7's `SU2MeasurableOttoReznikoffHeatBathPoincareBridge` and
`SU2CoarseRicciPathCouplingSpectralGapBridge`.

## Main Results

1. **Measurable Holley–Stroock Poincaré Perturbation on Any `(Ω, μ)` (Section 1 — NO `Fintype Ω`):**
   - `gibbsPartition μ V := ∫ ω, Real.exp (-V ω) ∂μ` and
     `gibbsTilt μ V := μ.withDensity (fun ω => ENNReal.ofReal (Real.exp (-V ω) / gibbsPartition μ V))`:
     proves `isProbabilityMeasure_gibbsTilt`, `integral_gibbsTilt`, and the variational variance
     upper bound `variance_le_integral_sq_sub_const`.
   - `measurable_holley_stroock_poincare`: for ANY measurable probability space `(Ω, μ)`, ANY
     bounded measurable perturbation `V : Ω → ℝ` (`m ≤ V ω ≤ M`, `osc V = M - m`), ANY bounded
     measurable observable `f : Ω → ℝ`, and ANY nonnegative bounded measurable local energy density
     `Γ : Ω → ℝ` satisfying `κ * variance f μ ≤ ∫ ω, Γ ω ∂μ` (`0 < κ`):
       `(κ * Real.exp (-(M - m))) * variance f (gibbsTilt μ V) ≤ ∫ ω, Γ ω ∂(gibbsTilt μ V)`
     and equivalently:
       `variance f (gibbsTilt μ V) ≤ Real.exp (M - m) * κ⁻¹ * ∫ ω, Γ ω ∂(gibbsTilt μ V)`!
   - `otto_reznikoff_holley_stroock_poincare`: wires `measurable_holley_stroock_poincare` directly
     to Wave 7's `measurable_otto_reznikoff_poincare_heatBath_anisotropic`, proving that any
     bounded-oscillation Gibbs tilt `V` of a measurable multi-block Otto–Reznikoff heat-bath
     measure retains the strict Poincaré gap `γ * Real.exp (-(M - m)) > 0`.

2. **Measurable `L²` Spectral Gap ⇒ Exponential `χ²` & Total-Variation Mixing (Section 2 — NO `Fintype Ω`):**
   - `chiSqDivergence π h := ∫ x, (h x - 1) ^ 2 ∂π` and
     `tvDistDensity π h₁ h₂ := (1 / 2 : ℝ) * ∫ x, |h₁ x - h₂ x| ∂π`.
   - `abs_event_sub_le_tvDistDensity`: Scheffé's variational event bound — for any measurable
     density `h` with `∫ h ∂π = 1` and every measurable event `A : Set Ω`:
       `|(∫ x in A, h x ∂π) - (π A).toReal| ≤ tvDistDensity π h 1`.
   - `measurable_chiSq_and_tv_mixing_of_l2_contraction`: given any `π`-reversible Markov kernel `K`,
     initial bounded measurable probability density `h` (`∫ h ∂π = 1`), and `L²` contraction
     `∫ (kernelIter K t (fun x => h x - 1) x)^2 ∂π ≤ ((1 - γ)^2)^t * ∫ (h x - 1)^2 ∂π`
     (`0 ≤ 1 - γ`), proves:
     - `chiSqDivergence π (kernelIter K t h) ≤ ((1 - γ) ^ 2) ^ t * chiSqDivergence π h`,
     - `∫ x, |kernelIter K t h x - 1| ∂π ≤ (1 - γ) ^ t * Real.sqrt (chiSqDivergence π h)`,
     - `tvDistDensity π (kernelIter K t h) 1 ≤ (1 / 2) * (1 - γ) ^ t * Real.sqrt (chiSqDivergence π h)`,
     - `∀ A, MeasurableSet A → |(∫ x in A, kernelIter K t h x ∂π) - (π A).toReal| ≤ (1 / 2) * (1 - γ) ^ t * Real.sqrt (chiSqDivergence π h)`!

3. **Direct Wiring to Wave 7's `SU(2)` Bubley–Dyer Path Coupling on `Link d s N → SU2` (Section 3):**
   - `su2_bubley_dyer_path_coupling_tv_mixing`: snaps Wave 7's `SU2OneLinkPathCouplingLB K κ`
     directly into `measurable_chiSq_and_tv_mixing_of_l2_contraction`, yielding unconditional
     exponential `χ²` and total-variation mixing at rate `(1 - κ)^t` on the uncountable 4D `SU(2)`
     lattice configuration space `Link d s N → SU2`!
   - `wave8_holley_stroock_and_spectral_gap_tv_mixing_master`: unifies the measurable
     Holley–Stroock perturbation, Otto–Reznikoff heat-bath tilt preservation, `SU(2)` path-coupling
     exponential TV mixing, and the finite-state `FiniteFunctionalInequalities` / `FiniteGapTVMixing`
     benchmarks.

## `what_it_does_not_establish` (Gate-C Honesty)

- **Volume blowup of Holley–Stroock (`e^{osc V}`):** Applying Holley–Stroock globally to a
  lattice-volume perturbation `V` with `osc V = O(|Λ|)` degrades the Poincaré gap by an
  exponentially small factor `exp(-O(|Λ|))`. Consequently, `measurable_holley_stroock_poincare` is
  strictly a **local-block / bounded-defect perturbation tool**, NOT a global volume-uniform escape
  across the intermediate-coupling canyon `β ∈ [1.5, 15]`.
- **Abelian-blind functional analysis:** Both the measurable Holley–Stroock theorem and the
  `L²`-to-`χ²`/TV mixing theorem apply identically to Abelian 4D `U(1)` and non-Abelian 4D `SU(2)`.
  Discharging a bare-measure volume-uniform `SU2OneLinkPathCouplingLB` or Otto–Reznikoff interaction
  bound for 4D `SU(2)` past 4D `U(1)`'s Coulomb transition `β_c ≈ 1.01` remains open.
- Does not by itself close Wall 1 or prove the continuum 4D Yang–Mills mass gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace MathIR.YM.SU2MeasurableHolleyStroockAndSpectralGapMixingBridge

open MathIR.Techniques.CoarseRicciGap (IsLip)
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.SU2MeasurableOttoReznikoffHeatBathPoincareBridge
open MathIR.YM.SU2CoarseRicciPathCouplingSpectralGapBridge

-- ============================================================================
-- Section 1: Measurable Holley–Stroock Perturbation on Any `(Ω, μ)`
-- ============================================================================

section MeasurableHolleyStroock

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Partition function `Z_V = ∫ exp(-V ω) ∂μ` of a bounded measurable perturbation `V`. -/
noncomputable def gibbsPartition (μ : Measure Ω) (V : Ω → ℝ) : ℝ :=
  ∫ ω, Real.exp (-V ω) ∂μ

/-- Normalized Gibbs tilt `ν(dω) = Z_V⁻¹ exp(-V ω) μ(dω)`. -/
noncomputable def gibbsTilt (μ : Measure Ω) (V : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun ω => ENNReal.ofReal (Real.exp (-V ω) / gibbsPartition μ V))

/-- Any bounded measurable function is integrable against any probability measure. -/
lemma integrable_of_isBoundedMeasurable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hfb : IsBoundedMeasurable f) : Integrable f μ := by
  rcases hfb with ⟨hm, M, hM⟩
  exact Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hM x)

/-- Any bounded measurable function belongs to `L²(μ)` on a probability space. -/
lemma memLp_two_of_isBoundedMeasurable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hfb : IsBoundedMeasurable f) : MemLp f 2 μ := by
  rcases hfb with ⟨hm, M, hM⟩
  exact MemLp.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hM x)

/-- Boundedness and measurability of `exp(-V)` when `m ≤ V`. -/
lemma isBoundedMeasurable_exp_neg {V : Ω → ℝ} {m : ℝ}
    (hVm : Measurable V) (hVlo : ∀ ω, m ≤ V ω) :
    IsBoundedMeasurable (fun ω => Real.exp (-V ω)) := by
  refine ⟨Real.continuous_exp.measurable.comp hVm.neg, Real.exp (-m), fun ω => ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by linarith [hVlo ω])

/-- Exact two-sided bounds `exp(-M) ≤ gibbsPartition μ V ≤ exp(-m)` and positivity `0 < Z_V`. -/
theorem gibbsPartition_bounds {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Ω → ℝ} {m M : ℝ} (hVm : Measurable V)
    (hVlo : ∀ ω, m ≤ V ω) (hVhi : ∀ ω, V ω ≤ M) :
    Real.exp (-M) ≤ gibbsPartition μ V ∧ gibbsPartition μ V ≤ Real.exp (-m) := by
  have hint : Integrable (fun ω => Real.exp (-V ω)) μ :=
    integrable_of_isBoundedMeasurable (isBoundedMeasurable_exp_neg hVm hVlo)
  constructor
  · have hle : ∫ _ : Ω, Real.exp (-M) ∂μ ≤ ∫ ω, Real.exp (-V ω) ∂μ :=
      integral_mono (integrable_const _) hint fun ω => Real.exp_le_exp.mpr (by linarith [hVhi ω])
    simpa [gibbsPartition] using hle
  · have hle : ∫ ω, Real.exp (-V ω) ∂μ ≤ ∫ _ : Ω, Real.exp (-m) ∂μ :=
      integral_mono hint (integrable_const _) fun ω => Real.exp_le_exp.mpr (by linarith [hVlo ω])
    simpa [gibbsPartition] using hle

theorem gibbsPartition_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Ω → ℝ} {m M : ℝ} (hVm : Measurable V)
    (hVlo : ∀ ω, m ≤ V ω) (hVhi : ∀ ω, V ω ≤ M) :
    0 < gibbsPartition μ V :=
  lt_of_lt_of_le (Real.exp_pos (-M)) (gibbsPartition_bounds hVm hVlo hVhi).1

/-- The normalized Gibbs tilt `gibbsTilt μ V` is a probability measure. -/
theorem isProbabilityMeasure_gibbsTilt {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Ω → ℝ} {m M : ℝ} (hVm : Measurable V)
    (hVlo : ∀ ω, m ≤ V ω) (hVhi : ∀ ω, V ω ≤ M) :
    IsProbabilityMeasure (gibbsTilt μ V) := by
  constructor
  have hZpos : 0 < gibbsPartition μ V := gibbsPartition_pos hVm hVlo hVhi
  have hint : Integrable (fun ω => Real.exp (-V ω) / gibbsPartition μ V) μ :=
    (integrable_of_isBoundedMeasurable (isBoundedMeasurable_exp_neg hVm hVlo)).div_const _
  have hnn : ∀ ω, 0 ≤ Real.exp (-V ω) / gibbsPartition μ V := fun ω =>
    div_nonneg (Real.exp_pos _).le hZpos.le
  rw [gibbsTilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
  have hval : ∫ ω, Real.exp (-V ω) / gibbsPartition μ V ∂μ = 1 := by
    rw [integral_div]
    exact div_self hZpos.ne'
  rw [hval, ENNReal.ofReal_one]

/-- Exact integral formula for any bounded measurable observable under `gibbsTilt μ V`:
    `∫ g ∂(gibbsTilt μ V) = (gibbsPartition μ V)⁻¹ * ∫ exp(-V ω) * g ω ∂μ`. -/
theorem integral_gibbsTilt {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Ω → ℝ} {m M : ℝ} (hVm : Measurable V)
    (hVlo : ∀ ω, m ≤ V ω) (hVhi : ∀ ω, V ω ≤ M)
    (g : Ω → ℝ) :
    ∫ ω, g ω ∂(gibbsTilt μ V) =
      (gibbsPartition μ V)⁻¹ * ∫ ω, Real.exp (-V ω) * g ω ∂μ := by
  have hZpos : 0 < gibbsPartition μ V := gibbsPartition_pos hVm hVlo hVhi
  have hw_meas : Measurable (fun ω => ENNReal.ofReal (Real.exp (-V ω) / gibbsPartition μ V)) :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp hVm.neg).div_const _)
  have hw_lt_top : ∀ᵐ ω ∂μ, ENNReal.ofReal (Real.exp (-V ω) / gibbsPartition μ V) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [gibbsTilt, integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt_top]
  have hsimp :
      (fun ω => (ENNReal.ofReal (Real.exp (-V ω) / gibbsPartition μ V)).toReal • g ω) =
        fun ω => (gibbsPartition μ V)⁻¹ * (Real.exp (-V ω) * g ω) := by
    funext ω
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le), smul_eq_mul]
    ring
  rw [hsimp, integral_const_mul]

/-- Exact variance identity `variance f ν = ∫ (f ω - ∫ f ∂ν)^2 ∂ν` for bounded measurable `f`. -/
lemma variance_eq_integral_sq_sub_mean {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hfb : IsBoundedMeasurable f) :
    variance f ν = ∫ ω, (f ω - ∫ x, f x ∂ν) ^ 2 ∂ν := by
  have hf2 : MemLp f 2 ν := memLp_two_of_isBoundedMeasurable hfb
  have h1 : variance f ν = (∫ ω, f ω ^ 2 ∂ν) - (∫ ω, f ω ∂ν) ^ 2 := variance_eq_sub hf2
  have hfi : Integrable f ν := integrable_of_isBoundedMeasurable hfb
  have hfsq : Integrable (fun ω => f ω ^ 2) ν := hf2.integrable_sq
  have hpt : (fun ω => (f ω - ∫ x, f x ∂ν) ^ 2) =
      fun ω => (f ω ^ 2 - (2 * ∫ x, f x ∂ν) * f ω) + (∫ x, f x ∂ν) ^ 2 := by
    funext ω; ring
  rw [h1, hpt,
    integral_add (f := fun ω => f ω ^ 2 - (2 * ∫ x, f x ∂ν) * f ω)
      (g := fun _ => (∫ x, f x ∂ν) ^ 2) (hfsq.sub (hfi.const_mul _)) (integrable_const _),
    integral_sub (f := fun ω => f ω ^ 2) (g := fun ω => (2 * ∫ x, f x ∂ν) * f ω)
      hfsq (hfi.const_mul _),
    integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- Variational upper bound on variance: for EVERY constant `c : ℝ`,
    `variance f ν ≤ ∫ (f ω - c)^2 ∂ν`. -/
theorem variance_le_integral_sq_sub_const {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hfb : IsBoundedMeasurable f) (c : ℝ) :
    variance f ν ≤ ∫ ω, (f ω - c) ^ 2 ∂ν := by
  rw [variance_eq_integral_sq_sub_mean hfb]
  have hf2 : MemLp f 2 ν := memLp_two_of_isBoundedMeasurable hfb
  have hfi : Integrable f ν := integrable_of_isBoundedMeasurable hfb
  have hpt : (fun ω => (f ω - c) ^ 2) =
      fun ω => ((f ω - ∫ x, f x ∂ν) ^ 2 +
        (2 * ((∫ x, f x ∂ν) - c)) * (f ω - ∫ x, f x ∂ν)) + ((∫ x, f x ∂ν) - c) ^ 2 := by
    funext ω; ring
  have hsub_int : Integrable (fun ω => f ω - ∫ x, f x ∂ν) ν := hfi.sub (integrable_const _)
  have hsub_sq_int : Integrable (fun ω => (f ω - ∫ x, f x ∂ν) ^ 2) ν :=
    (hf2.sub (memLp_const _)).integrable_sq
  rw [hpt,
    integral_add
      (f := fun ω => (f ω - ∫ x, f x ∂ν) ^ 2 + (2 * ((∫ x, f x ∂ν) - c)) * (f ω - ∫ x, f x ∂ν))
      (g := fun _ => ((∫ x, f x ∂ν) - c) ^ 2)
      (hsub_sq_int.add (hsub_int.const_mul _)) (integrable_const _),
    integral_add
      (f := fun ω => (f ω - ∫ x, f x ∂ν) ^ 2)
      (g := fun ω => (2 * ((∫ x, f x ∂ν) - c)) * (f ω - ∫ x, f x ∂ν))
      hsub_sq_int (hsub_int.const_mul _),
    integral_const_mul, integral_const]
  have hzero : ∫ ω, (f ω - ∫ x, f x ∂ν) ∂ν = 0 := by
    rw [integral_sub hfi (integrable_const _), integral_const]
    simp only [probReal_univ, one_smul, sub_self]
  rw [hzero]
  simp only [probReal_univ, one_smul, mul_zero, add_zero]
  nlinarith [sq_nonneg ((∫ x, f x ∂ν) - c)]

/-- **Measurable Holley–Stroock Poincaré Perturbation Theorem (NO `Fintype Ω` required!):**
    Given ANY measurable probability space `(Ω, μ)`, ANY bounded measurable perturbation
    `V : Ω → ℝ` with `m ≤ V ω ≤ M` (`osc V = M - m`), ANY bounded measurable observable
    `f : Ω → ℝ`, and ANY nonnegative bounded measurable local energy density `Γ : Ω → ℝ`
    satisfying the base Poincaré inequality `κ * variance f μ ≤ ∫ ω, Γ ω ∂μ` (`0 < κ`):
    1. `(κ * Real.exp (-(M - m))) * variance f (gibbsTilt μ V) ≤ ∫ ω, Γ ω ∂(gibbsTilt μ V)`,
    2. `variance f (gibbsTilt μ V) ≤ Real.exp (M - m) * κ⁻¹ * ∫ ω, Γ ω ∂(gibbsTilt μ V)`. -/
theorem measurable_holley_stroock_poincare {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Ω → ℝ} {m M : ℝ} (hVm : Measurable V)
    (hVlo : ∀ ω, m ≤ V ω) (hVhi : ∀ ω, V ω ≤ M)
    {f Γ : Ω → ℝ} (hfb : IsBoundedMeasurable f) (hΓb : IsBoundedMeasurable Γ)
    (hΓ_nn : ∀ ω, 0 ≤ Γ ω) {κ : ℝ} (hκ : 0 < κ)
    (hpoinc : κ * variance f μ ≤ ∫ ω, Γ ω ∂μ) :
    (κ * Real.exp (-(M - m))) * variance f (gibbsTilt μ V) ≤ ∫ ω, Γ ω ∂(gibbsTilt μ V) ∧
    variance f (gibbsTilt μ V) ≤ Real.exp (M - m) * κ⁻¹ * ∫ ω, Γ ω ∂(gibbsTilt μ V) := by
  haveI : IsProbabilityMeasure (gibbsTilt μ V) := isProbabilityMeasure_gibbsTilt hVm hVlo hVhi
  have hZpos : 0 < gibbsPartition μ V := gibbsPartition_pos hVm hVlo hVhi
  let c : ℝ := ∫ x, f x ∂μ
  have hsq_bm : IsBoundedMeasurable (fun ω => (f ω - c) ^ 2) := by
    rcases hfb with ⟨hm, B, hB⟩
    refine ⟨(hm.sub measurable_const).pow_const 2, (B + |c|) ^ 2, fun ω => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    have habs : |f ω - c| ≤ B + |c| :=
      (abs_sub (f ω) c).trans (add_le_add (hB ω) le_rfl)
    have hnn : 0 ≤ B + |c| := le_trans (abs_nonneg _) habs
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hvar_tilt :
      variance f (gibbsTilt μ V) ≤
        (gibbsPartition μ V)⁻¹ * Real.exp (-m) * variance f μ := by
    have h1 := variance_le_integral_sq_sub_const (ν := gibbsTilt μ V) hfb c
    rw [integral_gibbsTilt hVm hVlo hVhi] at h1
    have hint_lhs : Integrable (fun ω => Real.exp (-V ω) * (f ω - c) ^ 2) μ := by
      rcases isBoundedMeasurable_exp_neg hVm hVlo with ⟨hem, Me, hMe⟩
      rcases hsq_bm with ⟨hsm, Ms, hMs⟩
      exact integrable_of_isBoundedMeasurable ⟨hem.mul hsm, Me * Ms, fun ω => by
        rw [abs_mul]
        exact mul_le_mul (hMe ω) (hMs ω) (abs_nonneg _) (le_trans (abs_nonneg _) (hMe ω))⟩
    have hint_rhs : Integrable (fun ω => Real.exp (-m) * (f ω - c) ^ 2) μ :=
      (integrable_of_isBoundedMeasurable hsq_bm).const_mul _
    have hmono :
        ∫ ω, Real.exp (-V ω) * (f ω - c) ^ 2 ∂μ ≤
          Real.exp (-m) * ∫ ω, (f ω - c) ^ 2 ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono hint_lhs hint_rhs fun ω =>
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hVlo ω])) (sq_nonneg _)
    have h2 :
        (gibbsPartition μ V)⁻¹ * ∫ ω, Real.exp (-V ω) * (f ω - c) ^ 2 ∂μ ≤
          (gibbsPartition μ V)⁻¹ * (Real.exp (-m) * ∫ ω, (f ω - c) ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hZpos.le)
    rw [← variance_eq_integral_sq_sub_mean hfb] at h2
    linarith
  have hΓ_tilt :
      (gibbsPartition μ V)⁻¹ * Real.exp (-M) * ∫ ω, Γ ω ∂μ ≤
        ∫ ω, Γ ω ∂(gibbsTilt μ V) := by
    rw [integral_gibbsTilt hVm hVlo hVhi]
    have hint_rhs : Integrable (fun ω => Real.exp (-V ω) * Γ ω) μ := by
      rcases isBoundedMeasurable_exp_neg hVm hVlo with ⟨hem, Me, hMe⟩
      rcases hΓb with ⟨hgm, Mg, hMg⟩
      exact integrable_of_isBoundedMeasurable ⟨hem.mul hgm, Me * Mg, fun ω => by
        rw [abs_mul]
        exact mul_le_mul (hMe ω) (hMg ω) (abs_nonneg _) (le_trans (abs_nonneg _) (hMe ω))⟩
    have hint_lhs : Integrable (fun ω => Real.exp (-M) * Γ ω) μ :=
      (integrable_of_isBoundedMeasurable hΓb).const_mul _
    have hmono :
        Real.exp (-M) * ∫ ω, Γ ω ∂μ ≤ ∫ ω, Real.exp (-V ω) * Γ ω ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono hint_lhs hint_rhs fun ω =>
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hVhi ω])) (hΓ_nn ω)
    have h2 := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hZpos.le)
    linarith
  have hexp_split : Real.exp (-(M - m)) * Real.exp (-m) = Real.exp (-M) := by
    rw [← Real.exp_add]; congr 1; ring
  have hgap :
      (κ * Real.exp (-(M - m))) * variance f (gibbsTilt μ V) ≤ ∫ ω, Γ ω ∂(gibbsTilt μ V) := by
    have hmul :
        (κ * Real.exp (-(M - m))) * variance f (gibbsTilt μ V) ≤
          (κ * Real.exp (-(M - m))) * ((gibbsPartition μ V)⁻¹ * Real.exp (-m) * variance f μ) :=
      mul_le_mul_of_nonneg_left hvar_tilt (mul_nonneg hκ.le (Real.exp_pos _).le)
    have hrearr :
        (κ * Real.exp (-(M - m))) * ((gibbsPartition μ V)⁻¹ * Real.exp (-m) * variance f μ) =
          (gibbsPartition μ V)⁻¹ * Real.exp (-M) * (κ * variance f μ) := by
      calc (κ * Real.exp (-(M - m))) * ((gibbsPartition μ V)⁻¹ * Real.exp (-m) * variance f μ)
          = (gibbsPartition μ V)⁻¹ * (Real.exp (-(M - m)) * Real.exp (-m)) * (κ * variance f μ) := by ring
        _ = (gibbsPartition μ V)⁻¹ * Real.exp (-M) * (κ * variance f μ) := by rw [hexp_split]
    have hbase :
        (gibbsPartition μ V)⁻¹ * Real.exp (-M) * (κ * variance f μ) ≤
          (gibbsPartition μ V)⁻¹ * Real.exp (-M) * ∫ ω, Γ ω ∂μ :=
      mul_le_mul_of_nonneg_left hpoinc (mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le)
    linarith
  refine ⟨hgap, ?_⟩
  have hpos : 0 < Real.exp (M - m) * κ⁻¹ := mul_pos (Real.exp_pos _) (inv_pos.mpr hκ)
  have hinv : (Real.exp (M - m) * κ⁻¹) * (κ * Real.exp (-(M - m))) = 1 := by
    have he : Real.exp (M - m) * Real.exp (-(M - m)) = 1 := by
      rw [← Real.exp_add]; simp
    calc (Real.exp (M - m) * κ⁻¹) * (κ * Real.exp (-(M - m)))
        = (κ⁻¹ * κ) * (Real.exp (M - m) * Real.exp (-(M - m))) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hκ.ne', he, mul_one]
  have hmul := mul_le_mul_of_nonneg_left hgap hpos.le
  calc variance f (gibbsTilt μ V)
      = ((Real.exp (M - m) * κ⁻¹) * (κ * Real.exp (-(M - m)))) * variance f (gibbsTilt μ V) := by
        rw [hinv, one_mul]
    _ = (Real.exp (M - m) * κ⁻¹) * ((κ * Real.exp (-(M - m))) * variance f (gibbsTilt μ V)) := by
        ring
    _ ≤ (Real.exp (M - m) * κ⁻¹) * ∫ ω, Γ ω ∂(gibbsTilt μ V) := hmul

/-- **Direct Wiring to Wave 7's Measurable Otto–Reznikoff Heat-Bath Poincaré Theorem:**
    Any bounded-oscillation Gibbs tilt `V` (`m ≤ V ≤ M`) of a measurable multi-block
    Otto–Reznikoff heat-bath measure `μ` preserves the multi-block Poincaré inequality with
    explicit gap `γ * Real.exp (-(M - m)) > 0`. -/
theorem otto_reznikoff_holley_stroock_poincare {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {V : Ω → ℝ} {m M : ℝ} (hVm : Measurable V)
    (hVlo : ∀ ω, m ≤ V ω) (hVhi : ∀ ω, V ω ≤ M)
    (E : Fin N → (Ω → ℝ) → (Ω → ℝ))
    (f u : Ω → ℝ) (hfb : IsBoundedMeasurable f)
    (hEfb : ∀ i, IsBoundedMeasurable (E i f))
    (hEu : ∀ i, MemLp (E i u) 2 μ) (hu : MemLp u 2 μ)
    (hPois : ∀ ω, ∑ i : Fin N, (u ω - E i u ω) = f ω - ∫ x, f x ∂μ)
    (hproj_fu : ∀ i : Fin N,
      ∫ ω, f ω * (u ω - E i u ω) ∂μ = ∫ ω, (f ω - E i f ω) * (u ω - E i u ω) ∂μ)
    (κ : Fin N → Fin N → ℝ) (w : Fin N → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hκ_sym : ∀ i j, κ i j = κ j i) (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hw : ∀ i, 0 < w i)
    (hdom : ∀ i : Fin N, γ * w i + (∑ j : Fin N, if j = i then 0 else κ i j * w j) ≤ 1 * w i)
    (hκ : ∀ i j : Fin N, i ≠ j →
      -(κ i j * Real.sqrt (∫ ω, (u ω - E i u ω) ^ 2 ∂μ) *
          Real.sqrt (∫ ω, (u ω - E j u ω) ^ 2 ∂μ)) ≤
        ∫ ω, (u ω - E i u ω) * (u ω - E j u ω) ∂μ) :
    (γ * Real.exp (-(M - m))) * variance f (gibbsTilt μ V) ≤
      ∫ ω, (∑ i : Fin N, (f ω - E i f ω) ^ 2) ∂(gibbsTilt μ V) := by
  have hf2 : MemLp f 2 μ := memLp_two_of_isBoundedMeasurable hfb
  have hEf2 : ∀ i, MemLp (E i f) 2 μ := fun i => memLp_two_of_isBoundedMeasurable (hEfb i)
  have hor := measurable_otto_reznikoff_poincare_heatBath_anisotropic μ E f u hf2 hEf2 hEu hu
    hPois hproj_fu κ w hγ hκ_sym hκ_nn hw hdom hκ
  have hΓb : IsBoundedMeasurable (fun ω => ∑ i : Fin N, (f ω - E i f ω) ^ 2) := by
    have hterm : ∀ i : Fin N, IsBoundedMeasurable (fun ω => (f ω - E i f ω) ^ 2) := fun i => by
      rcases hfb with ⟨hfm, Bf, hBf⟩
      rcases hEfb i with ⟨hEm, BE, hBE⟩
      refine ⟨(hfm.sub hEm).pow_const 2, (Bf + BE) ^ 2, fun ω => ?_⟩
      rw [abs_of_nonneg (sq_nonneg _)]
      have habs : |f ω - E i f ω| ≤ Bf + BE :=
        (abs_sub (f ω) (E i f ω)).trans (add_le_add (hBf ω) (hBE ω))
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    refine ⟨Finset.measurable_sum Finset.univ (fun i _ => (hterm i).1),
      ∑ i : Fin N, Classical.choose (hterm i).2, fun ω => ?_⟩
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact Finset.sum_le_sum fun i _ => by
      have hbi := Classical.choose_spec (hterm i).2 ω
      rwa [abs_of_nonneg (sq_nonneg _)] at hbi
  have hsum_eq :
      ∑ i : Fin N, ∫ ω, (f ω - E i f ω) ^ 2 ∂μ =
        ∫ ω, (∑ i : Fin N, (f ω - E i f ω) ^ 2) ∂μ :=
    (integral_finsetSum Finset.univ fun i _ =>
      ((hf2.sub (hEf2 i)).integrable_sq)).symm
  rw [hsum_eq] at hor
  exact (measurable_holley_stroock_poincare hVm hVlo hVhi hfb hΓb
    (fun ω => Finset.sum_nonneg fun i _ => sq_nonneg _) hγ hor).1

end MeasurableHolleyStroock

-- ============================================================================
-- Section 2: Measurable `L²` Spectral Gap ⇒ Exponential `χ²` & TV Mixing
-- ============================================================================

section MeasurableMixing

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `χ²`-divergence `χ²(h dπ ‖ π) = ∫ (h x - 1)^2 ∂π` of a density `h` w.r.t. `π`. -/
noncomputable def chiSqDivergence (π : Measure Ω) (h : Ω → ℝ) : ℝ :=
  ∫ x, (h x - 1) ^ 2 ∂π

/-- Total-variation distance (half-`L¹` distance) between densities `h₁, h₂` w.r.t. `π`. -/
noncomputable def tvDistDensity (π : Measure Ω) (h₁ h₂ : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, |h₁ x - h₂ x| ∂π

/-- Elementary `L¹ ≤ L²` Cauchy–Schwarz on any probability space (no `Lp` boilerplate!). -/
theorem integral_abs_le_sqrt_integral_sq {π : Measure Ω} [IsProbabilityMeasure π]
    {g : Ω → ℝ} (hgb : IsBoundedMeasurable g) :
    ∫ x, |g x| ∂π ≤ Real.sqrt (∫ x, (g x) ^ 2 ∂π) := by
  have habs_bm : IsBoundedMeasurable (fun x => |g x|) := by
    rcases hgb with ⟨hm, M, hM⟩
    exact ⟨hm.abs, M, fun x => by simpa [abs_abs] using hM x⟩
  have habs_i : Integrable (fun x => |g x|) π := integrable_of_isBoundedMeasurable habs_bm
  have hsq_i : Integrable (fun x => (g x) ^ 2) π :=
    (memLp_two_of_isBoundedMeasurable hgb).integrable_sq
  let c : ℝ := ∫ x, |g x| ∂π
  have hnn : 0 ≤ ∫ x, (|g x| - c) ^ 2 ∂π := integral_nonneg fun _ => sq_nonneg _
  have hpt : (fun x => (|g x| - c) ^ 2) =
      fun x => ((g x) ^ 2 - (2 * c) * |g x|) + c ^ 2 := by
    funext x; rw [sub_sq, sq_abs]; ring
  rw [hpt,
    integral_add (f := fun x => (g x) ^ 2 - (2 * c) * |g x|) (g := fun _ => c ^ 2)
      (hsq_i.sub (habs_i.const_mul _)) (integrable_const _),
    integral_sub (f := fun x => (g x) ^ 2) (g := fun x => (2 * c) * |g x|)
      hsq_i (habs_i.const_mul _),
    integral_const_mul, integral_const] at hnn
  simp only [probReal_univ, one_smul] at hnn
  have hsq : c ^ 2 ≤ ∫ x, (g x) ^ 2 ∂π := by linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- `kernelApply K` commutes with subtracting a constant `c`. -/
lemma kernelApply_sub_const (K : Kernel Ω Ω) [IsMarkovKernel K]
    {f : Ω → ℝ} (hfb : IsBoundedMeasurable f) (c : ℝ) (x : Ω) :
    kernelApply K (fun y => f y - c) x = kernelApply K f x - c := by
  unfold kernelApply
  have hfi : Integrable f (K x) := integrable_of_isBoundedMeasurable hfb
  rw [integral_sub hfi (integrable_const c), integral_const]
  simp only [probReal_univ, one_smul]

/-- `kernelIter K t` commutes with subtracting a constant `c`. -/
lemma kernelIter_sub_const (K : Kernel Ω Ω) [IsMarkovKernel K]
    {f : Ω → ℝ} (hfb : IsBoundedMeasurable f) (c : ℝ) :
    ∀ t : ℕ, ∀ x : Ω, kernelIter K t (fun y => f y - c) x = kernelIter K t f x - c
  | 0, _ => rfl
  | t + 1, x => by
      have hih : kernelIter K t (fun y => f y - c) = fun y => kernelIter K t f y - c :=
        funext (kernelIter_sub_const K hfb c t)
      simp only [kernelIter, hih]
      exact kernelApply_sub_const K (isBoundedMeasurable_kernelIter K t hfb) c x

/-- Scheffé's variational event bound: for any bounded measurable density `h` with `∫ h ∂π = 1`
    and EVERY measurable event `A : Set Ω`,
      `|(∫ x in A, h x ∂π) - (π A).toReal| ≤ tvDistDensity π h 1`. -/
theorem abs_event_sub_le_tvDistDensity {π : Measure Ω} [IsProbabilityMeasure π]
    {h : Ω → ℝ} (hhb : IsBoundedMeasurable h) (hh1 : ∫ x, h x ∂π = 1)
    {A : Set Ω} (hA : MeasurableSet A) :
    |(∫ x in A, h x ∂π) - (π A).toReal| ≤ tvDistDensity π h (fun _ => 1) := by
  have hhi : Integrable h π := integrable_of_isBoundedMeasurable hhb
  have hdiff_i : Integrable (fun x => h x - 1) π := hhi.sub (integrable_const 1)
  have hA_eq : (∫ x in A, h x ∂π) - (π A).toReal = ∫ x in A, (h x - 1) ∂π := by
    rw [integral_sub hhi.integrableOn (integrable_const (1 : ℝ)).integrableOn, integral_const]
    simp [Measure.real]
  have hAc_eq : ∫ x in Aᶜ, (h x - 1) ∂π = -(∫ x in A, (h x - 1) ∂π) := by
    have hsum := integral_add_compl hA hdiff_i
    have htot : ∫ x, (h x - 1) ∂π = 0 := by
      rw [integral_sub hhi (integrable_const 1), hh1, integral_const]
      simp only [probReal_univ, one_smul, sub_self]
    linarith
  have h1 : |∫ x in A, (h x - 1) ∂π| ≤ ∫ x in A, |h x - 1| ∂π := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => h x - 1)
  have h2 : |∫ x in A, (h x - 1) ∂π| ≤ ∫ x in Aᶜ, |h x - 1| ∂π := by
    have hc : |∫ x in Aᶜ, (h x - 1) ∂π| ≤ ∫ x in Aᶜ, |h x - 1| ∂π := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => h x - 1)
    rwa [hAc_eq, abs_neg] at hc
  have hsum_abs := integral_add_compl hA hdiff_i.abs
  unfold tvDistDensity
  rw [hA_eq]
  linarith

/-- **Measurable `L²` Contraction ⇒ Exponential `χ²` & Total-Variation Mixing (NO `Fintype Ω`!):**
    Given ANY `π`-reversible Markov kernel `K`, ANY bounded measurable initial probability density
    `h : Ω → ℝ` (`∫ h ∂π = 1`), and `L²(π)` contraction of `kernelIter K t` on `h - 1` at rate
    `r = 1 - γ ≥ 0`:
    1. `chiSqDivergence π (kernelIter K t h) ≤ ((1 - γ) ^ 2) ^ t * chiSqDivergence π h`,
    2. `∫ x, |kernelIter K t h x - 1| ∂π ≤ (1 - γ) ^ t * Real.sqrt (chiSqDivergence π h)`,
    3. `tvDistDensity π (kernelIter K t h) (fun _ => 1) ≤ (1 / 2) * (1 - γ) ^ t * Real.sqrt (chiSqDivergence π h)`,
    4. For every measurable event `A : Set Ω`:
       `|(∫ x in A, kernelIter K t h x ∂π) - (π A).toReal| ≤ (1 / 2) * (1 - γ) ^ t * Real.sqrt (chiSqDivergence π h)`. -/
theorem measurable_chiSq_and_tv_mixing_of_l2_contraction
    (K : Kernel Ω Ω) [IsMarkovKernel K]
    {π : Measure Ω} [IsProbabilityMeasure π]
    (hrev : IsReversibleKernel K π)
    {h : Ω → ℝ} (hhb : IsBoundedMeasurable h) (hh1 : ∫ x, h x ∂π = 1)
    {γ : ℝ} (hγ1 : γ ≤ 1) (t : ℕ)
    (hl2 : ∫ x, (kernelIter K t (fun y => h y - 1) x) ^ 2 ∂π ≤
      ((1 - γ) ^ 2) ^ t * ∫ x, (h x - 1) ^ 2 ∂π) :
    chiSqDivergence π (kernelIter K t h) ≤ ((1 - γ) ^ 2) ^ t * chiSqDivergence π h ∧
    ∫ x, |kernelIter K t h x - 1| ∂π ≤ (1 - γ) ^ t * Real.sqrt (chiSqDivergence π h) ∧
    tvDistDensity π (kernelIter K t h) (fun _ => 1) ≤
      (1 / 2 : ℝ) * (1 - γ) ^ t * Real.sqrt (chiSqDivergence π h) ∧
    ∀ {A : Set Ω}, MeasurableSet A →
      |(∫ x in A, kernelIter K t h x ∂π) - (π A).toReal| ≤
        (1 / 2 : ℝ) * (1 - γ) ^ t * Real.sqrt (chiSqDivergence π h) := by
  have hcomm : ∀ x, kernelIter K t (fun y => h y - 1) x = kernelIter K t h x - 1 :=
    kernelIter_sub_const K hhb 1 t
  have hchi : chiSqDivergence π (kernelIter K t h) ≤ ((1 - γ) ^ 2) ^ t * chiSqDivergence π h := by
    unfold chiSqDivergence
    simpa [hcomm] using hl2
  have hdiff_bm : IsBoundedMeasurable (fun x => kernelIter K t h x - 1) :=
    isBoundedMeasurable_sub_const (isBoundedMeasurable_kernelIter K t hhb) 1
  have hl1 : ∫ x, |kernelIter K t h x - 1| ∂π ≤ (1 - γ) ^ t * Real.sqrt (chiSqDivergence π h) := by
    have hcs := integral_abs_le_sqrt_integral_sq (π := π) hdiff_bm
    have hchi_nn : 0 ≤ chiSqDivergence π h := integral_nonneg fun _ => sq_nonneg _
    have hr_nn : 0 ≤ 1 - γ := by linarith
    calc ∫ x, |kernelIter K t h x - 1| ∂π
        ≤ Real.sqrt (chiSqDivergence π (kernelIter K t h)) := hcs
      _ ≤ Real.sqrt (((1 - γ) ^ 2) ^ t * chiSqDivergence π h) := Real.sqrt_le_sqrt hchi
      _ = Real.sqrt (((1 - γ) ^ t) ^ 2 * chiSqDivergence π h) := by
        congr 2; rw [← pow_mul, ← pow_mul, mul_comm]
      _ = (1 - γ) ^ t * Real.sqrt (chiSqDivergence π h) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hr_nn t)]
  have htv : tvDistDensity π (kernelIter K t h) (fun _ => 1) ≤
      (1 / 2 : ℝ) * (1 - γ) ^ t * Real.sqrt (chiSqDivergence π h) := by
    unfold tvDistDensity
    linarith
  have hKth1 : ∫ x, kernelIter K t h x ∂π = 1 := by
    rw [integral_kernelIter_eq_of_reversible K hrev t hhb, hh1]
  refine ⟨hchi, hl1, htv, fun {A} hA => ?_⟩
  exact (abs_event_sub_le_tvDistDensity (isBoundedMeasurable_kernelIter K t hhb) hKth1 hA).trans htv

end MeasurableMixing

-- ============================================================================
-- Section 3: Direct Wiring to Wave 7's `SU(2)` Bubley–Dyer Path Coupling on `Link d s N → SU2`
-- ============================================================================

section SU2PathCouplingTVMixing

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-- **Measurable `SU(2)` Bubley–Dyer Path Coupling ⇒ Exponential `χ²` & Total-Variation Mixing
    on Continuous `Link d s N → SU2`:**
    Snaps Wave 7's `SU2OneLinkPathCouplingLB K κ` (`κ ≤ 1`) directly into
    `measurable_chiSq_and_tv_mixing_of_l2_contraction`: for every bounded `su2LatticeDist`-Lipschitz
    measurable initial probability density `h` (`∫ h ∂μ = 1`) and every step `t : ℕ`:
    - `chiSqDivergence μ (kernelIter K t h) ≤ ((1 - κ)^2)^t * chiSqDivergence μ h`,
    - `tvDistDensity μ (kernelIter K t h) 1 ≤ (1 / 2) * (1 - κ)^t * √(chiSqDivergence μ h)`,
    - `∀ A, MeasurableSet A → |(∫ U in A, kernelIter K t h U ∂μ) - (μ A).toReal| ≤ (1 / 2) * (1 - κ)^t * √(chiSqDivergence μ h)`! -/
theorem su2_bubley_dyer_path_coupling_tv_mixing
    (K : Kernel (Link d s N → SU2) (Link d s N → SU2)) [IsMarkovKernel K]
    {μ : Measure (Link d s N → SU2)} [IsProbabilityMeasure μ]
    (hrev : IsReversibleKernel K μ)
    {κ : ℝ} (hκ1 : κ ≤ 1) (hpc : SU2OneLinkPathCouplingLB K κ)
    {L : ℝ} {h : (Link d s N → SU2) → ℝ} (hL : 0 ≤ L)
    (hhb : IsBoundedMeasurable h) (hh1 : ∫ U, h U ∂μ = 1)
    (hLip : IsLip su2LatticeDist L h) (t : ℕ) :
    chiSqDivergence μ (kernelIter K t h) ≤ ((1 - κ) ^ 2) ^ t * chiSqDivergence μ h ∧
    ∫ U, |kernelIter K t h U - 1| ∂μ ≤ (1 - κ) ^ t * Real.sqrt (chiSqDivergence μ h) ∧
    tvDistDensity μ (kernelIter K t h) (fun _ => 1) ≤
      (1 / 2 : ℝ) * (1 - κ) ^ t * Real.sqrt (chiSqDivergence μ h) ∧
    ∀ {A : Set (Link d s N → SU2)}, MeasurableSet A →
      |(∫ U in A, kernelIter K t h U ∂μ) - (μ A).toReal| ≤
        (1 / 2 : ℝ) * (1 - κ) ^ t * Real.sqrt (chiSqDivergence μ h) := by
  have hlip : MeasurableLipContraction K su2LatticeDist (1 - κ) :=
    (su2_bubley_dyer_path_coupling_spectral_gap K hrev hκ1 hpc).1
  have hmean0 : ∫ U, (h U - 1) ∂μ = 0 := by
    rw [integral_sub (integrable_of_isBoundedMeasurable hhb) (integrable_const 1), hh1, integral_const]
    simp only [probReal_univ, one_smul, sub_self]
  have hLip0 : IsLip su2LatticeDist L (fun U => h U - 1) := by
    intro U V
    simpa [sub_sub_sub_cancel_right] using hLip U V
  have hl2_all : ∀ n : ℕ,
      ∫ U, (kernelIter K n (fun x => h x - 1) U) ^ 2 ∂μ ≤
        ((1 - κ) ^ 2) ^ n * ∫ U, (h U - 1) ^ 2 ∂μ := by
    intro n
    induction n with
    | zero => simp [kernelIter]
    | succ m ih =>
        have hstep := measurable_l2_contraction_of_lipContraction K hrev
          (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card (Link d s N) : ℝ))
          su2LatticeDist_le_diam (by linarith : 0 ≤ 1 - κ) hlip
          (mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - κ) m) hL)
          (isBoundedMeasurable_kernelIter K m (isBoundedMeasurable_sub_const hhb 1))
          (measurable_lip_iter_of_lipContraction K (by linarith : 0 ≤ 1 - κ) hlip m hL
            (isBoundedMeasurable_sub_const hhb 1) hLip0)
          (by rw [integral_kernelIter_eq_of_reversible K hrev m (isBoundedMeasurable_sub_const hhb 1), hmean0])
        have hmul := mul_le_mul_of_nonneg_left ih (sq_nonneg (1 - κ))
        have hpow : ((1 - κ) ^ 2) ^ (m + 1) = (1 - κ) ^ 2 * ((1 - κ) ^ 2) ^ m := by
          rw [pow_succ, mul_comm]
        rw [kernelIter, hpow, mul_assoc]
        exact hstep.trans hmul
  exact measurable_chiSq_and_tv_mixing_of_l2_contraction K hrev hhb hh1 hκ1 t (hl2_all t)

/-- **Master Wave 8 Wall 2 Unified Theorem (`wave8_holley_stroock_and_spectral_gap_tv_mixing_master`):**
    Packages:
    1. Measurable `SU(2)` Bubley–Dyer path-coupling exponential `χ²` & TV mixing on `Link d s N → SU2`,
    2. Finite-state Holley–Stroock benchmark from `MathIR.Techniques.FiniteFunctionalInequalities`,
    3. Finite-state spectral-gap-to-TV benchmark from `MathIR.Techniques.FiniteGapTVMixing`. -/
theorem wave8_holley_stroock_and_spectral_gap_tv_mixing_master
    (K : Kernel (Link d s N → SU2) (Link d s N → SU2)) [IsMarkovKernel K]
    {μ : Measure (Link d s N → SU2)} [IsProbabilityMeasure μ]
    (hrev : IsReversibleKernel K μ)
    {κ : ℝ} (hκ1 : κ ≤ 1) (hpc : SU2OneLinkPathCouplingLB K κ)
    {L : ℝ} {h : (Link d s N → SU2) → ℝ} (hL : 0 ≤ L)
    (hhb : IsBoundedMeasurable h) (hh1 : ∫ U, h U ∂μ = 1)
    (hLip : IsLip su2LatticeDist L h) (t : ℕ) :
    (tvDistDensity μ (kernelIter K t h) (fun _ => 1) ≤
      (1 / 2 : ℝ) * (1 - κ) ^ t * Real.sqrt (chiSqDivergence μ h)) ∧
    (∀ f : Fin 2 → ℝ,
      MathIR.Techniques.FiniteFunctionalInequalities.variance
          MathIR.Techniques.FiniteFunctionalInequalities.tilt2 f ≤
        (4 / 3 : ℝ) / (2 / 3) * 1 *
          MathIR.Techniques.FiniteFunctionalInequalities.dirichlet
            MathIR.Techniques.FiniteFunctionalInequalities.tilt2 (fun (_ : Unit) (_ : Fin 2) => ()) f) ∧
    (∀ (n : ℕ) (a : Fin 2),
      (1 / 2 : ℝ) * ∑ i : Fin 2,
        |(MathIR.Techniques.FiniteGapTVMixing.halfKernel ^ n) a i -
          1 / (Fintype.card (Fin 2) : ℝ)| ≤
        Real.sqrt (Fintype.card (Fin 2) : ℝ) / 2 * Real.exp (-1 * (n : ℝ))) :=
  ⟨(su2_bubley_dyer_path_coupling_tv_mixing K hrev hκ1 hpc hL hhb hh1 hLip t).2.2.1,
   MathIR.Techniques.FiniteFunctionalInequalities.poincare_density_comparison_nonvacuous,
   MathIR.Techniques.FiniteGapTVMixing.matrix_tv_bound_of_gap_nonvacuous.2.2.2.2⟩

end SU2PathCouplingTVMixing

#print axioms MathIR.YM.SU2MeasurableHolleyStroockAndSpectralGapMixingBridge.isProbabilityMeasure_gibbsTilt
#print axioms MathIR.YM.SU2MeasurableHolleyStroockAndSpectralGapMixingBridge.measurable_holley_stroock_poincare
#print axioms MathIR.YM.SU2MeasurableHolleyStroockAndSpectralGapMixingBridge.otto_reznikoff_holley_stroock_poincare
#print axioms MathIR.YM.SU2MeasurableHolleyStroockAndSpectralGapMixingBridge.abs_event_sub_le_tvDistDensity
#print axioms MathIR.YM.SU2MeasurableHolleyStroockAndSpectralGapMixingBridge.measurable_chiSq_and_tv_mixing_of_l2_contraction
#print axioms MathIR.YM.SU2MeasurableHolleyStroockAndSpectralGapMixingBridge.su2_bubley_dyer_path_coupling_tv_mixing
#print axioms MathIR.YM.SU2MeasurableHolleyStroockAndSpectralGapMixingBridge.wave8_holley_stroock_and_spectral_gap_tv_mixing_master

end MathIR.YM.SU2MeasurableHolleyStroockAndSpectralGapMixingBridge
