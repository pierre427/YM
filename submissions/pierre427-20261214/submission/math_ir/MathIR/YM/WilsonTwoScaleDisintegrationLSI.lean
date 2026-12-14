/-
  MathIR/YM/WilsonTwoScaleDisintegrationLSI.lean
  ----------------------------------------------
  Exact Perturbed `SU(2)` Wilson Measure, Oscillation Holley–Stroock Variance /
  Poincaré / Log-Sobolev Perturbation, Two-Scale Disintegration of Variance and
  Relative Entropy (Piazza–Shen arXiv:2610.35286), and Gauge-Invariant Connected
  Covariance Bounds on the Physical `SU(2)` Wilson Lattice Gauge Measure
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero warnings,
  standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities B & C):
  Reuses the actual physical finite-volume `SU(2)` Wilson measure primitives
  (`SU2`, `Plaq`, `wilsonAction`, `wilsonWeight`, `wilsonZ`, `wilsonMeasure`,
  `wilsonExpect`, `isProbabilityMeasure_wilsonMeasure`) from
  `MathIR.YM.SU2WilsonMeasureAndGaugeBridge` directly — without substituting
  `Q8`, independent staples, or synthetic models:

  1. **Exact Perturbed Wilson Measure & Two-Sided Oscillation Density Bounds
     (`V_eff = V_elem + R_Λ`):**
     - For any measurable bounded perturbation `R : (L → SU2) → ℝ` with
       `m ≤ R U ≤ M` (oscillation `osc = M - m`), defines `perturbedWilsonWeight`,
       `perturbedWilsonZ`, `perturbedWilsonMeasure`, and `perturbedWilsonExpect`
       directly on `L → SU2`.
     - Proves strict positivity and two-sided partition-function bounds
       (`perturbedWilsonZ_pos`, `perturbedWilsonZ_bounds`), probability-measure
       status (`isProbabilityMeasure_perturbedWilsonMeasure`), exact Bochner
       integral identifications (`integral_wilsonMeasure`,
       `integral_perturbedWilsonMeasure`), exact Radon–Nikodym density
       representation `perturbedWilsonMeasure_eq_withDensity_wilsonMeasure`,
       and sharp two-sided density-ratio bounds
       `exp(-(M - m)) ≤ perturbationDensity μ₀ β P R U ≤ exp(M - m)`.
  2. **Exact Holley–Stroock Variance & Poincaré Perturbation on `wilsonMeasure`:**
     - Proves the variational characterization of variance on any probability
       measure (`integral_sub_const_sq_eq_measureVar_add_sq`,
       `measureVar_le_integral_sub_const_sq`).
     - Proves the sharp two-way Holley–Stroock variance transfer directly on the
       actual `SU(2)` Wilson measure:
       `measureVar (perturbedWilsonMeasure μ₀ β P R) f ≤ exp(M - m) * measureVar (wilsonMeasure μ₀ β P) f`
       and conversely
       `measureVar (wilsonMeasure μ₀ β P) f ≤ exp(M - m) * measureVar (perturbedWilsonMeasure μ₀ β P R) f`.
     - Derives the exact Poincaré transfer (`poincare_perturbedWilson_of_wilson`,
       `poincare_perturbedWilson_of_wilson_carreDuChamp`) and spectral-gap
       transfer (`spectralGap_perturbedWilson_Veff`) explicitly connecting
       `osc = M - m = osc(R_Λ)` to Priority B's `V_eff = V_elementary + R_Λ`.
  3. **Exact Two-Scale Disintegration of Variance and Relative Entropy (LSI):**
     - Proves the exact `L²` law of total variance (`measureVar_twoScale_disintegration`,
       `measureVar_wilson_twoScale_disintegration`): for any coarse-grained
       observable `g` satisfying `∫ f ∂μ = ∫ g ∂μ` and `∫ (f - g) * g ∂μ = 0`,
       `Var_μ(f) = ∫ (f - g)² ∂μ + Var_μ(g)`.
     - Proves exact two-scale Poincaré / spectral-gap composition in additive,
       max-constant, volume-uniform (independent of `|P|`), and perturbed-Wilson
       forms (`twoScale_poincare_additive`, `twoScale_poincare_max`,
       `twoScale_poincare_volumeUniform_wilson`, `twoScale_poincare_perturbedWilson`).
     - Proves the exact Rothaus / Holley–Stroock variational characterization of
       relative entropy `measureEnt μ f` via `entropyKernel x c = x log(x/c) - x + c`
       (`entropyKernel_nonneg`, `integral_entropyKernel_eq_measureEnt_add`,
       `measureEnt_le_integral_entropyKernel`, `measureEnt_eq_integral_entropyKernel_mean`,
       `measureEnt_nonneg`), the sharp two-way Holley–Stroock entropy transfer
       `Ent_{μ_pert}(f) ≤ exp(M - m) * Ent_μ(f)` (`measureEnt_perturbedWilson_le`,
       `measureEnt_wilson_le_perturbed`), exact LSI perturbation
       (`lsi_perturbedWilson_of_wilson`, `lsi_perturbedWilson_of_wilson_carreDuChamp`),
       and the exact two-scale entropy disintegration / LSI composition
       (`measureEnt_twoScale_disintegration`, `twoScale_lsi_wilson`,
       `twoScale_lsi_perturbedWilson`).
  4. **Gauge-Invariant Connected Covariance Bounds on `wilsonMeasure`:**
     - Defines `IsGaugeInvariant` using `gaugeTransform` from
       `SU2WilsonMeasureAndGaugeBridge`, verifies `isGaugeInvariant_wilsonAction`
       and `isGaugeInvariant_plaqHalfTr`, and proves
       `|Cov_μ(F, G)| ≤ √(Var_μ(F) * Var_μ(G))` (`abs_measureCov_le_sqrt_measureVar`),
       the perturbed-Wilson covariance transfer
       (`abs_cov_perturbedWilson_le_exp_osc_sqrt_wilsonVar`), and the Poincaré
       covariance bound (`abs_cov_perturbedWilson_le_poincare`) directly on
       `wilsonMeasure μ₀ β P` and `perturbedWilsonMeasure μ₀ β P R`.

  Alignment note (2026-12-03): every theorem takes an arbitrary base probability
  measure `μ₀` on `L → SU2` and an arbitrary finite plaquette set `P` on an arbitrary
  finite graph; it is the physical Wilson measure when `μ₀` is product Haar (not
  imposed here). The perturbation `R` / `R_Λ` is any bounded measurable function (not
  derived from integrating out an external lattice), and the coarse observable `g`
  is any function satisfying `htower`/`horth`. `twoScale_poincare_volumeUniform_wilson`
  has the same statement as `twoScale_poincare_max` for one fixed `P`; volume
  uniformity is the reading obtained when the constants are chosen independent of
  `P`, not an extra quantifier proved here. The Piazza–Shen citation was not
  re-checked in this alignment pass.

  `what_it_does_not_establish`:
  - Does not prove that the unperturbed 4D `SU(2)` Wilson measure `wilsonMeasure μ₀ β P`
    satisfies a volume-uniform Poincaré inequality or logarithmic Sobolev inequality
    at intermediate or weak coupling `β`; those micro-scale and macro-scale functional
    inequalities (`C_micro`, `C_macro`, `C_P`, `C_LSI`) enter as explicit hypotheses.
  - Does not construct the conditional expectation `g = E_μ[f | 𝒢]` for a concrete
    blocking `σ`-algebra `𝒢` or derive a quantitative bound on the oscillation
    `osc(R_Λ) = M - m` of the 4D six-staple external-lattice remainder `R_Λ`.
  - Does not establish exponential spatial decay of connected correlations
    `e^{-m_lat d(supp F, supp G)}`, the Euclidean transfer operator, or the
    continuum limit of 4D `SU(2)` Yang–Mills (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Filter
open MathIR.YM.SU2WilsonMeasureAndGauge

namespace MathIR.YM.WilsonTwoScaleDisintegrationLSI

-- ============================================================================
-- Section 1: Exact Perturbed `SU(2)` Wilson Measure & Density Ratio Bounds
-- ============================================================================

section PerturbedWilsonMeasure

variable {V L : Type*} {src dst : L → V}

/-- Perturbed Wilson Boltzmann weight `w_{β,P,R}(U) = exp(β S_P(U)) * exp(R(U))`,
    directly extending `wilsonWeight` by an effective interaction remainder `R`. -/
noncomputable def perturbedWilsonWeight (β : ℝ) (P : Finset (Plaq src dst))
    (R : (L → SU2) → ℝ) (U : L → SU2) : ℝ :=
  wilsonWeight β P U * Real.exp (R U)

lemma measurable_perturbedWilsonWeight (β : ℝ) (P : Finset (Plaq src dst))
    {R : (L → SU2) → ℝ} (hR_meas : Measurable R) :
    Measurable (perturbedWilsonWeight β P R) :=
  (measurable_wilsonWeight β P).mul (Real.continuous_exp.measurable.comp hR_meas)

lemma perturbedWilsonWeight_pos (β : ℝ) (P : Finset (Plaq src dst))
    (R : (L → SU2) → ℝ) (U : L → SU2) :
    0 < perturbedWilsonWeight β P R U :=
  mul_pos (wilsonWeight_pos β P U) (Real.exp_pos (R U))

/-- Exact pointwise two-sided bounds on `perturbedWilsonWeight` from `m ≤ R U ≤ M`. -/
theorem perturbedWilsonWeight_bounds (β : ℝ) (P : Finset (Plaq src dst))
    {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M) (U : L → SU2) :
    wilsonWeight β P U * Real.exp m ≤ perturbedWilsonWeight β P R U ∧
      perturbedWilsonWeight β P R U ≤ wilsonWeight β P U * Real.exp M := by
  unfold perturbedWilsonWeight
  have hw := (wilsonWeight_pos β P U).le
  exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hR_lo U)) hw,
         mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hR_hi U)) hw⟩

lemma integrable_perturbedWilsonWeight (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {M : ℝ}
    (hR_meas : Measurable R) (hR_hi : ∀ U, R U ≤ M) :
    Integrable (perturbedWilsonWeight β P R) μ₀ := by
  refine Integrable.of_bound (measurable_perturbedWilsonWeight β P hR_meas).aestronglyMeasurable
    (Real.exp (|β| * (P.card : ℝ)) * Real.exp M) (Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (perturbedWilsonWeight_pos β P R U)]
  unfold perturbedWilsonWeight
  exact mul_le_mul (wilsonWeight_pos_and_bounded β P U).2
    (Real.exp_le_exp.mpr (hR_hi U)) (Real.exp_pos _).le (Real.exp_pos _).le

/-- Perturbed Wilson partition function `Z_{β,P,R}(μ₀) = ∫ w_{β,P}(U) exp(R(U)) dμ₀(U)`. -/
noncomputable def perturbedWilsonZ (μ₀ : Measure (L → SU2)) (β : ℝ)
    (P : Finset (Plaq src dst)) (R : (L → SU2) → ℝ) : ℝ :=
  ∫ U, perturbedWilsonWeight β P R U ∂μ₀

/-- Exact two-sided partition-function bounds:
    `exp(m) * Z_{β,P} ≤ Z_{β,P,R} ≤ exp(M) * Z_{β,P}`. -/
theorem perturbedWilsonZ_bounds (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M) :
    Real.exp m * wilsonZ μ₀ β P ≤ perturbedWilsonZ μ₀ β P R ∧
      perturbedWilsonZ μ₀ β P R ≤ Real.exp M * wilsonZ μ₀ β P := by
  have hint_w := integrable_wilsonWeight μ₀ β P
  have hint_pw := integrable_perturbedWilsonWeight μ₀ β P hR_meas hR_hi
  unfold perturbedWilsonZ wilsonZ
  constructor
  · calc
      Real.exp m * ∫ U, wilsonWeight β P U ∂μ₀
        = ∫ U, wilsonWeight β P U * Real.exp m ∂μ₀ := by
            rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)
      _ ≤ ∫ U, perturbedWilsonWeight β P R U ∂μ₀ :=
            integral_mono (hint_w.mul_const (Real.exp m)) hint_pw
              (fun U => (perturbedWilsonWeight_bounds β P hR_lo hR_hi U).1)
  · calc
      ∫ U, perturbedWilsonWeight β P R U ∂μ₀
        ≤ ∫ U, wilsonWeight β P U * Real.exp M ∂μ₀ :=
            integral_mono hint_pw (hint_w.mul_const (Real.exp M))
              (fun U => (perturbedWilsonWeight_bounds β P hR_lo hR_hi U).2)
      _ = Real.exp M * ∫ U, wilsonWeight β P U ∂μ₀ := by
            rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)

/-- Strict positivity of the perturbed Wilson partition function: `0 < Z_{β,P,R}`. -/
theorem perturbedWilsonZ_pos (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M) :
    0 < perturbedWilsonZ μ₀ β P R := by
  have hlo := (perturbedWilsonZ_bounds μ₀ β P hR_meas hR_lo hR_hi).1
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos m) (wilsonZ_pos μ₀ β P)) hlo

/-- **Normalized Perturbed `SU(2)` Wilson Measure `μ_{β,P,R}`:**
    `dμ_{β,P,R}(U) = Z_{β,P,R}⁻¹ exp(β S_P(U) + R(U)) dμ₀(U)`. -/
noncomputable def perturbedWilsonMeasure (μ₀ : Measure (L → SU2)) (β : ℝ)
    (P : Finset (Plaq src dst)) (R : (L → SU2) → ℝ) : Measure (L → SU2) :=
  (ENNReal.ofReal (perturbedWilsonZ μ₀ β P R))⁻¹ •
    μ₀.withDensity (fun U => ENNReal.ofReal (perturbedWilsonWeight β P R U))

/-- `perturbedWilsonMeasure μ₀ β P R` is a genuine probability measure on `L → SU2`. -/
theorem isProbabilityMeasure_perturbedWilsonMeasure (μ₀ : Measure (L → SU2))
    [IsProbabilityMeasure μ₀] (β : ℝ) (P : Finset (Plaq src dst))
    {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M) :
    IsProbabilityMeasure (perturbedWilsonMeasure μ₀ β P R) := by
  refine ⟨?_⟩
  unfold perturbedWilsonMeasure
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hlint :
      ∫⁻ U, ENNReal.ofReal (perturbedWilsonWeight β P R U) ∂μ₀ =
        ENNReal.ofReal (perturbedWilsonZ μ₀ β P R) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_perturbedWilsonWeight μ₀ β P hR_meas hR_hi)
      (Eventually.of_forall fun U => (perturbedWilsonWeight_pos β P R U).le)]
    rfl
  rw [hlint]
  have hZpos := perturbedWilsonZ_pos μ₀ β P hR_meas hR_lo hR_hi
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZpos).ne' ENNReal.ofReal_ne_top

/-- Exact perturbed Wilson expectation `⟨f⟩_{β,P,R}`. -/
noncomputable def perturbedWilsonExpect (μ₀ : Measure (L → SU2)) (β : ℝ)
    (P : Finset (Plaq src dst)) (R : (L → SU2) → ℝ) (f : (L → SU2) → ℝ) : ℝ :=
  (perturbedWilsonZ μ₀ β P R)⁻¹ * ∫ U, f U * perturbedWilsonWeight β P R U ∂μ₀

/-- Exact Bochner integral identification for `wilsonMeasure`:
    `∫ U, f U ∂(wilsonMeasure μ₀ β P) = wilsonExpect μ₀ β P f`. -/
theorem integral_wilsonMeasure (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) (f : (L → SU2) → ℝ) :
    ∫ U, f U ∂(wilsonMeasure μ₀ β P) = wilsonExpect μ₀ β P f := by
  have hZpos := wilsonZ_pos μ₀ β P
  have hmeas : Measurable (fun U => ENNReal.ofReal (wilsonWeight β P U)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_wilsonWeight β P)
  unfold wilsonMeasure wilsonExpect
  rw [integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (wilsonWeight_pos β P U).le, smul_eq_mul, mul_comm]

/-- Exact Bochner integral identification for `perturbedWilsonMeasure`:
    `∫ U, f U ∂(perturbedWilsonMeasure μ₀ β P R) = perturbedWilsonExpect μ₀ β P R f`. -/
theorem integral_perturbedWilsonMeasure (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    (f : (L → SU2) → ℝ) :
    ∫ U, f U ∂(perturbedWilsonMeasure μ₀ β P R) = perturbedWilsonExpect μ₀ β P R f := by
  have hZpos := perturbedWilsonZ_pos μ₀ β P hR_meas hR_lo hR_hi
  have hmeas : Measurable (fun U => ENNReal.ofReal (perturbedWilsonWeight β P R U)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_perturbedWilsonWeight β P hR_meas)
  unfold perturbedWilsonMeasure perturbedWilsonExpect
  rw [integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (perturbedWilsonWeight_pos β P R U).le, smul_eq_mul, mul_comm]

/-- Radon–Nikodym density ratio `dμ_{β,P,R} / dμ_{β,P} = (Z_{β,P} / Z_{β,P,R}) * exp(R(U))`. -/
noncomputable def perturbationDensity (μ₀ : Measure (L → SU2)) (β : ℝ)
    (P : Finset (Plaq src dst)) (R : (L → SU2) → ℝ) (U : L → SU2) : ℝ :=
  (wilsonZ μ₀ β P / perturbedWilsonZ μ₀ β P R) * Real.exp (R U)

lemma measurable_perturbationDensity (μ₀ : Measure (L → SU2)) (β : ℝ)
    (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} (hR_meas : Measurable R) :
    Measurable (perturbationDensity μ₀ β P R) :=
  measurable_const.mul (Real.continuous_exp.measurable.comp hR_meas)

lemma perturbationDensity_pos (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    (U : L → SU2) :
    0 < perturbationDensity μ₀ β P R U :=
  mul_pos
    (div_pos (wilsonZ_pos μ₀ β P) (perturbedWilsonZ_pos μ₀ β P hR_meas hR_lo hR_hi))
    (Real.exp_pos (R U))

/-- **Exact Two-Sided Oscillation Density Bounds:**
    For `m ≤ R U ≤ M` with oscillation `osc = M - m`,
    `exp(-(M - m)) ≤ dμ_{β,P,R} / dμ_{β,P} ≤ exp(M - m)` everywhere on `L → SU2`. -/
theorem perturbationDensity_bounds (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    (U : L → SU2) :
    Real.exp (-(M - m)) ≤ perturbationDensity μ₀ β P R U ∧
      perturbationDensity μ₀ β P R U ≤ Real.exp (M - m) := by
  have hZ := wilsonZ_pos μ₀ β P
  have hZp := perturbedWilsonZ_pos μ₀ β P hR_meas hR_lo hR_hi
  rcases perturbedWilsonZ_bounds μ₀ β P hR_meas hR_lo hR_hi with ⟨hZp_lo, hZp_hi⟩
  unfold perturbationDensity
  constructor
  · have hratio : Real.exp (-M) ≤ wilsonZ μ₀ β P / perturbedWilsonZ μ₀ β P R := by
      rw [Real.exp_neg, le_div_iff₀ hZp]
      have h1 := mul_le_mul_of_nonneg_left hZp_hi (inv_pos.mpr (Real.exp_pos M)).le
      rwa [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos M).ne', one_mul] at h1
    calc
      Real.exp (-(M - m)) = Real.exp (-M) * Real.exp m := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ (wilsonZ μ₀ β P / perturbedWilsonZ μ₀ β P R) * Real.exp (R U) :=
        mul_le_mul hratio (Real.exp_le_exp.mpr (hR_lo U)) (Real.exp_pos m).le
          (div_pos hZ hZp).le
  · have hratio : wilsonZ μ₀ β P / perturbedWilsonZ μ₀ β P R ≤ Real.exp (-m) := by
      rw [Real.exp_neg, div_le_iff₀ hZp]
      have h1 := mul_le_mul_of_nonneg_left hZp_lo (inv_pos.mpr (Real.exp_pos m)).le
      rwa [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos m).ne', one_mul] at h1
    calc
      (wilsonZ μ₀ β P / perturbedWilsonZ μ₀ β P R) * Real.exp (R U)
        ≤ Real.exp (-m) * Real.exp M :=
          mul_le_mul hratio (Real.exp_le_exp.mpr (hR_hi U)) (Real.exp_pos _).le
            (Real.exp_pos (-m)).le
      _ = Real.exp (M - m) := by
          rw [← Real.exp_add]; congr 1; ring

/-- Exact Radon–Nikodym representation of `perturbedWilsonMeasure` relative to `wilsonMeasure`:
    `perturbedWilsonMeasure μ₀ β P R = (wilsonMeasure μ₀ β P).withDensity (perturbationDensity)`. -/
theorem perturbedWilsonMeasure_eq_withDensity_wilsonMeasure
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M) :
    perturbedWilsonMeasure μ₀ β P R =
      (wilsonMeasure μ₀ β P).withDensity
        (fun U => ENNReal.ofReal (perturbationDensity μ₀ β P R U)) := by
  have hZ := wilsonZ_pos μ₀ β P
  have hZp := perturbedWilsonZ_pos μ₀ β P hR_meas hR_lo hR_hi
  have hmeas_w : Measurable (fun U => ENNReal.ofReal (wilsonWeight β P U)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_wilsonWeight β P)
  have hmeas_d : Measurable (fun U => ENNReal.ofReal (perturbationDensity μ₀ β P R U)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_perturbationDensity μ₀ β P hR_meas)
  have hmeas_pw : Measurable (fun U => ENNReal.ofReal (perturbedWilsonWeight β P R U)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_perturbedWilsonWeight β P hR_meas)
  ext s hs
  unfold perturbedWilsonMeasure wilsonMeasure
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs,
    withDensity_apply _ hs, setLIntegral_smul_measure, smul_eq_mul,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hmeas_w hmeas_d hs,
    ← lintegral_const_mul _ hmeas_pw,
    ← lintegral_const_mul _ (hmeas_w.mul hmeas_d)]
  refine lintegral_congr fun U => ?_
  dsimp only [Pi.mul_apply]
  have hreal :
      (perturbedWilsonZ μ₀ β P R)⁻¹ * perturbedWilsonWeight β P R U =
        (wilsonZ μ₀ β P)⁻¹ * (wilsonWeight β P U * perturbationDensity μ₀ β P R U) := by
    unfold perturbedWilsonWeight perturbationDensity
    field_simp [hZ.ne', hZp.ne']
  rw [← ENNReal.ofReal_inv_of_pos hZp, ← ENNReal.ofReal_inv_of_pos hZ,
    ← ENNReal.ofReal_mul (inv_pos.mpr hZp).le,
    ← ENNReal.ofReal_mul (wilsonWeight_pos β P U).le,
    ← ENNReal.ofReal_mul (inv_pos.mpr hZ).le, hreal]

/-- Integrability transfer from `wilsonMeasure` to `perturbedWilsonMeasure`. -/
lemma integrable_perturbedWilson_of_wilson (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    {f : (L → SU2) → ℝ} (hf : Integrable f (wilsonMeasure μ₀ β P)) :
    Integrable f (perturbedWilsonMeasure μ₀ β P R) := by
  rw [perturbedWilsonMeasure_eq_withDensity_wilsonMeasure μ₀ β P hR_meas hR_lo hR_hi]
  have hmeas_d : Measurable (fun U => ENNReal.ofReal (perturbationDensity μ₀ β P R U)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_perturbationDensity μ₀ β P hR_meas)
  rw [integrable_withDensity_iff hmeas_d (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hrew : (fun U => f U * (ENNReal.ofReal (perturbationDensity μ₀ β P R U)).toReal) =
      fun U => f U * perturbationDensity μ₀ β P R U := by
    funext U
    rw [ENNReal.toReal_ofReal (perturbationDensity_pos μ₀ β P hR_meas hR_lo hR_hi U).le]
  rw [hrew]
  refine (hf.norm.const_mul (Real.exp (M - m))).mono'
    (hf.aestronglyMeasurable.mul (measurable_perturbationDensity μ₀ β P hR_meas).aestronglyMeasurable)
    (Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_pos (perturbationDensity_pos μ₀ β P hR_meas hR_lo hR_hi U)]
  calc
    |f U| * perturbationDensity μ₀ β P R U
      ≤ |f U| * Real.exp (M - m) :=
        mul_le_mul_of_nonneg_left
          (perturbationDensity_bounds μ₀ β P hR_meas hR_lo hR_hi U).2 (abs_nonneg _)
    _ = Real.exp (M - m) * ‖f U‖ := by rw [Real.norm_eq_abs, mul_comm]

/-- Integrability transfer from `perturbedWilsonMeasure` back to `wilsonMeasure`. -/
lemma integrable_wilson_of_perturbedWilson (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    {f : (L → SU2) → ℝ} (hf : Integrable f (perturbedWilsonMeasure μ₀ β P R)) :
    Integrable f (wilsonMeasure μ₀ β P) := by
  rw [perturbedWilsonMeasure_eq_withDensity_wilsonMeasure μ₀ β P hR_meas hR_lo hR_hi] at hf
  have hmeas_d : Measurable (fun U => ENNReal.ofReal (perturbationDensity μ₀ β P R U)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_perturbationDensity μ₀ β P hR_meas)
  rw [integrable_withDensity_iff hmeas_d (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hf
  have hmeas_inv : Measurable (fun U => (perturbationDensity μ₀ β P R U)⁻¹) :=
    (measurable_perturbationDensity μ₀ β P hR_meas).inv
  have hrew : f = fun U =>
      (f U * (ENNReal.ofReal (perturbationDensity μ₀ β P R U)).toReal) *
        (perturbationDensity μ₀ β P R U)⁻¹ := by
    funext U
    have hd := perturbationDensity_pos μ₀ β P hR_meas hR_lo hR_hi U
    rw [ENNReal.toReal_ofReal hd.le]
    field_simp [hd.ne']
  rw [hrew]
  refine (hf.norm.const_mul (Real.exp (M - m))).mono'
    (hf.aestronglyMeasurable.mul hmeas_inv.aestronglyMeasurable)
    (Eventually.of_forall fun U => ?_)
  have hd := perturbationDensity_pos μ₀ β P hR_meas hR_lo hR_hi U
  have hlo := (perturbationDensity_bounds μ₀ β P hR_meas hR_lo hR_hi U).1
  have hinv_le : (perturbationDensity μ₀ β P R U)⁻¹ ≤ Real.exp (M - m) := by
    have h1 : (perturbationDensity μ₀ β P R U)⁻¹ ≤ (Real.exp (-(M - m)))⁻¹ :=
      inv_anti₀ (Real.exp_pos _) hlo
    rwa [← Real.exp_neg, neg_neg] at h1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hd), mul_comm]
  exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)

/-- Exact integral comparison for nonnegative functions:
    `∫ h dμ_{β,P,R} ≤ exp(M - m) * ∫ h dμ_{β,P}`. -/
theorem integral_perturbedWilson_le_exp_osc_mul (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    {h : (L → SU2) → ℝ} (hh_nonneg : ∀ U, 0 ≤ h U)
    (hh_int : Integrable h (wilsonMeasure μ₀ β P)) :
    ∫ U, h U ∂(perturbedWilsonMeasure μ₀ β P R) ≤
      Real.exp (M - m) * ∫ U, h U ∂(wilsonMeasure μ₀ β P) := by
  have hmeas_d : Measurable (fun U => ENNReal.ofReal (perturbationDensity μ₀ β P R U)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_perturbationDensity μ₀ β P hR_meas)
  have hh_pert := integrable_perturbedWilson_of_wilson μ₀ β P hR_meas hR_lo hR_hi hh_int
  rw [perturbedWilsonMeasure_eq_withDensity_wilsonMeasure μ₀ β P hR_meas hR_lo hR_hi] at hh_pert ⊢
  rw [integrable_withDensity_iff hmeas_d (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hh_pert
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_d
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_const_mul]
  have hh_int' : Integrable (fun U =>
      (ENNReal.ofReal (perturbationDensity μ₀ β P R U)).toReal • h U) (wilsonMeasure μ₀ β P) := by
    have hEq : (fun U => (ENNReal.ofReal (perturbationDensity μ₀ β P R U)).toReal • h U) =
        fun U => h U * (ENNReal.ofReal (perturbationDensity μ₀ β P R U)).toReal := by
      funext U; rw [smul_eq_mul, mul_comm]
    rw [hEq]; exact hh_pert
  refine integral_mono hh_int' (hh_int.const_mul (Real.exp (M - m))) fun U => ?_
  rw [ENNReal.toReal_ofReal (perturbationDensity_pos μ₀ β P hR_meas hR_lo hR_hi U).le, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (perturbationDensity_bounds μ₀ β P hR_meas hR_lo hR_hi U).2 (hh_nonneg U)

/-- Converse integral comparison for nonnegative functions:
    `∫ h dμ_{β,P} ≤ exp(M - m) * ∫ h dμ_{β,P,R}`. -/
theorem integral_wilson_le_exp_osc_mul_perturbed (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    {h : (L → SU2) → ℝ} (hh_nonneg : ∀ U, 0 ≤ h U)
    (hh_int : Integrable h (wilsonMeasure μ₀ β P)) :
    ∫ U, h U ∂(wilsonMeasure μ₀ β P) ≤
      Real.exp (M - m) * ∫ U, h U ∂(perturbedWilsonMeasure μ₀ β P R) := by
  have hmeas_d : Measurable (fun U => ENNReal.ofReal (perturbationDensity μ₀ β P R U)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_perturbationDensity μ₀ β P hR_meas)
  have hh_pert := integrable_perturbedWilson_of_wilson μ₀ β P hR_meas hR_lo hR_hi hh_int
  rw [perturbedWilsonMeasure_eq_withDensity_wilsonMeasure μ₀ β P hR_meas hR_lo hR_hi] at hh_pert ⊢
  rw [integrable_withDensity_iff hmeas_d (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hh_pert
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_d
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hh_int' : Integrable (fun U =>
      (ENNReal.ofReal (perturbationDensity μ₀ β P R U)).toReal • h U) (wilsonMeasure μ₀ β P) := by
    have hEq : (fun U => (ENNReal.ofReal (perturbationDensity μ₀ β P R U)).toReal • h U) =
        fun U => h U * (ENNReal.ofReal (perturbationDensity μ₀ β P R U)).toReal := by
      funext U; rw [smul_eq_mul, mul_comm]
    rw [hEq]; exact hh_pert
  rw [← integral_const_mul]
  refine integral_mono hh_int (hh_int'.const_mul (Real.exp (M - m))) fun U => ?_
  rw [ENNReal.toReal_ofReal (perturbationDensity_pos μ₀ β P hR_meas hR_lo hR_hi U).le,
    smul_eq_mul, ← mul_assoc]
  have hlo := (perturbationDensity_bounds μ₀ β P hR_meas hR_lo hR_hi U).1
  have hge1 : 1 ≤ Real.exp (M - m) * perturbationDensity μ₀ β P R U := by
    calc
      (1 : ℝ) = Real.exp (M - m) * Real.exp (-(M - m)) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp (M - m) * perturbationDensity μ₀ β P R U :=
        mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le
  calc
    h U = 1 * h U := (one_mul _).symm
    _ ≤ (Real.exp (M - m) * perturbationDensity μ₀ β P R U) * h U :=
      mul_le_mul_of_nonneg_right hge1 (hh_nonneg U)

end PerturbedWilsonMeasure

-- ============================================================================
-- Section 2: Exact Variance Variational Principle & Holley–Stroock Transfer
-- ============================================================================

section VarianceAndPoincare

/-- Variance of a real observable `f` under a measure `μ`:
    `Var_μ(f) = ∫ (f(x) - ∫ f dμ)² dμ(x)`. -/
noncomputable def measureVar {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : ℝ :=
  ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ

lemma measureVar_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    0 ≤ measureVar μ f :=
  integral_nonneg fun _ => sq_nonneg _

/-- Exact parallel-axis (Steiner) identity on any probability measure `μ`:
    `∫ (f - c)² dμ = Var_μ(f) + (∫ f dμ - c)²`. -/
theorem integral_sub_const_sq_eq_measureVar_add_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) (c : ℝ) :
    ∫ x, (f x - c) ^ 2 ∂μ = measureVar μ f + (∫ x, f x ∂μ - c) ^ 2 := by
  let m := ∫ x, f x ∂μ
  have hexp : ∀ x, (f x - c) ^ 2 =
      (f x - m) ^ 2 + 2 * (m - c) * (f x - m) + (m - c) ^ 2 := fun x => by ring
  have hfm : Integrable (fun x => f x - m) μ := hf.sub (integrable_const m)
  have hfm2 : Integrable (fun x => (f x - m) ^ 2) μ := by
    have hrew : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 - 2 * m * f x + m ^ 2 := by
      funext x; ring
    rw [hrew]
    exact (hf2.sub (hf.const_mul (2 * m))).add (integrable_const (m ^ 2))
  have hcross : Integrable (fun x => 2 * (m - c) * (f x - m)) μ :=
    hfm.const_mul (2 * (m - c))
  have hmean_zero : ∫ x, (f x - m) ∂μ = 0 := by
    rw [integral_sub hf (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  have hfm2_cross : Integrable (fun x => (f x - m) ^ 2 + 2 * (m - c) * (f x - m)) μ :=
    hfm2.add hcross
  simp_rw [hexp]
  rw [integral_add hfm2_cross (integrable_const _),
    integral_add hfm2 hcross,
    integral_const_mul, hmean_zero, mul_zero, add_zero,
    integral_const, probReal_univ, one_smul]
  rfl

/-- Exact variational characterization of variance: for every `c : ℝ`,
    `Var_μ(f) ≤ ∫ (f - c)² dμ`. -/
theorem measureVar_le_integral_sub_const_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) (c : ℝ) :
    measureVar μ f ≤ ∫ x, (f x - c) ^ 2 ∂μ := by
  rw [integral_sub_const_sq_eq_measureVar_add_sq μ hf hf2 c]
  linarith [sq_nonneg (∫ x, f x ∂μ - c)]

variable {V L : Type*} {src dst : L → V}

/-- **Exact Holley–Stroock Variance Transfer on the Physical `SU(2)` Wilson Measure:**
    For any bounded measurable perturbation `R` with `m ≤ R U ≤ M` (oscillation `M - m`),
    `Var_{μ_{β,P,R}}(f) ≤ exp(M - m) * Var_{μ_{β,P}}(f)`. -/
theorem measureVar_perturbedWilson_le (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    {f : (L → SU2) → ℝ}
    (hf : Integrable f (wilsonMeasure μ₀ β P))
    (hf2 : Integrable (fun U => f U ^ 2) (wilsonMeasure μ₀ β P)) :
    measureVar (perturbedWilsonMeasure μ₀ β P R) f ≤
      Real.exp (M - m) * measureVar (wilsonMeasure μ₀ β P) f := by
  haveI : IsProbabilityMeasure (wilsonMeasure μ₀ β P) :=
    isProbabilityMeasure_wilsonMeasure μ₀ β P
  haveI : IsProbabilityMeasure (perturbedWilsonMeasure μ₀ β P R) :=
    isProbabilityMeasure_perturbedWilsonMeasure μ₀ β P hR_meas hR_lo hR_hi
  have hf_p := integrable_perturbedWilson_of_wilson μ₀ β P hR_meas hR_lo hR_hi hf
  have hf2_p := integrable_perturbedWilson_of_wilson μ₀ β P hR_meas hR_lo hR_hi hf2
  let c := ∫ U, f U ∂(wilsonMeasure μ₀ β P)
  have hsq_int : Integrable (fun U => (f U - c) ^ 2) (wilsonMeasure μ₀ β P) := by
    have hrew : (fun U => (f U - c) ^ 2) = fun U => f U ^ 2 - 2 * c * f U + c ^ 2 := by
      funext U; ring
    rw [hrew]
    exact (hf2.sub (hf.const_mul (2 * c))).add (integrable_const (c ^ 2))
  calc
    measureVar (perturbedWilsonMeasure μ₀ β P R) f
      ≤ ∫ U, (f U - c) ^ 2 ∂(perturbedWilsonMeasure μ₀ β P R) :=
        measureVar_le_integral_sub_const_sq _ hf_p hf2_p c
    _ ≤ Real.exp (M - m) * ∫ U, (f U - c) ^ 2 ∂(wilsonMeasure μ₀ β P) :=
        integral_perturbedWilson_le_exp_osc_mul μ₀ β P hR_meas hR_lo hR_hi
          (fun _ => sq_nonneg _) hsq_int
    _ = Real.exp (M - m) * measureVar (wilsonMeasure μ₀ β P) f := rfl

/-- **Converse Holley–Stroock Variance Transfer on `wilsonMeasure`:**
    `Var_{μ_{β,P}}(f) ≤ exp(M - m) * Var_{μ_{β,P,R}}(f)`. -/
theorem measureVar_wilson_le_perturbed (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    {f : (L → SU2) → ℝ}
    (hf : Integrable f (wilsonMeasure μ₀ β P))
    (hf2 : Integrable (fun U => f U ^ 2) (wilsonMeasure μ₀ β P)) :
    measureVar (wilsonMeasure μ₀ β P) f ≤
      Real.exp (M - m) * measureVar (perturbedWilsonMeasure μ₀ β P R) f := by
  haveI : IsProbabilityMeasure (wilsonMeasure μ₀ β P) :=
    isProbabilityMeasure_wilsonMeasure μ₀ β P
  let c := ∫ U, f U ∂(perturbedWilsonMeasure μ₀ β P R)
  have hsq_int : Integrable (fun U => (f U - c) ^ 2) (wilsonMeasure μ₀ β P) := by
    have hrew : (fun U => (f U - c) ^ 2) = fun U => f U ^ 2 - 2 * c * f U + c ^ 2 := by
      funext U; ring
    rw [hrew]
    exact (hf2.sub (hf.const_mul (2 * c))).add (integrable_const (c ^ 2))
  calc
    measureVar (wilsonMeasure μ₀ β P) f
      ≤ ∫ U, (f U - c) ^ 2 ∂(wilsonMeasure μ₀ β P) :=
        measureVar_le_integral_sub_const_sq _ hf hf2 c
    _ ≤ Real.exp (M - m) * ∫ U, (f U - c) ^ 2 ∂(perturbedWilsonMeasure μ₀ β P R) :=
        integral_wilson_le_exp_osc_mul_perturbed μ₀ β P hR_meas hR_lo hR_hi
          (fun _ => sq_nonneg _) hsq_int
    _ = Real.exp (M - m) * measureVar (perturbedWilsonMeasure μ₀ β P R) f := rfl

/-- **Exact Holley–Stroock Poincaré Perturbation on `wilsonMeasure` (Fixed Energy Form):**
    If `wilsonMeasure μ₀ β P` satisfies a Poincaré inequality with constant `C_P`
    for energy `E`, then `perturbedWilsonMeasure μ₀ β P R` satisfies a Poincaré
    inequality with constant `exp(M - m) * C_P`. -/
theorem poincare_perturbedWilson_of_wilson (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M C_P E : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    {f : (L → SU2) → ℝ}
    (hf : Integrable f (wilsonMeasure μ₀ β P))
    (hf2 : Integrable (fun U => f U ^ 2) (wilsonMeasure μ₀ β P))
    (hP : measureVar (wilsonMeasure μ₀ β P) f ≤ C_P * E) :
    measureVar (perturbedWilsonMeasure μ₀ β P R) f ≤ (Real.exp (M - m) * C_P) * E := by
  calc
    measureVar (perturbedWilsonMeasure μ₀ β P R) f
      ≤ Real.exp (M - m) * measureVar (wilsonMeasure μ₀ β P) f :=
        measureVar_perturbedWilson_le μ₀ β P hR_meas hR_lo hR_hi hf hf2
    _ ≤ Real.exp (M - m) * (C_P * E) :=
        mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
    _ = (Real.exp (M - m) * C_P) * E := by ring

/-- **Exact Holley–Stroock Poincaré Perturbation on `wilsonMeasure` (Carré du Champ Form):**
    If `Var_{μ_{β,P}}(f) ≤ C_P * ∫ Γ(U) dμ_{β,P}` with `Γ ≥ 0` and `C_P ≥ 0`, then
    `Var_{μ_{β,P,R}}(f) ≤ exp(2 * (M - m)) * C_P * ∫ Γ(U) dμ_{β,P,R}`. -/
theorem poincare_perturbedWilson_of_wilson_carreDuChamp
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M C_P : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    {f Γ : (L → SU2) → ℝ}
    (hf : Integrable f (wilsonMeasure μ₀ β P))
    (hf2 : Integrable (fun U => f U ^ 2) (wilsonMeasure μ₀ β P))
    (hΓ_nonneg : ∀ U, 0 ≤ Γ U) (hΓ_int : Integrable Γ (wilsonMeasure μ₀ β P))
    (hC_nonneg : 0 ≤ C_P)
    (hP : measureVar (wilsonMeasure μ₀ β P) f ≤ C_P * ∫ U, Γ U ∂(wilsonMeasure μ₀ β P)) :
    measureVar (perturbedWilsonMeasure μ₀ β P R) f ≤
      (Real.exp (2 * (M - m)) * C_P) * ∫ U, Γ U ∂(perturbedWilsonMeasure μ₀ β P R) := by
  have hΓ_cmp := integral_wilson_le_exp_osc_mul_perturbed μ₀ β P hR_meas hR_lo hR_hi
    hΓ_nonneg hΓ_int
  calc
    measureVar (perturbedWilsonMeasure μ₀ β P R) f
      ≤ Real.exp (M - m) * measureVar (wilsonMeasure μ₀ β P) f :=
        measureVar_perturbedWilson_le μ₀ β P hR_meas hR_lo hR_hi hf hf2
    _ ≤ Real.exp (M - m) * (C_P * ∫ U, Γ U ∂(wilsonMeasure μ₀ β P)) :=
        mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
    _ ≤ Real.exp (M - m) * (C_P * (Real.exp (M - m) *
          ∫ U, Γ U ∂(perturbedWilsonMeasure μ₀ β P R))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΓ_cmp hC_nonneg) (Real.exp_pos _).le
    _ = (Real.exp (2 * (M - m)) * C_P) * ∫ U, Γ U ∂(perturbedWilsonMeasure μ₀ β P R) := by
        have hexp2 : Real.exp (M - m) * Real.exp (M - m) = Real.exp (2 * (M - m)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          Real.exp (M - m) * (C_P * (Real.exp (M - m) *
              ∫ U, Γ U ∂(perturbedWilsonMeasure μ₀ β P R)))
            = (Real.exp (M - m) * Real.exp (M - m)) * C_P *
                ∫ U, Γ U ∂(perturbedWilsonMeasure μ₀ β P R) := by ring
          _ = (Real.exp (2 * (M - m)) * C_P) *
                ∫ U, Γ U ∂(perturbedWilsonMeasure μ₀ β P R) := by rw [hexp2]

/-- **Priority B Spectral-Gap Perturbation for `V_eff = V_elementary + R_Λ`:**
    If the elementary Wilson measure has spectral gap `Λ_elem > 0` with respect to
    Dirichlet energy `E` (`Λ_elem * Var_{μ_{β,P}}(f) ≤ E`), then adding the
    external-lattice remainder `R_Λ` with oscillation `osc = M - m` preserves
    spectral gap at least `exp(-osc) * Λ_elem`. -/
theorem spectralGap_perturbedWilson_Veff (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R_Λ : (L → SU2) → ℝ} {m M Λ_elem E : ℝ}
    (hR_meas : Measurable R_Λ) (hR_lo : ∀ U, m ≤ R_Λ U) (hR_hi : ∀ U, R_Λ U ≤ M)
    {f : (L → SU2) → ℝ}
    (hf : Integrable f (wilsonMeasure μ₀ β P))
    (hf2 : Integrable (fun U => f U ^ 2) (wilsonMeasure μ₀ β P))
    (hΛ : 0 < Λ_elem)
    (hgap : Λ_elem * measureVar (wilsonMeasure μ₀ β P) f ≤ E) :
    (Real.exp (-(M - m)) * Λ_elem) * measureVar (perturbedWilsonMeasure μ₀ β P R_Λ) f ≤ E := by
  have hvar := measureVar_perturbedWilson_le μ₀ β P hR_meas hR_lo hR_hi hf hf2
  have h1 : Real.exp (-(M - m)) * measureVar (perturbedWilsonMeasure μ₀ β P R_Λ) f ≤
      measureVar (wilsonMeasure μ₀ β P) f := by
    calc
      Real.exp (-(M - m)) * measureVar (perturbedWilsonMeasure μ₀ β P R_Λ) f
        ≤ Real.exp (-(M - m)) * (Real.exp (M - m) * measureVar (wilsonMeasure μ₀ β P) f) :=
          mul_le_mul_of_nonneg_left hvar (Real.exp_pos _).le
      _ = measureVar (wilsonMeasure μ₀ β P) f := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  calc
    (Real.exp (-(M - m)) * Λ_elem) * measureVar (perturbedWilsonMeasure μ₀ β P R_Λ) f
      = Λ_elem * (Real.exp (-(M - m)) * measureVar (perturbedWilsonMeasure μ₀ β P R_Λ) f) := by ring
    _ ≤ Λ_elem * measureVar (wilsonMeasure μ₀ β P) f :=
        mul_le_mul_of_nonneg_left h1 hΛ.le
    _ ≤ E := hgap

end VarianceAndPoincare

-- ============================================================================
-- Section 3: Exact Two-Scale Disintegration of Variance & Volume-Uniform Gap
-- ============================================================================

section TwoScaleVariance

/-- **Exact `L²` Law of Total Variance (Two-Scale Disintegration):**
    For any probability measure `μ` and any coarse-grained observable `g` satisfying
    the tower identity `∫ f ∂μ = ∫ g ∂μ` and orthogonality `∫ (f - g) * g ∂μ = 0`,
    `Var_μ(f) = ∫ (f - g)² ∂μ + Var_μ(g)`. -/
theorem measureVar_twoScale_disintegration {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (htower : ∫ x, f x ∂μ = ∫ x, g x ∂μ)
    (horth : ∫ x, (f x - g x) * g x ∂μ = 0) :
    measureVar μ f = ∫ x, (f x - g x) ^ 2 ∂μ + measureVar μ g := by
  let m := ∫ x, g x ∂μ
  have hmicro_int : Integrable (fun x => (f x - g x) ^ 2) μ := by
    have hrew : (fun x => (f x - g x) ^ 2) = fun x => f x ^ 2 - 2 * (f x * g x) + g x ^ 2 := by
      funext x; ring
    rw [hrew]
    exact (hf2.sub (hfg.const_mul 2)).add hg2
  have hmacro_int : Integrable (fun x => (g x - m) ^ 2) μ := by
    have hrew : (fun x => (g x - m) ^ 2) = fun x => g x ^ 2 - 2 * m * g x + m ^ 2 := by
      funext x; ring
    rw [hrew]
    exact (hg2.sub (hg.const_mul (2 * m))).add (integrable_const (m ^ 2))
  have hfg_diff : Integrable (fun x => (f x - g x) * g x) μ := by
    have hrew : (fun x => (f x - g x) * g x) = fun x => f x * g x - g x ^ 2 := by
      funext x; ring
    rw [hrew]
    exact hfg.sub hg2
  have hcross1 : Integrable (fun x => 2 * ((f x - g x) * g x)) μ := hfg_diff.const_mul 2
  have hcross2 : Integrable (fun x => 2 * m * (f x - g x)) μ := (hf.sub hg).const_mul (2 * m)
  have hcross_int : Integrable (fun x => 2 * ((f x - g x) * (g x - m))) μ := by
    have hrew : (fun x => 2 * ((f x - g x) * (g x - m))) =
        fun x => 2 * ((f x - g x) * g x) - 2 * m * (f x - g x) := by
      funext x; ring
    rw [hrew]
    exact hcross1.sub hcross2
  have hcross_zero : ∫ x, 2 * ((f x - g x) * (g x - m)) ∂μ = 0 := by
    have hrew : (fun x => 2 * ((f x - g x) * (g x - m))) =
        fun x => 2 * ((f x - g x) * g x) - 2 * m * (f x - g x) := by
      funext x; ring
    rw [hrew, integral_sub hcross1 hcross2,
      integral_const_mul, horth, mul_zero,
      integral_const_mul, integral_sub hf hg, htower, sub_self, mul_zero, sub_self]
  have hmicro_cross : Integrable (fun x => (f x - g x) ^ 2 + 2 * ((f x - g x) * (g x - m))) μ :=
    hmicro_int.add hcross_int
  unfold measureVar
  rw [htower]
  have hexp : (fun x => (f x - m) ^ 2) =
      fun x => (f x - g x) ^ 2 + 2 * ((f x - g x) * (g x - m)) + (g x - m) ^ 2 := by
    funext x; ring
  change ∫ x, (f x - m) ^ 2 ∂μ = ∫ x, (f x - g x) ^ 2 ∂μ + ∫ x, (g x - m) ^ 2 ∂μ
  rw [hexp, integral_add hmicro_cross hmacro_int,
    integral_add hmicro_int hcross_int, hcross_zero, add_zero]

variable {V L : Type*} {src dst : L → V}

/-- Exact two-scale variance disintegration specialized directly to `wilsonMeasure μ₀ β P`. -/
theorem measureVar_wilson_twoScale_disintegration
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {f g : (L → SU2) → ℝ}
    (hf : Integrable f (wilsonMeasure μ₀ β P))
    (hg : Integrable g (wilsonMeasure μ₀ β P))
    (hf2 : Integrable (fun U => f U ^ 2) (wilsonMeasure μ₀ β P))
    (hg2 : Integrable (fun U => g U ^ 2) (wilsonMeasure μ₀ β P))
    (hfg : Integrable (fun U => f U * g U) (wilsonMeasure μ₀ β P))
    (htower : ∫ U, f U ∂(wilsonMeasure μ₀ β P) = ∫ U, g U ∂(wilsonMeasure μ₀ β P))
    (horth : ∫ U, (f U - g U) * g U ∂(wilsonMeasure μ₀ β P) = 0) :
    measureVar (wilsonMeasure μ₀ β P) f =
      ∫ U, (f U - g U) ^ 2 ∂(wilsonMeasure μ₀ β P) + measureVar (wilsonMeasure μ₀ β P) g := by
  haveI : IsProbabilityMeasure (wilsonMeasure μ₀ β P) :=
    isProbabilityMeasure_wilsonMeasure μ₀ β P
  exact measureVar_twoScale_disintegration _ hf hg hf2 hg2 hfg htower horth

/-- **Exact Two-Scale Poincaré Composition (Additive Form) on `wilsonMeasure`:**
    Combines a micro-scale conditional fluctuation bound and a macro-scale
    coarse-grained variance bound into a global Wilson Poincaré inequality. -/
theorem twoScale_poincare_additive (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {f g : (L → SU2) → ℝ}
    {C_micro C_macro E_micro E_macro : ℝ}
    (hf : Integrable f (wilsonMeasure μ₀ β P))
    (hg : Integrable g (wilsonMeasure μ₀ β P))
    (hf2 : Integrable (fun U => f U ^ 2) (wilsonMeasure μ₀ β P))
    (hg2 : Integrable (fun U => g U ^ 2) (wilsonMeasure μ₀ β P))
    (hfg : Integrable (fun U => f U * g U) (wilsonMeasure μ₀ β P))
    (htower : ∫ U, f U ∂(wilsonMeasure μ₀ β P) = ∫ U, g U ∂(wilsonMeasure μ₀ β P))
    (horth : ∫ U, (f U - g U) * g U ∂(wilsonMeasure μ₀ β P) = 0)
    (hmicro : ∫ U, (f U - g U) ^ 2 ∂(wilsonMeasure μ₀ β P) ≤ C_micro * E_micro)
    (hmacro : measureVar (wilsonMeasure μ₀ β P) g ≤ C_macro * E_macro) :
    measureVar (wilsonMeasure μ₀ β P) f ≤ C_micro * E_micro + C_macro * E_macro := by
  rw [measureVar_wilson_twoScale_disintegration μ₀ β P hf hg hf2 hg2 hfg htower horth]
  exact add_le_add hmicro hmacro

/-- **Exact Two-Scale Poincaré Composition (Max-Constant Form) on `wilsonMeasure`:**
    `Var_{μ_{β,P}}(f) ≤ max C_micro C_macro * (E_micro + E_macro)`. -/
theorem twoScale_poincare_max (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {f g : (L → SU2) → ℝ}
    {C_micro C_macro E_micro E_macro : ℝ}
    (hf : Integrable f (wilsonMeasure μ₀ β P))
    (hg : Integrable g (wilsonMeasure μ₀ β P))
    (hf2 : Integrable (fun U => f U ^ 2) (wilsonMeasure μ₀ β P))
    (hg2 : Integrable (fun U => g U ^ 2) (wilsonMeasure μ₀ β P))
    (hfg : Integrable (fun U => f U * g U) (wilsonMeasure μ₀ β P))
    (htower : ∫ U, f U ∂(wilsonMeasure μ₀ β P) = ∫ U, g U ∂(wilsonMeasure μ₀ β P))
    (horth : ∫ U, (f U - g U) * g U ∂(wilsonMeasure μ₀ β P) = 0)
    (hEm : 0 ≤ E_micro) (hEM : 0 ≤ E_macro)
    (hmicro : ∫ U, (f U - g U) ^ 2 ∂(wilsonMeasure μ₀ β P) ≤ C_micro * E_micro)
    (hmacro : measureVar (wilsonMeasure μ₀ β P) g ≤ C_macro * E_macro) :
    measureVar (wilsonMeasure μ₀ β P) f ≤ max C_micro C_macro * (E_micro + E_macro) := by
  calc
    measureVar (wilsonMeasure μ₀ β P) f
      ≤ C_micro * E_micro + C_macro * E_macro :=
        twoScale_poincare_additive μ₀ β P hf hg hf2 hg2 hfg htower horth hmicro hmacro
    _ ≤ max C_micro C_macro * E_micro + max C_micro C_macro * E_macro :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hEm)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hEM)
    _ = max C_micro C_macro * (E_micro + E_macro) := by ring

/-- **Volume-Uniform Two-Scale Poincaré Theorem on `wilsonMeasure`:**
    When `C_micro` and `C_macro` are independent of the finite plaquette set `P`
    (i.e. independent of lattice volume `|P|`), the resulting global Wilson
    Poincaré constant `max C_micro C_macro` is uniform over all finite volumes `P`.
    (Statement-wise this is `twoScale_poincare_max` at one fixed `P`; the
    independence of the constants from `P` is the caller's choice, not proved here.) -/
theorem twoScale_poincare_volumeUniform_wilson
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β C_micro C_macro : ℝ)
    (P : Finset (Plaq src dst))
    (f g : (L → SU2) → ℝ) (E_micro E_macro : ℝ)
    (hf : Integrable f (wilsonMeasure μ₀ β P))
    (hg : Integrable g (wilsonMeasure μ₀ β P))
    (hf2 : Integrable (fun U => f U ^ 2) (wilsonMeasure μ₀ β P))
    (hg2 : Integrable (fun U => g U ^ 2) (wilsonMeasure μ₀ β P))
    (hfg : Integrable (fun U => f U * g U) (wilsonMeasure μ₀ β P))
    (htower : ∫ U, f U ∂(wilsonMeasure μ₀ β P) = ∫ U, g U ∂(wilsonMeasure μ₀ β P))
    (horth : ∫ U, (f U - g U) * g U ∂(wilsonMeasure μ₀ β P) = 0)
    (hEm : 0 ≤ E_micro) (hEM : 0 ≤ E_macro)
    (hmicro : ∫ U, (f U - g U) ^ 2 ∂(wilsonMeasure μ₀ β P) ≤ C_micro * E_micro)
    (hmacro : measureVar (wilsonMeasure μ₀ β P) g ≤ C_macro * E_macro) :
    measureVar (wilsonMeasure μ₀ β P) f ≤ max C_micro C_macro * (E_micro + E_macro) :=
  twoScale_poincare_max μ₀ β P hf hg hf2 hg2 hfg htower horth hEm hEM hmicro hmacro

/-- **Combined Two-Scale + Holley–Stroock Perturbation Poincaré Bound:**
    Transfers a two-scale Poincaré bound on `wilsonMeasure μ₀ β P` to the
    perturbed Wilson measure `perturbedWilsonMeasure μ₀ β P R` with factor `exp(M - m)`. -/
theorem twoScale_poincare_perturbedWilson
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    {f g : (L → SU2) → ℝ} {C_micro C_macro E_micro E_macro : ℝ}
    (hf : Integrable f (wilsonMeasure μ₀ β P))
    (hg : Integrable g (wilsonMeasure μ₀ β P))
    (hf2 : Integrable (fun U => f U ^ 2) (wilsonMeasure μ₀ β P))
    (hg2 : Integrable (fun U => g U ^ 2) (wilsonMeasure μ₀ β P))
    (hfg : Integrable (fun U => f U * g U) (wilsonMeasure μ₀ β P))
    (htower : ∫ U, f U ∂(wilsonMeasure μ₀ β P) = ∫ U, g U ∂(wilsonMeasure μ₀ β P))
    (horth : ∫ U, (f U - g U) * g U ∂(wilsonMeasure μ₀ β P) = 0)
    (hEm : 0 ≤ E_micro) (hEM : 0 ≤ E_macro)
    (hmicro : ∫ U, (f U - g U) ^ 2 ∂(wilsonMeasure μ₀ β P) ≤ C_micro * E_micro)
    (hmacro : measureVar (wilsonMeasure μ₀ β P) g ≤ C_macro * E_macro) :
    measureVar (perturbedWilsonMeasure μ₀ β P R) f ≤
      (Real.exp (M - m) * max C_micro C_macro) * (E_micro + E_macro) :=
  poincare_perturbedWilson_of_wilson μ₀ β P hR_meas hR_lo hR_hi hf hf2
    (twoScale_poincare_max μ₀ β P hf hg hf2 hg2 hfg htower horth hEm hEM hmicro hmacro)

end TwoScaleVariance

-- ============================================================================
-- Section 4: Relative Entropy (KL), Holley–Stroock LSI & Two-Scale Entropy
-- ============================================================================

section EntropyAndLSI

/-- Relative-entropy integrand kernel `Φ(x, c) = x * log(x / c) - x + c`. -/
noncomputable def entropyKernel (x c : ℝ) : ℝ :=
  x * Real.log (x / c) - x + c

/-- Nonnegativity of the relative-entropy kernel: `0 ≤ x log(x/c) - x + c`
    for all `x ≥ 0` and `c > 0`. -/
theorem entropyKernel_nonneg {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    0 ≤ entropyKernel x c := by
  unfold entropyKernel
  rcases hx.eq_or_lt with rfl | hxpos
  · simp [hc.le]
  · have hratio_pos : 0 < c / x := div_pos hc hxpos
    have hlog : Real.log (c / x) ≤ c / x - 1 := Real.log_le_sub_one_of_pos hratio_pos
    have hlog_neg : Real.log (c / x) = -Real.log (x / c) := by
      rw [Real.log_div hc.ne' hxpos.ne', Real.log_div hxpos.ne' hc.ne']
      ring
    rw [hlog_neg] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hxpos.le
    have hcancel : x * (c / x - 1) = c - x := by
      field_simp [hxpos.ne']
    rw [hcancel] at hmul
    linarith

lemma entropyKernel_self {c : ℝ} (hc : 0 < c) : entropyKernel c c = 0 := by
  unfold entropyKernel
  rw [div_self hc.ne', Real.log_one, mul_zero, zero_sub, neg_add_cancel]

lemma entropyKernel_eq_sub {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    entropyKernel x c = x * Real.log x - x * Real.log c - x + c := by
  unfold entropyKernel
  rcases hx.eq_or_lt with rfl | hxpos
  · simp
  · rw [Real.log_div hxpos.ne' hc.ne']
    ring

/-- Relative-entropy (KL / Phi-entropy) functional on a probability measure `μ`:
    `Ent_μ(f) = ∫ f log f dμ - (∫ f dμ) log (∫ f dμ)`. -/
noncomputable def measureEnt {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : ℝ :=
  ∫ x, f x * Real.log (f x) ∂μ - (∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ)

/-- **Exact Variational Decomposition of Relative Entropy (Rothaus / Holley–Stroock):**
    For any probability measure `μ`, `f ≥ 0` with `f` and `f log f` integrable, and `c > 0`:
    `∫ (f log(f/c) - f + c) dμ = Ent_μ(f) + (A log(A/c) - A + c)` where `A = ∫ f dμ`. -/
theorem integral_entropyKernel_eq_measureEnt_add {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf : Integrable f μ)
    (hflog : Integrable (fun x => f x * Real.log (f x)) μ)
    {c : ℝ} (hc : 0 < c) :
    ∫ x, entropyKernel (f x) c ∂μ =
      measureEnt μ f + entropyKernel (∫ x, f x ∂μ) c := by
  have hA_nonneg : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf_nonneg
  have hrew : (fun x => entropyKernel (f x) c) =
      fun x => f x * Real.log (f x) - f x * Real.log c - f x + c := by
    funext x
    exact entropyKernel_eq_sub (hf_nonneg x) hc
  rw [hrew]
  have h1 : Integrable (fun x => f x * Real.log c) μ := hf.mul_const (Real.log c)
  have h2 : Integrable (fun x => f x * Real.log (f x) - f x * Real.log c) μ := hflog.sub h1
  have h3 : Integrable (fun x => f x * Real.log (f x) - f x * Real.log c - f x) μ := h2.sub hf
  rw [integral_add h3 (integrable_const c), integral_sub h2 hf, integral_sub hflog h1,
    integral_mul_const, integral_const, probReal_univ, one_smul]
  unfold measureEnt
  rw [entropyKernel_eq_sub hA_nonneg hc]
  ring

/-- **Variational Upper Bound for Relative Entropy:**
    For every `c > 0`, `Ent_μ(f) ≤ ∫ (f log(f/c) - f + c) dμ`. -/
theorem measureEnt_le_integral_entropyKernel {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf : Integrable f μ)
    (hflog : Integrable (fun x => f x * Real.log (f x)) μ)
    {c : ℝ} (hc : 0 < c) :
    measureEnt μ f ≤ ∫ x, entropyKernel (f x) c ∂μ := by
  rw [integral_entropyKernel_eq_measureEnt_add μ hf_nonneg hf hflog hc]
  have hA_nonneg : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf_nonneg
  linarith [entropyKernel_nonneg hA_nonneg hc]

/-- **Variational Attainment at the Mean:**
    Whenever `0 < ∫ f dμ`, `Ent_μ(f) = ∫ (f log(f / ∫ f) - f + ∫ f) dμ`. -/
theorem measureEnt_eq_integral_entropyKernel_mean {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf : Integrable f μ)
    (hflog : Integrable (fun x => f x * Real.log (f x)) μ)
    (hmean_pos : 0 < ∫ x, f x ∂μ) :
    measureEnt μ f = ∫ x, entropyKernel (f x) (∫ y, f y ∂μ) ∂μ := by
  rw [integral_entropyKernel_eq_measureEnt_add μ hf_nonneg hf hflog hmean_pos,
    entropyKernel_self hmean_pos, add_zero]

/-- Nonnegativity of `measureEnt` (Jensen's inequality for `x ↦ x log x`):
    `0 ≤ Ent_μ(f)` for every `f ≥ 0` with `f` and `f log f` integrable. -/
theorem measureEnt_nonneg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf : Integrable f μ)
    (hflog : Integrable (fun x => f x * Real.log (f x)) μ) :
    0 ≤ measureEnt μ f := by
  have hA_nonneg : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf_nonneg
  rcases hA_nonneg.eq_or_lt with hA0 | hApos
  · have hae : f =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hf_nonneg hf).mp hA0.symm
    have hlog0 : ∫ x, f x * Real.log (f x) ∂μ = 0 := by
      have hae_log : (fun x => f x * Real.log (f x)) =ᵐ[μ] fun _ => 0 := by
        filter_upwards [hae] with x hx
        simp [hx]
      rw [integral_congr_ae hae_log, integral_zero]
    unfold measureEnt
    rw [hlog0, ← hA0, zero_mul, sub_zero]
  · rw [measureEnt_eq_integral_entropyKernel_mean μ hf_nonneg hf hflog hApos]
    exact integral_nonneg fun x => entropyKernel_nonneg (hf_nonneg x) hApos

variable {V L : Type*} {src dst : L → V}

/-- **Exact Holley–Stroock Relative-Entropy Transfer on the Physical `SU(2)` Wilson Measure:**
    For any nonnegative `f` with `f` and `f log f` integrable under `wilsonMeasure`,
    `Ent_{μ_{β,P,R}}(f) ≤ exp(M - m) * Ent_{μ_{β,P}}(f)`. -/
theorem measureEnt_perturbedWilson_le (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    {f : (L → SU2) → ℝ}
    (hf_nonneg : ∀ U, 0 ≤ f U)
    (hf : Integrable f (wilsonMeasure μ₀ β P))
    (hflog : Integrable (fun U => f U * Real.log (f U)) (wilsonMeasure μ₀ β P)) :
    measureEnt (perturbedWilsonMeasure μ₀ β P R) f ≤
      Real.exp (M - m) * measureEnt (wilsonMeasure μ₀ β P) f := by
  haveI : IsProbabilityMeasure (wilsonMeasure μ₀ β P) :=
    isProbabilityMeasure_wilsonMeasure μ₀ β P
  haveI : IsProbabilityMeasure (perturbedWilsonMeasure μ₀ β P R) :=
    isProbabilityMeasure_perturbedWilsonMeasure μ₀ β P hR_meas hR_lo hR_hi
  have hf_p := integrable_perturbedWilson_of_wilson μ₀ β P hR_meas hR_lo hR_hi hf
  have hflog_p := integrable_perturbedWilson_of_wilson μ₀ β P hR_meas hR_lo hR_hi hflog
  have hA_nonneg : 0 ≤ ∫ U, f U ∂(wilsonMeasure μ₀ β P) := integral_nonneg hf_nonneg
  rcases hA_nonneg.eq_or_lt with hA0 | hApos
  · have hAp_le : ∫ U, f U ∂(perturbedWilsonMeasure μ₀ β P R) ≤ 0 := by
      calc
        ∫ U, f U ∂(perturbedWilsonMeasure μ₀ β P R)
          ≤ Real.exp (M - m) * ∫ U, f U ∂(wilsonMeasure μ₀ β P) :=
            integral_perturbedWilson_le_exp_osc_mul μ₀ β P hR_meas hR_lo hR_hi hf_nonneg hf
        _ = 0 := by rw [← hA0, mul_zero]
    have hAp0 : ∫ U, f U ∂(perturbedWilsonMeasure μ₀ β P R) = 0 :=
      le_antisymm hAp_le (integral_nonneg hf_nonneg)
    have hae_p : f =ᵐ[perturbedWilsonMeasure μ₀ β P R] 0 :=
      (integral_eq_zero_iff_of_nonneg hf_nonneg hf_p).mp hAp0
    have hlogp0 : ∫ U, f U * Real.log (f U) ∂(perturbedWilsonMeasure μ₀ β P R) = 0 := by
      have hae_log : (fun U => f U * Real.log (f U)) =ᵐ[perturbedWilsonMeasure μ₀ β P R] fun _ => 0 := by
        filter_upwards [hae_p] with U hU
        simp [hU]
      rw [integral_congr_ae hae_log, integral_zero]
    have hent_p0 : measureEnt (perturbedWilsonMeasure μ₀ β P R) f = 0 := by
      unfold measureEnt
      rw [hlogp0, hAp0, zero_mul, sub_zero]
    rw [hent_p0]
    exact mul_nonneg (Real.exp_pos _).le (measureEnt_nonneg _ hf_nonneg hf hflog)
  · let c := ∫ U, f U ∂(wilsonMeasure μ₀ β P)
    have hkern_int : Integrable (fun U => entropyKernel (f U) c) (wilsonMeasure μ₀ β P) := by
      have hrew : (fun U => entropyKernel (f U) c) =
          fun U => f U * Real.log (f U) - f U * Real.log c - f U + c := by
        funext U; exact entropyKernel_eq_sub (hf_nonneg U) hApos
      rw [hrew]
      exact ((hflog.sub (hf.mul_const (Real.log c))).sub hf).add (integrable_const c)
    calc
      measureEnt (perturbedWilsonMeasure μ₀ β P R) f
        ≤ ∫ U, entropyKernel (f U) c ∂(perturbedWilsonMeasure μ₀ β P R) :=
          measureEnt_le_integral_entropyKernel _ hf_nonneg hf_p hflog_p hApos
      _ ≤ Real.exp (M - m) * ∫ U, entropyKernel (f U) c ∂(wilsonMeasure μ₀ β P) :=
          integral_perturbedWilson_le_exp_osc_mul μ₀ β P hR_meas hR_lo hR_hi
            (fun U => entropyKernel_nonneg (hf_nonneg U) hApos) hkern_int
      _ = Real.exp (M - m) * measureEnt (wilsonMeasure μ₀ β P) f := by
          rw [measureEnt_eq_integral_entropyKernel_mean _ hf_nonneg hf hflog hApos]

/-- **Converse Holley–Stroock Relative-Entropy Transfer on `wilsonMeasure`:**
    `Ent_{μ_{β,P}}(f) ≤ exp(M - m) * Ent_{μ_{β,P,R}}(f)`. -/
theorem measureEnt_wilson_le_perturbed (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    {f : (L → SU2) → ℝ}
    (hf_nonneg : ∀ U, 0 ≤ f U)
    (hf : Integrable f (wilsonMeasure μ₀ β P))
    (hflog : Integrable (fun U => f U * Real.log (f U)) (wilsonMeasure μ₀ β P)) :
    measureEnt (wilsonMeasure μ₀ β P) f ≤
      Real.exp (M - m) * measureEnt (perturbedWilsonMeasure μ₀ β P R) f := by
  haveI : IsProbabilityMeasure (wilsonMeasure μ₀ β P) :=
    isProbabilityMeasure_wilsonMeasure μ₀ β P
  haveI : IsProbabilityMeasure (perturbedWilsonMeasure μ₀ β P R) :=
    isProbabilityMeasure_perturbedWilsonMeasure μ₀ β P hR_meas hR_lo hR_hi
  have hf_p := integrable_perturbedWilson_of_wilson μ₀ β P hR_meas hR_lo hR_hi hf
  have hflog_p := integrable_perturbedWilson_of_wilson μ₀ β P hR_meas hR_lo hR_hi hflog
  have hAp_nonneg : 0 ≤ ∫ U, f U ∂(perturbedWilsonMeasure μ₀ β P R) :=
    integral_nonneg hf_nonneg
  rcases hAp_nonneg.eq_or_lt with hAp0 | hAppos
  · have hA_le : ∫ U, f U ∂(wilsonMeasure μ₀ β P) ≤ 0 := by
      calc
        ∫ U, f U ∂(wilsonMeasure μ₀ β P)
          ≤ Real.exp (M - m) * ∫ U, f U ∂(perturbedWilsonMeasure μ₀ β P R) :=
            integral_wilson_le_exp_osc_mul_perturbed μ₀ β P hR_meas hR_lo hR_hi hf_nonneg hf
        _ = 0 := by rw [← hAp0, mul_zero]
    have hA0 : ∫ U, f U ∂(wilsonMeasure μ₀ β P) = 0 :=
      le_antisymm hA_le (integral_nonneg hf_nonneg)
    have hae : f =ᵐ[wilsonMeasure μ₀ β P] 0 :=
      (integral_eq_zero_iff_of_nonneg hf_nonneg hf).mp hA0
    have hlog0 : ∫ U, f U * Real.log (f U) ∂(wilsonMeasure μ₀ β P) = 0 := by
      have hae_log : (fun U => f U * Real.log (f U)) =ᵐ[wilsonMeasure μ₀ β P] fun _ => 0 := by
        filter_upwards [hae] with U hU
        simp [hU]
      rw [integral_congr_ae hae_log, integral_zero]
    have hent0 : measureEnt (wilsonMeasure μ₀ β P) f = 0 := by
      unfold measureEnt
      rw [hlog0, hA0, zero_mul, sub_zero]
    rw [hent0]
    exact mul_nonneg (Real.exp_pos _).le (measureEnt_nonneg _ hf_nonneg hf_p hflog_p)
  · let c := ∫ U, f U ∂(perturbedWilsonMeasure μ₀ β P R)
    have hkern_int : Integrable (fun U => entropyKernel (f U) c) (wilsonMeasure μ₀ β P) := by
      have hrew : (fun U => entropyKernel (f U) c) =
          fun U => f U * Real.log (f U) - f U * Real.log c - f U + c := by
        funext U; exact entropyKernel_eq_sub (hf_nonneg U) hAppos
      rw [hrew]
      exact ((hflog.sub (hf.mul_const (Real.log c))).sub hf).add (integrable_const c)
    calc
      measureEnt (wilsonMeasure μ₀ β P) f
        ≤ ∫ U, entropyKernel (f U) c ∂(wilsonMeasure μ₀ β P) :=
          measureEnt_le_integral_entropyKernel _ hf_nonneg hf hflog hAppos
      _ ≤ Real.exp (M - m) * ∫ U, entropyKernel (f U) c ∂(perturbedWilsonMeasure μ₀ β P R) :=
          integral_wilson_le_exp_osc_mul_perturbed μ₀ β P hR_meas hR_lo hR_hi
            (fun U => entropyKernel_nonneg (hf_nonneg U) hAppos) hkern_int
      _ = Real.exp (M - m) * measureEnt (perturbedWilsonMeasure μ₀ β P R) f := by
          rw [measureEnt_eq_integral_entropyKernel_mean _ hf_nonneg hf_p hflog_p hAppos]

/-- **Exact Holley–Stroock Log-Sobolev Inequality Perturbation on `wilsonMeasure`:**
    If `Ent_{μ_{β,P}}(f) ≤ C_LSI * E`, then `Ent_{μ_{β,P,R}}(f) ≤ exp(M - m) * C_LSI * E`. -/
theorem lsi_perturbedWilson_of_wilson (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M C_LSI E : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    {f : (L → SU2) → ℝ}
    (hf_nonneg : ∀ U, 0 ≤ f U)
    (hf : Integrable f (wilsonMeasure μ₀ β P))
    (hflog : Integrable (fun U => f U * Real.log (f U)) (wilsonMeasure μ₀ β P))
    (hLSI : measureEnt (wilsonMeasure μ₀ β P) f ≤ C_LSI * E) :
    measureEnt (perturbedWilsonMeasure μ₀ β P R) f ≤ (Real.exp (M - m) * C_LSI) * E := by
  calc
    measureEnt (perturbedWilsonMeasure μ₀ β P R) f
      ≤ Real.exp (M - m) * measureEnt (wilsonMeasure μ₀ β P) f :=
        measureEnt_perturbedWilson_le μ₀ β P hR_meas hR_lo hR_hi hf_nonneg hf hflog
    _ ≤ Real.exp (M - m) * (C_LSI * E) :=
        mul_le_mul_of_nonneg_left hLSI (Real.exp_pos _).le
    _ = (Real.exp (M - m) * C_LSI) * E := by ring

/-- **Exact Holley–Stroock LSI Perturbation on `wilsonMeasure` (Carré du Champ Form):**
    If `Ent_{μ_{β,P}}(f) ≤ C_LSI * ∫ Γ(U) dμ_{β,P}` with `Γ ≥ 0` and `C_LSI ≥ 0`, then
    `Ent_{μ_{β,P,R}}(f) ≤ exp(2 * (M - m)) * C_LSI * ∫ Γ(U) dμ_{β,P,R}`. -/
theorem lsi_perturbedWilson_of_wilson_carreDuChamp
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M C_LSI : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    {f Γ : (L → SU2) → ℝ}
    (hf_nonneg : ∀ U, 0 ≤ f U)
    (hf : Integrable f (wilsonMeasure μ₀ β P))
    (hflog : Integrable (fun U => f U * Real.log (f U)) (wilsonMeasure μ₀ β P))
    (hΓ_nonneg : ∀ U, 0 ≤ Γ U) (hΓ_int : Integrable Γ (wilsonMeasure μ₀ β P))
    (hC_nonneg : 0 ≤ C_LSI)
    (hLSI : measureEnt (wilsonMeasure μ₀ β P) f ≤ C_LSI * ∫ U, Γ U ∂(wilsonMeasure μ₀ β P)) :
    measureEnt (perturbedWilsonMeasure μ₀ β P R) f ≤
      (Real.exp (2 * (M - m)) * C_LSI) * ∫ U, Γ U ∂(perturbedWilsonMeasure μ₀ β P R) := by
  have hΓ_cmp := integral_wilson_le_exp_osc_mul_perturbed μ₀ β P hR_meas hR_lo hR_hi
    hΓ_nonneg hΓ_int
  calc
    measureEnt (perturbedWilsonMeasure μ₀ β P R) f
      ≤ Real.exp (M - m) * measureEnt (wilsonMeasure μ₀ β P) f :=
        measureEnt_perturbedWilson_le μ₀ β P hR_meas hR_lo hR_hi hf_nonneg hf hflog
    _ ≤ Real.exp (M - m) * (C_LSI * ∫ U, Γ U ∂(wilsonMeasure μ₀ β P)) :=
        mul_le_mul_of_nonneg_left hLSI (Real.exp_pos _).le
    _ ≤ Real.exp (M - m) * (C_LSI * (Real.exp (M - m) *
          ∫ U, Γ U ∂(perturbedWilsonMeasure μ₀ β P R))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΓ_cmp hC_nonneg) (Real.exp_pos _).le
    _ = (Real.exp (2 * (M - m)) * C_LSI) * ∫ U, Γ U ∂(perturbedWilsonMeasure μ₀ β P R) := by
        have hexp2 : Real.exp (M - m) * Real.exp (M - m) = Real.exp (2 * (M - m)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          Real.exp (M - m) * (C_LSI * (Real.exp (M - m) *
              ∫ U, Γ U ∂(perturbedWilsonMeasure μ₀ β P R)))
            = (Real.exp (M - m) * Real.exp (M - m)) * C_LSI *
                ∫ U, Γ U ∂(perturbedWilsonMeasure μ₀ β P R) := by ring
          _ = (Real.exp (2 * (M - m)) * C_LSI) *
                ∫ U, Γ U ∂(perturbedWilsonMeasure μ₀ β P R) := by rw [hexp2]

/-- **Exact Two-Scale Entropy Disintegration Identity (Piazza–Shen Chain Rule):**
    For any probability measure `μ`, `f ≥ 0`, strictly positive coarse-grained
    observable `g > 0` satisfying `∫ f ∂μ = ∫ g ∂μ` and `∫ (f - g) * log g ∂μ = 0`:
    `Ent_μ(f) = ∫ (f log(f/g) - f + g) ∂μ + Ent_μ(g)`. -/
theorem measureEnt_twoScale_disintegration {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f g : α → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hg_pos : ∀ x, 0 < g x)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hflog : Integrable (fun x => f x * Real.log (f x)) μ)
    (hglog : Integrable (fun x => g x * Real.log (g x)) μ)
    (hflogg : Integrable (fun x => f x * Real.log (g x)) μ)
    (htower : ∫ x, f x ∂μ = ∫ x, g x ∂μ)
    (horth_log : ∫ x, (f x - g x) * Real.log (g x) ∂μ = 0) :
    measureEnt μ f = ∫ x, entropyKernel (f x) (g x) ∂μ + measureEnt μ g := by
  have hrew : (fun x => entropyKernel (f x) (g x)) =
      fun x => f x * Real.log (f x) - f x * Real.log (g x) - f x + g x := by
    funext x
    exact entropyKernel_eq_sub (hf_nonneg x) (hg_pos x)
  have hsub_log : ∫ x, f x * Real.log (g x) ∂μ = ∫ x, g x * Real.log (g x) ∂μ := by
    have hdiff : (fun x => (f x - g x) * Real.log (g x)) =
        fun x => f x * Real.log (g x) - g x * Real.log (g x) := by
      funext x; ring
    rw [hdiff, integral_sub hflogg hglog] at horth_log
    linarith
  have h1 : Integrable (fun x => f x * Real.log (f x) - f x * Real.log (g x)) μ :=
    hflog.sub hflogg
  have h2 : Integrable (fun x => f x * Real.log (f x) - f x * Real.log (g x) - f x) μ :=
    h1.sub hf
  rw [hrew,
    integral_add h2 hg,
    integral_sub h1 hf,
    integral_sub hflog hflogg,
    hsub_log, htower]
  unfold measureEnt
  rw [htower]
  ring

/-- **Exact Two-Scale Log-Sobolev Composition on `wilsonMeasure`:**
    Combines a micro-scale relative-entropy bound and a macro-scale entropy bound
    into a global Wilson LSI with constant `max C_micro C_macro`. -/
theorem twoScale_lsi_wilson (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {f g : (L → SU2) → ℝ}
    {C_micro C_macro E_micro E_macro : ℝ}
    (hf_nonneg : ∀ U, 0 ≤ f U) (hg_pos : ∀ U, 0 < g U)
    (hf : Integrable f (wilsonMeasure μ₀ β P))
    (hg : Integrable g (wilsonMeasure μ₀ β P))
    (hflog : Integrable (fun U => f U * Real.log (f U)) (wilsonMeasure μ₀ β P))
    (hglog : Integrable (fun U => g U * Real.log (g U)) (wilsonMeasure μ₀ β P))
    (hflogg : Integrable (fun U => f U * Real.log (g U)) (wilsonMeasure μ₀ β P))
    (htower : ∫ U, f U ∂(wilsonMeasure μ₀ β P) = ∫ U, g U ∂(wilsonMeasure μ₀ β P))
    (horth_log : ∫ U, (f U - g U) * Real.log (g U) ∂(wilsonMeasure μ₀ β P) = 0)
    (hEm : 0 ≤ E_micro) (hEM : 0 ≤ E_macro)
    (hmicro : ∫ U, entropyKernel (f U) (g U) ∂(wilsonMeasure μ₀ β P) ≤ C_micro * E_micro)
    (hmacro : measureEnt (wilsonMeasure μ₀ β P) g ≤ C_macro * E_macro) :
    measureEnt (wilsonMeasure μ₀ β P) f ≤ max C_micro C_macro * (E_micro + E_macro) := by
  rw [measureEnt_twoScale_disintegration _ hf_nonneg hg_pos hf hg hflog hglog hflogg htower horth_log]
  calc
    ∫ U, entropyKernel (f U) (g U) ∂(wilsonMeasure μ₀ β P) + measureEnt (wilsonMeasure μ₀ β P) g
      ≤ C_micro * E_micro + C_macro * E_macro := add_le_add hmicro hmacro
    _ ≤ max C_micro C_macro * E_micro + max C_micro C_macro * E_macro :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hEm)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hEM)
    _ = max C_micro C_macro * (E_micro + E_macro) := by ring

/-- **Combined Two-Scale + Holley–Stroock LSI on `perturbedWilsonMeasure`:**
    Transfers a two-scale LSI on `wilsonMeasure μ₀ β P` to `perturbedWilsonMeasure μ₀ β P R`
    with factor `exp(M - m)`. -/
theorem twoScale_lsi_perturbedWilson (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    {f g : (L → SU2) → ℝ} {C_micro C_macro E_micro E_macro : ℝ}
    (hf_nonneg : ∀ U, 0 ≤ f U) (hg_pos : ∀ U, 0 < g U)
    (hf : Integrable f (wilsonMeasure μ₀ β P))
    (hg : Integrable g (wilsonMeasure μ₀ β P))
    (hflog : Integrable (fun U => f U * Real.log (f U)) (wilsonMeasure μ₀ β P))
    (hglog : Integrable (fun U => g U * Real.log (g U)) (wilsonMeasure μ₀ β P))
    (hflogg : Integrable (fun U => f U * Real.log (g U)) (wilsonMeasure μ₀ β P))
    (htower : ∫ U, f U ∂(wilsonMeasure μ₀ β P) = ∫ U, g U ∂(wilsonMeasure μ₀ β P))
    (horth_log : ∫ U, (f U - g U) * Real.log (g U) ∂(wilsonMeasure μ₀ β P) = 0)
    (hEm : 0 ≤ E_micro) (hEM : 0 ≤ E_macro)
    (hmicro : ∫ U, entropyKernel (f U) (g U) ∂(wilsonMeasure μ₀ β P) ≤ C_micro * E_micro)
    (hmacro : measureEnt (wilsonMeasure μ₀ β P) g ≤ C_macro * E_macro) :
    measureEnt (perturbedWilsonMeasure μ₀ β P R) f ≤
      (Real.exp (M - m) * max C_micro C_macro) * (E_micro + E_macro) :=
  lsi_perturbedWilson_of_wilson μ₀ β P hR_meas hR_lo hR_hi hf_nonneg hf hflog
    (twoScale_lsi_wilson μ₀ β P hf_nonneg hg_pos hf hg hflog hglog hflogg htower horth_log
      hEm hEM hmicro hmacro)

end EntropyAndLSI

-- ============================================================================
-- Section 5: Gauge-Invariant Connected Covariance Bounds on `wilsonMeasure`
-- ============================================================================

section GaugeInvariantCovariance

variable {V L : Type*} {src dst : L → V}

/-- Local `SU(2)` gauge invariance of a real lattice observable `F : (L → SU2) → ℝ`. -/
def IsGaugeInvariant (src dst : L → V) (F : (L → SU2) → ℝ) : Prop :=
  ∀ (g : V → SU2) (U : L → SU2), F (gaugeTransform src dst g U) = F U

/-- The physical Wilson action `wilsonAction P` is locally gauge invariant. -/
theorem isGaugeInvariant_wilsonAction (P : Finset (Plaq src dst)) :
    IsGaugeInvariant src dst (wilsonAction P) :=
  fun g U => wilsonAction_gaugeTransform g P U

/-- Every plaquette half-trace `(1/2) Re Tr(U_p)` is locally gauge invariant. -/
theorem isGaugeInvariant_plaqHalfTr (p : Plaq src dst) :
    IsGaugeInvariant src dst (fun U => SU2.halfTr (plaqHolonomy U p)) :=
  fun g U => halfTr_plaqHolonomy_gaugeTransform g U p

/-- Connected covariance `Cov_μ(F, G) = ∫ (F - ∫ F dμ)(G - ∫ G dμ) dμ`. -/
noncomputable def measureCov {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F G : α → ℝ) : ℝ :=
  ∫ x, (F x - ∫ y, F y ∂μ) * (G x - ∫ y, G y ∂μ) ∂μ

/-- **Exact Cauchy–Schwarz Inequality for Connected Covariance (Squared Form):**
    `(Cov_μ(F, G))² ≤ Var_μ(F) * Var_μ(G)` on any probability measure `μ`. -/
theorem sq_measureCov_le_mul_measureVar {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {F G : α → ℝ}
    (hF : Integrable F μ) (hG : Integrable G μ)
    (hF2 : Integrable (fun x => F x ^ 2) μ)
    (hG2 : Integrable (fun x => G x ^ 2) μ)
    (hFG : Integrable (fun x => F x * G x) μ) :
    (measureCov μ F G) ^ 2 ≤ measureVar μ F * measureVar μ G := by
  let mF := ∫ x, F x ∂μ
  let mG := ∫ x, G x ∂μ
  let f := fun x => F x - mF
  let g := fun x => G x - mG
  have hf2 : Integrable (fun x => f x ^ 2) μ := by
    have hrew : (fun x => f x ^ 2) = fun x => F x ^ 2 - 2 * mF * F x + mF ^ 2 := by
      funext x; dsimp only [f]; ring
    rw [hrew]
    exact (hF2.sub (hF.const_mul (2 * mF))).add (integrable_const (mF ^ 2))
  have hg2 : Integrable (fun x => g x ^ 2) μ := by
    have hrew : (fun x => g x ^ 2) = fun x => G x ^ 2 - 2 * mG * G x + mG ^ 2 := by
      funext x; dsimp only [g]; ring
    rw [hrew]
    exact (hG2.sub (hG.const_mul (2 * mG))).add (integrable_const (mG ^ 2))
  have hfg : Integrable (fun x => f x * g x) μ := by
    have hrew : (fun x => f x * g x) = fun x => F x * G x - mG * F x - mF * G x + mF * mG := by
      funext x; dsimp only [f, g]; ring
    rw [hrew]
    exact ((hFG.sub (hF.const_mul mG)).sub (hG.const_mul mF)).add (integrable_const (mF * mG))
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * measureVar μ F - 2 * t * measureCov μ F G + measureVar μ G := by
    intro t
    have h0 : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x => (t * f x - g x) ^ 2) =
        fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x) + g x ^ 2 := by
      funext x; ring
    have ht1 : Integrable (fun x => t ^ 2 * f x ^ 2) μ := hf2.const_mul (t ^ 2)
    have ht2 : Integrable (fun x => 2 * t * (f x * g x)) μ := hfg.const_mul (2 * t)
    have ht12 : Integrable (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) μ := ht1.sub ht2
    rw [hexp, integral_add ht12 hg2, integral_sub ht1 ht2,
      integral_const_mul, integral_const_mul] at h0
    exact h0
  have hvF := measureVar_nonneg μ F
  rcases hvF.eq_or_lt with hF0 | hFpos
  · have hcov0 : measureCov μ F G = 0 := by
      by_contra hne
      have h1 := hquad (measureCov μ F G * (measureVar μ G + 1) / (2 * (measureCov μ F G) ^ 2))
      rw [← hF0, mul_zero, zero_sub] at h1
      have hne2 : (measureCov μ F G) ^ 2 ≠ 0 := pow_ne_zero 2 hne
      have hsimp :
          -(2 * (measureCov μ F G * (measureVar μ G + 1) / (2 * (measureCov μ F G) ^ 2)) *
            measureCov μ F G) + measureVar μ G = -1 := by
        field_simp [hne2]
        ring
      linarith [hsimp]
    rw [hcov0, ← hF0]; norm_num
  · have h1 := hquad (measureCov μ F G / measureVar μ F)
    have hclear := mul_nonneg hFpos.le h1
    have hsimp :
        measureVar μ F *
          ((measureCov μ F G / measureVar μ F) ^ 2 * measureVar μ F -
            2 * (measureCov μ F G / measureVar μ F) * measureCov μ F G + measureVar μ G) =
          measureVar μ F * measureVar μ G - (measureCov μ F G) ^ 2 := by
      field_simp [hFpos.ne']
      ring
    rw [hsimp] at hclear
    linarith

/-- **Exact Cauchy–Schwarz Bound for Connected Covariance:**
    `|Cov_μ(F, G)| ≤ √(Var_μ(F) * Var_μ(G))`. -/
theorem abs_measureCov_le_sqrt_measureVar {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {F G : α → ℝ}
    (hF : Integrable F μ) (hG : Integrable G μ)
    (hF2 : Integrable (fun x => F x ^ 2) μ)
    (hG2 : Integrable (fun x => G x ^ 2) μ)
    (hFG : Integrable (fun x => F x * G x) μ) :
    |measureCov μ F G| ≤ Real.sqrt (measureVar μ F * measureVar μ G) := by
  have hsq := sq_measureCov_le_mul_measureVar μ hF hG hF2 hG2 hFG
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- **Gauge-Invariant Connected Covariance Bound on `wilsonMeasure`:**
    For gauge-invariant `F, G`, `|Cov_{μ_{β,P}}(F, G)| ≤ √(Var_{μ_{β,P}}(F) * Var_{μ_{β,P}}(G))`. -/
theorem abs_cov_wilson_le_sqrt_var (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {F G : (L → SU2) → ℝ}
    (_hF_inv : IsGaugeInvariant src dst F) (_hG_inv : IsGaugeInvariant src dst G)
    (hF : Integrable F (wilsonMeasure μ₀ β P))
    (hG : Integrable G (wilsonMeasure μ₀ β P))
    (hF2 : Integrable (fun U => F U ^ 2) (wilsonMeasure μ₀ β P))
    (hG2 : Integrable (fun U => G U ^ 2) (wilsonMeasure μ₀ β P))
    (hFG : Integrable (fun U => F U * G U) (wilsonMeasure μ₀ β P)) :
    |measureCov (wilsonMeasure μ₀ β P) F G| ≤
      Real.sqrt (measureVar (wilsonMeasure μ₀ β P) F * measureVar (wilsonMeasure μ₀ β P) G) := by
  haveI : IsProbabilityMeasure (wilsonMeasure μ₀ β P) :=
    isProbabilityMeasure_wilsonMeasure μ₀ β P
  exact abs_measureCov_le_sqrt_measureVar _ hF hG hF2 hG2 hFG

/-- **Perturbed-Wilson Gauge-Invariant Connected Covariance Transfer:**
    For gauge-invariant `F, G` and bounded perturbation `R` with oscillation `M - m`,
    `|Cov_{μ_{β,P,R}}(F, G)| ≤ exp(M - m) * √(Var_{μ_{β,P}}(F) * Var_{μ_{β,P}}(G))`. -/
theorem abs_cov_perturbedWilson_le_exp_osc_sqrt_wilsonVar
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    {F G : (L → SU2) → ℝ}
    (_hF_inv : IsGaugeInvariant src dst F) (_hG_inv : IsGaugeInvariant src dst G)
    (hF : Integrable F (wilsonMeasure μ₀ β P))
    (hG : Integrable G (wilsonMeasure μ₀ β P))
    (hF2 : Integrable (fun U => F U ^ 2) (wilsonMeasure μ₀ β P))
    (hG2 : Integrable (fun U => G U ^ 2) (wilsonMeasure μ₀ β P))
    (hFG : Integrable (fun U => F U * G U) (wilsonMeasure μ₀ β P)) :
    |measureCov (perturbedWilsonMeasure μ₀ β P R) F G| ≤
      Real.exp (M - m) *
        Real.sqrt (measureVar (wilsonMeasure μ₀ β P) F * measureVar (wilsonMeasure μ₀ β P) G) := by
  haveI : IsProbabilityMeasure (perturbedWilsonMeasure μ₀ β P R) :=
    isProbabilityMeasure_perturbedWilsonMeasure μ₀ β P hR_meas hR_lo hR_hi
  have hF_p := integrable_perturbedWilson_of_wilson μ₀ β P hR_meas hR_lo hR_hi hF
  have hG_p := integrable_perturbedWilson_of_wilson μ₀ β P hR_meas hR_lo hR_hi hG
  have hF2_p := integrable_perturbedWilson_of_wilson μ₀ β P hR_meas hR_lo hR_hi hF2
  have hG2_p := integrable_perturbedWilson_of_wilson μ₀ β P hR_meas hR_lo hR_hi hG2
  have hFG_p := integrable_perturbedWilson_of_wilson μ₀ β P hR_meas hR_lo hR_hi hFG
  have hvarF := measureVar_perturbedWilson_le μ₀ β P hR_meas hR_lo hR_hi hF hF2
  have hvarG := measureVar_perturbedWilson_le μ₀ β P hR_meas hR_lo hR_hi hG hG2
  calc
    |measureCov (perturbedWilsonMeasure μ₀ β P R) F G|
      ≤ Real.sqrt (measureVar (perturbedWilsonMeasure μ₀ β P R) F *
          measureVar (perturbedWilsonMeasure μ₀ β P R) G) :=
        abs_measureCov_le_sqrt_measureVar _ hF_p hG_p hF2_p hG2_p hFG_p
    _ ≤ Real.sqrt ((Real.exp (M - m) * measureVar (wilsonMeasure μ₀ β P) F) *
          (Real.exp (M - m) * measureVar (wilsonMeasure μ₀ β P) G)) :=
        Real.sqrt_le_sqrt (mul_le_mul hvarF hvarG (measureVar_nonneg _ G)
          (mul_nonneg (Real.exp_pos _).le (measureVar_nonneg _ F)))
    _ = Real.sqrt (Real.exp (M - m) ^ 2 *
          (measureVar (wilsonMeasure μ₀ β P) F * measureVar (wilsonMeasure μ₀ β P) G)) := by
        congr 1; ring
    _ = Real.exp (M - m) *
          Real.sqrt (measureVar (wilsonMeasure μ₀ β P) F * measureVar (wilsonMeasure μ₀ β P) G) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

/-- **Perturbed-Wilson Connected Covariance Bound from the Physical Wilson Poincaré Constant:**
    If `wilsonMeasure μ₀ β P` satisfies a Poincaré inequality with constant `C_P ≥ 0`, then
    for gauge-invariant `F, G`,
    `|Cov_{μ_{β,P,R}}(F, G)| ≤ exp(M - m) * C_P * √(E_F * E_G)`. -/
theorem abs_cov_perturbedWilson_le_poincare
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {R : (L → SU2) → ℝ} {m M C_P E_F E_G : ℝ}
    (hR_meas : Measurable R) (hR_lo : ∀ U, m ≤ R U) (hR_hi : ∀ U, R U ≤ M)
    {F G : (L → SU2) → ℝ}
    (hF_inv : IsGaugeInvariant src dst F) (hG_inv : IsGaugeInvariant src dst G)
    (hF : Integrable F (wilsonMeasure μ₀ β P))
    (hG : Integrable G (wilsonMeasure μ₀ β P))
    (hF2 : Integrable (fun U => F U ^ 2) (wilsonMeasure μ₀ β P))
    (hG2 : Integrable (fun U => G U ^ 2) (wilsonMeasure μ₀ β P))
    (hFG : Integrable (fun U => F U * G U) (wilsonMeasure μ₀ β P))
    (hC_nonneg : 0 ≤ C_P) (hEF : 0 ≤ E_F)
    (hPF : measureVar (wilsonMeasure μ₀ β P) F ≤ C_P * E_F)
    (hPG : measureVar (wilsonMeasure μ₀ β P) G ≤ C_P * E_G) :
    |measureCov (perturbedWilsonMeasure μ₀ β P R) F G| ≤
      Real.exp (M - m) * C_P * Real.sqrt (E_F * E_G) := by
  calc
    |measureCov (perturbedWilsonMeasure μ₀ β P R) F G|
      ≤ Real.exp (M - m) *
          Real.sqrt (measureVar (wilsonMeasure μ₀ β P) F * measureVar (wilsonMeasure μ₀ β P) G) :=
        abs_cov_perturbedWilson_le_exp_osc_sqrt_wilsonVar μ₀ β P hR_meas hR_lo hR_hi
          hF_inv hG_inv hF hG hF2 hG2 hFG
    _ ≤ Real.exp (M - m) * Real.sqrt ((C_P * E_F) * (C_P * E_G)) :=
        mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul hPF hPG (measureVar_nonneg _ G) (mul_nonneg hC_nonneg hEF)))
          (Real.exp_pos _).le
    _ = Real.exp (M - m) * Real.sqrt (C_P ^ 2 * (E_F * E_G)) := by congr 2; ring
    _ = Real.exp (M - m) * C_P * Real.sqrt (E_F * E_G) := by
        rw [Real.sqrt_mul (sq_nonneg C_P), Real.sqrt_sq hC_nonneg, mul_assoc]

end GaugeInvariantCovariance

end MathIR.YM.WilsonTwoScaleDisintegrationLSI

#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.perturbedWilsonZ_pos
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.isProbabilityMeasure_perturbedWilsonMeasure
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.perturbationDensity_bounds
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.perturbedWilsonMeasure_eq_withDensity_wilsonMeasure
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.measureVar_perturbedWilson_le
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.measureVar_wilson_le_perturbed
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.poincare_perturbedWilson_of_wilson
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.poincare_perturbedWilson_of_wilson_carreDuChamp
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.spectralGap_perturbedWilson_Veff
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.measureVar_twoScale_disintegration
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.twoScale_poincare_max
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.twoScale_poincare_volumeUniform_wilson
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.twoScale_poincare_perturbedWilson
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.measureEnt_nonneg
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.measureEnt_perturbedWilson_le
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.measureEnt_wilson_le_perturbed
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.lsi_perturbedWilson_of_wilson
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.lsi_perturbedWilson_of_wilson_carreDuChamp
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.measureEnt_twoScale_disintegration
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.twoScale_lsi_wilson
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.twoScale_lsi_perturbedWilson
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.abs_measureCov_le_sqrt_measureVar
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.abs_cov_wilson_le_sqrt_var
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.abs_cov_perturbedWilson_le_exp_osc_sqrt_wilsonVar
#print axioms MathIR.YM.WilsonTwoScaleDisintegrationLSI.abs_cov_perturbedWilson_le_poincare
