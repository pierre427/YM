/-
  MathIR/YM/SU2TiltedS3AllCouplingSpectralGap.lean
  ------------------------------------------------
  All-Coupling Spectral Gap for the Continuous Tilted `SU(2) ≅ S³` Single-Link
  Wilson Measure `dν_z(x) = Z_z⁻¹ exp(z x) √(1 - x²) dx` on `[-1, 1]` and
  Full 3D Non-Class-Function Poincaré Inequality on `S³ ≅ SU(2)`
  (`leanprover/lean4:v4.32.0`, targeted Mathlib, zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Directive Classification: **Category C / D** (Priority A/B).
  Eliminates the exponential `exp(2 |z|) = exp(12 |β|)` Holley–Stroock blowup
  for the continuous single-link `SU(2)` Wilson marginal across ALL couplings
  `z ∈ ℝ`, proving:
    - Radial spectral gap `λ₁(ν_z) ≥ max(3, 2|z| - 12)` for all `z ∈ ℝ`
      (uniform lower bound `3` for all `z`, and linear growth `2|z| - 12` for
      `|z| ≥ 15/2`, matching the physical large-`z` harmonic-oscillator scaling).
    - Full 3D non-class-function Poincaré constant `C = 1/2` on `S³ ≅ SU(2)`
      uniformly in ALL `z ∈ ℝ` via the Law of Total Variance on `[-1, 1] × S²` (stated on the
      polar product model `(s3TiltedMeasure z).prod μ_S2` with an abstract probability space
      `μ_S2` whose `S²` Poincaré constant `1/2` is a hypothesis `hS2_poincare`).

  Proof Architecture:
  1. **Part A — Exact Chen–Wang / 1D-IBP Weighted Hardy–Poincaré Theorem:**
     For any smooth positive test function `h > 0` on `[-1, 1]`, define the
     drift-flux `F(x) = -((1 - x²) h'(x) + (z(1 - x²) - 3x) h(x))` and flux
     weight `p_z(x) = (1 - x²) w_z(x) = exp(z x)(1 - x²)^(3/2)` vanishing at `±1`.
     - Exact flux derivative: `(p_z h)' = -F w_z` on `(-1, 1)`, hence `∫_{-1}^1 F w_z = 0`.
     - Exact Barta quotient: `F'(x) = -(1 - x²) h''(x) + (5x - z(1 - x²)) h'(x) + (3 + 2zx) h(x)`.
     - If `F' ≥ λ h` on `[-1, 1]` (`λ > 0`), `F` has a unique zero `x₀ ∈ (-1, 1)`.
     - Splitting at `x₀`, applying weighted 1D Cauchy–Schwarz on `[x₀, x]` and `[x, x₀]`,
       and evaluating the weighted integral via **pure 1D Integration by Parts**
       (zero 2D Fubini needed, with zero boundary terms because `p_z(±1) = 0`)
       yields `λ * Var_{ν_z}(f) ≤ E_{ν_z}[(1 - x²) (f'(x))²]` for every `C¹` `f`.
  2. **Part B — Explicit Test Functions `h_{z,b}(x) = exp(-(2/5) z x + b x²)`:**
     - Exact polynomial Barta quotient identity:
       `F'/h = 3 + 10 b x² + (1 - x²)((6/25) z² - 2b - (2/5) b z x - 4 b² x²)`.
     - `b = 0` gives `F'/h = 3 + (6/25) z² (1 - x²) ≥ 3` for ALL `z ∈ ℝ`
       (`su2_tilted_s3_poincare_uniform_three`).
     - `b = z/5 - 3/2 ≥ 0` for `z ≥ 15/2` gives `F'/h ≥ 2z - 12`
       (`su2_tilted_s3_poincare_linear_growth`), extended to `z ≤ -15/2` by
       `x ↦ -x` symmetry (`su2_tilted_s3_poincare_linear_growth_abs`).
     - Combined global theorem `su2_tilted_s3_poincare_all_z`:
       `max 3 (2 * |z| - 12) * Var_{ν_z}(f) ≤ E_{ν_z}[(1 - x²) (f'(x))²]`.
     - Strict dominance over Holley–Stroock (`su2_tilted_s3_beats_holley_stroock`):
       `3 * exp(-2 |z|) < max 3 (2 |z| - 12)` for all `z ≠ 0`.
  3. **Part C — Full 3D Non-Class-Function Poincaré Inequality on `S³ ≅ SU(2)`:**
     - Realizes `ν_z` as a concrete `IsProbabilityMeasure` `s3TiltedMeasure z`.
     - Applies `S3PoincareTensorization.probVariance_prod_eq_add` (Law of Total
       Variance) on `(s3TiltedMeasure z).prod μ_S2` together with the `S²`
       Poincaré constant `1/2` (`λ₁(S²) = 2`), Jensen's inequality on the radial
       derivative, and `1 / max 3 (2|z| - 12) ≤ 1/3 ≤ 1/2` to obtain BOTH the
       anisotropic bound and the uniform-in-`z` full-3D Riemannian `S³` bound
       with constant `C = 1/2` (`su2_tilted_s3_full_nonradial_poincare`).

  `what_it_does_not_establish`:
  - Establishes the single-link tilted `S³ ≅ SU(2)` Poincaré spectral gap
    uniformly in the staple field strength `z ∈ ℝ` (and its full 3D non-radial
    lift on `[-1, 1] × S²` assuming the `S²` slice Poincaré inequality with
    constant `1/2`); does not re-prove the spherical harmonic `λ₁(S²) = 2`
    spectral gap on `S²` from scratch in this module.
  - Does not establish the single-link Logarithmic Sobolev Inequality (LSI)
    constant across all `z`, multi-link Dobrushin contraction at arbitrary
    coupling `β`, or the 4D continuum Yang–Mills mass gap
    (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.CoarseBlockHolleyStroockBridge
import MathIR.YM.S3PoincareTensorizationBridge

set_option maxHeartbeats 600000

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.S3PoincareTensorization

namespace MathIR.YM.SU2TiltedS3AllCouplingSpectralGap

-- ============================================================================
-- Section 1: Tilted S³ Single-Link Measure, Expectation, Variance & Flux Weight
-- ============================================================================

/-- Expectation under the tilted continuous `S³` single-link measure
    `dν_z(x) = Z_z⁻¹ exp(z x) √(1 - x²) dx` on `[-1, 1]`. -/
noncomputable def s3Expect (z : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..1, f x * s3Weight z x) / s3Moment z 0

/-- Variance under the tilted continuous `S³` single-link measure `ν_z`. -/
noncomputable def s3Var (z : ℝ) (f : ℝ → ℝ) : ℝ :=
  s3Expect z (fun x => (f x - s3Expect z f) ^ 2)

/-- Flux weight `p_z(x) = (1 - x²) w_z(x) = exp(z x) (1 - x²) √(1 - x²)`.
    Continuous on `ℝ`, nonnegative on `[-1, 1]`, and vanishing at `x = ±1`. -/
noncomputable def s3FluxWeight (z x : ℝ) : ℝ :=
  (1 - x ^ 2) * s3Weight z x

/-- Concrete `Measure ℝ` realization of the tilted continuous `S³` single-link
    probability measure `dν_z(x) = Z_z⁻¹ exp(z x) √(1 - x²) dx` on `[-1, 1]`. -/
noncomputable def s3TiltedMeasure (z : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (-1 : ℝ) 1)).withDensity
    (fun x => ENNReal.ofReal (s3Weight z x / s3Moment z 0))

lemma s3FluxWeight_continuous (z : ℝ) : Continuous (s3FluxWeight z) := by
  unfold s3FluxWeight
  exact (continuous_const.sub (continuous_pow 2)).mul (s3Weight_continuous z)

lemma s3FluxWeight_at_neg_one (z : ℝ) : s3FluxWeight z (-1) = 0 := by
  simp [s3FluxWeight]

lemma s3FluxWeight_at_one (z : ℝ) : s3FluxWeight z 1 = 0 := by
  simp [s3FluxWeight]

lemma s3TiltedDensity_measurable (z : ℝ) :
    Measurable (fun x => ENNReal.ofReal (s3Weight z x / s3Moment z 0)) :=
  (ENNReal.continuous_ofReal.comp ((s3Weight_continuous z).div_const _)).measurable

/-- `s3TiltedMeasure z` is a probability measure on `ℝ` for every `z : ℝ`. -/
lemma isProbabilityMeasure_s3TiltedMeasure (z : ℝ) :
    IsProbabilityMeasure (s3TiltedMeasure z) := by
  constructor
  unfold s3TiltedMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hZpos : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hcont : Continuous (fun x => s3Weight z x / s3Moment z 0) :=
    (s3Weight_continuous z).div_const _
  have hint : IntegrableOn (fun x => s3Weight z x / s3Moment z 0) (Set.Icc (-1 : ℝ) 1) volume :=
    hcont.continuousOn.integrableOn_Icc
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)]
      (fun x => s3Weight z x / s3Moment z 0) :=
    Filter.Eventually.of_forall fun x => div_nonneg (s3Weight_nonneg z x) hZpos.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_div]
  have hrew : (∫ x in (-1 : ℝ)..1, s3Weight z x) = s3Moment z 0 := by
    simp [s3Moment]
  rw [hrew, div_self (ne_of_gt hZpos), ENNReal.ofReal_one]

/-- `s3TiltedMeasure z` is supported on `[-1, 1]`. -/
lemma s3TiltedMeasure_ae_mem_Icc (z : ℝ) :
    ∀ᵐ x ∂(s3TiltedMeasure z), x ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold s3TiltedMeasure
  exact (ae_withDensity_iff (s3TiltedDensity_measurable z)).mpr (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx _
    exact hx)

/-- `s3TiltedMeasure z` is supported on the open interval `(-1, 1)` (the endpoints
    `±1` have zero measure). -/
lemma s3TiltedMeasure_ae_mem_Ioo (z : ℝ) :
    ∀ᵐ x ∂(s3TiltedMeasure z), x ∈ Set.Ioo (-1 : ℝ) 1 := by
  unfold s3TiltedMeasure
  refine (ae_withDensity_iff (s3TiltedDensity_measurable z)).mpr ?_
  have hIoo : ∀ᵐ x ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)), x ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hdiff : (Set.Icc (-1 : ℝ) 1) \ Set.Ioo (-1 : ℝ) 1 ⊆ ({-1, 1} : Set ℝ) := by
      intro x hx
      rcases hx with ⟨⟨h1, h2⟩, hnot⟩
      by_contra hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
      exact hnot ⟨lt_of_le_of_ne h1 (Ne.symm hne.1), lt_of_le_of_ne h2 hne.2⟩
    have hnull : volume ((Set.Icc (-1 : ℝ) 1) \ Set.Ioo (-1 : ℝ) 1) = 0 :=
      measure_mono_null hdiff (Set.Finite.measure_zero (by simp) volume)
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro x hx
    simp only [Set.mem_setOf_eq, Classical.not_imp] at hx
    exact ⟨hx.1, hx.2⟩
  filter_upwards [hIoo] with x hx _
  exact hx

/-- Exact identification of `∫ f ∂(s3TiltedMeasure z)` with `s3Expect z f`. -/
theorem integral_s3TiltedMeasure_eq (z : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(s3TiltedMeasure z) = s3Expect z f := by
  unfold s3TiltedMeasure s3Expect
  have hZpos : 0 < s3Moment z 0 := s3Moment_zero_pos z
  rw [integral_withDensity_eq_integral_toReal_smul (s3TiltedDensity_measurable z)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hsimp : (fun x => (ENNReal.ofReal (s3Weight z x / s3Moment z 0)).toReal • f x) =
      fun x => (f x * s3Weight z x) / s3Moment z 0 := by
    funext x
    rw [ENNReal.toReal_ofReal (div_nonneg (s3Weight_nonneg z x) hZpos.le), smul_eq_mul]
    ring
  rw [hsimp, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_div]

/-- Exact identification of `probVariance (s3TiltedMeasure z) f` with `s3Var z f`. -/
theorem probVariance_s3TiltedMeasure_eq (z : ℝ) (f : ℝ → ℝ) :
    probVariance (s3TiltedMeasure z) f = s3Var z f := by
  unfold probVariance s3Var
  rw [integral_s3TiltedMeasure_eq, integral_s3TiltedMeasure_eq]

/-- Any function continuous on `[-1, 1]` is integrable with respect to `s3TiltedMeasure z`. -/
lemma integrable_s3TiltedMeasure_of_continuousOn (z : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    Integrable g (s3TiltedMeasure z) := by
  unfold s3TiltedMeasure
  rw [integrable_withDensity_iff (s3TiltedDensity_measurable z)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hZpos : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hcont : ContinuousOn
      (fun x => g x * (ENNReal.ofReal (s3Weight z x / s3Moment z 0)).toReal)
      (Set.Icc (-1 : ℝ) 1) := by
    have heq : EqOn
        (fun x => g x * (ENNReal.ofReal (s3Weight z x / s3Moment z 0)).toReal)
        (fun x => g x * (s3Weight z x / s3Moment z 0)) (Set.Icc (-1 : ℝ) 1) := by
      intro x _
      dsimp only
      rw [ENNReal.toReal_ofReal (div_nonneg (s3Weight_nonneg z x) hZpos.le)]
    exact (hg.mul ((s3Weight_continuous z).continuousOn.div_const _)).congr heq
  exact hcont.integrableOn_Icc

/-- Bias-variance inequality for `s3Var`: for any `c : ℝ` and `f` continuous on `[-1, 1]`,
    `s3Var z f ≤ s3Expect z (fun x => (f x - c)^2)`. -/
lemma s3Var_le_s3Expect_sub_sq (z : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (c : ℝ) :
    s3Var z f ≤ s3Expect z (fun x => (f x - c) ^ 2) := by
  letI : IsProbabilityMeasure (s3TiltedMeasure z) := isProbabilityMeasure_s3TiltedMeasure z
  rw [← probVariance_s3TiltedMeasure_eq, ← integral_s3TiltedMeasure_eq]
  have hbv := prob_bias_variance (s3TiltedMeasure z) f c
    (integrable_s3TiltedMeasure_of_continuousOn z hf)
    (integrable_s3TiltedMeasure_of_continuousOn z (hf.pow 2))
  nlinarith [sq_nonneg (∫ x, f x ∂(s3TiltedMeasure z) - c)]

-- ============================================================================
-- Section 2: Part A — Exact Chen–Wang / 1D-IBP Weighted Hardy–Poincaré Theorem
-- ============================================================================

/-- Exact Chen–Wang drift-flux function for a positive test function `h` with
    derivative `h'`:
    `F(x) = -((1 - x²) h'(x) + (z (1 - x²) - 3x) h(x))`. -/
def chenWangFlux (z : ℝ) (h h' : ℝ → ℝ) (x : ℝ) : ℝ :=
  -((1 - x ^ 2) * h' x + (z * (1 - x ^ 2) - 3 * x) * h x)

/-- Exact derivative `F'(x)` of `chenWangFlux z h h'`:
    `F'(x) = -(1 - x²) h''(x) + (5x - z(1 - x²)) h'(x) + (3 + 2zx) h(x)`. -/
def chenWangFluxDeriv (z : ℝ) (h h' h'' : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 - x ^ 2) * h'' x + (5 * x - z * (1 - x ^ 2)) * h' x + (3 + 2 * z * x) * h x

/-- Derivative of `x ↦ (1 - x²) √(1 - x²)` on `(-1, 1)`: equals `-3 x √(1 - x²)`. -/
private lemma hasDerivAt_one_sub_sq_mul_sqrt {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => (1 - t ^ 2) * Real.sqrt (1 - t ^ 2))
      (-3 * x * Real.sqrt (1 - x ^ 2)) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hne : 1 - x ^ 2 ≠ 0 := ne_of_gt hpos
  have hsq_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x := h1.sqrt hne
  exact (h1.mul h2).congr_deriv (by
    field_simp [hsq_ne]
    rw [Real.sq_sqrt hpos.le]
    ring)

/-- **Lemma 1a (Exact Flux Derivative):** For every `x ∈ (-1, 1)`,
    `d/dx [p_z(x) h(x)] = -F(x) w_z(x)`. -/
lemma hasDerivAt_s3FluxWeight_mul (z : ℝ) {h h' : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hh : HasDerivAt h (h' x) x) :
    HasDerivAt (fun t => s3FluxWeight z t * h t)
      (-chenWangFlux z h h' x * s3Weight z x) x := by
  have hpow := hasDerivAt_one_sub_sq_mul_sqrt hx
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (z * t)) (Real.exp (z * x) * z) x := by
    have hlin : HasDerivAt (fun t : ℝ => z * t) z x := by
      simpa using (hasDerivAt_id x).const_mul z
    exact hlin.exp
  have hp : HasDerivAt (s3FluxWeight z)
      ((z * (1 - x ^ 2) - 3 * x) * s3Weight z x) x := by
    have hrew : s3FluxWeight z = fun t =>
        ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) * Real.exp (z * t) := by
      funext t; unfold s3FluxWeight s3Weight; ring
    rw [hrew]
    exact (hpow.mul hexp).congr_deriv (by unfold s3Weight; ring)
  exact (hp.mul hh).congr_deriv (by unfold chenWangFlux s3FluxWeight; ring)

/-- **Lemma 1b (Zero Mean of `F` under `w_z`):**
    `∫_{-1}^1 F(x) w_z(x) dx = 0`. -/
lemma integral_chenWangFlux_eq_zero (z : ℝ) {h h' : ℝ → ℝ}
    (hh_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt h (h' x) x)
    (hh'_cont : ContinuousOn h' (Icc (-1 : ℝ) 1)) :
    ∫ x in (-1 : ℝ)..1, chenWangFlux z h h' x * s3Weight z x = 0 := by
  have hh_cont : ContinuousOn h (Icc (-1 : ℝ) 1) :=
    fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn (chenWangFlux z h h') (Icc (-1 : ℝ) 1) := by
    unfold chenWangFlux
    have h1 : ContinuousOn (fun x : ℝ => 1 - x ^ 2) (Icc (-1 : ℝ) 1) :=
      (continuous_const.sub (continuous_pow 2)).continuousOn
    have h2 : ContinuousOn (fun x : ℝ => z * (1 - x ^ 2) - 3 * x) (Icc (-1 : ℝ) 1) :=
      ((continuous_const.mul (continuous_const.sub (continuous_pow 2))).sub
        (continuous_const.mul continuous_id)).continuousOn
    exact ((h1.mul hh'_cont).add (h2.mul hh_cont)).neg
  have hprod_cont : ContinuousOn (fun t => s3FluxWeight z t * h t) (Icc (-1 : ℝ) 1) :=
    (s3FluxWeight_continuous z).continuousOn.mul hh_cont
  have hprod_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t => s3FluxWeight z t * h t) (-chenWangFlux z h h' x * s3Weight z x) x :=
    fun x hx => hasDerivAt_s3FluxWeight_mul z hx (hh_deriv x (Ioo_subset_Icc_self hx))
  have hint : IntervalIntegrable (fun x => -chenWangFlux z h h' x * s3Weight z x) volume (-1) 1 := by
    have hcont : ContinuousOn (fun x => -chenWangFlux z h h' x * s3Weight z x) (Icc (-1 : ℝ) 1) :=
      hF_cont.neg.mul (s3Weight_continuous z).continuousOn
    exact hcont.intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1 : ℝ) ≤ 1) hprod_cont hprod_deriv hint
  rw [s3FluxWeight_at_one, s3FluxWeight_at_neg_one] at hftc
  have hneg : (∫ x in (-1 : ℝ)..1, -(chenWangFlux z h h' x * s3Weight z x)) = 0 := by
    simpa [neg_mul] using hftc
  rw [intervalIntegral.integral_neg] at hneg
  linarith

/-- **Lemma 2 (Exact Barta Derivative `F'`):**
    For `x` where `h` has derivative `h' x` and `h'` has derivative `h'' x`,
    `HasDerivAt (chenWangFlux z h h') (chenWangFluxDeriv z h h' h'' x) x`. -/
lemma hasDerivAt_chenWangFlux (z : ℝ) {h h' h'' : ℝ → ℝ} {x : ℝ}
    (hh : HasDerivAt h (h' x) x) (hh' : HasDerivAt h' (h'' x) x) :
    HasDerivAt (chenWangFlux z h h') (chenWangFluxDeriv z h h' h'' x) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => z * (1 - t ^ 2) - 3 * t) (-2 * z * x - 3) x := by
    have ha := h1.const_mul z
    have hb : HasDerivAt (fun t : ℝ => 3 * t) 3 x := by
      simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
    exact (ha.sub hb).congr_deriv (by ring)
  exact ((h1.mul hh').add (h2.mul hh)).neg.congr_deriv (by unfold chenWangFluxDeriv; ring)

/-- **Lemma 3 (Existence of Unique Zero `x₀ ∈ (-1, 1)` & Integrated Barta Bounds):**
    If `h > 0` and `F' ≥ λ h` on `[-1, 1]` with `λ > 0`, then there exists
    `x₀ ∈ (-1, 1)` with `F(x₀) = 0`, `λ ∫_{x₀}^x h ≤ F(x)` on `[x₀, 1]`, and
    `λ ∫_x^{x₀} h ≤ -F(x)` on `[-1, x₀]`. -/
lemma exists_zero_chenWangFlux (z lam : ℝ) (hlam : 0 < lam)
    {h h' h'' : ℝ → ℝ}
    (hh_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < h x)
    (hh_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt h (h' x) x)
    (hh'_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt h' (h'' x) x)
    (hh''_cont : ContinuousOn h'' (Icc (-1 : ℝ) 1))
    (hbarta : ∀ x ∈ Icc (-1 : ℝ) 1, lam * h x ≤ chenWangFluxDeriv z h h' h'' x) :
    ∃ x₀ ∈ Ioo (-1 : ℝ) 1,
      chenWangFlux z h h' x₀ = 0 ∧
      (∀ x ∈ Icc x₀ 1, lam * (∫ s in x₀..x, h s) ≤ chenWangFlux z h h' x) ∧
      (∀ x ∈ Icc (-1 : ℝ) x₀, lam * (∫ s in x..x₀, h s) ≤ -chenWangFlux z h h' x) := by
  have hh_cont : ContinuousOn h (Icc (-1 : ℝ) 1) :=
    fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt
  have hh'_cont : ContinuousOn h' (Icc (-1 : ℝ) 1) :=
    fun x hx => (hh'_deriv x hx).continuousAt.continuousWithinAt
  have hF_deriv : ∀ x ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (chenWangFlux z h h') (chenWangFluxDeriv z h h' h'' x) x :=
    fun x hx => hasDerivAt_chenWangFlux z (hh_deriv x hx) (hh'_deriv x hx)
  have hF_cont : ContinuousOn (chenWangFlux z h h') (Icc (-1 : ℝ) 1) :=
    fun x hx => (hF_deriv x hx).continuousAt.continuousWithinAt
  have hF'_cont : ContinuousOn (chenWangFluxDeriv z h h' h'') (Icc (-1 : ℝ) 1) := by
    unfold chenWangFluxDeriv
    have c1 : ContinuousOn (fun x : ℝ => -(1 - x ^ 2)) (Icc (-1 : ℝ) 1) :=
      (continuous_const.sub (continuous_pow 2)).neg.continuousOn
    have c2 : ContinuousOn (fun x : ℝ => 5 * x - z * (1 - x ^ 2)) (Icc (-1 : ℝ) 1) :=
      ((continuous_const.mul continuous_id).sub
        (continuous_const.mul (continuous_const.sub (continuous_pow 2)))).continuousOn
    have c3 : ContinuousOn (fun x : ℝ => 3 + 2 * z * x) (Icc (-1 : ℝ) 1) :=
      (continuous_const.add ((continuous_const.mul continuous_id))).continuousOn
    exact ((c1.mul hh''_cont).add (c2.mul hh'_cont)).add (c3.mul hh_cont)
  -- Helper: FTC difference on any subinterval `[a, b] ⊆ [-1, 1]`
  have hF_sub : ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 1 →
      chenWangFlux z h h' b - chenWangFlux z h h' a =
        ∫ s in a..b, chenWangFluxDeriv z h h' h'' s := by
    intro a b ha hab hb
    have hsub : Icc a b ⊆ Icc (-1 : ℝ) 1 := fun s hs => ⟨le_trans ha hs.1, le_trans hs.2 hb⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hF_cont.mono hsub)
      (fun x hx => hF_deriv x (hsub (Ioo_subset_Icc_self hx)))
      ((hF'_cont.mono hsub).intervalIntegrable_of_Icc hab)
    exact hftc.symm
  -- Strict monotonicity of `F` on `[-1, 1]`
  have hF_strict : ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 →
      chenWangFlux z h h' a < chenWangFlux z h h' b := by
    intro a b ha hab hb
    have hsub : Icc a b ⊆ Icc (-1 : ℝ) 1 := fun s hs => ⟨le_trans ha hs.1, le_trans hs.2 hb⟩
    have hpos : 0 < ∫ s in a..b, chenWangFluxDeriv z h h' h'' s := by
      refine intervalIntegral.integral_pos hab (hF'_cont.mono hsub) ?_ ?_
      · intro s hs
        have hs' : s ∈ Icc (-1 : ℝ) 1 := hsub (Ioc_subset_Icc_self hs)
        exact le_trans (mul_pos hlam (hh_pos s hs')).le (hbarta s hs')
      · refine ⟨b, right_mem_Icc.mpr hab.le, ?_⟩
        have hb' : b ∈ Icc (-1 : ℝ) 1 := hsub (right_mem_Icc.mpr hab.le)
        exact lt_of_lt_of_le (mul_pos hlam (hh_pos b hb')) (hbarta b hb')
    linarith [hF_sub a b ha hab.le hb]
  have hzero := integral_chenWangFlux_eq_zero z hh_deriv hh'_cont
  -- `F(-1) < 0`
  have hF_neg1 : chenWangFlux z h h' (-1) < 0 := by
    by_contra hge
    push Not at hge
    have hpos : 0 < ∫ x in (-1 : ℝ)..1, chenWangFlux z h h' x * s3Weight z x := by
      refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
        (hF_cont.mul (s3Weight_continuous z).continuousOn) ?_ ?_
      · intro x hx
        have hFx : 0 ≤ chenWangFlux z h h' x :=
          le_trans hge (hF_strict (-1) x le_rfl hx.1 hx.2).le
        exact mul_nonneg hFx (s3Weight_nonneg z x)
      · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
        have hF0 : 0 < chenWangFlux z h h' 0 :=
          lt_of_le_of_lt hge (hF_strict (-1) 0 le_rfl (by norm_num) (by norm_num))
        exact mul_pos hF0 (s3Weight_pos z 0 ⟨by norm_num, by norm_num⟩)
    linarith
  -- `F(1) > 0`
  have hF_pos1 : 0 < chenWangFlux z h h' 1 := by
    by_contra hle
    push Not at hle
    have hpos : 0 < ∫ x in (-1 : ℝ)..1, (-chenWangFlux z h h' x) * s3Weight z x := by
      refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
        (hF_cont.neg.mul (s3Weight_continuous z).continuousOn) ?_ ?_
      · intro x hx
        by_cases hx1 : x = 1
        · subst hx1; simp [s3Weight]
        · have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
          have hFx : chenWangFlux z h h' x ≤ 0 :=
            le_trans (hF_strict x 1 hx.1.le hxlt le_rfl).le hle
          exact mul_nonneg (by linarith) (s3Weight_nonneg z x)
      · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
        have hF0 : chenWangFlux z h h' 0 < 0 :=
          lt_of_lt_of_le (hF_strict 0 1 (by norm_num) (by norm_num) le_rfl) hle
        exact mul_pos (by linarith) (s3Weight_pos z 0 ⟨by norm_num, by norm_num⟩)
    have hneg : (∫ x in (-1 : ℝ)..1, (-chenWangFlux z h h' x) * s3Weight z x) =
        -(∫ x in (-1 : ℝ)..1, chenWangFlux z h h' x * s3Weight z x) := by
      simp_rw [neg_mul]
      exact intervalIntegral.integral_neg
    linarith
  -- IVT gives `x₀ ∈ [-1, 1]` with `F(x₀) = 0`, hence `x₀ ∈ (-1, 1)`
  have h0mem : (0 : ℝ) ∈ Icc (chenWangFlux z h h' (-1)) (chenWangFlux z h h' 1) :=
    ⟨hF_neg1.le, hF_pos1.le⟩
  obtain ⟨x₀, hx₀_icc, hx₀_eq⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hF_cont h0mem
  have hx₀_ioo : x₀ ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hx₀_icc.1 ?_, lt_of_le_of_ne hx₀_icc.2 ?_⟩
    · intro heq; rw [← heq] at hx₀_eq; linarith
    · intro heq; rw [heq] at hx₀_eq; linarith
  refine ⟨x₀, hx₀_ioo, hx₀_eq, ?_, ?_⟩
  · -- Right branch: `x ∈ [x₀, 1]`
    intro x hx
    have hsub : Icc x₀ x ⊆ Icc (-1 : ℝ) 1 :=
      fun s hs => ⟨le_trans hx₀_icc.1 hs.1, le_trans hs.2 hx.2⟩
    have hmono : ∫ s in x₀..x, lam * h s ≤ ∫ s in x₀..x, chenWangFluxDeriv z h h' h'' s := by
      refine intervalIntegral.integral_mono_on hx.1
        (((hh_cont.mono hsub).const_mul lam).intervalIntegrable_of_Icc hx.1)
        ((hF'_cont.mono hsub).intervalIntegrable_of_Icc hx.1) ?_
      intro s hs
      exact hbarta s (hsub hs)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hdiff := hF_sub x₀ x hx₀_icc.1 hx.1 hx.2
    linarith
  · -- Left branch: `x ∈ [-1, x₀]`
    intro x hx
    have hsub : Icc x x₀ ⊆ Icc (-1 : ℝ) 1 :=
      fun s hs => ⟨le_trans hx.1 hs.1, le_trans hs.2 hx₀_icc.2⟩
    have hmono : ∫ s in x..x₀, lam * h s ≤ ∫ s in x..x₀, chenWangFluxDeriv z h h' h'' s := by
      refine intervalIntegral.integral_mono_on hx.2
        (((hh_cont.mono hsub).const_mul lam).intervalIntegrable_of_Icc hx.2)
        ((hF'_cont.mono hsub).intervalIntegrable_of_Icc hx.2) ?_
      intro s hs
      exact hbarta s (hsub hs)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hdiff := hF_sub x x₀ hx.1 hx.2 hx₀_icc.2
    linarith

/-- Elementary weighted 1D Cauchy–Schwarz inequality on `[a, b]`:
    `(∫_a^b u)^2 ≤ (∫_a^b u^2 / v) * (∫_a^b v)` for continuous `u, v` with `v > 0`. -/
lemma sq_intervalIntegral_le_weighted_mul {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hv_pos : ∀ t ∈ Icc a b, 0 < v t) :
    (∫ t in a..b, u t) ^ 2 ≤ (∫ t in a..b, (u t) ^ 2 / v t) * (∫ t in a..b, v t) := by
  by_cases heq : a = b
  · subst heq; simp
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hV_pos : 0 < ∫ t in a..b, v t :=
      intervalIntegral.integral_pos hlt hv (fun t ht => (hv_pos t (Ioc_subset_Icc_self ht)).le)
        ⟨b, right_mem_Icc.mpr hab, hv_pos b (right_mem_Icc.mpr hab)⟩
    let c : ℝ := (∫ t in a..b, u t) / (∫ t in a..b, v t)
    have hdiv_cont : ContinuousOn (fun t => (u t) ^ 2 / v t) (Icc a b) :=
      (hu.pow 2).div hv (fun t ht => ne_of_gt (hv_pos t ht))
    have hsq_nonneg : 0 ≤ ∫ t in a..b, (u t - c * v t) ^ 2 / v t := by
      refine intervalIntegral.integral_nonneg hab fun t ht => ?_
      exact div_nonneg (sq_nonneg _) (hv_pos t ht).le
    have hpoint : EqOn (fun t => (u t - c * v t) ^ 2 / v t)
        (fun t => (u t) ^ 2 / v t - (2 * c) * u t + (c ^ 2) * v t) (Icc a b) := by
      intro t ht
      have hne : v t ≠ 0 := ne_of_gt (hv_pos t ht)
      field_simp [hne]
      ring
    have heq_int : ∫ t in a..b, (u t - c * v t) ^ 2 / v t =
        ∫ t in a..b, ((u t) ^ 2 / v t - (2 * c) * u t + (c ^ 2) * v t) :=
      intervalIntegral.integral_congr (by simpa [uIcc_of_le hab] using hpoint)
    rw [heq_int] at hsq_nonneg
    have i1 : IntervalIntegrable (fun t => (u t) ^ 2 / v t) volume a b :=
      hdiv_cont.intervalIntegrable_of_Icc hab
    have i2 : IntervalIntegrable (fun t => (2 * c) * u t) volume a b :=
      (hu.intervalIntegrable_of_Icc hab).const_mul (2 * c)
    have i3 : IntervalIntegrable (fun t => (c ^ 2) * v t) volume a b :=
      (hv.intervalIntegrable_of_Icc hab).const_mul (c ^ 2)
    rw [intervalIntegral.integral_add (i1.sub i2) i3,
      intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hsq_nonneg
    have hV_ne : (∫ t in a..b, v t) ≠ 0 := ne_of_gt hV_pos
    have hmul : 0 ≤ ((∫ t in a..b, (u t) ^ 2 / v t) -
        2 * c * (∫ t in a..b, u t) + c ^ 2 * (∫ t in a..b, v t)) * (∫ t in a..b, v t) :=
      mul_nonneg hsq_nonneg hV_pos.le
    have halg : ((∫ t in a..b, (u t) ^ 2 / v t) -
        2 * c * (∫ t in a..b, u t) + c ^ 2 * (∫ t in a..b, v t)) * (∫ t in a..b, v t) =
        (∫ t in a..b, (u t) ^ 2 / v t) * (∫ t in a..b, v t) - (∫ t in a..b, u t) ^ 2 := by
      dsimp only [c]
      field_simp [hV_ne]
      ring
    linarith

/-- **Theorem 1 (`chen_wang_s3_weighted_poincare`):**
    Exact Chen–Wang / 1D-IBP weighted Hardy–Poincaré inequality for the continuous
    tilted `S³` single-link measure `dν_z(x) = Z_z⁻¹ exp(z x) √(1 - x²) dx`.
    If `h > 0` on `[-1, 1]` satisfies the Barta differential inequality
    `F'(x) ≥ λ h(x)` on `[-1, 1]` (`λ > 0`), then for EVERY `C¹` function `f` on `[-1, 1]`,
    `λ * Var_{ν_z}(f) ≤ E_{ν_z}[(1 - x²) (f'(x))²]`. -/
theorem chen_wang_s3_weighted_poincare (z lam : ℝ) (hlam : 0 < lam)
    {h h' h'' : ℝ → ℝ}
    (hh_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < h x)
    (hh_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt h (h' x) x)
    (hh'_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt h' (h'' x) x)
    (hh''_cont : ContinuousOn h'' (Icc (-1 : ℝ) 1))
    (hbarta : ∀ x ∈ Icc (-1 : ℝ) 1, lam * h x ≤ chenWangFluxDeriv z h h' h'' x)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Icc (-1 : ℝ) 1)) :
    lam * s3Var z f ≤ s3Expect z (fun x => (1 - x ^ 2) * (f' x) ^ 2) := by
  have hh_cont : ContinuousOn h (Icc (-1 : ℝ) 1) :=
    fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt
  have hh'_cont : ContinuousOn h' (Icc (-1 : ℝ) 1) :=
    fun x hx => (hh'_deriv x hx).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f (Icc (-1 : ℝ) 1) :=
    fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn (chenWangFlux z h h') (Icc (-1 : ℝ) 1) := by
    unfold chenWangFlux
    have h1 : ContinuousOn (fun x : ℝ => 1 - x ^ 2) (Icc (-1 : ℝ) 1) :=
      (continuous_const.sub (continuous_pow 2)).continuousOn
    have h2 : ContinuousOn (fun x : ℝ => z * (1 - x ^ 2) - 3 * x) (Icc (-1 : ℝ) 1) :=
      ((continuous_const.mul (continuous_const.sub (continuous_pow 2))).sub
        (continuous_const.mul continuous_id)).continuousOn
    exact ((h1.mul hh'_cont).add (h2.mul hh_cont)).neg
  -- Obtain unique zero `x₀ ∈ (-1, 1)` of `F` and integrated Barta lower bounds
  obtain ⟨x₀, hx₀_ioo, _, hright_barta, hleft_barta⟩ :=
    exists_zero_chenWangFlux z lam hlam hh_pos hh_deriv hh'_deriv hh''_cont hbarta
  have hx₀_icc : x₀ ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hx₀_ioo
  -- Define `q(t) = (f'(t))^2 / h(t)` (continuous on `[-1, 1]`) and its antiderivatives `I`, `J`
  let q : ℝ → ℝ := fun t => (f' t) ^ 2 / h t
  have hq_cont : ContinuousOn q (Icc (-1 : ℝ) 1) :=
    (hf'_cont.pow 2).div hh_cont (fun t ht => ne_of_gt (hh_pos t ht))
  have hq_nonneg : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ q t :=
    fun t ht => div_nonneg (sq_nonneg _) (hh_pos t ht).le
  let IR : ℝ → ℝ := fun x => ∫ t in x₀..x, q t
  let JL : ℝ → ℝ := fun x => ∫ t in x..x₀, q t
  -- Continuity and derivatives of `IR` on `[x₀, 1]` and `JL` on `[-1, x₀]`
  have hsubR_all : Icc x₀ 1 ⊆ Icc (-1 : ℝ) 1 := fun s hs => ⟨le_trans hx₀_icc.1 hs.1, hs.2⟩
  have hsubL_all : Icc (-1 : ℝ) x₀ ⊆ Icc (-1 : ℝ) 1 := fun s hs => ⟨hs.1, le_trans hs.2 hx₀_icc.2⟩
  have hIR_cont : ContinuousOn IR (Icc x₀ 1) := by
    have hfull : IntegrableOn q (uIcc x₀ 1) volume := by
      rw [uIcc_of_le hx₀_icc.2]
      exact (hq_cont.mono hsubR_all).integrableOn_Icc
    have hcont_all : ContinuousOn (fun y => ∫ t in x₀..y, q t) (uIcc x₀ 1) :=
      intervalIntegral.continuousOn_primitive_interval hfull
    rw [uIcc_of_le hx₀_icc.2] at hcont_all
    exact hcont_all
  have hJL_cont : ContinuousOn JL (Icc (-1 : ℝ) x₀) := by
    have hfull : IntegrableOn q (uIcc (-1 : ℝ) x₀) volume := by
      rw [uIcc_of_le hx₀_icc.1]
      exact (hq_cont.mono hsubL_all).integrableOn_Icc
    have hcont_all : ContinuousOn (fun y => ∫ t in (-1 : ℝ)..y, q t) (uIcc (-1 : ℝ) x₀) :=
      intervalIntegral.continuousOn_primitive_interval hfull
    rw [uIcc_of_le hx₀_icc.1] at hcont_all
    have hrew : EqOn JL (fun y => (∫ t in (-1 : ℝ)..x₀, q t) - ∫ t in (-1 : ℝ)..y, q t)
        (Icc (-1 : ℝ) x₀) := by
      intro y hy
      have i1 : IntervalIntegrable q volume (-1) y :=
        (hq_cont.mono (fun s hs => ⟨hs.1, le_trans hs.2 (le_trans hy.2 hx₀_icc.2)⟩)).intervalIntegrable_of_Icc hy.1
      have i2 : IntervalIntegrable q volume y x₀ :=
        (hq_cont.mono (fun s hs => ⟨le_trans hy.1 hs.1, le_trans hs.2 hx₀_icc.2⟩)).intervalIntegrable_of_Icc hy.2
      have hadd := intervalIntegral.integral_add_adjacent_intervals i1 i2
      dsimp only [JL]; linarith
    exact (continuousOn_const.sub hcont_all).congr hrew
  have hIR_deriv : ∀ x ∈ Ioo x₀ 1, HasDerivAt IR (q x) x := by
    intro x hx
    have hx_ioo : x ∈ Ioo (-1 : ℝ) 1 := ⟨lt_trans hx₀_ioo.1 hx.1, hx.2⟩
    have hq_nhds : ContinuousAt q x := hq_cont.continuousAt (Icc_mem_nhds hx_ioo.1 hx_ioo.2)
    have hq_int : IntervalIntegrable q volume x₀ x :=
      (hq_cont.mono (fun s hs => ⟨le_trans hx₀_icc.1 hs.1, le_trans hs.2 hx.2.le⟩)).intervalIntegrable_of_Icc hx.1.le
    exact intervalIntegral.integral_hasDerivAt_right hq_int
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hq_cont.mono Ioo_subset_Icc_self) x hx_ioo)
      hq_nhds
  have hJL_deriv : ∀ x ∈ Ioo (-1 : ℝ) x₀, HasDerivAt JL (-q x) x := by
    intro x hx
    have hx_ioo : x ∈ Ioo (-1 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hx₀_ioo.2⟩
    have hq_nhds : ContinuousAt q x := hq_cont.continuousAt (Icc_mem_nhds hx_ioo.1 hx_ioo.2)
    have hq_int : IntervalIntegrable q volume x x₀ :=
      (hq_cont.mono (fun s hs => ⟨le_trans hx.1.le hs.1, le_trans hs.2 hx₀_icc.2⟩)).intervalIntegrable_of_Icc hx.2.le
    exact intervalIntegral.integral_hasDerivAt_left hq_int
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hq_cont.mono Ioo_subset_Icc_self) x hx_ioo)
      hq_nhds
  -- 1D IBP on `[x₀, 1]`: `∫_{x₀}^1 IR(x) F(x) w_z(x) dx = ∫_{x₀}^1 (1 - x²) f'(x)² w_z(x) dx`
  have hIBP_right :
      ∫ x in x₀..1, IR x * chenWangFlux z h h' x * s3Weight z x =
        ∫ x in x₀..1, (1 - x ^ 2) * (f' x) ^ 2 * s3Weight z x := by
    let GR : ℝ → ℝ := fun x => IR x * (s3FluxWeight z x * h x)
    have hGR_cont : ContinuousOn GR (Icc x₀ 1) :=
      hIR_cont.mul (((s3FluxWeight_continuous z).continuousOn.mono hsubR_all).mul
        (hh_cont.mono hsubR_all))
    have hGR_deriv : ∀ x ∈ Ioo x₀ 1,
        HasDerivAt GR
          ((1 - x ^ 2) * (f' x) ^ 2 * s3Weight z x -
            IR x * chenWangFlux z h h' x * s3Weight z x) x := by
      intro x hx
      have hx_ioo : x ∈ Ioo (-1 : ℝ) 1 := ⟨lt_trans hx₀_ioo.1 hx.1, hx.2⟩
      have hx_icc : x ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hx_ioo
      have h1 := hIR_deriv x hx
      have h2 := hasDerivAt_s3FluxWeight_mul z hx_ioo (hh_deriv x hx_icc)
      have hne : h x ≠ 0 := ne_of_gt (hh_pos x hx_icc)
      exact (h1.mul h2).congr_deriv (by dsimp only [q, s3FluxWeight]; field_simp [hne]; ring)
    have hsubR : Icc x₀ 1 ⊆ Icc (-1 : ℝ) 1 := hsubR_all
    have iA : IntervalIntegrable (fun x => (1 - x ^ 2) * (f' x) ^ 2 * s3Weight z x) volume x₀ 1 :=
      ((((continuous_const.sub (continuous_pow 2)).continuousOn.mono hsubR).mul
        ((hf'_cont.mono hsubR).pow 2)).mul
        ((s3Weight_continuous z).continuousOn.mono hsubR)).intervalIntegrable_of_Icc hx₀_icc.2
    have iB : IntervalIntegrable (fun x => IR x * chenWangFlux z h h' x * s3Weight z x) volume x₀ 1 :=
      ((hIR_cont.mul (hF_cont.mono hsubR)).mul
        ((s3Weight_continuous z).continuousOn.mono hsubR)).intervalIntegrable_of_Icc hx₀_icc.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx₀_icc.2
      hGR_cont hGR_deriv (iA.sub iB)
    have hGR1 : GR 1 = 0 := by dsimp only [GR]; rw [s3FluxWeight_at_one]; ring
    have hGR0 : GR x₀ = 0 := by dsimp only [GR, IR]; rw [intervalIntegral.integral_same]; ring
    rw [hGR1, hGR0, sub_self, intervalIntegral.integral_sub iA iB] at hftc
    linarith
  -- 1D IBP on `[-1, x₀]`: `∫_{-1}^{x₀} JL(x) (-F(x)) w_z(x) dx = ∫_{-1}^{x₀} (1 - x²) f'(x)² w_z(x) dx`
  have hIBP_left :
      ∫ x in (-1 : ℝ)..x₀, JL x * (-chenWangFlux z h h' x) * s3Weight z x =
        ∫ x in (-1 : ℝ)..x₀, (1 - x ^ 2) * (f' x) ^ 2 * s3Weight z x := by
    let GLeft : ℝ → ℝ := fun x => JL x * (s3FluxWeight z x * h x)
    have hsubL : Icc (-1 : ℝ) x₀ ⊆ Icc (-1 : ℝ) 1 := hsubL_all
    have hGL_cont : ContinuousOn GLeft (Icc (-1 : ℝ) x₀) :=
      hJL_cont.mul (((s3FluxWeight_continuous z).continuousOn.mono hsubL).mul (hh_cont.mono hsubL))
    have hGL_deriv : ∀ x ∈ Ioo (-1 : ℝ) x₀,
        HasDerivAt GLeft
          (JL x * (-chenWangFlux z h h' x) * s3Weight z x -
            (1 - x ^ 2) * (f' x) ^ 2 * s3Weight z x) x := by
      intro x hx
      have hx_ioo : x ∈ Ioo (-1 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hx₀_ioo.2⟩
      have hx_icc : x ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hx_ioo
      have h1 := hJL_deriv x hx
      have h2 := hasDerivAt_s3FluxWeight_mul z hx_ioo (hh_deriv x hx_icc)
      have hne : h x ≠ 0 := ne_of_gt (hh_pos x hx_icc)
      exact (h1.mul h2).congr_deriv (by dsimp only [q, s3FluxWeight]; field_simp [hne]; ring)
    have iA : IntervalIntegrable (fun x => JL x * (-chenWangFlux z h h' x) * s3Weight z x) volume (-1) x₀ :=
      ((hJL_cont.mul (hF_cont.mono hsubL).neg).mul
        ((s3Weight_continuous z).continuousOn.mono hsubL)).intervalIntegrable_of_Icc hx₀_icc.1
    have iB : IntervalIntegrable (fun x => (1 - x ^ 2) * (f' x) ^ 2 * s3Weight z x) volume (-1) x₀ :=
      ((((continuous_const.sub (continuous_pow 2)).continuousOn.mono hsubL).mul
        ((hf'_cont.mono hsubL).pow 2)).mul
        ((s3Weight_continuous z).continuousOn.mono hsubL)).intervalIntegrable_of_Icc hx₀_icc.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx₀_icc.1
      hGL_cont hGL_deriv (iA.sub iB)
    have hGL0 : GLeft x₀ = 0 := by dsimp only [GLeft, JL]; rw [intervalIntegral.integral_same]; ring
    have hGL1 : GLeft (-1) = 0 := by dsimp only [GLeft]; rw [s3FluxWeight_at_neg_one]; ring
    rw [hGL0, hGL1, sub_self, intervalIntegral.integral_sub iA iB] at hftc
    linarith
  -- Pointwise Cauchy–Schwarz + Barta on `[x₀, 1]`
  have hsubR : Icc x₀ 1 ⊆ Icc (-1 : ℝ) 1 := fun s hs => ⟨le_trans hx₀_icc.1 hs.1, hs.2⟩
  have hbound_right :
      lam * (∫ x in x₀..1, (f x - f x₀) ^ 2 * s3Weight z x) ≤
        ∫ x in x₀..1, (1 - x ^ 2) * (f' x) ^ 2 * s3Weight z x := by
    rw [← hIBP_right, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx₀_icc.2 ?_ ?_ ?_
    · exact (((((hf_cont.mono hsubR).sub continuousOn_const).pow 2).mul
        ((s3Weight_continuous z).continuousOn.mono hsubR)).const_mul lam).intervalIntegrable_of_Icc hx₀_icc.2
    · exact ((hIR_cont.mul (hF_cont.mono hsubR)).mul
        ((s3Weight_continuous z).continuousOn.mono hsubR)).intervalIntegrable_of_Icc hx₀_icc.2
    · intro x hx
      have hsub_x : Icc x₀ x ⊆ Icc (-1 : ℝ) 1 := fun s hs => ⟨le_trans hx₀_icc.1 hs.1, le_trans hs.2 hx.2⟩
      have hftc_f : ∫ t in x₀..x, f' t = f x - f x₀ :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
          (hf_cont.mono hsub_x)
          (fun t ht => hf_deriv t (hsub_x (Ioo_subset_Icc_self ht)))
          ((hf'_cont.mono hsub_x).intervalIntegrable_of_Icc hx.1)
      have hcs : (f x - f x₀) ^ 2 ≤ IR x * (∫ s in x₀..x, h s) := by
        rw [← hftc_f]
        exact sq_intervalIntegral_le_weighted_mul hx.1 (hf'_cont.mono hsub_x) (hh_cont.mono hsub_x)
          (fun t ht => hh_pos t (hsub_x ht))
      have hIR_nn : 0 ≤ IR x :=
        intervalIntegral.integral_nonneg hx.1 (fun t ht => hq_nonneg t (hsub_x ht))
      have hstep1 : lam * (f x - f x₀) ^ 2 ≤ IR x * chenWangFlux z h h' x := by
        calc lam * (f x - f x₀) ^ 2
            ≤ lam * (IR x * (∫ s in x₀..x, h s)) := mul_le_mul_of_nonneg_left hcs hlam.le
          _ = IR x * (lam * (∫ s in x₀..x, h s)) := by ring
          _ ≤ IR x * chenWangFlux z h h' x := mul_le_mul_of_nonneg_left (hright_barta x hx) hIR_nn
      calc lam * ((f x - f x₀) ^ 2 * s3Weight z x)
          = (lam * (f x - f x₀) ^ 2) * s3Weight z x := by ring
        _ ≤ (IR x * chenWangFlux z h h' x) * s3Weight z x :=
            mul_le_mul_of_nonneg_right hstep1 (s3Weight_nonneg z x)
  -- Pointwise Cauchy–Schwarz + Barta on `[-1, x₀]`
  have hsubL : Icc (-1 : ℝ) x₀ ⊆ Icc (-1 : ℝ) 1 := fun s hs => ⟨hs.1, le_trans hs.2 hx₀_icc.2⟩
  have hbound_left :
      lam * (∫ x in (-1 : ℝ)..x₀, (f x - f x₀) ^ 2 * s3Weight z x) ≤
        ∫ x in (-1 : ℝ)..x₀, (1 - x ^ 2) * (f' x) ^ 2 * s3Weight z x := by
    rw [← hIBP_left, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx₀_icc.1 ?_ ?_ ?_
    · exact (((((hf_cont.mono hsubL).sub continuousOn_const).pow 2).mul
        ((s3Weight_continuous z).continuousOn.mono hsubL)).const_mul lam).intervalIntegrable_of_Icc hx₀_icc.1
    · exact ((hJL_cont.mul (hF_cont.mono hsubL).neg).mul
        ((s3Weight_continuous z).continuousOn.mono hsubL)).intervalIntegrable_of_Icc hx₀_icc.1
    · intro x hx
      have hsub_x : Icc x x₀ ⊆ Icc (-1 : ℝ) 1 := fun s hs => ⟨le_trans hx.1 hs.1, le_trans hs.2 hx₀_icc.2⟩
      have hftc_f : ∫ t in x..x₀, f' t = f x₀ - f x :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
          (hf_cont.mono hsub_x)
          (fun t ht => hf_deriv t (hsub_x (Ioo_subset_Icc_self ht)))
          ((hf'_cont.mono hsub_x).intervalIntegrable_of_Icc hx.2)
      have hcs : (f x - f x₀) ^ 2 ≤ JL x * (∫ s in x..x₀, h s) := by
        have hsq : (f x - f x₀) ^ 2 = (f x₀ - f x) ^ 2 := by ring
        rw [hsq, ← hftc_f]
        exact sq_intervalIntegral_le_weighted_mul hx.2 (hf'_cont.mono hsub_x) (hh_cont.mono hsub_x)
          (fun t ht => hh_pos t (hsub_x ht))
      have hJL_nn : 0 ≤ JL x :=
        intervalIntegral.integral_nonneg hx.2 (fun t ht => hq_nonneg t (hsub_x ht))
      have hstep1 : lam * (f x - f x₀) ^ 2 ≤ JL x * (-chenWangFlux z h h' x) := by
        calc lam * (f x - f x₀) ^ 2
            ≤ lam * (JL x * (∫ s in x..x₀, h s)) := mul_le_mul_of_nonneg_left hcs hlam.le
          _ = JL x * (lam * (∫ s in x..x₀, h s)) := by ring
          _ ≤ JL x * (-chenWangFlux z h h' x) := mul_le_mul_of_nonneg_left (hleft_barta x hx) hJL_nn
      calc lam * ((f x - f x₀) ^ 2 * s3Weight z x)
          = (lam * (f x - f x₀) ^ 2) * s3Weight z x := by ring
        _ ≤ (JL x * (-chenWangFlux z h h' x)) * s3Weight z x :=
            mul_le_mul_of_nonneg_right hstep1 (s3Weight_nonneg z x)
  -- Combine `[-1, x₀]` and `[x₀, 1]` and divide by `s3Moment z 0 > 0`
  have hsum_lhs :
      ∫ x in (-1 : ℝ)..1, (f x - f x₀) ^ 2 * s3Weight z x =
        (∫ x in (-1 : ℝ)..x₀, (f x - f x₀) ^ 2 * s3Weight z x) +
        (∫ x in x₀..1, (f x - f x₀) ^ 2 * s3Weight z x) := by
    have hcont_l : ContinuousOn (fun x => (f x - f x₀) ^ 2 * s3Weight z x) (Icc (-1 : ℝ) 1) :=
      ((hf_cont.sub continuousOn_const).pow 2).mul (s3Weight_continuous z).continuousOn
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hcont_l.mono hsubL).intervalIntegrable_of_Icc hx₀_icc.1)
      ((hcont_l.mono hsubR).intervalIntegrable_of_Icc hx₀_icc.2)).symm
  have hsum_rhs :
      ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * (f' x) ^ 2 * s3Weight z x =
        (∫ x in (-1 : ℝ)..x₀, (1 - x ^ 2) * (f' x) ^ 2 * s3Weight z x) +
        (∫ x in x₀..1, (1 - x ^ 2) * (f' x) ^ 2 * s3Weight z x) := by
    have hcont_r : ContinuousOn (fun x => (1 - x ^ 2) * (f' x) ^ 2 * s3Weight z x) (Icc (-1 : ℝ) 1) :=
      (((continuous_const.sub (continuous_pow 2)).continuousOn).mul (hf'_cont.pow 2)).mul
        (s3Weight_continuous z).continuousOn
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hcont_r.mono hsubL).intervalIntegrable_of_Icc hx₀_icc.1)
      ((hcont_r.mono hsubR).intervalIntegrable_of_Icc hx₀_icc.2)).symm
  have hZpos : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hbv : s3Var z f ≤ s3Expect z (fun x => (f x - f x₀) ^ 2) :=
    s3Var_le_s3Expect_sub_sq z hf_cont (f x₀)
  calc lam * s3Var z f
      ≤ lam * s3Expect z (fun x => (f x - f x₀) ^ 2) := mul_le_mul_of_nonneg_left hbv hlam.le
    _ = (lam * ∫ x in (-1 : ℝ)..1, (f x - f x₀) ^ 2 * s3Weight z x) / s3Moment z 0 := by
        unfold s3Expect; ring
    _ ≤ (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * (f' x) ^ 2 * s3Weight z x) / s3Moment z 0 := by
        refine div_le_div_of_nonneg_right ?_ hZpos.le
        rw [hsum_lhs, hsum_rhs]
        linarith
    _ = s3Expect z (fun x => (1 - x ^ 2) * (f' x) ^ 2) := rfl

-- ============================================================================
-- Section 3: Part B — Explicit Test Functions & All-Coupling Spectral Gap
-- ============================================================================

/-- Exponential-quadratic Chen–Wang test function
    `h_{z,b}(x) = exp(-(2/5) z x + b x²)`. -/
noncomputable def expQuadH (z b x : ℝ) : ℝ :=
  Real.exp (-(2 / 5 : ℝ) * z * x + b * x ^ 2)

/-- First derivative of `expQuadH z b`. -/
noncomputable def expQuadH' (z b x : ℝ) : ℝ :=
  (-(2 / 5 : ℝ) * z + 2 * b * x) * expQuadH z b x

/-- Second derivative of `expQuadH z b`. -/
noncomputable def expQuadH'' (z b x : ℝ) : ℝ :=
  (2 * b + (-(2 / 5 : ℝ) * z + 2 * b * x) ^ 2) * expQuadH z b x

lemma expQuadH_pos (z b x : ℝ) : 0 < expQuadH z b x :=
  Real.exp_pos _

lemma hasDerivAt_expQuadH (z b x : ℝ) :
    HasDerivAt (expQuadH z b) (expQuadH' z b x) x := by
  have hphi : HasDerivAt (fun t : ℝ => -(2 / 5 : ℝ) * z * t + b * t ^ 2)
      (-(2 / 5 : ℝ) * z + 2 * b * x) x := by
    have h1 : HasDerivAt (fun t : ℝ => -(2 / 5 : ℝ) * z * t) (-(2 / 5 : ℝ) * z) x := by
      simpa using (hasDerivAt_id x).const_mul (-(2 / 5 : ℝ) * z)
    have h2 : HasDerivAt (fun t : ℝ => b * t ^ 2) (b * (2 * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul b
    exact (h1.add h2).congr_deriv (by ring)
  exact hphi.exp.congr_deriv (by unfold expQuadH' expQuadH; ring)

lemma hasDerivAt_expQuadH' (z b x : ℝ) :
    HasDerivAt (expQuadH' z b) (expQuadH'' z b x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(2 / 5 : ℝ) * z + 2 * b * t) (2 * b) x := by
    have hlin : HasDerivAt (fun t : ℝ => 2 * b * t) (2 * b) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * b)
    exact ((hasDerivAt_const x (-(2 / 5 : ℝ) * z)).add hlin).congr_deriv (by ring)
  have h2 := hasDerivAt_expQuadH z b x
  exact (h1.mul h2).congr_deriv (by unfold expQuadH'' expQuadH'; ring)

lemma continuous_expQuadH'' (z b : ℝ) : Continuous (expQuadH'' z b) := by
  unfold expQuadH'' expQuadH
  fun_prop

/-- **Exact Barta Quotient Polynomial Identity for `h_{z,b}(x) = exp(-(2/5) z x + b x²)`:**
    `F'(x) = (3 + 10 b x² + (1 - x²)((6/25) z² - 2b - (2/5) b z x - 4 b² x²)) * h_{z,b}(x)`. -/
theorem chenWangFluxDeriv_expQuadH (z b x : ℝ) :
    chenWangFluxDeriv z (expQuadH z b) (expQuadH' z b) (expQuadH'' z b) x =
      (3 + 10 * b * x ^ 2 +
        (1 - x ^ 2) * ((6 / 25 : ℝ) * z ^ 2 - 2 * b - (2 / 5 : ℝ) * b * z * x - 4 * b ^ 2 * x ^ 2)) *
        expQuadH z b x := by
  unfold chenWangFluxDeriv expQuadH' expQuadH''
  ring

/-- **Theorem 2 (`su2_tilted_s3_poincare_uniform_three`):**
    Uniform all-coupling Poincaré inequality with spectral gap `λ ≥ 3` for the
    continuous tilted `S³ ≅ SU(2)` single-link measure `ν_z` across ALL `z ∈ ℝ`
    (completely eliminating the exponential `exp(-2|z|)` Holley–Stroock decay). -/
theorem su2_tilted_s3_poincare_uniform_three (z : ℝ)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Icc (-1 : ℝ) 1)) :
    3 * s3Var z f ≤ s3Expect z (fun x => (1 - x ^ 2) * (f' x) ^ 2) := by
  refine chen_wang_s3_weighted_poincare z 3 (by norm_num)
    (fun x _ => expQuadH_pos z 0 x)
    (fun x _ => hasDerivAt_expQuadH z 0 x)
    (fun x _ => hasDerivAt_expQuadH' z 0 x)
    (continuous_expQuadH'' z 0).continuousOn ?_ hf_deriv hf'_cont
  intro x hx
  rw [chenWangFluxDeriv_expQuadH]
  have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hq : 3 ≤ 3 + 10 * 0 * x ^ 2 +
      (1 - x ^ 2) * ((6 / 25 : ℝ) * z ^ 2 - 2 * 0 - (2 / 5 : ℝ) * 0 * z * x - 4 * 0 ^ 2 * x ^ 2) := by
    nlinarith [sq_nonneg z]
  exact mul_le_mul_of_nonneg_right hq (expQuadH_pos z 0 x).le

/-- **Theorem 3a (`su2_tilted_s3_poincare_linear_growth`):**
    Linear-in-`z` spectral gap growth `λ ≥ 2z - 12` for all `z ≥ 15/2`,
    witnessed by `h_{z, z/5 - 3/2}(x) = exp(-(2/5) z x + (z/5 - 3/2) x²)`. -/
theorem su2_tilted_s3_poincare_linear_growth {z : ℝ} (hz : (15 / 2 : ℝ) ≤ z)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Icc (-1 : ℝ) 1)) :
    (2 * z - 12) * s3Var z f ≤ s3Expect z (fun x => (1 - x ^ 2) * (f' x) ^ 2) := by
  let b : ℝ := z / 5 - 3 / 2
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have hlam : 0 < 2 * z - 12 := by linarith
  refine chen_wang_s3_weighted_poincare z (2 * z - 12) hlam
    (fun x _ => expQuadH_pos z b x)
    (fun x _ => hasDerivAt_expQuadH z b x)
    (fun x _ => hasDerivAt_expQuadH' z b x)
    (continuous_expQuadH'' z b).continuousOn ?_ hf_deriv hf'_cont
  intro x hx
  rw [chenWangFluxDeriv_expQuadH]
  have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hz_eq : z = 5 * b + 15 / 2 := by dsimp only [b]; ring
  have hq : 2 * z - 12 ≤ 3 + 10 * b * x ^ 2 +
      (1 - x ^ 2) * ((6 / 25 : ℝ) * z ^ 2 - 2 * b - (2 / 5 : ℝ) * b * z * x - 4 * b ^ 2 * x ^ 2) := by
    have hdiff : (3 + 10 * b * x ^ 2 +
        (1 - x ^ 2) * ((6 / 25 : ℝ) * z ^ 2 - 2 * b - (2 / 5 : ℝ) * b * z * x - 4 * b ^ 2 * x ^ 2)) -
        (2 * z - 12) =
        (1 - x ^ 2) * ((3 * b + 27 / 2) + (2 / 5 : ℝ) * b * z * (1 - x) + 4 * b ^ 2 * (1 - x ^ 2)) := by
      rw [hz_eq]; ring
    have hinner : 0 ≤ (3 * b + 27 / 2) + (2 / 5 : ℝ) * b * z * (1 - x) + 4 * b ^ 2 * (1 - x ^ 2) := by
      have h1mx : 0 ≤ 1 - x := by linarith [hx.2]
      have hz0 : 0 ≤ z := by linarith
      have ht1 : 0 ≤ (2 / 5 : ℝ) * b * z * (1 - x) := by positivity
      have ht2 : 0 ≤ 4 * b ^ 2 * (1 - x ^ 2) := by positivity
      linarith
    nlinarith
  exact mul_le_mul_of_nonneg_right hq (expQuadH_pos z b x).le

/-- Reflection symmetry of `s3Weight`: `s3Weight (-z) x = s3Weight z (-x)`. -/
lemma s3Weight_neg_z (z x : ℝ) : s3Weight (-z) x = s3Weight z (-x) := by
  unfold s3Weight; ring_nf

/-- Reflection symmetry of the partition function: `s3Moment (-z) 0 = s3Moment z 0`. -/
lemma s3Moment_zero_neg_z (z : ℝ) : s3Moment (-z) 0 = s3Moment z 0 := by
  unfold s3Moment
  simp only [pow_zero, one_mul]
  have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) (f := s3Weight z)
  simp only [neg_neg] at hcomp
  have heq : (fun x => s3Weight (-z) x) = (fun x => s3Weight z (-x)) :=
    funext (s3Weight_neg_z z)
  rw [heq]
  linarith [hcomp]

/-- Reflection symmetry of `s3Expect`: `s3Expect (-z) (fun x => g (-x)) = s3Expect z g`. -/
lemma s3Expect_neg_z (z : ℝ) (g : ℝ → ℝ) :
    s3Expect (-z) (fun x => g (-x)) = s3Expect z g := by
  unfold s3Expect
  rw [s3Moment_zero_neg_z]
  congr 1
  have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (f := fun x => g x * s3Weight z x)
  simp only [neg_neg] at hcomp
  have heq : (fun x => g (-x) * s3Weight (-z) x) = (fun x => g (-x) * s3Weight z (-x)) :=
    funext fun x => by rw [s3Weight_neg_z]
  rw [heq]
  exact hcomp

/-- Reflection symmetry of `s3Var`: `s3Var (-z) (fun x => f (-x)) = s3Var z f`. -/
lemma s3Var_neg_z (z : ℝ) (f : ℝ → ℝ) :
    s3Var (-z) (fun x => f (-x)) = s3Var z f := by
  unfold s3Var
  rw [s3Expect_neg_z]
  exact s3Expect_neg_z z (fun x => (f x - s3Expect z f) ^ 2)

/-- **Theorem 3b (`su2_tilted_s3_poincare_linear_growth_abs`):**
    Two-sided linear spectral gap growth `(2 |z| - 12) * Var_{ν_z}(f) ≤ E_{ν_z}[(1 - x²)(f')²]`
    for all `|z| ≥ 15/2`. -/
theorem su2_tilted_s3_poincare_linear_growth_abs {z : ℝ} (hz : (15 / 2 : ℝ) ≤ |z|)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Icc (-1 : ℝ) 1)) :
    (2 * |z| - 12) * s3Var z f ≤ s3Expect z (fun x => (1 - x ^ 2) * (f' x) ^ 2) := by
  rcases le_or_gt 0 z with hz0 | hz0
  · rw [abs_of_nonneg hz0] at hz ⊢
    exact su2_tilted_s3_poincare_linear_growth hz hf_deriv hf'_cont
  · rw [abs_of_neg hz0] at hz ⊢
    let g : ℝ → ℝ := fun x => f (-x)
    let g' : ℝ → ℝ := fun x => -f' (-x)
    have hg_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt g (g' x) x := by
      intro x hx
      have hneg_mem : -x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h1 := hf_deriv (-x) hneg_mem
      have h2 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
      exact (h1.comp x h2).congr_deriv (by dsimp only [g']; ring)
    have hg'_cont : ContinuousOn g' (Icc (-1 : ℝ) 1) := by
      have hmaps : MapsTo (fun x : ℝ => -x) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) :=
        fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
      exact (hf'_cont.comp continuous_neg.continuousOn hmaps).neg
    have hlin := su2_tilted_s3_poincare_linear_growth hz hg_deriv hg'_cont
    rw [s3Var_neg_z] at hlin
    have hrhs : s3Expect (-z) (fun x => (1 - x ^ 2) * (g' x) ^ 2) =
        s3Expect z (fun x => (1 - x ^ 2) * (f' x) ^ 2) := by
      have heq : (fun x => (1 - x ^ 2) * (g' x) ^ 2) =
          (fun x => (1 - (-x) ^ 2) * (f' (-x)) ^ 2) := by
        funext x; dsimp only [g']; ring
      rw [heq]
      exact s3Expect_neg_z z (fun x => (1 - x ^ 2) * (f' x) ^ 2)
    rw [hrhs] at hlin
    exact hlin

/-- **Theorem 4 (`su2_tilted_s3_poincare_all_z`):**
    Headline all-coupling spectral gap bound for the continuous tilted `S³ ≅ SU(2)`
    single-link Wilson measure `ν_z`: for EVERY `z ∈ ℝ` and EVERY `C¹` `f` on `[-1, 1]`,
    `max 3 (2 * |z| - 12) * Var_{ν_z}(f) ≤ E_{ν_z}[(1 - x²) (f'(x))²]`. -/
theorem su2_tilted_s3_poincare_all_z (z : ℝ)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Icc (-1 : ℝ) 1)) :
    max 3 (2 * |z| - 12) * s3Var z f ≤ s3Expect z (fun x => (1 - x ^ 2) * (f' x) ^ 2) := by
  by_cases hz : (15 / 2 : ℝ) ≤ |z|
  · have hmax : max 3 (2 * |z| - 12) = 2 * |z| - 12 := max_eq_right (by linarith)
    rw [hmax]
    exact su2_tilted_s3_poincare_linear_growth_abs hz hf_deriv hf'_cont
  · push Not at hz
    have hmax : max 3 (2 * |z| - 12) = 3 := max_eq_left (by linarith)
    rw [hmax]
    exact su2_tilted_s3_poincare_uniform_three z hf_deriv hf'_cont

/-- Measure-theoretic formulation of Theorem 4 for `s3TiltedMeasure z`. -/
theorem su2_tilted_s3TiltedMeasure_poincare_all_z (z : ℝ)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Icc (-1 : ℝ) 1)) :
    probVariance (s3TiltedMeasure z) f ≤
      (1 / max 3 (2 * |z| - 12)) *
        ∫ x, (1 - x ^ 2) * (f' x) ^ 2 ∂(s3TiltedMeasure z) := by
  rw [probVariance_s3TiltedMeasure_eq, integral_s3TiltedMeasure_eq]
  have hgap : 0 < max 3 (2 * |z| - 12) := lt_of_lt_of_le (by norm_num) (le_max_left 3 _)
  have hmain := su2_tilted_s3_poincare_all_z z hf_deriv hf'_cont
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hgap]
  exact hmain

/-- **Theorem 5a (`su2_tilted_s3_beats_holley_stroock`):**
    Our all-coupling spectral gap `max(3, 2|z| - 12)` strictly dominates the
    classical Holley–Stroock lower bound `3 * exp(-2 |z|)` for EVERY `z ≠ 0`. -/
theorem su2_tilted_s3_beats_holley_stroock {z : ℝ} (hz : z ≠ 0) :
    3 * Real.exp (-2 * |z|) < max 3 (2 * |z| - 12) := by
  have habs : 0 < |z| := abs_pos.mpr hz
  have hexp : Real.exp (-2 * |z|) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlt3 : 3 * Real.exp (-2 * |z|) < 3 := by linarith
  exact lt_of_lt_of_le hlt3 (le_max_left 3 _)

/-- **Theorem 5b (`su2_tilted_s3_linear_beats_three`):**
    For all `|z| > 15/2`, the linear branch strictly exceeds the uniform bound `3`. -/
theorem su2_tilted_s3_linear_beats_three {z : ℝ} (hz : (15 / 2 : ℝ) < |z|) :
    3 < 2 * |z| - 12 := by
  linarith

-- ============================================================================
-- Section 4: Part C — Full 3D Non-Class-Function Poincaré on S³ ≅ SU(2)
-- ============================================================================

section FullNonRadialS3Poincare

variable {Ω₂ : Type*} [MeasurableSpace Ω₂]

/-- **Theorem 6a (`su2_tilted_s3_full_nonradial_poincare_anisotropic`):**
    Exact anisotropic full-3D (non-class-function) Poincaré inequality on the
    polar product space `[-1, 1] × Ω₂` (`S³ ≅ SU(2)` with `x = cos θ ∈ [-1, 1]`
    and angular `S²` slice `(Ω₂, μ_S2)` satisfying `S²`-Poincaré with `C = 1/2`,
    corresponding to `λ₁(S²) = 2`), proved via the Law of Total Variance
    (`S3PoincareTensorization.probVariance_prod_eq_add`) and Theorem 4. -/
theorem su2_tilted_s3_full_nonradial_poincare_anisotropic
    (z : ℝ) (μ_S2 : Measure Ω₂) [IsProbabilityMeasure μ_S2]
    {F Fx Γ_S2 : ℝ × Ω₂ → ℝ}
    (hF_int : Integrable F ((s3TiltedMeasure z).prod μ_S2))
    (hF2_int : Integrable (fun p => (F p) ^ 2) ((s3TiltedMeasure z).prod μ_S2))
    (hFbar_deriv : ∀ x ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun t => ∫ ω, F (t, ω) ∂μ_S2) (∫ ω, Fx (x, ω) ∂μ_S2) x)
    (hFbar'_cont : ContinuousOn (fun x => ∫ ω, Fx (x, ω) ∂μ_S2) (Icc (-1 : ℝ) 1))
    (hFx_int_slice : ∀ x ∈ Icc (-1 : ℝ) 1, Integrable (fun ω => Fx (x, ω)) μ_S2)
    (hFx2_int_slice : ∀ x ∈ Icc (-1 : ℝ) 1, Integrable (fun ω => (Fx (x, ω)) ^ 2) μ_S2)
    (hRad_int : Integrable (fun p : ℝ × Ω₂ => (1 - p.1 ^ 2) * (Fx p) ^ 2)
      ((s3TiltedMeasure z).prod μ_S2))
    (hAng_int : Integrable Γ_S2 ((s3TiltedMeasure z).prod μ_S2))
    (hS2_poincare : ∀ x ∈ Icc (-1 : ℝ) 1,
      probVariance μ_S2 (fun ω => F (x, ω)) ≤ (1 / 2 : ℝ) * ∫ ω, Γ_S2 (x, ω) ∂μ_S2) :
    probVariance ((s3TiltedMeasure z).prod μ_S2) F ≤
      (1 / max 3 (2 * |z| - 12)) *
        (∫ p, (1 - p.1 ^ 2) * (Fx p) ^ 2 ∂((s3TiltedMeasure z).prod μ_S2)) +
      (1 / 2 : ℝ) * (∫ p, Γ_S2 p ∂((s3TiltedMeasure z).prod μ_S2)) := by
  letI : IsProbabilityMeasure (s3TiltedMeasure z) := isProbabilityMeasure_s3TiltedMeasure z
  rw [probVariance_prod_eq_add (s3TiltedMeasure z) μ_S2 hF_int hF2_int]
  -- 1. Angular term: `E_{ν_z}[Var_{μ_S2}(F(x, ·))] ≤ (1/2) * E_{ν_z × μ_S2}[Γ_S2]`
  have hAng_term :
      (∫ x, probVariance μ_S2 (fun ω => F (x, ω)) ∂(s3TiltedMeasure z)) ≤
        (1 / 2 : ℝ) * (∫ p, Γ_S2 p ∂((s3TiltedMeasure z).prod μ_S2)) := by
    have hvar_int : Integrable (fun x => probVariance μ_S2 (fun ω => F (x, ω)))
        (s3TiltedMeasure z) := by
      have hdom : Integrable (fun x => ∫ ω, (F (x, ω)) ^ 2 ∂μ_S2) (s3TiltedMeasure z) :=
        hF2_int.integral_prod_left
      have hg2 : Integrable (fun x => (∫ ω, F (x, ω) ∂μ_S2) ^ 2) (s3TiltedMeasure z) :=
        integrable_sq_integral_prod_left (s3TiltedMeasure z) μ_S2 hF_int hF2_int
      have hvar_ae : (fun x => probVariance μ_S2 (fun ω => F (x, ω))) =ᵐ[s3TiltedMeasure z]
          (fun x => (∫ ω, (F (x, ω)) ^ 2 ∂μ_S2) - (∫ ω, F (x, ω) ∂μ_S2) ^ 2) := by
        filter_upwards [hF_int.prod_right_ae, hF2_int.prod_right_ae] with x hx1 hx2
        exact probVariance_eq_integral_sq_sub_sq_integral μ_S2 hx1 hx2
      exact (hdom.sub hg2).congr hvar_ae.symm
    have hmono :
        (∫ x, probVariance μ_S2 (fun ω => F (x, ω)) ∂(s3TiltedMeasure z)) ≤
          ∫ x, ((1 / 2 : ℝ) * ∫ ω, Γ_S2 (x, ω) ∂μ_S2) ∂(s3TiltedMeasure z) := by
      refine integral_mono_ae hvar_int (hAng_int.integral_prod_left.const_mul (1 / 2 : ℝ)) ?_
      filter_upwards [s3TiltedMeasure_ae_mem_Icc z] with x hx
      exact hS2_poincare x hx
    rw [integral_const_mul, ← integral_prod Γ_S2 hAng_int] at hmono
    exact hmono
  -- 2. Radial term: `Var_{ν_z}(Fbar) ≤ (1 / max 3 (2|z| - 12)) * E_{ν_z × μ_S2}[(1 - x²) Fx²]`
  have hRad_term :
      probVariance (s3TiltedMeasure z) (fun x => ∫ ω, F (x, ω) ∂μ_S2) ≤
        (1 / max 3 (2 * |z| - 12)) *
          (∫ p, (1 - p.1 ^ 2) * (Fx p) ^ 2 ∂((s3TiltedMeasure z).prod μ_S2)) := by
    have h1 := su2_tilted_s3TiltedMeasure_poincare_all_z z hFbar_deriv hFbar'_cont
    have hgap_pos : 0 < max 3 (2 * |z| - 12) :=
      lt_of_lt_of_le (by norm_num) (le_max_left 3 _)
    have hLHS_int : Integrable (fun x => (1 - x ^ 2) * (∫ ω, Fx (x, ω) ∂μ_S2) ^ 2)
        (s3TiltedMeasure z) :=
      integrable_s3TiltedMeasure_of_continuousOn z
        (((continuous_const.sub (continuous_pow 2)).continuousOn).mul (hFbar'_cont.pow 2))
    have hjensen :
        (∫ x, (1 - x ^ 2) * (∫ ω, Fx (x, ω) ∂μ_S2) ^ 2 ∂(s3TiltedMeasure z)) ≤
          ∫ x, (∫ ω, (1 - x ^ 2) * (Fx (x, ω)) ^ 2 ∂μ_S2) ∂(s3TiltedMeasure z) := by
      refine integral_mono_ae hLHS_int hRad_int.integral_prod_left ?_
      filter_upwards [s3TiltedMeasure_ae_mem_Icc z] with x hx
      have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (prob_integral_sq_le μ_S2 (hFx_int_slice x hx) (hFx2_int_slice x hx)) h1mx2
    rw [← integral_prod (fun p : ℝ × Ω₂ => (1 - p.1 ^ 2) * (Fx p) ^ 2) hRad_int] at hjensen
    exact le_trans h1 (mul_le_mul_of_nonneg_left hjensen (div_nonneg zero_le_one hgap_pos.le))
  linarith

/-- **Theorem 6b (`su2_tilted_s3_full_nonradial_poincare`):**
    **Headline All-Coupling Uniform Full-3D Non-Class-Function Poincaré Inequality on
    `S³ ≅ SU(2)` with Constant `C = 1/2` for EVERY `z ∈ ℝ`:**
    Because `1 / max 3 (2 |z| - 12) ≤ 1 / 3 < 1 / 2` and `1 ≤ 1 / (1 - x²)` on `(-1, 1)`,
    `Var_{ν_z × μ_S2}(F) ≤ (1 / 2) * E_{ν_z × μ_S2}[(1 - x²) (∂_x F)² + Γ_S2(F) / (1 - x²)]`
    uniformly for ALL `z ∈ ℝ`. -/
theorem su2_tilted_s3_full_nonradial_poincare
    (z : ℝ) (μ_S2 : Measure Ω₂) [IsProbabilityMeasure μ_S2]
    {F Fx Γ_S2 : ℝ × Ω₂ → ℝ}
    (hF_int : Integrable F ((s3TiltedMeasure z).prod μ_S2))
    (hF2_int : Integrable (fun p => (F p) ^ 2) ((s3TiltedMeasure z).prod μ_S2))
    (hFbar_deriv : ∀ x ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun t => ∫ ω, F (t, ω) ∂μ_S2) (∫ ω, Fx (x, ω) ∂μ_S2) x)
    (hFbar'_cont : ContinuousOn (fun x => ∫ ω, Fx (x, ω) ∂μ_S2) (Icc (-1 : ℝ) 1))
    (hFx_int_slice : ∀ x ∈ Icc (-1 : ℝ) 1, Integrable (fun ω => Fx (x, ω)) μ_S2)
    (hFx2_int_slice : ∀ x ∈ Icc (-1 : ℝ) 1, Integrable (fun ω => (Fx (x, ω)) ^ 2) μ_S2)
    (hRad_int : Integrable (fun p : ℝ × Ω₂ => (1 - p.1 ^ 2) * (Fx p) ^ 2)
      ((s3TiltedMeasure z).prod μ_S2))
    (hAng_int : Integrable Γ_S2 ((s3TiltedMeasure z).prod μ_S2))
    (hAngMetric_int : Integrable (fun p : ℝ × Ω₂ => Γ_S2 p / (1 - p.1 ^ 2))
      ((s3TiltedMeasure z).prod μ_S2))
    (hΓ_nonneg : ∀ p, 0 ≤ Γ_S2 p)
    (hS2_poincare : ∀ x ∈ Icc (-1 : ℝ) 1,
      probVariance μ_S2 (fun ω => F (x, ω)) ≤ (1 / 2 : ℝ) * ∫ ω, Γ_S2 (x, ω) ∂μ_S2) :
    probVariance ((s3TiltedMeasure z).prod μ_S2) F ≤
      (1 / 2 : ℝ) *
        ∫ p, ((1 - p.1 ^ 2) * (Fx p) ^ 2 + Γ_S2 p / (1 - p.1 ^ 2))
          ∂((s3TiltedMeasure z).prod μ_S2) := by
  letI : IsProbabilityMeasure (s3TiltedMeasure z) := isProbabilityMeasure_s3TiltedMeasure z
  have haniso := su2_tilted_s3_full_nonradial_poincare_anisotropic z μ_S2
    hF_int hF2_int hFbar_deriv hFbar'_cont hFx_int_slice hFx2_int_slice
    hRad_int hAng_int hS2_poincare
  -- `1 / max 3 (2|z| - 12) ≤ 1 / 2`
  have hcoeff : (1 : ℝ) / max 3 (2 * |z| - 12) ≤ 1 / 2 := by
    have hge : (2 : ℝ) ≤ max 3 (2 * |z| - 12) := le_trans (by norm_num) (le_max_left 3 _)
    exact one_div_le_one_div_of_le (by norm_num) hge
  -- Radial integral is nonnegative
  have hRad_nn : 0 ≤ ∫ p, (1 - p.1 ^ 2) * (Fx p) ^ 2 ∂((s3TiltedMeasure z).prod μ_S2) := by
    refine integral_nonneg_of_ae ?_
    have hIcc_prod : ∀ᵐ p : ℝ × Ω₂ ∂((s3TiltedMeasure z).prod μ_S2), p.1 ∈ Icc (-1 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Icc z)
    filter_upwards [hIcc_prod] with p hp
    have h1mx2 : 0 ≤ 1 - p.1 ^ 2 := by nlinarith [hp.1, hp.2]
    exact mul_nonneg h1mx2 (sq_nonneg _)
  -- `Γ_S2 p ≤ Γ_S2 p / (1 - p.1 ^ 2)` a.e. since `0 < 1 - p.1 ^ 2 ≤ 1` on `(-1, 1)`
  have hAng_le : ∫ p, Γ_S2 p ∂((s3TiltedMeasure z).prod μ_S2) ≤
      ∫ p, Γ_S2 p / (1 - p.1 ^ 2) ∂((s3TiltedMeasure z).prod μ_S2) := by
    refine integral_mono_ae hAng_int hAngMetric_int ?_
    have hIoo_prod : ∀ᵐ p : ℝ × Ω₂ ∂((s3TiltedMeasure z).prod μ_S2), p.1 ∈ Ioo (-1 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Ioo z)
    filter_upwards [hIoo_prod] with p hp
    have hpos : 0 < 1 - p.1 ^ 2 := by nlinarith [hp.1, hp.2]
    have hle1 : 1 - p.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.1]
    rw [le_div_iff₀ hpos]
    nlinarith [hΓ_nonneg p]
  rw [integral_add hRad_int hAngMetric_int]
  have hstep1 : (1 / max 3 (2 * |z| - 12)) *
      (∫ p, (1 - p.1 ^ 2) * (Fx p) ^ 2 ∂((s3TiltedMeasure z).prod μ_S2)) ≤
      (1 / 2 : ℝ) * (∫ p, (1 - p.1 ^ 2) * (Fx p) ^ 2 ∂((s3TiltedMeasure z).prod μ_S2)) :=
    mul_le_mul_of_nonneg_right hcoeff hRad_nn
  linarith

end FullNonRadialS3Poincare

-- ============================================================================
-- Section 5: Explicit Axiom Audit
-- ============================================================================

#print axioms chen_wang_s3_weighted_poincare
#print axioms su2_tilted_s3_poincare_uniform_three
#print axioms su2_tilted_s3_poincare_linear_growth
#print axioms su2_tilted_s3_poincare_linear_growth_abs
#print axioms su2_tilted_s3_poincare_all_z
#print axioms su2_tilted_s3TiltedMeasure_poincare_all_z
#print axioms su2_tilted_s3_beats_holley_stroock
#print axioms su2_tilted_s3_full_nonradial_poincare_anisotropic
#print axioms su2_tilted_s3_full_nonradial_poincare

end MathIR.YM.SU2TiltedS3AllCouplingSpectralGap
