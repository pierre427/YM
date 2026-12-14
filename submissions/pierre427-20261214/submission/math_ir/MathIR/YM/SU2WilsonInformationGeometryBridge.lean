/-
  MathIR/YM/SU2WilsonInformationGeometryBridge.lean
  -------------------------------------------------
  Continuous `S³` (`SU(2)`) Information Geometry, Fisher Susceptibility,
  Strict Monotonicity of the Physical Bessel Ratio `I₂(z)/I₁(z)`, and
  Continuous Effective-Action Perturbation Control (`V_eff = V_elem + R_Λ`)
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero warnings,
  standard axioms only).

  Works directly on the continuous Lebesgue single-link `SU(2) ≅ S³` tilted
  Wilson measure `s3Weight z x := Real.exp (z * x) * Real.sqrt (1 - x ^ 2)` on
  `[-1, 1]` from `MathIR.YM.ContinuousS3IntegralBridge`, reusing `s3Weight`,
  `s3Moment`, `s3Moment_zero_pos`, and `s3Moment_sd_base` with zero duplication.

  What this module establishes (proved in Lean with Mathlib):
  1. **Continuous `S³` Log-Partition Derivatives & Fisher Susceptibility:**
     - `hasDerivAt_s3Moment`: for every `k : ℕ` and `z : ℝ`,
       `HasDerivAt (fun t => s3Moment t k) (s3Moment z (k + 1)) z`, proved by
       differentiation under the Lebesgue interval integral on `[-1, 1]`.
     - `hasDerivAt_s3Moment_zero` & `hasDerivAt_s3Moment_one`: `k = 0, 1` specializations.
     - `hasDerivAt_log_s3Moment_zero`:
       `HasDerivAt (fun t => Real.log (s3Moment t 0)) (s3Moment z 1 / s3Moment z 0) z`.
     - `s3_variance_pos`: strict positivity of the continuous `SU(2)` single-link
       variance `0 < (s3Moment z 2 / s3Moment z 0) - (s3Moment z 1 / s3Moment z 0) ^ 2`
       for all `z : ℝ`.
     - `hasDerivAt_s3_mean_eq_var`:
       `HasDerivAt (fun t => s3Moment t 1 / s3Moment t 0) ((s3Moment z 2 / s3Moment z 0) - (s3Moment z 1 / s3Moment z 0) ^ 2) z`.
     - `s3_mean_strictMono`: `StrictMono (fun z => s3Moment z 1 / s3Moment z 0)` on `ℝ`.
     - `s3_var_eq_sd_closed_form`: for `z ≠ 0`,
       `(s3Moment z 2 / s3Moment z 0) - (s3Moment z 1 / s3Moment z 0) ^ 2 = 1 - (3 / z) * (s3Moment z 1 / s3Moment z 0) - (s3Moment z 1 / s3Moment z 0) ^ 2`.
  2. **Continuous `SU(2)` Effective-Action Perturbation Control (`V_eff = V_elem + R_Λ`):**
     - `s3Expect`, `s3PerturbedZ`, `s3PerturbedExpect`, `s3PerturbedKL`.
     - `s3_jensen_free_energy_lower`: `s3Expect z R ≤ Real.log (s3PerturbedZ z R / s3Moment z 0)`.
     - `s3_perturbed_free_energy_sandwich`:
       `a ≤ Real.log (s3PerturbedZ z R / s3Moment z 0) ∧ Real.log (s3PerturbedZ z R / s3Moment z 0) ≤ b`.
     - `s3_perturbed_kl_nonneg`: `0 ≤ s3PerturbedKL z R`.
     - `s3_perturbed_kl_le_osc`: `s3PerturbedKL z R ≤ b - a`.
     - `s3_perturbed_expect_sub_le`: for continuous `f` with `|f x| ≤ M` on `[-1, 1]`,
       `|s3PerturbedExpect z R f - s3Expect z f| ≤ M * (Real.exp (b - a) - 1)`.
     - `s3_perturbed_kl_le_half_osc_exp_sub_one`: sharper small-oscillation quadratic-order
       bound `s3PerturbedKL z R ≤ ((b - a) / 2) * (Real.exp (b - a) - 1)`.

  `what_it_does_not_establish`:
  - Operates on the single-link continuous `SU(2) ≅ S³` tilted Wilson measure and
    arbitrary continuous bounded additive remainders `R` on `[-1, 1]`; does NOT yet
    bound the multi-link / six-staple external remainder oscillation `b - a` of `R_Λ`
    uniformly in lattice volume `Λ`, nor establish a multi-link lattice mass gap or
    continuum Yang–Mills limit (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge

open MeasureTheory Set
open MathIR.YM.ContinuousS3IntegralBridge

namespace MathIR.YM.SU2WilsonInformationGeometryBridge

-- ============================================================================
-- Section 1: Continuous `S³` Log-Partition Derivatives & Fisher Susceptibility
-- ============================================================================

/-- **Differentiation Under the Continuous `S³` Interval Integral (all `k : ℕ`, all `z : ℝ`):**
    `d/dz s3Moment z k = s3Moment z (k + 1)`. -/
theorem hasDerivAt_s3Moment (k : ℕ) (z : ℝ) :
    HasDerivAt (fun t : ℝ => s3Moment t k) (s3Moment z (k + 1)) z := by
  let F : ℝ → ℝ → ℝ := fun t x => x ^ k * s3Weight t x
  let F' : ℝ → ℝ → ℝ := fun t x => x ^ (k + 1) * s3Weight t x
  let bound : ℝ → ℝ := fun _ => Real.exp (|z| + 1)
  have hs : Ioo (z - 1) (z + 1) ∈ nhds z := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ t in nhds z,
      AEStronglyMeasurable (F t) (volume.restrict (uIoc (-1 : ℝ) 1)) := by
    refine Filter.Eventually.of_forall fun t => ?_
    exact ((continuous_pow k).mul (s3Weight_continuous t)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z) volume (-1) 1 :=
    s3Moment_integrable z k (-1) 1
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (uIoc (-1 : ℝ) 1)) :=
    ((continuous_pow (k + 1)).mul (s3Weight_continuous z)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, x ∈ uIoc (-1 : ℝ) 1 →
      ∀ t ∈ Ioo (z - 1) (z + 1), ‖F' t x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x hx t ht => ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨le_of_lt hx.1, hx.2⟩
    have ht_abs : |t| ≤ |z| + 1 := by
      rw [abs_le]
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz]; constructor <;> linarith [ht.1, ht.2]
      · rw [abs_of_nonpos hz]; constructor <;> linarith [ht.1, ht.2]
    have htx : t * x ≤ |z| + 1 := by
      calc
        t * x ≤ |t * x| := le_abs_self _
        _ = |t| * |x| := abs_mul t x
        _ ≤ (|z| + 1) * 1 := mul_le_mul ht_abs hx_abs (abs_nonneg x) (by positivity)
        _ = |z| + 1 := mul_one _
    have hexp_le : Real.exp (t * x) ≤ Real.exp (|z| + 1) := Real.exp_le_exp.mpr htx
    have hsqrt_le : Real.sqrt (1 - x ^ 2) ≤ 1 := by
      calc
        Real.sqrt (1 - x ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
        _ = 1 := Real.sqrt_one
    have hpow_le : |x| ^ (k + 1) ≤ 1 := pow_le_one₀ (abs_nonneg x) hx_abs
    have hw_le : s3Weight t x ≤ Real.exp (|z| + 1) := by
      unfold s3Weight
      calc
        Real.exp (t * x) * Real.sqrt (1 - x ^ 2)
            ≤ Real.exp (|z| + 1) * 1 :=
              mul_le_mul hexp_le hsqrt_le (Real.sqrt_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (|z| + 1) := mul_one _
    show ‖x ^ (k + 1) * s3Weight t x‖ ≤ Real.exp (|z| + 1)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (s3Weight_nonneg t x)]
    calc
      |x| ^ (k + 1) * s3Weight t x
          ≤ 1 * Real.exp (|z| + 1) :=
            mul_le_mul hpow_le hw_le (s3Weight_nonneg t x) zero_le_one
      _ = Real.exp (|z| + 1) := one_mul _
  have hbound_int : IntervalIntegrable bound volume (-1) 1 :=
    continuous_const.intervalIntegrable (-1) 1
  have h_diff : ∀ᵐ x ∂volume, x ∈ uIoc (-1 : ℝ) 1 →
      ∀ t ∈ Ioo (z - 1) (z + 1), HasDerivAt (fun s => F s x) (F' t x) t := by
    refine Filter.Eventually.of_forall fun x _ t _ => ?_
    have hlin : HasDerivAt (fun s : ℝ => s * x) x t := by
      simpa using (hasDerivAt_id t).mul_const x
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (s * x)) (Real.exp (t * x) * x) t :=
      hlin.exp
    have hw : HasDerivAt (fun s : ℝ => s3Weight s x) (x * s3Weight t x) t := by
      have h := hexp.mul_const (Real.sqrt (1 - x ^ 2))
      have heq : (Real.exp (t * x) * x) * Real.sqrt (1 - x ^ 2) = x * s3Weight t x := by
        unfold s3Weight; ring
      rw [heq] at h
      exact h
    have hF : HasDerivAt (fun s : ℝ => F s x) (x ^ k * (x * s3Weight t x)) t :=
      hw.const_mul (x ^ k)
    convert hF using 1
    simp only [F', pow_succ]
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

/-- First derivative of the continuous `S³` partition function `z ↦ s3Moment z 0`. -/
theorem hasDerivAt_s3Moment_zero (z : ℝ) :
    HasDerivAt (fun t : ℝ => s3Moment t 0) (s3Moment z 1) z :=
  hasDerivAt_s3Moment 0 z

/-- First derivative of the continuous `S³` first moment `z ↦ s3Moment z 1`. -/
theorem hasDerivAt_s3Moment_one (z : ℝ) :
    HasDerivAt (fun t : ℝ => s3Moment t 1) (s3Moment z 2) z :=
  hasDerivAt_s3Moment 1 z

/-- First derivative of the continuous `S³` log-partition function `z ↦ log (s3Moment z 0)`
    equals the physical Bessel ratio `s3Moment z 1 / s3Moment z 0` (`I₂(z)/I₁(z)`). -/
theorem hasDerivAt_log_s3Moment_zero (z : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (s3Moment t 0)) (s3Moment z 1 / s3Moment z 0) z :=
  (hasDerivAt_s3Moment_zero z).log (ne_of_gt (s3Moment_zero_pos z))

/-- **Strict Positivity of Continuous `SU(2)` Single-Link Variance (Fisher Susceptibility):**
    For every `z : ℝ`, `0 < (s3Moment z 2 / s3Moment z 0) - (s3Moment z 1 / s3Moment z 0) ^ 2`. -/
theorem s3_variance_pos (z : ℝ) :
    0 < (s3Moment z 2 / s3Moment z 0) - (s3Moment z 1 / s3Moment z 0) ^ 2 := by
  set μ : ℝ := s3Moment z 1 / s3Moment z 0
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hm0_ne : s3Moment z 0 ≠ 0 := ne_of_gt hm0
  have hcont : Continuous (fun x : ℝ => (x - μ) ^ 2 * s3Weight z x) :=
    ((continuous_id.sub continuous_const).pow 2).mul (s3Weight_continuous z)
  have hpos_int : 0 < ∫ x in (-1 : ℝ)..1, (x - μ) ^ 2 * s3Weight z x := by
    refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
      hcont.continuousOn (fun x _ => mul_nonneg (sq_nonneg _) (s3Weight_nonneg z x)) ?_
    by_cases hμ : μ = 0
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hsq : 0 < ((1 / 2 : ℝ) - μ) ^ 2 := by rw [hμ]; norm_num
      exact mul_pos hsq (s3Weight_pos z (1 / 2) ⟨by norm_num, by norm_num⟩)
    · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hsq : 0 < ((0 : ℝ) - μ) ^ 2 := by
        have hne : (0 : ℝ) - μ ≠ 0 := by intro h; exact hμ (by linarith)
        exact sq_pos_of_ne_zero hne
      exact mul_pos hsq (s3Weight_pos z 0 ⟨by norm_num, by norm_num⟩)
  have hexpand :
      (∫ x in (-1 : ℝ)..1, (x - μ) ^ 2 * s3Weight z x) =
        s3Moment z 2 - 2 * μ * s3Moment z 1 + μ ^ 2 * s3Moment z 0 := by
    have hpt : ∀ x : ℝ, (x - μ) ^ 2 * s3Weight z x =
        (x ^ 2 * s3Weight z x - (2 * μ) * (x ^ 1 * s3Weight z x)) +
          μ ^ 2 * (x ^ 0 * s3Weight z x) := by
      intro x; ring
    simp_rw [hpt]
    have i0 := (s3Moment_integrable z 0 (-1) 1).const_mul (μ ^ 2)
    have i1 := (s3Moment_integrable z 1 (-1) 1).const_mul (2 * μ)
    have i2 := s3Moment_integrable z 2 (-1) 1
    rw [intervalIntegral.integral_add (i2.sub i1) i0,
        intervalIntegral.integral_sub i2 i1,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rfl
  rw [hexpand] at hpos_int
  have hdiv : 0 < (s3Moment z 2 - 2 * μ * s3Moment z 1 + μ ^ 2 * s3Moment z 0) / s3Moment z 0 :=
    div_pos hpos_int hm0
  have hident :
      (s3Moment z 2 - 2 * μ * s3Moment z 1 + μ ^ 2 * s3Moment z 0) / s3Moment z 0 =
        (s3Moment z 2 / s3Moment z 0) - μ ^ 2 := by
    simp only [μ]
    field_simp [hm0_ne]
    ring
  rw [hident] at hdiv
  exact hdiv

/-- **Continuous `S³` Fisher Information / Susceptibility Identity:**
    `d/dz (s3Moment z 1 / s3Moment z 0) = Var_z(x) = s3Moment z 2 / s3Moment z 0 - (s3Moment z 1 / s3Moment z 0) ^ 2`. -/
theorem hasDerivAt_s3_mean_eq_var (z : ℝ) :
    HasDerivAt (fun t : ℝ => s3Moment t 1 / s3Moment t 0)
      ((s3Moment z 2 / s3Moment z 0) - (s3Moment z 1 / s3Moment z 0) ^ 2) z := by
  have hm0_ne : s3Moment z 0 ≠ 0 := ne_of_gt (s3Moment_zero_pos z)
  have hdiv := (hasDerivAt_s3Moment_one z).fun_div (hasDerivAt_s3Moment_zero z) hm0_ne
  have heq :
      (s3Moment z 2 * s3Moment z 0 - s3Moment z 1 * s3Moment z 1) / s3Moment z 0 ^ 2 =
        (s3Moment z 2 / s3Moment z 0) - (s3Moment z 1 / s3Moment z 0) ^ 2 := by
    field_simp [hm0_ne]
  rwa [heq] at hdiv

/-- **Strict Monotonicity of the Physical Bessel Ratio `I₂(z)/I₁(z)` on `ℝ`:**
    `z ↦ s3Moment z 1 / s3Moment z 0` is strictly increasing on all of `ℝ`. -/
theorem s3_mean_strictMono : StrictMono (fun z : ℝ => s3Moment z 1 / s3Moment z 0) := by
  refine strictMono_of_deriv_pos fun z => ?_
  rw [(hasDerivAt_s3_mean_eq_var z).deriv]
  exact s3_variance_pos z

/-- **Exact Schwinger–Dyson Susceptibility Closed Form (`z ≠ 0`):**
    `Var_z(x) = 1 - (3 / z) * u(z) - u(z)^2`, where `u(z) = s3Moment z 1 / s3Moment z 0`. -/
theorem s3_var_eq_sd_closed_form {z : ℝ} (hz : z ≠ 0) :
    (s3Moment z 2 / s3Moment z 0) - (s3Moment z 1 / s3Moment z 0) ^ 2 =
      1 - (3 / z) * (s3Moment z 1 / s3Moment z 0) - (s3Moment z 1 / s3Moment z 0) ^ 2 := by
  have hm0_ne : s3Moment z 0 ≠ 0 := ne_of_gt (s3Moment_zero_pos z)
  have hsd := s3Moment_sd_base z
  have hm2 : s3Moment z 2 / s3Moment z 0 = 1 - (3 / z) * (s3Moment z 1 / s3Moment z 0) := by
    field_simp [hz, hm0_ne]
    linarith
  rw [hm2]

-- ============================================================================
-- Section 2: Continuous `SU(2)` Effective-Action Perturbation Control
--            (`V_eff = V_elem + R_Λ`, Priority B)
-- ============================================================================

/-- Unperturbed continuous `S³` expectation `𝔼_z[f] = (∫_{-1}^1 f(x) w_z(x) dx) / Z_z`. -/
noncomputable def s3Expect (z : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..1, f x * s3Weight z x) / s3Moment z 0

/-- Perturbed continuous `S³` partition function under additive effective-action
    remainder `R`: `Z_{z, R} = ∫_{-1}^1 exp(R(x)) w_z(x) dx`. -/
noncomputable def s3PerturbedZ (z : ℝ) (R : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, Real.exp (R x) * s3Weight z x

/-- Perturbed continuous `S³` expectation under `R`:
    `𝔼_{z, R}[f] = (∫_{-1}^1 f(x) exp(R(x)) w_z(x) dx) / Z_{z, R}`. -/
noncomputable def s3PerturbedExpect (z : ℝ) (R f : ℝ → ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..1, f x * Real.exp (R x) * s3Weight z x) / s3PerturbedZ z R

/-- Exact continuous Kullback–Leibler divergence `D_KL(ν_{z, R} ‖ ν_z)`:
    `𝔼_{z, R}[R] - log (Z_{z, R} / Z_z)`. -/
noncomputable def s3PerturbedKL (z : ℝ) (R : ℝ → ℝ) : ℝ :=
  s3PerturbedExpect z R R - Real.log (s3PerturbedZ z R / s3Moment z 0)

/-- The perturbed partition function `s3PerturbedZ z R` is strictly positive for any
    `R` continuous on `[-1, 1]`. -/
theorem s3PerturbedZ_pos (z : ℝ) {R : ℝ → ℝ} (hR : ContinuousOn R (Icc (-1 : ℝ) 1)) :
    0 < s3PerturbedZ z R := by
  unfold s3PerturbedZ
  have hcont : ContinuousOn (fun x => Real.exp (R x) * s3Weight z x) (Icc (-1 : ℝ) 1) :=
    (Real.continuous_exp.comp_continuousOn hR).mul (s3Weight_continuous z).continuousOn
  refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hcont
    (fun x _ => mul_nonneg (Real.exp_pos _).le (s3Weight_nonneg z x)) ?_
  refine ⟨0, ⟨by norm_num, by norm_num⟩,
    mul_pos (Real.exp_pos _) (s3Weight_pos z 0 ⟨by norm_num, by norm_num⟩)⟩

private lemma s3PerturbedZ_integrable (z : ℝ) {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun x => Real.exp (R x) * s3Weight z x) volume (-1) 1 := by
  have hcont : ContinuousOn (fun x => Real.exp (R x) * s3Weight z x) (uIcc (-1 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (Real.continuous_exp.comp_continuousOn hR).mul (s3Weight_continuous z).continuousOn
  exact hcont.intervalIntegrable

private lemma s3Perturbed_integrable (z : ℝ) {R f : ℝ → ℝ}
    (hR : ContinuousOn R (Icc (-1 : ℝ) 1)) (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun x => f x * Real.exp (R x) * s3Weight z x) volume (-1) 1 := by
  have hcont : ContinuousOn (fun x => f x * Real.exp (R x) * s3Weight z x) (uIcc (-1 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (hf.mul (Real.continuous_exp.comp_continuousOn hR)).mul
      (s3Weight_continuous z).continuousOn
  exact hcont.intervalIntegrable

private lemma s3Unperturbed_integrable (z : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun x => f x * s3Weight z x) volume (-1) 1 := by
  have hcont : ContinuousOn (fun x => f x * s3Weight z x) (uIcc (-1 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hf.mul (s3Weight_continuous z).continuousOn
  exact hcont.intervalIntegrable

/-- **Exact Continuous Gibbs/Jensen Free-Energy Lower Bound:**
    `𝔼_z[R] ≤ log (Z_{z, R} / Z_z)` for every continuous `R` on `[-1, 1]`. -/
theorem s3_jensen_free_energy_lower (z : ℝ) {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc (-1 : ℝ) 1)) :
    s3Expect z R ≤ Real.log (s3PerturbedZ z R / s3Moment z 0) := by
  set μR : ℝ := s3Expect z R
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hm0_ne : s3Moment z 0 ≠ 0 := ne_of_gt hm0
  have hZ_pos : 0 < s3PerturbedZ z R := s3PerturbedZ_pos z hR
  have hle_int :
      (∫ x in (-1 : ℝ)..1, (1 + (R x - μR)) * s3Weight z x) ≤
        ∫ x in (-1 : ℝ)..1, Real.exp (-μR) * (Real.exp (R x) * s3Weight z x) := by
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (s3Unperturbed_integrable z (continuousOn_const.add (hR.sub continuousOn_const)))
      ((s3PerturbedZ_integrable z hR).const_mul (Real.exp (-μR))) ?_
    intro x _
    have h1 : 1 + (R x - μR) ≤ Real.exp (R x - μR) := by
      linarith [Real.add_one_le_exp (R x - μR)]
    have h2 : Real.exp (R x - μR) = Real.exp (-μR) * Real.exp (R x) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2] at h1
    calc
      (1 + (R x - μR)) * s3Weight z x
          ≤ (Real.exp (-μR) * Real.exp (R x)) * s3Weight z x :=
            mul_le_mul_of_nonneg_right h1 (s3Weight_nonneg z x)
      _ = Real.exp (-μR) * (Real.exp (R x) * s3Weight z x) := by ring
  have hlhs :
      (∫ x in (-1 : ℝ)..1, (1 + (R x - μR)) * s3Weight z x) = s3Moment z 0 := by
    have hpt : ∀ x : ℝ, (1 + (R x - μR)) * s3Weight z x =
        (1 - μR) * (x ^ 0 * s3Weight z x) + R x * s3Weight z x := by
      intro x; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add
          ((s3Moment_integrable z 0 (-1) 1).const_mul (1 - μR))
          (s3Unperturbed_integrable z hR),
        intervalIntegral.integral_const_mul]
    have hR_int : (∫ x in (-1 : ℝ)..1, R x * s3Weight z x) = μR * s3Moment z 0 := by
      simp only [μR, s3Expect]
      field_simp [hm0_ne]
    change (1 - μR) * s3Moment z 0 + (∫ x in (-1 : ℝ)..1, R x * s3Weight z x) = s3Moment z 0
    rw [hR_int]
    ring
  have hrhs :
      (∫ x in (-1 : ℝ)..1, Real.exp (-μR) * (Real.exp (R x) * s3Weight z x)) =
        Real.exp (-μR) * s3PerturbedZ z R := by
    rw [intervalIntegral.integral_const_mul]
    rfl
  rw [hlhs, hrhs] at hle_int
  have hexp_le : Real.exp μR ≤ s3PerturbedZ z R / s3Moment z 0 := by
    rw [le_div_iff₀ hm0]
    have hmul := mul_le_mul_of_nonneg_left hle_int (Real.exp_pos μR).le
    have hcancel : Real.exp μR * (Real.exp (-μR) * s3PerturbedZ z R) = s3PerturbedZ z R := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    linarith
  have hlog := Real.log_le_log (Real.exp_pos μR) hexp_le
  rwa [Real.log_exp] at hlog

/-- **Exact Continuous Free-Energy Sandwich (`V_eff = V_elem + R_Λ`):**
    If `a ≤ R(x) ≤ b` on `[-1, 1]`, then
    `a ≤ log (Z_{z, R} / Z_z) ≤ b`. -/
theorem s3_perturbed_free_energy_sandwich (z a b : ℝ) {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc (-1 : ℝ) 1))
    (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, a ≤ R x ∧ R x ≤ b) :
    a ≤ Real.log (s3PerturbedZ z R / s3Moment z 0) ∧
    Real.log (s3PerturbedZ z R / s3Moment z 0) ≤ b := by
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hZ_int := s3PerturbedZ_integrable z hR
  have hZ_lo : Real.exp a * s3Moment z 0 ≤ s3PerturbedZ z R := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      ((s3Moment_integrable z 0 (-1) 1).const_mul (Real.exp a)) hZ_int fun x hx => by
        have := Real.exp_le_exp.mpr (hbound x hx).1
        simpa [pow_zero, one_mul] using mul_le_mul_of_nonneg_right this (s3Weight_nonneg z x)
    rw [intervalIntegral.integral_const_mul] at h
    exact h
  have hZ_hi : s3PerturbedZ z R ≤ Real.exp b * s3Moment z 0 := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      hZ_int ((s3Moment_integrable z 0 (-1) 1).const_mul (Real.exp b)) fun x hx => by
        have := Real.exp_le_exp.mpr (hbound x hx).2
        simpa [pow_zero, one_mul] using mul_le_mul_of_nonneg_right this (s3Weight_nonneg z x)
    rw [intervalIntegral.integral_const_mul] at h
    exact h
  have hdiv_lo : Real.exp a ≤ s3PerturbedZ z R / s3Moment z 0 := (le_div_iff₀ hm0).mpr hZ_lo
  have hdiv_hi : s3PerturbedZ z R / s3Moment z 0 ≤ Real.exp b := (div_le_iff₀ hm0).mpr hZ_hi
  have hratio_pos : 0 < s3PerturbedZ z R / s3Moment z 0 := div_pos (s3PerturbedZ_pos z hR) hm0
  refine ⟨?_, ?_⟩
  · have h := Real.log_le_log (Real.exp_pos a) hdiv_lo
    rwa [Real.log_exp] at h
  · have h := Real.log_le_log hratio_pos hdiv_hi
    rwa [Real.log_exp] at h

/-- **Exact Continuous Gibbs' Inequality (`0 ≤ D_KL(ν_{z, R} ‖ ν_z)`):**
    For every continuous `R` on `[-1, 1]`, `0 ≤ s3PerturbedKL z R`. -/
theorem s3_perturbed_kl_nonneg (z : ℝ) {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc (-1 : ℝ) 1)) :
    0 ≤ s3PerturbedKL z R := by
  set L : ℝ := Real.log (s3PerturbedZ z R / s3Moment z 0)
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hm0_ne : s3Moment z 0 ≠ 0 := ne_of_gt hm0
  have hZ_pos : 0 < s3PerturbedZ z R := s3PerturbedZ_pos z hR
  have hexpL : Real.exp L = s3PerturbedZ z R / s3Moment z 0 :=
    Real.exp_log (div_pos hZ_pos hm0)
  have hle_int :
      (∫ x in (-1 : ℝ)..1, (1 + L - R x) * Real.exp (R x) * s3Weight z x) ≤
        ∫ x in (-1 : ℝ)..1, Real.exp L * (x ^ 0 * s3Weight z x) := by
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (s3Perturbed_integrable z hR ((continuousOn_const.add continuousOn_const).sub hR))
      ((s3Moment_integrable z 0 (-1) 1).const_mul (Real.exp L)) ?_
    intro x _
    have h1 : 1 + L - R x ≤ Real.exp (L - R x) := by
      linarith [Real.add_one_le_exp (L - R x)]
    have h2 : Real.exp (L - R x) * Real.exp (R x) = Real.exp L := by
      rw [← Real.exp_add]; ring_nf
    have h3 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (Real.exp_pos (R x)).le (s3Weight_nonneg z x))
    calc
      (1 + L - R x) * Real.exp (R x) * s3Weight z x
          = (1 + L - R x) * (Real.exp (R x) * s3Weight z x) := by ring
      _ ≤ Real.exp (L - R x) * (Real.exp (R x) * s3Weight z x) := h3
      _ = (Real.exp (L - R x) * Real.exp (R x)) * s3Weight z x := by ring
      _ = Real.exp L * (x ^ 0 * s3Weight z x) := by rw [h2]; ring
  have hlhs :
      (∫ x in (-1 : ℝ)..1, (1 + L - R x) * Real.exp (R x) * s3Weight z x) =
        (1 + L) * s3PerturbedZ z R - ∫ x in (-1 : ℝ)..1, R x * Real.exp (R x) * s3Weight z x := by
    have hpt : ∀ x : ℝ, (1 + L - R x) * Real.exp (R x) * s3Weight z x =
        (1 + L) * (Real.exp (R x) * s3Weight z x) - R x * Real.exp (R x) * s3Weight z x := by
      intro x; ring
    simp_rw [hpt]
    have hZ_int := s3PerturbedZ_integrable z hR
    rw [intervalIntegral.integral_sub (hZ_int.const_mul (1 + L))
          (s3Perturbed_integrable z hR hR),
        intervalIntegral.integral_const_mul]
    rfl
  have hrhs :
      (∫ x in (-1 : ℝ)..1, Real.exp L * (x ^ 0 * s3Weight z x)) = s3PerturbedZ z R := by
    rw [intervalIntegral.integral_const_mul]
    change Real.exp L * s3Moment z 0 = s3PerturbedZ z R
    rw [hexpL]
    field_simp [hm0_ne]
  rw [hlhs, hrhs] at hle_int
  have hL_le : L * s3PerturbedZ z R ≤ ∫ x in (-1 : ℝ)..1, R x * Real.exp (R x) * s3Weight z x := by
    linarith
  have hdiv : L ≤ s3PerturbedExpect z R R := (le_div_iff₀ hZ_pos).mpr hL_le
  unfold s3PerturbedKL
  linarith

/-- **Continuous KL Upper Bound by Oscillation (`D_KL(ν_{z, R} ‖ ν_z) ≤ b - a`):**
    If `a ≤ R(x) ≤ b` on `[-1, 1]`, then `s3PerturbedKL z R ≤ b - a`. -/
theorem s3_perturbed_kl_le_osc (z a b : ℝ) {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc (-1 : ℝ) 1))
    (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, a ≤ R x ∧ R x ≤ b) :
    s3PerturbedKL z R ≤ b - a := by
  have hZ_pos : 0 < s3PerturbedZ z R := s3PerturbedZ_pos z hR
  have hZ_int := s3PerturbedZ_integrable z hR
  have hE_le : s3PerturbedExpect z R R ≤ b := by
    unfold s3PerturbedExpect
    rw [div_le_iff₀ hZ_pos]
    have h := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (s3Perturbed_integrable z hR hR) (hZ_int.const_mul b) fun x hx => by
        have hw_nn : 0 ≤ Real.exp (R x) * s3Weight z x :=
          mul_nonneg (Real.exp_pos _).le (s3Weight_nonneg z x)
        have hm := mul_le_mul_of_nonneg_right (hbound x hx).2 hw_nn
        linarith
    rw [intervalIntegral.integral_const_mul] at h
    exact h
  have hF_lo : a ≤ Real.log (s3PerturbedZ z R / s3Moment z 0) :=
    (s3_perturbed_free_energy_sandwich z a b hR hbound).1
  unfold s3PerturbedKL
  linarith

/-- **Quantitative Observable Stability Under Effective-Action Remainder `R_Λ`:**
    For any continuous `R` with `a ≤ R(x) ≤ b` on `[-1, 1]` and any continuous `f`
    with `|f(x)| ≤ M` (`0 ≤ M`) on `[-1, 1]`,
    `|𝔼_{z, R}[f] - 𝔼_z[f]| ≤ M * (exp (b - a) - 1)`. -/
theorem s3_perturbed_expect_sub_le (z a b M : ℝ) {R f : ℝ → ℝ}
    (hR : ContinuousOn R (Icc (-1 : ℝ) 1))
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, a ≤ R x ∧ R x ≤ b)
    (hM : 0 ≤ M) (hfM : ∀ x ∈ Icc (-1 : ℝ) 1, |f x| ≤ M) :
    |s3PerturbedExpect z R f - s3Expect z f| ≤ M * (Real.exp (b - a) - 1) := by
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hm0_ne : s3Moment z 0 ≠ 0 := ne_of_gt hm0
  have hZ_pos : 0 < s3PerturbedZ z R := s3PerturbedZ_pos z hR
  have hZ_ne : s3PerturbedZ z R ≠ 0 := ne_of_gt hZ_pos
  have hab : a ≤ b := by
    have h0 := hbound 0 ⟨by norm_num, by norm_num⟩
    linarith
  have hZ_sand : Real.exp a * s3Moment z 0 ≤ s3PerturbedZ z R ∧
      s3PerturbedZ z R ≤ Real.exp b * s3Moment z 0 := by
    have hs := s3_perturbed_free_energy_sandwich z a b hR hbound
    have hlo : Real.exp a ≤ s3PerturbedZ z R / s3Moment z 0 := by
      have := Real.exp_le_exp.mpr hs.1
      rwa [Real.exp_log (div_pos hZ_pos hm0)] at this
    have hhi : s3PerturbedZ z R / s3Moment z 0 ≤ Real.exp b := by
      have := Real.exp_le_exp.mpr hs.2
      rwa [Real.exp_log (div_pos hZ_pos hm0)] at this
    exact ⟨(le_div_iff₀ hm0).mp hlo, (div_le_iff₀ hm0).mp hhi⟩
  -- Rewrite the expectation difference as a single interval integral.
  have hdiff_eq :
      s3PerturbedExpect z R f - s3Expect z f =
        (∫ x in (-1 : ℝ)..1,
          f x * (Real.exp (R x) * s3Moment z 0 / s3PerturbedZ z R - 1) * s3Weight z x) /
          s3Moment z 0 := by
    unfold s3PerturbedExpect s3Expect
    have hpt : ∀ x : ℝ,
        f x * (Real.exp (R x) * s3Moment z 0 / s3PerturbedZ z R - 1) * s3Weight z x =
          (s3Moment z 0 / s3PerturbedZ z R) * (f x * Real.exp (R x) * s3Weight z x) -
            f x * s3Weight z x := by
      intro x; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub
          ((s3Perturbed_integrable z hR hf).const_mul (s3Moment z 0 / s3PerturbedZ z R))
          (s3Unperturbed_integrable z hf),
        intervalIntegral.integral_const_mul]
    field_simp [hm0_ne, hZ_ne]
  -- Pointwise bound on `|exp(R x) * Z_z / Z_{z, R} - 1| ≤ exp(b - a) - 1`.
  have hratio_bound : ∀ x ∈ Icc (-1 : ℝ) 1,
      |Real.exp (R x) * s3Moment z 0 / s3PerturbedZ z R - 1| ≤ Real.exp (b - a) - 1 := by
    intro x hx
    have hR_lo : Real.exp a ≤ Real.exp (R x) := Real.exp_le_exp.mpr (hbound x hx).1
    have hR_hi : Real.exp (R x) ≤ Real.exp b := Real.exp_le_exp.mpr (hbound x hx).2
    have hupper : Real.exp (R x) * s3Moment z 0 / s3PerturbedZ z R ≤ Real.exp (b - a) := by
      rw [div_le_iff₀ hZ_pos]
      calc
        Real.exp (R x) * s3Moment z 0
            ≤ Real.exp b * s3Moment z 0 := mul_le_mul_of_nonneg_right hR_hi hm0.le
        _ = Real.exp (b - a) * (Real.exp a * s3Moment z 0) := by
            rw [← mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (b - a) * s3PerturbedZ z R :=
            mul_le_mul_of_nonneg_left hZ_sand.1 (Real.exp_pos _).le
    have hlower : Real.exp (-(b - a)) ≤ Real.exp (R x) * s3Moment z 0 / s3PerturbedZ z R := by
      rw [le_div_iff₀ hZ_pos]
      calc
        Real.exp (-(b - a)) * s3PerturbedZ z R
            ≤ Real.exp (-(b - a)) * (Real.exp b * s3Moment z 0) :=
              mul_le_mul_of_nonneg_left hZ_sand.2 (Real.exp_pos _).le
        _ = Real.exp a * s3Moment z 0 := by
            rw [← mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (R x) * s3Moment z 0 := mul_le_mul_of_nonneg_right hR_lo hm0.le
    have hsymm : 1 - Real.exp (-(b - a)) ≤ Real.exp (b - a) - 1 := by
      have hpos : 0 ≤ (Real.exp (b - a) - 1) ^ 2 := sq_nonneg _
      have hmul : 0 ≤ Real.exp (-(b - a)) * (Real.exp (b - a) - 1) ^ 2 :=
        mul_nonneg (Real.exp_pos _).le hpos
      have hexp_inv : Real.exp (-(b - a)) * Real.exp (b - a) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hexp_id :
          Real.exp (-(b - a)) * (Real.exp (b - a) - 1) ^ 2 =
            Real.exp (b - a) + Real.exp (-(b - a)) - 2 := by
        calc
          Real.exp (-(b - a)) * (Real.exp (b - a) - 1) ^ 2
              = (Real.exp (-(b - a)) * Real.exp (b - a)) * Real.exp (b - a) -
                  2 * (Real.exp (-(b - a)) * Real.exp (b - a)) + Real.exp (-(b - a)) := by ring
          _ = Real.exp (b - a) + Real.exp (-(b - a)) - 2 := by rw [hexp_inv]; ring
      linarith
    rw [abs_le]
    constructor <;> linarith
  -- Bound the integral of the integrand using `abs_integral_le_integral_abs`.
  rw [hdiff_eq, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
  let g : ℝ → ℝ := fun x =>
    f x * (Real.exp (R x) * s3Moment z 0 / s3PerturbedZ z R - 1) * s3Weight z x
  have hg_cont : ContinuousOn g (uIcc (-1 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hrat : ContinuousOn (fun x => Real.exp (R x) * s3Moment z 0 / s3PerturbedZ z R - 1)
        (Icc (-1 : ℝ) 1) :=
      (((Real.continuous_exp.comp_continuousOn hR).mul continuousOn_const).div_const _).sub
        continuousOn_const
    exact (hf.mul hrat).mul (s3Weight_continuous z).continuousOn
  have habs_le : |∫ x in (-1 : ℝ)..1, g x| ≤ ∫ x in (-1 : ℝ)..1, |g x| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (by norm_num : (-1 : ℝ) ≤ 1) (f := g)
  have hint_le :
      (∫ x in (-1 : ℝ)..1, |g x|) ≤
        ∫ x in (-1 : ℝ)..1, (M * (Real.exp (b - a) - 1)) * (x ^ 0 * s3Weight z x) := by
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (continuous_abs.comp_continuousOn hg_cont).intervalIntegrable
      ((s3Moment_integrable z 0 (-1) 1).const_mul (M * (Real.exp (b - a) - 1))) ?_
    intro x hx
    simp only [g, abs_mul, abs_of_nonneg (s3Weight_nonneg z x), pow_zero, one_mul]
    have hprod :
        |f x| * |Real.exp (R x) * s3Moment z 0 / s3PerturbedZ z R - 1| ≤
          M * (Real.exp (b - a) - 1) :=
      mul_le_mul (hfM x hx) (hratio_bound x hx) (abs_nonneg _) hM
    exact mul_le_mul_of_nonneg_right hprod (s3Weight_nonneg z x)
  rw [intervalIntegral.integral_const_mul] at hint_le
  exact le_trans habs_le hint_le

/-- **Sharper Quadratic-Order Continuous KL Upper Bound (`D_KL(ν_{z, R} ‖ ν_z) ≤ ((b - a)/2) * (exp(b - a) - 1)`):**
    Combines the continuous Jensen lower bound with centered observable stability
    for `f(x) = R(x) - (a + b)/2` (so `|f(x)| ≤ (b - a)/2`), giving `O((b - a)²)`
    control as the remainder oscillation `b - a → 0`. -/
theorem s3_perturbed_kl_le_half_osc_exp_sub_one (z a b : ℝ) {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc (-1 : ℝ) 1))
    (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, a ≤ R x ∧ R x ≤ b) :
    s3PerturbedKL z R ≤ ((b - a) / 2) * (Real.exp (b - a) - 1) := by
  have hm0_ne : s3Moment z 0 ≠ 0 := ne_of_gt (s3Moment_zero_pos z)
  have hZ_ne : s3PerturbedZ z R ≠ 0 := ne_of_gt (s3PerturbedZ_pos z hR)
  have hab : a ≤ b := by
    have h0 := hbound 0 ⟨by norm_num, by norm_num⟩
    linarith
  set c : ℝ := (a + b) / 2
  let f : ℝ → ℝ := fun x => R x - c
  have hf_cont : ContinuousOn f (Icc (-1 : ℝ) 1) := hR.sub continuousOn_const
  have hfM : ∀ x ∈ Icc (-1 : ℝ) 1, |f x| ≤ (b - a) / 2 := by
    intro x hx
    have h := hbound x hx
    rw [abs_le]
    constructor <;> simp only [f, c] <;> linarith
  have hstab := s3_perturbed_expect_sub_le z a b ((b - a) / 2) hR hf_cont hbound
    (by linarith) hfM
  have hshift : s3PerturbedExpect z R R - s3Expect z R =
      s3PerturbedExpect z R f - s3Expect z f := by
    have hZ_int := s3PerturbedZ_integrable z hR
    have h1 : s3PerturbedExpect z R f = s3PerturbedExpect z R R - c := by
      unfold s3PerturbedExpect
      have hpt : ∀ x : ℝ, f x * Real.exp (R x) * s3Weight z x =
          R x * Real.exp (R x) * s3Weight z x - c * (Real.exp (R x) * s3Weight z x) := by
        intro x; simp only [f]; ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_sub (s3Perturbed_integrable z hR hR) (hZ_int.const_mul c),
          intervalIntegral.integral_const_mul]
      change ((∫ x in (-1 : ℝ)..1, R x * Real.exp (R x) * s3Weight z x) - c * s3PerturbedZ z R) /
        s3PerturbedZ z R = _
      field_simp [hZ_ne]
    have h2 : s3Expect z f = s3Expect z R - c := by
      unfold s3Expect
      have hpt : ∀ x : ℝ, f x * s3Weight z x =
          R x * s3Weight z x - c * (x ^ 0 * s3Weight z x) := by
        intro x; simp only [f]; ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_sub (s3Unperturbed_integrable z hR)
            ((s3Moment_integrable z 0 (-1) 1).const_mul c),
          intervalIntegral.integral_const_mul]
      change ((∫ x in (-1 : ℝ)..1, R x * s3Weight z x) - c * s3Moment z 0) / s3Moment z 0 = _
      field_simp [hm0_ne]
    rw [h1, h2]
    ring
  have hjensen := s3_jensen_free_energy_lower z hR
  have hle_abs : s3PerturbedExpect z R f - s3Expect z f ≤
      |s3PerturbedExpect z R f - s3Expect z f| := le_abs_self _
  unfold s3PerturbedKL
  linarith

end MathIR.YM.SU2WilsonInformationGeometryBridge

#print axioms MathIR.YM.SU2WilsonInformationGeometryBridge.hasDerivAt_s3Moment
#print axioms MathIR.YM.SU2WilsonInformationGeometryBridge.hasDerivAt_s3Moment_zero
#print axioms MathIR.YM.SU2WilsonInformationGeometryBridge.hasDerivAt_s3Moment_one
#print axioms MathIR.YM.SU2WilsonInformationGeometryBridge.hasDerivAt_log_s3Moment_zero
#print axioms MathIR.YM.SU2WilsonInformationGeometryBridge.s3_variance_pos
#print axioms MathIR.YM.SU2WilsonInformationGeometryBridge.hasDerivAt_s3_mean_eq_var
#print axioms MathIR.YM.SU2WilsonInformationGeometryBridge.s3_mean_strictMono
#print axioms MathIR.YM.SU2WilsonInformationGeometryBridge.s3_var_eq_sd_closed_form
#print axioms MathIR.YM.SU2WilsonInformationGeometryBridge.s3PerturbedZ_pos
#print axioms MathIR.YM.SU2WilsonInformationGeometryBridge.s3_jensen_free_energy_lower
#print axioms MathIR.YM.SU2WilsonInformationGeometryBridge.s3_perturbed_free_energy_sandwich
#print axioms MathIR.YM.SU2WilsonInformationGeometryBridge.s3_perturbed_kl_nonneg
#print axioms MathIR.YM.SU2WilsonInformationGeometryBridge.s3_perturbed_kl_le_osc
#print axioms MathIR.YM.SU2WilsonInformationGeometryBridge.s3_perturbed_expect_sub_le
#print axioms MathIR.YM.SU2WilsonInformationGeometryBridge.s3_perturbed_kl_le_half_osc_exp_sub_one
