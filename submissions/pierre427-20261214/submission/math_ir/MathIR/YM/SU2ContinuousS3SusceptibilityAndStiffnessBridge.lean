/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.ContinuousS3BesselCFBridge
import MathIR.YM.SU2ContinuousS3BesselPutinarHawkinsSimonBridge
import MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge

/-!
# Wave 9 Bridge (Wall 2): Exact Closed-Form `S³` Heat-Bath Variance / Susceptibility & `O(1 / z²)` Stiffness at `z = 3, 4, 6`

Establishes the exact closed-form single-link `S³` heat-bath variance / magnetic susceptibility
identity and certifies `O(1 / z²)` stiffness across `z = 3, 4, 6` with **zero abstract moment
hypotheses**:

### Main Results
1. **Exact `S³` Heat-Bath Mean, Variance & Integral Positivity (Section 1):**
   - `s3HeatBathMean z := s3Moment z 1 / s3Moment z 0` and
     `s3HeatBathVar z := s3Moment z 2 / s3Moment z 0 - (s3HeatBathMean z) ^ 2`.
   - `s3HeatBathVar_eq_centered_integral`: proves the exact centered-square integral representation
       `s3HeatBathVar z = (∫ x in (-1 : ℝ)..1, (x - s3HeatBathMean z) ^ 2 * s3Weight z x) / s3Moment z 0`
     and hence `0 ≤ s3HeatBathVar z` (`s3HeatBathVar_nonneg`).
   - `hasDerivAt_s3Moment` & `hasDerivAt_s3HeatBathMean`: proves the exact fluctuation-dissipation /
     susceptibility identity **`HasDerivAt s3HeatBathMean (s3HeatBathVar z) z`**
     (`∂/∂z E_{S³}[x | z] = Var_{S³}(x | z)`) for all `z : ℝ` via parametric interval
     differentiation!
2. **Exact Closed-Form Schwinger–Dyson Variance Formula (Section 2):**
   - `s3HeatBathVar_eq_closed_form`: from `ContinuousS3IntegralBridge.s3Moment_sd_base`
     (`z * s3Moment z 2 = z * s3Moment z 0 - 3 * s3Moment z 1`), proves for ALL `z ≠ 0`:
       **`s3HeatBathVar z = 1 - 3 * s3HeatBathMean z / z - (s3HeatBathMean z) ^ 2`**.
   - `s3HeatBathVar_enclosure_of_mean_enclosure`: monotonicity of `r ↦ 1 - 3 r / z - r²` on `r ≥ 0`
     transfers any certified rational bracket `lo < s3HeatBathMean z < hi` (`0 < z`, `0 ≤ lo`)
     directly into a sharp two-sided bracket on `s3HeatBathVar z`.
3. **Certified Rational Enclosures & `O(1 / z²)` Stiffness at `z = 6`, `z = 4`, and `z = 3` (Section 3):**
   - **`z = 6` (`s3HeatBathVar_z6_bounds`):**
     `368 / 10000 < s3HeatBathVar 6 < 369 / 10000` (`< 370 / 10000`), and `6^2 * s3HeatBathVar 6 < 3 / 2`
     (**`> 27×` stiffer than 1!**).
   - **`z = 4` (`s3HeatBathVar_z4_bounds`):**
     `734 / 10000 < s3HeatBathVar 4 < 735 / 10000`, and `4^2 * s3HeatBathVar 4 < 3 / 2`
     (**`> 13.6×` stiffer than 1!**).
   - **`z = 3` (`s3HeatBathVar_z3_bounds`):**
     `1095 / 10000 < s3HeatBathVar 3 < 1096 / 10000`, and `3^2 * s3HeatBathVar 3 < 1 < 3 / 2`
     (**`> 9.1×` stiffer than 1!**).
4. **Master Wiring to Wave 7 (`unconditional_s3_stiffness_and_lowz_hawkins_simon_master`, Section 4):**
   Packages the exact susceptibility identity `HasDerivAt s3HeatBathMean (s3HeatBathVar z) z`, the
   closed-form `O(1 / z²)` variance stiffness bounds at `z = 3, 4, 6`, and Wave 7's unconditional
   low-`z` defect + Hawkins–Simon Lyapunov geometric decay (`unconditional_s3_lowz_hawkins_simon_master`).

### `what_it_does_not_establish` (Honest Scope Boundary)
- **Single-link conditional vs. joint 4D bulk Wilson measure:** `exp(z x) √(1 - x²) dx` is still
  the **single-link conditional** (staple-field `z = β ‖∑_{p ∋ e} S_p‖`) heat-bath measure on `S³`.
  Certifying `Var_{S³}(x | z) < 3 / (2 z²)` at `z = 3, 4, 6` quantifies single-link alignment
  stiffness on good exterior configurations, but does **not** by itself prove that the unconditional
  joint multi-link 4D bulk Wilson measure in `β ∈ [1.5, 15]` satisfies `z ≥ 3` everywhere or
  discharges `c_scr < 1 / 24` across the intermediate-coupling canyon.
- Does not by itself establish the continuum 4D Yang–Mills mass gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace MathIR.YM.SU2ContinuousS3SusceptibilityAndStiffnessBridge

open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.ContinuousS3BesselCFBridge
open MathIR.YM.SU2ContinuousS3BesselPutinarHawkinsSimonBridge
open MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge

/-! ## Section 1: Exact `S³` Heat-Bath Mean, Variance, Positivity & Susceptibility Identity -/

/-- Normalized single-link `S³` heat-bath mean `E_{S³}[x | z] = s3Moment z 1 / s3Moment z 0`. -/
noncomputable def s3HeatBathMean (z : ℝ) : ℝ :=
  s3Moment z 1 / s3Moment z 0

/-- Normalized single-link `S³` heat-bath variance
    `Var_{S³}(x | z) = E[x² | z] - (E[x | z])²`. -/
noncomputable def s3HeatBathVar (z : ℝ) : ℝ :=
  s3Moment z 2 / s3Moment z 0 - (s3HeatBathMean z) ^ 2

lemma s3Moment_integrable (z : ℝ) (n : ℕ) :
    IntervalIntegrable (fun x : ℝ => x ^ n * s3Weight z x) volume (-1 : ℝ) 1 :=
  ((continuous_pow n).mul (s3Weight_continuous z)).intervalIntegrable (-1) 1

/-- Exact centered-square integral representation of `s3HeatBathVar z`:
    `s3HeatBathVar z = (∫ x in -1..1, (x - s3HeatBathMean z)² * s3Weight z x) / s3Moment z 0`. -/
theorem s3HeatBathVar_eq_centered_integral (z : ℝ) :
    s3HeatBathVar z =
      (∫ x in (-1 : ℝ)..1, (x - s3HeatBathMean z) ^ 2 * s3Weight z x) / s3Moment z 0 := by
  have hZpos : 0 < s3Moment z 0 := s3Moment_zero_pos z
  let μ : ℝ := s3HeatBathMean z
  have hpt :
      (fun x : ℝ => (x - μ) ^ 2 * s3Weight z x) =
        fun x : ℝ =>
          (x ^ 2 * s3Weight z x - (2 * μ) * (x ^ 1 * s3Weight z x)) +
            μ ^ 2 * (x ^ 0 * s3Weight z x) := by
    funext x; ring
  have h0 := s3Moment_integrable z 0
  have h1 := s3Moment_integrable z 1
  have h2 := s3Moment_integrable z 2
  rw [hpt,
    intervalIntegral.integral_add (h2.sub (h1.const_mul (2 * μ))) (h0.const_mul (μ ^ 2)),
    intervalIntegral.integral_sub h2 (h1.const_mul (2 * μ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change s3Moment z 2 / s3Moment z 0 - μ ^ 2 =
    ((s3Moment z 2 - 2 * μ * s3Moment z 1) + μ ^ 2 * s3Moment z 0) / s3Moment z 0
  have hμ : μ * s3Moment z 0 = s3Moment z 1 := div_mul_cancel₀ _ hZpos.ne'
  field_simp [hZpos.ne']
  rw [← hμ]
  ring

/-- Nonnegativity of `s3HeatBathVar z` for every `z : ℝ`. -/
theorem s3HeatBathVar_nonneg (z : ℝ) : 0 ≤ s3HeatBathVar z := by
  rw [s3HeatBathVar_eq_centered_integral]
  refine div_nonneg ?_ (s3Moment_zero_pos z).le
  exact intervalIntegral.integral_nonneg (by norm_num) fun x _ =>
    mul_nonneg (sq_nonneg _) (s3Weight_nonneg z x)

/-- Exact derivative of the `n`-th unnormalized `S³` moment with respect to `z`:
    `HasDerivAt (fun t => s3Moment t n) (s3Moment z (n + 1)) z`. -/
theorem hasDerivAt_s3Moment (n : ℕ) (z : ℝ) :
    HasDerivAt (fun t => s3Moment t n) (s3Moment z (n + 1)) z := by
  let F : ℝ → ℝ → ℝ := fun t x => x ^ n * s3Weight t x
  let F' : ℝ → ℝ → ℝ := fun t x => x ^ (n + 1) * s3Weight t x
  have hF_meas : ∀ᶠ t in 𝓝 z, AEStronglyMeasurable (F t) (volume.restrict (Set.uIoc (-1 : ℝ) 1)) :=
    Filter.Eventually.of_forall fun t =>
      ((continuous_pow n).mul (s3Weight_continuous t)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z) volume (-1 : ℝ) 1 := s3Moment_integrable z n
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Set.uIoc (-1 : ℝ) 1)) :=
    ((continuous_pow (n + 1)).mul (s3Weight_continuous z)).aestronglyMeasurable
  have hbound :
      ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1 : ℝ) 1 →
        ∀ t ∈ Metric.ball z 1, ‖F' t x‖ ≤ Real.exp (|z| + 1) := by
    refine Filter.Eventually.of_forall fun x hx t ht => ?_
    have hx_mem : -1 ≤ x ∧ x ≤ 1 := by
      have h1 : x ∈ Set.Ioc (-1 : ℝ) 1 := by simpa [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hx
      exact ⟨h1.1.le, h1.2⟩
    have hx_abs : |x| ≤ 1 := abs_le.mpr hx_mem
    have ht_abs : |t| ≤ |z| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have htri : |t| ≤ |t - z| + |z| := by
        simpa [sub_add_cancel] using abs_add_le (t - z) z
      linarith
    have htx : t * x ≤ |z| + 1 := by
      have h1 : t * x ≤ |t * x| := le_abs_self _
      have h2 : |t * x| = |t| * |x| := abs_mul t x
      have h3 : |t| * |x| ≤ |t| * 1 := mul_le_mul_of_nonneg_left hx_abs (abs_nonneg t)
      linarith
    have hsqrt : Real.sqrt (1 - x ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]
      nlinarith [sq_nonneg x]
    have hxpow : |x ^ (n + 1)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg x) hx_abs
    rw [Real.norm_eq_abs]
    dsimp only [F', s3Weight]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : |x ^ (n + 1)| * (Real.exp (t * x) * Real.sqrt (1 - x ^ 2)) ≤
        1 * (Real.exp (|z| + 1) * 1) := by
      refine mul_le_mul hxpow ?_ (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) zero_le_one
      exact mul_le_mul (Real.exp_le_exp.mpr htx) hsqrt (Real.sqrt_nonneg _) (Real.exp_pos _).le
    linarith
  have hderiv :
      ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1 : ℝ) 1 →
        ∀ t ∈ Metric.ball z 1, HasDerivAt (fun s => F s x) (F' t x) t := by
    refine Filter.Eventually.of_forall fun x _ t _ => ?_
    dsimp only [F, F', s3Weight]
    have he : HasDerivAt (fun s : ℝ => Real.exp (s * x)) (Real.exp (t * x) * x) t := by
      have hmul : HasDerivAt (fun s : ℝ => s * x) x t := by
        simpa [one_mul] using (hasDerivAt_id t).mul_const x
      exact hmul.exp
    have h1 := ((he.mul_const (Real.sqrt (1 - x ^ 2))).const_mul (x ^ n))
    have hsimp : x ^ n * (Real.exp (t * x) * x * Real.sqrt (1 - x ^ 2)) =
        x ^ (n + 1) * (Real.exp (t * x) * Real.sqrt (1 - x ^ 2)) := by
      rw [pow_succ]; ring
    exact h1.congr_deriv hsimp
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z zero_lt_one) hF_meas hF_int hF'_meas hbound
    (intervalIntegrable_const) hderiv
  exact hres.2

/-- **Fluctuation-Dissipation / Susceptibility Identity (`∂/∂z E_{S³}[x | z] = Var_{S³}(x | z)`):**
    For EVERY `z : ℝ`, the derivative of the continuous `S³` heat-bath mean `s3HeatBathMean` at
    `z` equals `s3HeatBathVar z`. -/
theorem hasDerivAt_s3HeatBathMean (z : ℝ) :
    HasDerivAt s3HeatBathMean (s3HeatBathVar z) z := by
  have hZpos : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hd := (hasDerivAt_s3Moment 1 z).div (hasDerivAt_s3Moment 0 z) hZpos.ne'
  have hsimp :
      (s3Moment z 2 * s3Moment z 0 - s3Moment z 1 * s3Moment z 1) / (s3Moment z 0) ^ 2 =
        s3HeatBathVar z := by
    unfold s3HeatBathVar s3HeatBathMean
    field_simp [hZpos.ne']
  exact hd.congr_deriv hsimp

/-! ## Section 2: Exact Closed-Form Schwinger–Dyson Variance Formula -/

/-- **Exact Closed-Form `S³` Heat-Bath Variance Formula (all `z ≠ 0`):**
    From `ContinuousS3IntegralBridge.s3Moment_sd_base`
    (`z * s3Moment z 2 = z * s3Moment z 0 - 3 * s3Moment z 1`), proves:
      `s3HeatBathVar z = 1 - 3 * s3HeatBathMean z / z - (s3HeatBathMean z) ^ 2`. -/
theorem s3HeatBathVar_eq_closed_form {z : ℝ} (hz : z ≠ 0) :
    s3HeatBathVar z = 1 - 3 * s3HeatBathMean z / z - (s3HeatBathMean z) ^ 2 := by
  have hZpos : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hsd : z * s3Moment z 2 = z * s3Moment z 0 - 3 * s3Moment z 1 := s3Moment_sd_base z
  unfold s3HeatBathVar s3HeatBathMean
  have hm2 : s3Moment z 2 / s3Moment z 0 = 1 - 3 * (s3Moment z 1 / s3Moment z 0) / z := by
    field_simp [hz, hZpos.ne']
    linarith [hsd]
  rw [hm2]

/-- Monotonicity transfer: since `r ↦ 1 - 3 r / z - r²` is strictly decreasing on `r ≥ 0`
    for `0 < z`, any certified rational enclosure `lo < s3HeatBathMean z < hi` (`0 ≤ lo`) yields
    `1 - 3 * hi / z - hi² < s3HeatBathVar z < 1 - 3 * lo / z - lo²`. -/
theorem s3HeatBathVar_enclosure_of_mean_enclosure {z lo hi : ℝ}
    (hz : 0 < z) (hlo_nn : 0 ≤ lo)
    (hlo : lo < s3HeatBathMean z) (hhi : s3HeatBathMean z < hi) :
    1 - 3 * hi / z - hi ^ 2 < s3HeatBathVar z ∧
    s3HeatBathVar z < 1 - 3 * lo / z - lo ^ 2 := by
  rw [s3HeatBathVar_eq_closed_form hz.ne']
  set r : ℝ := s3HeatBathMean z
  have hr_nn : 0 ≤ r := le_trans hlo_nn hlo.le
  have hhi_pos : 0 < hi := lt_of_le_of_lt hr_nn hhi
  constructor
  · have hdiv : 3 * r / z < 3 * hi / z := div_lt_div_of_pos_right (by linarith) hz
    have hsq : r ^ 2 < hi ^ 2 := by nlinarith
    linarith
  · have hdiv : 3 * lo / z < 3 * r / z := div_lt_div_of_pos_right (by linarith) hz
    have hsq : lo ^ 2 < r ^ 2 := by nlinarith
    linarith

/-! ## Section 3: Certified `O(1 / z²)` Variance / Stiffness Bounds at `z = 6`, `z = 4`, and `z = 3` -/

/-- **Headline Theorem 1 (`s3HeatBathVar_z6_bounds`):**
    Unconditional two-sided rational enclosure and `O(1 / z²)` stiffness at `z = 6`:
      `368 / 10000 < s3HeatBathVar 6 < 369 / 10000 < 370 / 10000`
      and `6^2 * s3HeatBathVar 6 < 3 / 2` (`> 27×` stiffer than 1!). -/
theorem s3HeatBathVar_z6_bounds :
    (368 / 10000 : ℝ) < s3HeatBathVar 6 ∧
    s3HeatBathVar 6 < (369 / 10000 : ℝ) ∧
    s3HeatBathVar 6 < (370 / 10000 : ℝ) ∧
    (6 : ℝ) ^ 2 * s3HeatBathVar 6 < (3 / 2 : ℝ) := by
  have hm := s3Moment_ratio_z6_enclosure
  have hv := s3HeatBathVar_enclosure_of_mean_enclosure
    (z := 6) (lo := 3012 / 3949) (hi := 295503 / 387430) (by norm_num) (by norm_num) hm.1 hm.2
  have hlo : (368 / 10000 : ℝ) < 1 - 3 * (295503 / 387430 : ℝ) / 6 - (295503 / 387430 : ℝ) ^ 2 := by
    norm_num
  have hhi : 1 - 3 * (3012 / 3949 : ℝ) / 6 - (3012 / 3949 : ℝ) ^ 2 < (369 / 10000 : ℝ) := by
    norm_num
  refine ⟨lt_trans hlo hv.1, lt_trans hv.2 hhi, ?_, ?_⟩
  · linarith
  · linarith

/-- **Headline Theorem 2 (`s3HeatBathVar_z4_bounds`):**
    Unconditional two-sided rational enclosure and `O(1 / z²)` stiffness at `z = 4`:
      `734 / 10000 < s3HeatBathVar 4 < 735 / 10000`
      and `4^2 * s3HeatBathVar 4 < 3 / 2` (`> 13.6×` stiffer than 1!). -/
theorem s3HeatBathVar_z4_bounds :
    (734 / 10000 : ℝ) < s3HeatBathVar 4 ∧
    s3HeatBathVar 4 < (735 / 10000 : ℝ) ∧
    (4 : ℝ) ^ 2 * s3HeatBathVar 4 < (3 / 2 : ℝ) := by
  have hm := s3Moment_ratio_z4_enclosure
  have hv := s3HeatBathVar_enclosure_of_mean_enclosure
    (z := 4) (lo := 585 / 889) (hi := 1247 / 1895) (by norm_num) (by norm_num) hm.1 hm.2
  have hlo : (734 / 10000 : ℝ) < 1 - 3 * (1247 / 1895 : ℝ) / 4 - (1247 / 1895 : ℝ) ^ 2 := by
    norm_num
  have hhi : 1 - 3 * (585 / 889 : ℝ) / 4 - (585 / 889 : ℝ) ^ 2 < (735 / 10000 : ℝ) := by
    norm_num
  refine ⟨lt_trans hlo hv.1, lt_trans hv.2 hhi, ?_⟩
  linarith

/-- **Headline Theorem 3 (`s3HeatBathVar_z3_bounds`):**
    Unconditional two-sided rational enclosure and `O(1 / z²)` stiffness at `z = 3`:
      `1095 / 10000 < s3HeatBathVar 3 < 1096 / 10000`
      and `3^2 * s3HeatBathVar 3 < 1 < 3 / 2` (`> 9.1×` stiffer than 1!). -/
theorem s3HeatBathVar_z3_bounds :
    (1095 / 10000 : ℝ) < s3HeatBathVar 3 ∧
    s3HeatBathVar 3 < (1096 / 10000 : ℝ) ∧
    (3 : ℝ) ^ 2 * s3HeatBathVar 3 < (1 : ℝ) ∧
    (3 : ℝ) ^ 2 * s3HeatBathVar 3 < (3 / 2 : ℝ) := by
  have hm := s3Moment_ratio_z3_enclosure
  have hv := s3HeatBathVar_enclosure_of_mean_enclosure
    (z := 3) (lo := 39210 / 69041) (hi := 651363 / 1146920) (by norm_num) (by norm_num) hm.1 hm.2
  have hlo : (1095 / 10000 : ℝ) <
      1 - 3 * (651363 / 1146920 : ℝ) / 3 - (651363 / 1146920 : ℝ) ^ 2 := by
    norm_num
  have hhi : 1 - 3 * (39210 / 69041 : ℝ) / 3 - (39210 / 69041 : ℝ) ^ 2 < (1096 / 10000 : ℝ) := by
    norm_num
  refine ⟨lt_trans hlo hv.1, lt_trans hv.2 hhi, ?_, ?_⟩
  · linarith
  · linarith

/-! ## Section 4: Master Wiring to Wave 7 Low-`z` Defect & Hawkins–Simon Contraction -/

/-- **Master Wave 9 Unconditional Theorem (`unconditional_s3_stiffness_and_lowz_hawkins_simon_master`):**
    Packages with **ZERO abstract moment hypotheses**:
    1. Exact susceptibility / fluctuation-dissipation identity `∀ z, HasDerivAt s3HeatBathMean (s3HeatBathVar z) z`,
    2. Exact closed-form Schwinger–Dyson variance identity `∀ z ≠ 0, s3HeatBathVar z = 1 - 3 r/z - r²`,
    3. Certified `O(1 / z²)` variance enclosures & `z² * Var < 3 / 2` across `z = 6, 4, 3`,
    4. Wave 7's unconditional low-`z` defect bounds (`< 1 / 32` at `z = 4`, `< 1 / 8` at `z = 3`)
       and explicit all-`k` Hawkins–Simon Lyapunov geometric decay. -/
theorem unconditional_s3_stiffness_and_lowz_hawkins_simon_master :
    (∀ z : ℝ, HasDerivAt s3HeatBathMean (s3HeatBathVar z) z) ∧
    (∀ z : ℝ, z ≠ 0 →
      s3HeatBathVar z = 1 - 3 * s3HeatBathMean z / z - (s3HeatBathMean z) ^ 2) ∧
    ((368 / 10000 : ℝ) < s3HeatBathVar 6 ∧ s3HeatBathVar 6 < (369 / 10000 : ℝ) ∧
      (6 : ℝ) ^ 2 * s3HeatBathVar 6 < (3 / 2 : ℝ)) ∧
    ((734 / 10000 : ℝ) < s3HeatBathVar 4 ∧ s3HeatBathVar 4 < (735 / 10000 : ℝ) ∧
      (4 : ℝ) ^ 2 * s3HeatBathVar 4 < (3 / 2 : ℝ)) ∧
    ((1095 / 10000 : ℝ) < s3HeatBathVar 3 ∧ s3HeatBathVar 3 < (1096 / 10000 : ℝ) ∧
      (3 : ℝ) ^ 2 * s3HeatBathVar 3 < (3 / 2 : ℝ)) ∧
    (s3HeatBathDefectProb 4 0 < 1 / 32 ∧ s3HeatBathDefectProb 3 0 < 1 / 8) ∧
    (∀ k : ℕ,
      (iterTiltedR (4 / 5) 3 (s3HeatBathDefectProb 4 0) (1 / 4) k (100, 241)).1 ≤
        (99933 / 100000 : ℝ) ^ k * 100 ∧
      (iterTiltedR (4 / 5) 2 (s3HeatBathDefectProb 3 0) (1 / 4) k (10, 13)).1 ≤
        (49 / 50 : ℝ) ^ k * 10) :=
  ⟨hasDerivAt_s3HeatBathMean,
   fun _ hz => s3HeatBathVar_eq_closed_form hz,
   ⟨s3HeatBathVar_z6_bounds.1, s3HeatBathVar_z6_bounds.2.1, s3HeatBathVar_z6_bounds.2.2.2⟩,
   s3HeatBathVar_z4_bounds,
   ⟨s3HeatBathVar_z3_bounds.1, s3HeatBathVar_z3_bounds.2.1, s3HeatBathVar_z3_bounds.2.2.2⟩,
   ⟨unconditional_s3_lowz_hawkins_simon_master.2.2.1.2,
    unconditional_s3_lowz_hawkins_simon_master.2.2.2.1.2⟩,
   fun k =>
     ⟨(unconditional_s3_lowz_hawkins_simon_master.2.2.2.2.2.1 k).1,
      (unconditional_s3_lowz_hawkins_simon_master.2.2.2.2.2.2.1 k).1⟩⟩

#print axioms MathIR.YM.SU2ContinuousS3SusceptibilityAndStiffnessBridge.s3HeatBathVar_eq_centered_integral
#print axioms MathIR.YM.SU2ContinuousS3SusceptibilityAndStiffnessBridge.s3HeatBathVar_nonneg
#print axioms MathIR.YM.SU2ContinuousS3SusceptibilityAndStiffnessBridge.hasDerivAt_s3Moment
#print axioms MathIR.YM.SU2ContinuousS3SusceptibilityAndStiffnessBridge.hasDerivAt_s3HeatBathMean
#print axioms MathIR.YM.SU2ContinuousS3SusceptibilityAndStiffnessBridge.s3HeatBathVar_eq_closed_form
#print axioms MathIR.YM.SU2ContinuousS3SusceptibilityAndStiffnessBridge.s3HeatBathVar_z6_bounds
#print axioms MathIR.YM.SU2ContinuousS3SusceptibilityAndStiffnessBridge.s3HeatBathVar_z4_bounds
#print axioms MathIR.YM.SU2ContinuousS3SusceptibilityAndStiffnessBridge.s3HeatBathVar_z3_bounds
#print axioms MathIR.YM.SU2ContinuousS3SusceptibilityAndStiffnessBridge.unconditional_s3_stiffness_and_lowz_hawkins_simon_master

end MathIR.YM.SU2ContinuousS3SusceptibilityAndStiffnessBridge
