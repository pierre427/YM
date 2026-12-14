/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import MathIR.YM.SU2ContinuousS3SusceptibilityAndStiffnessBridge

/-!
# Wave 10 Bridge (Wall 2): Exact Continuous `S³` (`SU(2)`) vs `S¹` (`U(1)`) Single-Link Transverse-Fluctuation Separation at `z = 3, 4, 6`

Proves an **unconditional, zero-abstract-hypothesis quantitative separation** between continuous
`SU(2)` (`S³`) and continuous `U(1)` (`S¹`) single-link heat-bath transverse fluctuations across
`z = 3, 4, 6`, driven by the exact dimension factor `3` vs `1` (`dim SU(2) = 3` vs `dim U(1) = 1`)
in their Schwinger–Dyson equations:
- `SU(2)` (`S³`, Wave 9): `z * s3Moment z 2 = z * s3Moment z 0 - 3 * s3Moment z 1`,
  so `s3HeatBathVar z = 1 - 3 * s3HeatBathMean z / z - (s3HeatBathMean z)^2`.
- `U(1)` (`S¹`, this module): `z * s1Moment z 2 = z * s1Moment z 0 - 1 * s1Moment z 1`,
  so `s1HeatBathVar z = 1 - 1 * s1HeatBathMean z / z - (s1HeatBathMean z)^2`.

### Main Results (Zero Abstract Moment Hypotheses!)
1. **Smooth `S¹` (`U(1)`) Heat-Bath Moments, Variance & Susceptibility Identity (Section 1):**
   - `s1Moment z k := ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ)^k * Real.exp (z * Real.cos θ)`
     (smooth on `[0, π]`, no endpoint `1 / √(1 - x²)` singularity),
     `s1HeatBathMean z := s1Moment z 1 / s1Moment z 0`,
     `s1HeatBathVar z := s1Moment z 2 / s1Moment z 0 - (s1HeatBathMean z)^2`.
   - `s1HeatBathVar_eq_centered_integral` & `s1HeatBathVar_nonneg`: exact centered-square integral.
   - `hasDerivAt_s1Moment` & `hasDerivAt_s1HeatBathMean`: proves the exact fluctuation-dissipation /
     susceptibility identity **`HasDerivAt s1HeatBathMean (s1HeatBathVar z) z`** for all `z : ℝ`.
2. **Exact `S¹` Schwinger–Dyson IBP Recurrence & Alternating Bessel CF Enclosure (Section 2):**
   - `s1BesselPoisson m z := ∫ θ in 0..Real.pi, (Real.sin θ)^(2*m) * Real.exp (z * Real.cos θ)`.
   - `s1BesselPoisson_ibp_first`: `z * s1BesselPoisson (m + 1) z = (2 * m + 1) * s1BesselCosMoment m z`.
   - `s1BesselPoisson_ibp_second`: `(2 * m + 1) * s1BesselPoisson m z = (2 * m + 2) * s1BesselPoisson (m + 1) z + z * s1BesselCosMoment (m + 1) z`.
   - `s1Moment_sd_base`: **`z * s1Moment z 2 = z * s1Moment z 0 - s1Moment z 1`**.
   - `s1HeatBathVar_eq_closed_form`: for all `z ≠ 0`,
     **`s1HeatBathVar z = 1 - s1HeatBathMean z / z - (s1HeatBathMean z)^2`**.
   - `s1CfLower_lt_s1HeatBathMean` & `s1HeatBathMean_lt_s1CfUpper`: certified alternating
     continued-fraction enclosures for `I₁(z)/I₀(z)` at all depths `k : ℕ` and all `0 < z`.
3. **Certified `S¹` Variance Enclosures & Unconditional `SU(2) > U(1)` Separation at `z = 3, 4, 6` (Section 3):**
   - **`z = 3` (`su2_vs_u1_var_separation_z3`):** `s1HeatBathVar 3 ∈ (739/10000, 740/10000)` and
     **`s3HeatBathVar 3 / s1HeatBathVar 3 > 14 / 10`** (`> 1.47×`, exact `1.48×`).
   - **`z = 4` (`su2_vs_u1_var_separation_z4`):** `s1HeatBathVar 4 ∈ (384/10000, 385/10000)` and
     **`s3HeatBathVar 4 / s1HeatBathVar 4 > 19 / 10`** (`> 1.90×`, exact `1.91×`).
   - **`z = 6` (`su2_vs_u1_var_separation_z6`):** `s1HeatBathVar 6 ∈ (155/10000, 156/10000)` and
     **`s3HeatBathVar 6 > 2 * s1HeatBathVar 6`** (in fact **`s3HeatBathVar 6 / s1HeatBathVar 6 > 235 / 100`**,
     strictly more than double `U(1)`'s transverse fluctuations!).
   - Master package: `unconditional_su2_vs_u1_single_link_variance_separation_master`.

### `what_it_does_not_establish` (Honest Scope Boundary)
- **Single-link conditional vs. joint 4D bulk Wilson measure:** This module proves exact
  single-link `SU(2) ≠ U(1)` transverse-fluctuation separation arising from `dim SU(2) = 3` vs
  `dim U(1) = 1` tangent modes under a common external staple field `z`. It does **not** by itself
  prove the 4D bulk mass gap in `β ∈ [1.5, 15]`, close Wall 1, or establish the continuum 4D
  Yang–Mills mass gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace MathIR.YM.SU2VsU1ContinuousSingleLinkVarianceSeparationBridge

open MathIR.YM.SU2ContinuousS3SusceptibilityAndStiffnessBridge

/-! ## Section 1: Smooth `S¹` (`U(1)`) Heat-Bath Moments, Variance & Susceptibility Identity -/

/-- Unnormalized `k`-th `S¹` (`U(1)`) single-link heat-bath moment on `[0, π]`:
    `s1Moment z k = ∫ θ in 0..π, (cos θ)^k * exp(z * cos θ) dθ`. -/
noncomputable def s1Moment (z : ℝ) (k : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ k * Real.exp (z * Real.cos θ)

/-- Normalized `S¹` (`U(1)`) single-link heat-bath mean `I₁(z)/I₀(z)`. -/
noncomputable def s1HeatBathMean (z : ℝ) : ℝ :=
  s1Moment z 1 / s1Moment z 0

/-- Normalized `S¹` (`U(1)`) single-link heat-bath variance `Var_{S¹}(cos θ | z)`. -/
noncomputable def s1HeatBathVar (z : ℝ) : ℝ :=
  s1Moment z 2 / s1Moment z 0 - (s1HeatBathMean z) ^ 2

lemma s1Moment_integrable (z : ℝ) (k : ℕ) :
    IntervalIntegrable (fun θ : ℝ => (Real.cos θ) ^ k * Real.exp (z * Real.cos θ)) volume 0 Real.pi :=
  (((Real.continuous_cos).pow k).mul
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))).intervalIntegrable 0 Real.pi

/-- Positivity of the `S¹` partition function `s1Moment z 0 > 0` for all `z : ℝ`. -/
theorem s1Moment_zero_pos (z : ℝ) : 0 < s1Moment z 0 := by
  unfold s1Moment
  have hcont : Continuous (fun θ : ℝ => (Real.cos θ) ^ 0 * Real.exp (z * Real.cos θ)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))
  apply intervalIntegral.integral_pos Real.pi_pos hcont.continuousOn
  · intro θ _
    simp only [pow_zero, one_mul]
    exact (Real.exp_pos _).le
  · refine ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.exp_pos _

/-- Exact centered-square integral representation of `s1HeatBathVar z`. -/
theorem s1HeatBathVar_eq_centered_integral (z : ℝ) :
    s1HeatBathVar z =
      (∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos θ - s1HeatBathMean z) ^ 2 * Real.exp (z * Real.cos θ)) / s1Moment z 0 := by
  have hZpos : 0 < s1Moment z 0 := s1Moment_zero_pos z
  let μ : ℝ := s1HeatBathMean z
  have hpt :
      (fun θ : ℝ => (Real.cos θ - μ) ^ 2 * Real.exp (z * Real.cos θ)) =
        fun θ : ℝ =>
          ((Real.cos θ) ^ 2 * Real.exp (z * Real.cos θ) -
            (2 * μ) * ((Real.cos θ) ^ 1 * Real.exp (z * Real.cos θ))) +
            μ ^ 2 * ((Real.cos θ) ^ 0 * Real.exp (z * Real.cos θ)) := by
    funext θ; ring
  have h0 := s1Moment_integrable z 0
  have h1 := s1Moment_integrable z 1
  have h2 := s1Moment_integrable z 2
  rw [hpt,
    intervalIntegral.integral_add (h2.sub (h1.const_mul (2 * μ))) (h0.const_mul (μ ^ 2)),
    intervalIntegral.integral_sub h2 (h1.const_mul (2 * μ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change s1Moment z 2 / s1Moment z 0 - μ ^ 2 =
    ((s1Moment z 2 - 2 * μ * s1Moment z 1) + μ ^ 2 * s1Moment z 0) / s1Moment z 0
  have hμ : μ * s1Moment z 0 = s1Moment z 1 := div_mul_cancel₀ _ hZpos.ne'
  field_simp [hZpos.ne']
  rw [← hμ]
  ring

theorem s1HeatBathVar_nonneg (z : ℝ) : 0 ≤ s1HeatBathVar z := by
  rw [s1HeatBathVar_eq_centered_integral]
  refine div_nonneg ?_ (s1Moment_zero_pos z).le
  exact intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ =>
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

/-- Exact derivative `HasDerivAt (fun t => s1Moment t n) (s1Moment z (n + 1)) z`. -/
theorem hasDerivAt_s1Moment (n : ℕ) (z : ℝ) :
    HasDerivAt (fun t => s1Moment t n) (s1Moment z (n + 1)) z := by
  let F : ℝ → ℝ → ℝ := fun t θ => (Real.cos θ) ^ n * Real.exp (t * Real.cos θ)
  let F' : ℝ → ℝ → ℝ := fun t θ => (Real.cos θ) ^ (n + 1) * Real.exp (t * Real.cos θ)
  have hF_meas : ∀ᶠ t in 𝓝 z,
      AEStronglyMeasurable (F t) (volume.restrict (Set.uIoc (0 : ℝ) Real.pi)) :=
    Filter.Eventually.of_forall fun t =>
      (((Real.continuous_cos).pow n).mul
        (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z) volume 0 Real.pi := s1Moment_integrable z n
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Set.uIoc (0 : ℝ) Real.pi)) :=
    (((Real.continuous_cos).pow (n + 1)).mul
      (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))).aestronglyMeasurable
  have hbound :
      ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) Real.pi →
        ∀ t ∈ Metric.ball z 1, ‖F' t θ‖ ≤ Real.exp (|z| + 1) := by
    refine Filter.Eventually.of_forall fun θ _ t ht => ?_
    have hc_abs : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have ht_abs : |t| ≤ |z| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have htri : |t| ≤ |t - z| + |z| := by
        simpa [sub_add_cancel] using abs_add_le (t - z) z
      linarith
    have htc : t * Real.cos θ ≤ |z| + 1 := by
      have h1 : t * Real.cos θ ≤ |t * Real.cos θ| := le_abs_self _
      have h2 : |t * Real.cos θ| = |t| * |Real.cos θ| := abs_mul t (Real.cos θ)
      have h3 : |t| * |Real.cos θ| ≤ |t| * 1 := mul_le_mul_of_nonneg_left hc_abs (abs_nonneg t)
      linarith
    have hcpow : |(Real.cos θ) ^ (n + 1)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hc_abs
    rw [Real.norm_eq_abs]
    dsimp only [F']
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |(Real.cos θ) ^ (n + 1)| * Real.exp (t * Real.cos θ) ≤ 1 * Real.exp (|z| + 1) :=
      mul_le_mul hcpow (Real.exp_le_exp.mpr htc) (Real.exp_pos _).le zero_le_one
    linarith
  have hderiv :
      ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) Real.pi →
        ∀ t ∈ Metric.ball z 1, HasDerivAt (fun s => F s θ) (F' t θ) t := by
    refine Filter.Eventually.of_forall fun θ _ t _ => ?_
    dsimp only [F, F']
    have he : HasDerivAt (fun s : ℝ => Real.exp (s * Real.cos θ))
        (Real.exp (t * Real.cos θ) * Real.cos θ) t := by
      have hmul : HasDerivAt (fun s : ℝ => s * Real.cos θ) (Real.cos θ) t := by
        simpa [one_mul] using (hasDerivAt_id t).mul_const (Real.cos θ)
      exact hmul.exp
    have h1 := he.const_mul ((Real.cos θ) ^ n)
    have hsimp : (Real.cos θ) ^ n * (Real.exp (t * Real.cos θ) * Real.cos θ) =
        (Real.cos θ) ^ (n + 1) * Real.exp (t * Real.cos θ) := by
      rw [pow_succ]; ring
    exact h1.congr_deriv hsimp
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z zero_lt_one) hF_meas hF_int hF'_meas hbound
    intervalIntegrable_const hderiv).2

/-- **Fluctuation-Dissipation / Susceptibility Identity on `S¹`:**
    `HasDerivAt s1HeatBathMean (s1HeatBathVar z) z` for all `z : ℝ`. -/
theorem hasDerivAt_s1HeatBathMean (z : ℝ) :
    HasDerivAt s1HeatBathMean (s1HeatBathVar z) z := by
  have hZpos : 0 < s1Moment z 0 := s1Moment_zero_pos z
  have hd := (hasDerivAt_s1Moment 1 z).div (hasDerivAt_s1Moment 0 z) hZpos.ne'
  have hsimp :
      (s1Moment z 2 * s1Moment z 0 - s1Moment z 1 * s1Moment z 1) / (s1Moment z 0) ^ 2 =
        s1HeatBathVar z := by
    unfold s1HeatBathVar s1HeatBathMean
    field_simp [hZpos.ne']
  exact hd.congr_deriv hsimp

/-! ## Section 2: Exact `S¹` Schwinger–Dyson IBP Recurrence & Alternating Bessel CF Enclosure -/

/-- `S¹` Poisson-type modified Bessel integral `∫_0^π (sin θ)^(2m) exp(z cos θ) dθ`. -/
noncomputable def s1BesselPoisson (m : ℕ) (z : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * m) * Real.exp (z * Real.cos θ)

/-- First-moment partner `∫_0^π cos θ * (sin θ)^(2m) * exp(z cos θ) dθ`. -/
noncomputable def s1BesselCosMoment (m : ℕ) (z : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * (Real.sin θ) ^ (2 * m) * Real.exp (z * Real.cos θ)

lemma s1BesselPoisson_zero (z : ℝ) : s1BesselPoisson 0 z = s1Moment z 0 := by
  simp [s1BesselPoisson, s1Moment]

lemma s1BesselCosMoment_zero (z : ℝ) : s1BesselCosMoment 0 z = s1Moment z 1 := by
  simp [s1BesselCosMoment, s1Moment]

lemma s1BesselPoisson_integrable (m : ℕ) (z : ℝ) :
    IntervalIntegrable (fun θ => (Real.sin θ) ^ (2 * m) * Real.exp (z * Real.cos θ)) volume 0 Real.pi :=
  (((Real.continuous_sin).pow (2 * m)).mul
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))).intervalIntegrable 0 Real.pi

lemma s1BesselCosMoment_integrable (m : ℕ) (z : ℝ) :
    IntervalIntegrable (fun θ => Real.cos θ * (Real.sin θ) ^ (2 * m) * Real.exp (z * Real.cos θ))
      volume 0 Real.pi :=
  ((Real.continuous_cos.mul ((Real.continuous_sin).pow (2 * m))).mul
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))).intervalIntegrable 0 Real.pi

theorem s1BesselPoisson_pos (m : ℕ) (z : ℝ) : 0 < s1BesselPoisson m z := by
  unfold s1BesselPoisson
  have hcont : Continuous (fun θ : ℝ => (Real.sin θ) ^ (2 * m) * Real.exp (z * Real.cos θ)) :=
    ((Real.continuous_sin).pow (2 * m)).mul
      (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))
  apply intervalIntegral.integral_pos Real.pi_pos hcont.continuousOn
  · intro θ _
    have hs : 0 ≤ (Real.sin θ) ^ (2 * m) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) m
    exact mul_nonneg hs (Real.exp_pos _).le
  · refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Real.sin_pi_div_two, one_pow, one_mul]
    exact Real.exp_pos _

/-- **First `S¹` IBP Identity:** `z * s1BesselPoisson (m + 1) z = (2 * m + 1) * s1BesselCosMoment m z`. -/
theorem s1BesselPoisson_ibp_first (m : ℕ) (z : ℝ) :
    z * s1BesselPoisson (m + 1) z = (2 * m + 1 : ℝ) * s1BesselCosMoment m z := by
  let G : ℝ → ℝ := fun θ => -((Real.sin θ) ^ (2 * m + 1) * Real.exp (z * Real.cos θ))
  let g : ℝ → ℝ := fun θ =>
    z * ((Real.sin θ) ^ (2 * (m + 1)) * Real.exp (z * Real.cos θ)) -
    (2 * m + 1 : ℝ) * (Real.cos θ * (Real.sin θ) ^ (2 * m) * Real.exp (z * Real.cos θ))
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt G (g θ) θ := by
    intro θ _
    have hs : HasDerivAt (fun t => (Real.sin t) ^ (2 * m + 1))
        ((2 * m + 1 : ℝ) * (Real.sin θ) ^ (2 * m) * Real.cos θ) θ :=
      ((Real.hasDerivAt_sin θ).pow (2 * m + 1)).congr_deriv (by push_cast; ring)
    have he : HasDerivAt (fun t => Real.exp (z * Real.cos t))
        (Real.exp (z * Real.cos θ) * (z * (-Real.sin θ))) θ :=
      ((Real.hasDerivAt_cos θ).const_mul z).exp
    have hprod := (hs.mul he).neg
    have hsimp :
        -(((2 * m + 1 : ℝ) * (Real.sin θ) ^ (2 * m) * Real.cos θ) * Real.exp (z * Real.cos θ) +
          (Real.sin θ) ^ (2 * m + 1) * (Real.exp (z * Real.cos θ) * (z * -Real.sin θ))) =
        g θ := by
      dsimp only [g]
      have hp : (Real.sin θ) ^ (2 * (m + 1)) = (Real.sin θ) ^ (2 * m + 1) * Real.sin θ := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
      rw [hp]; ring
    exact hprod.congr_deriv hsimp
  have hint : IntervalIntegrable g volume 0 Real.pi :=
    ((s1BesselPoisson_integrable (m + 1) z).const_mul z).sub
      ((s1BesselCosMoment_integrable m z).const_mul (2 * m + 1 : ℝ))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hG0 : G 0 = 0 := by simp [G]
  have hGpi : G Real.pi = 0 := by simp [G]
  rw [hGpi, hG0, sub_self] at hftc
  have hsplit :
      ∫ θ in (0 : ℝ)..Real.pi, g θ =
        z * s1BesselPoisson (m + 1) z - (2 * m + 1 : ℝ) * s1BesselCosMoment m z := by
    dsimp only [g, s1BesselPoisson, s1BesselCosMoment]
    rw [intervalIntegral.integral_sub
          ((s1BesselPoisson_integrable (m + 1) z).const_mul z)
          ((s1BesselCosMoment_integrable m z).const_mul (2 * m + 1 : ℝ)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith

/-- **Second `S¹` IBP Identity:**
    `(2 * m + 1) * s1BesselPoisson m z = (2 * m + 2) * s1BesselPoisson (m + 1) z + z * s1BesselCosMoment (m + 1) z`. -/
theorem s1BesselPoisson_ibp_second (m : ℕ) (z : ℝ) :
    (2 * m + 1 : ℝ) * s1BesselPoisson m z =
      (2 * m + 2 : ℝ) * s1BesselPoisson (m + 1) z + z * s1BesselCosMoment (m + 1) z := by
  let G : ℝ → ℝ := fun θ => Real.cos θ * (Real.sin θ) ^ (2 * m + 1) * Real.exp (z * Real.cos θ)
  let g : ℝ → ℝ := fun θ =>
    (2 * m + 1 : ℝ) * ((Real.sin θ) ^ (2 * m) * Real.exp (z * Real.cos θ)) -
    ((2 * m + 2 : ℝ) * ((Real.sin θ) ^ (2 * (m + 1)) * Real.exp (z * Real.cos θ)) +
      z * (Real.cos θ * (Real.sin θ) ^ (2 * (m + 1)) * Real.exp (z * Real.cos θ)))
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt G (g θ) θ := by
    intro θ _
    have hc : HasDerivAt Real.cos (-Real.sin θ) θ := Real.hasDerivAt_cos θ
    have hs : HasDerivAt (fun t => (Real.sin t) ^ (2 * m + 1))
        ((2 * m + 1 : ℝ) * (Real.sin θ) ^ (2 * m) * Real.cos θ) θ :=
      ((Real.hasDerivAt_sin θ).pow (2 * m + 1)).congr_deriv (by push_cast; ring)
    have he : HasDerivAt (fun t => Real.exp (z * Real.cos t))
        (Real.exp (z * Real.cos θ) * (z * (-Real.sin θ))) θ :=
      ((Real.hasDerivAt_cos θ).const_mul z).exp
    have hprod := (hc.mul hs).mul he
    have hsimp :
        (-Real.sin θ * (Real.sin θ) ^ (2 * m + 1) +
            Real.cos θ * ((2 * m + 1 : ℝ) * (Real.sin θ) ^ (2 * m) * Real.cos θ)) *
            Real.exp (z * Real.cos θ) +
          Real.cos θ * (Real.sin θ) ^ (2 * m + 1) *
            (Real.exp (z * Real.cos θ) * (z * -Real.sin θ)) =
        g θ := by
      dsimp only [g]
      have hcs : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := Real.cos_sq' θ
      have hp1 : (Real.sin θ) ^ (2 * (m + 1)) = (Real.sin θ) ^ (2 * m + 1) * Real.sin θ := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
      have hp2 : (Real.sin θ) ^ (2 * m + 1) = (Real.sin θ) ^ (2 * m) * Real.sin θ := by
        rw [pow_succ]
      rw [hp1, hp2]
      have hcs2 : Real.cos θ * Real.cos θ = 1 - Real.sin θ * Real.sin θ := by
        nlinarith [hcs]
      have hterm : Real.cos θ * ((2 * m + 1 : ℝ) * (Real.sin θ) ^ (2 * m) * Real.cos θ) =
          (2 * m + 1 : ℝ) * (Real.sin θ) ^ (2 * m) * (Real.cos θ * Real.cos θ) := by ring
      rw [hterm, hcs2]
      ring
    exact hprod.congr_deriv hsimp
  have hint : IntervalIntegrable g volume 0 Real.pi :=
    ((s1BesselPoisson_integrable m z).const_mul (2 * m + 1 : ℝ)).sub
      (((s1BesselPoisson_integrable (m + 1) z).const_mul (2 * m + 2 : ℝ)).add
        ((s1BesselCosMoment_integrable (m + 1) z).const_mul z))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hG0 : G 0 = 0 := by simp [G]
  have hGpi : G Real.pi = 0 := by simp [G]
  rw [hGpi, hG0, sub_self] at hftc
  have hsplit :
      ∫ θ in (0 : ℝ)..Real.pi, g θ =
        (2 * m + 1 : ℝ) * s1BesselPoisson m z -
        ((2 * m + 2 : ℝ) * s1BesselPoisson (m + 1) z + z * s1BesselCosMoment (m + 1) z) := by
    dsimp only [g, s1BesselPoisson, s1BesselCosMoment]
    rw [intervalIntegral.integral_sub
          ((s1BesselPoisson_integrable m z).const_mul (2 * m + 1 : ℝ))
          (((s1BesselPoisson_integrable (m + 1) z).const_mul (2 * m + 2 : ℝ)).add
            ((s1BesselCosMoment_integrable (m + 1) z).const_mul z)),
        intervalIntegral.integral_add
          ((s1BesselPoisson_integrable (m + 1) z).const_mul (2 * m + 2 : ℝ))
          ((s1BesselCosMoment_integrable (m + 1) z).const_mul z),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
  linarith

/-- **Exact `S¹` (`U(1)`) Schwinger–Dyson Base Equation:**
    `z * s1Moment z 2 = z * s1Moment z 0 - s1Moment z 1`
    (compare `S³`'s `z * s3Moment z 2 = z * s3Moment z 0 - 3 * s3Moment z 1`: `1` vs `3`!). -/
theorem s1Moment_sd_base (z : ℝ) :
    z * s1Moment z 2 = z * s1Moment z 0 - s1Moment z 1 := by
  have hibp := s1BesselPoisson_ibp_first 0 z
  rw [s1BesselCosMoment_zero] at hibp
  have hsin2 : s1BesselPoisson 1 z = s1Moment z 0 - s1Moment z 2 := by
    unfold s1BesselPoisson s1Moment
    have hpt :
        (fun θ : ℝ => (Real.sin θ) ^ (2 * 1) * Real.exp (z * Real.cos θ)) =
          fun θ : ℝ =>
            (Real.cos θ) ^ 0 * Real.exp (z * Real.cos θ) -
            (Real.cos θ) ^ 2 * Real.exp (z * Real.cos θ) := by
      funext θ
      have h := Real.sin_sq θ
      simp only [mul_one, pow_zero, one_mul]
      rw [h]; ring
    rw [hpt, intervalIntegral.integral_sub (s1Moment_integrable z 0) (s1Moment_integrable z 2)]
  rw [hsin2] at hibp
  norm_num at hibp
  linarith

/-- **Exact Closed-Form `S¹` (`U(1)`) Heat-Bath Variance Formula (all `z ≠ 0`):**
    `s1HeatBathVar z = 1 - s1HeatBathMean z / z - (s1HeatBathMean z)^2`. -/
theorem s1HeatBathVar_eq_closed_form {z : ℝ} (hz : z ≠ 0) :
    s1HeatBathVar z = 1 - s1HeatBathMean z / z - (s1HeatBathMean z) ^ 2 := by
  have hZpos : 0 < s1Moment z 0 := s1Moment_zero_pos z
  have hsd := s1Moment_sd_base z
  unfold s1HeatBathVar s1HeatBathMean
  have hm2 : s1Moment z 2 / s1Moment z 0 = 1 - (s1Moment z 1 / s1Moment z 0) / z := by
    field_simp [hz, hZpos.ne']
    linarith [hsd]
  rw [hm2]

/-- Monotonicity transfer for `S¹` variance: `r ↦ 1 - r / z - r²` is strictly decreasing on `r ≥ 0`. -/
theorem s1HeatBathVar_enclosure_of_mean_enclosure {z lo hi : ℝ}
    (hz : 0 < z) (hlo_nn : 0 ≤ lo)
    (hlo : lo < s1HeatBathMean z) (hhi : s1HeatBathMean z < hi) :
    1 - hi / z - hi ^ 2 < s1HeatBathVar z ∧
    s1HeatBathVar z < 1 - lo / z - lo ^ 2 := by
  rw [s1HeatBathVar_eq_closed_form hz.ne']
  set r : ℝ := s1HeatBathMean z
  have hr_nn : 0 ≤ r := le_trans hlo_nn hlo.le
  have hhi_pos : 0 < hi := lt_of_le_of_lt hr_nn hhi
  constructor
  · have hdiv : r / z < hi / z := div_lt_div_of_pos_right hhi hz
    have hsq : r ^ 2 < hi ^ 2 := by nlinarith
    linarith
  · have hdiv : lo / z < r / z := div_lt_div_of_pos_right hlo hz
    have hsq : lo ^ 2 < r ^ 2 := by nlinarith
    linarith

/-- Normalized `S¹` Bessel ratio `s1Ratio m z = (z / (2m+1)) * s1BesselPoisson (m+1) z / s1BesselPoisson m z`. -/
noncomputable def s1Ratio (m : ℕ) (z : ℝ) : ℝ :=
  (z / (2 * m + 1 : ℝ)) * (s1BesselPoisson (m + 1) z / s1BesselPoisson m z)

lemma s1Ratio_zero (z : ℝ) : s1Ratio 0 z = s1HeatBathMean z := by
  unfold s1Ratio s1HeatBathMean
  have hibp := s1BesselPoisson_ibp_first 0 z
  rw [s1BesselCosMoment_zero] at hibp
  rw [s1BesselPoisson_zero]
  have hZpos : 0 < s1Moment z 0 := s1Moment_zero_pos z
  field_simp [hZpos.ne']
  linarith

lemma s1Ratio_pos (m : ℕ) {z : ℝ} (hz : 0 < z) : 0 < s1Ratio m z := by
  unfold s1Ratio
  refine mul_pos (div_pos hz (by positivity)) (div_pos (s1BesselPoisson_pos (m + 1) z) (s1BesselPoisson_pos m z))

/-- Continued-fraction step for `I₁(z)/I₀(z)`: `s1CfStep m z x = z / ((2*m + 2) + z * x)`. -/
noncomputable def s1CfStep (m : ℕ) (z x : ℝ) : ℝ :=
  z / ((2 * m + 2 : ℝ) + z * x)

/-- Depth-`n` `S¹` continued-fraction approximant with tail `a`. -/
noncomputable def s1CfEval : ℕ → ℕ → ℝ → ℝ → ℝ
  | _, 0, _, a => a
  | m, n + 1, z, a => s1CfStep m z (s1CfEval (m + 1) n z a)

/-- Exact functional equation `s1Ratio m z = s1CfStep m z (s1Ratio (m + 1) z)` for all `0 < z`. -/
theorem s1Ratio_eq_s1CfStep (m : ℕ) {z : ℝ} (hz : 0 < z) :
    s1Ratio m z = s1CfStep m z (s1Ratio (m + 1) z) := by
  have h1 := s1BesselPoisson_ibp_first (m + 1) z
  have h2 := s1BesselPoisson_ibp_second m z
  have hPm : 0 < s1BesselPoisson m z := s1BesselPoisson_pos m z
  have hPm1 : 0 < s1BesselPoisson (m + 1) z := s1BesselPoisson_pos (m + 1) z
  have h2m1 : (0 : ℝ) < (2 * m + 1 : ℝ) := by positivity
  have h2m3 : (0 : ℝ) < (2 * (m + 1) + 1 : ℝ) := by positivity
  have hden : 0 < (2 * m + 2 : ℝ) + z * s1Ratio (m + 1) z := by
    have hr := s1Ratio_pos (m + 1) hz
    positivity
  unfold s1CfStep
  rw [eq_div_iff hden.ne']
  unfold s1Ratio
  have hcast : (2 * ((m + 1 : ℕ) : ℝ) + 1 : ℝ) = (2 * m + 3 : ℝ) := by push_cast; ring
  have hEq :
      (2 * m + 1 : ℝ) * s1BesselPoisson m z * (2 * m + 3 : ℝ) =
        ((2 * m + 2 : ℝ) * (2 * m + 3 : ℝ) * s1BesselPoisson (m + 1) z +
          z ^ 2 * s1BesselPoisson (m + 2) z) := by
    have h1' : z * s1BesselPoisson (m + 2) z = (2 * m + 3 : ℝ) * s1BesselCosMoment (m + 1) z := by
      rw [hcast] at h1
      exact h1
    nlinarith [h1', h2]
  field_simp [h2m1.ne', h2m3.ne', hPm.ne', hPm1.ne']
  rw [hcast]
  nlinarith [hEq]

lemma s1Ratio_eq_s1CfEval (m : ℕ) : ∀ (n : ℕ) {z : ℝ}, 0 < z →
    s1Ratio m z = s1CfEval m n z (s1Ratio (m + n) z)
  | 0, _, _ => by simp [s1CfEval]
  | n + 1, z, hz => by
      rw [s1CfEval, s1Ratio_eq_s1CfStep m hz, s1Ratio_eq_s1CfEval (m + 1) n hz,
        show m + 1 + n = m + (n + 1) by omega]

lemma s1CfStep_nonneg (m : ℕ) {z x : ℝ} (hz : 0 < z) (hx : 0 ≤ x) : 0 ≤ s1CfStep m z x := by
  unfold s1CfStep
  exact div_nonneg hz.le (by positivity)

lemma s1CfEval_nonneg (m : ℕ) : ∀ (n : ℕ) {z a : ℝ}, 0 < z → 0 ≤ a → 0 ≤ s1CfEval m n z a
  | 0, _, _, _, ha => ha
  | n + 1, _, _, hz, ha => s1CfStep_nonneg m hz (s1CfEval_nonneg (m + 1) n hz ha)

lemma s1CfStep_strictAnti_nonneg (m : ℕ) {z x y : ℝ} (hz : 0 < z) (hx : 0 ≤ x) (hxy : x < y) :
    s1CfStep m z y < s1CfStep m z x := by
  unfold s1CfStep
  have hdx : 0 < (2 * m + 2 : ℝ) + z * x := by positivity
  have hlt : (2 * m + 2 : ℝ) + z * x < (2 * m + 2 : ℝ) + z * y := by nlinarith
  exact div_lt_div_of_pos_left hz hdx hlt

lemma s1CfEval_parity_mono : ∀ (k : ℕ) {z a b : ℝ}, 0 < z → 0 ≤ a → a < b →
    (∀ m, s1CfEval m (2 * k) z a < s1CfEval m (2 * k) z b) ∧
    (∀ m, s1CfEval m (2 * k + 1) z b < s1CfEval m (2 * k + 1) z a)
  | 0, _, _, _, hz, ha, hab =>
      ⟨fun _ => by simpa [s1CfEval] using hab,
       fun m => by
         simpa [s1CfEval] using s1CfStep_strictAnti_nonneg m hz ha hab⟩
  | k + 1, z, a, b, hz, ha, hab => by
      obtain ⟨_, ih_odd⟩ := s1CfEval_parity_mono k hz ha hab
      have heven : ∀ m, s1CfEval m (2 * (k + 1)) z a < s1CfEval m (2 * (k + 1)) z b := fun m => by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, s1CfEval, s1CfEval]
        exact s1CfStep_strictAnti_nonneg m hz
          (s1CfEval_nonneg (m + 1) (2 * k + 1) hz (le_trans ha hab.le)) (ih_odd (m + 1))
      refine ⟨heven, fun m => ?_⟩
      rw [s1CfEval, s1CfEval]
      exact s1CfStep_strictAnti_nonneg m hz
        (s1CfEval_nonneg (m + 1) (2 * (k + 1)) hz ha) (heven (m + 1))

/-- Depth-`2k` certified lower convergent for `s1HeatBathMean z = I₁(z)/I₀(z)`. -/
noncomputable def s1CfLower (k : ℕ) (z : ℝ) : ℝ := s1CfEval 0 (2 * k) z 0

/-- Depth-`(2k+1)` certified upper convergent for `s1HeatBathMean z = I₁(z)/I₀(z)`. -/
noncomputable def s1CfUpper (k : ℕ) (z : ℝ) : ℝ := s1CfEval 0 (2 * k + 1) z 0

theorem s1CfLower_lt_s1HeatBathMean (k : ℕ) {z : ℝ} (hz : 0 < z) :
    s1CfLower k z < s1HeatBathMean z := by
  rw [← s1Ratio_zero, s1Ratio_eq_s1CfEval 0 (2 * k) hz]
  exact (s1CfEval_parity_mono k hz le_rfl (s1Ratio_pos (0 + 2 * k) hz)).1 0

theorem s1HeatBathMean_lt_s1CfUpper (k : ℕ) {z : ℝ} (hz : 0 < z) :
    s1HeatBathMean z < s1CfUpper k z := by
  rw [← s1Ratio_zero, s1Ratio_eq_s1CfEval 0 (2 * k + 1) hz]
  exact (s1CfEval_parity_mono k hz le_rfl (s1Ratio_pos (0 + (2 * k + 1)) hz)).2 0

/-! ## Section 3: Certified `S¹` Variance Enclosures & `SU(2) > U(1)` Separation at `z = 3, 4, 6` -/

lemma s1CfLower_three_three : s1CfLower 3 3 = (14088 / 17393 : ℝ) := by
  norm_num [s1CfLower, s1CfEval, s1CfStep]

lemma s1CfUpper_three_three : s1CfUpper 3 3 = (207123 / 255712 : ℝ) := by
  norm_num [s1CfUpper, s1CfEval, s1CfStep]

lemma s1CfLower_four_four : s1CfLower 4 4 = (3790 / 4389 : ℝ) := by
  norm_num [s1CfLower, s1CfEval, s1CfStep]

lemma s1CfUpper_four_four : s1CfUpper 4 4 = (4486 / 5195 : ℝ) := by
  norm_num [s1CfUpper, s1CfEval, s1CfStep]

lemma s1CfLower_four_six : s1CfLower 4 6 = (96060 / 105289 : ℝ) := by
  norm_num [s1CfLower, s1CfEval, s1CfStep]

lemma s1CfUpper_four_six : s1CfUpper 4 6 = (11847 / 12985 : ℝ) := by
  norm_num [s1CfUpper, s1CfEval, s1CfStep]

/-- **Headline Theorem 1 (`su2_vs_u1_var_separation_z3`):**
    At `z = 3`: `s1HeatBathVar 3 ∈ (739 / 10000, 740 / 10000)` and
    **`s3HeatBathVar 3 / s1HeatBathVar 3 > 14 / 10`** (`> 1.47×`, exact `1.48×`). -/
theorem su2_vs_u1_var_separation_z3 :
    (739 / 10000 : ℝ) < s1HeatBathVar 3 ∧
    s1HeatBathVar 3 < (740 / 10000 : ℝ) ∧
    (14 / 10 : ℝ) < s3HeatBathVar 3 / s1HeatBathVar 3 := by
  have hm1 : (14088 / 17393 : ℝ) < s1HeatBathMean 3 := by
    rw [← s1CfLower_three_three]; exact s1CfLower_lt_s1HeatBathMean 3 (by norm_num)
  have hm2 : s1HeatBathMean 3 < (207123 / 255712 : ℝ) := by
    rw [← s1CfUpper_three_three]; exact s1HeatBathMean_lt_s1CfUpper 3 (by norm_num)
  have hv := s1HeatBathVar_enclosure_of_mean_enclosure (by norm_num) (by norm_num) hm1 hm2
  have hlo : (739 / 10000 : ℝ) <
      1 - (207123 / 255712 : ℝ) / 3 - (207123 / 255712 : ℝ) ^ 2 := by norm_num
  have hhi : 1 - (14088 / 17393 : ℝ) / 3 - (14088 / 17393 : ℝ) ^ 2 < (740 / 10000 : ℝ) := by
    norm_num
  have hvlo : (739 / 10000 : ℝ) < s1HeatBathVar 3 := lt_trans hlo hv.1
  have hvhi : s1HeatBathVar 3 < (740 / 10000 : ℝ) := lt_trans hv.2 hhi
  have hs3 : (1095 / 10000 : ℝ) < s3HeatBathVar 3 := s3HeatBathVar_z3_bounds.1
  refine ⟨hvlo, hvhi, ?_⟩
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- **Headline Theorem 2 (`su2_vs_u1_var_separation_z4`):**
    At `z = 4`: `s1HeatBathVar 4 ∈ (384 / 10000, 385 / 10000)` and
    **`s3HeatBathVar 4 / s1HeatBathVar 4 > 19 / 10`** (`> 1.90×`, exact `1.91×`). -/
theorem su2_vs_u1_var_separation_z4 :
    (384 / 10000 : ℝ) < s1HeatBathVar 4 ∧
    s1HeatBathVar 4 < (385 / 10000 : ℝ) ∧
    (19 / 10 : ℝ) < s3HeatBathVar 4 / s1HeatBathVar 4 := by
  have hm1 : (3790 / 4389 : ℝ) < s1HeatBathMean 4 := by
    rw [← s1CfLower_four_four]; exact s1CfLower_lt_s1HeatBathMean 4 (by norm_num)
  have hm2 : s1HeatBathMean 4 < (4486 / 5195 : ℝ) := by
    rw [← s1CfUpper_four_four]; exact s1HeatBathMean_lt_s1CfUpper 4 (by norm_num)
  have hv := s1HeatBathVar_enclosure_of_mean_enclosure (by norm_num) (by norm_num) hm1 hm2
  have hlo : (384 / 10000 : ℝ) <
      1 - (4486 / 5195 : ℝ) / 4 - (4486 / 5195 : ℝ) ^ 2 := by norm_num
  have hhi : 1 - (3790 / 4389 : ℝ) / 4 - (3790 / 4389 : ℝ) ^ 2 < (385 / 10000 : ℝ) := by
    norm_num
  have hvlo : (384 / 10000 : ℝ) < s1HeatBathVar 4 := lt_trans hlo hv.1
  have hvhi : s1HeatBathVar 4 < (385 / 10000 : ℝ) := lt_trans hv.2 hhi
  have hs3 : (734 / 10000 : ℝ) < s3HeatBathVar 4 := s3HeatBathVar_z4_bounds.1
  refine ⟨hvlo, hvhi, ?_⟩
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- **Headline Theorem 3 (`su2_vs_u1_var_separation_z6`):**
    At `z = 6`: `s1HeatBathVar 6 ∈ (155 / 10000, 156 / 10000)`,
    **`s3HeatBathVar 6 > 2 * s1HeatBathVar 6`**, and
    **`s3HeatBathVar 6 / s1HeatBathVar 6 > 235 / 100`** (`> 2.35×`, approaching `3×`!). -/
theorem su2_vs_u1_var_separation_z6 :
    (155 / 10000 : ℝ) < s1HeatBathVar 6 ∧
    s1HeatBathVar 6 < (156 / 10000 : ℝ) ∧
    2 * s1HeatBathVar 6 < s3HeatBathVar 6 ∧
    (235 / 100 : ℝ) < s3HeatBathVar 6 / s1HeatBathVar 6 := by
  have hm1 : (96060 / 105289 : ℝ) < s1HeatBathMean 6 := by
    rw [← s1CfLower_four_six]; exact s1CfLower_lt_s1HeatBathMean 4 (by norm_num)
  have hm2 : s1HeatBathMean 6 < (11847 / 12985 : ℝ) := by
    rw [← s1CfUpper_four_six]; exact s1HeatBathMean_lt_s1CfUpper 4 (by norm_num)
  have hv := s1HeatBathVar_enclosure_of_mean_enclosure (by norm_num) (by norm_num) hm1 hm2
  have hlo : (155 / 10000 : ℝ) <
      1 - (11847 / 12985 : ℝ) / 6 - (11847 / 12985 : ℝ) ^ 2 := by norm_num
  have hhi : 1 - (96060 / 105289 : ℝ) / 6 - (96060 / 105289 : ℝ) ^ 2 < (156 / 10000 : ℝ) := by
    norm_num
  have hvlo : (155 / 10000 : ℝ) < s1HeatBathVar 6 := lt_trans hlo hv.1
  have hvhi : s1HeatBathVar 6 < (156 / 10000 : ℝ) := lt_trans hv.2 hhi
  have hs3 : (368 / 10000 : ℝ) < s3HeatBathVar 6 := s3HeatBathVar_z6_bounds.1
  refine ⟨hvlo, hvhi, by linarith, ?_⟩
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- **Master Wave 10 Unconditional Separation Theorem:**
    Packages the exact `S¹` vs `S³` Schwinger–Dyson contrast (`1` vs `3` tangent modes),
    exact susceptibility identities, and quantitative `SU(2) > U(1)` variance separation
    (`> 1.4×` at `z = 3`, `> 1.9×` at `z = 4`, `> 2.35×` and strictly `> 2×` at `z = 6`). -/
theorem unconditional_su2_vs_u1_single_link_variance_separation_master :
    (∀ z : ℝ, HasDerivAt s1HeatBathMean (s1HeatBathVar z) z) ∧
    (∀ z : ℝ, z ≠ 0 →
      s1HeatBathVar z = 1 - s1HeatBathMean z / z - (s1HeatBathMean z) ^ 2) ∧
    (∀ z : ℝ, z ≠ 0 →
      s3HeatBathVar z = 1 - 3 * s3HeatBathMean z / z - (s3HeatBathMean z) ^ 2) ∧
    (14 / 10 : ℝ) < s3HeatBathVar 3 / s1HeatBathVar 3 ∧
    (19 / 10 : ℝ) < s3HeatBathVar 4 / s1HeatBathVar 4 ∧
    2 * s1HeatBathVar 6 < s3HeatBathVar 6 ∧
    (235 / 100 : ℝ) < s3HeatBathVar 6 / s1HeatBathVar 6 :=
  ⟨hasDerivAt_s1HeatBathMean,
   fun _ hz => s1HeatBathVar_eq_closed_form hz,
   fun _ hz => s3HeatBathVar_eq_closed_form hz,
   su2_vs_u1_var_separation_z3.2.2,
   su2_vs_u1_var_separation_z4.2.2,
   su2_vs_u1_var_separation_z6.2.2.1,
   su2_vs_u1_var_separation_z6.2.2.2⟩

#print axioms MathIR.YM.SU2VsU1ContinuousSingleLinkVarianceSeparationBridge.s1Moment_sd_base
#print axioms MathIR.YM.SU2VsU1ContinuousSingleLinkVarianceSeparationBridge.hasDerivAt_s1HeatBathMean
#print axioms MathIR.YM.SU2VsU1ContinuousSingleLinkVarianceSeparationBridge.s1HeatBathVar_eq_closed_form
#print axioms MathIR.YM.SU2VsU1ContinuousSingleLinkVarianceSeparationBridge.s1CfLower_lt_s1HeatBathMean
#print axioms MathIR.YM.SU2VsU1ContinuousSingleLinkVarianceSeparationBridge.s1HeatBathMean_lt_s1CfUpper
#print axioms MathIR.YM.SU2VsU1ContinuousSingleLinkVarianceSeparationBridge.su2_vs_u1_var_separation_z3
#print axioms MathIR.YM.SU2VsU1ContinuousSingleLinkVarianceSeparationBridge.su2_vs_u1_var_separation_z4
#print axioms MathIR.YM.SU2VsU1ContinuousSingleLinkVarianceSeparationBridge.su2_vs_u1_var_separation_z6
#print axioms MathIR.YM.SU2VsU1ContinuousSingleLinkVarianceSeparationBridge.unconditional_su2_vs_u1_single_link_variance_separation_master

end MathIR.YM.SU2VsU1ContinuousSingleLinkVarianceSeparationBridge
