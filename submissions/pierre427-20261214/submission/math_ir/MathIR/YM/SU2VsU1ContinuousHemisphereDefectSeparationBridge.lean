/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge
import MathIR.YM.SU2VsU1ContinuousSingleLinkVarianceSeparationBridge

/-!
# Wave 11 Bridge (Wall 2): Unconditional `SU(2)` (`S³`) vs `U(1)` (`S¹`) Hemisphere Defect-Probability Separation (`> 2.5×`, `> 3.5×`, `> 5×`) Across `z = 3, 4, 6`

Proves an **unconditional, zero-abstract-hypothesis quantitative hemisphere defect-probability
separation** showing that continuous `SU(2)` (`S³`) has dramatically MORE hemisphere large-field
defects (`x ≤ 0`) than continuous `U(1)` (`S¹`) under a common external staple field `z`, growing
linearly in `z` because `S³`'s 3 transverse Goldstone modes suppress the ordered peak
`Z_{S³} ~ e^z / z^{3/2}` by an extra `1 / z` compared to `S¹`'s `Z_{S¹} ~ e^z / z^{1/2}`:

### Main Results (Zero Abstract Moment Hypotheses!)
1. **Exact `S¹` (`U(1)`) Hemisphere Defect Probability & Envelope Bounds (Section 1):**
   - `s1HeatBathDefectProb z := (∫ θ in (Real.pi / 2)..Real.pi, Real.exp (z * Real.cos θ)) / s1Moment z 0`.
   - Exact upper-bound engine on `∫_0^{π/2} exp(-z sin u) du` (via 3-piece concave secant chords of
     `u - u³ / 6 ≤ sin u` on `[0, 1/2]`, `[1/2, 1]`, `[1, π/2]`) and lower-bound engine on
     `∫_0^{π/2} exp(z cos θ) dθ` (via 4 secant chords of `1 - θ² / 2 ≤ cos θ` on `[0, 1]` plus
     `cos θ ≥ (23/24) * (3/2 - θ)` on `[1, 3/2]`).
   - Exact `S³` lower-bound ratio transfer (`s3HeatBathDefectProb_ge_of_shifted_bounds`):
     reuses Wave 7's exact tangent/secant `shiftedS3Weight` engine in the reverse direction.
2. **Certified Unconditional `S¹` Upper Bounds & `S³` Lower Bounds at `z = 3, 4, 6` (Sections 2–4):**
   - **`z = 3` (`su2_vs_u1_defect_separation_z3`):**
     `s1HeatBathDefectProb 3 < 265 / 10000` (`2.65%`), `s3HeatBathDefectProb 3 0 > 688 / 10000` (`6.88%`),
     and **`s3HeatBathDefectProb 3 0 > (5 / 2) * s1HeatBathDefectProb 3`** (exact `2.96×`)!
   - **`z = 4` (`su2_vs_u1_defect_separation_z4`):**
     `s1HeatBathDefectProb 4 < 84 / 10000` (`0.84%`), `s3HeatBathDefectProb 4 0 > 295 / 10000` (`2.95%`),
     and **`s3HeatBathDefectProb 4 0 > (7 / 2) * s1HeatBathDefectProb 4`** (exact `4.00×`)!
   - **`z = 6` (`su2_vs_u1_defect_separation_z6`):**
     `s1HeatBathDefectProb 6 < 9 / 10000` (`0.09%`), `s3HeatBathDefectProb 6 0 > 49 / 10000` (`0.49%`),
     and **`s3HeatBathDefectProb 6 0 > 5 * s1HeatBathDefectProb 6`** (exact `6.15×`, **more than `5×`
     as many hemisphere defects as `U(1)`!**)!
3. **Unified `SU(2) ≠ U(1)` Single-Link Disorder & Defect Separation Master Theorem (Section 5):**
   - `unconditional_su2_vs_u1_disorder_and_defect_separation_master`: bundles Wave 10's variance
     separation (`> 1.4×`, `> 1.9×`, `> 2.35×` at `z = 3, 4, 6`) together with Wave 11's hemisphere
     defect-probability separation (`> 2.5×`, `> 3.5×`, `> 5×` at `z = 3, 4, 6`)!

### `what_it_does_not_establish` (Honest Scope Boundary)
- **Single-link conditional vs. joint 4D bulk Wilson measure:** This module proves exact
  single-link conditional `SU(2) ≠ U(1)` hemisphere-defect separation under a common external
  staple field `z`. It does **not** by itself prove the 4D bulk mass gap in `β ∈ [1.5, 15]`, close
  Wall 1, or establish the continuum 4D Yang–Mills mass gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace MathIR.YM.SU2VsU1ContinuousHemisphereDefectSeparationBridge

open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2ContinuousS3BesselPutinarHawkinsSimonBridge
open MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge
open MathIR.YM.SU2ContinuousS3SusceptibilityAndStiffnessBridge
open MathIR.YM.SU2VsU1ContinuousSingleLinkVarianceSeparationBridge

/-! ## Section 1: `S¹` Hemisphere Defect Probability & Elementary Trig/Exponential Envelope Lemmas -/

/-- Exact continuous `S¹` (`U(1)`) hemisphere defect probability `P_{S¹}(cos θ ≤ 0 | z)`:
    `(∫ θ in (π/2)..π, exp(z cos θ) dθ) / s1Moment z 0`. -/
noncomputable def s1HeatBathDefectProb (z : ℝ) : ℝ :=
  (∫ θ in (Real.pi / 2)..Real.pi, Real.exp (z * Real.cos θ)) / s1Moment z 0

lemma exp_cos_integrable (z a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ => Real.exp (z * Real.cos θ)) volume a b :=
  (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable a b

lemma exp_neg_sin_integrable (z a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => Real.exp (-(z * Real.sin u))) volume a b :=
  (Real.continuous_exp.comp (continuous_const.mul Real.continuous_sin).neg).intervalIntegrable a b

/-- Ratio upper bound for `s1HeatBathDefectProb z`:
    if `∫_{π/2}^π exp(z cos θ) ≤ U` and `0 < L ≤ ∫_0^{π/2} exp(z cos θ)`, then
    `s1HeatBathDefectProb z ≤ U / (U + L)`. -/
theorem s1HeatBathDefectProb_le_of_bounds {z U L : ℝ}
    (hU_nn : 0 ≤ U) (hL_pos : 0 < L)
    (hN_le : ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (z * Real.cos θ) ≤ U)
    (hP_ge : L ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (z * Real.cos θ)) :
    s1HeatBathDefectProb z ≤ U / (U + L) := by
  have hSplit :
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (z * Real.cos θ)) +
        (∫ θ in (Real.pi / 2)..Real.pi, Real.exp (z * Real.cos θ)) = s1Moment z 0 := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (exp_cos_integrable z 0 (Real.pi / 2)) (exp_cos_integrable z (Real.pi / 2) Real.pi)
    simpa [s1Moment] using h
  have hN_nn : 0 ≤ ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (z * Real.cos θ) :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => (Real.exp_pos _).le
  have hZpos : 0 < s1Moment z 0 := s1Moment_zero_pos z
  have hUL_pos : 0 < U + L := by linarith
  unfold s1HeatBathDefectProb
  rw [div_le_div_iff₀ hZpos hUL_pos]
  nlinarith

/-- Reverse ratio lower bound for `s3HeatBathDefectProb z 0`:
    if `0 ≤ L ≤ ∫_{-1}^0 shiftedS3Weight z` and `∫_0^1 shiftedS3Weight z ≤ U` (`0 < L + U`), then
    `L / (L + U) ≤ s3HeatBathDefectProb z 0`. -/
theorem s3HeatBathDefectProb_ge_of_shifted_bounds {z L U : ℝ}
    (hL_nn : 0 ≤ L) (hLU_pos : 0 < L + U)
    (hN_ge : L ≤ ∫ x in (-1 : ℝ)..0, shiftedS3Weight z x)
    (hP_le : ∫ x in (0 : ℝ)..1, shiftedS3Weight z x ≤ U) :
    L / (L + U) ≤ s3HeatBathDefectProb z 0 := by
  have hN_eq : ∫ x in (-1 : ℝ)..0, shiftedS3Weight z x = Real.exp z * s3DefectMass z 0 := by
    have hfun : shiftedS3Weight z = fun x => Real.exp z * s3Weight z x :=
      funext (shiftedS3Weight_eq z)
    rw [hfun, intervalIntegral.integral_const_mul]; rfl
  have hTot_eq : ∫ x in (-1 : ℝ)..1, shiftedS3Weight z x = Real.exp z * s3Moment z 0 := by
    have hfun : shiftedS3Weight z = fun x => Real.exp z * s3Weight z x :=
      funext (shiftedS3Weight_eq z)
    rw [hfun, intervalIntegral.integral_const_mul]; simp [s3Moment]
  have hSplit :
      (∫ x in (-1 : ℝ)..0, shiftedS3Weight z x) + (∫ x in (0 : ℝ)..1, shiftedS3Weight z x) =
        ∫ x in (-1 : ℝ)..1, shiftedS3Weight z x :=
    intervalIntegral.integral_add_adjacent_intervals
      (shiftedS3Weight_integrable z (-1) 0) (shiftedS3Weight_integrable z 0 1)
  have hP_nn : 0 ≤ ∫ x in (0 : ℝ)..1, shiftedS3Weight z x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => shiftedS3Weight_nonneg z x
  have hDen_pos : 0 < ∫ x in (-1 : ℝ)..1, shiftedS3Weight z x := by
    rw [hTot_eq]; exact mul_pos (Real.exp_pos z) (s3Moment_zero_pos z)
  have hprob :
      s3HeatBathDefectProb z 0 =
        (∫ x in (-1 : ℝ)..0, shiftedS3Weight z x) /
          (∫ x in (-1 : ℝ)..1, shiftedS3Weight z x) := by
    unfold s3HeatBathDefectProb
    rw [hN_eq, hTot_eq, mul_div_mul_left _ _ (Real.exp_pos z).ne']
  rw [hprob, div_le_div_iff₀ hLU_pos hDen_pos]
  nlinarith

/-- Change of variables `θ = u + π / 2`: `∫_{π/2}^π exp(z cos θ) = ∫_0^{π/2} exp(-z sin u)`. -/
lemma s1_defect_integral_eq_neg_sin (z : ℝ) :
    ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (z * Real.cos θ) =
      ∫ u in (0 : ℝ)..(Real.pi / 2), Real.exp (-(z * Real.sin u)) := by
  have h := intervalIntegral.integral_comp_add_right
    (f := fun θ : ℝ => Real.exp (z * Real.cos θ)) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
  have h1 : (0 : ℝ) + Real.pi / 2 = Real.pi / 2 := by ring
  have h2 : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
  rw [h1, h2] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [Real.cos_add_pi_div_two]
  ring_nf

/-- Elementary `1 - θ² / 2 ≤ cos θ` for all `θ : ℝ` (via FTC from `sin t ≤ t`). -/
lemma one_sub_sq_div_two_le_cos (θ : ℝ) : 1 - θ ^ 2 / 2 ≤ Real.cos θ := by
  have hcos_even : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    have h1 : ∫ s in (0 : ℝ)..t, Real.sin s ≤ ∫ s in (0 : ℝ)..t, s := by
      apply intervalIntegral.integral_mono_on ht
        (Real.continuous_sin.intervalIntegrable 0 t) (continuous_id.intervalIntegrable 0 t)
      intro s hs
      exact Real.sin_le hs.1
    have hsin : ∫ s in (0 : ℝ)..t, Real.sin s = 1 - Real.cos t := by
      rw [integral_sin, Real.cos_zero]
    have hid : ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := by
      rw [integral_id]
      ring
    linarith
  rcases le_total 0 θ with h | h
  · exact hcos_even θ h
  · have := hcos_even (-θ) (by linarith)
    simpa [Real.cos_neg] using this

/-- Elementary `u - u³ / 6 ≤ sin u` for all `0 ≤ u` (via FTC from `1 - t² / 2 ≤ cos t`). -/
lemma sub_cube_le_sin {u : ℝ} (hu0 : 0 ≤ u) :
    u - u ^ 3 / 6 ≤ Real.sin u := by
  have h1 : ∫ t in (0 : ℝ)..u, (1 - t ^ 2 / 2) ≤ ∫ t in (0 : ℝ)..u, Real.cos t := by
    apply intervalIntegral.integral_mono_on hu0
      ((continuous_const.sub ((continuous_pow 2).div_const 2)).intervalIntegrable 0 u)
      (Real.continuous_cos.intervalIntegrable 0 u)
    intro t _
    exact one_sub_sq_div_two_le_cos t
  have hcos : ∫ t in (0 : ℝ)..u, Real.cos t = Real.sin u := by
    rw [integral_cos, Real.sin_zero, sub_zero]
  have hpoly : ∫ t in (0 : ℝ)..u, (1 - t ^ 2 / 2) = u - u ^ 3 / 6 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
          (((continuous_pow 2).div_const 2).intervalIntegrable 0 u),
        intervalIntegral.integral_const, intervalIntegral.integral_div, integral_pow]
    norm_num
    ring
  linarith

/-- Exact FTC integral of `exp(c0 + c1 * u)` on `[a, b]` (`c1 ≠ 0`). -/
lemma integral_exp_linear {c0 c1 a b : ℝ} (hc1 : c1 ≠ 0) :
    ∫ u in a..b, Real.exp (c0 + c1 * u) =
      (Real.exp (c0 + c1 * b) - Real.exp (c0 + c1 * a)) / c1 := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Real.exp (c0 + c1 * t) / c1) (Real.exp (c0 + c1 * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => c0 + c1 * t) c1 u := by
      simpa [mul_one] using ((hasDerivAt_id u).const_mul c1).const_add c0
    have h2 := h1.exp.div_const c1
    have hsimp : Real.exp (c0 + c1 * u) * c1 / c1 = Real.exp (c0 + c1 * u) :=
      mul_div_cancel_right₀ _ hc1
    exact h2.congr_deriv hsimp
  have hint : IntervalIntegrable (fun u : ℝ => Real.exp (c0 + c1 * u)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

/-- **General 3-Piece Upper Bound on `∫_{π/2}^π exp(z cos θ) dθ` (all `0 < z`):**
    Splits `[0, π/2]` into `[0, 1/2]`, `[1/2, 1]`, `[1, π/2]` using secant chords of `u - u³/6 ≤ sin u`:
      `∫_{π/2}^π exp(z cos θ) ≤ 24/(23 z) + (24/(17 z) - 24/(23 z)) * exp(-23 z/48) + (58/100 - 24/(17 z)) * exp(-5 z/6)`. -/
theorem s1_defect_integral_upper_general {z : ℝ} (hz : 0 < z) :
    ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (z * Real.cos θ) ≤
      (24 / (23 * z)) +
      (24 / (17 * z) - 24 / (23 * z)) * Real.exp (-(23 * z / 48)) +
      (58 / 100 - 24 / (17 * z)) * Real.exp (-(5 * z / 6)) := by
  rw [s1_defect_integral_eq_neg_sin]
  have hpi_lt : Real.pi / 2 < 158 / 100 := by linarith [Real.pi_lt_d2]
  have h1_le_pi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  -- Piece 1: [0, 1/2], sin u >= (23/24) * u
  have hA : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-(z * Real.sin u)) ≤
      (24 / (23 * z)) * (1 - Real.exp (-(23 * z / 48))) := by
    have hle : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-(z * Real.sin u)) ≤
        ∫ u in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (0 + (-(23 * z / 24)) * u) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (exp_neg_sin_integrable z 0 (1 / 2))
        ((Real.continuous_exp.comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable 0 (1 / 2))
      intro u hu
      apply Real.exp_le_exp.mpr
      have hs : u - u ^ 3 / 6 ≤ Real.sin u := sub_cube_le_sin hu.1
      have hchord : (23 / 24 : ℝ) * u ≤ u - u ^ 3 / 6 := by
        have hfact : (u - u ^ 3 / 6) - (23 / 24 : ℝ) * u = u * (1 / 4 - u ^ 2) / 6 := by ring
        have hnn : 0 ≤ u * (1 / 4 - u ^ 2) / 6 := by
          have h1 : 0 ≤ 1 / 4 - u ^ 2 := by nlinarith [hu.1, hu.2]
          exact div_nonneg (mul_nonneg hu.1 h1) (by norm_num)
        linarith
      have hmul := mul_le_mul_of_nonneg_left (hchord.trans hs) hz.le
      dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
      linarith
    rw [integral_exp_linear (by linarith : -(23 * z / 24) ≠ 0)] at hle
    have hsimp :
        (Real.exp (0 + -(23 * z / 24) * (1 / 2)) - Real.exp (0 + -(23 * z / 24) * 0)) /
            -(23 * z / 24) =
          (24 / (23 * z)) * (1 - Real.exp (-(23 * z / 48))) := by
      have h1 : (0 : ℝ) + -(23 * z / 24) * (1 / 2) = -(23 * z / 48) := by ring
      have h2 : (0 : ℝ) + -(23 * z / 24) * 0 = 0 := by ring
      rw [h1, h2, Real.exp_zero]
      field_simp [hz.ne']
      ring
    linarith
  -- Piece 2: [1/2, 1], sin u >= 1/8 + (17/24) * u
  have hB : ∫ u in (1 / 2 : ℝ)..(1 : ℝ), Real.exp (-(z * Real.sin u)) ≤
      (24 / (17 * z)) * (Real.exp (-(23 * z / 48)) - Real.exp (-(5 * z / 6))) := by
    have hle : ∫ u in (1 / 2 : ℝ)..(1 : ℝ), Real.exp (-(z * Real.sin u)) ≤
        ∫ u in (1 / 2 : ℝ)..(1 : ℝ), Real.exp (-(z / 8) + (-(17 * z / 24)) * u) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (exp_neg_sin_integrable z (1 / 2) 1)
        ((Real.continuous_exp.comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable (1 / 2) 1)
      intro u hu
      apply Real.exp_le_exp.mpr
      have hs : u - u ^ 3 / 6 ≤ Real.sin u := sub_cube_le_sin (by linarith [hu.1])
      have hchord : (1 / 8 : ℝ) + (17 / 24 : ℝ) * u ≤ u - u ^ 3 / 6 := by
        have hfact : (u - u ^ 3 / 6) - ((1 / 8 : ℝ) + (17 / 24 : ℝ) * u) =
            (u - 1 / 2) * (1 - u) * (u + 3 / 2) / 6 := by ring
        have hnn : 0 ≤ (u - 1 / 2) * (1 - u) * (u + 3 / 2) / 6 := by
          have h1 : 0 ≤ u - 1 / 2 := by linarith [hu.1]
          have h2 : 0 ≤ 1 - u := by linarith [hu.2]
          have h3 : 0 ≤ u + 3 / 2 := by linarith [hu.1]
          positivity
        linarith
      have hmul := mul_le_mul_of_nonneg_left (hchord.trans hs) hz.le
      dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
      linarith
    rw [integral_exp_linear (by linarith : -(17 * z / 24) ≠ 0)] at hle
    have hsimp :
        (Real.exp (-(z / 8) + -(17 * z / 24) * 1) - Real.exp (-(z / 8) + -(17 * z / 24) * (1 / 2))) /
            -(17 * z / 24) =
          (24 / (17 * z)) * (Real.exp (-(23 * z / 48)) - Real.exp (-(5 * z / 6))) := by
      have h1 : -(z / 8) + -(17 * z / 24) * 1 = -(5 * z / 6) := by ring
      have h2 : -(z / 8) + -(17 * z / 24) * (1 / 2) = -(23 * z / 48) := by ring
      rw [h1, h2]
      field_simp [hz.ne']
      ring
    linarith
  -- Piece 3: [1, π/2], sin u >= sin 1 >= 5/6
  have hC : ∫ u in (1 : ℝ)..(Real.pi / 2), Real.exp (-(z * Real.sin u)) ≤
      (58 / 100 : ℝ) * Real.exp (-(5 * z / 6)) := by
    have hle : ∫ u in (1 : ℝ)..(Real.pi / 2), Real.exp (-(z * Real.sin u)) ≤
        ∫ _ in (1 : ℝ)..(Real.pi / 2), Real.exp (-(5 * z / 6)) := by
      apply intervalIntegral.integral_mono_on h1_le_pi2
        (exp_neg_sin_integrable z 1 (Real.pi / 2)) intervalIntegrable_const
      intro u hu
      apply Real.exp_le_exp.mpr
      have hsin1 : (5 / 6 : ℝ) ≤ Real.sin 1 := by
        have := sub_cube_le_sin (by norm_num : (0 : ℝ) ≤ 1)
        norm_num at this; exact this
      have hmono : Real.sin 1 ≤ Real.sin u :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) hu.2 hu.1
      nlinarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlen : Real.pi / 2 - 1 ≤ 58 / 100 := by linarith
    have hmul : (Real.pi / 2 - 1) * Real.exp (-(5 * z / 6)) ≤
        (58 / 100 : ℝ) * Real.exp (-(5 * z / 6)) :=
      mul_le_mul_of_nonneg_right hlen (Real.exp_pos _).le
    linarith
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (exp_neg_sin_integrable z 0 (1 / 2)) (exp_neg_sin_integrable z (1 / 2) 1)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (exp_neg_sin_integrable z 0 1) (exp_neg_sin_integrable z 1 (Real.pi / 2))
  linarith

/-- One-subinterval secant-chord lower bound on `∫_a^b exp(z cos θ) dθ` (`0 ≤ a < b`)
    from `1 - θ² / 2 ≤ cos θ`. -/
lemma chord_cos_le_integral_exp {z a b L : ℝ}
    (hz : 0 < z) (ha0 : 0 ≤ a) (hab : a < b)
    (hL : L * (z * (a + b) / 2) ≤ Real.exp (z * (1 - a ^ 2 / 2)) - Real.exp (z * (1 - b ^ 2 / 2))) :
    L ≤ ∫ θ in a..b, Real.exp (z * Real.cos θ) := by
  have hab_pos : 0 < a + b := by linarith
  have hden_pos : 0 < z * (a + b) / 2 := by positivity
  have hge : ∫ θ in a..b, Real.exp (z * (1 + a * b / 2) + (-(z * (a + b) / 2)) * θ) ≤
      ∫ θ in a..b, Real.exp (z * Real.cos θ) := by
    apply intervalIntegral.integral_mono_on hab.le
      ((Real.continuous_exp.comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable a b)
      (exp_cos_integrable z a b)
    intro θ hθ
    apply Real.exp_le_exp.mpr
    have hc := one_sub_sq_div_two_le_cos θ
    have hchord : 1 + a * b / 2 - (a + b) / 2 * θ ≤ 1 - θ ^ 2 / 2 := by
      have hfact : (1 - θ ^ 2 / 2) - (1 + a * b / 2 - (a + b) / 2 * θ) =
          (θ - a) * (b - θ) / 2 := by ring
      have hnn : 0 ≤ (θ - a) * (b - θ) / 2 := by
        have h1 : 0 ≤ θ - a := by linarith [hθ.1]
        have h2 : 0 ≤ b - θ := by linarith [hθ.2]
        positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left (hchord.trans hc) hz.le
    dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
    linarith
  rw [integral_exp_linear (by linarith : -(z * (a + b) / 2) ≠ 0)] at hge
  have hsimp :
      (Real.exp (z * (1 + a * b / 2) + -(z * (a + b) / 2) * b) -
        Real.exp (z * (1 + a * b / 2) + -(z * (a + b) / 2) * a)) / -(z * (a + b) / 2) =
      (Real.exp (z * (1 - a ^ 2 / 2)) - Real.exp (z * (1 - b ^ 2 / 2))) / (z * (a + b) / 2) := by
    have hb_eq : z * (1 + a * b / 2) + -(z * (a + b) / 2) * b = z * (1 - b ^ 2 / 2) := by ring
    have ha_eq : z * (1 + a * b / 2) + -(z * (a + b) / 2) * a = z * (1 - a ^ 2 / 2) := by ring
    rw [hb_eq, ha_eq]
    field_simp [hden_pos.ne']
    ring
  rw [hsimp] at hge
  exact ((le_div_iff₀ hden_pos).mpr hL).trans hge

/-- Lower bound on `∫_1^{π/2} exp(z cos θ) dθ` via `cos θ ≥ (23/24) * (3/2 - θ)` on `[1, 3/2]`. -/
lemma tail_cos_le_integral_exp {z : ℝ} (hz : 0 < z) :
    (24 / (23 * z)) * (Real.exp (23 * z / 48) - 1) ≤
      ∫ θ in (1 : ℝ)..(Real.pi / 2), Real.exp (z * Real.cos θ) := by
  have h32_le : (3 / 2 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (exp_cos_integrable z 1 (3 / 2)) (exp_cos_integrable z (3 / 2) (Real.pi / 2))
  have htail_nn : 0 ≤ ∫ θ in (3 / 2 : ℝ)..(Real.pi / 2), Real.exp (z * Real.cos θ) :=
    intervalIntegral.integral_nonneg h32_le fun _ _ => (Real.exp_pos _).le
  have hge : ∫ θ in (1 : ℝ)..(3 / 2 : ℝ), Real.exp (23 * z / 16 + (-(23 * z / 24)) * θ) ≤
      ∫ θ in (1 : ℝ)..(3 / 2 : ℝ), Real.exp (z * Real.cos θ) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((Real.continuous_exp.comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable 1 (3 / 2))
      (exp_cos_integrable z 1 (3 / 2))
    intro θ hθ
    apply Real.exp_le_exp.mpr
    have hu0 : 0 ≤ 3 / 2 - θ := by linarith [hθ.2]
    have hu1 : 3 / 2 - θ ≤ 1 / 2 := by linarith [hθ.1]
    have hcos_eq : Real.cos θ = Real.sin (Real.pi / 2 - θ) := (Real.sin_pi_div_two_sub θ).symm
    have hsin_mono : Real.sin (3 / 2 - θ) ≤ Real.sin (Real.pi / 2 - θ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_gt_three]) (by linarith [hθ.1]) (by linarith)
    have hsin_lb : (3 / 2 - θ) - (3 / 2 - θ) ^ 3 / 6 ≤ Real.sin (3 / 2 - θ) :=
      sub_cube_le_sin hu0
    have hlin : (23 / 24 : ℝ) * (3 / 2 - θ) ≤ (3 / 2 - θ) - (3 / 2 - θ) ^ 3 / 6 := by
      have hfact : ((3 / 2 - θ) - (3 / 2 - θ) ^ 3 / 6) - (23 / 24 : ℝ) * (3 / 2 - θ) =
          (3 / 2 - θ) * (1 / 4 - (3 / 2 - θ) ^ 2) / 6 := by ring
      have hnn : 0 ≤ (3 / 2 - θ) * (1 / 4 - (3 / 2 - θ) ^ 2) / 6 := by
        have h1 : 0 ≤ 1 / 4 - (3 / 2 - θ) ^ 2 := by nlinarith
        exact div_nonneg (mul_nonneg hu0 h1) (by norm_num)
      linarith
    rw [hcos_eq]
    have hmul := mul_le_mul_of_nonneg_left (hlin.trans (hsin_lb.trans hsin_mono)) hz.le
    dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
    linarith
  rw [integral_exp_linear (by linarith : -(23 * z / 24) ≠ 0)] at hge
  have hsimp :
      (Real.exp (23 * z / 16 + -(23 * z / 24) * (3 / 2)) -
        Real.exp (23 * z / 16 + -(23 * z / 24) * 1)) / -(23 * z / 24) =
      (24 / (23 * z)) * (Real.exp (23 * z / 48) - 1) := by
    have h1 : 23 * z / 16 + -(23 * z / 24) * (3 / 2) = 0 := by ring
    have h2 : 23 * z / 16 + -(23 * z / 24) * 1 = 23 * z / 48 := by ring
    rw [h1, h2, Real.exp_zero]
    field_simp [hz.ne']
    ring
  linarith

/-! ## Section 2: Additional Rational `Real.exp` Brackets (Extending Wave 7's Table) -/

lemma exp_neg_bracket_of_pos {a lo hi rlo rhi : ℝ}
    (hlo_pos : 0 < lo) (hA : lo ≤ Real.exp a ∧ Real.exp a ≤ hi)
    (hrlo : rlo ≤ 1 / hi) (hrhi : 1 / lo ≤ rhi) :
    rlo ≤ Real.exp (-a) ∧ Real.exp (-a) ≤ rhi := by
  rw [Real.exp_neg]
  have hhi_pos : 0 < hi := lt_of_lt_of_le hlo_pos (hA.1.trans hA.2)
  refine ⟨?_, ?_⟩
  · have : 1 / hi ≤ (Real.exp a)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (Real.exp_pos a) hA.2
    linarith
  · have : (Real.exp a)⁻¹ ≤ 1 / lo := by
      rw [one_div]; exact inv_anti₀ hlo_pos hA.1
    linarith

lemma exp_1_32_bracket :
    (1031743 / 1000000 : ℝ) ≤ Real.exp (1 / 32 : ℝ) ∧
    Real.exp (1 / 32 : ℝ) ≤ (16121 / 15625 : ℝ) := by
  have hb := Real.exp_bound (x := (1 / 32 : ℝ)) (n := 5) (by norm_num) (by norm_num)
  rw [abs_le] at hb
  simp [Finset.sum_range_succ, Nat.factorial] at hb
  constructor <;> linarith

lemma exp_23_48_bracket :
    (64589 / 40000 : ℝ) ≤ Real.exp (23 / 48 : ℝ) ∧
    Real.exp (23 / 48 : ℝ) ≤ (1614729 / 1000000 : ℝ) := by
  have hb := Real.exp_bound (x := (23 / 48 : ℝ)) (n := 7) (by norm_num) (by norm_num)
  rw [abs_le] at hb
  simp [Finset.sum_range_succ, Nat.factorial] at hb
  constructor <;> linarith

lemma exp_5_6_bracket :
    (2300963 / 1000000 : ℝ) ≤ Real.exp (5 / 6 : ℝ) ∧
    Real.exp (5 / 6 : ℝ) ≤ (2300977 / 1000000 : ℝ) := by
  have hb := Real.exp_bound (x := (5 / 6 : ℝ)) (n := 8) (by norm_num) (by norm_num)
  rw [abs_le] at hb
  simp [Finset.sum_range_succ, Nat.factorial] at hb
  constructor <;> linarith

lemma exp_5_32_bracket :
    (1169117 / 1000000 : ℝ) ≤ Real.exp (5 / 32 : ℝ) ∧
    Real.exp (5 / 32 : ℝ) ≤ (7307 / 6250 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_1_8_bracket exp_1_32_bracket
    (by norm_num) (by norm_num)

lemma exp_9_32_bracket :
    (1324783 / 1000000 : ℝ) ≤ Real.exp (9 / 32 : ℝ) ∧
    Real.exp (9 / 32 : ℝ) ≤ (662393 / 500000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_1_4_bracket exp_1_32_bracket
    (by norm_num) (by norm_num)

lemma exp_7_8_bracket :
    (299859 / 125000 : ℝ) ≤ Real.exp (7 / 8 : ℝ) ∧
    Real.exp (7 / 8 : ℝ) ≤ (1199439 / 500000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_1_2_bracket exp_3_8_bracket
    (by norm_num) (by norm_num)

lemma exp_5_16_bracket :
    (1366837 / 1000000 : ℝ) ≤ Real.exp (5 / 16 : ℝ) ∧
    Real.exp (5 / 16 : ℝ) ≤ (1366839 / 1000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_1_4_bracket exp_1_16_bracket
    (by norm_num) (by norm_num)

lemma exp_9_16_bracket :
    (1755053 / 1000000 : ℝ) ≤ Real.exp (9 / 16 : ℝ) ∧
    Real.exp (9 / 16 : ℝ) ≤ (109691 / 62500 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_1_2_bracket exp_1_16_bracket
    (by norm_num) (by norm_num)

lemma exp_23_24_bracket :
    (325917 / 125000 : ℝ) ≤ Real.exp (23 / 24 : ℝ) ∧
    Real.exp (23 / 24 : ℝ) ≤ (52147 / 20000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_23_48_bracket exp_23_48_bracket
    (by norm_num) (by norm_num)

lemma exp_23_16_bracket :
    (421013 / 100000 : ℝ) ≤ Real.exp (23 / 16 : ℝ) ∧
    Real.exp (23 / 16 : ℝ) ≤ (1052541 / 250000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_23_24_bracket exp_23_48_bracket
    (by norm_num) (by norm_num)

lemma exp_23_12_bracket :
    (6798201 / 1000000 : ℝ) ≤ Real.exp (23 / 12 : ℝ) ∧
    Real.exp (23 / 12 : ℝ) ≤ (271931 / 40000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_23_24_bracket exp_23_24_bracket
    (by norm_num) (by norm_num)

lemma exp_23_8_bracket :
    (2215669 / 125000 : ℝ) ≤ Real.exp (23 / 8 : ℝ) ∧
    Real.exp (23 / 8 : ℝ) ≤ (1772549 / 100000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_2_bracket exp_7_8_bracket
    (by norm_num) (by norm_num)

lemma exp_5_3_bracket :
    (529443 / 100000 : ℝ) ≤ Real.exp (5 / 3 : ℝ) ∧
    Real.exp (5 / 3 : ℝ) ≤ (165453 / 31250 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_5_6_bracket exp_5_6_bracket
    (by norm_num) (by norm_num)

lemma exp_5_2_bracket :
    (12182287 / 1000000 : ℝ) ≤ Real.exp (5 / 2 : ℝ) ∧
    Real.exp (5 / 2 : ℝ) ≤ (6091257 / 500000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_5_3_bracket exp_5_6_bracket
    (by norm_num) (by norm_num)

lemma exp_10_3_bracket :
    (28030989 / 1000000 : ℝ) ≤ Real.exp (10 / 3 : ℝ) ∧
    Real.exp (10 / 3 : ℝ) ≤ (3503961 / 125000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_5_3_bracket exp_5_3_bracket
    (by norm_num) (by norm_num)

lemma exp_9_4_bracket :
    (9487707 / 1000000 : ℝ) ≤ Real.exp (9 / 4 : ℝ) ∧
    Real.exp (9 / 4 : ℝ) ≤ (9487763 / 1000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_2_bracket exp_1_4_bracket
    (by norm_num) (by norm_num)

lemma exp_21_8_bracket :
    (552181 / 40000 : ℝ) ≤ Real.exp (21 / 8 : ℝ) ∧
    Real.exp (21 / 8 : ℝ) ≤ (13804621 / 1000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_9_4_bracket exp_3_8_bracket
    (by norm_num) (by norm_num)

lemma exp_69_32_bracket :
    (8638647 / 1000000 : ℝ) ≤ Real.exp (69 / 32 : ℝ) ∧
    Real.exp (69 / 32 : ℝ) ≤ (2159679 / 250000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_2_bracket exp_5_32_bracket
    (by norm_num) (by norm_num)

lemma exp_93_32_bracket :
    (2286 / 125 : ℝ) ≤ Real.exp (93 / 32 : ℝ) ∧
    Real.exp (93 / 32 : ℝ) ≤ (18288169 / 1000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_21_8_bracket exp_9_32_bracket
    (by norm_num) (by norm_num)

lemma exp_7_2_bracket :
    (33115297 / 1000000 : ℝ) ≤ Real.exp (7 / 2 : ℝ) ∧
    Real.exp (7 / 2 : ℝ) ≤ (82789 / 2500 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_3_bracket exp_1_2_bracket
    (by norm_num) (by norm_num)

lemma exp_31_8_bracket :
    (48182449 / 1000000 : ℝ) ≤ Real.exp (31 / 8 : ℝ) ∧
    Real.exp (31 / 8 : ℝ) ≤ (48182937 / 1000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_7_2_bracket exp_3_8_bracket
    (by norm_num) (by norm_num)

lemma exp_21_4_bracket :
    (19056493 / 100000 : ℝ) ≤ Real.exp (21 / 4 : ℝ) ∧
    Real.exp (21 / 4 : ℝ) ≤ (23820943 / 125000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_5_bracket exp_1_4_bracket
    (by norm_num) (by norm_num)

lemma exp_69_16_bracket :
    (74626371 / 1000000 : ℝ) ≤ Real.exp (69 / 16 : ℝ) ∧
    Real.exp (69 / 16 : ℝ) ≤ (74627263 / 1000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_4_bracket exp_5_16_bracket
    (by norm_num) (by norm_num)

lemma exp_93_16_bracket :
    (10451611 / 31250 : ℝ) ≤ Real.exp (93 / 16 : ℝ) ∧
    Real.exp (93 / 16 : ℝ) ≤ (41807089 / 125000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_21_4_bracket exp_9_16_bracket
    (by norm_num) (by norm_num)

lemma exp_15_4_bracket :
    (10630217 / 250000 : ℝ) ≤ Real.exp (15 / 4 : ℝ) ∧
    Real.exp (15 / 4 : ℝ) ≤ (21260643 / 500000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_3_bracket exp_3_4_bracket
    (by norm_num) (by norm_num)

lemma exp_45_8_bracket :
    (1386351 / 5000 : ℝ) ≤ Real.exp (45 / 8 : ℝ) ∧
    Real.exp (45 / 8 : ℝ) ≤ (8664821 / 31250 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_21_4_bracket exp_3_8_bracket
    (by norm_num) (by norm_num)

/-! ## Section 3: Unconditional `S¹` Hemisphere Defect Upper Bounds at `z = 3, 4, 6` -/

theorem s1HeatBathDefectProb_z3_lt :
    s1HeatBathDefectProb 3 < (265 / 10000 : ℝ) := by
  have he23n := exp_neg_bracket_of_pos (rlo := 2969 / 12500) (rhi := 237523 / 1000000)
    (by norm_num) exp_23_16_bracket (by norm_num) (by norm_num)
  have he56n := exp_neg_bracket_of_pos (rlo := 20521 / 250000) (rhi := 82087 / 1000000)
    (by norm_num) exp_5_2_bracket (by norm_num) (by norm_num)
  have hN : ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (3 * Real.cos θ) ≤ (193 / 500 : ℝ) := by
    have hg := s1_defect_integral_upper_general (z := 3) (by norm_num)
    rw [show (23 * (3 : ℝ) / 48) = 23 / 16 by norm_num,
        show (5 * (3 : ℝ) / 6) = 5 / 2 by norm_num] at hg
    linarith [he23n.2, he56n.2]
  have hP1 : (47927 / 10000 : ℝ) ≤ ∫ θ in (0 : ℝ)..(1 / 4 : ℝ), Real.exp (3 * Real.cos θ) :=
    chord_cos_le_integral_exp (by norm_num) (by norm_num) (by norm_num)
      (by
        rw [show (3 : ℝ) * (1 - 0 ^ 2 / 2) = 3 by norm_num,
            show (3 : ℝ) * (1 - (1 / 4) ^ 2 / 2) = 93 / 32 by norm_num]
        linarith [exp_3_bracket.1, exp_93_32_bracket.2])
  have hP2 : (9963 / 2500 : ℝ) ≤ ∫ θ in (1 / 4 : ℝ)..(1 / 2 : ℝ), Real.exp (3 * Real.cos θ) :=
    chord_cos_le_integral_exp (by norm_num) (by norm_num) (by norm_num)
      (by
        rw [show (3 : ℝ) * (1 - (1 / 4) ^ 2 / 2) = 93 / 32 by norm_num,
            show (3 : ℝ) * (1 - (1 / 2) ^ 2 / 2) = 21 / 8 by norm_num]
        linarith [exp_93_32_bracket.1, exp_21_8_bracket.2])
  have hP3 : (551 / 200 : ℝ) ≤ ∫ θ in (1 / 2 : ℝ)..(3 / 4 : ℝ), Real.exp (3 * Real.cos θ) :=
    chord_cos_le_integral_exp (by norm_num) (by norm_num) (by norm_num)
      (by
        rw [show (3 : ℝ) * (1 - (1 / 2) ^ 2 / 2) = 21 / 8 by norm_num,
            show (3 : ℝ) * (1 - (3 / 4) ^ 2 / 2) = 69 / 32 by norm_num]
        linarith [exp_21_8_bracket.1, exp_69_32_bracket.2])
  have hP4 : (3167 / 2000 : ℝ) ≤ ∫ θ in (3 / 4 : ℝ)..(1 : ℝ), Real.exp (3 * Real.cos θ) :=
    chord_cos_le_integral_exp (by norm_num) (by norm_num) (by norm_num)
      (by
        rw [show (3 : ℝ) * (1 - (3 / 4) ^ 2 / 2) = 69 / 32 by norm_num,
            show (3 : ℝ) * (1 - 1 ^ 2 / 2) = 3 / 2 by norm_num]
        linarith [exp_69_32_bracket.1, exp_3_2_bracket.2])
  have hP5 : (2233 / 2000 : ℝ) ≤ ∫ θ in (1 : ℝ)..(Real.pi / 2), Real.exp (3 * Real.cos θ) := by
    have ht := tail_cos_le_integral_exp (z := 3) (by norm_num)
    rw [show (23 * (3 : ℝ) / 48) = 23 / 16 by norm_num] at ht
    linarith [exp_23_16_bracket.1]
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (exp_cos_integrable 3 0 (1 / 4)) (exp_cos_integrable 3 (1 / 4) (1 / 2))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (exp_cos_integrable 3 0 (1 / 2)) (exp_cos_integrable 3 (1 / 2) (3 / 4))
  have hs3 := intervalIntegral.integral_add_adjacent_intervals
    (exp_cos_integrable 3 0 (3 / 4)) (exp_cos_integrable 3 (3 / 4) 1)
  have hs4 := intervalIntegral.integral_add_adjacent_intervals
    (exp_cos_integrable 3 0 1) (exp_cos_integrable 3 1 (Real.pi / 2))
  have hP : (142329 / 10000 : ℝ) ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (3 * Real.cos θ) := by
    linarith
  have hle := s1HeatBathDefectProb_le_of_bounds (by norm_num) (by norm_num) hN hP
  have hnum : (193 / 500 : ℝ) / ((193 / 500 : ℝ) + (142329 / 10000 : ℝ)) < 265 / 10000 := by norm_num
  linarith

theorem s1HeatBathDefectProb_z4_lt :
    s1HeatBathDefectProb 4 < (84 / 10000 : ℝ) := by
  have he23n := exp_neg_bracket_of_pos (rlo := 18387 / 125000) (rhi := 73549 / 500000)
    (by norm_num) exp_23_12_bracket (by norm_num) (by norm_num)
  have he56n := exp_neg_bracket_of_pos (rlo := 35673 / 1000000) (rhi := 1427 / 40000)
    (by norm_num) exp_10_3_bracket (by norm_num) (by norm_num)
  have hN : ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (4 * Real.cos θ) ≤ (1413 / 5000 : ℝ) := by
    have hg := s1_defect_integral_upper_general (z := 4) (by norm_num)
    rw [show (23 * (4 : ℝ) / 48) = 23 / 12 by norm_num,
        show (5 * (4 : ℝ) / 6) = 10 / 3 by norm_num] at hg
    linarith [he23n.2, he56n.2]
  have hP1 : (64149 / 5000 : ℝ) ≤ ∫ θ in (0 : ℝ)..(1 / 4 : ℝ), Real.exp (4 * Real.cos θ) :=
    chord_cos_le_integral_exp (by norm_num) (by norm_num) (by norm_num)
      (by
        rw [show (4 : ℝ) * (1 - 0 ^ 2 / 2) = 4 by norm_num,
            show (4 : ℝ) * (1 - (1 / 4) ^ 2 / 2) = 31 / 8 by norm_num]
        linarith [exp_4_bracket.1, exp_31_8_bracket.2])
  have hP2 : (20089 / 2000 : ℝ) ≤ ∫ θ in (1 / 4 : ℝ)..(1 / 2 : ℝ), Real.exp (4 * Real.cos θ) :=
    chord_cos_le_integral_exp (by norm_num) (by norm_num) (by norm_num)
      (by
        rw [show (4 : ℝ) * (1 - (1 / 4) ^ 2 / 2) = 31 / 8 by norm_num,
            show (4 : ℝ) * (1 - (1 / 2) ^ 2 / 2) = 7 / 2 by norm_num]
        linarith [exp_31_8_bracket.1, exp_7_2_bracket.2])
  have hP3 : (61559 / 10000 : ℝ) ≤ ∫ θ in (1 / 2 : ℝ)..(3 / 4 : ℝ), Real.exp (4 * Real.cos θ) :=
    chord_cos_le_integral_exp (by norm_num) (by norm_num) (by norm_num)
      (by
        rw [show (4 : ℝ) * (1 - (1 / 2) ^ 2 / 2) = 7 / 2 by norm_num,
            show (4 : ℝ) * (1 - (3 / 4) ^ 2 / 2) = 23 / 8 by norm_num]
        linarith [exp_7_2_bracket.1, exp_23_8_bracket.2])
  have hP4 : (7383 / 2500 : ℝ) ≤ ∫ θ in (3 / 4 : ℝ)..(1 : ℝ), Real.exp (4 * Real.cos θ) :=
    chord_cos_le_integral_exp (by norm_num) (by norm_num) (by norm_num)
      (by
        rw [show (4 : ℝ) * (1 - (3 / 4) ^ 2 / 2) = 23 / 8 by norm_num,
            show (4 : ℝ) * (1 - 1 ^ 2 / 2) = 2 by norm_num]
        linarith [exp_23_8_bracket.1, exp_2_bracket.2])
  have hP5 : (121 / 80 : ℝ) ≤ ∫ θ in (1 : ℝ)..(Real.pi / 2), Real.exp (4 * Real.cos θ) := by
    have ht := tail_cos_le_integral_exp (z := 4) (by norm_num)
    rw [show (23 * (4 : ℝ) / 48) = 23 / 12 by norm_num] at ht
    linarith [exp_23_12_bracket.1]
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (exp_cos_integrable 4 0 (1 / 4)) (exp_cos_integrable 4 (1 / 4) (1 / 2))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (exp_cos_integrable 4 0 (1 / 2)) (exp_cos_integrable 4 (1 / 2) (3 / 4))
  have hs3 := intervalIntegral.integral_add_adjacent_intervals
    (exp_cos_integrable 4 0 (3 / 4)) (exp_cos_integrable 4 (3 / 4) 1)
  have hs4 := intervalIntegral.integral_add_adjacent_intervals
    (exp_cos_integrable 4 0 1) (exp_cos_integrable 4 1 (Real.pi / 2))
  have hP : (334959 / 10000 : ℝ) ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (4 * Real.cos θ) := by
    linarith
  have hle := s1HeatBathDefectProb_le_of_bounds (by norm_num) (by norm_num) hN hP
  have hnum : (1413 / 5000 : ℝ) / ((1413 / 5000 : ℝ) + (334959 / 10000 : ℝ)) < 84 / 10000 := by
    norm_num
  linarith

theorem s1HeatBathDefectProb_z6_lt :
    s1HeatBathDefectProb 6 < (9 / 10000 : ℝ) := by
  have he23n := exp_neg_bracket_of_pos (rlo := 11283 / 200000) (rhi := 56417 / 1000000)
    (by norm_num) exp_23_8_bracket (by norm_num) (by norm_num)
  have he56n := exp_neg_bracket_of_pos (rlo := 6737 / 1000000) (rhi := 3369 / 500000)
    (by norm_num) exp_5_bracket (by norm_num) (by norm_num)
  have hN : ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (6 * Real.cos θ) ≤ (1797 / 10000 : ℝ) := by
    have hg := s1_defect_integral_upper_general (z := 6) (by norm_num)
    rw [show (23 * (6 : ℝ) / 48) = 23 / 8 by norm_num,
        show (5 * (6 : ℝ) / 6) = 5 by norm_num] at hg
    linarith [he23n.2, he56n.2]
  have hP1 : (57474 / 625 : ℝ) ≤ ∫ θ in (0 : ℝ)..(1 / 4 : ℝ), Real.exp (6 * Real.cos θ) :=
    chord_cos_le_integral_exp (by norm_num) (by norm_num) (by norm_num)
      (by
        rw [show (6 : ℝ) * (1 - 0 ^ 2 / 2) = 6 by norm_num,
            show (6 : ℝ) * (1 - (1 / 4) ^ 2 / 2) = 93 / 16 by norm_num]
        linarith [exp_6_bracket.1, exp_93_16_bracket.2])
  have hP2 : (159871 / 2500 : ℝ) ≤ ∫ θ in (1 / 4 : ℝ)..(1 / 2 : ℝ), Real.exp (6 * Real.cos θ) :=
    chord_cos_le_integral_exp (by norm_num) (by norm_num) (by norm_num)
      (by
        rw [show (6 : ℝ) * (1 - (1 / 4) ^ 2 / 2) = 93 / 16 by norm_num,
            show (6 : ℝ) * (1 - (1 / 2) ^ 2 / 2) = 21 / 4 by norm_num]
        linarith [exp_93_16_bracket.1, exp_21_4_bracket.2])
  have hP3 : (309167 / 10000 : ℝ) ≤ ∫ θ in (1 / 2 : ℝ)..(3 / 4 : ℝ), Real.exp (6 * Real.cos θ) :=
    chord_cos_le_integral_exp (by norm_num) (by norm_num) (by norm_num)
      (by
        rw [show (6 : ℝ) * (1 - (1 / 2) ^ 2 / 2) = 21 / 4 by norm_num,
            show (6 : ℝ) * (1 - (3 / 4) ^ 2 / 2) = 69 / 16 by norm_num]
        linarith [exp_21_4_bracket.1, exp_69_16_bracket.2])
  have hP4 : (103887 / 10000 : ℝ) ≤ ∫ θ in (3 / 4 : ℝ)..(1 : ℝ), Real.exp (6 * Real.cos θ) :=
    chord_cos_le_integral_exp (by norm_num) (by norm_num) (by norm_num)
      (by
        rw [show (6 : ℝ) * (1 - (3 / 4) ^ 2 / 2) = 69 / 16 by norm_num,
            show (6 : ℝ) * (1 - 1 ^ 2 / 2) = 3 by norm_num]
        linarith [exp_69_16_bracket.1, exp_3_bracket.2])
  have hP5 : (29087 / 10000 : ℝ) ≤ ∫ θ in (1 : ℝ)..(Real.pi / 2), Real.exp (6 * Real.cos θ) := by
    have ht := tail_cos_le_integral_exp (z := 6) (by norm_num)
    rw [show (23 * (6 : ℝ) / 48) = 23 / 8 by norm_num] at ht
    linarith [exp_23_8_bracket.1]
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (exp_cos_integrable 6 0 (1 / 4)) (exp_cos_integrable 6 (1 / 4) (1 / 2))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (exp_cos_integrable 6 0 (1 / 2)) (exp_cos_integrable 6 (1 / 2) (3 / 4))
  have hs3 := intervalIntegral.integral_add_adjacent_intervals
    (exp_cos_integrable 6 0 (3 / 4)) (exp_cos_integrable 6 (3 / 4) 1)
  have hs4 := intervalIntegral.integral_add_adjacent_intervals
    (exp_cos_integrable 6 0 1) (exp_cos_integrable 6 1 (Real.pi / 2))
  have hP : (2001209 / 10000 : ℝ) ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (6 * Real.cos θ) := by
    linarith
  have hle := s1HeatBathDefectProb_le_of_bounds (by norm_num) (by norm_num) hN hP
  have hnum : (1797 / 10000 : ℝ) / ((1797 / 10000 : ℝ) + (2001209 / 10000 : ℝ)) < 9 / 10000 := by
    norm_num
  linarith

/-! ## Section 4: Unconditional `S³` Hemisphere Defect Lower Bounds at `z = 3, 4, 6` -/

theorem s3HeatBathDefectProb_z3_gt :
    (688 / 10000 : ℝ) < s3HeatBathDefectProb 3 0 := by
  have hn1 : (691 / 5000 : ℝ) ≤ ∫ x in (-1 : ℝ)..(-3 / 4 : ℝ), shiftedS3Weight 3 x :=
    chord_le_integral_shiftedS3Weight (ya := 0) (yb := 661 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (3 : ℝ) * (-1 + 1) = 0 by norm_num]; exact exp_0_bracket)
      (by rw [show (3 : ℝ) * (-3 / 4 + 1) = 3 / 4 by norm_num]; exact exp_3_4_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hn2 : (3059 / 5000 : ℝ) ≤ ∫ x in (-3 / 4 : ℝ)..(-1 / 2 : ℝ), shiftedS3Weight 3 x :=
    chord_le_integral_shiftedS3Weight (ya := 661 / 1000) (yb := 433 / 500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (3 : ℝ) * (-3 / 4 + 1) = 3 / 4 by norm_num]; exact exp_3_4_bracket)
      (by rw [show (3 : ℝ) * (-1 / 2 + 1) = 3 / 2 by norm_num]; exact exp_3_2_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hn3 : (15407 / 10000 : ℝ) ≤ ∫ x in (-1 / 2 : ℝ)..(-1 / 4 : ℝ), shiftedS3Weight 3 x :=
    chord_le_integral_shiftedS3Weight (ya := 433 / 500) (yb := 121 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (3 : ℝ) * (-1 / 2 + 1) = 3 / 2 by norm_num]; exact exp_3_2_bracket)
      (by rw [show (3 : ℝ) * (-1 / 4 + 1) = 9 / 4 by norm_num]; exact exp_9_4_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hn4 : (3483 / 1000 : ℝ) ≤ ∫ x in (-1 / 4 : ℝ)..0, shiftedS3Weight 3 x :=
    chord_le_integral_shiftedS3Weight (ya := 121 / 125) (yb := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (3 : ℝ) * (-1 / 4 + 1) = 9 / 4 by norm_num]; exact exp_9_4_bracket)
      (by rw [show (3 : ℝ) * (0 + 1) = 3 by norm_num]; exact exp_3_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hsn1 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 3 (-1) (-3 / 4)) (shiftedS3Weight_integrable 3 (-3 / 4) (-1 / 2))
  have hsn2 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 3 (-1) (-1 / 2)) (shiftedS3Weight_integrable 3 (-1 / 2) (-1 / 4))
  have hsn3 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 3 (-1) (-1 / 4)) (shiftedS3Weight_integrable 3 (-1 / 4) 0)
  have hN : (57737 / 10000 : ℝ) ≤ ∫ x in (-1 : ℝ)..0, shiftedS3Weight 3 x := by linarith
  have hp1 : ∫ x in (0 : ℝ)..(1 / 4 : ℝ), shiftedS3Weight 3 x ≤ (37033 / 5000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 1 / 8) (s := 124 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (3 : ℝ) * (0 + 1) = 3 by norm_num]; exact exp_3_bracket)
      (by rw [show (3 : ℝ) * (1 / 4 + 1) = 15 / 4 by norm_num]; exact exp_15_4_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hp2 : ∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ), shiftedS3Weight 3 x ≤ (72891 / 5000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 3 / 8) (s := 927 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (3 : ℝ) * (1 / 4 + 1) = 15 / 4 by norm_num]; exact exp_15_4_bracket)
      (by rw [show (3 : ℝ) * (1 / 2 + 1) = 9 / 2 by norm_num]; exact exp_9_2_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hp3 : ∫ x in (1 / 2 : ℝ)..(3 / 4 : ℝ), shiftedS3Weight 3 x ≤ (16106 / 625 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 5 / 8) (s := 39 / 50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (3 : ℝ) * (1 / 2 + 1) = 9 / 2 by norm_num]; exact exp_9_2_bracket)
      (by rw [show (3 : ℝ) * (3 / 4 + 1) = 21 / 4 by norm_num]; exact exp_21_4_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hp4 : ∫ x in (3 / 4 : ℝ)..(7 / 8 : ℝ), shiftedS3Weight 3 x ≤ (33441 / 2000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 13 / 16) (s := 291 / 500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (3 : ℝ) * (3 / 4 + 1) = 21 / 4 by norm_num]; exact exp_21_4_bracket)
      (by rw [show (3 : ℝ) * (7 / 8 + 1) = 45 / 8 by norm_num]; exact exp_45_8_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hp5 : ∫ x in (7 / 8 : ℝ)..(15 / 16 : ℝ), shiftedS3Weight 3 x ≤ (80337 / 10000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 29 / 32) (s := 211 / 500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (3 : ℝ) * (7 / 8 + 1) = 45 / 8 by norm_num]; exact exp_45_8_bracket)
      (by rw [show (3 : ℝ) * (15 / 16 + 1) = 93 / 16 by norm_num]; exact exp_93_16_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hp6 : ∫ x in (15 / 16 : ℝ)..1, shiftedS3Weight 3 x ≤ (56191 / 10000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 31 / 32) (s := 31 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (3 : ℝ) * (15 / 16 + 1) = 93 / 16 by norm_num]; exact exp_93_16_bracket)
      (by rw [show (3 : ℝ) * (1 + 1) = 6 by norm_num]; exact exp_6_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 3 0 (1 / 4)) (shiftedS3Weight_integrable 3 (1 / 4) (1 / 2))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 3 0 (1 / 2)) (shiftedS3Weight_integrable 3 (1 / 2) (3 / 4))
  have hsp3 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 3 0 (3 / 4)) (shiftedS3Weight_integrable 3 (3 / 4) (7 / 8))
  have hsp4 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 3 0 (7 / 8)) (shiftedS3Weight_integrable 3 (7 / 8) (15 / 16))
  have hsp5 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 3 0 (15 / 16)) (shiftedS3Weight_integrable 3 (15 / 16) 1)
  have hP : ∫ x in (0 : ℝ)..1, shiftedS3Weight 3 x ≤ (781277 / 10000 : ℝ) := by linarith
  have hge := s3HeatBathDefectProb_ge_of_shifted_bounds (by norm_num) (by norm_num) hN hP
  have hnum : (688 / 10000 : ℝ) <
      (57737 / 10000 : ℝ) / ((57737 / 10000 : ℝ) + (781277 / 10000 : ℝ)) := by norm_num
  linarith

theorem s3HeatBathDefectProb_z4_gt :
    (295 / 10000 : ℝ) < s3HeatBathDefectProb 4 0 := by
  have hn1 : (413 / 2500 : ℝ) ≤ ∫ x in (-1 : ℝ)..(-3 / 4 : ℝ), shiftedS3Weight 4 x :=
    chord_le_integral_shiftedS3Weight (ya := 0) (yb := 661 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (-1 + 1) = 0 by norm_num]; exact exp_0_bracket)
      (by rw [show (4 : ℝ) * (-3 / 4 + 1) = 1 by norm_num]; exact exp_1_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hn2 : (9111 / 10000 : ℝ) ≤ ∫ x in (-3 / 4 : ℝ)..(-1 / 2 : ℝ), shiftedS3Weight 4 x :=
    chord_le_integral_shiftedS3Weight (ya := 661 / 1000) (yb := 433 / 500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (-3 / 4 + 1) = 1 by norm_num]; exact exp_1_bracket)
      (by rw [show (4 : ℝ) * (-1 / 2 + 1) = 2 by norm_num]; exact exp_2_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hn3 : (29371 / 10000 : ℝ) ≤ ∫ x in (-1 / 2 : ℝ)..(-1 / 4 : ℝ), shiftedS3Weight 4 x :=
    chord_le_integral_shiftedS3Weight (ya := 433 / 500) (yb := 121 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (-1 / 2 + 1) = 2 by norm_num]; exact exp_2_bracket)
      (by rw [show (4 : ℝ) * (-1 / 4 + 1) = 3 by norm_num]; exact exp_3_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hn4 : (42563 / 5000 : ℝ) ≤ ∫ x in (-1 / 4 : ℝ)..0, shiftedS3Weight 4 x :=
    chord_le_integral_shiftedS3Weight (ya := 121 / 125) (yb := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (-1 / 4 + 1) = 3 by norm_num]; exact exp_3_bracket)
      (by rw [show (4 : ℝ) * (0 + 1) = 4 by norm_num]; exact exp_4_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hsn1 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 4 (-1) (-3 / 4)) (shiftedS3Weight_integrable 4 (-3 / 4) (-1 / 2))
  have hsn2 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 4 (-1) (-1 / 2)) (shiftedS3Weight_integrable 4 (-1 / 2) (-1 / 4))
  have hsn3 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 4 (-1) (-1 / 4)) (shiftedS3Weight_integrable 4 (-1 / 4) 0)
  have hN : (6263 / 500 : ℝ) ≤ ∫ x in (-1 : ℝ)..0, shiftedS3Weight 4 x := by linarith
  have hp1 : ∫ x in (0 : ℝ)..(1 / 4 : ℝ), shiftedS3Weight 4 x ≤ (232133 / 10000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 1 / 8) (s := 124 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (0 + 1) = 4 by norm_num]; exact exp_4_bracket)
      (by rw [show (4 : ℝ) * (1 / 4 + 1) = 5 by norm_num]; exact exp_5_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hp2 : ∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ), shiftedS3Weight 4 x ≤ (146439 / 2500 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 3 / 8) (s := 927 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (1 / 4 + 1) = 5 by norm_num]; exact exp_5_bracket)
      (by rw [show (4 : ℝ) * (1 / 2 + 1) = 6 by norm_num]; exact exp_6_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hp3 : ∫ x in (1 / 2 : ℝ)..(3 / 4 : ℝ), shiftedS3Weight 4 x ≤ (1325487 / 10000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 5 / 8) (s := 39 / 50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (1 / 2 + 1) = 6 by norm_num]; exact exp_6_bracket)
      (by rw [show (4 : ℝ) * (3 / 4 + 1) = 7 by norm_num]; exact exp_7_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hp4 : ∫ x in (3 / 4 : ℝ)..(7 / 8 : ℝ), shiftedS3Weight 4 x ≤ (1025707 / 10000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 13 / 16) (s := 291 / 500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (3 / 4 + 1) = 7 by norm_num]; exact exp_7_bracket)
      (by rw [show (4 : ℝ) * (7 / 8 + 1) = 15 / 2 by norm_num]; exact exp_15_2_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hp5 : ∫ x in (7 / 8 : ℝ)..(15 / 16 : ℝ), shiftedS3Weight 4 x ≤ (270097 / 5000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 29 / 32) (s := 211 / 500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (7 / 8 + 1) = 15 / 2 by norm_num]; exact exp_15_2_bracket)
      (by rw [show (4 : ℝ) * (15 / 16 + 1) = 31 / 4 by norm_num]; exact exp_31_4_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hp6 : ∫ x in (15 / 16 : ℝ)..1, shiftedS3Weight 4 x ≤ (200369 / 5000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 31 / 32) (s := 31 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (15 / 16 + 1) = 31 / 4 by norm_num]; exact exp_31_4_bracket)
      (by rw [show (4 : ℝ) * (1 + 1) = 8 by norm_num]; exact exp_8_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 4 0 (1 / 4)) (shiftedS3Weight_integrable 4 (1 / 4) (1 / 2))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 4 0 (1 / 2)) (shiftedS3Weight_integrable 4 (1 / 2) (3 / 4))
  have hsp3 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 4 0 (3 / 4)) (shiftedS3Weight_integrable 4 (3 / 4) (7 / 8))
  have hsp4 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 4 0 (7 / 8)) (shiftedS3Weight_integrable 4 (7 / 8) (15 / 16))
  have hsp5 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 4 0 (15 / 16)) (shiftedS3Weight_integrable 4 (15 / 16) 1)
  have hP : ∫ x in (0 : ℝ)..1, shiftedS3Weight 4 x ≤ (822003 / 2000 : ℝ) := by linarith
  have hge := s3HeatBathDefectProb_ge_of_shifted_bounds (by norm_num) (by norm_num) hN hP
  have hnum : (295 / 10000 : ℝ) <
      (6263 / 500 : ℝ) / ((6263 / 500 : ℝ) + (822003 / 2000 : ℝ)) := by norm_num
  linarith

theorem s3HeatBathDefectProb_z6_gt :
    (49 / 10000 : ℝ) < s3HeatBathDefectProb 6 0 := by
  have hn1 : (119 / 500 : ℝ) ≤ ∫ x in (-1 : ℝ)..(-3 / 4 : ℝ), shiftedS3Weight 6 x :=
    chord_le_integral_shiftedS3Weight (ya := 0) (yb := 661 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (-1 + 1) = 0 by norm_num]; exact exp_0_bracket)
      (by rw [show (6 : ℝ) * (-3 / 4 + 1) = 3 / 2 by norm_num]; exact exp_3_2_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hn2 : (10249 / 5000 : ℝ) ≤ ∫ x in (-3 / 4 : ℝ)..(-1 / 2 : ℝ), shiftedS3Weight 6 x :=
    chord_le_integral_shiftedS3Weight (ya := 661 / 1000) (yb := 433 / 500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (-3 / 4 + 1) = 3 / 2 by norm_num]; exact exp_3_2_bracket)
      (by rw [show (6 : ℝ) * (-1 / 2 + 1) = 3 by norm_num]; exact exp_3_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hn3 : (108311 / 10000 : ℝ) ≤ ∫ x in (-1 / 2 : ℝ)..(-1 / 4 : ℝ), shiftedS3Weight 6 x :=
    chord_le_integral_shiftedS3Weight (ya := 433 / 500) (yb := 121 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (-1 / 2 + 1) = 3 by norm_num]; exact exp_3_bracket)
      (by rw [show (6 : ℝ) * (-1 / 4 + 1) = 9 / 2 by norm_num]; exact exp_9_2_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hn4 : (129001 / 2500 : ℝ) ≤ ∫ x in (-1 / 4 : ℝ)..0, shiftedS3Weight 6 x :=
    chord_le_integral_shiftedS3Weight (ya := 121 / 125) (yb := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (-1 / 4 + 1) = 9 / 2 by norm_num]; exact exp_9_2_bracket)
      (by rw [show (6 : ℝ) * (0 + 1) = 6 by norm_num]; exact exp_6_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hsn1 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 6 (-1) (-3 / 4)) (shiftedS3Weight_integrable 6 (-3 / 4) (-1 / 2))
  have hsn2 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 6 (-1) (-1 / 2)) (shiftedS3Weight_integrable 6 (-1 / 2) (-1 / 4))
  have hsn3 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 6 (-1) (-1 / 4)) (shiftedS3Weight_integrable 6 (-1 / 4) 0)
  have hN : (647193 / 10000 : ℝ) ≤ ∫ x in (-1 : ℝ)..0, shiftedS3Weight 6 x := by linarith
  have hp1 : ∫ x in (0 : ℝ)..(1 / 4 : ℝ), shiftedS3Weight 6 x ≤ (2314173 / 10000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 1 / 8) (s := 124 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (0 + 1) = 6 by norm_num]; exact exp_6_bracket)
      (by rw [show (6 : ℝ) * (1 / 4 + 1) = 15 / 2 by norm_num]; exact exp_15_2_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hp2 : ∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ), shiftedS3Weight 6 x ≤ (2399657 / 2500 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 3 / 8) (s := 927 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (1 / 4 + 1) = 15 / 2 by norm_num]; exact exp_15_2_bracket)
      (by rw [show (6 : ℝ) * (1 / 2 + 1) = 9 by norm_num]; exact exp_9_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hp3 : ∫ x in (1 / 2 : ℝ)..(3 / 4 : ℝ), shiftedS3Weight 6 x ≤ (35600259 / 10000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 5 / 8) (s := 39 / 50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (1 / 2 + 1) = 9 by norm_num]; exact exp_9_bracket)
      (by rw [show (6 : ℝ) * (3 / 4 + 1) = 21 / 2 by norm_num]; exact exp_21_2_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hp4 : ∫ x in (3 / 4 : ℝ)..(7 / 8 : ℝ), shiftedS3Weight 6 x ≤ (38749123 / 10000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 13 / 16) (s := 291 / 500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (3 / 4 + 1) = 21 / 2 by norm_num]; exact exp_21_2_bracket)
      (by rw [show (6 : ℝ) * (7 / 8 + 1) = 45 / 4 by norm_num]; exact exp_45_4_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hp5 : ∫ x in (7 / 8 : ℝ)..(15 / 16 : ℝ), shiftedS3Weight 6 x ≤ (1528041 / 625 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 29 / 32) (s := 211 / 500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (7 / 8 + 1) = 45 / 4 by norm_num]; exact exp_45_4_bracket)
      (by rw [show (6 : ℝ) * (15 / 16 + 1) = 93 / 8 by norm_num]; exact exp_93_8_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hp6 : ∫ x in (15 / 16 : ℝ)..1, shiftedS3Weight 6 x ≤ (1020193 / 500 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 31 / 32) (s := 31 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (15 / 16 + 1) = 93 / 8 by norm_num]; exact exp_93_8_bracket)
      (by rw [show (6 : ℝ) * (1 + 1) = 12 by norm_num]; exact exp_12_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 6 0 (1 / 4)) (shiftedS3Weight_integrable 6 (1 / 4) (1 / 2))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 6 0 (1 / 2)) (shiftedS3Weight_integrable 6 (1 / 2) (3 / 4))
  have hsp3 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 6 0 (3 / 4)) (shiftedS3Weight_integrable 6 (3 / 4) (7 / 8))
  have hsp4 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 6 0 (7 / 8)) (shiftedS3Weight_integrable 6 (7 / 8) (15 / 16))
  have hsp5 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 6 0 (15 / 16)) (shiftedS3Weight_integrable 6 (15 / 16) 1)
  have hP : ∫ x in (0 : ℝ)..1, shiftedS3Weight 6 x ≤ (131114699 / 10000 : ℝ) := by linarith
  have hge := s3HeatBathDefectProb_ge_of_shifted_bounds (by norm_num) (by norm_num) hN hP
  have hnum : (49 / 10000 : ℝ) <
      (647193 / 10000 : ℝ) / ((647193 / 10000 : ℝ) + (131114699 / 10000 : ℝ)) := by norm_num
  linarith

/-! ## Section 5: Headline `SU(2) > U(1)` Hemisphere Defect Separations & Master Package -/

/-- **Headline Theorem 1 (`su2_vs_u1_defect_separation_z3`):**
    At `z = 3`: `s1HeatBathDefectProb 3 < 265 / 10000`, `s3HeatBathDefectProb 3 0 > 688 / 10000`,
    and **`s3HeatBathDefectProb 3 0 > (5 / 2) * s1HeatBathDefectProb 3`**. -/
theorem su2_vs_u1_defect_separation_z3 :
    s1HeatBathDefectProb 3 < (265 / 10000 : ℝ) ∧
    (688 / 10000 : ℝ) < s3HeatBathDefectProb 3 0 ∧
    (5 / 2 : ℝ) * s1HeatBathDefectProb 3 < s3HeatBathDefectProb 3 0 := by
  have h1 := s1HeatBathDefectProb_z3_lt
  have h3 := s3HeatBathDefectProb_z3_gt
  exact ⟨h1, h3, by linarith⟩

/-- **Headline Theorem 2 (`su2_vs_u1_defect_separation_z4`):**
    At `z = 4`: `s1HeatBathDefectProb 4 < 84 / 10000`, `s3HeatBathDefectProb 4 0 > 295 / 10000`,
    and **`s3HeatBathDefectProb 4 0 > (7 / 2) * s1HeatBathDefectProb 4`**. -/
theorem su2_vs_u1_defect_separation_z4 :
    s1HeatBathDefectProb 4 < (84 / 10000 : ℝ) ∧
    (295 / 10000 : ℝ) < s3HeatBathDefectProb 4 0 ∧
    (7 / 2 : ℝ) * s1HeatBathDefectProb 4 < s3HeatBathDefectProb 4 0 := by
  have h1 := s1HeatBathDefectProb_z4_lt
  have h3 := s3HeatBathDefectProb_z4_gt
  exact ⟨h1, h3, by linarith⟩

/-- **Headline Theorem 3 (`su2_vs_u1_defect_separation_z6`):**
    At `z = 6`: `s1HeatBathDefectProb 6 < 9 / 10000`, `s3HeatBathDefectProb 6 0 > 49 / 10000`,
    and **`s3HeatBathDefectProb 6 0 > 5 * s1HeatBathDefectProb 6`** (more than `5×` as many
    hemisphere defects as `U(1)`!). -/
theorem su2_vs_u1_defect_separation_z6 :
    s1HeatBathDefectProb 6 < (9 / 10000 : ℝ) ∧
    (49 / 10000 : ℝ) < s3HeatBathDefectProb 6 0 ∧
    5 * s1HeatBathDefectProb 6 < s3HeatBathDefectProb 6 0 := by
  have h1 := s1HeatBathDefectProb_z6_lt
  have h3 := s3HeatBathDefectProb_z6_gt
  exact ⟨h1, h3, by linarith⟩

/-- **Unified Wave 10 + Wave 11 Master Theorem
    (`unconditional_su2_vs_u1_disorder_and_defect_separation_master`):**
    Packages with **ZERO abstract moment hypotheses** both the transverse-fluctuation variance
    separation (`> 1.4×`, `> 1.9×`, `> 2.35×` at `z = 3, 4, 6`) AND the hemisphere large-field
    defect-probability separation (`> 2.5×`, `> 3.5×`, `> 5×` at `z = 3, 4, 6`) between continuous
    `SU(2)` (`S³`) and continuous `U(1)` (`S¹`). -/
theorem unconditional_su2_vs_u1_disorder_and_defect_separation_master :
    ((14 / 10 : ℝ) < s3HeatBathVar 3 / s1HeatBathVar 3 ∧
      (19 / 10 : ℝ) < s3HeatBathVar 4 / s1HeatBathVar 4 ∧
      (235 / 100 : ℝ) < s3HeatBathVar 6 / s1HeatBathVar 6) ∧
    ((5 / 2 : ℝ) * s1HeatBathDefectProb 3 < s3HeatBathDefectProb 3 0 ∧
      (7 / 2 : ℝ) * s1HeatBathDefectProb 4 < s3HeatBathDefectProb 4 0 ∧
      5 * s1HeatBathDefectProb 6 < s3HeatBathDefectProb 6 0) :=
  ⟨⟨unconditional_su2_vs_u1_single_link_variance_separation_master.2.2.2.1,
    unconditional_su2_vs_u1_single_link_variance_separation_master.2.2.2.2.1,
    unconditional_su2_vs_u1_single_link_variance_separation_master.2.2.2.2.2.2⟩,
   ⟨su2_vs_u1_defect_separation_z3.2.2,
    su2_vs_u1_defect_separation_z4.2.2,
    su2_vs_u1_defect_separation_z6.2.2⟩⟩

#print axioms MathIR.YM.SU2VsU1ContinuousHemisphereDefectSeparationBridge.s1_defect_integral_upper_general
#print axioms MathIR.YM.SU2VsU1ContinuousHemisphereDefectSeparationBridge.s1HeatBathDefectProb_z3_lt
#print axioms MathIR.YM.SU2VsU1ContinuousHemisphereDefectSeparationBridge.s1HeatBathDefectProb_z4_lt
#print axioms MathIR.YM.SU2VsU1ContinuousHemisphereDefectSeparationBridge.s1HeatBathDefectProb_z6_lt
#print axioms MathIR.YM.SU2VsU1ContinuousHemisphereDefectSeparationBridge.s3HeatBathDefectProb_z3_gt
#print axioms MathIR.YM.SU2VsU1ContinuousHemisphereDefectSeparationBridge.s3HeatBathDefectProb_z4_gt
#print axioms MathIR.YM.SU2VsU1ContinuousHemisphereDefectSeparationBridge.s3HeatBathDefectProb_z6_gt
#print axioms MathIR.YM.SU2VsU1ContinuousHemisphereDefectSeparationBridge.su2_vs_u1_defect_separation_z3
#print axioms MathIR.YM.SU2VsU1ContinuousHemisphereDefectSeparationBridge.su2_vs_u1_defect_separation_z4
#print axioms MathIR.YM.SU2VsU1ContinuousHemisphereDefectSeparationBridge.su2_vs_u1_defect_separation_z6
#print axioms MathIR.YM.SU2VsU1ContinuousHemisphereDefectSeparationBridge.unconditional_su2_vs_u1_disorder_and_defect_separation_master

end MathIR.YM.SU2VsU1ContinuousHemisphereDefectSeparationBridge
