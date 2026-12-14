import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Infrared scaling of the four-dimensional scalar mass-shell integral

The radial Lebesgue density of the invariant forward mass shell, with its
constant angular factor removed, is `sqrt (E² - m²)` on nonnegative energies.
A positive dilation increases this density by at least the dilation factor.
Changing variables in the shell integral then gives a quadratic comparison,
including for a damped shell. The annulus and Ward-factor inequalities
certify the geometric constants in the sixth-power trace estimate.

what_it_does_not_establish:
The disintegration into Lorentz orbits and identification with the selected
Wilson stress trace are written (not kernel-checked) arguments in the companion
report `proofs/reports/ym-wilson-trace-ward-infrared.md`, against the pinned
external October source. The shell estimate permits
a massless contribution and gives no common gap on the matched word family.
-/

open MeasureTheory Set

namespace MathIR.YM.WilsonTraceInfrared

/-- Radial energy density with the angular factor removed. Real square root
automatically truncates the density below threshold on nonnegative energies. -/
noncomputable def shellDensity (mass energy : ℝ) : ℝ :=
  Real.sqrt (energy ^ 2 - mass ^ 2)

theorem scale_mul_shellDensity_le (mass energy scale : ℝ) (hs : 1 ≤ scale) :
    scale * shellDensity mass energy ≤ shellDensity mass (scale * energy) := by
  have hs₀ : 0 ≤ scale := zero_le_one.trans hs
  have hs₂ : 0 ≤ scale ^ 2 - 1 := by nlinarith
  calc
    scale * shellDensity mass energy =
        Real.sqrt (scale ^ 2 * (energy ^ 2 - mass ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg scale), Real.sqrt_sq hs₀, shellDensity]
    _ ≤ shellDensity mass (scale * energy) := by
      apply Real.sqrt_le_sqrt
      nlinarith [mul_nonneg hs₂ (sq_nonneg mass)]

/-- A shell band with any continuous nonnegative energy weight. The large band
uses the pulled-back weight, so exponential weights give a time comparison. -/
theorem weighted_shell_band_scale (mass radius scale : ℝ) (hr : 0 ≤ radius)
    (hs : 1 ≤ scale) {weight : ℝ → ℝ} (hw : Continuous weight)
    (hw₀ : ∀ e ∈ Icc 0 radius, 0 ≤ weight e) :
    scale ^ 2 * (∫ e in 0..radius, weight e * shellDensity mass e) ≤
      ∫ e in 0..(scale * radius), weight (e / scale) * shellDensity mass e := by
  have hs₀ : 0 < scale := zero_lt_one.trans_le hs
  have hd : Continuous (shellDensity mass) := by
    unfold shellDensity
    fun_prop
  have hscaled : Continuous (fun e => weight e * shellDensity mass (scale * e)) :=
    hw.mul (hd.comp (continuous_const.mul continuous_id))
  have hsmall : Continuous (fun e => weight e * (scale * shellDensity mass e)) :=
    hw.mul (continuous_const.mul hd)
  have hle : (∫ e in 0..radius, weight e * (scale * shellDensity mass e)) ≤
      ∫ e in 0..radius, weight e * shellDensity mass (scale * e) :=
    intervalIntegral.integral_mono_on hr
      (hsmall.intervalIntegrable _ _) (hscaled.intervalIntegrable _ _)
      fun e he => mul_le_mul_of_nonneg_left (scale_mul_shellDensity_le mass e scale hs) (hw₀ e he)
  have hsmall_eq :
      (∫ e in 0..radius, weight e * (scale * shellDensity mass e)) =
        scale * (∫ e in 0..radius, weight e * shellDensity mass e) := by
    simp_rw [mul_left_comm (weight _) scale, intervalIntegral.integral_const_mul]
  rw [hsmall_eq] at hle
  have hchange := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := radius) (fun e => weight (e / scale) * shellDensity mass e) scale
  simp only [mul_zero, mul_div_cancel_left₀ _ hs₀.ne', smul_eq_mul] at hchange
  rw [← hchange, pow_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle hs₀.le

theorem shell_band_scale (mass radius scale : ℝ) (hr : 0 ≤ radius) (hs : 1 ≤ scale) :
    scale ^ 2 * (∫ e in 0..radius, shellDensity mass e) ≤
      ∫ e in 0..(scale * radius), shellDensity mass e := by
  simpa using weighted_shell_band_scale mass radius scale hr hs
    (weight := fun _ => 1) continuous_const (fun _ _ => zero_le_one)

theorem damped_shell_band_scale (mass radius scale time : ℝ) (hr : 0 ≤ radius)
    (hs : 1 ≤ scale) :
    scale ^ 2 * (∫ e in 0..radius, Real.exp (-(scale * time) * e) * shellDensity mass e) ≤
      ∫ e in 0..(scale * radius), Real.exp (-time * e) * shellDensity mass e := by
  have hs₀ : scale ≠ 0 := (zero_lt_one.trans_le hs).ne'
  have hw : Continuous (fun e => Real.exp (-(scale * time) * e)) := by fun_prop
  have h := weighted_shell_band_scale mass radius scale hr hs hw
    (fun e _ => (Real.exp_pos (-(scale * time) * e)).le)
  have harg (e : ℝ) : -(scale * time) * (e / scale) = -time * e := by
    field_simp
  simpa only [harg] using h

/-- For masses below the soft-energy window, the fixed-energy annulus
contains enough of each shell to dominate its low-energy weight. -/
theorem shell_band_le_third_annulus (mass soft radius : ℝ)
    (hsoft : 0 < soft) (hr : soft ≤ radius) :
    3 * (radius / soft) ^ 2 * (∫ e in 0..soft, shellDensity mass e) ≤
      ∫ e in radius..(2 * radius), shellDensity mass e := by
  have hs : 1 ≤ radius / soft := (one_le_div₀ hsoft).2 hr
  have hband := shell_band_scale mass soft (radius / soft) hsoft.le hs
  rw [div_mul_cancel₀ _ hsoft.ne'] at hband
  have hdouble := shell_band_scale mass radius 2 (hsoft.le.trans hr) (by norm_num)
  have hd : Continuous (shellDensity mass) := by
    unfold shellDensity
    fun_prop
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hd.intervalIntegrable 0 radius) (hd.intervalIntegrable radius (2 * radius))
  linarith

/-- Lower bound on the squared time-time component of the boosted spin-zero
transverse projector over the hard-energy annulus. -/
theorem ward_annulus_factor (mass soft radius energy : ℝ)
    (hm : 0 < mass) (hms : mass ≤ soft) (hs : soft ≤ radius / 2) (he : radius ≤ energy) :
    (radius ^ 2 / (4 * soft ^ 2)) ^ 2 ≤
      ((energy ^ 2 - mass ^ 2) / (3 * mass ^ 2)) ^ 2 := by
  have hs₀ : 0 < soft := hm.trans_le hms
  have hr₀ : 0 ≤ radius := by linarith
  have hm₂ : mass ^ 2 ≤ soft ^ 2 := by gcongr
  have hmr : mass ^ 2 ≤ (radius / 2) ^ 2 := by gcongr; linarith
  have hre : radius ^ 2 ≤ energy ^ 2 := by gcongr
  have hnum : 3 * radius ^ 2 / 4 ≤ energy ^ 2 - mass ^ 2 := by linarith
  apply pow_le_pow_left₀ (by positivity)
  calc
    radius ^ 2 / (4 * soft ^ 2) ≤ radius ^ 2 / (4 * mass ^ 2) := by gcongr
    _ = (3 * radius ^ 2 / 4) / (3 * mass ^ 2) := by ring
    _ ≤ (energy ^ 2 - mass ^ 2) / (3 * mass ^ 2) := by gcongr

/-- The soft band of a single massive shell is controlled by its
Ward-weighted time-time spectrum on a fixed hard annulus. -/
theorem soft_shell_le_ward_annulus (mass soft radius : ℝ)
    (hm : 0 < mass) (hms : mass ≤ soft) (hs : soft ≤ radius / 2) :
    (∫ e in 0..soft, shellDensity mass e) ≤
      (16 / 3) * (soft / radius) ^ 6 *
        (∫ e in radius..(2 * radius),
          ((e ^ 2 - mass ^ 2) / (3 * mass ^ 2)) ^ 2 * shellDensity mass e) := by
  have hs₀ : 0 < soft := hm.trans_le hms
  have hr₀ : 0 < radius := by linarith
  have hsr : soft ≤ radius := by linarith
  have hrr : radius ≤ 2 * radius := by linarith
  let factor := (radius ^ 2 / (4 * soft ^ 2)) ^ 2
  let ward : ℝ → ℝ := fun e => ((e ^ 2 - mass ^ 2) / (3 * mass ^ 2)) ^ 2
  have hd : Continuous (shellDensity mass) := by
    unfold shellDensity
    fun_prop
  have hw : Continuous ward := by
    unfold ward
    fun_prop
  have hleft : Continuous (fun e => factor * shellDensity mass e) :=
    continuous_const.mul hd
  have hright : Continuous (fun e => ward e * shellDensity mass e) := hw.mul hd
  have h := intervalIntegral.integral_mono_on hrr
    (hleft.intervalIntegrable _ _) (hright.intervalIntegrable _ _) (μ := volume)
    fun e he => mul_le_mul_of_nonneg_right
      (ward_annulus_factor mass soft radius e hm hms hs he.1) (Real.sqrt_nonneg _)
  rw [intervalIntegral.integral_const_mul] at h
  have hband := shell_band_le_third_annulus mass soft radius hs₀ hsr
  have hle := (mul_le_mul_of_nonneg_left hband (sq_nonneg _)).trans h
  have hinv : (16 / 3) * (soft / radius) ^ 6 * (factor * (3 * (radius / soft) ^ 2)) = 1 := by
    unfold factor
    field_simp [hs₀.ne', hr₀.ne']
    ring
  calc
    _ = (16 / 3) * (soft / radius) ^ 6 *
        (factor * (3 * (radius / soft) ^ 2 * (∫ e in 0..soft, shellDensity mass e))) := by
          rw [← mul_assoc factor, ← mul_assoc, hinv, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)

end MathIR.YM.WilsonTraceInfrared

#print axioms MathIR.YM.WilsonTraceInfrared.shell_band_scale
#print axioms MathIR.YM.WilsonTraceInfrared.damped_shell_band_scale
#print axioms MathIR.YM.WilsonTraceInfrared.shell_band_le_third_annulus
#print axioms MathIR.YM.WilsonTraceInfrared.ward_annulus_factor
#print axioms MathIR.YM.WilsonTraceInfrared.soft_shell_le_ward_annulus
