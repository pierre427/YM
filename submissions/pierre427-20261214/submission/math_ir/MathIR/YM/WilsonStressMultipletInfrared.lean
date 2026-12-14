import MathIR.YM.WilsonTraceInfraredShellBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Complex.Basic

/-!
# Infrared bounds for the conserved stress multiplet

For a massive shell, the upper weight on the soft band is the Euclidean
Frobenius norm bound for a boosted transverse tensor. The hard weight is the
rotation average lower bound for its time-time covariance. The comparison
reuses the scalar shell dilation. The null-shell comparison integrates the
pure power left by the transverse null tensor.

what_it_does_not_establish:
The covariant disintegration and its application to the actual stress
multiplet and periodic observables are written (not kernel-checked) arguments
in the companion report `proofs/reports/ym-wilson-stress-multiplet-infrared.md`,
against the pinned external October source. The theorems here are real-variable
shell integrals and finite algebraic identities; `shellDensity` omits the
constant angular factor `2π`, which cancels in each comparison.
The estimate supplies no common bound for the full dense word family.
-/

open MeasureTheory Set

namespace MathIR.YM.WilsonStressInfrared

open WilsonTraceInfrared (shellDensity shell_band_le_third_annulus)

/-- A weighted nine-direction average for a symmetric spatial tensor.
The three coordinate directions have weight one and the six pair directions
have weight two. After division by 15 the weights form a probability. -/
theorem rest_direction_square_sum (x y z a b c : ℂ) :
    Complex.normSq x + Complex.normSq y + Complex.normSq z +
      2 * (Complex.normSq ((x + y) / 2 + a) + Complex.normSq ((x + y) / 2 - a) +
           Complex.normSq ((x + z) / 2 + b) + Complex.normSq ((x + z) / 2 - b) +
           Complex.normSq ((y + z) / 2 + c) + Complex.normSq ((y + z) / 2 - c)) =
      Complex.normSq (x + y + z) +
        2 * (Complex.normSq x + Complex.normSq y + Complex.normSq z +
          2 * (Complex.normSq a + Complex.normSq b + Complex.normSq c)) := by
  simp [Complex.normSq_apply]
  ring

/-- The coefficient of the null-null component after a null rotation is a
quadratic in the two transverse shifts. Its constancy kills every transverse
coefficient of a symmetric tensor on the null transverse space. -/
theorem null_transverse_coefficients_zero (u v a b c : ℂ)
    (h : ∀ x y : ℝ,
      2 * (u * (x : ℂ) + v * (y : ℂ)) +
        a * (x : ℂ) ^ 2 + 2 * b * (x : ℂ) * (y : ℂ) + c * (y : ℂ) ^ 2 = 0) :
    u = 0 ∧ v = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have hp := h 1 0
  have hm := h (-1) 0
  have hq := h 0 1
  have hn := h 0 (-1)
  have hmix := h 1 1
  norm_num at hp hm hq hn hmix
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (hp - hm) / 4
  · linear_combination (hq - hn) / 4
  · linear_combination (hp + hm) / 2
  · linear_combination (hmix - hp - hq) / 2
  · linear_combination (hq + hn) / 2

/-- A weighted massive soft shell is controlled by its time-time weight on the
hard annulus. The weights encode the transverse boost norm and the averaged
square of the rest-frame stress contracted twice with a spatial unit vector. -/
theorem massive_soft_le_hard (mass soft radius : ℝ)
    (hm : 0 < mass) (hms : mass ≤ soft) (hs : soft ≤ radius / 2) :
    (∫ e in 0..soft, (4 * (e / mass) ^ 4) * shellDensity mass e) ≤
      (160 / 9) * (soft / radius) ^ 6 *
        (∫ e in radius..(2 * radius),
          ((2 / 15) * ((e ^ 2 - mass ^ 2) / mass ^ 2) ^ 2) * shellDensity mass e) := by
  have hs₀ := hm.trans_le hms
  have hr₀ : 0 < radius := by linarith
  have hsr : soft ≤ radius := by linarith
  have hrr : radius ≤ 2 * radius := by linarith
  let softFactor := 4 * (soft / mass) ^ 4
  let hardFactor := (3 / 40) * (radius / mass) ^ 4
  let hardWeight : ℝ → ℝ := fun e => (2 / 15) * ((e ^ 2 - mass ^ 2) / mass ^ 2) ^ 2
  have hd : Continuous (shellDensity mass) := by
    unfold shellDensity
    fun_prop
  have hsf : Continuous (fun e => (4 * (e / mass) ^ 4) * shellDensity mass e) := by fun_prop
  have hsc : Continuous (fun e => softFactor * shellDensity mass e) := continuous_const.mul hd
  have hhc : Continuous (fun e => hardFactor * shellDensity mass e) := continuous_const.mul hd
  have hhf : Continuous (fun e => hardWeight e * shellDensity mass e) := by
    unfold hardWeight
    fun_prop
  have hsoft := intervalIntegral.integral_mono_on hs₀.le
    (hsf.intervalIntegrable _ _) (hsc.intervalIntegrable _ _) (μ := volume) fun e he => by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      unfold softFactor
      have hpow : (e / mass) ^ 4 ≤ (soft / mass) ^ 4 :=
        pow_le_pow_left₀ (div_nonneg he.1 hm.le) (div_le_div_of_nonneg_right he.2 hm.le) _
      linarith
  have hhard := intervalIntegral.integral_mono_on hrr
    (hhc.intervalIntegrable _ _) (hhf.intervalIntegrable _ _) (μ := volume) fun e he => by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have hmr : mass ≤ radius / 2 := hms.trans hs
      have hmass : mass ^ 2 ≤ (radius / 2) ^ 2 := by gcongr
      have he₂ : radius ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hr₀.le he.1 2
      have hnum : 3 * radius ^ 2 / 4 ≤ e ^ 2 - mass ^ 2 := by linarith
      have hquot := div_le_div_of_nonneg_right hnum (sq_nonneg mass)
      have hsq := pow_le_pow_left₀
        (show 0 ≤ (3 * radius ^ 2 / 4) / mass ^ 2 by positivity) hquot 2
      unfold hardFactor hardWeight
      calc
        (3 / 40) * (radius / mass) ^ 4 =
            (2 / 15) * ((3 * radius ^ 2 / 4) / mass ^ 2) ^ 2 := by ring
        _ ≤ _ := by linarith
  rw [intervalIntegral.integral_const_mul] at hsoft hhard
  have hband := shell_band_le_third_annulus mass soft radius hs₀ hsr
  have hlarge := (mul_le_mul_of_nonneg_left hband
    (show 0 ≤ hardFactor by unfold hardFactor; positivity)).trans hhard
  let ratio := (160 / 9) * (soft / radius) ^ 6
  have hratio : ratio * (hardFactor * (3 * (radius / soft) ^ 2)) = softFactor := by
    unfold ratio hardFactor softFactor
    field_simp [hm.ne', hs₀.ne', hr₀.ne']
    ring
  calc
    _ ≤ softFactor * (∫ e in 0..soft, shellDensity mass e) := hsoft
    _ = ratio * (hardFactor * (3 * (radius / soft) ^ 2 *
        (∫ e in 0..soft, shellDensity mass e))) := by
      rw [← mul_assoc hardFactor, ← mul_assoc, hratio]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (by unfold ratio; positivity)

/-- The null-shell radial density contributes one extra power of energy.
The squared Frobenius norm of the null rank-one tensor is four times its
time-time component squared. -/
theorem null_soft_eq_hard (soft radius : ℝ) (hr : radius ≠ 0) :
    (∫ e in 0..soft, 4 * e ^ 5) =
      (4 / 63) * (soft / radius) ^ 6 * (∫ e in radius..(2 * radius), e ^ 5) := by
  rw [intervalIntegral.integral_const_mul]
  simp only [integral_pow]
  norm_num
  field_simp [hr]
  ring

end MathIR.YM.WilsonStressInfrared

#print axioms MathIR.YM.WilsonStressInfrared.massive_soft_le_hard
#print axioms MathIR.YM.WilsonStressInfrared.null_soft_eq_hard
#print axioms MathIR.YM.WilsonStressInfrared.rest_direction_square_sum
#print axioms MathIR.YM.WilsonStressInfrared.null_transverse_coefficients_zero
