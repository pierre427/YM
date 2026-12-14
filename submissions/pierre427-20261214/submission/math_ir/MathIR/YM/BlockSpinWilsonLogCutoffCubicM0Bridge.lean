/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.YM.BlockSpinWilsonRescaledCubicTreeBridge

/-!
# Crossword Round 4 (Wave 11): Decaying `M₀(β) = 1 / β^(1/4)` Mixed-Partial & Weakened-Gaussian Tree Bridge on the Full Logarithmic Small-Field Domain `Ω_sf(sharpCutoff (1/4) β)`

Closes the exact scope gap noted in Round 3's `what_it_does_not_establish`:
while Round 3 proved literal `M₀ = 1 / √β` on the Gaussian-scale ball `‖a‖ ≤ c₀ / √β`,
keeping the large-field tail outside `Ω_sf` super-polynomially suppressed requires the
**full logarithmic small-field domain `Ω_sf(sharpCutoff (1/4) β)`**, where `β * r³` carries
a `(log β)^(3/2)` factor.

### Main Results
1. **Exact `β^(1/4)`-Weighted Monotone Cube Lemma (`beta_rpow54_mul_sharpRadius_cube_le`):**
   Using the exact identity
     `β^(1/4) * β * (sharpCutoff c β + R / √β)³ = (c * √(log β / β^(1/6)) + R / β^(1/12))³`
   and `log_div_rpow_le_of_le` at `p = 1 / 6` (monotone for all `β ≥ 729 = 3⁶ ≥ e⁶`), proves:
     `β^(1/4) * β * (sharpCutoff c β + R / √β)³ ≤ (c * √B + R)³ / β₀^(1/4)`
   for all `729 ≤ β₀ ≤ β` and `Real.log β₀ ≤ B`!

2. **Decaying `M₀(β) = 1 / β^(1/4)` Per-Plaquette Mixed Partial & Gaussian Integral (`β ≥ 32⁴ = 1,048,576`):**
   On the FULL logarithmic small-field domain `∀ m, linkNorm (a m) ≤ sharpCutoff (1/4) β`:
   - `abs_iteratedFDeriv_plaquetteBoltzmann_logCutoff_decayM0`:
     `|(1 / √β)^k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v| ≤ (1 / β^(1/4)) * 6^k * k!`
     for ALL `k ≥ 1`, ALL **`β ≥ 32⁴ = 1,048,576`**, and ALL unit-link `k`-tuples `v`.
   - `abs_iteratedFDeriv_plaquetteBoltzmann_logCutoff_halfCvert`:
     exact `C_vert = 1 / 2` under `‖v_m‖ ≤ 1 / 12` (`M₀(β) = 1 / β^(1/4)`).
   - `integral_abs_iteratedFDeriv_plaquetteBoltzmann_logCutoff_decayM0`:
     exact probability-measure Gaussian integral bound on the full logarithmic small-field domain!

3. **Decaying `M₀(β) = 1 / β^(1/4)` Incident-Star Mixed Partial & `m`-Vertex Tree-Product Bridge (`β ≥ 200⁴ = 1.6 × 10⁹`):**
   On the FULL logarithmic small-field domain `Ω_sf(sharpCutoff (1/4) β)`:
   - `abs_iteratedFDeriv_incidentStar_logCutoff_decayM0`:
     `|(1 / √β)^k * iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a v| ≤ (1 / β^(1/4)) * 12^k * k!`
     for ALL `k ≥ 1`, ALL **`β ≥ 200⁴ = 1.6 × 10⁹`**, and ALL unit-link `k`-tuples `v`.
   - `prod_integral_incidentStar_logCutoff_decayM0_tree_le`:
     exact `m`-vertex tree-product weakened-Gaussian integral bound with **`M₀(β) = 1 / β^(1/4) → 0`**
     and **`C_vert = 12`** (and **`C_vert = 1 / 2`** under `‖v_i‖ ≤ 1 / 24` in
     `prod_integral_incidentStar_logCutoff_halfCvert_tree_le`) directly on `Ω_sf(sharpCutoff (1/4) β)`!

### `what_it_does_not_establish` (Honest Scope Boundary)
- Delivers `M₀(β) = 1 / β^(1/4) → 0` (satisfying `0 ≤ M₀(β) ≤ 1` for all `β ≥ 1`) directly on
  the full logarithmic small-field domain `Ω_sf(sharpCutoff (1/4) β)` for local per-plaquette and
  incident-star vertex factors.
- Post-merge glue on `main` wiring these weakened-Gaussian tree-product bounds into Session 1's
  `BlockSpinBKARVertexExpansion` / `BlockSpinUVThresholdCompression` remains post-merge.
-/

namespace MathIR.YM.BlockSpinWilsonLogCutoffCubicM0Bridge

open scoped BigOperators ContDiff
open MeasureTheory
open MathIR.YM.BlockSpinSmallFieldGaussian
open MathIR.YM.BlockSpinSingleCellFluctuationIntegral
open MathIR.YM.BlockSpinConcreteGaussianTail
open MathIR.YM.BlockSpinCorrelatedGaussianTail
open MathIR.YM.BlockSpinWilsonPlaquetteRemainder
open MathIR.YM.BlockSpinWilsonVertexDerivatives
open MathIR.YM.BlockSpinWilsonHaarMixedDerivatives
open MathIR.YM.BlockSpinWilsonSharpCutoffCompression
open MathIR.YM.BlockSpinWilsonLocalPlaquetteCompression
open MathIR.YM.BlockSpinWilsonGaussianTreeIntegralBridge
open MathIR.YM.BlockSpinWilsonLocalityAndCubicM0Bridge
open MathIR.YM.BlockSpinWilsonRescaledCubicTreeBridge

/-! ## Section 1: Exact `β^(1/4)`-Weighted Monotone Cube Lemma on `sharpCutoff` -/

/-- Lower bound `6 ≤ Real.log x` whenever `729 ≤ x` (since `e ≤ 3 ⇒ e⁶ ≤ 729`). -/
theorem six_le_log_of_le {x : ℝ} (hx : 729 ≤ x) : 6 ≤ Real.log x := by
  have he6 : Real.exp 6 ≤ 729 := by
    have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    calc (Real.exp 1) ^ 6 ≤ (3 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_three 6
      _ = 729 := by norm_num
  have h := Real.log_le_log (Real.exp_pos 6) (le_trans he6 hx)
  rwa [Real.log_exp] at h

/-- **Exact `β^(1/4)`-Weighted Monotone Cube Lemma:**
    For `c ≥ 0`, `R ≥ 0`, `729 ≤ β₀ ≤ β`, and `Real.log β₀ ≤ B`:
      `β ^ (1 / 4 : ℝ) * (β * (sharpCutoff c β + R / √β) ^ 3) ≤ (c * √B + R) ^ 3 / β₀ ^ (1 / 4 : ℝ)`. -/
theorem beta_rpow54_mul_sharpRadius_cube_le {c R β₀ β B : ℝ}
    (hc : 0 ≤ c) (hR : 0 ≤ R) (h729 : 729 ≤ β₀) (hβ : β₀ ≤ β) (hlog₀ : Real.log β₀ ≤ B) :
    β ^ (1 / 4 : ℝ) * (β * (sharpCutoff c β + R / Real.sqrt β) ^ 3) ≤
      (c * Real.sqrt B + R) ^ 3 / β₀ ^ (1 / 4 : ℝ) := by
  have hβ₀p : 0 < β₀ := by linarith
  have hβp : 0 < β := by linarith
  have hB_nn : 0 ≤ B := le_trans (Real.log_nonneg (by linarith)) hlog₀
  have h512_pos : 0 < β ^ (5 / 12 : ℝ) := Real.rpow_pos_of_pos hβp _
  have h16_pos : 0 < β ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hβp _
  have h16₀_pos : 0 < β₀ ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hβ₀p _
  have h112₀_pos : 0 < β₀ ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hβ₀p _
  have hβ54 : β ^ (1 / 4 : ℝ) * β = (β ^ (5 / 12 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβp.le,
      show β ^ (1 / 4 : ℝ) * β = β ^ (1 / 4 : ℝ) * β ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hβp]
    norm_num
  have hβ₀14 : β₀ ^ (1 / 4 : ℝ) = (β₀ ^ (1 / 12 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ₀p.le]; norm_num
  have hterm1 : β ^ (5 / 12 : ℝ) * sharpCutoff c β = c * Real.sqrt (Real.log β / β ^ (1 / 6 : ℝ)) := by
    unfold sharpCutoff
    have hdiv : (β ^ (5 / 12 : ℝ)) ^ 2 / β = (β ^ (1 / 6 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast (β ^ (5 / 12 : ℝ)) 2, ← Real.rpow_mul hβp.le,
        show (5 / 12 : ℝ) * (2 : ℕ) = 5 / 6 by norm_num,
        show β ^ (5 / 6 : ℝ) / β = β ^ (5 / 6 : ℝ) / β ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hβp, show (5 / 6 : ℝ) - 1 = -(1 / 6 : ℝ) by norm_num, Real.rpow_neg hβp.le]
    have hsq : β ^ (5 / 12 : ℝ) * Real.sqrt (Real.log β / β) =
        Real.sqrt (Real.log β / β ^ (1 / 6 : ℝ)) := by
      calc β ^ (5 / 12 : ℝ) * Real.sqrt (Real.log β / β)
          = Real.sqrt ((β ^ (5 / 12 : ℝ)) ^ 2) * Real.sqrt (Real.log β / β) := by
              rw [Real.sqrt_sq h512_pos.le]
        _ = Real.sqrt ((β ^ (5 / 12 : ℝ)) ^ 2 * (Real.log β / β)) :=
              (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt (Real.log β / β ^ (1 / 6 : ℝ)) := by
              congr 1
              calc (β ^ (5 / 12 : ℝ)) ^ 2 * (Real.log β / β)
                  = Real.log β * ((β ^ (5 / 12 : ℝ)) ^ 2 / β) := by ring
                _ = Real.log β * (β ^ (1 / 6 : ℝ))⁻¹ := by rw [hdiv]
                _ = Real.log β / β ^ (1 / 6 : ℝ) := (div_eq_mul_inv _ _).symm
    calc β ^ (5 / 12 : ℝ) * (c * Real.sqrt (Real.log β / β))
        = c * (β ^ (5 / 12 : ℝ) * Real.sqrt (Real.log β / β)) := by ring
      _ = c * Real.sqrt (Real.log β / β ^ (1 / 6 : ℝ)) := by rw [hsq]
  have hterm2 : β ^ (5 / 12 : ℝ) * (R / Real.sqrt β) = R / β ^ (1 / 12 : ℝ) := by
    have hdiv : β ^ (5 / 12 : ℝ) / Real.sqrt β = (β ^ (1 / 12 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hβp,
        show (5 / 12 : ℝ) - 1 / 2 = -(1 / 12 : ℝ) by norm_num, Real.rpow_neg hβp.le]
    calc β ^ (5 / 12 : ℝ) * (R / Real.sqrt β)
        = R * (β ^ (5 / 12 : ℝ) / Real.sqrt β) := by ring
      _ = R * (β ^ (1 / 12 : ℝ))⁻¹ := by rw [hdiv]
      _ = R / β ^ (1 / 12 : ℝ) := (div_eq_mul_inv _ _).symm
  have hmono1 : c * Real.sqrt (Real.log β / β ^ (1 / 6 : ℝ)) ≤ c * Real.sqrt B / β₀ ^ (1 / 12 : ℝ) := by
    have hlog_mono := log_div_rpow_le_of_le (p := 1 / 6) (by norm_num) hβ₀p hβ
      (by linarith [six_le_log_of_le h729])
    have hle_B : Real.log β / β ^ (1 / 6 : ℝ) ≤ B / β₀ ^ (1 / 6 : ℝ) :=
      le_trans hlog_mono (div_le_div_of_nonneg_right hlog₀ h16₀_pos.le)
    have hsqrt : Real.sqrt (B / β₀ ^ (1 / 6 : ℝ)) = Real.sqrt B / β₀ ^ (1 / 12 : ℝ) := by
      rw [Real.sqrt_div hB_nn]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hβ₀p.le]; norm_num
    calc c * Real.sqrt (Real.log β / β ^ (1 / 6 : ℝ))
        ≤ c * Real.sqrt (B / β₀ ^ (1 / 6 : ℝ)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle_B) hc
      _ = c * (Real.sqrt B / β₀ ^ (1 / 12 : ℝ)) := by rw [hsqrt]
      _ = c * Real.sqrt B / β₀ ^ (1 / 12 : ℝ) := by ring
  have hmono2 : R / β ^ (1 / 12 : ℝ) ≤ R / β₀ ^ (1 / 12 : ℝ) :=
    div_le_div_of_nonneg_left hR h112₀_pos (Real.rpow_le_rpow hβ₀p.le hβ (by norm_num))
  have hinner : β ^ (5 / 12 : ℝ) * (sharpCutoff c β + R / Real.sqrt β) ≤
      (c * Real.sqrt B + R) / β₀ ^ (1 / 12 : ℝ) := by
    rw [mul_add, hterm1, hterm2, add_div]
    exact add_le_add hmono1 hmono2
  have hnn_inner : 0 ≤ β ^ (5 / 12 : ℝ) * (sharpCutoff c β + R / Real.sqrt β) :=
    mul_nonneg h512_pos.le (add_nonneg (sharpCutoff_nonneg hc) (by positivity))
  calc β ^ (1 / 4 : ℝ) * (β * (sharpCutoff c β + R / Real.sqrt β) ^ 3)
      = (β ^ (1 / 4 : ℝ) * β) * (sharpCutoff c β + R / Real.sqrt β) ^ 3 := by ring
    _ = (β ^ (5 / 12 : ℝ) * (sharpCutoff c β + R / Real.sqrt β)) ^ 3 := by rw [mul_pow, ← hβ54]
    _ ≤ ((c * Real.sqrt B + R) / β₀ ^ (1 / 12 : ℝ)) ^ 3 := pow_le_pow_left₀ hnn_inner hinner 3
    _ = (c * Real.sqrt B + R) ^ 3 / β₀ ^ (1 / 4 : ℝ) := by rw [div_pow, ← hβ₀14]

/-- Exact `β^(1/4)`-weighted square bound on `r = sharpCutoff c β + R / √β`:
    for `729 ≤ β₀ ≤ β` and `Real.log β₀ ≤ B`:
      `β ^ (1 / 4 : ℝ) * (sharpCutoff c β + R / √β) ^ 2 ≤ (c * √B + R) ^ 2 / β₀ ^ (3 / 4 : ℝ)`. -/
theorem beta_rpow14_mul_sharpRadius_sq_le {c R β₀ β B : ℝ}
    (hc : 0 ≤ c) (hR : 0 ≤ R) (h729 : 729 ≤ β₀) (hβ : β₀ ≤ β) (hlog₀ : Real.log β₀ ≤ B) :
    β ^ (1 / 4 : ℝ) * (sharpCutoff c β + R / Real.sqrt β) ^ 2 ≤
      (c * Real.sqrt B + R) ^ 2 / β₀ ^ (3 / 4 : ℝ) := by
  have hβ₀p : 0 < β₀ := by linarith
  have hβp : 0 < β := by linarith
  have h14_pos : 0 < β ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hβp _
  have h34₀_pos : 0 < β₀ ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hβ₀p _
  have h14_le : β ^ (1 / 4 : ℝ) / β ≤ β₀ ^ (1 / 4 : ℝ) / β₀ := by
    have heq : ∀ x : ℝ, 0 < x → x ^ (1 / 4 : ℝ) / x = (x ^ (3 / 4 : ℝ))⁻¹ := fun x hx => by
      rw [show x ^ (1 / 4 : ℝ) / x = x ^ (1 / 4 : ℝ) / x ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hx, show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg hx.le]
    rw [heq β hβp, heq β₀ hβ₀p]
    exact inv_anti₀ h34₀_pos (Real.rpow_le_rpow hβ₀p.le hβ (by norm_num))
  have hr_le := sharpRadius_le_of_le hc hR (by linarith : 27 ≤ β₀) hβ hlog₀
  have hB_nn : 0 ≤ B := le_trans (Real.log_nonneg (by linarith)) hlog₀
  have hr_sq : (sharpCutoff c β + R / Real.sqrt β) ^ 2 ≤ (c * Real.sqrt B + R) ^ 2 / β₀ := by
    have h1 := pow_le_pow_left₀ (add_nonneg (sharpCutoff_nonneg hc) (by positivity)) hr_le 2
    rwa [div_pow, Real.sq_sqrt hβ₀p.le] at h1
  -- Even simpler: `β^(1/4) * r^2 = (β^(1/8) * r)^2` where `β^(1/8) * r ≤ (c * √B + R) / β₀^(3/8)`!
  have h8_pos : 0 < β ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hβp _
  have h38₀_pos : 0 < β₀ ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hβ₀p _
  have h34₀_sq : β₀ ^ (3 / 4 : ℝ) = (β₀ ^ (3 / 8 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ₀p.le]; norm_num
  have h14_sq : β ^ (1 / 4 : ℝ) = (β ^ (1 / 8 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβp.le]; norm_num
  have ht1 : β ^ (1 / 8 : ℝ) * sharpCutoff c β ≤ c * Real.sqrt B / β₀ ^ (3 / 8 : ℝ) := by
    unfold sharpCutoff
    have hdiv : (β ^ (1 / 8 : ℝ)) ^ 2 / β = (β ^ (3 / 4 : ℝ))⁻¹ := by
      rw [← h14_sq, show β ^ (1 / 4 : ℝ) / β = β ^ (1 / 4 : ℝ) / β ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hβp, show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg hβp.le]
    have hsq : β ^ (1 / 8 : ℝ) * Real.sqrt (Real.log β / β) =
        Real.sqrt (Real.log β / β ^ (3 / 4 : ℝ)) := by
      calc β ^ (1 / 8 : ℝ) * Real.sqrt (Real.log β / β)
          = Real.sqrt ((β ^ (1 / 8 : ℝ)) ^ 2) * Real.sqrt (Real.log β / β) := by rw [Real.sqrt_sq h8_pos.le]
        _ = Real.sqrt ((β ^ (1 / 8 : ℝ)) ^ 2 * (Real.log β / β)) := (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt (Real.log β / β ^ (3 / 4 : ℝ)) := by
            congr 1
            calc (β ^ (1 / 8 : ℝ)) ^ 2 * (Real.log β / β)
                = Real.log β * ((β ^ (1 / 8 : ℝ)) ^ 2 / β) := by ring
              _ = Real.log β * (β ^ (3 / 4 : ℝ))⁻¹ := by rw [hdiv]
              _ = Real.log β / β ^ (3 / 4 : ℝ) := (div_eq_mul_inv _ _).symm
    have hlog_mono := log_div_rpow_le_of_le (p := 3 / 4) (by norm_num) hβ₀p hβ
      (by linarith [six_le_log_of_le h729])
    have hle_B : Real.log β / β ^ (3 / 4 : ℝ) ≤ B / β₀ ^ (3 / 4 : ℝ) :=
      le_trans hlog_mono (div_le_div_of_nonneg_right hlog₀ h34₀_pos.le)
    have hrt : Real.sqrt (B / β₀ ^ (3 / 4 : ℝ)) = Real.sqrt B / β₀ ^ (3 / 8 : ℝ) := by
      rw [Real.sqrt_div hB_nn, h34₀_sq, Real.sqrt_sq h38₀_pos.le]
    calc β ^ (1 / 8 : ℝ) * (c * Real.sqrt (Real.log β / β))
        = c * (β ^ (1 / 8 : ℝ) * Real.sqrt (Real.log β / β)) := by ring
      _ = c * Real.sqrt (Real.log β / β ^ (3 / 4 : ℝ)) := by rw [hsq]
      _ ≤ c * Real.sqrt (B / β₀ ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle_B) hc
      _ = c * Real.sqrt B / β₀ ^ (3 / 8 : ℝ) := by rw [hrt]; ring
  have ht2 : β ^ (1 / 8 : ℝ) * (R / Real.sqrt β) ≤ R / β₀ ^ (3 / 8 : ℝ) := by
    have hdiv : β ^ (1 / 8 : ℝ) / Real.sqrt β = (β ^ (3 / 8 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hβp,
        show (1 / 8 : ℝ) - 1 / 2 = -(3 / 8 : ℝ) by norm_num, Real.rpow_neg hβp.le]
    have hrew : β ^ (1 / 8 : ℝ) * (R / Real.sqrt β) = R / β ^ (3 / 8 : ℝ) := by
      calc β ^ (1 / 8 : ℝ) * (R / Real.sqrt β)
          = R * (β ^ (1 / 8 : ℝ) / Real.sqrt β) := by ring
        _ = R * (β ^ (3 / 8 : ℝ))⁻¹ := by rw [hdiv]
        _ = R / β ^ (3 / 8 : ℝ) := (div_eq_mul_inv _ _).symm
    rw [hrew]
    exact div_le_div_of_nonneg_left hR h38₀_pos (Real.rpow_le_rpow hβ₀p.le hβ (by norm_num))
  have hinner : β ^ (1 / 8 : ℝ) * (sharpCutoff c β + R / Real.sqrt β) ≤
      (c * Real.sqrt B + R) / β₀ ^ (3 / 8 : ℝ) := by
    rw [mul_add, add_div]; exact add_le_add ht1 ht2
  have hnn : 0 ≤ β ^ (1 / 8 : ℝ) * (sharpCutoff c β + R / Real.sqrt β) :=
    mul_nonneg h8_pos.le (add_nonneg (sharpCutoff_nonneg hc) (by positivity))
  calc β ^ (1 / 4 : ℝ) * (sharpCutoff c β + R / Real.sqrt β) ^ 2
      = (β ^ (1 / 8 : ℝ) * (sharpCutoff c β + R / Real.sqrt β)) ^ 2 := by rw [mul_pow, ← h14_sq]
    _ ≤ ((c * Real.sqrt B + R) / β₀ ^ (3 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ hnn hinner 2
    _ = (c * Real.sqrt B + R) ^ 2 / β₀ ^ (3 / 4 : ℝ) := by rw [div_pow, ← h34₀_sq]

/-! ## Section 2: Decaying `M₀(β) = 1 / β^(1/4)` Per-Plaquette Bounds on Full `sharpCutoff (1/4) β` (`β ≥ 32⁴`) -/

/-- **Decaying `M₀(β) = 1 / β^(1/4), C_vert = 6` Per-Plaquette Mixed Partial Bound on Full `sharpCutoff (1/4) β` (`β ≥ 32⁴ = 1,048,576`):** -/
theorem abs_iteratedFDeriv_plaquetteBoltzmann_logCutoff_decayM0
    (V : Fin 4 → SU2Quat) (hV : ∀ m : Fin 4, (V m).IsUnit)
    {β : ℝ} (hβ : (32 : ℝ) ^ 4 ≤ β)
    {a : Fin 4 → Fin 3 → ℝ} (ha : ∀ m : Fin 4, linkNorm (a m) ≤ sharpCutoff (1 / 4) β)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → Fin 4 → Fin 3 → ℝ}
    (hv : ∀ j : Fin k, ∀ m : Fin 4, linkNorm (v j m) ≤ 1) :
    |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v| ≤
      (1 / β ^ (1 / 4 : ℝ)) * (6 : ℝ) ^ k * (k.factorial : ℝ) := by
  set β₀ : ℝ := (32 : ℝ) ^ 4
  have h729 : 729 ≤ β₀ := by dsimp only [β₀]; norm_num
  have hβp : 0 < β := by linarith
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβp
  have h14_pos : 0 < β ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hβp _
  have hβ₀14 : β₀ ^ (1 / 4 : ℝ) = 32 := by
    dsimp only [β₀]
    rw [← Real.rpow_natCast (32 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  have hβ₀rt : Real.sqrt β₀ = 1024 := by
    dsimp only [β₀]
    rw [show (32 : ℝ) ^ 4 = 1024 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog₀ : Real.log β₀ ≤ 14 := by
    have h220 : β₀ ≤ (2 : ℝ) ^ 20 := by dsimp only [β₀]; norm_num
    have h := log_le_of_le_two_pow (by positivity : 0 < β₀) h220
    exact le_trans h (by norm_num)
  have hrt14 : Real.sqrt (14 : ℝ) ≤ 375 / 100 := by
    have hsq : Real.sqrt (14 : ℝ) ^ 2 ≤ (375 / 100 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (14 : ℝ)]
  have hbase : (1 / 4 : ℝ) * Real.sqrt 14 + 1 / 2 ≤ 144 / 100 := by linarith
  have hbase_nn : 0 ≤ (1 / 4 : ℝ) * Real.sqrt 14 + 1 / 2 := by positivity
  have hray1d : ∀ w : Fin 4 → Fin 3 → ℝ, (∀ m : Fin 4, linkNorm (w m) ≤ 1) →
      |iteratedDeriv k (fun t : ℝ => plaquetteBoltzmannWeight V β (a + (t / Real.sqrt β) • w)) 0| ≤
        (1 / β ^ (1 / 4 : ℝ)) * (1 / (1 / 2 : ℝ)) ^ k * (k.factorial : ℝ) := by
    intro w hw
    set F : ℂ → ℂ := fun ζ =>
      plaquetteBoltzmannWeightC V β (fun m j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w m j : ℂ))
    have hF_diff : Differentiable ℂ F := by
      have hcomp : F = (fun z : ℂ => Complex.exp (-((β : ℂ) *
          wilsonPlaquetteRemC V (fun m j => (a m j : ℂ) + z * (w m j : ℂ))))) ∘
          (fun ζ : ℂ => ζ / (Real.sqrt β : ℂ)) := rfl
      rw [hcomp]
      refine (Complex.differentiable_exp.comp (Differentiable.neg (Differentiable.const_mul ?_ (β : ℂ)))).comp
        (differentiable_id.div_const _)
      unfold wilsonPlaquetteRemC
      apply Differentiable.neg
      apply Differentiable.fun_sum
      intro d _
      unfold plaquetteMultiTermC
      have h0 := differentiable_quatMulC (differentiable_quatConstC (SU2QuatC.ofReal (V 0)))
        (differentiable_su2ExpTermC_ray (d 0) (a 0) (w 0))
      have h1 := differentiable_quatMulC (differentiable_quatConstC (SU2QuatC.ofReal (V 1)))
        (differentiable_su2ExpTermC_ray (d 1) (a 1) (w 1))
      have h2 := differentiable_quatMulC (differentiable_quatConjC (differentiable_su2ExpTermC_ray (d 2) (a 2) (w 2)))
        (differentiable_quatConstC (SU2QuatC.conj (SU2QuatC.ofReal (V 2))))
      have h3 := differentiable_quatMulC (differentiable_quatConjC (differentiable_su2ExpTermC_ray (d 3) (a 3) (w 3)))
        (differentiable_quatConstC (SU2QuatC.conj (SU2QuatC.ofReal (V 3))))
      exact (differentiable_quatMulC (differentiable_quatMulC (differentiable_quatMulC h0 h1) h2) h3).1
    have hfg : ∀ t : ℝ, F (t : ℂ) =
        ((plaquetteBoltzmannWeight V β (a + (t / Real.sqrt β) • w) : ℝ) : ℂ) := fun t => by
      dsimp only [F]
      have hrew : (fun m j => (a m j : ℂ) + ((t : ℂ) / (Real.sqrt β : ℂ)) * (w m j : ℂ)) =
          fun m j => (((a + (t / Real.sqrt β) • w) m j : ℝ) : ℂ) := by
        funext m j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hrew, plaquetteBoltzmannWeightC_ofReal]
    have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) (1 / 2), ‖F ζ - 1‖ ≤ 1 / β ^ (1 / 4 : ℝ) := by
      intro ζ hζ
      have hζr : ‖ζ‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hnorm_div : ‖ζ / (Real.sqrt β : ℂ)‖ = (1 / 2) / Real.sqrt β := by
        rw [norm_div, hζr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrt_pos]
      set r : ℝ := sharpCutoff (1 / 4) β + (1 / 2) / Real.sqrt β
      have hr0 : 0 ≤ r := add_nonneg (sharpCutoff_nonneg (by norm_num)) (by positivity)
      have hr_le := sharpRadius_le_of_le (c := 1 / 4) (R := 1 / 2) (by norm_num) (by norm_num)
        (by linarith) hβ hlog₀
      have hrq : r ≤ 1 / 4 := by
        rw [hβ₀rt] at hr_le; dsimp only [r]; linarith
      have hz : ∀ m : Fin 4,
          cLinkNorm (fun j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w m j : ℂ)) ≤ r := by
        intro m
        have h1 := cLinkNorm_ray_le (a m) (w m) (ζ / (Real.sqrt β : ℂ))
        rw [hnorm_div] at h1
        have h2 := mul_le_mul_of_nonneg_left (hw m) (by positivity : 0 ≤ (1 / 2) / Real.sqrt β)
        dsimp only [r]; linarith [ha m]
      have hrem := norm_wilsonPlaquetteRemC_le_sharp V hV hr0 hrq hz
      have hcube := beta_rpow54_mul_sharpRadius_cube_le (c := 1 / 4) (R := 1 / 2)
        (by norm_num) (by norm_num) h729 hβ hlog₀
      rw [hβ₀14] at hcube
      have h5cube : β ^ (1 / 4 : ℝ) * (5 * (β * r ^ 3)) ≤ 1 / 2 := by
        have h1 := pow_le_pow_left₀ hbase_nn hbase 3
        have hnum : 5 * ((144 / 100 : ℝ) ^ 3 / 32) ≤ 1 / 2 := by norm_num
        dsimp only [r]; linarith
      set x : ℂ := -((β : ℂ) * wilsonPlaquetteRemC V
        (fun m j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w m j : ℂ)))
      have hx_le : ‖x‖ ≤ (1 / 2 : ℝ) / β ^ (1 / 4 : ℝ) := by
        rw [le_div_iff₀ h14_pos, mul_comm]
        dsimp only [x]
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβp.le]
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrem hβp.le) h14_pos.le
        linarith
      have h14_ge1 : (1 : ℝ) ≤ β ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hx1 : ‖x‖ ≤ 1 := by
        have hdiv : (1 / 2 : ℝ) / β ^ (1 / 4 : ℝ) ≤ 1 / 2 :=
          div_le_self (by norm_num) h14_ge1
        linarith
      dsimp only [F, plaquetteBoltzmannWeightC]
      have hc := Complex.norm_exp_sub_one_le hx1
      calc ‖Complex.exp x - 1‖ ≤ 2 * ‖x‖ := hc
        _ ≤ 2 * ((1 / 2 : ℝ) / β ^ (1 / 4 : ℝ)) := by linarith
        _ = 1 / β ^ (1 / 4 : ℝ) := by ring
    exact abs_iteratedDeriv_real_le_of_entire_sub_one hF_diff hfg (by norm_num : (0 : ℝ) < 1 / 2) hbound hk
  set g : (Fin 4 → Fin 3 → ℝ) → ℝ := fun x => plaquetteBoltzmannWeight V β (a + (1 / Real.sqrt β) • x)
  have hg_cd : ContDiff ℝ ω g :=
    (contDiff_plaquetteBoltzmannWeight V β).comp
      (contDiff_const.add ((contDiff_const : ContDiff ℝ ω (fun _ : Fin 4 → Fin 3 → ℝ => (1 / Real.sqrt β))).smul contDiff_id))
  have hg_fderiv : iteratedFDeriv ℝ k g 0 v =
      (1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v := by
    let L : (Fin 4 → Fin 3 → ℝ) →L[ℝ] (Fin 4 → Fin 3 → ℝ) :=
      (1 / Real.sqrt β) • ContinuousLinearMap.id ℝ (Fin 4 → Fin 3 → ℝ)
    have hcomp : g = (fun x => plaquetteBoltzmannWeight V β (a + x)) ∘ L := by
      funext x; simp [g, L]
    rw [hcomp]
    have hf_add : ContDiff ℝ ω (fun x : Fin 4 → Fin 3 → ℝ => plaquetteBoltzmannWeight V β (a + x)) :=
      (contDiff_plaquetteBoltzmannWeight V β).comp (contDiff_const.add contDiff_id)
    have h1 := L.iteratedFDeriv_comp_right hf_add (0 : Fin 4 → Fin 3 → ℝ) (i := k) (le_top : (k : WithTop ℕ∞) ≤ ω)
    rw [h1]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, L,
      smul_apply, ContinuousLinearMap.id_apply]
    rw [iteratedFDeriv_comp_add_left k a (0 : Fin 4 → Fin 3 → ℝ), add_zero]
    rw [(iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a).map_smul_univ (fun _ => 1 / Real.sqrt β) v]
    simp [Finset.prod_const]
  rw [← hg_fderiv]
  have hlift := abs_iteratedFDeriv_le_of_ray_bound hg_cd (a := 0) (v := v)
    (by positivity : 0 ≤ 1 / β ^ (1 / 4 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun hk0 => by omega)
    (fun hk0 ε => by
      have hrew : (fun t : ℝ => g (0 + t • (((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j))) =
          fun t : ℝ => plaquetteBoltzmannWeight V β
            (a + (t / Real.sqrt β) • (((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j)) := by
        funext t; dsimp only [g]
        rw [zero_add, smul_smul, show (1 / Real.sqrt β) * t = t / Real.sqrt β by ring]
      rw [hrew]
      refine hray1d _ (fun m => ?_)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hpi : ((((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j) m) =
          ((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j m := by
        simp [Finset.sum_apply]
      rw [hpi, linkNorm_smul, abs_of_pos (inv_pos.mpr hk_pos)]
      calc (k : ℝ)⁻¹ * linkNorm (∑ j : Fin k, rademacherSign (ε j) • v j m)
          ≤ (k : ℝ)⁻¹ * ∑ j : Fin k, linkNorm (rademacherSign (ε j) • v j m) :=
            mul_le_mul_of_nonneg_left (linkNorm_sum_le _ _) (inv_pos.mpr hk_pos).le
        _ ≤ (k : ℝ)⁻¹ * ∑ _j : Fin k, (1 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hk_pos).le
            apply Finset.sum_le_sum; intro j _
            rw [linkNorm_smul, abs_rademacherSign, one_mul]; exact hv j m
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ hk_pos.ne'])
  rw [show (3 : ℝ) / (1 / 2 : ℝ) = 6 by norm_num] at hlift
  exact hlift

/-- **Rescaled `C_vert = 1 / 2` Per-Plaquette Corollary on Full `sharpCutoff (1/4) β` (`M₀(β) = 1 / β^(1/4), C_vert = 1 / 2`, `β ≥ 32⁴`):** -/
theorem abs_iteratedFDeriv_plaquetteBoltzmann_logCutoff_halfCvert
    (V : Fin 4 → SU2Quat) (hV : ∀ m : Fin 4, (V m).IsUnit)
    {β : ℝ} (hβ : (32 : ℝ) ^ 4 ≤ β)
    {a : Fin 4 → Fin 3 → ℝ} (ha : ∀ m : Fin 4, linkNorm (a m) ≤ sharpCutoff (1 / 4) β)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → Fin 4 → Fin 3 → ℝ}
    (hv : ∀ j : Fin k, ∀ m : Fin 4, linkNorm (v j m) ≤ 1 / 12) :
    |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v| ≤
      (1 / β ^ (1 / 4 : ℝ)) * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) := by
  let u : Fin k → Fin 4 → Fin 3 → ℝ := fun j => (12 : ℝ) • v j
  have hu : ∀ j : Fin k, ∀ m : Fin 4, linkNorm (u j m) ≤ 1 := fun j m => by
    dsimp only [u]
    have hpi : ((12 : ℝ) • v j) m = (12 : ℝ) • v j m := rfl
    rw [hpi, linkNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    linarith [hv j m]
  have hbase := abs_iteratedFDeriv_plaquetteBoltzmann_logCutoff_decayM0 V hV hβ ha hk hu
  have hhom : iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a u =
      (12 : ℝ) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v := by
    dsimp only [u]
    rw [(iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a).map_smul_univ (fun _ => (12 : ℝ)) v]
    simp [Finset.prod_const]
  rw [hhom] at hbase
  have hpos12 : (0 : ℝ) < (12 : ℝ) ^ k := by positivity
  have hrew : (1 / Real.sqrt β) ^ k * ((12 : ℝ) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v) =
      (12 : ℝ) ^ k * ((1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v) := by ring
  rw [hrew, abs_mul, abs_of_pos hpos12] at hbase
  have hdiv := (le_div_iff₀' hpos12).mpr hbase
  refine le_trans hdiv ?_
  have heq : (1 / β ^ (1 / 4 : ℝ)) * (6 : ℝ) ^ k * (k.factorial : ℝ) / (12 : ℝ) ^ k =
      (1 / β ^ (1 / 4 : ℝ)) * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) := by
    rw [show (1 / 2 : ℝ) ^ k = (6 : ℝ) ^ k / (12 : ℝ) ^ k by rw [← div_pow]; norm_num]
    ring
  rw [heq]

/-- **Per-Plaquette Weakened-Gaussian Integral on Full `sharpCutoff (1/4) β` (`M₀(β) = 1 / β^(1/4), C_vert = 6`, `β ≥ 32⁴`):** -/
theorem integral_abs_iteratedFDeriv_plaquetteBoltzmann_logCutoff_decayM0
    (V : Fin 4 → SU2Quat) (hV : ∀ m : Fin 4, (V m).IsUnit)
    (μ : Measure (Fin 4 → Fin 3 → ℝ)) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : (32 : ℝ) ^ 4 ≤ β)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → Fin 4 → Fin 3 → ℝ}
    (hv : ∀ j : Fin k, ∀ m : Fin 4, linkNorm (v j m) ≤ 1) :
    ∫ a in {a : Fin 4 → Fin 3 → ℝ | ∀ m : Fin 4, linkNorm (a m) ≤ sharpCutoff (1 / 4) β},
        |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v| ∂μ ≤
      (1 / β ^ (1 / 4 : ℝ)) * (6 : ℝ) ^ k * (k.factorial : ℝ) := by
  have hmeas : MeasurableSet {a : Fin 4 → Fin 3 → ℝ | ∀ m : Fin 4, linkNorm (a m) ≤ sharpCutoff (1 / 4) β} := by
    have heq : {a : Fin 4 → Fin 3 → ℝ | ∀ m : Fin 4, linkNorm (a m) ≤ sharpCutoff (1 / 4) β} =
        ⋂ m : Fin 4, {a : Fin 4 → Fin 3 → ℝ | linkNorm (a m) ≤ sharpCutoff (1 / 4) β} := by
      ext a; simp
    rw [heq]
    refine MeasurableSet.iInter fun m => IsClosed.measurableSet ?_
    have hcont : Continuous (fun a : Fin 4 → Fin 3 → ℝ => linkNorm (a m)) := by
      unfold linkNorm
      have h0 : Continuous (fun a : Fin 4 → Fin 3 → ℝ => a m 0) := (continuous_apply 0).comp (continuous_apply m)
      have h1 : Continuous (fun a : Fin 4 → Fin 3 → ℝ => a m 1) := (continuous_apply 1).comp (continuous_apply m)
      have h2 : Continuous (fun a : Fin 4 → Fin 3 → ℝ => a m 2) := (continuous_apply 2).comp (continuous_apply m)
      exact Real.continuous_sqrt.comp (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2))
    exact isClosed_le hcont continuous_const
  exact (integral_abs_continuous_le_of_prob μ hmeas
    (continuous_rescaled_iteratedFDeriv (contDiff_plaquetteBoltzmannWeight V β) β k v)
    (by positivity)
    (fun _ ha => abs_iteratedFDeriv_plaquetteBoltzmann_logCutoff_decayM0 V hV hβ ha hk hv)).2

/-! ## Section 3: Decaying `M₀(β) = 1 / β^(1/4)` Incident-Star Mixed Partial & `m`-Vertex Tree Bridge (`β ≥ 200⁴`) -/

/-- **Decaying `M₀(β) = 1 / β^(1/4), C_vert = 12` Incident-Star Mixed Partial Bound on Full `Ω_sf(sharpCutoff (1/4) β)` (`β ≥ 200⁴ = 1.6 × 10⁹`):** -/
theorem abs_iteratedFDeriv_incidentStar_logCutoff_decayM0
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P) (i₀ : Fin 45)
    {β : ℝ} (hβ : (200 : ℝ) ^ 4 ≤ β)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain (sharpCutoff (1 / 4) β))
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → CellFluct}
    (hv : ∀ j : Fin k, ∀ i : Fin 45, linkNorm (v j i) ≤ 1) :
    |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a v| ≤
      (1 / β ^ (1 / 4 : ℝ)) * (12 : ℝ) ^ k * (k.factorial : ℝ) := by
  set β₀ : ℝ := (200 : ℝ) ^ 4
  have h729 : 729 ≤ β₀ := by dsimp only [β₀]; norm_num
  have hβp : 0 < β := by linarith
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβp
  have h14_pos : 0 < β ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hβp _
  have hβ₀14 : β₀ ^ (1 / 4 : ℝ) = 200 := by
    dsimp only [β₀]
    rw [← Real.rpow_natCast (200 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  have hβ₀34 : β₀ ^ (3 / 4 : ℝ) = 8000000 := by
    dsimp only [β₀]
    rw [← Real.rpow_natCast (200 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  have hβ₀rt : Real.sqrt β₀ = 40000 := by
    dsimp only [β₀]
    rw [show (200 : ℝ) ^ 4 = 40000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog₀ : Real.log β₀ ≤ 217 / 10 := by
    have h231 : β₀ ≤ (2 : ℝ) ^ 31 := by dsimp only [β₀]; norm_num
    have h := log_le_of_le_two_pow (by positivity : 0 < β₀) h231
    exact le_trans h (by norm_num)
  have hrtB : Real.sqrt (217 / 10 : ℝ) ≤ 47 / 10 := by
    have hsq : Real.sqrt (217 / 10 : ℝ) ^ 2 ≤ (47 / 10 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (217 / 10 : ℝ)]
  have hbase : (1 / 4 : ℝ) * Real.sqrt (217 / 10) + 1 / 4 ≤ 143 / 100 := by linarith
  have hbase_nn : 0 ≤ (1 / 4 : ℝ) * Real.sqrt (217 / 10) + 1 / 4 := by positivity
  set P_inc : Finset P := Finset.univ.filter (fun p : P => ∃ m : Fin 4, S.edge p m = some i₀)
  have hray1d : ∀ w : CellFluct, (∀ i : Fin 45, linkNorm (w i) ≤ 1) →
      |iteratedDeriv k (fun t : ℝ => incidentStarWeight S i₀ β (a + (t / Real.sqrt β) • w)) 0| ≤
        (1 / β ^ (1 / 4 : ℝ)) * (1 / (1 / 4 : ℝ)) ^ k * (k.factorial : ℝ) := by
    intro w hw
    set F : ℂ → ℂ := fun ζ =>
      incidentStarWeightC S i₀ β (fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w i j : ℂ))
    have hF_diff : Differentiable ℂ F := by
      have hcomp : F = (fun z : ℂ => incidentStarWeightC S i₀ β
          (fun i j => (a i j : ℂ) + z * (w i j : ℂ))) ∘ (fun ζ : ℂ => ζ / (Real.sqrt β : ℂ)) := rfl
      rw [hcomp]
      refine Differentiable.comp ?_ (differentiable_id.div_const _)
      unfold incidentStarWeightC
      refine (differentiable_su2HaarJacobianC_ray (a i₀) (w i₀)).mul (Complex.differentiable_exp.comp ?_)
      refine Differentiable.neg (Differentiable.const_mul ?_ (β : ℂ))
      apply Differentiable.fun_sum
      intro p _
      have hfl : (fun ζ : ℂ => wilsonPlaquetteRemC (S.bg p)
          (cellPlaqFluctC S p (fun i j => (a i j : ℂ) + ζ * (w i j : ℂ)))) =
          fun ζ : ℂ => wilsonPlaquetteRemC (S.bg p)
            (fun m j => (cellPlaqFluct S p a m j : ℂ) + ζ * (cellPlaqFluct S p w m j : ℂ)) := by
        funext ζ; congr 1; funext m j
        unfold cellPlaqFluctC cellPlaqFluct
        cases S.edge p m <;> simp
      rw [hfl]
      unfold wilsonPlaquetteRemC
      apply Differentiable.neg
      apply Differentiable.fun_sum
      intro d _
      unfold plaquetteMultiTermC
      have h0 := differentiable_quatMulC (differentiable_quatConstC (SU2QuatC.ofReal (S.bg p 0)))
        (differentiable_su2ExpTermC_ray (d 0) (cellPlaqFluct S p a 0) (cellPlaqFluct S p w 0))
      have h1 := differentiable_quatMulC (differentiable_quatConstC (SU2QuatC.ofReal (S.bg p 1)))
        (differentiable_su2ExpTermC_ray (d 1) (cellPlaqFluct S p a 1) (cellPlaqFluct S p w 1))
      have h2 := differentiable_quatMulC (differentiable_quatConjC
        (differentiable_su2ExpTermC_ray (d 2) (cellPlaqFluct S p a 2) (cellPlaqFluct S p w 2)))
        (differentiable_quatConstC (SU2QuatC.conj (SU2QuatC.ofReal (S.bg p 2))))
      have h3 := differentiable_quatMulC (differentiable_quatConjC
        (differentiable_su2ExpTermC_ray (d 3) (cellPlaqFluct S p a 3) (cellPlaqFluct S p w 3)))
        (differentiable_quatConstC (SU2QuatC.conj (SU2QuatC.ofReal (S.bg p 3))))
      exact (differentiable_quatMulC (differentiable_quatMulC (differentiable_quatMulC h0 h1) h2) h3).1
    have hfg : ∀ t : ℝ, F (t : ℂ) =
        ((incidentStarWeight S i₀ β (a + (t / Real.sqrt β) • w) : ℝ) : ℂ) := fun t => by
      dsimp only [F]
      have hrew : (fun i j => (a i j : ℂ) + ((t : ℂ) / (Real.sqrt β : ℂ)) * (w i j : ℂ)) =
          fun i j => (((a + (t / Real.sqrt β) • w) i j : ℝ) : ℂ) := by
        funext i j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hrew, incidentStarWeightC_ofReal]
    have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) (1 / 4), ‖F ζ - 1‖ ≤ 1 / β ^ (1 / 4 : ℝ) := by
      intro ζ hζ
      have hζr : ‖ζ‖ = 1 / 4 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hnorm_div : ‖ζ / (Real.sqrt β : ℂ)‖ = (1 / 4) / Real.sqrt β := by
        rw [norm_div, hζr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrt_pos]
      set r : ℝ := sharpCutoff (1 / 4) β + (1 / 4) / Real.sqrt β
      have hr0 : 0 ≤ r := add_nonneg (sharpCutoff_nonneg (by norm_num)) (by positivity)
      have hr_le := sharpRadius_le_of_le (c := 1 / 4) (R := 1 / 4) (by norm_num) (by norm_num)
        (by linarith) hβ hlog₀
      have hr100 : r ≤ 1 / 100 := by
        rw [hβ₀rt] at hr_le; dsimp only [r]; linarith
      have hrq : r ≤ 1 / 4 := by linarith
      set z : Fin 45 → Fin 3 → ℂ := fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w i j : ℂ)
      have hz : ∀ i : Fin 45, cLinkNorm (z i) ≤ r := by
        intro i
        have h1 := cLinkNorm_ray_le (a i) (w i) (ζ / (Real.sqrt β : ℂ))
        rw [hnorm_div] at h1
        have h2 := mul_le_mul_of_nonneg_left (hw i) (by positivity : 0 ≤ (1 / 4) / Real.sqrt β)
        dsimp only [r, z]; linarith [ha i]
      have hpos : 0 < 1 / β ^ (1 / 4 : ℝ) := div_pos one_pos h14_pos
      have h14_ge1 : (1 : ℝ) ≤ β ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hhaar_dev : ‖su2HaarJacobianC (z i₀) - 1‖ ≤ (1 / 100 : ℝ) * (1 / β ^ (1 / 4 : ℝ)) := by
        have h1 := norm_su2HaarJacobianC_sub_one_le_sq hr0 hrq (hz i₀)
        have hsq := beta_rpow14_mul_sharpRadius_sq_le (c := 1 / 4) (R := 1 / 4)
          (by norm_num) (by norm_num) h729 hβ hlog₀
        rw [hβ₀34] at hsq
        have hsq_num : β ^ (1 / 4 : ℝ) * ((1 / 5 : ℝ) * r ^ 2) ≤ 1 / 100 := by
          have hb2 := pow_le_pow_left₀ hbase_nn hbase 2
          have hnum : (1 / 5 : ℝ) * ((143 / 100 : ℝ) ^ 2 / 8000000) ≤ 1 / 100 := by norm_num
          dsimp only [r]; linarith
        rw [show (1 / 100 : ℝ) * (1 / β ^ (1 / 4 : ℝ)) = (1 / 100 : ℝ) / β ^ (1 / 4 : ℝ) by ring,
          le_div_iff₀ h14_pos, mul_comm]
        exact le_trans (mul_le_mul_of_nonneg_left h1 h14_pos.le) hsq_num
      have hhaar_norm : ‖su2HaarJacobianC (z i₀)‖ ≤ 101 / 100 := by
        have hsplit : su2HaarJacobianC (z i₀) = 1 + (su2HaarJacobianC (z i₀) - 1) := by ring
        rw [hsplit]
        have hinv1 : 1 / β ^ (1 / 4 : ℝ) ≤ 1 := div_le_one_of_le₀ h14_ge1 h14_pos.le
        calc ‖(1 : ℂ) + (su2HaarJacobianC (z i₀) - 1)‖
            ≤ ‖(1 : ℂ)‖ + ‖su2HaarJacobianC (z i₀) - 1‖ := norm_add_le _ _
          _ = 1 + ‖su2HaarJacobianC (z i₀) - 1‖ := by rw [norm_one]
          _ ≤ 101 / 100 := by nlinarith
      have hcard_inc : P_inc.card ≤ 6 := by
        have hle : P_inc.card ≤ (Finset.univ.filter (fun pm : P × Fin 4 => S.edge pm.1 pm.2 = some i₀)).card := by
          have hmap : P_inc ⊆ (Finset.univ.filter (fun pm : P × Fin 4 => S.edge pm.1 pm.2 = some i₀)).image Prod.fst := by
            intro p hp
            obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hp).2
            exact Finset.mem_image.mpr ⟨(p, m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
          exact le_trans (Finset.card_le_card hmap) Finset.card_image_le
        exact le_trans hle (S.incidence_le_six i₀)
      have hsum_inc : ‖∑ p ∈ P_inc, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖ ≤ 30 * r ^ 3 := by
        calc ‖∑ p ∈ P_inc, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖
            ≤ ∑ p ∈ P_inc, ‖wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ P_inc, 5 * r ^ 3 := by
              apply Finset.sum_le_sum
              intro p _
              refine norm_wilsonPlaquetteRemC_le_sharp (S.bg p) (S.bg_isUnit p) hr0 hrq (fun m => ?_)
              unfold cellPlaqFluctC
              cases S.edge p m with
              | none => simp [cLinkNorm]; exact hr0
              | some i => exact hz i
          _ = (P_inc.card : ℝ) * (5 * r ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 6 * (5 * r ^ 3) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_inc) (by positivity)
          _ = 30 * r ^ 3 := by ring
      have hcube := beta_rpow54_mul_sharpRadius_cube_le (c := 1 / 4) (R := 1 / 4)
        (by norm_num) (by norm_num) h729 hβ hlog₀
      rw [hβ₀14] at hcube
      have h30cube : β ^ (1 / 4 : ℝ) * (30 * (β * r ^ 3)) ≤ 9 / 20 := by
        have h1 := pow_le_pow_left₀ hbase_nn hbase 3
        have hnum : 30 * ((143 / 100 : ℝ) ^ 3 / 200) ≤ 9 / 20 := by norm_num
        dsimp only [r]; linarith
      set x : ℂ := -((β : ℂ) * ∑ p ∈ P_inc, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z))
      have hx_le : ‖x‖ ≤ (9 / 20 : ℝ) / β ^ (1 / 4 : ℝ) := by
        rw [le_div_iff₀ h14_pos, mul_comm]
        dsimp only [x]
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβp.le]
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_inc hβp.le) h14_pos.le
        linarith
      have hx1 : ‖x‖ ≤ 1 := by
        have hdiv : (9 / 20 : ℝ) / β ^ (1 / 4 : ℝ) ≤ 9 / 20 := div_le_self (by norm_num) h14_ge1
        linarith
      have hexp_dev : ‖Complex.exp x - 1‖ ≤ (9 / 10 : ℝ) * (1 / β ^ (1 / 4 : ℝ)) := by
        have hc := Complex.norm_exp_sub_one_le hx1
        have hrew : (9 / 20 : ℝ) / β ^ (1 / 4 : ℝ) = (9 / 20 : ℝ) * (1 / β ^ (1 / 4 : ℝ)) := by ring
        linarith
      dsimp only [F, incidentStarWeightC]
      have hsplit : su2HaarJacobianC (z i₀) * Complex.exp x - 1 =
          su2HaarJacobianC (z i₀) * (Complex.exp x - 1) + (su2HaarJacobianC (z i₀) - 1) := by ring
      rw [hsplit]
      calc ‖su2HaarJacobianC (z i₀) * (Complex.exp x - 1) + (su2HaarJacobianC (z i₀) - 1)‖
          ≤ ‖su2HaarJacobianC (z i₀) * (Complex.exp x - 1)‖ + ‖su2HaarJacobianC (z i₀) - 1‖ := norm_add_le _ _
        _ = ‖su2HaarJacobianC (z i₀)‖ * ‖Complex.exp x - 1‖ + ‖su2HaarJacobianC (z i₀) - 1‖ := by rw [norm_mul]
        _ ≤ (101 / 100) * ((9 / 10 : ℝ) * (1 / β ^ (1 / 4 : ℝ))) + (1 / 100 : ℝ) * (1 / β ^ (1 / 4 : ℝ)) :=
            add_le_add (mul_le_mul hhaar_norm hexp_dev (norm_nonneg _) (by norm_num)) hhaar_dev
        _ = (919 / 1000 : ℝ) * (1 / β ^ (1 / 4 : ℝ)) := by ring
        _ ≤ 1 * (1 / β ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hpos.le
        _ = 1 / β ^ (1 / 4 : ℝ) := one_mul _
    exact abs_iteratedDeriv_real_le_of_entire_sub_one hF_diff hfg (by norm_num : (0 : ℝ) < 1 / 4) hbound hk
  set g : CellFluct → ℝ := fun x => incidentStarWeight S i₀ β (a + (1 / Real.sqrt β) • x)
  have hg_cd : ContDiff ℝ ω g :=
    (contDiff_incidentStarWeight S i₀ β).comp
      (contDiff_const.add ((contDiff_const : ContDiff ℝ ω (fun _ : CellFluct => (1 / Real.sqrt β))).smul contDiff_id))
  have hg_fderiv : iteratedFDeriv ℝ k g 0 v =
      (1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a v := by
    let L : CellFluct →L[ℝ] CellFluct := (1 / Real.sqrt β) • ContinuousLinearMap.id ℝ CellFluct
    have hcomp : g = (fun x => incidentStarWeight S i₀ β (a + x)) ∘ L := by
      funext x; simp [g, L]
    rw [hcomp]
    have hf_add : ContDiff ℝ ω (fun x : CellFluct => incidentStarWeight S i₀ β (a + x)) :=
      (contDiff_incidentStarWeight S i₀ β).comp (contDiff_const.add contDiff_id)
    have h1 := L.iteratedFDeriv_comp_right hf_add (0 : CellFluct) (i := k) (le_top : (k : WithTop ℕ∞) ≤ ω)
    rw [h1]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, L,
      smul_apply, ContinuousLinearMap.id_apply]
    rw [iteratedFDeriv_comp_add_left k a (0 : CellFluct), add_zero]
    rw [(iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a).map_smul_univ (fun _ => 1 / Real.sqrt β) v]
    simp [Finset.prod_const]
  rw [← hg_fderiv]
  have hlift := abs_iteratedFDeriv_le_of_ray_bound hg_cd (a := 0) (v := v)
    (by positivity : 0 ≤ 1 / β ^ (1 / 4 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 4)
    (fun hk0 => by omega)
    (fun hk0 ε => by
      have hrew : (fun t : ℝ => g (0 + t • (((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j))) =
          fun t : ℝ => incidentStarWeight S i₀ β
            (a + (t / Real.sqrt β) • (((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j)) := by
        funext t; dsimp only [g]
        rw [zero_add, smul_smul, show (1 / Real.sqrt β) * t = t / Real.sqrt β by ring]
      rw [hrew]
      exact hray1d _ (linkNorm_rademacher_avg_le_one hk0 hv ε))
  rw [show (3 : ℝ) / (1 / 4 : ℝ) = 12 by norm_num] at hlift
  exact hlift

/-- **Headline `m`-Vertex Tree-Product Weakened-Gaussian Integral on Full `Ω_sf(sharpCutoff (1/4) β)` (`M₀(β) = 1 / β^(1/4), C_vert = 12`, `β ≥ 200⁴`):** -/
theorem prod_integral_incidentStar_logCutoff_decayM0_tree_le
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P)
    {m : ℕ} (link : Fin m → Fin 45) (deg : Fin m → ℕ) (hdeg : ∀ i : Fin m, 1 ≤ deg i)
    (μ : Fin m → Measure CellFluct) [∀ i, IsProbabilityMeasure (μ i)]
    {β : ℝ} (hβ : (200 : ℝ) ^ 4 ≤ β)
    (v : ∀ i : Fin m, Fin (deg i) → CellFluct)
    (hv : ∀ i : Fin m, ∀ j : Fin (deg i), ∀ l : Fin 45, linkNorm (v i j l) ≤ 1) :
    (∏ i : Fin m,
        ∫ a in cellSmallFieldDomain (sharpCutoff (1 / 4) β),
          |(1 / Real.sqrt β) ^ (deg i) *
            iteratedFDeriv ℝ (deg i) (incidentStarWeight S (link i) β) a (v i)| ∂(μ i)) ≤
      ∏ i : Fin m, (1 / β ^ (1 / 4 : ℝ)) * (12 : ℝ) ^ (deg i) * (Nat.factorial (deg i) : ℝ) := by
  apply Finset.prod_le_prod
  · intro i _
    exact setIntegral_nonneg
      (BlockSpinWilsonGaussianTreeIntegralBridge.measurableSet_cellSmallFieldDomain (sharpCutoff (1 / 4) β))
      (fun _ _ => abs_nonneg _)
  · intro i _
    exact (integral_abs_continuous_le_of_prob (μ i)
      (BlockSpinWilsonGaussianTreeIntegralBridge.measurableSet_cellSmallFieldDomain (sharpCutoff (1 / 4) β))
      (continuous_rescaled_iteratedFDeriv (contDiff_incidentStarWeight S (link i) β) β (deg i) (v i))
      (by positivity)
      (fun _ ha => abs_iteratedFDeriv_incidentStar_logCutoff_decayM0 S (link i) hβ ha (hdeg i) (hv i))).2

/-- **Rescaled `C_vert = 1 / 2` Corollary on Full `Ω_sf(sharpCutoff (1/4) β)` (`M₀(β) = 1 / β^(1/4), C_vert = 1 / 2`, `β ≥ 200⁴`):**
    Under `‖v i j l‖ ≤ 1 / 24`, matches `BKARTreeIntegralModel` with `M₀(β) = 1 / β^(1/4) → 0` and `C_vert = 1 / 2`! -/
theorem prod_integral_incidentStar_logCutoff_halfCvert_tree_le
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P)
    {m : ℕ} (link : Fin m → Fin 45) (deg : Fin m → ℕ) (hdeg : ∀ i : Fin m, 1 ≤ deg i)
    (μ : Fin m → Measure CellFluct) [∀ i, IsProbabilityMeasure (μ i)]
    {β : ℝ} (hβ : (200 : ℝ) ^ 4 ≤ β)
    (v : ∀ i : Fin m, Fin (deg i) → CellFluct)
    (hv : ∀ i : Fin m, ∀ j : Fin (deg i), ∀ l : Fin 45, linkNorm (v i j l) ≤ 1 / 24) :
    (∏ i : Fin m,
        ∫ a in cellSmallFieldDomain (sharpCutoff (1 / 4) β),
          |(1 / Real.sqrt β) ^ (deg i) *
            iteratedFDeriv ℝ (deg i) (incidentStarWeight S (link i) β) a (v i)| ∂(μ i)) ≤
      ∏ i : Fin m, (1 / β ^ (1 / 4 : ℝ)) * (1 / 2 : ℝ) ^ (deg i) * (Nat.factorial (deg i) : ℝ) := by
  apply Finset.prod_le_prod
  · intro i _
    exact setIntegral_nonneg
      (BlockSpinWilsonGaussianTreeIntegralBridge.measurableSet_cellSmallFieldDomain (sharpCutoff (1 / 4) β))
      (fun _ _ => abs_nonneg _)
  · intro i _
    refine (integral_abs_continuous_le_of_prob (μ i)
      (BlockSpinWilsonGaussianTreeIntegralBridge.measurableSet_cellSmallFieldDomain (sharpCutoff (1 / 4) β))
      (continuous_rescaled_iteratedFDeriv (contDiff_incidentStarWeight S (link i) β) β (deg i) (v i))
      (by positivity)
      (fun a ha => ?_)).2
    let u : Fin (deg i) → CellFluct := fun j => (24 : ℝ) • v i j
    have hu : ∀ j : Fin (deg i), ∀ l : Fin 45, linkNorm (u j l) ≤ 1 := fun j l => by
      dsimp only [u]
      have hpi : ((24 : ℝ) • v i j) l = (24 : ℝ) • v i j l := rfl
      rw [hpi, linkNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      linarith [hv i j l]
    have hbase := abs_iteratedFDeriv_incidentStar_logCutoff_decayM0 S (link i) hβ ha (hdeg i) hu
    have hhom : iteratedFDeriv ℝ (deg i) (incidentStarWeight S (link i) β) a u =
        (24 : ℝ) ^ (deg i) * iteratedFDeriv ℝ (deg i) (incidentStarWeight S (link i) β) a (v i) := by
      dsimp only [u]
      rw [(iteratedFDeriv ℝ (deg i) (incidentStarWeight S (link i) β) a).map_smul_univ (fun _ => (24 : ℝ)) (v i)]
      simp [Finset.prod_const]
    rw [hhom] at hbase
    have hpos24 : (0 : ℝ) < (24 : ℝ) ^ (deg i) := by positivity
    have hrew : (1 / Real.sqrt β) ^ (deg i) * ((24 : ℝ) ^ (deg i) *
          iteratedFDeriv ℝ (deg i) (incidentStarWeight S (link i) β) a (v i)) =
        (24 : ℝ) ^ (deg i) * ((1 / Real.sqrt β) ^ (deg i) *
          iteratedFDeriv ℝ (deg i) (incidentStarWeight S (link i) β) a (v i)) := by ring
    rw [hrew, abs_mul, abs_of_pos hpos24] at hbase
    have hdiv := (le_div_iff₀' hpos24).mpr hbase
    refine le_trans hdiv ?_
    have heq : (1 / β ^ (1 / 4 : ℝ)) * (12 : ℝ) ^ (deg i) * (Nat.factorial (deg i) : ℝ) / (24 : ℝ) ^ (deg i) =
        (1 / β ^ (1 / 4 : ℝ)) * (1 / 2 : ℝ) ^ (deg i) * (Nat.factorial (deg i) : ℝ) := by
      rw [show (1 / 2 : ℝ) ^ (deg i) = (12 : ℝ) ^ (deg i) / (24 : ℝ) ^ (deg i) by rw [← div_pow]; norm_num]
      ring
    rw [heq]

end MathIR.YM.BlockSpinWilsonLogCutoffCubicM0Bridge
