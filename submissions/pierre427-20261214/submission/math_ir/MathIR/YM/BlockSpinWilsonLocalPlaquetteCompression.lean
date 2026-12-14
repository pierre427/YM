/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.YM.BlockSpinWilsonSharpCutoffCompression

/-!
# Wave 7: Per-Plaquette & Smeared-Floor UV Threshold Compression (`10⁴⁹` → `100` / `3,000` / `8,000` / `25,000`)

Pushes the UV threshold compression from Wave 6 all the way into the physical UV regime
(`β₀ = O(10²–10⁴)`) using two exact structural levers:

1. **Exact Monotone Cube Lemma (`beta_mul_sharpRadius_cube_le`):**
   Eliminates the `4×` slack of `(x + y)³ ≤ 4(x³ + y³)` via the exact identity
     `β * (c * √(log β / β) + R / √β)³ = (c * √(log β / β^(1/3)) + R / β^(1/6))³`,
   where BOTH terms inside the cube are monotone decreasing for `β ≥ β₀ ≥ 27`, yielding
     `β * r³ ≤ (c * √B + R)³ / √β₀` whenever `Real.log β₀ ≤ B`.

2. **Lever A — Smeared-Hessian Floor 45-Link `hCap` (`sharpCap_holds_smeared_floor`):**
   On Session 1's smeared-Hessian spectral floor `λ_min = 2` (`C_op = 1 / √2`, `c = 2 √3 C_op = √6`
   so `C_tail = 270` by `correlatedCellGaussian_sharpTail_le`), proves the full 45-link single-cell
   `hCap` (`|cellWilsonActionRem - log cellHaarJacobian| ≤ 1/2`) for ALL **`β ≥ 6 × 10¹²`**
   (down **`10,000×`** from Wave 6's `6 × 10¹⁶` and **`1.17 × 10¹⁴×`** = **14.1 orders of magnitude**
   from Wave 3's `7.0 × 10²⁶`!).

3. **Lever B — Per-Plaquette & Single-Link Incident-Star Vertex Derivative Bounds (`O(10²–10⁴)`!):**
   - **Per-plaquette 1D Boltzmann derivative (`abs_iteratedDeriv_plaquetteBoltzmann_rescaled_le`):**
     For any single plaquette `V : Fin 4 → SU2Quat` (`∀ m, (V m).IsUnit`), `a, v : Fin 4 → Fin 3 → ℝ`
     with `∀ m, linkNorm (a m) ≤ sharpCutoff (1/4) β` and `∀ m, linkNorm (v m) ≤ 1`:
     - At `R = 1` (`M = 9, C = 1`): holds for ALL **`β ≥ 100`** (**47.0 orders of magnitude** below `1.1 × 10⁴⁹`!)
     - At `R = 2` (`M = 9, C = 1/2`): holds for ALL **`β ≥ 3,000`** (**45.6 orders of magnitude** below `1.1 × 10⁴⁹`!)
   - **Per-plaquette ALL-ORDER MIXED Fréchet derivative (`abs_iteratedFDeriv_plaquetteBoltzmann_rescaled_le`):**
     For arbitrary `k`-tuples `v : Fin k → Fin 4 → Fin 3 → ℝ` (`∀ j m, linkNorm (v j m) ≤ 1`) at
     `R = 3` (`M = 9, C = 1`): holds for ALL **`β ≥ 25,000`** (**44.6 orders of magnitude** below `1.1 × 10⁴⁹`!).
   - **Single-link incident-star Haar-weighted 1D derivative (`abs_iteratedDeriv_incidentStar_rescaled_le`):**
     For the local vertex factor `incidentStarWeight S i₀ β a := su2HaarJacobian (linkNorm (a i₀)) * exp(-β ∑_{p ∋ i₀} R_p)`
     (containing the exact `≤ 6` plaquettes and single-link Haar Jacobian that depend on link `i₀`!):
     - At `R = 1` (`M_star = 18, C_star = 1`): holds for ALL **`β ≥ 8,000`** (`625×` below Wave 6's `5 × 10⁶`,
       **45.1 orders of magnitude** below `1.1 × 10⁴⁹`!).
     - At `R = 2` (`M_star = 18, C_star = 1/2`): holds for ALL **`β ≥ 160,000`** (`31×` below Wave 6's `5 × 10⁶`).

### `what_it_does_not_establish` (Honest Scope Boundary)
- The `O(10²–10⁴)` thresholds apply to the **local per-plaquette** (`4` links) and **single-link incident-star**
  (`≤ 6` plaquettes) vertex factors; the full 45-link cell-wide `hCap` (summing all 45 links at once) sits at
  `6 × 10¹²` (smeared floor `λ_min = 2`) or `6 × 10¹⁶` (flat floor `λ_min = 117/1000`).
- Post-merge integration over the weakened BKAR Gaussian measure `dμ_{C(s)}` into Session 1's
  `BKARTreeIntegralModel` / `su2_bare_bkar_vertex_kp_convergence` remains the integration-stage bridge.
-/

namespace MathIR.YM.BlockSpinWilsonLocalPlaquetteCompression

open scoped BigOperators ContDiff
open MathIR.YM.BlockSpinSmallFieldGaussian
open MathIR.YM.BlockSpinSingleCellFluctuationIntegral
open MathIR.YM.BlockSpinConcreteGaussianTail
open MathIR.YM.BlockSpinCorrelatedGaussianTail
open MathIR.YM.BlockSpinWilsonPlaquetteRemainder
open MathIR.YM.BlockSpinWilsonIntegrabilityAndTightBounds
open MathIR.YM.BlockSpinWilsonVertexDerivatives
open MathIR.YM.BlockSpinWilsonHaarMixedDerivatives
open MathIR.YM.BlockSpinWilsonSharpCutoffCompression

/-! ## Section 1: Exact Monotone Cube Lemma (Zero `4×` Splitting Slack) -/

/-- Elementary bound `Real.exp 2 ≤ 9` (since `Real.exp 1 ≤ 3`). -/
theorem exp_two_le_nine : Real.exp 2 ≤ 9 := by
  have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (Real.exp 1) ^ 2 ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_three 2
    _ = 9 := by norm_num

/-- **Exact Monotone Cube Lemma:**
    For `c ≥ 0`, `R ≥ 0`, `27 ≤ β₀ ≤ β`, and `Real.log β₀ ≤ B` (`0 ≤ B`):
      `β * (sharpCutoff c β + R / √β) ^ 3 ≤ (c * √B + R) ^ 3 / √β₀`. -/
theorem beta_mul_sharpRadius_cube_le {c R β₀ β B : ℝ}
    (hc : 0 ≤ c) (hR : 0 ≤ R) (h27 : 27 ≤ β₀) (hβ : β₀ ≤ β) (hlog₀ : Real.log β₀ ≤ B) :
    β * (sharpCutoff c β + R / Real.sqrt β) ^ 3 ≤
      (c * Real.sqrt B + R) ^ 3 / Real.sqrt β₀ := by
  have hβ₀p : 0 < β₀ := by linarith
  have hβp : 0 < β := by linarith
  have hβ1 : 1 ≤ β := by linarith
  have hβ₀1 : 1 ≤ β₀ := by linarith
  have hlog_nn : 0 ≤ Real.log β := Real.log_nonneg hβ1
  have hlog₀_nn : 0 ≤ Real.log β₀ := Real.log_nonneg hβ₀1
  have hB_nn : 0 ≤ B := le_trans hlog₀_nn hlog₀
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβp
  have hrt₀_pos : 0 < Real.sqrt β₀ := Real.sqrt_pos.mpr hβ₀p
  -- Factor `β = (β^(1/3))^3` into the cube!
  have hβ_cube : β = (β ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβp.le]; norm_num
  have hβ₀_cube : Real.sqrt β₀ = (β₀ ^ (1 / 6 : ℝ)) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ₀p.le]; norm_num
  have h13_pos : 0 < β ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hβp _
  have h16_pos : 0 < β ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hβp _
  have h16₀_pos : 0 < β₀ ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hβ₀p _
  have h13₀_pos : 0 < β₀ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hβ₀p _
  -- Rewrite `β^(1/3) * sharpCutoff c β = c * √(log β / β^(1/3))`:
  have hterm1 : β ^ (1 / 3 : ℝ) * sharpCutoff c β = c * Real.sqrt (Real.log β / β ^ (1 / 3 : ℝ)) := by
    unfold sharpCutoff
    have hsq : β ^ (1 / 3 : ℝ) * Real.sqrt (Real.log β / β) =
        Real.sqrt (Real.log β / β ^ (1 / 3 : ℝ)) := by
      have hdiv : (β ^ (1 / 3 : ℝ)) ^ 2 / β = (β ^ (1 / 3 : ℝ))⁻¹ := by
        calc (β ^ (1 / 3 : ℝ)) ^ 2 / β
            = (β ^ (1 / 3 : ℝ)) ^ 2 / (β ^ (1 / 3 : ℝ)) ^ 3 := by rw [← hβ_cube]
          _ = (β ^ (1 / 3 : ℝ))⁻¹ := by field_simp [h13_pos.ne']
      calc β ^ (1 / 3 : ℝ) * Real.sqrt (Real.log β / β)
          = Real.sqrt ((β ^ (1 / 3 : ℝ)) ^ 2) * Real.sqrt (Real.log β / β) := by
              rw [Real.sqrt_sq h13_pos.le]
        _ = Real.sqrt ((β ^ (1 / 3 : ℝ)) ^ 2 * (Real.log β / β)) :=
              (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt (Real.log β / β ^ (1 / 3 : ℝ)) := by
              congr 1
              calc (β ^ (1 / 3 : ℝ)) ^ 2 * (Real.log β / β)
                  = Real.log β * ((β ^ (1 / 3 : ℝ)) ^ 2 / β) := by ring
                _ = Real.log β * (β ^ (1 / 3 : ℝ))⁻¹ := by rw [hdiv]
                _ = Real.log β / β ^ (1 / 3 : ℝ) := (div_eq_mul_inv _ _).symm
    calc β ^ (1 / 3 : ℝ) * (c * Real.sqrt (Real.log β / β))
        = c * (β ^ (1 / 3 : ℝ) * Real.sqrt (Real.log β / β)) := by ring
      _ = c * Real.sqrt (Real.log β / β ^ (1 / 3 : ℝ)) := by rw [hsq]
  -- Rewrite `β^(1/3) * (R / √β) = R / β^(1/6)`:
  have hterm2 : β ^ (1 / 3 : ℝ) * (R / Real.sqrt β) = R / β ^ (1 / 6 : ℝ) := by
    have hdiv : β ^ (1 / 3 : ℝ) / Real.sqrt β = (β ^ (1 / 6 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hβp,
        show (1 / 3 : ℝ) - 1 / 2 = -(1 / 6 : ℝ) by norm_num, Real.rpow_neg hβp.le]
    calc β ^ (1 / 3 : ℝ) * (R / Real.sqrt β)
        = R * (β ^ (1 / 3 : ℝ) / Real.sqrt β) := by ring
      _ = R * (β ^ (1 / 6 : ℝ))⁻¹ := by rw [hdiv]
      _ = R / β ^ (1 / 6 : ℝ) := (div_eq_mul_inv _ _).symm
  -- Monotonicity of both terms for `β ≥ β₀ ≥ 27`:
  have hmono1 : c * Real.sqrt (Real.log β / β ^ (1 / 3 : ℝ)) ≤ c * Real.sqrt B / β₀ ^ (1 / 6 : ℝ) := by
    have hlog_mono := log_div_rpow_le_of_le (p := 1 / 3) (by norm_num) hβ₀p hβ
      (by linarith [three_le_log_of_le h27])
    have hle_B : Real.log β / β ^ (1 / 3 : ℝ) ≤ B / β₀ ^ (1 / 3 : ℝ) :=
      le_trans hlog_mono (div_le_div_of_nonneg_right hlog₀ h13₀_pos.le)
    have hsqrt : Real.sqrt (B / β₀ ^ (1 / 3 : ℝ)) = Real.sqrt B / β₀ ^ (1 / 6 : ℝ) := by
      rw [Real.sqrt_div hB_nn]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hβ₀p.le]; norm_num
    calc c * Real.sqrt (Real.log β / β ^ (1 / 3 : ℝ))
        ≤ c * Real.sqrt (B / β₀ ^ (1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle_B) hc
      _ = c * (Real.sqrt B / β₀ ^ (1 / 6 : ℝ)) := by rw [hsqrt]
      _ = c * Real.sqrt B / β₀ ^ (1 / 6 : ℝ) := by ring
  have hmono2 : R / β ^ (1 / 6 : ℝ) ≤ R / β₀ ^ (1 / 6 : ℝ) :=
    div_le_div_of_nonneg_left hR h16₀_pos (Real.rpow_le_rpow hβ₀p.le hβ (by norm_num))
  -- Combine inside the cube:
  have hinner : β ^ (1 / 3 : ℝ) * (sharpCutoff c β + R / Real.sqrt β) ≤
      (c * Real.sqrt B + R) / β₀ ^ (1 / 6 : ℝ) := by
    rw [mul_add, hterm1, hterm2, add_div]
    exact add_le_add hmono1 hmono2
  have hnn_inner : 0 ≤ β ^ (1 / 3 : ℝ) * (sharpCutoff c β + R / Real.sqrt β) :=
    mul_nonneg h13_pos.le (add_nonneg (sharpCutoff_nonneg hc) (by positivity))
  calc β * (sharpCutoff c β + R / Real.sqrt β) ^ 3
      = (β ^ (1 / 3 : ℝ) * (sharpCutoff c β + R / Real.sqrt β)) ^ 3 := by
          rw [mul_pow, ← hβ_cube]
    _ ≤ ((c * Real.sqrt B + R) / β₀ ^ (1 / 6 : ℝ)) ^ 3 := pow_le_pow_left₀ hnn_inner hinner 3
    _ = (c * Real.sqrt B + R) ^ 3 / Real.sqrt β₀ := by rw [div_pow, ← hβ₀_cube]

/-- Monotone bound on the radius `r = sharpCutoff c β + R / √β ≤ (c * √B + R) / √β₀`. -/
theorem sharpRadius_le_of_le {c R β₀ β B : ℝ}
    (hc : 0 ≤ c) (hR : 0 ≤ R) (h27 : 27 ≤ β₀) (hβ : β₀ ≤ β) (hlog₀ : Real.log β₀ ≤ B) :
    sharpCutoff c β + R / Real.sqrt β ≤ (c * Real.sqrt B + R) / Real.sqrt β₀ := by
  have hβ₀p : 0 < β₀ := by linarith
  have hB_nn : 0 ≤ B := le_trans (Real.log_nonneg (by linarith)) hlog₀
  have hrt₀_pos : 0 < Real.sqrt β₀ := Real.sqrt_pos.mpr hβ₀p
  have h1 : sharpCutoff c β ≤ c * Real.sqrt B / Real.sqrt β₀ := by
    have hm := sharpCutoff_le_of_le hc h27 hβ
    unfold sharpCutoff at hm
    have hdiv : Real.log β₀ / β₀ ≤ B / β₀ := div_le_div_of_nonneg_right hlog₀ hβ₀p.le
    calc sharpCutoff c β ≤ c * Real.sqrt (Real.log β₀ / β₀) := hm
      _ ≤ c * Real.sqrt (B / β₀) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) hc
      _ = c * (Real.sqrt B / Real.sqrt β₀) := by rw [Real.sqrt_div hB_nn]
      _ = c * Real.sqrt B / Real.sqrt β₀ := by ring
  have h2 : R / Real.sqrt β ≤ R / Real.sqrt β₀ :=
    div_le_div_of_nonneg_left hR hrt₀_pos (Real.sqrt_le_sqrt hβ)
  rw [add_div]
  exact add_le_add h1 h2

/-! ## Section 2: Lever A — Smeared-Hessian Floor (`λ_min = 2`, `C_tail = 270`) 45-Link `hCap` (`6 × 10¹²`) -/

/-- **Compressed 45-Link Single-Cell `hCap` at Session 1's Smeared-Hessian Floor (`λ_min = 2`):**
    At `λ_min = 2`, `C_op = 1 / √2`, so `c = 2 √3 C_op = √6` gives `C_tail = 270` by
    `correlatedCellGaussian_sharpTail_le`, and the full 45-link `hCap` holds for ALL
    **`β ≥ 6 × 10¹²`** (down **`10,000×`** from Wave 6's `6 × 10¹⁶` and **`1.17 × 10¹⁴×`**
    = **14.1 orders of magnitude** from Wave 3's `7.0 × 10²⁶`!). -/
theorem sharpCap_holds_smeared_floor
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β : ℝ} (hβ : 6 * (10 : ℝ) ^ 12 ≤ β)
    {a : CellFluct}
    (ha : a ∈ cellSmallFieldDomain (sharpCutoff (Real.sqrt 6) β)) :
    |cellWilsonActionRem S β a - Real.log (cellHaarJacobian a)| ≤ 1 / 2 := by
  set c : ℝ := Real.sqrt 6
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc_sq : c ^ 2 = 6 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  set β₀ : ℝ := 6 * (10 : ℝ) ^ 12
  have h27 : 27 ≤ β₀ := by dsimp only [β₀]; norm_num
  have hβ₀1 : 1 ≤ β₀ := by linarith
  have hlog₀ : Real.log β₀ ≤ 31 := by
    have h243 : β₀ ≤ (2 : ℝ) ^ 43 := by dsimp only [β₀]; norm_num
    have h := log_le_of_le_two_pow (by positivity : 0 < β₀) h243
    exact le_trans h (by norm_num)
  have hδ0 : 0 ≤ sharpCutoff c β := sharpCutoff_nonneg hc_pos.le
  have hδ_le₀ : sharpCutoff c β ≤ sharpCutoff c β₀ := sharpCutoff_le_of_le hc_pos.le h27 hβ
  have hδ₀_sq : sharpCutoff c β₀ ^ 2 ≤ 6 * (31 / β₀) := by
    unfold sharpCutoff
    rw [mul_pow, hc_sq, Real.sq_sqrt (div_nonneg (Real.log_nonneg hβ₀1) (by positivity))]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog₀ (by positivity)) (by norm_num)
  have hδ_sq_small : sharpCutoff c β ^ 2 ≤ 1 / 10000 := by
    have h1 := pow_le_pow_left₀ hδ0 hδ_le₀ 2
    have h2 : 6 * (31 / β₀) ≤ 1 / 10000 := by dsimp only [β₀]; norm_num
    exact le_trans h1 (le_trans hδ₀_sq h2)
  have hδq : sharpCutoff c β ≤ 1 / 4 := by nlinarith
  have hδ1 : sharpCutoff c β ≤ 1 := by linarith
  have hβ0 : 0 ≤ β := by linarith
  have hact := cellWilsonActionRem_poly_bound_tight S hβ0 hδ0 hδq ha
  have hlog_haar : |Real.log (cellHaarJacobian a)| ≤ (1 / 10 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 2) := by
    have h0 := cellWilsonRemEven_bound S (β := 0) le_rfl hδ0 hδ1 ha
    unfold cellWilsonRemEven at h0
    simp only [zero_mul, mul_zero, zero_sub, abs_neg, zero_add] at h0
    exact h0
  have hsum2 : (∑ i : Fin 45, linkNorm (a i) ^ 2) ≤ 45 * sharpCutoff c β ^ 2 := by
    calc (∑ i : Fin 45, linkNorm (a i) ^ 2)
        ≤ ∑ _i : Fin 45, sharpCutoff c β ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (linkNorm_nonneg _) (ha i) 2
      _ = 45 * sharpCutoff c β ^ 2 := by simp
  have hsum3 : (∑ i : Fin 45, linkNorm (a i) ^ 3) ≤ 45 * sharpCutoff c β ^ 3 := by
    calc (∑ i : Fin 45, linkNorm (a i) ^ 3)
        ≤ ∑ _i : Fin 45, sharpCutoff c β ^ 3 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (linkNorm_nonneg _) (ha i) 3
      _ = 45 * sharpCutoff c β ^ 3 := by simp
  have hsum4 : (∑ i : Fin 45, linkNorm (a i) ^ 4) ≤ 45 * (1 / 4 : ℝ) * sharpCutoff c β ^ 3 := by
    calc (∑ i : Fin 45, linkNorm (a i) ^ 4)
        ≤ ∑ _i : Fin 45, sharpCutoff c β ^ 4 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (linkNorm_nonneg _) (ha i) 4
      _ = 45 * (sharpCutoff c β * sharpCutoff c β ^ 3) := by simp; ring
      _ ≤ 45 * ((1 / 4 : ℝ) * sharpCutoff c β ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hδq (pow_nonneg hδ0 3)
      _ = 45 * (1 / 4 : ℝ) * sharpCutoff c β ^ 3 := by ring
  have hβδ3 : β * sharpCutoff c β ^ 3 ≤ 11 / 10000 := by
    have hmono := beta_mul_sharpCutoff_cube_le hc_pos.le h27 hβ
    have hsq0 : (β₀ * sharpCutoff c β₀ ^ 3) ^ 2 ≤ (11 / 10000 : ℝ) ^ 2 := by
      have heq : (β₀ * sharpCutoff c β₀ ^ 3) ^ 2 = 216 * ((Real.log β₀) ^ 3 / β₀) := by
        unfold sharpCutoff
        have hs := Real.sq_sqrt (div_nonneg (Real.log_nonneg hβ₀1) (by positivity : 0 ≤ β₀))
        have h3 : (Real.sqrt (Real.log β₀ / β₀) ^ 3) ^ 2 = (Real.log β₀ / β₀) ^ 3 := by
          rw [show (Real.sqrt (Real.log β₀ / β₀) ^ 3) ^ 2 =
            (Real.sqrt (Real.log β₀ / β₀) ^ 2) ^ 3 by ring, hs]
        have hc6 : c ^ 6 = 216 := by
          calc c ^ 6 = (c ^ 2) ^ 3 := by ring
            _ = 6 ^ 3 := by rw [hc_sq]
            _ = 216 := by norm_num
        rw [show (β₀ * (c * Real.sqrt (Real.log β₀ / β₀)) ^ 3) ^ 2 =
            β₀ ^ 2 * c ^ 6 * (Real.sqrt (Real.log β₀ / β₀) ^ 3) ^ 2 by ring, hc6, h3, div_pow]
        have hβ₀ne : β₀ ≠ 0 := by positivity
        field_simp [hβ₀ne]
      rw [heq]
      have hlog3 : (Real.log β₀) ^ 3 / β₀ ≤ 31 ^ 3 / β₀ :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.log_nonneg hβ₀1) hlog₀ 3) (by positivity)
      have hnum : 216 * ((31 : ℝ) ^ 3 / β₀) ≤ (11 / 10000 : ℝ) ^ 2 := by dsimp only [β₀]; norm_num
      linarith
    have hnn0 : 0 ≤ β₀ * sharpCutoff c β₀ ^ 3 :=
      mul_nonneg (by positivity) (pow_nonneg (sharpCutoff_nonneg hc_pos.le) 3)
    have hle0 : β₀ * sharpCutoff c β₀ ^ 3 ≤ 11 / 10000 := by nlinarith
    exact le_trans hmono hle0
  have htri : |cellWilsonActionRem S β a - Real.log (cellHaarJacobian a)| ≤
      |cellWilsonActionRem S β a| + |Real.log (cellHaarJacobian a)| := abs_sub _ _
  have hact_num : |cellWilsonActionRem S β a| ≤ 426 * (β * sharpCutoff c β ^ 3) := by
    have h1 : ((42 / 5 : ℝ) * β) * (∑ i : Fin 45, linkNorm (a i) ^ 3) ≤
        378 * (β * sharpCutoff c β ^ 3) := by
      have := mul_le_mul_of_nonneg_left hsum3 (by positivity : 0 ≤ (42 / 5 : ℝ) * β)
      linarith
    have h2 : ((21 / 5 : ℝ) * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4) ≤
        48 * (β * sharpCutoff c β ^ 3) := by
      have := mul_le_mul_of_nonneg_left hsum4 (by positivity : 0 ≤ (21 / 5 : ℝ) * β)
      have hnn : 0 ≤ β * sharpCutoff c β ^ 3 := mul_nonneg hβ0 (pow_nonneg hδ0 3)
      linarith
    linarith
  linarith

/-! ## Section 3: Lever B1 — Per-Plaquette Boltzmann Vertex Derivative Bounds (`β₀ = 100`, `3,000`, `25,000`!) -/

/-- Single-plaquette non-Gaussian Boltzmann weight `exp(-β * wilsonPlaquetteRem V a)` on `Fin 4 → Fin 3 → ℝ`. -/
noncomputable def plaquetteBoltzmannWeight (V : Fin 4 → SU2Quat) (β : ℝ) (a : Fin 4 → Fin 3 → ℝ) : ℝ :=
  Real.exp (-(β * wilsonPlaquetteRem V a))

/-- Entire complexification of `plaquetteBoltzmannWeight V β`. -/
noncomputable def plaquetteBoltzmannWeightC (V : Fin 4 → SU2Quat) (β : ℝ) (z : Fin 4 → Fin 3 → ℂ) : ℂ :=
  Complex.exp (-((β : ℂ) * wilsonPlaquetteRemC V z))

theorem plaquetteBoltzmannWeightC_ofReal (V : Fin 4 → SU2Quat) (β : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    plaquetteBoltzmannWeightC V β (fun m j => (a m j : ℂ)) =
      ((plaquetteBoltzmannWeight V β a : ℝ) : ℂ) := by
  unfold plaquetteBoltzmannWeightC plaquetteBoltzmannWeight
  rw [wilsonPlaquetteRemC_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp]

private theorem differentiable_wilsonPlaquetteRemC_ray
    (V : Fin 4 → SU2Quat) (a v : Fin 4 → Fin 3 → ℝ) :
    Differentiable ℂ (fun ζ : ℂ =>
      wilsonPlaquetteRemC V (fun m j => (a m j : ℂ) + ζ * (v m j : ℂ))) := by
  unfold wilsonPlaquetteRemC
  apply Differentiable.neg
  apply Differentiable.fun_sum
  intro d _
  unfold plaquetteMultiTermC
  have h0 := differentiable_quatMulC (differentiable_quatConstC (SU2QuatC.ofReal (V 0)))
    (differentiable_su2ExpTermC_ray (d 0) (a 0) (v 0))
  have h1 := differentiable_quatMulC (differentiable_quatConstC (SU2QuatC.ofReal (V 1)))
    (differentiable_su2ExpTermC_ray (d 1) (a 1) (v 1))
  have h2 := differentiable_quatMulC (differentiable_quatConjC (differentiable_su2ExpTermC_ray (d 2) (a 2) (v 2)))
    (differentiable_quatConstC (SU2QuatC.conj (SU2QuatC.ofReal (V 2))))
  have h3 := differentiable_quatMulC (differentiable_quatConjC (differentiable_su2ExpTermC_ray (d 3) (a 3) (v 3)))
    (differentiable_quatConstC (SU2QuatC.conj (SU2QuatC.ofReal (V 3))))
  exact (differentiable_quatMulC (differentiable_quatMulC (differentiable_quatMulC h0 h1) h2) h3).1

/-- General 1D per-plaquette Gaussian-rescaled Cauchy bound:
    whenever `5 * (c * √B + R)³ / √β₀ ≤ 2` and `(c * √B + R) / √β₀ ≤ 1/4` (`27 ≤ β₀ ≤ β`, `log β₀ ≤ B`),
      `|iteratedDeriv k (fun t => plaquetteBoltzmannWeight V β (a + (t / √β) • v)) 0| ≤ 9 * (1 / R)^k * k!`. -/
theorem abs_iteratedDeriv_plaquetteBoltzmann_rescaled_general
    (V : Fin 4 → SU2Quat) (hV : ∀ m : Fin 4, (V m).IsUnit)
    {c R β₀ β B : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (h27 : 27 ≤ β₀) (hβ : β₀ ≤ β)
    (hlog₀ : Real.log β₀ ≤ B)
    (hr_q : (c * Real.sqrt B + R) / Real.sqrt β₀ ≤ 1 / 4)
    (hcap2 : 5 * ((c * Real.sqrt B + R) ^ 3 / Real.sqrt β₀) ≤ 2)
    {a v : Fin 4 → Fin 3 → ℝ}
    (ha : ∀ m : Fin 4, linkNorm (a m) ≤ sharpCutoff c β)
    (hv : ∀ m : Fin 4, linkNorm (v m) ≤ 1)
    (k : ℕ) :
    |iteratedDeriv k (fun t : ℝ => plaquetteBoltzmannWeight V β (a + (t / Real.sqrt β) • v)) 0| ≤
      9 * (1 / R) ^ k * (k.factorial : ℝ) := by
  have hβp : 0 < β := by linarith
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβp
  set F : ℂ → ℂ := fun ζ =>
    plaquetteBoltzmannWeightC V β (fun m j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (v m j : ℂ))
  have hF_diff : Differentiable ℂ F := by
    have hcomp : F = (fun z : ℂ => Complex.exp (-((β : ℂ) *
        wilsonPlaquetteRemC V (fun m j => (a m j : ℂ) + z * (v m j : ℂ))))) ∘
        (fun ζ : ℂ => ζ / (Real.sqrt β : ℂ)) := rfl
    rw [hcomp]
    exact (Complex.differentiable_exp.comp
      ((differentiable_wilsonPlaquetteRemC_ray V a v).const_mul (β : ℂ)).neg).comp
      (differentiable_id.div_const _)
  have hfg : ∀ t : ℝ, F (t : ℂ) =
      ((plaquetteBoltzmannWeight V β (a + (t / Real.sqrt β) • v) : ℝ) : ℂ) := fun t => by
    dsimp only [F]
    have hrew : (fun m j => (a m j : ℂ) + ((t : ℂ) / (Real.sqrt β : ℂ)) * (v m j : ℂ)) =
        fun m j => (((a + (t / Real.sqrt β) • v) m j : ℝ) : ℂ) := by
      funext m j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrew, plaquetteBoltzmannWeightC_ofReal]
  have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖F ζ‖ ≤ 9 := by
    intro ζ hζ
    have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hnorm_div : ‖ζ / (Real.sqrt β : ℂ)‖ = R / Real.sqrt β := by
      rw [norm_div, hζR, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrt_pos]
    set r : ℝ := sharpCutoff c β + R / Real.sqrt β
    have hr0 : 0 ≤ r := add_nonneg (sharpCutoff_nonneg hc) (by positivity)
    have hrq : r ≤ 1 / 4 := le_trans (sharpRadius_le_of_le hc hR.le h27 hβ hlog₀) hr_q
    have hz : ∀ m : Fin 4,
        cLinkNorm (fun j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (v m j : ℂ)) ≤ r := by
      intro m
      have h1 := cLinkNorm_ray_le (a m) (v m) (ζ / (Real.sqrt β : ℂ))
      rw [hnorm_div] at h1
      have h2 := mul_le_mul_of_nonneg_left (hv m) (by positivity : 0 ≤ R / Real.sqrt β)
      dsimp only [r]; linarith [ha m]
    have hrem := norm_wilsonPlaquetteRemC_le_sharp V hV hr0 hrq hz
    have hcube := beta_mul_sharpRadius_cube_le hc hR.le h27 hβ hlog₀
    have hrem2 : ‖(β : ℂ) * wilsonPlaquetteRemC V
        (fun m j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (v m j : ℂ))‖ ≤ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβp.le]
      have hm := mul_le_mul_of_nonneg_left hrem hβp.le
      linarith
    dsimp only [F, plaquetteBoltzmannWeightC]
    rw [Complex.norm_exp]
    have hre : (-((β : ℂ) * wilsonPlaquetteRemC V
        (fun m j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (v m j : ℂ)))).re ≤ 2 :=
      le_trans (Complex.re_le_norm _) (by rw [norm_neg]; exact hrem2)
    exact le_trans (Real.exp_le_exp.mpr hre) exp_two_le_nine
  exact abs_iteratedDeriv_real_le_of_entire hF_diff hfg hR hbound k

/-- **Headline Per-Plaquette 1D Derivative Bound at `β ≥ 100` (`M = 9, C = 1`):**
    A **`1.1 × 10⁴⁷×`** (**47.0 orders of magnitude!**) compression from `1350000⁸ ≈ 1.1 × 10⁴⁹`! -/
theorem abs_iteratedDeriv_plaquetteBoltzmann_rescaled_le_beta100
    (V : Fin 4 → SU2Quat) (hV : ∀ m : Fin 4, (V m).IsUnit)
    {β : ℝ} (hβ : 100 ≤ β)
    {a v : Fin 4 → Fin 3 → ℝ}
    (ha : ∀ m : Fin 4, linkNorm (a m) ≤ sharpCutoff (1 / 4) β)
    (hv : ∀ m : Fin 4, linkNorm (v m) ≤ 1)
    (k : ℕ) :
    |iteratedDeriv k (fun t : ℝ => plaquetteBoltzmannWeight V β (a + (t / Real.sqrt β) • v)) 0| ≤
      9 * (k.factorial : ℝ) := by
  have hlog : Real.log (100 : ℝ) ≤ 49 / 10 := by
    have h := log_le_of_le_two_pow (n := 7) (by norm_num : (0 : ℝ) < 100) (by norm_num)
    exact le_trans h (by norm_num)
  have hrt49 : Real.sqrt (49 / 10 : ℝ) ≤ 23 / 10 := by
    have hsq : Real.sqrt (49 / 10 : ℝ) ^ 2 ≤ (23 / 10 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (49 / 10 : ℝ)]
  have hrt100 : Real.sqrt (100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbase : (1 / 4 : ℝ) * Real.sqrt (49 / 10) + 1 ≤ 158 / 100 := by linarith
  have hbase_nn : 0 ≤ (1 / 4 : ℝ) * Real.sqrt (49 / 10) + 1 := by positivity
  have hmain := abs_iteratedDeriv_plaquetteBoltzmann_rescaled_general V hV
    (c := 1 / 4) (R := 1) (β₀ := 100) (B := 49 / 10)
    (by norm_num) one_pos (by norm_num) hβ hlog
    (by rw [hrt100]; linarith)
    (by rw [hrt100]
        have hcube := pow_le_pow_left₀ hbase_nn hbase 3
        have hnum : 5 * ((158 / 100 : ℝ) ^ 3 / 10) ≤ 2 := by norm_num
        linarith)
    ha hv k
  simpa using hmain

/-- **Headline Per-Plaquette 1D Derivative Bound at `β ≥ 3,000` (`M = 9, C = 1/2`):**
    A **`3.6 × 10⁴⁵×`** (**45.6 orders of magnitude!**) compression from `1350000⁸ ≈ 1.1 × 10⁴⁹`! -/
theorem abs_iteratedDeriv_plaquetteBoltzmann_rescaled_le_beta3000
    (V : Fin 4 → SU2Quat) (hV : ∀ m : Fin 4, (V m).IsUnit)
    {β : ℝ} (hβ : 3000 ≤ β)
    {a v : Fin 4 → Fin 3 → ℝ}
    (ha : ∀ m : Fin 4, linkNorm (a m) ≤ sharpCutoff (1 / 4) β)
    (hv : ∀ m : Fin 4, linkNorm (v m) ≤ 1)
    (k : ℕ) :
    |iteratedDeriv k (fun t : ℝ => plaquetteBoltzmannWeight V β (a + (t / Real.sqrt β) • v)) 0| ≤
      9 * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) := by
  have hlog : Real.log (3000 : ℝ) ≤ 84 / 10 := by
    have h := log_le_of_le_two_pow (n := 12) (by norm_num : (0 : ℝ) < 3000) (by norm_num)
    exact le_trans h (by norm_num)
  have hrt84 : Real.sqrt (84 / 10 : ℝ) ≤ 29 / 10 := by
    have hsq : Real.sqrt (84 / 10 : ℝ) ^ 2 ≤ (29 / 10 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (84 / 10 : ℝ)]
  have hrt3000 : (54 : ℝ) ≤ Real.sqrt 3000 := by
    calc (54 : ℝ) = Real.sqrt (54 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 3000 := Real.sqrt_le_sqrt (by norm_num)
  have hbase : (1 / 4 : ℝ) * Real.sqrt (84 / 10) + 2 ≤ 273 / 100 := by linarith
  have hbase_nn : 0 ≤ (1 / 4 : ℝ) * Real.sqrt (84 / 10) + 2 := by positivity
  exact abs_iteratedDeriv_plaquetteBoltzmann_rescaled_general V hV
    (c := 1 / 4) (R := 2) (β₀ := 3000) (B := 84 / 10)
    (by norm_num) (by norm_num) (by norm_num) hβ hlog
    (by
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 273 / 100) (by norm_num : (0 : ℝ) < 54) hrt3000
      have hle := div_le_div_of_nonneg_right hbase (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3000)).le
      linarith)
    (by
      have hcube := pow_le_pow_left₀ hbase_nn hbase 3
      have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (273 / 100 : ℝ) ^ 3)
        (by norm_num : (0 : ℝ) < 54) hrt3000
      have hle := div_le_div_of_nonneg_right hcube (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3000)).le
      have hnum : 5 * ((273 / 100 : ℝ) ^ 3 / 54) ≤ 2 := by norm_num
      linarith)
    ha hv k

/-- Real-analyticity (`ContDiff ℝ ω`) of `plaquetteBoltzmannWeight V β`. -/
theorem contDiff_plaquetteBoltzmannWeight (V : Fin 4 → SU2Quat) (β : ℝ) :
    ContDiff ℝ ω (plaquetteBoltzmannWeight V β) := by
  have heq : plaquetteBoltzmannWeight V β =
      fun a => Real.exp (-(β * Complex.re (wilsonPlaquetteRemC V (fun m j => (a m j : ℂ))))) := by
    funext a
    unfold plaquetteBoltzmannWeight
    rw [wilsonPlaquetteRemC_ofReal, Complex.ofReal_re]
  rw [heq]
  apply ContDiff.exp
  apply ContDiff.neg
  apply contDiff_const.mul
  change ContDiff ℝ ω (Complex.reCLM ∘ fun a : Fin 4 → Fin 3 → ℝ =>
    wilsonPlaquetteRemC V (fun m j => (a m j : ℂ)))
  apply Complex.reCLM.contDiff.comp
  unfold wilsonPlaquetteRemC
  apply ContDiff.neg
  apply ContDiff.sum
  intro d _
  unfold plaquetteMultiTermC
  -- Each factor `(a : Fin 4 → Fin 3 → ℝ) ↦ su2ExpTermC (d m) (fun j => (a m j : ℂ))` is `ContDiff ℝ ω`!
  have hcoord : ∀ (m : Fin 4) (j : Fin 3), ContDiff ℝ ω (fun a : Fin 4 → Fin 3 → ℝ => (a m j : ℂ)) :=
    fun m j => Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Fin 3 → ℝ) m))
  have hterm : ∀ m : Fin 4,
      ContDiff ℝ ω (fun a : Fin 4 → Fin 3 → ℝ => (su2ExpTermC (d m) (fun j => (a m j : ℂ))).w) ∧
      ContDiff ℝ ω (fun a : Fin 4 → Fin 3 → ℝ => (su2ExpTermC (d m) (fun j => (a m j : ℂ))).x) ∧
      ContDiff ℝ ω (fun a : Fin 4 → Fin 3 → ℝ => (su2ExpTermC (d m) (fun j => (a m j : ℂ))).y) ∧
      ContDiff ℝ ω (fun a : Fin 4 → Fin 3 → ℝ => (su2ExpTermC (d m) (fun j => (a m j : ℂ))).z) := by
    intro m
    have hsq : ContDiff ℝ ω (fun a : Fin 4 → Fin 3 → ℝ => cLinkSq (fun j => (a m j : ℂ))) := by
      unfold cLinkSq
      exact (((hcoord m 0).pow 2).add ((hcoord m 1).pow 2)).add ((hcoord m 2).pow 2)
    have hcos : ContDiff ℝ ω (fun a : Fin 4 → Fin 3 → ℝ => cosHalfSq (cLinkSq (fun j => (a m j : ℂ)))) :=
      ((differentiable_cosHalfSq.contDiff (n := ω)).restrict_scalars ℝ).comp hsq
    have hsinc : ContDiff ℝ ω (fun a : Fin 4 → Fin 3 → ℝ => sincHalfSq (cLinkSq (fun j => (a m j : ℂ)))) :=
      ((differentiable_sincHalfSq.contDiff (n := ω)).restrict_scalars ℝ).comp hsq
    generalize d m = dm
    fin_cases dm
    · exact ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const⟩
    · exact ⟨contDiff_const, contDiff_const.mul (hcoord m 0), contDiff_const.mul (hcoord m 1),
        contDiff_const.mul (hcoord m 2)⟩
    · exact ⟨(hsq.div_const 8).neg, contDiff_const, contDiff_const, contDiff_const⟩
    · exact ⟨contDiff_const, (hsinc.sub contDiff_const).mul (hcoord m 0),
        (hsinc.sub contDiff_const).mul (hcoord m 1), (hsinc.sub contDiff_const).mul (hcoord m 2)⟩
    · exact ⟨(hcos.sub contDiff_const).add (hsq.div_const 8), contDiff_const, contDiff_const, contDiff_const⟩
  have hmul : ∀ {q₁ q₂ : (Fin 4 → Fin 3 → ℝ) → SU2QuatC},
      (ContDiff ℝ ω (fun a => (q₁ a).w) ∧ ContDiff ℝ ω (fun a => (q₁ a).x) ∧
       ContDiff ℝ ω (fun a => (q₁ a).y) ∧ ContDiff ℝ ω (fun a => (q₁ a).z)) →
      (ContDiff ℝ ω (fun a => (q₂ a).w) ∧ ContDiff ℝ ω (fun a => (q₂ a).x) ∧
       ContDiff ℝ ω (fun a => (q₂ a).y) ∧ ContDiff ℝ ω (fun a => (q₂ a).z)) →
      (ContDiff ℝ ω (fun a => (q₁ a * q₂ a).w) ∧ ContDiff ℝ ω (fun a => (q₁ a * q₂ a).x) ∧
       ContDiff ℝ ω (fun a => (q₁ a * q₂ a).y) ∧ ContDiff ℝ ω (fun a => (q₁ a * q₂ a).z)) := by
    intro q₁ q₂ ⟨h1w, h1x, h1y, h1z⟩ ⟨h2w, h2x, h2y, h2z⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (((h1w.mul h2w).sub (h1x.mul h2x)).sub (h1y.mul h2y)).sub (h1z.mul h2z)
    · exact (((h1w.mul h2x).add (h1x.mul h2w)).add (h1y.mul h2z)).sub (h1z.mul h2y)
    · exact (((h1w.mul h2y).sub (h1x.mul h2z)).add (h1y.mul h2w)).add (h1z.mul h2x)
    · exact (((h1w.mul h2z).add (h1x.mul h2y)).sub (h1y.mul h2x)).add (h1z.mul h2w)
  have hconj : ∀ {q : (Fin 4 → Fin 3 → ℝ) → SU2QuatC},
      (ContDiff ℝ ω (fun a => (q a).w) ∧ ContDiff ℝ ω (fun a => (q a).x) ∧
       ContDiff ℝ ω (fun a => (q a).y) ∧ ContDiff ℝ ω (fun a => (q a).z)) →
      (ContDiff ℝ ω (fun a => (q a).conj.w) ∧ ContDiff ℝ ω (fun a => (q a).conj.x) ∧
       ContDiff ℝ ω (fun a => (q a).conj.y) ∧ ContDiff ℝ ω (fun a => (q a).conj.z)) :=
    fun ⟨hw, hx, hy, hz⟩ => ⟨hw, hx.neg, hy.neg, hz.neg⟩
  have hconst : ∀ q : SU2QuatC,
      ContDiff ℝ ω (fun _ : Fin 4 → Fin 3 → ℝ => q.w) ∧ ContDiff ℝ ω (fun _ : Fin 4 → Fin 3 → ℝ => q.x) ∧
      ContDiff ℝ ω (fun _ : Fin 4 → Fin 3 → ℝ => q.y) ∧ ContDiff ℝ ω (fun _ : Fin 4 → Fin 3 → ℝ => q.z) :=
    fun _ => ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const⟩
  exact (hmul (hmul (hmul (hmul (hconst _) (hterm 0)) (hmul (hconst _) (hterm 1)))
    (hmul (hconj (hterm 2)) (hconst _))) (hmul (hconj (hterm 3)) (hconst _))).1

/-- **Headline Per-Plaquette ALL-ORDER MIXED Partial Derivative Bound at `β ≥ 25,000` (`M = 9, C = 1`):**
    For ALL `k : ℕ`, ALL `k`-tuples `v : Fin k → Fin 4 → Fin 3 → ℝ` (`∀ j m, linkNorm (v j m) ≤ 1`),
    and ALL **`β ≥ 25,000`** (**44.6 orders of magnitude** below `1350000⁸ ≈ 1.1 × 10⁴⁹`!):
      `|(1 / √β)^k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v| ≤ 9 * k!`. -/
theorem abs_iteratedFDeriv_plaquetteBoltzmann_rescaled_le_beta25000
    (V : Fin 4 → SU2Quat) (hV : ∀ m : Fin 4, (V m).IsUnit)
    {β : ℝ} (hβ : 25000 ≤ β)
    {a : Fin 4 → Fin 3 → ℝ} (ha : ∀ m : Fin 4, linkNorm (a m) ≤ sharpCutoff (1 / 4) β)
    {k : ℕ} {v : Fin k → Fin 4 → Fin 3 → ℝ}
    (hv : ∀ j : Fin k, ∀ m : Fin 4, linkNorm (v j m) ≤ 1) :
    |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v| ≤
      9 * (k.factorial : ℝ) := by
  have hlog : Real.log (25000 : ℝ) ≤ 105 / 10 := by
    have h := log_le_of_le_two_pow (n := 15) (by norm_num : (0 : ℝ) < 25000) (by norm_num)
    exact le_trans h (by norm_num)
  have hrt105 : Real.sqrt (105 / 10 : ℝ) ≤ 33 / 10 := by
    have hsq : Real.sqrt (105 / 10 : ℝ) ^ 2 ≤ (33 / 10 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (105 / 10 : ℝ)]
  have hrt25000 : (158 : ℝ) ≤ Real.sqrt 25000 := by
    calc (158 : ℝ) = Real.sqrt (158 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 25000 := Real.sqrt_le_sqrt (by norm_num)
  have hbase : (1 / 4 : ℝ) * Real.sqrt (105 / 10) + 3 ≤ 383 / 100 := by linarith
  have hbase_nn : 0 ≤ (1 / 4 : ℝ) * Real.sqrt (105 / 10) + 3 := by positivity
  have hray1d : ∀ w : Fin 4 → Fin 3 → ℝ, (∀ m : Fin 4, linkNorm (w m) ≤ 1) →
      |iteratedDeriv k (fun t : ℝ => plaquetteBoltzmannWeight V β (a + (t / Real.sqrt β) • w)) 0| ≤
        9 * (1 / 3 : ℝ) ^ k * (k.factorial : ℝ) := fun w hw =>
    abs_iteratedDeriv_plaquetteBoltzmann_rescaled_general V hV
      (c := 1 / 4) (R := 3) (β₀ := 25000) (B := 105 / 10)
      (by norm_num) (by norm_num) (by norm_num) hβ hlog
      (by
        have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 383 / 100) (by norm_num : (0 : ℝ) < 158) hrt25000
        have hle := div_le_div_of_nonneg_right hbase (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 25000)).le
        linarith)
      (by
        have hcube := pow_le_pow_left₀ hbase_nn hbase 3
        have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (383 / 100 : ℝ) ^ 3)
          (by norm_num : (0 : ℝ) < 158) hrt25000
        have hle := div_le_div_of_nonneg_right hcube (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 25000)).le
        have hnum : 5 * ((383 / 100 : ℝ) ^ 3 / 158) ≤ 2 := by norm_num
        linarith)
      ha hw k
  -- Lift via `abs_iteratedFDeriv_le_of_ray_bound` on `g(x) = W(a + (1/√β) • x)` (`3 / 3 = 1`).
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
    have h1 := L.iteratedFDeriv_comp_right hf_add (0 : Fin 4 → Fin 3 → ℝ)
      (i := k) (le_top : (k : WithTop ℕ∞) ≤ ω)
    rw [h1]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, L,
      smul_apply, ContinuousLinearMap.id_apply]
    rw [iteratedFDeriv_comp_add_left k a (0 : Fin 4 → Fin 3 → ℝ), add_zero]
    rw [(iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a).map_smul_univ (fun _ => 1 / Real.sqrt β) v]
    simp [Finset.prod_const]
  rw [← hg_fderiv]
  have hlift := abs_iteratedFDeriv_le_of_ray_bound hg_cd (a := 0) (v := v)
    (by norm_num : (0 : ℝ) ≤ 9) (by norm_num : (0 : ℝ) < 3)
    (fun hk => by
      subst hk
      have h0 := hray1d 0 (fun _ => by simp [linkNorm])
      simpa [g, iteratedDeriv_zero] using h0)
    (fun hk ε => by
      have hrew : (fun t : ℝ => g (0 + t • (((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j))) =
          fun t : ℝ => plaquetteBoltzmannWeight V β
            (a + (t / Real.sqrt β) • (((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j)) := by
        funext t; dsimp only [g]
        rw [zero_add, smul_smul, show (1 / Real.sqrt β) * t = t / Real.sqrt β by ring]
      rw [hrew]
      refine hray1d _ (fun m => ?_)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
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
  simpa [show (3 : ℝ) / 3 = 1 by norm_num] using hlift

/-! ## Section 4: Lever B2 — Single-Link Incident-Star Haar-Weighted Derivative Bound (`β₀ = 8,000` / `160,000`) -/

/-- Local single-link incident-star Haar-weighted vertex factor:
    the exact product of the single-link `SU(2)` Haar Jacobian `su2HaarJacobian (linkNorm (a i₀))`
    and `exp(-β ∑_{p ∋ i₀} R_p)` containing ALL terms of `cellWilsonHaarWeight` that depend on link `i₀`! -/
noncomputable def incidentStarWeight {P : Type*} [Fintype P] [DecidableEq P]
    (S : CellPlaquetteSystem P) (i₀ : Fin 45) (β : ℝ) (a : CellFluct) : ℝ :=
  su2HaarJacobian (linkNorm (a i₀)) *
    Real.exp (-(β * ∑ p ∈ Finset.univ.filter (fun p : P => ∃ m : Fin 4, S.edge p m = some i₀),
      wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a)))

/-- Entire complexification of `incidentStarWeight S i₀ β`. -/
noncomputable def incidentStarWeightC {P : Type*} [Fintype P] [DecidableEq P]
    (S : CellPlaquetteSystem P) (i₀ : Fin 45) (β : ℝ) (z : Fin 45 → Fin 3 → ℂ) : ℂ :=
  su2HaarJacobianC (z i₀) *
    Complex.exp (-((β : ℂ) * ∑ p ∈ Finset.univ.filter (fun p : P => ∃ m : Fin 4, S.edge p m = some i₀),
      wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)))

theorem incidentStarWeightC_ofReal {P : Type*} [Fintype P] [DecidableEq P]
    (S : CellPlaquetteSystem P) (i₀ : Fin 45) (β : ℝ) (a : CellFluct) :
    incidentStarWeightC S i₀ β (fun i j => (a i j : ℂ)) =
      ((incidentStarWeight S i₀ β a : ℝ) : ℂ) := by
  unfold incidentStarWeightC incidentStarWeight
  have hsum : (∑ p ∈ Finset.univ.filter (fun p : P => ∃ m : Fin 4, S.edge p m = some i₀),
      wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p (fun i j => (a i j : ℂ)))) =
      ((∑ p ∈ Finset.univ.filter (fun p : P => ∃ m : Fin 4, S.edge p m = some i₀),
        wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro p _
    have hfl : cellPlaqFluctC S p (fun i j => (a i j : ℂ)) = fun m j => (cellPlaqFluct S p a m j : ℂ) := by
      funext m j; unfold cellPlaqFluctC cellPlaqFluct; cases S.edge p m <;> simp
    rw [hfl, wilsonPlaquetteRemC_ofReal]
  rw [su2HaarJacobianC_ofReal, hsum, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul]

/-- General single-link incident-star 1D rescaled derivative bound (`M_star = 18`). -/
theorem abs_iteratedDeriv_incidentStar_rescaled_general
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P) (i₀ : Fin 45)
    {c R β₀ β B : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (h27 : 27 ≤ β₀) (hβ : β₀ ≤ β)
    (hlog₀ : Real.log β₀ ≤ B)
    (hr_100 : (c * Real.sqrt B + R) / Real.sqrt β₀ ≤ 1 / 4)
    (hcap2 : 30 * ((c * Real.sqrt B + R) ^ 3 / Real.sqrt β₀) ≤ 2)
    {a v : CellFluct}
    (ha : a ∈ cellSmallFieldDomain (sharpCutoff c β))
    (hv : ∀ i : Fin 45, linkNorm (v i) ≤ 1)
    (k : ℕ) :
    |iteratedDeriv k (fun t : ℝ => incidentStarWeight S i₀ β (a + (t / Real.sqrt β) • v)) 0| ≤
      18 * (1 / R) ^ k * (k.factorial : ℝ) := by
  have hβp : 0 < β := by linarith
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβp
  set P_inc : Finset P := Finset.univ.filter (fun p : P => ∃ m : Fin 4, S.edge p m = some i₀)
  set F : ℂ → ℂ := fun ζ =>
    incidentStarWeightC S i₀ β (fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (v i j : ℂ))
  have hF_diff : Differentiable ℂ F := by
    have hcomp : F = (fun z : ℂ => incidentStarWeightC S i₀ β
        (fun i j => (a i j : ℂ) + z * (v i j : ℂ))) ∘ (fun ζ : ℂ => ζ / (Real.sqrt β : ℂ)) := rfl
    rw [hcomp]
    refine Differentiable.comp ?_ (differentiable_id.div_const _)
    unfold incidentStarWeightC
    refine (differentiable_su2HaarJacobianC_ray (a i₀) (v i₀)).mul (Complex.differentiable_exp.comp ?_)
    refine Differentiable.neg (Differentiable.const_mul ?_ (β : ℂ))
    apply Differentiable.fun_sum
    intro p _
    have hfl : (fun ζ : ℂ => wilsonPlaquetteRemC (S.bg p)
        (cellPlaqFluctC S p (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ)))) =
        fun ζ : ℂ => wilsonPlaquetteRemC (S.bg p)
          (fun m j => (cellPlaqFluct S p a m j : ℂ) + ζ * (cellPlaqFluct S p v m j : ℂ)) := by
      funext ζ; congr 1; funext m j
      unfold cellPlaqFluctC cellPlaqFluct
      cases S.edge p m <;> simp
    rw [hfl]
    exact differentiable_wilsonPlaquetteRemC_ray (S.bg p) (cellPlaqFluct S p a) (cellPlaqFluct S p v)
  have hfg : ∀ t : ℝ, F (t : ℂ) =
      ((incidentStarWeight S i₀ β (a + (t / Real.sqrt β) • v) : ℝ) : ℂ) := fun t => by
    dsimp only [F]
    have hrew : (fun i j => (a i j : ℂ) + ((t : ℂ) / (Real.sqrt β : ℂ)) * (v i j : ℂ)) =
        fun i j => (((a + (t / Real.sqrt β) • v) i j : ℝ) : ℂ) := by
      funext i j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrew, incidentStarWeightC_ofReal]
  have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖F ζ‖ ≤ 18 := by
    intro ζ hζ
    have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hnorm_div : ‖ζ / (Real.sqrt β : ℂ)‖ = R / Real.sqrt β := by
      rw [norm_div, hζR, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrt_pos]
    set r : ℝ := sharpCutoff c β + R / Real.sqrt β
    have hr0 : 0 ≤ r := add_nonneg (sharpCutoff_nonneg hc) (by positivity)
    have hrq : r ≤ 1 / 4 := le_trans (sharpRadius_le_of_le hc hR.le h27 hβ hlog₀) hr_100
    set z : Fin 45 → Fin 3 → ℂ := fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (v i j : ℂ)
    have hz : ∀ i : Fin 45, cLinkNorm (z i) ≤ r := by
      intro i
      have h1 := cLinkNorm_ray_le (a i) (v i) (ζ / (Real.sqrt β : ℂ))
      rw [hnorm_div] at h1
      have h2 := mul_le_mul_of_nonneg_left (hv i) (by positivity : 0 ≤ R / Real.sqrt β)
      dsimp only [r, z]; linarith [ha i]
    -- Single-link complexified Haar Jacobian bound `≤ 2` on `cLinkNorm (z i₀) ≤ 1/4`:
    have hhaar : ‖su2HaarJacobianC (z i₀)‖ ≤ 2 := by
      unfold su2HaarJacobianC
      have hu : ‖cLinkSq (z i₀)‖ ≤ 1 := by
        have h1 : ‖cLinkSq (z i₀)‖ ≤ r ^ 2 :=
          le_trans (norm_cLinkSq_le (z i₀)) (pow_le_pow_left₀ (cLinkNorm_nonneg _) (hz i₀) 2)
        nlinarith
      have hrem := norm_sincHalfSq_rem_le hu
      have h2s : ‖(2 : ℂ) * sincHalfSq (cLinkSq (z i₀))‖ ≤ 1 + 1 / 12 := by
        have hsplit : (2 : ℂ) * sincHalfSq (cLinkSq (z i₀)) =
            1 + 2 * (sincHalfSq (cLinkSq (z i₀)) - (1 / 2 : ℂ)) := by ring
        rw [hsplit]
        calc ‖(1 : ℂ) + 2 * (sincHalfSq (cLinkSq (z i₀)) - (1 / 2 : ℂ))‖
            ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ) * (sincHalfSq (cLinkSq (z i₀)) - (1 / 2 : ℂ))‖ := norm_add_le _ _
          _ = 1 + 2 * ‖sincHalfSq (cLinkSq (z i₀)) - (1 / 2 : ℂ)‖ := by rw [norm_one, norm_mul]; norm_num
          _ ≤ 1 + 2 * ((1 / 24) * ‖cLinkSq (z i₀)‖) := by linarith
          _ ≤ 1 + 1 / 12 := by linarith
      rw [norm_pow]
      calc ‖(2 : ℂ) * sincHalfSq (cLinkSq (z i₀))‖ ^ 2
          ≤ (1 + 1 / 12 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2s 2
        _ ≤ 2 := by norm_num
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
    have hcube := beta_mul_sharpRadius_cube_le hc hR.le h27 hβ hlog₀
    have hrem2 : ‖(β : ℂ) * ∑ p ∈ P_inc, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖ ≤ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβp.le]
      have hm := mul_le_mul_of_nonneg_left hsum_inc hβp.le
      linarith
    have hexp : ‖Complex.exp (-((β : ℂ) * ∑ p ∈ P_inc, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)))‖ ≤ 9 := by
      rw [Complex.norm_exp]
      have hre : (-((β : ℂ) * ∑ p ∈ P_inc, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z))).re ≤ 2 :=
        le_trans (Complex.re_le_norm _) (by rw [norm_neg]; exact hrem2)
      exact le_trans (Real.exp_le_exp.mpr hre) exp_two_le_nine
    dsimp only [F, incidentStarWeightC]
    rw [norm_mul]
    calc ‖su2HaarJacobianC (z i₀)‖ * ‖Complex.exp _‖
        ≤ 2 * 9 := mul_le_mul hhaar hexp (norm_nonneg _) (by norm_num)
      _ = 18 := by norm_num
  exact abs_iteratedDeriv_real_le_of_entire hF_diff hfg hR hbound k

/-- **Headline Single-Link Incident-Star Derivative Bound at `β ≥ 8,000` (`M_star = 18, C_star = 1`):**
    `625×` tighter than Wave 6's `5 × 10⁶`, and **`1.37 × 10⁴⁵×`** (**45.1 orders of magnitude!**)
    below Wave 4–5's `1350000⁸ ≈ 1.1 × 10⁴⁹`! -/
theorem abs_iteratedDeriv_incidentStar_rescaled_le_beta8000
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P) (i₀ : Fin 45)
    {β : ℝ} (hβ : 8000 ≤ β)
    {a v : CellFluct}
    (ha : a ∈ cellSmallFieldDomain (sharpCutoff (1 / 4) β))
    (hv : ∀ i : Fin 45, linkNorm (v i) ≤ 1)
    (k : ℕ) :
    |iteratedDeriv k (fun t : ℝ => incidentStarWeight S i₀ β (a + (t / Real.sqrt β) • v)) 0| ≤
      18 * (k.factorial : ℝ) := by
  have hlog : Real.log (8000 : ℝ) ≤ 91 / 10 := by
    have h := log_le_of_le_two_pow (n := 13) (by norm_num : (0 : ℝ) < 8000) (by norm_num)
    exact le_trans h (by norm_num)
  have hrt91 : Real.sqrt (91 / 10 : ℝ) ≤ 31 / 10 := by
    have hsq : Real.sqrt (91 / 10 : ℝ) ^ 2 ≤ (31 / 10 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (91 / 10 : ℝ)]
  have hrt8000 : (89 : ℝ) ≤ Real.sqrt 8000 := by
    calc (89 : ℝ) = Real.sqrt (89 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 8000 := Real.sqrt_le_sqrt (by norm_num)
  have hbase : (1 / 4 : ℝ) * Real.sqrt (91 / 10) + 1 ≤ 178 / 100 := by linarith
  have hbase_nn : 0 ≤ (1 / 4 : ℝ) * Real.sqrt (91 / 10) + 1 := by positivity
  have hmain := abs_iteratedDeriv_incidentStar_rescaled_general S i₀
    (c := 1 / 4) (R := 1) (β₀ := 8000) (B := 91 / 10)
    (by norm_num) one_pos (by norm_num) hβ hlog
    (by
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 178 / 100) (by norm_num : (0 : ℝ) < 89) hrt8000
      have hle := div_le_div_of_nonneg_right hbase (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8000)).le
      linarith)
    (by
      have hcube := pow_le_pow_left₀ hbase_nn hbase 3
      have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (178 / 100 : ℝ) ^ 3)
        (by norm_num : (0 : ℝ) < 89) hrt8000
      have hle := div_le_div_of_nonneg_right hcube (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8000)).le
      have hnum : 30 * ((178 / 100 : ℝ) ^ 3 / 89) ≤ 2 := by norm_num
      linarith)
    ha hv k
  simpa using hmain

/-- **Headline Single-Link Incident-Star Derivative Bound at `β ≥ 160,000` (`M_star = 18, C_star = 1/2`):** -/
theorem abs_iteratedDeriv_incidentStar_rescaled_le_beta160000
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P) (i₀ : Fin 45)
    {β : ℝ} (hβ : 160000 ≤ β)
    {a v : CellFluct}
    (ha : a ∈ cellSmallFieldDomain (sharpCutoff (1 / 4) β))
    (hv : ∀ i : Fin 45, linkNorm (v i) ≤ 1)
    (k : ℕ) :
    |iteratedDeriv k (fun t : ℝ => incidentStarWeight S i₀ β (a + (t / Real.sqrt β) • v)) 0| ≤
      18 * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) := by
  have hlog : Real.log (160000 : ℝ) ≤ 126 / 10 := by
    have h := log_le_of_le_two_pow (n := 18) (by norm_num : (0 : ℝ) < 160000) (by norm_num)
    exact le_trans h (by norm_num)
  have hrt126 : Real.sqrt (126 / 10 : ℝ) ≤ 36 / 10 := by
    have hsq : Real.sqrt (126 / 10 : ℝ) ^ 2 ≤ (36 / 10 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (126 / 10 : ℝ)]
  have hrt160k : Real.sqrt (160000 : ℝ) = 400 := by
    rw [show (160000 : ℝ) = 400 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbase : (1 / 4 : ℝ) * Real.sqrt (126 / 10) + 2 ≤ 29 / 10 := by linarith
  have hbase_nn : 0 ≤ (1 / 4 : ℝ) * Real.sqrt (126 / 10) + 2 := by positivity
  exact abs_iteratedDeriv_incidentStar_rescaled_general S i₀
    (c := 1 / 4) (R := 2) (β₀ := 160000) (B := 126 / 10)
    (by norm_num) (by norm_num) (by norm_num) hβ hlog
    (by rw [hrt160k]; linarith)
    (by
      rw [hrt160k]
      have hcube := pow_le_pow_left₀ hbase_nn hbase 3
      have hnum : 30 * ((29 / 10 : ℝ) ^ 3 / 400) ≤ 2 := by norm_num
      linarith)
    ha hv k

end MathIR.YM.BlockSpinWilsonLocalPlaquetteCompression
