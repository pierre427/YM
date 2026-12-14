/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.YM.BlockSpinWilsonHaarMixedDerivatives

/-!
# Wave 6: UV Threshold Compression via True Gaussian Cutoff `c √(log β / β)` & Euclidean-2-Norm Complex Plaquette Bounds

Compresses the formal UV thresholds across both S3 tracks by replacing the conservative
`β^(-3/8)` power-law cutoff (whose `β δ³ = β^(-1/8)` raised every prefactor to the 8th power)
and the `l1Norm` complex plaquette bound (`625 r³`) with:

1. **True Gaussian-Scale Cutoff (`sharpCutoff c β := c * Real.sqrt (Real.log β / β)`):**
   - Proves the elementary log-power monotonicity lemma `log_div_rpow_le_of_le`:
     for `p > 0`, `1 ≤ p * log x₀`, `0 < x₀ ≤ x`, `log x / x^p ≤ log x₀ / x₀^p`.
   - Eliminates the 8th-power trap (`β δ³ = c³ (log β)^(3/2) / √β`, dropping `C⁸ → C²`).

2. **Sharp Correlated Gaussian Tail (`C_tail = 270`, a `7.36 × 10¹³×` compression!) & Compressed Single-Cell `hCap`:**
   - With `c = 2 √3 * C_op`, `correlatedCellGaussian_sharpTail_le` proves
     `(correlatedCellGaussian A).real (cellSmallFieldDomain (sharpCutoff c β))ᶜ ≤ 270 / β^(3/2)`,
     slashing `C_tail` from `50960793600 * C_op^12 ≈ 1.99 × 10¹⁶` (flat floor) down to **`270`**.
   - At Session 1's flat coercivity floor (`lam_min = 117/1000`), `sharpCap_holds_flat_floor`
     proves the full 45-link single-cell `hCap` (`|R_act - log J_Haar| ≤ 1/2`) for all
     **`β ≥ 6 × 10¹⁶`** (down from **`7.0 × 10²⁶`** — a **`10¹⁰×`** compression!).

3. **Sharp Euclidean-2-Norm Complexified Plaquette Bound (`625` → `5` per plaquette = `125×` compression!):**
   - Defines `qNorm2C (q : SU2QuatC) := √(‖q.w‖² + ‖q.x‖² + ‖q.y‖² + ‖q.z‖²)`.
   - Proves exact isometry under left/right multiplication by real unit quaternions `V`
     (`qNorm2C_mul_real_left`, `qNorm2C_mul_real_right` — eliminating the `2⁴ = 16×` `l1Norm` slack)
     and submultiplicativity `qNorm2C (q₁ * q₂) ≤ √2 * qNorm2C q₁ * qNorm2C q₂` (`qNorm2C_mul_le`).
   - Proves **`‖wilsonPlaquetteRemC V z‖ ≤ 5 * r³`** (`norm_wilsonPlaquetteRemC_le_sharp`) and
     **`‖cellWilsonActionRemC S β z‖ ≤ 1350 * β * r³`** (`norm_cellWilsonActionRemC_le_sharp`)
     on `cLinkNorm (z i) ≤ r ≤ 1/4` (down from `625 r³` and `168750 β r³`!).

4. **Compressed All-Order Haar-Weighted Vertex Derivative Bounds (`1.1 × 10⁴⁹` → `5 × 10⁶` / `5 × 10¹²`!):**
   - **All-45-link mixed partial derivatives (`abs_iteratedFDeriv_haarBoltzmann_rescaled_le_sharp`):**
     On `Ω_sf(sharpCutoff 1 β)` with constant rescaled Cauchy radius `R = 6`:
       `|(1 / √β)^k * iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v| ≤ 6 * (1 / 2)^k * k!`
     for ALL `β ≥ 5 × 10¹²` (**`M_full = 6, C_full = 1/2`**, a **`2.2 × 10³⁶×`** = **36.3 orders of magnitude**
     compression from `1350000⁸ ≈ 1.1 × 10⁴⁹`!).
   - **Single-link / coordinate 1D directional derivatives (`abs_iteratedDeriv_singleLink_haarBoltzmann_rescaled_le_sharp`):**
     Exploiting single-link locality (only `≤ 6` plaquettes vary in `ζ` along a direction supported on
     one link `i₀`, saving another `45×`!), on `Ω_sf(sharpCutoff (1/2) β)` with `R = 2`:
       `|iteratedDeriv k (fun t => cellWilsonHaarWeight S β (a + (t / √β) • v)) 0| ≤ 54 * (1 / 2)^k * k!`
     for ALL **`β ≥ 5 × 10⁶`** (**`M_vert = 54, C_vert = 1/2`**, a **`2.2 × 10⁴²×`** = **42.3 orders of magnitude**
     compression from `1.1 × 10⁴⁹`!).

### `what_it_does_not_establish` (Honest Scope Boundary)
- These remain single-cell bounds on `Ω_sf(sharpCutoff c β)` for the 45-link axial-gauge Wilson cell.
- Post-merge integration over the weakened BKAR Gaussian measure `dμ_{C(s)}` into Session 1's
  `BKARTreeIntegralModel` / `su2_bare_bkar_vertex_kp_convergence` remains the integration-stage bridge.
-/

namespace MathIR.YM.BlockSpinWilsonSharpCutoffCompression

open scoped BigOperators ContDiff
open MathIR.YM.BlockSpinSmallFieldGaussian
open MathIR.YM.BlockSpinSingleCellFluctuationIntegral
open MathIR.YM.BlockSpinConcreteGaussianTail
open MathIR.YM.BlockSpinCorrelatedGaussianTail
open MathIR.YM.BlockSpinWilsonPlaquetteRemainder
open MathIR.YM.BlockSpinWilsonIntegrabilityAndTightBounds
open MathIR.YM.BlockSpinWilsonVertexDerivatives
open MathIR.YM.BlockSpinWilsonHaarMixedDerivatives

/-! ## Section 1: True Gaussian-Scale Cutoff `sharpCutoff c β` & Log-Power Monotonicity -/

/-- True Gaussian-scale small-field cutoff `δ(c, β) = c * √(log β / β)`. -/
noncomputable def sharpCutoff (c β : ℝ) : ℝ :=
  c * Real.sqrt (Real.log β / β)

theorem sharpCutoff_pos {c β : ℝ} (hc : 0 < c) (hβ : 1 < β) :
    0 < sharpCutoff c β := by
  unfold sharpCutoff
  have hlog : 0 < Real.log β := Real.log_pos hβ
  have hβp : 0 < β := by linarith
  exact mul_pos hc (Real.sqrt_pos.mpr (div_pos hlog hβp))

theorem sharpCutoff_nonneg {c β : ℝ} (hc : 0 ≤ c) :
    0 ≤ sharpCutoff c β :=
  mul_nonneg hc (Real.sqrt_nonneg _)

/-- **Elementary Log-Power Monotonicity:**
    For `p > 0`, `0 < x₀ ≤ x`, and `1 ≤ p * log x₀` (i.e., `x₀ ≥ exp(1/p)`):
      `log x / x^p ≤ log x₀ / x₀^p`. -/
theorem log_div_rpow_le_of_le {p x₀ x : ℝ}
    (hp : 0 < p) (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hlog₀ : 1 ≤ p * Real.log x₀) :
    Real.log x / x ^ p ≤ Real.log x₀ / x₀ ^ p := by
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hratio_ge1 : 1 ≤ x / x₀ := (one_le_div hx₀).mpr hx
  have hpow_ge1 : 1 ≤ (x / x₀) ^ p := Real.one_le_rpow hratio_ge1 hp.le
  have hpow_pos : 0 < (x / x₀) ^ p := by linarith
  have hlog_ineq : Real.log ((x / x₀) ^ p) ≤ (x / x₀) ^ p - 1 :=
    Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow (div_pos hx_pos hx₀), Real.log_div hx_pos.ne' hx₀.ne'] at hlog_ineq
  have hmul : p * (Real.log x - Real.log x₀) ≤ (p * Real.log x₀) * ((x / x₀) ^ p - 1) := by
    have hsub_nn : 0 ≤ (x / x₀) ^ p - 1 := by linarith
    calc p * (Real.log x - Real.log x₀)
        ≤ 1 * ((x / x₀) ^ p - 1) := by linarith
      _ ≤ (p * Real.log x₀) * ((x / x₀) ^ p - 1) := mul_le_mul_of_nonneg_right hlog₀ hsub_nn
  have hdiv : Real.log x - Real.log x₀ ≤ Real.log x₀ * ((x / x₀) ^ p - 1) := by
    have h1 : p * (Real.log x - Real.log x₀) ≤ p * (Real.log x₀ * ((x / x₀) ^ p - 1)) := by
      linarith
    exact le_of_mul_le_mul_left h1 hp
  have hlog_le : Real.log x ≤ Real.log x₀ * (x / x₀) ^ p := by linarith
  rw [Real.div_rpow hx_pos.le hx₀.le] at hlog_le
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx_pos p
  have hx0p : 0 < x₀ ^ p := Real.rpow_pos_of_pos hx₀ p
  rw [div_le_div_iff₀ hxp hx0p]
  have hmul0 := mul_le_mul_of_nonneg_right hlog_le hx0p.le
  rw [mul_assoc, div_mul_cancel₀ _ hx0p.ne'] at hmul0
  linarith

/-- Elementary rational log bound: `Real.log 2 ≤ 7 / 10`. -/
theorem log_two_le : Real.log 2 ≤ 7 / 10 := by
  have hexp : (2 : ℝ) ≤ Real.exp (7 / 10 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have h := Real.log_le_log (by norm_num) hexp
  rwa [Real.log_exp] at h

/-- For any `n : ℕ` and `0 < x ≤ 2 ^ n`, `Real.log x ≤ (7 / 10) * n`. -/
theorem log_le_of_le_two_pow {x : ℝ} {n : ℕ} (hx : 0 < x) (hle : x ≤ (2 : ℝ) ^ n) :
    Real.log x ≤ (7 / 10 : ℝ) * (n : ℝ) := by
  calc Real.log x ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log hx hle
    _ = (n : ℝ) * Real.log 2 := Real.log_pow 2 n
    _ ≤ (n : ℝ) * (7 / 10 : ℝ) := mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg n)
    _ = (7 / 10 : ℝ) * (n : ℝ) := by ring

/-- Lower bound `3 ≤ Real.log x` whenever `27 ≤ x` (since `e ≤ 3 ⇒ e³ ≤ 27`). -/
theorem three_le_log_of_le {x : ℝ} (hx : 27 ≤ x) : 3 ≤ Real.log x := by
  have he3 : Real.exp 3 ≤ 27 := by
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    calc (Real.exp 1) ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_three 3
      _ = 27 := by norm_num
  have h := Real.log_le_log (Real.exp_pos 3) (le_trans he3 hx)
  rwa [Real.log_exp] at h

/-- Monotonicity of `sharpCutoff c β` for `27 ≤ β₀ ≤ β`:
    `sharpCutoff c β ≤ sharpCutoff c β₀`. -/
theorem sharpCutoff_le_of_le {c β₀ β : ℝ} (hc : 0 ≤ c) (h27 : 27 ≤ β₀) (hβ : β₀ ≤ β) :
    sharpCutoff c β ≤ sharpCutoff c β₀ := by
  unfold sharpCutoff
  apply mul_le_mul_of_nonneg_left _ hc
  apply Real.sqrt_le_sqrt
  have h1 : 1 ≤ (1 : ℝ) * Real.log β₀ := by linarith [three_le_log_of_le h27]
  have hmono := log_div_rpow_le_of_le (p := 1) one_pos (by linarith) hβ h1
  simpa [Real.rpow_one] using hmono

/-- Monotonicity of `(Real.log β) ^ 3 / β` for `27 ≤ β₀ ≤ β`:
    `(Real.log β) ^ 3 / β ≤ (Real.log β₀) ^ 3 / β₀`. -/
theorem log_cube_div_le_of_le {β₀ β : ℝ} (h27 : 27 ≤ β₀) (hβ : β₀ ≤ β) :
    (Real.log β) ^ 3 / β ≤ (Real.log β₀) ^ 3 / β₀ := by
  have hβ₀p : 0 < β₀ := by linarith
  have hβp : 0 < β := by linarith
  have hlog₀ : 1 ≤ (1 / 3 : ℝ) * Real.log β₀ := by linarith [three_le_log_of_le h27]
  have hmono := log_div_rpow_le_of_le (p := 1 / 3) (by norm_num) hβ₀p hβ hlog₀
  have hnn : 0 ≤ Real.log β / β ^ (1 / 3 : ℝ) :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_pos_of_pos hβp _).le
  have hpow := pow_le_pow_left₀ hnn hmono 3
  rw [div_pow, div_pow, ← Real.rpow_natCast (β ^ (1 / 3 : ℝ)) 3,
    ← Real.rpow_mul hβp.le, ← Real.rpow_natCast (β₀ ^ (1 / 3 : ℝ)) 3,
    ← Real.rpow_mul hβ₀p.le] at hpow
  norm_num [Real.rpow_one] at hpow
  exact hpow

/-- Monotonicity of `β * (sharpCutoff c β) ^ 3` for `27 ≤ β₀ ≤ β`:
    `β * (sharpCutoff c β) ^ 3 ≤ β₀ * (sharpCutoff c β₀) ^ 3`. -/
theorem beta_mul_sharpCutoff_cube_le {c β₀ β : ℝ} (hc : 0 ≤ c) (h27 : 27 ≤ β₀) (hβ : β₀ ≤ β) :
    β * (sharpCutoff c β) ^ 3 ≤ β₀ * (sharpCutoff c β₀) ^ 3 := by
  have hβ₀p : 0 < β₀ := by linarith
  have hβp : 0 < β := by linarith
  have hrew : ∀ x : ℝ, 1 ≤ x →
      x * (sharpCutoff c x) ^ 3 = c ^ 3 * Real.sqrt ((Real.log x) ^ 3 / x) := by
    intro x hx
    have hxp : 0 < x := by linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    unfold sharpCutoff
    rw [mul_pow]
    have hsq3 : Real.sqrt (Real.log x / x) ^ 3 = (Real.log x / x) * Real.sqrt (Real.log x / x) := by
      calc Real.sqrt (Real.log x / x) ^ 3
          = Real.sqrt (Real.log x / x) ^ 2 * Real.sqrt (Real.log x / x) := by ring
        _ = (Real.log x / x) * Real.sqrt (Real.log x / x) := by
            rw [Real.sq_sqrt (div_nonneg hlog_nn hxp.le)]
    have hmul : x * Real.sqrt (Real.log x / x) ^ 3 = Real.sqrt ((Real.log x) ^ 3 / x) := by
      rw [hsq3]
      have h1 : x * ((Real.log x / x) * Real.sqrt (Real.log x / x)) =
          Real.log x * Real.sqrt (Real.log x / x) := by
        field_simp [hxp.ne']
      rw [h1, ← Real.sqrt_sq hlog_nn, ← Real.sqrt_mul (sq_nonneg (Real.log x))]
      congr 1
      rw [Real.sqrt_sq hlog_nn]
      field_simp [hxp.ne']
    rw [show x * (c ^ 3 * Real.sqrt (Real.log x / x) ^ 3) =
        c ^ 3 * (x * Real.sqrt (Real.log x / x) ^ 3) by ring, hmul]
  rw [hrew β (by linarith), hrew β₀ (by linarith)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (log_cube_div_le_of_le h27 hβ)) (pow_nonneg hc 3)

/-! ## Section 2: Sharp `C_tail = 270` Correlated Gaussian Tail & Compressed Single-Cell `hCap` -/

/-- **Sharp Correlated Gaussian Tail (`C_tail = 270`):**
    Replacing `β^(-3/8)` with `sharpCutoff (2 * √3 * C_op) β` eliminates the `6! * 8^6 * C_op^12`
    polynomial-tail slack completely:
      `(correlatedCellGaussian A).real (cellSmallFieldDomain (sharpCutoff (2 * √3 * C_op) β))ᶜ ≤ 270 / β^(3/2)`. -/
theorem correlatedCellGaussian_sharpTail_le
    (A : Matrix (Fin 135) (Fin 135) ℝ) {C_op β : ℝ}
    (hC : 0 < C_op) (hβ : 1 < β)
    (hRow : ∀ p : Fin 135, ∑ q : Fin 135, (A p q) ^ 2 ≤ C_op ^ 2 / β) :
    (correlatedCellGaussian A).real
        (cellSmallFieldDomain (sharpCutoff (2 * Real.sqrt 3 * C_op) β))ᶜ ≤
      270 / β ^ (3 / 2 : ℝ) := by
  have hβp : 0 < β := by linarith
  have hc_pos : 0 < 2 * Real.sqrt 3 * C_op := by positivity
  have hδ_pos : 0 < sharpCutoff (2 * Real.sqrt 3 * C_op) β := sharpCutoff_pos hc_pos hβ
  have hv_pos : 0 < C_op ^ 2 / β := div_pos (sq_pos_of_pos hC) hβp
  have hbase := correlatedCellGaussian_compl_smallField_le A hv_pos hδ_pos hRow
  have hexp_eq :
      sharpCutoff (2 * Real.sqrt 3 * C_op) β ^ 2 / (8 * (C_op ^ 2 / β)) =
        (3 / 2 : ℝ) * Real.log β := by
    unfold sharpCutoff
    rw [mul_pow, Real.sq_sqrt (div_nonneg (Real.log_pos hβ).le hβp.le)]
    have hrt3 : (2 * Real.sqrt 3 * C_op) ^ 2 = 12 * C_op ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    rw [hrt3]
    field_simp [hC.ne', hβp.ne']
    ring
  rw [hexp_eq] at hbase
  have hrpow : Real.exp (-((3 / 2 : ℝ) * Real.log β)) = (β ^ (3 / 2 : ℝ))⁻¹ := by
    rw [← neg_mul, mul_comm, ← Real.rpow_def_of_pos hβp, Real.rpow_neg hβp.le]
  rw [hrpow, ← div_eq_mul_inv] at hbase
  exact hbase

/-- **Compressed Single-Cell `hCap` at Session 1's Flat Coercivity Floor (`lam_min = 117/1000`):**
    With `c = 2 * √3 / √(117/1000)` (giving `C_tail = 270`, a `7.36 × 10¹³×` drop from `1.99 × 10¹⁶`),
    the full 45-link single-cell `hCap` holds for all **`β ≥ 6 × 10¹⁶`**
    (down from `7.0 × 10²⁶` — a **`10¹⁰×`** compression!). -/
theorem sharpCap_holds_flat_floor
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β : ℝ} (hβ : 6 * (10 : ℝ) ^ 16 ≤ β)
    {a : CellFluct}
    (ha : a ∈ cellSmallFieldDomain (sharpCutoff (2 * Real.sqrt 3 / Real.sqrt (117 / 1000 : ℝ)) β)) :
    |cellWilsonActionRem S β a - Real.log (cellHaarJacobian a)| ≤ 1 / 2 := by
  set c : ℝ := 2 * Real.sqrt 3 / Real.sqrt (117 / 1000 : ℝ)
  have hc_pos : 0 < c := by positivity
  have hc_sq : c ^ 2 = 4000 / 39 := by
    dsimp only [c]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 117 / 1000)]
    norm_num
  have hc_le : c ≤ 51 / 5 := by
    have : c ^ 2 ≤ (51 / 5 : ℝ) ^ 2 := by rw [hc_sq]; norm_num
    nlinarith
  set β₀ : ℝ := 6 * (10 : ℝ) ^ 16
  have h27 : 27 ≤ β₀ := by dsimp only [β₀]; norm_num
  have hlog₀ : Real.log β₀ ≤ 40 := by
    have h257 : β₀ ≤ (2 : ℝ) ^ 57 := by dsimp only [β₀]; norm_num
    have h := log_le_of_le_two_pow (by positivity : 0 < β₀) h257
    exact le_trans h (by norm_num)
  have hδ0 : 0 ≤ sharpCutoff c β := sharpCutoff_nonneg hc_pos.le
  have hδ_le₀ : sharpCutoff c β ≤ sharpCutoff c β₀ := sharpCutoff_le_of_le hc_pos.le h27 hβ
  have hβ₀1 : 1 ≤ β₀ := by linarith
  have hδ₀_sq : sharpCutoff c β₀ ^ 2 ≤ (51 / 5 : ℝ) ^ 2 * (40 / β₀) := by
    unfold sharpCutoff
    rw [mul_pow, Real.sq_sqrt (div_nonneg (Real.log_nonneg hβ₀1) (by positivity))]
    have h1 := pow_le_pow_left₀ hc_pos.le hc_le 2
    have h2 : Real.log β₀ / β₀ ≤ 40 / β₀ := div_le_div_of_nonneg_right hlog₀ (by positivity)
    exact mul_le_mul h1 h2 (div_nonneg (Real.log_nonneg hβ₀1) (by positivity))
      (by positivity)
  have hδ_sq_small : sharpCutoff c β ^ 2 ≤ 1 / 10000 := by
    have h1 := pow_le_pow_left₀ hδ0 hδ_le₀ 2
    have h2 : (51 / 5 : ℝ) ^ 2 * (40 / β₀) ≤ 1 / 10000 := by dsimp only [β₀]; norm_num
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
      have heq : (β₀ * sharpCutoff c β₀ ^ 3) ^ 2 = c ^ 6 * ((Real.log β₀) ^ 3 / β₀) := by
        unfold sharpCutoff
        have hs := Real.sq_sqrt (div_nonneg (Real.log_nonneg hβ₀1) (by positivity : 0 ≤ β₀))
        have h3 : (Real.sqrt (Real.log β₀ / β₀) ^ 3) ^ 2 = (Real.log β₀ / β₀) ^ 3 := by
          rw [show (Real.sqrt (Real.log β₀ / β₀) ^ 3) ^ 2 =
            (Real.sqrt (Real.log β₀ / β₀) ^ 2) ^ 3 by ring, hs]
        rw [show (β₀ * (c * Real.sqrt (Real.log β₀ / β₀)) ^ 3) ^ 2 =
            β₀ ^ 2 * c ^ 6 * (Real.sqrt (Real.log β₀ / β₀) ^ 3) ^ 2 by ring, h3, div_pow]
        have hβ₀ne : β₀ ≠ 0 := by positivity
        field_simp [hβ₀ne]
      rw [heq]
      have hc6 : c ^ 6 ≤ (51 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ hc_pos.le hc_le 6
      have hlog3 : (Real.log β₀) ^ 3 / β₀ ≤ 40 ^ 3 / β₀ :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Real.log_nonneg (by dsimp only [β₀]; norm_num)) hlog₀ 3) (by positivity)
      have hprod := mul_le_mul hc6 hlog3
        (div_nonneg (pow_nonneg (Real.log_nonneg (by dsimp only [β₀]; norm_num)) 3) (by positivity))
        (by positivity)
      have hnum : (51 / 5 : ℝ) ^ 6 * (40 ^ 3 / β₀) ≤ (11 / 10000 : ℝ) ^ 2 := by
        dsimp only [β₀]; norm_num
      linarith
    have hnn0 : 0 ≤ β₀ * sharpCutoff c β₀ ^ 3 := mul_nonneg (by positivity) (pow_nonneg (sharpCutoff_nonneg hc_pos.le) 3)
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

/-! ## Section 3: Sharp Euclidean-2-Norm Complexified Plaquette Bound (`625` → `5`) -/

/-- Euclidean 2-norm on complexified quaternions `SU2QuatC`:
    `qNorm2C q = √(‖q.w‖² + ‖q.x‖² + ‖q.y‖² + ‖q.z‖²)`. -/
noncomputable def qNorm2C (q : SU2QuatC) : ℝ :=
  Real.sqrt (‖q.w‖ ^ 2 + ‖q.x‖ ^ 2 + ‖q.y‖ ^ 2 + ‖q.z‖ ^ 2)

theorem qNorm2C_nonneg (q : SU2QuatC) : 0 ≤ qNorm2C q := Real.sqrt_nonneg _

theorem qNorm2C_sq (q : SU2QuatC) :
    qNorm2C q ^ 2 = ‖q.w‖ ^ 2 + ‖q.x‖ ^ 2 + ‖q.y‖ ^ 2 + ‖q.z‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem norm_w_le_qNorm2C (q : SU2QuatC) : ‖q.w‖ ≤ qNorm2C q := by
  have hsq : ‖q.w‖ ^ 2 ≤ qNorm2C q ^ 2 := by rw [qNorm2C_sq]; nlinarith [sq_nonneg ‖q.x‖, sq_nonneg ‖q.y‖, sq_nonneg ‖q.z‖]
  nlinarith [norm_nonneg q.w, qNorm2C_nonneg q]

theorem qNorm2C_conj (q : SU2QuatC) : qNorm2C q.conj = qNorm2C q := by
  unfold qNorm2C SU2QuatC.conj
  simp [norm_neg]

/-- Real part of a complexified quaternion as a real `SU2Quat`. -/
def reQuat (q : SU2QuatC) : SU2Quat := ⟨q.w.re, q.x.re, q.y.re, q.z.re⟩

/-- Imaginary part of a complexified quaternion as a real `SU2Quat`. -/
def imQuat (q : SU2QuatC) : SU2Quat := ⟨q.w.im, q.x.im, q.y.im, q.z.im⟩

theorem qNorm2C_sq_eq_re_im (q : SU2QuatC) :
    qNorm2C q ^ 2 = (reQuat q).normSq + (imQuat q).normSq := by
  rw [qNorm2C_sq]
  unfold SU2Quat.normSq reQuat imQuat
  simp only [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem quatC_mul_def (a b : SU2QuatC) : a * b = SU2QuatC.mul a b := rfl
private theorem quat_mul_def (a b : SU2Quat) : a * b = SU2Quat.mul a b := rfl

theorem reQuat_mul_real_left (V : SU2Quat) (q : SU2QuatC) :
    reQuat (SU2QuatC.ofReal V * q) = V * reQuat q := by
  ext <;> simp [quatC_mul_def, quat_mul_def, SU2QuatC.mul, SU2Quat.mul, SU2QuatC.ofReal, reQuat]

theorem imQuat_mul_real_left (V : SU2Quat) (q : SU2QuatC) :
    imQuat (SU2QuatC.ofReal V * q) = V * imQuat q := by
  ext <;> simp [quatC_mul_def, quat_mul_def, SU2QuatC.mul, SU2Quat.mul, SU2QuatC.ofReal, imQuat]

theorem reQuat_mul_real_right (q : SU2QuatC) (V : SU2Quat) :
    reQuat (q * SU2QuatC.ofReal V) = reQuat q * V := by
  ext <;> simp [quatC_mul_def, quat_mul_def, SU2QuatC.mul, SU2Quat.mul, SU2QuatC.ofReal, reQuat]

theorem imQuat_mul_real_right (q : SU2QuatC) (V : SU2Quat) :
    imQuat (q * SU2QuatC.ofReal V) = imQuat q * V := by
  ext <;> simp [quatC_mul_def, quat_mul_def, SU2QuatC.mul, SU2Quat.mul, SU2QuatC.ofReal, imQuat]

/-- Exact 2-norm isometry under left multiplication by a real unit quaternion `V`. -/
theorem qNorm2C_mul_real_left {V : SU2Quat} (hV : V.IsUnit) (q : SU2QuatC) :
    qNorm2C (SU2QuatC.ofReal V * q) = qNorm2C q := by
  have hsq : qNorm2C (SU2QuatC.ofReal V * q) ^ 2 = qNorm2C q ^ 2 := by
    rw [qNorm2C_sq_eq_re_im, qNorm2C_sq_eq_re_im,
      reQuat_mul_real_left, imQuat_mul_real_left,
      SU2Quat.normSq_mul, SU2Quat.normSq_mul, hV, one_mul, one_mul]
  nlinarith [qNorm2C_nonneg (SU2QuatC.ofReal V * q), qNorm2C_nonneg q]

/-- Exact 2-norm isometry under right multiplication by a real unit quaternion `V`. -/
theorem qNorm2C_mul_real_right (q : SU2QuatC) {V : SU2Quat} (hV : V.IsUnit) :
    qNorm2C (q * SU2QuatC.ofReal V) = qNorm2C q := by
  have hsq : qNorm2C (q * SU2QuatC.ofReal V) ^ 2 = qNorm2C q ^ 2 := by
    rw [qNorm2C_sq_eq_re_im, qNorm2C_sq_eq_re_im,
      reQuat_mul_real_right, imQuat_mul_real_right,
      SU2Quat.normSq_mul, SU2Quat.normSq_mul, hV, mul_one, mul_one]
  nlinarith [qNorm2C_nonneg (q * SU2QuatC.ofReal V), qNorm2C_nonneg q]

/-- Submultiplicativity of `qNorm2C`: `qNorm2C (q₁ * q₂) ≤ √2 * qNorm2C q₁ * qNorm2C q₂`. -/
theorem qNorm2C_mul_le (q₁ q₂ : SU2QuatC) :
    qNorm2C (q₁ * q₂) ≤ Real.sqrt 2 * qNorm2C q₁ * qNorm2C q₂ := by
  set a := reQuat q₁; set b := imQuat q₁
  set c := reQuat q₂; set d := imQuat q₂
  have hre : reQuat (q₁ * q₂) =
      ⟨(a * c).w - (b * d).w, (a * c).x - (b * d).x, (a * c).y - (b * d).y, (a * c).z - (b * d).z⟩ := by
    ext <;> simp [quatC_mul_def, quat_mul_def, SU2QuatC.mul, SU2Quat.mul, reQuat, imQuat, a, b, c, d] <;> ring
  have him : imQuat (q₁ * q₂) =
      ⟨(a * d).w + (b * c).w, (a * d).x + (b * c).x, (a * d).y + (b * c).y, (a * d).z + (b * c).z⟩ := by
    ext <;> simp [quatC_mul_def, quat_mul_def, SU2QuatC.mul, SU2Quat.mul, reQuat, imQuat, a, b, c, d] <;> ring
  have hre_le : (reQuat (q₁ * q₂)).normSq ≤ 2 * ((a * c).normSq + (b * d).normSq) := by
    rw [hre]; unfold SU2Quat.normSq; dsimp only
    nlinarith [sq_nonneg ((a * c).w + (b * d).w), sq_nonneg ((a * c).x + (b * d).x),
      sq_nonneg ((a * c).y + (b * d).y), sq_nonneg ((a * c).z + (b * d).z)]
  have him_le : (imQuat (q₁ * q₂)).normSq ≤ 2 * ((a * d).normSq + (b * c).normSq) := by
    rw [him]; unfold SU2Quat.normSq; dsimp only
    nlinarith [sq_nonneg ((a * d).w - (b * c).w), sq_nonneg ((a * d).x - (b * c).x),
      sq_nonneg ((a * d).y - (b * c).y), sq_nonneg ((a * d).z - (b * c).z)]
  have hsq : qNorm2C (q₁ * q₂) ^ 2 ≤ (Real.sqrt 2 * qNorm2C q₁ * qNorm2C q₂) ^ 2 := by
    rw [qNorm2C_sq_eq_re_im, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      qNorm2C_sq_eq_re_im q₁, qNorm2C_sq_eq_re_im q₂]
    have h1 := SU2Quat.normSq_mul a c
    have h2 := SU2Quat.normSq_mul b d
    have h3 := SU2Quat.normSq_mul a d
    have h4 := SU2Quat.normSq_mul b c
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt 2 * qNorm2C q₁ * qNorm2C q₂ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (qNorm2C_nonneg q₁)) (qNorm2C_nonneg q₂)
  nlinarith [qNorm2C_nonneg (q₁ * q₂)]

/-- Sharp 2-norm coefficients for `su2ExpTermC d z` on `cLinkNorm z ≤ r ≤ 1/4`. -/
noncomputable def sharpComplexCoeff (d : Fin 5) : ℝ :=
  match d with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1 / 2
  | ⟨2, _⟩ => 1 / 8
  | ⟨3, _⟩ => 1 / 24
  | ⟨4, _⟩ => 1 / 192

theorem sharpComplexCoeff_nonneg (d : Fin 5) : 0 ≤ sharpComplexCoeff d := by
  fin_cases d <;> norm_num [sharpComplexCoeff]

/-- Sharp Euclidean-2-norm bound on `su2ExpTermC d z` for `cLinkNorm z ≤ r ≤ 1/4`. -/
theorem qNorm2C_su2ExpTermC_le (d : Fin 5) {z : Fin 3 → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hrq : r ≤ 1 / 4) (hz : cLinkNorm z ≤ r) :
    qNorm2C (su2ExpTermC d z) ≤ sharpComplexCoeff d * r ^ d.val := by
  have hr1 : r ≤ 1 := by linarith
  have hu : ‖cLinkSq z‖ ≤ r ^ 2 := le_trans (norm_cLinkSq_le z) (pow_le_pow_left₀ (cLinkNorm_nonneg z) hz 2)
  have hu1 : ‖cLinkSq z‖ ≤ 1 := by nlinarith
  have hclink_sq : cLinkNorm z ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 := by
    unfold cLinkNorm; exact Real.sq_sqrt (by positivity)
  fin_cases d
  · simp [su2ExpTermC, sharpComplexCoeff, qNorm2C]
  · simp only [sharpComplexCoeff]
    have hsq : qNorm2C (su2ExpTermC ⟨1, by omega⟩ z) ^ 2 = (1 / 2 : ℝ) ^ 2 * cLinkNorm z ^ 2 := by
      rw [qNorm2C_sq, hclink_sq]
      simp only [su2ExpTermC, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, norm_mul]
      norm_num; ring
    have hle : qNorm2C (su2ExpTermC ⟨1, by omega⟩ z) = (1 / 2 : ℝ) * cLinkNorm z := by
      have h1 : qNorm2C (su2ExpTermC ⟨1, by omega⟩ z) ^ 2 = ((1 / 2 : ℝ) * cLinkNorm z) ^ 2 := by
        rw [hsq]; ring
      nlinarith [qNorm2C_nonneg (su2ExpTermC ⟨1, by omega⟩ z), cLinkNorm_nonneg z]
    rw [hle]; simp only [pow_one]; linarith
  · simp only [sharpComplexCoeff]
    have hsq : qNorm2C (su2ExpTermC ⟨2, by omega⟩ z) = ‖cLinkSq z‖ / 8 := by
      unfold qNorm2C su2ExpTermC
      simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, norm_neg, norm_div]
      rw [Real.sqrt_sq (by positivity)]
      norm_num
    rw [hsq]; linarith
  · simp only [sharpComplexCoeff]
    have hrem := norm_sincHalfSq_rem_le hu1
    have hsq : qNorm2C (su2ExpTermC ⟨3, by omega⟩ z) =
        ‖sincHalfSq (cLinkSq z) - 1 / 2‖ * cLinkNorm z := by
      have h1 : qNorm2C (su2ExpTermC ⟨3, by omega⟩ z) ^ 2 =
          (‖sincHalfSq (cLinkSq z) - 1 / 2‖ * cLinkNorm z) ^ 2 := by
        rw [qNorm2C_sq, mul_pow, hclink_sq]
        simp only [su2ExpTermC, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, norm_mul]
        ring
      nlinarith [qNorm2C_nonneg (su2ExpTermC ⟨3, by omega⟩ z),
        mul_nonneg (norm_nonneg (sincHalfSq (cLinkSq z) - 1 / 2)) (cLinkNorm_nonneg z)]
    rw [hsq]
    calc ‖sincHalfSq (cLinkSq z) - 1 / 2‖ * cLinkNorm z
        ≤ (1 / 24 * ‖cLinkSq z‖) * r := mul_le_mul hrem hz (cLinkNorm_nonneg z) (by positivity)
      _ ≤ (1 / 24 * r ^ 2) * r := mul_le_mul_of_nonneg_right (by linarith) hr0
      _ = 1 / 24 * r ^ 3 := by ring
  · simp only [sharpComplexCoeff]
    have hrem := norm_cosHalfSq_rem_le hu1
    have hsq : qNorm2C (su2ExpTermC ⟨4, by omega⟩ z) =
        ‖cosHalfSq (cLinkSq z) - (1 - cLinkSq z / 8)‖ := by
      unfold qNorm2C su2ExpTermC
      simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      rw [Real.sqrt_sq (norm_nonneg _), show cosHalfSq (cLinkSq z) - 1 + cLinkSq z / 8 =
        cosHalfSq (cLinkSq z) - (1 - cLinkSq z / 8) by ring]
    rw [hsq]
    calc ‖cosHalfSq (cLinkSq z) - (1 - cLinkSq z / 8)‖
        ≤ 1 / 192 * ‖cLinkSq z‖ ^ 2 := hrem
      _ ≤ 1 / 192 * (r ^ 2) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by norm_num)
      _ = 1 / 192 * r ^ 4 := by ring

/-- Multi-index product of `sharpComplexCoeff`. -/
noncomputable def multiSharpComplexCoeff (d : Fin 4 → Fin 5) : ℝ :=
  ∏ k : Fin 4, sharpComplexCoeff (d k)

theorem multiSharpComplexCoeff_nonneg (d : Fin 4 → Fin 5) : 0 ≤ multiSharpComplexCoeff d :=
  Finset.prod_nonneg fun k _ => sharpComplexCoeff_nonneg (d k)

/-- Sharp per-term complex plaquette bound: `‖(plaquetteMultiTermC V d z).w‖ ≤ 3 * multiSharpComplexCoeff d * r^(multiDeg d)`. -/
theorem norm_plaquetteMultiTermC_w_le_sharp
    (V : Fin 4 → SU2Quat) (hV : ∀ k : Fin 4, (V k).IsUnit)
    (d : Fin 4 → Fin 5) {z : Fin 4 → Fin 3 → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hrq : r ≤ 1 / 4) (hz : ∀ k : Fin 4, cLinkNorm (z k) ≤ r) :
    ‖(plaquetteMultiTermC V d z).w‖ ≤ 3 * multiSharpComplexCoeff d * r ^ multiDeg d := by
  have h1 := norm_w_le_qNorm2C (plaquetteMultiTermC V d z)
  unfold plaquetteMultiTermC at h1
  set E0 := su2ExpTermC (d 0) (z 0)
  set E1 := su2ExpTermC (d 1) (z 1)
  set E2 := su2ExpTermC (d 2) (z 2)
  set E3 := su2ExpTermC (d 3) (z 3)
  have hV2c : (V 2).conj.IsUnit := by rw [SU2Quat.IsUnit, SU2Quat.normSq_conj]; exact hV 2
  have hV3c : (V 3).conj.IsUnit := by rw [SU2Quat.IsUnit, SU2Quat.normSq_conj]; exact hV 3
  have hq0 : qNorm2C (SU2QuatC.ofReal (V 0) * E0) = qNorm2C E0 := qNorm2C_mul_real_left (hV 0) E0
  have hq1 : qNorm2C (SU2QuatC.ofReal (V 1) * E1) = qNorm2C E1 := qNorm2C_mul_real_left (hV 1) E1
  have hq2 : qNorm2C (E2.conj * (SU2QuatC.ofReal (V 2)).conj) = qNorm2C E2 := by
    rw [← SU2QuatC.ofReal_conj, qNorm2C_mul_real_right _ hV2c, qNorm2C_conj]
  have hq3 : qNorm2C (E3.conj * (SU2QuatC.ofReal (V 3)).conj) = qNorm2C E3 := by
    rw [← SU2QuatC.ofReal_conj, qNorm2C_mul_real_right _ hV3c, qNorm2C_conj]
  have hm1 := qNorm2C_mul_le (SU2QuatC.ofReal (V 0) * E0) (SU2QuatC.ofReal (V 1) * E1)
  rw [hq0, hq1] at hm1
  have hm2 := qNorm2C_mul_le ((SU2QuatC.ofReal (V 0) * E0) * (SU2QuatC.ofReal (V 1) * E1))
    (E2.conj * (SU2QuatC.ofReal (V 2)).conj)
  rw [hq2] at hm2
  have hm3 := qNorm2C_mul_le
    (((SU2QuatC.ofReal (V 0) * E0) * (SU2QuatC.ofReal (V 1) * E1)) *
      (E2.conj * (SU2QuatC.ofReal (V 2)).conj))
    (E3.conj * (SU2QuatC.ofReal (V 3)).conj)
  rw [hq3] at hm3
  have hrt2_3 : (Real.sqrt 2) ^ 3 ≤ 3 := by
    have hsq : ((Real.sqrt 2) ^ 3) ^ 2 = 8 := by
      rw [show ((Real.sqrt 2) ^ 3) ^ 2 = (Real.sqrt 2 ^ 2) ^ 3 by ring,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [pow_nonneg (Real.sqrt_nonneg 2) 3]
  have hprod_q : qNorm2C (plaquetteMultiTermC V d z) ≤
      3 * (qNorm2C E0 * qNorm2C E1 * qNorm2C E2 * qNorm2C E3) := by
    unfold plaquetteMultiTermC
    have h2 : qNorm2C (((SU2QuatC.ofReal (V 0) * E0) * (SU2QuatC.ofReal (V 1) * E1)) *
        (E2.conj * (SU2QuatC.ofReal (V 2)).conj)) ≤
        (Real.sqrt 2) ^ 2 * (qNorm2C E0 * qNorm2C E1 * qNorm2C E2) := by
      calc qNorm2C _ ≤ Real.sqrt 2 * qNorm2C ((SU2QuatC.ofReal (V 0) * E0) * (SU2QuatC.ofReal (V 1) * E1)) * qNorm2C E2 := hm2
        _ ≤ Real.sqrt 2 * (Real.sqrt 2 * qNorm2C E0 * qNorm2C E1) * qNorm2C E2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 (Real.sqrt_nonneg _)) (qNorm2C_nonneg E2)
        _ = (Real.sqrt 2) ^ 2 * (qNorm2C E0 * qNorm2C E1 * qNorm2C E2) := by ring
    have h3 : qNorm2C ((((SU2QuatC.ofReal (V 0) * E0) * (SU2QuatC.ofReal (V 1) * E1)) *
        (E2.conj * (SU2QuatC.ofReal (V 2)).conj)) *
        (E3.conj * (SU2QuatC.ofReal (V 3)).conj)) ≤
        (Real.sqrt 2) ^ 3 * (qNorm2C E0 * qNorm2C E1 * qNorm2C E2 * qNorm2C E3) := by
      calc qNorm2C _ ≤ Real.sqrt 2 * _ * qNorm2C E3 := hm3
        _ ≤ Real.sqrt 2 * ((Real.sqrt 2) ^ 2 * (qNorm2C E0 * qNorm2C E1 * qNorm2C E2)) * qNorm2C E3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)) (qNorm2C_nonneg E3)
        _ = (Real.sqrt 2) ^ 3 * (qNorm2C E0 * qNorm2C E1 * qNorm2C E2 * qNorm2C E3) := by ring
    exact le_trans h3 (mul_le_mul_of_nonneg_right hrt2_3
      (mul_nonneg (mul_nonneg (mul_nonneg (qNorm2C_nonneg E0) (qNorm2C_nonneg E1)) (qNorm2C_nonneg E2))
        (qNorm2C_nonneg E3)))
  have he0 := qNorm2C_su2ExpTermC_le (d 0) hr0 hrq (hz 0)
  have he1 := qNorm2C_su2ExpTermC_le (d 1) hr0 hrq (hz 1)
  have he2 := qNorm2C_su2ExpTermC_le (d 2) hr0 hrq (hz 2)
  have he3 := qNorm2C_su2ExpTermC_le (d 3) hr0 hrq (hz 3)
  have hprod_e : qNorm2C E0 * qNorm2C E1 * qNorm2C E2 * qNorm2C E3 ≤
      multiSharpComplexCoeff d * r ^ multiDeg d := by
    have hnn0 : 0 ≤ sharpComplexCoeff (d 0) * r ^ (d 0).val :=
      mul_nonneg (sharpComplexCoeff_nonneg _) (pow_nonneg hr0 _)
    have hnn1 : 0 ≤ sharpComplexCoeff (d 1) * r ^ (d 1).val :=
      mul_nonneg (sharpComplexCoeff_nonneg _) (pow_nonneg hr0 _)
    have hnn2 : 0 ≤ sharpComplexCoeff (d 2) * r ^ (d 2).val :=
      mul_nonneg (sharpComplexCoeff_nonneg _) (pow_nonneg hr0 _)
    have h01 := mul_le_mul he0 he1 (qNorm2C_nonneg E1) hnn0
    have h012 := mul_le_mul h01 he2 (qNorm2C_nonneg E2) (mul_nonneg hnn0 hnn1)
    have h0123 := mul_le_mul h012 he3 (qNorm2C_nonneg E3) (mul_nonneg (mul_nonneg hnn0 hnn1) hnn2)
    refine le_trans h0123 ?_
    unfold multiSharpComplexCoeff multiDeg
    rw [Fin.prod_univ_four]
    simp only [pow_add]
    ring_nf; exact le_rfl
  exact le_trans h1 (le_trans hprod_q (by
    calc 3 * (qNorm2C E0 * qNorm2C E1 * qNorm2C E2 * qNorm2C E3)
        ≤ 3 * (multiSharpComplexCoeff d * r ^ multiDeg d) := mul_le_mul_of_nonneg_left hprod_e (by norm_num)
      _ = 3 * multiSharpComplexCoeff d * r ^ multiDeg d := by ring))

/-- Generating-polynomial sum identity for `multiSharpComplexCoeff`. -/
theorem sum_all_weighted_sharpComplexCoeff (t : ℝ) :
    (∑ d : Fin 4 → Fin 5, multiSharpComplexCoeff d * t ^ multiDeg d) =
      (∑ m : Fin 5, sharpComplexCoeff m * t ^ m.val) ^ 4 := by
  have hterm : ∀ d : Fin 4 → Fin 5,
      multiSharpComplexCoeff d * t ^ multiDeg d =
        ∏ k : Fin 4, (sharpComplexCoeff (d k) * t ^ (d k).val) := by
    intro d
    unfold multiSharpComplexCoeff multiDeg
    rw [Finset.prod_mul_distrib, Fin.prod_univ_four, Fin.prod_univ_four, pow_add, pow_add, pow_add]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin 4) (m : Fin 5) => sharpComplexCoeff m * t ^ m.val)]
  simp

/-- Exact generating-polynomial upper bound on degree `≥ 3` complex plaquette coefficients at `t = 1/4`:
    `∑_{deg ≥ 3} multiSharpComplexCoeff d * (1/4)^(deg - 3) ≤ 5 / 3`. -/
theorem sum_ge3_sharpComplexCoeff_quarter_le :
    (∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d),
      multiSharpComplexCoeff d * (1 / 4 : ℝ) ^ (multiDeg d - 3)) ≤ 5 / 3 := by
  set t : ℝ := 1 / 4
  set A := Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d)
  let mkIdx : Fin 5 → Fin 5 → Fin 5 → Fin 5 → (Fin 4 → Fin 5) :=
    fun a b c d => ![a, b, c, d]
  -- All 15 multi-indices with `multiDeg d ≤ 2` (1 of deg 0, 4 of deg 1, 10 of deg 2).
  let L : List (Fin 4 → Fin 5) :=
    [ mkIdx 0 0 0 0,
      mkIdx 1 0 0 0, mkIdx 0 1 0 0, mkIdx 0 0 1 0, mkIdx 0 0 0 1,
      mkIdx 2 0 0 0, mkIdx 0 2 0 0, mkIdx 0 0 2 0, mkIdx 0 0 0 2,
      mkIdx 1 1 0 0, mkIdx 1 0 1 0, mkIdx 1 0 0 1,
      mkIdx 0 1 1 0, mkIdx 0 1 0 1, mkIdx 0 0 1 1 ]
  have hnodup : L.Nodup := by decide
  set B : Finset (Fin 4 → Fin 5) := L.toFinset
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_right]
    intro d hd hA
    have hge3 : 3 ≤ multiDeg d := (Finset.mem_filter.mp hA).2
    simp only [B, L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> simp [multiDeg, mkIdx] at hge3
  have hle : (∑ d ∈ A ∪ B, multiSharpComplexCoeff d * t ^ multiDeg d) ≤
      ∑ d : Fin 4 → Fin 5, multiSharpComplexCoeff d * t ^ multiDeg d :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => Finset.mem_univ _)
      (fun d _ _ => mul_nonneg (multiSharpComplexCoeff_nonneg d) (pow_nonneg (by norm_num) _))
  rw [Finset.sum_union hdisj, sum_all_weighted_sharpComplexCoeff t] at hle
  have hB_sum : (∑ d ∈ B, multiSharpComplexCoeff d * t ^ multiDeg d) = 1 + 2 * t + 2 * t ^ 2 := by
    rw [show B = L.toFinset from rfl, List.sum_toFinset _ hnodup]
    dsimp only [L]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      multiSharpComplexCoeff, multiDeg, mkIdx, Fin.prod_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      sharpComplexCoeff]
    norm_num [t]
  have hP : (∑ m : Fin 5, sharpComplexCoeff m * t ^ m.val) = 18571 / 16384 := by
    rw [Fin.sum_univ_five]; norm_num [sharpComplexCoeff, t]
  have hA_mul : (∑ d ∈ A, multiSharpComplexCoeff d * t ^ multiDeg d) =
      t ^ 3 * (∑ d ∈ A, multiSharpComplexCoeff d * t ^ (multiDeg d - 3)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hge3 : 3 ≤ multiDeg d := (Finset.mem_filter.mp hd).2
    have hpow : t ^ multiDeg d = t ^ 3 * t ^ (multiDeg d - 3) := by
      rw [← pow_add, Nat.add_sub_of_le hge3]
    rw [hpow]; ring
  rw [hB_sum, hP, hA_mul] at hle
  dsimp only [t] at hle ⊢
  linarith

/-- **Sharp Complexified Single-Plaquette Remainder Bound (`5 * r³`, `125×` tighter than `625 * r³`!):** -/
theorem norm_wilsonPlaquetteRemC_le_sharp
    (V : Fin 4 → SU2Quat) (hV : ∀ k : Fin 4, (V k).IsUnit)
    {z : Fin 4 → Fin 3 → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hrq : r ≤ 1 / 4) (hz : ∀ k : Fin 4, cLinkNorm (z k) ≤ r) :
    ‖wilsonPlaquetteRemC V z‖ ≤ 5 * r ^ 3 := by
  unfold wilsonPlaquetteRemC
  rw [norm_neg]
  calc ‖∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d),
          (plaquetteMultiTermC V d z).w‖
      ≤ ∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d),
          ‖(plaquetteMultiTermC V d z).w‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d),
          3 * multiSharpComplexCoeff d * r ^ multiDeg d :=
        Finset.sum_le_sum fun d _ => norm_plaquetteMultiTermC_w_le_sharp V hV d hr0 hrq hz
    _ ≤ ∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d),
          3 * r ^ 3 * (multiSharpComplexCoeff d * (1 / 4 : ℝ) ^ (multiDeg d - 3)) := by
        apply Finset.sum_le_sum
        intro d hd
        have hge3 : 3 ≤ multiDeg d := (Finset.mem_filter.mp hd).2
        have hpow : r ^ multiDeg d = r ^ 3 * r ^ (multiDeg d - 3) := by
          rw [← pow_add, Nat.add_sub_of_le hge3]
        rw [hpow]
        have hle := pow_le_pow_left₀ hr0 hrq (multiDeg d - 3)
        have hm := mul_le_mul_of_nonneg_left hle (multiSharpComplexCoeff_nonneg d)
        have h3 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3 * r ^ 3)
        linarith
    _ = 3 * r ^ 3 * ∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d),
          multiSharpComplexCoeff d * (1 / 4 : ℝ) ^ (multiDeg d - 3) := by
        rw [← Finset.mul_sum]
    _ ≤ 3 * r ^ 3 * (5 / 3) :=
        mul_le_mul_of_nonneg_left sum_ge3_sharpComplexCoeff_quarter_le (by positivity)
    _ = 5 * r ^ 3 := by ring

/-- **Sharp Complexified Cell Action Remainder Bound (`1350 * β * r³`, `125×` tighter than `168750 * β * r³`!):** -/
theorem norm_cellWilsonActionRemC_le_sharp
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β r : ℝ} (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hrq : r ≤ 1 / 4)
    (z : Fin 45 → Fin 3 → ℂ) (hz : ∀ i : Fin 45, cLinkNorm (z i) ≤ r) :
    ‖cellWilsonActionRemC S β z‖ ≤ 1350 * β * r ^ 3 := by
  unfold cellWilsonActionRemC
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ]
  have hplaq : ∀ p : P, ‖wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖ ≤
      5 * (∑ k : Fin 4, cLinkNorm (cellPlaqFluctC S p z k) ^ 3) := by
    intro p
    set w := cellPlaqFluctC S p z
    set M : ℝ := max (max (cLinkNorm (w 0)) (cLinkNorm (w 1))) (max (cLinkNorm (w 2)) (cLinkNorm (w 3)))
    have hM0 : 0 ≤ M := le_trans (cLinkNorm_nonneg (w 0)) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hw_le : ∀ k : Fin 4, cLinkNorm (w k) ≤ r := fun k => by
      dsimp only [w]; unfold cellPlaqFluctC
      cases S.edge p k with
      | none => simp [cLinkNorm]; exact hr0
      | some i => exact hz i
    have hMq : M ≤ 1 / 4 := le_trans (max_le (max_le (hw_le 0) (hw_le 1)) (max_le (hw_le 2) (hw_le 3))) hrq
    have hwM : ∀ k : Fin 4, cLinkNorm (w k) ≤ M := fun k => by
      fin_cases k
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hM3 : M ^ 3 ≤ ∑ k : Fin 4, cLinkNorm (w k) ^ 3 := by
      rw [Fin.sum_univ_four]
      have h0 := pow_nonneg (cLinkNorm_nonneg (w 0)) 3
      have h1 := pow_nonneg (cLinkNorm_nonneg (w 1)) 3
      have h2 := pow_nonneg (cLinkNorm_nonneg (w 2)) 3
      have h3 := pow_nonneg (cLinkNorm_nonneg (w 3)) 3
      rcases max_choice (max (cLinkNorm (w 0)) (cLinkNorm (w 1))) (max (cLinkNorm (w 2)) (cLinkNorm (w 3))) with ha | ha
      · rcases max_choice (cLinkNorm (w 0)) (cLinkNorm (w 1)) with hb | hb
        · have : M = cLinkNorm (w 0) := ha.trans hb; rw [this]; linarith
        · have : M = cLinkNorm (w 1) := ha.trans hb; rw [this]; linarith
      · rcases max_choice (cLinkNorm (w 2)) (cLinkNorm (w 3)) with hb | hb
        · have : M = cLinkNorm (w 2) := ha.trans hb; rw [this]; linarith
        · have : M = cLinkNorm (w 3) := ha.trans hb; rw [this]; linarith
    exact le_trans (norm_wilsonPlaquetteRemC_le_sharp (S.bg p) (S.bg_isUnit p) hM0 hMq hwM)
      (mul_le_mul_of_nonneg_left hM3 (by norm_num))
  have hinc : (∑ p : P, ∑ k : Fin 4, cLinkNorm (cellPlaqFluctC S p z k) ^ 3) ≤
      6 * (∑ i : Fin 45, cLinkNorm (z i) ^ 3) := by
    have hprod : (∑ p : P, ∑ k : Fin 4, cLinkNorm (cellPlaqFluctC S p z k) ^ 3) =
        ∑ pk : P × Fin 4, cLinkNorm (cellPlaqFluctC S pk.1 z pk.2) ^ 3 :=
      (Fintype.sum_prod_type (fun pk : P × Fin 4 => cLinkNorm (cellPlaqFluctC S pk.1 z pk.2) ^ 3)).symm
    rw [hprod]
    have hterm : ∀ pk : P × Fin 4,
        cLinkNorm (cellPlaqFluctC S pk.1 z pk.2) ^ 3 =
          ∑ i : Fin 45, if S.edge pk.1 pk.2 = some i then cLinkNorm (z i) ^ 3 else 0 := by
      intro ⟨p, k⟩
      unfold cellPlaqFluctC
      cases h : S.edge p k with
      | none => simp [cLinkNorm]
      | some i => simp
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast S.incidence_le_six i)
      (pow_nonneg (cLinkNorm_nonneg (z i)) 3)
  have hsum45 : (∑ i : Fin 45, cLinkNorm (z i) ^ 3) ≤ 45 * r ^ 3 := by
    calc (∑ i : Fin 45, cLinkNorm (z i) ^ 3)
        ≤ ∑ _i : Fin 45, r ^ 3 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (cLinkNorm_nonneg (z i)) (hz i) 3
      _ = 45 * r ^ 3 := by simp
  have hsum_all : ‖∑ p : P, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖ ≤ 1350 * r ^ 3 := by
    calc ‖∑ p : P, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖
        ≤ ∑ p : P, ‖wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖ := norm_sum_le _ _
      _ ≤ ∑ p : P, 5 * (∑ k : Fin 4, cLinkNorm (cellPlaqFluctC S p z k) ^ 3) :=
          Finset.sum_le_sum fun p _ => hplaq p
      _ = 5 * (∑ p : P, ∑ k : Fin 4, cLinkNorm (cellPlaqFluctC S p z k) ^ 3) := by rw [← Finset.mul_sum]
      _ ≤ 5 * (6 * (45 * r ^ 3)) := by linarith
      _ = 1350 * r ^ 3 := by ring
  calc β * ‖∑ p : P, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖
      ≤ β * (1350 * r ^ 3) := mul_le_mul_of_nonneg_left hsum_all hβ
    _ = 1350 * β * r ^ 3 := by ring

/-! ## Section 4: Compressed All-Order Haar-Weighted Vertex Derivative Bounds (`10⁴⁹` → `5 × 10⁶` / `5 × 10¹²`) -/

/-- **Compressed All-45-Link Mixed Partial Derivative Bound (`M_full = 6, C_full = 1/2`, `β ≥ 5 × 10¹²`):**
    Compresses Wave 5's `β ≥ 1350000⁸ ≈ 1.1 × 10⁴⁹` by **`2.2 × 10³⁶×`** (36.3 orders of magnitude!)
    for arbitrary `k`-tuples of 45-link unit directions `v : Fin k → CellFluct` on
    `Ω_sf(sharpCutoff 1 β)`. -/
theorem abs_iteratedFDeriv_haarBoltzmann_rescaled_le_sharp
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β : ℝ} (hβ : 5 * (10 : ℝ) ^ 12 ≤ β)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain (sharpCutoff 1 β))
    {k : ℕ} {v : Fin k → CellFluct}
    (hv : ∀ j : Fin k, ∀ i : Fin 45, linkNorm (v j i) ≤ 1) :
    |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v| ≤
      6 * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) := by
  set β₀ : ℝ := 5 * (10 : ℝ) ^ 12
  have h27 : 27 ≤ β₀ := by dsimp only [β₀]; norm_num
  have hβp : 0 < β := by linarith
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβp
  have hlog₀ : Real.log β₀ ≤ 31 := by
    have h243 : β₀ ≤ (2 : ℝ) ^ 43 := by dsimp only [β₀]; norm_num
    have h := log_le_of_le_two_pow (by positivity : 0 < β₀) h243
    exact le_trans h (by norm_num)
  -- Step 1: 1D rescaled ray bound on `Metric.sphere 0 6` gives `6 * (1 / 6) ^ k * k!`.
  have hray1d : ∀ w : CellFluct, (∀ i : Fin 45, linkNorm (w i) ≤ 1) →
      |iteratedDeriv k (fun t : ℝ => cellWilsonHaarWeight S β (a + (t / Real.sqrt β) • w)) 0| ≤
        6 * (1 / 6 : ℝ) ^ k * (k.factorial : ℝ) := by
    intro w hw
    set F : ℂ → ℂ := fun ζ =>
      cellWilsonHaarWeightC S β (fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w i j : ℂ))
    have hF_diff : Differentiable ℂ F := by
      have hcomp : F = (fun z : ℂ => cellWilsonHaarWeightC S β
          (fun i j => (a i j : ℂ) + z * (w i j : ℂ))) ∘ (fun ζ : ℂ => ζ / (Real.sqrt β : ℂ)) := rfl
      rw [hcomp]
      exact (differentiable_cellWilsonHaarWeightC_ray S β a w).comp (differentiable_id.div_const _)
    have hfg : ∀ t : ℝ, F (t : ℂ) =
        ((cellWilsonHaarWeight S β (a + (t / Real.sqrt β) • w) : ℝ) : ℂ) := fun t => by
      dsimp only [F]
      have hrew : (fun i j => (a i j : ℂ) + ((t : ℂ) / (Real.sqrt β : ℂ)) * (w i j : ℂ)) =
          fun i j => (((a + (t / Real.sqrt β) • w) i j : ℝ) : ℂ) := by
        funext i j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hrew, cellWilsonHaarWeightC_ofReal]
    have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) 6, ‖F ζ‖ ≤ 6 := by
      intro ζ hζ
      have hζ6 : ‖ζ‖ = 6 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hnorm_div : ‖ζ / (Real.sqrt β : ℂ)‖ = 6 / Real.sqrt β := by
        rw [norm_div, hζ6, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrt_pos]
      set r : ℝ := sharpCutoff 1 β + 6 / Real.sqrt β
      have hr0 : 0 ≤ r := add_nonneg (sharpCutoff_nonneg (by norm_num)) (by positivity)
      have hδ_le : sharpCutoff 1 β ≤ sharpCutoff 1 β₀ := sharpCutoff_le_of_le (by norm_num) h27 hβ
      have hδ0_le : sharpCutoff 1 β₀ ≤ 1 / 100000 := by
        have hsq : sharpCutoff 1 β₀ ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 := by
          unfold sharpCutoff
          rw [one_mul, Real.sq_sqrt (div_nonneg (Real.log_nonneg (by dsimp only [β₀]; norm_num)) (by positivity))]
          have h1 : Real.log β₀ / β₀ ≤ 31 / β₀ := div_le_div_of_nonneg_right hlog₀ (by positivity)
          have h2 : 31 / β₀ ≤ (1 / 100000 : ℝ) ^ 2 := by dsimp only [β₀]; norm_num
          linarith
        nlinarith [sharpCutoff_nonneg (c := 1) (β := β₀) (by norm_num)]
      have h6rt_le : 6 / Real.sqrt β ≤ 1 / 100000 := by
        have hrt_ge : 600000 ≤ Real.sqrt β := by
          have h1 : (600000 : ℝ) ^ 2 ≤ β₀ := by dsimp only [β₀]; norm_num
          have h2 : (600000 : ℝ) ^ 2 ≤ β := le_trans h1 hβ
          calc (600000 : ℝ) = Real.sqrt (600000 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt β := Real.sqrt_le_sqrt h2
        rw [div_le_iff₀ hrt_pos]; linarith
      have hr100 : r ≤ 1 / 100 :=
        le_trans (add_le_add (le_trans hδ_le hδ0_le) h6rt_le) (by norm_num)
      have hrq : r ≤ 1 / 4 := by linarith
      have hz : ∀ i : Fin 45,
          cLinkNorm (fun j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w i j : ℂ)) ≤ r := by
        intro i
        have h1 := cLinkNorm_ray_le (a i) (w i) (ζ / (Real.sqrt β : ℂ))
        rw [hnorm_div] at h1
        have h2 := mul_le_mul_of_nonneg_left (hw i) (by positivity : 0 ≤ 6 / Real.sqrt β)
        dsimp only [r]; linarith [ha i]
      have hhaar : ‖cellHaarJacobianC (fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w i j : ℂ))‖ ≤ 2 :=
        norm_cellHaarJacobianC_le (fun i => le_trans (hz i) hr100)
      have hrem := norm_cellWilsonActionRemC_le_sharp S hβp.le hr0 hrq _ hz
      -- Bound `1350 * β * r^3 ≤ 1` using `r = (√(log β) + 6) / √β` and `log β / β^(1/3) ≤ log β₀ / β₀^(1/3)`.
      have hrem_le1 : ‖cellWilsonActionRemC S β
          (fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w i j : ℂ))‖ ≤ 1 := by
        -- Use `(x + y)^3 ≤ 4 * (x^3 + y^3)` for `x, y ≥ 0`!
        have hr3_split : β * r ^ 3 ≤ 4 * (β * sharpCutoff 1 β ^ 3 + 216 / Real.sqrt β) := by
          dsimp only [r]
          set x := sharpCutoff 1 β
          set y := 6 / Real.sqrt β
          have hx0 : 0 ≤ x := sharpCutoff_nonneg (by norm_num)
          have hy0 : 0 ≤ y := by positivity
          have hxy : (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
            have h1 : 3 * x * y * (x + y) ≤ 3 * (x ^ 3 + y ^ 3) := by
              nlinarith [sq_nonneg (x - y)]
            nlinarith
          have hy3 : β * y ^ 3 = 216 / Real.sqrt β := by
            dsimp only [y]
            rw [div_pow, show (Real.sqrt β) ^ 3 = β * Real.sqrt β by
              rw [pow_succ, Real.sq_sqrt hβp.le]]
            field_simp [hβp.ne', hrt_pos.ne']
            norm_num
          have hm := mul_le_mul_of_nonneg_left hxy hβp.le
          linarith
        have hbd3 : β * sharpCutoff 1 β ^ 3 ≤ 1 / 12000 := by
          have hmono := beta_mul_sharpCutoff_cube_le (c := 1) (by norm_num) h27 hβ
          have hβ₀1 : 1 ≤ β₀ := by linarith
          have hsq : (β₀ * sharpCutoff 1 β₀ ^ 3) ^ 2 ≤ (1 / 12000 : ℝ) ^ 2 := by
            have heq : (β₀ * sharpCutoff 1 β₀ ^ 3) ^ 2 = (Real.log β₀) ^ 3 / β₀ := by
              unfold sharpCutoff
              have hs := Real.sq_sqrt (div_nonneg (Real.log_nonneg hβ₀1) (by positivity : 0 ≤ β₀))
              have h3 : (Real.sqrt (Real.log β₀ / β₀) ^ 3) ^ 2 = (Real.log β₀ / β₀) ^ 3 := by
                rw [show (Real.sqrt (Real.log β₀ / β₀) ^ 3) ^ 2 =
                  (Real.sqrt (Real.log β₀ / β₀) ^ 2) ^ 3 by ring, hs]
              rw [one_mul, mul_pow, h3, div_pow]
              have hβ₀ne : β₀ ≠ 0 := by positivity
              field_simp [hβ₀ne]
            rw [heq]
            have h1 : (Real.log β₀) ^ 3 / β₀ ≤ 31 ^ 3 / β₀ :=
              div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (Real.log_nonneg (by dsimp only [β₀]; norm_num)) hlog₀ 3) (by positivity)
            have h2 : (31 : ℝ) ^ 3 / β₀ ≤ (1 / 12000 : ℝ) ^ 2 := by dsimp only [β₀]; norm_num
            linarith
          have hnn0 : 0 ≤ β₀ * sharpCutoff 1 β₀ ^ 3 :=
            mul_nonneg (by positivity) (pow_nonneg (sharpCutoff_nonneg (by norm_num)) 3)
          have hle0 : β₀ * sharpCutoff 1 β₀ ^ 3 ≤ 1 / 12000 := by nlinarith
          exact le_trans hmono hle0
        have h216 : 216 / Real.sqrt β ≤ 1 / 10000 := by
          have hrt_ge : 2160000 ≤ Real.sqrt β := by
            have : (2160000 : ℝ) ^ 2 ≤ β := by
              have : (2160000 : ℝ) ^ 2 ≤ β₀ := by dsimp only [β₀]; norm_num
              linarith
            calc (2160000 : ℝ) = Real.sqrt (2160000 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
              _ ≤ Real.sqrt β := Real.sqrt_le_sqrt this
          rw [div_le_iff₀ hrt_pos]; linarith
        linarith
      have hexp : ‖Complex.exp (-(cellWilsonActionRemC S β
          (fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w i j : ℂ))))‖ ≤ 3 := by
        rw [Complex.norm_exp]
        have hre : (-(cellWilsonActionRemC S β
            (fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w i j : ℂ)))).re ≤ 1 :=
          le_trans (Complex.re_le_norm _) (by rw [norm_neg]; exact hrem_le1)
        exact le_trans (Real.exp_le_exp.mpr hre) exp_one_le_three
      dsimp only [F, cellWilsonHaarWeightC]
      rw [norm_mul]
      calc ‖cellHaarJacobianC _‖ * ‖Complex.exp _‖
          ≤ 2 * 3 := mul_le_mul hhaar hexp (norm_nonneg _) (by norm_num)
        _ = 6 := by norm_num
    exact abs_iteratedDeriv_real_le_of_entire hF_diff hfg (by norm_num : (0 : ℝ) < 6) hbound k
  -- Step 2: Lift via `abs_iteratedFDeriv_le_of_ray_bound` to the rescaled function `g(x) = W(a + (1/√β) • x)`.
  set g : CellFluct → ℝ := fun x => cellWilsonHaarWeight S β (a + (1 / Real.sqrt β) • x)
  have hg_cd : ContDiff ℝ ω g :=
    (contDiff_cellWilsonHaarWeight S β).comp
      (contDiff_const.add ((contDiff_const : ContDiff ℝ ω (fun _ : CellFluct => (1 / Real.sqrt β))).smul contDiff_id))
  have hg_fderiv : iteratedFDeriv ℝ k g 0 v =
      (1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v := by
    let L : CellFluct →L[ℝ] CellFluct := (1 / Real.sqrt β) • ContinuousLinearMap.id ℝ CellFluct
    have hcomp : g = (fun x => cellWilsonHaarWeight S β (a + x)) ∘ L := by
      funext x; simp [g, L]
    rw [hcomp]
    have hf_add : ContDiff ℝ ω (fun x : CellFluct => cellWilsonHaarWeight S β (a + x)) :=
      (contDiff_cellWilsonHaarWeight S β).comp (contDiff_const.add contDiff_id)
    have h1 := L.iteratedFDeriv_comp_right hf_add (0 : CellFluct) (i := k) (le_top : (k : WithTop ℕ∞) ≤ ω)
    rw [h1]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, L,
      smul_apply, ContinuousLinearMap.id_apply]
    rw [iteratedFDeriv_comp_add_left k a (0 : CellFluct), add_zero]
    rw [(iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a).map_smul_univ (fun _ => 1 / Real.sqrt β) v]
    simp [Finset.prod_const]
  rw [← hg_fderiv]
  have hlift := abs_iteratedFDeriv_le_of_ray_bound hg_cd (a := 0) (v := v)
    (by norm_num : (0 : ℝ) ≤ 6) (by norm_num : (0 : ℝ) < 6)
    (fun hk => by
      subst hk
      have h0 := hray1d 0 (fun _ => by simp [linkNorm])
      simpa [g, iteratedDeriv_zero] using h0)
    (fun hk ε => by
      have hrew : (fun t : ℝ => g (0 + t • (((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j))) =
          fun t : ℝ => cellWilsonHaarWeight S β
            (a + (t / Real.sqrt β) • (((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j)) := by
        funext t
        dsimp only [g]
        rw [zero_add, smul_smul, show (1 / Real.sqrt β) * t = t / Real.sqrt β by ring]
      rw [hrew]
      exact hray1d _ (linkNorm_rademacher_avg_le_one hk hv ε))
  simpa [show (3 : ℝ) / 6 = 1 / 2 by norm_num] using hlift

/-- **Single-Link Local Splitting & Compressed 1D Coordinate/Single-Link Derivative Bound
    (`M_vert = 54, C_vert = 1 / 2`, `β ≥ 5 × 10⁶` — `2.2 × 10⁴²×` = 42.3 orders of magnitude compression!):**
    For any direction `v : CellFluct` supported on a SINGLE link `i₀ : Fin 45`
    (`∀ i ≠ i₀, v i = 0`, `linkNorm (v i₀) ≤ 1` — in particular ANY coordinate basis vector
    `cellCoordBasis (i₀, c)`!), only the `≤ 6` plaquettes incident to `i₀` vary in `ζ`.
    On `Ω_sf(sharpCutoff (1/2) β)` for ALL **`β ≥ 5 × 10⁶`**:
      `|iteratedDeriv k (fun t => cellWilsonHaarWeight S β (a + (t / √β) • v)) 0| ≤ 54 * (1 / 2)^k * k!`. -/
theorem abs_iteratedDeriv_singleLink_haarBoltzmann_rescaled_le_sharp
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P)
    {β : ℝ} (hβ : 5 * (10 : ℝ) ^ 6 ≤ β)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain (sharpCutoff (1 / 2) β))
    (i₀ : Fin 45) {v : CellFluct}
    (hv_supp : ∀ i : Fin 45, i ≠ i₀ → v i = 0)
    (hv_norm : linkNorm (v i₀) ≤ 1)
    (k : ℕ) :
    |iteratedDeriv k (fun t : ℝ => cellWilsonHaarWeight S β (a + (t / Real.sqrt β) • v)) 0| ≤
      54 * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) := by
  set β₀ : ℝ := 5 * (10 : ℝ) ^ 6
  have h27 : 27 ≤ β₀ := by dsimp only [β₀]; norm_num
  have hβp : 0 < β := by linarith
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβp
  have hlog₀ : Real.log β₀ ≤ 17 := by
    have h223 : β₀ ≤ (2 : ℝ) ^ 23 := by dsimp only [β₀]; norm_num
    have h := log_le_of_le_two_pow (by positivity : 0 < β₀) h223
    exact le_trans h (by norm_num)
  set F : ℂ → ℂ := fun ζ =>
    cellWilsonHaarWeightC S β (fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (v i j : ℂ))
  have hF_diff : Differentiable ℂ F := by
    have hcomp : F = (fun z : ℂ => cellWilsonHaarWeightC S β
        (fun i j => (a i j : ℂ) + z * (v i j : ℂ))) ∘ (fun ζ : ℂ => ζ / (Real.sqrt β : ℂ)) := rfl
    rw [hcomp]
    exact (differentiable_cellWilsonHaarWeightC_ray S β a v).comp (differentiable_id.div_const _)
  have hfg : ∀ t : ℝ, F (t : ℂ) =
      ((cellWilsonHaarWeight S β (a + (t / Real.sqrt β) • v) : ℝ) : ℂ) := fun t => by
    dsimp only [F]
    have hrew : (fun i j => (a i j : ℂ) + ((t : ℂ) / (Real.sqrt β : ℂ)) * (v i j : ℂ)) =
        fun i j => (((a + (t / Real.sqrt β) • v) i j : ℝ) : ℂ) := by
      funext i j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrew, cellWilsonHaarWeightC_ofReal]
  have hv_all : ∀ i : Fin 45, linkNorm (v i) ≤ 1 := by
    intro i
    by_cases hi : i = i₀
    · subst hi; exact hv_norm
    · rw [hv_supp i hi]; simp [linkNorm]
  have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) 2, ‖F ζ‖ ≤ 54 := by
    intro ζ hζ
    have hζ2 : ‖ζ‖ = 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hnorm_div : ‖ζ / (Real.sqrt β : ℂ)‖ = 2 / Real.sqrt β := by
      rw [norm_div, hζ2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrt_pos]
    set δ : ℝ := sharpCutoff (1 / 2) β
    have hδ0 : 0 ≤ δ := sharpCutoff_nonneg (by norm_num)
    have hδ_le : δ ≤ sharpCutoff (1 / 2) β₀ := sharpCutoff_le_of_le (by norm_num) h27 hβ
    have hδ0_le : sharpCutoff (1 / 2) β₀ ≤ 1 / 1000 := by
      have hsq : sharpCutoff (1 / 2) β₀ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
        unfold sharpCutoff
        rw [mul_pow, Real.sq_sqrt (div_nonneg (Real.log_nonneg (by dsimp only [β₀]; norm_num)) (by positivity))]
        have h1 : Real.log β₀ / β₀ ≤ 17 / β₀ := div_le_div_of_nonneg_right hlog₀ (by positivity)
        have h2 : (1 / 2 : ℝ) ^ 2 * (17 / β₀) ≤ (1 / 1000 : ℝ) ^ 2 := by dsimp only [β₀]; norm_num
        linarith
      nlinarith [sharpCutoff_nonneg (c := 1 / 2) (β := β₀) (by norm_num)]
    have hδq : δ ≤ 1 / 4 := by linarith
    have h2rt_le : 2 / Real.sqrt β ≤ 1 / 1000 := by
      have hrt_ge : 2000 ≤ Real.sqrt β := by
        have : (2000 : ℝ) ^ 2 ≤ β := by linarith
        calc (2000 : ℝ) = Real.sqrt (2000 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt β := Real.sqrt_le_sqrt this
      rw [div_le_iff₀ hrt_pos]; linarith
    set r : ℝ := δ + 2 / Real.sqrt β
    have hr0 : 0 ≤ r := add_nonneg hδ0 (by positivity)
    have hr100 : r ≤ 1 / 100 := by dsimp only [r]; linarith
    have hrq : r ≤ 1 / 4 := by linarith
    set z : Fin 45 → Fin 3 → ℂ := fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (v i j : ℂ)
    have hz : ∀ i : Fin 45, cLinkNorm (z i) ≤ r := by
      intro i
      have h1 := cLinkNorm_ray_le (a i) (v i) (ζ / (Real.sqrt β : ℂ))
      rw [hnorm_div] at h1
      have h2 := mul_le_mul_of_nonneg_left (hv_all i) (by positivity : 0 ≤ 2 / Real.sqrt β)
      dsimp only [r, z]; linarith [ha i]
    have hhaar : ‖cellHaarJacobianC z‖ ≤ 2 :=
      norm_cellHaarJacobianC_le (fun i => le_trans (hz i) hr100)
    -- Split `cellWilsonActionRemC S β z` into plaquettes incident to `i₀` (≤ 6) vs non-incident (real & constant in ζ!).
    set P_inc : Finset P := Finset.univ.filter (fun p : P => ∃ m : Fin 4, S.edge p m = some i₀)
    set P_rest : Finset P := Finset.univ.filter (fun p : P => ¬ ∃ m : Fin 4, S.edge p m = some i₀)
    have hsplit_sum : (∑ p : P, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)) =
        (∑ p ∈ P_inc, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)) +
        (∑ p ∈ P_rest, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : P => ∃ m : Fin 4, S.edge p m = some i₀)]
    -- On `P_rest`, `cellPlaqFluctC S p z` agrees with the REAL `a` (since `v i = 0` for `i ≠ i₀`)!
    have hrest_eq : ∀ p ∈ P_rest,
        wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z) =
          ((wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a) : ℝ) : ℂ) := by
      intro p hp
      have hno : ∀ m : Fin 4, S.edge p m ≠ some i₀ := by
        intro m hm
        exact (Finset.mem_filter.mp hp).2 ⟨m, hm⟩
      have hfl : cellPlaqFluctC S p z = fun m j => (cellPlaqFluct S p a m j : ℂ) := by
        funext m j
        unfold cellPlaqFluctC cellPlaqFluct
        cases hedge : S.edge p m with
        | none => simp
        | some i =>
          have hne : i ≠ i₀ := fun heq => hno m (heq ▸ hedge)
          have hv0 : v i j = 0 := congr_fun (hv_supp i hne) j
          simp [z, hv0]
      rw [hfl, wilsonPlaquetteRemC_ofReal]
    -- Bound `β * δ^3 ≤ 1 / 250` on `β ≥ 5 × 10^6`:
    have hβδ3 : β * δ ^ 3 ≤ 1 / 250 := by
      have hmono := beta_mul_sharpCutoff_cube_le (c := 1 / 2) (by norm_num) h27 hβ
      have hβ₀1 : 1 ≤ β₀ := by linarith
      have hsq : (β₀ * sharpCutoff (1 / 2) β₀ ^ 3) ^ 2 ≤ (1 / 250 : ℝ) ^ 2 := by
        have heq : (β₀ * sharpCutoff (1 / 2) β₀ ^ 3) ^ 2 = (1 / 2 : ℝ) ^ 6 * ((Real.log β₀) ^ 3 / β₀) := by
          unfold sharpCutoff
          have hs := Real.sq_sqrt (div_nonneg (Real.log_nonneg hβ₀1) (by positivity : 0 ≤ β₀))
          have h3 : (Real.sqrt (Real.log β₀ / β₀) ^ 3) ^ 2 = (Real.log β₀ / β₀) ^ 3 := by
            rw [show (Real.sqrt (Real.log β₀ / β₀) ^ 3) ^ 2 =
              (Real.sqrt (Real.log β₀ / β₀) ^ 2) ^ 3 by ring, hs]
          rw [show (β₀ * ((1 / 2 : ℝ) * Real.sqrt (Real.log β₀ / β₀)) ^ 3) ^ 2 =
              β₀ ^ 2 * (1 / 2 : ℝ) ^ 6 * (Real.sqrt (Real.log β₀ / β₀) ^ 3) ^ 2 by ring, h3, div_pow]
          have hβ₀ne : β₀ ≠ 0 := by positivity
          field_simp [hβ₀ne]
        rw [heq]
        have h1 : (Real.log β₀) ^ 3 / β₀ ≤ 17 ^ 3 / β₀ :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Real.log_nonneg (by dsimp only [β₀]; norm_num)) hlog₀ 3) (by positivity)
        have h2 : (1 / 2 : ℝ) ^ 6 * ((17 : ℝ) ^ 3 / β₀) ≤ (1 / 250 : ℝ) ^ 2 := by
          dsimp only [β₀]; norm_num
        linarith
      have hnn0 : 0 ≤ β₀ * sharpCutoff (1 / 2) β₀ ^ 3 :=
        mul_nonneg (by positivity) (pow_nonneg (sharpCutoff_nonneg (by norm_num)) 3)
      have hle0 : β₀ * sharpCutoff (1 / 2) β₀ ^ 3 ≤ 1 / 250 := by nlinarith
      exact le_trans hmono hle0
    -- Bound the real non-incident sum by `≤ 2`:
    have hrest_bound : ‖(β : ℂ) * ∑ p ∈ P_rest, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖ ≤ 2 := by
      rw [Finset.sum_congr rfl hrest_eq, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hβp.le]
      have hsum_abs : |∑ p ∈ P_rest, wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a)| ≤
          ∑ p : P, |wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a)| := by
        calc |∑ p ∈ P_rest, wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a)|
            ≤ ∑ p ∈ P_rest, |wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p : P, |wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a)| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      have hplaq_abs : ∀ p : P, |wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a)| ≤
          (7 / 5 : ℝ) * (∑ m : Fin 4, linkNorm (cellPlaqFluct S p a m) ^ 3) +
          (7 / 10 : ℝ) * (∑ m : Fin 4, linkNorm (cellPlaqFluct S p a m) ^ 4) := by
        intro p
        rw [wilsonPlaquetteRem_eq_odd_add_even]
        have hodd := abs_wilsonPlaquetteRemOdd_le_tight (S.bg p) (S.bg_isUnit p) (cellPlaqFluct S p a)
          (fun m => le_trans (linkNorm_cellPlaqFluct_le S p hδ0 ha m) hδq)
        have heven := abs_wilsonPlaquetteRemEven_le_tight (S.bg p) (S.bg_isUnit p) (cellPlaqFluct S p a)
          (fun m => le_trans (linkNorm_cellPlaqFluct_le S p hδ0 ha m) hδq)
        linarith [abs_add_le (wilsonPlaquetteRemOdd (S.bg p) (cellPlaqFluct S p a))
          (wilsonPlaquetteRemEven (S.bg p) (cellPlaqFluct S p a))]
      have hsum_all : (∑ p : P, |wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a)|) ≤
          (42 / 5 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 3) +
          (21 / 5 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 4) := by
        have h1 := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hplaq_abs p)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
        have h3 := sum_plaq_linkNorm_pow_le S 3 (by omega) a
        have h4 := sum_plaq_linkNorm_pow_le S 4 (by omega) a
        linarith
      have hsum3 : (∑ i : Fin 45, linkNorm (a i) ^ 3) ≤ 45 * δ ^ 3 := by
        calc (∑ i : Fin 45, linkNorm (a i) ^ 3)
            ≤ ∑ _i : Fin 45, δ ^ 3 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (linkNorm_nonneg _) (ha i) 3
          _ = 45 * δ ^ 3 := by simp
      have hsum4 : (∑ i : Fin 45, linkNorm (a i) ^ 4) ≤ 45 * (1 / 4 : ℝ) * δ ^ 3 := by
        calc (∑ i : Fin 45, linkNorm (a i) ^ 4)
            ≤ ∑ _i : Fin 45, δ ^ 4 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (linkNorm_nonneg _) (ha i) 4
          _ = 45 * (δ * δ ^ 3) := by simp; ring
          _ ≤ 45 * ((1 / 4 : ℝ) * δ ^ 3) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hδq (pow_nonneg hδ0 3)) (by norm_num)
          _ = 45 * (1 / 4 : ℝ) * δ ^ 3 := by ring
      have hcomb : |∑ p ∈ P_rest, wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a)| ≤ 426 * δ ^ 3 := by
        have hnn : 0 ≤ δ ^ 3 := pow_nonneg hδ0 3
        linarith
      have hm := mul_le_mul_of_nonneg_left hcomb hβp.le
      linarith
    -- Bound the incident complex sum (`P_inc.card ≤ 6`) by `≤ 1`:
    have hinc_bound : ‖(β : ℂ) * ∑ p ∈ P_inc, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβp.le]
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
      have hr3_split : β * r ^ 3 ≤ 4 * (β * δ ^ 3 + 8 / Real.sqrt β) := by
        dsimp only [r]
        set y := 2 / Real.sqrt β
        have hy0 : 0 ≤ y := by positivity
        have hxy : (δ + y) ^ 3 ≤ 4 * (δ ^ 3 + y ^ 3) := by
          have h1 : 3 * δ * y * (δ + y) ≤ 3 * (δ ^ 3 + y ^ 3) := by nlinarith [sq_nonneg (δ - y)]
          nlinarith
        have hy3 : β * y ^ 3 = 8 / Real.sqrt β := by
          dsimp only [y]
          rw [div_pow, show (Real.sqrt β) ^ 3 = β * Real.sqrt β by
            rw [pow_succ, Real.sq_sqrt hβp.le]]
          field_simp [hβp.ne', hrt_pos.ne']
          norm_num
        have hm := mul_le_mul_of_nonneg_left hxy hβp.le
        linarith
      have h8rt : 8 / Real.sqrt β ≤ 1 / 250 := by
        have hrt_ge : 2000 ≤ Real.sqrt β := by
          have : (2000 : ℝ) ^ 2 ≤ β := by linarith
          calc (2000 : ℝ) = Real.sqrt (2000 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt β := Real.sqrt_le_sqrt this
        rw [div_le_iff₀ hrt_pos]; linarith
      have hm := mul_le_mul_of_nonneg_left hsum_inc hβp.le
      linarith
    -- Combine: `‖cellWilsonActionRemC S β z‖ ≤ 2 + 1 = 3`, so `‖exp(-cellWilsonActionRemC)‖ ≤ exp 3 ≤ 27`,
    -- and `‖F ζ‖ ≤ 2 * 27 = 54`!
    have hrem_le3 : ‖cellWilsonActionRemC S β z‖ ≤ 3 := by
      unfold cellWilsonActionRemC
      rw [hsplit_sum, mul_add]
      exact le_trans (norm_add_le _ _) (by linarith)
    have hexp : ‖Complex.exp (-(cellWilsonActionRemC S β z))‖ ≤ 27 := by
      rw [Complex.norm_exp]
      have hre : (-(cellWilsonActionRemC S β z)).re ≤ 3 :=
        le_trans (Complex.re_le_norm _) (by rw [norm_neg]; exact hrem_le3)
      have he3 : Real.exp 3 ≤ 27 := by
        have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h3]
        calc (Real.exp 1) ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_three 3
          _ = 27 := by norm_num
      exact le_trans (Real.exp_le_exp.mpr hre) he3
    dsimp only [F, cellWilsonHaarWeightC]
    rw [norm_mul]
    calc ‖cellHaarJacobianC z‖ * ‖Complex.exp (-(cellWilsonActionRemC S β z))‖
        ≤ 2 * 27 := mul_le_mul hhaar hexp (norm_nonneg _) (by norm_num)
      _ = 54 := by norm_num
  exact abs_iteratedDeriv_real_le_of_entire hF_diff hfg (by norm_num : (0 : ℝ) < 2) hbound k

/-- **Coordinate Basis Corollary (`β ≥ 5 × 10⁶`, `M_vert = 54, C_vert = 1/2`):**
    Any 1D coordinate partial derivative of `cellWilsonHaarWeight S β` in Gaussian-rescaled
    coordinates satisfies `≤ 54 * (1/2)^k * k!` for all `β ≥ 5 × 10⁶`
    (a **`2.2 × 10⁴²×`** = **42.3 orders of magnitude** compression from `1350000⁸ ≈ 1.1 × 10⁴⁹`!). -/
theorem abs_iteratedDeriv_coordBasis_haarBoltzmann_rescaled_le_sharp
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P)
    {β : ℝ} (hβ : 5 * (10 : ℝ) ^ 6 ≤ β)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain (sharpCutoff (1 / 2) β))
    (ic : Fin 45 × Fin 3) (k : ℕ) :
    |iteratedDeriv k (fun t : ℝ => cellWilsonHaarWeight S β (a + (t / Real.sqrt β) • cellCoordBasis ic)) 0| ≤
      54 * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) :=
  abs_iteratedDeriv_singleLink_haarBoltzmann_rescaled_le_sharp S hβ ha ic.1
    (fun i hi => by funext j; simp [cellCoordBasis, hi])
    (linkNorm_cellCoordBasis_le_one ic ic.1) k

end MathIR.YM.BlockSpinWilsonSharpCutoffCompression
