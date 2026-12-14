/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Scaling Audit of the `etaCol` Collar Certificate & Two-Scale Microscopic-Collar Counting

Lean 4.32.0 / MathIR (`scope: exploratory_research`).

## What This Module Establishes

Audits the explicit Bałaban collar failure constant `etaCol d s β p` (from `BalabanStage10Collar`)
and the volume-uniform empirical block-fraction certificate `1 - etaCol d s β p / (δ * γ)`
(from `BalabanTypicalCoarseGoodBlockFractionBridge`) as the Bałaban block width `s` grows
(keeping Bałaban block width `s` explicitly distinct from the Wilson RS-2 block width `B`):

1. **Exact algebraic formula (`etaCol_eq_exact`) & `s`-power scaling:**
   - The `1 / β` factors in `meanDevBound d s β` and `plaqThr d s β p` cancel identically:
     `etaCol d s β p = 8 * collarCard d s * (regConst d s)² * s^d * (8 d² + 4 d log(6√β)) / (s² p²)`.
   - Under Stage 12's small-field condition `s² p² ≤ β` (or Stage 10's `s p ≤ 2√β`), we prove
     the explicit lower bound:
     `etaCol d s β p ≥ 128 * 3^d * d^5 * (d - 1)^4 * (s - 1)^4 * s^(2 d) / β`
     (scaling as `s^(2 d + 4) / β` — i.e., `s^12 / β` in `d = 4`, up to the `log(6√β)` factor!).

2. **Exact feasibility regime (`→ 1`) vs. vacuity on fixed-physical-width `s(a)`:**
   - **Feasible regime (`etaCol_tendsto_zero_fixed_s` & `empirical_cert_tendsto_one_fixed_s`):**
     For any FIXED microscopic Bałaban width `s ≥ 2` and `p(β) = β^(1/4)` (which satisfies
     `s² p(β)² / β = s² / √β → 0`, keeping `plaqThr → 0` and `colEps → 0`),
     `etaCol d s β (β^(1/4)) → 0` as `β → ∞`, so the empirical certified-block probability
     `1 - etaCol d s β (β^(1/4)) / (δ * γ) → 1` uniformly in `N ≥ 4`.
   - **Vacuous regime (`etaCol_tendsto_atTop_fixed_physical_width` & `empirical_cert_vacuous_fixed_physical_width`):**
     On ANY fixed-physical-width trajectory `s(k) ≥ c_s / a(k)` (`a(k) → 0⁺`, `c_s > 0`) with
     asymptotic-freedom coupling `1 ≤ β(k) ≤ C_β * log(1 / a(k))` (`C_β > 0`) and ANY `p(k) > 0`
     satisfying Stage 12's `s(k)² p(k)² ≤ β(k)` (or Stage 10's `s(k) p(k) ≤ 2 √(β(k))`):
     `etaCol d (s k) (β k) (p k) → +∞`, and consequently for every `δ, γ > 0`, the displayed
     empirical certificate `1 - etaCol d (s k) (β k) (p k) / (δ * γ)` becomes strictly negative
     (vacuous) for all sufficiently large `k`.

3. **Two-scale microscopic-collars-inside-macroscopic-blocks counting (`twoScale_macro_certified_prob`):**
   - Partitioning each macroscopic block of width `m * s_micro` (`m ≥ 1`) into `m^d` microscopic
     Bałaban blocks of FIXED width `s_micro ≥ 2` on a torus of `N_micro = m * N_macro` microscopic
     blocks:
     - The macroscopic-block bad-subblock fraction `macroBadSubFrac` averages identically to the
       global microscopic bad-block fraction `badBlockFrac` (`avg_macroBadSubFrac_eq_badBlockFrac`).
     - Therefore, for every `δ ∈ (0, 1)`, `γ_loc > 0`, `γ_mac > 0`, with `(wilsonGibbs β).map coarseV`-
       probability at least `1 - etaCol d s_micro β p / (δ * γ_loc * γ_mac)` — **independent of
       BOTH `N_macro` AND the macroscopic subdivision factor `m`** — at least a `(1 - γ_mac)`
       fraction of all macroscopic blocks each have at least a `(1 - γ_loc)` fraction of their
       microscopic sub-blocks certified (carrying `LocSmall` and exterior-measurable `goodSetG`).
       The earlier per-certificate theorem then gives Stage 12's local block bound.
     - Note: requiring ALL `m^d` microscopic sub-blocks inside a macroscopic block to be good
       simultaneously corresponds to `γ_loc < 1 / m^d`, which re-introduces the `m^d` union-bound
       factor.

## What This Module Does NOT Establish

- The two-scale result is purely at the level of **certified fractions and counting**; it does
  NOT bridge microscopic certified fractions to macroscopic correlation decay, localization energy,
  or eigenfunction-weighted bad variance.
- Keeps Bałaban block width `s` strictly distinct from Wilson RS-2 block width `B` and leaves
  Stage 16's R2 contour/small-field dynamics separate.
- Does NOT verify any `mlx2` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathIR.YM.BalabanTypicalCoarseGoodBlockFractionBridge

set_option maxHeartbeats 400000
set_option autoImplicit false

open scoped BigOperators ENNReal Matrix
open Finset Filter Topology
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanCollarEtaColScaling

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage6
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage11
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanTypicalCoarseFieldCollarMarkov
open MathIR.YM.BalabanCollarPlaqToBERegularity
open MathIR.YM.BalabanTypicalCoarseGoodSetG
open MathIR.YM.BalabanTypicalCoarseGoodBlockFraction
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

noncomputable section

-- ============================================================================
-- Section 1: Exact Formula & Explicit `s`-Power Lower Bounds for `etaCol`
-- ============================================================================

lemma regConst_pos {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s) : 0 < regConst d s := by
  unfold regConst regLen
  have h1 : 1 ≤ d - 1 := by omega
  have h2 : 1 ≤ s - 1 := by omega
  positivity

/-- **Exact Algebraic Formula for `etaCol d s β p`:**
    The `1 / β` factors in `meanDevBound d s β` and `plaqThr d s β p` cancel identically:
    `etaCol d s β p = 8 * collarCard d s * (regConst d s)² * s^d * (8 d² + 4 d log(6√β)) / (s² p²)`. -/
theorem etaCol_eq_exact {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s) {β p : ℝ}
    (hβ : 0 < β) (hp : 0 < p) :
    etaCol d s β p =
      8 * (collarCard d s : ℝ) * (regConst d s : ℝ) ^ 2 * (s : ℝ) ^ d *
        (8 * (d : ℝ) ^ 2 + 4 * (d : ℝ) * Real.log (6 * Real.sqrt β)) /
      ((s : ℝ) ^ 2 * p ^ 2) := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrc0 : (regConst d s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (regConst_pos hd hs).ne'
  have hsq : (Real.sqrt β) ^ 2 = β := Real.sq_sqrt hβ.le
  unfold etaCol meanDevBound plaqThr
  have hdiv : ((s : ℝ) * p / (2 * Real.sqrt β) / (regConst d s : ℝ)) ^ 2 / 2 =
      (s : ℝ) ^ 2 * p ^ 2 / (8 * β * (regConst d s : ℝ) ^ 2) := by
    have hsqrt_ne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    field_simp [hsqrt_ne, hrc0, hβ.ne']
    rw [hsq]
    ring
  rw [hdiv]
  have hden1 : (s : ℝ) ^ 2 * p ^ 2 ≠ 0 := by positivity
  field_simp [hβ.ne', hden1, hrc0]

/-- **Explicit `s`-Power Lower Bound under Stage 12's `s² p² ≤ β` (or Stage 10's `s p ≤ 2 √β`):**
    If `s² p² ≤ C_p * β` (`C_p > 0`, with `C_p = 1` for Stage 12's `s² p² ≤ β` and `C_p = 4`
    for Stage 10's `s p ≤ 2 √β`), then for all `d ≥ 2, s ≥ 2, β ≥ 1, p > 0`:
    `512 * 3^d * d^5 * (d - 1)^4 * (s - 1)^4 * s^(2 d) / (C_p * β) ≤ etaCol d s β p`
    (scaling as **`s^(2 d + 4) / β`** — i.e., `s^12 / β` in `d = 4`). -/
theorem etaCol_ge_s_pow_div_beta {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s)
    {β p C_p : ℝ} (hβ : 1 ≤ β) (hp : 0 < p) (_hCp : 0 < C_p)
    (hsp : (s : ℝ) ^ 2 * p ^ 2 ≤ C_p * β) :
    512 * (3 : ℝ) ^ d * (d : ℝ) ^ 5 * ((d - 1 : ℕ) : ℝ) ^ 4 *
        ((s - 1 : ℕ) : ℝ) ^ 4 * (s : ℝ) ^ (2 * d) / (C_p * β) ≤
      etaCol d s β p := by
  have hβ0 : 0 < β := by linarith
  rw [etaCol_eq_exact hd hs hβ0 hp]
  have hsq1 : 1 ≤ Real.sqrt β := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hβ
  have hlog : 0 ≤ Real.log (6 * Real.sqrt β) := Real.log_nonneg (by linarith)
  have hcol : (collarCard d s : ℝ) = 2 * (3 : ℝ) ^ d * (d : ℝ) ^ 3 * (s : ℝ) ^ d := by
    unfold collarCard
    push_cast
    ring
  have hrc : 2 * ((d - 1 : ℕ) : ℝ) ^ 2 * ((s - 1 : ℕ) : ℝ) ^ 2 ≤ (regConst d s : ℝ) := by
    unfold regConst regLen
    push_cast
    have h1 : 0 ≤ ((d - 1 : ℕ) : ℝ) * ((s - 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hrc_sq : 4 * ((d - 1 : ℕ) : ℝ) ^ 4 * ((s - 1 : ℕ) : ℝ) ^ 4 ≤ (regConst d s : ℝ) ^ 2 := by
    have hnn : 0 ≤ 2 * ((d - 1 : ℕ) : ℝ) ^ 2 * ((s - 1 : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith [sq_nonneg ((regConst d s : ℝ) - 2 * ((d - 1 : ℕ) : ℝ) ^ 2 * ((s - 1 : ℕ) : ℝ) ^ 2)]
  have hnum : 512 * (3 : ℝ) ^ d * (d : ℝ) ^ 5 * ((d - 1 : ℕ) : ℝ) ^ 4 *
      ((s - 1 : ℕ) : ℝ) ^ 4 * (s : ℝ) ^ (2 * d) ≤
      8 * (collarCard d s : ℝ) * (regConst d s : ℝ) ^ 2 * (s : ℝ) ^ d *
        (8 * (d : ℝ) ^ 2 + 4 * (d : ℝ) * Real.log (6 * Real.sqrt β)) := by
    rw [hcol]
    have h2d : (s : ℝ) ^ (2 * d) = (s : ℝ) ^ d * (s : ℝ) ^ d := by rw [two_mul, pow_add]
    have hfac : 8 * (d : ℝ) ^ 2 ≤ 8 * (d : ℝ) ^ 2 + 4 * (d : ℝ) * Real.log (6 * Real.sqrt β) := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ)) hlog]
    have hstep1 : 8 * (2 * (3 : ℝ) ^ d * (d : ℝ) ^ 3 * (s : ℝ) ^ d) *
        (4 * ((d - 1 : ℕ) : ℝ) ^ 4 * ((s - 1 : ℕ) : ℝ) ^ 4) * (s : ℝ) ^ d * (8 * (d : ℝ) ^ 2) ≤
        8 * (2 * (3 : ℝ) ^ d * (d : ℝ) ^ 3 * (s : ℝ) ^ d) *
        (regConst d s : ℝ) ^ 2 * (s : ℝ) ^ d *
        (8 * (d : ℝ) ^ 2 + 4 * (d : ℝ) * Real.log (6 * Real.sqrt β)) := by
      gcongr
    have heq : 512 * (3 : ℝ) ^ d * (d : ℝ) ^ 5 * ((d - 1 : ℕ) : ℝ) ^ 4 *
        ((s - 1 : ℕ) : ℝ) ^ 4 * (s : ℝ) ^ (2 * d) =
        8 * (2 * (3 : ℝ) ^ d * (d : ℝ) ^ 3 * (s : ℝ) ^ d) *
        (4 * ((d - 1 : ℕ) : ℝ) ^ 4 * ((s - 1 : ℕ) : ℝ) ^ 4) * (s : ℝ) ^ d * (8 * (d : ℝ) ^ 2) := by
      rw [h2d]; ring
    linarith
  have hden_pos : 0 < (s : ℝ) ^ 2 * p ^ 2 := by
    have : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  exact div_le_div₀ (by positivity) hnum hden_pos hsp

/-- Simplified `(s / 2)^4` form for `s ≥ 2`: `etaCol d s β p ≥ 32 * 3^d * d^5 * (d - 1)^4 * s^(2d + 4) / (C_p * β)`. -/
theorem etaCol_ge_s_pow_two_d_add_four {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s)
    {β p C_p : ℝ} (hβ : 1 ≤ β) (hp : 0 < p) (hCp : 0 < C_p)
    (hsp : (s : ℝ) ^ 2 * p ^ 2 ≤ C_p * β) :
    32 * (3 : ℝ) ^ d * (d : ℝ) ^ 5 * ((d - 1 : ℕ) : ℝ) ^ 4 * (s : ℝ) ^ (2 * d + 4) / (C_p * β) ≤
      etaCol d s β p := by
  have hbase := etaCol_ge_s_pow_div_beta hd hs hβ hp hCp hsp
  have hs_half : (s : ℝ) / 2 ≤ ((s - 1 : ℕ) : ℝ) := by
    have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one]
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hs_pow4 : (s : ℝ) ^ 4 / 16 ≤ ((s - 1 : ℕ) : ℝ) ^ 4 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (s : ℝ) / 2) hs_half 4
    rw [div_pow] at h
    norm_num at h
    exact h
  have hpow : (s : ℝ) ^ (2 * d + 4) = (s : ℝ) ^ (2 * d) * (s : ℝ) ^ 4 := pow_add _ _ _
  have hle : 32 * (3 : ℝ) ^ d * (d : ℝ) ^ 5 * ((d - 1 : ℕ) : ℝ) ^ 4 * (s : ℝ) ^ (2 * d + 4) / (C_p * β) ≤
      512 * (3 : ℝ) ^ d * (d : ℝ) ^ 5 * ((d - 1 : ℕ) : ℝ) ^ 4 *
        ((s - 1 : ℕ) : ℝ) ^ 4 * (s : ℝ) ^ (2 * d) / (C_p * β) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [hpow]
    have hmul := mul_le_mul_of_nonneg_left hs_pow4
      (by positivity : 0 ≤ 512 * (3 : ℝ) ^ d * (d : ℝ) ^ 5 * ((d - 1 : ℕ) : ℝ) ^ 4 * (s : ℝ) ^ (2 * d))
    linarith
  exact hle.trans hbase

-- ============================================================================
-- Section 2: Feasible Regime (Fixed Microscopic `s`) vs. Vacuous Fixed-Physical-Width Regime
-- ============================================================================

/-- **Feasible Regime (Fixed Microscopic Bałaban `s ≥ 2`):**
    At fixed `d ≥ 2, s ≥ 2`, choosing `p(β) = β ^ (1 / 4 : ℝ)` satisfies `s² p(β)² / β = s² / √β → 0`
    AND drives `etaCol d s β (β ^ (1 / 4 : ℝ)) → 0` as `β → ∞`. Consequently, for every
    `δ ∈ (0, 1), γ > 0`, the empirical certified-block probability lower bound
    `1 - etaCol d s β (β ^ (1 / 4 : ℝ)) / (δ * γ) → 1` uniformly in `N ≥ 4`. -/
theorem etaCol_tendsto_zero_fixed_s {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s) :
    Tendsto (fun β : ℝ => etaCol d s β (β ^ ((1 : ℝ) / 4))) atTop (𝓝 0) := by
  set C0 : ℝ := 8 * (collarCard d s : ℝ) * (regConst d s : ℝ) ^ 2 * (s : ℝ) ^ d / (s : ℝ) ^ 2
  have hEq : (fun β : ℝ => etaCol d s β (β ^ ((1 : ℝ) / 4))) =ᶠ[atTop]
      fun β : ℝ => C0 * ((8 * (d : ℝ) ^ 2 + 4 * (d : ℝ) * Real.log 6) * β ^ (-(1 : ℝ) / 2) +
        2 * (d : ℝ) * (Real.log β / β ^ ((1 : ℝ) / 2))) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    have hβ0 : 0 < β := by linarith
    have hp0 : 0 < β ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hβ0 _
    rw [etaCol_eq_exact hd hs hβ0 hp0]
    have hp2 : (β ^ ((1 : ℝ) / 4)) ^ 2 = β ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]
      norm_num
    have hlog : Real.log (6 * Real.sqrt β) = Real.log 6 + Real.log β / 2 := by
      rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hβ0).ne', Real.log_sqrt hβ0.le]
    have hneg : β ^ (-(1 : ℝ) / 2) = (β ^ ((1 : ℝ) / 2))⁻¹ := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hβ0.le]
    rw [hp2, hlog, hneg]
    have hs2 : (s : ℝ) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hbh : β ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hβ0 _).ne'
    dsimp only [C0]
    field_simp [hs2, hbh]
    ring
  rw [tendsto_congr' hEq]
  have h1 : Tendsto (fun β : ℝ => β ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
    simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
  have h2 : Tendsto (fun β : ℝ => Real.log β / β ^ ((1 : ℝ) / 2)) atTop (𝓝 0) :=
    isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 2) |>.tendsto_div_nhds_zero
  have hsum : Tendsto (fun β : ℝ =>
      C0 * ((8 * (d : ℝ) ^ 2 + 4 * (d : ℝ) * Real.log 6) * β ^ (-(1 : ℝ) / 2) +
        2 * (d : ℝ) * (Real.log β / β ^ ((1 : ℝ) / 2)))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C0)).mul
      (((tendsto_const_nhds (x := 8 * (d : ℝ) ^ 2 + 4 * (d : ℝ) * Real.log 6)).mul h1).add
        ((tendsto_const_nhds (x := 2 * (d : ℝ))).mul h2))
  exact hsum

theorem empirical_cert_tendsto_one_fixed_s {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s)
    {δ γ : ℝ} :
    Tendsto (fun β : ℝ => 1 - etaCol d s β (β ^ ((1 : ℝ) / 4)) / (δ * γ)) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub ((etaCol_tendsto_zero_fixed_s hd hs).div_const (δ * γ))

/-- **Vacuous Regime on a Fixed-Physical-Width `s(a)` Trajectory with `β = O(log(1/a))`:**
    Along any sequence `k ↦ (a k, s k, β k, p k)` with:
    - `a k > 0`, `a k → 0⁺`,
    - fixed physical Bałaban block width `s k ≥ c_s / a k` (`c_s > 0`, `2 ≤ s k`),
    - asymptotic-freedom coupling `1 ≤ β k ≤ C_β * log(1 / a k)` (`C_β > 0`),
    - small-field window `(s k)² * (p k)² ≤ C_p * β k` (`C_p > 0`, `p k > 0`, e.g. `C_p = 1` for
      Stage 12 or `C_p = 4` for Stage 10),
    we have `etaCol d (s k) (β k) (p k) → +∞` as `k → ∞`, and hence for EVERY `δ, γ > 0`, the
    displayed empirical certificate `1 - etaCol / (δ * γ)` becomes strictly negative (vacuous)
    for all sufficiently large `k`. -/
theorem etaCol_tendsto_atTop_fixed_physical_width
    {d : ℕ} (hd : 2 ≤ d)
    (a β p : ℕ → ℝ) (s : ℕ → ℕ)
    {c_s C_β C_p : ℝ} (hc_s : 0 < c_s) (hC_β : 0 < C_β) (hC_p : 0 < C_p)
    (ha_pos : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (𝓝 0))
    (hs2 : ∀ k, 2 ≤ s k) (hs_phys : ∀ k, c_s / a k ≤ (s k : ℝ))
    (hβ1 : ∀ k, 1 ≤ β k) (hβ_log : ∀ k, β k ≤ C_β * Real.log (1 / a k))
    (hp_pos : ∀ k, 0 < p k) (hsp : ∀ k, (s k : ℝ) ^ 2 * (p k) ^ 2 ≤ C_p * β k) :
    Tendsto (fun k => etaCol d (s k) (β k) (p k)) atTop atTop := by
  set K : ℝ := 32 * (3 : ℝ) ^ d * (d : ℝ) ^ 5 * ((d - 1 : ℕ) : ℝ) ^ 4 *
    c_s ^ (2 * d + 4) / (C_p * C_β)
  have hK_pos : 0 < K := by
    have hd1 : 0 < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hinv_top : Tendsto (fun k => (a k)⁻¹) atTop atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ha_zero (Eventually.of_forall ha_pos))
  -- Compare `etaCol d (s k) (β k) (p k) ≥ K * ((a k)⁻¹)^(2d+4) / log((a k)⁻¹)`.
  have hlb : ∀ᶠ k in atTop,
      K * ((a k)⁻¹ ^ (2 * d + 4) / Real.log (a k)⁻¹) ≤ etaCol d (s k) (β k) (p k) := by
    filter_upwards [hinv_top.eventually_gt_atTop (1 : ℝ)] with k hk1
    have hbase := etaCol_ge_s_pow_two_d_add_four hd (hs2 k) (hβ1 k) (hp_pos k) hC_p (hsp k)
    have hak_pos : 0 < a k := ha_pos k
    have hβk_pos : 0 < β k := lt_of_lt_of_le zero_lt_one (hβ1 k)
    have hlog_pos : 0 < Real.log (a k)⁻¹ := Real.log_pos hk1
    have h1a : 1 / a k = (a k)⁻¹ := one_div (a k)
    have hβ_le : C_p * β k ≤ C_p * (C_β * Real.log (a k)⁻¹) := by
      have h := hβ_log k
      rw [h1a] at h
      exact mul_le_mul_of_nonneg_left h hC_p.le
    have hs_pow : c_s ^ (2 * d + 4) * (a k)⁻¹ ^ (2 * d + 4) ≤ (s k : ℝ) ^ (2 * d + 4) := by
      have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ c_s / a k) (hs_phys k) (2 * d + 4)
      rw [div_eq_mul_inv, mul_pow] at h1
      exact h1
    have hstep1 : K * ((a k)⁻¹ ^ (2 * d + 4) / Real.log (a k)⁻¹) ≤
        32 * (3 : ℝ) ^ d * (d : ℝ) ^ 5 * ((d - 1 : ℕ) : ℝ) ^ 4 *
          (s k : ℝ) ^ (2 * d + 4) / (C_p * β k) := by
      have hnum_le : 32 * (3 : ℝ) ^ d * (d : ℝ) ^ 5 * ((d - 1 : ℕ) : ℝ) ^ 4 *
          (c_s ^ (2 * d + 4) * (a k)⁻¹ ^ (2 * d + 4)) ≤
          32 * (3 : ℝ) ^ d * (d : ℝ) ^ 5 * ((d - 1 : ℕ) : ℝ) ^ 4 * (s k : ℝ) ^ (2 * d + 4) :=
        mul_le_mul_of_nonneg_left hs_pow (by positivity)
      have hdiv := div_le_div₀ (by positivity) hnum_le (mul_pos hC_p hβk_pos) hβ_le
      have heq : K * ((a k)⁻¹ ^ (2 * d + 4) / Real.log (a k)⁻¹) =
          32 * (3 : ℝ) ^ d * (d : ℝ) ^ 5 * ((d - 1 : ℕ) : ℝ) ^ 4 *
            (c_s ^ (2 * d + 4) * (a k)⁻¹ ^ (2 * d + 4)) / (C_p * (C_β * Real.log (a k)⁻¹)) := by
        dsimp only [K]
        ring
      rw [heq]
      exact hdiv
    exact hstep1.trans hbase
  -- Now `x^(2d+4) / log x → +∞` as `x → +∞` (since `log x ≤ x` and `2d + 4 ≥ 2`).
  have hgrow : Tendsto (fun k => K * ((a k)⁻¹ ^ (2 * d + 4) / Real.log (a k)⁻¹)) atTop atTop := by
    have hge_lin : ∀ᶠ k in atTop, K * (a k)⁻¹ ≤ K * ((a k)⁻¹ ^ (2 * d + 4) / Real.log (a k)⁻¹) := by
      filter_upwards [hinv_top.eventually_gt_atTop (1 : ℝ)] with k hk1
      have hlog_pos : 0 < Real.log (a k)⁻¹ := Real.log_pos hk1
      have hlog_le : Real.log (a k)⁻¹ ≤ (a k)⁻¹ := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (a k)⁻¹)]
      have hpow_ge : (a k)⁻¹ ^ 2 ≤ (a k)⁻¹ ^ (2 * d + 4) :=
        pow_le_pow_right₀ hk1.le (by omega)
      have hrat : (a k)⁻¹ ≤ (a k)⁻¹ ^ (2 * d + 4) / Real.log (a k)⁻¹ := by
        rw [le_div_iff₀ hlog_pos]
        calc
          (a k)⁻¹ * Real.log (a k)⁻¹ ≤ (a k)⁻¹ * (a k)⁻¹ :=
            mul_le_mul_of_nonneg_left hlog_le (by linarith)
          _ = (a k)⁻¹ ^ 2 := (sq _).symm
          _ ≤ (a k)⁻¹ ^ (2 * d + 4) := hpow_ge
      exact mul_le_mul_of_nonneg_left hrat hK_pos.le
    exact Filter.tendsto_atTop_mono' atTop hge_lin (Tendsto.const_mul_atTop hK_pos hinv_top)
  exact Filter.tendsto_atTop_mono' atTop hlb hgrow

theorem empirical_cert_vacuous_fixed_physical_width
    {d : ℕ} (hd : 2 ≤ d)
    (a β p : ℕ → ℝ) (s : ℕ → ℕ)
    {c_s C_β C_p δ γ : ℝ} (hc_s : 0 < c_s) (hC_β : 0 < C_β) (hC_p : 0 < C_p)
    (hδ0 : 0 < δ) (hγ0 : 0 < γ)
    (ha_pos : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (𝓝 0))
    (hs2 : ∀ k, 2 ≤ s k) (hs_phys : ∀ k, c_s / a k ≤ (s k : ℝ))
    (hβ1 : ∀ k, 1 ≤ β k) (hβ_log : ∀ k, β k ≤ C_β * Real.log (1 / a k))
    (hp_pos : ∀ k, 0 < p k) (hsp : ∀ k, (s k : ℝ) ^ 2 * (p k) ^ 2 ≤ C_p * β k) :
    ∀ᶠ k in atTop, 1 - etaCol d (s k) (β k) (p k) / (δ * γ) < 0 := by
  have htop := etaCol_tendsto_atTop_fixed_physical_width hd a β p s hc_s hC_β hC_p
    ha_pos ha_zero hs2 hs_phys hβ1 hβ_log hp_pos hsp
  filter_upwards [htop.eventually_gt_atTop (δ * γ)] with k hk
  have h1 : 1 < etaCol d (s k) (β k) (p k) / (δ * γ) := (one_lt_div (mul_pos hδ0 hγ0)).mpr hk
  linarith

-- ============================================================================
-- Section 3: Two-Scale Microscopic-Collars-Inside-Macroscopic-Blocks Counting
-- ============================================================================

section TwoScaleCounting

variable {d s_micro m N_macro : ℕ} [NeZero s_micro] [NeZero m] [NeZero N_macro]

/-- Product-torus decomposition of `N_micro = m * N_macro` microscopic blocks into
    `N_macro^d` macroscopic blocks (`Block d N_macro`) each containing `m^d` microscopic
    sub-blocks (`Block d m`). -/
def microBlockOf (Q : Block d N_macro) (r : Block d m) : Block d (m * N_macro) :=
  fun μ => ((Q μ).val * m + (r μ).val : ℕ)

private lemma microBlockOf_bijective :
    Function.Bijective (fun p : Block d N_macro × Block d m => microBlockOf p.1 p.2) := by
  have hm_pos : 0 < m := NeZero.pos m
  have hN_pos : 0 < N_macro := NeZero.pos N_macro
  have hmul_pos : 0 < m * N_macro := Nat.mul_pos hm_pos hN_pos
  haveI : NeZero (m * N_macro) := ⟨hmul_pos.ne'⟩
  have hlt : ∀ (Q : Block d N_macro) (r : Block d m) (μ : Fin d),
      (Q μ).val * m + (r μ).val < m * N_macro := by
    intro Q r μ
    have hQ : (Q μ).val + 1 ≤ N_macro := (ZMod.val_lt (Q μ))
    have hr : (r μ).val < m := ZMod.val_lt (r μ)
    nlinarith
  have hinj : Function.Injective (fun p : Block d N_macro × Block d m => microBlockOf p.1 p.2) := by
    rintro ⟨Q₁, r₁⟩ ⟨Q₂, r₂⟩ heq
    have hcoord : ∀ μ : Fin d, (Q₁ μ).val * m + (r₁ μ).val = (Q₂ μ).val * m + (r₂ μ).val := by
      intro μ
      have h1 := congrFun heq μ
      have hval := congrArg ZMod.val h1
      simp only [microBlockOf, ZMod.val_natCast,
        Nat.mod_eq_of_lt (hlt Q₁ r₁ μ), Nat.mod_eq_of_lt (hlt Q₂ r₂ μ)] at hval
      exact hval
    have hQeq : Q₁ = Q₂ := by
      funext μ
      have h1 := hcoord μ
      have hr1 : (r₁ μ).val < m := ZMod.val_lt (r₁ μ)
      have hr2 : (r₂ μ).val < m := ZMod.val_lt (r₂ μ)
      have hq : (Q₁ μ).val = (Q₂ μ).val := by
        have hd1 : ((Q₁ μ).val * m + (r₁ μ).val) / m = (Q₁ μ).val := by
          rw [mul_comm _ m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hr1, add_zero]
        have hd2 : ((Q₂ μ).val * m + (r₂ μ).val) / m = (Q₂ μ).val := by
          rw [mul_comm _ m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hr2, add_zero]
        rw [← hd1, h1, hd2]
      exact (ZMod.val_injective N_macro) hq
    have hreq : r₁ = r₂ := by
      funext μ
      have h1 := hcoord μ
      rw [hQeq] at h1
      have hr : (r₁ μ).val = (r₂ μ).val := Nat.add_left_cancel h1
      exact (ZMod.val_injective m) hr
    exact Prod.ext hQeq hreq
  refine ⟨hinj, ?_⟩
  have hcard : Fintype.card (Block d N_macro × Block d m) = Fintype.card (Block d (m * N_macro)) := by
    simp only [Block, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card, mul_pow]
    ring
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩ |>.2

open Classical in
/-- Fraction of microscopic sub-blocks inside macroscopic block `Q` that fail `blockCertSet`. -/
def macroBadSubFrac (β θ δ : ℝ) (v : Block d (m * N_macro) × Fin d → SU2)
    (Q : Block d N_macro) : ℝ :=
  ((Finset.univ.filter fun r : Block d m =>
      v ∉ blockCertSet d s_micro (m * N_macro) β θ δ (microBlockOf Q r)).card : ℝ) /
    (Fintype.card (Block d m) : ℝ)

open Classical in
/-- Fraction of macroscopic blocks `Q : Block d N_macro` whose failing microscopic sub-block
    fraction exceeds `γ_loc`. -/
def macroExceedFrac (β θ δ γ_loc : ℝ) (v : Block d (m * N_macro) × Fin d → SU2) : ℝ :=
  ((Finset.univ.filter fun Q : Block d N_macro =>
      γ_loc < macroBadSubFrac (s_micro := s_micro) β θ δ v Q).card : ℝ) /
    (Fintype.card (Block d N_macro) : ℝ)

/-- **Exact Double-Counting Identity:**
    The average of `macroBadSubFrac` over all `N_macro^d` macroscopic blocks equals the global
    microscopic failing-block fraction `badBlockFrac` identically! -/
theorem avg_macroBadSubFrac_eq_badBlockFrac (β θ δ : ℝ)
    (v : Block d (m * N_macro) × Fin d → SU2) :
    (∑ Q : Block d N_macro, macroBadSubFrac (s_micro := s_micro) β θ δ v Q) /
        (Fintype.card (Block d N_macro) : ℝ) =
      badBlockFrac d s_micro (m * N_macro) β θ δ v := by
  classical
  have hm_pos : (0 : ℝ) < (Fintype.card (Block d m) : ℝ) :=
    Nat.cast_pos.mpr (card_block_pos (d := d) (N := m))
  have hN_pos : (0 : ℝ) < (Fintype.card (Block d N_macro) : ℝ) :=
    Nat.cast_pos.mpr (card_block_pos (d := d) (N := N_macro))
  unfold macroBadSubFrac badBlockFrac badBlockCount
  rw [← Finset.sum_div, div_div]
  have hcard : (Fintype.card (Block d m) : ℝ) * (Fintype.card (Block d N_macro) : ℝ) =
      (Fintype.card (Block d (m * N_macro)) : ℝ) := by
    have hnat : Fintype.card (Block d m) * Fintype.card (Block d N_macro) =
        Fintype.card (Block d (m * N_macro)) := by
      simp only [Block, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ZMod.card, mul_pow]
    exact_mod_cast hnat
  rw [hcard]
  congr 1
  have hnat_sum : (∑ Q : Block d N_macro,
      (Finset.univ.filter fun r : Block d m =>
        v ∉ blockCertSet d s_micro (m * N_macro) β θ δ (microBlockOf Q r)).card) =
      (Finset.univ.filter fun q : Block d (m * N_macro) =>
        v ∉ blockCertSet d s_micro (m * N_macro) β θ δ q).card := by
    simp_rw [Finset.card_filter]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_bijective (fun p : Block d N_macro × Block d m => microBlockOf p.1 p.2)
      microBlockOf_bijective _ _ (fun _ => rfl)
  exact_mod_cast hnat_sum

/-- **Pointwise Deterministic Counting Bound:**
    `macroExceedFrac β θ δ γ_loc v ≤ badBlockFrac d s_micro (m * N_macro) β θ δ v / γ_loc`. -/
theorem macroExceedFrac_le_badBlockFrac_div (β θ δ : ℝ) {γ_loc : ℝ} (hγl : 0 < γ_loc)
    (v : Block d (m * N_macro) × Fin d → SU2) :
    macroExceedFrac (s_micro := s_micro) β θ δ γ_loc v ≤
      badBlockFrac d s_micro (m * N_macro) β θ δ v / γ_loc := by
  classical
  rw [← avg_macroBadSubFrac_eq_badBlockFrac]
  unfold macroExceedFrac
  have hN_pos : (0 : ℝ) < (Fintype.card (Block d N_macro) : ℝ) :=
    Nat.cast_pos.mpr (card_block_pos (d := d) (N := N_macro))
  rw [div_div, mul_comm (Fintype.card (Block d N_macro) : ℝ), ← div_div]
  refine div_le_div_of_nonneg_right ?_ hN_pos.le
  rw [le_div_iff₀ hγl]
  have hsum : γ_loc * ((Finset.univ.filter fun Q : Block d N_macro =>
      γ_loc < macroBadSubFrac (s_micro := s_micro) β θ δ v Q).card : ℝ) ≤
      ∑ Q : Block d N_macro, macroBadSubFrac (s_micro := s_micro) β θ δ v Q := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun Q _ => ?_
    by_cases hQ : γ_loc < macroBadSubFrac (s_micro := s_micro) β θ δ v Q
    · rw [if_pos hQ, Nat.cast_one, mul_one]; exact hQ.le
    · rw [if_neg hQ, Nat.cast_zero, mul_zero]
      unfold macroBadSubFrac; positivity
  linarith

/-- **Two-Scale Microscopic-Collars-Inside-Macroscopic-Blocks Certified-Fraction Theorem:**
    For every `d ≥ 2`, fixed microscopic Bałaban width `s_micro ≥ 2`, macroscopic subdivision
    `m ≥ 1`, macroscopic torus size `N_macro` with `4 ≤ m * N_macro`, `β ≥ 1, p > 0`,
    `δ ∈ (0, 1)`, `γ_loc > 0`, `γ_mac > 0`, with `(wilsonGibbs β).map coarseV`-probability at least
    `1 - etaCol d s_micro β p / (δ * (γ_loc * γ_mac))` — **independent of BOTH `N_macro` AND `m`** —
    at most a `γ_mac`-fraction of macroscopic blocks have more than a `γ_loc`-fraction of failing
    microscopic sub-blocks (equivalently, at least a `(1 - γ_mac)` fraction of macroscopic blocks
    each have at least a `(1 - γ_loc)` fraction of their microscopic sub-blocks certified with
    `LocSmall` and exterior-measurable `goodSetG`). -/
theorem twoScale_macro_certified_prob
    (hs : 2 ≤ s_micro) (hd : 2 ≤ d) (hN : 4 ≤ m * N_macro)
    {β p δ γ_loc γ_mac : ℝ}
    (hβ : 1 ≤ β) (hp : 0 < p) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hγl : 0 < γ_loc) (hγm : 0 < γ_mac) :
    let θ := plaqThr d s_micro β p
    1 - etaCol d s_micro β p / (δ * (γ_loc * γ_mac)) ≤
      ((wilsonGibbs (d := d) (s := s_micro) (N := m * N_macro) β).map coarseV
        {v | macroExceedFrac (s_micro := s_micro) β θ δ γ_loc v ≤ γ_mac ∧
          ∀ q : Block d (m * N_macro), v ∈ blockCertSet d s_micro (m * N_macro) β θ δ q →
            LocSmall (s := s_micro) (colKappa d s_micro θ) q (cgauge (ginv (collarGauge q v)) v) ∧
            (condLaw5 (d := d) (s := s_micro) (N := m * N_macro) β v
              (goodSetG (s := s_micro) (colEps d s_micro θ) q (collarGauge q v))ᶜ).toReal ≤ δ}).toReal := by
  intro θ
  have h1 := typical_coarseV_badBlockFrac_le_prob
    (d := d) (s := s_micro) (N := m * N_macro) hs hd hN hβ hp hδ0 hδ1 (mul_pos hγl hγm)
  refine h1.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro v hv
  simp only [Set.mem_setOf_eq] at hv ⊢
  refine ⟨?_, fun q hq => ⟨(hv.2 q hq).1, (hv.2 q hq).2.1⟩⟩
  calc
    macroExceedFrac (s_micro := s_micro) β θ δ γ_loc v
        ≤ badBlockFrac d s_micro (m * N_macro) β θ δ v / γ_loc :=
          macroExceedFrac_le_badBlockFrac_div β θ δ hγl v
    _ ≤ (γ_loc * γ_mac) / γ_loc := div_le_div_of_nonneg_right hv.1 hγl.le
    _ = γ_mac := mul_div_cancel_left₀ γ_mac hγl.ne'

end TwoScaleCounting

end

end MathIR.YM.BalabanCollarEtaColScaling

-- ============================================================================
-- Axiom Audits
-- ============================================================================

#print axioms MathIR.YM.BalabanCollarEtaColScaling.etaCol_eq_exact
#print axioms MathIR.YM.BalabanCollarEtaColScaling.etaCol_ge_s_pow_div_beta
#print axioms MathIR.YM.BalabanCollarEtaColScaling.etaCol_ge_s_pow_two_d_add_four
#print axioms MathIR.YM.BalabanCollarEtaColScaling.etaCol_tendsto_zero_fixed_s
#print axioms MathIR.YM.BalabanCollarEtaColScaling.empirical_cert_tendsto_one_fixed_s
#print axioms MathIR.YM.BalabanCollarEtaColScaling.etaCol_tendsto_atTop_fixed_physical_width
#print axioms MathIR.YM.BalabanCollarEtaColScaling.empirical_cert_vacuous_fixed_physical_width
#print axioms MathIR.YM.BalabanCollarEtaColScaling.avg_macroBadSubFrac_eq_badBlockFrac
#print axioms MathIR.YM.BalabanCollarEtaColScaling.macroExceedFrac_le_badBlockFrac_div
#print axioms MathIR.YM.BalabanCollarEtaColScaling.twoScale_macro_certified_prob
