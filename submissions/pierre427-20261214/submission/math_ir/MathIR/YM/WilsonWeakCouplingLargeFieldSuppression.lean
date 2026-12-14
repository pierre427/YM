/-
  MathIR/YM/WilsonWeakCouplingLargeFieldSuppression.lean
  ------------------------------------------------------
  Weak-Coupling Alignment, Susceptibility Scaling, Non-Perturbative Large-Field
  Exponential Suppression, and All-Scale Balaban RG Summability Derived Directly
  from the Continuous `SU(2) ≅ S³` Wilson Measure (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorryAx`, zero warnings, standard axioms only).

  Mathematical scope (`scope: "exploratory_research"` — Yang–Mills Priorities A + D + E,
  Categories C & D):
  1. **Exact Weak-Coupling Alignment & Susceptibility Scaling for ALL `z > 0`:**
     - `s3Mean_pos` / `s3Mean_lt_one`: `0 < s3Mean z < 1` for all `z > 0`.
     - `s3Mean_lt_rational_weak` / `s3Mean_le_rational_weak`:
       `s3Mean z < (2 * z) / (2 * z + 3)` and `3 / (2 * z + 3) < 1 - s3Mean z`
       for all `z > 0`, derived directly from `s3Var_sd_identity` (`s3Moment_sd_base`)
       and `s3Var_pos`.
     - `s3Mean_ge_rational_weak`:
       `z / (z + 4) ≤ s3Mean z` (equivalently `1 - s3Mean z ≤ 4 / (z + 4)`) for all
       `z ≥ 0`, proved via a Riccati ODE barrier argument on the exact
       fluctuation-dissipation equation `d/dz (s3Mean z) = 1 - (3 / z) * s3Mean z - (s3Mean z)²`.
     - `s3Var_le_rational_weak` / `s3Var_le_five_div`:
       `s3Var z ≤ (5 * z + 4) / (z + 4)²` (exact `1 / 4` at `z = 0`),
       `s3Var z ≤ 5 / (z + 4)` for all `z ≥ 0`, and `s3Var z < 5 / z` for all `z > 0`.
  2. **Exact Continuous `S³` Large-Field Exponential Suppression (Zero External Assumptions):**
     - `s3DefectMass_le_exp`: for all `z ≥ 0` and `δ ∈ (0, 1]`,
       `s3DefectMass z (1 - δ) ≤ (π / 2) * exp (z * (1 - δ))`.
     - `s3Moment_zero_ge_exp`: for all `z ≥ 0` and `δ ∈ (0, 1]`,
       `(δ * √δ / 8) * exp (z * (1 - δ / 2)) ≤ s3Moment z 0`
       (by restricting the continuous `S³` integral to `[1 - δ / 2, 1 - δ / 4]`).
     - **Headline Theorem (`s3_large_field_exp_suppression`):** for all `z > 0`
       and `δ ∈ (0, 1]`,
       `s3DefectMass z (1 - δ) / s3Moment z 0 ≤ (4 * π / (δ * √δ)) * exp (-(z * δ / 2))`.
  3. **All-Scale Balaban RG Summability & Continuum Mass-Gap Survival Plug-In:**
     - `s3_large_field_prob_le_largeFieldErr`: along the 4D `SU(2)` 1-loop
       asymptotic-freedom dyadic running coupling `g_k² = gSq (ymBeta0 2) g₀Sq k`
       with `z_k = c_link / g_k²`, the actual continuous `S³` large-field defect
       probability is bounded at every scale `k` by
       `(4 * π / (δ * √δ)) * exp (-(c_link * δ / 2) / g_k²)`.
     - `summable_s3_large_field_prob`: proves summability of the actual continuous
       `SU(2)` large-field defect probability across ALL RG scales `k : ℕ`.
     - `su2_physical_large_field_continuum_mass_gap_survival` (and the standard
       Wilson `c_link = 4` corollary `su2_wilson_beta_large_field_continuum_mass_gap_survival`):
       plugs directly into `BalabanSmallLargeFieldRG.suN_balaban_continuum_mass_gap_survival`,
       discharging the non-perturbative large-field error channel directly from the
       continuous `SU(2) ≅ S³` Wilson integral.

  Alignment note (2026-12-03): in the two `..._continuum_mass_gap_survival` theorems
  `m` and `ε` are arbitrary real sequences (not tied to any operator spectrum), and the
  per-scale loss bound and recurrence are hypotheses; the conclusion is a lower bound
  on that sequence, not a continuum mass gap. "2-loop" denotes the `C_pert * g_k⁴`
  term size, not the two-loop beta coefficient; the running coupling is one-loop
  (`ymBeta0 2 = 11 / (24 π²)`). `c_link = 4` matches `β = 4 / g²` with the weight
  `exp(β halfTr U) = exp((β/2) ReTr U)`.

  `what_it_does_not_establish`:
  - Bounds the single-link continuous `SU(2) ≅ S³` conditional Wilson measure
    `exp(z x) √(1 - x²) dx` (not yet the multi-link 4D lattice gauge measure on
    `(S³)^{|E|}` or Balaban's axial/Landau-gauge block-spin effective action).
  - Does not discharge the 2-loop perturbative small-field error bound `O(g_k⁴)`,
    the starting-scale mass-gap positivity `m k₀ > 0`, or the per-scale RG mass-gap
    recurrence `(1 - ε k) * m k ≤ m (k + 1)` from the full 4D interacting theory.
-/

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.SU2WilsonMeasureAndSusceptibility
import MathIR.YM.BalabanSmallLargeFieldRGBridge

open Filter MeasureTheory Set Topology
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2WilsonMeasureAndSusceptibility
open MathIR.YM.BalabanSmallLargeFieldRG

namespace MathIR.YM.WilsonWeakCouplingLargeFieldSuppression

-- ============================================================================
-- Section 1: Exact Weak-Coupling Alignment & Susceptibility Scaling (All z > 0)
-- ============================================================================

/-- For every `z > 0`, the continuous `S³` single-link mean is strictly positive. -/
theorem s3Mean_pos {z : ℝ} (hz : 0 < z) : 0 < s3Mean z := by
  have h := strictMono_s3Mean hz
  rwa [s3Mean_zero] at h

/-- For every `z : ℝ`, the continuous `S³` single-link mean lies strictly below `1`. -/
theorem s3Mean_lt_one (z : ℝ) : s3Mean z < 1 := by
  have hpos : 0 < s3Var z := s3Var_pos z
  have hle : s3Var z ≤ 1 - (s3Mean z) ^ 2 := s3Var_le_one_sub_mean_sq z
  nlinarith

/-- **Strict Weak-Coupling Alignment Upper Bound (all `z > 0`):**
    Derived directly from `s3Var_sd_identity` (`s3Moment_sd_base`) and `s3Var_pos`:
    `s3Mean z < (2 * z) / (2 * z + 3)`. -/
theorem s3Mean_lt_rational_weak {z : ℝ} (hz : 0 < z) :
    s3Mean z < (2 * z) / (2 * z + 3) := by
  have hsd : s3Var z = 1 - (3 / z) * s3Mean z - (s3Mean z) ^ 2 :=
    s3Var_sd_identity (ne_of_gt hz)
  have hpos : 0 < s3Var z := s3Var_pos z
  have hsq : 0 ≤ (1 - s3Mean z) ^ 2 := sq_nonneg _
  have hlin : (2 + 3 / z) * s3Mean z < 2 := by nlinarith
  have hden : 0 < 2 * z + 3 := by linarith
  rw [lt_div_iff₀ hden]
  have hmul : z * ((2 + 3 / z) * s3Mean z) < z * 2 :=
    mul_lt_mul_of_pos_left hlin hz
  have hrew : z * ((2 + 3 / z) * s3Mean z) = s3Mean z * (2 * z + 3) := by
    field_simp [ne_of_gt hz]
  linarith

/-- Weak-coupling alignment upper bound (non-strict form):
    `s3Mean z ≤ (2 * z) / (2 * z + 3)` for all `z > 0`. -/
theorem s3Mean_le_rational_weak {z : ℝ} (hz : 0 < z) :
    s3Mean z ≤ (2 * z) / (2 * z + 3) :=
  le_of_lt (s3Mean_lt_rational_weak hz)

/-- Equivalent weak-coupling misalignment lower bound for all `z > 0`:
    `3 / (2 * z + 3) < 1 - s3Mean z`. -/
theorem one_sub_s3Mean_gt_rational_weak {z : ℝ} (hz : 0 < z) :
    3 / (2 * z + 3) < 1 - s3Mean z := by
  have h := s3Mean_lt_rational_weak hz
  have hden : (2 * z + 3 : ℝ) ≠ 0 := by linarith
  have heq : 1 - (2 * z) / (2 * z + 3) = 3 / (2 * z + 3) := by
    field_simp [hden]
    ring
  linarith

/-- Derivative of the Riccati lower barrier `z ↦ z / (z + 4)` for `z > -4`. -/
private lemma hasDerivAt_riccatiBarrier {z : ℝ} (hz : z + 4 ≠ 0) :
    HasDerivAt (fun t : ℝ => t / (t + 4)) (4 / (z + 4) ^ 2) z := by
  have hnum : HasDerivAt (fun t : ℝ => t) 1 z := hasDerivAt_id z
  have hden : HasDerivAt (fun t : ℝ => t + 4) 1 z := by
    simpa using (hasDerivAt_id z).add_const (4 : ℝ)
  have hdiv := hnum.div hden hz
  have heq : (1 * (z + 4) - z * 1) / (z + 4) ^ 2 = 4 / (z + 4) ^ 2 := by ring
  rwa [heq] at hdiv

/-- **Weak-Coupling Alignment Lower Bound (Riccati ODE Barrier, all `z ≥ 0`):**
    Using the exact fluctuation-dissipation Riccati ODE
    `d/dz (s3Mean z) = 1 - (3 / z) * s3Mean z - (s3Mean z)²`, proves
    `z / (z + 4) ≤ s3Mean z` for every `z ≥ 0`. -/
theorem s3Mean_ge_rational_weak {z : ℝ} (hz : 0 ≤ z) :
    z / (z + 4) ≤ s3Mean z := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · simp [s3Mean_zero]
  by_contra hlt
  have hlt' : s3Mean z < z / (z + 4) := lt_of_not_ge hlt
  let h : ℝ → ℝ := fun t => s3Mean t - t / (t + 4)
  have hh_deriv : ∀ t ∈ Icc (0 : ℝ) z,
      HasDerivAt h (s3Var t - 4 / (t + 4) ^ 2) t := by
    intro t ht
    have ht4 : t + 4 ≠ 0 := by linarith [ht.1]
    exact (hasDerivAt_s3Mean t).sub (hasDerivAt_riccatiBarrier ht4)
  have hh_cont : ContinuousOn h (Icc (0 : ℝ) z) :=
    fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt
  have hne : (Icc (0 : ℝ) z).Nonempty := ⟨0, left_mem_Icc.mpr hz_pos.le⟩
  obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn hne hh_cont
  have hhz_neg : h z < 0 := sub_lt_zero.mpr hlt'
  have hhc_neg : h c < 0 := lt_of_le_of_lt (hc_min (right_mem_Icc.mpr hz_pos.le)) hhz_neg
  have hh0 : h 0 = 0 := by simp [h, s3Mean_zero]
  have hc_pos : 0 < c := by
    rcases eq_or_lt_of_le hc_mem.1 with rfl | hpos
    · linarith
    · exact hpos
  have hc4_pos : 0 < c + 4 := by linarith
  have hc4_ne : c + 4 ≠ 0 := ne_of_gt hc4_pos
  have hr_pos : 0 < s3Mean c := s3Mean_pos hc_pos
  have hr_lt : s3Mean c < c / (c + 4) := sub_lt_zero.mp hhc_neg
  have hderiv_pos : 0 < s3Var c - 4 / (c + 4) ^ 2 := by
    rw [s3Var_sd_identity (ne_of_gt hc_pos)]
    have h1 : (3 / c) * s3Mean c < (3 / c) * (c / (c + 4)) :=
      mul_lt_mul_of_pos_left hr_lt (div_pos (by norm_num) hc_pos)
    have h2 : (s3Mean c) ^ 2 < (c / (c + 4)) ^ 2 := by
      nlinarith
    have hbar :
        1 - (3 / c) * (c / (c + 4)) - (c / (c + 4)) ^ 2 - 4 / (c + 4) ^ 2 =
          5 * c / (c + 4) ^ 2 := by
      field_simp [ne_of_gt hc_pos, hc4_ne]
      ring
    have h5pos : 0 < 5 * c / (c + 4) ^ 2 := by positivity
    linarith
  have hslope : Tendsto (slope h c) (𝓝[≠] c) (𝓝 (s3Var c - 4 / (c + 4) ^ 2)) :=
    hasDerivAt_iff_tendsto_slope.mp (hh_deriv c hc_mem)
  have hslope_lt : Tendsto (slope h c) (𝓝[<] c) (𝓝 (s3Var c - 4 / (c + 4) ^ 2)) :=
    hslope.mono_left (nhdsWithin_mono c fun _ hx => ne_of_lt hx)
  have hev_pos : ∀ᶠ x in 𝓝[<] c, 0 < slope h c x :=
    hslope_lt.eventually (Ioi_mem_nhds hderiv_pos)
  have hev_mem : ∀ᶠ x in 𝓝[<] c, x ∈ Ioo (0 : ℝ) c :=
    Ioo_mem_nhdsLT hc_pos
  obtain ⟨x, hx_slope, hx_Ioo⟩ := (hev_pos.and hev_mem).exists
  have hx_mem : x ∈ Icc (0 : ℝ) z := ⟨le_of_lt hx_Ioo.1, le_trans (le_of_lt hx_Ioo.2) hc_mem.2⟩
  have hx_ge : h c ≤ h x := hc_min hx_mem
  have hxc_neg : x - c < 0 := sub_lt_zero.mpr hx_Ioo.2
  have hslope_le : slope h c x ≤ 0 := by
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx_ge) hxc_neg.le
  linarith

/-- Equivalent weak-coupling misalignment upper bound for all `z ≥ 0`:
    `1 - s3Mean z ≤ 4 / (z + 4)`. -/
theorem one_sub_s3Mean_le_rational_weak {z : ℝ} (hz : 0 ≤ z) :
    1 - s3Mean z ≤ 4 / (z + 4) := by
  have h := s3Mean_ge_rational_weak hz
  have hden : z + 4 ≠ 0 := by linarith
  have heq : 1 - z / (z + 4) = 4 / (z + 4) := by
    field_simp [hden]
    ring
  linarith

/-- **Exact `O(1 / z)` Weak-Coupling Susceptibility Upper Bound (all `z ≥ 0`):**
    `s3Var z ≤ (5 * z + 4) / (z + 4)²` (attaining the exact value `1 / 4` at `z = 0`). -/
theorem s3Var_le_rational_weak {z : ℝ} (hz : 0 ≤ z) :
    s3Var z ≤ (5 * z + 4) / (z + 4) ^ 2 := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [s3Var_zero]
    norm_num
  rw [s3Var_sd_identity (ne_of_gt hz_pos)]
  have hr_ge : z / (z + 4) ≤ s3Mean z := s3Mean_ge_rational_weak hz
  have hz4_pos : 0 < z + 4 := by linarith
  have hz4_ne : z + 4 ≠ 0 := ne_of_gt hz4_pos
  have hf_pos : 0 < z / (z + 4) := div_pos hz_pos hz4_pos
  have h1 : (3 / z) * (z / (z + 4)) ≤ (3 / z) * s3Mean z :=
    mul_le_mul_of_nonneg_left hr_ge (div_nonneg (by norm_num) hz)
  have h2 : (z / (z + 4)) ^ 2 ≤ (s3Mean z) ^ 2 := by nlinarith
  have hbar :
      1 - (3 / z) * (z / (z + 4)) - (z / (z + 4)) ^ 2 = (5 * z + 4) / (z + 4) ^ 2 := by
    field_simp [ne_of_gt hz_pos, hz4_ne]
    ring
  linarith

/-- Clean uniform `O(1 / (z + 4))` susceptibility bound for all `z ≥ 0`:
    `s3Var z ≤ 5 / (z + 4)`. -/
theorem s3Var_le_five_div_add_four {z : ℝ} (hz : 0 ≤ z) :
    s3Var z ≤ 5 / (z + 4) := by
  have h := s3Var_le_rational_weak hz
  have hz4_pos : 0 < z + 4 := by linarith
  have hle : (5 * z + 4) / (z + 4) ^ 2 ≤ 5 / (z + 4) := by
    rw [div_le_div_iff₀ (pow_pos hz4_pos 2) hz4_pos]
    nlinarith
  exact le_trans h hle

/-- Clean `O(1 / z)` susceptibility upper bound for all `z > 0`:
    `s3Var z < 5 / z`. -/
theorem s3Var_lt_five_div {z : ℝ} (hz : 0 < z) :
    s3Var z < 5 / z := by
  have h := s3Var_le_five_div_add_four hz.le
  have hlt : 5 / (z + 4) < 5 / z :=
    div_lt_div_of_pos_left (by norm_num) hz (by linarith)
  exact lt_of_le_of_lt h hlt

-- ============================================================================
-- Section 2: Exact Continuous `S³` Large-Field Exponential Suppression
-- ============================================================================

/-- Nonnegativity of `s3DefectMass z (1 - δ)` for `δ ≤ 2` (in particular `δ ∈ (0, 1]`). -/
lemma s3DefectMass_nonneg {z δ : ℝ} (hδ : δ ≤ 1) :
    0 ≤ s3DefectMass z (1 - δ) := by
  unfold s3DefectMass
  refine intervalIntegral.integral_nonneg (by linarith) ?_
  intro x _
  exact s3Weight_nonneg z x

/-- **Exact Upper Bound on the Continuous `S³` Large-Field Defect Mass:**
    For all `z ≥ 0` and `δ ∈ (0, 1]`,
    `s3DefectMass z (1 - δ) ≤ (π / 2) * exp (z * (1 - δ))`. -/
theorem s3DefectMass_le_exp {z δ : ℝ} (hz : 0 ≤ z) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    s3DefectMass z (1 - δ) ≤ (Real.pi / 2) * Real.exp (z * (1 - δ)) := by
  have hsqrt_cont : Continuous (fun x : ℝ => Real.sqrt (1 - x ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have hstep1 :
      s3DefectMass z (1 - δ) ≤
        ∫ x in (-1 : ℝ)..(1 - δ), Real.exp (z * (1 - δ)) * Real.sqrt (1 - x ^ 2) := by
    unfold s3DefectMass
    refine intervalIntegral.integral_mono_on (by linarith)
      ((s3Weight_continuous z).intervalIntegrable (-1) (1 - δ))
      ((continuous_const.mul hsqrt_cont).intervalIntegrable (-1) (1 - δ)) ?_
    intro x hx
    unfold s3Weight
    have hexp : Real.exp (z * x) ≤ Real.exp (z * (1 - δ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hz)
    exact mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hstep1
  have hsplit :
      (∫ x in (-1 : ℝ)..(1 - δ), Real.sqrt (1 - x ^ 2)) +
        (∫ x in (1 - δ)..(1 : ℝ), Real.sqrt (1 - x ^ 2)) =
      ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hsqrt_cont.intervalIntegrable (-1) (1 - δ))
      (hsqrt_cont.intervalIntegrable (1 - δ) 1)
  have htail_nn : 0 ≤ ∫ x in (1 - δ)..(1 : ℝ), Real.sqrt (1 - x ^ 2) :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => Real.sqrt_nonneg _
  have hfull : (∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2)) = Real.pi / 2 := by
    have h0 := s3Moment_zero_zero
    unfold s3Moment s3Weight at h0
    simpa using h0
  have hint_le : (∫ x in (-1 : ℝ)..(1 - δ), Real.sqrt (1 - x ^ 2)) ≤ Real.pi / 2 := by
    linarith
  have hmul :
      Real.exp (z * (1 - δ)) * (∫ x in (-1 : ℝ)..(1 - δ), Real.sqrt (1 - x ^ 2)) ≤
        Real.exp (z * (1 - δ)) * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
  linarith

/-- **Exact Lower Bound on the Continuous `S³` Partition Function `s3Moment z 0`:**
    For all `z ≥ 0` and `δ ∈ (0, 1]`, restricting the integral to `[1 - δ / 2, 1 - δ / 4]`
    yields `(δ * √δ / 8) * exp (z * (1 - δ / 2)) ≤ s3Moment z 0`. -/
theorem s3Moment_zero_ge_exp {z δ : ℝ} (hz : 0 ≤ z) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (δ * Real.sqrt δ / 8) * Real.exp (z * (1 - δ / 2)) ≤ s3Moment z 0 := by
  set a : ℝ := 1 - δ / 2
  set b : ℝ := 1 - δ / 4
  have ha_ge : (-1 : ℝ) ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hb_le : b ≤ 1 := by dsimp [b]; linarith
  have hrew : s3Moment z 0 = ∫ x in (-1 : ℝ)..1, s3Weight z x := by
    simp [s3Moment]
  rw [hrew]
  have hsplit1 :
      (∫ x in (-1 : ℝ)..a, s3Weight z x) + (∫ x in a..1, s3Weight z x) =
        ∫ x in (-1 : ℝ)..1, s3Weight z x :=
    intervalIntegral.integral_add_adjacent_intervals
      ((s3Weight_continuous z).intervalIntegrable (-1) a)
      ((s3Weight_continuous z).intervalIntegrable a 1)
  have hsplit2 :
      (∫ x in a..b, s3Weight z x) + (∫ x in b..1, s3Weight z x) =
        ∫ x in a..1, s3Weight z x :=
    intervalIntegral.integral_add_adjacent_intervals
      ((s3Weight_continuous z).intervalIntegrable a b)
      ((s3Weight_continuous z).intervalIntegrable b 1)
  have hleft_nn : 0 ≤ ∫ x in (-1 : ℝ)..a, s3Weight z x :=
    intervalIntegral.integral_nonneg ha_ge fun x _ => s3Weight_nonneg z x
  have hright_nn : 0 ≤ ∫ x in b..1, s3Weight z x :=
    intervalIntegral.integral_nonneg hb_le fun x _ => s3Weight_nonneg z x
  have hsub_le : (∫ x in a..b, s3Weight z x) ≤ ∫ x in (-1 : ℝ)..1, s3Weight z x := by
    linarith
  have hconst_le :
      (∫ _x in a..b, Real.exp (z * a) * (Real.sqrt δ / 2)) ≤
        ∫ x in a..b, s3Weight z x := by
    refine intervalIntegral.integral_mono_on hab
      (continuous_const.intervalIntegrable a b)
      ((s3Weight_continuous z).intervalIntegrable a b) ?_
    intro x hx
    unfold s3Weight
    have hexp : Real.exp (z * a) ≤ Real.exp (z * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.1 hz)
    have h1mx : δ / 4 ≤ 1 - x := by dsimp [b] at hx; linarith [hx.2]
    have h1px : 1 ≤ 1 + x := by dsimp [a] at hx; linarith [hx.1]
    have h1mx2 : δ / 4 ≤ 1 - x ^ 2 := by nlinarith
    have hsqrt4 : Real.sqrt (δ / 4) = Real.sqrt δ / 2 := by
      rw [Real.sqrt_div hδ0.le]
      have h4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h4]
    have hsqrt : Real.sqrt δ / 2 ≤ Real.sqrt (1 - x ^ 2) := by
      rw [← hsqrt4]
      exact Real.sqrt_le_sqrt h1mx2
    exact mul_le_mul hexp hsqrt (by positivity) (Real.exp_pos _).le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hconst_le
  have hba : (b - a) * (Real.exp (z * a) * (Real.sqrt δ / 2)) =
      (δ * Real.sqrt δ / 8) * Real.exp (z * (1 - δ / 2)) := by
    dsimp [a, b]
    ring
  linarith

/-- **Headline Theorem (`s3_large_field_exp_suppression`):**
    Exact non-perturbative large-field exponential suppression derived directly from the
    actual continuous `SU(2) ≅ S³` Wilson integral with ZERO external assumptions.
    For ALL `z > 0` and ALL `δ ∈ (0, 1]`:
    `s3DefectMass z (1 - δ) / s3Moment z 0 ≤ (4 * π / (δ * √δ)) * exp (-(z * δ / 2))`. -/
theorem s3_large_field_exp_suppression {z δ : ℝ} (hz : 0 < z) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    s3DefectMass z (1 - δ) / s3Moment z 0 ≤
      (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-(z * δ / 2)) := by
  have hnum : s3DefectMass z (1 - δ) ≤ (Real.pi / 2) * Real.exp (z * (1 - δ)) :=
    s3DefectMass_le_exp hz.le hδ0 hδ1
  have hden : (δ * Real.sqrt δ / 8) * Real.exp (z * (1 - δ / 2)) ≤ s3Moment z 0 :=
    s3Moment_zero_ge_exp hz.le hδ0 hδ1
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hden_pos : 0 < (δ * Real.sqrt δ / 8) * Real.exp (z * (1 - δ / 2)) := by positivity
  have hnum_nn : 0 ≤ (Real.pi / 2) * Real.exp (z * (1 - δ)) := by
    have := Real.pi_pos
    positivity
  have hdiv :
      s3DefectMass z (1 - δ) / s3Moment z 0 ≤
        ((Real.pi / 2) * Real.exp (z * (1 - δ))) /
          ((δ * Real.sqrt δ / 8) * Real.exp (z * (1 - δ / 2))) :=
    div_le_div₀ hnum_nn hnum hden_pos hden
  have hrew :
      ((Real.pi / 2) * Real.exp (z * (1 - δ))) /
          ((δ * Real.sqrt δ / 8) * Real.exp (z * (1 - δ / 2))) =
        (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-(z * δ / 2)) := by
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ0
    have hsq_ne : Real.sqrt δ ≠ 0 := ne_of_gt hsqrt_pos
    have hexp_ne : Real.exp (z * (1 - δ / 2)) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hexp_div :
        Real.exp (z * (1 - δ)) / Real.exp (z * (1 - δ / 2)) = Real.exp (-(z * δ / 2)) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [← hexp_div]
    field_simp [hδ_ne, hsq_ne, hexp_ne]
    ring
  rwa [hrew] at hdiv

-- ============================================================================
-- Section 3: All-Scale Balaban RG Summability & Continuum Mass-Gap Survival
-- ============================================================================

/-- **Per-Scale `S³` Large-Field Probability Bounded by Balaban's Exponential Error:**
    At every RG scale `k : ℕ`, along the 1-loop asymptotic-freedom dyadic running
    coupling `g_k² = gSq b₀ g₀Sq k` with effective link field `z_k = c_link / g_k²`,
    the actual continuous `S³` large-field defect probability is bounded by
    `(4 * π / (δ * √δ)) * exp (-(c_link * δ / 2) / g_k²)`. -/
theorem s3_large_field_prob_le_largeFieldErr
    {c_link δ b₀ g₀Sq : ℝ}
    (hc : 0 < c_link) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hb : 0 < b₀) (hg : 0 < g₀Sq)
    (k : ℕ) :
    s3DefectMass (c_link / gSq b₀ g₀Sq k) (1 - δ) /
        s3Moment (c_link / gSq b₀ g₀Sq k) 0 ≤
      (4 * Real.pi / (δ * Real.sqrt δ)) *
        Real.exp (-(c_link * δ / 2) / gSq b₀ g₀Sq k) := by
  have hgk_pos : 0 < gSq b₀ g₀Sq k := gSq_pos hb hg k
  have hzk_pos : 0 < c_link / gSq b₀ g₀Sq k := div_pos hc hgk_pos
  have h := s3_large_field_exp_suppression hzk_pos hδ0 hδ1
  have harg : -((c_link / gSq b₀ g₀Sq k) * δ / 2) = -(c_link * δ / 2) / gSq b₀ g₀Sq k := by
    field_simp [ne_of_gt hgk_pos]
  rwa [harg] at h

/-- **All-Scale Summability of the Continuous `SU(2) ≅ S³` Large-Field Probability:**
    Along the 4D `SU(2)` 1-loop asymptotic-freedom dyadic running coupling
    `g_k² = gSq (ymBeta0 2) g₀Sq k` with `z_k = c_link / g_k²`, the actual continuous
    `S³` single-link large-field defect probability is summable across ALL RG scales `k : ℕ`. -/
theorem summable_s3_large_field_prob
    {c_link δ g₀Sq : ℝ}
    (hc : 0 < c_link) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hg : 0 < g₀Sq) :
    Summable (fun k : ℕ =>
      s3DefectMass (c_link / gSq (ymBeta0 2) g₀Sq k) (1 - δ) /
        s3Moment (c_link / gSq (ymBeta0 2) g₀Sq k) 0) := by
  have hdom :
      Summable (fun k : ℕ =>
        (4 * Real.pi / (δ * Real.sqrt δ)) *
          Real.exp (-(c_link * δ / 2) / gSq (ymBeta0 2) g₀Sq k)) :=
    (summable_largeFieldErr (by positivity : 0 < c_link * δ / 2) ymBeta0_two_pos hg).mul_left
      (4 * Real.pi / (δ * Real.sqrt δ))
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hdom
  · exact div_nonneg (s3DefectMass_nonneg hδ1) (s3Moment_zero_pos _).le
  · exact s3_large_field_prob_le_largeFieldErr hc hδ0 hδ1 ymBeta0_two_pos hg k

/-- **Continuum Mass-Gap Survival with Large-Field Channel Discharged from the Continuous
    `SU(2) ≅ S³` Wilson Integral:**
    Plugs `s3_large_field_prob_le_largeFieldErr` directly into
    `BalabanSmallLargeFieldRG.suN_balaban_continuum_mass_gap_survival` for `SU(2)`:
    for any `c_link > 0`, `δ ∈ (0, 1]`, `g₀Sq > 0`, `C_pert ≥ 0`, and geometric
    multiplicity `C_geom ≥ 0`, there exists a UV scale `k₀ : ℕ` such that any
    multiscale mass-gap sequence `m` with `m k₀ > 0`, `(1 - ε k) * m k ≤ m (k + 1)`,
    and per-scale loss bounded by 2-loop perturbative `C_pert * g_k⁴` plus
    `C_geom` times the **actual continuous `S³` large-field defect probability**
    survives uniformly for all `k ≥ k₀` with strictly positive lower bound
    `m k₀ * exp (-2 * ∑' j, ε (k₀ + j))`. -/
theorem su2_physical_large_field_continuum_mass_gap_survival
    {c_link δ C_pert C_geom g₀Sq : ℝ}
    (hc : 0 < c_link) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hCgeom : 0 ≤ C_geom) (hg : 0 < g₀Sq) :
    ∃ k₀ : ℕ,
      (∀ k ≥ k₀,
        balabanErr C_pert (C_geom * (4 * Real.pi / (δ * Real.sqrt δ)))
          (c_link * δ / 2) (ymBeta0 2) g₀Sq k ≤ 1 / 2) ∧
      ∀ (m ε : ℕ → ℝ),
        0 < m k₀ →
        (∀ k : ℕ, 0 ≤ ε k) →
        (∀ k : ℕ,
          ε k ≤ C_pert * (gSq (ymBeta0 2) g₀Sq k) ^ 2 +
            C_geom * (s3DefectMass (c_link / gSq (ymBeta0 2) g₀Sq k) (1 - δ) /
              s3Moment (c_link / gSq (ymBeta0 2) g₀Sq k) 0)) →
        (∀ k : ℕ, (1 - ε k) * m k ≤ m (k + 1)) →
        0 < m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ∧
        ∀ k ≥ k₀, m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ≤ m k := by
  obtain ⟨k₀, hk₀, hsurv⟩ :=
    suN_balaban_continuum_mass_gap_survival (N := 2) (by decide)
      (C_pert := C_pert)
      (C_lf := C_geom * (4 * Real.pi / (δ * Real.sqrt δ)))
      (c := c_link * δ / 2)
      (by positivity) hg
  refine ⟨k₀, hk₀, ?_⟩
  intro m ε hmk₀ hε_nn hε_phys hstep
  refine hsurv m ε hmk₀ hε_nn ?_ hstep
  intro k
  have hlf := s3_large_field_prob_le_largeFieldErr hc hδ0 hδ1 ymBeta0_two_pos hg k
  have hmul := mul_le_mul_of_nonneg_left hlf hCgeom
  unfold balabanErr
  linarith [hε_phys k]

/-- Standard 4D `SU(2)` Wilson coupling specialization (`c_link = 4`, i.e. `β_k = 4 / g_k²`,
    yielding large-field exponent `-(2 * δ) / g_k²`). -/
theorem su2_wilson_beta_large_field_continuum_mass_gap_survival
    {δ C_pert C_geom g₀Sq : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hCgeom : 0 ≤ C_geom) (hg : 0 < g₀Sq) :
    ∃ k₀ : ℕ,
      (∀ k ≥ k₀,
        balabanErr C_pert (C_geom * (4 * Real.pi / (δ * Real.sqrt δ)))
          (2 * δ) (ymBeta0 2) g₀Sq k ≤ 1 / 2) ∧
      ∀ (m ε : ℕ → ℝ),
        0 < m k₀ →
        (∀ k : ℕ, 0 ≤ ε k) →
        (∀ k : ℕ,
          ε k ≤ C_pert * (gSq (ymBeta0 2) g₀Sq k) ^ 2 +
            C_geom * (s3DefectMass (4 / gSq (ymBeta0 2) g₀Sq k) (1 - δ) /
              s3Moment (4 / gSq (ymBeta0 2) g₀Sq k) 0)) →
        (∀ k : ℕ, (1 - ε k) * m k ≤ m (k + 1)) →
        0 < m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ∧
        ∀ k ≥ k₀, m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ≤ m k := by
  have h := su2_physical_large_field_continuum_mass_gap_survival
    (c_link := 4) (δ := δ) (C_pert := C_pert) (C_geom := C_geom) (g₀Sq := g₀Sq)
    (by norm_num) hδ0 hδ1 hCgeom hg
  have h2 : (4 : ℝ) * δ / 2 = 2 * δ := by ring
  simpa [h2] using h

end MathIR.YM.WilsonWeakCouplingLargeFieldSuppression

#print axioms MathIR.YM.WilsonWeakCouplingLargeFieldSuppression.s3Mean_lt_rational_weak
#print axioms MathIR.YM.WilsonWeakCouplingLargeFieldSuppression.s3Mean_le_rational_weak
#print axioms MathIR.YM.WilsonWeakCouplingLargeFieldSuppression.one_sub_s3Mean_gt_rational_weak
#print axioms MathIR.YM.WilsonWeakCouplingLargeFieldSuppression.s3Mean_ge_rational_weak
#print axioms MathIR.YM.WilsonWeakCouplingLargeFieldSuppression.one_sub_s3Mean_le_rational_weak
#print axioms MathIR.YM.WilsonWeakCouplingLargeFieldSuppression.s3Var_le_rational_weak
#print axioms MathIR.YM.WilsonWeakCouplingLargeFieldSuppression.s3Var_le_five_div_add_four
#print axioms MathIR.YM.WilsonWeakCouplingLargeFieldSuppression.s3Var_lt_five_div
#print axioms MathIR.YM.WilsonWeakCouplingLargeFieldSuppression.s3DefectMass_le_exp
#print axioms MathIR.YM.WilsonWeakCouplingLargeFieldSuppression.s3Moment_zero_ge_exp
#print axioms MathIR.YM.WilsonWeakCouplingLargeFieldSuppression.s3_large_field_exp_suppression
#print axioms MathIR.YM.WilsonWeakCouplingLargeFieldSuppression.s3_large_field_prob_le_largeFieldErr
#print axioms MathIR.YM.WilsonWeakCouplingLargeFieldSuppression.summable_s3_large_field_prob
#print axioms MathIR.YM.WilsonWeakCouplingLargeFieldSuppression.su2_physical_large_field_continuum_mass_gap_survival
#print axioms MathIR.YM.WilsonWeakCouplingLargeFieldSuppression.su2_wilson_beta_large_field_continuum_mass_gap_survival
