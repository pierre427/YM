/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanMultiScaleChartPropagationBridge
import MathIR.YM.BalabanCoupledMultiBlockRGContractionBridge
import MathIR.YM.WilsonSmallFieldTwoLoopRGBridge

/-!
# Multi-Scale AF Running-Coupling Summability & 1-Loop Log-Det Bridge (Wall 1b)

This module snaps together:

1. `MathIR.YM.BalabanMultiScaleChartPropagationBridge` (`MultiScaleChartTailBudget`,
   `MultiScaleChartTailBudget.cumulative_le`),
2. `MathIR.YM.BalabanCoupledMultiBlockRGContractionBridge` (`su2_one_loop_schur_det_running_coupling_shift`,
   `coupled_multiblock_all_scales_rg_survival`, `kpCouplingThreshold`, `su2_b0_step`),
3. `MathIR.YM.WilsonSmallFieldTwoLoopRGBridge` (`wilsonQuarticRemainder`, `wilsonQuarticRemainder_bounds`,
   `summable_wilson_small_field_two_loop`),
4. `MathIR.YM.BalabanSmallLargeFieldRGBridge` (`balabanErr`, `balabanErr_nonneg`,
   `summable_balabanErr`, `gSq`, `ymBeta0`, `ymBeta0_two_pos`).

## What this module establishes

- **Part A (Uniform all-scale chart-tail upper bounds via summable majorants):**
  Any `MultiScaleChartTailBudget` whose per-scale increments `B.factor j * B.tail j` are dominated
  by a nonnegative summable sequence `R : ℕ → ℝ` obeys the scale-uniform bound
  `B.eps J ≤ B.eps 0 + ∑' j, R j` for every `J : ℕ` (with a two-channel small-field + large-field
  variant).

- **Part B (4D `SU(2)` 1-loop AF running-coupling summability of chart-tail budgets):**
  Instantiates Part A with (i) the exact non-Abelian `SU(2)` quartic Wilson action remainder
  `wilsonQuarticRemainder` along `gSq (ymBeta0 2) g₀Sq j` (via `summable_wilson_small_field_two_loop`)
  plus any summable large-field channel, and (ii) the combined `balabanErr` channel
  `O(g_k⁴) + O(exp(-c_P / g_k²))` (via `summable_balabanErr`).

- **Part C (1-loop `log det H(V)` running-coupling shift & joint all-scale RG survival):**
  Specializes `su2_one_loop_schur_det_running_coupling_shift` directly along the 1-loop AF running
  coupling `g_k = √(gSq (ymBeta0 2) (g₀^2) k)`, and combines `coupled_multiblock_all_scales_rg_survival`
  with `MultiScaleChartTailBudget.cumulative_le_tsum_balabanErr` to package uniform KP convergence,
  irrelevant-remainder summability, positive mass-gap survival, and scale-uniform chart-tail control
  in one theorem.

## `what_it_does_not_establish`

- This module does **not** derive from the interacting 4D `SU(2)` Wilson path integral that the
  actual multi-scale chart-propagation increments `B.factor j * B.tail j` satisfy the majorization
  hypotheses `≤ balabanErr ... j` or `≤ C_sf_geom * wilsonQuarticRemainder ... + R_lf j`, nor does
  it derive the 1-loop Schur-complement trace identity `(1/2) * tr Δ_k = su2_b0_step * log 2` or
  the Hilbert–Schmidt bound `tr(Δ_k * Δ_k) ≤ 2 * C_2loop` from the full gauge-covariant Balaban
  blocking operator across all scales `k`.
- All per-scale majorization, eigenvalue, trace, and recursion assumptions remain explicit
  hypotheses. This module does not close Wall 1 unconditionally, touch Wall 2, or prove a continuum
  4D Yang–Mills mass gap.
-/

set_option autoImplicit false

open Filter Topology
open scoped BigOperators

namespace MathIR.YM.BalabanMultiScaleAFSummabilityBridge

open MathIR.YM.BalabanMultiScaleChartPropagationBridge
open MathIR.YM.BalabanCoupledMultiBlockRGContraction
open MathIR.YM.BalabanSmallLargeFieldRG
open MathIR.YM.WilsonSmallFieldTwoLoopRGBridge

/-! ## Part A. Scale-uniform chart-tail budget from any summable majorant -/

/-- If the per-scale increments `B.factor j * B.tail j` of a `MultiScaleChartTailBudget` are
majorized by a nonnegative summable sequence `R`, then the cumulative large-field budget `B.eps J`
is bounded uniformly over ALL scales `J : ℕ` by `B.eps 0 + ∑' j, R j`. -/
theorem MultiScaleChartTailBudget.cumulative_le_tsum
    (B : MultiScaleChartTailBudget) {R : ℕ → ℝ}
    (hR_nn : ∀ j, 0 ≤ R j) (hR_sum : Summable R)
    (hdom : ∀ j, B.factor j * B.tail j ≤ R j) (J : ℕ) :
    B.eps J ≤ B.eps 0 + ∑' j, R j := by
  have h1 := B.cumulative_le J
  have h2 : ∑ j ∈ Finset.range J, B.factor j * B.tail j ≤ ∑ j ∈ Finset.range J, R j :=
    Finset.sum_le_sum fun j _ => hdom j
  have h3 : ∑ j ∈ Finset.range J, R j ≤ ∑' j, R j :=
    hR_sum.sum_le_tsum (Finset.range J) fun j _ => hR_nn j
  linarith

/-- Two-channel (small-field + large-field) scale-uniform chart-tail budget bound. -/
theorem MultiScaleChartTailBudget.cumulative_le_tsum_of_two_channels
    (B : MultiScaleChartTailBudget) {C_sf C_lf : ℝ}
    (hCsf : 0 ≤ C_sf) (hClf : 0 ≤ C_lf)
    {R_sf R_lf : ℕ → ℝ}
    (hRsf_nn : ∀ j, 0 ≤ R_sf j) (hRlf_nn : ∀ j, 0 ≤ R_lf j)
    (hRsf_sum : Summable R_sf) (hRlf_sum : Summable R_lf)
    (hdom : ∀ j, B.factor j * B.tail j ≤ C_sf * R_sf j + C_lf * R_lf j) (J : ℕ) :
    B.eps J ≤ B.eps 0 + C_sf * (∑' j, R_sf j) + C_lf * (∑' j, R_lf j) := by
  have hsum : Summable (fun j => C_sf * R_sf j + C_lf * R_lf j) :=
    (hRsf_sum.mul_left C_sf).add (hRlf_sum.mul_left C_lf)
  have hnn : ∀ j, 0 ≤ C_sf * R_sf j + C_lf * R_lf j := fun j =>
    add_nonneg (mul_nonneg hCsf (hRsf_nn j)) (mul_nonneg hClf (hRlf_nn j))
  have h := MultiScaleChartTailBudget.cumulative_le_tsum B hnn hsum hdom J
  rw [hRsf_sum.mul_left C_sf |>.tsum_add (hRlf_sum.mul_left C_lf),
    tsum_mul_left, tsum_mul_left] at h
  linarith

/-! ## Part B. 4D `SU(2)` 1-loop AF running-coupling summability of chart-tail budgets -/

/-- Scale-uniform chart-tail budget bound driven by the exact non-Abelian `SU(2)` quartic Wilson
action remainder along the 1-loop AF flow `gSq (ymBeta0 2) g₀Sq j` plus any summable large-field
channel `R_lf`. -/
theorem MultiScaleChartTailBudget.cumulative_le_tsum_wilson_small_field
    (B : MultiScaleChartTailBudget) {g₀Sq C_sf C_sf_geom : ℝ}
    (hg : 0 < g₀Sq) (hCgeom : 0 ≤ C_sf_geom)
    (F : ℕ → Fin 3 → ℝ)
    (hsf : ∀ j : ℕ, vec3NormSq (F j) ≤ C_sf * Real.sqrt (gSq (ymBeta0 2) g₀Sq j))
    {R_lf : ℕ → ℝ} (hRlf_nn : ∀ j, 0 ≤ R_lf j) (hRlf_sum : Summable R_lf)
    (hdom : ∀ j, B.factor j * B.tail j ≤
      C_sf_geom * wilsonQuarticRemainder (Real.sqrt (gSq (ymBeta0 2) g₀Sq j)) (F j) + R_lf j)
    (J : ℕ) :
    B.eps J ≤ B.eps 0 +
      C_sf_geom * (∑' j, wilsonQuarticRemainder (Real.sqrt (gSq (ymBeta0 2) g₀Sq j)) (F j)) +
      ∑' j, R_lf j := by
  have hq_nn : ∀ j, 0 ≤ wilsonQuarticRemainder (Real.sqrt (gSq (ymBeta0 2) g₀Sq j)) (F j) := by
    intro j
    have hpos : 0 < Real.sqrt (gSq (ymBeta0 2) g₀Sq j) :=
      Real.sqrt_pos.mpr (gSq_pos ymBeta0_two_pos hg j)
    exact (wilsonQuarticRemainder_bounds hpos (F j)).1
  have hq_sum := summable_wilson_small_field_two_loop hg F hsf
  have hdom' : ∀ j, B.factor j * B.tail j ≤
      C_sf_geom * wilsonQuarticRemainder (Real.sqrt (gSq (ymBeta0 2) g₀Sq j)) (F j) +
      1 * R_lf j := by
    intro j
    simpa [one_mul] using hdom j
  have h := MultiScaleChartTailBudget.cumulative_le_tsum_of_two_channels B hCgeom zero_le_one
    hq_nn hRlf_nn hq_sum hRlf_sum hdom' J
  simpa [one_mul] using h

/-- Scale-uniform chart-tail budget bound driven by the combined 4D `SU(2)` Balaban small+large
field error channel `balabanErr C_sf C_lf c_P (ymBeta0 2) (g₀^2) j`. -/
theorem MultiScaleChartTailBudget.cumulative_le_tsum_balabanErr
    (B : MultiScaleChartTailBudget) {C_sf C_lf c_P g₀ : ℝ}
    (hCsf : 0 ≤ C_sf) (hClf : 0 ≤ C_lf) (hcP : 0 < c_P) (hg0 : 0 < g₀)
    (hdom : ∀ j, B.factor j * B.tail j ≤ balabanErr C_sf C_lf c_P (ymBeta0 2) (g₀ ^ 2) j)
    (J : ℕ) :
    B.eps J ≤ B.eps 0 + ∑' j, balabanErr C_sf C_lf c_P (ymBeta0 2) (g₀ ^ 2) j := by
  have hg02 : 0 < g₀ ^ 2 := sq_pos_of_pos hg0
  have hnn : ∀ j, 0 ≤ balabanErr C_sf C_lf c_P (ymBeta0 2) (g₀ ^ 2) j := fun j =>
    balabanErr_nonneg hCsf hClf j
  have hsum : Summable (balabanErr C_sf C_lf c_P (ymBeta0 2) (g₀ ^ 2)) :=
    summable_balabanErr hcP ymBeta0_two_pos hg02
  exact MultiScaleChartTailBudget.cumulative_le_tsum B hnn hsum hdom J

/-! ## Part C. 1-loop `log det H(V)` running-coupling shift & joint all-scale RG survival -/

/-- Direct instantiation of `su2_one_loop_schur_det_running_coupling_shift` at RG scale `k` along
the 4D `SU(2)` 1-loop asymptotic-freedom running coupling `g_k = √(gSq (ymBeta0 2) (g₀^2) k)`. -/
theorem su2_one_loop_log_det_running_coupling_step {n : ℕ}
    {Δ_k : Matrix (Fin n) (Fin n) ℝ} (hΔ : Δ_k.IsHermitian)
    {β_k g₀ C_2loop : ℝ} (hg0 : 0 < g₀) (k : ℕ)
    (heig : ∀ i : Fin n,
      |(isHermitian_smul_real hΔ (gSq (ymBeta0 2) (g₀ ^ 2) k)).eigenvalues i| ≤ 1 / 2)
    (htr_1loop : (1 / 2 : ℝ) * Matrix.trace Δ_k = su2_b0_step * Real.log 2)
    (hHS : Matrix.trace (Δ_k * Δ_k) ≤ 2 * C_2loop) :
    let g_k := Real.sqrt (gSq (ymBeta0 2) (g₀ ^ 2) k)
    let β_next := β_k - (1 / (2 * g_k ^ 2)) * Real.log (1 + g_k ^ 2 • Δ_k).det
    let δ_k := su2_b0_step * Real.log 2 - (1 / (2 * g_k ^ 2)) * Real.log (1 + g_k ^ 2 • Δ_k).det
    0 < (1 + g_k ^ 2 • Δ_k).det ∧
    β_next = β_k - su2_b0_step * Real.log 2 + δ_k ∧
    |δ_k| ≤ C_2loop * gSq (ymBeta0 2) (g₀ ^ 2) k := by
  have hg02 : 0 < g₀ ^ 2 := sq_pos_of_pos hg0
  have hgk2_pos : 0 < gSq (ymBeta0 2) (g₀ ^ 2) k := gSq_pos ymBeta0_two_pos hg02 k
  have hgk_pos : 0 < Real.sqrt (gSq (ymBeta0 2) (g₀ ^ 2) k) := Real.sqrt_pos.mpr hgk2_pos
  have hsq : (Real.sqrt (gSq (ymBeta0 2) (g₀ ^ 2) k)) ^ 2 = gSq (ymBeta0 2) (g₀ ^ 2) k :=
    Real.sq_sqrt hgk2_pos.le
  have heig' : ∀ i : Fin n,
      |(isHermitian_smul_real hΔ ((Real.sqrt (gSq (ymBeta0 2) (g₀ ^ 2) k)) ^ 2)).eigenvalues i| ≤
        1 / 2 := by
    simpa [hsq] using heig
  have h := su2_one_loop_schur_det_running_coupling_shift hΔ (β_k := β_k) hgk_pos heig' htr_1loop hHS
  simpa [hsq] using h

/-- Joint all-scale coupled multi-block RG survival + scale-uniform `MultiScaleChartTailBudget`
control along the 4D `SU(2)` 1-loop AF running coupling `g_k = √(gSq (ymBeta0 2) (g₀^2) k)`. -/
theorem su2_all_scales_rg_survival_with_chart_tail_budget
    {C_sf C_lf c_P μ γ_poly a_KP g₀ q : ℝ}
    (hCsf : 0 ≤ C_sf) (hClf : 0 ≤ C_lf) (hcP : 0 < c_P)
    (hμ : 0 < μ) (ha : 0 < a_KP) (hγ : a_KP + Real.log μ < γ_poly)
    (hg0_pos : 0 < g₀) (hg0_le : g₀ ≤ kpCouplingThreshold C_sf C_lf c_P μ γ_poly a_KP)
    (hq1 : q < 1)
    (h0_le : balabanErr C_sf C_lf c_P (ymBeta0 2) (g₀ ^ 2) 0 ≤ 1 / 2)
    (R m_gap ε : ℕ → ℝ)
    (hR_nn : ∀ k, 0 ≤ R k)
    (hm0_pos : 0 < m_gap 0)
    (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_bd : ∀ k, ε k ≤ balabanErr C_sf C_lf c_P (ymBeta0 2) (g₀ ^ 2) k)
    (hcontract : ∀ k, R (k + 1) ≤ q * R k + ε k)
    (hstep : ∀ k, (1 - ε k) * m_gap k ≤ m_gap (k + 1))
    (B : MultiScaleChartTailBudget)
    (hB_dom : ∀ j, B.factor j * B.tail j ≤ balabanErr C_sf C_lf c_P (ymBeta0 2) (g₀ ^ 2) j) :
    Summable R ∧
    Tendsto R atTop (𝓝 0) ∧
    0 < m_gap 0 * Real.exp (-2 * ∑' j, ε j) ∧
    (∀ k : ℕ, m_gap 0 * Real.exp (-2 * ∑' j, ε j) ≤ m_gap k) ∧
    (∀ J : ℕ, B.eps J ≤ B.eps 0 + ∑' j, balabanErr C_sf C_lf c_P (ymBeta0 2) (g₀ ^ 2) j) := by
  have hsurv := coupled_multiblock_all_scales_rg_survival hCsf hClf hcP hμ ha hγ hg0_pos hg0_le
    hq1 h0_le R m_gap ε hR_nn hm0_pos hε_nn hε_bd hcontract hstep
  refine ⟨hsurv.2.2.1, hsurv.2.2.2.1, hsurv.2.2.2.2.1, hsurv.2.2.2.2.2, ?_⟩
  intro J
  exact MultiScaleChartTailBudget.cumulative_le_tsum_balabanErr B hCsf hClf hcP hg0_pos hB_dom J

#print axioms MultiScaleChartTailBudget.cumulative_le_tsum
#print axioms MultiScaleChartTailBudget.cumulative_le_tsum_of_two_channels
#print axioms MultiScaleChartTailBudget.cumulative_le_tsum_wilson_small_field
#print axioms MultiScaleChartTailBudget.cumulative_le_tsum_balabanErr
#print axioms su2_one_loop_log_det_running_coupling_step
#print axioms su2_all_scales_rg_survival_with_chart_tail_budget

end MathIR.YM.BalabanMultiScaleAFSummabilityBridge
