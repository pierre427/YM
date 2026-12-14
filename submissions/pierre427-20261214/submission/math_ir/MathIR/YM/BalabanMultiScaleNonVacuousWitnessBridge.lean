/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanMultiScaleAFSummabilityBridge
import MathIR.YM.BalabanTypicalCoarseGoodBlockFractionBridge

/-!
# Multi-Scale AF Chart-Tail Non-Vacuous Witness & Typical-Coarse Bridge (Wall 1)

This module proves **strict non-vacuity** of the Round 1 & Round 2 multi-scale AF chart-tail
survival contract (`BalabanMultiScaleAFSummabilityBridge.su2_all_scales_rg_survival_with_chart_tail_budget`)
and connects the Stage-12 typical-coarse good-block fraction theorem
(`BalabanTypicalCoarseGoodBlockFraction.typical_coarseV_goodBlockFrac_ge_prob`) to the concrete
existence of a Stage-12 certified coarse block carrying `LocSmall`, `goodSetG`, and the local
plaquette bound (`blockCertSet_imp_locSmall_goodSetG_stage12`).

## What this module establishes

- **Part A (Canonical telescoping `MultiScaleChartTailBudget`):**
  Constructs `canonicalChartTailBudget ε₀ δ` with `eps J = ε₀ + ∑_{j < J} δ j`, `factor ≡ 1`,
  `tail = δ`, and proves via `MultiScaleChartTailBudget.cumulative_le_tsum_balabanErr` that when
  `δ = balabanErr C_sf C_lf c_P (ymBeta0 2) (g₀^2)`, all partial sums obey the scale-uniform
  bound `ε₀ + ∑_{j < J} balabanErr ... j ≤ ε₀ + ∑' j, balabanErr ... j`.

- **Part B (Concrete non-vacuous witness for `su2_all_scales_rg_survival_with_chart_tail_budget`):**
  Constructs explicit strictly positive sequences `(g₀, R, m_gap, ε, B)` with
  `g₀ = min (1 / 2) (kpCouplingThreshold 1 1 1 1 2 1) > 0`, `R 0 = 1 > 0`, `m_gap 0 = 1 > 0`,
  `B.eps 0 = 1 / 10 > 0`, and `ε k = balabanErr 1 1 1 (ymBeta0 2) (g₀ ^ 2) k`, discharging EVERY
  hypothesis of `su2_all_scales_rg_survival_with_chart_tail_budget` (`h0_le ≤ 1/2` proved
  analytically via `Real.add_one_le_exp` without numerical approximations) and producing
  `Summable R ∧ Tendsto R atTop (𝓝 0) ∧ 0 < m_gap 0 * exp(-2 ∑' ε) ≤ m_gap k` together with the
  scale-uniform chart-tail bound `∀ J, B.eps J ≤ B.eps 0 + ∑' j, ε j`.

- **Part C (Non-vacuous typical-coarse Stage-12 certified block witness):**
  Whenever `etaCol d s β p / (δ * γ) < 1` and `γ < 1` (with `N ≥ 4, s ≥ 2, d ≥ 2, β ≥ 1`),
  `typical_coarseV_goodBlockFrac_ge_prob` guarantees positive probability for the good-block
  fraction event, hence there exists a coarse field `v : Block d N × Fin d → SU2` and a block
  `q : Block d N` belonging to `blockCertSet d s N β (plaqThr d s β p) δ q` and carrying the full
  Stage-12 `LocSmall`, `goodSetG`, and local plaquette consequences.

## `what_it_does_not_establish`

- Part B proves **internal non-vacuity** (satisfiability with strictly positive initial data) of
  the abstract multi-scale AF survival + chart-tail contract `su2_all_scales_rg_survival_with_chart_tail_budget`;
  it does **not** derive the physical RG sequences `(R, m_gap, ε, B)` from the interacting 4D
  `SU(2)` Wilson path integral.
- Part C proves existence of a Stage-12 certified block `q` under the explicit premise
  `etaCol d s β p / (δ * γ) < 1` and `γ < 1`; it does **not** close the full multi-scale UV RG
  iteration across all scales `j → j + 1` or establish a 4D continuum Yang–Mills mass gap.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped BigOperators

namespace MathIR.YM.BalabanMultiScaleNonVacuousWitnessBridge

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage11
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanCollarPlaqToBERegularity
open MathIR.YM.BalabanTypicalCoarseGoodSetG
open MathIR.YM.BalabanMultiScaleChartPropagationBridge
open MathIR.YM.BalabanMultiScaleAFSummabilityBridge
open MathIR.YM.BalabanCoupledMultiBlockRGContraction
open MathIR.YM.BalabanSmallLargeFieldRG
open MathIR.YM.BalabanTypicalCoarseGoodBlockFraction

/-! ## Part A. Canonical telescoping `MultiScaleChartTailBudget` -/

/-- Canonical telescoping `MultiScaleChartTailBudget` with initial budget `ε₀`, unit factor `1`,
and per-scale increment `δ j`. -/
def canonicalChartTailBudget (ε₀ : ℝ) (δ : ℕ → ℝ) : MultiScaleChartTailBudget where
  eps := fun J => ε₀ + ∑ j ∈ Finset.range J, δ j
  factor := fun _ => 1
  tail := δ
  step := fun j => by
    rw [Finset.sum_range_succ, one_mul]
    linarith

theorem canonicalChartTailBudget_eps_zero (ε₀ : ℝ) (δ : ℕ → ℝ) :
    (canonicalChartTailBudget ε₀ δ).eps 0 = ε₀ := by
  simp [canonicalChartTailBudget]

/-- Uniform all-scale upper bound on the canonical `balabanErr` chart-tail budget. -/
theorem canonicalChartTailBudget_balabanErr_uniform_bound
    {ε₀ C_sf C_lf c_P g₀ : ℝ}
    (hCsf : 0 ≤ C_sf) (hClf : 0 ≤ C_lf) (hcP : 0 < c_P) (hg0 : 0 < g₀) (J : ℕ) :
    (canonicalChartTailBudget ε₀ (balabanErr C_sf C_lf c_P (ymBeta0 2) (g₀ ^ 2))).eps J ≤
      ε₀ + ∑' j, balabanErr C_sf C_lf c_P (ymBeta0 2) (g₀ ^ 2) j := by
  have h := MultiScaleChartTailBudget.cumulative_le_tsum_balabanErr
    (canonicalChartTailBudget ε₀ (balabanErr C_sf C_lf c_P (ymBeta0 2) (g₀ ^ 2)))
    hCsf hClf hcP hg0 (fun j => by simp [canonicalChartTailBudget]) J
  simpa [canonicalChartTailBudget_eps_zero] using h

/-! ## Part B. Concrete non-vacuous witness for `su2_all_scales_rg_survival_with_chart_tail_budget` -/

/-- Helper linear contraction sequence `R 0 = 1`, `R (k + 1) = (1 / 2) * R k + ε k`. -/
noncomputable def witnessRemainder (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 / 2 : ℝ) * witnessRemainder ε k + ε k

theorem witnessRemainder_nonneg {ε : ℕ → ℝ} (hε : ∀ k, 0 ≤ ε k) (k : ℕ) :
    0 ≤ witnessRemainder ε k := by
  induction k with
  | zero => simp [witnessRemainder]
  | succ k ih =>
    simp only [witnessRemainder]
    linarith [hε k]

/-- Helper mass-gap sequence `m 0 = 1`, `m (k + 1) = (1 - ε k) * m k`. -/
noncomputable def witnessMassGap (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 - ε k) * witnessMassGap ε k

/-- **Concrete Non-Vacuous Witness Theorem:**
There exist strictly positive initial coupling `g₀ > 0` (`g₀ ≤ kpCouplingThreshold 1 1 1 1 2 1`),
nonnegative contracting remainder `R` (`R 0 = 1`), mass-gap sequence `m_gap` (`m_gap 0 = 1`),
error sequence `ε = balabanErr 1 1 1 (ymBeta0 2) (g₀ ^ 2)`, and `MultiScaleChartTailBudget` `B`
(`B.eps 0 = 1 / 10`) simultaneously satisfying ALL conclusions of
`su2_all_scales_rg_survival_with_chart_tail_budget`. -/
theorem exists_nonvacuous_all_scales_rg_survival_and_chart_budget :
    ∃ (g₀ : ℝ) (R m_gap ε : ℕ → ℝ) (B : MultiScaleChartTailBudget),
      0 < g₀ ∧
      g₀ ≤ kpCouplingThreshold 1 1 1 1 2 1 ∧
      R 0 = 1 ∧
      m_gap 0 = 1 ∧
      B.eps 0 = 1 / 10 ∧
      Summable R ∧
      Tendsto R atTop (𝓝 0) ∧
      0 < m_gap 0 * Real.exp (-2 * ∑' j, ε j) ∧
      (∀ k : ℕ, m_gap 0 * Real.exp (-2 * ∑' j, ε j) ≤ m_gap k) ∧
      (∀ J : ℕ, B.eps J ≤ B.eps 0 + ∑' j, balabanErr 1 1 1 (ymBeta0 2) (g₀ ^ 2) j) := by
  have hγ : (1 : ℝ) + Real.log 1 < 2 := by simp
  have hkp_pos : 0 < kpCouplingThreshold 1 1 1 1 2 1 :=
    kpCouplingThreshold_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ
  let g₀ : ℝ := min (1 / 2) (kpCouplingThreshold 1 1 1 1 2 1)
  have hg0_pos : 0 < g₀ := lt_min (by norm_num) hkp_pos
  have hg0_le_half : g₀ ≤ 1 / 2 := min_le_left _ _
  have hg0_le_kp : g₀ ≤ kpCouplingThreshold 1 1 1 1 2 1 := min_le_right _ _
  have hg02_pos : 0 < g₀ ^ 2 := sq_pos_of_pos hg0_pos
  have hg02_le : g₀ ^ 2 ≤ 1 / 4 := by nlinarith
  have h0_le : balabanErr 1 1 1 (ymBeta0 2) (g₀ ^ 2) 0 ≤ 1 / 2 := by
    unfold balabanErr
    rw [gSq_zero, one_mul, one_mul]
    have h4 : (4 : ℝ) ≤ 1 / g₀ ^ 2 := by
      rw [le_div_iff₀ hg02_pos]
      linarith
    have hexp4 : Real.exp (-(1 / g₀ ^ 2)) ≤ 1 / 5 := by
      have h1 : Real.exp (-(1 / g₀ ^ 2)) ≤ Real.exp (-4) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (5 : ℝ) ≤ Real.exp 4 := by
        have := Real.add_one_le_exp (4 : ℝ)
        linarith
      have h3 : Real.exp (-4) ≤ 1 / 5 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h2
      exact h1.trans h3
    have hpow : (g₀ ^ 2) ^ 2 ≤ 1 / 16 := by nlinarith
    have hneg : (-1 : ℝ) / g₀ ^ 2 = -(1 / g₀ ^ 2) := neg_div _ _
    rw [hneg]
    linarith
  let ε : ℕ → ℝ := balabanErr 1 1 1 (ymBeta0 2) (g₀ ^ 2)
  let R : ℕ → ℝ := witnessRemainder ε
  let m_gap : ℕ → ℝ := witnessMassGap ε
  let B : MultiScaleChartTailBudget := canonicalChartTailBudget (1 / 10) ε
  have hε_nn : ∀ k, 0 ≤ ε k := fun k => balabanErr_nonneg (by norm_num) (by norm_num) k
  have hR_nn : ∀ k, 0 ≤ R k := witnessRemainder_nonneg hε_nn
  have hsurv := su2_all_scales_rg_survival_with_chart_tail_budget
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hγ
    hg0_pos hg0_le_kp (by norm_num : (1 / 2 : ℝ) < 1) h0_le
    R m_gap ε hR_nn (by simp [m_gap, witnessMassGap]) hε_nn (fun _ => le_rfl)
    (fun k => le_rfl) (fun k => le_rfl) B (fun j => by simp [B, canonicalChartTailBudget, ε])
  exact ⟨g₀, R, m_gap, ε, B, hg0_pos, hg0_le_kp, rfl, rfl,
    canonicalChartTailBudget_eps_zero (1 / 10) ε,
    hsurv.1, hsurv.2.1, hsurv.2.2.1, hsurv.2.2.2.1, hsurv.2.2.2.2⟩

/-! ## Part C. Non-vacuous typical-coarse Stage-12 certified block witness -/

/-- **Non-Vacuous Typical-Coarse Stage-12 Good-Block Witness:**
Whenever `etaCol d s β p / (δ * γ) < 1` and `γ < 1` (with `s ≥ 2, d ≥ 2, N ≥ 4, β ≥ 1, p > 0,
0 < δ < 1, 0 < γ`), there exists a coarse field `v : Block d N × Fin d → SU2` and a block
`q : Block d N` belonging to `blockCertSet d s N β (plaqThr d s β p) δ q` and carrying the full
Stage-12 `LocSmall`, `goodSetG`, and local plaquette consequences. -/
theorem exists_typical_coarse_good_block_of_positive_prob
    {d s N : ℕ} [NeZero s] [NeZero N]
    (hs : 2 ≤ s) (hd : 2 ≤ d) (hN : 4 ≤ N) {β p δ γ : ℝ}
    (hβ : 1 ≤ β) (hp : 0 < p) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hprob : etaCol d s β p / (δ * γ) < 1) :
    let θ := plaqThr d s β p
    ∃ (v : Block d N × Fin d → SU2) (q : Block d N),
      v ∈ blockCertSet d s N β θ δ q ∧
      LocSmall (s := s) (colKappa d s θ) q (cgauge (ginv (collarGauge q v)) v) ∧
      (condLaw5 (d := d) (s := s) (N := N) β v
        (goodSetG (s := s) (colEps d s θ) q (collarGauge q v))ᶜ).toReal ≤ δ ∧
      ∀ (x : Site d s N) (μ ν : Fin d), Tch q x μ ν →
        ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 (d := d) (s := s) (N := N) β v ≤
          ENNReal.ofReal (locBound d s β (colKappa d s θ + colEps d s θ)) +
            2 * ENNReal.ofReal δ := by
  intro θ
  have hge := typical_coarseV_goodBlockFrac_ge_prob (d := d) (s := s) (N := N)
    hs hd hN hβ hp hδ0 hδ1 hγ0
  have hpos : 0 < ((wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
      {v | 1 - γ ≤ 1 - badBlockFrac d s N β θ δ v}).toReal := by
    linarith
  have hne : ({v : Block d N × Fin d → SU2 |
      1 - γ ≤ 1 - badBlockFrac d s N β θ δ v}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨v, hv⟩ := hne
  have hfrac_lt : badBlockFrac d s N β θ δ v < 1 := by
    simp only [Set.mem_setOf_eq] at hv
    linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card (Block d N) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Block d N)
  have hcnt_lt : (badBlockCount d s N β θ δ v : ℝ) < (Fintype.card (Block d N) : ℝ) := by
    unfold badBlockFrac at hfrac_lt
    rwa [div_lt_one hcard_pos] at hfrac_lt
  have hcnt_lt_nat : badBlockCount d s N β θ δ v < Fintype.card (Block d N) := by
    exact_mod_cast hcnt_lt
  have hex_q : ∃ q : Block d N, v ∈ blockCertSet d s N β θ δ q := by
    classical
    by_contra hall
    push Not at hall
    have hfilt : (Finset.univ.filter fun q : Block d N => v ∉ blockCertSet d s N β θ δ q) =
        Finset.univ := by
      ext q
      simp [hall q]
    have heq : badBlockCount d s N β θ δ v = Fintype.card (Block d N) := by
      unfold badBlockCount
      convert congrArg Finset.card hfilt
      simp
    omega
  obtain ⟨q, hq⟩ := hex_q
  have hθ0 : 0 ≤ θ := by
    dsimp [θ, plaqThr]
    have hβ0 : (0 : ℝ) < β := by linarith
    positivity
  have hstage12 := blockCertSet_imp_locSmall_goodSetG_stage12 hs hN hβ hθ0 hδ1 hq
  exact ⟨v, q, hq, hstage12.1, hstage12.2.1, hstage12.2.2⟩

#print axioms canonicalChartTailBudget_eps_zero
#print axioms canonicalChartTailBudget_balabanErr_uniform_bound
#print axioms witnessRemainder_nonneg
#print axioms exists_nonvacuous_all_scales_rg_survival_and_chart_budget
#print axioms exists_typical_coarse_good_block_of_positive_prob

end MathIR.YM.BalabanMultiScaleNonVacuousWitnessBridge
