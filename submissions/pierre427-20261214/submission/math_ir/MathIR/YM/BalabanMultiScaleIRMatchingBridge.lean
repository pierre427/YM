/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanMultiScaleAFSummabilityBridge
import MathIR.YM.BalabanMultiScaleNonVacuousWitnessBridge
import MathIR.YM.BalabanStage13TypicalLocal
import MathIR.YM.BalabanStage14PrescribedLocal

/-!
# Multi-Scale AF Chart-Tail → IR-Matching & Stage 13–14 Bridge (Wall 1, Round 4)

This module snaps together our Round 1–3 multi-scale chart-propagation and AF summability bridges
with the IR-matching mass-gap floor and Stage 13–14 local control theorems:

1. `MathIR.YM.BalabanCoupledMultiBlockRGContractionBridge`
   (`coupled_multiblock_ir_matching_mass_gap_floor`),
2. `MathIR.YM.BalabanMultiScaleAFSummabilityBridge`
   (`MultiScaleChartTailBudget.cumulative_le_tsum`),
3. `MathIR.YM.BalabanMultiScaleNonVacuousWitnessBridge`
   (`canonicalChartTailBudget`, `exists_typical_coarse_good_block_of_positive_prob`),
4. `MathIR.YM.BalabanStage13TypicalLocal` (`stage13_typical_local`) and
   `MathIR.YM.BalabanStage14PrescribedLocal` (`stage14_prescribed_local`).

## What this module establishes

- **`su2_multiblock_ir_matching_with_chart_tail_budget`:**
  Couples `coupled_multiblock_ir_matching_mass_gap_floor` (which yields an explicit strictly
  positive physical mass gap `M_phys > 0` via dyadic backward RG transport from the 4D strong-coupling
  Dobrushin window `0 < |β_IR| < wilson4DDobrushinThreshold`) with a `MultiScaleChartTailBudget`
  dominated by `balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j`, proving simultaneously the positive
  IR-matched physical mass-gap floor `M_phys * latSpacing2Loop Λ_lat (β k) ≤ m_lat k` and the
  scale-uniform cumulative chart-tail bound `B.eps J ≤ B.eps 0 + ∑' j, balabanErr ... j`.
- **`exists_nonvacuous_ir_matched_multiscale_chart_budget`:**
  Constructs a concrete strictly positive, non-degenerate witness (`β_IR = wilson4DDobrushinThreshold / 2`,
  `Λ_lat = 1`, `n k = 1`, `L_max = 2 * latSpacing2Loop 1 1 + 1 > 0`,
  `g₀ = min (1 / 2) (kpCouplingThreshold 1 1 1 1 2 1) > 0`, `B.eps 0 = 1 / 10`)
  discharging every hypothesis of `su2_multiblock_ir_matching_with_chart_tail_budget` analytically
  (with `balabanErr ... 0 ≤ 1/2` via `Real.add_one_le_exp`, `0 < latSpacing2Loop 1 (β k)`, and
  a non-trivial dyadic RG step `j = 0 < 1 = n k`).
- **`stage13_14_local_and_typical_good_block`:**
  Packages `stage13_typical_local` and `stage14_prescribed_local` alongside Round 3's
  `exists_typical_coarse_good_block_of_positive_prob` for `s ≥ 2, d ≥ 2, N ≥ 4`.

## `what_it_does_not_establish`

- This module does **not** derive from the interacting 4D `SU(2)` Wilson path integral that the
  actual RG mass tower `m_tower` or per-scale chart increments `B.factor j * B.tail j` satisfy the
  explicit hypotheses of `coupled_multiblock_ir_matching_mass_gap_floor`.
- `exists_nonvacuous_ir_matched_multiscale_chart_budget` proves **internal non-vacuity**
  (satisfiability with strictly positive initial data) of the abstract interface contract, not an
  unconditional continuum 4D Yang–Mills mass gap.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped BigOperators

namespace MathIR.YM.BalabanMultiScaleIRMatchingBridge

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2AsymptoticFreedomMassScaling
open MathIR.YM.WilsonTropicalDobrushinClustering
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage11
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanStage13
open MathIR.YM.BalabanStage14
open MathIR.YM.BalabanCollarPlaqToBERegularity
open MathIR.YM.BalabanTypicalCoarseGoodSetG
open MathIR.YM.BalabanTypicalCoarseGoodBlockFraction
open MathIR.YM.BalabanCoupledMultiBlockRGContraction
open MathIR.YM.BalabanSmallLargeFieldRG
open MathIR.YM.BalabanMultiScaleChartPropagationBridge
open MathIR.YM.BalabanMultiScaleAFSummabilityBridge
open MathIR.YM.BalabanMultiScaleNonVacuousWitnessBridge

/-- **Theorem 1 (Multi-Block IR-Matching Mass-Gap Floor + Scale-Uniform Chart-Tail Budget):**
Couples `coupled_multiblock_ir_matching_mass_gap_floor` with `MultiScaleChartTailBudget.cumulative_le_tsum`
along `b0_SU2`, yielding simultaneously the strictly positive IR-matched physical mass gap `M_phys > 0`,
`M_phys * latSpacing2Loop Λ_lat (β k) ≤ m_lat k` for all `k`, and the scale-uniform chart-tail bound
`B.eps J ≤ B.eps 0 + ∑' j, balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j` for all `J`. -/
theorem su2_multiblock_ir_matching_with_chart_tail_budget
    {β_IR Λ_lat L_max C_sf C_lf c_P μ γ_poly a_KP g₀ : ℝ}
    (hβ_IR_ne : β_IR ≠ 0) (hβ_IR_lt : |β_IR| < wilson4DDobrushinThreshold)
    (hL_max : 0 < L_max)
    (hCsf : 0 ≤ C_sf) (hClf : 0 ≤ C_lf) (hcP : 0 < c_P)
    (hμ : 0 < μ) (ha : 0 < a_KP) (hγ : a_KP + Real.log μ < γ_poly)
    (hg0_pos : 0 < g₀) (hg0_le : g₀ ≤ kpCouplingThreshold C_sf C_lf c_P μ γ_poly a_KP)
    (h0_le : balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) 0 ≤ 1 / 2)
    (β m_lat : ℕ → ℝ)
    (n : ℕ → ℕ)
    (m_tower ε : ℕ → ℕ → ℝ)
    (hL : ∀ k : ℕ, (2 : ℝ) ^ (n k) * latSpacing2Loop Λ_lat (β k) ≤ L_max)
    (hUV : ∀ k : ℕ, m_tower k 0 = m_lat k)
    (hIR : ∀ k : ℕ, wilson4DLatticeMass β_IR ≤ m_tower k (n k))
    (hε_nn : ∀ k j : ℕ, 0 ≤ ε k j)
    (hε_le : ∀ k j : ℕ, ε k j ≤ balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j)
    (hstep : ∀ k : ℕ, ∀ j < n k, (1 - ε k j) * m_tower k (j + 1) ≤ 2 * m_tower k j)
    (B : MultiScaleChartTailBudget)
    (hB_dom : ∀ j, B.factor j * B.tail j ≤ balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j) :
    let M_phys :=
      (wilson4DLatticeMass β_IR *
        Real.exp (-2 * ∑' j, balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j)) / L_max
    0 < M_phys ∧
    (∀ k : ℕ, M_phys * latSpacing2Loop Λ_lat (β k) ≤ m_lat k) ∧
    (∀ J : ℕ, B.eps J ≤ B.eps 0 + ∑' j, balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j) := by
  have hir := coupled_multiblock_ir_matching_mass_gap_floor hβ_IR_ne hβ_IR_lt hL_max
    hCsf hClf hcP hμ ha hγ hg0_pos hg0_le h0_le β m_lat n m_tower ε
    hL hUV hIR hε_nn hε_le hstep
  have hg02 : 0 < g₀ ^ 2 := sq_pos_of_pos hg0_pos
  have hnn : ∀ j, 0 ≤ balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j := fun j =>
    balabanErr_nonneg hCsf hClf j
  have hsum : Summable (balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2)) :=
    summable_balabanErr hcP b0_SU2_pos hg02
  refine ⟨hir.2.2.2.1, hir.2.2.2.2, ?_⟩
  intro J
  exact MultiScaleChartTailBudget.cumulative_le_tsum B hnn hsum hB_dom J

/-- **Theorem 2 (Concrete Non-Degenerate Witness for IR-Matched Multi-Scale Chart Budget):**
Constructs explicit strictly positive `(β_IR, g₀, L_max, β, m_lat, B)` with `Λ_lat = 1 > 0`,
`n k = 1` (non-vacuous dyadic step `j = 0 < 1`), `0 < latSpacing2Loop 1 (β k)`,
`β_IR = wilson4DDobrushinThreshold / 2`, `g₀ = min (1 / 2) (kpCouplingThreshold 1 1 1 1 2 1) > 0`,
and `B.eps 0 = 1 / 10`, discharging all hypotheses of
`su2_multiblock_ir_matching_with_chart_tail_budget`. -/
theorem exists_nonvacuous_ir_matched_multiscale_chart_budget :
    ∃ (β_IR g₀ L_max : ℝ) (β m_lat : ℕ → ℝ) (B : MultiScaleChartTailBudget),
      0 < β_IR ∧
      |β_IR| < wilson4DDobrushinThreshold ∧
      0 < g₀ ∧
      g₀ ≤ kpCouplingThreshold 1 1 1 1 2 1 ∧
      0 < L_max ∧
      B.eps 0 = 1 / 10 ∧
      (∀ k : ℕ, 0 < latSpacing2Loop 1 (β k)) ∧
      let M_phys :=
        (wilson4DLatticeMass β_IR *
          Real.exp (-2 * ∑' j, balabanErr 1 1 1 b0_SU2 (g₀ ^ 2) j)) / L_max
      0 < M_phys ∧
      (∀ k : ℕ, 0 < M_phys * latSpacing2Loop 1 (β k) ∧ M_phys * latSpacing2Loop 1 (β k) ≤ m_lat k) ∧
      (∀ J : ℕ, B.eps J ≤ B.eps 0 + ∑' j, balabanErr 1 1 1 b0_SU2 (g₀ ^ 2) j) := by
  have hthr_pos : 0 < wilson4DDobrushinThreshold := by
    unfold wilson4DDobrushinThreshold
    have h1 : (1 : ℝ) < 18 / 17 := by norm_num
    have hlog : 0 < Real.log (18 / 17) := Real.log_pos h1
    linarith
  let β_IR : ℝ := wilson4DDobrushinThreshold / 2
  have hβ_IR_pos : 0 < β_IR := by positivity
  have hβ_IR_ne : β_IR ≠ 0 := hβ_IR_pos.ne'
  have hβ_IR_lt : |β_IR| < wilson4DDobrushinThreshold := by
    rw [abs_of_pos hβ_IR_pos]
    dsimp [β_IR]
    linarith
  have hγ : (1 : ℝ) + Real.log 1 < 2 := by simp
  have hkp_pos : 0 < kpCouplingThreshold 1 1 1 1 2 1 :=
    kpCouplingThreshold_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ
  let g₀ : ℝ := min (1 / 2) (kpCouplingThreshold 1 1 1 1 2 1)
  have hg0_pos : 0 < g₀ := lt_min (by norm_num) hkp_pos
  have hg0_le_half : g₀ ≤ 1 / 2 := min_le_left _ _
  have hg0_le_kp : g₀ ≤ kpCouplingThreshold 1 1 1 1 2 1 := min_le_right _ _
  have hg02_pos : 0 < g₀ ^ 2 := sq_pos_of_pos hg0_pos
  have hg02_le : g₀ ^ 2 ≤ 1 / 4 := by nlinarith
  have h0_le : balabanErr 1 1 1 b0_SU2 (g₀ ^ 2) 0 ≤ 1 / 2 := by
    unfold balabanErr
    rw [gSq_zero, one_mul, one_mul]
    have h4 : (4 : ℝ) ≤ 1 / g₀ ^ 2 := by
      rw [le_div_iff₀ hg02_pos]
      linarith
    have hexp4 : Real.exp (-(1 / g₀ ^ 2)) ≤ 1 / 5 := by
      have h1 : Real.exp (-(1 / g₀ ^ 2)) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
      have h2 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      have h3 : Real.exp (-4) ≤ 1 / 5 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h2
      exact h1.trans h3
    have hpow : (g₀ ^ 2) ^ 2 ≤ 1 / 16 := by nlinarith
    have hneg : (-1 : ℝ) / g₀ ^ 2 = -(1 / g₀ ^ 2) := neg_div _ _
    rw [hneg]
    linarith
  let β : ℕ → ℝ := fun _ => 1
  have ha_pos : ∀ k : ℕ, 0 < latSpacing2Loop 1 (β k) := fun _ =>
    latSpacing2Loop_pos zero_lt_one zero_lt_one
  let L_max : ℝ := 2 * latSpacing2Loop 1 1 + 1
  have hL_max : 0 < L_max := by
    dsimp [L_max]
    linarith [ha_pos 0]
  let n : ℕ → ℕ := fun _ => 1
  let m_lat : ℕ → ℝ := fun _ => (1 / 2 : ℝ) * wilson4DLatticeMass β_IR
  let m_tower : ℕ → ℕ → ℝ := fun _ j =>
    if j = 0 then (1 / 2 : ℝ) * wilson4DLatticeMass β_IR else wilson4DLatticeMass β_IR
  let ε : ℕ → ℕ → ℝ := fun _ j => balabanErr 1 1 1 b0_SU2 (g₀ ^ 2) j
  let B : MultiScaleChartTailBudget :=
    canonicalChartTailBudget (1 / 10) (balabanErr 1 1 1 b0_SU2 (g₀ ^ 2))
  have hL : ∀ k : ℕ, (2 : ℝ) ^ (n k) * latSpacing2Loop 1 (β k) ≤ L_max := by
    intro k
    dsimp [n, β, L_max]
    linarith
  have hmIR_pos : 0 < wilson4DLatticeMass β_IR :=
    wilson4DLatticeMass_pos hβ_IR_ne hβ_IR_lt
  have hstep : ∀ k : ℕ, ∀ j < n k, (1 - ε k j) * m_tower k (j + 1) ≤ 2 * m_tower k j := by
    intro k j hj
    have hj0 : j = 0 := by dsimp [n] at hj; omega
    subst hj0
    dsimp [m_tower, ε]
    have hε0_nn : 0 ≤ balabanErr 1 1 1 b0_SU2 (g₀ ^ 2) 0 :=
      balabanErr_nonneg (by norm_num) (by norm_num) 0
    nlinarith
  have hmain := su2_multiblock_ir_matching_with_chart_tail_budget
    (Λ_lat := 1) (L_max := L_max) hβ_IR_ne hβ_IR_lt hL_max
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ
    hg0_pos hg0_le_kp h0_le β m_lat n m_tower ε
    hL (fun _ => rfl) (fun _ => by simp [m_tower, n])
    (fun _ j => balabanErr_nonneg (by norm_num) (by norm_num) j)
    (fun _ _ => le_rfl) hstep
    B (fun j => by simp [B, canonicalChartTailBudget])
  refine ⟨β_IR, g₀, L_max, β, m_lat, B, hβ_IR_pos, hβ_IR_lt, hg0_pos, hg0_le_kp, hL_max,
    canonicalChartTailBudget_eps_zero (1 / 10) _, ha_pos, hmain.1, ?_, hmain.2.2⟩
  intro k
  exact ⟨mul_pos hmain.1 (ha_pos k), hmain.2.1 k⟩

/-- **Theorem 3 (Stage 13–14 Local Control + Typical-Coarse Stage-12 Good-Block Witness):**
Combines `stage13_typical_local` (asymptotic vanishing of `√(etaCol d s β (β^(1/8)))`),
`exists_typical_coarse_good_block_of_positive_prob` (existence of a Stage-12 certified coarse
field `v` and block `q` carrying `LocSmall` on its collar-gauged field `v'`), and
`stage14_prescribed_local` item 8 (every `e ∈ BE (colEps d s θ) q` admits the concrete Stage-14
certificate `Tloc q (mergeV v' q (fun _ => 1) e) ≤ thetaBE d s (colKappa d s θ) (colEps d s θ)`). -/
theorem stage13_14_local_and_typical_good_block
    {d s N : ℕ} [NeZero s] [NeZero N]
    (hs : 2 ≤ s) (hd : 2 ≤ d) (hN : 4 ≤ N) {β p δ γ : ℝ}
    (hβ : 1 ≤ β) (hp : 0 < p) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hprob : etaCol d s β p / (δ * γ) < 1) :
    Tendsto (fun β' : ℝ => Real.sqrt (etaCol d s β' (β' ^ (1 / 8 : ℝ)))) atTop (𝓝 0) ∧
    let θ := plaqThr d s β p
    ∃ (v : Block d N × Fin d → SU2) (q : Block d N),
      v ∈ blockCertSet d s N β θ δ q ∧
      LocSmall (s := s) (colKappa d s θ) q (cgauge (ginv (collarGauge q v)) v) ∧
      (∀ e ∈ BE (s := s) (colEps d s θ) q,
        Tloc q (mergeV (cgauge (ginv (collarGauge q v)) v) q (fun _ => 1) e) ≤
          thetaBE d s (colKappa d s θ) (colEps d s θ)) := by
  have h13 := stage13_typical_local (d := d) (s := s) hs hd
  have h14 := stage14_prescribed_local (d := d) (s := s) hs hd
  refine ⟨h13.2.2.2.2.2.2.2, ?_⟩
  obtain ⟨v, q, hcert, hloc, _, _⟩ :=
    exists_typical_coarse_good_block_of_positive_prob hs hd hN hβ hp hδ0 hδ1 hγ0 hγ1 hprob
  have hθ0 : 0 ≤ plaqThr d s β p := by
    dsimp [plaqThr]
    have hβ0 : (0 : ℝ) < β := by linarith
    positivity
  have hκ0 : 0 ≤ colKappa d s (plaqThr d s β p) := by
    dsimp [colKappa]
    positivity
  have hε0 : 0 ≤ colEps d s (plaqThr d s β p) := by
    dsimp [colEps]
    positivity
  refine ⟨v, q, hcert, hloc, fun e he => ?_⟩
  exact h14.2.2.2.2.2.2.2.1 N hκ0 hε0 q (cgauge (ginv (collarGauge q v)) v) hloc e he

#print axioms su2_multiblock_ir_matching_with_chart_tail_budget
#print axioms exists_nonvacuous_ir_matched_multiscale_chart_budget
#print axioms stage13_14_local_and_typical_good_block

end MathIR.YM.BalabanMultiScaleIRMatchingBridge
