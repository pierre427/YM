/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Volume-Uniform Empirical Failing-Block Fraction Bound for Typical Coarse Fields

Lean 4.32.0 / MathIR (`scope: exploratory_research`).

## What This Module Establishes

For every dimension `d ≥ 2`, block size `s ≥ 2`, coarse torus `N ≥ 4` with embedded collar cubes,
coupling `β ≥ 1`, threshold parameter `p > 0`, and failure tolerances `δ ∈ (0, 1)`, `γ > 0`:

1. **Exposed measurable fixed-block certificate set (`blockCertSet`):**
   - `blockCertSet d s N β θ δ q := {v | (condLaw5 β v (BadColPlaq d s N q θ)).toReal ≤ δ}`
     is explicitly proved measurable (`measurableSet_blockCertSet`).
   - `coarseLaw_blockCertSet_compl_le`: for EVERY block `q : Block d N`,
     `((wilsonGibbs β).map coarseV (blockCertSet d s N β (plaqThr d s β p) δ q)ᶜ).toReal ≤ etaCol d s β p / δ`.
   - `blockCertSet_imp_locSmall_goodSetG_stage12`: every `v ∈ blockCertSet d s N β θ δ q`
     (`δ < 1`, `N ≥ 4`, `s ≥ 2`) satisfies:
     1. `LocSmall (colKappa d s θ) q (cgauge (ginv (collarGauge q v)) v)` (a property of `v`),
     2. `(condLaw5 β v (goodSetG (colEps d s θ) q (collarGauge q v))ᶜ).toReal ≤ δ`
        (Stage 12's exterior-measurable `goodSetG` event), AND
     3. Stage 12's local block bound `E_v[pdev_p] ≤ locBound d s β (colKappa d s θ + colEps d s θ) + 2 δ`
        for every touching plaquette `Tch q x μ ν`.

2. **Empirical failing-block fraction & `N`-uniform expectation bound:**
   - `badBlockCount d s N β θ δ v := (Finset.univ.filter fun q : Block d N => v ∉ blockCertSet d s N β θ δ q).card`
   - `badBlockFrac d s N β θ δ v := (badBlockCount d s N β θ δ v : ℝ) / (Fintype.card (Block d N) : ℝ)`
   - `measurable_ofReal_badBlockFrac`: `ENNReal.ofReal ∘ badBlockFrac` proved measurable via the finite sum of measurable indicator
     functions of `(blockCertSet ... q)ᶜ`.
   - `lintegral_badBlockFrac_le`: summing `coarseLaw_blockCertSet_compl_le` over all
     `N^d = Fintype.card (Block d N)` blocks and dividing by `N^d` cancels the volume factor
     identically, yielding the **`N`-uniform** bound:
     `∫⁻ v, ENNReal.ofReal (badBlockFrac d s N β (plaqThr d s β p) δ v) ∂((wilsonGibbs β).map coarseV) ≤ ENNReal.ofReal (etaCol d s β p / δ)`.

3. **Volume-uniform Markov bound on the empirical failing-block fraction (`N ≥ 4`):**
   - `typical_coarseV_badBlockFrac_le_prob`: applying Markov's inequality to `badBlockFrac`,
     for every `γ > 0`, with `(wilsonGibbs β).map coarseV`-probability at least
     `1 - etaCol d s β p / (δ * γ)` (uniformly in `N ≥ 4`!), the coarse field `v` satisfies:
     1. `badBlockFrac d s N β (plaqThr d s β p) δ v ≤ γ` (so at least a `(1 - γ)` fraction of
        all `N^d` blocks are certified, avoiding requiring that every block is good simultaneously),
     2. every certified block `q` (`v ∈ blockCertSet ... q`) has `LocSmall`, high exterior-measurable
        `goodSetG` probability (`≥ 1 - δ`), and Stage 12's local block plaquette bound.
   - `typical_coarseV_goodBlockFrac_ge_prob`: equivalent form stated directly for the certified-block
     fraction `1 - badBlockFrac ≥ 1 - γ`.

## Dependence on block size `s`

- The bound `1 - etaCol d s β p / (δ * γ)` is strictly **independent of the coarse torus size `N`**
  (for all `N ≥ 4`), at fixed `(d, s, β, p, δ, γ)`.
- The dependence on the lattice block size `s` remains
  explicitly visible inside `etaCol d s β p = (collarCard d s : ℝ) * meanDevBound d s β / plaqThr d s β p`:
  growing `s` at fixed `β` increases `collarCard d s` and `meanDevBound d s β`.
- This module establishes **NO** bound on eigenfunction-weighted bad variance (unweighted empirical
  block fractions do not bound `L²(groundStateMeasure)` weighted bad-block mass).
- It leaves Stage 15's prescribed-`v` exterior shell (`BalabanStage15Extension`) and three-slice
  Wilson events (`threeSliceLaw`) strictly separate.
- It does NOT verify any `mlx2` runtime code.
-/

import MathIR.YM.BalabanTypicalCoarseGoodSetGBridge

set_option maxHeartbeats 400000
set_option autoImplicit false

open scoped BigOperators ENNReal Matrix
open Finset Filter Topology
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanTypicalCoarseGoodBlockFraction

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
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

noncomputable section

variable {d s N : ℕ} [NeZero s] [NeZero N]

-- ============================================================================
-- Section 1: Exposed Measurable Fixed-Block Certificate Set (`blockCertSet`)
-- ============================================================================

/-- Upstream fixed-block Markov certificate set on coarse fields `v`:
    `blockCertSet d s N β θ δ q := {v | (condLaw5 β v (BadColPlaq d s N q θ)).toReal ≤ δ}`. -/
def blockCertSet (d s N : ℕ) [NeZero s] [NeZero N] (β θ δ : ℝ) (q : Block d N) :
    Set (Block d N × Fin d → SU2) :=
  {v | (condLaw5 (d := d) (s := s) (N := N) β v (BadColPlaq d s N q θ)).toReal ≤ δ}

/-- Measurability of `blockCertSet d s N β θ δ q` (directly from `measurable_condExp` on the
    indicator of `BadColPlaq d s N q θ`). -/
theorem measurableSet_blockCertSet (β θ δ : ℝ) (q : Block d N) :
    MeasurableSet (blockCertSet d s N β θ δ q) := by
  have hB : MeasurableSet (BadColPlaq d s N q θ) := measurableSet_badColPlaq q θ
  have hg : Measurable fun v : Block d N × Fin d → SU2 =>
      condLaw5 (d := d) (s := s) (N := N) β v (BadColPlaq d s N q θ) := by
    have hm := measurable_condExp (d := d) (s := s) (N := N) β
      (fun p => (BadColPlaq d s N q θ).indicator (fun _ => (1 : ℝ≥0∞)) p.2)
      ((measurable_const.indicator hB).comp measurable_snd)
    have hfun : (fun v : Block d N × Fin d → SU2 =>
        ∫⁻ W', (BadColPlaq d s N q θ).indicator (fun _ => (1 : ℝ≥0∞)) (v, W').2 ∂condLaw5 β v) =
        fun v => condLaw5 (d := d) (s := s) (N := N) β v (BadColPlaq d s N q θ) := by
      funext v
      rw [lintegral_indicator hB, setLIntegral_one]
    rwa [hfun] at hm
  exact measurableSet_le (ENNReal.measurable_toReal.comp hg) measurable_const

/-- Fixed-block certificate failure probability under `(wilsonGibbs β).map coarseV`:
    `((wilsonGibbs β).map coarseV (blockCertSet ... q)ᶜ) ≤ ENNReal.ofReal (etaCol d s β p / δ)`
    uniformly in `N` and `q`. -/
theorem coarseLaw_blockCertSet_compl_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β p δ : ℝ} (hβ : 1 ≤ β) (hp : 0 < p) (hδ0 : 0 < δ)
    (q : Block d N) :
    (wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
        (blockCertSet d s N β (plaqThr d s β p) δ q)ᶜ ≤
      ENNReal.ofReal (etaCol d s β p / δ) := by
  set ν := (wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_coarseV.aemeasurable
  set C := blockCertSet d s N β (plaqThr d s β p) δ q
  have hCm : MeasurableSet C := measurableSet_blockCertSet β (plaqThr d s β p) δ q
  have hprob : 1 - etaCol d s β p / δ ≤ (ν C).toReal :=
    typical_coarseV_collar_plaq_prob (d := d) (s := s) (N := N) hs hd hβ hp hδ0 q
  rw [prob_compl_eq_one_sub hCm]
  have hne : ν C ≠ ⊤ := measure_ne_top ν C
  rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Every coarse field `v ∈ blockCertSet d s N β θ δ q` (`N ≥ 4, s ≥ 2, β ≥ 1, θ ≥ 0, δ < 1`)
    carries the full Stage 12 `LocSmall` + exterior-measurable `goodSetG` + local plaquette
    consequences on block `q`. -/
theorem blockCertSet_imp_locSmall_goodSetG_stage12
    (hs : 2 ≤ s) (hN : 4 ≤ N) {β θ δ : ℝ} (hβ : 1 ≤ β) (hθ : 0 ≤ θ) (hδ1 : δ < 1)
    {v : Block d N × Fin d → SU2} {q : Block d N}
    (hv : v ∈ blockCertSet d s N β θ δ q) :
    LocSmall (s := s) (colKappa d s θ) q (cgauge (ginv (collarGauge q v)) v) ∧
    (condLaw5 (d := d) (s := s) (N := N) β v
      (goodSetG (s := s) (colEps d s θ) q (collarGauge q v))ᶜ).toReal ≤ δ ∧
    ∀ (x : Site d s N) (μ ν : Fin d), Tch q x μ ν →
      ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 (d := d) (s := s) (N := N) β v ≤
        ENNReal.ofReal (locBound d s β (colKappa d s θ + colEps d s θ)) +
          2 * ENNReal.ofReal δ := by
  refine ⟨locSmall_of_condLaw5_badColPlaq_lt_one hs hN β v q hθ (lt_of_le_of_lt hv hδ1), ?_, ?_⟩
  · exact (ENNReal.toReal_mono (measure_ne_top _ _)
      (condLaw5_goodSetG_compl_le_badColPlaq hs hN β v q hθ)).trans hv
  · intro x μ ν hT
    exact lintegral_pdev_goodSetG_of_badColPlaq_le hs hN hβ hθ hδ1 v q hv hT

-- ============================================================================
-- Section 2: Empirical Failing-Block Fraction & `N`-Uniform Expectation Bound
-- ============================================================================

open Classical in
/-- Number of blocks `q : Block d N` failing `blockCertSet d s N β θ δ q` at coarse field `v`. -/
def badBlockCount (d s N : ℕ) [NeZero s] [NeZero N] (β θ δ : ℝ)
    (v : Block d N × Fin d → SU2) : ℕ :=
  (Finset.univ.filter fun q : Block d N => v ∉ blockCertSet d s N β θ δ q).card

/-- Empirical fraction of blocks failing `blockCertSet d s N β θ δ q` at coarse field `v`:
    `badBlockFrac v = |{q : Block d N | v ∉ blockCertSet ... q}| / |Block d N|`. -/
def badBlockFrac (d s N : ℕ) [NeZero s] [NeZero N] (β θ δ : ℝ)
    (v : Block d N × Fin d → SU2) : ℝ :=
  (badBlockCount d s N β θ δ v : ℝ) / (Fintype.card (Block d N) : ℝ)

lemma card_block_pos : 0 < Fintype.card (Block d N) := by
  haveI : Nonempty (Block d N) := ⟨0⟩
  exact Fintype.card_pos

lemma badBlockFrac_nonneg (β θ δ : ℝ) (v : Block d N × Fin d → SU2) :
    0 ≤ badBlockFrac d s N β θ δ v := by
  unfold badBlockFrac
  positivity

lemma badBlockFrac_le_one (β θ δ : ℝ) (v : Block d N × Fin d → SU2) :
    badBlockFrac d s N β θ δ v ≤ 1 := by
  classical
  unfold badBlockFrac badBlockCount
  have hpos : (0 : ℝ) < (Fintype.card (Block d N) : ℝ) :=
    Nat.cast_pos.mpr (card_block_pos (d := d) (N := N))
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_filter_le (Finset.univ : Finset (Block d N)) _

/-- Exact indicator-sum representation of `ENNReal.ofReal (badBlockFrac ... v)`. -/
lemma ofReal_badBlockFrac_eq_sum_div (β θ δ : ℝ) (v : Block d N × Fin d → SU2) :
    ENNReal.ofReal (badBlockFrac d s N β θ δ v) =
      (∑ q : Block d N,
        (blockCertSet d s N β θ δ q)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) v) /
      (Fintype.card (Block d N) : ℝ≥0∞) := by
  classical
  have hpos : (0 : ℝ) < (Fintype.card (Block d N) : ℝ) :=
    Nat.cast_pos.mpr (card_block_pos (d := d) (N := N))
  have hsum : (∑ q : Block d N,
      (blockCertSet d s N β θ δ q)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) v) =
      (badBlockCount d s N β θ δ v : ℝ≥0∞) := by
    unfold badBlockCount
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : v ∈ blockCertSet d s N β θ δ q
    · have hnot : v ∉ (blockCertSet d s N β θ δ q)ᶜ := fun h => h hq
      rw [Set.indicator_of_notMem hnot, if_neg (by simpa using hq), Nat.cast_zero]
    · have hmem : v ∈ (blockCertSet d s N β θ δ q)ᶜ := hq
      rw [Set.indicator_of_mem hmem, if_pos hq, Nat.cast_one]
  rw [hsum]
  unfold badBlockFrac
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

lemma measurable_ofReal_badBlockFrac (β θ δ : ℝ) :
    Measurable (fun v : Block d N × Fin d → SU2 =>
      ENNReal.ofReal (badBlockFrac d s N β θ δ v)) := by
  simp_rw [ofReal_badBlockFrac_eq_sum_div]
  refine (Finset.measurable_sum Finset.univ fun q _ => ?_).div_const _
  exact measurable_const.indicator (measurableSet_blockCertSet β θ δ q).compl

/-- **`N`-Uniform Expectation Bound on the Empirical Failing-Block Fraction:**
    Summing `coarseLaw_blockCertSet_compl_le` over all `N^d = Fintype.card (Block d N)` blocks
    and dividing by `N^d` cancels the volume factor identically:
    `∫⁻ v, ENNReal.ofReal (badBlockFrac d s N β (plaqThr d s β p) δ v) ∂((wilsonGibbs β).map coarseV) ≤ ENNReal.ofReal (etaCol d s β p / δ)`. -/
theorem lintegral_badBlockFrac_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β p δ : ℝ} (hβ : 1 ≤ β) (hp : 0 < p) (hδ0 : 0 < δ) :
    ∫⁻ v, ENNReal.ofReal (badBlockFrac d s N β (plaqThr d s β p) δ v)
        ∂((wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV) ≤
      ENNReal.ofReal (etaCol d s β p / δ) := by
  set ν := (wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
  set C : ℝ≥0∞ := (Fintype.card (Block d N) : ℝ≥0∞)
  have hC_pos : (0 : ℝ≥0∞) < C := Nat.cast_pos.mpr (card_block_pos (d := d) (N := N))
  have hC_ne0 : C ≠ 0 := hC_pos.ne'
  have hC_top : C ≠ ⊤ := ENNReal.natCast_ne_top _
  simp_rw [ofReal_badBlockFrac_eq_sum_div, div_eq_mul_inv]
  rw [lintegral_mul_const _ (Finset.measurable_sum Finset.univ fun q _ =>
    measurable_const.indicator (measurableSet_blockCertSet β (plaqThr d s β p) δ q).compl)]
  rw [lintegral_finsetSum Finset.univ fun q _ =>
    measurable_const.indicator (measurableSet_blockCertSet β (plaqThr d s β p) δ q).compl]
  have hterm : ∀ q : Block d N,
      ∫⁻ v, (blockCertSet d s N β (plaqThr d s β p) δ q)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) v ∂ν ≤
        ENNReal.ofReal (etaCol d s β p / δ) := by
    intro q
    rw [lintegral_indicator (measurableSet_blockCertSet β (plaqThr d s β p) δ q).compl,
      setLIntegral_one]
    exact coarseLaw_blockCertSet_compl_le hs hd hβ hp hδ0 q
  calc
    (∑ q : Block d N,
        ∫⁻ v, (blockCertSet d s N β (plaqThr d s β p) δ q)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) v ∂ν) * C⁻¹
        ≤ (∑ _q : Block d N, ENNReal.ofReal (etaCol d s β p / δ)) * C⁻¹ := by
          gcongr with q _
          exact hterm q
    _ = (C * ENNReal.ofReal (etaCol d s β p / δ)) * C⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ENNReal.ofReal (etaCol d s β p / δ) := by
          rw [mul_comm C, mul_assoc, ENNReal.mul_inv_cancel hC_ne0 hC_top, mul_one]

-- ============================================================================
-- Section 3: Volume-Uniform Markov Bound on Empirical Failing-Block Fraction
-- ============================================================================

/-- **Headline Theorem 1 (`N`-Uniform Empirical Failing-Block Fraction Bound for Typical `v`):**
    For every `s ≥ 2, d ≥ 2, N ≥ 4, β ≥ 1, p > 0, δ ∈ (0, 1)`, and `γ > 0`, with
    `(wilsonGibbs β).map coarseV`-probability at least `1 - etaCol d s β p / (δ * γ)`
    (completely independent of `N ≥ 4`), the coarse field `v` satisfies:
    1. `badBlockFrac d s N β (plaqThr d s β p) δ v ≤ γ` (at most a `γ`-fraction of all `N^d`
       blocks fail the fixed-block certificate), AND
    2. every certified block `q` (`v ∈ blockCertSet ... q`) simultaneously carries `LocSmall`,
       `(condLaw5 β v (goodSetG ...)ᶜ).toReal ≤ δ`, and Stage 12's exterior-conditioned local
       block plaquette bound for every touching plaquette `Tch q x μ ν`. -/
theorem typical_coarseV_badBlockFrac_le_prob
    (hs : 2 ≤ s) (hd : 2 ≤ d) (hN : 4 ≤ N) {β p δ γ : ℝ}
    (hβ : 1 ≤ β) (hp : 0 < p) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ0 : 0 < γ) :
    let θ := plaqThr d s β p
    1 - etaCol d s β p / (δ * γ) ≤
      ((wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
        {v | badBlockFrac d s N β θ δ v ≤ γ ∧
          ∀ q : Block d N, v ∈ blockCertSet d s N β θ δ q →
            LocSmall (s := s) (colKappa d s θ) q (cgauge (ginv (collarGauge q v)) v) ∧
            (condLaw5 (d := d) (s := s) (N := N) β v
              (goodSetG (s := s) (colEps d s θ) q (collarGauge q v))ᶜ).toReal ≤ δ ∧
            ∀ (x : Site d s N) (μ ν : Fin d), Tch q x μ ν →
              ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 (d := d) (s := s) (N := N) β v ≤
                ENNReal.ofReal (locBound d s β (colKappa d s θ + colEps d s θ)) +
                  2 * ENNReal.ofReal δ}).toReal := by
  intro θ
  have hθ0 : 0 ≤ θ := (plaqThr_pos hs hd (by linarith) hp).le
  set ν := (wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_coarseV.aemeasurable
  set E : Set (Block d N × Fin d → SU2) := {v | badBlockFrac d s N β θ δ v ≤ γ}
  have hf_meas : Measurable fun v : Block d N × Fin d → SU2 =>
      ENNReal.ofReal (badBlockFrac d s N β θ δ v) :=
    measurable_ofReal_badBlockFrac β θ δ
  have hE_eq : E = {v | ENNReal.ofReal (badBlockFrac d s N β θ δ v) ≤ ENNReal.ofReal γ} := by
    ext v
    simp only [E, Set.mem_setOf_eq, ENNReal.ofReal_le_ofReal_iff hγ0.le]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact measurableSet_le hf_meas measurable_const
  have hcompl_sub : Eᶜ ⊆ {v | ENNReal.ofReal γ ≤ ENNReal.ofReal (badBlockFrac d s N β θ δ v)} := by
    intro v hv
    simp only [E, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hv
    exact ENNReal.ofReal_le_ofReal hv.le
  have hmarkov : ENNReal.ofReal γ * ν Eᶜ ≤ ENNReal.ofReal (etaCol d s β p / δ) :=
    (mul_le_mul_right (measure_mono hcompl_sub) _).trans
      ((mul_meas_ge_le_lintegral₀ hf_meas.aemeasurable (ENNReal.ofReal γ)).trans
        (lintegral_badBlockFrac_le hs hd hβ hp hδ0))
  have heta0 : 0 ≤ etaCol d s β p / δ := by
    have hsq : 1 ≤ Real.sqrt β := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hβ
    have hlog : 0 ≤ Real.log (6 * Real.sqrt β) := Real.log_nonneg (by linarith)
    have hmd0 : 0 ≤ meanDevBound d s β := by unfold meanDevBound; positivity
    have hth : 0 < plaqThr d s β p := plaqThr_pos hs hd (by linarith) hp
    have he0 : 0 ≤ etaCol d s β p := by unfold etaCol; positivity
    exact div_nonneg he0 hδ0.le
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ0.le, ENNReal.toReal_ofReal heta0] at htr
  have hcompl_le : (ν Eᶜ).toReal ≤ etaCol d s β p / (δ * γ) := by
    rw [← div_div]
    exact (le_div_iff₀ hγ0).mpr (by linarith)
  have hE_ge : 1 - etaCol d s β p / (δ * γ) ≤ (ν E).toReal := by
    have hsum : (ν E).toReal + (ν Eᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
        measure_add_measure_compl hE_meas, measure_univ, ENNReal.toReal_one]
    linarith
  refine hE_ge.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro v hv
  exact ⟨hv, fun q hq => blockCertSet_imp_locSmall_goodSetG_stage12 hs hN hβ hθ0 hδ1 hq⟩

/-- **Headline Theorem 2 (Certified-Block Fraction Form):**
    Equivalently, with `(wilsonGibbs β).map coarseV`-probability at least
    `1 - etaCol d s β p / (δ * γ)` (uniformly in `N ≥ 4`), at least a `(1 - γ)` fraction of all
    `N^d` blocks belong to `blockCertSet d s N β (plaqThr d s β p) δ q` (carrying `LocSmall`,
    `goodSetG`, and Stage 12's local block bound). -/
theorem typical_coarseV_goodBlockFrac_ge_prob
    (hs : 2 ≤ s) (hd : 2 ≤ d) (hN : 4 ≤ N) {β p δ γ : ℝ}
    (hβ : 1 ≤ β) (hp : 0 < p) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ0 : 0 < γ) :
    let θ := plaqThr d s β p
    1 - etaCol d s β p / (δ * γ) ≤
      ((wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
        {v | 1 - γ ≤ 1 - badBlockFrac d s N β θ δ v}).toReal := by
  intro θ
  have h1 := typical_coarseV_badBlockFrac_le_prob (d := d) (s := s) (N := N)
    hs hd hN hβ hp hδ0 hδ1 hγ0
  refine h1.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro v hv
  simp only [Set.mem_setOf_eq] at hv ⊢
  linarith [hv.1]

end

end MathIR.YM.BalabanTypicalCoarseGoodBlockFraction

-- ============================================================================
-- Axiom Audits
-- ============================================================================

#print axioms MathIR.YM.BalabanTypicalCoarseGoodBlockFraction.measurableSet_blockCertSet
#print axioms MathIR.YM.BalabanTypicalCoarseGoodBlockFraction.coarseLaw_blockCertSet_compl_le
#print axioms MathIR.YM.BalabanTypicalCoarseGoodBlockFraction.blockCertSet_imp_locSmall_goodSetG_stage12
#print axioms MathIR.YM.BalabanTypicalCoarseGoodBlockFraction.lintegral_badBlockFrac_le
#print axioms MathIR.YM.BalabanTypicalCoarseGoodBlockFraction.typical_coarseV_badBlockFrac_le_prob
#print axioms MathIR.YM.BalabanTypicalCoarseGoodBlockFraction.typical_coarseV_goodBlockFrac_ge_prob
