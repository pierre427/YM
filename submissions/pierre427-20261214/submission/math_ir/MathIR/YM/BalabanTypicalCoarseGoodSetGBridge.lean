/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Fixed-Block Typical-Coarse Collar Composition into Stage 12 (`LocSmall` + Exterior-Measurable `goodSetG`)

Lean 4.32.0 / MathIR (`scope: exploratory_research`).

## What This Module Establishes

For every dimension `d ≥ 2`, block size `s ≥ 2`, coarse torus `N ≥ 4` with an embedded collar cube,
coupling `β ≥ 1`, and fixed block `q : Block d N`:

1. **Pinned-fiber a.e. transfer (`condLaw5 β v`, fixed `h := collarGauge q v`):**
   - Combining `condLaw5_coarseV β v` (`coarseV W = v` a.e.), `condLaw5_tree β v`
     (`∀ ℓ, IsTree ℓ → W ℓ = 1` a.e.), and
     `badColPlaq_compl_imp_locSmall_and_goodSetG_of_four_le` (from
     `BalabanCollarPlaqToBERegularityBridge`), we prove that for `condLaw5 β v`-a.e. `W`,
     `W ∉ BadColPlaq d s N q θ` implies BOTH:
     - `LocSmall (colKappa d s θ) q (cgauge (ginv (collarGauge q v)) v)` (a deterministic
       property of the coarse field `v` alone), AND
     - `W ∈ goodSetG (colEps d s θ) q (collarGauge q v)` (Stage 12's **exterior-measurable**
       gauge-relative good event with fixed `h = collarGauge q v`).
   - Consequently:
     - `locSmall_of_condLaw5_badColPlaq_lt_one`: whenever
       `(condLaw5 β v (BadColPlaq d s N q θ)).toReal < 1`,
       `LocSmall (colKappa d s θ) q (cgauge (ginv (collarGauge q v)) v)` holds for `v`.
     - `condLaw5_goodSetG_compl_le_badColPlaq`: for EVERY `v`,
       `condLaw5 β v (goodSetG (colEps d s θ) q (collarGauge q v))ᶜ ≤ condLaw5 β v (BadColPlaq d s N q θ)`.

2. **Typical-coarse-field transfer (`(wilsonGibbs β).map coarseV`, `N`-uniform for `N ≥ 4`):**
   - `typical_coarseV_locSmall_and_goodSetG_prob`: transferring `typical_coarseV_collar_plaq_prob`
     (from `BalabanTypicalCoarseFieldCollarMarkovBridge`), for every `p > 0` and `δ ∈ (0, 1)`,
     with `(wilsonGibbs β).map coarseV`-probability at least `1 - etaCol d s β p / δ`, the coarse
     field `v` SIMULTANEOUSLY satisfies:
     1. `LocSmall (colKappa d s (plaqThr d s β p)) q (cgauge (ginv (collarGauge q v)) v)`, AND
     2. `(condLaw5 β v (goodSetG (colEps d s (plaqThr d s β p)) q (collarGauge q v))ᶜ).toReal ≤ δ`.

3. **Insertion into Stage 12's local block bound (exterior-measurable `goodSetG`, never `BadColPlaq`):**
   - `lintegral_pdev_goodSetG_of_badColPlaq_le`: for any `v` with
     `(condLaw5 β v (BadColPlaq d s N q θ)).toReal ≤ δ < 1` and every touching plaquette
     `Tch q x μ ν`, inserting `goodSetG (colEps d s θ) q (collarGauge q v)` into Stage 12's
     `lintegral_pdev_good_gauge` + `lintegral_pdev_split` yields:
     `∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β v ≤ ENNReal.ofReal (locBound d s β (colKappa d s θ + colEps d s θ)) + 2 * ENNReal.ofReal δ`.
   - `typical_coarseV_stage12_goodSetG_local_prob`: for typical `v` (`(wilsonGibbs β).map coarseV`-
     probability `≥ 1 - etaCol d s β p / δ`, uniformly in `N ≥ 4`), this Stage 12 exterior-conditioned
     local block bound holds simultaneously for every touching plaquette `Tch q x μ ν`.

## Comparison with Stage 13 (`BalabanStage13TypicalLocal`)

- Stage 13 Part A gives the direct plaquette bound `E_v[pdev_p] ≤ meanDevBound / δ'`.
  Part B uses a pointwise good/bad plaquette split. The present composition controls a
  gauge-relative exterior link event on the pinned fiber and applies the local block estimate.
- For the outer probability inequalities the proof includes the measurable Markov event
  from `typical_coarseV_collar_plaq_prob` in the displayed set of coarse fields.

## What This Module Does NOT Establish

- Scope is ONE fixed block `q` and TYPICAL `v` under `(wilsonGibbs β).map coarseV`; it does NOT
  give simultaneous control over all `N^d` blocks for a single `v` (union bound over `N^d` breaks
  `N`-uniformity).
- It does NOT give a bound for a prescribed deterministic curved `v` (owned separately by Stage 15).
- It does NOT transfer to the distinct three-slice Wilson `threeSliceLaw` event.
- It does NOT verify any `mlx2` runtime code.
-/

import MathIR.YM.BalabanCollarPlaqToBERegularityBridge
import MathIR.YM.BalabanTypicalCoarseFieldCollarMarkovBridge

set_option maxHeartbeats 400000
set_option autoImplicit false

open scoped BigOperators ENNReal Matrix
open Finset Filter Topology
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanTypicalCoarseGoodSetG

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
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

noncomputable section

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-- Coarse local-smallness radius `κ_col(d, s, θ) = d · s² · √(2 θ)` from
    `badColPlaq_compl_imp_locSmall_and_goodSetG_of_four_le`. -/
def colKappa (d s : ℕ) (θ : ℝ) : ℝ :=
  (d : ℝ) * (s : ℝ) ^ 2 * Real.sqrt (2 * θ)

/-- Exterior good-event radius `ε_col(d, s, θ) = (d · s² + regConst d s) · √(2 θ)` from
    `badColPlaq_compl_imp_locSmall_and_goodSetG_of_four_le`. -/
def colEps (d s : ℕ) (θ : ℝ) : ℝ :=
  ((d : ℝ) * (s : ℝ) ^ 2 + regConst d s) * Real.sqrt (2 * θ)

lemma colKappa_nonneg (d s : ℕ) (θ : ℝ) : 0 ≤ colKappa d s θ := by
  unfold colKappa
  positivity

lemma colEps_nonneg (d s : ℕ) (θ : ℝ) : 0 ≤ colEps d s θ := by
  unfold colEps regConst
  positivity

omit [NeZero N] in
private lemma cgauge_ginv_cancel (h : Block d N → SU2) (v : Block d N × Fin d → SU2) :
    cgauge h (cgauge (ginv h) v) = v := by
  funext ⟨b, μ⟩
  change h b * ((h b)⁻¹ * v (b, μ) * ((h (b + Pi.single μ 1))⁻¹)⁻¹) *
    (h (b + Pi.single μ 1))⁻¹ = v (b, μ)
  simp only [inv_inv, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]

-- ============================================================================
-- Section 1: Pinned-Fiber A.E. Transfer on `condLaw5 β v` (`N ≥ 4, s ≥ 2`)
-- ============================================================================

/-- On the pinned fiber `condLaw5 β v`, all tree links equal `1` simultaneously almost everywhere
    (finite intersection of `condLaw5_tree`). -/
lemma condLaw5_ae_all_tree (β : ℝ) (v : Block d N × Fin d → SU2) :
    ∀ᵐ W ∂condLaw5 (d := d) (s := s) (N := N) β v, ∀ ℓ : Link d s N, IsTree ℓ → W ℓ = 1 := by
  rw [ae_all_iff]
  intro ℓ
  by_cases hℓ : IsTree ℓ
  · filter_upwards [condLaw5_tree (d := d) (s := s) (N := N) β v ℓ hℓ] with W hW
    intro _; exact hW
  · exact Eventually.of_forall fun _ h => absurd h hℓ

/-- **Pinned-Fiber A.E. Transfer (`N ≥ 4, s ≥ 2`):**
    On the pinned fiber `condLaw5 β v`, for `condLaw5 β v`-almost every `W`,
    `W ∉ BadColPlaq d s N q θ` implies BOTH `LocSmall (colKappa d s θ) q (cgauge (ginv h) v)`
    (purely a property of `v`) AND `W ∈ goodSetG (colEps d s θ) q h` for the fixed coarse gauge
    `h := collarGauge q v`. -/
theorem condLaw5_ae_not_badColPlaq_imp_locSmall_and_goodSetG
    (hs : 2 ≤ s) (hN : 4 ≤ N) (β : ℝ) (v : Block d N × Fin d → SU2)
    (q : Block d N) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ᵐ W ∂condLaw5 (d := d) (s := s) (N := N) β v,
      W ∉ BadColPlaq d s N q θ →
        LocSmall (s := s) (colKappa d s θ) q (cgauge (ginv (collarGauge q v)) v) ∧
        W ∈ goodSetG (s := s) (colEps d s θ) q (collarGauge q v) := by
  filter_upwards [condLaw5_coarseV (d := d) (s := s) (N := N) β v,
    condLaw5_ae_all_tree (d := d) (s := s) (N := N) β v] with W hV hT hW
  have hmain := badColPlaq_compl_imp_locSmall_and_goodSetG_of_four_le hs hN W hT q hθ hW
  rw [hV] at hmain
  exact hmain

/-- **Pure-`v` `LocSmall` Transfer:**
    Whenever `(condLaw5 β v (BadColPlaq d s N q θ)).toReal < 1`, there exists a fiber point
    `W ∉ BadColPlaq d s N q θ` with `coarseV W = v` and `∀ ℓ, IsTree ℓ → W ℓ = 1`, so
    `LocSmall (colKappa d s θ) q (cgauge (ginv (collarGauge q v)) v)` holds deterministically
    as a property of `v`. -/
theorem locSmall_of_condLaw5_badColPlaq_lt_one
    (hs : 2 ≤ s) (hN : 4 ≤ N) (β : ℝ) (v : Block d N × Fin d → SU2)
    (q : Block d N) {θ : ℝ} (hθ : 0 ≤ θ)
    (hlt : (condLaw5 (d := d) (s := s) (N := N) β v (BadColPlaq d s N q θ)).toReal < 1) :
    LocSmall (s := s) (colKappa d s θ) q (cgauge (ginv (collarGauge q v)) v) := by
  set P := condLaw5 (d := d) (s := s) (N := N) β v
  have hB : MeasurableSet (BadColPlaq d s N q θ) := measurableSet_badColPlaq q θ
  have hcompl_pos : 0 < P (BadColPlaq d s N q θ)ᶜ := by
    rw [prob_compl_eq_one_sub hB]
    have hlt_enn : P (BadColPlaq d s N q θ) < 1 := by
      have hne : P (BadColPlaq d s N q θ) ≠ ⊤ := measure_ne_top P _
      rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr hlt
    exact tsub_pos_of_lt hlt_enn
  have hae := condLaw5_ae_not_badColPlaq_imp_locSmall_and_goodSetG hs hN β v q hθ
  have hnot_empty : ¬ ∀ᵐ W ∂P, W ∈ BadColPlaq d s N q θ := by
    intro hfull
    have hzero : P (BadColPlaq d s N q θ)ᶜ = 0 := ae_iff.mp hfull
    exact hcompl_pos.ne' hzero
  have hex : ∃ W, (W ∉ BadColPlaq d s N q θ →
      LocSmall (s := s) (colKappa d s θ) q (cgauge (ginv (collarGauge q v)) v) ∧
      W ∈ goodSetG (s := s) (colEps d s θ) q (collarGauge q v)) ∧
      W ∉ BadColPlaq d s N q θ := by
    by_contra hnone
    push Not at hnone
    apply hnot_empty
    filter_upwards [hae] with W hW
    exact hnone W hW
  obtain ⟨W, hW_imp, hW_not⟩ := hex
  exact (hW_imp hW_not).1

/-- **Exterior-Measurable `goodSetG` Complement Bound (Every `v`):**
    For EVERY coarse field `v` (`N ≥ 4, s ≥ 2`, `θ ≥ 0`), the failure probability of Stage 12's
    exterior-measurable `goodSetG (colEps d s θ) q (collarGauge q v)` under `condLaw5 β v`
    is bounded above by `condLaw5 β v (BadColPlaq d s N q θ)`. -/
theorem condLaw5_goodSetG_compl_le_badColPlaq
    (hs : 2 ≤ s) (hN : 4 ≤ N) (β : ℝ) (v : Block d N × Fin d → SU2)
    (q : Block d N) {θ : ℝ} (hθ : 0 ≤ θ) :
    condLaw5 (d := d) (s := s) (N := N) β v
        (goodSetG (s := s) (colEps d s θ) q (collarGauge q v))ᶜ ≤
      condLaw5 (d := d) (s := s) (N := N) β v (BadColPlaq d s N q θ) := by
  have hae := condLaw5_ae_not_badColPlaq_imp_locSmall_and_goodSetG hs hN β v q hθ
  refine measure_mono_ae ?_
  filter_upwards [hae] with W hW hnotG
  by_contra hnotB
  exact hnotG (hW hnotB).2

-- ============================================================================
-- Section 2: Insertion into Stage 12's Local Block Bound (Exterior-Measurable)
-- ============================================================================

/-- **Stage 12 Local Block Bound via `goodSetG` (Never Conditioning on `BadColPlaq`):**
    For `N ≥ 4, s ≥ 2, β ≥ 1, θ ≥ 0`, and any coarse field `v` with
    `(condLaw5 β v (BadColPlaq d s N q θ)).toReal ≤ δ < 1`, inserting Stage 12's
    **exterior-measurable** `goodSetG (colEps d s θ) q (collarGauge q v)` and `LocSmall` of `v`
    into `lintegral_pdev_good_gauge` + `lintegral_pdev_split` yields, for every touching
    plaquette `Tch q x μ ν`:
    `∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β v ≤ ENNReal.ofReal (locBound d s β (colKappa d s θ + colEps d s θ)) + 2 * ENNReal.ofReal δ`. -/
theorem lintegral_pdev_goodSetG_of_badColPlaq_le
    (hs : 2 ≤ s) (hN : 4 ≤ N) {β θ δ : ℝ} (hβ : 1 ≤ β) (hθ : 0 ≤ θ) (hδ1 : δ < 1)
    (v : Block d N × Fin d → SU2) (q : Block d N)
    (hv_bad : (condLaw5 (d := d) (s := s) (N := N) β v (BadColPlaq d s N q θ)).toReal ≤ δ)
    {x : Site d s N} {μ ν : Fin d} (hT : Tch q x μ ν) :
    ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 (d := d) (s := s) (N := N) β v ≤
      ENNReal.ofReal (locBound d s β (colKappa d s θ + colEps d s θ)) +
        2 * ENNReal.ofReal δ := by
  set h := collarGauge q v
  set G := goodSetG (s := s) (colEps d s θ) q h
  set P := condLaw5 (d := d) (s := s) (N := N) β v
  have hGm : MeasurableSet G := measurableSet_goodSetG (colEps d s θ) q h
  have hLoc : LocSmall (s := s) (colKappa d s θ) q (cgauge (ginv h) v) :=
    locSmall_of_condLaw5_badColPlaq_lt_one hs hN β v q hθ (lt_of_le_of_lt hv_bad hδ1)
  have hsplit := lintegral_pdev_split (d := d) (s := s) (N := N) β v hGm x μ ν
  have hgood := lintegral_pdev_good_gauge (d := d) (s := s) (N := N)
    (ε := colEps d s θ) hβ (colKappa_nonneg d s θ) (colEps_nonneg d s θ) h hLoc hT
  rw [cgauge_ginv_cancel h v] at hgood
  have hprob_le : P G * ENNReal.ofReal (locBound d s β (colKappa d s θ + colEps d s θ)) ≤
      ENNReal.ofReal (locBound d s β (colKappa d s θ + colEps d s θ)) := by
    calc
      P G * ENNReal.ofReal (locBound d s β (colKappa d s θ + colEps d s θ))
          ≤ 1 * ENNReal.ofReal (locBound d s β (colKappa d s θ + colEps d s θ)) := by
              gcongr; exact prob_le_one
      _ = ENNReal.ofReal (locBound d s β (colKappa d s θ + colEps d s θ)) := one_mul _
  have hcompl_le : P Gᶜ ≤ ENNReal.ofReal δ := by
    have h1 := condLaw5_goodSetG_compl_le_badColPlaq hs hN β v q hθ
    have h2 : P (BadColPlaq d s N q θ) ≤ ENNReal.ofReal δ := by
      have hne : P (BadColPlaq d s N q θ) ≠ ⊤ := measure_ne_top P _
      rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_le_ofReal hv_bad
    exact h1.trans h2
  calc
    ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂P
        ≤ ∫⁻ W, G.indicator (fun W => ENNReal.ofReal (pdev W x μ ν)) W ∂P + 2 * P Gᶜ := hsplit
    _ ≤ ENNReal.ofReal (locBound d s β (colKappa d s θ + colEps d s θ)) + 2 * ENNReal.ofReal δ :=
        add_le_add (hgood.trans hprob_le) (by gcongr)

-- ============================================================================
-- Section 3: Typical-Coarse-Field `N`-Uniform Composition (`N ≥ 4`)
-- ============================================================================

/-- **Headline Theorem 1 (Fixed-`q`, Typical-`v` Transfer to `LocSmall` + Exterior-Measurable `goodSetG`):**
    For every `s ≥ 2, d ≥ 2, N ≥ 4, β ≥ 1, p > 0, δ ∈ (0, 1)`, and fixed block `q`, with
    `(wilsonGibbs β).map coarseV`-probability at least `1 - etaCol d s β p / δ` (uniformly in
    `N ≥ 4`), the coarse field `v` simultaneously satisfies:
    1. `LocSmall (colKappa d s (plaqThr d s β p)) q (cgauge (ginv (collarGauge q v)) v)`
       (property of `v` alone), AND
    2. `(condLaw5 β v (goodSetG (colEps d s (plaqThr d s β p)) q (collarGauge q v))ᶜ).toReal ≤ δ`
       (high probability of Stage 12's exterior-measurable `goodSetG` event). -/
theorem typical_coarseV_locSmall_and_goodSetG_prob
    (hs : 2 ≤ s) (hd : 2 ≤ d) (hN : 4 ≤ N) {β p δ : ℝ}
    (hβ : 1 ≤ β) (hp : 0 < p) (hδ0 : 0 < δ) (hδ1 : δ < 1) (q : Block d N) :
    let θ := plaqThr d s β p
    1 - etaCol d s β p / δ ≤
      ((wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
        {v | LocSmall (s := s) (colKappa d s θ) q (cgauge (ginv (collarGauge q v)) v) ∧
          (condLaw5 (d := d) (s := s) (N := N) β v
            (goodSetG (s := s) (colEps d s θ) q (collarGauge q v))ᶜ).toReal ≤ δ}).toReal := by
  intro θ
  have hθ0 : 0 ≤ θ := (plaqThr_pos hs hd (by linarith) hp).le
  have hmarkov := typical_coarseV_collar_plaq_prob (d := d) (s := s) (N := N) hs hd hβ hp hδ0 q
  refine hmarkov.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro v hv
  simp only [Set.mem_setOf_eq] at hv ⊢
  refine ⟨locSmall_of_condLaw5_badColPlaq_lt_one hs hN β v q hθ0 (lt_of_le_of_lt hv hδ1), ?_⟩
  have hle := condLaw5_goodSetG_compl_le_badColPlaq hs hN β v q hθ0
  exact (ENNReal.toReal_mono (measure_ne_top _ _) hle).trans hv

/-- **Headline Theorem 2 (Fixed-`q`, Typical-`v` Stage 12 Local Block Bound via `goodSetG`):**
    Under the same hypotheses (`s ≥ 2, d ≥ 2, N ≥ 4, β ≥ 1, p > 0, δ ∈ (0, 1)`), with
    `(wilsonGibbs β).map coarseV`-probability at least `1 - etaCol d s β p / δ` (uniformly in
    `N ≥ 4`), the coarse field `v` satisfies `LocSmall`, high `goodSetG` probability, AND Stage 12's
    exterior-conditioned local block bound for EVERY touching plaquette `Tch q x μ ν`. -/
theorem typical_coarseV_stage12_goodSetG_local_prob
    (hs : 2 ≤ s) (hd : 2 ≤ d) (hN : 4 ≤ N) {β p δ : ℝ}
    (hβ : 1 ≤ β) (hp : 0 < p) (hδ0 : 0 < δ) (hδ1 : δ < 1) (q : Block d N) :
    let θ := plaqThr d s β p
    1 - etaCol d s β p / δ ≤
      ((wilsonGibbs (d := d) (s := s) (N := N) β).map coarseV
        {v | LocSmall (s := s) (colKappa d s θ) q (cgauge (ginv (collarGauge q v)) v) ∧
          (condLaw5 (d := d) (s := s) (N := N) β v
            (goodSetG (s := s) (colEps d s θ) q (collarGauge q v))ᶜ).toReal ≤ δ ∧
          ∀ (x : Site d s N) (μ ν : Fin d), Tch q x μ ν →
            ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 (d := d) (s := s) (N := N) β v ≤
              ENNReal.ofReal (locBound d s β (colKappa d s θ + colEps d s θ)) +
                2 * ENNReal.ofReal δ}).toReal := by
  intro θ
  have hθ0 : 0 ≤ θ := (plaqThr_pos hs hd (by linarith) hp).le
  have hmarkov := typical_coarseV_collar_plaq_prob (d := d) (s := s) (N := N) hs hd hβ hp hδ0 q
  refine hmarkov.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro v hv
  simp only [Set.mem_setOf_eq] at hv ⊢
  refine ⟨locSmall_of_condLaw5_badColPlaq_lt_one hs hN β v q hθ0 (lt_of_le_of_lt hv hδ1), ?_, ?_⟩
  · exact (ENNReal.toReal_mono (measure_ne_top _ _)
      (condLaw5_goodSetG_compl_le_badColPlaq hs hN β v q hθ0)).trans hv
  · intro x μ ν hT
    exact lintegral_pdev_goodSetG_of_badColPlaq_le hs hN hβ hθ0 hδ1 v q hv hT

end

end MathIR.YM.BalabanTypicalCoarseGoodSetG

-- ============================================================================
-- Axiom Audits
-- ============================================================================

#print axioms MathIR.YM.BalabanTypicalCoarseGoodSetG.condLaw5_ae_not_badColPlaq_imp_locSmall_and_goodSetG
#print axioms MathIR.YM.BalabanTypicalCoarseGoodSetG.locSmall_of_condLaw5_badColPlaq_lt_one
#print axioms MathIR.YM.BalabanTypicalCoarseGoodSetG.condLaw5_goodSetG_compl_le_badColPlaq
#print axioms MathIR.YM.BalabanTypicalCoarseGoodSetG.lintegral_pdev_goodSetG_of_badColPlaq_le
#print axioms MathIR.YM.BalabanTypicalCoarseGoodSetG.typical_coarseV_locSmall_and_goodSetG_prob
#print axioms MathIR.YM.BalabanTypicalCoarseGoodSetG.typical_coarseV_stage12_goodSetG_local_prob
