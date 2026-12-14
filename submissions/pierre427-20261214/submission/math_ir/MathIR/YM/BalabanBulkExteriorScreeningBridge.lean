/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanBlockExteriorSensitivity
import MathIR.YM.BalabanBlockWeightedSensitivity
import MathIR.YM.BalabanStage15SeparatedBlocks

/-!
# Bulk Exterior Screening & Separated-Block Factorization Bridge (Wall 2)

This module snaps together three proved Bucket-B modules on the exact `SU2WilsonMeasureAndGauge.SU2`
type:

1. `MathIR.YM.BalabanStage15SeparatedBlocks` (`wilsonDev_rectangle_of_separated`,
   `specKV_extOf_mergeR_eq`, `condLaw5_twoBlock_covariance_eq_specKV`,
   `abs_condLaw5_twoBlock_covariance_le_of_exterior`),
2. `MathIR.YM.BalabanBlockExteriorSensitivity` (`abs_integral_specKV_sub_le_of_local_action_osc`,
   `abs_integral_specKV_sub_le_of_exterior_link_changes`,
   `abs_integral_specKV_sub_le_of_touching_link_changes`),
3. `MathIR.YM.BalabanBlockWeightedSensitivity` (`abs_integral_specKV_sub_le_centered_action_moments`,
   `abs_integral_specKV_sub_le_block_displacement_moments`).

## What this module establishes

- **Part A (Exact pre-Gaussian separated-block mixed-difference cancellation):**
  For any two separated blocks `¬ InCollar q r` on `SU2WilsonMeasureAndGauge.SU2`, the mixed
  difference `(wilsonDev W₁₁ - wilsonDev W₁₀) - (wilsonDev W₀₁ - wilsonDev W₀₀)` vanishes
  identically before any Gaussian or strong-coupling approximation, and refilling any region `R`
  disjoint from the other collar blocks of `q` leaves `specKV β v q (extOf q W)` invariant.

- **Part B (Gauge-invariant bulk plaquette & block-observable exterior sensitivity):**
  Specializes the touching-link oscillation bound (`8 * β * κ * d * E.card * (hi - lo)`), the
  centered-action moment bound, and the block-displacement moment bound on `specKV β v q` to
  bounded bulk observables, including the concrete block-plaquette half-trace observable
  `a ↦ SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν)` (bounded in `[-1, 1]`, `|f| ≤ 1`) and
  plaquette defect `a ↦ 1 - SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν)` (bounded in `[0, 2]`).

- **Part C (Two-block covariance screening & conditional `c_scr < 1 / 24` contract):**
  Combines `abs_condLaw5_twoBlock_covariance_le_of_exterior` with an explicit
  `BulkInteriorScreeningContract` recording the target threshold `bulkScreeningThreshold = 1 / 24`,
  showing that any touching-exterior mixing rate `rate ≤ c_scr < 1 / 24` transfers directly to
  separated two-block covariance `≤ c_scr * F * G` (and strictly `< (1 / 24) * F * G` when
  `0 < F` and `0 < G`) on the exact pinned Wilson law `condLaw5 β v`.

## `what_it_does_not_establish` (Gate-C Honesty)

- This module does **not** prove unconditionally that `c_scr < 1 / 24` holds for 4D `SU(2)` Wilson
  lattice gauge theory across the intermediate-coupling window `β ∈ [1.5, 15]`.
- The oscillation and moment bounds from `BalabanBlockExteriorSensitivity` and
  `BalabanBlockWeightedSensitivity` are exact structural inequalities on `SU2WilsonMeasureAndGauge.SU2`
  that grow linearly with `β` when applied naively; certifying `c_scr < 1 / 24` at `β ∈ [1.5, 15]`
  requires an additional genuinely non-Abelian `SU(2)` decay / screening input (such a bound fails
  for massless 4D `U(1)` at weak coupling).
- This module does not establish the continuum Yang–Mills mass gap or close Wall 1.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanBulkExteriorScreeningBridge

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanStage15
open MathIR.YM.BalabanStage15SeparatedBlocks
open MathIR.YM.BalabanBlockExteriorSensitivity
open MathIR.YM.BalabanBlockWeightedSensitivity

/-- Target bulk interior screening threshold `c_scr < 1 / 24` for weak-replica Dobrushin
contraction on `2³` / `2⁴` bulk blocks. -/
noncomputable def bulkScreeningThreshold : ℝ := 1 / 24

theorem bulkScreeningThreshold_pos : 0 < bulkScreeningThreshold := by
  unfold bulkScreeningThreshold
  norm_num

/-! ## Part A. Exact pre-Gaussian separated-block factorization -/

/-- Exact pre-Gaussian zero mixed-difference cancellation for any two separated blocks
`¬ InCollar q r` on `SU2WilsonMeasureAndGauge.SU2`. -/
theorem separated_block_mixed_action_zero {d s N : ℕ} [NeZero s] [NeZero N]
    {q r : Block d N} (hSep : ¬ InCollar q r)
    (W₀₀ W₁₀ W₀₁ W₁₁ : Link d s N → SU2)
    (hq₀ : ∀ ℓ, blk ℓ.1 ≠ q → W₁₀ ℓ = W₀₀ ℓ)
    (hq₁ : ∀ ℓ, blk ℓ.1 ≠ q → W₁₁ ℓ = W₀₁ ℓ)
    (hr₀ : ∀ ℓ, blk ℓ.1 ≠ r → W₀₁ ℓ = W₀₀ ℓ)
    (hr₁ : ∀ ℓ, blk ℓ.1 ≠ r → W₁₁ ℓ = W₁₀ ℓ) :
    (wilsonDev W₁₁ - wilsonDev W₁₀) - (wilsonDev W₀₁ - wilsonDev W₀₀) = 0 := by
  have h := wilsonDev_rectangle_of_separated hSep W₀₀ W₁₀ W₀₁ W₁₁ hq₀ hq₁ hr₀ hr₁
  linarith

/-- Refilling any region `R` containing no other collar block of `q` leaves the one-block
specification `specKV β v q (extOf q W)` strictly invariant. -/
theorem separated_region_specKV_invariant {d s N : ℕ} [NeZero s] [NeZero N]
    (β : ℝ) (v : Block d N × Fin d → SU2) (q : Block d N) (R : Finset (Block d N))
    (hR : ∀ b ∈ R, InCollar q b → b = q)
    (A : RL d s N R → SU2) (W : Link d s N → SU2) :
    specKV β v q (extOf q (mergeR v R A (extR R W))) = specKV β v q (extOf q W) :=
  specKV_extOf_mergeR_eq β v q R hR A W

/-! ## Part B. Bulk plaquette & block-observable exterior sensitivity -/

/-- Elementary range bound `|SU2.halfTr u| ≤ 1` for every `u : SU2`. -/
theorem abs_halfTr_le_one (u : SU2) : |SU2.halfTr u| ≤ 1 := by
  have hsq : u.a0 ^ 2 ≤ 1 := by
    nlinarith [u.norm_sq, sq_nonneg u.a1, sq_nonneg u.a2, sq_nonneg u.a3]
  have habs : |u.a0| ≤ 1 := by
    have h1 := Real.abs_le_sqrt hsq
    simpa [Real.sqrt_one] using h1
  simpa [SU2.halfTr] using habs

/-- The Wilson plaquette defect `1 - SU2.halfTr u` lies in `[0, 2]`. -/
theorem halfTr_defect_mem_Icc (u : SU2) :
    0 ≤ 1 - SU2.halfTr u ∧ 1 - SU2.halfTr u ≤ 2 := by
  have h := abs_le.mp (abs_halfTr_le_one u)
  constructor <;> linarith

/-- Measurability of the block-plaquette half-trace observable
`a ↦ SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν)` on `BL d s N q → SU2`. -/
theorem measurable_blockPlaqHalfTr {d s N : ℕ} [NeZero s] [NeZero N]
    (v : Block d N × Fin d → SU2) (q : Block d N) (e₀ : EL d s N q → SU2)
    (x : Site d s N) (μ ν : Fin d) :
    Measurable (fun a : BL d s N q → SU2 => SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν)) := by
  have hm : Measurable (fun a : BL d s N q → SU2 => plaqT (mergeV v q a e₀) x μ ν) :=
    (continuous_plaqT x μ ν).measurable.comp (measurable_mergeV_left v q e₀)
  exact SU2.measurable_a0.comp hm

/-- Touching-link exterior sensitivity for a block-plaquette half-trace observable under `specKV`,
using the exact `[−1, 1]` range (`hi - lo = 2`). -/
theorem abs_integral_specKV_plaqHalfTr_sub_le_of_touching_changes
    {d s N : ℕ} [NeZero s] [NeZero N] (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e e' e₀ : EL d s N q → SU2)
    (E : Finset (Link d s N)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hOff : ∀ c : EL d s N q, TouchLink q c.1.1.1 → c.1.1.1 ∉ E → e c = e' c)
    (hClose : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) (e' c) ≤ κ)
    (x : Site d s N) (μ ν : Fin d) :
    |(∫ a, SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν) ∂specKV β v q e) -
      (∫ a, SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν) ∂specKV β v q e')| ≤
      16 * β * κ * d * E.card := by
  have h := abs_integral_specKV_sub_le_of_touching_link_changes β hβ v q e e' E hκ hOff hClose
    (fun a => SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν))
    (measurable_blockPlaqHalfTr v q e₀ x μ ν) (-1) 1
    (fun a => (abs_le.mp (abs_halfTr_le_one _)).1)
    (fun a => (abs_le.mp (abs_halfTr_le_one _)).2)
  linarith

/-- Touching-link exterior sensitivity for a block-plaquette defect `1 - SU2.halfTr (plaqT ...)`
under `specKV`, using the exact `[0, 2]` range (`hi - lo = 2`). -/
theorem abs_integral_specKV_plaqDefect_sub_le_of_touching_changes
    {d s N : ℕ} [NeZero s] [NeZero N] (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e e' e₀ : EL d s N q → SU2)
    (E : Finset (Link d s N)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hOff : ∀ c : EL d s N q, TouchLink q c.1.1.1 → c.1.1.1 ∉ E → e c = e' c)
    (hClose : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) (e' c) ≤ κ)
    (x : Site d s N) (μ ν : Fin d) :
    |(∫ a, (1 - SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν)) ∂specKV β v q e) -
      (∫ a, (1 - SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν)) ∂specKV β v q e')| ≤
      16 * β * κ * d * E.card := by
  have h := abs_integral_specKV_sub_le_of_touching_link_changes β hβ v q e e' E hκ hOff hClose
    (fun a => 1 - SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν))
    (measurable_const.sub (measurable_blockPlaqHalfTr v q e₀ x μ ν)) 0 2
    (fun a => (halfTr_defect_mem_Icc _).1)
    (fun a => (halfTr_defect_mem_Icc _).2)
  linarith

/-- Endpoint-weighted centered-action moment bound specialized to a block-plaquette half-trace
observable (`|f| ≤ 1`) under `specKV`. -/
theorem abs_integral_specKV_plaqHalfTr_sub_le_centered_moments
    {d s N : ℕ} [NeZero s] [NeZero N] (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e e' e₀ : EL d s N q → SU2)
    (a₀ : BL d s N q → SU2) (x : Site d s N) (μ ν : Fin d) :
    let T := fun a => Tloc q (mergeV v q a e) - Tloc q (mergeV v q a e')
    let D := fun a => |T a - T a₀|
    |(∫ a, SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν) ∂specKV β v q e) -
      (∫ a, SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν) ∂specKV β v q e')| ≤
      2 * β * ((∫ a, D a ∂specKV β v q e) + ∫ a, D a ∂specKV β v q e') := by
  have h := abs_integral_specKV_sub_le_centered_action_moments β hβ v q e e' a₀
    (fun a => SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν))
    (measurable_blockPlaqHalfTr v q e₀ x μ ν) 1 (fun a => abs_halfTr_le_one _)
  simpa only [mul_one] using h

/-- Endpoint-weighted block-displacement moment bound specialized to a block-plaquette half-trace
observable (`|f| ≤ 1`) under `specKV`. -/
theorem abs_integral_specKV_plaqHalfTr_sub_le_displacement_moments
    {d s N : ℕ} [NeZero s] [NeZero N] (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e e' e₀ : EL d s N q → SU2)
    (a₀ : BL d s N q → SU2) (E : Finset (Link d s N)) {B : ℝ} (hB : 0 ≤ B)
    (hOutside : ∀ c, qd (e c) (e' c) ≤ B)
    (hUnchanged : ∀ c : EL d s N q, c.1.1.1 ∉ E → e c = e' c)
    (x : Site d s N) (μ ν : Fin d) :
    let R := blockChordDisplacement q a₀
    |(∫ a, SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν) ∂specKV β v q e) -
      (∫ a, SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν) ∂specKV β v q e')| ≤
      128 * β * B * d * E.card *
        ((∫ a, R a ∂specKV β v q e) + ∫ a, R a ∂specKV β v q e') := by
  have h := abs_integral_specKV_sub_le_block_displacement_moments β hβ v q e e' a₀ E hB
    hOutside hUnchanged (fun a => SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν))
    (measurable_blockPlaqHalfTr v q e₀ x μ ν) 1 (fun a => abs_halfTr_le_one _)
  simpa [mul_one] using h

/-! ## Part C. Separated two-block covariance screening & conditional `c_scr < 1 / 24` contract -/

/-- Conditional bulk interior screening contract for two separated blocks `¬ InCollar q r` under
the exact pinned `SU(2)` Wilson law `condLaw5 β v`. The screening constant `c_scr` is required to
satisfy `c_scr < 1 / 24` and control the touching-exterior covariance between `q` and `r`. -/
structure BulkInteriorScreeningContract (d s N : ℕ) [NeZero s] [NeZero N]
    (β : ℝ) (v : Block d N × Fin d → SU2) (q r : Block d N) where
  hSep : ¬ InCollar q r
  c_scr : ℝ
  hc_nonneg : 0 ≤ c_scr
  hc_lt : c_scr < bulkScreeningThreshold
  hMix : ∀ U V : (Link d s N → SU2) → ℝ,
    Measurable U → Measurable V → IsTouchingExteriorTest q U → IsTouchingExteriorTest r V →
    ∀ F G : ℝ, (∀ W, |U W| ≤ F) → (∀ W, |V W| ≤ G) →
      |covariance U V (condLaw5 β v)| ≤ c_scr * F * G

/-- Any `BulkInteriorScreeningContract` transfers the `c_scr < 1 / 24` screening bound directly to
the covariance of any two bounded measurable separated-block observables `f`, `g` on `condLaw5 β v`. -/
theorem BulkInteriorScreeningContract.twoBlock_covariance_le
    {d s N : ℕ} [NeZero s] [NeZero N] {β : ℝ} {v : Block d N × Fin d → SU2} {q r : Block d N}
    (H : BulkInteriorScreeningContract d s N β v q r)
    (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (F G : ℝ)
    (hfB : ∀ a, |f a| ≤ F) (hgB : ∀ b, |g b| ≤ G) :
    |covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
      (fun W => g (fun b => W b.1.1.1)) (condLaw5 β v)| ≤ H.c_scr * F * G :=
  abs_condLaw5_twoBlock_covariance_le_of_exterior β v q r H.hSep H.c_scr H.hMix f g hf hg F G hfB hgB

/-- Strict `< (1 / 24) * F * G` separated-block covariance bound when `0 < F` and `0 < G` under
a `BulkInteriorScreeningContract`. -/
theorem BulkInteriorScreeningContract.twoBlock_covariance_lt_threshold
    {d s N : ℕ} [NeZero s] [NeZero N] {β : ℝ} {v : Block d N × Fin d → SU2} {q r : Block d N}
    (H : BulkInteriorScreeningContract d s N β v q r)
    (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ)
    (hf : Measurable f) (hg : Measurable g) {F G : ℝ} (hF : 0 < F) (hG : 0 < G)
    (hfB : ∀ a, |f a| ≤ F) (hgB : ∀ b, |g b| ≤ G) :
    |covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
      (fun W => g (fun b => W b.1.1.1)) (condLaw5 β v)| < bulkScreeningThreshold * F * G := by
  have hle := H.twoBlock_covariance_le f g hf hg F G hfB hgB
  have hFG : 0 < F * G := mul_pos hF hG
  have hlt : H.c_scr * (F * G) < bulkScreeningThreshold * (F * G) :=
    mul_lt_mul_of_pos_right H.hc_lt hFG
  linarith

#print axioms bulkScreeningThreshold_pos
#print axioms separated_block_mixed_action_zero
#print axioms separated_region_specKV_invariant
#print axioms abs_halfTr_le_one
#print axioms halfTr_defect_mem_Icc
#print axioms measurable_blockPlaqHalfTr
#print axioms abs_integral_specKV_plaqHalfTr_sub_le_of_touching_changes
#print axioms abs_integral_specKV_plaqDefect_sub_le_of_touching_changes
#print axioms abs_integral_specKV_plaqHalfTr_sub_le_centered_moments
#print axioms abs_integral_specKV_plaqHalfTr_sub_le_displacement_moments
#print axioms BulkInteriorScreeningContract.twoBlock_covariance_le
#print axioms BulkInteriorScreeningContract.twoBlock_covariance_lt_threshold

end MathIR.YM.BalabanBulkExteriorScreeningBridge
