/-
  MathIR/YM/WilsonOptimalCouplingAndTensorizationBridge.lean
  ----------------------------------------------------------
  Constructive Maximal / Total-Variation Coupling Measure on `S × S` (with
  Direct Instantiation on 4D `SU(2)` Single-Link Wilson Conditional Boltzmann
  Densities) and Exact 2-Factor & `N`-Factor Product-Space Efron–Stein /
  Conditional-Variance Tensorization (`leanprover/lean4:v4.32.0`, zero `sorry`,
  zero `axiom`, standard Lean axioms only).

  Mathematical scope (`scope: "exploratory_research"` — Constructive 4D `SU(2)`
  Yang–Mills, Category C & D discharge of two concrete gaps recorded in
  `WilsonDobrushinCovarianceAndUniquenessBridge` and
  `WilsonMultiLinkDobrushinUnconditionalGap`):

    1. **Actual Maximal Total-Variation Coupling Measure on `S × S`:**
       Given ANY probability space `(S, μ₀)` and any two measurable nonnegative
       integrable probability densities `ρ₁, ρ₂ : S → ℝ` (`∫ ρ₁ ∂μ₀ = 1`,
       `∫ ρ₂ ∂μ₀ = 1`), defines the overlap density `m u := min (ρ₁ u) (ρ₂ u)`,
       overlap mass `α := ∫ m ∂μ₀`, excess densities `r₁ := ρ₁ - m`,
       `r₂ := ρ₂ - m`, and TV distance `tv := (1 / 2) * ∫ |ρ₁ - ρ₂| ∂μ₀`:
       - Proves `0 ≤ α ≤ 1`, `∫ r₁ ∂μ₀ = 1 - α`, `∫ r₂ ∂μ₀ = 1 - α`, and the
         exact identity `1 - α = tv` (`one_sub_overlap_eq_tv`).
       - Explicitly constructs the coupling measure `maximalCoupling μ₀ ρ₁ ρ₂`
         on `S × S` (diagonal measure on the overlap plus normalized product of
         the excess measures).
       - Proves exact left and right marginals (`maximalCoupling_fst`,
         `maximalCoupling_snd`), `IsProbabilityMeasure`
         (`maximalCoupling_isProbabilityMeasure`), and exact TV optimality
         `π.real {p | p.1 ≠ p.2} = tv` (`maximalCoupling_disagreement_eq_tv`,
         hence `≤ tv` in `maximalCoupling_disagreement_le_tv`).

    2. **Direct 4D `SU(2)` Wilson Single-Link Maximal Coupling:**
       Instantiates `maximalCoupling` directly on the single-link conditional
       4D `SU(2)` Wilson Boltzmann densities from
       `WilsonTropicalDobrushinClusteringBridge` (`wilson_4d_single_link_maximal_coupling`):
       for any two 4D neighbor configurations differing at a single neighbor
       link (sharing at most one plaquette `p₀ : Fin 6`), the constructed
       measure `π` on `S × S` has exact Wilson conditional marginals and
       satisfies `π.real {p | p.1 ≠ p.2} = tv ≤ 1 - Real.exp (-4 * |β|)`.

    3. **Exact Product-Space Efron–Stein & Poincaré Tensorization (2-Factor & `N`-Factor):**
       - Proves the exact Law of Total Variance on `μ₁.prod μ₂`
         (`prod_law_of_total_variance`), Jensen's conditional-variance bound
         (`variance_expect_le_expect_variance`), and 2-factor Efron–Stein
         variance subadditivity (`prod_variance_le_sum_cond_variance`).
       - Lifts any single-site Poincaré constant `C₀ ≥ 0` without degradation
         to the 2-factor product (`prod_poincare_tensorize`).
       - Extends by induction via `MeasurableEquiv.piFinSuccAbove` to the exact
         `N`-factor Efron–Stein inequality (`pi_variance_le_sum_cond_variance`)
         and volume-independent `N`-factor Poincaré tensorization
         (`pi_poincare_tensorize`) on `Fin N → S` under `Measure.pi μ`.

  `what_it_does_not_establish`:
    - Constructs the single-link maximal coupling `π` on `S × S` for the 4D
      `SU(2)` Wilson conditional kernels; does NOT yet iterate the single-link
      maximal couplings into a full multi-link Gibbs-sampler / Dobrushin
      Wasserstein coupling on `(S³)^N × (S³)^N`.
    - Establishes exact Efron–Stein and Poincaré tensorization for independent
      finite-volume product probability measures `Measure.pi μ` (such as the
      `β = 0` product Haar measure on `SU(2)^N`); does NOT yet derive the
      interacting (`β > 0`) non-product conditional-variance tensorization
      for `μ_{β,Λ}` directly from single-link couplings.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/`
      runtime code.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.WilsonTropicalDobrushinClusteringBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Filter
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.WilsonTropicalDobrushinClustering

namespace MathIR.YM.WilsonOptimalCouplingAndTensorization

-- ============================================================================
-- Section 1: Actual Maximal / Total-Variation Coupling Construction on `S × S`
-- ============================================================================

section MaximalCoupling

variable {S : Type*} [MeasurableSpace S]

/-- Measure with nonnegative real density `ρ` relative to base measure `μ₀`. -/
noncomputable def densityMeasure (μ₀ : Measure S) (ρ : S → ℝ) : Measure S :=
  μ₀.withDensity (fun u => ENNReal.ofReal (ρ u))

/-- Pointwise overlap density `m(u) = min (ρ₁ u) (ρ₂ u)`. -/
def overlapDensity (ρ₁ ρ₂ : S → ℝ) (u : S) : ℝ :=
  min (ρ₁ u) (ρ₂ u)

/-- Total overlap mass `α = ∫ min (ρ₁ u) (ρ₂ u) ∂μ₀`. -/
noncomputable def overlapMass (μ₀ : Measure S) (ρ₁ ρ₂ : S → ℝ) : ℝ :=
  ∫ u, overlapDensity ρ₁ ρ₂ u ∂μ₀

/-- Left excess density `r₁(u) = ρ₁ u - min (ρ₁ u) (ρ₂ u)`. -/
def excessLeft (ρ₁ ρ₂ : S → ℝ) (u : S) : ℝ :=
  ρ₁ u - overlapDensity ρ₁ ρ₂ u

/-- Right excess density `r₂(u) = ρ₂ u - min (ρ₁ u) (ρ₂ u)`. -/
def excessRight (ρ₁ ρ₂ : S → ℝ) (u : S) : ℝ :=
  ρ₂ u - overlapDensity ρ₁ ρ₂ u

/-- Total-variation distance `(1 / 2) * ∫ |ρ₁ u - ρ₂ u| ∂μ₀`. -/
noncomputable def tvDist (μ₀ : Measure S) (ρ₁ ρ₂ : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ u, |ρ₁ u - ρ₂ u| ∂μ₀

omit [MeasurableSpace S] in
lemma overlapDensity_nonneg {ρ₁ ρ₂ : S → ℝ}
    (h1 : ∀ u, 0 ≤ ρ₁ u) (h2 : ∀ u, 0 ≤ ρ₂ u) (u : S) :
    0 ≤ overlapDensity ρ₁ ρ₂ u :=
  le_min (h1 u) (h2 u)

omit [MeasurableSpace S] in
lemma excessLeft_nonneg (ρ₁ ρ₂ : S → ℝ) (u : S) :
    0 ≤ excessLeft ρ₁ ρ₂ u :=
  sub_nonneg.mpr (min_le_left _ _)

omit [MeasurableSpace S] in
lemma excessRight_nonneg (ρ₁ ρ₂ : S → ℝ) (u : S) :
    0 ≤ excessRight ρ₁ ρ₂ u :=
  sub_nonneg.mpr (min_le_right _ _)

lemma abs_sub_eq_excess_add (a b : ℝ) :
    |a - b| = (a - min a b) + (b - min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

lemma min_eq_half_sum_sub_abs (a b : ℝ) :
    min a b = (a + b - |a - b|) / 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

lemma measurable_overlapDensity {ρ₁ ρ₂ : S → ℝ}
    (h1 : Measurable ρ₁) (h2 : Measurable ρ₂) :
    Measurable (overlapDensity ρ₁ ρ₂) :=
  h1.min h2

lemma measurable_excessLeft {ρ₁ ρ₂ : S → ℝ}
    (h1 : Measurable ρ₁) (h2 : Measurable ρ₂) :
    Measurable (excessLeft ρ₁ ρ₂) :=
  h1.sub (h1.min h2)

lemma measurable_excessRight {ρ₁ ρ₂ : S → ℝ}
    (h1 : Measurable ρ₁) (h2 : Measurable ρ₂) :
    Measurable (excessRight ρ₁ ρ₂) :=
  h2.sub (h1.min h2)

lemma integrable_overlapDensity (μ₀ : Measure S) {ρ₁ ρ₂ : S → ℝ}
    (h1 : Integrable ρ₁ μ₀) (h2 : Integrable ρ₂ μ₀) :
    Integrable (overlapDensity ρ₁ ρ₂) μ₀ := by
  have heq : overlapDensity ρ₁ ρ₂ = fun u => (ρ₁ u + ρ₂ u - |ρ₁ u - ρ₂ u|) / 2 :=
    funext fun u => min_eq_half_sum_sub_abs (ρ₁ u) (ρ₂ u)
  rw [heq]
  exact ((h1.add h2).sub (h1.sub h2).abs).div_const 2

lemma integrable_excessLeft (μ₀ : Measure S) {ρ₁ ρ₂ : S → ℝ}
    (h1 : Integrable ρ₁ μ₀) (h2 : Integrable ρ₂ μ₀) :
    Integrable (excessLeft ρ₁ ρ₂) μ₀ :=
  h1.sub (integrable_overlapDensity μ₀ h1 h2)

lemma integrable_excessRight (μ₀ : Measure S) {ρ₁ ρ₂ : S → ℝ}
    (h1 : Integrable ρ₁ μ₀) (h2 : Integrable ρ₂ μ₀) :
    Integrable (excessRight ρ₁ ρ₂) μ₀ :=
  h2.sub (integrable_overlapDensity μ₀ h1 h2)

lemma overlapMass_nonneg (μ₀ : Measure S) {ρ₁ ρ₂ : S → ℝ}
    (h1_nn : ∀ u, 0 ≤ ρ₁ u) (h2_nn : ∀ u, 0 ≤ ρ₂ u) :
    0 ≤ overlapMass μ₀ ρ₁ ρ₂ :=
  integral_nonneg fun u => overlapDensity_nonneg h1_nn h2_nn u

lemma overlapMass_le_one (μ₀ : Measure S) {ρ₁ ρ₂ : S → ℝ}
    (h1_int : Integrable ρ₁ μ₀) (h2_int : Integrable ρ₂ μ₀)
    (h1_one : ∫ u, ρ₁ u ∂μ₀ = 1) :
    overlapMass μ₀ ρ₁ ρ₂ ≤ 1 := by
  unfold overlapMass
  calc
    ∫ u, overlapDensity ρ₁ ρ₂ u ∂μ₀ ≤ ∫ u, ρ₁ u ∂μ₀ :=
      integral_mono (integrable_overlapDensity μ₀ h1_int h2_int) h1_int
        (fun u => min_le_left _ _)
    _ = 1 := h1_one

lemma integral_excessLeft (μ₀ : Measure S) {ρ₁ ρ₂ : S → ℝ}
    (h1_int : Integrable ρ₁ μ₀) (h2_int : Integrable ρ₂ μ₀)
    (h1_one : ∫ u, ρ₁ u ∂μ₀ = 1) :
    ∫ u, excessLeft ρ₁ ρ₂ u ∂μ₀ = 1 - overlapMass μ₀ ρ₁ ρ₂ := by
  unfold excessLeft overlapMass
  rw [integral_sub h1_int (integrable_overlapDensity μ₀ h1_int h2_int), h1_one]

lemma integral_excessRight (μ₀ : Measure S) {ρ₁ ρ₂ : S → ℝ}
    (h1_int : Integrable ρ₁ μ₀) (h2_int : Integrable ρ₂ μ₀)
    (h2_one : ∫ u, ρ₂ u ∂μ₀ = 1) :
    ∫ u, excessRight ρ₁ ρ₂ u ∂μ₀ = 1 - overlapMass μ₀ ρ₁ ρ₂ := by
  unfold excessRight overlapMass
  rw [integral_sub h2_int (integrable_overlapDensity μ₀ h1_int h2_int), h2_one]

/-- **Exact Overlap-TV Identity:** `1 - ∫ min(ρ₁, ρ₂) ∂μ₀ = (1 / 2) * ∫ |ρ₁ - ρ₂| ∂μ₀`. -/
theorem one_sub_overlap_eq_tv (μ₀ : Measure S) {ρ₁ ρ₂ : S → ℝ}
    (h1_int : Integrable ρ₁ μ₀) (h2_int : Integrable ρ₂ μ₀)
    (h1_one : ∫ u, ρ₁ u ∂μ₀ = 1) (h2_one : ∫ u, ρ₂ u ∂μ₀ = 1) :
    1 - overlapMass μ₀ ρ₁ ρ₂ = tvDist μ₀ ρ₁ ρ₂ := by
  unfold tvDist
  have hpt : (fun u => |ρ₁ u - ρ₂ u|) = fun u => excessLeft ρ₁ ρ₂ u + excessRight ρ₁ ρ₂ u :=
    funext fun u => abs_sub_eq_excess_add (ρ₁ u) (ρ₂ u)
  rw [hpt, integral_add (integrable_excessLeft μ₀ h1_int h2_int)
    (integrable_excessRight μ₀ h1_int h2_int),
    integral_excessLeft μ₀ h1_int h2_int h1_one,
    integral_excessRight μ₀ h1_int h2_int h2_one]
  ring

lemma densityMeasure_univ (μ₀ : Measure S) {ρ : S → ℝ}
    (h_int : Integrable ρ μ₀) (h_nn : ∀ u, 0 ≤ ρ u) :
    densityMeasure μ₀ ρ Set.univ = ENNReal.ofReal (∫ u, ρ u ∂μ₀) := by
  unfold densityMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal h_int (Eventually.of_forall h_nn)]

lemma isFiniteMeasure_densityMeasure (μ₀ : Measure S) {ρ : S → ℝ}
    (h_int : Integrable ρ μ₀) (h_nn : ∀ u, 0 ≤ ρ u) :
    IsFiniteMeasure (densityMeasure μ₀ ρ) := by
  refine ⟨?_⟩
  rw [densityMeasure_univ μ₀ h_int h_nn]
  exact ENNReal.ofReal_lt_top

lemma densityMeasure_add (μ₀ : Measure S) {f g : S → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ u, 0 ≤ f u) (hg_nn : ∀ u, 0 ≤ g u) :
    densityMeasure μ₀ f + densityMeasure μ₀ g = densityMeasure μ₀ (fun u => f u + g u) := by
  unfold densityMeasure
  rw [← withDensity_add_left hf_meas.ennreal_ofReal]
  congr 1
  funext u
  exact (ENNReal.ofReal_add (hf_nn u) (hg_nn u)).symm

/-- **Constructive Maximal / Total-Variation Coupling Measure on `S × S`:**
    - When `1 - α = 0` (`ρ₁ =ᵐ[μ₀] ρ₂`), places all mass on the diagonal under
      `densityMeasure μ₀ ρ₁`.
    - When `1 - α ≠ 0`, decomposes as the diagonal overlap measure plus the
      normalized product of the left and right excess measures. -/
noncomputable def maximalCoupling (μ₀ : Measure S) (ρ₁ ρ₂ : S → ℝ) : Measure (S × S) :=
  let α := overlapMass μ₀ ρ₁ ρ₂
  if 1 - α = 0 then
    (densityMeasure μ₀ ρ₁).map (fun u => (u, u))
  else
    (densityMeasure μ₀ (overlapDensity ρ₁ ρ₂)).map (fun u => (u, u)) +
    ENNReal.ofReal ((1 - α)⁻¹) •
      ((densityMeasure μ₀ (excessLeft ρ₁ ρ₂)).prod (densityMeasure μ₀ (excessRight ρ₁ ρ₂)))

/-- Exact left marginal of `maximalCoupling`: `π.map Prod.fst = ρ₁ · μ₀`. -/
theorem maximalCoupling_fst (μ₀ : Measure S) {ρ₁ ρ₂ : S → ℝ}
    (h1_meas : Measurable ρ₁) (h2_meas : Measurable ρ₂)
    (h1_int : Integrable ρ₁ μ₀) (h2_int : Integrable ρ₂ μ₀)
    (h1_nn : ∀ u, 0 ≤ ρ₁ u) (h2_nn : ∀ u, 0 ≤ ρ₂ u)
    (h1_one : ∫ u, ρ₁ u ∂μ₀ = 1) (h2_one : ∫ u, ρ₂ u ∂μ₀ = 1) :
    (maximalCoupling μ₀ ρ₁ ρ₂).map Prod.fst = densityMeasure μ₀ ρ₁ := by
  have hdiag_meas : Measurable (fun u : S => (u, u)) := measurable_id.prodMk measurable_id
  unfold maximalCoupling
  dsimp only
  split_ifs with h0
  · rw [Measure.map_map measurable_fst hdiag_meas]
    rw [show Prod.fst ∘ (fun u : S => (u, u)) = id from rfl, Measure.map_id]
  · have hα_le : overlapMass μ₀ ρ₁ ρ₂ ≤ 1 := overlapMass_le_one μ₀ h1_int h2_int h1_one
    have hpos : 0 < 1 - overlapMass μ₀ ρ₁ ρ₂ := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    haveI : IsFiniteMeasure (densityMeasure μ₀ (excessLeft ρ₁ ρ₂)) :=
      isFiniteMeasure_densityMeasure μ₀ (integrable_excessLeft μ₀ h1_int h2_int)
        (excessLeft_nonneg ρ₁ ρ₂)
    haveI : IsFiniteMeasure (densityMeasure μ₀ (excessRight ρ₁ ρ₂)) :=
      isFiniteMeasure_densityMeasure μ₀ (integrable_excessRight μ₀ h1_int h2_int)
        (excessRight_nonneg ρ₁ ρ₂)
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul,
      Measure.map_map measurable_fst hdiag_meas, Measure.map_fst_prod]
    rw [show Prod.fst ∘ (fun u : S => (u, u)) = id from rfl, Measure.map_id]
    rw [densityMeasure_univ μ₀ (integrable_excessRight μ₀ h1_int h2_int) (excessRight_nonneg ρ₁ ρ₂),
      integral_excessRight μ₀ h1_int h2_int h2_one]
    rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hpos)),
      inv_mul_cancel₀ (ne_of_gt hpos), ENNReal.ofReal_one, one_smul]
    rw [densityMeasure_add μ₀ (measurable_overlapDensity h1_meas h2_meas)
      (overlapDensity_nonneg h1_nn h2_nn) (excessLeft_nonneg ρ₁ ρ₂)]
    congr 1
    funext u
    unfold excessLeft
    ring

/-- Exact right marginal of `maximalCoupling`: `π.map Prod.snd = ρ₂ · μ₀`. -/
theorem maximalCoupling_snd (μ₀ : Measure S) {ρ₁ ρ₂ : S → ℝ}
    (h1_meas : Measurable ρ₁) (h2_meas : Measurable ρ₂)
    (h1_int : Integrable ρ₁ μ₀) (h2_int : Integrable ρ₂ μ₀)
    (h1_nn : ∀ u, 0 ≤ ρ₁ u) (h2_nn : ∀ u, 0 ≤ ρ₂ u)
    (h1_one : ∫ u, ρ₁ u ∂μ₀ = 1) (h2_one : ∫ u, ρ₂ u ∂μ₀ = 1) :
    (maximalCoupling μ₀ ρ₁ ρ₂).map Prod.snd = densityMeasure μ₀ ρ₂ := by
  have hdiag_meas : Measurable (fun u : S => (u, u)) := measurable_id.prodMk measurable_id
  unfold maximalCoupling
  dsimp only
  split_ifs with h0
  · rw [Measure.map_map measurable_snd hdiag_meas]
    rw [show Prod.snd ∘ (fun u : S => (u, u)) = id from rfl, Measure.map_id]
    -- Since `1 - α = 0`, `tvDist = 0`, so `ρ₁ =ᵐ[μ₀] ρ₂`.
    have htv0 : ∫ u, |ρ₁ u - ρ₂ u| ∂μ₀ = 0 := by
      have htv := one_sub_overlap_eq_tv μ₀ h1_int h2_int h1_one h2_one
      unfold tvDist at htv
      linarith
    have hae0 : (fun u => |ρ₁ u - ρ₂ u|) =ᵐ[μ₀] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun u => abs_nonneg _) (h1_int.sub h2_int).abs).mp htv0
    have hae_eq : (fun u => ENNReal.ofReal (ρ₁ u)) =ᵐ[μ₀] (fun u => ENNReal.ofReal (ρ₂ u)) := by
      filter_upwards [hae0] with u hu
      have hsub : ρ₁ u - ρ₂ u = 0 := abs_eq_zero.mp hu
      have heq : ρ₁ u = ρ₂ u := sub_eq_zero.mp hsub
      rw [heq]
    exact withDensity_congr_ae hae_eq
  · have hα_le : overlapMass μ₀ ρ₁ ρ₂ ≤ 1 := overlapMass_le_one μ₀ h1_int h2_int h1_one
    have hpos : 0 < 1 - overlapMass μ₀ ρ₁ ρ₂ := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    haveI : IsFiniteMeasure (densityMeasure μ₀ (excessLeft ρ₁ ρ₂)) :=
      isFiniteMeasure_densityMeasure μ₀ (integrable_excessLeft μ₀ h1_int h2_int)
        (excessLeft_nonneg ρ₁ ρ₂)
    haveI : IsFiniteMeasure (densityMeasure μ₀ (excessRight ρ₁ ρ₂)) :=
      isFiniteMeasure_densityMeasure μ₀ (integrable_excessRight μ₀ h1_int h2_int)
        (excessRight_nonneg ρ₁ ρ₂)
    rw [Measure.map_add _ _ measurable_snd, Measure.map_smul,
      Measure.map_map measurable_snd hdiag_meas, Measure.map_snd_prod]
    rw [show Prod.snd ∘ (fun u : S => (u, u)) = id from rfl, Measure.map_id]
    rw [densityMeasure_univ μ₀ (integrable_excessLeft μ₀ h1_int h2_int) (excessLeft_nonneg ρ₁ ρ₂),
      integral_excessLeft μ₀ h1_int h2_int h1_one]
    rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hpos)),
      inv_mul_cancel₀ (ne_of_gt hpos), ENNReal.ofReal_one, one_smul]
    rw [densityMeasure_add μ₀ (measurable_overlapDensity h1_meas h2_meas)
      (overlapDensity_nonneg h1_nn h2_nn) (excessRight_nonneg ρ₁ ρ₂)]
    congr 1
    funext u
    unfold excessRight
    ring

/-- `maximalCoupling μ₀ ρ₁ ρ₂` is a genuine probability measure on `S × S`. -/
theorem maximalCoupling_isProbabilityMeasure (μ₀ : Measure S) {ρ₁ ρ₂ : S → ℝ}
    (h1_meas : Measurable ρ₁) (h2_meas : Measurable ρ₂)
    (h1_int : Integrable ρ₁ μ₀) (h2_int : Integrable ρ₂ μ₀)
    (h1_nn : ∀ u, 0 ≤ ρ₁ u) (h2_nn : ∀ u, 0 ≤ ρ₂ u)
    (h1_one : ∫ u, ρ₁ u ∂μ₀ = 1) (h2_one : ∫ u, ρ₂ u ∂μ₀ = 1) :
    IsProbabilityMeasure (maximalCoupling μ₀ ρ₁ ρ₂) := by
  refine ⟨?_⟩
  have hfst := maximalCoupling_fst μ₀ h1_meas h2_meas h1_int h2_int h1_nn h2_nn h1_one h2_one
  have huniv : maximalCoupling μ₀ ρ₁ ρ₂ Set.univ =
      ((maximalCoupling μ₀ ρ₁ ρ₂).map Prod.fst) Set.univ := by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ]
    rfl
  rw [huniv, hfst, densityMeasure_univ μ₀ h1_int h1_nn, h1_one, ENNReal.ofReal_one]

/-- **Exact TV Optimality of `maximalCoupling`:**
    Under measurability of the off-diagonal `{p : S × S | p.1 ≠ p.2}`, the
    constructed coupling attains exact total-variation disagreement probability:
      `π.real {p : S × S | p.1 ≠ p.2} = tvDist μ₀ ρ₁ ρ₂`. -/
theorem maximalCoupling_disagreement_eq_tv (μ₀ : Measure S) {ρ₁ ρ₂ : S → ℝ}
    (hdiag : MeasurableSet { p : S × S | p.1 ≠ p.2 })
    (h1_meas : Measurable ρ₁) (h2_meas : Measurable ρ₂)
    (h1_int : Integrable ρ₁ μ₀) (h2_int : Integrable ρ₂ μ₀)
    (h1_one : ∫ u, ρ₁ u ∂μ₀ = 1) (h2_one : ∫ u, ρ₂ u ∂μ₀ = 1) :
    (maximalCoupling μ₀ ρ₁ ρ₂).real { p : S × S | p.1 ≠ p.2 } = tvDist μ₀ ρ₁ ρ₂ := by
  have hdiag_meas : Measurable (fun u : S => (u, u)) := measurable_id.prodMk measurable_id
  have hpre : (fun u : S => (u, u)) ⁻¹' { p : S × S | p.1 ≠ p.2 } = ∅ := by
    ext u; simp
  rw [← one_sub_overlap_eq_tv μ₀ h1_int h2_int h1_one h2_one]
  unfold Measure.real maximalCoupling
  dsimp only
  split_ifs with h0
  · rw [Measure.map_apply hdiag_meas hdiag, hpre, measure_empty, ENNReal.toReal_zero, h0]
  · have hα_le : overlapMass μ₀ ρ₁ ρ₂ ≤ 1 := overlapMass_le_one μ₀ h1_int h2_int h1_one
    have hpos : 0 < 1 - overlapMass μ₀ ρ₁ ρ₂ := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    haveI : IsFiniteMeasure (densityMeasure μ₀ (excessLeft ρ₁ ρ₂)) :=
      isFiniteMeasure_densityMeasure μ₀ (integrable_excessLeft μ₀ h1_int h2_int)
        (excessLeft_nonneg ρ₁ ρ₂)
    haveI : IsFiniteMeasure (densityMeasure μ₀ (excessRight ρ₁ ρ₂)) :=
      isFiniteMeasure_densityMeasure μ₀ (integrable_excessRight μ₀ h1_int h2_int)
        (excessRight_nonneg ρ₁ ρ₂)
    rw [Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Measure.map_apply hdiag_meas hdiag, hpre, measure_empty, zero_add]
    -- Show `(μ_r1.prod μ_r2) {p | p.1 ≠ p.2} = μ_r1 univ * μ_r2 univ`
    -- using disjoint support `A = {u | ρ₂ u < ρ₁ u}` and `Aᶜ`.
    let A : Set S := { u | ρ₂ u < ρ₁ u }
    have hA_meas : MeasurableSet A := measurableSet_lt h2_meas h1_meas
    have hsub : A ×ˢ Aᶜ ⊆ { p : S × S | p.1 ≠ p.2 } := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩ heq
      dsimp at hu hv heq
      subst heq
      exact hv hu
    have hr1_Ac : densityMeasure μ₀ (excessLeft ρ₁ ρ₂) Aᶜ = 0 := by
      unfold densityMeasure
      rw [withDensity_apply _ hA_meas.compl]
      have hzero : ∀ u ∈ Aᶜ, ENNReal.ofReal (excessLeft ρ₁ ρ₂ u) = 0 := by
        intro u hu
        have hle : ρ₁ u ≤ ρ₂ u := not_lt.mp hu
        unfold excessLeft overlapDensity
        rw [min_eq_left hle, sub_self, ENNReal.ofReal_zero]
      rw [setLIntegral_eq_zero_iff' hA_meas.compl
        (measurable_excessLeft h1_meas h2_meas).ennreal_ofReal.aemeasurable]
      exact Eventually.of_forall hzero
    have hr2_A : densityMeasure μ₀ (excessRight ρ₁ ρ₂) A = 0 := by
      unfold densityMeasure
      rw [withDensity_apply _ hA_meas]
      have hzero : ∀ u ∈ A, ENNReal.ofReal (excessRight ρ₁ ρ₂ u) = 0 := by
        intro u hu
        have hle : ρ₂ u ≤ ρ₁ u := le_of_lt hu
        unfold excessRight overlapDensity
        rw [min_eq_right hle, sub_self, ENNReal.ofReal_zero]
      rw [setLIntegral_eq_zero_iff' hA_meas
        (measurable_excessRight h1_meas h2_meas).ennreal_ofReal.aemeasurable]
      exact Eventually.of_forall hzero
    have hr1_A : densityMeasure μ₀ (excessLeft ρ₁ ρ₂) A =
        densityMeasure μ₀ (excessLeft ρ₁ ρ₂) Set.univ := by
      have h := measure_add_measure_compl (μ := densityMeasure μ₀ (excessLeft ρ₁ ρ₂)) hA_meas
      rw [hr1_Ac, add_zero] at h
      exact h
    have hr2_Ac : densityMeasure μ₀ (excessRight ρ₁ ρ₂) Aᶜ =
        densityMeasure μ₀ (excessRight ρ₁ ρ₂) Set.univ := by
      have h := measure_add_measure_compl (μ := densityMeasure μ₀ (excessRight ρ₁ ρ₂)) hA_meas
      rw [hr2_A, zero_add] at h
      exact h
    have hprod_eq :
        ((densityMeasure μ₀ (excessLeft ρ₁ ρ₂)).prod
          (densityMeasure μ₀ (excessRight ρ₁ ρ₂))) { p : S × S | p.1 ≠ p.2 } =
        densityMeasure μ₀ (excessLeft ρ₁ ρ₂) Set.univ *
          densityMeasure μ₀ (excessRight ρ₁ ρ₂) Set.univ := by
      apply le_antisymm
      · calc
          ((densityMeasure μ₀ (excessLeft ρ₁ ρ₂)).prod
            (densityMeasure μ₀ (excessRight ρ₁ ρ₂))) { p : S × S | p.1 ≠ p.2 }
              ≤ ((densityMeasure μ₀ (excessLeft ρ₁ ρ₂)).prod
                (densityMeasure μ₀ (excessRight ρ₁ ρ₂))) Set.univ :=
            measure_mono (Set.subset_univ _)
          _ = densityMeasure μ₀ (excessLeft ρ₁ ρ₂) Set.univ *
                densityMeasure μ₀ (excessRight ρ₁ ρ₂) Set.univ := by
            rw [← Set.univ_prod_univ, Measure.prod_prod]
      · calc
          densityMeasure μ₀ (excessLeft ρ₁ ρ₂) Set.univ *
              densityMeasure μ₀ (excessRight ρ₁ ρ₂) Set.univ
              = densityMeasure μ₀ (excessLeft ρ₁ ρ₂) A *
                  densityMeasure μ₀ (excessRight ρ₁ ρ₂) Aᶜ := by
            rw [hr1_A, hr2_Ac]
          _ = ((densityMeasure μ₀ (excessLeft ρ₁ ρ₂)).prod
                (densityMeasure μ₀ (excessRight ρ₁ ρ₂))) (A ×ˢ Aᶜ) :=
            (Measure.prod_prod A Aᶜ).symm
          _ ≤ ((densityMeasure μ₀ (excessLeft ρ₁ ρ₂)).prod
                (densityMeasure μ₀ (excessRight ρ₁ ρ₂))) { p : S × S | p.1 ≠ p.2 } :=
            measure_mono hsub
    rw [hprod_eq,
      densityMeasure_univ μ₀ (integrable_excessLeft μ₀ h1_int h2_int) (excessLeft_nonneg ρ₁ ρ₂),
      densityMeasure_univ μ₀ (integrable_excessRight μ₀ h1_int h2_int) (excessRight_nonneg ρ₁ ρ₂),
      integral_excessLeft μ₀ h1_int h2_int h1_one,
      integral_excessRight μ₀ h1_int h2_int h2_one]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hpos)),
      inv_mul_cancel₀ (ne_of_gt hpos), ENNReal.ofReal_one, one_mul,
      ENNReal.toReal_ofReal (le_of_lt hpos)]

/-- Disagreement probability upper bound `π.real {p | p.1 ≠ p.2} ≤ tvDist μ₀ ρ₁ ρ₂`. -/
theorem maximalCoupling_disagreement_le_tv (μ₀ : Measure S) {ρ₁ ρ₂ : S → ℝ}
    (hdiag : MeasurableSet { p : S × S | p.1 ≠ p.2 })
    (h1_meas : Measurable ρ₁) (h2_meas : Measurable ρ₂)
    (h1_int : Integrable ρ₁ μ₀) (h2_int : Integrable ρ₂ μ₀)
    (h1_one : ∫ u, ρ₁ u ∂μ₀ = 1) (h2_one : ∫ u, ρ₂ u ∂μ₀ = 1) :
    (maximalCoupling μ₀ ρ₁ ρ₂).real { p : S × S | p.1 ≠ p.2 } ≤ tvDist μ₀ ρ₁ ρ₂ :=
  le_of_eq (maximalCoupling_disagreement_eq_tv μ₀ hdiag h1_meas h2_meas
    h1_int h2_int h1_one h2_one)

/-- The maximal coupling varies measurably with a pair of jointly measurable
densities, including when the residual mass vanishes. -/
theorem measurable_maximalCoupling {A : Type*} [MeasurableSpace A]
    (μ₀ : Measure S) [SFinite μ₀] (p q : A × S → ℝ)
    (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun a => maximalCoupling μ₀ (fun u => p (a, u)) (fun u => q (a, u))) := by
  classical
  let m : A × S → ℝ := fun z => min (p z) (q z)
  let α : A → ℝ := fun a => ∫ u, m (a, u) ∂μ₀
  let Δ : S → S × S := fun u => (u, u)
  have hm : Measurable m := hp.min hq
  have hα : Measurable α := hm.stronglyMeasurable.integral_prod_right'.measurable
  have hΔ : Measurable Δ := measurable_id.prodMk measurable_id
  have hDiagonal (f : A × S → ℝ) (hf : Measurable f) :
      Measurable (fun a => (densityMeasure μ₀ (fun u => f (a, u))).map Δ) := by
    apply (Measure.measurable_map Δ hΔ).comp
    exact measurable_withDensity
      (show Measurable (Function.uncurry fun a u => ENNReal.ofReal (f (a, u))) from hf.ennreal_ofReal)
  let f : A × (S × S) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (p (z.1, z.2.1) - m (z.1, z.2.1)) *
      ENNReal.ofReal (q (z.1, z.2.2) - m (z.1, z.2.2))
  have hL : Measurable (fun z : A × (S × S) => (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hR : Measurable (fun z : A × (S × S) => (z.1, z.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hf : Measurable f :=
    (((hp.sub hm).comp hL).ennreal_ofReal).mul (((hq.sub hm).comp hR).ennreal_ofReal)
  have hProduct : Measurable (fun a =>
      (densityMeasure μ₀ (excessLeft (fun u => p (a, u)) (fun u => q (a, u)))).prod
        (densityMeasure μ₀ (excessRight (fun u => p (a, u)) (fun u => q (a, u))))) := by
    have he (a : A) :
        (densityMeasure μ₀ (excessLeft (fun u => p (a, u)) (fun u => q (a, u)))).prod
          (densityMeasure μ₀ (excessRight (fun u => p (a, u)) (fun u => q (a, u)))) =
        (μ₀.prod μ₀).withDensity (fun u => f (a, u)) := by
      have hPair : Measurable (fun u : S => (a, u)) := measurable_const.prodMk measurable_id
      exact prod_withDensity (((hp.sub hm).comp hPair).ennreal_ofReal)
        (((hq.sub hm).comp hPair).ennreal_ofReal)
    simp_rw [he]
    exact measurable_withDensity
      (show Measurable (Function.uncurry fun a u => f (a, u)) from hf)
  apply Measure.measurable_of_measurable_coe
  intro T hT
  have hLeft := (Measure.measurable_coe hT).comp (hDiagonal p hp)
  have hMid := (Measure.measurable_coe hT).comp (hDiagonal m hm)
  have hProd := (Measure.measurable_coe hT).comp hProduct
  have hWeight : Measurable (fun a => ENNReal.ofReal ((1 - α a)⁻¹)) :=
    ((measurable_const.sub hα).inv).ennreal_ofReal
  have hZero : MeasurableSet {a | 1 - α a = 0} :=
    measurableSet_eq_fun (measurable_const.sub hα) measurable_const
  let B : Set A := {a | 1 - α a = 0}
  let L (a : A) := ((densityMeasure μ₀ (fun u => p (a, u))).map Δ) T
  let M (a : A) := ((densityMeasure μ₀ (fun u => m (a, u))).map Δ) T
  let P (a : A) :=
    ((densityMeasure μ₀ (excessLeft (fun u => p (a, u)) (fun u => q (a, u)))).prod
      (densityMeasure μ₀ (excessRight (fun u => p (a, u)) (fun u => q (a, u))))) T
  let W (a : A) := ENNReal.ofReal ((1 - α a)⁻¹)
  have hEval (a : A) :
      maximalCoupling μ₀ (fun u => p (a, u)) (fun u => q (a, u)) T =
        B.indicator L a + Bᶜ.indicator (fun b => M b + W b * P b) a := by
    unfold maximalCoupling
    change
      (if 1 - α a = 0 then
        (densityMeasure μ₀ (fun u => p (a, u))).map Δ
      else
        (densityMeasure μ₀ (fun u => m (a, u))).map Δ +
          W a • ((densityMeasure μ₀ (excessLeft (fun u => p (a, u)) (fun u => q (a, u)))).prod
            (densityMeasure μ₀ (excessRight (fun u => p (a, u)) (fun u => q (a, u)))))) T = _
    by_cases ha : a ∈ B
    · rw [if_pos (show 1 - α a = 0 from ha), Set.indicator_of_mem ha,
        Set.indicator_of_notMem (show a ∉ Bᶜ from fun hb => hb ha), add_zero]
    · rw [if_neg (show 1 - α a ≠ 0 from ha), Set.indicator_of_notMem ha,
        Set.indicator_of_mem (show a ∈ Bᶜ from ha), zero_add,
        Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  simp_rw [hEval]
  exact (hLeft.indicator hZero).add ((hMid.add (hWeight.mul hProd)).indicator hZero.compl)

#print axioms measurable_maximalCoupling

end MaximalCoupling

-- ============================================================================
-- Section 2: Direct 4D SU(2) Wilson Single-Link Maximal Coupling Instantiation
-- ============================================================================

section Wilson4DSingleLinkCoupling

/-- **Direct 4D `SU(2)` Wilson Single-Link Maximal Coupling Theorem:**
    For any probability space `(S, μ₀)` (e.g. normalized Haar measure on
    `SU(2) ≅ S³`), any coupling `β : ℝ`, and any two 4D neighbor configurations
    differing at a single neighbor link (hence agreeing on `5` of the `6`
    plaquettes containing the link and differing only on `p₀ : Fin 6`), the
    constructed `maximalCoupling` measure `π` on `S × S` of the two conditional
    Wilson Boltzmann densities:
    1. has exact left marginal `ρ_{V₁} · μ₀`,
    2. has exact right marginal `ρ_{V₂} · μ₀`,
    3. is a probability measure on `S × S`,
    4. achieves exact TV disagreement probability `π.real {p | p.1 ≠ p.2} = tv`, and
    5. obeys the quantitative 4D Wilson Dobrushin bound
       `π.real {p | p.1 ≠ p.2} ≤ 1 - Real.exp (-4 * |β|) = wilsonSingleLinkDobrushin β`. -/
theorem wilson_4d_single_link_maximal_coupling
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (hdiag : MeasurableSet { p : S × S | p.1 ≠ p.2 })
    (β : ℝ) (halfTr₁ halfTr₂ : Fin 6 → S → ℝ)
    (h1_meas : Measurable (wilsonLinkPotential β halfTr₁))
    (h2_meas : Measurable (wilsonLinkPotential β halfTr₂))
    (h1 : ∀ p u, -1 ≤ halfTr₁ p u ∧ halfTr₁ p u ≤ 1)
    (h2 : ∀ p u, -1 ≤ halfTr₂ p u ∧ halfTr₂ p u ≤ 1)
    (p₀ : Fin 6)
    (hagree : ∀ p : Fin 6, p ≠ p₀ → ∀ u, halfTr₁ p u = halfTr₂ p u) :
    let ρ₁ := gibbsDensity μ₀ (wilsonLinkPotential β halfTr₁)
    let ρ₂ := gibbsDensity μ₀ (wilsonLinkPotential β halfTr₂)
    let π := maximalCoupling μ₀ ρ₁ ρ₂
    π.map Prod.fst = densityMeasure μ₀ ρ₁ ∧
    π.map Prod.snd = densityMeasure μ₀ ρ₂ ∧
    IsProbabilityMeasure π ∧
    π.real { p : S × S | p.1 ≠ p.2 } = tvDist μ₀ ρ₁ ρ₂ ∧
    π.real { p : S × S | p.1 ≠ p.2 } ≤ 1 - Real.exp (-4 * |β|) := by
  intro ρ₁ ρ₂ π
  have hb1 := fun u => wilsonLinkPotential_bounds β halfTr₁ h1 u
  have hb2 := fun u => wilsonLinkPotential_bounds β halfTr₂ h2 u
  have hρ₁_meas : Measurable ρ₁ :=
    (Real.continuous_exp.measurable.comp h1_meas.neg).div_const _
  have hρ₂_meas : Measurable ρ₂ :=
    (Real.continuous_exp.measurable.comp h2_meas.neg).div_const _
  have hρ₁_int : Integrable ρ₁ μ₀ :=
    integrable_gibbsDensity μ₀ h1_meas.aestronglyMeasurable
      (fun u => (hb1 u).1) (fun u => (hb1 u).2)
  have hρ₂_int : Integrable ρ₂ μ₀ :=
    integrable_gibbsDensity μ₀ h2_meas.aestronglyMeasurable
      (fun u => (hb2 u).1) (fun u => (hb2 u).2)
  have hρ₁_nn : ∀ u, 0 ≤ ρ₁ u := fun u =>
    le_of_lt (gibbsDensity_pos μ₀ h1_meas.aestronglyMeasurable
      (fun x => (hb1 x).1) (fun x => (hb1 x).2) u)
  have hρ₂_nn : ∀ u, 0 ≤ ρ₂ u := fun u =>
    le_of_lt (gibbsDensity_pos μ₀ h2_meas.aestronglyMeasurable
      (fun x => (hb2 x).1) (fun x => (hb2 x).2) u)
  have hρ₁_one : ∫ u, ρ₁ u ∂μ₀ = 1 :=
    integral_gibbsDensity μ₀ h1_meas.aestronglyMeasurable
      (fun u => (hb1 u).1) (fun u => (hb1 u).2)
  have hρ₂_one : ∫ u, ρ₂ u ∂μ₀ = 1 :=
    integral_gibbsDensity μ₀ h2_meas.aestronglyMeasurable
      (fun u => (hb2 u).1) (fun u => (hb2 u).2)
  have hfst := maximalCoupling_fst μ₀ hρ₁_meas hρ₂_meas hρ₁_int hρ₂_int
    hρ₁_nn hρ₂_nn hρ₁_one hρ₂_one
  have hsnd := maximalCoupling_snd μ₀ hρ₁_meas hρ₂_meas hρ₁_int hρ₂_int
    hρ₁_nn hρ₂_nn hρ₁_one hρ₂_one
  have hprob := maximalCoupling_isProbabilityMeasure μ₀ hρ₁_meas hρ₂_meas hρ₁_int hρ₂_int
    hρ₁_nn hρ₂_nn hρ₁_one hρ₂_one
  have heq_tv := maximalCoupling_disagreement_eq_tv μ₀ hdiag hρ₁_meas hρ₂_meas
    hρ₁_int hρ₂_int hρ₁_one hρ₂_one
  have htv_le : tvDist μ₀ ρ₁ ρ₂ ≤ 1 - Real.exp (-4 * |β|) := by
    have h := wilson_4d_single_link_conditional_tv_bound μ₀ β halfTr₁ halfTr₂
      h1_meas.aestronglyMeasurable h2_meas.aestronglyMeasurable h1 h2 p₀ hagree
    simpa [tvDist, wilsonSingleLinkDobrushin, ρ₁, ρ₂] using h
  refine ⟨hfst, hsnd, hprob, heq_tv, heq_tv.le.trans htv_le⟩

end Wilson4DSingleLinkCoupling

-- ============================================================================
-- Section 3: Exact Product-Space Efron–Stein & Conditional-Variance Tensorization
-- ============================================================================

section EfronSteinTensorization

/-- Variance `Var_μ(f) = ∫ (f ω - ∫ f ∂μ)^2 ∂μ` on a probability space `(Ω, μ)`. -/
noncomputable def variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ ω, (f ω - ∫ ω', f ω' ∂μ) ^ 2 ∂μ

lemma variance_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) :
    0 ≤ variance μ f :=
  integral_nonneg fun _ => sq_nonneg _

/-- Exact algebraic variance identity `Var_μ(f) = ∫ f^2 ∂μ - (∫ f ∂μ)^2`. -/
lemma variance_eq_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun ω => (f ω) ^ 2) μ) :
    variance μ f = (∫ ω, (f ω) ^ 2 ∂μ) - (∫ ω, f ω ∂μ) ^ 2 := by
  unfold variance
  set m := ∫ ω', f ω' ∂μ
  have hrew : (fun ω => (f ω - m) ^ 2) =
      fun ω => ((f ω) ^ 2 - (2 * m) * f ω) + m ^ 2 := by
    funext ω; ring
  have hsub : Integrable (fun ω => (f ω) ^ 2 - (2 * m) * f ω) μ :=
    hf2.sub (hf.const_mul (2 * m))
  rw [hrew, integral_add hsub (integrable_const (m ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- Cauchy–Schwarz / Jensen for squares on a probability space:
    `(∫ f ∂μ)^2 ≤ ∫ f^2 ∂μ`. -/
lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun ω => (f ω) ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
  have hnn := variance_nonneg μ f
  rw [variance_eq_sub_sq μ hf hf2] at hnn
  linarith

lemma integrable_of_bounded_measurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} {M : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ ω, |f ω| ≤ M) :
    Integrable f μ :=
  Integrable.of_bound hf_meas.aestronglyMeasurable M (Eventually.of_forall fun ω => by
    simpa [Real.norm_eq_abs] using hf_bdd ω)

lemma variance_abs_le_two_mul_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {M : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ ω, |f ω| ≤ M) :
    |variance μ f| ≤ (2 * M) ^ 2 := by
  rw [abs_of_nonneg (variance_nonneg μ f)]
  have hf_int : Integrable f μ := integrable_of_bounded_measurable μ hf_meas hf_bdd
  have hE_bdd : |∫ ω, f ω ∂μ| ≤ M := by
    calc
      |∫ ω, f ω ∂μ| ≤ ∫ ω, |f ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, M ∂μ := integral_mono hf_int.abs (integrable_const M) hf_bdd
      _ = M := by simp
  have hpt : ∀ ω, (f ω - ∫ ω', f ω' ∂μ) ^ 2 ≤ (2 * M) ^ 2 := fun ω => by
    have habs : |f ω - ∫ ω', f ω' ∂μ| ≤ 2 * M := by
      calc
        |f ω - ∫ ω', f ω' ∂μ| ≤ |f ω| + |∫ ω', f ω' ∂μ| := abs_sub _ _
        _ ≤ M + M := add_le_add (hf_bdd ω) hE_bdd
        _ = 2 * M := by ring
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hint : Integrable (fun ω => (f ω - ∫ ω', f ω' ∂μ) ^ 2) μ :=
    integrable_of_bounded_measurable μ ((hf_meas.sub measurable_const).pow_const 2)
      (fun ω => by rw [abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
  calc
    variance μ f ≤ ∫ _ω, (2 * M) ^ 2 ∂μ := integral_mono hint (integrable_const _) hpt
    _ = (2 * M) ^ 2 := by simp

lemma measurable_integral_prod_right {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₂ : Measure Ω₂) [SFinite μ₂]
    {F : Ω₁ × Ω₂ → ℝ} (hF_meas : Measurable F) :
    Measurable (fun ω₁ => ∫ ω₂, F (ω₁, ω₂) ∂μ₂) := by
  have h : StronglyMeasurable (Function.uncurry fun ω₁ ω₂ => F (ω₁, ω₂)) :=
    hF_meas.stronglyMeasurable
  exact h.integral_prod_right.measurable

lemma measurable_integral_prod_left {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) [SFinite μ₁]
    {F : Ω₁ × Ω₂ → ℝ} (hF_meas : Measurable F) :
    Measurable (fun ω₂ => ∫ ω₁, F (ω₁, ω₂) ∂μ₁) := by
  have h : StronglyMeasurable (Function.uncurry fun ω₁ ω₂ => F (ω₁, ω₂)) :=
    hF_meas.stronglyMeasurable
  exact h.integral_prod_left.measurable

/-- **Exact Law of Total Variance on `μ₁.prod μ₂`:**
    For any bounded measurable `F : Ω₁ × Ω₂ → ℝ`:
      `Var_{μ₁ ⊗ μ₂}(F) = E_{μ₁}[Var_{μ₂}(F(ω₁, ·))] + Var_{μ₁}(E_{μ₂}[F(·, ω₂)])`. -/
theorem prod_law_of_total_variance {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {F : Ω₁ × Ω₂ → ℝ} {M : ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∀ p, |F p| ≤ M) :
    variance (μ₁.prod μ₂) F =
      (∫ ω₁, variance μ₂ (fun ω₂ => F (ω₁, ω₂)) ∂μ₁) +
      variance μ₁ (fun ω₁ => ∫ ω₂, F (ω₁, ω₂) ∂μ₂) := by
  have hM_nn : 0 ≤ M := by
    by_cases hne : Nonempty (Ω₁ × Ω₂)
    · exact (abs_nonneg _).trans (hF_bdd (Classical.arbitrary _))
    · -- Wait: `μ₁` and `μ₂` are probability measures, so `Ω₁ × Ω₂` is nonempty!
      exfalso
      have h1 : (μ₁.prod μ₂) Set.univ = 1 := measure_univ
      have hempty : (Set.univ : Set (Ω₁ × Ω₂)) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun p _ => hne ⟨p⟩
      rw [hempty, measure_empty] at h1
      exact zero_ne_one h1
  have hF_int : Integrable F (μ₁.prod μ₂) :=
    integrable_of_bounded_measurable (μ₁.prod μ₂) hF_meas hF_bdd
  have hF2_meas : Measurable (fun p => (F p) ^ 2) := hF_meas.pow_const 2
  have hF2_bdd : ∀ p, |(F p) ^ 2| ≤ M ^ 2 := fun p => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF_bdd p) 2
  have hF2_int : Integrable (fun p => (F p) ^ 2) (μ₁.prod μ₂) :=
    integrable_of_bounded_measurable (μ₁.prod μ₂) hF2_meas hF2_bdd
  -- Conditional expectation `E₂[F](ω₁)` is measurable and bounded by `M`.
  set E2 : Ω₁ → ℝ := fun ω₁ => ∫ ω₂, F (ω₁, ω₂) ∂μ₂
  have hE2_meas : Measurable E2 := measurable_integral_prod_right μ₂ hF_meas
  have hE2_bdd : ∀ ω₁, |E2 ω₁| ≤ M := fun ω₁ => by
    have hslice_meas : Measurable (fun ω₂ => F (ω₁, ω₂)) :=
      hF_meas.comp (measurable_const.prodMk measurable_id)
    have hslice_int : Integrable (fun ω₂ => F (ω₁, ω₂)) μ₂ :=
      integrable_of_bounded_measurable μ₂ hslice_meas (fun ω₂ => hF_bdd (ω₁, ω₂))
    calc
      |∫ ω₂, F (ω₁, ω₂) ∂μ₂| ≤ ∫ ω₂, |F (ω₁, ω₂)| ∂μ₂ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω₂, M ∂μ₂ := integral_mono hslice_int.abs (integrable_const M) (fun ω₂ => hF_bdd _)
      _ = M := by simp
  have hE2_int : Integrable E2 μ₁ := integrable_of_bounded_measurable μ₁ hE2_meas hE2_bdd
  have hE2sq_int : Integrable (fun ω₁ => (E2 ω₁) ^ 2) μ₁ :=
    integrable_of_bounded_measurable μ₁ (hE2_meas.pow_const 2) (fun ω₁ => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hE2_bdd ω₁) 2)
  have hF2_slice_int : Integrable (fun ω₁ => ∫ ω₂, (F (ω₁, ω₂)) ^ 2 ∂μ₂) μ₁ :=
    hF2_int.integral_prod_left
  -- Expand each of the three variances via `variance_eq_sub_sq`.
  rw [variance_eq_sub_sq (μ₁.prod μ₂) hF_int hF2_int,
    variance_eq_sub_sq μ₁ hE2_int hE2sq_int]
  have hcond_var : (fun ω₁ => variance μ₂ (fun ω₂ => F (ω₁, ω₂))) =
      fun ω₁ => (∫ ω₂, (F (ω₁, ω₂)) ^ 2 ∂μ₂) - (E2 ω₁) ^ 2 := by
    funext ω₁
    have hs_meas : Measurable (fun ω₂ => F (ω₁, ω₂)) :=
      hF_meas.comp (measurable_const.prodMk measurable_id)
    have hs_int : Integrable (fun ω₂ => F (ω₁, ω₂)) μ₂ :=
      integrable_of_bounded_measurable μ₂ hs_meas (fun ω₂ => hF_bdd (ω₁, ω₂))
    have hs2_int : Integrable (fun ω₂ => (F (ω₁, ω₂)) ^ 2) μ₂ :=
      integrable_of_bounded_measurable μ₂ (hs_meas.pow_const 2) (fun ω₂ => hF2_bdd (ω₁, ω₂))
    exact variance_eq_sub_sq μ₂ hs_int hs2_int
  rw [hcond_var, integral_sub hF2_slice_int hE2sq_int,
    integral_prod F hF_int, integral_prod (fun p => (F p) ^ 2) hF2_int]
  ring

/-- **Jensen / Cauchy–Schwarz Conditional-Variance Inequality:**
    For any bounded measurable `F : Ω₁ × Ω₂ → ℝ`:
      `Var_{μ₁}(ω₁ ↦ E_{μ₂}[F(ω₁, ·)]) ≤ E_{μ₂}[Var_{μ₁}(F(·, ω₂))]`. -/
theorem variance_expect_le_expect_variance {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {F : Ω₁ × Ω₂ → ℝ} {M : ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∀ p, |F p| ≤ M) :
    variance μ₁ (fun ω₁ => ∫ ω₂, F (ω₁, ω₂) ∂μ₂) ≤
      ∫ ω₂, variance μ₁ (fun ω₁ => F (ω₁, ω₂)) ∂μ₂ := by
  have hF_int : Integrable F (μ₁.prod μ₂) :=
    integrable_of_bounded_measurable (μ₁.prod μ₂) hF_meas hF_bdd
  set E1 : Ω₂ → ℝ := fun ω₂ => ∫ ω₁, F (ω₁, ω₂) ∂μ₁
  have hE1_meas : Measurable E1 := measurable_integral_prod_left μ₁ hF_meas
  have hE1_bdd : ∀ ω₂, |E1 ω₂| ≤ M := fun ω₂ => by
    have hs_meas : Measurable (fun ω₁ => F (ω₁, ω₂)) :=
      hF_meas.comp (measurable_id.prodMk measurable_const)
    have hs_int : Integrable (fun ω₁ => F (ω₁, ω₂)) μ₁ :=
      integrable_of_bounded_measurable μ₁ hs_meas (fun ω₁ => hF_bdd (ω₁, ω₂))
    calc
      |∫ ω₁, F (ω₁, ω₂) ∂μ₁| ≤ ∫ ω₁, |F (ω₁, ω₂)| ∂μ₁ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω₁, M ∂μ₁ := integral_mono hs_int.abs (integrable_const M) (fun ω₁ => hF_bdd _)
      _ = M := by simp
  have hE1_int : Integrable E1 μ₂ := integrable_of_bounded_measurable μ₂ hE1_meas hE1_bdd
  -- Define `g(ω₁, ω₂) = F(ω₁, ω₂) - E₁[F](ω₂)`.
  let g : Ω₁ × Ω₂ → ℝ := fun p => F p - E1 p.2
  have hg_meas : Measurable g := hF_meas.sub (hE1_meas.comp measurable_snd)
  have hg_bdd : ∀ p, |g p| ≤ 2 * M := fun p => by
    calc
      |F p - E1 p.2| ≤ |F p| + |E1 p.2| := abs_sub _ _
      _ ≤ M + M := add_le_add (hF_bdd p) (hE1_bdd p.2)
      _ = 2 * M := by ring
  have hg2_meas : Measurable (fun p => (g p) ^ 2) := hg_meas.pow_const 2
  have hg2_bdd : ∀ p, |(g p) ^ 2| ≤ (2 * M) ^ 2 := fun p => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd p) 2
  have hg2_int : Integrable (fun p => (g p) ^ 2) (μ₁.prod μ₂) :=
    integrable_of_bounded_measurable (μ₁.prod μ₂) hg2_meas hg2_bdd
  -- Show `(E₂[F](ω₁) - E[F]) = ∫ ω₂, g(ω₁, ω₂) ∂μ₂`.
  have hshift : ∀ ω₁, (∫ ω₂, F (ω₁, ω₂) ∂μ₂) - (∫ ω₁', ∫ ω₂, F (ω₁', ω₂) ∂μ₂ ∂μ₁) =
      ∫ ω₂, g (ω₁, ω₂) ∂μ₂ := by
    intro ω₁
    have hs_meas : Measurable (fun ω₂ => F (ω₁, ω₂)) :=
      hF_meas.comp (measurable_const.prodMk measurable_id)
    have hs_int : Integrable (fun ω₂ => F (ω₁, ω₂)) μ₂ :=
      integrable_of_bounded_measurable μ₂ hs_meas (fun ω₂ => hF_bdd (ω₁, ω₂))
    have hfub : ∫ ω₁', ∫ ω₂, F (ω₁', ω₂) ∂μ₂ ∂μ₁ = ∫ ω₂, E1 ω₂ ∂μ₂ := by
      rw [← integral_prod F hF_int, integral_prod_symm F hF_int]
    rw [hfub, ← integral_sub hs_int hE1_int]
  -- Pointwise Jensen: `(∫ ω₂, g(ω₁, ω₂) ∂μ₂)^2 ≤ ∫ ω₂, (g(ω₁, ω₂))^2 ∂μ₂`.
  have hpt : ∀ ω₁, (∫ ω₂, g (ω₁, ω₂) ∂μ₂) ^ 2 ≤ ∫ ω₂, (g (ω₁, ω₂)) ^ 2 ∂μ₂ := by
    intro ω₁
    have hs_meas : Measurable (fun ω₂ => g (ω₁, ω₂)) :=
      hg_meas.comp (measurable_const.prodMk measurable_id)
    have hs_int : Integrable (fun ω₂ => g (ω₁, ω₂)) μ₂ :=
      integrable_of_bounded_measurable μ₂ hs_meas (fun ω₂ => hg_bdd (ω₁, ω₂))
    have hs2_int : Integrable (fun ω₂ => (g (ω₁, ω₂)) ^ 2) μ₂ :=
      integrable_of_bounded_measurable μ₂ (hs_meas.pow_const 2) (fun ω₂ => hg2_bdd (ω₁, ω₂))
    exact sq_integral_le_integral_sq μ₂ hs_int hs2_int
  have hlhs_meas : Measurable (fun ω₁ => (∫ ω₂, g (ω₁, ω₂) ∂μ₂) ^ 2) :=
    (measurable_integral_prod_right μ₂ hg_meas).pow_const 2
  have hlhs_bdd : ∀ ω₁, |(∫ ω₂, g (ω₁, ω₂) ∂μ₂) ^ 2| ≤ (2 * M) ^ 2 := fun ω₁ => by
    have hs_meas : Measurable (fun ω₂ => g (ω₁, ω₂)) :=
      hg_meas.comp (measurable_const.prodMk measurable_id)
    have hs_int : Integrable (fun ω₂ => g (ω₁, ω₂)) μ₂ :=
      integrable_of_bounded_measurable μ₂ hs_meas (fun ω₂ => hg_bdd (ω₁, ω₂))
    have habs : |∫ ω₂, g (ω₁, ω₂) ∂μ₂| ≤ 2 * M := by
      calc
        |∫ ω₂, g (ω₁, ω₂) ∂μ₂| ≤ ∫ ω₂, |g (ω₁, ω₂)| ∂μ₂ := abs_integral_le_integral_abs
        _ ≤ ∫ _ω₂, (2 * M) ∂μ₂ :=
          integral_mono hs_int.abs (integrable_const (2 * M)) (fun ω₂ => hg_bdd _)
        _ = 2 * M := by simp
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hlhs_int : Integrable (fun ω₁ => (∫ ω₂, g (ω₁, ω₂) ∂μ₂) ^ 2) μ₁ :=
    integrable_of_bounded_measurable μ₁ hlhs_meas hlhs_bdd
  have hrhs_int : Integrable (fun ω₁ => ∫ ω₂, (g (ω₁, ω₂)) ^ 2 ∂μ₂) μ₁ :=
    hg2_int.integral_prod_left
  calc
    variance μ₁ (fun ω₁ => ∫ ω₂, F (ω₁, ω₂) ∂μ₂)
        = ∫ ω₁, (∫ ω₂, g (ω₁, ω₂) ∂μ₂) ^ 2 ∂μ₁ := by
      unfold variance
      congr 1; funext ω₁; rw [hshift ω₁]
    _ ≤ ∫ ω₁, ∫ ω₂, (g (ω₁, ω₂)) ^ 2 ∂μ₂ ∂μ₁ :=
      integral_mono hlhs_int hrhs_int hpt
    _ = ∫ p, (g p) ^ 2 ∂(μ₁.prod μ₂) := (integral_prod (fun p => (g p) ^ 2) hg2_int).symm
    _ = ∫ ω₂, ∫ ω₁, (g (ω₁, ω₂)) ^ 2 ∂μ₁ ∂μ₂ :=
      integral_prod_symm (fun p => (g p) ^ 2) hg2_int
    _ = ∫ ω₂, variance μ₁ (fun ω₁ => F (ω₁, ω₂)) ∂μ₂ := rfl

/-- **Exact 2-Factor Efron–Stein / Product-Space Variance Subadditivity:**
    For any two probability spaces `(Ω₁, μ₁)` and `(Ω₂, μ₂)` and any bounded
    measurable `F : Ω₁ × Ω₂ → ℝ`:
      `Var_{μ₁ ⊗ μ₂}(F) ≤ E_{μ₁}[Var_{μ₂}(F(ω₁, ·))] + E_{μ₂}[Var_{μ₁}(F(·, ω₂))]`. -/
theorem prod_variance_le_sum_cond_variance {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {F : Ω₁ × Ω₂ → ℝ} {M : ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∀ p, |F p| ≤ M) :
    variance (μ₁.prod μ₂) F ≤
      (∫ ω₁, variance μ₂ (fun ω₂ => F (ω₁, ω₂)) ∂μ₁) +
      (∫ ω₂, variance μ₁ (fun ω₁ => F (ω₁, ω₂)) ∂μ₂) := by
  rw [prod_law_of_total_variance μ₁ μ₂ hF_meas hF_bdd]
  linarith [variance_expect_le_expect_variance μ₁ μ₂ hF_meas hF_bdd]

/-- **Exact 2-Factor Poincaré Tensorization:**
    Any single-site Poincaré constant `C₀ ≥ 0` lifts without degradation to the
    product measure `μ₁.prod μ₂`. -/
theorem prod_poincare_tensorize {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {F : Ω₁ × Ω₂ → ℝ} {M C₀ : ℝ}
    {Dir₁ : (Ω₁ → ℝ) → ℝ} {Dir₂ : (Ω₂ → ℝ) → ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∀ p, |F p| ≤ M)
    (hC₀ : 0 ≤ C₀)
    (hDir₁_int : Integrable (fun ω₂ => Dir₁ (fun ω₁ => F (ω₁, ω₂))) μ₂)
    (hDir₂_int : Integrable (fun ω₁ => Dir₂ (fun ω₂ => F (ω₁, ω₂))) μ₁)
    (hP₁ : ∀ ω₂, variance μ₁ (fun ω₁ => F (ω₁, ω₂)) ≤ C₀ * Dir₁ (fun ω₁ => F (ω₁, ω₂)))
    (hP₂ : ∀ ω₁, variance μ₂ (fun ω₂ => F (ω₁, ω₂)) ≤ C₀ * Dir₂ (fun ω₂ => F (ω₁, ω₂))) :
    variance (μ₁.prod μ₂) F ≤
      C₀ * ((∫ ω₂, Dir₁ (fun ω₁ => F (ω₁, ω₂)) ∂μ₂) +
            (∫ ω₁, Dir₂ (fun ω₂ => F (ω₁, ω₂)) ∂μ₁)) := by
  -- Both conditional variances are measurable and bounded by `4 * M^2`, hence integrable.
  have hvar2_meas : Measurable (fun ω₁ => variance μ₂ (fun ω₂ => F (ω₁, ω₂))) := by
    let E2 : Ω₁ → ℝ := fun ω₁ => ∫ ω₂, F (ω₁, ω₂) ∂μ₂
    have hE2_meas : Measurable E2 := measurable_integral_prod_right μ₂ hF_meas
    have hsq_meas : Measurable (fun p : Ω₁ × Ω₂ => (F p - E2 p.1) ^ 2) :=
      (hF_meas.sub (hE2_meas.comp measurable_fst)).pow_const 2
    exact measurable_integral_prod_right μ₂ hsq_meas
  have hvar1_meas : Measurable (fun ω₂ => variance μ₁ (fun ω₁ => F (ω₁, ω₂))) := by
    let E1 : Ω₂ → ℝ := fun ω₂ => ∫ ω₁, F (ω₁, ω₂) ∂μ₁
    have hE1_meas : Measurable E1 := measurable_integral_prod_left μ₁ hF_meas
    have hsq_meas : Measurable (fun p : Ω₁ × Ω₂ => (F p - E1 p.2) ^ 2) :=
      (hF_meas.sub (hE1_meas.comp measurable_snd)).pow_const 2
    exact measurable_integral_prod_left μ₁ hsq_meas
  have hvar2_bdd : ∀ ω₁, |variance μ₂ (fun ω₂ => F (ω₁, ω₂))| ≤ (2 * M) ^ 2 := fun ω₁ =>
    variance_abs_le_two_mul_sq μ₂ (hF_meas.comp (measurable_const.prodMk measurable_id))
      (fun ω₂ => hF_bdd (ω₁, ω₂))
  have hvar1_bdd : ∀ ω₂, |variance μ₁ (fun ω₁ => F (ω₁, ω₂))| ≤ (2 * M) ^ 2 := fun ω₂ =>
    variance_abs_le_two_mul_sq μ₁ (hF_meas.comp (measurable_id.prodMk measurable_const))
      (fun ω₁ => hF_bdd (ω₁, ω₂))
  have hvar2_int : Integrable (fun ω₁ => variance μ₂ (fun ω₂ => F (ω₁, ω₂))) μ₁ :=
    integrable_of_bounded_measurable μ₁ hvar2_meas hvar2_bdd
  have hvar1_int : Integrable (fun ω₂ => variance μ₁ (fun ω₁ => F (ω₁, ω₂))) μ₂ :=
    integrable_of_bounded_measurable μ₂ hvar1_meas hvar1_bdd
  have hI1 : ∫ ω₂, variance μ₁ (fun ω₁ => F (ω₁, ω₂)) ∂μ₂ ≤
      C₀ * ∫ ω₂, Dir₁ (fun ω₁ => F (ω₁, ω₂)) ∂μ₂ := by
    rw [← integral_const_mul]
    exact integral_mono hvar1_int (hDir₁_int.const_mul C₀) hP₁
  have hI2 : ∫ ω₁, variance μ₂ (fun ω₂ => F (ω₁, ω₂)) ∂μ₁ ≤
      C₀ * ∫ ω₁, Dir₂ (fun ω₂ => F (ω₁, ω₂)) ∂μ₁ := by
    rw [← integral_const_mul]
    exact integral_mono hvar2_int (hDir₂_int.const_mul C₀) hP₂
  have hsub := prod_variance_le_sum_cond_variance μ₁ μ₂ hF_meas hF_bdd
  have _ := hC₀
  linarith

-- ============================================================================
-- Section 4: Exact `N`-Factor Product-Space Efron–Stein & Poincaré Tensorization
-- ============================================================================

/-- Variance is invariant under a measure-preserving measurable equivalence. -/
lemma variance_comp_measurePreserving {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'}
    {e : Ω ≃ᵐ Ω'} (he : MeasurePreserving e μ ν) (f : Ω' → ℝ) :
    variance μ (f ∘ e) = variance ν f := by
  unfold variance
  have hmean : ∫ ω, f (e ω) ∂μ = ∫ ω', f ω' ∂ν :=
    he.integral_comp' (g := f)
  have hsq : ∫ ω, (f (e ω) - ∫ ω', f ω' ∂ν) ^ 2 ∂μ =
      ∫ ω', (f ω' - ∫ ω'', f ω'' ∂ν) ^ 2 ∂ν :=
    he.integral_comp' (g := fun ω' => (f ω' - ∫ ω'', f ω'' ∂ν) ^ 2)
  simpa [Function.comp, hmean] using hsq

/-- **Exact `N`-Factor Product-Space Efron–Stein Inequality:**
    For any `N : ℕ`, any family of probability measures `μ : Fin N → Measure S`,
    and any bounded measurable `F : (Fin N → S) → ℝ`:
      `Var_{Measure.pi μ}(F) ≤ ∑ i : Fin N, ∫ ω, Var_{μ i}(s ↦ F (Function.update ω i s)) ∂(Measure.pi μ)`. -/
theorem pi_variance_le_sum_cond_variance {S : Type*} [MeasurableSpace S] :
    ∀ {N : ℕ} (μ : Fin N → Measure S) [∀ i, IsProbabilityMeasure (μ i)]
      {F : (Fin N → S) → ℝ} {M : ℝ},
      Measurable F → (∀ ω, |F ω| ≤ M) →
      variance (Measure.pi μ) F ≤
        ∑ i : Fin N, ∫ ω, variance (μ i) (fun s => F (Function.update ω i s)) ∂(Measure.pi μ)
  | 0, μ, _, F, M, _, _ => by
    -- On `Fin 0 → S`, every two configurations are equal, so `F` is constant and `Var = 0`.
    have hconst : ∀ ω ω' : Fin 0 → S, F ω = F ω' := fun ω ω' => by
      congr 1; funext i; exact Fin.elim0 i
    have h0 : variance (Measure.pi μ) F = 0 := by
      unfold variance
      have hmean : ∀ ω : Fin 0 → S, ∫ ω', F ω' ∂(Measure.pi μ) = F ω := fun ω => by
        have hfun : F = fun _ => F ω := funext fun ω' => hconst ω' ω
        conv_lhs => rw [hfun]
        simp
      have hzero : (fun ω : Fin 0 → S => (F ω - ∫ ω', F ω' ∂(Measure.pi μ)) ^ 2) = fun _ => 0 := by
        funext ω; rw [hmean ω, sub_self, zero_pow (by norm_num)]
      rw [hzero, integral_zero]
    simp [h0]
  | N + 1, μ, hprob, F, M, hF_meas, hF_bdd => by
    let e : (Fin (N + 1) → S) ≃ᵐ S × (Fin N → S) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => S) 0
    have he : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi (fun i => μ i.succ))) :=
      measurePreserving_piFinSuccAbove μ 0
    let G : S × (Fin N → S) → ℝ := F ∘ e.symm
    have hG_meas : Measurable G := hF_meas.comp e.symm.measurable
    have hG_bdd : ∀ p, |G p| ≤ M := fun p => hF_bdd (e.symm p)
    have hvar_eq : variance (Measure.pi μ) F =
        variance ((μ 0).prod (Measure.pi (fun i => μ i.succ))) G := by
      have hcomp : G ∘ e = F := by
        funext ω; simp [G]
      rw [← hcomp]
      exact variance_comp_measurePreserving he G
    rw [hvar_eq]
    have h2 := prod_variance_le_sum_cond_variance (μ 0) (Measure.pi (fun i => μ i.succ))
      hG_meas hG_bdd
    -- Term 1: `∫ s, Var_{pi (μ ∘ succ)}(ω' ↦ G (s, ω')) ∂(μ 0)`
    -- Apply inductive hypothesis to each slice `ω' ↦ G (s, ω')`.
    have hIH : ∀ s : S,
        variance (Measure.pi (fun i => μ i.succ)) (fun ω' => G (s, ω')) ≤
          ∑ i : Fin N, ∫ ω',
            variance (μ i.succ) (fun t => G (s, Function.update ω' i t))
              ∂(Measure.pi (fun i => μ i.succ)) := by
      intro s
      have hs_meas : Measurable (fun ω' => G (s, ω')) :=
        hG_meas.comp (measurable_const.prodMk measurable_id)
      exact pi_variance_le_sum_cond_variance (fun i => μ i.succ) hs_meas
        (fun ω' => hG_bdd (s, ω'))
    -- Integrability of slice variance and each summand over `μ 0`.
    have hvar_tail_meas : Measurable
        (fun s : S => variance (Measure.pi (fun i => μ i.succ)) (fun ω' => G (s, ω'))) := by
      let E2 : S → ℝ := fun s => ∫ ω', G (s, ω') ∂(Measure.pi (fun i => μ i.succ))
      have hE2_meas : Measurable E2 :=
        measurable_integral_prod_right (Measure.pi (fun i => μ i.succ)) hG_meas
      exact measurable_integral_prod_right (Measure.pi (fun i => μ i.succ))
        ((hG_meas.sub (hE2_meas.comp measurable_fst)).pow_const 2)
    have hvar_tail_bdd : ∀ s : S,
        |variance (Measure.pi (fun i => μ i.succ)) (fun ω' => G (s, ω'))| ≤ (2 * M) ^ 2 := fun s =>
      variance_abs_le_two_mul_sq (Measure.pi (fun i : Fin N => μ i.succ))
        (hG_meas.comp (measurable_const.prodMk measurable_id)) (fun ω' => hG_bdd (s, ω'))
    have hvar_tail_int : Integrable
        (fun s : S => variance (Measure.pi (fun i => μ i.succ)) (fun ω' => G (s, ω'))) (μ 0) :=
      integrable_of_bounded_measurable (μ 0) hvar_tail_meas hvar_tail_bdd
    -- For each `i : Fin N`, the inner conditional variance `p ↦ Var_{μ i.succ}(t ↦ G (p.1, update p.2 i t))`
    -- is measurable and bounded by `(2 * M)^2`.
    have hupd_meas : ∀ (i : Fin N),
        Measurable (fun q : (S × (Fin N → S)) × S => G (q.1.1, Function.update q.1.2 i q.2)) := by
      intro i
      have hcoord : Measurable (fun q : (S × (Fin N → S)) × S =>
          (q.1.1, Function.update q.1.2 i q.2)) := by
        refine (measurable_fst.comp measurable_fst).prodMk ?_
        rw [measurable_pi_iff]
        intro j
        by_cases hji : j = i
        · subst hji
          simpa [Function.update] using measurable_snd
        · have hfun : (fun q : (S × (Fin N → S)) × S => Function.update q.1.2 i q.2 j) =
              (fun f : Fin N → S => f j) ∘ Prod.snd ∘ Prod.fst := by
            funext q; simp [Function.update, hji]
          rw [hfun]
          exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
      exact hG_meas.comp hcoord
    have hterm_meas : ∀ (i : Fin N),
        Measurable (fun p : S × (Fin N → S) =>
          variance (μ i.succ) (fun t => G (p.1, Function.update p.2 i t))) := by
      intro i
      let E_i : S × (Fin N → S) → ℝ := fun p => ∫ t, G (p.1, Function.update p.2 i t) ∂(μ i.succ)
      have hEi_meas : Measurable E_i := measurable_integral_prod_right (μ i.succ) (hupd_meas i)
      exact measurable_integral_prod_right (μ i.succ)
        (((hupd_meas i).sub (hEi_meas.comp measurable_fst)).pow_const 2)
    have hterm_bdd : ∀ (i : Fin N) (p : S × (Fin N → S)),
        |variance (μ i.succ) (fun t => G (p.1, Function.update p.2 i t))| ≤ (2 * M) ^ 2 :=
      fun i p => variance_abs_le_two_mul_sq (μ i.succ)
        ((hupd_meas i).comp (measurable_const.prodMk measurable_id)) (fun _ => hG_bdd _)
    have hterm_int_prod : ∀ i : Fin N,
        Integrable (fun p : S × (Fin N → S) =>
          variance (μ i.succ) (fun t => G (p.1, Function.update p.2 i t)))
          ((μ 0).prod (Measure.pi (fun j => μ j.succ))) := fun i =>
      integrable_of_bounded_measurable _ (hterm_meas i) (hterm_bdd i)
    have hterm_int_outer : ∀ i : Fin N,
        Integrable (fun s : S => ∫ ω',
          variance (μ i.succ) (fun t => G (s, Function.update ω' i t))
            ∂(Measure.pi (fun j => μ j.succ))) (μ 0) := fun i =>
      (hterm_int_prod i).integral_prod_left
    -- Integrate `hIH` over `μ 0` and swap sum and integral.
    have htail_bound :
        ∫ s, variance (Measure.pi (fun i => μ i.succ)) (fun ω' => G (s, ω')) ∂(μ 0) ≤
          ∑ i : Fin N, ∫ ω, variance (μ i.succ) (fun t => F (Function.update ω i.succ t))
            ∂(Measure.pi μ) := by
      calc
        ∫ s, variance (Measure.pi (fun i => μ i.succ)) (fun ω' => G (s, ω')) ∂(μ 0)
            ≤ ∫ s, (∑ i : Fin N, ∫ ω',
                variance (μ i.succ) (fun t => G (s, Function.update ω' i t))
                  ∂(Measure.pi (fun j => μ j.succ))) ∂(μ 0) :=
          integral_mono hvar_tail_int (integrable_finsetSum _ fun i _ => hterm_int_outer i) hIH
        _ = ∑ i : Fin N, ∫ s, ∫ ω',
              variance (μ i.succ) (fun t => G (s, Function.update ω' i t))
                ∂(Measure.pi (fun j => μ j.succ)) ∂(μ 0) :=
          integral_finsetSum _ fun i _ => hterm_int_outer i
        _ = ∑ i : Fin N, ∫ p,
              variance (μ i.succ) (fun t => G (p.1, Function.update p.2 i t))
                ∂((μ 0).prod (Measure.pi (fun j => μ j.succ))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (integral_prod _ (hterm_int_prod i)).symm
        _ = ∑ i : Fin N, ∫ ω,
              variance (μ i.succ) (fun t => F (Function.update ω i.succ t)) ∂(Measure.pi μ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← he.integral_comp' (g := fun p : S × (Fin N → S) =>
            variance (μ i.succ) (fun t => G (p.1, Function.update p.2 i t)))]
          congr 1; funext ω
          congr 1; funext t
          simp only [G, Function.comp]
          congr 1
          -- Show `e.symm ((e ω).1, Function.update (e ω).2 i t) = Function.update ω i.succ t`.
          funext j
          refine Fin.cases ?_ ?_ j
          · simp [e, MeasurableEquiv.piFinSuccAbove, Function.update, (Fin.succ_ne_zero i).symm]
          · intro k
            by_cases hki : k = i
            · subst hki
              simp [e, MeasurableEquiv.piFinSuccAbove, Function.update]
            · simp [e, MeasurableEquiv.piFinSuccAbove, Function.update, hki, Fin.succ_inj,
                Fin.tail]
    -- Term 2: `∫ ω', Var_{μ 0}(s ↦ G (s, ω')) ∂(pi (μ ∘ succ)) = ∫ ω, Var_{μ 0}(s ↦ F (update ω 0 s)) ∂(pi μ)`.
    have hhead_eq :
        ∫ ω', variance (μ 0) (fun s => G (s, ω')) ∂(Measure.pi (fun i => μ i.succ)) =
          ∫ ω, variance (μ 0) (fun s => F (Function.update ω 0 s)) ∂(Measure.pi μ) := by
      have hvar0_meas : Measurable (fun p : S × (Fin N → S) =>
          variance (μ 0) (fun s => G (s, p.2))) := by
        let E0 : (Fin N → S) → ℝ := fun ω' => ∫ s, G (s, ω') ∂(μ 0)
        have hE0_meas : Measurable E0 := measurable_integral_prod_left (μ 0) hG_meas
        have h1 : Measurable (fun ω' : Fin N → S => variance (μ 0) (fun s => G (s, ω'))) :=
          measurable_integral_prod_left (μ 0)
            ((hG_meas.sub (hE0_meas.comp measurable_snd)).pow_const 2)
        exact h1.comp measurable_snd
      have hvar0_bdd : ∀ p : S × (Fin N → S),
          |variance (μ 0) (fun s => G (s, p.2))| ≤ (2 * M) ^ 2 := fun p =>
        variance_abs_le_two_mul_sq (μ 0) (hG_meas.comp (measurable_id.prodMk measurable_const))
          (fun _ => hG_bdd _)
      have hvar0_int : Integrable (fun p : S × (Fin N → S) =>
          variance (μ 0) (fun s => G (s, p.2)))
          ((μ 0).prod (Measure.pi (fun i => μ i.succ))) :=
        integrable_of_bounded_measurable _ hvar0_meas hvar0_bdd
      have hconst_prod :
          ∫ ω', variance (μ 0) (fun s => G (s, ω')) ∂(Measure.pi (fun i => μ i.succ)) =
            ∫ p, variance (μ 0) (fun s => G (s, p.2))
              ∂((μ 0).prod (Measure.pi (fun i => μ i.succ))) := by
        rw [integral_prod _ hvar0_int]
        simp
      rw [hconst_prod, ← he.integral_comp' (g := fun p : S × (Fin N → S) =>
        variance (μ 0) (fun s => G (s, p.2)))]
      congr 1; funext ω
      congr 1; funext s
      simp only [G, Function.comp]
      congr 1
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [e, MeasurableEquiv.piFinSuccAbove, Function.update]
      · intro k
        simp [e, MeasurableEquiv.piFinSuccAbove, Function.update, Fin.tail]
    rw [Fin.sum_univ_succ]
    linarith

/-- **Volume-Independent `N`-Factor Product-Space Poincaré Tensorization:**
    If every single-site measure `μ i` (`i : Fin N`) satisfies a Poincaré
    inequality with constant `C₀ ≥ 0`, then the `N`-link product measure
    `Measure.pi μ` satisfies the exact same Poincaré inequality with the
    **exact same volume-independent constant `C₀`**. -/
theorem pi_poincare_tensorize {S : Type*} [MeasurableSpace S]
    {N : ℕ} (μ : Fin N → Measure S) [∀ i, IsProbabilityMeasure (μ i)]
    {F : (Fin N → S) → ℝ} {M C₀ : ℝ}
    {Dir : Fin N → (S → ℝ) → ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∀ ω, |F ω| ≤ M)
    (hC₀ : 0 ≤ C₀)
    (hDir_int : ∀ i : Fin N,
      Integrable (fun ω => Dir i (fun s => F (Function.update ω i s))) (Measure.pi μ))
    (hP : ∀ (i : Fin N) (ω : Fin N → S),
      variance (μ i) (fun s => F (Function.update ω i s)) ≤
        C₀ * Dir i (fun s => F (Function.update ω i s))) :
    variance (Measure.pi μ) F ≤
      C₀ * ∑ i : Fin N, ∫ ω, Dir i (fun s => F (Function.update ω i s)) ∂(Measure.pi μ) := by
  have hsub := pi_variance_le_sum_cond_variance μ hF_meas hF_bdd
  have hsum_le :
      ∑ i : Fin N, ∫ ω, variance (μ i) (fun s => F (Function.update ω i s)) ∂(Measure.pi μ) ≤
        ∑ i : Fin N, C₀ * ∫ ω, Dir i (fun s => F (Function.update ω i s)) ∂(Measure.pi μ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hupd_meas : Measurable (fun q : (Fin N → S) × S => F (Function.update q.1 i q.2)) := by
      have hcoord : Measurable (fun q : (Fin N → S) × S => Function.update q.1 i q.2) := by
        rw [measurable_pi_iff]
        intro j
        by_cases hji : j = i
        · subst hji; simpa [Function.update] using measurable_snd
        · have hfun : (fun q : (Fin N → S) × S => Function.update q.1 i q.2 j) =
              (fun f : Fin N → S => f j) ∘ Prod.fst := by
            funext q; simp [Function.update, hji]
          rw [hfun]
          exact (measurable_pi_apply j).comp measurable_fst
      exact hF_meas.comp hcoord
    have hvar_meas : Measurable (fun ω : Fin N → S =>
        variance (μ i) (fun s => F (Function.update ω i s))) := by
      let Ei : (Fin N → S) → ℝ := fun ω => ∫ s, F (Function.update ω i s) ∂(μ i)
      have hEi_meas : Measurable Ei := measurable_integral_prod_right (μ i) hupd_meas
      exact measurable_integral_prod_right (μ i)
        ((hupd_meas.sub (hEi_meas.comp measurable_fst)).pow_const 2)
    have hvar_bdd : ∀ ω, |variance (μ i) (fun s => F (Function.update ω i s))| ≤ (2 * M) ^ 2 :=
      fun ω => variance_abs_le_two_mul_sq (μ i)
        (hupd_meas.comp (measurable_const.prodMk measurable_id)) (fun _ => hF_bdd _)
    have hvar_int : Integrable (fun ω =>
        variance (μ i) (fun s => F (Function.update ω i s))) (Measure.pi μ) :=
      integrable_of_bounded_measurable (Measure.pi μ) hvar_meas hvar_bdd
    rw [← integral_const_mul]
    exact integral_mono hvar_int ((hDir_int i).const_mul C₀) (hP i)
  have _ := hC₀
  rw [Finset.mul_sum]
  exact hsub.trans hsum_le

end EfronSteinTensorization

end MathIR.YM.WilsonOptimalCouplingAndTensorization

-- ============================================================================
-- Axiom Audit
-- ============================================================================
#print axioms MathIR.YM.WilsonOptimalCouplingAndTensorization.one_sub_overlap_eq_tv
#print axioms MathIR.YM.WilsonOptimalCouplingAndTensorization.maximalCoupling_fst
#print axioms MathIR.YM.WilsonOptimalCouplingAndTensorization.maximalCoupling_snd
#print axioms MathIR.YM.WilsonOptimalCouplingAndTensorization.maximalCoupling_isProbabilityMeasure
#print axioms MathIR.YM.WilsonOptimalCouplingAndTensorization.maximalCoupling_disagreement_eq_tv
#print axioms MathIR.YM.WilsonOptimalCouplingAndTensorization.wilson_4d_single_link_maximal_coupling
#print axioms MathIR.YM.WilsonOptimalCouplingAndTensorization.prod_law_of_total_variance
#print axioms MathIR.YM.WilsonOptimalCouplingAndTensorization.variance_expect_le_expect_variance
#print axioms MathIR.YM.WilsonOptimalCouplingAndTensorization.prod_variance_le_sum_cond_variance
#print axioms MathIR.YM.WilsonOptimalCouplingAndTensorization.prod_poincare_tensorize
#print axioms MathIR.YM.WilsonOptimalCouplingAndTensorization.pi_variance_le_sum_cond_variance
#print axioms MathIR.YM.WilsonOptimalCouplingAndTensorization.pi_poincare_tensorize
