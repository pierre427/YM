/-
  MathIR/YM/SU2SmallFieldHaarVolumeBridge.lean
  --------------------------------------------
  Explicit `δ^(3/2)` `SU(2)` Identity-Cap Haar Volume Lower Bound, 4-Link Plaquette
  Triangle Inequality on `S³`, Optimized Weak-Coupling `β^(-3/2)` Per-Link Laplace
  Scaling of `smallFieldZ`, and Closed-Form Non-Perturbative Peierls Large-Field
  Suppression on the Physical 4D `SU(2)` Wilson Measure (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorryAx`, zero warnings, standard axioms only).

  Addresses Priorities A, B, and D of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`
  (Categories C & D): discharges the per-plaquette / per-link small-field Haar volume
  lower-bound gap identified in `SU2WilsonFreeEnergyAndLargeFieldBridge.lean` by
  deriving explicit, closed-form, volume-scaling lower bounds on the `SU(2)` small-field
  ball volume and partition function directly from `HasWeylSemicircleLaw` and `S³`
  quaternion geometry.

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Exact `δ^(3/2)` Lower Bound on the `SU(2)` Identity-Cap Haar Volume:**
     - `su2Cap δ := { u : SU2 | 1 - halfTr u ≤ δ }`, proved Borel measurable.
     - `semicircle_cap_integral_ge`: for `0 < δ ≤ 1`,
       `(1 / (Real.pi * Real.sqrt 2)) * (δ * Real.sqrt δ) ≤ (2 / Real.pi) * ∫ x in (1 - δ)..1, √(1 - x²)`.
     - Continuous piecewise-linear ramp `capRamp δ x := max 0 (min 1 ((x - (1 - δ)) / (δ / 2)))`,
       bounded pointwise by `(su2Cap δ).indicator 1 ∘ halfTr` so `HasWeylSemicircleLaw` applies
       without requiring indicator-function regularity.
     - `su2Cap_measure_ge`: for any probability measure `μH : Measure SU2` satisfying
       `HasWeylSemicircleLaw μH` and any `0 < δ ≤ 1`,
       `(1 / (4 * Real.pi)) * (δ * Real.sqrt δ) ≤ (μH (su2Cap δ)).toReal`.
  2. **Exact 4-Link Plaquette Triangle Inequality on `S³`:**
     - `su2_norm_sub_one_sq`: `‖u.val - 1‖ ^ 2 = 2 * (1 - halfTr u)`.
     - `su2_norm_mul_sub_one_le`: `‖(u * v).val - 1‖ ≤ ‖u.val - 1‖ + ‖v.val - 1‖`.
     - `su2_norm_inv_sub_one`: `‖(u⁻¹).val - 1‖ = ‖u.val - 1‖`.
     - `plaqHolonomy_defect_le_sixteen_mul`: for `0 ≤ r`, if `∀ e, 1 - halfTr (U e) ≤ r`,
       then `∀ p, 1 - halfTr (plaqHolonomy L U p) ≤ 16 * r`.
     - `pi_su2Cap_subset_wilsonDefect_ball`: for `0 ≤ δ`,
       `Set.pi Set.univ (fun _ : Fin L.E => su2Cap (δ / 16)) ⊆ {U | wilsonDefect L U ≤ L.P * δ}`.
  3. **Explicit Volume-Scaling Lower Bound on `smallFieldZ` & `β^(-3/2)` Per-Link Scaling:**
     - `wilsonDefect_ball_prodHaar_ge`: for `0 < δ ≤ 16`,
       `((1 / (256 * Real.pi)) * (δ * Real.sqrt δ)) ^ L.E ≤ (prodHaarMeasure L.E μH {U | wilsonDefect L U ≤ L.P * δ}).toReal`.
     - `smallFieldZ_explicit_lower_bound`: for `0 ≤ β` and `0 < δ ≤ 16`,
       `Real.exp (-β * L.P * δ) * ((1 / (256 * Real.pi)) * (δ * Real.sqrt δ)) ^ L.E ≤ smallFieldZ β L (prodHaarMeasure L.E μH)`.
     - `smallFieldZ_weak_coupling_laplace_scaling`: setting `δ = 1 / β` for `1 ≤ β` yields
       the explicit non-perturbative `β^(-3/2)` per-link Laplace scaling bound
       `Real.exp (-L.P) * (1 / (256 * Real.pi * β * Real.sqrt β)) ^ L.E ≤ smallFieldZ β L (prodHaarMeasure L.E μH)`.
     - `wilsonZ_weak_coupling_lower_bound`: corresponding explicit lower bound on `wilsonZ β L`.
  4. **Closed-Form Quantitative Peierls Large-Field Suppression on `wilsonMeasure β L`:**
     - `wilson_large_field_explicit_peierls`: for `0 ≤ β`, `0 < δ ≤ 16`, and any `E₀ : ℝ`,
       `(wilsonMeasure β L (prodHaarMeasure L.E μH) {U | E₀ ≤ wilsonDefect L U}).toReal ≤ Real.exp (-β * (E₀ - L.P * δ)) / ((1 / (256 * Real.pi)) * (δ * Real.sqrt δ)) ^ L.E`.
     - `wilson_large_field_weak_coupling_peierls`: for `1 ≤ β` and any `E₀ : ℝ`,
       `(wilsonMeasure β L (prodHaarMeasure L.E μH) {U | E₀ ≤ wilsonDefect L U}).toReal ≤ Real.exp (-β * E₀ + L.P) * (256 * Real.pi * β * Real.sqrt β) ^ L.E`.
     - Unconditional instantiations on `s3HypersphericalMeasure` via `hasWeylSemicircleLaw_s3HypersphericalMeasure`.

  `what_it_does_not_establish`:
  - Does NOT equate `s3HypersphericalMeasure` with `canonicalHaarSU2` (`HasWeylSemicircleLaw canonicalHaarSU2`
    is left as an explicit hypothesis `hLaw : HasWeylSemicircleLaw μH`, unconditionally discharged
    for `s3HypersphericalMeasure`); discharging it for `canonicalHaarSU2` requires the 3D
    change-of-variables Jacobian on `SU2PhysicalWilson.SU2`.
  - Does NOT perform maximal-tree / axial gauge fixing to reduce the exponent `L.E` to the
    number of independent gauge-invariant degrees of freedom `L.E - (L.V - 1)` or optimize the
    numerical prefactor `1 / (256 * π)` to the exact 3D Gaussian determinant `(2π/β)^(3/2)`.
  - Does NOT localize the large-field suppression to a single plaquette or localized polymer
    (which requires chessboard reflection-positivity estimates or cluster expansion); the bound
    here controls the global defect event `{U | E₀ ≤ wilsonDefect L U}` with `E₀` scaling
    proportionally to `L.P` / `L.E` at large `β`.
  - Does NOT establish the infinite-volume (thermodynamic) limit, continuum limit, or mass gap
    of 4D `SU(2)` Yang–Mills theory (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2WilsonFreeEnergyAndLargeFieldBridge
import MathIR.YM.SU2GaugeCovariantRGBlocking

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set Filter
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2WilsonFreeEnergy
open MathIR.YM.SU2GaugeCovariantRG

namespace MathIR.YM.SU2SmallFieldHaarVolume

noncomputable section

-- ============================================================================
-- Section 1: Exact `δ^(3/2)` Lower Bound on the `SU(2)` Identity-Cap Volume
-- ============================================================================

/-- Identity cap on `SU(2)`: `su2Cap δ = { u : SU2 | 1 - halfTr u ≤ δ }`. -/
def su2Cap (δ : ℝ) : Set SU2 :=
  { u : SU2 | 1 - halfTr u ≤ δ }

lemma measurableSet_su2Cap (δ : ℝ) : MeasurableSet (su2Cap δ) :=
  (isClosed_Iic.preimage (continuous_const.sub continuous_halfTr)).measurableSet

/-- **Direct Semicircle Cap Integral Lower Bound (`δ^(3/2)` Scaling):**
    For `0 < δ ≤ 1`,
    `(1 / (π √2)) * (δ √δ) ≤ (2 / π) * ∫ x in (1 - δ)..1, √(1 - x²)`. -/
theorem semicircle_cap_integral_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (1 / (Real.pi * Real.sqrt 2)) * (δ * Real.sqrt δ) ≤
      (2 / Real.pi) * ∫ x in (1 - δ : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
  have hcont : Continuous (fun x : ℝ => Real.sqrt (1 - x ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (1 - δ) (1 - δ / 2))
    (hcont.intervalIntegrable (μ := volume) (1 - δ / 2) 1)
  have htail_nn : 0 ≤ ∫ x in (1 - δ / 2 : ℝ)..1, Real.sqrt (1 - x ^ 2) :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => Real.sqrt_nonneg _
  have hmain :
      (δ / 2) * Real.sqrt (δ / 2) ≤
        ∫ x in (1 - δ : ℝ)..(1 - δ / 2), Real.sqrt (1 - x ^ 2) := by
    have hconst :
        ∫ _x in (1 - δ : ℝ)..(1 - δ / 2), Real.sqrt (δ / 2) =
          (δ / 2) * Real.sqrt (δ / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_const (hcont.intervalIntegrable _ _) fun x hx => ?_
    have h1mx : δ / 2 ≤ 1 - x := by linarith [hx.2]
    have h1px : 1 ≤ 1 + x := by linarith [hx.1]
    have hprod : δ / 2 ≤ 1 - x ^ 2 := by
      have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
      rw [hfac]
      nlinarith
    exact Real.sqrt_le_sqrt hprod
  have hcomb :
      (δ / 2) * Real.sqrt (δ / 2) ≤
        ∫ x in (1 - δ : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hmul :
      (2 / Real.pi) * ((δ / 2) * Real.sqrt (δ / 2)) ≤
        (2 / Real.pi) * ∫ x in (1 - δ : ℝ)..1, Real.sqrt (1 - x ^ 2) :=
    mul_le_mul_of_nonneg_left hcomb (by positivity)
  have hEq :
      (2 / Real.pi) * ((δ / 2) * Real.sqrt (δ / 2)) =
        (1 / (Real.pi * Real.sqrt 2)) * (δ * Real.sqrt δ) := by
    rw [Real.sqrt_div hδ0.le]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hpi_ne, hsq2_ne]
  rwa [hEq] at hmul

/-- Continuous piecewise-linear bump/ramp function `0 ≤ capRamp δ x ≤ 1`,
    vanishing for `x ≤ 1 - δ` and equal to `1` for `x ≥ 1 - δ / 2`. -/
def capRamp (δ x : ℝ) : ℝ :=
  max 0 (min 1 ((x - (1 - δ)) / (δ / 2)))

lemma continuous_capRamp (δ : ℝ) : Continuous (capRamp δ) := by
  unfold capRamp
  exact continuous_const.max
    (continuous_const.min ((continuous_id.sub continuous_const).div_const (δ / 2)))

lemma capRamp_nonneg (δ x : ℝ) : 0 ≤ capRamp δ x :=
  le_max_left _ _

lemma capRamp_le_one (δ x : ℝ) : capRamp δ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma capRamp_eq_zero_of_le {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ 1 - δ) :
    capRamp δ x = 0 := by
  unfold capRamp
  have hdiv : (x - (1 - δ)) / (δ / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hmin : min 1 ((x - (1 - δ)) / (δ / 2)) ≤ 0 := le_trans (min_le_right _ _) hdiv
  exact max_eq_left hmin

lemma capRamp_eq_one_of_ge {δ x : ℝ} (hδ : 0 < δ) (hx : 1 - δ / 2 ≤ x) :
    capRamp δ x = 1 := by
  unfold capRamp
  have hdiv : 1 ≤ (x - (1 - δ)) / (δ / 2) := by
    rw [le_div_iff₀ (by positivity : 0 < δ / 2)]
    linarith
  rw [min_eq_left hdiv]
  exact max_eq_right zero_le_one

lemma capRamp_le_indicator_su2Cap {δ : ℝ} (hδ : 0 < δ) (u : SU2) :
    capRamp δ (halfTr u) ≤ (su2Cap δ).indicator (fun _ => (1 : ℝ)) u := by
  by_cases hu : u ∈ su2Cap δ
  · rw [Set.indicator_of_mem hu]
    exact capRamp_le_one δ (halfTr u)
  · rw [Set.indicator_of_notMem hu]
    have hlt : δ < 1 - halfTr u := not_le.mp hu
    rw [capRamp_eq_zero_of_le hδ (by linarith)]

/-- **Exact `δ^(3/2)` Lower Bound on the `SU(2)` Identity-Cap Haar Volume:**
    For any probability measure `μH : Measure SU2` satisfying `HasWeylSemicircleLaw μH`
    and any `0 < δ ≤ 1`,
    `(1 / (4 * π)) * (δ * √δ) ≤ (μH (su2Cap δ)).toReal`. -/
theorem su2Cap_measure_ge (μH : Measure SU2) [IsProbabilityMeasure μH]
    (hLaw : HasWeylSemicircleLaw μH) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (1 / (4 * Real.pi)) * (δ * Real.sqrt δ) ≤ (μH (su2Cap δ)).toReal := by
  have hint_ramp : Integrable (fun u : SU2 => capRamp δ (halfTr u)) μH := by
    refine Integrable.of_bound ((continuous_capRamp δ).comp continuous_halfTr).aestronglyMeasurable 1
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (capRamp_nonneg δ (halfTr u))]
    exact capRamp_le_one δ (halfTr u)
  have hint_ind : Integrable ((su2Cap δ).indicator (fun _ => (1 : ℝ))) μH :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_su2Cap δ)
  have hle_meas :
      ∫ u, capRamp δ (halfTr u) ∂μH ≤ (μH (su2Cap δ)).toReal := by
    have hmono := integral_mono hint_ramp hint_ind (capRamp_le_indicator_su2Cap hδ0)
    have hind_eval :
        ∫ u, (su2Cap δ).indicator (fun _ => (1 : ℝ)) u ∂μH = (μH (su2Cap δ)).toReal := by
      rw [integral_indicator_const _ (measurableSet_su2Cap δ), smul_eq_mul, mul_one, Measure.real_def]
    rwa [hind_eval] at hmono
  rw [hLaw (capRamp δ) (continuous_capRamp δ)] at hle_meas
  set f : ℝ → ℝ := fun x => capRamp δ x * Real.sqrt (1 - x ^ 2)
  have hf_cont : Continuous f :=
    (continuous_capRamp δ).mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x =>
    mul_nonneg (capRamp_nonneg δ x) (Real.sqrt_nonneg _)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) (-1) (1 - δ / 2))
    (hf_cont.intervalIntegrable (μ := volume) (1 - δ / 2) 1)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) (1 - δ / 2) (1 - δ / 4))
    (hf_cont.intervalIntegrable (μ := volume) (1 - δ / 4) 1)
  have hleft_nn : 0 ≤ ∫ x in (-1 : ℝ)..(1 - δ / 2), f x :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => hf_nn x
  have hright_nn : 0 ≤ ∫ x in (1 - δ / 4 : ℝ)..1, f x :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => hf_nn x
  have hmid :
      (δ * Real.sqrt δ) / 8 ≤ ∫ x in (1 - δ / 2 : ℝ)..(1 - δ / 4), f x := by
    have hconst :
        ∫ _x in (1 - δ / 2 : ℝ)..(1 - δ / 4), (Real.sqrt δ / 2) =
          (δ * Real.sqrt δ) / 8 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_const (hf_cont.intervalIntegrable _ _) fun x hx => ?_
    have hramp : capRamp δ x = 1 := capRamp_eq_one_of_ge hδ0 hx.1
    have h1mx : δ / 4 ≤ 1 - x := by linarith [hx.2]
    have h1px : 1 ≤ 1 + x := by linarith [hx.1]
    have hprod : δ / 4 ≤ 1 - x ^ 2 := by
      have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
      rw [hfac]
      nlinarith
    have hsq_eq : Real.sqrt δ / 2 = Real.sqrt (δ / 4) := by
      rw [Real.sqrt_div hδ0.le]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h4]
    dsimp only [f]
    rw [hramp, one_mul, hsq_eq]
    exact Real.sqrt_le_sqrt hprod
  have hint_ge : (δ * Real.sqrt δ) / 8 ≤ ∫ x in (-1 : ℝ)..1, f x := by
    linarith
  have hscaled :
      (2 / Real.pi) * ((δ * Real.sqrt δ) / 8) ≤
        (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, f x :=
    mul_le_mul_of_nonneg_left hint_ge (by positivity)
  have hEq :
      (2 / Real.pi) * ((δ * Real.sqrt δ) / 8) =
        (1 / (4 * Real.pi)) * (δ * Real.sqrt δ) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi_ne]
    ring
  exact le_trans (by rwa [hEq] at hscaled) hle_meas

-- ============================================================================
-- Section 2: Exact 4-Link Plaquette Triangle Inequality on `S³`
-- ============================================================================

/-- Exact chord-length identity at the identity element `1 ∈ SU(2)`:
    `‖u.val - 1‖ ^ 2 = 2 * (1 - halfTr u)`. -/
lemma su2_norm_sub_one_sq (u : SU2) :
    ‖u.val - 1‖ ^ 2 = 2 * (1 - halfTr u) := by
  rw [quaternion_norm_eq_sqrt_normSq, Real.sq_sqrt (Quaternion.normSq_nonneg)]
  simpa using su2_sub_normSq_eq u 1

/-- Exact chord-length formula `‖u.val - 1‖ = √(2 * (1 - halfTr u))`. -/
lemma su2_norm_sub_one_eq (u : SU2) :
    ‖u.val - 1‖ = Real.sqrt (2 * (1 - halfTr u)) := by
  rw [← su2_norm_sub_one_sq u, Real.sqrt_sq (norm_nonneg _)]

/-- Exact inversion invariance of the chord distance to `1 ∈ SU(2)`:
    `‖(u⁻¹).val - 1‖ = ‖u.val - 1‖`. -/
lemma su2_norm_inv_sub_one (u : SU2) :
    ‖(u⁻¹).val - 1‖ = ‖u.val - 1‖ := by
  rw [su2_norm_sub_one_eq, su2_norm_sub_one_eq, halfTr_inv]

/-- Left multiplication by a unit quaternion `u ∈ SU(2)` is an isometry on `Quaternion ℝ`. -/
lemma su2_norm_mul_left (u : SU2) (q : Quaternion ℝ) :
    ‖u.val * q‖ = ‖q‖ := by
  rw [quaternion_norm_eq_sqrt_normSq, quaternion_norm_eq_sqrt_normSq, normSq_mul_unit_left]

/-- **Subadditivity (Triangle Inequality) of Chord Distance to `1 ∈ SU(2)`:**
    `‖(u * v).val - 1‖ ≤ ‖u.val - 1‖ + ‖v.val - 1‖`. -/
theorem su2_norm_mul_sub_one_le (u v : SU2) :
    ‖(u * v).val - 1‖ ≤ ‖u.val - 1‖ + ‖v.val - 1‖ := by
  have hdecomp : (u * v).val - 1 = u.val * (v.val - 1) + (u.val - 1) := by
    simp only [SU2.val_mul, mul_sub, mul_one, sub_add_sub_cancel]
  rw [hdecomp]
  calc
    ‖u.val * (v.val - 1) + (u.val - 1)‖
        ≤ ‖u.val * (v.val - 1)‖ + ‖u.val - 1‖ := norm_add_le _ _
    _ = ‖v.val - 1‖ + ‖u.val - 1‖ := by rw [su2_norm_mul_left]
    _ = ‖u.val - 1‖ + ‖v.val - 1‖ := add_comm _ _

/-- Chord distance of an oriented link equals the chord distance of the underlying link. -/
lemma orientedLink_norm_sub_one {E : ℕ} (U : GaugeConfig E) (e : Fin E) (s : Bool) :
    ‖(orientedLink U e s).val - 1‖ = ‖(U e).val - 1‖ := by
  cases s with
  | true => rfl
  | false => exact su2_norm_inv_sub_one (U e)

/-- **Exact 4-Link Plaquette Triangle Inequality on `S³`:**
    If `0 ≤ r` and every link satisfies `1 - halfTr (U e) ≤ r`, then every 4-link plaquette
    holonomy satisfies `1 - halfTr (plaqHolonomy L U p) ≤ 16 * r`. -/
theorem plaqHolonomy_defect_le_sixteen_mul (L : FiniteLattice) (U : GaugeConfig L.E)
    {r : ℝ} (hr : 0 ≤ r) (hU : ∀ e : Fin L.E, 1 - halfTr (U e) ≤ r) (p : Fin L.P) :
    1 - halfTr (plaqHolonomy L U p) ≤ 16 * r := by
  have hlink : ∀ (e : Fin L.E) (s : Bool),
      ‖(orientedLink U e s).val - 1‖ ≤ Real.sqrt (2 * r) := by
    intro e s
    rw [orientedLink_norm_sub_one, su2_norm_sub_one_eq]
    exact Real.sqrt_le_sqrt (by linarith [hU e])
  set a₀ := orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0)
  set a₁ := orientedLink U (L.plaqEdges p 1) (L.plaqSigns p 1)
  set a₂ := orientedLink U (L.plaqEdges p 2) (L.plaqSigns p 2)
  set a₃ := orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3)
  have htri :
      ‖(plaqHolonomy L U p).val - 1‖ ≤ 4 * Real.sqrt (2 * r) := by
    change ‖(a₀ * a₁ * a₂ * a₃).val - 1‖ ≤ 4 * Real.sqrt (2 * r)
    have h1 := su2_norm_mul_sub_one_le (a₀ * a₁ * a₂) a₃
    have h2 := su2_norm_mul_sub_one_le (a₀ * a₁) a₂
    have h3 := su2_norm_mul_sub_one_le a₀ a₁
    have hb0 := hlink (L.plaqEdges p 0) (L.plaqSigns p 0)
    have hb1 := hlink (L.plaqEdges p 1) (L.plaqSigns p 1)
    have hb2 := hlink (L.plaqEdges p 2) (L.plaqSigns p 2)
    have hb3 := hlink (L.plaqEdges p 3) (L.plaqSigns p 3)
    linarith
  have hsq :
      ‖(plaqHolonomy L U p).val - 1‖ ^ 2 ≤ (4 * Real.sqrt (2 * r)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  rw [su2_norm_sub_one_sq, mul_pow, Real.sq_sqrt (by linarith)] at hsq
  linarith

/-- **Product Identity-Cap Inclusion into the Wilson Defect Ball:**
    For `0 ≤ δ`, every gauge configuration with `1 - halfTr (U e) ≤ δ / 16` on every link `e`
    satisfies `wilsonDefect L U ≤ L.P * δ`. -/
theorem pi_su2Cap_subset_wilsonDefect_ball (L : FiniteLattice) {δ : ℝ} (hδ : 0 ≤ δ) :
    Set.pi Set.univ (fun _ : Fin L.E => su2Cap (δ / 16)) ⊆
      { U : GaugeConfig L.E | wilsonDefect L U ≤ (L.P : ℝ) * δ } := by
  intro U hU
  have hlinks : ∀ e : Fin L.E, 1 - halfTr (U e) ≤ δ / 16 :=
    fun e => hU e (Set.mem_univ e)
  change wilsonDefect L U ≤ (L.P : ℝ) * δ
  unfold wilsonDefect
  calc
    ∑ p : Fin L.P, (1 - halfTr (plaqHolonomy L U p))
        ≤ ∑ _p : Fin L.P, δ := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hp := plaqHolonomy_defect_le_sixteen_mul L U (by linarith) hlinks p
          linarith
    _ = (L.P : ℝ) * δ := by simp

-- ============================================================================
-- Section 3: Explicit Volume-Scaling Lower Bound on `smallFieldZ`
--            & Optimized Weak-Coupling `β^(-3/2)` Per-Link Scaling
-- ============================================================================

/-- **Explicit Volume-Scaling Lower Bound on the Product Haar Volume of the Small-Field Ball:**
    For any probability measure `μH : Measure SU2` satisfying `HasWeylSemicircleLaw μH`
    and any `0 < δ ≤ 16`,
    `((1 / (256 * π)) * (δ * √δ)) ^ L.E ≤ (prodHaarMeasure L.E μH {U | wilsonDefect L U ≤ L.P * δ}).toReal`. -/
theorem wilsonDefect_ball_prodHaar_ge (L : FiniteLattice)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (hLaw : HasWeylSemicircleLaw μH)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 16) :
    ((1 / (256 * Real.pi)) * (δ * Real.sqrt δ)) ^ L.E ≤
      (prodHaarMeasure L.E μH { U : GaugeConfig L.E | wilsonDefect L U ≤ (L.P : ℝ) * δ }).toReal := by
  have hsub := pi_su2Cap_subset_wilsonDefect_ball L hδ0.le
  have hmono :
      (prodHaarMeasure L.E μH (Set.pi Set.univ (fun _ : Fin L.E => su2Cap (δ / 16)))).toReal ≤
        (prodHaarMeasure L.E μH { U : GaugeConfig L.E | wilsonDefect L U ≤ (L.P : ℝ) * δ }).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hpi :
      (prodHaarMeasure L.E μH (Set.pi Set.univ (fun _ : Fin L.E => su2Cap (δ / 16)))).toReal =
        ((μH (su2Cap (δ / 16))).toReal) ^ L.E := by
    unfold prodHaarMeasure
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rw [hpi] at hmono
  have hcap := su2Cap_measure_ge μH hLaw (δ := δ / 16) (by linarith) (by linarith)
  have hconst_eq :
      (1 / (4 * Real.pi)) * ((δ / 16) * Real.sqrt (δ / 16)) =
        (1 / (256 * Real.pi)) * (δ * Real.sqrt δ) := by
    rw [Real.sqrt_div hδ0.le]
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    rw [h16]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi_ne]
    ring
  rw [hconst_eq] at hcap
  have hpow :
      ((1 / (256 * Real.pi)) * (δ * Real.sqrt δ)) ^ L.E ≤
        ((μH (su2Cap (δ / 16))).toReal) ^ L.E :=
    pow_le_pow_left₀ (by positivity) hcap L.E
  exact le_trans hpow hmono

/-- **Explicit Volume-Scaling Lower Bound on `smallFieldZ β L`:**
    For `0 ≤ β`, `0 < δ ≤ 16`, any finite lattice `L`, and any probability measure `μH`
    with `HasWeylSemicircleLaw μH`,
    `exp(-β * L.P * δ) * ((1 / (256 * π)) * (δ * √δ)) ^ L.E ≤ smallFieldZ β L (prodHaarMeasure L.E μH)`. -/
theorem smallFieldZ_explicit_lower_bound {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (hLaw : HasWeylSemicircleLaw μH)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 16) :
    Real.exp (-β * (L.P : ℝ) * δ) * ((1 / (256 * Real.pi)) * (δ * Real.sqrt δ)) ^ L.E ≤
      smallFieldZ β L (prodHaarMeasure L.E μH) := by
  have hball := smallFieldZ_ge_exp_mul_ball_vol hβ L (prodHaarMeasure L.E μH) ((L.P : ℝ) * δ)
  have hvol := wilsonDefect_ball_prodHaar_ge L μH hLaw hδ0 hδ16
  have hmul :
      Real.exp (-β * ((L.P : ℝ) * δ)) * ((1 / (256 * Real.pi)) * (δ * Real.sqrt δ)) ^ L.E ≤
        Real.exp (-β * ((L.P : ℝ) * δ)) *
          (prodHaarMeasure L.E μH { U | wilsonDefect L U ≤ (L.P : ℝ) * δ }).toReal :=
    mul_le_mul_of_nonneg_left hvol (Real.exp_pos _).le
  have hexp_eq : -β * ((L.P : ℝ) * δ) = -β * (L.P : ℝ) * δ := by ring
  rw [hexp_eq] at hmul hball
  exact le_trans hmul hball

/-- **Optimized Weak-Coupling `β^(-3/2)` Per-Link Laplace Scaling Bound on `smallFieldZ`:**
    Setting `δ := 1 / β` for `1 ≤ β` yields the explicit non-perturbative weak-coupling
    lower bound
    `exp(-L.P) * (1 / (256 * π * β * √β)) ^ L.E ≤ smallFieldZ β L (prodHaarMeasure L.E μH)`. -/
theorem smallFieldZ_weak_coupling_laplace_scaling {β : ℝ} (hβ : 1 ≤ β) (L : FiniteLattice)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (hLaw : HasWeylSemicircleLaw μH) :
    Real.exp (-(L.P : ℝ)) * (1 / (256 * Real.pi * β * Real.sqrt β)) ^ L.E ≤
      smallFieldZ β L (prodHaarMeasure L.E μH) := by
  have hβ0 : 0 < β := by linarith
  have hδ0 : 0 < 1 / β := by positivity
  have hδ1 : 1 / β ≤ 1 := (div_le_one hβ0).mpr hβ
  have hbound := smallFieldZ_explicit_lower_bound hβ0.le L μH hLaw hδ0 (by linarith : 1 / β ≤ 16)
  have hexp : -β * (L.P : ℝ) * (1 / β) = -(L.P : ℝ) := by
    have hβne : β ≠ 0 := hβ0.ne'
    field_simp [hβne]
  have hfac :
      (1 / (256 * Real.pi)) * ((1 / β) * Real.sqrt (1 / β)) =
        1 / (256 * Real.pi * β * Real.sqrt β) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hβ_ne : β ≠ 0 := hβ0.ne'
    have hsq_ne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ0).ne'
    field_simp [hpi_ne, hβ_ne, hsq_ne]
  rwa [hexp, hfac] at hbound

/-- **Explicit Weak-Coupling Lower Bound on the Physical Wilson Partition Function `wilsonZ`:**
    For `1 ≤ β`,
    `exp((β - 1) * L.P) * (1 / (256 * π * β * √β)) ^ L.E ≤ wilsonZ β L (prodHaarMeasure L.E μH)`. -/
theorem wilsonZ_weak_coupling_lower_bound {β : ℝ} (hβ : 1 ≤ β) (L : FiniteLattice)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (hLaw : HasWeylSemicircleLaw μH) :
    Real.exp ((β - 1) * (L.P : ℝ)) * (1 / (256 * Real.pi * β * Real.sqrt β)) ^ L.E ≤
      wilsonZ β L (prodHaarMeasure L.E μH) := by
  have hsf := smallFieldZ_weak_coupling_laplace_scaling hβ L μH hLaw
  rw [smallFieldZ_eq_exp_mul_wilsonZ] at hsf
  have hmul := mul_le_mul_of_nonneg_left hsf (Real.exp_pos (β * (L.P : ℝ))).le
  have hlhs :
      Real.exp (β * (L.P : ℝ)) *
          (Real.exp (-(L.P : ℝ)) * (1 / (256 * Real.pi * β * Real.sqrt β)) ^ L.E) =
        Real.exp ((β - 1) * (L.P : ℝ)) * (1 / (256 * Real.pi * β * Real.sqrt β)) ^ L.E := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hrhs :
      Real.exp (β * (L.P : ℝ)) *
          (Real.exp (-β * (L.P : ℝ)) * wilsonZ β L (prodHaarMeasure L.E μH)) =
        wilsonZ β L (prodHaarMeasure L.E μH) := by
    rw [← mul_assoc, ← Real.exp_add]
    have h0 : β * (L.P : ℝ) + -β * (L.P : ℝ) = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  rwa [hlhs, hrhs] at hmul

-- ============================================================================
-- Section 4: Closed-Form Non-Perturbative Peierls Large-Field Suppression
--            Directly on `wilsonMeasure β L`
-- ============================================================================

/-- **Explicit Closed-Form Peierls Large-Field Suppression Directly on `wilsonMeasure β L`:**
    For `0 ≤ β`, `0 < δ ≤ 16`, any `E₀ : ℝ`, and any probability measure `μH` satisfying
    `HasWeylSemicircleLaw μH`,
    `(wilsonMeasure β L (prodHaarMeasure L.E μH) {U | E₀ ≤ wilsonDefect L U}).toReal ≤
      exp(-β * (E₀ - L.P * δ)) / ((1 / (256 * π)) * (δ * √δ)) ^ L.E`. -/
theorem wilson_large_field_explicit_peierls {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (hLaw : HasWeylSemicircleLaw μH)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 16) (E₀ : ℝ) :
    (wilsonMeasure β L (prodHaarMeasure L.E μH) { U | E₀ ≤ wilsonDefect L U }).toReal ≤
      Real.exp (-β * (E₀ - (L.P : ℝ) * δ)) /
        ((1 / (256 * Real.pi)) * (δ * Real.sqrt δ)) ^ L.E := by
  have hvol := wilsonDefect_ball_prodHaar_ge L μH hLaw hδ0 hδ16
  have hlow_pos : 0 < ((1 / (256 * Real.pi)) * (δ * Real.sqrt δ)) ^ L.E := by positivity
  have hv_pos :
      0 < (prodHaarMeasure L.E μH { U | wilsonDefect L U ≤ (L.P : ℝ) * δ }).toReal :=
    lt_of_lt_of_le hlow_pos hvol
  have hsup := wilson_large_field_suppression_via_small_ball hβ L (prodHaarMeasure L.E μH)
    (ε := (L.P : ℝ) * δ) (E₀ := E₀) hv_pos
  have hdiv := div_le_div_of_nonneg_left
    (Real.exp_pos (-β * (E₀ - (L.P : ℝ) * δ))).le hlow_pos hvol
  exact le_trans hsup hdiv

/-- **Explicit Weak-Coupling Peierls Large-Field Suppression (`δ = 1 / β`, `1 ≤ β`):**
    For `1 ≤ β`, any `E₀ : ℝ`, and any probability measure `μH` satisfying
    `HasWeylSemicircleLaw μH`,
    `(wilsonMeasure β L (prodHaarMeasure L.E μH) {U | E₀ ≤ wilsonDefect L U}).toReal ≤
      exp(-β * E₀ + L.P) * (256 * π * β * √β) ^ L.E`. -/
theorem wilson_large_field_weak_coupling_peierls {β : ℝ} (hβ : 1 ≤ β) (L : FiniteLattice)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (hLaw : HasWeylSemicircleLaw μH) (E₀ : ℝ) :
    (wilsonMeasure β L (prodHaarMeasure L.E μH) { U | E₀ ≤ wilsonDefect L U }).toReal ≤
      Real.exp (-β * E₀ + (L.P : ℝ)) * (256 * Real.pi * β * Real.sqrt β) ^ L.E := by
  have hβ0 : 0 < β := by linarith
  have hδ0 : 0 < 1 / β := by positivity
  have hδ1 : 1 / β ≤ 1 := (div_le_one hβ0).mpr hβ
  have hbound := wilson_large_field_explicit_peierls hβ0.le L μH hLaw hδ0 (by linarith) E₀
  have hexp : -β * (E₀ - (L.P : ℝ) * (1 / β)) = -β * E₀ + (L.P : ℝ) := by
    have hβ_ne : β ≠ 0 := hβ0.ne'
    field_simp [hβ_ne]
    ring
  have hfac :
      (1 / (256 * Real.pi)) * ((1 / β) * Real.sqrt (1 / β)) =
        (256 * Real.pi * β * Real.sqrt β)⁻¹ := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hβ_ne : β ≠ 0 := hβ0.ne'
    have hsq_ne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ0).ne'
    field_simp [hpi_ne, hβ_ne, hsq_ne]
  rw [hexp, hfac, inv_pow, div_inv_eq_mul] at hbound
  exact hbound

/-- **Unconditional Weak-Coupling `β^(-3/2)` Per-Link Scaling on `s3HypersphericalMeasure`:** -/
theorem smallFieldZ_weak_coupling_s3Hyperspherical {β : ℝ} (hβ : 1 ≤ β) (L : FiniteLattice) :
    Real.exp (-(L.P : ℝ)) * (1 / (256 * Real.pi * β * Real.sqrt β)) ^ L.E ≤
      smallFieldZ β L (prodHaarMeasure L.E s3HypersphericalMeasure) :=
  smallFieldZ_weak_coupling_laplace_scaling hβ L s3HypersphericalMeasure
    hasWeylSemicircleLaw_s3HypersphericalMeasure

/-- **Unconditional Weak-Coupling Peierls Large-Field Suppression on `s3HypersphericalMeasure`:** -/
theorem wilson_large_field_weak_coupling_s3Hyperspherical {β : ℝ} (hβ : 1 ≤ β) (L : FiniteLattice)
    (E₀ : ℝ) :
    (wilsonMeasure β L (prodHaarMeasure L.E s3HypersphericalMeasure)
        { U | E₀ ≤ wilsonDefect L U }).toReal ≤
      Real.exp (-β * E₀ + (L.P : ℝ)) * (256 * Real.pi * β * Real.sqrt β) ^ L.E :=
  wilson_large_field_weak_coupling_peierls hβ L s3HypersphericalMeasure
    hasWeylSemicircleLaw_s3HypersphericalMeasure E₀

end

end MathIR.YM.SU2SmallFieldHaarVolume

#print axioms MathIR.YM.SU2SmallFieldHaarVolume.semicircle_cap_integral_ge
#print axioms MathIR.YM.SU2SmallFieldHaarVolume.su2Cap_measure_ge
#print axioms MathIR.YM.SU2SmallFieldHaarVolume.su2_norm_mul_sub_one_le
#print axioms MathIR.YM.SU2SmallFieldHaarVolume.plaqHolonomy_defect_le_sixteen_mul
#print axioms MathIR.YM.SU2SmallFieldHaarVolume.pi_su2Cap_subset_wilsonDefect_ball
#print axioms MathIR.YM.SU2SmallFieldHaarVolume.wilsonDefect_ball_prodHaar_ge
#print axioms MathIR.YM.SU2SmallFieldHaarVolume.smallFieldZ_explicit_lower_bound
#print axioms MathIR.YM.SU2SmallFieldHaarVolume.smallFieldZ_weak_coupling_laplace_scaling
#print axioms MathIR.YM.SU2SmallFieldHaarVolume.wilsonZ_weak_coupling_lower_bound
#print axioms MathIR.YM.SU2SmallFieldHaarVolume.wilson_large_field_explicit_peierls
#print axioms MathIR.YM.SU2SmallFieldHaarVolume.wilson_large_field_weak_coupling_peierls
#print axioms MathIR.YM.SU2SmallFieldHaarVolume.smallFieldZ_weak_coupling_s3Hyperspherical
#print axioms MathIR.YM.SU2SmallFieldHaarVolume.wilson_large_field_weak_coupling_s3Hyperspherical
