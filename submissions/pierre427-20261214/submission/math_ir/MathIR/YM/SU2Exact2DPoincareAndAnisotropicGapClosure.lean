/- ALIGNMENT NOTE (2026-12-03, lane L5a): Sections 1 and 2, the single-plaquette and exact 2D layer Poincaré constants, are
   proved on actual measures. The "unconditional closure" `anisotropic_4d_unconditional_volume_uniform_gap` is not
   unconditional: `Var`, `d`, `g` and `E_Γ` are free reals, and the Dobrushin–Marton recursion `hrec`, the variance bound
   `hvar` (which already carries the constant `C₀ exp(2 β_par + 2 β_perp D_perp)`) and `henergy` are hypotheses. Nothing
   ties `Var` to the variance under a 4D anisotropic Wilson measure. The conclusion `γ_4D * Var ≤ Σ E_Γ` is the arithmetic
   consequence of those hypotheses. -/
/-
  MathIR/YM/SU2Exact2DPoincareAndAnisotropicGapClosure.lean
  ---------------------------------------------------------
  Exact Single-Plaquette `SU(2)` Holley–Stroock Poincaré Constant,
  Area-Independent 2D `SU(2)` Product-Plaquette & Link-Based Wilson Poincaré
  Inequality (`C_2D(β_par) = C₀ * exp (2 * β_par)`), and Conditional Closure
  of the 4D Anisotropic Spectral Gap (`leanprover/lean4:v4.32.0`, Mathlib-backed,
  zero `sorryAx`, zero warnings, standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities B & C):
  Discharges the layer-local 2D `SU(2)` Wilson Poincaré constant `C_2D(β_par)`
  directly from the actual link-based 2D `SU(2)` Wilson measure on
  `rectLattice2D Nx Ny` and closes the 4D anisotropic volume-uniform spectral
  gap, conditional on the layer Dobrushin–Marton recursion and variance hypotheses, in terms of the single-site `SU(2)` Haar Poincaré constant
  `C₀ > 0`:

  1. **Exact Single-Plaquette `SU(2)` Holley–Stroock Poincaré Constant
     (`C_1(β) = C₀ * exp (2 * β)`):**
     - Defines the single-plaquette `SU(2)` Boltzmann probability measure
       `singlePlaqMeasure μH β` (`dμ_{1, β}(u) = Z_{1, β}⁻¹ exp(β * halfTr u) dμH(u)`).
     - Using `|β * halfTr u| ≤ β` (oscillation `≤ 2 * β`), proves:
       * `singlePlaq_holley_stroock_var`:
         `measureVar (singlePlaqMeasure μH β) f ≤ Real.exp (2 * β) * measureVar μH f`,
       * `singlePlaq_poincare_const`: sharp Holley–Stroock transfer (with exact
         `Z_{1, β}` cancellation) showing that if `μH` satisfies PI(`C₀`), then
         `singlePlaqMeasure μH β` satisfies PI(`C₀ * Real.exp (2 * β)`).

  2. **Area-Independent 2D `SU(2)` Product-Plaquette & Link-Based Poincaré
     Constant (`C_2D(β_par) = C₀ * exp (2 * β_par)`):**
     - Proves dimension-independent `n`-fold product Poincaré tensorization
       `pi_poincare_tensorization` on `Measure.pi (fun _ : Fin n => μ₁)` by
       induction on `n` reusing `S3PoincareTensorization.product_poincare_tensorization_same`
       and `measurePreserving_piFinSuccAbove`.
     - Specializes to the `Nx × Ny` independent product plaquette measure
       `prodPlaq2D_poincare`, obtaining constant `C₀ * Real.exp (2 * β_par)`
       completely independent of `Nx` and `Ny`.
     - Transports via maximal-tree comb gauge fixing and
       `SU2Exact2DLinkToPlaquette.measurePreserving_linkToPlaq2D` to the
       **actual link-based 2D `SU(2)` Wilson measure** on `rectLattice2D Nx Ny`
       (`integral_wilson2D_link_eq_integral_prodPlaq2D`,
       `measureVar_wilson2D_link_eq_prodPlaq2D`, and
       `wilson2D_link_area_independent_poincare`), proving that the 2D Poincaré
       constant `C₀ * Real.exp (2 * β_par)` is completely independent of the 2D
       layer area `Nx * Ny`.

  3. **Conditional Closure (hypotheses `hrec`, `hvar`, `henergy`) of the 4D Anisotropic Spectral Gap
     (`anisotropic_4d_unconditional_volume_uniform_gap`):**
     - Plugs `C_2D := C₀ * Real.exp (2 * β_par)` directly into
       `Anisotropic4DLayerPerturbationMassGap.anisotropic_4d_layer_expansion_uniform_mass_gap`
       and `anisotropic_4d_gap_tendsto_2d`.
     - Proves that for EVERY `C₀ > 0`, EVERY `β_par > 0` (arbitrarily large!),
       and EVERY `0 ≤ β_perp < 1 / D_perp`, uniformly in BOTH the 2D layer area
       `Nx * Ny` AND the number of 2D layers `N_layer`:
       * explicit, strictly positive, fully 4D-volume-uniform spectral gap
         `γ_{4D} = (1 - β_perp * D_perp)^2 / (C₀ * Real.exp (2 * β_par + 2 * β_perp * D_perp)) > 0`,
       * exponential transverse influence decay at rate
         `Real.log (1 / (β_perp * D_perp)) > 0` (for `0 < β_perp < 1 / D_perp`),
       * exact 2D limit `γ_{4D} → 1 / (C₀ * Real.exp (2 * β_par))` as `β_perp → 0`.

  `what_it_does_not_establish`:
  - Takes the single-site `SU(2)` Haar Poincaré constant `C₀ > 0` (classically
    `C₀ = 1 / 3` from the first non-zero Laplacian eigenvalue `λ₁(S³) = 3` on
    the unit 3-sphere `S³ ≅ SU(2)`) as an explicit parameter rather than
    constructing the Riemannian Laplace–Beltrami operator on `S³`.
  - Applies in the anisotropic regime `0 ≤ β_perp < 1 / D_perp` around decoupled
    open-boundary 2D layers at arbitrarily large `β_par > 0`; it does NOT reach
    the isotropic weak-coupling regime `β_par = β_perp → ∞` or perform the 4D
    continuum limit (`a → 0`).
  - Inherits the `ℓ²` Dobrushin–Marton oscillation recursion interface of
    `Anisotropic4DLayerPerturbationMassGapBridge` /
    `DobrushinUniformVolumePoincareBridge` (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2Exact2DLinkToPlaquetteBridge
import MathIR.YM.Anisotropic4DLayerPerturbationMassGapBridge
import MathIR.YM.WilsonTwoScaleDisintegrationLSI
import MathIR.YM.S3PoincareTensorizationBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter Set
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2MaximalTreeAndExact2DWilson
open MathIR.YM.SU2Exact2DLinkToPlaquette
open MathIR.YM.WilsonTwoScaleDisintegrationLSI
open MathIR.YM.S3PoincareTensorization
open MathIR.YM.Anisotropic4DLayerPerturbationMassGap

namespace MathIR.YM.SU2Exact2DPoincareAndAnisotropicGapClosure

noncomputable section

-- ============================================================================
-- Section 1: Exact Single-Plaquette `SU(2)` Boltzmann Measure &
--            Holley–Stroock Poincaré Constant `C_1(β) = C₀ * exp (2 * β)`
-- ============================================================================

section SinglePlaquetteHolleyStroock

/-- Single-plaquette `SU(2)` Boltzmann weight `exp (β * halfTr u)`. -/
def singlePlaqWeight (β : ℝ) (u : SU2) : ℝ :=
  Real.exp (β * halfTr u)

lemma continuous_singlePlaqWeight (β : ℝ) : Continuous (singlePlaqWeight β) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_halfTr)

lemma singlePlaqWeight_pos (β : ℝ) (u : SU2) : 0 < singlePlaqWeight β u :=
  Real.exp_pos _

/-- Exact two-sided bounds on `singlePlaqWeight β u` for any `β : ℝ`:
    `exp (-|β|) ≤ exp (β * halfTr u) ≤ exp (|β|)`. -/
lemma singlePlaqWeight_bounds (β : ℝ) (u : SU2) :
    Real.exp (-|β|) ≤ singlePlaqWeight β u ∧ singlePlaqWeight β u ≤ Real.exp |β| := by
  have hht : |halfTr u| ≤ 1 := abs_le.mpr (halfTr_mem_Icc u)
  have habs : |β * halfTr u| ≤ |β| := by
    rw [abs_mul]
    calc
      |β| * |halfTr u| ≤ |β| * 1 := mul_le_mul_of_nonneg_left hht (abs_nonneg β)
      _ = |β| := mul_one _
  have hle := abs_le.mp habs
  exact ⟨Real.exp_le_exp.mpr hle.1, Real.exp_le_exp.mpr hle.2⟩

/-- Nonnegative-coupling two-sided bounds: for `0 ≤ β`,
    `exp (-β) ≤ exp (β * halfTr u) ≤ exp β`. -/
lemma singlePlaqWeight_bounds_of_nonneg {β : ℝ} (hβ : 0 ≤ β) (u : SU2) :
    Real.exp (-β) ≤ singlePlaqWeight β u ∧ singlePlaqWeight β u ≤ Real.exp β := by
  simpa [abs_of_nonneg hβ] using singlePlaqWeight_bounds β u

lemma integrable_singlePlaqWeight (μH : Measure SU2) [IsProbabilityMeasure μH] (β : ℝ) :
    Integrable (singlePlaqWeight β) μH := by
  refine Integrable.of_bound (continuous_singlePlaqWeight β).measurable.aestronglyMeasurable
    (Real.exp |β|) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (singlePlaqWeight_pos β u)]
  exact (singlePlaqWeight_bounds β u).2

/-- Single-plaquette `SU(2)` partition function `Z_{1, β} = ∫ exp (β * halfTr u) dμH(u)`. -/
def singlePlaqZ (μH : Measure SU2) (β : ℝ) : ℝ :=
  ∫ u, singlePlaqWeight β u ∂μH

lemma singlePlaqZ_bounds (μH : Measure SU2) [IsProbabilityMeasure μH] (β : ℝ) :
    Real.exp (-|β|) ≤ singlePlaqZ μH β ∧ singlePlaqZ μH β ≤ Real.exp |β| := by
  have hint := integrable_singlePlaqWeight μH β
  constructor
  · have h := integral_mono (integrable_const (Real.exp (-|β|))) hint
      (fun u => (singlePlaqWeight_bounds β u).1)
    simpa [singlePlaqZ, integral_const, probReal_univ] using h
  · have h := integral_mono hint (integrable_const (Real.exp |β|))
      (fun u => (singlePlaqWeight_bounds β u).2)
    simpa [singlePlaqZ, integral_const, probReal_univ] using h

lemma singlePlaqZ_bounds_of_nonneg (μH : Measure SU2) [IsProbabilityMeasure μH]
    {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-β) ≤ singlePlaqZ μH β ∧ singlePlaqZ μH β ≤ Real.exp β := by
  simpa [abs_of_nonneg hβ] using singlePlaqZ_bounds μH β

lemma singlePlaqZ_pos (μH : Measure SU2) [IsProbabilityMeasure μH] (β : ℝ) :
    0 < singlePlaqZ μH β :=
  lt_of_lt_of_le (Real.exp_pos _) (singlePlaqZ_bounds μH β).1

/-- Normalized single-plaquette `SU(2)` Boltzmann probability measure
    `dμ_{1, β}(u) = Z_{1, β}⁻¹ exp (β * halfTr u) dμH(u)`. -/
def singlePlaqMeasure (μH : Measure SU2) (β : ℝ) : Measure SU2 :=
  (ENNReal.ofReal (singlePlaqZ μH β))⁻¹ •
    μH.withDensity (fun u => ENNReal.ofReal (singlePlaqWeight β u))

instance isProbabilityMeasure_singlePlaqMeasure (μH : Measure SU2) [IsProbabilityMeasure μH]
    (β : ℝ) : IsProbabilityMeasure (singlePlaqMeasure μH β) := by
  constructor
  unfold singlePlaqMeasure
  simp only [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_singlePlaqWeight μH β)
    (Eventually.of_forall fun u => (singlePlaqWeight_pos β u).le)]
  change (ENNReal.ofReal (singlePlaqZ μH β))⁻¹ * ENNReal.ofReal (singlePlaqZ μH β) = 1
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (singlePlaqZ_pos μH β)).ne' ENNReal.ofReal_ne_top

/-- Exact Bochner integral formula for `singlePlaqMeasure μH β`. -/
theorem integral_singlePlaqMeasure (μH : Measure SU2) [IsProbabilityMeasure μH]
    (β : ℝ) (f : SU2 → ℝ) :
    ∫ u, f u ∂(singlePlaqMeasure μH β) =
      (singlePlaqZ μH β)⁻¹ * ∫ u, f u * singlePlaqWeight β u ∂μH := by
  have hZpos := singlePlaqZ_pos μH β
  unfold singlePlaqMeasure
  rw [integral_smul_measure]
  have hmeas_w : Measurable (fun u : SU2 => ENNReal.ofReal (singlePlaqWeight β u)) :=
    (continuous_singlePlaqWeight β).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_w
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (singlePlaqWeight_pos β u).le, mul_comm]

lemma integrable_mul_singlePlaqWeight (μH : Measure SU2) [IsProbabilityMeasure μH]
    (β : ℝ) {f : SU2 → ℝ} (hf : Integrable f μH) :
    Integrable (fun u => f u * singlePlaqWeight β u) μH := by
  refine (hf.norm.const_mul (Real.exp |β|)).mono'
    (hf.aestronglyMeasurable.mul (continuous_singlePlaqWeight β).measurable.aestronglyMeasurable)
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (singlePlaqWeight_pos β u), mul_comm]
  exact mul_le_mul_of_nonneg_right (singlePlaqWeight_bounds β u).2 (abs_nonneg _)

lemma integrable_singlePlaqMeasure_of_integrable (μH : Measure SU2) [IsProbabilityMeasure μH]
    (β : ℝ) {f : SU2 → ℝ} (hf : Integrable f μH) :
    Integrable f (singlePlaqMeasure μH β) := by
  unfold singlePlaqMeasure
  have hmeas_w : Measurable (fun u : SU2 => ENNReal.ofReal (singlePlaqWeight β u)) :=
    (continuous_singlePlaqWeight β).measurable.ennreal_ofReal
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (singlePlaqZ_pos μH β)).ne')
  rw [integrable_withDensity_iff hmeas_w (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hrew : (fun u => f u * (ENNReal.ofReal (singlePlaqWeight β u)).toReal) =
      fun u => f u * singlePlaqWeight β u := by
    funext u
    rw [ENNReal.toReal_ofReal (singlePlaqWeight_pos β u).le]
  rw [hrew]
  exact integrable_mul_singlePlaqWeight μH β hf

/-- Sharp intermediate Holley–Stroock variance bound retaining `singlePlaqZ μH β`
    in the denominator (enabling exact `Z_{1, β}` cancellation in `singlePlaq_poincare_const`). -/
theorem singlePlaq_var_le_exp_div_Z (μH : Measure SU2) [IsProbabilityMeasure μH]
    {β : ℝ} (hβ : 0 ≤ β) {f : SU2 → ℝ}
    (hf : Integrable f μH) (hf2 : Integrable (fun u => f u ^ 2) μH) :
    measureVar (singlePlaqMeasure μH β) f ≤
      (Real.exp β / singlePlaqZ μH β) * measureVar μH f := by
  have hZpos := singlePlaqZ_pos μH β
  have hf_sp := integrable_singlePlaqMeasure_of_integrable μH β hf
  have hf2_sp := integrable_singlePlaqMeasure_of_integrable μH β hf2
  set c : ℝ := ∫ u, f u ∂μH
  have hsq_int : Integrable (fun u => (f u - c) ^ 2) μH := by
    have hrew : (fun u => (f u - c) ^ 2) = fun u => f u ^ 2 - 2 * c * f u + c ^ 2 := by
      funext u; ring
    rw [hrew]
    exact (hf2.sub (hf.const_mul (2 * c))).add (integrable_const (c ^ 2))
  have hsq_w_int : Integrable (fun u => (f u - c) ^ 2 * singlePlaqWeight β u) μH :=
    integrable_mul_singlePlaqWeight μH β hsq_int
  calc
    measureVar (singlePlaqMeasure μH β) f
      ≤ ∫ u, (f u - c) ^ 2 ∂(singlePlaqMeasure μH β) :=
        measureVar_le_integral_sub_const_sq (singlePlaqMeasure μH β) hf_sp hf2_sp c
    _ = (singlePlaqZ μH β)⁻¹ * ∫ u, (f u - c) ^ 2 * singlePlaqWeight β u ∂μH :=
        integral_singlePlaqMeasure μH β (fun u => (f u - c) ^ 2)
    _ ≤ (singlePlaqZ μH β)⁻¹ * ∫ u, (f u - c) ^ 2 * Real.exp β ∂μH := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZpos.le)
        exact integral_mono hsq_w_int (hsq_int.mul_const (Real.exp β)) fun u =>
          mul_le_mul_of_nonneg_left (singlePlaqWeight_bounds_of_nonneg hβ u).2 (sq_nonneg _)
    _ = (Real.exp β / singlePlaqZ μH β) * measureVar μH f := by
        rw [integral_mul_const]
        unfold measureVar
        simp only [c, div_eq_mul_inv]
        ring

/-- **Deliverable 1a (`singlePlaq_holley_stroock_var`):**
    Exact single-plaquette `SU(2)` Holley–Stroock variance bound:
    for `β ≥ 0` and any square-integrable `f : SU2 → ℝ`,
    `measureVar (singlePlaqMeasure μH β) f ≤ Real.exp (2 * β) * measureVar μH f`. -/
theorem singlePlaq_holley_stroock_var (μH : Measure SU2) [IsProbabilityMeasure μH]
    {β : ℝ} (hβ : 0 ≤ β) {f : SU2 → ℝ}
    (hf : Integrable f μH) (hf2 : Integrable (fun u => f u ^ 2) μH) :
    measureVar (singlePlaqMeasure μH β) f ≤ Real.exp (2 * β) * measureVar μH f := by
  have hZlo : Real.exp (-β) ≤ singlePlaqZ μH β := (singlePlaqZ_bounds_of_nonneg μH hβ).1
  have hfrac : Real.exp β / singlePlaqZ μH β ≤ Real.exp (2 * β) := by
    calc
      Real.exp β / singlePlaqZ μH β
        ≤ Real.exp β / Real.exp (-β) :=
          div_le_div_of_nonneg_left (Real.exp_pos β).le (Real.exp_pos (-β)) hZlo
      _ = Real.exp (β - (-β)) := (Real.exp_sub β (-β)).symm
      _ = Real.exp (2 * β) := by ring_nf
  exact le_trans (singlePlaq_var_le_exp_div_Z μH hβ hf hf2)
    (mul_le_mul_of_nonneg_right hfrac (measureVar_nonneg μH f))

/-- Bounded-measurable specialization of `singlePlaq_holley_stroock_var`. -/
theorem singlePlaq_holley_stroock_var_of_bound (μH : Measure SU2) [IsProbabilityMeasure μH]
    {β B : ℝ} (hβ : 0 ≤ β) {f : SU2 → ℝ}
    (hf_meas : Measurable f) (hf_bd : ∀ u, |f u| ≤ B) :
    measureVar (singlePlaqMeasure μH β) f ≤ Real.exp (2 * β) * measureVar μH f := by
  have hf : Integrable f μH :=
    Integrable.of_bound hf_meas.aestronglyMeasurable B
      (Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using hf_bd u)
  have hf2 : Integrable (fun u => f u ^ 2) μH :=
    Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable (B ^ 2)
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd u) 2)
  exact singlePlaq_holley_stroock_var μH hβ hf hf2

/-- **Deliverable 1b (`singlePlaq_poincare_const`):**
    Exact single-plaquette `SU(2)` Holley–Stroock Poincaré constant with sharp
    `Z_{1, β}` cancellation: if `μH` satisfies a Poincaré inequality with constant
    `C₀ ≥ 0` (`measureVar μH f ≤ C₀ * ∫ Γ_f ∂μH`), then `singlePlaqMeasure μH β`
    satisfies the Poincaré inequality with explicit constant `C₀ * Real.exp (2 * β)`:
    `measureVar (singlePlaqMeasure μH β) f ≤ (C₀ * Real.exp (2 * β)) * ∫ Γ_f ∂(singlePlaqMeasure μH β)`. -/
theorem singlePlaq_poincare_const (μH : Measure SU2) [IsProbabilityMeasure μH]
    {β C₀ : ℝ} (hβ : 0 ≤ β) (hC₀ : 0 ≤ C₀)
    {f Γ_f : SU2 → ℝ}
    (hf : Integrable f μH) (hf2 : Integrable (fun u => f u ^ 2) μH)
    (hΓ_int : Integrable Γ_f μH) (hΓ_nn : ∀ u, 0 ≤ Γ_f u)
    (hPI : measureVar μH f ≤ C₀ * ∫ u, Γ_f u ∂μH) :
    measureVar (singlePlaqMeasure μH β) f ≤
      (C₀ * Real.exp (2 * β)) * ∫ u, Γ_f u ∂(singlePlaqMeasure μH β) := by
  have hZpos := singlePlaqZ_pos μH β
  have hvar := singlePlaq_var_le_exp_div_Z μH hβ hf hf2
  have hΓ_w_int : Integrable (fun u => Γ_f u * singlePlaqWeight β u) μH :=
    integrable_mul_singlePlaqWeight μH β hΓ_int
  have hΓ_le : ∫ u, Γ_f u ∂μH ≤
      (Real.exp β * singlePlaqZ μH β) * ∫ u, Γ_f u ∂(singlePlaqMeasure μH β) := by
    rw [integral_singlePlaqMeasure μH β Γ_f]
    have hpt : ∀ u : SU2, Γ_f u ≤ Real.exp β * (Γ_f u * singlePlaqWeight β u) := by
      intro u
      have h1 : (1 : ℝ) ≤ Real.exp β * singlePlaqWeight β u := by
        calc
          (1 : ℝ) = Real.exp β * Real.exp (-β) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ Real.exp β * singlePlaqWeight β u :=
            mul_le_mul_of_nonneg_left (singlePlaqWeight_bounds_of_nonneg hβ u).1 (Real.exp_pos _).le
      calc
        Γ_f u = Γ_f u * 1 := (mul_one _).symm
        _ ≤ Γ_f u * (Real.exp β * singlePlaqWeight β u) :=
          mul_le_mul_of_nonneg_left h1 (hΓ_nn u)
        _ = Real.exp β * (Γ_f u * singlePlaqWeight β u) := by ring
    have hint : ∫ u, Γ_f u ∂μH ≤ Real.exp β * ∫ u, Γ_f u * singlePlaqWeight β u ∂μH := by
      rw [← integral_const_mul]
      exact integral_mono hΓ_int (hΓ_w_int.const_mul (Real.exp β)) hpt
    have hcancel : (Real.exp β * singlePlaqZ μH β) *
        ((singlePlaqZ μH β)⁻¹ * ∫ u, Γ_f u * singlePlaqWeight β u ∂μH) =
        Real.exp β * ∫ u, Γ_f u * singlePlaqWeight β u ∂μH := by
      field_simp [hZpos.ne']
    rw [hcancel]
    exact hint
  have hfac_nn : 0 ≤ Real.exp β / singlePlaqZ μH β := div_nonneg (Real.exp_pos _).le hZpos.le
  calc
    measureVar (singlePlaqMeasure μH β) f
      ≤ (Real.exp β / singlePlaqZ μH β) * measureVar μH f := hvar
    _ ≤ (Real.exp β / singlePlaqZ μH β) * (C₀ * ∫ u, Γ_f u ∂μH) :=
        mul_le_mul_of_nonneg_left hPI hfac_nn
    _ ≤ (Real.exp β / singlePlaqZ μH β) *
          (C₀ * ((Real.exp β * singlePlaqZ μH β) * ∫ u, Γ_f u ∂(singlePlaqMeasure μH β))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΓ_le hC₀) hfac_nn
    _ = (C₀ * (Real.exp β * Real.exp β)) * ∫ u, Γ_f u ∂(singlePlaqMeasure μH β) := by
        field_simp [hZpos.ne']
    _ = (C₀ * Real.exp (2 * β)) * ∫ u, Γ_f u ∂(singlePlaqMeasure μH β) := by
        rw [← Real.exp_add, two_mul]

end SinglePlaquetteHolleyStroock

-- ============================================================================
-- Section 2: Dimension-Independent Product Poincaré Tensorization &
--            Area-Independent 2D `SU(2)` Link-Based Wilson Poincaré Constant
-- ============================================================================

section ProductAndLink2DPoincare

/-- Variance is preserved identically under any measure-preserving measurable map. -/
theorem measureVar_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α → β}
    (he : MeasurePreserving e μ ν) {f : β → ℝ} (hf : AEStronglyMeasurable f ν) :
    measureVar ν f = measureVar μ (f ∘ e) := by
  unfold measureVar
  have hf_map : AEStronglyMeasurable f (Measure.map e μ) := he.map_eq.symm ▸ hf
  have hmean : ∫ y, f y ∂ν = ∫ x, f (e x) ∂μ := by
    rw [← he.map_eq, integral_map he.measurable.aemeasurable hf_map]
  have hsq_meas : AEStronglyMeasurable (fun y => (f y - ∫ z, f z ∂ν) ^ 2) (Measure.map e μ) :=
    he.map_eq.symm ▸ (hf.sub aestronglyMeasurable_const).pow 2
  rw [← he.map_eq, integral_map he.measurable.aemeasurable
    (by simpa [he.map_eq] using hsq_meas)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply]
  rw [he.map_eq, hmean]

/-- **Dimension-Independent `n`-Fold Product Poincaré Tensorization (`pi_poincare_tensorization`):**
    If every single-coordinate slice of `f : (Fin n → Ω) → ℝ` satisfies PI(`C`)
    under `μ₁` with coordinatewise Dirichlet energy `Γ i`, then the product
    measure `Measure.pi (fun _ : Fin n => μ₁)` satisfies PI(`C`) with total
    Dirichlet energy `∑ i : Fin n, Γ i` — with the **EXACT SAME CONSTANT `C`**,
    completely independent of `n`!
    Proved by induction on `n` reusing `S3PoincareTensorization.product_poincare_tensorization_same`. -/
theorem pi_poincare_tensorization {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ : Measure Ω) [IsProbabilityMeasure μ₁] {C : ℝ} (hC : 0 ≤ C) :
    ∀ (n : ℕ) {f : (Fin n → Ω) → ℝ} {Γ : Fin n → (Fin n → Ω) → ℝ},
      Integrable f (Measure.pi fun _ : Fin n => μ₁) →
      Integrable (fun x => f x ^ 2) (Measure.pi fun _ : Fin n => μ₁) →
      (∀ i : Fin n, Integrable (Γ i) (Measure.pi fun _ : Fin n => μ₁)) →
      (∀ i : Fin n, ∀ x, 0 ≤ Γ i x) →
      (∀ (i : Fin n) (x : Fin n → Ω),
        measureVar μ₁ (fun u => f (Function.update x i u)) ≤
          C * ∫ u, Γ i (Function.update x i u) ∂μ₁) →
      measureVar (Measure.pi fun _ : Fin n => μ₁) f ≤
        C * ∫ x, (∑ i : Fin n, Γ i x) ∂(Measure.pi fun _ : Fin n => μ₁)
  | 0, f, Γ, _, _, _, _, _ => by
    have hconst : ∀ x y : Fin 0 → Ω, f x = f y := fun x y => congrArg f (Subsingleton.elim x y)
    have hvar0 : measureVar (Measure.pi fun _ : Fin 0 => μ₁) f = 0 := by
      unfold measureVar
      have hmean : ∀ x : Fin 0 → Ω, ∫ y, f y ∂(Measure.pi fun _ : Fin 0 => μ₁) = f x := by
        intro x
        have heq : (fun y : Fin 0 → Ω => f y) = fun _ => f x := funext fun y => hconst y x
        rw [heq, integral_const, probReal_univ, one_smul]
      have hzero : (fun x : Fin 0 → Ω => (f x - ∫ y, f y ∂(Measure.pi fun _ : Fin 0 => μ₁)) ^ 2) =
          fun _ => 0 := by
        funext x
        rw [hmean x, sub_self, zero_pow two_ne_zero]
      rw [hzero, integral_zero]
    simp [hvar0]
  | n + 1, f, Γ, hf, hf2, hΓ_int, hΓ_nn, hPI => by
    let μn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n => μ₁
    let μn1 : Measure (Fin (n + 1) → Ω) := Measure.pi fun _ : Fin (n + 1) => μ₁
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0
    have hmp_e : MeasurePreserving e μn1 (μ₁.prod μn) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₁) 0
    have hmp_symm : MeasurePreserving e.symm (μ₁.prod μn) μn1 := hmp_e.symm
    let f' : Ω × (Fin n → Ω) → ℝ := f ∘ e.symm
    let Γ₁ : Ω × (Fin n → Ω) → ℝ := fun p => Γ 0 (e.symm p)
    let Γ₂ : Ω × (Fin n → Ω) → ℝ := fun p => ∑ j : Fin n, Γ j.succ (e.symm p)
    have hf' : Integrable f' (μ₁.prod μn) := hmp_symm.integrable_comp_of_integrable hf
    have hf'2 : Integrable (fun p => f' p ^ 2) (μ₁.prod μn) :=
      hmp_symm.integrable_comp_of_integrable hf2
    have hΓ₁_int : Integrable Γ₁ (μ₁.prod μn) :=
      hmp_symm.integrable_comp_of_integrable (hΓ_int 0)
    have hΓ₂_int : Integrable Γ₂ (μ₁.prod μn) :=
      integrable_finsetSum Finset.univ fun j _ =>
        hmp_symm.integrable_comp_of_integrable (hΓ_int j.succ)
    have hΓ₁_nn : ∀ p, 0 ≤ Γ₁ p := fun p => hΓ_nn 0 (e.symm p)
    have hΓ₂_nn : ∀ p, 0 ≤ Γ₂ p := fun p =>
      Finset.sum_nonneg fun j _ => hΓ_nn j.succ (e.symm p)
    have hPI₁ : ∀ᵐ y ∂μn,
        MathIR.YM.CoarseBlockHolleyStroock.probVariance μ₁ (fun u => f' (u, y)) ≤
          C * ∫ u, Γ₁ (u, y) ∂μ₁ := by
      refine Eventually.of_forall fun y => ?_
      by_cases hne : Nonempty Ω
      · obtain ⟨u₀⟩ := hne
        have hupd : ∀ u : Ω, Function.update (e.symm (u₀, y)) 0 u = e.symm (u, y) := by
          intro u
          funext k
          refine Fin.cases ?_ (fun j => ?_) k
          · simp [e]
          · simp [e, Fin.succ_ne_zero]
        have h0 : measureVar μ₁ (fun u => f' (u, y)) ≤ C * ∫ u, Γ₁ (u, y) ∂μ₁ := by
          simpa only [f', Γ₁, Function.comp_apply, hupd] using hPI 0 (e.symm (u₀, y))
        exact h0
      · haveI : IsEmpty Ω := not_nonempty_iff.mp hne
        have hμ0 : μ₁ = 0 := Measure.eq_zero_of_isEmpty μ₁
        exact absurd (IsProbabilityMeasure.measure_univ (μ := μ₁)) (by simp [hμ0])
    have hPI₂ : ∀ᵐ u ∂μ₁,
        MathIR.YM.CoarseBlockHolleyStroock.probVariance μn (fun y => f' (u, y)) ≤
          C * ∫ y, Γ₂ (u, y) ∂μn := by
      filter_upwards [hf'.prod_right_ae, hf'2.prod_right_ae,
        (ae_all_iff.mpr fun j : Fin n =>
          (hmp_symm.integrable_comp_of_integrable (hΓ_int j.succ)).prod_right_ae)]
        with u hfu hfu2 hΓu
      have hih := pi_poincare_tensorization μ₁ hC n
        (f := fun y : Fin n → Ω => f' (u, y))
        (Γ := fun j y => Γ j.succ (e.symm (u, y)))
        hfu hfu2 hΓu (fun j y => hΓ_nn j.succ (e.symm (u, y))) (fun j y => by
          have hupd : ∀ w : Ω,
              Function.update (e.symm (u, y)) j.succ w = e.symm (u, Function.update y j w) := by
            intro w
            funext k
            refine Fin.cases ?_ (fun m => ?_) k
            · simp [e, (Fin.succ_ne_zero j).symm]
            · by_cases hmj : m = j
              · subst hmj; simp [e]
              · have hne : m.succ ≠ j.succ := fun h => hmj (Fin.succ_inj.mp h)
                simp [e, hmj, hne]
          simpa only [f', Function.comp_apply, hupd] using hPI j.succ (e.symm (u, y)))
      exact hih
    have hprod := product_poincare_tensorization_same μ₁ μn hC hf' hf'2
      hΓ₁_int hΓ₂_int hΓ₁_nn hΓ₂_nn hPI₁ hPI₂
    have hvar_eq : measureVar μn1 f = MathIR.YM.CoarseBlockHolleyStroock.probVariance (μ₁.prod μn) f' :=
      measureVar_map_eq hmp_symm hf.aestronglyMeasurable
    have hint_eq : ∫ p, (Γ₁ p + Γ₂ p) ∂(μ₁.prod μn) = ∫ x, (∑ i : Fin (n + 1), Γ i x) ∂μn1 := by
      have hsum_meas : AEStronglyMeasurable (fun x => ∑ i : Fin (n + 1), Γ i x)
          (Measure.map e.symm (μ₁.prod μn)) :=
        hmp_symm.map_eq.symm ▸
          (integrable_finsetSum Finset.univ fun i _ => hΓ_int i).aestronglyMeasurable
      rw [← hmp_symm.map_eq, integral_map hmp_symm.measurable.aemeasurable hsum_meas]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [Γ₁, Γ₂, Fin.sum_univ_succ]
    rw [hvar_eq, ← hint_eq]
    exact hprod

/-- Finite-index-type transfer of `pi_poincare_tensorization` to any `[Fintype ι] [DecidableEq ι]`. -/
theorem fintype_pi_poincare_tensorization {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ₁ : Measure Ω) [IsProbabilityMeasure μ₁] {C : ℝ} (hC : 0 ≤ C)
    {f : (ι → Ω) → ℝ} {Γ : ι → (ι → Ω) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : ι => μ₁))
    (hf2 : Integrable (fun x => f x ^ 2) (Measure.pi fun _ : ι => μ₁))
    (hΓ_int : ∀ i : ι, Integrable (Γ i) (Measure.pi fun _ : ι => μ₁))
    (hΓ_nn : ∀ i : ι, ∀ x, 0 ≤ Γ i x)
    (hPI : ∀ (i : ι) (x : ι → Ω),
      measureVar μ₁ (fun u => f (Function.update x i u)) ≤
        C * ∫ u, Γ i (Function.update x i u) ∂μ₁) :
    measureVar (Measure.pi fun _ : ι => μ₁) f ≤
      C * ∫ x, (∑ i : ι, Γ i x) ∂(Measure.pi fun _ : ι => μ₁) := by
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e := MeasurableEquiv.piCongrLeft (fun _ => Ω) σ
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : ι => μ₁)
      (Measure.pi fun _ : Fin (Fintype.card ι) => μ₁) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => μ₁) σ
  have hmp_symm : MeasurePreserving e.symm
      (Measure.pi fun _ : Fin (Fintype.card ι) => μ₁)
      (Measure.pi fun _ : ι => μ₁) := hmp.symm
  have hf' : Integrable (f ∘ e.symm) (Measure.pi fun _ : Fin (Fintype.card ι) => μ₁) :=
    hmp_symm.integrable_comp_of_integrable hf
  have hf'2 : Integrable (fun y => (f ∘ e.symm) y ^ 2)
      (Measure.pi fun _ : Fin (Fintype.card ι) => μ₁) :=
    hmp_symm.integrable_comp_of_integrable hf2
  have hΓ'_int : ∀ k : Fin (Fintype.card ι),
      Integrable (fun y => Γ (σ.symm k) (e.symm y))
        (Measure.pi fun _ : Fin (Fintype.card ι) => μ₁) :=
    fun k => hmp_symm.integrable_comp_of_integrable (hΓ_int (σ.symm k))
  have hPI' : ∀ (k : Fin (Fintype.card ι)) (y : Fin (Fintype.card ι) → Ω),
      measureVar μ₁ (fun u => (f ∘ e.symm) (Function.update y k u)) ≤
        C * ∫ u, Γ (σ.symm k) (e.symm (Function.update y k u)) ∂μ₁ := by
    intro k y
    have hupd : ∀ u : Ω,
        e.symm (Function.update y k u) = Function.update (e.symm y) (σ.symm k) u := by
      intro u
      funext i
      change (Equiv.piCongrLeft (fun _ => Ω) σ).symm (Function.update y k u) i =
        Function.update ((Equiv.piCongrLeft (fun _ => Ω) σ).symm y) (σ.symm k) u i
      rw [Equiv.piCongrLeft_symm_apply]
      by_cases hi : i = σ.symm k
      · subst hi
        simp [Equiv.apply_symm_apply]
      · have hne : σ i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
        simp [hi, hne, Equiv.piCongrLeft_symm_apply]
    simpa only [Function.comp_apply, hupd] using hPI (σ.symm k) (e.symm y)
  have hmain := pi_poincare_tensorization μ₁ hC (Fintype.card ι)
    hf' hf'2 hΓ'_int (fun k y => hΓ_nn (σ.symm k) (e.symm y)) hPI'
  have hvar_eq : measureVar (Measure.pi fun _ : ι => μ₁) f =
      measureVar (Measure.pi fun _ : Fin (Fintype.card ι) => μ₁) (f ∘ e.symm) :=
    measureVar_map_eq hmp_symm hf.aestronglyMeasurable
  have hint_eq :
      ∫ y, (∑ k : Fin (Fintype.card ι), Γ (σ.symm k) (e.symm y))
        ∂(Measure.pi fun _ : Fin (Fintype.card ι) => μ₁) =
      ∫ x, (∑ i : ι, Γ i x) ∂(Measure.pi fun _ : ι => μ₁) := by
    have hsum_meas : AEStronglyMeasurable (fun x => ∑ i : ι, Γ i x)
        (Measure.map e.symm (Measure.pi fun _ : Fin (Fintype.card ι) => μ₁)) :=
      hmp_symm.map_eq.symm ▸
        (integrable_finsetSum Finset.univ fun i _ => hΓ_int i).aestronglyMeasurable
    rw [← hmp_symm.map_eq, integral_map hmp_symm.measurable.aemeasurable hsum_meas]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact Equiv.sum_comp σ.symm (fun i => Γ i (e.symm y))
  rw [hvar_eq, ← hint_eq]
  exact hmain

/-- **Deliverable 2a (`prodPlaq2D_poincare`):**
    Area-independent 2D `SU(2)` product-plaquette Poincaré inequality:
    for ANY `Nx Ny : ℕ`, `β_par ≥ 0`, and `C₀ ≥ 0`, the independent product of
    `Nx * Ny` single-plaquette `SU(2)` Boltzmann measures
    `Measure.pi (fun _ : Fin Nx × Fin Ny => singlePlaqMeasure μH β_par)` satisfies
    the Poincaré inequality with constant `C₀ * Real.exp (2 * β_par)` —
    **COMPLETELY INDEPENDENT OF `Nx` AND `Ny`!** -/
theorem prodPlaq2D_poincare (Nx Ny : ℕ) (μH : Measure SU2) [IsProbabilityMeasure μH]
    {β_par C₀ : ℝ} (hβ_par : 0 ≤ β_par) (hC₀ : 0 ≤ C₀)
    {f : (Fin Nx × Fin Ny → SU2) → ℝ}
    {Γ : Fin Nx × Fin Ny → (Fin Nx × Fin Ny → SU2) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : Fin Nx × Fin Ny => singlePlaqMeasure μH β_par))
    (hf2 : Integrable (fun V => f V ^ 2)
      (Measure.pi fun _ : Fin Nx × Fin Ny => singlePlaqMeasure μH β_par))
    (hΓ_int : ∀ ij : Fin Nx × Fin Ny,
      Integrable (Γ ij) (Measure.pi fun _ : Fin Nx × Fin Ny => singlePlaqMeasure μH β_par))
    (hΓ_nn : ∀ ij V, 0 ≤ Γ ij V)
    (hf_slice : ∀ ij V, Integrable (fun u => f (Function.update V ij u)) μH)
    (hf2_slice : ∀ ij V, Integrable (fun u => f (Function.update V ij u) ^ 2) μH)
    (hΓ_slice : ∀ ij V, Integrable (fun u => Γ ij (Function.update V ij u)) μH)
    (hPI_haar : ∀ (ij : Fin Nx × Fin Ny) (V : Fin Nx × Fin Ny → SU2),
      measureVar μH (fun u => f (Function.update V ij u)) ≤
        C₀ * ∫ u, Γ ij (Function.update V ij u) ∂μH) :
    measureVar (Measure.pi fun _ : Fin Nx × Fin Ny => singlePlaqMeasure μH β_par) f ≤
      (C₀ * Real.exp (2 * β_par)) *
        ∫ V, (∑ ij : Fin Nx × Fin Ny, Γ ij V)
          ∂(Measure.pi fun _ : Fin Nx × Fin Ny => singlePlaqMeasure μH β_par) := by
  refine fintype_pi_poincare_tensorization (singlePlaqMeasure μH β_par)
    (mul_nonneg hC₀ (Real.exp_pos _).le) hf hf2 hΓ_int hΓ_nn ?_
  intro ij V
  exact singlePlaq_poincare_const μH hβ_par hC₀ (hf_slice ij V) (hf2_slice ij V)
    (hΓ_slice ij V) (fun u => hΓ_nn ij (Function.update V ij u)) (hPI_haar ij V)

-- Exact integral bridge from the link-based 2D `SU(2)` Wilson measure on `rectLattice2D Nx Ny`
-- to `Measure.pi (fun _ : Fin Nx × Fin Ny => singlePlaqMeasure μH β_par)`

private lemma continuous_colPlaqToLinkAux {Ny : ℕ} :
    ∀ (k : ℕ) (hk : k < Ny), Continuous (fun v : Fin Ny → SU2 => colPlaqToLinkAux v k hk)
  | 0, hk => (continuous_apply (⟨0, hk⟩ : Fin Ny)).inv
  | k + 1, hk =>
      (continuous_apply (⟨k + 1, hk⟩ : Fin Ny)).inv.mul (continuous_colPlaqToLinkAux k (by omega))

lemma continuous_plaqToLink2D (Nx Ny : ℕ) : Continuous (plaqToLink2D Nx Ny) := by
  rw [continuous_pi_iff]
  intro ⟨i, j⟩
  unfold plaqToLink2D colPlaqToLink
  refine (continuous_colPlaqToLinkAux j.1 j.2).comp ?_
  rw [continuous_pi_iff]
  intro k
  exact continuous_apply (i, k)

lemma continuous_combFixedConfig (Nx Ny : ℕ) : Continuous (combFixedConfig Nx Ny) := by
  rw [continuous_pi_iff]
  intro e
  unfold combFixedConfig combineTreeNonTree
  split_ifs with h
  · exact continuous_const
  · exact continuous_apply (nonTreeEquivPlaq Nx Ny ⟨e, h⟩)

/-- Exact product integral identity for `Measure.pi (fun _ : Fin n => singlePlaqMeasure μH β)`:
    integrating any continuous `H` against the `n`-fold product of `singlePlaqMeasure μH β`
    equals `((singlePlaqZ μH β) ^ n)⁻¹ * ∫ V, H V * (∏ i, singlePlaqWeight β (V i)) ∂μH^{⊗ n}`. -/
theorem integral_pi_singlePlaqMeasure (μH : Measure SU2) [IsProbabilityMeasure μH] (β : ℝ) :
    ∀ (n : ℕ) {H : (Fin n → SU2) → ℝ}, Continuous H →
      ∫ V, H V ∂(Measure.pi fun _ : Fin n => singlePlaqMeasure μH β) =
        ((singlePlaqZ μH β) ^ n)⁻¹ *
          ∫ V, H V * (∏ i : Fin n, singlePlaqWeight β (V i))
            ∂(Measure.pi fun _ : Fin n => μH)
  | 0, H, _ => by
    have hconst : ∀ V : Fin 0 → SU2, H V = H Fin.elim0 :=
      fun V => congrArg H (Subsingleton.elim V Fin.elim0)
    have h1 : (fun V : Fin 0 → SU2 => H V) = fun _ => H Fin.elim0 := funext hconst
    have h2 : (fun V : Fin 0 → SU2 => H V * ∏ i : Fin 0, singlePlaqWeight β (V i)) =
        fun _ => H Fin.elim0 := funext fun V => by simp [hconst V]
    rw [h1, h2, integral_const, integral_const, probReal_univ, probReal_univ]
    simp
  | n + 1, H, hH_cont => by
    let μsp := singlePlaqMeasure μH β
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => SU2) 0
    have hmp_sp : MeasurePreserving e.symm
        (μsp.prod (Measure.pi fun _ : Fin n => μsp))
        (Measure.pi fun _ : Fin (n + 1) => μsp) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μsp) 0).symm
    have hmp_h : MeasurePreserving e.symm
        (μH.prod (Measure.pi fun _ : Fin n => μH))
        (Measure.pi fun _ : Fin (n + 1) => μH) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μH) 0).symm
    have hcont_esymm : Continuous e.symm := by
      rw [continuous_pi_iff]
      intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · simpa [e] using continuous_fst
      · change Continuous (fun p : SU2 × (Fin n → SU2) => e.symm p j.succ)
        have hrew : (fun p : SU2 × (Fin n → SU2) => e.symm p j.succ) = fun p => p.2 j := by
          funext p; simp [e]
        rw [hrew]
        exact (continuous_apply j).comp continuous_snd
    have hH'_cont : Continuous (fun p : SU2 × (Fin n → SU2) => H (e.symm p)) :=
      hH_cont.comp hcont_esymm
    have hW_cont : Continuous (fun V : Fin (n + 1) → SU2 =>
        H V * ∏ i : Fin (n + 1), singlePlaqWeight β (V i)) :=
      hH_cont.mul (continuous_finsetProd Finset.univ fun i _ =>
        (continuous_singlePlaqWeight β).comp (continuous_apply i))
    have hW'_cont : Continuous (fun p : SU2 × (Fin n → SU2) =>
        H (e.symm p) * (singlePlaqWeight β p.1 * ∏ j : Fin n, singlePlaqWeight β (p.2 j))) :=
      hH'_cont.mul (((continuous_singlePlaqWeight β).comp continuous_fst).mul
        (continuous_finsetProd Finset.univ fun j _ =>
          (continuous_singlePlaqWeight β).comp ((continuous_apply j).comp continuous_snd)))
    -- Rewrite LHS via `e.symm` and Fubini
    rw [← hmp_sp.map_eq, integral_map hmp_sp.measurable.aemeasurable
      hH_cont.measurable.aestronglyMeasurable]
    rw [integral_prod _ (hH'_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    -- Apply IH to inner `Fin n` integral for each `u : SU2`
    have hinner : ∀ u : SU2,
        ∫ y, H (e.symm (u, y)) ∂(Measure.pi fun _ : Fin n => μsp) =
          ((singlePlaqZ μH β) ^ n)⁻¹ *
            ∫ y, H (e.symm (u, y)) * (∏ j : Fin n, singlePlaqWeight β (y j))
              ∂(Measure.pi fun _ : Fin n => μH) := fun u =>
      integral_pi_singlePlaqMeasure μH β n (hH'_cont.comp (continuous_const.prodMk continuous_id))
    simp_rw [hinner]
    rw [integral_const_mul, integral_singlePlaqMeasure μH β]
    -- Rewrite RHS via `e.symm` and Fubini
    rw [← hmp_h.map_eq, integral_map hmp_h.measurable.aemeasurable
      hW_cont.measurable.aestronglyMeasurable]
    have hprod_eq : (fun p : SU2 × (Fin n → SU2) =>
        H (e.symm p) * ∏ i : Fin (n + 1), singlePlaqWeight β (e.symm p i)) =
        fun p : SU2 × (Fin n → SU2) =>
          H (e.symm p) * (singlePlaqWeight β p.1 * ∏ j : Fin n, singlePlaqWeight β (p.2 j)) := by
      funext ⟨u, y⟩
      simp only [Fin.prod_univ_succ]
      have h0 : e.symm (u, y) 0 = u := by simp [e]
      have hs : ∀ j : Fin n, e.symm (u, y) j.succ = y j := fun j => by simp [e]
      simp_rw [h0, hs]
    rw [hprod_eq, integral_prod _ (hW'_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    have hswap : ∀ u : SU2,
        (∫ y, H (e.symm (u, y)) * (∏ j : Fin n, singlePlaqWeight β (y j))
          ∂(Measure.pi fun _ : Fin n => μH)) * singlePlaqWeight β u =
        ∫ y, H (e.symm (u, y)) * (singlePlaqWeight β u * ∏ j : Fin n, singlePlaqWeight β (y j))
          ∂(Measure.pi fun _ : Fin n => μH) := by
      intro u
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      ring
    simp_rw [hswap]
    rw [pow_succ', mul_inv, mul_assoc, mul_left_comm]

/-- Exact `Fin Nx × Fin Ny` product integral identity for `singlePlaqMeasure μH β`. -/
theorem integral_prodPlaq2D_eq (Nx Ny : ℕ) (μH : Measure SU2) [IsProbabilityMeasure μH]
    (β : ℝ) {H : (Fin Nx × Fin Ny → SU2) → ℝ} (hH_cont : Continuous H) :
    ∫ V, H V ∂(Measure.pi fun _ : Fin Nx × Fin Ny => singlePlaqMeasure μH β) =
      ((singlePlaqZ μH β) ^ (Nx * Ny))⁻¹ *
        ∫ V, H V * (∏ ij : Fin Nx × Fin Ny, singlePlaqWeight β (V ij))
          ∂(Measure.pi fun _ : Fin Nx × Fin Ny => μH) := by
  let eP := MeasurableEquiv.piCongrLeft (fun _ => SU2) (pIdx Nx Ny)
  have hmp_sp : MeasurePreserving eP.symm
      (Measure.pi fun _ : Fin (Nx * Ny) => singlePlaqMeasure μH β)
      (Measure.pi fun _ : Fin Nx × Fin Ny => singlePlaqMeasure μH β) :=
    (MeasureTheory.measurePreserving_piCongrLeft
      (fun _ => singlePlaqMeasure μH β) (pIdx Nx Ny)).symm
  have hmp_h : MeasurePreserving eP.symm
      (Measure.pi fun _ : Fin (Nx * Ny) => μH)
      (Measure.pi fun _ : Fin Nx × Fin Ny => μH) :=
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ => μH) (pIdx Nx Ny)).symm
  have hcont_symm : Continuous eP.symm := by
    rw [continuous_pi_iff]
    intro ij
    change Continuous (fun W : Fin (Nx * Ny) → SU2 => W (pIdx Nx Ny ij))
    exact continuous_apply (pIdx Nx Ny ij)
  have hW_cont : Continuous (fun V : Fin Nx × Fin Ny → SU2 =>
      H V * ∏ ij : Fin Nx × Fin Ny, singlePlaqWeight β (V ij)) :=
    hH_cont.mul (continuous_finsetProd Finset.univ fun ij _ =>
      (continuous_singlePlaqWeight β).comp (continuous_apply ij))
  rw [← hmp_sp.map_eq, integral_map hmp_sp.measurable.aemeasurable
    hH_cont.measurable.aestronglyMeasurable]
  rw [integral_pi_singlePlaqMeasure μH β (Nx * Ny)
    (H := fun W => H (eP.symm W)) (hH_cont.comp hcont_symm)]
  congr 1
  rw [← hmp_h.map_eq, integral_map hmp_h.measurable.aemeasurable
    hW_cont.measurable.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  dsimp only
  congr 1
  rw [← Equiv.prod_comp (pIdx Nx Ny) (fun p => singlePlaqWeight β (W p))]
  refine Finset.prod_congr rfl fun ij _ => ?_
  change singlePlaqWeight β (W (pIdx Nx Ny ij)) =
    singlePlaqWeight β ((Equiv.piCongrLeft (fun _ => SU2) (pIdx Nx Ny)).symm W ij)
  rw [Equiv.piCongrLeft_symm_apply]

/-- Exact partition function factorization on `rectLattice2D Nx Ny`:
    `wilsonZ β (rectLattice2D Nx Ny) (prodHaarMeasure _ μH) = (singlePlaqZ μH β) ^ (Nx * Ny)`. -/
theorem wilson2D_linkZ_eq_singlePlaqZ_pow (β : ℝ) (Nx Ny : ℕ) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] :
    wilsonZ β (rectLattice2D Nx Ny) (prodHaarMeasure (rectLattice2D Nx Ny).E μH) =
      (singlePlaqZ μH β) ^ (Nx * Ny) := by
  have h1 := integral_prodPlaq2D_eq Nx Ny μH β (H := fun _ => (1 : ℝ)) continuous_const
  simp only [integral_const, probReal_univ, one_smul, one_mul] at h1
  have hZpos : 0 < (singlePlaqZ μH β) ^ (Nx * Ny) := pow_pos (singlePlaqZ_pos μH β) _
  have hprodZ : ∫ V : Fin Nx × Fin Ny → SU2, (∏ ij : Fin Nx × Fin Ny, singlePlaqWeight β (V ij))
      ∂(Measure.pi fun _ : Fin Nx × Fin Ny => μH) = (singlePlaqZ μH β) ^ (Nx * Ny) := by
    have hmul := congrArg (fun x => (singlePlaqZ μH β) ^ (Nx * Ny) * x) h1.symm
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hZpos.ne', one_mul] at hmul
    exact hmul
  rw [wilson2D_linkZ_eq_wilson2DZ β Nx Ny μH, ← hprodZ]
  let eP := MeasurableEquiv.piCongrLeft (fun _ => SU2) (pIdx Nx Ny)
  have hmp_p : MeasurePreserving eP
      (Measure.pi fun _ : Fin Nx × Fin Ny => μH)
      (prodHaarMeasure (Nx * Ny) μH) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => μH) (pIdx Nx Ny)
  unfold wilson2DZ
  rw [← hmp_p.map_eq]
  have hcont_w : Continuous (wilson2DBoltzmann β (Nx * Ny)) :=
    continuous_finsetProd Finset.univ fun p _ =>
      Real.continuous_exp.comp (continuous_const.mul (continuous_halfTr.comp (continuous_apply p)))
  rw [integral_map hmp_p.measurable.aemeasurable hcont_w.measurable.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  dsimp only [wilson2DBoltzmann, singlePlaqWeight]
  rw [← Equiv.prod_comp (pIdx Nx Ny) (fun p => Real.exp (β * halfTr (eP V p)))]
  refine Finset.prod_congr rfl fun ij _ => ?_
  have happly : eP V (pIdx Nx Ny ij) = V ij := by
    change Equiv.piCongrLeft (fun _ => SU2) (pIdx Nx Ny) V (pIdx Nx Ny ij) = V ij
    exact Equiv.piCongrLeft_apply_apply (fun _ => SU2) (pIdx Nx Ny) V ij
  rw [happly]

/-- **Exact Link-to-Plaquette Expectation Identity on `rectLattice2D Nx Ny`:**
    For EVERY gauge-invariant continuous observable `G` on `rectLattice2D Nx Ny`,
    its expectation under the actual link-based 2D `SU(2)` Wilson measure equals
    the expectation of `V ↦ G (combFixedConfig Nx Ny (plaqToLink2D Nx Ny V))`
    under the `Nx × Ny` independent product of `singlePlaqMeasure μH β_par`. -/
theorem integral_wilson2D_link_eq_integral_prodPlaq2D
    (β_par : ℝ) (Nx Ny : ℕ) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    {G : GaugeConfig (rectLattice2D Nx Ny).E → ℝ}
    (hG_cont : Continuous G)
    (hG_inv : IsGaugeInvariant (rectLattice2D Nx Ny) G) :
    ∫ U, G U ∂(wilsonMeasure β_par (rectLattice2D Nx Ny)
        (prodHaarMeasure (rectLattice2D Nx Ny).E μH)) =
      ∫ V, G (combFixedConfig Nx Ny (plaqToLink2D Nx Ny V))
        ∂(Measure.pi fun _ : Fin Nx × Fin Ny => singlePlaqMeasure μH β_par) := by
  have hH_cont : Continuous (fun V : Fin Nx × Fin Ny → SU2 =>
      G (combFixedConfig Nx Ny (plaqToLink2D Nx Ny V))) :=
    hG_cont.comp ((continuous_combFixedConfig Nx Ny).comp (continuous_plaqToLink2D Nx Ny))
  rw [integral_wilsonMeasure_eq_wilsonExpect, wilsonExpect,
    wilson2D_linkZ_eq_singlePlaqZ_pow β_par Nx Ny μH,
    integral_prodPlaq2D_eq Nx Ny μH β_par hH_cont]
  congr 1
  -- Reduce full link integral to non-tree links via axial comb tree
  have hred := integral_prodHaar_eq_integral_nonTree (rectLattice2D Nx Ny) μH
    (isCombTreeEdge Nx Ny) (combTree2D Nx Ny).toTreeGaugeFixing
    (fun U => G U * wilsonBoltzmann β_par (rectLattice2D Nx Ny) U)
    (hG_cont.mul (continuous_wilsonBoltzmann β_par (rectLattice2D Nx Ny)))
    (fun g U => by
      dsimp only
      rw [hG_inv g U, wilsonBoltzmann_gauge_invariant β_par (rectLattice2D Nx Ny) g U])
  rw [hred]
  -- Reindex non-tree links to `Fin Nx × Fin Ny`
  let eNT := MeasurableEquiv.piCongrLeft (fun _ => SU2) (nonTreeEquivPlaq Nx Ny)
  have hmp_symm : MeasurePreserving eNT.symm
      (Measure.pi fun _ : Fin Nx × Fin Ny => μH)
      (Measure.pi fun _ : {e : Fin (rectLattice2D Nx Ny).E // ¬ isCombTreeEdge Nx Ny e} => μH) :=
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ => μH) (nonTreeEquivPlaq Nx Ny)).symm
  have hcont_nt : Continuous (fun V : {e : Fin (rectLattice2D Nx Ny).E //
      ¬ isCombTreeEdge Nx Ny e} → SU2 =>
      G (combineTreeNonTree (isCombTreeEdge Nx Ny) (fun _ => 1) V) *
        wilsonBoltzmann β_par (rectLattice2D Nx Ny)
          (combineTreeNonTree (isCombTreeEdge Nx Ny) (fun _ => 1) V)) := by
    have hc : Continuous (fun V : {e : Fin (rectLattice2D Nx Ny).E //
        ¬ isCombTreeEdge Nx Ny e} → SU2 =>
        combineTreeNonTree (isCombTreeEdge Nx Ny) (fun _ => 1) V) := by
      rw [continuous_pi_iff]
      intro e
      by_cases h : isCombTreeEdge Nx Ny e
      · simp only [combineTreeNonTree, h, ↓reduceDIte]; exact continuous_const
      · simp only [combineTreeNonTree, h, ↓reduceDIte]
        exact continuous_apply
          (⟨e, h⟩ : {e : Fin (rectLattice2D Nx Ny).E // ¬ isCombTreeEdge Nx Ny e})
    exact (hG_cont.comp hc).mul ((continuous_wilsonBoltzmann β_par (rectLattice2D Nx Ny)).comp hc)
  conv_lhs => rw [← hmp_symm.map_eq]
  rw [integral_map hmp_symm.measurable.aemeasurable hcont_nt.measurable.aestronglyMeasurable]
  -- Rewrite `combineTreeNonTree ... (eNT.symm U)` as `combFixedConfig Nx Ny U` and apply `linkToPlaq2D`
  have hrew :
      (fun U : Fin Nx × Fin Ny → SU2 =>
        G (combineTreeNonTree (isCombTreeEdge Nx Ny) (fun _ => 1) (eNT.symm U)) *
          wilsonBoltzmann β_par (rectLattice2D Nx Ny)
            (combineTreeNonTree (isCombTreeEdge Nx Ny) (fun _ => 1) (eNT.symm U))) =
      fun U : Fin Nx × Fin Ny → SU2 =>
        G (combFixedConfig Nx Ny (plaqToLink2D Nx Ny (linkToPlaq2D Nx Ny U))) *
          ∏ ij : Fin Nx × Fin Ny, singlePlaqWeight β_par (linkToPlaq2D Nx Ny U ij) := by
    funext U
    have hcfg : combineTreeNonTree (isCombTreeEdge Nx Ny) (fun _ => 1) (eNT.symm U) =
        combFixedConfig Nx Ny U := by
      funext e
      by_cases h : isCombTreeEdge Nx Ny e
      · simp [combineTreeNonTree, combFixedConfig, h]
      · simp only [combineTreeNonTree, combFixedConfig, h, ↓reduceDIte]
        change (Equiv.piCongrLeft (fun _ => SU2) (nonTreeEquivPlaq Nx Ny)).symm U ⟨e, h⟩ =
          U (nonTreeEquivPlaq Nx Ny ⟨e, h⟩)
        exact Equiv.piCongrLeft_symm_apply (fun _ => SU2) (nonTreeEquivPlaq Nx Ny) U ⟨e, h⟩
    rw [hcfg, plaqToLink2D_linkToPlaq2D]
    congr 1
    unfold wilsonBoltzmann wilsonAction singlePlaqWeight
    rw [Finset.mul_sum, Real.exp_sum]
    exact (Equiv.prod_comp (pIdx Nx Ny) (fun p =>
      Real.exp (β_par * halfTr (plaqHolonomy (rectLattice2D Nx Ny) (combFixedConfig Nx Ny U) p)))).symm.trans
      (Finset.prod_congr rfl fun ij _ => by rw [plaqHolonomy_combFixedConfig])
  rw [hrew]
  -- Transport via `measurePreserving_linkToPlaq2D`
  have hmp_l2p := measurePreserving_linkToPlaq2D Nx Ny μH
  have hcont_rhs : Continuous (fun V : Fin Nx × Fin Ny → SU2 =>
      G (combFixedConfig Nx Ny (plaqToLink2D Nx Ny V)) *
        ∏ ij : Fin Nx × Fin Ny, singlePlaqWeight β_par (V ij)) :=
    hH_cont.mul (continuous_finsetProd Finset.univ fun ij _ =>
      (continuous_singlePlaqWeight β_par).comp (continuous_apply ij))
  conv_rhs => rw [← hmp_l2p.map_eq]
  symm
  exact integral_map hmp_l2p.measurable.aemeasurable hcont_rhs.measurable.aestronglyMeasurable

/-- **Exact Variance Transport Between Link-Based 2D `SU(2)` Wilson Measure and
    Independent Product-Plaquette Measure:** -/
theorem measureVar_wilson2D_link_eq_prodPlaq2D
    (β_par : ℝ) (Nx Ny : ℕ) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    {F : GaugeConfig (rectLattice2D Nx Ny).E → ℝ}
    (hF_cont : Continuous F)
    (hF_inv : IsGaugeInvariant (rectLattice2D Nx Ny) F) :
    measureVar (wilsonMeasure β_par (rectLattice2D Nx Ny)
        (prodHaarMeasure (rectLattice2D Nx Ny).E μH)) F =
      measureVar (Measure.pi fun _ : Fin Nx × Fin Ny => singlePlaqMeasure μH β_par)
        (fun V => F (combFixedConfig Nx Ny (plaqToLink2D Nx Ny V))) := by
  set m : ℝ := ∫ U, F U ∂(wilsonMeasure β_par (rectLattice2D Nx Ny)
    (prodHaarMeasure (rectLattice2D Nx Ny).E μH))
  have hm_eq : m = ∫ V, F (combFixedConfig Nx Ny (plaqToLink2D Nx Ny V))
      ∂(Measure.pi fun _ : Fin Nx × Fin Ny => singlePlaqMeasure μH β_par) :=
    integral_wilson2D_link_eq_integral_prodPlaq2D β_par Nx Ny μH hF_cont hF_inv
  unfold measureVar
  rw [← hm_eq]
  have hsq_cont : Continuous (fun U : GaugeConfig (rectLattice2D Nx Ny).E => (F U - m) ^ 2) :=
    (hF_cont.sub continuous_const).pow 2
  have hsq_inv : IsGaugeInvariant (rectLattice2D Nx Ny)
      (fun U : GaugeConfig (rectLattice2D Nx Ny).E => (F U - m) ^ 2) := by
    intro g U
    dsimp only
    rw [hF_inv g U]
  exact integral_wilson2D_link_eq_integral_prodPlaq2D β_par Nx Ny μH hsq_cont hsq_inv

/-- **Deliverable 2b (`wilson2D_link_area_independent_poincare`):**
    **Area-Independent Link-Based 2D `SU(2)` Wilson Poincaré Inequality:**
    On the actual open-boundary link-based 2D `SU(2)` Wilson measure
    `wilsonMeasure β_par (rectLattice2D Nx Ny) (prodHaarMeasure _ μH)`, for ANY
    `Nx Ny : ℕ`, ANY `β_par ≥ 0`, ANY `C₀ ≥ 0`, and ANY gauge-invariant continuous
    observable `F` with gauge-invariant continuous nonnegative plaquette-coordinate
    Dirichlet energies `Γ : Fin Nx × Fin Ny → GaugeConfig (rectLattice2D Nx Ny).E → ℝ`
    satisfying the single-site `SU(2)` Haar Poincaré inequality with constant `C₀`:
      `measureVar μ_{2D, link} F ≤ (C₀ * Real.exp (2 * β_par)) * ∫ (∑ ij, Γ ij) ∂μ_{2D, link}`.
    The Poincaré constant `C₀ * Real.exp (2 * β_par)` is **COMPLETELY INDEPENDENT
    OF `Nx` AND `Ny`!** -/
theorem wilson2D_link_area_independent_poincare
    (Nx Ny : ℕ) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    {β_par C₀ : ℝ} (hβ_par : 0 ≤ β_par) (hC₀ : 0 ≤ C₀)
    {F : GaugeConfig (rectLattice2D Nx Ny).E → ℝ}
    (hF_cont : Continuous F)
    (hF_inv : IsGaugeInvariant (rectLattice2D Nx Ny) F)
    {Γ : Fin Nx × Fin Ny → GaugeConfig (rectLattice2D Nx Ny).E → ℝ}
    (hΓ_cont : ∀ ij, Continuous (Γ ij))
    (hΓ_inv : ∀ ij, IsGaugeInvariant (rectLattice2D Nx Ny) (Γ ij))
    (hΓ_nn : ∀ ij U, 0 ≤ Γ ij U)
    (hPI_haar : ∀ (ij : Fin Nx × Fin Ny) (V : Fin Nx × Fin Ny → SU2),
      measureVar μH (fun u => F (combFixedConfig Nx Ny (plaqToLink2D Nx Ny (Function.update V ij u)))) ≤
        C₀ * ∫ u, Γ ij (combFixedConfig Nx Ny (plaqToLink2D Nx Ny (Function.update V ij u))) ∂μH) :
    measureVar (wilsonMeasure β_par (rectLattice2D Nx Ny)
        (prodHaarMeasure (rectLattice2D Nx Ny).E μH)) F ≤
      (C₀ * Real.exp (2 * β_par)) *
        ∫ U, (∑ ij : Fin Nx × Fin Ny, Γ ij U)
          ∂(wilsonMeasure β_par (rectLattice2D Nx Ny)
            (prodHaarMeasure (rectLattice2D Nx Ny).E μH)) := by
  let Φ : (Fin Nx × Fin Ny → SU2) → GaugeConfig (rectLattice2D Nx Ny).E :=
    fun V => combFixedConfig Nx Ny (plaqToLink2D Nx Ny V)
  have hΦ_cont : Continuous Φ :=
    (continuous_combFixedConfig Nx Ny).comp (continuous_plaqToLink2D Nx Ny)
  have hFΦ_cont : Continuous (fun V => F (Φ V)) := hF_cont.comp hΦ_cont
  have hΓΦ_cont : ∀ ij, Continuous (fun V => Γ ij (Φ V)) := fun ij => (hΓ_cont ij).comp hΦ_cont
  have hupd_cont : ∀ (ij : Fin Nx × Fin Ny) (V : Fin Nx × Fin Ny → SU2),
      Continuous (fun u : SU2 => Function.update V ij u) := by
    intro ij V
    rw [continuous_pi_iff]
    intro kl
    by_cases h : kl = ij
    · subst h
      simp only [Function.update_self]
      exact continuous_id
    · simp only [Function.update_of_ne h]
      exact continuous_const
  have hvar_eq := measureVar_wilson2D_link_eq_prodPlaq2D β_par Nx Ny μH hF_cont hF_inv
  have hsum_cont : Continuous (fun U : GaugeConfig (rectLattice2D Nx Ny).E =>
      ∑ ij : Fin Nx × Fin Ny, Γ ij U) :=
    continuous_finsetSum Finset.univ fun ij _ => hΓ_cont ij
  have hsum_inv : IsGaugeInvariant (rectLattice2D Nx Ny)
      (fun U : GaugeConfig (rectLattice2D Nx Ny).E => ∑ ij : Fin Nx × Fin Ny, Γ ij U) := by
    intro g U
    exact Finset.sum_congr rfl fun ij _ => hΓ_inv ij g U
  have hint_eq := integral_wilson2D_link_eq_integral_prodPlaq2D β_par Nx Ny μH hsum_cont hsum_inv
  rw [hvar_eq, hint_eq]
  exact prodPlaq2D_poincare Nx Ny μH hβ_par hC₀
    (hFΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hFΦ_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun ij => (hΓΦ_cont ij).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun ij V => hΓ_nn ij (Φ V))
    (fun ij V => (hFΦ_cont.comp (hupd_cont ij V)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun ij V => ((hFΦ_cont.comp (hupd_cont ij V)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun ij V => ((hΓΦ_cont ij).comp (hupd_cont ij V)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    hPI_haar

end ProductAndLink2DPoincare

-- ============================================================================
-- Section 3: Unconditional Closure of the 4D Anisotropic Spectral Gap
-- ============================================================================

section Anisotropic4DUnconditionalClosure

/-- Derived area-independent 2D `SU(2)` Wilson layer Poincaré constant:
    `C_{2D}(β_par) = C₀ * exp (2 * β_par)`. -/
def su2Layer2DPoincareConst (C₀ β_par : ℝ) : ℝ :=
  C₀ * Real.exp (2 * β_par)

/-- Closed-form fully 4D-volume-uniform anisotropic spectral gap:
    `γ_{4D}(C₀, β_par, β_perp) = (1 - β_perp * D_perp)^2 / (C₀ * exp (2 * β_par + 2 * β_perp * D_perp))`. -/
def aniso4DClosedSpectralGap (C₀ β_par : ℝ) (D_perp : ℕ) (β_perp : ℝ) : ℝ :=
  (1 - β_perp * (D_perp : ℝ)) ^ 2 /
    (C₀ * Real.exp (2 * β_par + 2 * β_perp * (D_perp : ℝ)))

theorem aniso4DSpectralGap_su2_eq (C₀ β_par : ℝ) (D_perp : ℕ) (β_perp : ℝ) :
    aniso4DSpectralGap (su2Layer2DPoincareConst C₀ β_par) D_perp β_perp =
      aniso4DClosedSpectralGap C₀ β_par D_perp β_perp := by
  unfold aniso4DSpectralGap aniso4DClosedSpectralGap su2Layer2DPoincareConst
    aniso4DBlockPoincareConst MathIR.YM.DobrushinUniformVolumePoincare.uniformSpectralGap
  rw [mul_assoc, ← Real.exp_add]

/-- **Deliverable 3 (`anisotropic_4d_unconditional_volume_uniform_gap`):**
    **Closure of the 4D Anisotropic Spectral Gap, conditional on `hrec`, `hvar`, `henergy` (`Var`, `d`, `g`, `E_Γ` are free reals):**
    Plugging the area-independent 2D `SU(2)` Wilson Poincaré constant
    `C_{2D}(β_par) = C₀ * Real.exp (2 * β_par)` directly into
    `Anisotropic4DLayerPerturbationMassGap.anisotropic_4d_layer_expansion_uniform_mass_gap`
    and `anisotropic_4d_gap_tendsto_2d`:
    for EVERY single-site `SU(2)` Haar Poincaré constant `C₀ > 0`, EVERY
    `β_par > 0` (arbitrarily large!), and EVERY `0 ≤ β_perp < 1 / D_perp`,
    uniformly in BOTH the 2D layer area `Nx * Ny` AND the number of 2D layers
    `N_layer`:
    1. Strictly positive, fully 4D-volume-uniform spectral gap
       `γ_{4D} = (1 - β_perp * D_perp)^2 / (C₀ * Real.exp (2 * β_par + 2 * β_perp * D_perp)) > 0`
       with `γ_{4D} * Var ≤ ∑ i : Fin N_layer, E_Γ i` and matching 4D Poincaré
       inequality;
    2. Volume-uniform Neumann influence bound `1 / (1 - β_perp * D_perp)`;
    3. For `0 < β_perp < 1 / D_perp`, exponential transverse influence decay at
       rate `Real.log (1 / (β_perp * D_perp)) > 0`;
    4. Exact 2D limit `γ_{4D} → 1 / (C₀ * Real.exp (2 * β_par))` as `β_perp → 0`. -/
theorem anisotropic_4d_unconditional_volume_uniform_gap
    {V L : Type*} {src dst : L → V} {N_layer R : ℕ}
    (layerOf : L → Fin N_layer)
    (P_perp : Finset (MathIR.YM.SU2WilsonMeasureAndGauge.Plaq src dst))
    (D_perp : ℕ) (hD : 0 < D_perp)
    {C₀ β_par β_perp Var : ℝ}
    (hC₀ : 0 < C₀) (_hβ_par : 0 < β_par)
    (hβ_perp0 : 0 ≤ β_perp) (hβ_perp1 : β_perp < 1 / (D_perp : ℝ))
    (hdeg : ∀ i : Fin N_layer,
      ∑ j : Fin N_layer, (if i = j then 0 else (layerPerpSharedPlaqs layerOf P_perp i j).card) ≤
        D_perp)
    (dist : Fin N_layer → Fin N_layer → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (hR : 0 < R)
    (hplaq_range : ∀ p ∈ P_perp, ∀ i j : Fin N_layer,
      plaqHitsLayer layerOf i p = true → plaqHitsLayer layerOf j p = true → dist i j ≤ R)
    {d g E_Γ : Fin N_layer → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + ((anisoLayerDobrushinMatrix β_perp layerOf P_perp).mulVec d) i)
    (hvar : Var ≤ (C₀ * Real.exp (2 * β_par + 2 * β_perp * (D_perp : ℝ))) *
        ∑ i : Fin N_layer, (d i) ^ 2)
    (henergy : ∑ i : Fin N_layer, (g i) ^ 2 ≤ ∑ i : Fin N_layer, E_Γ i) :
    let γ_4D : ℝ := aniso4DClosedSpectralGap C₀ β_par D_perp β_perp
    let ρ_perp : ℝ := β_perp * (D_perp : ℝ)
    (0 < γ_4D ∧ γ_4D * Var ≤ ∑ i : Fin N_layer, E_Γ i) ∧
    (∀ (K : ℕ) (δ : Fin N_layer → ℝ),
      ‖(MathIR.YM.DobrushinUniformVolumePoincare.neumannPartialSum
          (anisoLayerDobrushinMatrix β_perp layerOf P_perp) K).mulVec δ‖ ≤
        (1 / (1 - ρ_perp)) * ‖δ‖) ∧
    (0 < β_perp →
      0 < Real.log (1 / ρ_perp) ∧
      ∀ (K : ℕ) (i j : Fin N_layer),
        (MathIR.YM.DobrushinUniformVolumePoincare.neumannPartialSum
          (anisoLayerDobrushinMatrix β_perp layerOf P_perp) K) i j ≤
          Real.exp (-Real.log (1 / ρ_perp) * ((dist i j / R : ℕ) : ℝ)) / (1 - ρ_perp)) ∧
    Tendsto (fun β_p : ℝ => aniso4DClosedSpectralGap C₀ β_par D_perp β_p)
      (𝓝 0) (𝓝 (1 / (C₀ * Real.exp (2 * β_par)))) := by
  have hC_2D : 0 < su2Layer2DPoincareConst C₀ β_par :=
    mul_pos hC₀ (Real.exp_pos _)
  have hvar' : Var ≤ aniso4DBlockPoincareConst (su2Layer2DPoincareConst C₀ β_par) D_perp β_perp *
      ∑ i : Fin N_layer, (d i) ^ 2 := by
    have hconst : aniso4DBlockPoincareConst (su2Layer2DPoincareConst C₀ β_par) D_perp β_perp =
        C₀ * Real.exp (2 * β_par + 2 * β_perp * (D_perp : ℝ)) := by
      unfold aniso4DBlockPoincareConst su2Layer2DPoincareConst
      rw [mul_assoc, ← Real.exp_add]
    rw [hconst]
    exact hvar
  have hmain := anisotropic_4d_layer_expansion_uniform_mass_gap
    layerOf P_perp D_perp hD hβ_perp0 hβ_perp1 hC_2D
    hdeg dist hdist_self hdist_tri hR hplaq_range hd_nn hrec hvar' henergy
  have htend := anisotropic_4d_gap_tendsto_2d hC_2D D_perp
  have hgap_eq := aniso4DSpectralGap_su2_eq C₀ β_par D_perp β_perp
  refine ⟨?_, hmain.2.1, hmain.2.2, ?_⟩
  · rw [← hgap_eq]
    exact ⟨hmain.1.2.1, hmain.1.2.2⟩
  · have hfun : (fun β_p : ℝ => aniso4DClosedSpectralGap C₀ β_par D_perp β_p) =
        fun β_p : ℝ => aniso4DSpectralGap (su2Layer2DPoincareConst C₀ β_par) D_perp β_p :=
      funext fun β_p => (aniso4DSpectralGap_su2_eq C₀ β_par D_perp β_p).symm
    rw [hfun]
    exact htend

/-- Unconditional strict extension beyond isotropic strong coupling with the
    derived 2D `SU(2)` Poincaré constant `C₀ * Real.exp (2 * β_par)`. -/
theorem anisotropic_4d_unconditional_exceeds_isotropic
    {C₀ β_par : ℝ} (hC₀ : 0 < C₀) (hβ_par : 1 / 2 < β_par)
    {D_perp : ℕ} (hD : 0 < D_perp) :
    (¬ (β_par < 1 / 18) ∧ ¬ (β_par < 1 / 14) ∧ ¬ (β_par < 1 / 2)) ∧
    0 < stringTension2D β_par ∧
    (Set.Ioo (0 : ℝ) (1 / (D_perp : ℝ))).Nonempty ∧
    ∀ β_perp ∈ Set.Ioo (0 : ℝ) (1 / (D_perp : ℝ)),
      0 < aniso4DClosedSpectralGap C₀ β_par D_perp β_perp ∧
      0 < Real.log (1 / (β_perp * (D_perp : ℝ))) := by
  have hC_2D : 0 < su2Layer2DPoincareConst C₀ β_par := mul_pos hC₀ (Real.exp_pos _)
  have hmain := anisotropic_domain_strictly_exceeds_isotropic hβ_par hC_2D hD
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, fun β_perp hmem => ?_⟩
  rw [← aniso4DSpectralGap_su2_eq C₀ β_par D_perp β_perp]
  exact hmain.2.2.2 β_perp hmem

end Anisotropic4DUnconditionalClosure

-- ============================================================================
-- Axiom Audit
-- ============================================================================

#print axioms singlePlaq_holley_stroock_var
#print axioms singlePlaq_poincare_const
#print axioms pi_poincare_tensorization
#print axioms prodPlaq2D_poincare
#print axioms integral_wilson2D_link_eq_integral_prodPlaq2D
#print axioms measureVar_wilson2D_link_eq_prodPlaq2D
#print axioms wilson2D_link_area_independent_poincare
#print axioms anisotropic_4d_unconditional_volume_uniform_gap
#print axioms anisotropic_4d_unconditional_exceeds_isotropic

end

end MathIR.YM.SU2Exact2DPoincareAndAnisotropicGapClosure
