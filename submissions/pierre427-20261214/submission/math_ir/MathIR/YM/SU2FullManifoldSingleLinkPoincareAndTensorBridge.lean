/- U(1)-FILTER AUDIT (2026-12-02) alignment note (lane L5a, 2026-12-03): `proofs/audits/YM_U1_FILTER_AUDIT_2026_12_02.md` §3
   classes this module "P": a Holley–Stroock constant `(4/3) e^{12β}` that grows exponentially in `β`. "Volume-independent" means tensorization over a product measure, not over the coupled Wilson measure.
   Read its "volume-uniform", "unconditional" and "non-Abelian" wording in that light. -/
/-
  MathIR/YM/SU2FullManifoldSingleLinkPoincareAndTensorBridge.lean
  ---------------------------------------------------------------
  Unconditional Full-Manifold `SU(2)` Single-Link Conditional Wilson Measure,
  Volume-Independent Holley–Stroock Poincaré Inequality (`C_1link(β) = (4/3) exp(12 β)`),
  Exponential Large-Field Tail Bound, and Exact Product-Measure Efron–Stein / Glauber
  Tensorization on `spatialTorus3D L` (`Lean 4.32.0`, targeted Mathlib imports only).

  What IS formally proved (kernel-checked, zero `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`,
  standard axioms `[propext, Classical.choice, Quot.sound]` only):

  1. **Section 1 — Unconditional Full-Manifold `SU(2)` Single-Link Conditional Wilson Measure:**
     - `singleLinkWilsonMeasure r R`: exact 1-link conditional Wilson probability measure on
       the entire compact group `SU2Mat` (both small-field and large-field regions included),
       `dμ_{r, R}(u) = Z(r)⁻¹ * exp(r * halfReTr (u * R⁻¹)) dsu2Haar(u)`, proved equal to
       `su2WilsonCondMeasure 1 r R`.
     - `singleLinkWilsonZ_eq_one` & `singleLinkWilsonZ_pos`: exact right-translation invariance
       `Z(r, R) = Z(r, 1) > 0`.
     - `singleLinkWilsonMeasure_map_mul_inv`: exact centralization
       `Measure.map (fun u => u * R⁻¹) (singleLinkWilsonMeasure r R) = singleLinkWilsonMeasure r 1`.
     - `singleLinkWilsonWeight_bounds`: exact global density-ratio bounds
       `exp(-r) ≤ singleLinkWilsonWeight r R u ≤ exp(r)` on all of `SU2Mat` for `r ≥ 0`.

  2. **Section 2 — Full-Manifold Single-Link `SU(2)` Poincaré Inequality & Large-Field Tail:**
     - `su2CasimirEigenvalue_ge_three_fourths`: exact Casimir eigenvalue lower bound
       `C_2(n) = n(n + 2) / 4 ≥ 3 / 4` for all `n ≥ 1`.
     - `singleLinkWilsonMeasure_poincare_casimir` & `singleLinkWilsonMeasure_poincare_s3`:
       unconditional full-manifold Poincaré inequality on all of `SU2Mat` for every `r ≥ 0`,
       `R : SU2Mat`, and every `ContDiff ℝ 2` observable `f : (Fin 4 → ℝ) → ℝ` (non-radial
       included), with zero spatial volume `L` dependence:
         `Var_{μ_{r, R}}(f) ≤ (4 / 3) * exp(2 * r) * E_{μ_{r, R}}[su2CasimirGradSq f]`
       (and the unit-`S³` normalization `(1 / 3) * exp(2 * r) * E_{μ_{r, R}}[su2GradSq f]`),
       derived directly from `holleyStroock_poincare_stability` and
       `GaussianAndS3FullPoincare.su2_full_nonradial_poincare_sharp`.
     - `singleLinkWilsonMeasure_class_poincare_casimir`: finite `SU(2)` character-span class
       observable version directly from `su2_s3_class_poincare_exact` and `su2Char`.
     - `singleLinkWilsonMeasure_small_add_large_eq_one` &
       `singleLinkWilsonMeasure_largeField_tail_le`: exact small-field / large-field partition
       and unconditional exponential tail bound on all of `SU2Mat` with zero `L` dependence:
       for all `r ≥ 0`, `R : SU2Mat`, and `0 < ε ≤ 2`,
         `μ_{r, R}({u | 1 - halfReTr (u * R⁻¹) ≥ ε}) ≤ (4 * π / (ε * √ε)) * exp(-(ε / 2) * r)`.

  3. **Section 3 — Exact 6-Staple Reduction & Product-Measure Efron–Stein Tensorization on
     `spatialTorus3D L`:**
     - `sixStapleCondMeasure_eq_singleLinkWilsonMeasure` &
       `sixStapleCondMeasure_poincare_casimir`: using `sixStaple_sum_eq_resultant`
       (`0 ≤ r_e ≤ 6 * β`), every 6-staple single-link conditional law on `SU2Mat` satisfies
       the unconditional full-manifold Poincaré inequality with volume-independent constant
       `C_1link(β) = (4 / 3) * exp(12 * β)` (and `(1 / 3) * exp(12 * β)` in unit-`S³` norm)
       globally for all `β ≥ 0`.
     - `efronStein_product_tensorization_fin` & `efronStein_product_tensorization`: exact
       product-measure Efron–Stein / Glauber variance tensorization for any finite index type
       `ι` and arbitrary family of single-site probability measures `μ : ι → Measure Ω`:
         `Var_{∏ μ_i}(f) ≤ ∑ i : ι, E_{∏ μ_j}[Var_{μ_i}(f(Function.update x i ·))]`.
     - `spatialTorus3D_product_singleLinkWilson_poincare_casimir`: instantiating Efron–Stein
       tensorization on `(spatialTorus3D L).Edge`, any product of single-link Wilson conditional
       measures with resultant strengths `0 ≤ r e ≤ 6 * β` satisfies the volume-independent
       Poincaré inequality on all of `SU2Mat^{(spatialTorus3D L).Edge}` with constant
       `C_1link(β) = (4 / 3) * exp(12 * β)` (zero `3 L³` blowup).

  what_it_does_not_establish:
  - Does NOT upgrade the single-link `exp(12 * β)` Holley–Stroock constant to `O(β⁻¹)` globally
    on all of `SU(2)` (controlling the `r ≫ 1` large-field exit barrier on `S³` without
    `exp(2 * r)` remains open).
  - Does NOT tensorize across *coupled* links at weak coupling `β ≫ 1` (Dobrushin /
    Otto–Reznikoff interdependence on `threeSliceLaw E` for `β ≫ 1` remains open; Section 3
    tensorizes *product* measures of single-link conditional laws).
  - Does NOT construct the continuum 4D `SU(2)` Yang–Mills theory or prove the mass gap.
  - Makes no claim about `src/mlx2/` runtime code.

  classification: derived_lemma (full-manifold single-link SU(2) Wilson conditional measure,
    centralization, Holley-Stroock Poincare inequality, exponential large-field tail, 6-staple
    reduction, and product-measure Efron-Stein tensorization on spatialTorus3D L).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2WeylCharacterBridge
import MathIR.YM.SU2HaarWeylPushforwardBridge
import MathIR.YM.SU2S3ExactPoincareSpectralGap
import MathIR.YM.GaussianAndS3FullPoincareBridge
import MathIR.YM.SU2ProductPoincareAndWilsonBridge
import MathIR.YM.SU2ChartConvexPinnedPoincareAndAnchorGapBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Set Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2S3ExactPoincareSpectralGap
open MathIR.YM.GaussianAndS3FullPoincare
open MathIR.YM.S3PoincareTensorization
open MathIR.YM.SU2ProductPoincareAndWilson
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU2ChartConvexPinnedPoincareAndAnchorGap
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2TwoNeighborPinnedHessianConvexity

namespace MathIR.YM.SU2FullManifoldSingleLinkPoincareAndTensor

noncomputable section

-- ============================================================================
-- Section 1: Unconditional Full-Manifold SU(2) Single-Link Conditional Wilson Measure
-- ============================================================================

section SingleLinkWilsonMeasure

/-- Unnormalized full-manifold single-link Wilson Boltzmann weight on `SU2Mat`:
    `w_{r, R}(u) = exp (r * halfReTr (u * R⁻¹))`. -/
def singleLinkWilsonWeight (r : ℝ) (R u : SU2Mat) : ℝ :=
  Real.exp (r * halfReTr (u * R⁻¹))

/-- Partition function of the single-link Wilson measure on `SU2Mat`:
    `Z(r, R) = ∫ u, exp (r * halfReTr (u * R⁻¹)) ∂su2Haar`. -/
def singleLinkWilsonZ (r : ℝ) (R : SU2Mat) : ℝ :=
  ∫ u, singleLinkWilsonWeight r R u ∂su2Haar

/-- Exact full-manifold single-link conditional Wilson probability measure on `SU2Mat`:
    `dμ_{r, R}(u) = Z(r, R)⁻¹ * exp (r * halfReTr (u * R⁻¹)) dsu2Haar(u)`. -/
def singleLinkWilsonMeasure (r : ℝ) (R : SU2Mat) : Measure SU2Mat :=
  reweightedMeasure su2Haar (singleLinkWilsonWeight r R)

lemma singleLinkWilsonWeight_eq_su2WilsonWeight (r : ℝ) (R u : SU2Mat) :
    singleLinkWilsonWeight r R u = su2WilsonWeight 1 r R u := by
  unfold singleLinkWilsonWeight su2WilsonWeight
  rw [one_mul]

lemma singleLinkWilsonZ_eq_su2WilsonPartition (r : ℝ) (R : SU2Mat) :
    singleLinkWilsonZ r R = su2WilsonPartition 1 r R := by
  unfold singleLinkWilsonZ su2WilsonPartition
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  exact singleLinkWilsonWeight_eq_su2WilsonWeight r R u

/-- Identification of `singleLinkWilsonMeasure r R` with `su2WilsonCondMeasure 1 r R`. -/
theorem singleLinkWilsonMeasure_eq_su2WilsonCondMeasure (r : ℝ) (R : SU2Mat) :
    singleLinkWilsonMeasure r R = su2WilsonCondMeasure 1 r R := by
  unfold singleLinkWilsonMeasure reweightedMeasure su2WilsonCondMeasure
  have hZ : (∫ u, singleLinkWilsonWeight r R u ∂su2Haar) = su2WilsonPartition 1 r R :=
    singleLinkWilsonZ_eq_su2WilsonPartition r R
  have hw : singleLinkWilsonWeight r R = su2WilsonWeight 1 r R :=
    funext (singleLinkWilsonWeight_eq_su2WilsonWeight r R)
  rw [hZ, hw]

lemma continuous_singleLinkWilsonWeight (r : ℝ) (R : SU2Mat) :
    Continuous (singleLinkWilsonWeight r R) := by
  unfold singleLinkWilsonWeight
  exact Real.continuous_exp.comp
    (continuous_const.mul (continuous_halfReTr.comp (continuous_mul_const R⁻¹)))

lemma measurable_singleLinkWilsonWeight (r : ℝ) (R : SU2Mat) :
    Measurable (singleLinkWilsonWeight r R) :=
  (continuous_singleLinkWilsonWeight r R).measurable

/-- Exact global bound `|halfReTr u| ≤ 1` for every `u ∈ SU2Mat`. -/
theorem abs_halfReTr_le_one (u : SU2Mat) : |halfReTr u| ≤ 1 := by
  have h0 : halfReTr u = (su2ToS3 u).1 0 := halfReTr_eq_coord0 u
  have hnorm : (su2ToS3 u).1 0 ^ 2 + (su2ToS3 u).1 1 ^ 2 +
      (su2ToS3 u).1 2 ^ 2 + (su2ToS3 u).1 3 ^ 2 = 1 := (su2ToS3 u).2
  have hsq : (halfReTr u) ^ 2 ≤ 1 := by
    rw [h0]
    nlinarith [sq_nonneg ((su2ToS3 u).1 1), sq_nonneg ((su2ToS3 u).1 2),
      sq_nonneg ((su2ToS3 u).1 3)]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Exact global density-ratio bounds on all of `SU2Mat`:
    for any `r ≥ 0`, `R : SU2Mat`, and `u : SU2Mat`,
    `exp (-r) ≤ singleLinkWilsonWeight r R u ≤ exp r`. -/
theorem singleLinkWilsonWeight_bounds {r : ℝ} (hr : 0 ≤ r) (R u : SU2Mat) :
    Real.exp (-r) ≤ singleLinkWilsonWeight r R u ∧
    singleLinkWilsonWeight r R u ≤ Real.exp r := by
  have habs := abs_le.mp (abs_halfReTr_le_one (u * R⁻¹))
  unfold singleLinkWilsonWeight
  constructor
  · exact Real.exp_le_exp.mpr (by nlinarith)
  · exact Real.exp_le_exp.mpr (by nlinarith)

/-- **Exact Right-Translation Invariance of the Single-Link Partition Function:**
    `singleLinkWilsonZ r R = singleLinkWilsonZ r 1` for all `r : ℝ` and `R : SU2Mat`. -/
theorem singleLinkWilsonZ_eq_one (r : ℝ) (R : SU2Mat) :
    singleLinkWilsonZ r R = singleLinkWilsonZ r 1 := by
  rw [singleLinkWilsonZ_eq_su2WilsonPartition, singleLinkWilsonZ_eq_su2WilsonPartition,
    su2WilsonPartition_eq, su2WilsonPartition_eq]

/-- Strict positivity of `singleLinkWilsonZ r R` for all `r : ℝ` and `R : SU2Mat`. -/
theorem singleLinkWilsonZ_pos (r : ℝ) (R : SU2Mat) :
    0 < singleLinkWilsonZ r R := by
  rw [singleLinkWilsonZ_eq_su2WilsonPartition]
  exact su2WilsonPartition_pos 1 r R

/-- `singleLinkWilsonMeasure r R` is a probability measure on `SU2Mat` for all `r : ℝ`, `R : SU2Mat`. -/
instance isProbabilityMeasure_singleLinkWilsonMeasure (r : ℝ) (R : SU2Mat) :
    IsProbabilityMeasure (singleLinkWilsonMeasure r R) := by
  rw [singleLinkWilsonMeasure_eq_su2WilsonCondMeasure]
  infer_instance

/-- **Exact Centralization of the Single-Link Wilson Conditional Measure:**
    Right multiplication by `R⁻¹` pushes `singleLinkWilsonMeasure r R` forward to
    the identity-centered measure `singleLinkWilsonMeasure r 1`. -/
theorem singleLinkWilsonMeasure_map_mul_inv (r : ℝ) (R : SU2Mat) :
    Measure.map (fun u : SU2Mat => u * R⁻¹) (singleLinkWilsonMeasure r R) =
      singleLinkWilsonMeasure r 1 := by
  have hrot_meas : Measurable (fun u : SU2Mat => u * R⁻¹) :=
    (continuous_mul_const R⁻¹).measurable
  have hhaar_inv : Measure.map (fun u : SU2Mat => u * R⁻¹) su2Haar = su2Haar :=
    Measure.IsMulRightInvariant.map_mul_right_eq_self R⁻¹
  ext s hs
  rw [Measure.map_apply hrot_meas hs]
  unfold singleLinkWilsonMeasure reweightedMeasure
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    withDensity_apply _ (hrot_meas hs), withDensity_apply _ hs]
  have hZ : (∫ u, singleLinkWilsonWeight r R u ∂su2Haar) =
      ∫ u, singleLinkWilsonWeight r 1 u ∂su2Haar := singleLinkWilsonZ_eq_one r R
  rw [hZ]
  congr 1
  have h1 : ∀ u : SU2Mat,
      singleLinkWilsonWeight r R u = singleLinkWilsonWeight r 1 (u * R⁻¹) := fun u => by
    unfold singleLinkWilsonWeight
    simp
  simp_rw [h1]
  have hpull := setLIntegral_map (μ := su2Haar) hs
    (ENNReal.measurable_ofReal.comp (measurable_singleLinkWilsonWeight r 1)) hrot_meas
  rw [hhaar_inv] at hpull
  exact hpull.symm

end SingleLinkWilsonMeasure

-- ============================================================================
-- Section 2: Full-Manifold Single-Link SU(2) Poincaré Inequality & Large-Field Tail
-- ============================================================================

section SingleLinkPoincareAndTail

/-- Exact definitional equality between `centeredVar` and `probVariance`. -/
lemma centeredVar_eq_probVariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :
    centeredVar μ f = probVariance μ f := rfl

/-- Exact `SU(2)` Casimir eigenvalue `C_2(n) = n (n + 2) / 4` (`n = 2j ∈ ℕ`). -/
def su2CasimirEigenvalue (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + 2) / 4

/-- Exact spectral-gap lower bound `C_2(n) ≥ 3 / 4` for every nontrivial `SU(2)` irrep `n ≥ 1`. -/
theorem su2CasimirEigenvalue_ge_three_fourths {n : ℕ} (hn : 1 ≤ n) :
    (3 / 4 : ℝ) ≤ su2CasimirEigenvalue n := by
  unfold su2CasimirEigenvalue
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- Standard `su(2)` Casimir-normalized squared gradient `|∇_{SU(2)} f|² = (1 / 4) * su2GradSq f`
    corresponding to generators `X_a = (i / 2) σ_a` (with spectral gap `λ₁(SU(2)) = 3 / 4`). -/
def su2CasimirGradSq (f : (Fin 4 → ℝ) → ℝ) (u : Fin 4 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * su2GradSq f u

lemma su2CasimirGradSq_nonneg (f : (Fin 4 → ℝ) → ℝ) (u : Fin 4 → ℝ) :
    0 ≤ su2CasimirGradSq f u :=
  mul_nonneg (by positivity) (su2GradSq_nonneg f u)

/-- Exact continuity of `u ↦ su2GradSq f (su2ToS3 u).1` on `SU2Mat` for `ContDiff ℝ 2 f`. -/
lemma continuous_su2GradSq_on_SU2Mat {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun u : SU2Mat => su2GradSq f (su2ToS3 u).1) := by
  let F : (Fin 1 → (Fin 4 → ℝ)) → ℝ := fun x => f (x 0)
  have hF : ContDiff ℝ 2 F := hf.comp (contDiff_apply ℝ (Fin 4 → ℝ) 0)
  have hcont_prod : Continuous (fun U : Fin 1 → SU2Mat =>
      su2GradSq (fun v => F (Function.update (su2ToS3Vec U) 0 v)) (su2ToS3 (U 0)).1) :=
    continuous_su2GradSq_coord hF 0
  have hconst : Continuous (fun u : SU2Mat => (fun _ : Fin 1 => u)) :=
    continuous_pi fun _ => continuous_id
  have heq : (fun u : SU2Mat => su2GradSq f (su2ToS3 u).1) =
      (fun U : Fin 1 → SU2Mat =>
        su2GradSq (fun v => F (Function.update (su2ToS3Vec U) 0 v)) (su2ToS3 (U 0)).1) ∘
      (fun u : SU2Mat => (fun _ : Fin 1 => u)) := by
    funext u
    simp only [Function.comp_apply, F, Function.update_self]
  rw [heq]
  exact hcont_prod.comp hconst

/-- Exact full-manifold `su2Haar` Poincaré inequality in `su(2)` Casimir normalization (`λ₁ = 3 / 4`):
    `Var_{su2Haar}(f) ≤ (4 / 3) * E_{su2Haar}[su2CasimirGradSq f]`. -/
theorem su2Haar_poincare_casimir {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    centeredVar su2Haar (fun u => f (su2ToS3 u).1) ≤
      (4 / 3 : ℝ) * ∫ u, su2CasimirGradSq f (su2ToS3 u).1 ∂su2Haar := by
  have hsharp := su2_full_nonradial_poincare_sharp hf
  rw [centeredVar_eq_probVariance]
  unfold su2CasimirGradSq
  rw [integral_const_mul]
  linarith

/-- **Headline Theorem 1 — Unconditional Full-Manifold Single-Link `SU(2)` Poincaré Inequality
    (Casimir Normalization, Zero Spatial Volume `L` Dependence):**
    For EVERY resultant strength `r ≥ 0`, EVERY reference element `R : SU2Mat`, and EVERY
    `ContDiff ℝ 2` observable `f : (Fin 4 → ℝ) → ℝ` (arbitrary non-radial function on `SU(2) ≅ S³`),
    `Var_{μ_{r, R}}(f) ≤ ((4 / 3) * exp (2 * r)) * E_{μ_{r, R}}[su2CasimirGradSq f]`. -/
theorem singleLinkWilsonMeasure_poincare_casimir {r : ℝ} (hr : 0 ≤ r) (R : SU2Mat)
    {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    centeredVar (singleLinkWilsonMeasure r R) (fun u => f (su2ToS3 u).1) ≤
      ((4 / 3 : ℝ) * Real.exp (2 * r)) *
        ∫ u, su2CasimirGradSq f (su2ToS3 u).1 ∂(singleLinkWilsonMeasure r R) := by
  have hcont_f : Continuous (fun u : SU2Mat => f (su2ToS3 u).1) :=
    hf.continuous.comp continuous_su2ToS3_val
  have hf_lp : MemLp (fun u : SU2Mat => f (su2ToS3 u).1) 2 su2Haar :=
    hcont_f.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcont_G : Continuous (fun u : SU2Mat => su2CasimirGradSq f (su2ToS3 u).1) :=
    continuous_const.mul (continuous_su2GradSq_on_SU2Mat hf)
  have hG_int : Integrable (fun u : SU2Mat => su2CasimirGradSq f (su2ToS3 u).1) su2Haar :=
    hcont_G.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hhs := holleyStroock_poincare_stability su2Haar
    (w := singleLinkWilsonWeight r R)
    (f := fun u => f (su2ToS3 u).1)
    (G := fun u => su2CasimirGradSq f (su2ToS3 u).1)
    (m := Real.exp (-r)) (M := Real.exp r) (C₀ := (4 / 3 : ℝ))
    (measurable_singleLinkWilsonWeight r R)
    (Real.exp_pos (-r)) (by positivity)
    (fun u => (singleLinkWilsonWeight_bounds hr R u).1)
    (fun u => (singleLinkWilsonWeight_bounds hr R u).2)
    hf_lp
    (fun u => su2CasimirGradSq_nonneg f (su2ToS3 u).1)
    hG_int
    (su2Haar_poincare_casimir hf)
  have hratio : Real.exp r / Real.exp (-r) * (4 / 3 : ℝ) = (4 / 3 : ℝ) * Real.exp (2 * r) := by
    rw [← Real.exp_sub]
    have hsub : r - -r = 2 * r := by ring
    rw [hsub]
    ring
  rw [hratio] at hhs
  exact hhs

/-- **Sharp Unit-`S³` Normalization of the Full-Manifold Single-Link `SU(2)` Poincaré Inequality:**
    For EVERY `r ≥ 0`, `R : SU2Mat`, and `ContDiff ℝ 2 f`,
    `Var_{μ_{r, R}}(f) ≤ ((1 / 3) * exp (2 * r)) * E_{μ_{r, R}}[su2GradSq f]`. -/
theorem singleLinkWilsonMeasure_poincare_s3 {r : ℝ} (hr : 0 ≤ r) (R : SU2Mat)
    {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    centeredVar (singleLinkWilsonMeasure r R) (fun u => f (su2ToS3 u).1) ≤
      ((1 / 3 : ℝ) * Real.exp (2 * r)) *
        ∫ u, su2GradSq f (su2ToS3 u).1 ∂(singleLinkWilsonMeasure r R) := by
  have h := singleLinkWilsonMeasure_poincare_casimir hr R hf
  unfold su2CasimirGradSq at h
  rw [integral_const_mul] at h
  linarith

/-- **Finite `SU(2)` Character-Span Class-Observable Poincaré Inequality on `singleLinkWilsonMeasure r R`:**
    Using exact character orthogonality (`su2Char_orthogonality`) and Casimir gap `C_2(n) ≥ 3/4`
    via `su2_s3_class_poincare_exact`, every finite character-span class observable
    `u ↦ su2CharCombo N a (arccos (halfReTr u))` satisfies
    `Var_{μ_{r, R}}(f) ≤ ((4 / 3) * exp (2 * r)) * E_{μ_{r, R}}[(1/4) * (f')²]`
    with zero `L` dependence. -/
theorem singleLinkWilsonMeasure_class_poincare_casimir {r : ℝ} (hr : 0 ≤ r) (R : SU2Mat)
    (N : ℕ) (a : ℕ → ℝ) :
    centeredVar (singleLinkWilsonMeasure r R)
      (fun u => su2CharCombo N a (Real.arccos (halfReTr u))) ≤
      ((4 / 3 : ℝ) * Real.exp (2 * r)) *
        ∫ u, (1 / 4 : ℝ) * (su2CharComboDeriv N a (Real.arccos (halfReTr u))) ^ 2
          ∂(singleLinkWilsonMeasure r R) := by
  let f : SU2Mat → ℝ := fun u => su2CharCombo N a (Real.arccos (halfReTr u))
  let G : SU2Mat → ℝ := fun u => (1 / 4 : ℝ) * (su2CharComboDeriv N a (Real.arccos (halfReTr u))) ^ 2
  have hcont_combo : Continuous (su2CharCombo N a) := by
    unfold su2CharCombo
    exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_su2Char n)
  have hcont_deriv : Continuous (su2CharComboDeriv N a) := by
    unfold su2CharComboDeriv
    exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_su2CharDeriv n)
  have hcont_f : Continuous f :=
    hcont_combo.comp (Real.continuous_arccos.comp continuous_halfReTr)
  have hcont_G : Continuous G :=
    continuous_const.mul ((hcont_deriv.comp (Real.continuous_arccos.comp continuous_halfReTr)).pow 2)
  have hf_lp : MemLp f 2 su2Haar :=
    hcont_f.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG_int : Integrable G su2Haar :=
    hcont_G.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean_haar : ∫ u, f u ∂su2Haar = su2WeylAvg (su2CharCombo N a) := by
    have h := su2Haar_integral_halfReTr_eq_su2WeylAvg (f := fun x => su2CharCombo N a (Real.arccos x))
      (hcont_combo.comp Real.continuous_arccos)
    rw [h]
    unfold su2WeylAvg
    congr 1
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    dsimp only
    rw [Real.arccos_cos hθ.1 hθ.2]
  have hvar_haar : centeredVar su2Haar f = su2WeylVar (su2CharCombo N a) := by
    unfold centeredVar su2WeylVar
    rw [hmean_haar]
    have h := su2Haar_integral_halfReTr_eq_su2WeylAvg
      (f := fun x => (su2CharCombo N a (Real.arccos x) - su2WeylAvg (su2CharCombo N a)) ^ 2)
      (((hcont_combo.comp Real.continuous_arccos).sub continuous_const).pow 2)
    rw [h]
    unfold su2WeylAvg
    congr 1
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    dsimp only
    rw [Real.arccos_cos hθ.1 hθ.2]
  have hG_haar : ∫ u, G u ∂su2Haar = (1 / 4 : ℝ) * su2DirichletEnergy (su2CharComboDeriv N a) := by
    unfold G su2DirichletEnergy
    rw [integral_const_mul]
    congr 1
    have h := su2Haar_integral_halfReTr_eq_su2WeylAvg
      (f := fun x => (su2CharComboDeriv N a (Real.arccos x)) ^ 2)
      ((hcont_deriv.comp Real.continuous_arccos).pow 2)
    rw [h]
    unfold su2WeylAvg
    congr 1
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    dsimp only
    rw [Real.arccos_cos hθ.1 hθ.2]
  have hpoinc₀ : centeredVar su2Haar f ≤ (4 / 3 : ℝ) * ∫ u, G u ∂su2Haar := by
    rw [hvar_haar, hG_haar]
    linarith [su2_s3_class_poincare_exact N a]
  have hhs := holleyStroock_poincare_stability su2Haar
    (w := singleLinkWilsonWeight r R) (f := f) (G := G)
    (m := Real.exp (-r)) (M := Real.exp r) (C₀ := (4 / 3 : ℝ))
    (measurable_singleLinkWilsonWeight r R)
    (Real.exp_pos (-r)) (by positivity)
    (fun u => (singleLinkWilsonWeight_bounds hr R u).1)
    (fun u => (singleLinkWilsonWeight_bounds hr R u).2)
    hf_lp
    (fun u => mul_nonneg (by positivity) (sq_nonneg _))
    hG_int
    hpoinc₀
  have hratio : Real.exp r / Real.exp (-r) * (4 / 3 : ℝ) = (4 / 3 : ℝ) * Real.exp (2 * r) := by
    rw [← Real.exp_sub]
    have hsub : r - -r = 2 * r := by ring
    rw [hsub]
    ring
  rw [hratio] at hhs
  exact hhs

-- ---- Exact Small-Field / Large-Field Decomposition & Exponential Tail on SU2Mat ----

/-- Single-link small-field event `{u ∈ SU(2) | 1 - halfReTr (u * R⁻¹) < ε}`. -/
def singleLinkSmallFieldEvent (R : SU2Mat) (ε : ℝ) : Set SU2Mat :=
  {u : SU2Mat | 1 - halfReTr (u * R⁻¹) < ε}

/-- Single-link large-field complement event `{u ∈ SU(2) | ε ≤ 1 - halfReTr (u * R⁻¹)}`. -/
def singleLinkLargeFieldEvent (R : SU2Mat) (ε : ℝ) : Set SU2Mat :=
  {u : SU2Mat | ε ≤ 1 - halfReTr (u * R⁻¹)}

lemma measurableSet_singleLinkLargeFieldEvent (R : SU2Mat) (ε : ℝ) :
    MeasurableSet (singleLinkLargeFieldEvent R ε) := by
  have hm : Measurable (fun u : SU2Mat => 1 - halfReTr (u * R⁻¹)) :=
    measurable_const.sub (measurable_halfReTr.comp (continuous_mul_const R⁻¹).measurable)
  exact hm measurableSet_Ici

lemma singleLinkLargeFieldEvent_eq_defectEvent (R : SU2Mat) (ε : ℝ) :
    singleLinkLargeFieldEvent R ε = su2DefectEvent R (1 - ε) := by
  ext u
  simp only [singleLinkLargeFieldEvent, su2DefectEvent, mem_setOf_eq]
  constructor <;> intro h <;> linarith

/-- **Exact Small-Field / Large-Field Probability Partition on `SU2Mat`:**
    `μ_{r, R}(smallField) + μ_{r, R}(largeField) = 1`. -/
theorem singleLinkWilsonMeasure_small_add_large_eq_one (r : ℝ) (R : SU2Mat) (ε : ℝ) :
    (singleLinkWilsonMeasure r R (singleLinkSmallFieldEvent R ε)).toReal +
      (singleLinkWilsonMeasure r R (singleLinkLargeFieldEvent R ε)).toReal = 1 := by
  have hcompl : singleLinkSmallFieldEvent R ε = (singleLinkLargeFieldEvent R ε)ᶜ := by
    ext u
    simp [singleLinkSmallFieldEvent, singleLinkLargeFieldEvent]
  rw [hcompl]
  have hmeas := measurableSet_singleLinkLargeFieldEvent R ε
  have hadd := measure_add_measure_compl (μ := singleLinkWilsonMeasure r R) hmeas
  rw [measure_univ] at hadd
  have hne1 : singleLinkWilsonMeasure r R (singleLinkLargeFieldEvent R ε) ≠ ⊤ :=
    measure_ne_top _ _
  have hne2 : singleLinkWilsonMeasure r R (singleLinkLargeFieldEvent R ε)ᶜ ≠ ⊤ :=
    measure_ne_top _ _
  have htoReal := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_one] at htoReal
  linarith

/-- **Headline Theorem 2 — Unconditional Exponential Large-Field Tail Bound on `SU2Mat`
    (Zero Spatial Volume `L` Dependence):**
    For ALL `r ≥ 0`, ALL `R : SU2Mat`, and ALL `0 < ε ≤ 2`,
    `μ_{r, R}({u | 1 - halfReTr (u * R⁻¹) ≥ ε}) ≤ (4 * π / (ε * √ε)) * exp (-(ε / 2) * r)`. -/
theorem singleLinkWilsonMeasure_largeField_tail_le {r ε : ℝ} (hr : 0 ≤ r)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 2) (R : SU2Mat) :
    (singleLinkWilsonMeasure r R (singleLinkLargeFieldEvent R ε)).toReal ≤
      (4 * Real.pi / (ε * Real.sqrt ε)) * Real.exp (-(ε / 2) * r) := by
  rw [singleLinkWilsonMeasure_eq_su2WilsonCondMeasure, singleLinkLargeFieldEvent_eq_defectEvent]
  have hτ : 1 - ε ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [su2WilsonCondMeasure_defectEvent_eq 1 r R hτ, one_mul]
  -- Numerator bound: `s3DefectMass r (1 - ε) ≤ (π / 2) * exp (r * (1 - ε))`
  have hnum : s3DefectMass r (1 - ε) ≤ (Real.pi / 2) * Real.exp (r * (1 - ε)) := by
    unfold s3DefectMass
    have h1 : ∫ x in (-1 : ℝ)..(1 - ε), s3Weight r x ≤
        ∫ x in (-1 : ℝ)..(1 - ε), Real.exp (r * (1 - ε)) * Real.sqrt (1 - x ^ 2) := by
      apply intervalIntegral.integral_mono_on (by linarith : (-1 : ℝ) ≤ 1 - ε)
      · exact (s3Weight_continuous r).intervalIntegrable _ _
      · exact (continuous_const.mul (by fun_prop)).intervalIntegrable _ _
      · intro x hx
        unfold s3Weight
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hr))
          (Real.sqrt_nonneg _)
    have h2 : ∫ x in (-1 : ℝ)..(1 - ε), Real.exp (r * (1 - ε)) * Real.sqrt (1 - x ^ 2) =
        Real.exp (r * (1 - ε)) * ∫ x in (-1 : ℝ)..(1 - ε), Real.sqrt (1 - x ^ 2) :=
      intervalIntegral.integral_const_mul _ _
    have h3 : ∫ x in (-1 : ℝ)..(1 - ε), Real.sqrt (1 - x ^ 2) ≤
        ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := (-1 : ℝ)) (b := 1 - ε) (c := 1)
        (μ := volume) (f := fun x => Real.sqrt (1 - x ^ 2))
        ((by fun_prop : Continuous fun x : ℝ => Real.sqrt (1 - x ^ 2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ => Real.sqrt (1 - x ^ 2)).intervalIntegrable _ _)
      have htail : 0 ≤ ∫ x in (1 - ε)..1, Real.sqrt (1 - x ^ 2) :=
        intervalIntegral.integral_nonneg (by linarith) (fun _ _ => Real.sqrt_nonneg _)
      linarith
    have hpi : ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) = Real.pi / 2 := by
      have hm0 := two_div_pi_mul_s3Moment_zero
      have hsm : s3Moment 0 0 = ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
        unfold s3Moment s3Weight
        simp
      rw [hsm] at hm0
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi_ne] at hm0 ⊢
      linarith
    calc s3DefectMass r (1 - ε)
        = ∫ x in (-1 : ℝ)..(1 - ε), s3Weight r x := rfl
      _ ≤ Real.exp (r * (1 - ε)) * ∫ x in (-1 : ℝ)..(1 - ε), Real.sqrt (1 - x ^ 2) := by
          linarith [h1, h2]
      _ ≤ Real.exp (r * (1 - ε)) * (Real.pi / 2) := by
          rw [← hpi]
          exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = (Real.pi / 2) * Real.exp (r * (1 - ε)) := by ring
  -- Denominator lower bound: `s3Moment r 0 ≥ (ε * √ε / 8) * exp (r * (1 - ε / 2))`
  have hden : (ε * Real.sqrt ε / 8) * Real.exp (r * (1 - ε / 2)) ≤ s3Moment r 0 := by
    unfold s3Moment
    simp only [pow_zero, one_mul]
    let a : ℝ := 1 - ε / 2
    let b : ℝ := 1 - ε / 4
    have ha_ge : -1 ≤ a := by dsimp [a]; linarith
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have hb_le : b ≤ 1 := by dsimp [b]; linarith
    have hcont_w : Continuous (s3Weight r) := s3Weight_continuous r
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (a := (-1 : ℝ)) (b := a) (c := 1) (μ := volume) (f := s3Weight r)
      (hcont_w.intervalIntegrable _ _) (hcont_w.intervalIntegrable _ _)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (a := a) (b := b) (c := 1) (μ := volume) (f := s3Weight r)
      (hcont_w.intervalIntegrable _ _) (hcont_w.intervalIntegrable _ _)
    have hnn1 : 0 ≤ ∫ x in (-1 : ℝ)..a, s3Weight r x :=
      intervalIntegral.integral_nonneg ha_ge (fun x _ => s3Weight_nonneg r x)
    have hnn2 : 0 ≤ ∫ x in b..1, s3Weight r x :=
      intervalIntegral.integral_nonneg hb_le (fun x _ => s3Weight_nonneg r x)
    have hcap : ∫ x in a..b, s3Weight r x ≤ ∫ x in (-1 : ℝ)..1, s3Weight r x := by linarith
    have hlow : ∫ x in a..b, (Real.exp (r * (1 - ε / 2)) * (Real.sqrt ε / 2)) ≤
        ∫ x in a..b, s3Weight r x := by
      apply intervalIntegral.integral_mono_on hab
      · exact continuous_const.intervalIntegrable _ _
      · exact hcont_w.intervalIntegrable _ _
      · intro x hx
        unfold s3Weight
        have hxa : 1 - ε / 2 ≤ x := hx.1
        have hxb : x ≤ 1 - ε / 4 := hx.2
        have hexp : Real.exp (r * (1 - ε / 2)) ≤ Real.exp (r * x) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxa hr)
        have hsqrt : Real.sqrt ε / 2 ≤ Real.sqrt (1 - x ^ 2) := by
          have hx0 : 0 ≤ x := by linarith
          have h1x : ε / 4 ≤ 1 - x := by linarith
          have h1px : 1 ≤ 1 + x := by linarith
          have hprod : ε / 4 ≤ 1 - x ^ 2 := by
            have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
            rw [hfac]
            nlinarith
          have hsq4 : Real.sqrt (ε / 4) = Real.sqrt ε / 2 := by
            rw [Real.sqrt_div hε_pos.le, show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          rw [← hsq4]
          exact Real.sqrt_le_sqrt hprod
        exact mul_le_mul hexp hsqrt (by positivity) (Real.exp_pos _).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
    have hlen : b - a = ε / 4 := by dsimp [a, b]; ring
    rw [hlen] at hlow
    linarith
  -- Combine numerator and denominator bounds
  have hm0_pos : 0 < s3Moment r 0 := s3Moment_zero_pos r
  have hden_pos : 0 < (ε * Real.sqrt ε / 8) * Real.exp (r * (1 - ε / 2)) := by positivity
  have hnum_nn : 0 ≤ s3DefectMass r (1 - ε) := by
    unfold s3DefectMass
    exact intervalIntegral.integral_nonneg (by linarith) (fun x _ => s3Weight_nonneg r x)
  calc s3DefectMass r (1 - ε) / s3Moment r 0
      ≤ ((Real.pi / 2) * Real.exp (r * (1 - ε))) /
          ((ε * Real.sqrt ε / 8) * Real.exp (r * (1 - ε / 2))) := by
        exact div_le_div₀ (by positivity) hnum hden_pos hden
    _ = (4 * Real.pi / (ε * Real.sqrt ε)) * Real.exp (-(ε / 2) * r) := by
        have hsqrt_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε_pos).ne'
        have hε_ne : ε ≠ 0 := hε_pos.ne'
        have hexp_eq : Real.exp (r * (1 - ε)) / Real.exp (r * (1 - ε / 2)) =
            Real.exp (-(ε / 2) * r) := by
          rw [← Real.exp_sub]
          congr 1
          ring
        have h1 : ((Real.pi / 2) * Real.exp (r * (1 - ε))) /
            ((ε * Real.sqrt ε / 8) * Real.exp (r * (1 - ε / 2))) =
            ((Real.pi / 2) / (ε * Real.sqrt ε / 8)) *
              (Real.exp (r * (1 - ε)) / Real.exp (r * (1 - ε / 2))) := by
          ring
        rw [h1, hexp_eq]
        congr 1
        field_simp [hε_ne, hsqrt_ne]
        ring

end SingleLinkPoincareAndTail

-- ============================================================================
-- Section 3: Exact 6-Staple Reduction & Product-Measure Efron–Stein Tensorization
--            on `spatialTorus3D L`
-- ============================================================================

section SixStapleAndEfronStein

/-- Exact `ℝ⁴` inner-product formula for `halfReTr (v * S⁻¹)` in `su2ToS3` coordinates:
    `halfReTr (v * S⁻¹) = ∑ c : Fin 4, (su2ToS3 v).1 c * (su2ToS3 S).1 c`. -/
lemma halfReTr_mul_inv_eq_dot4 (v S : SU2Mat) :
    halfReTr (v * S⁻¹) = ∑ c : Fin 4, (su2ToS3 v).1 c * (su2ToS3 S).1 c := by
  obtain ⟨hv11, hv10, _⟩ := su2Mat_entries v
  obtain ⟨hS11, hS10, _⟩ := su2Mat_entries S
  unfold halfReTr su2ToS3
  simp only [Fin.sum_univ_four]
  have hmul : (v * S⁻¹).val = v.val * S.val.conjTranspose := rfl
  rw [hmul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, hv11, hv10, hS11, hS10, Complex.star_def, Matrix.cons_val]
  simp only [Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, map_neg, neg_mul, mul_neg, neg_neg]
  ring

/-- `ℝ⁴` vector sum of `6` unit-norm `SU(2)` staples `S : Fin 6 → SU2Mat`. -/
def sixStapleVec (S : Fin 6 → SU2Mat) : Fin 4 → ℝ :=
  fun c => ∑ j : Fin 6, (su2ToS3 (S j)).1 c

/-- Euclidean norm of `sixStapleVec S` in `ℝ⁴`. -/
def sixStapleNorm (S : Fin 6 → SU2Mat) : ℝ :=
  Real.sqrt (sqNorm4 (sixStapleVec S))

lemma sixStapleNorm_nonneg (S : Fin 6 → SU2Mat) : 0 ≤ sixStapleNorm S :=
  Real.sqrt_nonneg _

lemma sixStapleNorm_le_six (S : Fin 6 → SU2Mat) : sixStapleNorm S ≤ 6 := by
  unfold sixStapleNorm
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have hcs : ∀ a b : Fin 4 → ℝ, sqNorm4 a = 1 → sqNorm4 b = 1 →
      (∑ c : Fin 4, a c * b c) ≤ 1 := by
    intro a b ha hb
    have hnn : 0 ≤ ∑ c : Fin 4, (a c - b c) ^ 2 :=
      Finset.sum_nonneg fun c _ => sq_nonneg _
    unfold sqNorm4 at ha hb
    simp only [Fin.sum_univ_four] at ha hb hnn ⊢
    nlinarith
  have hsq_eq : sqNorm4 (sixStapleVec S) = ∑ c : Fin 4, (sixStapleVec S c) ^ 2 := by
    unfold sqNorm4; simp [Fin.sum_univ_four]
  rw [hsq_eq]
  unfold sixStapleVec
  have hexp : (∑ c : Fin 4, (∑ j : Fin 6, (su2ToS3 (S j)).1 c) ^ 2) =
      ∑ j : Fin 6, ∑ k : Fin 6, ∑ c : Fin 4, (su2ToS3 (S j)).1 c * (su2ToS3 (S k)).1 c := by
    calc (∑ c : Fin 4, (∑ j : Fin 6, (su2ToS3 (S j)).1 c) ^ 2)
        = ∑ c : Fin 4, ∑ j : Fin 6, ∑ k : Fin 6,
            (su2ToS3 (S j)).1 c * (su2ToS3 (S k)).1 c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ j : Fin 6, ∑ c : Fin 4, ∑ k : Fin 6,
            (su2ToS3 (S j)).1 c * (su2ToS3 (S k)).1 c := Finset.sum_comm
      _ = ∑ j : Fin 6, ∑ k : Fin 6, ∑ c : Fin 4,
            (su2ToS3 (S j)).1 c * (su2ToS3 (S k)).1 c :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hexp]
  calc ∑ j : Fin 6, ∑ k : Fin 6, ∑ c : Fin 4, (su2ToS3 (S j)).1 c * (su2ToS3 (S k)).1 c
      ≤ ∑ _j : Fin 6, ∑ _k : Fin 6, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
          hcs _ _ (su2ToS3 (S j)).2 (su2ToS3 (S k)).2
    _ = 6 ^ 2 := by norm_num

/-- Resultant `SU(2)` direction `R ∈ SU2Mat` for a 6-staple sum (`1` if the sum vanishes). -/
def sixStapleDir (S : Fin 6 → SU2Mat) : SU2Mat :=
  if h : sixStapleNorm S = 0 then 1
  else
    s3ToSU2 ⟨fun c => sixStapleVec S c / sixStapleNorm S, by
      have hsq_eq : ∀ v : Fin 4 → ℝ, sqNorm4 v = ∑ c : Fin 4, v c ^ 2 := fun v => by
        unfold sqNorm4; simp [Fin.sum_univ_four]
      rw [hsq_eq]
      have hpos : 0 < sixStapleNorm S := lt_of_le_of_ne (sixStapleNorm_nonneg S) (Ne.symm h)
      have hsq : (sixStapleNorm S) ^ 2 = sqNorm4 (sixStapleVec S) :=
        Real.sq_sqrt (sqNorm4_nonneg _)
      have hne : (sixStapleNorm S) ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
      simp_rw [div_pow, ← Finset.sum_div]
      rw [← hsq_eq, ← hsq]
      exact div_self hne⟩

/-- **Exact 6-Staple Resultant Reduction (`0 ≤ r ≤ 6 * β`):**
    For any `β ≥ 0` and any 6 unit-norm `SU(2)` staples `S : Fin 6 → SU2Mat`,
    `∑ j : Fin 6, β * halfReTr (v * (S j)⁻¹) = (β * sixStapleNorm S) * halfReTr (v * (sixStapleDir S)⁻¹)`
    with `0 ≤ β * sixStapleNorm S ≤ 6 * β`. -/
theorem sixStaple_sum_eq_resultant {β : ℝ} (hβ : 0 ≤ β) (S : Fin 6 → SU2Mat) :
    0 ≤ β * sixStapleNorm S ∧
    β * sixStapleNorm S ≤ 6 * β ∧
    ∀ v : SU2Mat,
      (∑ j : Fin 6, β * halfReTr (v * (S j)⁻¹)) =
        (β * sixStapleNorm S) * halfReTr (v * (sixStapleDir S)⁻¹) := by
  refine ⟨mul_nonneg hβ (sixStapleNorm_nonneg S),
    by nlinarith [sixStapleNorm_le_six S], fun v => ?_⟩
  simp_rw [halfReTr_mul_inv_eq_dot4]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum : (∑ c : Fin 4, ∑ j : Fin 6, (su2ToS3 v).1 c * (su2ToS3 (S j)).1 c) =
      ∑ c : Fin 4, (su2ToS3 v).1 c * sixStapleVec S c := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]; rfl
  rw [hsum]
  by_cases h0 : sixStapleNorm S = 0
  · have hsq0 : sqNorm4 (sixStapleVec S) = 0 := by
      unfold sixStapleNorm at h0
      have hnn := sqNorm4_nonneg (sixStapleVec S)
      have := congr_arg (fun t : ℝ => t ^ 2) h0
      simpa [Real.sq_sqrt hnn] using this
    have hvec0 : ∀ c : Fin 4, sixStapleVec S c = 0 := by
      intro c
      have hsq_eq : sqNorm4 (sixStapleVec S) = ∑ i : Fin 4, (sixStapleVec S i) ^ 2 := by
        unfold sqNorm4; simp [Fin.sum_univ_four]
      have hle : (sixStapleVec S c) ^ 2 ≤ sqNorm4 (sixStapleVec S) := by
        rw [hsq_eq]
        exact Finset.single_le_sum (fun i _ => sq_nonneg (sixStapleVec S i)) (Finset.mem_univ c)
      have : (sixStapleVec S c) ^ 2 = 0 := le_antisymm (hsq0 ▸ hle) (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    simp [h0, hvec0]
  · unfold sixStapleDir
    rw [dif_neg h0]
    have hunit : sqNorm4 (fun c => sixStapleVec S c / sixStapleNorm S) = 1 := by
      have hsq_eq : ∀ w : Fin 4 → ℝ, sqNorm4 w = ∑ i : Fin 4, w i ^ 2 := fun w => by
        unfold sqNorm4; simp [Fin.sum_univ_four]
      rw [hsq_eq]
      have hpos : 0 < sixStapleNorm S := lt_of_le_of_ne (sixStapleNorm_nonneg S) (Ne.symm h0)
      have hsq : (sixStapleNorm S) ^ 2 = sqNorm4 (sixStapleVec S) :=
        Real.sq_sqrt (sqNorm4_nonneg _)
      simp_rw [div_pow, ← Finset.sum_div]
      rw [← hsq_eq, ← hsq]
      exact div_self (pow_ne_zero 2 hpos.ne')
    have hs3 : ∀ c : Fin 4,
        (su2ToS3 (s3ToSU2 ⟨fun c => sixStapleVec S c / sixStapleNorm S, hunit⟩)).1 c =
          sixStapleVec S c / sixStapleNorm S := fun c => by
      have hr := su2ToS3Homeomorph.right_inv
        ⟨fun c => sixStapleVec S c / sixStapleNorm S, hunit⟩
      exact congr_fun (congr_arg Subtype.val hr) c
    simp_rw [hs3]
    rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    field_simp [h0]

/-- Exact single-link conditional probability measure on `SU2Mat` given `6` unit-norm staples
    `S : Fin 6 → SU2Mat` at coupling `β`:
    `dμ_{β, S}(u) ∝ exp (∑ j : Fin 6, β * halfReTr (u * (S j)⁻¹)) dsu2Haar(u)`. -/
def sixStapleCondMeasure (β : ℝ) (S : Fin 6 → SU2Mat) : Measure SU2Mat :=
  reweightedMeasure su2Haar (fun u => Real.exp (∑ j : Fin 6, β * halfReTr (u * (S j)⁻¹)))

/-- Exact 6-staple resultant identification: for `0 ≤ β`, `sixStapleCondMeasure β S`
    equals `singleLinkWilsonMeasure (β * sixStapleNorm S) (sixStapleDir S)` with
    `0 ≤ β * sixStapleNorm S ≤ 6 * β`. -/
theorem sixStapleCondMeasure_eq_singleLinkWilsonMeasure {β : ℝ} (hβ : 0 ≤ β)
    (S : Fin 6 → SU2Mat) :
    sixStapleCondMeasure β S =
      singleLinkWilsonMeasure (β * sixStapleNorm S) (sixStapleDir S) := by
  obtain ⟨_, _, hsum⟩ := sixStaple_sum_eq_resultant hβ S
  unfold sixStapleCondMeasure singleLinkWilsonMeasure singleLinkWilsonWeight
  have hw : (fun u : SU2Mat => Real.exp (∑ j : Fin 6, β * halfReTr (u * (S j)⁻¹))) =
      fun u : SU2Mat => Real.exp ((β * sixStapleNorm S) * halfReTr (u * (sixStapleDir S)⁻¹)) := by
    funext u
    rw [hsum u]
  rw [hw]

/-- **Unconditional Full-Manifold 6-Staple Single-Link Poincaré Inequality (`C_1link(β) = (4/3) exp(12 β)`):**
    For EVERY `β ≥ 0`, EVERY 6-staple configuration `S : Fin 6 → SU2Mat`, and EVERY `ContDiff ℝ 2`
    observable `f : (Fin 4 → ℝ) → ℝ`, the 6-staple single-link conditional law satisfies
    `Var_{μ_{β, S}}(f) ≤ ((4 / 3) * exp (12 * β)) * E_{μ_{β, S}}[su2CasimirGradSq f]`
    with ZERO spatial volume `L` dependence. -/
theorem sixStapleCondMeasure_poincare_casimir {β : ℝ} (hβ : 0 ≤ β) (S : Fin 6 → SU2Mat)
    {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    centeredVar (sixStapleCondMeasure β S) (fun u => f (su2ToS3 u).1) ≤
      ((4 / 3 : ℝ) * Real.exp (12 * β)) *
        ∫ u, su2CasimirGradSq f (su2ToS3 u).1 ∂(sixStapleCondMeasure β S) := by
  obtain ⟨hr_nn, hr_le, _⟩ := sixStaple_sum_eq_resultant hβ S
  rw [sixStapleCondMeasure_eq_singleLinkWilsonMeasure hβ S]
  have h1 := singleLinkWilsonMeasure_poincare_casimir hr_nn (sixStapleDir S) hf
  have hG_nn : 0 ≤ ∫ u, su2CasimirGradSq f (su2ToS3 u).1
      ∂(singleLinkWilsonMeasure (β * sixStapleNorm S) (sixStapleDir S)) :=
    integral_nonneg fun u => su2CasimirGradSq_nonneg f (su2ToS3 u).1
  have hexp : Real.exp (2 * (β * sixStapleNorm S)) ≤ Real.exp (12 * β) :=
    Real.exp_le_exp.mpr (by linarith)
  have hconst : (4 / 3 : ℝ) * Real.exp (2 * (β * sixStapleNorm S)) ≤
      (4 / 3 : ℝ) * Real.exp (12 * β) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  exact h1.trans (mul_le_mul_of_nonneg_right hconst hG_nn)

-- ---- Exact Product-Measure Efron–Stein / Glauber Tensorization ----

/-- Helper: `centeredVar` is preserved under a measure-preserving measurable equivalence. -/
private lemma centeredVar_comp_measurableEquiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (f : β → ℝ) :
    centeredVar μ (f ∘ e) = centeredVar ν f := by
  unfold centeredVar
  have hmean : ∫ x, (f ∘ e) x ∂μ = ∫ y, f y ∂ν := he.integral_comp e.measurableEmbedding f
  simp_rw [hmean]
  exact he.integral_comp e.measurableEmbedding (fun y => (f y - ∫ z, f z ∂ν) ^ 2)

/-- Helper: `x ↦ centeredVar μ₂ (fun y => f (x, y))` is integrable on `μ₁` whenever
    `f` and `f^2` are integrable on `μ₁.prod μ₂`. -/
private lemma integrable_centeredVar_prod_left {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Ω₁ × Ω₂ → ℝ}
    (hf : Integrable f (μ₁.prod μ₂))
    (hf2 : Integrable (fun p => (f p) ^ 2) (μ₁.prod μ₂)) :
    Integrable (fun x => centeredVar μ₂ (fun y => f (x, y))) μ₁ := by
  have hg2 : Integrable (fun x => (∫ y, f (x, y) ∂μ₂) ^ 2) μ₁ :=
    integrable_sq_integral_prod_left μ₁ μ₂ hf hf2
  have hsq : Integrable (fun x => ∫ y, (f (x, y)) ^ 2 ∂μ₂) μ₁ :=
    hf2.integral_prod_left
  refine (hsq.sub hg2).congr ?_
  filter_upwards [hf.prod_right_ae, hf2.prod_right_ae] with x hfx hfx2
  symm
  rw [centeredVar_eq_probVariance]
  exact probVariance_eq_integral_sq_sub_sq_integral μ₂ hfx hfx2

/-- Helper: `x ↦ centeredVar (μ i) (fun u => f (Function.update x i u))` is integrable on
    `Measure.pi μ` whenever `f` and `f^2` are integrable on `Measure.pi μ`. -/
private lemma integrable_singleCoord_centeredVar_fin :
    ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
      {f : (Fin n → Ω) → ℝ},
      Integrable f (Measure.pi μ) →
      Integrable (fun x => (f x) ^ 2) (Measure.pi μ) →
      ∀ i : Fin n,
        Integrable (fun x => centeredVar (μ i) (fun u => f (Function.update x i u))) (Measure.pi μ)
  | 0, _, _, _, _, _, _, _, i => Fin.elim0 i
  | n + 1, Ω, _, μ, _, f, hf, hf2, i => by
      let e : (Fin (n + 1) → Ω) ≃ᵐ Ω × (Fin n → Ω) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) i
      let μ₁ : Measure Ω := μ i
      let μ₂ : Measure (Fin n → Ω) := Measure.pi (fun j : Fin n => μ (i.succAbove j))
      have hmp : MeasurePreserving e (Measure.pi μ) (μ₁.prod μ₂) :=
        MeasureTheory.measurePreserving_piFinSuccAbove μ i
      let fProd : Ω × (Fin n → Ω) → ℝ := fun p => f (e.symm p)
      have hfProd : Integrable fProd (μ₁.prod μ₂) :=
        (hmp.symm e).integrable_comp_of_integrable hf
      have hfProd2 : Integrable (fun p => (fProd p) ^ 2) (μ₁.prod μ₂) :=
        (hmp.symm e).integrable_comp_of_integrable hf2
      have hswap : Integrable (fun y => centeredVar μ₁ (fun u => fProd (u, y))) μ₂ := by
        have hms := Measure.measurePreserving_swap (μ := μ₂) (ν := μ₁)
        have hfS : Integrable (fun p : (Fin n → Ω) × Ω => fProd (p.2, p.1)) (μ₂.prod μ₁) :=
          hms.integrable_comp_of_integrable hfProd
        have hfS2 : Integrable (fun p : (Fin n → Ω) × Ω => (fProd (p.2, p.1)) ^ 2) (μ₂.prod μ₁) :=
          hms.integrable_comp_of_integrable hfProd2
        exact integrable_centeredVar_prod_left μ₂ μ₁ hfS hfS2
      have hprod_int : Integrable (fun p : Ω × (Fin n → Ω) =>
          centeredVar μ₁ (fun u => fProd (u, p.2))) (μ₁.prod μ₂) :=
        hswap.comp_snd μ₁
      have hcomp : Integrable (fun x : Fin (n + 1) → Ω =>
          centeredVar μ₁ (fun u => fProd (u, (e x).2))) (Measure.pi μ) :=
        hmp.integrable_comp_of_integrable hprod_int
      refine hcomp.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      congr 1
      funext u
      dsimp only [fProd]
      congr 1
      funext k
      by_cases hk : k = i
      · subst hk
        simp [e]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        simp [e]
        rfl

/-- **Exact Product-Measure Efron–Stein / Glauber Variance Tensorization (`Fin n`):**
    For any `n : ℕ`, any family of probability measures `μ : Fin n → Measure Ω`, and any
    square-integrable `f : (Fin n → Ω) → ℝ` on `Measure.pi μ`:
    `Var_{∏ μ_i}(f) ≤ ∑ i : Fin n, E_{∏ μ_j}[Var_{μ_i}(u ↦ f (Function.update x i u))]`. -/
theorem efronStein_product_tensorization_fin :
    ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
      {f : (Fin n → Ω) → ℝ},
      Integrable f (Measure.pi μ) →
      Integrable (fun x => (f x) ^ 2) (Measure.pi μ) →
      centeredVar (Measure.pi μ) f ≤
        ∑ i : Fin n, ∫ x, centeredVar (μ i) (fun u => f (Function.update x i u)) ∂(Measure.pi μ)
  | 0, Ω, _, μ, _, f, _, _ => by
      have hconst : f = fun _ => f Fin.elim0 := by
        funext x
        congr 1
        funext i
        exact Fin.elim0 i
      have hvar0 : centeredVar (Measure.pi μ) f = 0 := by
        unfold centeredVar
        rw [hconst, integral_const, probReal_univ, one_smul]
        simp
      rw [hvar0]
      simp
  | n + 1, Ω, _, μ, _, f, hf, hf2 => by
      let μ₁ : Measure Ω := μ 0
      let μ₂ : Measure (Fin n → Ω) := Measure.pi (fun j : Fin n => μ j.succ)
      let e : (Fin (n + 1) → Ω) ≃ᵐ Ω × (Fin n → Ω) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0
      have hmp : MeasurePreserving e (Measure.pi μ) (μ₁.prod μ₂) :=
        MeasureTheory.measurePreserving_piFinSuccAbove μ 0
      let fProd : Ω × (Fin n → Ω) → ℝ := fun p => f (e.symm p)
      have hfProd : Integrable fProd (μ₁.prod μ₂) :=
        (hmp.symm e).integrable_comp_of_integrable hf
      have hfProd2 : Integrable (fun p => (fProd p) ^ 2) (μ₁.prod μ₂) :=
        (hmp.symm e).integrable_comp_of_integrable hf2
      -- Step 1: Two-factor Efron–Stein split into coordinate `0` and tail `Fin n`
      have hvar_eq : centeredVar (Measure.pi μ) f = centeredVar (μ₁.prod μ₂) fProd := by
        have hcomp : f = fProd ∘ e := by
          funext x; simp [fProd]
        rw [hcomp]
        exact centeredVar_comp_measurableEquiv e hmp fProd
      have hsplit : centeredVar (μ₁.prod μ₂) fProd ≤
          (∫ u₀, centeredVar μ₂ (fun x' => fProd (u₀, x')) ∂μ₁) +
          (∫ x', centeredVar μ₁ (fun u₀ => fProd (u₀, x')) ∂μ₂) := by
        simpa [centeredVar_eq_probVariance] using
          probVariance_prod_le_tensor μ₁ μ₂ hfProd hfProd2
      -- Step 2: Identify the coordinate-`0` term with `∫ x, Var_{μ 0}(f(update x 0 ·))`
      have hterm0 : ∫ x', centeredVar μ₁ (fun u₀ => fProd (u₀, x')) ∂μ₂ =
          ∫ x, centeredVar (μ 0) (fun u₀ => f (Function.update x 0 u₀)) ∂(Measure.pi μ) := by
        have hswap : Integrable (fun y => centeredVar μ₁ (fun u => fProd (u, y))) μ₂ := by
          have hms := Measure.measurePreserving_swap (μ := μ₂) (ν := μ₁)
          exact integrable_centeredVar_prod_left μ₂ μ₁
            (hms.integrable_comp_of_integrable hfProd)
            (hms.integrable_comp_of_integrable hfProd2)
        have hprod0 : ∫ x', centeredVar μ₁ (fun u₀ => fProd (u₀, x')) ∂μ₂ =
            ∫ p : Ω × (Fin n → Ω), centeredVar μ₁ (fun u₀ => fProd (u₀, p.2)) ∂(μ₁.prod μ₂) := by
          rw [integral_prod _ (hswap.comp_snd μ₁)]
          dsimp only
          rw [integral_const, probReal_univ, one_smul]
        rw [hprod0, ← hmp.integral_comp e.measurableEmbedding]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        congr 1
        funext u₀
        dsimp only [fProd]
        congr 1
        funext k
        refine Fin.cases ?_ ?_ k
        · simp [e]
        · intro j
          simp [e]
          rfl
      -- Step 3: Apply induction hypothesis to `μ₁`-a.e. slice `u₀`
      have htail_ae : ∀ᵐ u₀ ∂μ₁,
          centeredVar μ₂ (fun x' => fProd (u₀, x')) ≤
            ∑ j : Fin n, ∫ x', centeredVar (μ j.succ)
              (fun u => fProd (u₀, Function.update x' j u)) ∂μ₂ := by
        filter_upwards [hfProd.prod_right_ae, hfProd2.prod_right_ae] with u₀ hu₀ hu₀2
        exact efronStein_product_tensorization_fin (fun j : Fin n => μ j.succ) hu₀ hu₀2
      -- Integrability of LHS and each RHS summand in `u₀`
      have hlhs_int : Integrable (fun u₀ => centeredVar μ₂ (fun x' => fProd (u₀, x'))) μ₁ :=
        integrable_centeredVar_prod_left μ₁ μ₂ hfProd hfProd2
      have hterm_succ_int : ∀ j : Fin n,
          Integrable (fun p : Ω × (Fin n → Ω) =>
            centeredVar (μ j.succ) (fun u => fProd (p.1, Function.update p.2 j u)))
            (μ₁.prod μ₂) := fun j => by
        have hfull := integrable_singleCoord_centeredVar_fin μ hf hf2 j.succ
        have hpull := (hmp.symm e).integrable_comp_of_integrable hfull
        refine hpull.congr (Eventually.of_forall fun p => ?_)
        dsimp only [Function.comp_apply]
        congr 1
        funext u
        dsimp only [fProd]
        congr 1
        funext k
        refine Fin.cases ?_ ?_ k
        · simp [e, Function.update_of_ne (Fin.succ_ne_zero j).symm]
        · intro m
          by_cases hmj : m = j
          · subst hmj; simp [e]
          · simp [e, Function.update_of_ne hmj, Function.update_of_ne (Fin.succ_inj.ne.mpr hmj)]
      have hrhs_int : Integrable (fun u₀ =>
          ∑ j : Fin n, ∫ x', centeredVar (μ j.succ)
            (fun u => fProd (u₀, Function.update x' j u)) ∂μ₂) μ₁ :=
        integrable_finsetSum _ fun j _ => (hterm_succ_int j).integral_prod_left
      have htail_le : ∫ u₀, centeredVar μ₂ (fun x' => fProd (u₀, x')) ∂μ₁ ≤
          ∑ j : Fin n, ∫ u₀, (∫ x', centeredVar (μ j.succ)
            (fun u => fProd (u₀, Function.update x' j u)) ∂μ₂) ∂μ₁ := by
        calc ∫ u₀, centeredVar μ₂ (fun x' => fProd (u₀, x')) ∂μ₁
            ≤ ∫ u₀, (∑ j : Fin n, ∫ x', centeredVar (μ j.succ)
                (fun u => fProd (u₀, Function.update x' j u)) ∂μ₂) ∂μ₁ :=
              integral_mono_ae hlhs_int hrhs_int htail_ae
          _ = ∑ j : Fin n, ∫ u₀, (∫ x', centeredVar (μ j.succ)
                (fun u => fProd (u₀, Function.update x' j u)) ∂μ₂) ∂μ₁ :=
              integral_finsetSum _ fun j _ => (hterm_succ_int j).integral_prod_left
      -- Step 4: Identify each `j.succ` summand back on `Measure.pi μ`
      have hterm_succ : ∀ j : Fin n,
          ∫ u₀, (∫ x', centeredVar (μ j.succ)
            (fun u => fProd (u₀, Function.update x' j u)) ∂μ₂) ∂μ₁ =
          ∫ x, centeredVar (μ j.succ) (fun u => f (Function.update x j.succ u))
            ∂(Measure.pi μ) := fun j => by
        rw [← integral_prod _ (hterm_succ_int j), ← hmp.integral_comp e.measurableEmbedding]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        congr 1
        funext u
        dsimp only [fProd]
        congr 1
        funext k
        refine Fin.cases ?_ ?_ k
        · simp [e, Function.update_of_ne (Fin.succ_ne_zero j).symm]
        · intro m
          by_cases hmj : m = j
          · subst hmj; simp [e]
          · simp [e, Function.update_of_ne hmj, Function.update_of_ne (Fin.succ_inj.ne.mpr hmj)]
            rfl
      simp_rw [hterm_succ] at htail_le
      rw [Fin.sum_univ_succ]
      linarith [hvar_eq, hsplit, hterm0, htail_le]

/-- **Headline Theorem 3 — Exact Product-Measure Efron–Stein / Glauber Tensorization on Any
    Finite Index Type `ι`:**
    For any finite index type `ι` (`[Fintype ι] [DecidableEq ι]`), any family of probability
    measures `μ : ι → Measure Ω`, and any square-integrable `f : (ι → Ω) → ℝ` on `Measure.pi μ`:
    `Var_{∏ μ_i}(f) ≤ ∑ i : ι, E_{∏ μ_j}[Var_{μ_i}(u ↦ f (Function.update x i u))]`. -/
theorem efronStein_product_tensorization {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → Ω) → ℝ}
    (hf : Integrable f (Measure.pi μ))
    (hf2 : Integrable (fun x => (f x) ^ 2) (Measure.pi μ)) :
    centeredVar (Measure.pi μ) f ≤
      ∑ i : ι, ∫ x, centeredVar (μ i) (fun u => f (Function.update x i u)) ∂(Measure.pi μ) := by
  let eIdx : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let μFin : Fin (Fintype.card ι) → Measure Ω := fun k => μ (eIdx.symm k)
  let ePi : (ι → Ω) ≃ᵐ (Fin (Fintype.card ι) → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => Ω) eIdx
  have hμ_eq : (fun i => μFin (eIdx i)) = μ := funext fun i => by simp [μFin]
  have hmp : MeasurePreserving ePi (Measure.pi μ) (Measure.pi μFin) := by
    simpa [hμ_eq] using MeasureTheory.measurePreserving_piCongrLeft μFin eIdx
  let fFin : (Fin (Fintype.card ι) → Ω) → ℝ := fun y => f (ePi.symm y)
  have hfFin : Integrable fFin (Measure.pi μFin) :=
    (hmp.symm ePi).integrable_comp_of_integrable hf
  have hfFin2 : Integrable (fun y => (fFin y) ^ 2) (Measure.pi μFin) :=
    (hmp.symm ePi).integrable_comp_of_integrable hf2
  have hvar_eq : centeredVar (Measure.pi μ) f = centeredVar (Measure.pi μFin) fFin := by
    have hcomp : f = fFin ∘ ePi := by funext x; simp [fFin]
    rw [hcomp]
    exact centeredVar_comp_measurableEquiv ePi hmp fFin
  have hfin := efronStein_product_tensorization_fin μFin hfFin hfFin2
  rw [hvar_eq]
  refine hfin.trans_eq ?_
  rw [← Equiv.sum_comp eIdx]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hmp.integral_comp ePi.measurableEmbedding]
  have hμi : μFin (eIdx i) = μ i := by simp [μFin]
  rw [hμi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  congr 1
  funext u
  dsimp only [fFin]
  congr 1
  funext j
  by_cases hji : j = i
  · subst hji
    simp [ePi, MeasurableEquiv.piCongrLeft]
  · have hne : eIdx j ≠ eIdx i := eIdx.injective.ne hji
    simp [ePi, MeasurableEquiv.piCongrLeft, Function.update_of_ne hji, Function.update_of_ne hne]

/-- Exact Efron–Stein / Glauber tensorization instantiated on the spatial links
    `(spatialTorus3D L).Edge` of the 3D spatial torus. -/
theorem spatialTorus3D_efronStein_product_tensorization (L : ℕ) [NeZero L]
    (μ : (spatialTorus3D L).Edge → Measure SU2Mat)
    [∀ e, IsProbabilityMeasure (μ e)]
    {f : ((spatialTorus3D L).Edge → SU2Mat) → ℝ}
    (hf : Integrable f (Measure.pi μ))
    (hf2 : Integrable (fun U => (f U) ^ 2) (Measure.pi μ)) :
    centeredVar (Measure.pi μ) f ≤
      ∑ e : (spatialTorus3D L).Edge,
        ∫ U, centeredVar (μ e) (fun u => f (Function.update U e u)) ∂(Measure.pi μ) :=
  efronStein_product_tensorization μ hf hf2

/-- Helper: single-coordinate Fubini collapse on a finite product measure `Measure.pi μ`. -/
private lemma integral_update_eq_integral {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (e : ι) {g : (ι → Ω) → ℝ} (hg : Integrable g (Measure.pi μ)) :
    Integrable (fun U => ∫ u, g (Function.update U e u) ∂(μ e)) (Measure.pi μ) ∧
    ∫ U, (∫ u, g (Function.update U e u) ∂(μ e)) ∂(Measure.pi μ) = ∫ U, g U ∂(Measure.pi μ) := by
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨e⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
  let eFin : ι ≃ Fin (m + 1) := (Fintype.equivFin ι).trans (finCongr hm)
  let μM : Fin (m + 1) → Measure Ω := fun k => μ (eFin.symm k)
  let eM : (ι → Ω) ≃ᵐ (Fin (m + 1) → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => Ω) eFin
  have hμ_eqM : (fun j => μM (eFin j)) = μ := funext fun j => by simp [μM]
  have hmpM : MeasurePreserving eM (Measure.pi μ) (Measure.pi μM) := by
    simpa [hμ_eqM] using MeasureTheory.measurePreserving_piCongrLeft μM eFin
  let k₀ : Fin (m + 1) := eFin e
  let eSplit : (Fin (m + 1) → Ω) ≃ᵐ Ω × (Fin m → Ω) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Ω) k₀
  let μTail : Measure (Fin m → Ω) := Measure.pi (fun j : Fin m => μM (k₀.succAbove j))
  have hmpSplit : MeasurePreserving eSplit (Measure.pi μM) ((μM k₀).prod μTail) :=
    MeasureTheory.measurePreserving_piFinSuccAbove μM k₀
  have hμk₀ : μM k₀ = μ e := by simp [μM, k₀]
  let gProd : Ω × (Fin m → Ω) → ℝ := fun p => g (eM.symm (eSplit.symm p))
  have hgProd_int : Integrable gProd ((μM k₀).prod μTail) := by
    have h1 := (hmpM.symm eM).integrable_comp_of_integrable hg
    exact (hmpSplit.symm eSplit).integrable_comp_of_integrable h1
  have hpt : ∀ (U : ι → Ω) (u : Ω),
      eM.symm (eSplit.symm (u, (eSplit (eM U)).2)) = Function.update U e u := by
    intro U u
    funext j
    by_cases hje : j = e
    · subst hje
      simp [eM, eSplit, k₀, MeasurableEquiv.piCongrLeft]
    · have hne : eFin j ≠ k₀ := eFin.injective.ne hje
      obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hne
      have h1 : (eSplit.symm (u, (eSplit (eM U)).2)) (eFin j) = (eM U) (eFin j) := by
        rw [← hj']
        simp [eSplit]
        rfl
      have h2 : (eM.symm (eSplit.symm (u, (eSplit (eM U)).2))) j =
          (eSplit.symm (u, (eSplit (eM U)).2)) (eFin j) := by
        simp [eM, MeasurableEquiv.piCongrLeft]
      have h3 : (eM U) (eFin j) = U j := by
        simp [eM, MeasurableEquiv.piCongrLeft]
      rw [h2, h1, h3, Function.update_of_ne hje]
  have h1 : Integrable (fun y : Fin m → Ω => ∫ u, gProd (u, y) ∂(μM k₀)) μTail :=
    hgProd_int.integral_prod_right
  have h2 : Integrable (fun p : Ω × (Fin m → Ω) =>
      ∫ u, gProd (u, p.2) ∂(μM k₀)) ((μM k₀).prod μTail) :=
    h1.comp_snd (μM k₀)
  have hinner_int : Integrable (fun U => ∫ u, g (Function.update U e u) ∂(μ e)) (Measure.pi μ) := by
    have h3 := (hmpSplit.comp hmpM).integrable_comp_of_integrable h2
    rw [hμk₀] at h3
    refine h3.congr (Eventually.of_forall fun U => ?_)
    dsimp only [Function.comp_apply, gProd]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [hpt U u]
  have hfubini : ∫ U, (∫ u, g (Function.update U e u) ∂(μ e)) ∂(Measure.pi μ) =
      ∫ U, g U ∂(Measure.pi μ) := by
    have hL : ∫ U, (∫ u, g (Function.update U e u) ∂(μ e)) ∂(Measure.pi μ) =
        ∫ p : Ω × (Fin m → Ω), (∫ u, gProd (u, p.2) ∂(μM k₀)) ∂((μM k₀).prod μTail) := by
      rw [← (hmpSplit.comp hmpM).integral_comp (eM.trans eSplit).measurableEmbedding]
      rw [hμk₀]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only [MeasurableEquiv.trans_apply, gProd]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only [Function.comp_apply]
      rw [hpt U u]
    have hR : ∫ U, g U ∂(Measure.pi μ) = ∫ p, gProd p ∂((μM k₀).prod μTail) := by
      rw [← (hmpSplit.comp hmpM).integral_comp (eM.trans eSplit).measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      simp [gProd]
    rw [hL, hR, integral_prod _ h2]
    dsimp only
    rw [integral_const, probReal_univ, one_smul, integral_prod_symm _ hgProd_int]
  exact ⟨hinner_int, hfubini⟩

/-- Full `3 |Edge|`-direction `su(2)` Casimir-normalized squared gradient on `SU2Mat^ι`. -/
def su2ProductCasimirGradSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → (Fin 4 → ℝ)) → ℝ) (U : ι → SU2Mat) : ℝ :=
  ∑ i : ι, su2CasimirGradSq (fun u => F (Function.update (su2ToS3Vec U) i u)) (su2ToS3 (U i)).1

/-- **Headline Theorem 4 — Volume-Independent Full-Manifold Product Poincaré Inequality on
    `spatialTorus3D L` (`C_1link(β) = (4 / 3) * exp (12 * β)`, Zero `3 L³` Volume Blowup!):**
    For ANY spatial size `L ≥ 1`, ANY coupling `β ≥ 0`, ANY family of single-link Wilson
    conditional measures `μ_e = singleLinkWilsonMeasure (r e) (R e)` with resultant strengths
    `0 ≤ r e ≤ 6 * β` (covering every 6-staple resultant on the middle slice of `threeSliceLaw E`),
    and ANY `ContDiff ℝ 2` observable `F : ((spatialTorus3D L).Edge → (Fin 4 → ℝ)) → ℝ`:
      `Var_{∏ μ_e}(U ↦ F (su2ToS3Vec U)) ≤ ((4 / 3) * exp (12 * β)) * E_{∏ μ_e}[su2ProductCasimirGradSq F]`. -/
theorem spatialTorus3D_product_singleLinkWilson_poincare_casimir (L : ℕ) [NeZero L]
    {β : ℝ}
    (r : (spatialTorus3D L).Edge → ℝ)
    (R : (spatialTorus3D L).Edge → SU2Mat)
    (hr_nn : ∀ e, 0 ≤ r e)
    (hr_le : ∀ e, r e ≤ 6 * β)
    {F : ((spatialTorus3D L).Edge → (Fin 4 → ℝ)) → ℝ} (hF : ContDiff ℝ 2 F) :
    let μ : (spatialTorus3D L).Edge → Measure SU2Mat :=
      fun e => singleLinkWilsonMeasure (r e) (R e)
    centeredVar (Measure.pi μ) (fun U => F (su2ToS3Vec U)) ≤
      ((4 / 3 : ℝ) * Real.exp (12 * β)) *
        ∫ U, su2ProductCasimirGradSq F U ∂(Measure.pi μ) := by
  intro μ
  have hcont_F : Continuous (fun U : (spatialTorus3D L).Edge → SU2Mat => F (su2ToS3Vec U)) :=
    hF.continuous.comp continuous_su2ToS3Vec
  have hF_int : Integrable (fun U => F (su2ToS3Vec U)) (Measure.pi μ) :=
    hcont_F.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF2_int : Integrable (fun U => (F (su2ToS3Vec U)) ^ 2) (Measure.pi μ) :=
    (hcont_F.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hES := spatialTorus3D_efronStein_product_tensorization L μ hF_int hF2_int
  -- Bound each single-link conditional variance uniformly by `((4 / 3) * exp (12 * β)) * E[|∇_e F|²]`
  have hslice : ∀ (e : (spatialTorus3D L).Edge) (U : (spatialTorus3D L).Edge → SU2Mat),
      centeredVar (μ e) (fun u => F (su2ToS3Vec (Function.update U e u))) ≤
        ((4 / 3 : ℝ) * Real.exp (12 * β)) *
          ∫ u, su2CasimirGradSq (fun v => F (Function.update (su2ToS3Vec U) e v))
            (su2ToS3 u).1 ∂(μ e) := by
    intro e U
    let f_e : (Fin 4 → ℝ) → ℝ := fun v => F (Function.update (su2ToS3Vec U) e v)
    have hf_e : ContDiff ℝ 2 f_e := by
      have hupd : ContDiff ℝ 2 (fun v : Fin 4 → ℝ => Function.update (su2ToS3Vec U) e v) := by
        rw [contDiff_pi]
        intro j
        by_cases hje : j = e
        · subst hje
          simp only [Function.update_self]
          exact contDiff_id
        · simpa [Function.update_of_ne hje] using contDiff_const
      exact hF.comp hupd
    have hfun : (fun u : SU2Mat => F (su2ToS3Vec (Function.update U e u))) =
        fun u => f_e (su2ToS3 u).1 := by
      funext u
      dsimp only [f_e]
      congr 1
      funext j
      by_cases hje : j = e
      · subst hje; simp [su2ToS3Vec]
      · simp [su2ToS3Vec, Function.update_of_ne hje]
    rw [hfun]
    have hpoinc := singleLinkWilsonMeasure_poincare_casimir (hr_nn e) (R e) hf_e
    have hG_nn : 0 ≤ ∫ u, su2CasimirGradSq f_e (su2ToS3 u).1 ∂(μ e) :=
      integral_nonneg fun u => su2CasimirGradSq_nonneg f_e (su2ToS3 u).1
    have hexp : Real.exp (2 * r e) ≤ Real.exp (12 * β) :=
      Real.exp_le_exp.mpr (by linarith [hr_le e])
    have hconst : (4 / 3 : ℝ) * Real.exp (2 * r e) ≤ (4 / 3 : ℝ) * Real.exp (12 * β) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    exact hpoinc.trans (mul_le_mul_of_nonneg_right hconst hG_nn)
  -- Integrate each coordinate bound over `Measure.pi μ` and use Fubini to collapse `∫_U ∫_u ... = ∫_U ...`
  have hcoord_le : ∀ e : (spatialTorus3D L).Edge,
      ∫ U, centeredVar (μ e) (fun u => F (su2ToS3Vec (Function.update U e u))) ∂(Measure.pi μ) ≤
        ((4 / 3 : ℝ) * Real.exp (12 * β)) *
          ∫ U, su2CasimirGradSq (fun v => F (Function.update (su2ToS3Vec U) e v))
            (su2ToS3 (U e)).1 ∂(Measure.pi μ) := by
    intro e
    have hcont_ge : Continuous (fun U : (spatialTorus3D L).Edge → SU2Mat =>
        su2CasimirGradSq (fun v => F (Function.update (su2ToS3Vec U) e v)) (su2ToS3 (U e)).1) :=
      continuous_const.mul (continuous_su2GradSq_coord hF e)
    have hint_ge : Integrable (fun U =>
        su2CasimirGradSq (fun v => F (Function.update (su2ToS3Vec U) e v)) (su2ToS3 (U e)).1)
        (Measure.pi μ) :=
      hcont_ge.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    -- Rewrite the Fubini inner integral of `su2CasimirGradSq` via `piFinSuccAbove`
    let eIdx : (spatialTorus3D L).Edge ≃ Fin (Fintype.card (spatialTorus3D L).Edge) :=
      Fintype.equivFin (spatialTorus3D L).Edge
    let μFin : Fin (Fintype.card (spatialTorus3D L).Edge) → Measure SU2Mat :=
      fun k => μ (eIdx.symm k)
    let ePi : ((spatialTorus3D L).Edge → SU2Mat) ≃ᵐ
        (Fin (Fintype.card (spatialTorus3D L).Edge) → SU2Mat) :=
      MeasurableEquiv.piCongrLeft
        (fun _ : Fin (Fintype.card (spatialTorus3D L).Edge) => SU2Mat) eIdx
    have hμ_eq_pi : (fun j => μFin (eIdx j)) = μ := funext fun j => by simp [μFin]
    have hmp_pi : MeasurePreserving ePi (Measure.pi μ) (Measure.pi μFin) := by
      simpa [hμ_eq_pi] using MeasureTheory.measurePreserving_piCongrLeft μFin eIdx
    have hvar_int : Integrable (fun U =>
        centeredVar (μ e) (fun u => F (su2ToS3Vec (Function.update U e u)))) (Measure.pi μ) := by
      have hfull := integrable_singleCoord_centeredVar_fin μFin
        ((hmp_pi.symm ePi).integrable_comp_of_integrable hF_int)
        ((hmp_pi.symm ePi).integrable_comp_of_integrable hF2_int)
        (eIdx e)
      have hpull := hmp_pi.integrable_comp_of_integrable hfull
      have hμe : μFin (eIdx e) = μ e := by simp [μFin]
      rw [hμe] at hpull
      refine hpull.congr (Eventually.of_forall fun U => ?_)
      dsimp only [Function.comp_apply]
      congr 1
      funext u
      congr 1
      funext j
      by_cases hje : j = e
      · subst hje; simp [ePi, MeasurableEquiv.piCongrLeft, su2ToS3Vec]
      · have hne : eIdx j ≠ eIdx e := eIdx.injective.ne hje
        simp [ePi, MeasurableEquiv.piCongrLeft, su2ToS3Vec,
          Function.update_of_ne hje, Function.update_of_ne hne]
    -- Show `∫ U, (∫ u, g_e (update U e u) ∂μ e) ∂(Measure.pi μ) = ∫ U, g_e U ∂(Measure.pi μ)`
    let g_e : ((spatialTorus3D L).Edge → SU2Mat) → ℝ := fun U =>
      su2CasimirGradSq (fun v => F (Function.update (su2ToS3Vec U) e v)) (su2ToS3 (U e)).1
    have hg_upd : ∀ (U : (spatialTorus3D L).Edge → SU2Mat) (u : SU2Mat),
        g_e (Function.update U e u) =
          su2CasimirGradSq (fun v => F (Function.update (su2ToS3Vec U) e v)) (su2ToS3 u).1 := by
      intro U u
      dsimp only [g_e]
      have h1 : (su2ToS3 (Function.update U e u e)).1 = (su2ToS3 u).1 := by simp
      have h2 : (fun v => F (Function.update (su2ToS3Vec (Function.update U e u)) e v)) =
          fun v => F (Function.update (su2ToS3Vec U) e v) := by
        funext v
        congr 1
        funext j
        by_cases hje : j = e
        · subst hje; simp
        · simp [su2ToS3Vec, Function.update_of_ne hje]
      rw [h1, h2]
    obtain ⟨hinner_int, hfubini⟩ := integral_update_eq_integral μ e hint_ge
    calc ∫ U, centeredVar (μ e) (fun u => F (su2ToS3Vec (Function.update U e u))) ∂(Measure.pi μ)
        ≤ ∫ U, ((4 / 3 : ℝ) * Real.exp (12 * β)) *
            (∫ u, g_e (Function.update U e u) ∂(μ e)) ∂(Measure.pi μ) := by
          refine integral_mono hvar_int (hinner_int.const_mul _) fun U => ?_
          simpa [hg_upd] using hslice e U
      _ = ((4 / 3 : ℝ) * Real.exp (12 * β)) *
            ∫ U, (∫ u, g_e (Function.update U e u) ∂(μ e)) ∂(Measure.pi μ) :=
          integral_const_mul _ _
      _ = ((4 / 3 : ℝ) * Real.exp (12 * β)) * ∫ U, g_e U ∂(Measure.pi μ) := by
          rw [hfubini]
  -- Sum over all edges `e : (spatialTorus3D L).Edge`
  have hsum_int : ∀ e : (spatialTorus3D L).Edge,
      Integrable (fun U =>
        su2CasimirGradSq (fun v => F (Function.update (su2ToS3Vec U) e v)) (su2ToS3 (U e)).1)
        (Measure.pi μ) := fun e =>
    (continuous_const.mul (continuous_su2GradSq_coord hF e)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc centeredVar (Measure.pi μ) (fun U => F (su2ToS3Vec U))
      ≤ ∑ e : (spatialTorus3D L).Edge,
          ∫ U, centeredVar (μ e) (fun u => F (su2ToS3Vec (Function.update U e u)))
            ∂(Measure.pi μ) := hES
    _ ≤ ∑ e : (spatialTorus3D L).Edge,
          ((4 / 3 : ℝ) * Real.exp (12 * β)) *
            ∫ U, su2CasimirGradSq (fun v => F (Function.update (su2ToS3Vec U) e v))
              (su2ToS3 (U e)).1 ∂(Measure.pi μ) :=
        Finset.sum_le_sum fun e _ => hcoord_le e
    _ = ((4 / 3 : ℝ) * Real.exp (12 * β)) *
          ∑ e : (spatialTorus3D L).Edge,
            ∫ U, su2CasimirGradSq (fun v => F (Function.update (su2ToS3Vec U) e v))
              (su2ToS3 (U e)).1 ∂(Measure.pi μ) := by
        rw [← Finset.mul_sum]
    _ = ((4 / 3 : ℝ) * Real.exp (12 * β)) *
          ∫ U, su2ProductCasimirGradSq F U ∂(Measure.pi μ) := by
        unfold su2ProductCasimirGradSq
        rw [integral_finsetSum _ fun e _ => hsum_int e]

end SixStapleAndEfronStein

end

end MathIR.YM.SU2FullManifoldSingleLinkPoincareAndTensor
