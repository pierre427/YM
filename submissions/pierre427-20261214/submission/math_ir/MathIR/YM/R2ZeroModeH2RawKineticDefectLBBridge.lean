/-
  MathIR/YM/R2ZeroModeH2RawKineticDefectLBBridge.lean
  ---------------------------------------------------
  Bridge round 2, P1 H2 unconditional lower bound on the raw temporal-gauge per-link kinetic
  defect `meanKineticDefect E` on the actual stationary 4D `SU(2)` Wilson transfer law for every
  `L ≥ 2`, `β ≥ 0`, and `E : PrincipalEigenpair (spatialTorus3D L) β`, and unconditional discharge
  of `naive_lipschitz_kinetic_bound_fails_continuum_ratio`, 2026-12-02.
  `leanprover/lean4:v4.32.0`, Mathlib.

  Unconditionally discharges the assumed defect lower bound `hdefect_lb` in
  `R2ZeroModeH2OddKineticResamplingBridge.naive_lipschitz_kinetic_bound_fails_continuum_ratio`
  by proving four constructive steps on the actual 4D `SU(2)` Wilson transfer kernel
  `wilsonTransferKernel (spatialTorus3D L) β`:

  1. **Exact `S³` / `SU(2)` Tilted Single-Link Schwinger–Dyson Defect Lower Bound:**
     * `tiltedS3Mean t := s3Moment t 1 / s3Moment t 0`, with `0 ≤ tiltedS3Mean t` for all `0 ≤ t`
       (`tiltedS3Mean_nonneg`).
     * From `ContinuousS3IntegralBridge.s3Moment_sd_base` (`t * m_2 = t * m_0 - 3 * m_1`) and
       `1 - x^2 ≤ 2 * (1 - x)` on `[-1, 1]`, proves:
         `3 / (2 * t + 3) ≤ 1 - tiltedS3Mean t` (`one_sub_tiltedS3Mean_ge`) for all `0 ≤ t`.
     * By right- and inversion-invariance of `su2Haar` and the exact `SU(2)` identity
       `halfReTr (w * g⁻¹) + halfReTr (w * g) = 2 * halfReTr w * halfReTr g`, proves for ANY
       `u₀ h : SU2Mat` and `0 ≤ t`:
         `(3 / (2 * t + 3)) * ∫ g, exp (t * halfReTr (g * h⁻¹)) ∂su2Haar
           ≤ ∫ g, (1 - halfReTr (u₀ * g⁻¹)) * exp (t * halfReTr (g * h⁻¹)) ∂su2Haar`
       (`su2_tilted_defect_ge`).
     * Using the exact `ℝ⁴` quaternion dot-product representation
       `halfReTr (g * a⁻¹) = ∑ j : Fin 4, (su2ToS3 g).1 j * (su2ToS3 a).1 j`, proves that for any
       finite family `A : Fin k → SU2Mat` (equivalently `W = ∑ i, (A i).val`), there exist
       `0 ≤ c ≤ k` and `h : SU2Mat` with `halfRe (g.val * star W) = c * halfReTr (g * h⁻¹)` for
       all `g : SU2Mat` (`su2_matrix_sum_tilt_repr`).

  2. **Exact 6-Staple Decomposition of a Single Middle-Slice Link `U₁(e₀)` at `L ≥ 2`:**
     * In `wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ * wilsonTransferKernel (spatialTorus3D L) β U₁ U₂`,
       the two `(β / 2) * spatialWilsonAction U₁` factors combine to `β * spatialWilsonAction U₁`,
       while `interSliceKinetic U₀ U₁` and `interSliceKinetic U₁ U₂` each carry coefficient `β`.
     * For `L ≥ 2`, every spatial plaquette of `spatialTorus3D L` has 4 pairwise distinct edges,
       and every spatial edge `e₀` belongs to exactly 4 spatial plaquettes plus 2 temporal-gauge
       inter-slice links (`U₀ e₀` and `U₂ e₀`), giving `c_staple = 6` exact `SU2Mat` staples.
     * Consequently, for fixed `U₀, U₁, U₂` and `β ≥ 0`, there exist `C_rest > 0`, `0 ≤ t ≤ 6 * β`,
       and `h : SU2Mat` (all independent of `g : SU2Mat`) such that for every `g : SU2Mat`,
         `K_β(U₀, update U₁ e₀ g) * K_β(update U₁ e₀ g, U₂) = C_rest * exp (t * halfReTr (g * h⁻¹))`
       (`twoStepKernel_singleLink_staple_factor`).

  3. **Stationary 3-Slice Conditioning & Unconditional `meanKineticDefect` Lower Bound:**
     * Lifts `oneStepJointExpect E (fun U₀ U₁ => 1 - halfRe ((U₀ e₀).val * star (U₁ e₀).val))` to
       the stationary 3-slice integral via `E.eigen`, applies Fubini and single-link resampling
       `updateMap e₀` on `sliceHaar`, invokes `su2_tilted_defect_ge` with `t ≤ 6 * β`, and
       reassembles normalization to obtain the per-link bound `3 / (12 * β + 3) ≤ ...`
       (`oneStepJointExpect_edgeDefect_ge`).
     * Averaging over all `3 * L^3` edges yields the **unconditional headline theorem**
       (`meanKineticDefect_ge_inv_linear_beta`):
       for EVERY `L ≥ 2`, EVERY `β ≥ 0`, and EVERY `E : PrincipalEigenpair (spatialTorus3D L) β`:
         `3 / (12 * β + 3) ≤ meanKineticDefect E` (equivalently `1 / (4 * β + 1) ≤ meanKineticDefect E`).

  4. **Unconditional Discharge of `naive_lipschitz_kinetic_bound_fails_continuum_ratio`:**
     * `naive_lipschitz_kinetic_bound_fails_continuum_ratio_unconditional`: along ANY trajectory
       `(L_k, β_k, E_k, α_k, a_k)` with `L_k ≥ 2`, `β_k ≥ 0`,
       `((L_k : ℝ) ^ 2) / (12 * β_k + 3) → +∞` (including asymptotic freedom `β_k = O(log L_k)`),
       and `0 < a_k ≤ A`, both the unnormalized and `a_k`-normalized raw temporal-gauge Lipschitz
       kinetic ratio certificates diverge to `+∞` with **zero assumed defect lower bound**.
     * `naive_lipschitz_kinetic_bound_fails_continuum_ratio_of_beta_ge`: direct specialization
       plugging `meanKineticDefect_ge_inv_linear_beta` into
       `R2ZeroModeH2OddKineticResamplingBridge.naive_lipschitz_kinetic_bound_fails_continuum_ratio`
       whenever `β_k ≥ β₀ > 0` and `(L_k : ℝ) ^ 2 / β_k → +∞`.

  classification: derived_lemma; unconditional raw temporal-gauge kinetic-defect lower bound via
  exact `S³` Schwinger–Dyson IBP and 6-staple 3-slice conditioning on the actual 4D `SU(2)` Wilson
  transfer operator, unconditionally discharging the failure of the naive raw temporal-gauge
  link-Lipschitz upper certificate.
  Classical.  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - Discharges ONLY the failure of the raw temporal-gauge link-Lipschitz upper certificate
    `(72 * L^2 * meanKineticDefect E) / Var_π(oddY2Obs 0 α)`.
  - Does NOT lower-bound gauge-minimized kinetic defects
    `inf_h E_{π, P}[interSliceDefect(U_0, gaugeAct h U_1)]`, and does NOT lower-bound or
    upper-bound the true Rayleigh ratio `oddY2Rayleigh E n α`, which remains strictly separate.
  - Does NOT prove or refute `ZeroModeH2` at weak coupling, does NOT construct a continuum limit,
    and does NOT prove a 4D `SU(2)` Yang–Mills mass gap.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.Bridge.S3SchwingerDysonIntegralBridge
import MathIR.YM.R2ZeroModeH2OddKineticResamplingBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

namespace MathIR.YM.R2ZeroModeH2RawKineticDefectLBBridge

open scoped BigOperators
open MeasureTheory Filter Topology Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.Bridge.S3SchwingerDysonIntegral
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.R2ZeroModeCoordinate
open MathIR.YM.R2ZeroModeH2OddWitnessVarianceBridge
open MathIR.YM.R2ZeroModeH2OddKineticResamplingBridge
open MathIR.Bridge.CompactGroupOSInstantiation

noncomputable section

local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℂ

-- ============================================================================
-- Section 1: Exact `S³` / `SU(2)` Tilted Single-Link Schwinger–Dyson
--            Defect Lower Bound (`1 - m(t) ≥ 3 / (2t + 3)`)
-- ============================================================================

section SingleLinkS3SD

/-- Exact tilted `S³` (`SU(2)`) single-link mean `m(t) = E_t[x] = s3Moment t 1 / s3Moment t 0`. -/
def tiltedS3Mean (t : ℝ) : ℝ :=
  s3Moment t 1 / s3Moment t 0

/-- For every `t ≥ 0`, `s3Moment t 1 ≥ 0` (by antisymmetry under `x ↦ -x` and monotonicity of `exp`). -/
lemma s3Moment_one_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ s3Moment t 1 := by
  have hneg : ∫ x in (-1 : ℝ)..1, (-x) * s3Weight t (-x) = s3Moment t 1 := by
    have h := intervalIntegral.integral_comp_neg (f := fun x : ℝ => x * s3Weight t x)
      (a := (-1 : ℝ)) (b := 1)
    simpa [s3Moment] using h
  have hsum : 2 * s3Moment t 1 =
      ∫ x in (-1 : ℝ)..1,
        (x * (Real.exp (t * x) - Real.exp (-(t * x))) * Real.sqrt (1 - x ^ 2)) := by
    have h1 : IntervalIntegrable (fun x : ℝ => x * s3Weight t x) volume (-1) 1 := by
      simpa [pow_one] using s3Moment_integrable t 1 (-1) 1
    have h2 : IntervalIntegrable (fun x : ℝ => (-x) * s3Weight t (-x)) volume (-1) 1 := by
      have hc : Continuous (fun x : ℝ => (-x) * s3Weight t (-x)) :=
        continuous_neg.mul ((s3Weight_continuous t).comp continuous_neg)
      exact hc.intervalIntegrable (-1) 1
    calc 2 * s3Moment t 1
        = (∫ x in (-1 : ℝ)..1, x * s3Weight t x) +
            (∫ x in (-1 : ℝ)..1, (-x) * s3Weight t (-x)) := by
          rw [hneg]; unfold s3Moment; simp only [pow_one]; ring
      _ = ∫ x in (-1 : ℝ)..1, (x * s3Weight t x + (-x) * s3Weight t (-x)) :=
          (intervalIntegral.integral_add h1 h2).symm
      _ = ∫ x in (-1 : ℝ)..1,
            (x * (Real.exp (t * x) - Real.exp (-(t * x))) * Real.sqrt (1 - x ^ 2)) := by
          refine intervalIntegral.integral_congr fun x _ => ?_
          simp only [s3Weight]
          have hsq : (-x) ^ 2 = x ^ 2 := by ring
          have htx : t * -x = -(t * x) := by ring
          rw [hsq, htx]
          ring
  have hnn : 0 ≤ ∫ x in (-1 : ℝ)..1,
      (x * (Real.exp (t * x) - Real.exp (-(t * x))) * Real.sqrt (1 - x ^ 2)) := by
    refine intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun x _ => ?_
    refine mul_nonneg ?_ (Real.sqrt_nonneg _)
    rcases le_total 0 x with hx | hx
    · have hexp : Real.exp (-(t * x)) ≤ Real.exp (t * x) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_nonneg hx (sub_nonneg.mpr hexp)
    · have hexp : Real.exp (t * x) ≤ Real.exp (-(t * x)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_nonneg_of_nonpos_of_nonpos hx (sub_nonpos.mpr hexp)
  linarith

/-- For every `t ≥ 0`, the tilted `S³` mean is nonnegative: `0 ≤ tiltedS3Mean t`. -/
theorem tiltedS3Mean_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ tiltedS3Mean t :=
  div_nonneg (s3Moment_one_nonneg ht) (s3Moment_zero_pos t).le

/-- **Exact `S³` Tilted Single-Link Schwinger–Dyson Defect Lower Bound:**
    for every `t ≥ 0`, `3 / (2 * t + 3) ≤ 1 - tiltedS3Mean t`. -/
theorem one_sub_tiltedS3Mean_ge {t : ℝ} (ht : 0 ≤ t) :
    3 / (2 * t + 3) ≤ 1 - tiltedS3Mean t := by
  have hsd : 3 * s3Moment t 1 = t * (s3Moment t 0 - s3Moment t 2) := by
    linarith [s3Moment_sd_base t]
  have hdiff_eq : s3Moment t 0 - s3Moment t 2 =
      ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * s3Weight t x := by
    have h0 := s3Moment_integrable t 0 (-1) 1
    have h2 := s3Moment_integrable t 2 (-1) 1
    unfold s3Moment
    rw [← intervalIntegral.integral_sub h0 h2]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  have hrhs_eq : 2 * (s3Moment t 0 - s3Moment t 1) =
      ∫ x in (-1 : ℝ)..1, 2 * (1 - x) * s3Weight t x := by
    have h0 := s3Moment_integrable t 0 (-1) 1
    have h1 := s3Moment_integrable t 1 (-1) 1
    unfold s3Moment
    rw [← intervalIntegral.integral_sub h0 h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  have hmono : s3Moment t 0 - s3Moment t 2 ≤ 2 * (s3Moment t 0 - s3Moment t 1) := by
    rw [hdiff_eq, hrhs_eq]
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) ?_ ?_ fun x hx => ?_
    · exact ((continuous_const.sub (continuous_pow 2)).mul (s3Weight_continuous t)).intervalIntegrable _ _
    · exact ((continuous_const.mul (continuous_const.sub continuous_id)).mul
        (s3Weight_continuous t)).intervalIntegrable _ _
    · have hpoly : 1 - x ^ 2 ≤ 2 * (1 - x) := by nlinarith [hx.1, hx.2]
      exact mul_le_mul_of_nonneg_right hpoly (s3Weight_nonneg t x)
  have h3m1 : 3 * s3Moment t 1 ≤ 2 * t * (s3Moment t 0 - s3Moment t 1) := by
    have := mul_le_mul_of_nonneg_left hmono ht
    linarith
  have hmain : 3 * s3Moment t 0 ≤ (2 * t + 3) * (s3Moment t 0 - s3Moment t 1) := by
    linarith
  have hm0_pos : 0 < s3Moment t 0 := s3Moment_zero_pos t
  have hden_pos : 0 < 2 * t + 3 := by linarith
  unfold tiltedS3Mean
  have hsub : 1 - s3Moment t 1 / s3Moment t 0 = (s3Moment t 0 - s3Moment t 1) / s3Moment t 0 := by
    field_simp [hm0_pos.ne']
  rw [hsub, div_le_div_iff₀ hden_pos hm0_pos]
  linarith

/-- Exact `su2Haar` partition integral `∫ g, exp (t * halfReTr g) ∂su2Haar = (2 / π) * s3Moment t 0`. -/
lemma su2Haar_integral_exp_halfReTr (t : ℝ) :
    ∫ g, Real.exp (t * halfReTr g) ∂su2Haar = (2 / Real.pi) * s3Moment t 0 := by
  have hf : Continuous (fun x : ℝ => Real.exp (t * x)) := by fun_prop
  rw [su2Haar_integral_halfReTr_eq_semicircle hf]
  congr 1
  unfold s3Moment s3Weight
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

/-- Exact `su2Haar` first-moment integral
    `∫ g, halfReTr g * exp (t * halfReTr g) ∂su2Haar = (2 / π) * s3Moment t 1`. -/
lemma su2Haar_integral_halfReTr_mul_exp (t : ℝ) :
    ∫ g, halfReTr g * Real.exp (t * halfReTr g) ∂su2Haar = (2 / Real.pi) * s3Moment t 1 := by
  have hf : Continuous (fun x : ℝ => x * Real.exp (t * x)) := by fun_prop
  rw [su2Haar_integral_halfReTr_eq_semicircle hf]
  congr 1
  unfold s3Moment s3Weight
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

/-- Exact `SU(2)` trace-addition identity:
    `halfReTr (w * g⁻¹) + halfReTr (w * g) = 2 * halfReTr w * halfReTr g`. -/
lemma halfReTr_mul_inv_add_mul (w g : SU2Mat) :
    halfReTr (w * g⁻¹) + halfReTr (w * g) = 2 * halfReTr w * halfReTr g := by
  have hw11 := (su2Mat_entries w).1
  have hw10 := (su2Mat_entries w).2.1
  have hg11 := (su2Mat_entries g).1
  have hg10 := (su2Mat_entries g).2.1
  unfold halfReTr
  change (Matrix.trace (w.val * star g.val)).re / 2 +
      (Matrix.trace (w.val * g.val)).re / 2 =
    2 * ((Matrix.trace w.val).re / 2) * ((Matrix.trace g.val).re / 2)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Fin.sum_univ_two, hw11, hw10, hg11, hg10, Complex.add_re, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

/-- Exact `SU(2)` trace cyclicity `halfReTr (A * B) = halfReTr (B * A)`. -/
lemma halfReTr_mul_comm (A B : SU2Mat) : halfReTr (A * B) = halfReTr (B * A) := by
  unfold halfReTr
  change (Matrix.trace (A.val * B.val)).re / 2 = (Matrix.trace (B.val * A.val)).re / 2
  rw [Matrix.trace_mul_comm]

/-- Rotational / inversion symmetry evaluation of the tilted `SU(2)` correlation integral:
    `∫ g, halfReTr (u₀ * g⁻¹) * exp (t * halfReTr (g * h⁻¹)) ∂su2Haar =
      halfReTr (u₀ * h⁻¹) * ((2 / π) * s3Moment t 1)`. -/
theorem su2Haar_tilted_corr_eq (t : ℝ) (u₀ h : SU2Mat) :
    ∫ g, halfReTr (u₀ * g⁻¹) * Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar =
      halfReTr (u₀ * h⁻¹) * ((2 / Real.pi) * s3Moment t 1) := by
  -- Change variables `g ↦ g * h` by right-invariance of `su2Haar`.
  have hshift :
      ∫ g, halfReTr (u₀ * g⁻¹) * Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar =
        ∫ g', halfReTr ((u₀ * h⁻¹) * g'⁻¹) * Real.exp (t * halfReTr g') ∂su2Haar := by
    have hmp := measurePreserving_mul_right su2Haar h
    have hc : Continuous (fun g : SU2Mat => halfReTr (u₀ * g⁻¹) * Real.exp (t * halfReTr (g * h⁻¹))) :=
      (continuous_halfReTr.comp (continuous_const.mul continuous_inv)).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_halfReTr.comp (continuous_id.mul continuous_const))))
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun g' => ?_)
    dsimp only
    have h1 : u₀ * (g' * h)⁻¹ = (u₀ * h⁻¹) * g'⁻¹ := by group
    have h2 : g' * h * h⁻¹ = g' := by group
    rw [h1, h2]
  rw [hshift]
  set w : SU2Mat := u₀ * h⁻¹
  have hc1 : Continuous (fun g' : SU2Mat => halfReTr (w * g'⁻¹) * Real.exp (t * halfReTr g')) :=
    (continuous_halfReTr.comp (continuous_const.mul continuous_inv)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_halfReTr))
  have hc2 : Continuous (fun g' : SU2Mat => halfReTr (w * g') * Real.exp (t * halfReTr g')) :=
    (continuous_halfReTr.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_halfReTr))
  -- Change variables `g' ↦ g'⁻¹` by inversion-invariance of `su2Haar`.
  have hinv :
      ∫ g', halfReTr (w * g'⁻¹) * Real.exp (t * halfReTr g') ∂su2Haar =
        ∫ g', halfReTr (w * g') * Real.exp (t * halfReTr g') ∂su2Haar := by
    conv_lhs => rw [← measurePreserving_inv_su2Haar.map_eq]
    rw [integral_map measurePreserving_inv_su2Haar.measurable.aemeasurable hc1.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun g' => ?_)
    dsimp only
    rw [inv_inv, halfReTr_inv]
  have hint1 : Integrable (fun g' : SU2Mat => halfReTr (w * g'⁻¹) * Real.exp (t * halfReTr g'))
      su2Haar :=
    hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun g' : SU2Mat => halfReTr (w * g') * Real.exp (t * halfReTr g'))
      su2Haar :=
    hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdouble :
      2 * ∫ g', halfReTr (w * g'⁻¹) * Real.exp (t * halfReTr g') ∂su2Haar =
        2 * (halfReTr w * ∫ g', halfReTr g' * Real.exp (t * halfReTr g') ∂su2Haar) := by
    calc 2 * ∫ g', halfReTr (w * g'⁻¹) * Real.exp (t * halfReTr g') ∂su2Haar
        = (∫ g', halfReTr (w * g'⁻¹) * Real.exp (t * halfReTr g') ∂su2Haar) +
            (∫ g', halfReTr (w * g') * Real.exp (t * halfReTr g') ∂su2Haar) := by
          rw [← hinv]; ring
      _ = ∫ g', (halfReTr (w * g'⁻¹) * Real.exp (t * halfReTr g') +
            halfReTr (w * g') * Real.exp (t * halfReTr g')) ∂su2Haar :=
          (integral_add hint1 hint2).symm
      _ = ∫ g', (2 * halfReTr w) * (halfReTr g' * Real.exp (t * halfReTr g')) ∂su2Haar := by
          refine integral_congr_ae (Eventually.of_forall fun g' => ?_)
          have hadd := halfReTr_mul_inv_add_mul w g'
          calc halfReTr (w * g'⁻¹) * Real.exp (t * halfReTr g') +
                halfReTr (w * g') * Real.exp (t * halfReTr g')
              = (halfReTr (w * g'⁻¹) + halfReTr (w * g')) * Real.exp (t * halfReTr g') := by ring
            _ = (2 * halfReTr w * halfReTr g') * Real.exp (t * halfReTr g') := by rw [hadd]
            _ = (2 * halfReTr w) * (halfReTr g' * Real.exp (t * halfReTr g')) := by ring
      _ = (2 * halfReTr w) * ∫ g', halfReTr g' * Real.exp (t * halfReTr g') ∂su2Haar :=
          integral_const_mul _ _
      _ = 2 * (halfReTr w * ∫ g', halfReTr g' * Real.exp (t * halfReTr g') ∂su2Haar) := by ring
  rw [← su2Haar_integral_halfReTr_mul_exp t]
  linarith

/-- **Unconditional Tilted `SU(2)` Single-Link Defect Lower Bound:**
    for ANY `t ≥ 0` and ANY `u₀ h : SU2Mat`,
    `(3 / (2 * t + 3)) * ∫ g, exp (t * halfReTr (g * h⁻¹)) ∂su2Haar
      ≤ ∫ g, (1 - halfReTr (u₀ * g⁻¹)) * exp (t * halfReTr (g * h⁻¹)) ∂su2Haar`. -/
theorem su2_tilted_defect_ge {t : ℝ} (ht : 0 ≤ t) (u₀ h : SU2Mat) :
    (3 / (2 * t + 3)) * (∫ g, Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar) ≤
      ∫ g, (1 - halfReTr (u₀ * g⁻¹)) * Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar := by
  have hint_exp : Integrable (fun g : SU2Mat => Real.exp (t * halfReTr (g * h⁻¹))) su2Haar := by
    have hc : Continuous (fun g : SU2Mat => Real.exp (t * halfReTr (g * h⁻¹))) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_halfReTr.comp (continuous_id.mul continuous_const)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_corr : Integrable
      (fun g : SU2Mat => halfReTr (u₀ * g⁻¹) * Real.exp (t * halfReTr (g * h⁻¹))) su2Haar := by
    have hc : Continuous
        (fun g : SU2Mat => halfReTr (u₀ * g⁻¹) * Real.exp (t * halfReTr (g * h⁻¹))) :=
      (continuous_halfReTr.comp (continuous_const.mul continuous_inv)).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_halfReTr.comp (continuous_id.mul continuous_const))))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpart : ∫ g, Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar = (2 / Real.pi) * s3Moment t 0 := by
    have hmp := measurePreserving_mul_right su2Haar h
    have hc : Continuous (fun g : SU2Mat => Real.exp (t * halfReTr (g * h⁻¹))) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_halfReTr.comp (continuous_id.mul continuous_const)))
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable]
    have hrew : (fun g' : SU2Mat => Real.exp (t * halfReTr ((g' * h) * h⁻¹))) =
        fun g' => Real.exp (t * halfReTr g') := by
      funext g'; simp [mul_assoc]
    rw [hrew, su2Haar_integral_exp_halfReTr]
  have hsplit :
      ∫ g, (1 - halfReTr (u₀ * g⁻¹)) * Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar =
        (∫ g, Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar) -
          (∫ g, halfReTr (u₀ * g⁻¹) * Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar) := by
    rw [← integral_sub hint_exp hint_corr]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    ring
  rw [hsplit, hpart, su2Haar_tilted_corr_eq]
  have hpi_pos : (0 : ℝ) < 2 / Real.pi := by positivity
  have hm1_nn : 0 ≤ (2 / Real.pi) * s3Moment t 1 := mul_nonneg hpi_pos.le (s3Moment_one_nonneg ht)
  have hw_le : halfReTr (u₀ * h⁻¹) ≤ 1 := (halfReTr_mem_Icc (u₀ * h⁻¹)).2
  have hstep1 :
      (2 / Real.pi) * s3Moment t 0 - (2 / Real.pi) * s3Moment t 1 ≤
        (2 / Real.pi) * s3Moment t 0 - halfReTr (u₀ * h⁻¹) * ((2 / Real.pi) * s3Moment t 1) := by
    nlinarith
  have hsd := one_sub_tiltedS3Mean_ge ht
  have hm0_pos : 0 < s3Moment t 0 := s3Moment_zero_pos t
  have hstep2 :
      (3 / (2 * t + 3)) * ((2 / Real.pi) * s3Moment t 0) ≤
        (2 / Real.pi) * s3Moment t 0 - (2 / Real.pi) * s3Moment t 1 := by
    have hmul := mul_le_mul_of_nonneg_right hsd (mul_pos hpi_pos hm0_pos).le
    have hrhs : (1 - tiltedS3Mean t) * ((2 / Real.pi) * s3Moment t 0) =
        (2 / Real.pi) * s3Moment t 0 - (2 / Real.pi) * s3Moment t 1 := by
      unfold tiltedS3Mean
      field_simp [hm0_pos.ne']
    linarith
  exact hstep2.trans hstep1

/-- Exact `ℝ⁴` quaternion dot-product identity for `halfReTr (g * a⁻¹)`. -/
lemma halfReTr_mul_inv_eq_dot4 (g a : SU2Mat) :
    halfReTr (g * a⁻¹) = ∑ j : Fin 4, (su2ToS3 g).1 j * (su2ToS3 a).1 j := by
  have hg11 := (su2Mat_entries g).1
  have hg10 := (su2Mat_entries g).2.1
  have ha11 := (su2Mat_entries a).1
  have ha10 := (su2Mat_entries a).2.1
  unfold halfReTr su2ToS3
  change (Matrix.trace (g.val * star a.val)).re / 2 = _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Fin.sum_univ_two, Fin.sum_univ_four, hg11, hg10, ha11, ha10,
    Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- **Quaternion / `SU(2)` Staple-Sum Tilt Representation:**
    for any finite family `A : Fin k → SU2Mat`, there exist `c : ℝ` with `0 ≤ c ≤ k` and
    `h : SU2Mat` such that for every `g : SU2Mat`,
      `∑ i : Fin k, halfReTr (g * (A i)⁻¹) = c * halfReTr (g * h⁻¹)`. -/
theorem su2_staple_sum_tilt_repr {k : ℕ} (A : Fin k → SU2Mat) :
    ∃ (c : ℝ) (h : SU2Mat), 0 ≤ c ∧ c ≤ (k : ℝ) ∧
      ∀ g : SU2Mat, ∑ i : Fin k, halfReTr (g * (A i)⁻¹) = c * halfReTr (g * h⁻¹) := by
  let v : Fin 4 → ℝ := fun j => ∑ i : Fin k, (su2ToS3 (A i)).1 j
  let c : ℝ := Real.sqrt (sqNorm4 v)
  have hsq_nn : 0 ≤ sqNorm4 v := by
    unfold sqNorm4; positivity
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hsq_le : sqNorm4 v ≤ (k : ℝ) ^ 2 := by
    have hexpand : sqNorm4 v = ∑ i : Fin k, ∑ i' : Fin k, halfReTr (A i * (A i')⁻¹) := by
      have h1 : sqNorm4 v = ∑ j : Fin 4, v j * v j := by
        unfold sqNorm4; simp [Fin.sum_univ_four, sq]
      rw [h1]
      simp_rw [v, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      exact (halfReTr_mul_inv_eq_dot4 (A i) (A i')).symm
    rw [hexpand]
    calc ∑ i : Fin k, ∑ i' : Fin k, halfReTr (A i * (A i')⁻¹)
        ≤ ∑ _i : Fin k, ∑ _i' : Fin k, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ =>
            (halfReTr_mem_Icc (A i * (A i')⁻¹)).2
      _ = (k : ℝ) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
  have hc_le : c ≤ (k : ℝ) := by
    have hsqrt : Real.sqrt (sqNorm4 v) ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (Nat.cast_nonneg k)] at hsqrt
  by_cases hc0 : c = 0
  · refine ⟨0, 1, le_refl 0, Nat.cast_nonneg k, fun g => ?_⟩
    have hsq0 : sqNorm4 v = 0 := by
      have h := Real.sq_sqrt hsq_nn
      change c ^ 2 = sqNorm4 v at h
      rw [hc0] at h
      linarith
    have hv0 : ∀ j : Fin 4, v j = 0 := by
      have hv_eq : v = 0 := (sqNorm4_eq_zero_iff v).mp hsq0
      intro j; exact congrFun hv_eq j
    simp_rw [halfReTr_mul_inv_eq_dot4]
    rw [Finset.sum_comm]
    have hzero : ∑ j : Fin 4, ∑ i : Fin k, (su2ToS3 g).1 j * (su2ToS3 (A i)).1 j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum]
      change (su2ToS3 g).1 j * v j = 0
      rw [hv0 j, mul_zero]
    rw [hzero, zero_mul]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
    have hunit : sqNorm4 (fun j : Fin 4 => v j / c) = 1 := by
      have hcsq : c ^ 2 = sqNorm4 v := Real.sq_sqrt hsq_nn
      unfold sqNorm4
      have hrew : (v 0 / c) ^ 2 + (v 1 / c) ^ 2 + (v 2 / c) ^ 2 + (v 3 / c) ^ 2 =
          (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / c ^ 2 := by ring
      rw [hrew, hcsq]
      change sqNorm4 v / sqNorm4 v = 1
      have hsq_ne : sqNorm4 v ≠ 0 := by
        intro h0; exact hc0 (by simp [c, h0])
      exact div_self hsq_ne
    let q : S3 := ⟨fun j => v j / c, hunit⟩
    let h : SU2Mat := s3ToSU2 q
    have hh_coord : ∀ j : Fin 4, (su2ToS3 h).1 j = v j / c := by
      intro j
      have hinv := su2ToS3Homeomorph.right_inv q
      have h1 : (su2ToS3 (s3ToSU2 q)).1 = q.1 := congrArg Subtype.val hinv
      exact congrFun h1 j
    refine ⟨c, h, hc_nn, hc_le, fun g => ?_⟩
    simp_rw [halfReTr_mul_inv_eq_dot4, hh_coord]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    change (su2ToS3 g).1 j * v j = c * ((su2ToS3 g).1 j * (v j / c))
    field_simp [hc_pos.ne']

/-- Matrix-sum form of `su2_staple_sum_tilt_repr`: for `W = ∑ i : Fin k, (A i).val`,
    there exist `0 ≤ c ≤ k` and `h : SU2Mat` such that for all `g : SU2Mat`,
      `halfRe (g.val * star W) = c * halfReTr (g * h⁻¹)`. -/
theorem su2_matrix_sum_tilt_repr {k : ℕ} (A : Fin k → SU2Mat) :
    ∃ (c : ℝ) (h : SU2Mat), 0 ≤ c ∧ c ≤ (k : ℝ) ∧
      ∀ g : SU2Mat,
        halfRe (g.val * star (∑ i : Fin k, (A i).val)) = c * halfReTr (g * h⁻¹) := by
  rcases su2_staple_sum_tilt_repr A with ⟨c, h, hc0, hck, hrepr⟩
  refine ⟨c, h, hc0, hck, fun g => ?_⟩
  rw [← hrepr g]
  rw [star_sum, Matrix.mul_sum]
  unfold halfRe
  rw [Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => rfl

end SingleLinkS3SD

-- ============================================================================
-- Section 2: Exact 6-Staple Decomposition of a Single Middle-Slice Link `U₁(e₀)`
--            at `L ≥ 2`
-- ============================================================================

section SixStapleDecomposition

variable {L : ℕ} [NeZero L]

local notation "Cfg" => SpatialConfig (spatialTorus3D L)

/-- For `L ≥ 2`, `x + 1 ≠ x` in `Fin L`. -/
private lemma fin_add_one_ne_self (hL : 2 ≤ L) (x : Fin L) : x + 1 ≠ x := by
  intro h
  have h1 : (1 : Fin L) = 0 := by
    have := congrArg (fun z : Fin L => z - x) h
    simpa using this
  have hval : ((1 : Fin L) : ℕ) = ((0 : Fin L) : ℕ) := congrArg Fin.val h1
  have h1val : ((1 : Fin L) : ℕ) = 1 % L := rfl
  have h0val : ((0 : Fin L) : ℕ) = 0 := rfl
  rw [h1val, h0val, Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- For `L ≥ 2`, every plaquette of `spatialTorus3D L` has 4 pairwise distinct edges. -/
theorem spatialTorus3D_plaq_edges_distinct (hL : 2 ≤ L) (p : (spatialTorus3D L).Plaq) :
    (spatialTorus3D L).p0 p ≠ (spatialTorus3D L).p1 p ∧
    (spatialTorus3D L).p0 p ≠ (spatialTorus3D L).p2 p ∧
    (spatialTorus3D L).p0 p ≠ (spatialTorus3D L).p3 p ∧
    (spatialTorus3D L).p1 p ≠ (spatialTorus3D L).p2 p ∧
    (spatialTorus3D L).p1 p ≠ (spatialTorus3D L).p3 p ∧
    (spatialTorus3D L).p2 p ≠ (spatialTorus3D L).p3 p := by
  rcases p with ⟨⟨x, y, z⟩, d⟩
  fin_cases d <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;>
    simp only [spatialTorus3D, Prod.mk.injEq, Fin.mk.injEq] at h
  · omega
  · exact fin_add_one_ne_self hL y h.1.2.1.symm
  · omega
  · omega
  · exact fin_add_one_ne_self hL x h.1.1
  · omega
  · omega
  · exact fin_add_one_ne_self hL z h.1.2.2.symm
  · omega
  · omega
  · exact fin_add_one_ne_self hL y h.1.2.1
  · omega
  · omega
  · exact fin_add_one_ne_self hL x h.1.1.symm
  · omega
  · omega
  · exact fin_add_one_ne_self hL z h.1.2.2
  · omega

/-- The four links of a spatial plaquette in holonomy order. -/
def spatialTorus3DPlaquetteBoundary (p : (spatialTorus3D L).Plaq) :
    List (spatialTorus3D L).Edge :=
  let S := spatialTorus3D L
  [S.p0 p, S.p1 p, S.p2 p, S.p3 p]

/-- The two links at the base of a plaquette determine it among plaquettes
that contain both links, including on the side-two torus. -/
theorem spatialTorus3D_eq_of_base_links_mem (hL : 2 ≤ L)
    (p q : (spatialTorus3D L).Plaq)
    (h0 : (spatialTorus3D L).p0 q ∈ spatialTorus3DPlaquetteBoundary p)
    (h3 : (spatialTorus3D L).p3 q ∈ spatialTorus3DPlaquetteBoundary p) : q = p := by
  rcases p with ⟨⟨x, y, z⟩, d⟩
  rcases q with ⟨⟨u, v, w⟩, e⟩
  have hx : x + 1 ≠ x := fin_add_one_ne_self hL x
  have hy : y + 1 ≠ y := fin_add_one_ne_self hL y
  have hz : z + 1 ≠ z := fin_add_one_ne_self hL z
  simp only [spatialTorus3DPlaquetteBoundary, List.mem_cons, List.not_mem_nil, or_false] at h0 h3
  fin_cases d <;> fin_cases e <;>
    simp only [spatialTorus3D, Prod.mk.injEq, Fin.mk.injEq, and_true] at h0 h3 ⊢ <;> grind

/-- Every other plaquette has a boundary link external to the marked one. -/
theorem spatialTorus3D_other_plaquette_has_external_link (hL : 2 ≤ L)
    {p q : (spatialTorus3D L).Plaq} (hq : q ≠ p) :
    ∃ e : (spatialTorus3D L).Edge,
      e ∈ spatialTorus3DPlaquetteBoundary q ∧ e ∉ spatialTorus3DPlaquetteBoundary p := by
  by_cases h0 : (spatialTorus3D L).p0 q ∈ spatialTorus3DPlaquetteBoundary p
  · refine ⟨(spatialTorus3D L).p3 q, by simp [spatialTorus3DPlaquetteBoundary], ?_⟩
    exact fun h3 => hq (spatialTorus3D_eq_of_base_links_mem hL p q h0 h3)
  · exact ⟨(spatialTorus3D L).p0 q, by simp [spatialTorus3DPlaquetteBoundary], h0⟩

/-- The 4 spatial plaquettes incident to an edge `e₀` on `spatialTorus3D L`:
    `q0` contains `e₀` at `p0`, `q1` at `p1`, `q2` at `p2`, `q3` at `p3`. -/
private def incidentPlaq0 (e₀ : (spatialTorus3D L).Edge) : (spatialTorus3D L).Plaq :=
  match e₀.2 with
  | ⟨0, _⟩ => (e₀.1, ⟨0, by omega⟩)
  | ⟨1, _⟩ => (e₀.1, ⟨1, by omega⟩)
  | ⟨2, _⟩ => (e₀.1, ⟨2, by omega⟩)

private def incidentPlaq1 (e₀ : (spatialTorus3D L).Edge) : (spatialTorus3D L).Plaq :=
  match e₀.2 with
  | ⟨0, _⟩ => ((e₀.1.1, e₀.1.2.1, e₀.1.2.2 - 1), ⟨2, by omega⟩)
  | ⟨1, _⟩ => ((e₀.1.1 - 1, e₀.1.2.1, e₀.1.2.2), ⟨0, by omega⟩)
  | ⟨2, _⟩ => ((e₀.1.1, e₀.1.2.1 - 1, e₀.1.2.2), ⟨1, by omega⟩)

private def incidentPlaq2 (e₀ : (spatialTorus3D L).Edge) : (spatialTorus3D L).Plaq :=
  match e₀.2 with
  | ⟨0, _⟩ => ((e₀.1.1, e₀.1.2.1 - 1, e₀.1.2.2), ⟨0, by omega⟩)
  | ⟨1, _⟩ => ((e₀.1.1, e₀.1.2.1, e₀.1.2.2 - 1), ⟨1, by omega⟩)
  | ⟨2, _⟩ => ((e₀.1.1 - 1, e₀.1.2.1, e₀.1.2.2), ⟨2, by omega⟩)

private def incidentPlaq3 (e₀ : (spatialTorus3D L).Edge) : (spatialTorus3D L).Plaq :=
  match e₀.2 with
  | ⟨0, _⟩ => (e₀.1, ⟨2, by omega⟩)
  | ⟨1, _⟩ => (e₀.1, ⟨0, by omega⟩)
  | ⟨2, _⟩ => (e₀.1, ⟨1, by omega⟩)

private lemma p0_eq_iff (e₀ : (spatialTorus3D L).Edge) (p : (spatialTorus3D L).Plaq) :
    (spatialTorus3D L).p0 p = e₀ ↔ p = incidentPlaq0 e₀ := by
  rcases e₀ with ⟨⟨x0, y0, z0⟩, d0⟩
  rcases p with ⟨⟨x, y, z⟩, d⟩
  fin_cases d0 <;> fin_cases d <;>
    simp [spatialTorus3D, incidentPlaq0, Prod.mk.injEq]

private lemma p1_eq_iff (e₀ : (spatialTorus3D L).Edge) (p : (spatialTorus3D L).Plaq) :
    (spatialTorus3D L).p1 p = e₀ ↔ p = incidentPlaq1 e₀ := by
  rcases e₀ with ⟨⟨x0, y0, z0⟩, d0⟩
  rcases p with ⟨⟨x, y, z⟩, d⟩
  fin_cases d0 <;> fin_cases d <;>
    simp [spatialTorus3D, incidentPlaq1, Prod.mk.injEq, eq_sub_iff_add_eq]

private lemma p2_eq_iff (e₀ : (spatialTorus3D L).Edge) (p : (spatialTorus3D L).Plaq) :
    (spatialTorus3D L).p2 p = e₀ ↔ p = incidentPlaq2 e₀ := by
  rcases e₀ with ⟨⟨x0, y0, z0⟩, d0⟩
  rcases p with ⟨⟨x, y, z⟩, d⟩
  fin_cases d0 <;> fin_cases d <;>
    simp [spatialTorus3D, incidentPlaq2, Prod.mk.injEq, eq_sub_iff_add_eq]

private lemma p3_eq_iff (e₀ : (spatialTorus3D L).Edge) (p : (spatialTorus3D L).Plaq) :
    (spatialTorus3D L).p3 p = e₀ ↔ p = incidentPlaq3 e₀ := by
  rcases e₀ with ⟨⟨x0, y0, z0⟩, d0⟩
  rcases p with ⟨⟨x, y, z⟩, d⟩
  fin_cases d0 <;> fin_cases d <;>
    simp [spatialTorus3D, incidentPlaq3, Prod.mk.injEq]

private lemma incidentPlaqs_pairwise_ne (hL : 2 ≤ L) (e₀ : (spatialTorus3D L).Edge) :
    incidentPlaq0 e₀ ≠ incidentPlaq1 e₀ ∧
    incidentPlaq0 e₀ ≠ incidentPlaq2 e₀ ∧
    incidentPlaq0 e₀ ≠ incidentPlaq3 e₀ ∧
    incidentPlaq1 e₀ ≠ incidentPlaq2 e₀ ∧
    incidentPlaq1 e₀ ≠ incidentPlaq3 e₀ ∧
    incidentPlaq2 e₀ ≠ incidentPlaq3 e₀ := by
  rcases e₀ with ⟨⟨x0, y0, z0⟩, d0⟩
  have hsub_ne : ∀ a : Fin L, a - 1 ≠ a := by
    intro a h
    have := congrArg (fun z : Fin L => z + 1) h
    simp only [sub_add_cancel] at this
    exact fin_add_one_ne_self hL a this.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h2 := congrArg Prod.snd h
    fin_cases d0 <;> simp [incidentPlaq0, incidentPlaq1] at h2
  · intro h; have h1 := congrArg Prod.fst h
    fin_cases d0
    · exact hsub_ne y0 (congrArg (fun p : Fin L × Fin L × Fin L => p.2.1) h1).symm
    · exact hsub_ne z0 (congrArg (fun p : Fin L × Fin L × Fin L => p.2.2) h1).symm
    · exact hsub_ne x0 (congrArg (fun p : Fin L × Fin L × Fin L => p.1) h1).symm
  · intro h; have h2 := congrArg Prod.snd h
    fin_cases d0 <;> simp [incidentPlaq0, incidentPlaq3] at h2
  · intro h; have h2 := congrArg Prod.snd h
    fin_cases d0 <;> simp [incidentPlaq1, incidentPlaq2] at h2
  · intro h; have h1 := congrArg Prod.fst h
    fin_cases d0
    · exact hsub_ne z0 (congrArg (fun p : Fin L × Fin L × Fin L => p.2.2) h1)
    · exact hsub_ne x0 (congrArg (fun p : Fin L × Fin L × Fin L => p.1) h1)
    · exact hsub_ne y0 (congrArg (fun p : Fin L × Fin L × Fin L => p.2.1) h1)
  · intro h; have h2 := congrArg Prod.snd h
    fin_cases d0 <;> simp [incidentPlaq2, incidentPlaq3] at h2

/-- Exact 6-staple decomposition of the middle-slice `U₁(e₀)` dependence of
    `K_β(U₀, U₁) * K_β(U₁, U₂)` on `spatialTorus3D L` for `L ≥ 2`:
    there exist `C_rest > 0` and 6 `SU2Mat` staples `S : Fin 6 → SU2Mat` (independent of `g`)
    such that for every `g : SU2Mat`:
      `K_β(U₀, update U₁ e₀ g) * K_β(update U₁ e₀ g, U₂) =
        C_rest * exp (β * ∑ i : Fin 6, halfReTr (g * (S i)⁻¹))`. -/
theorem twoStepKernel_singleLink_six_staples (hL : 2 ≤ L) (β : ℝ)
    (U₀ U₁ U₂ : Cfg) (e₀ : (spatialTorus3D L).Edge) :
    ∃ (C_rest : ℝ) (S : Fin 6 → SU2Mat), 0 < C_rest ∧
      ∀ g : SU2Mat,
        wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
            wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂ =
          C_rest * Real.exp (β * ∑ i : Fin 6, halfReTr (g * (S i)⁻¹)) := by
  let q0 := incidentPlaq0 e₀
  let q1 := incidentPlaq1 e₀
  let q2 := incidentPlaq2 e₀
  let q3 := incidentPlaq3 e₀
  let T := spatialTorus3D L
  -- Define the 4 spatial staples and 2 temporal staples.
  let s0 : SU2Mat := U₁ (T.p3 q0) * U₁ (T.p2 q0) * (U₁ (T.p1 q0))⁻¹
  let s1 : SU2Mat := (U₁ (T.p0 q1))⁻¹ * U₁ (T.p3 q1) * U₁ (T.p2 q1)
  let s2 : SU2Mat := (U₁ (T.p3 q2))⁻¹ * U₁ (T.p0 q2) * U₁ (T.p1 q2)
  let s3 : SU2Mat := U₁ (T.p0 q3) * U₁ (T.p1 q3) * (U₁ (T.p2 q3))⁻¹
  let S : Fin 6 → SU2Mat := ![s0, s1, s2, s3, U₀ e₀, U₂ e₀]
  let incSet : Finset T.Plaq := {q0, q1, q2, q3}
  let restPlaq : ℝ := ∑ p ∈ Finset.univ \ incSet, halfReTr (plaqHolonomy T U₁ p)
  let restKin01 : ℝ := ∑ e ∈ Finset.univ.erase e₀, halfReTr (U₀ e * (U₁ e)⁻¹)
  let restKin12 : ℝ := ∑ e ∈ Finset.univ.erase e₀, halfReTr (U₁ e * (U₂ e)⁻¹)
  let C_rest : ℝ :=
    Real.exp ((β / 2) * spatialWilsonAction T U₀) *
    Real.exp ((β / 2) * spatialWilsonAction T U₂) *
    Real.exp (β * (restPlaq + restKin01 + restKin12))
  refine ⟨C_rest, S, by positivity, fun g => ?_⟩
  let Ug : Cfg := Function.update U₁ e₀ g
  -- Evaluate the 4 incident spatial plaquettes at `Ug`.
  have hq0_p0 : T.p0 q0 = e₀ := (p0_eq_iff e₀ q0).mpr rfl
  have hq1_p1 : T.p1 q1 = e₀ := (p1_eq_iff e₀ q1).mpr rfl
  have hq2_p2 : T.p2 q2 = e₀ := (p2_eq_iff e₀ q2).mpr rfl
  have hq3_p3 : T.p3 q3 = e₀ := (p3_eq_iff e₀ q3).mpr rfl
  have hq0_dist := spatialTorus3D_plaq_edges_distinct hL q0
  have hq1_dist := spatialTorus3D_plaq_edges_distinct hL q1
  have hq2_dist := spatialTorus3D_plaq_edges_distinct hL q2
  have hq3_dist := spatialTorus3D_plaq_edges_distinct hL q3
  have hplaq0 : halfReTr (plaqHolonomy T Ug q0) = halfReTr (g * s0⁻¹) := by
    unfold plaqHolonomy
    have h0 : Ug (T.p0 q0) = g := by rw [hq0_p0]; exact Function.update_self e₀ g U₁
    have h1 : Ug (T.p1 q0) = U₁ (T.p1 q0) :=
      Function.update_of_ne (hq0_p0 ▸ hq0_dist.1.symm) g U₁
    have h2 : Ug (T.p2 q0) = U₁ (T.p2 q0) :=
      Function.update_of_ne (hq0_p0 ▸ hq0_dist.2.1.symm) g U₁
    have h3 : Ug (T.p3 q0) = U₁ (T.p3 q0) :=
      Function.update_of_ne (hq0_p0 ▸ hq0_dist.2.2.1.symm) g U₁
    rw [h0, h1, h2, h3]
    congr 1
    simp only [s0]; group
  have hplaq1 : halfReTr (plaqHolonomy T Ug q1) = halfReTr (g * s1⁻¹) := by
    unfold plaqHolonomy
    have h0 : Ug (T.p0 q1) = U₁ (T.p0 q1) :=
      Function.update_of_ne (hq1_p1 ▸ hq1_dist.1) g U₁
    have h1 : Ug (T.p1 q1) = g := by rw [hq1_p1]; exact Function.update_self e₀ g U₁
    have h2 : Ug (T.p2 q1) = U₁ (T.p2 q1) :=
      Function.update_of_ne (hq1_p1 ▸ hq1_dist.2.2.2.1.symm) g U₁
    have h3 : Ug (T.p3 q1) = U₁ (T.p3 q1) :=
      Function.update_of_ne (hq1_p1 ▸ hq1_dist.2.2.2.2.1.symm) g U₁
    rw [h0, h1, h2, h3]
    have hgrp : U₁ (T.p0 q1) * g * (U₁ (T.p2 q1))⁻¹ * (U₁ (T.p3 q1))⁻¹ =
        U₁ (T.p0 q1) * (g * ((U₁ (T.p2 q1))⁻¹ * (U₁ (T.p3 q1))⁻¹)) := by group
    rw [hgrp, halfReTr_mul_comm]
    congr 1
    simp only [s1]; group
  have hplaq2 : halfReTr (plaqHolonomy T Ug q2) = halfReTr (g * s2⁻¹) := by
    unfold plaqHolonomy
    have h0 : Ug (T.p0 q2) = U₁ (T.p0 q2) :=
      Function.update_of_ne (hq2_p2 ▸ hq2_dist.2.1) g U₁
    have h1 : Ug (T.p1 q2) = U₁ (T.p1 q2) :=
      Function.update_of_ne (hq2_p2 ▸ hq2_dist.2.2.2.1) g U₁
    have h2 : Ug (T.p2 q2) = g := by rw [hq2_p2]; exact Function.update_self e₀ g U₁
    have h3 : Ug (T.p3 q2) = U₁ (T.p3 q2) :=
      Function.update_of_ne (hq2_p2 ▸ hq2_dist.2.2.2.2.2.symm) g U₁
    rw [h0, h1, h2, h3, ← halfReTr_inv]
    have hinv_eq : (U₁ (T.p0 q2) * U₁ (T.p1 q2) * g⁻¹ * (U₁ (T.p3 q2))⁻¹)⁻¹ =
        U₁ (T.p3 q2) * (g * ((U₁ (T.p1 q2))⁻¹ * (U₁ (T.p0 q2))⁻¹)) := by group
    rw [hinv_eq, halfReTr_mul_comm]
    congr 1
    simp only [s2]; group
  have hplaq3 : halfReTr (plaqHolonomy T Ug q3) = halfReTr (g * s3⁻¹) := by
    unfold plaqHolonomy
    have h0 : Ug (T.p0 q3) = U₁ (T.p0 q3) :=
      Function.update_of_ne (hq3_p3 ▸ hq3_dist.2.2.1) g U₁
    have h1 : Ug (T.p1 q3) = U₁ (T.p1 q3) :=
      Function.update_of_ne (hq3_p3 ▸ hq3_dist.2.2.2.2.1) g U₁
    have h2 : Ug (T.p2 q3) = U₁ (T.p2 q3) :=
      Function.update_of_ne (hq3_p3 ▸ hq3_dist.2.2.2.2.2) g U₁
    have h3 : Ug (T.p3 q3) = g := by rw [hq3_p3]; exact Function.update_self e₀ g U₁
    rw [h0, h1, h2, h3, ← halfReTr_inv]
    congr 1
    simp only [s3]; group
  -- Non-incident spatial plaquettes are unchanged.
  have hrest_plaq :
      ∑ p ∈ Finset.univ \ incSet, halfReTr (plaqHolonomy T Ug p) = restPlaq := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hnot : p ∉ incSet := (Finset.mem_sdiff.mp hp).2
    simp only [incSet, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hnot with ⟨hne0, hne1, hne2, hne3⟩
    have hp0 : T.p0 p ≠ e₀ := fun h => hne0 ((p0_eq_iff e₀ p).mp h)
    have hp1 : T.p1 p ≠ e₀ := fun h => hne1 ((p1_eq_iff e₀ p).mp h)
    have hp2 : T.p2 p ≠ e₀ := fun h => hne2 ((p2_eq_iff e₀ p).mp h)
    have hp3 : T.p3 p ≠ e₀ := fun h => hne3 ((p3_eq_iff e₀ p).mp h)
    unfold plaqHolonomy
    simp only [Ug]
    rw [Function.update_of_ne hp0, Function.update_of_ne hp1,
      Function.update_of_ne hp2, Function.update_of_ne hp3]
  -- Split `spatialWilsonAction T Ug`.
  have hS_split : spatialWilsonAction T Ug =
      restPlaq + (halfReTr (g * s0⁻¹) + halfReTr (g * s1⁻¹) +
        halfReTr (g * s2⁻¹) + halfReTr (g * s3⁻¹)) := by
    unfold spatialWilsonAction
    have hsub : incSet ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_sdiff hsub, hrest_plaq]
    have hne := incidentPlaqs_pairwise_ne hL e₀
    have hq0_not : q0 ∉ ({q1, q2, q3} : Finset T.Plaq) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne.1, hne.2.1, hne.2.2.1⟩
    have hq1_not : q1 ∉ ({q2, q3} : Finset T.Plaq) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne.2.2.2.1, hne.2.2.2.2.1⟩
    have hq2_not : q2 ∉ ({q3} : Finset T.Plaq) := by
      simp only [Finset.mem_singleton]
      exact hne.2.2.2.2.2
    have hinc_sum : ∑ p ∈ incSet, halfReTr (plaqHolonomy T Ug p) =
        halfReTr (plaqHolonomy T Ug q0) + halfReTr (plaqHolonomy T Ug q1) +
        halfReTr (plaqHolonomy T Ug q2) + halfReTr (plaqHolonomy T Ug q3) := by
      simp only [incSet]
      rw [Finset.sum_insert hq0_not, Finset.sum_insert hq1_not,
          Finset.sum_insert hq2_not, Finset.sum_singleton]
      ring
    rw [hinc_sum, hplaq0, hplaq1, hplaq2, hplaq3]
  -- Split `interSliceKinetic T U₀ Ug` and `interSliceKinetic T Ug U₂`.
  have hK01_split : interSliceKinetic T U₀ Ug = restKin01 + halfReTr (g * (U₀ e₀)⁻¹) := by
    unfold interSliceKinetic
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
    have h0 : Ug e₀ = g := Function.update_self e₀ g U₁
    have hself : halfReTr (U₀ e₀ * (Ug e₀)⁻¹) = halfReTr (g * (U₀ e₀)⁻¹) := by
      rw [h0, ← halfReTr_inv]
      congr 1; group
    have hrest : ∑ e ∈ Finset.univ.erase e₀, halfReTr (U₀ e * (Ug e)⁻¹) = restKin01 := by
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [Ug]
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
    rw [hself, hrest]; ring
  have hK12_split : interSliceKinetic T Ug U₂ = restKin12 + halfReTr (g * (U₂ e₀)⁻¹) := by
    unfold interSliceKinetic
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
    have h0 : Ug e₀ = g := Function.update_self e₀ g U₁
    have hrest : ∑ e ∈ Finset.univ.erase e₀, halfReTr (Ug e * (U₂ e)⁻¹) = restKin12 := by
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [Ug]
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
    rw [h0, hrest]; ring
  have hS_sum6 : ∑ i : Fin 6, halfReTr (g * (S i)⁻¹) =
      halfReTr (g * s0⁻¹) + halfReTr (g * s1⁻¹) + halfReTr (g * s2⁻¹) +
      halfReTr (g * s3⁻¹) + halfReTr (g * (U₀ e₀)⁻¹) + halfReTr (g * (U₂ e₀)⁻¹) := by
    simp [Fin.sum_univ_six, S]
  -- Assemble the product of the two transfer kernels.
  unfold wilsonTransferKernel
  change (Real.exp ((β / 2) * spatialWilsonAction T U₀) *
      Real.exp (β * interSliceKinetic T U₀ Ug) *
      Real.exp ((β / 2) * spatialWilsonAction T Ug)) *
    (Real.exp ((β / 2) * spatialWilsonAction T Ug) *
      Real.exp (β * interSliceKinetic T Ug U₂) *
      Real.exp ((β / 2) * spatialWilsonAction T U₂)) =
    C_rest * Real.exp (β * ∑ i : Fin 6, halfReTr (g * (S i)⁻¹))
  simp only [C_rest]
  rw [hS_split, hK01_split, hK12_split, hS_sum6]
  have hexp_all :
      (Real.exp ((β / 2) * spatialWilsonAction T U₀) *
        Real.exp (β * (restKin01 + halfReTr (g * (U₀ e₀)⁻¹))) *
        Real.exp ((β / 2) * (restPlaq + (halfReTr (g * s0⁻¹) + halfReTr (g * s1⁻¹) +
          halfReTr (g * s2⁻¹) + halfReTr (g * s3⁻¹))))) *
      (Real.exp ((β / 2) * (restPlaq + (halfReTr (g * s0⁻¹) + halfReTr (g * s1⁻¹) +
          halfReTr (g * s2⁻¹) + halfReTr (g * s3⁻¹)))) *
        Real.exp (β * (restKin12 + halfReTr (g * (U₂ e₀)⁻¹))) *
        Real.exp ((β / 2) * spatialWilsonAction T U₂)) =
      Real.exp ((β / 2) * spatialWilsonAction T U₀) *
      Real.exp ((β / 2) * spatialWilsonAction T U₂) *
      Real.exp (β * (restPlaq + restKin01 + restKin12)) *
      Real.exp (β * (halfReTr (g * s0⁻¹) + halfReTr (g * s1⁻¹) + halfReTr (g * s2⁻¹) +
        halfReTr (g * s3⁻¹) + halfReTr (g * (U₀ e₀)⁻¹) + halfReTr (g * (U₂ e₀)⁻¹))) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  exact hexp_all

/-- **Single-Link Exponential Tilt Factorization (`c_staple = 6`):**
    for `L ≥ 2`, `β ≥ 0`, any `U₀, U₁, U₂`, and any edge `e₀`, there exist `C_rest > 0`,
    `0 ≤ t ≤ 6 * β`, and `h : SU2Mat` (all independent of `g : SU2Mat`) such that for every
    `g : SU2Mat`:
      `K_β(U₀, update U₁ e₀ g) * K_β(update U₁ e₀ g, U₂) = C_rest * exp (t * halfReTr (g * h⁻¹))`. -/
theorem twoStepKernel_singleLink_staple_factor (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (U₀ U₁ U₂ : Cfg) (e₀ : (spatialTorus3D L).Edge) :
    ∃ (C_rest t : ℝ) (h : SU2Mat), 0 < C_rest ∧ 0 ≤ t ∧ t ≤ 6 * β ∧
      ∀ g : SU2Mat,
        wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
            wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂ =
          C_rest * Real.exp (t * halfReTr (g * h⁻¹)) := by
  rcases twoStepKernel_singleLink_six_staples hL β U₀ U₁ U₂ e₀ with ⟨C_rest, S, hCpos, hK⟩
  rcases su2_staple_sum_tilt_repr S with ⟨c, h, hc0, hc6, hrepr⟩
  have hc6' : c ≤ 6 := by simpa using hc6
  refine ⟨C_rest, β * c, h, hCpos, mul_nonneg hβ hc0, by nlinarith, fun g => ?_⟩
  rw [hK g, hrepr g, mul_assoc]

end SixStapleDecomposition

-- ============================================================================
-- Section 3: Stationary 3-Slice Conditioning & Unconditional
--            `meanKineticDefect E ≥ 3 / (12 * β + 3)`
-- ============================================================================

section StationaryThreeSliceLB

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- Single-link coordinate replacement map `(U, g) ↦ Function.update U e₀ g`. -/
private def updateMap (S : SpatialSlice) (e₀ : S.Edge) :
    SpatialConfig S × SU2Mat → SpatialConfig S :=
  fun p => Function.update p.1 e₀ p.2

/-- Single-link coordinate replacement preserves the product Haar measure `sliceHaar S`. -/
private lemma measurePreserving_updateMap (S : SpatialSlice) (e₀ : S.Edge) :
    MeasurePreserving (updateMap S e₀) ((sliceHaar S).prod su2Haar) (sliceHaar S) := by
  have hmeas : Measurable (updateMap S e₀) := by
    refine measurable_pi_lambda _ fun e => ?_
    by_cases he : e = e₀
    · subst he
      have h : (fun p : SpatialConfig S × SU2Mat => updateMap S e p e) = fun p => p.2 := by
        funext p; exact Function.update_self e p.2 p.1
      rw [h]; exact measurable_snd
    · have h : (fun p : SpatialConfig S × SU2Mat => updateMap S e₀ p e) = fun p => p.1 e := by
        funext p; exact Function.update_of_ne he p.2 p.1
      rw [h]; exact (measurable_pi_apply e).comp measurable_fst
  refine ⟨hmeas, ?_⟩
  symm
  unfold sliceHaar
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : updateMap S e₀ ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s e₀ Set.univ)) ×ˢ (s e₀) := by
    ext ⟨U, g⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, updateMap]
    constructor
    · intro h
      refine ⟨fun e => ?_, ?_⟩
      · by_cases he : e = e₀
        · subst he; simp
        · rw [Function.update_of_ne he]
          have h1 := h e
          rwa [Function.update_of_ne he] at h1
      · have h0 := h e₀
        rwa [Function.update_self] at h0
    · rintro ⟨h1, h2⟩ e
      by_cases he : e = e₀
      · subst he; rwa [Function.update_self]
      · rw [Function.update_of_ne he]
        have h1e := h1 e
        rwa [Function.update_of_ne he] at h1e
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun e => su2Haar (Function.update s e₀ Set.univ e))
        (Finset.mem_univ e₀),
      Function.update_self, measure_univ, one_mul,
      ← Finset.mul_prod_erase Finset.univ (fun e => su2Haar (s e)) (Finset.mem_univ e₀),
      mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun e he => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]

/-- Single-link Fubini resampling identity for any bounded measurable function on `SpatialConfig S`:
    `∫ U, G U ∂(sliceHaar S) = ∫ U, (∫ g, G (Function.update U e₀ g) ∂su2Haar) ∂(sliceHaar S)`. -/
private lemma integral_sliceHaar_update (S : SpatialSlice) (e₀ : S.Edge)
    {G : SpatialConfig S → ℝ} (hG_meas : Measurable G) {M : ℝ} (hG_bd : ∀ U, |G U| ≤ M) :
    ∫ U, G U ∂(sliceHaar S) =
      ∫ U, (∫ g, G (Function.update U e₀ g) ∂su2Haar) ∂(sliceHaar S) := by
  have hmp := measurePreserving_updateMap S e₀
  have hint_prod : Integrable (fun p : SpatialConfig S × SU2Mat => G (updateMap S e₀ p))
      ((sliceHaar S).prod su2Haar) := by
    refine Integrable.of_bound (hG_meas.comp hmp.measurable).aestronglyMeasurable M
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]; exact hG_bd _
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hG_meas.aestronglyMeasurable,
      integral_prod _ hint_prod]
  rfl

/-- Abstract-slice measurability composition for `wilsonTransferKernel` (avoids `whnf` unfolding). -/
private lemma measurable_kernel_comp {α : Type*} [MeasurableSpace α]
    (S : SpatialSlice) (β : ℝ) {f g : α → SpatialConfig S}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => wilsonTransferKernel S β (f x) (g x)) := by
  have h : (fun x => wilsonTransferKernel S β (f x) (g x)) =
      Function.uncurry (wilsonTransferKernel S β) ∘ fun x => (f x, g x) := rfl
  rw [h]
  exact (measurable_wilsonTransferKernel S β).comp (hf.prodMk hg)

private lemma measurable_kernel_left (S : SpatialSlice) (β : ℝ) (U₀ : SpatialConfig S) :
    Measurable (fun U₁ : SpatialConfig S => wilsonTransferKernel S β U₀ U₁) :=
  measurable_kernel_comp S β measurable_const measurable_id

private lemma measurable_kernel_right (S : SpatialSlice) (β : ℝ) (U₂ : SpatialConfig S) :
    Measurable (fun U₁ : SpatialConfig S => wilsonTransferKernel S β U₁ U₂) :=
  measurable_kernel_comp S β measurable_id measurable_const

/-- Stationary 3-slice lifting of `oneStepJointExpect E F` for any bounded measurable `F`:
    `oneStepJointExpect E F =
      ∫ U₀, ∫ U₂, ∫ U₁, ((E.r0)^2)⁻¹ * E.ψ0 U₀ * K(U₀, U₁) * K(U₁, U₂) * E.ψ0 U₂ * F U₀ U₁`. -/
private lemma oneStepJointExpect_eq_threeSlice
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    {F : Cfg → Cfg → ℝ} {MF : ℝ}
    (hFm : Measurable (Function.uncurry F)) (hFb : ∀ U V, |F U V| ≤ MF) :
    oneStepJointExpect E F =
      ∫ U₀, ∫ U₂, ∫ U₁,
        ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
          wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
          wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ *
          E.ψ0 U₂ * F U₀ U₁ ∂μL ∂μL ∂μL := by
  rcases E.ψ0.nonneg_bound with ⟨Mψ, hMψ0, hMψ⟩
  have hMF0 : 0 ≤ MF := le_trans (abs_nonneg _) (hFb (fun _ => 1) (fun _ => 1))
  have hr0_ne : E.r0 ≠ 0 := E.r0_pos.ne'
  have heigen : ∀ U₁ : Cfg,
      E.ψ0 U₁ = (E.r0)⁻¹ * ∫ U₂, wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ * E.ψ0 U₂ ∂μL := by
    intro U₁
    have h := congrArg (fun f : BoundedMeasurableObs Cfg => f U₁) E.eigen
    change ∫ U₂, wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ * E.ψ0 U₂ ∂μL = E.r0 * E.ψ0 U₁ at h
    rw [h]
    field_simp [hr0_ne]
  unfold oneStepJointExpect
  refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
  dsimp only
  -- Rewrite the `U₁` integrand using `E.ψ0 U₁ = r₀⁻¹ ∫ U₂ K(U₁, U₂) ψ₀(U₂)`.
  have hstep1 :
      (∫ U₁, (E.r0)⁻¹ * E.ψ0 U₀ * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
          E.ψ0 U₁ * F U₀ U₁ ∂μL) =
        ∫ U₁, ∫ U₂,
          ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
            wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
            wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ *
            E.ψ0 U₂ * F U₀ U₁ ∂μL ∂μL := by
    refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
    dsimp only
    conv_lhs => rw [heigen U₁]
    have hpull :
        (E.r0)⁻¹ * E.ψ0 U₀ * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
          ((E.r0)⁻¹ * ∫ U₂, wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ * E.ψ0 U₂ ∂μL) *
          F U₀ U₁ =
        (((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ * F U₀ U₁) *
          ∫ U₂, wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ * E.ψ0 U₂ ∂μL := by
      field_simp [hr0_ne]
    rw [hpull, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U₂ => ?_)
    ring
  rw [hstep1]
  -- Swap `∫ U₁` and `∫ U₂` via Fubini on the probability product space `μL × μL`.
  have hprod_meas : Measurable (fun p : Cfg × Cfg =>
      ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
        wilsonTransferKernel (spatialTorus3D L) β U₀ p.1 *
        wilsonTransferKernel (spatialTorus3D L) β p.1 p.2 *
        E.ψ0 p.2 * F U₀ p.1) := by
    have hK01 : Measurable (fun p : Cfg × Cfg => wilsonTransferKernel (spatialTorus3D L) β U₀ p.1) :=
      (measurable_kernel_left (spatialTorus3D L) β U₀).comp measurable_fst
    have hK12 : Measurable (fun p : Cfg × Cfg => wilsonTransferKernel (spatialTorus3D L) β p.1 p.2) :=
      measurable_wilsonTransferKernel (spatialTorus3D L) β
    have hψ2 : Measurable (fun p : Cfg × Cfg => E.ψ0 p.2) := E.ψ0.measurable'.comp measurable_snd
    have hF1 : Measurable (fun p : Cfg × Cfg => F U₀ p.1) :=
      (hFm.comp (measurable_const.prodMk measurable_id)).comp measurable_fst
    exact ((((measurable_const.mul hK01).mul hK12).mul hψ2).mul hF1)
  have hprod_int : Integrable (fun p : Cfg × Cfg =>
      ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
        wilsonTransferKernel (spatialTorus3D L) β U₀ p.1 *
        wilsonTransferKernel (spatialTorus3D L) β p.1 p.2 *
        E.ψ0 p.2 * F U₀ p.1) ((μL).prod μL) := by
    let Cbd : ℝ := ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
      kernelCMax (spatialTorus3D L) |β| * kernelCMax (spatialTorus3D L) |β| * Mψ * MF
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable Cbd
      (Eventually.of_forall fun ⟨U₁, U₂⟩ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hw_nn : 0 ≤ ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
        wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
        wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ * E.ψ0 U₂ := by
      have := E.r0_pos
      have := E.ψ0_pos U₀
      have := E.ψ0_pos U₂
      have := wilsonTransferKernel_pos (spatialTorus3D L) β U₀ U₁
      have := wilsonTransferKernel_pos (spatialTorus3D L) β U₁ U₂
      positivity
    rw [abs_of_nonneg hw_nn]
    have hK01 := (wilsonTransferKernel_bounds_abs (spatialTorus3D L) β U₀ U₁).2
    have hK12 := (wilsonTransferKernel_bounds_abs (spatialTorus3D L) β U₁ U₂).2
    have hψ2 : E.ψ0 U₂ ≤ Mψ := (le_abs_self _).trans (hMψ U₂)
    have hKM_pos : 0 < kernelCMax (spatialTorus3D L) |β| := kernelCMax_pos _ _
    have h1 : ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ ≤
        ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ * kernelCMax (spatialTorus3D L) |β| :=
      mul_le_mul_of_nonneg_left hK01
        (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (E.ψ0_pos U₀).le)
    have h2 : ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
          wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ ≤
        ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ * kernelCMax (spatialTorus3D L) |β| *
          kernelCMax (spatialTorus3D L) |β| :=
      mul_le_mul h1 hK12 (wilsonTransferKernel_pos _ _ _ _).le
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (E.ψ0_pos U₀).le) hKM_pos.le)
    have h3 : ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
          wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ * E.ψ0 U₂ ≤
        ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ * kernelCMax (spatialTorus3D L) |β| *
          kernelCMax (spatialTorus3D L) |β| * Mψ :=
      mul_le_mul h2 hψ2 (E.ψ0_pos U₂).le
        (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (E.ψ0_pos U₀).le)
          hKM_pos.le) hKM_pos.le)
    exact mul_le_mul h3 (hFb U₀ U₁) (abs_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
        (E.ψ0_pos U₀).le) hKM_pos.le) hKM_pos.le) hMψ0)
  exact integral_integral_swap hprod_int

/-- Normalization of the stationary 1-step Wilson joint expectation: `oneStepJointExpect E 1 = 1`. -/
private lemma oneStepJointExpect_const_one (E : PrincipalEigenpair (spatialTorus3D L) β) :
    oneStepJointExpect E (fun _ _ => 1) = 1 := by
  unfold oneStepJointExpect
  have hinner : ∀ U₀ : Cfg,
      (∫ U₁, (E.r0)⁻¹ * E.ψ0 U₀ * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
          E.ψ0 U₁ * 1 ∂μL) = (E.ψ0 U₀) ^ 2 := by
    intro U₀
    have hrew : (fun U₁ => (E.r0)⁻¹ * E.ψ0 U₀ * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
        E.ψ0 U₁ * 1) =
        fun U₁ => ((E.r0)⁻¹ * E.ψ0 U₀) *
          (wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ * E.ψ0 U₁) := by
      funext U₁; ring
    rw [hrew, integral_const_mul]
    have heig := congrArg (fun f : BoundedMeasurableObs Cfg => f U₀) E.eigen
    change (E.r0)⁻¹ * E.ψ0 U₀ *
      (∫ U₁, wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ * E.ψ0 U₁ ∂μL) = _
    change ∫ U₁, wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ * E.ψ0 U₁ ∂μL = E.r0 * E.ψ0 U₀ at heig
    rw [heig]
    have hr : E.r0 ≠ 0 := E.r0_pos.ne'
    field_simp [hr]
  simp_rw [hinner]
  exact E.norm_sq_eq_one

/-- **Per-Edge Unconditional Raw Kinetic Defect Lower Bound (`c_staple = 6`):**
    for EVERY `L ≥ 2`, EVERY `β ≥ 0`, EVERY `E : PrincipalEigenpair (spatialTorus3D L) β`, and
    EVERY spatial edge `e₀ : (spatialTorus3D L).Edge`:
      `3 / (12 * β + 3) ≤ oneStepJointExpect E (fun U₀ U₁ => 1 - halfRe ((U₀ e₀).val * star (U₁ e₀).val))`. -/
theorem oneStepJointExpect_edgeDefect_ge (hL : 2 ≤ L) (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (e₀ : (spatialTorus3D L).Edge) :
    3 / (12 * β + 3) ≤
      oneStepJointExpect E (fun U₀ U₁ => 1 - halfRe ((U₀ e₀).val * star (U₁ e₀).val)) := by
  let fEdge : Cfg → Cfg → ℝ := fun U₀ U₁ => 1 - halfReTr (U₀ e₀ * (U₁ e₀)⁻¹)
  have hf_eq : (fun U₀ U₁ : Cfg => 1 - halfRe ((U₀ e₀).val * star (U₁ e₀).val)) = fEdge := by
    funext U₀ U₁; rfl
  rw [hf_eq]
  have hfm : Measurable (Function.uncurry fEdge) := by
    have hU0 : Measurable (fun p : Cfg × Cfg => p.1 e₀) :=
      (measurable_pi_apply e₀).comp measurable_fst
    have hU1 : Measurable (fun p : Cfg × Cfg => (p.2 e₀)⁻¹) :=
      continuous_inv.measurable.comp ((measurable_pi_apply e₀).comp measurable_snd)
    exact measurable_const.sub (measurable_halfReTr.comp (continuous_mul.measurable.comp (hU0.prodMk hU1)))
  have hfb : ∀ U₀ U₁ : Cfg, |fEdge U₀ U₁| ≤ 2 := fun U₀ U₁ => by
    have hmem := halfReTr_mem_Icc (U₀ e₀ * (U₁ e₀)⁻¹)
    rw [abs_le]
    constructor <;> linarith [hmem.1, hmem.2]
  have h3_edge := oneStepJointExpect_eq_threeSlice E hfm hfb
  have h3_one := oneStepJointExpect_eq_threeSlice E (F := fun _ _ => (1 : ℝ)) (MF := 1)
    measurable_const (fun _ _ => by norm_num)
  have hnorm1 : oneStepJointExpect E (fun _ _ => 1) = 1 := oneStepJointExpect_const_one E
  -- Compare the 3-slice integrals pointwise in `(U₀, U₂)` via single-link resampling on `U₁(e₀)`.
  rcases E.ψ0.nonneg_bound with ⟨Mψ, hMψ0, hMψ⟩
  set Cw3 : ℝ := ((E.r0) ^ 2)⁻¹ * Mψ *
    kernelCMax (spatialTorus3D L) |β| * kernelCMax (spatialTorus3D L) |β| * Mψ
  have hCw3_nn : 0 ≤ Cw3 := by
    have := E.r0_pos; have := kernelCMax_pos (spatialTorus3D L) |β|; positivity
  have hW_bd : ∀ U₀ U₁ U₂ : Cfg,
      |((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
        wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
        wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ * E.ψ0 U₂| ≤ Cw3 := fun U₀ U₁ U₂ => by
    have hnn : 0 ≤ ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
        wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
        wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ * E.ψ0 U₂ := by
      have := E.r0_pos; have := E.ψ0_pos U₀; have := E.ψ0_pos U₂
      have := wilsonTransferKernel_pos (spatialTorus3D L) β U₀ U₁
      have := wilsonTransferKernel_pos (spatialTorus3D L) β U₁ U₂
      positivity
    rw [abs_of_nonneg hnn]
    have hψ0 : E.ψ0 U₀ ≤ Mψ := (le_abs_self _).trans (hMψ U₀)
    have hψ2 : E.ψ0 U₂ ≤ Mψ := (le_abs_self _).trans (hMψ U₂)
    have hK01 := (wilsonTransferKernel_bounds_abs (spatialTorus3D L) β U₀ U₁).2
    have hK12 := (wilsonTransferKernel_bounds_abs (spatialTorus3D L) β U₁ U₂).2
    have hKM := (kernelCMax_pos (spatialTorus3D L) |β|).le
    have hr := inv_nonneg.mpr (sq_nonneg E.r0)
    have h1 : ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ ≤ ((E.r0) ^ 2)⁻¹ * Mψ :=
      mul_le_mul_of_nonneg_left hψ0 hr
    have h2 : ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ ≤
        ((E.r0) ^ 2)⁻¹ * Mψ * kernelCMax (spatialTorus3D L) |β| :=
      mul_le_mul h1 hK01 (wilsonTransferKernel_pos _ _ _ _).le (mul_nonneg hr hMψ0)
    have h3 : ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
          wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ ≤
        ((E.r0) ^ 2)⁻¹ * Mψ * kernelCMax (spatialTorus3D L) |β| * kernelCMax (spatialTorus3D L) |β| :=
      mul_le_mul h2 hK12 (wilsonTransferKernel_pos _ _ _ _).le
        (mul_nonneg (mul_nonneg hr hMψ0) hKM)
    exact mul_le_mul h3 hψ2 (E.ψ0_pos U₂).le
      (mul_nonneg (mul_nonneg (mul_nonneg hr hMψ0) hKM) hKM)
  -- Core single-link lower bound for fixed `U₀, U₁, U₂`.
  have hinner_g : ∀ U₀ U₁ U₂ : Cfg,
      (3 / (12 * β + 3)) *
        (∫ g, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
          wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
          wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂ *
          E.ψ0 U₂ * 1 ∂su2Haar) ≤
      ∫ g, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
        wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
        wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂ *
        E.ψ0 U₂ * fEdge U₀ (Function.update U₁ e₀ g) ∂su2Haar := by
    intro U₀ U₁ U₂
    rcases twoStepKernel_singleLink_staple_factor hL hβ U₀ U₁ U₂ e₀ with
      ⟨C_rest, t, h, hCpos, ht0, ht6, hfac⟩
    let α : ℝ := ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ * E.ψ0 U₂ * C_rest
    have hα_nn : 0 ≤ α := by
      have := E.r0_pos; have := E.ψ0_pos U₀; have := E.ψ0_pos U₂; positivity
    have hL_rew :
        (∫ g, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
          wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
          wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂ *
          E.ψ0 U₂ * 1 ∂su2Haar) =
        α * ∫ g, Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      have hf := hfac g
      calc ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
            wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
            wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂ *
            E.ψ0 U₂ * 1
          = ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ * E.ψ0 U₂ *
              (wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
               wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂) := by ring
        _ = ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ * E.ψ0 U₂ * (C_rest * Real.exp (t * halfReTr (g * h⁻¹))) := by
            rw [hf]
        _ = α * Real.exp (t * halfReTr (g * h⁻¹)) := by simp only [α]; ring
    have hR_rew :
        (∫ g, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
          wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
          wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂ *
          E.ψ0 U₂ * fEdge U₀ (Function.update U₁ e₀ g) ∂su2Haar) =
        α * ∫ g, (1 - halfReTr (U₀ e₀ * g⁻¹)) * Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      dsimp only
      have hf := hfac g
      have hfe : fEdge U₀ (Function.update U₁ e₀ g) = 1 - halfReTr (U₀ e₀ * g⁻¹) := by
        simp [fEdge, Function.update_self]
      rw [hfe]
      calc ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
            wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
            wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂ *
            E.ψ0 U₂ * (1 - halfReTr (U₀ e₀ * g⁻¹))
          = ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ * E.ψ0 U₂ *
              (wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
               wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂) *
              (1 - halfReTr (U₀ e₀ * g⁻¹)) := by ring
        _ = ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ * E.ψ0 U₂ * (C_rest * Real.exp (t * halfReTr (g * h⁻¹))) *
              (1 - halfReTr (U₀ e₀ * g⁻¹)) := by rw [hf]
        _ = α * ((1 - halfReTr (U₀ e₀ * g⁻¹)) * Real.exp (t * halfReTr (g * h⁻¹))) := by
            simp only [α]; ring
    rw [hL_rew, hR_rew]
    have hcoeff : 3 / (12 * β + 3) ≤ 3 / (2 * t + 3) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have hint_nn : 0 ≤ ∫ g, Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar :=
      integral_nonneg fun g => (Real.exp_pos _).le
    have h1 := su2_tilted_defect_ge ht0 (U₀ e₀) h
    have h2 : (3 / (12 * β + 3)) * ∫ g, Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar ≤
        (3 / (2 * t + 3)) * ∫ g, Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar :=
      mul_le_mul_of_nonneg_right hcoeff hint_nn
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hα_nn
    linarith
  -- Integrate `hinner_g` over `U₁` via `integral_sliceHaar_update`.
  have hinner_U1 : ∀ U₀ U₂ : Cfg,
      (3 / (12 * β + 3)) *
        (∫ U₁, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
          wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
          wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ *
          E.ψ0 U₂ * 1 ∂μL) ≤
      ∫ U₁, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
        wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
        wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ *
        E.ψ0 U₂ * fEdge U₀ U₁ ∂μL := by
    intro U₀ U₂
    have hmeas1 : Measurable (fun U₁ : Cfg => ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
        wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
        wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ * E.ψ0 U₂ * 1) :=
      ((((measurable_const.mul (measurable_kernel_left (spatialTorus3D L) β U₀)).mul
        (measurable_kernel_right (spatialTorus3D L) β U₂)).mul measurable_const).mul
        measurable_const)
    have hmeas_fU0 : Measurable (fun U₁ : Cfg => fEdge U₀ U₁) :=
      measurable_const.sub (measurable_halfReTr.comp
        ((continuous_const_mul (U₀ e₀)).measurable.comp
          (continuous_inv.measurable.comp (measurable_pi_apply e₀))))
    have hmeas2 : Measurable (fun U₁ : Cfg => ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
        wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
        wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ * E.ψ0 U₂ * fEdge U₀ U₁) :=
      ((((measurable_const.mul (measurable_kernel_left (spatialTorus3D L) β U₀)).mul
        (measurable_kernel_right (spatialTorus3D L) β U₂)).mul measurable_const).mul hmeas_fU0)
    have hbd1 : ∀ U₁, |((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
        wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
        wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ * E.ψ0 U₂ * 1| ≤ Cw3 := fun U₁ => by
      simpa [mul_one] using hW_bd U₀ U₁ U₂
    have hbd2 : ∀ U₁, |((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
        wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
        wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ * E.ψ0 U₂ * fEdge U₀ U₁| ≤ Cw3 * 2 := fun U₁ => by
      rw [abs_mul]; exact mul_le_mul (hW_bd U₀ U₁ U₂) (hfb U₀ U₁) (abs_nonneg _) hCw3_nn
    rw [integral_sliceHaar_update (spatialTorus3D L) e₀ hmeas1 hbd1,
        integral_sliceHaar_update (spatialTorus3D L) e₀ hmeas2 hbd2,
        ← integral_const_mul]
    have hmp := measurePreserving_updateMap (spatialTorus3D L) e₀
    have hsm1 : StronglyMeasurable (fun U₁ : Cfg =>
        ∫ g, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
          wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
          wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂ *
          E.ψ0 U₂ * 1 ∂su2Haar) :=
      (hmeas1.comp hmp.measurable).stronglyMeasurable.integral_prod_right'
    have hsm2 : StronglyMeasurable (fun U₁ : Cfg =>
        ∫ g, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
          wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
          wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂ *
          E.ψ0 U₂ * fEdge U₀ (Function.update U₁ e₀ g) ∂su2Haar) :=
      (hmeas2.comp hmp.measurable).stronglyMeasurable.integral_prod_right'
    have hupd_meas : ∀ U₁ : Cfg, Measurable (fun g : SU2Mat => Function.update U₁ e₀ g) :=
      fun U₁ => hmp.measurable.comp (measurable_const.prodMk measurable_id)
    have hintL : Integrable (fun U₁ : Cfg => (3 / (12 * β + 3)) *
        ∫ g, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
          wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
          wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂ *
          E.ψ0 U₂ * 1 ∂su2Haar) μL := by
      refine Integrable.const_mul ?_ _
      refine Integrable.of_bound hsm1.aestronglyMeasurable
        Cw3 (Eventually.of_forall fun U₁ => ?_)
      calc ‖∫ g, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
              wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
              wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂ *
              E.ψ0 U₂ * 1 ∂su2Haar‖
          ≤ ∫ g, ‖((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
              wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
              wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂ *
              E.ψ0 U₂ * 1‖ ∂su2Haar := norm_integral_le_integral_norm _
        _ ≤ ∫ _g, Cw3 ∂su2Haar := by
            refine integral_mono ?_ (integrable_const _) fun g => ?_
            · exact (Integrable.of_bound (hmeas1.comp (hupd_meas U₁)).aestronglyMeasurable
                Cw3 (Eventually.of_forall fun g' => by rw [Real.norm_eq_abs]; exact hbd1 _)).norm
            · rw [Real.norm_eq_abs]; exact hbd1 _
        _ = Cw3 := by rw [integral_const, probReal_univ, one_smul]
    have hintR : Integrable (fun U₁ : Cfg =>
        ∫ g, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
          wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
          wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂ *
          E.ψ0 U₂ * fEdge U₀ (Function.update U₁ e₀ g) ∂su2Haar) μL := by
      refine Integrable.of_bound hsm2.aestronglyMeasurable
        (Cw3 * 2) (Eventually.of_forall fun U₁ => ?_)
      calc ‖∫ g, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
              wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
              wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂ *
              E.ψ0 U₂ * fEdge U₀ (Function.update U₁ e₀ g) ∂su2Haar‖
          ≤ ∫ g, ‖((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
              wilsonTransferKernel (spatialTorus3D L) β U₀ (Function.update U₁ e₀ g) *
              wilsonTransferKernel (spatialTorus3D L) β (Function.update U₁ e₀ g) U₂ *
              E.ψ0 U₂ * fEdge U₀ (Function.update U₁ e₀ g)‖ ∂su2Haar := norm_integral_le_integral_norm _
        _ ≤ ∫ _g, (Cw3 * 2) ∂su2Haar := by
            refine integral_mono ?_ (integrable_const _) fun g => ?_
            · exact (Integrable.of_bound (hmeas2.comp (hupd_meas U₁)).aestronglyMeasurable
                (Cw3 * 2) (Eventually.of_forall fun g' => by rw [Real.norm_eq_abs]; exact hbd2 _)).norm
            · rw [Real.norm_eq_abs]; exact hbd2 _
        _ = Cw3 * 2 := by rw [integral_const, probReal_univ, one_smul]
    exact integral_mono hintL hintR fun U₁ => hinner_g U₀ U₁ U₂
  -- Helper for measurability and integrability of iterated 3-slice integrals.
  have hint_outer : ∀ (H : Cfg → Cfg → ℝ) (MH : ℝ),
      Measurable (Function.uncurry H) → (∀ U V, |H U V| ≤ MH) → 0 ≤ MH →
      (∀ U₀, Integrable (fun U₂ => ∫ U₁, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
        wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
        wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ *
        E.ψ0 U₂ * H U₀ U₁ ∂μL) μL) ∧
      Integrable (fun U₀ => ∫ U₂, ∫ U₁, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
        wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
        wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ *
        E.ψ0 U₂ * H U₀ U₁ ∂μL ∂μL) μL := by
    intro H MH hHm hHb hMH0
    have htriple_m : Measurable (fun p : (Cfg × Cfg) × Cfg =>
        ((E.r0) ^ 2)⁻¹ * E.ψ0 p.1.1 *
          wilsonTransferKernel (spatialTorus3D L) β p.1.1 p.2 *
          wilsonTransferKernel (spatialTorus3D L) β p.2 p.1.2 *
          E.ψ0 p.1.2 * H p.1.1 p.2) := by
      have hψ0 : Measurable (fun p : (Cfg × Cfg) × Cfg => E.ψ0 p.1.1) :=
        E.ψ0.measurable'.comp (measurable_fst.comp measurable_fst)
      have hψ2 : Measurable (fun p : (Cfg × Cfg) × Cfg => E.ψ0 p.1.2) :=
        E.ψ0.measurable'.comp (measurable_snd.comp measurable_fst)
      have hK01 : Measurable (fun p : (Cfg × Cfg) × Cfg =>
          wilsonTransferKernel (spatialTorus3D L) β p.1.1 p.2) :=
        measurable_kernel_comp (spatialTorus3D L) β
          (measurable_fst.comp measurable_fst) measurable_snd
      have hK12 : Measurable (fun p : (Cfg × Cfg) × Cfg =>
          wilsonTransferKernel (spatialTorus3D L) β p.2 p.1.2) :=
        measurable_kernel_comp (spatialTorus3D L) β
          measurable_snd (measurable_snd.comp measurable_fst)
      have hH : Measurable (fun p : (Cfg × Cfg) × Cfg => H p.1.1 p.2) := by
        have h : (fun p : (Cfg × Cfg) × Cfg => H p.1.1 p.2) =
            Function.uncurry H ∘ fun p => (p.1.1, p.2) := rfl
        rw [h]
        exact hHm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      exact (((((measurable_const.mul hψ0).mul hK01).mul hK12).mul hψ2).mul hH)
    have hsm_pair : StronglyMeasurable (fun q : Cfg × Cfg =>
        ∫ U₁, ((E.r0) ^ 2)⁻¹ * E.ψ0 q.1 *
          wilsonTransferKernel (spatialTorus3D L) β q.1 U₁ *
          wilsonTransferKernel (spatialTorus3D L) β U₁ q.2 *
          E.ψ0 q.2 * H q.1 U₁ ∂μL) :=
      htriple_m.stronglyMeasurable.integral_prod_right'
    have hpair_bd : ∀ U₀ U₂ : Cfg,
        ‖∫ U₁, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
          wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
          wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ *
          E.ψ0 U₂ * H U₀ U₁ ∂μL‖ ≤ Cw3 * MH := fun U₀ U₂ => by
      calc ‖∫ U₁, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
              wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
              wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ *
              E.ψ0 U₂ * H U₀ U₁ ∂μL‖
          ≤ ∫ U₁, ‖((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
              wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
              wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ *
              E.ψ0 U₂ * H U₀ U₁‖ ∂μL := norm_integral_le_integral_norm _
        _ ≤ ∫ _U₁, (Cw3 * MH) ∂μL := by
            refine integral_mono ?_ (integrable_const _) fun U₁ => ?_
            · exact (Integrable.of_bound
                (htriple_m.comp ((measurable_const (a := (U₀, U₂))).prodMk measurable_id)).aestronglyMeasurable
                (Cw3 * MH) (Eventually.of_forall fun U₁' => by
                  dsimp only [Function.comp_apply, id_eq]
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul (hW_bd U₀ U₁' U₂) (hHb U₀ U₁') (abs_nonneg _) hCw3_nn)).norm
            · rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hW_bd U₀ U₁ U₂) (hHb U₀ U₁) (abs_nonneg _) hCw3_nn
        _ = Cw3 * MH := by rw [integral_const, probReal_univ, one_smul]
    refine ⟨fun U₀ => ?_, ?_⟩
    · exact Integrable.of_bound
        (hsm_pair.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Cw3 * MH) (Eventually.of_forall fun U₂ => hpair_bd U₀ U₂)
    · refine Integrable.of_bound hsm_pair.integral_prod_right'.aestronglyMeasurable
        (Cw3 * MH) (Eventually.of_forall fun U₀ => ?_)
      calc ‖∫ U₂, ∫ U₁, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
              wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
              wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ *
              E.ψ0 U₂ * H U₀ U₁ ∂μL ∂μL‖
          ≤ ∫ U₂, ‖∫ U₁, ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
              wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
              wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ *
              E.ψ0 U₂ * H U₀ U₁ ∂μL‖ ∂μL := norm_integral_le_integral_norm _
        _ ≤ ∫ _U₂, (Cw3 * MH) ∂μL := by
            refine integral_mono ?_ (integrable_const _) fun U₂ => hpair_bd U₀ U₂
            exact (Integrable.of_bound
              (hsm_pair.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
              (Cw3 * MH) (Eventually.of_forall fun U₂ => hpair_bd U₀ U₂)).norm
        _ = Cw3 * MH := by rw [integral_const, probReal_univ, one_smul]
  obtain ⟨h1_in, h1_out⟩ := hint_outer (fun _ _ => 1) 1 measurable_const (fun _ _ => by norm_num) (by norm_num)
  obtain ⟨h2_in, h2_out⟩ := hint_outer fEdge 2 hfm hfb (by norm_num)
  -- Integrate `hinner_U1` over `U₂` and `U₀`.
  calc 3 / (12 * β + 3)
      = (3 / (12 * β + 3)) * oneStepJointExpect E (fun _ _ => 1) := by rw [hnorm1, mul_one]
    _ = (3 / (12 * β + 3)) * ∫ U₀, ∫ U₂, ∫ U₁,
          ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
            wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
            wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ *
            E.ψ0 U₂ * 1 ∂μL ∂μL ∂μL := by rw [h3_one]
    _ = ∫ U₀, (3 / (12 * β + 3)) * ∫ U₂, ∫ U₁,
          ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
            wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
            wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ *
            E.ψ0 U₂ * 1 ∂μL ∂μL ∂μL := (integral_const_mul _ _).symm
    _ ≤ ∫ U₀, ∫ U₂, ∫ U₁,
          ((E.r0) ^ 2)⁻¹ * E.ψ0 U₀ *
            wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
            wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ *
            E.ψ0 U₂ * fEdge U₀ U₁ ∂μL ∂μL ∂μL := by
        refine integral_mono (h1_out.const_mul _) h2_out fun U₀ => ?_
        rw [← integral_const_mul]
        exact integral_mono ((h1_in U₀).const_mul _) (h2_in U₀) fun U₂ => hinner_U1 U₀ U₂
    _ = oneStepJointExpect E fEdge := h3_edge.symm

/-- **Unconditional Headline Theorem (`meanKineticDefect_ge_inv_linear_beta`):**
    for EVERY `L ≥ 2`, EVERY `β ≥ 0`, and EVERY `E : PrincipalEigenpair (spatialTorus3D L) β`,
    the raw temporal-gauge per-link kinetic defect satisfies
      `3 / (12 * β + 3) ≤ meanKineticDefect E`
    (with exact 6-staple constant `c_staple = 6`). -/
theorem meanKineticDefect_ge_inv_linear_beta (hL : 2 ≤ L) (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    3 / (12 * β + 3) ≤ meanKineticDefect E := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hcard : (Fintype.card (spatialTorus3D L).Edge : ℝ) = 3 * (L : ℝ) ^ 3 := by
    have hc : Fintype.card (spatialTorus3D L).Edge = 3 * L ^ 3 := by
      change Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring
    rw [hc]; push_cast; ring
  -- Linearity of `oneStepJointExpect E` over the finite sum of `3 * L^3` edges.
  rcases E.ψ0.nonneg_bound with ⟨Mψ, hMψ0, hMψ⟩
  set Cw : ℝ := (E.r0)⁻¹ * Mψ * kernelCMax (spatialTorus3D L) |β| * Mψ
  have hCw0 : 0 ≤ Cw := by
    have := E.r0_pos; have := kernelCMax_pos (spatialTorus3D L) |β|; positivity
  have hweight_bd : ∀ U₀ U₁ : Cfg,
      |(E.r0)⁻¹ * E.ψ0 U₀ * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ * E.ψ0 U₁| ≤ Cw := by
    intro U₀ U₁
    have hnn : 0 ≤ (E.r0)⁻¹ * E.ψ0 U₀ * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ * E.ψ0 U₁ := by
      have := E.r0_pos; have := E.ψ0_pos U₀; have := E.ψ0_pos U₁
      have := wilsonTransferKernel_pos (spatialTorus3D L) β U₀ U₁
      positivity
    rw [abs_of_nonneg hnn]
    have hU : E.ψ0 U₀ ≤ Mψ := (le_abs_self _).trans (hMψ U₀)
    have hV : E.ψ0 U₁ ≤ Mψ := (le_abs_self _).trans (hMψ U₁)
    have hK := (wilsonTransferKernel_bounds_abs (spatialTorus3D L) β U₀ U₁).2
    have h1 := mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr E.r0_pos.le)
    have h2 := mul_le_mul h1 hK (wilsonTransferKernel_pos _ _ _ _).le
      (mul_nonneg (inv_nonneg.mpr E.r0_pos.le) hMψ0)
    exact mul_le_mul h2 hV (E.ψ0_pos U₁).le
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr E.r0_pos.le) hMψ0) (kernelCMax_pos _ _).le)
  have hweight_m : Measurable (fun p : Cfg × Cfg =>
      (E.r0)⁻¹ * E.ψ0 p.1 * wilsonTransferKernel (spatialTorus3D L) β p.1 p.2 * E.ψ0 p.2) :=
    ((measurable_const.mul (E.ψ0.measurable'.comp measurable_fst)).mul
      (measurable_wilsonTransferKernel (spatialTorus3D L) β)).mul
      (E.ψ0.measurable'.comp measurable_snd)
  have hterm_int : ∀ e : (spatialTorus3D L).Edge,
      (∀ U₀, Integrable (fun U₁ => (E.r0)⁻¹ * E.ψ0 U₀ *
        wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ * E.ψ0 U₁ *
        (1 - halfRe ((U₀ e).val * star (U₁ e).val))) μL) ∧
      Integrable (fun U₀ => ∫ U₁, (E.r0)⁻¹ * E.ψ0 U₀ *
        wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ * E.ψ0 U₁ *
        (1 - halfRe ((U₀ e).val * star (U₁ e).val)) ∂μL) μL := by
    intro e
    have hfe_m : Measurable (fun p : Cfg × Cfg => 1 - halfRe ((p.1 e).val * star (p.2 e).val)) := by
      have hU0 : Measurable (fun p : Cfg × Cfg => p.1 e) :=
        (measurable_pi_apply e).comp measurable_fst
      have hU1 : Measurable (fun p : Cfg × Cfg => (p.2 e)⁻¹) :=
        continuous_inv.measurable.comp ((measurable_pi_apply e).comp measurable_snd)
      exact measurable_const.sub
        (measurable_halfReTr.comp (continuous_mul.measurable.comp (hU0.prodMk hU1)))
    have hfe_bd : ∀ U₀ U₁ : Cfg, |1 - halfRe ((U₀ e).val * star (U₁ e).val)| ≤ 2 := fun U₀ U₁ => by
      have hmem := halfReTr_mem_Icc (U₀ e * (U₁ e)⁻¹)
      change |1 - halfReTr (U₀ e * (U₁ e)⁻¹)| ≤ 2
      rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
    have hjm := hweight_m.mul hfe_m
    refine ⟨fun U₀ => ?_, ?_⟩
    · refine Integrable.of_bound
        (hjm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Cw * 2) (Eventually.of_forall fun U₁ => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hweight_bd U₀ U₁) (hfe_bd U₀ U₁) (abs_nonneg _) hCw0
    · refine Integrable.of_bound hjm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (Cw * 2) (Eventually.of_forall fun U₀ => ?_)
      calc ‖∫ U₁, (E.r0)⁻¹ * E.ψ0 U₀ * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
              E.ψ0 U₁ * (1 - halfRe ((U₀ e).val * star (U₁ e).val)) ∂μL‖
          ≤ ∫ U₁, ‖(E.r0)⁻¹ * E.ψ0 U₀ * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
              E.ψ0 U₁ * (1 - halfRe ((U₀ e).val * star (U₁ e).val))‖ ∂μL :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _U₁, (Cw * 2) ∂μL := by
            refine integral_mono ?_ (integrable_const _) fun U₁ => ?_
            · exact (Integrable.of_bound
                (hjm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
                (Cw * 2) (Eventually.of_forall fun U₁' => by
                  dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul (hweight_bd U₀ U₁') (hfe_bd U₀ U₁') (abs_nonneg _) hCw0)).norm
            · rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hweight_bd U₀ U₁) (hfe_bd U₀ U₁) (abs_nonneg _) hCw0
        _ = Cw * 2 := by rw [integral_const, probReal_univ, one_smul]
  have hsum_eq :
      oneStepJointExpect E interSliceDefect =
        ∑ e : (spatialTorus3D L).Edge,
          oneStepJointExpect E (fun U₀ U₁ => 1 - halfRe ((U₀ e).val * star (U₁ e).val)) := by
    unfold oneStepJointExpect interSliceDefect
    have hinner : ∀ U₀ : Cfg,
        (∫ U₁, (E.r0)⁻¹ * E.ψ0 U₀ * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
            E.ψ0 U₁ * (∑ e : (spatialTorus3D L).Edge,
              (1 - halfRe ((U₀ e).val * star (U₁ e).val))) ∂μL) =
        ∑ e : (spatialTorus3D L).Edge,
          ∫ U₁, (E.r0)⁻¹ * E.ψ0 U₀ * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
            E.ψ0 U₁ * (1 - halfRe ((U₀ e).val * star (U₁ e).val)) ∂μL := by
      intro U₀
      simp_rw [Finset.mul_sum]
      exact integral_finsetSum Finset.univ fun e _ => (hterm_int e).1 U₀
    simp_rw [hinner]
    exact integral_finsetSum Finset.univ fun e _ => (hterm_int e).2
  unfold meanKineticDefect
  rw [hsum_eq]
  have hsum_lb : (3 * (L : ℝ) ^ 3) * (3 / (12 * β + 3)) ≤
      ∑ e : (spatialTorus3D L).Edge,
        oneStepJointExpect E (fun U₀ U₁ => 1 - halfRe ((U₀ e).val * star (U₁ e).val)) := by
    calc (3 * (L : ℝ) ^ 3) * (3 / (12 * β + 3))
        = ∑ _e : (spatialTorus3D L).Edge, (3 / (12 * β + 3)) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ ≤ ∑ e : (spatialTorus3D L).Edge,
            oneStepJointExpect E (fun U₀ U₁ => 1 - halfRe ((U₀ e).val * star (U₁ e).val)) :=
          Finset.sum_le_sum fun e _ => oneStepJointExpect_edgeDefect_ge hL hβ E e
  have hmul := mul_le_mul_of_nonneg_left hsum_lb
    (one_div_nonneg.mpr (by positivity : (0 : ℝ) ≤ 3 * (L : ℝ) ^ 3))
  have hcancel : (1 / (3 * (L : ℝ) ^ 3)) * ((3 * (L : ℝ) ^ 3) * (3 / (12 * β + 3))) =
      3 / (12 * β + 3) := by
    field_simp [hL_pos.ne']
  linarith

/-- Simplified algebraic form of `meanKineticDefect_ge_inv_linear_beta`:
    `1 / (4 * β + 1) ≤ meanKineticDefect E`. -/
theorem meanKineticDefect_ge_inv_four_beta_add_one (hL : 2 ≤ L) (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    1 / (4 * β + 1) ≤ meanKineticDefect E := by
  have h := meanKineticDefect_ge_inv_linear_beta hL hβ E
  have heq : 1 / (4 * β + 1) = 3 / (12 * β + 3) := by
    have h1 : 4 * β + 1 ≠ 0 := by linarith
    have h2 : 12 * β + 3 ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  linarith

end StationaryThreeSliceLB

-- ============================================================================
-- Section 4: Unconditional Discharge of
--            `naive_lipschitz_kinetic_bound_fails_continuum_ratio`
-- ============================================================================

section UnconditionalNaiveLipschitzFailure

/-- **Unconditional Quantitative Failure of the Raw Temporal-Gauge Link-Lipschitz Certificate:**
    Along ANY trajectory `(L_k, β_k, E_k, α_k, a_k)` with `L_k ≥ 2`, `β_k ≥ 0`,
    `((L_k : ℝ) ^ 2) / (12 * β_k + 3) → +∞` (which holds if `L_k → +∞` and
    `β_k = O(log L_k)`), and bounded positive lattice spacing `0 < a_k ≤ A`,
    with **ZERO assumed defect lower bound**:
    1. the raw temporal-gauge Lipschitz kinetic ratio bound
       `(72 * L_k^2 * meanKineticDefect E_k) / Var_π(oddY2Obs 0 α_k)` diverges to `+∞`, AND
    2. its `a_k`-normalized ratio diverges to `+∞`.

    Scope boundary: this discharges ONLY the failure of the raw temporal-gauge link-Lipschitz
    upper certificate; gauge-minimized kinetic defects and the true Rayleigh ratio
    `oddY2Rayleigh` remain strictly separate. -/
theorem naive_lipschitz_kinetic_bound_fails_continuum_ratio_unconditional
    (L : ℕ → ℕ) [∀ k, NeZero (L k)] (β : ℕ → ℝ)
    (E : ∀ k, PrincipalEigenpair (spatialTorus3D (L k)) (β k))
    (α a : ℕ → ℝ) {A : ℝ} (hA : 0 < A)
    (hL_ge : ∀ᶠ k in atTop, 2 ≤ L k)
    (hβ_nn : ∀ᶠ k in atTop, 0 ≤ β k)
    (hL2_div : Tendsto (fun k => ((L k : ℝ) ^ 2) / (12 * β k + 3)) atTop atTop)
    (ha_bd : ∀ᶠ k in atTop, 0 < a k ∧ a k ≤ A) :
    Tendsto (fun k =>
      (72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k)) /
        l2NormSq (groundStateMeasure (E k)) (oddY2Obs 0 (α k))) atTop atTop ∧
    Tendsto (fun k =>
      ((72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k)) /
        l2NormSq (groundStateMeasure (E k)) (oddY2Obs 0 (α k))) / a k) atTop atTop := by
  have hscaled1 : Tendsto (fun k => 216 * (((L k : ℝ) ^ 2) / (12 * β k + 3))) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) hL2_div
  have hpart1 : Tendsto (fun k =>
      (72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k)) /
        l2NormSq (groundStateMeasure (E k)) (oddY2Obs 0 (α k))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hscaled1
    filter_upwards [hL_ge, hβ_nn] with k hLk hβk
    have hdef := meanKineticDefect_ge_inv_linear_beta hLk hβk (E k)
    have h1 : 216 * (((L k : ℝ) ^ 2) / (12 * β k + 3)) ≤
        72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k) := by
      have hmul := mul_le_mul_of_nonneg_left hdef
        (by positivity : (0 : ℝ) ≤ 72 * (L k : ℝ) ^ 2)
      have heq : 216 * (((L k : ℝ) ^ 2) / (12 * β k + 3)) =
          72 * (L k : ℝ) ^ 2 * (3 / (12 * β k + 3)) := by ring
      linarith
    exact h1.trans (naive_lipschitz_kinetic_bound_ge_numerator (E k) (α k))
  have hscaled2 : Tendsto (fun k => (216 / A) * (((L k : ℝ) ^ 2) / (12 * β k + 3))) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) hL2_div
  have hpart2 : Tendsto (fun k =>
      ((72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k)) /
        l2NormSq (groundStateMeasure (E k)) (oddY2Obs 0 (α k))) / a k) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hscaled2
    filter_upwards [hL_ge, hβ_nn, ha_bd] with k hLk hβk ⟨hak_pos, hak_le⟩
    have hdef := meanKineticDefect_ge_inv_linear_beta hLk hβk (E k)
    have h1 : 216 * (((L k : ℝ) ^ 2) / (12 * β k + 3)) ≤
        (72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k)) /
          l2NormSq (groundStateMeasure (E k)) (oddY2Obs 0 (α k)) := by
      have hmul := mul_le_mul_of_nonneg_left hdef
        (by positivity : (0 : ℝ) ≤ 72 * (L k : ℝ) ^ 2)
      have heq : 216 * (((L k : ℝ) ^ 2) / (12 * β k + 3)) =
          72 * (L k : ℝ) ^ 2 * (3 / (12 * β k + 3)) := by ring
      exact (by linarith : 216 * (((L k : ℝ) ^ 2) / (12 * β k + 3)) ≤ _).trans
        (naive_lipschitz_kinetic_bound_ge_numerator (E k) (α k))
    have hnum_nn : 0 ≤ (72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k)) /
        l2NormSq (groundStateMeasure (E k)) (oddY2Obs 0 (α k)) :=
      div_nonneg (mul_nonneg (by positivity) (meanKineticDefect_nonneg (E k)))
        (oddY2Obs_var_pos (E k) 0 (α k)).le
    have hstep1 := div_le_div_of_nonneg_right h1 hA.le
    have hstep2 := div_le_div_of_nonneg_left hnum_nn hak_pos hak_le
    have heq : (216 / A) * (((L k : ℝ) ^ 2) / (12 * β k + 3)) =
        (216 * (((L k : ℝ) ^ 2) / (12 * β k + 3))) / A := by ring
    linarith
  exact ⟨hpart1, hpart2⟩

/-- **Direct Plug-In Discharge of `naive_lipschitz_kinetic_bound_fails_continuum_ratio`:**
    along any weak-coupling trajectory with `L_k ≥ 2`, `β_k ≥ β₀ > 0`, `(L_k : ℝ) ^ 2 / β_k → +∞`,
    and `0 < a_k ≤ A`, `meanKineticDefect_ge_inv_linear_beta` supplies the exact hypothesis
    `hdefect_lb` with `c = 3 * β₀ / (12 * β₀ + 3) > 0`, discharging
    `R2ZeroModeH2OddKineticResamplingBridge.naive_lipschitz_kinetic_bound_fails_continuum_ratio`
    unconditionally. -/
theorem naive_lipschitz_kinetic_bound_fails_continuum_ratio_of_beta_ge
    (L : ℕ → ℕ) [∀ k, NeZero (L k)] (β : ℕ → ℝ)
    (E : ∀ k, PrincipalEigenpair (spatialTorus3D (L k)) (β k))
    (α a : ℕ → ℝ) {β₀ A : ℝ} (hβ₀ : 0 < β₀) (hA : 0 < A)
    (hL_ge : ∀ᶠ k in atTop, 2 ≤ L k)
    (hβ_ge : ∀ᶠ k in atTop, β₀ ≤ β k)
    (hL2_div_β : Tendsto (fun k => ((L k : ℝ) ^ 2) / β k) atTop atTop)
    (ha_bd : ∀ᶠ k in atTop, 0 < a k ∧ a k ≤ A) :
    Tendsto (fun k =>
      (72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k)) /
        l2NormSq (groundStateMeasure (E k)) (oddY2Obs 0 (α k))) atTop atTop ∧
    Tendsto (fun k =>
      ((72 * (L k : ℝ) ^ 2 * meanKineticDefect (E k)) /
        l2NormSq (groundStateMeasure (E k)) (oddY2Obs 0 (α k))) / a k) atTop atTop := by
  let c : ℝ := 3 * β₀ / (12 * β₀ + 3)
  have hc : 0 < c := by positivity
  have hβ_pos : ∀ᶠ k in atTop, 0 < β k := by
    filter_upwards [hβ_ge] with k hβk
    linarith
  have hdefect_lb : ∀ᶠ k in atTop, c / β k ≤ meanKineticDefect (E k) := by
    filter_upwards [hL_ge, hβ_ge] with k hLk hβk
    have hβ_nn : 0 ≤ β k := by linarith
    have hlb := meanKineticDefect_ge_inv_linear_beta hLk hβ_nn (E k)
    have hcmp : c / β k ≤ 3 / (12 * β k + 3) := by
      have hβk_pos : 0 < β k := by linarith
      have hd1 : 0 < 12 * β₀ + 3 := by linarith
      have hd2 : 0 < 12 * β k + 3 := by linarith
      simp only [c, div_div]
      rw [div_le_div_iff₀ (mul_pos hd1 hβk_pos) hd2]
      nlinarith
    exact hcmp.trans hlb
  exact naive_lipschitz_kinetic_bound_fails_continuum_ratio L β E α a hc hA
    hβ_pos hdefect_lb hL2_div_β ha_bd

end UnconditionalNaiveLipschitzFailure

end

-- ============================================================================
-- Axiom Audit
-- ============================================================================

#print axioms tiltedS3Mean_nonneg
#print axioms one_sub_tiltedS3Mean_ge
#print axioms su2Haar_tilted_corr_eq
#print axioms su2_tilted_defect_ge
#print axioms su2_staple_sum_tilt_repr
#print axioms su2_matrix_sum_tilt_repr
#print axioms spatialTorus3D_plaq_edges_distinct
#print axioms spatialTorus3D_other_plaquette_has_external_link
#print axioms twoStepKernel_singleLink_six_staples
#print axioms twoStepKernel_singleLink_staple_factor
#print axioms oneStepJointExpect_edgeDefect_ge
#print axioms meanKineticDefect_ge_inv_linear_beta
#print axioms meanKineticDefect_ge_inv_four_beta_add_one
#print axioms naive_lipschitz_kinetic_bound_fails_continuum_ratio_unconditional
#print axioms naive_lipschitz_kinetic_bound_fails_continuum_ratio_of_beta_ge

end MathIR.YM.R2ZeroModeH2RawKineticDefectLBBridge
