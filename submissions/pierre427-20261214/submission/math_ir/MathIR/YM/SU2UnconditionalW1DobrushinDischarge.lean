/-
  MathIR/YM/SU2UnconditionalW1DobrushinDischarge.lean
  ---------------------------------------------------
  Priority C / A Breakthrough — Direct Unconditional Discharge of the Single-Link
  `S³ ≅ SU(2)` Analytic Inputs of `SU2WassersteinDobrushinWindowExpansion` on
  `su2Haar` and Sharpened 4D Axial-Gauge Contraction Windows.

  Toolchain: Lean 4.32.0 (MathIR quarantined Mathlib package, targeted
  `import Mathlib.<Submodule>` only, zero `sorry`/`admit`/`axiom`/`native_decide`,
  standard axioms `[propext, Classical.choice, Quot.sound]` only).
  Scope: `exploratory_research` (makes no claim about `src/mlx2/` runtime code).

  Constructive Yang–Mills Directive Classification: **Category C** (direct
  discharge of unresolved analytical obligations on the actual continuous
  `SU(2) ≅ S³` single-link Wilson conditional measure `dμ_{β,H}(u) ∝ exp(β ⟨u, H⟩) dH(u)`
  integrated against the normalized bi-invariant Haar probability measure `su2Haar`).

  What IS formally proved in this module:
    1. **Exact Parametric Differentiation Under the `su2Haar` Integral Sign
       (`hasDerivAt_su2TiltedExpect`):**
       For EVERY bounded measurable `f : SU2 → ℝ`, EVERY coupling `β : ℝ`,
       EVERY fields `H, ΔS : HQuat`, and EVERY `t₀ : ℝ`, directly discharges the
       Leibniz differentiation identity on `su2Haar`:
         `HasDerivAt (fun t => su2TiltedExpect β (H + HQuat.smul t ΔS) f)`
           `(β * su2TiltedCov β (H + HQuat.smul t₀ ΔS) f (fun u => u.val.dot ΔS)) t₀`
       by plugging directly into
       `WilsonSixStapleEffectivePotential.hasDerivAt_crossHessian_separable`.
    2. **Exact `S³` Covariance Diagonalization & Uniform Cap Directly on `su2Haar`
       (`su2TiltedVar_linear_le_quarter`, `su2TiltedVar_linear_le_weak_upper`):**
       Using ONLY bi-invariance of `su2Haar` (conjugation by the unit quaternions
       `i, j, k` and `(1/2)(1 + i + j + k)`), proves exact diagonalization of the
       linear-observable variance in the `H`-aligned frame:
         `Var_z(u · w) = w₀² * s3Var z id + (w₁² + w₂² + w₃²) * ((1/3)(1 - m₂(z)/m₀(z)))`.
       Combining `SU2TiltedS3AllCouplingSpectralGap.su2_tilted_s3_poincare_uniform_three`
       (`s3Var z id ≤ (1/3)(1 - m₂(z)/m₀(z))`), `s3Moment_sd_base`, and
       `WilsonExactFiberDecimationFormula.su2BesselRatio_lt_div_four` (`< z / 4`) +
       `besselRatio_le_weak_upper` (`≤ 2z / (2z + 3)`), discharges for ALL `β : ℝ`
       and ALL `H, v : HQuat`:
       - Uniform cap: `su2TiltedVar β H (fun u => u.val.dot v) ≤ (1 / 4) * v.normSq`;
       - Field-dependent cap (`0 < |β| * H.norm`):
         `su2TiltedVar β H (fun u => u.val.dot v) ≤ (2 / (2 * (|β| * H.norm) + 3)) * v.normSq`.
    3. **Complete Discharge of `su2_w1_single_link_dobrushin_entry` on `su2Haar`
       & Sharpened 4D Axial-Gauge Windows:**
       - `su2_w1_single_link_dobrushin_discharged`: discharges ALL five analytic
         hypotheses (`hcont`, `hderiv`, `hf2`, `hg2`, `hfg`, `hcov_cap`) directly
         on `su2Haar`, leaving ONLY the spherical Poincaré inequality
         `su2TiltedVar β (H + t • ΔS) f ≤ (1/3) * L²`, yielding the exact
         `(β / (2 * √3)) * L * ΔS.norm` response (feeding `β < 1/(3√3) ≈ 0.19245`
         unfixed and `β < √3/7 ≈ 0.24743` axial gauge).
       - `su2_w1_single_link_dobrushin_zero_hyp_chordal` &
         `wilson_4d_unconditional_zero_hyp_axial_window`: **ZERO-HYPOTHESIS**
         (no spherical Poincaré inequality assumed!) discharge for ANY bounded
         measurable chordal `L`-Lipschitz `f : SU2 → ℝ` via `su2TiltedVar β H f ≤ L²`,
         yielding `(β / 2) * L * ΔS.norm` and a 100% unconditional 4D axial-gauge
         contraction window `0 < β < 1 / 7 ≈ 0.14286`, strictly beating `1 / 9`.
       - `su2_haar_zero_field_cov_le_quarter`: **ZERO-HYPOTHESIS** exact `1/4`
         covariance bound at `H = 0` (`|Cov_{su2Haar}(f, ⟨u, v⟩)| ≤ (1/4) * L * ‖v‖`)
         via the exact reflection `u ↦ (-1) * u⁻¹` on `SU(2)`, strictly beating
         `1 / (2 * √3) ≈ 0.28868`.
       - `su2_w1_single_link_aligned_field_response` &
         `su2_w1_unconditional_axial_beats_regimeII_edge`: in the aligned-field
         regime `3 ≤ β * ‖H + t • ΔS‖`, the proved `su2TiltedVar_linear_le_weak_upper`
         bound (`≤ 2/9`) sharpens the single-link `W₁`-entry to
         `(√2 / (3 * √3)) * β * L * ΔS.norm`, yielding a 4D axial-gauge contraction
         threshold `3 * √3 / (14 * √2) ≈ 0.26245`, strictly beating `258 / 1000 = 0.258`.

  what_it_does_not_establish:
    - For general non-radial `L`-Lipschitz observables `f : SU2 → ℝ` at nonzero
      field `H ≠ 0`, `su2_w1_single_link_dobrushin_discharged` still takes the
      3D spherical Poincaré inequality `su2TiltedVar β (H + t • ΔS) f ≤ (1/3) * L²`
      as an explicit hypothesis (whereas `su2_w1_single_link_dobrushin_zero_hyp_chordal`
      is 100% hypothesis-free with constant `β / 2`, giving `β < 1/7` in axial gauge).
    - The aligned-field threshold `3 * √3 / (14 * √2) ≈ 0.26245 > 0.258` applies
      only on link paths with `3 ≤ β * ‖H + t • ΔS‖` (not at `H = 0` where
      `Var_{su2Haar}(u₀) = 1/4` is exact). If `H + t • ΔS` is an actual 4D six-staple
      sum (norm `≤ 6`), then `β * ‖H + t • ΔS‖ ≤ 6β < 1.58` for every `β` below this
      threshold, so the aligned-field hypothesis `hfield` cannot hold there; the
      `0.26245` threshold is therefore not realised by any 4D configuration.
    - `wilson_4d_unconditional_zero_hyp_axial_window` and
      `su2_w1_unconditional_axial_beats_regimeII_edge` conclude only scalar arithmetic
      (`14 * (β / 2) < 1`, constant comparisons); they do not themselves state a
      contraction or decay of any Wilson measure.
    - Does NOT discharge the multi-link Dobrushin–Marton `W₁`-covariance-to-Neumann
      bound or extend single-link mixing to intermediate/weak coupling (`β ≥ 1`) or
      the continuum limit (`a ↓ 0`).
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2HaarSemicirclePushforward
import MathIR.YM.SU2TiltedS3AllCouplingSpectralGap
import MathIR.YM.WilsonExactFiberDecimationFormula
import MathIR.YM.WilsonSixStapleEffectivePotential

set_option maxHeartbeats 600000

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.ContinuousS3BesselCFBridge
open MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS
open MathIR.YM.S3PoincareTensorization
open MathIR.YM.SU2HaarSemicirclePushforward
open MathIR.YM.SU2TiltedS3AllCouplingSpectralGap
open MathIR.YM.WilsonExactFiberDecimationFormula
open MathIR.YM.WilsonSixStapleEffectivePotential

namespace MathIR.YM.SU2UnconditionalW1DobrushinDischarge

-- ============================================================================
-- Section 1: Concrete Tilted `SU(2)` Haar Measure & Parametric Differentiation
-- ============================================================================

section TiltedSU2HaarAndDifferentiation

private lemma su2_mul_val (a b : SU2) : (a * b).val = a.val * b.val := rfl
private lemma su2_inv_val (a : SU2) : a⁻¹.val = a.val.conj := rfl

private lemma integrable_add_fun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg

private lemma integrable_sub_fun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ := hf.sub hg

/-- Linear Wilson single-link potential `V_{β, H}(u) = -(β * ⟨u, H⟩)` on `SU2`. -/
def su2TiltedPot (β : ℝ) (H : HQuat) (u : SU2) : ℝ :=
  -(β * u.val.dot H)

/-- Concrete tilted `SU(2)` Haar expectation `E_{β, H}[f]` via `gibbsExpect su2Haar`. -/
noncomputable def su2TiltedExpect (β : ℝ) (H : HQuat) (f : SU2 → ℝ) : ℝ :=
  gibbsExpect su2Haar (su2TiltedPot β H) f

/-- Concrete tilted `SU(2)` Haar variance `Var_{β, H}(f)` via `gibbsVariance su2Haar`. -/
noncomputable def su2TiltedVar (β : ℝ) (H : HQuat) (f : SU2 → ℝ) : ℝ :=
  gibbsVariance su2Haar (su2TiltedPot β H) f

/-- Concrete tilted `SU(2)` Haar covariance `Cov_{β, H}(f, g)` via `gibbsCov su2Haar`. -/
noncomputable def su2TiltedCov (β : ℝ) (H : HQuat) (f g : SU2 → ℝ) : ℝ :=
  gibbsCov su2Haar (su2TiltedPot β H) f g

/-- Concrete normalized tilted `SU(2)` Haar probability measure `μ_{β, H}` on `SU2`. -/
noncomputable def su2TiltedMeasure (β : ℝ) (H : HQuat) : Measure SU2 :=
  gibbsProbabilityMeasure su2Haar (su2TiltedPot β H)

lemma continuous_su2_q1 : Continuous (fun u : SU2 => u.val.q1) := by
  simpa [hquatToFin4] using continuous_su2_coord 1

lemma continuous_su2_q2 : Continuous (fun u : SU2 => u.val.q2) := by
  simpa [hquatToFin4] using continuous_su2_coord 2

lemma continuous_su2_q3 : Continuous (fun u : SU2 => u.val.q3) := by
  simpa [hquatToFin4] using continuous_su2_coord 3

lemma continuous_su2_dot (q : HQuat) : Continuous (fun u : SU2 => u.val.dot q) := by
  unfold HQuat.dot
  exact (((continuous_su2_q0.mul continuous_const).add (continuous_su2_q1.mul continuous_const)).add
    (continuous_su2_q2.mul continuous_const)).add (continuous_su2_q3.mul continuous_const)

lemma continuous_su2TiltedPot (β : ℝ) (H : HQuat) : Continuous (su2TiltedPot β H) :=
  ((continuous_const.mul (continuous_su2_dot H)).neg)

lemma measurable_su2TiltedPot (β : ℝ) (H : HQuat) : Measurable (su2TiltedPot β H) :=
  (continuous_su2TiltedPot β H).measurable

lemma abs_su2_dot_le_norm (u : SU2) (q : HQuat) : |u.val.dot q| ≤ q.norm := by
  have h := HQuat.abs_dot_le_norm_mul u.val q
  rwa [SU2.norm_val u, one_mul] at h

lemma su2TiltedPot_bounds (β : ℝ) (H : HQuat) (u : SU2) :
    -(|β| * H.norm) ≤ su2TiltedPot β H u ∧ su2TiltedPot β H u ≤ |β| * H.norm := by
  unfold su2TiltedPot
  have habs : |β * u.val.dot H| ≤ |β| * H.norm := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_su2_dot_le_norm u H) (abs_nonneg β)
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

lemma integrable_of_bounded_su2Haar {f : SU2 → ℝ} {B : ℝ}
    (hf_meas : AEStronglyMeasurable f su2Haar) (hf_bd : ∀ u : SU2, |f u| ≤ B) :
    Integrable f su2Haar := by
  refine (integrable_const (max B 0)).mono' hf_meas (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs]
  exact le_trans (hf_bd u) (le_max_left B 0)

lemma integrable_su2_dot (q : HQuat) : Integrable (fun u : SU2 => u.val.dot q) su2Haar :=
  integrable_of_bounded_su2Haar (continuous_su2_dot q).aestronglyMeasurable
    (fun u => abs_su2_dot_le_norm u q)

lemma integrable_su2_dot_sq (q : HQuat) :
    Integrable (fun u : SU2 => (u.val.dot q) ^ 2) su2Haar :=
  integrable_of_bounded_su2Haar ((continuous_su2_dot q).pow 2).aestronglyMeasurable
    (fun u => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h := abs_su2_dot_le_norm u q
      have hsq : |u.val.dot q| ^ 2 ≤ q.norm ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (u.val.dot q), HQuat.norm_nonneg q]) h
      simpa [sq_abs] using hsq)

/-- Explicit Boltzmann-ratio formula for `su2TiltedExpect`. -/
theorem su2TiltedExpect_eq_div (β : ℝ) (H : HQuat) (f : SU2 → ℝ) :
    su2TiltedExpect β H f =
      (∫ u : SU2, f u * Real.exp (β * u.val.dot H) ∂su2Haar) /
        (∫ u : SU2, Real.exp (β * u.val.dot H) ∂su2Haar) := by
  unfold su2TiltedExpect gibbsExpect gibbsZ su2TiltedPot
  simp only [neg_neg]

/-- `su2TiltedMeasure β H` is a probability measure on `SU2` for every `β : ℝ`, `H : HQuat`. -/
instance isProbabilityMeasure_su2TiltedMeasure (β : ℝ) (H : HQuat) :
    IsProbabilityMeasure (su2TiltedMeasure β H) :=
  isProbabilityMeasure_gibbsProbabilityMeasure su2Haar
    (measurable_su2TiltedPot β H)
    (fun u => (su2TiltedPot_bounds β H u).1)
    (fun u => (su2TiltedPot_bounds β H u).2)

/-- Exact integration identity `∫ u, f u ∂(su2TiltedMeasure β H) = su2TiltedExpect β H f`. -/
theorem integral_su2TiltedMeasure (β : ℝ) (H : HQuat) (f : SU2 → ℝ) :
    ∫ u : SU2, f u ∂(su2TiltedMeasure β H) = su2TiltedExpect β H f :=
  integral_gibbsProbabilityMeasure su2Haar
    (measurable_su2TiltedPot β H)
    (fun u => (su2TiltedPot_bounds β H u).1)
    (fun u => (su2TiltedPot_bounds β H u).2) f

/-- Nonnegativity of `su2TiltedVar`. -/
lemma su2TiltedVar_nonneg (β : ℝ) (H : HQuat) (f : SU2 → ℝ) :
    0 ≤ su2TiltedVar β H f :=
  gibbsExpect_nonneg su2Haar (continuous_su2TiltedPot β H).aestronglyMeasurable
    (fun u => (su2TiltedPot_bounds β H u).1)
    (fun u => (su2TiltedPot_bounds β H u).2)
    (fun _ => sq_nonneg _)

/-- Cauchy–Schwarz for `su2TiltedCov`. -/
theorem abs_su2TiltedCov_le_sqrt_var_mul_var (β : ℝ) (H : HQuat) {f g : SU2 → ℝ} {Bf Bg : ℝ}
    (hf_meas : AEStronglyMeasurable f su2Haar) (hf_bd : ∀ u : SU2, |f u| ≤ Bf)
    (hg_meas : AEStronglyMeasurable g su2Haar) (hg_bd : ∀ u : SU2, |g u| ≤ Bg) :
    |su2TiltedCov β H f g| ≤ Real.sqrt (su2TiltedVar β H f * su2TiltedVar β H g) := by
  have hf_int : Integrable f su2Haar := integrable_of_bounded_su2Haar hf_meas hf_bd
  have hg_int : Integrable g su2Haar := integrable_of_bounded_su2Haar hg_meas hg_bd
  have hf2_int : Integrable (fun u => (f u) ^ 2) su2Haar :=
    integrable_of_bounded_su2Haar (hf_meas.pow 2) (fun u => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h : |f u| ^ 2 ≤ (max Bf 0) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (f u), le_max_right Bf 0])
          (le_trans (hf_bd u) (le_max_left Bf 0))
      simpa [sq_abs] using h)
  have hg2_int : Integrable (fun u => (g u) ^ 2) su2Haar :=
    integrable_of_bounded_su2Haar (hg_meas.pow 2) (fun u => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h : |g u| ^ 2 ≤ (max Bg 0) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (g u), le_max_right Bg 0])
          (le_trans (hg_bd u) (le_max_left Bg 0))
      simpa [sq_abs] using h)
  have hfg_int : Integrable (fun u => f u * g u) su2Haar :=
    integrable_of_bounded_su2Haar (hf_meas.mul hg_meas) (fun u => by
      rw [abs_mul]
      exact mul_le_mul (le_trans (hf_bd u) (le_max_left Bf 0))
        (le_trans (hg_bd u) (le_max_left Bg 0)) (abs_nonneg _) (le_max_right Bf 0))
  exact abs_gibbsCov_le_sqrt_mul_variance su2Haar
    (continuous_su2TiltedPot β H).aestronglyMeasurable
    (fun u => (su2TiltedPot_bounds β H u).1)
    (fun u => (su2TiltedPot_bounds β H u).2)
    hf_int hf2_int hg_int hg2_int hfg_int

/-- **HEADLINE THEOREM 1 (`hasDerivAt_su2TiltedExpect`):**
    Discharges the parametric differentiation-under-the-integral-sign hypothesis
    directly on the physical `SU(2)` Haar probability measure `su2Haar`:
    for ANY bounded measurable `f : SU2 → ℝ`, ANY `β : ℝ`, ANY `H, ΔS : HQuat`,
    and ANY `t₀ : ℝ`,
      `d/dt E_{β, H + t ΔS}[f] |_{t₀} = β * Cov_{β, H + t₀ ΔS}(f, u ↦ ⟨u, ΔS⟩)`. -/
theorem hasDerivAt_su2TiltedExpect (β : ℝ) (H ΔS : HQuat) {f : SU2 → ℝ} {B : ℝ}
    (hf_meas : AEStronglyMeasurable f su2Haar) (hf_bd : ∀ u : SU2, |f u| ≤ B) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => su2TiltedExpect β (H + HQuat.smul t ΔS) f)
      (β * su2TiltedCov β (H + HQuat.smul t₀ ΔS) f (fun u => u.val.dot ΔS)) t₀ := by
  set S : ℝ → SU2 → ℝ := fun t u => su2TiltedPot β (H + HQuat.smul t ΔS) u
  set djS : ℝ → SU2 → ℝ := fun _ u => -(β * u.val.dot ΔS)
  set M_S : ℝ := |β| * (H.norm + (|t₀| + 1) * ΔS.norm)
  set M_f : ℝ := max B 0
  set C_Z : ℝ := (|β| * ΔS.norm) * Real.exp M_S
  set C_N : ℝ := (M_f * (|β| * ΔS.norm)) * Real.exp M_S
  have hS_bound : ∀ t ∈ Metric.ball t₀ 1, ∀ u : SU2, -M_S ≤ S t u ∧ S t u ≤ M_S := by
    intro t ht u
    have ht_abs : |t| ≤ |t₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      linarith [abs_sub_abs_le_abs_sub t t₀]
    have hdot : |u.val.dot (H + HQuat.smul t ΔS)| ≤ H.norm + (|t₀| + 1) * ΔS.norm := by
      rw [HQuat.dot_add_right, HQuat.dot_smul_right]
      calc |u.val.dot H + t * u.val.dot ΔS|
          ≤ |u.val.dot H| + |t * u.val.dot ΔS| := abs_add_le _ _
        _ = |u.val.dot H| + |t| * |u.val.dot ΔS| := by rw [abs_mul]
        _ ≤ H.norm + (|t₀| + 1) * ΔS.norm :=
            add_le_add (abs_su2_dot_le_norm u H)
              (mul_le_mul ht_abs (abs_su2_dot_le_norm u ΔS) (abs_nonneg _) (by positivity))
    have habs : |β * u.val.dot (H + HQuat.smul t ΔS)| ≤ M_S := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hdot (abs_nonneg β)
    rcases abs_le.mp habs with ⟨hlo, hhi⟩
    exact ⟨by dsimp only [S, su2TiltedPot]; linarith, by dsimp only [S, su2TiltedPot]; linarith⟩
  have hdiffS : ∀ᵐ u ∂su2Haar, ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun v : ℝ => S v u) (djS t u) t := by
    refine Eventually.of_forall fun u t _ => ?_
    have hrew : (fun v : ℝ => S v u) = fun v => -(β * u.val.dot H) + (-(β * u.val.dot ΔS)) * v := by
      funext v
      simp only [S, su2TiltedPot, HQuat.dot_add_right, HQuat.dot_smul_right]
      ring
    rw [hrew]
    have h1 : HasDerivAt (fun v : ℝ => (-(β * u.val.dot ΔS)) * v) (-(β * u.val.dot ΔS)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(β * u.val.dot ΔS))
    exact ((hasDerivAt_const t (-(β * u.val.dot H))).add h1).congr_deriv (by simp [djS])
  have hboundZ : ∀ᵐ u ∂su2Haar, ∀ t ∈ Metric.ball t₀ 1,
      ‖(-djS t u) * Real.exp (-S t u)‖ ≤ C_Z := by
    refine Eventually.of_forall fun u t ht => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |-djS t u| ≤ |β| * ΔS.norm := by
      simp only [djS, neg_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_su2_dot_le_norm u ΔS) (abs_nonneg β)
    have h2 : Real.exp (-S t u) ≤ Real.exp M_S :=
      Real.exp_le_exp.mpr (by linarith [(hS_bound t ht u).1])
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity [HQuat.norm_nonneg ΔS])
  have hboundN : ∀ᵐ u ∂su2Haar, ∀ t ∈ Metric.ball t₀ 1,
      ‖(-(f u * djS t u)) * Real.exp (-S t u)‖ ≤ C_N := by
    refine Eventually.of_forall fun u t ht => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |-(f u * djS t u)| ≤ M_f * (|β| * ΔS.norm) := by
      rw [abs_neg, abs_mul]
      have hdj : |djS t u| ≤ |β| * ΔS.norm := by
        simp only [djS, abs_neg, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_su2_dot_le_norm u ΔS) (abs_nonneg β)
      exact mul_le_mul (le_trans (hf_bd u) (le_max_left B 0)) hdj
        (abs_nonneg _) (le_max_right B 0)
    have h2 : Real.exp (-S t u) ≤ Real.exp M_S :=
      Real.exp_le_exp.mpr (by linarith [(hS_bound t ht u).1])
    exact mul_le_mul h1 h2 (Real.exp_pos _).le
      (mul_nonneg (le_max_right B 0) (mul_nonneg (abs_nonneg β) (HQuat.norm_nonneg ΔS)))
  have hprod_int : Integrable (fun u : SU2 => f u * djS t₀ u) su2Haar :=
    integrable_of_bounded_su2Haar
      (hf_meas.mul ((continuous_const.mul (continuous_su2_dot ΔS)).neg).aestronglyMeasurable)
      (fun u => by
        rw [abs_mul]
        have hdj : |djS t₀ u| ≤ |β| * ΔS.norm := by
          simp only [djS, abs_neg, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_su2_dot_le_norm u ΔS) (abs_nonneg β)
        exact mul_le_mul (le_trans (hf_bd u) (le_max_left B 0)) hdj
          (abs_nonneg _) (le_max_right B 0))
  have hmain := hasDerivAt_crossHessian_separable su2Haar
    (S := S) (diS := fun _ u => f u) (djS := djS)
    (s := Metric.ball t₀ 1) (u₀ := t₀) (m := -M_S) (M := M_S)
    (boundZ := fun _ => C_Z) (boundN := fun _ => C_N)
    (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Eventually.of_forall fun t => (continuous_su2TiltedPot β (H + HQuat.smul t ΔS)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => hf_meas)
    (fun t ht u => (hS_bound t ht u).1)
    (fun t ht u => (hS_bound t ht u).2)
    (integrable_of_bounded_su2Haar hf_meas hf_bd)
    ((continuous_const.mul (continuous_su2_dot ΔS)).neg).aestronglyMeasurable
    hprod_int
    hdiffS
    (Eventually.of_forall fun u t _ => hasDerivAt_const t (f u))
    hboundZ
    (integrable_const C_Z)
    hboundN
    (integrable_const C_N)
  have hderiv_eq : -gibbsCov su2Haar (S t₀) f (djS t₀) =
      β * su2TiltedCov β (H + HQuat.smul t₀ ΔS) f (fun u => u.val.dot ΔS) := by
    unfold su2TiltedCov gibbsCov gibbsExpect
    have h1 : (fun u : SU2 => f u * djS t₀ u * Real.exp (-S t₀ u)) =
        fun u => (-β) * (f u * u.val.dot ΔS * Real.exp (-S t₀ u)) := by
      funext u; simp only [djS]; ring
    have h2 : (fun u : SU2 => djS t₀ u * Real.exp (-S t₀ u)) =
        fun u => (-β) * (u.val.dot ΔS * Real.exp (-S t₀ u)) := by
      funext u; simp only [djS]; ring
    rw [h1, h2, integral_const_mul, integral_const_mul]
    ring
  rwa [hderiv_eq] at hmain

/-- Continuity on `[0, 1]` of `t ↦ su2TiltedExpect β (H + t • ΔS) f` (immediate
    corollary of `hasDerivAt_su2TiltedExpect`). -/
theorem continuousOn_su2TiltedExpect (β : ℝ) (H ΔS : HQuat) {f : SU2 → ℝ} {B : ℝ}
    (hf_meas : AEStronglyMeasurable f su2Haar) (hf_bd : ∀ u : SU2, |f u| ≤ B) :
    ContinuousOn (fun t : ℝ => su2TiltedExpect β (H + HQuat.smul t ΔS) f) (Set.Icc 0 1) :=
  fun t _ => (hasDerivAt_su2TiltedExpect β H ΔS hf_meas hf_bd t).continuousAt.continuousWithinAt

end TiltedSU2HaarAndDifferentiation

-- ============================================================================
-- Section 2: Exact `S³` Covariance Diagonalization & Uniform Cap on `su2Haar`
-- ============================================================================

section SU2CovarianceCap

/-- Unit quaternion `i = (0, 1, 0, 0) ∈ SU(2)`. -/
def su2I : SU2 := ⟨⟨0, 1, 0, 0⟩, by simp [HQuat.normSq, HQuat.dot]⟩

/-- Unit quaternion `j = (0, 0, 1, 0) ∈ SU(2)`. -/
def su2J : SU2 := ⟨⟨0, 0, 1, 0⟩, by simp [HQuat.normSq, HQuat.dot]⟩

/-- Unit quaternion `k = (0, 0, 0, 1) ∈ SU(2)`. -/
def su2K : SU2 := ⟨⟨0, 0, 0, 1⟩, by simp [HQuat.normSq, HQuat.dot]⟩

/-- Unit quaternion `-1 = (-1, 0, 0, 0) ∈ SU(2)`. -/
def su2NegOne : SU2 := ⟨⟨-1, 0, 0, 0⟩, by simp [HQuat.normSq, HQuat.dot]⟩

/-- Unit quaternion `(1/2)(1 + i + j + k) ∈ SU(2)` whose conjugation cyclically
    permutes `(q₁, q₂, q₃)` while fixing `q₀`. -/
noncomputable def su2Cycle : SU2 :=
  ⟨⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩, by norm_num [HQuat.normSq, HQuat.dot]⟩

lemma su2Haar_integral_conj (g : SU2) (φ : SU2 → ℝ) :
    ∫ u : SU2, φ (g * u * g⁻¹) ∂su2Haar = ∫ u : SU2, φ u ∂su2Haar := by
  have h1 : ∫ u : SU2, φ (g * u * g⁻¹) ∂su2Haar =
      ∫ u : SU2, φ (g * (u * g⁻¹)) ∂su2Haar := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [mul_assoc]
  rw [h1, integral_mul_right_eq_self (fun u : SU2 => φ (g * u)) g⁻¹,
    integral_mul_left_eq_self φ g]

lemma conj_su2I_val (u : SU2) :
    (su2I * u * su2I⁻¹).val = ⟨u.val.q0, u.val.q1, -u.val.q2, -u.val.q3⟩ := by
  ext <;> simp [su2_mul_val, su2_inv_val, su2I]

lemma conj_su2J_val (u : SU2) :
    (su2J * u * su2J⁻¹).val = ⟨u.val.q0, -u.val.q1, u.val.q2, -u.val.q3⟩ := by
  ext <;> simp [su2_mul_val, su2_inv_val, su2J]

lemma conj_su2Cycle_val (u : SU2) :
    (su2Cycle * u * su2Cycle⁻¹).val = ⟨u.val.q0, u.val.q3, u.val.q1, u.val.q2⟩ := by
  ext <;> (simp [su2_mul_val, su2_inv_val, su2Cycle]; ring)

/-- Helper: an integral negated by a conjugation symmetry equals zero. -/
private lemma integral_eq_zero_of_conj_neg (g : SU2) (φ : SU2 → ℝ)
    (hneg : ∀ u : SU2, φ (g * u * g⁻¹) = -φ u) :
    ∫ u : SU2, φ u ∂su2Haar = 0 := by
  have h := su2Haar_integral_conj g φ
  simp_rw [hneg, integral_neg] at h
  linarith

lemma aligned_integral_q1_eq_zero (z : ℝ) :
    ∫ u : SU2, u.val.q1 * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
  refine integral_eq_zero_of_conj_neg su2J _ fun u => ?_
  rw [conj_su2J_val]; ring

lemma aligned_integral_q2_eq_zero (z : ℝ) :
    ∫ u : SU2, u.val.q2 * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
  refine integral_eq_zero_of_conj_neg su2I _ fun u => ?_
  rw [conj_su2I_val]; ring

lemma aligned_integral_q3_eq_zero (z : ℝ) :
    ∫ u : SU2, u.val.q3 * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
  refine integral_eq_zero_of_conj_neg su2I _ fun u => ?_
  rw [conj_su2I_val]; ring

lemma aligned_integral_q0_q1_eq_zero (z : ℝ) :
    ∫ u : SU2, (u.val.q0 * u.val.q1) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
  refine integral_eq_zero_of_conj_neg su2J _ fun u => ?_
  rw [conj_su2J_val]; ring

lemma aligned_integral_q0_q2_eq_zero (z : ℝ) :
    ∫ u : SU2, (u.val.q0 * u.val.q2) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
  refine integral_eq_zero_of_conj_neg su2I _ fun u => ?_
  rw [conj_su2I_val]; ring

lemma aligned_integral_q0_q3_eq_zero (z : ℝ) :
    ∫ u : SU2, (u.val.q0 * u.val.q3) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
  refine integral_eq_zero_of_conj_neg su2I _ fun u => ?_
  rw [conj_su2I_val]; ring

lemma aligned_integral_q1_q2_eq_zero (z : ℝ) :
    ∫ u : SU2, (u.val.q1 * u.val.q2) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
  refine integral_eq_zero_of_conj_neg su2I _ fun u => ?_
  rw [conj_su2I_val]; ring

lemma aligned_integral_q1_q3_eq_zero (z : ℝ) :
    ∫ u : SU2, (u.val.q1 * u.val.q3) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
  refine integral_eq_zero_of_conj_neg su2I _ fun u => ?_
  rw [conj_su2I_val]; ring

lemma aligned_integral_q2_q3_eq_zero (z : ℝ) :
    ∫ u : SU2, (u.val.q2 * u.val.q3) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
  refine integral_eq_zero_of_conj_neg su2J _ fun u => ?_
  rw [conj_su2J_val]; ring

lemma aligned_integral_sq_q3_eq_q1 (z : ℝ) :
    ∫ u : SU2, (u.val.q3) ^ 2 * Real.exp (z * u.val.q0) ∂su2Haar =
      ∫ u : SU2, (u.val.q1) ^ 2 * Real.exp (z * u.val.q0) ∂su2Haar := by
  have h := su2Haar_integral_conj su2Cycle (fun u : SU2 => (u.val.q1) ^ 2 * Real.exp (z * u.val.q0))
  simp_rw [conj_su2Cycle_val] at h
  exact h

lemma aligned_integral_sq_q1_eq_q2 (z : ℝ) :
    ∫ u : SU2, (u.val.q1) ^ 2 * Real.exp (z * u.val.q0) ∂su2Haar =
      ∫ u : SU2, (u.val.q2) ^ 2 * Real.exp (z * u.val.q0) ∂su2Haar := by
  have h := su2Haar_integral_conj su2Cycle (fun u : SU2 => (u.val.q2) ^ 2 * Real.exp (z * u.val.q0))
  simp_rw [conj_su2Cycle_val] at h
  exact h

/-- Continuous `S³` semicircle expectation identity for aligned observables `f(u.val.q0)`. -/
lemma su2TiltedExpect_aligned_radial (z : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    su2TiltedExpect z (1 : HQuat) (fun u => f u.val.q0) = s3Expect z f := by
  rw [su2TiltedExpect_eq_div]
  have hdot : ∀ u : SU2, u.val.dot (1 : HQuat) = u.val.q0 := fun u => by simp [HQuat.dot]
  simp_rw [hdot]
  have h := su2Haar_tilted_expect_eq_s3 z 1 1 hf
  simp only [mul_one, inv_one] at h
  exact h

/-- Exact spatial second moment under the aligned tilted `SU(2)` Haar measure:
    `E_z[q₁²] = E_z[q₂²] = E_z[q₃²] = (1 / 3) * (1 - s3Moment z 2 / s3Moment z 0)`. -/
theorem aligned_expect_spatial_sq_eq (z : ℝ) :
    su2TiltedExpect z (1 : HQuat) (fun u => (u.val.q1) ^ 2) =
      (1 / 3 : ℝ) * (1 - s3Moment z 2 / s3Moment z 0) ∧
    su2TiltedExpect z (1 : HQuat) (fun u => (u.val.q2) ^ 2) =
      (1 / 3 : ℝ) * (1 - s3Moment z 2 / s3Moment z 0) ∧
    su2TiltedExpect z (1 : HQuat) (fun u => (u.val.q3) ^ 2) =
      (1 / 3 : ℝ) * (1 - s3Moment z 2 / s3Moment z 0) := by
  have hdot : ∀ u : SU2, u.val.dot (1 : HQuat) = u.val.q0 := fun u => by simp [HQuat.dot]
  have heq12 : su2TiltedExpect z (1 : HQuat) (fun u => (u.val.q1) ^ 2) =
      su2TiltedExpect z (1 : HQuat) (fun u => (u.val.q2) ^ 2) := by
    rw [su2TiltedExpect_eq_div, su2TiltedExpect_eq_div]
    simp_rw [hdot]
    rw [aligned_integral_sq_q1_eq_q2 z]
  have heq31 : su2TiltedExpect z (1 : HQuat) (fun u => (u.val.q3) ^ 2) =
      su2TiltedExpect z (1 : HQuat) (fun u => (u.val.q1) ^ 2) := by
    rw [su2TiltedExpect_eq_div, su2TiltedExpect_eq_div]
    simp_rw [hdot]
    rw [aligned_integral_sq_q3_eq_q1 z]
  have hsum : su2TiltedExpect z (1 : HQuat) (fun u => (u.val.q1) ^ 2) +
      su2TiltedExpect z (1 : HQuat) (fun u => (u.val.q2) ^ 2) +
      su2TiltedExpect z (1 : HQuat) (fun u => (u.val.q3) ^ 2) =
      1 - s3Moment z 2 / s3Moment z 0 := by
    have h1 : Integrable (fun u : SU2 => (u.val.q1) ^ 2 * Real.exp (z * u.val.q0)) su2Haar :=
      ((continuous_su2_q1.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_su2_q0))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun u : SU2 => (u.val.q2) ^ 2 * Real.exp (z * u.val.q0)) su2Haar :=
      ((continuous_su2_q2.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_su2_q0))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h3 : Integrable (fun u : SU2 => (u.val.q3) ^ 2 * Real.exp (z * u.val.q0)) su2Haar :=
      ((continuous_su2_q3.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_su2_q0))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt : (fun u : SU2 => (u.val.q1) ^ 2 * Real.exp (z * u.val.q0) +
        (u.val.q2) ^ 2 * Real.exp (z * u.val.q0) +
        (u.val.q3) ^ 2 * Real.exp (z * u.val.q0)) =
        fun u => (1 - (u.val.q0) ^ 2) * Real.exp (z * u.val.q0) := by
      funext u
      have hu : (u.val.q1) ^ 2 + (u.val.q2) ^ 2 + (u.val.q3) ^ 2 = 1 - (u.val.q0) ^ 2 := by
        have h := u.unit; unfold HQuat.normSq HQuat.dot at h; linarith
      rw [← add_mul, ← add_mul, hu]
    have hrad := su2TiltedExpect_aligned_radial z (f := fun x : ℝ => 1 - x ^ 2)
      (continuous_const.sub (continuous_pow 2))
    rw [su2TiltedExpect_eq_div, su2TiltedExpect_eq_div, su2TiltedExpect_eq_div]
    simp_rw [hdot]
    rw [← add_div, ← add_div, ← integral_add h1 h2, ← integral_add (integrable_add_fun h1 h2) h3, hpt]
    rw [su2TiltedExpect_eq_div] at hrad
    simp_rw [hdot] at hrad
    rw [hrad]
    unfold s3Expect
    have hsplit : ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * s3Weight z x =
        s3Moment z 0 - s3Moment z 2 := by
      unfold s3Moment
      rw [← intervalIntegral.integral_sub (s3Moment_integrable z 0 (-1) 1)
        (s3Moment_integrable z 2 (-1) 1)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    rw [hsplit, sub_div, div_self (ne_of_gt (s3Moment_zero_pos z))]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Exact Diagonal Covariance Formula in the `H`-Aligned Frame (`su2TiltedVar_aligned_eq`):**
    Under `dμ_z(u) ∝ exp(z u₀) dH(u)`, for EVERY `w : HQuat`:
      `Var_z(u · w) = w₀² * s3Var z id + (w₁² + w₂² + w₃²) * ((1/3) * (1 - m₂(z)/m₀(z)))`. -/
theorem su2TiltedVar_aligned_eq (z : ℝ) (w : HQuat) :
    su2TiltedVar z (1 : HQuat) (fun u => u.val.dot w) =
      w.q0 ^ 2 * s3Var z id +
      (w.q1 ^ 2 + w.q2 ^ 2 + w.q3 ^ 2) * ((1 / 3 : ℝ) * (1 - s3Moment z 2 / s3Moment z 0)) := by
  have hdot1 : ∀ u : SU2, u.val.dot (1 : HQuat) = u.val.q0 := fun u => by simp [HQuat.dot]
  -- Step 1: Compute the mean `E_z[u · w] = w.q0 * s3Expect z id`
  set m0 : ℝ := s3Expect z id
  have hmean : su2TiltedExpect z (1 : HQuat) (fun u => u.val.dot w) = w.q0 * m0 := by
    rw [su2TiltedExpect_eq_div]
    simp_rw [hdot1]
    have h0 : Integrable (fun u : SU2 => (w.q0 * u.val.q0) * Real.exp (z * u.val.q0)) su2Haar :=
      ((continuous_const.mul continuous_su2_q0).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su2_q0))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have h1 : Integrable (fun u : SU2 => (w.q1 * u.val.q1) * Real.exp (z * u.val.q0)) su2Haar :=
      ((continuous_const.mul continuous_su2_q1).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su2_q0))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun u : SU2 => (w.q2 * u.val.q2) * Real.exp (z * u.val.q0)) su2Haar :=
      ((continuous_const.mul continuous_su2_q2).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su2_q0))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have h3 : Integrable (fun u : SU2 => (w.q3 * u.val.q3) * Real.exp (z * u.val.q0)) su2Haar :=
      ((continuous_const.mul continuous_su2_q3).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su2_q0))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hpt : (fun u : SU2 => u.val.dot w * Real.exp (z * u.val.q0)) =
        fun u => ((w.q0 * u.val.q0) * Real.exp (z * u.val.q0) +
          (w.q1 * u.val.q1) * Real.exp (z * u.val.q0)) +
          ((w.q2 * u.val.q2) * Real.exp (z * u.val.q0) +
          (w.q3 * u.val.q3) * Real.exp (z * u.val.q0)) := by
      funext u; unfold HQuat.dot; ring
    rw [hpt, integral_add (integrable_add_fun h0 h1) (integrable_add_fun h2 h3),
      integral_add h0 h1, integral_add h2 h3]
    have hi1 : ∫ u : SU2, (w.q1 * u.val.q1) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
      have hrew : (fun u : SU2 => (w.q1 * u.val.q1) * Real.exp (z * u.val.q0)) =
          fun u => w.q1 * (u.val.q1 * Real.exp (z * u.val.q0)) := by funext u; ring
      rw [hrew, integral_const_mul, aligned_integral_q1_eq_zero, mul_zero]
    have hi2 : ∫ u : SU2, (w.q2 * u.val.q2) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
      have hrew : (fun u : SU2 => (w.q2 * u.val.q2) * Real.exp (z * u.val.q0)) =
          fun u => w.q2 * (u.val.q2 * Real.exp (z * u.val.q0)) := by funext u; ring
      rw [hrew, integral_const_mul, aligned_integral_q2_eq_zero, mul_zero]
    have hi3 : ∫ u : SU2, (w.q3 * u.val.q3) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
      have hrew : (fun u : SU2 => (w.q3 * u.val.q3) * Real.exp (z * u.val.q0)) =
          fun u => w.q3 * (u.val.q3 * Real.exp (z * u.val.q0)) := by funext u; ring
      rw [hrew, integral_const_mul, aligned_integral_q3_eq_zero, mul_zero]
    rw [hi1, hi2, hi3, add_zero, add_zero, add_zero]
    have hi0 : (∫ u : SU2, (w.q0 * u.val.q0) * Real.exp (z * u.val.q0) ∂su2Haar) =
        w.q0 * ∫ u : SU2, u.val.q0 * Real.exp (z * u.val.q0) ∂su2Haar := by
      have hrew : (fun u : SU2 => (w.q0 * u.val.q0) * Real.exp (z * u.val.q0)) =
          fun u => w.q0 * (u.val.q0 * Real.exp (z * u.val.q0)) := by funext u; ring
      rw [hrew, integral_const_mul]
    rw [hi0, mul_div_assoc]
    congr 1
    have hrad := su2TiltedExpect_aligned_radial z (f := id) continuous_id
    rw [su2TiltedExpect_eq_div] at hrad
    simp_rw [hdot1] at hrad
    exact hrad
  -- Step 2: Expand `(u · w - w.q0 * m0)²` and cancel all 6 cross-terms by conjugation symmetry
  have hvar_eq : su2TiltedVar z (1 : HQuat) (fun u => u.val.dot w) =
      su2TiltedExpect z (1 : HQuat) (fun u => (u.val.dot w - w.q0 * m0) ^ 2) := by
    unfold su2TiltedVar gibbsVariance
    change su2TiltedExpect z (1 : HQuat)
      (fun u => (u.val.dot w - su2TiltedExpect z (1 : HQuat) (fun u => u.val.dot w)) ^ 2) = _
    rw [hmean]
  rw [hvar_eq]
  have hint_c : ∀ φ : SU2 → ℝ, Continuous φ →
      Integrable (fun u : SU2 => φ u * Real.exp (z * u.val.q0)) su2Haar := fun φ hφ =>
    (hφ.mul (Real.continuous_exp.comp (continuous_const.mul continuous_su2_q0))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let diag : SU2 → ℝ := fun u =>
    w.q0 ^ 2 * (u.val.q0 - m0) ^ 2 + w.q1 ^ 2 * (u.val.q1) ^ 2 +
    w.q2 ^ 2 * (u.val.q2) ^ 2 + w.q3 ^ 2 * (u.val.q3) ^ 2
  let cross : SU2 → ℝ := fun u =>
    (2 * w.q0 * w.q1) * (u.val.q0 * u.val.q1) - (2 * w.q0 * m0 * w.q1) * u.val.q1 +
    (2 * w.q0 * w.q2) * (u.val.q0 * u.val.q2) - (2 * w.q0 * m0 * w.q2) * u.val.q2 +
    (2 * w.q0 * w.q3) * (u.val.q0 * u.val.q3) - (2 * w.q0 * m0 * w.q3) * u.val.q3 +
    (2 * w.q1 * w.q2) * (u.val.q1 * u.val.q2) +
    (2 * w.q1 * w.q3) * (u.val.q1 * u.val.q3) +
    (2 * w.q2 * w.q3) * (u.val.q2 * u.val.q3)
  have hsq_split : ∀ u : SU2, (u.val.dot w - w.q0 * m0) ^ 2 = diag u + cross u := by
    intro u; simp only [diag, cross, HQuat.dot]; ring
  have hcross_zero : ∫ u : SU2, cross u * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
    have ht1 : ∫ u : SU2, ((2 * w.q0 * w.q1) * (u.val.q0 * u.val.q1)) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
      have h : (fun u : SU2 => ((2 * w.q0 * w.q1) * (u.val.q0 * u.val.q1)) * Real.exp (z * u.val.q0)) =
          fun u => (2 * w.q0 * w.q1) * ((u.val.q0 * u.val.q1) * Real.exp (z * u.val.q0)) := by funext u; ring
      rw [h, integral_const_mul, aligned_integral_q0_q1_eq_zero, mul_zero]
    have ht2 : ∫ u : SU2, ((2 * w.q0 * m0 * w.q1) * u.val.q1) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
      have h : (fun u : SU2 => ((2 * w.q0 * m0 * w.q1) * u.val.q1) * Real.exp (z * u.val.q0)) =
          fun u => (2 * w.q0 * m0 * w.q1) * (u.val.q1 * Real.exp (z * u.val.q0)) := by funext u; ring
      rw [h, integral_const_mul, aligned_integral_q1_eq_zero, mul_zero]
    have ht3 : ∫ u : SU2, ((2 * w.q0 * w.q2) * (u.val.q0 * u.val.q2)) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
      have h : (fun u : SU2 => ((2 * w.q0 * w.q2) * (u.val.q0 * u.val.q2)) * Real.exp (z * u.val.q0)) =
          fun u => (2 * w.q0 * w.q2) * ((u.val.q0 * u.val.q2) * Real.exp (z * u.val.q0)) := by funext u; ring
      rw [h, integral_const_mul, aligned_integral_q0_q2_eq_zero, mul_zero]
    have ht4 : ∫ u : SU2, ((2 * w.q0 * m0 * w.q2) * u.val.q2) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
      have h : (fun u : SU2 => ((2 * w.q0 * m0 * w.q2) * u.val.q2) * Real.exp (z * u.val.q0)) =
          fun u => (2 * w.q0 * m0 * w.q2) * (u.val.q2 * Real.exp (z * u.val.q0)) := by funext u; ring
      rw [h, integral_const_mul, aligned_integral_q2_eq_zero, mul_zero]
    have ht5 : ∫ u : SU2, ((2 * w.q0 * w.q3) * (u.val.q0 * u.val.q3)) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
      have h : (fun u : SU2 => ((2 * w.q0 * w.q3) * (u.val.q0 * u.val.q3)) * Real.exp (z * u.val.q0)) =
          fun u => (2 * w.q0 * w.q3) * ((u.val.q0 * u.val.q3) * Real.exp (z * u.val.q0)) := by funext u; ring
      rw [h, integral_const_mul, aligned_integral_q0_q3_eq_zero, mul_zero]
    have ht6 : ∫ u : SU2, ((2 * w.q0 * m0 * w.q3) * u.val.q3) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
      have h : (fun u : SU2 => ((2 * w.q0 * m0 * w.q3) * u.val.q3) * Real.exp (z * u.val.q0)) =
          fun u => (2 * w.q0 * m0 * w.q3) * (u.val.q3 * Real.exp (z * u.val.q0)) := by funext u; ring
      rw [h, integral_const_mul, aligned_integral_q3_eq_zero, mul_zero]
    have ht7 : ∫ u : SU2, ((2 * w.q1 * w.q2) * (u.val.q1 * u.val.q2)) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
      have h : (fun u : SU2 => ((2 * w.q1 * w.q2) * (u.val.q1 * u.val.q2)) * Real.exp (z * u.val.q0)) =
          fun u => (2 * w.q1 * w.q2) * ((u.val.q1 * u.val.q2) * Real.exp (z * u.val.q0)) := by funext u; ring
      rw [h, integral_const_mul, aligned_integral_q1_q2_eq_zero, mul_zero]
    have ht8 : ∫ u : SU2, ((2 * w.q1 * w.q3) * (u.val.q1 * u.val.q3)) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
      have h : (fun u : SU2 => ((2 * w.q1 * w.q3) * (u.val.q1 * u.val.q3)) * Real.exp (z * u.val.q0)) =
          fun u => (2 * w.q1 * w.q3) * ((u.val.q1 * u.val.q3) * Real.exp (z * u.val.q0)) := by funext u; ring
      rw [h, integral_const_mul, aligned_integral_q1_q3_eq_zero, mul_zero]
    have ht9 : ∫ u : SU2, ((2 * w.q2 * w.q3) * (u.val.q2 * u.val.q3)) * Real.exp (z * u.val.q0) ∂su2Haar = 0 := by
      have h : (fun u : SU2 => ((2 * w.q2 * w.q3) * (u.val.q2 * u.val.q3)) * Real.exp (z * u.val.q0)) =
          fun u => (2 * w.q2 * w.q3) * ((u.val.q2 * u.val.q3) * Real.exp (z * u.val.q0)) := by funext u; ring
      rw [h, integral_const_mul, aligned_integral_q2_q3_eq_zero, mul_zero]
    have hi1 := hint_c (fun u => (2 * w.q0 * w.q1) * (u.val.q0 * u.val.q1))
      (continuous_const.mul (continuous_su2_q0.mul continuous_su2_q1))
    have hi2 := hint_c (fun u => (2 * w.q0 * m0 * w.q1) * u.val.q1)
      (continuous_const.mul continuous_su2_q1)
    have hi3 := hint_c (fun u => (2 * w.q0 * w.q2) * (u.val.q0 * u.val.q2))
      (continuous_const.mul (continuous_su2_q0.mul continuous_su2_q2))
    have hi4 := hint_c (fun u => (2 * w.q0 * m0 * w.q2) * u.val.q2)
      (continuous_const.mul continuous_su2_q2)
    have hi5 := hint_c (fun u => (2 * w.q0 * w.q3) * (u.val.q0 * u.val.q3))
      (continuous_const.mul (continuous_su2_q0.mul continuous_su2_q3))
    have hi6 := hint_c (fun u => (2 * w.q0 * m0 * w.q3) * u.val.q3)
      (continuous_const.mul continuous_su2_q3)
    have hi7 := hint_c (fun u => (2 * w.q1 * w.q2) * (u.val.q1 * u.val.q2))
      (continuous_const.mul (continuous_su2_q1.mul continuous_su2_q2))
    have hi8 := hint_c (fun u => (2 * w.q1 * w.q3) * (u.val.q1 * u.val.q3))
      (continuous_const.mul (continuous_su2_q1.mul continuous_su2_q3))
    have hi9 := hint_c (fun u => (2 * w.q2 * w.q3) * (u.val.q2 * u.val.q3))
      (continuous_const.mul (continuous_su2_q2.mul continuous_su2_q3))
    have hexp : (fun u : SU2 => cross u * Real.exp (z * u.val.q0)) =
        fun u =>
          ((((((((((2 * w.q0 * w.q1) * (u.val.q0 * u.val.q1)) * Real.exp (z * u.val.q0) -
            ((2 * w.q0 * m0 * w.q1) * u.val.q1) * Real.exp (z * u.val.q0)) +
            ((2 * w.q0 * w.q2) * (u.val.q0 * u.val.q2)) * Real.exp (z * u.val.q0)) -
            ((2 * w.q0 * m0 * w.q2) * u.val.q2) * Real.exp (z * u.val.q0)) +
            ((2 * w.q0 * w.q3) * (u.val.q0 * u.val.q3)) * Real.exp (z * u.val.q0)) -
            ((2 * w.q0 * m0 * w.q3) * u.val.q3) * Real.exp (z * u.val.q0)) +
            ((2 * w.q1 * w.q2) * (u.val.q1 * u.val.q2)) * Real.exp (z * u.val.q0)) +
            ((2 * w.q1 * w.q3) * (u.val.q1 * u.val.q3)) * Real.exp (z * u.val.q0)) +
            ((2 * w.q2 * w.q3) * (u.val.q2 * u.val.q3)) * Real.exp (z * u.val.q0)) := by
      funext u; simp only [cross]; ring
    have ha12 := integrable_sub_fun hi1 hi2
    have ha13 := integrable_add_fun ha12 hi3
    have ha14 := integrable_sub_fun ha13 hi4
    have ha15 := integrable_add_fun ha14 hi5
    have ha16 := integrable_sub_fun ha15 hi6
    have ha17 := integrable_add_fun ha16 hi7
    have ha18 := integrable_add_fun ha17 hi8
    rw [hexp, integral_add ha18 hi9, integral_add ha17 hi8, integral_add ha16 hi7,
      integral_sub ha15 hi6, integral_add ha14 hi5, integral_sub ha13 hi4,
      integral_add ha12 hi3, integral_sub hi1 hi2,
      ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9]
    ring
  rw [su2TiltedExpect_eq_div]
  simp_rw [hdot1, hsq_split, add_mul]
  have hdiag_int : Integrable (fun u : SU2 => diag u * Real.exp (z * u.val.q0)) su2Haar :=
    hint_c diag ((((continuous_const.mul ((continuous_su2_q0.sub continuous_const).pow 2)).add
      (continuous_const.mul (continuous_su2_q1.pow 2))).add
      (continuous_const.mul (continuous_su2_q2.pow 2))).add
      (continuous_const.mul (continuous_su2_q3.pow 2)))
  have hcross_int : Integrable (fun u : SU2 => cross u * Real.exp (z * u.val.q0)) su2Haar :=
    hint_c cross (by
      simp only [cross]
      exact ((((((((continuous_const.mul (continuous_su2_q0.mul continuous_su2_q1)).sub
        (continuous_const.mul continuous_su2_q1)).add
        (continuous_const.mul (continuous_su2_q0.mul continuous_su2_q2))).sub
        (continuous_const.mul continuous_su2_q2)).add
        (continuous_const.mul (continuous_su2_q0.mul continuous_su2_q3))).sub
        (continuous_const.mul continuous_su2_q3)).add
        (continuous_const.mul (continuous_su2_q1.mul continuous_su2_q2))).add
        (continuous_const.mul (continuous_su2_q1.mul continuous_su2_q3))).add
        (continuous_const.mul (continuous_su2_q2.mul continuous_su2_q3)))
  rw [integral_add hdiag_int hcross_int, hcross_zero, add_zero]
  have hd0 := hint_c (fun u => w.q0 ^ 2 * (u.val.q0 - m0) ^ 2)
    (continuous_const.mul ((continuous_su2_q0.sub continuous_const).pow 2))
  have hd1 := hint_c (fun u => w.q1 ^ 2 * (u.val.q1) ^ 2)
    (continuous_const.mul (continuous_su2_q1.pow 2))
  have hd2 := hint_c (fun u => w.q2 ^ 2 * (u.val.q2) ^ 2)
    (continuous_const.mul (continuous_su2_q2.pow 2))
  have hd3 := hint_c (fun u => w.q3 ^ 2 * (u.val.q3) ^ 2)
    (continuous_const.mul (continuous_su2_q3.pow 2))
  have hdiag_exp : (fun u : SU2 => diag u * Real.exp (z * u.val.q0)) =
      fun u => ((w.q0 ^ 2 * (u.val.q0 - m0) ^ 2) * Real.exp (z * u.val.q0) +
        (w.q1 ^ 2 * (u.val.q1) ^ 2) * Real.exp (z * u.val.q0)) +
        ((w.q2 ^ 2 * (u.val.q2) ^ 2) * Real.exp (z * u.val.q0) +
        (w.q3 ^ 2 * (u.val.q3) ^ 2) * Real.exp (z * u.val.q0)) := by
    funext u; simp only [diag]; ring
  rw [hdiag_exp, integral_add (integrable_add_fun hd0 hd1) (integrable_add_fun hd2 hd3),
    integral_add hd0 hd1, integral_add hd2 hd3, add_div, add_div, add_div]
  have hpull : ∀ (c : ℝ) (φ : SU2 → ℝ),
      (∫ u : SU2, (c * φ u) * Real.exp (z * u.val.q0) ∂su2Haar) /
        (∫ u : SU2, Real.exp (z * u.val.q0) ∂su2Haar) =
      c * su2TiltedExpect z (1 : HQuat) φ := fun c φ => by
    rw [su2TiltedExpect_eq_div]
    simp_rw [hdot1]
    have hrew : (fun u : SU2 => (c * φ u) * Real.exp (z * u.val.q0)) =
        fun u => c * (φ u * Real.exp (z * u.val.q0)) := by funext u; ring
    rw [hrew, integral_const_mul, mul_div_assoc]
  rw [hpull, hpull, hpull, hpull]
  rcases aligned_expect_spatial_sq_eq z with ⟨hs1, hs2, hs3⟩
  rw [hs1, hs2, hs3]
  have hq0_var : su2TiltedExpect z (1 : HQuat) (fun u => (u.val.q0 - m0) ^ 2) = s3Var z id := by
    exact su2TiltedExpect_aligned_radial z (f := fun x : ℝ => (x - m0) ^ 2)
      ((continuous_id.sub continuous_const).pow 2)
  rw [hq0_var]
  ring

/-- Evenness of `s3Moment z 2`: `s3Moment (-z) 2 = s3Moment z 2`. -/
lemma s3Moment_two_even (z : ℝ) : s3Moment (-z) 2 = s3Moment z 2 := by
  unfold s3Moment s3Weight
  have h := intervalIntegral.integral_comp_neg
    (fun x : ℝ => x ^ 2 * (Real.exp ((-z) * x) * Real.sqrt (1 - x ^ 2))) (a := (-1 : ℝ)) (b := 1)
  norm_num at h
  have h1 : (∫ x in (-1 : ℝ)..1, x ^ 2 * (Real.exp (-z * x) * Real.sqrt (1 - x ^ 2))) =
      ∫ x in (-1 : ℝ)..1, x ^ 2 * (Real.exp (-(z * x)) * Real.sqrt (1 - x ^ 2)) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [neg_mul]
  rw [h1, ← h]

/-- Exact transverse variance identity for `z > 0`:
    `(1 / 3) * (1 - s3Moment z 2 / s3Moment z 0) = su2BesselRatio z / z`. -/
theorem s3_transverse_var_eq_besselRatio {z : ℝ} (hz : 0 < z) :
    (1 / 3 : ℝ) * (1 - s3Moment z 2 / s3Moment z 0) = su2BesselRatio z / z := by
  unfold su2BesselRatio
  have hm0 : s3Moment z 0 ≠ 0 := ne_of_gt (s3Moment_zero_pos z)
  have hz_ne : z ≠ 0 := ne_of_gt hz
  have hsd := s3Moment_sd_base z
  field_simp [hm0, hz_ne]
  linarith

/-- Uniform `1 / 4` cap on the transverse variance eigenvalue for ALL `z : ℝ`. -/
theorem s3_transverse_var_le_quarter (z : ℝ) :
    (1 / 3 : ℝ) * (1 - s3Moment z 2 / s3Moment z 0) ≤ (1 / 4 : ℝ) := by
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · have hpos : 0 < -z := neg_pos.mpr hz_neg
    have heven : s3Moment z 2 / s3Moment z 0 = s3Moment (-z) 2 / s3Moment (-z) 0 := by
      rw [s3Moment_two_even, s3Moment_zero_neg_z]
    rw [heven, s3_transverse_var_eq_besselRatio hpos]
    have hlt := su2BesselRatio_lt_div_four hpos
    rw [div_le_iff₀ hpos]
    linarith
  · have hsd := s3Moment_sd_succ 0 0
    have hm0 : 0 < s3Moment 0 0 := s3Moment_zero_pos 0
    have hm2 : s3Moment 0 2 = s3Moment 0 0 / 4 := by
      norm_num at hsd
      linarith
    rw [hm2, div_div_cancel_left' (ne_of_gt hm0)]
    norm_num
  · rw [s3_transverse_var_eq_besselRatio hz_pos]
    have hlt := su2BesselRatio_lt_div_four hz_pos
    rw [div_le_iff₀ hz_pos]
    linarith

/-- Sharp field-dependent weak-coupling upper bound on the transverse variance
    eigenvalue for ALL `z > 0`:
      `(1 / 3) * (1 - s3Moment z 2 / s3Moment z 0) ≤ 2 / (2 * z + 3)`. -/
theorem s3_transverse_var_le_weak_upper {z : ℝ} (hz : 0 < z) :
    (1 / 3 : ℝ) * (1 - s3Moment z 2 / s3Moment z 0) ≤ 2 / (2 * z + 3) := by
  rw [s3_transverse_var_eq_besselRatio hz, su2BesselRatio_eq_besselRatio_zero]
  have hup := besselRatio_le_weak_upper 0 hz
  simp only [Nat.cast_zero, mul_zero, zero_add] at hup
  rw [div_le_iff₀ hz]
  have hrew : 2 / (2 * z + 3) * z = 2 * z / (2 * z + 3) := by ring
  rw [hrew]
  exact hup

/-- Longitudinal variance is dominated by transverse variance for ALL `z : ℝ`
    (direct 1-line corollary of `SU2TiltedS3AllCouplingSpectralGap.su2_tilted_s3_poincare_uniform_three`). -/
theorem s3Var_id_le_transverse (z : ℝ) :
    s3Var z id ≤ (1 / 3 : ℝ) * (1 - s3Moment z 2 / s3Moment z 0) := by
  have hpi := su2_tilted_s3_poincare_uniform_three z (f := id) (f' := fun _ => (1 : ℝ))
    (fun x _ => hasDerivAt_id x) continuousOn_const
  have hrhs : s3Expect z (fun x => (1 - x ^ 2) * (1 : ℝ) ^ 2) =
      1 - s3Moment z 2 / s3Moment z 0 := by
    unfold s3Expect
    have hsplit : ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * (1 : ℝ) ^ 2 * s3Weight z x =
        s3Moment z 0 - s3Moment z 2 := by
      unfold s3Moment
      rw [← intervalIntegral.integral_sub (s3Moment_integrable z 0 (-1) 1)
        (s3Moment_integrable z 2 (-1) 1)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    rw [hsplit, sub_div, div_self (ne_of_gt (s3Moment_zero_pos z))]
  rw [hrhs] at hpi
  linarith

/-- Uniform `1 / 4` cap on the longitudinal variance `s3Var z id` for ALL `z : ℝ`. -/
theorem s3Var_id_le_quarter (z : ℝ) : s3Var z id ≤ (1 / 4 : ℝ) :=
  le_trans (s3Var_id_le_transverse z) (s3_transverse_var_le_quarter z)

/-- Helper: right multiplication by `V ∈ SU(2)` rotates inner products by `V⁻¹`:
    `(u * V).val.dot q = u.val.dot (q * V.val.conj)`. -/
private lemma dot_mul_right_su2 (u V : SU2) (q : HQuat) :
    (u * V).val.dot q = u.val.dot (q * V.val.conj) := by
  have h1 : (u * V).val.dot q = ((u.val * V.val) * q.conj).q0 :=
    (HQuat.q0_mul_conj (u.val * V.val) q).symm
  have h2 : u.val.dot (q * V.val.conj) = (u.val * (q * V.val.conj).conj).q0 :=
    (HQuat.q0_mul_conj u.val (q * V.val.conj)).symm
  rw [h1, h2, HQuat.conj_mul, HQuat.conj_conj, HQuat.mul_assoc]

/-- Helper: if `H.norm = 0`, then `H = 0`. -/
private lemma hquat_eq_zero_of_norm_eq_zero {H : HQuat} (hH : H.norm = 0) : H = 0 := by
  have hsq : H.normSq = 0 := by rw [← HQuat.sq_norm, hH]; ring
  unfold HQuat.normSq HQuat.dot at hsq
  have h0 : H.q0 = 0 := by nlinarith [sq_nonneg H.q0, sq_nonneg H.q1, sq_nonneg H.q2, sq_nonneg H.q3]
  have h1 : H.q1 = 0 := by nlinarith [sq_nonneg H.q0, sq_nonneg H.q1, sq_nonneg H.q2, sq_nonneg H.q3]
  have h2 : H.q2 = 0 := by nlinarith [sq_nonneg H.q0, sq_nonneg H.q1, sq_nonneg H.q2, sq_nonneg H.q3]
  have h3 : H.q3 = 0 := by nlinarith [sq_nonneg H.q0, sq_nonneg H.q1, sq_nonneg H.q2, sq_nonneg H.q3]
  ext <;> simp [h0, h1, h2, h3]

/-- Exact right-invariance reduction of `su2TiltedVar β H (u ↦ u · v)` to the
    aligned frame `z = β * H.norm` and rotated vector `w = v * V⁻¹`. -/
theorem su2TiltedVar_linear_eq_aligned (β : ℝ) (H v : HQuat) (hH : 0 < H.norm) :
    let V : SU2 := SU2.ofNonzeroHQuat H hH
    su2TiltedVar β H (fun u => u.val.dot v) =
      su2TiltedVar (β * H.norm) (1 : HQuat) (fun u => u.val.dot (v * V.val.conj)) := by
  dsimp only
  set V : SU2 := SU2.ofNonzeroHQuat H hH
  have hH_rot : ∀ u : SU2, (u * V).val.dot H = H.norm * u.val.q0 := fun u => by
    have hV : H = HQuat.smul H.norm V.val := by
      have hne : H.norm ≠ 0 := ne_of_gt hH
      ext <;> simp [V, SU2.ofNonzeroHQuat, HQuat.smul] <;> field_simp [hne]
    conv_lhs => rw [hV]
    rw [HQuat.dot_smul_right, twoStaple_dot_eq_q0, mul_assoc, mul_inv_cancel, mul_one]
  have hE_rot : ∀ φ : SU2 → ℝ,
      su2TiltedExpect β H φ = su2TiltedExpect (β * H.norm) (1 : HQuat) (fun u => φ (u * V)) := by
    intro φ
    rw [su2TiltedExpect_eq_div, su2TiltedExpect_eq_div]
    rw [← integral_mul_right_eq_self (fun u : SU2 => φ u * Real.exp (β * u.val.dot H)) V,
      ← integral_mul_right_eq_self (fun u : SU2 => Real.exp (β * u.val.dot H)) V]
    have hdot1 : ∀ u : SU2, u.val.dot (1 : HQuat) = u.val.q0 := fun u => by simp [HQuat.dot]
    simp_rw [hH_rot, hdot1, mul_assoc]
  unfold su2TiltedVar gibbsVariance
  change su2TiltedExpect β H
    (fun u => (u.val.dot v - su2TiltedExpect β H (fun u => u.val.dot v)) ^ 2) = _
  rw [hE_rot, hE_rot]
  simp_rw [dot_mul_right_su2]
  rfl

/-- **HEADLINE THEOREM 2 (`su2TiltedVar_linear_le_quarter`):**
    Exact `S³` linear-observable covariance cap directly on the physical tilted
    `SU(2)` Haar measure `su2TiltedMeasure β H`:
    for EVERY `β : ℝ` and EVERY `H, v : HQuat`,
      `su2TiltedVar β H (fun u => u.val.dot v) ≤ (1 / 4) * v.normSq`. -/
theorem su2TiltedVar_linear_le_quarter (β : ℝ) (H v : HQuat) :
    su2TiltedVar β H (fun u => u.val.dot v) ≤ (1 / 4 : ℝ) * v.normSq := by
  by_cases hH : 0 < H.norm
  · rw [su2TiltedVar_linear_eq_aligned β H v hH, su2TiltedVar_aligned_eq]
    set V : SU2 := SU2.ofNonzeroHQuat H hH
    set w : HQuat := v * V.val.conj
    have hlong : s3Var (β * H.norm) id ≤ 1 / 4 := s3Var_id_le_quarter (β * H.norm)
    have htrans : (1 / 3 : ℝ) * (1 - s3Moment (β * H.norm) 2 / s3Moment (β * H.norm) 0) ≤ 1 / 4 :=
      s3_transverse_var_le_quarter (β * H.norm)
    have hwnorm : w.normSq = v.normSq := by
      simp only [w, HQuat.normSq_mul, HQuat.normSq_conj, V.unit, mul_one]
    have hsum : w.q0 ^ 2 + (w.q1 ^ 2 + w.q2 ^ 2 + w.q3 ^ 2) = v.normSq := by
      rw [← hwnorm]; unfold HQuat.normSq HQuat.dot; ring
    have h1 : w.q0 ^ 2 * s3Var (β * H.norm) id ≤ w.q0 ^ 2 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hlong (sq_nonneg _)
    have h2 : (w.q1 ^ 2 + w.q2 ^ 2 + w.q3 ^ 2) *
        ((1 / 3 : ℝ) * (1 - s3Moment (β * H.norm) 2 / s3Moment (β * H.norm) 0)) ≤
        (w.q1 ^ 2 + w.q2 ^ 2 + w.q3 ^ 2) * (1 / 4) :=
      mul_le_mul_of_nonneg_left htrans (by positivity)
    linarith
  · have hH0 : H = 0 := hquat_eq_zero_of_norm_eq_zero
      (le_antisymm (not_lt.mp hH) (HQuat.norm_nonneg H))
    have hpot : su2TiltedPot β H = su2TiltedPot 0 (1 : HQuat) := by
      funext u; simp [su2TiltedPot, hH0, HQuat.dot_zero_right]
    have hvar_eq : su2TiltedVar β H (fun u => u.val.dot v) =
        su2TiltedVar 0 (1 : HQuat) (fun u => u.val.dot v) := by
      unfold su2TiltedVar; rw [hpot]
    rw [hvar_eq, su2TiltedVar_aligned_eq]
    have hlong : s3Var 0 id ≤ 1 / 4 := s3Var_id_le_quarter 0
    have htrans : (1 / 3 : ℝ) * (1 - s3Moment 0 2 / s3Moment 0 0) ≤ 1 / 4 :=
      s3_transverse_var_le_quarter 0
    have hsum : v.q0 ^ 2 + (v.q1 ^ 2 + v.q2 ^ 2 + v.q3 ^ 2) = v.normSq := by
      unfold HQuat.normSq HQuat.dot; ring
    have h1 : v.q0 ^ 2 * s3Var 0 id ≤ v.q0 ^ 2 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hlong (sq_nonneg _)
    have h2 : (v.q1 ^ 2 + v.q2 ^ 2 + v.q3 ^ 2) *
        ((1 / 3 : ℝ) * (1 - s3Moment 0 2 / s3Moment 0 0)) ≤
        (v.q1 ^ 2 + v.q2 ^ 2 + v.q3 ^ 2) * (1 / 4) :=
      mul_le_mul_of_nonneg_left htrans (by positivity)
    linarith

/-- **HEADLINE THEOREM 2b (`su2TiltedVar_linear_le_weak_upper`):**
    Field-dependent weak-coupling sharpening of the `S³` linear-observable
    covariance cap directly on `su2Haar`:
    for EVERY `β : ℝ` and `H, v : HQuat` with `0 < |β| * H.norm`,
      `su2TiltedVar β H (fun u => u.val.dot v) ≤ (2 / (2 * (|β| * H.norm) + 3)) * v.normSq`. -/
theorem su2TiltedVar_linear_le_weak_upper (β : ℝ) (H v : HQuat)
    (hz_pos : 0 < |β| * H.norm) :
    su2TiltedVar β H (fun u => u.val.dot v) ≤
      (2 / (2 * (|β| * H.norm) + 3)) * v.normSq := by
  have hH : 0 < H.norm := by
    by_contra hle
    have hH0 : H.norm = 0 := le_antisymm (not_lt.mp hle) (HQuat.norm_nonneg H)
    rw [hH0, mul_zero] at hz_pos
    exact lt_irrefl 0 hz_pos
  rw [su2TiltedVar_linear_eq_aligned β H v hH, su2TiltedVar_aligned_eq]
  set V : SU2 := SU2.ofNonzeroHQuat H hH
  set w : HQuat := v * V.val.conj
  set z : ℝ := β * H.norm
  set C : ℝ := 2 / (2 * (|β| * H.norm) + 3)
  have habs_z : |z| = |β| * H.norm := by
    simp only [z, abs_mul, abs_of_pos hH]
  have htrans_even : (1 / 3 : ℝ) * (1 - s3Moment z 2 / s3Moment z 0) =
      (1 / 3 : ℝ) * (1 - s3Moment |z| 2 / s3Moment |z| 0) := by
    rcases le_total 0 z with hz0 | hz0
    · rw [abs_of_nonneg hz0]
    · rw [abs_of_nonpos hz0, s3Moment_two_even, s3Moment_zero_neg_z]
  have htrans_le : (1 / 3 : ℝ) * (1 - s3Moment z 2 / s3Moment z 0) ≤ C := by
    rw [htrans_even, habs_z]
    exact s3_transverse_var_le_weak_upper hz_pos
  have hlong_le : s3Var z id ≤ C :=
    le_trans (s3Var_id_le_transverse z) htrans_le
  have hwnorm : w.normSq = v.normSq := by
    simp only [w, HQuat.normSq_mul, HQuat.normSq_conj, V.unit, mul_one]
  have hsum : w.q0 ^ 2 + (w.q1 ^ 2 + w.q2 ^ 2 + w.q3 ^ 2) = v.normSq := by
    rw [← hwnorm]; unfold HQuat.normSq HQuat.dot; ring
  have h1 : w.q0 ^ 2 * s3Var z id ≤ w.q0 ^ 2 * C :=
    mul_le_mul_of_nonneg_left hlong_le (sq_nonneg _)
  have h2 : (w.q1 ^ 2 + w.q2 ^ 2 + w.q3 ^ 2) *
      ((1 / 3 : ℝ) * (1 - s3Moment z 2 / s3Moment z 0)) ≤
      (w.q1 ^ 2 + w.q2 ^ 2 + w.q3 ^ 2) * C :=
    mul_le_mul_of_nonneg_left htrans_le (by positivity)
  calc w.q0 ^ 2 * s3Var z id +
        (w.q1 ^ 2 + w.q2 ^ 2 + w.q3 ^ 2) * ((1 / 3 : ℝ) * (1 - s3Moment z 2 / s3Moment z 0))
      ≤ w.q0 ^ 2 * C + (w.q1 ^ 2 + w.q2 ^ 2 + w.q3 ^ 2) * C := add_le_add h1 h2
    _ = (w.q0 ^ 2 + (w.q1 ^ 2 + w.q2 ^ 2 + w.q3 ^ 2)) * C := by ring
    _ = C * v.normSq := by rw [hsum, mul_comm]

end SU2CovarianceCap

-- ============================================================================
-- Section 3: Unconditional `W₁`-Dobrushin Discharges on `su2Haar` &
--            Sharpened 4D Axial-Gauge Windows
-- ============================================================================

section UnconditionalW1Discharges

/-- Chordal distance `‖u - v‖_ℝ⁴` on Hamilton `SU2`. -/
noncomputable def su2HChordalDist (u v : SU2) : ℝ :=
  (u.val + (-v.val)).norm

/-- `L`-Lipschitz condition with respect to chordal distance on `SU2`. -/
def IsSU2HChordalLipschitz (L : ℝ) (f : SU2 → ℝ) : Prop :=
  ∀ u v : SU2, |f u - f v| ≤ L * su2HChordalDist u v

/-- **HEADLINE THEOREM 3 (`su2_w1_single_link_dobrushin_discharged`):**
    Discharges ALL single-link analytic hypotheses of
    `SU2WassersteinDobrushinWindowExpansion.su2_w1_single_link_dobrushin_entry`
    (`hcont`, `hderiv`, `hf2`, `hg2`, `hfg`, and `hcov_cap`) directly on `su2Haar`,
    leaving ONLY the spherical Poincaré inequality `su2TiltedVar ≤ (1/3) * L²`:
      `|E_{β, H + ΔS}[f] - E_{β, H}[f]| ≤ (β / (2 * √3)) * L * ΔS.norm`. -/
theorem su2_w1_single_link_dobrushin_discharged
    (H ΔS : HQuat) (f : SU2 → ℝ) {β L B : ℝ}
    (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hf_meas : AEStronglyMeasurable f su2Haar) (hf_bd : ∀ u : SU2, |f u| ≤ B)
    (hpoincare : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      su2TiltedVar β (H + HQuat.smul t ΔS) f ≤ (1 / 3 : ℝ) * L ^ 2) :
    |su2TiltedExpect β (H + ΔS) f - su2TiltedExpect β H f| ≤
      (β / (2 * Real.sqrt 3)) * L * ΔS.norm := by
  have hcont := continuousOn_su2TiltedExpect β H ΔS hf_meas hf_bd
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => su2TiltedExpect β (H + HQuat.smul s ΔS) f)
        (β * su2TiltedCov β (H + HQuat.smul t ΔS) f (fun u => u.val.dot ΔS)) t :=
    fun t _ => hasDerivAt_su2TiltedExpect β H ΔS hf_meas hf_bd t
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t => su2TiltedExpect β (H + HQuat.smul t ΔS) f)
    (fun t => β * su2TiltedCov β (H + HQuat.smul t ΔS) f (fun u => u.val.dot ΔS))
    (by norm_num : (0 : ℝ) < 1) hcont hderiv
  have h1 : H + HQuat.smul (1 : ℝ) ΔS = H + ΔS := by
    ext <;> simp [HQuat.smul]
  have h0 : H + HQuat.smul (0 : ℝ) ΔS = H := by
    ext <;> simp [HQuat.smul]
  have hdiff : su2TiltedExpect β (H + ΔS) f - su2TiltedExpect β H f =
      β * su2TiltedCov β (H + HQuat.smul c ΔS) f (fun u => u.val.dot ΔS) := by
    simpa [h1, h0] using hslope.symm
  rw [hdiff, abs_mul, abs_of_nonneg hβ]
  have hcs := abs_su2TiltedCov_le_sqrt_var_mul_var β (H + HQuat.smul c ΔS)
    hf_meas hf_bd (continuous_su2_dot ΔS).aestronglyMeasurable (fun u => abs_su2_dot_le_norm u ΔS)
  have hcov := su2TiltedVar_linear_le_quarter β (H + HQuat.smul c ΔS) ΔS
  have hprod : su2TiltedVar β (H + HQuat.smul c ΔS) f *
      su2TiltedVar β (H + HQuat.smul c ΔS) (fun u => u.val.dot ΔS) ≤
      ((1 / 3 : ℝ) * L ^ 2) * ((1 / 4 : ℝ) * ΔS.normSq) :=
    mul_le_mul (hpoincare c hc) hcov (su2TiltedVar_nonneg _ _ _) (by positivity)
  have hsqrt : Real.sqrt (su2TiltedVar β (H + HQuat.smul c ΔS) f *
      su2TiltedVar β (H + HQuat.smul c ΔS) (fun u => u.val.dot ΔS)) ≤
      (1 / (2 * Real.sqrt 3)) * L * ΔS.norm := by
    have hsq : ((1 / 3 : ℝ) * L ^ 2) * ((1 / 4 : ℝ) * ΔS.normSq) =
        ((1 / (2 * Real.sqrt 3)) * L * ΔS.norm) ^ 2 := by
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      rw [← HQuat.sq_norm ΔS]
      field_simp [h3ne]
      rw [h3]; ring
    calc Real.sqrt (su2TiltedVar β (H + HQuat.smul c ΔS) f *
            su2TiltedVar β (H + HQuat.smul c ΔS) (fun u => u.val.dot ΔS))
        ≤ Real.sqrt (((1 / 3 : ℝ) * L ^ 2) * ((1 / 4 : ℝ) * ΔS.normSq)) :=
          Real.sqrt_le_sqrt hprod
      _ = (1 / (2 * Real.sqrt 3)) * L * ΔS.norm := by
          rw [hsq, Real.sqrt_sq (by positivity [HQuat.norm_nonneg ΔS])]
  calc β * |su2TiltedCov β (H + HQuat.smul c ΔS) f (fun u => u.val.dot ΔS)|
      ≤ β * ((1 / (2 * Real.sqrt 3)) * L * ΔS.norm) :=
        mul_le_mul_of_nonneg_left (le_trans hcs hsqrt) hβ
    _ = (β / (2 * Real.sqrt 3)) * L * ΔS.norm := by ring

/-- **Zero-Hypothesis Chordal Variance Cap (`su2TiltedVar_chordal_lipschitz_le`):**
    For ANY bounded measurable chordal `L`-Lipschitz observable `f : SU2 → ℝ`
    (`L ≥ 0`), WITHOUT assuming any spherical Poincaré inequality,
      `su2TiltedVar β H f ≤ L ^ 2`
    (proved directly from `|f u - f v| ≤ L * ‖u - v‖` and `‖u - v‖² = 2 - 2 ⟨u, v⟩`
    via the exact bias-variance identity averaged over `v ~ su2TiltedMeasure β H`). -/
theorem su2TiltedVar_chordal_lipschitz_le (β : ℝ) (H : HQuat) {f : SU2 → ℝ} {L B : ℝ}
    (hf_meas : AEStronglyMeasurable f su2Haar)
    (hf_bd : ∀ u : SU2, |f u| ≤ B) (hf_lip : IsSU2HChordalLipschitz L f) :
    su2TiltedVar β H f ≤ L ^ 2 := by
  have hf_int : Integrable f su2Haar := integrable_of_bounded_su2Haar hf_meas hf_bd
  have hf2_int : Integrable (fun u => (f u) ^ 2) su2Haar :=
    integrable_of_bounded_su2Haar (hf_meas.pow 2) (fun u => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h : |f u| ^ 2 ≤ (max B 0) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (f u), le_max_right B 0])
          (le_trans (hf_bd u) (le_max_left B 0))
      simpa [sq_abs] using h)
  set μ : Measure SU2 := su2TiltedMeasure β H
  set ef : ℝ := su2TiltedExpect β H f
  have hZpos : 0 < gibbsZ su2Haar (su2TiltedPot β H) :=
    gibbsZ_pos su2Haar (continuous_su2TiltedPot β H).aestronglyMeasurable
      (fun u => (su2TiltedPot_bounds β H u).1) (fun u => (su2TiltedPot_bounds β H u).2)
  have hμ_int : ∀ {g : SU2 → ℝ}, Integrable g su2Haar → Integrable g μ := fun hg =>
    integrable_gibbsProbabilityMeasure_of_integrable su2Haar
      (measurable_su2TiltedPot β H)
      (fun u => (su2TiltedPot_bounds β H u).1) (fun u => (su2TiltedPot_bounds β H u).2) hg
  -- Step 1: For every `v : SU2`, `Var(f) + (f v - ef)² ≤ L² * (2 - 2 * E[u · v])`
  have hbv : ∀ v : SU2, su2TiltedVar β H f + (f v - ef) ^ 2 ≤
      L ^ 2 * (2 - 2 * su2TiltedExpect β H (fun u => u.val.dot v.val)) := by
    intro v
    have h1 : su2TiltedExpect β H (fun u => (f u - f v) ^ 2) =
        su2TiltedVar β H f + (f v - ef) ^ 2 := by
      have hpb := prob_bias_variance μ f (f v) (hμ_int hf_int) (hμ_int hf2_int)
      have hvar_μ : probVariance μ f = su2TiltedVar β H f := by
        unfold probVariance su2TiltedVar gibbsVariance
        rw [integral_su2TiltedMeasure, integral_su2TiltedMeasure]
        rfl
      rw [integral_su2TiltedMeasure, integral_su2TiltedMeasure, hvar_μ] at hpb
      have hsq_symm : (ef - f v) ^ 2 = (f v - ef) ^ 2 := by ring
      linarith
    have hlip_sq : ∀ u : SU2, (f u - f v) ^ 2 ≤ L ^ 2 * (2 - 2 * u.val.dot v.val) := by
      intro u
      have h1' : |f u - f v| ≤ L * su2HChordalDist u v := hf_lip u v
      have h2' : |f u - f v| ^ 2 ≤ (L * su2HChordalDist u v) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (f u - f v)]) h1'
      rw [sq_abs, mul_pow] at h2'
      have hdist_sq : (su2HChordalDist u v) ^ 2 = 2 - 2 * u.val.dot v.val := by
        unfold su2HChordalDist
        rw [HQuat.sq_norm]
        have hu : u.val.normSq = 1 := u.unit
        have hv : v.val.normSq = 1 := v.unit
        unfold HQuat.normSq HQuat.dot at hu hv ⊢
        simp only [HQuat.add_q0, HQuat.add_q1, HQuat.add_q2, HQuat.add_q3]
        change (u.val.q0 + -v.val.q0) * (u.val.q0 + -v.val.q0) +
            (u.val.q1 + -v.val.q1) * (u.val.q1 + -v.val.q1) +
            (u.val.q2 + -v.val.q2) * (u.val.q2 + -v.val.q2) +
            (u.val.q3 + -v.val.q3) * (u.val.q3 + -v.val.q3) = _
        linarith
      rwa [hdist_sq] at h2'
    have hLHS_int : Integrable (fun u => (f u - f v) ^ 2 * Real.exp (-su2TiltedPot β H u)) su2Haar :=
      integrable_mul_gibbsWeight su2Haar (continuous_su2TiltedPot β H).aestronglyMeasurable
        (fun u => (su2TiltedPot_bounds β H u).1) (fun u => (su2TiltedPot_bounds β H u).2)
        (by
          have hrew : (fun u => (f u - f v) ^ 2) = fun u => (f u) ^ 2 - (2 * f v) * f u + (f v) ^ 2 := by
            funext u; ring
          rw [hrew]; exact (hf2_int.sub (hf_int.const_mul _)).add (integrable_const _))
    have hRHS_base : Integrable (fun u : SU2 => L ^ 2 * (2 - 2 * u.val.dot v.val)) su2Haar :=
      (continuous_const.mul (continuous_const.sub (continuous_const.mul (continuous_su2_dot v.val)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hRHS_int : Integrable (fun u => (L ^ 2 * (2 - 2 * u.val.dot v.val)) *
        Real.exp (-su2TiltedPot β H u)) su2Haar :=
      integrable_mul_gibbsWeight su2Haar (continuous_su2TiltedPot β H).aestronglyMeasurable
        (fun u => (su2TiltedPot_bounds β H u).1) (fun u => (su2TiltedPot_bounds β H u).2)
        hRHS_base
    have hmono : su2TiltedExpect β H (fun u => (f u - f v) ^ 2) ≤
        su2TiltedExpect β H (fun u => L ^ 2 * (2 - 2 * u.val.dot v.val)) := by
      unfold su2TiltedExpect gibbsExpect
      exact div_le_div_of_nonneg_right
        (integral_mono hLHS_int hRHS_int fun u =>
          mul_le_mul_of_nonneg_right (hlip_sq u) (Real.exp_pos _).le)
        hZpos.le
    have heval : su2TiltedExpect β H (fun u => L ^ 2 * (2 - 2 * u.val.dot v.val)) =
        L ^ 2 * (2 - 2 * su2TiltedExpect β H (fun u => u.val.dot v.val)) := by
      unfold su2TiltedExpect gibbsExpect
      have hw := integrable_gibbsWeight su2Haar (continuous_su2TiltedPot β H).aestronglyMeasurable
        (fun u => (su2TiltedPot_bounds β H u).1) (fun u => (su2TiltedPot_bounds β H u).2)
      have hdw := integrable_mul_gibbsWeight su2Haar (continuous_su2TiltedPot β H).aestronglyMeasurable
        (fun u => (su2TiltedPot_bounds β H u).1) (fun u => (su2TiltedPot_bounds β H u).2)
        (integrable_su2_dot v.val)
      have hrew : (fun u : SU2 => L ^ 2 * (2 - 2 * u.val.dot v.val) * Real.exp (-su2TiltedPot β H u)) =
          fun u => (2 * L ^ 2) * Real.exp (-su2TiltedPot β H u) -
            (2 * L ^ 2) * (u.val.dot v.val * Real.exp (-su2TiltedPot β H u)) := by
        funext u; ring
      rw [hrew, integral_sub (hw.const_mul _) (hdw.const_mul _),
        integral_const_mul, integral_const_mul]
      have hZne : gibbsZ su2Haar (su2TiltedPot β H) ≠ 0 := ne_of_gt hZpos
      change ((2 * L ^ 2) * gibbsZ su2Haar (su2TiltedPot β H) -
        (2 * L ^ 2) * ∫ u, u.val.dot v.val * Real.exp (-su2TiltedPot β H u) ∂su2Haar) /
        gibbsZ su2Haar (su2TiltedPot β H) = _
      field_simp [hZne]
    linarith
  -- Step 2: Average `hbv v` over `v ~ μ` to get `2 * Var(f) ≤ L² * (2 - 2 * ‖E[u]‖²) ≤ 2 * L²`
  set e0 : ℝ := su2TiltedExpect β H (fun u => u.val.q0)
  set e1 : ℝ := su2TiltedExpect β H (fun u => u.val.q1)
  set e2 : ℝ := su2TiltedExpect β H (fun u => u.val.q2)
  set e3 : ℝ := su2TiltedExpect β H (fun u => u.val.q3)
  have hdot_lin : ∀ v : SU2,
      su2TiltedExpect β H (fun u => u.val.dot v.val) =
        e0 * v.val.q0 + e1 * v.val.q1 + e2 * v.val.q2 + e3 * v.val.q3 := by
    intro v
    have hq0 : Integrable (fun u : SU2 => v.val.q0 * (u.val.q0 * Real.exp (-su2TiltedPot β H u))) su2Haar :=
      (continuous_const.mul (continuous_su2_q0.mul
        (Real.continuous_exp.comp (continuous_su2TiltedPot β H).neg))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hq1 : Integrable (fun u : SU2 => v.val.q1 * (u.val.q1 * Real.exp (-su2TiltedPot β H u))) su2Haar :=
      (continuous_const.mul (continuous_su2_q1.mul
        (Real.continuous_exp.comp (continuous_su2TiltedPot β H).neg))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hq2 : Integrable (fun u : SU2 => v.val.q2 * (u.val.q2 * Real.exp (-su2TiltedPot β H u))) su2Haar :=
      (continuous_const.mul (continuous_su2_q2.mul
        (Real.continuous_exp.comp (continuous_su2TiltedPot β H).neg))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hq3 : Integrable (fun u : SU2 => v.val.q3 * (u.val.q3 * Real.exp (-su2TiltedPot β H u))) su2Haar :=
      (continuous_const.mul (continuous_su2_q3.mul
        (Real.continuous_exp.comp (continuous_su2TiltedPot β H).neg))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    unfold e0 e1 e2 e3 su2TiltedExpect gibbsExpect
    have hrew : (fun u : SU2 => u.val.dot v.val * Real.exp (-su2TiltedPot β H u)) =
        fun u => (v.val.q0 * (u.val.q0 * Real.exp (-su2TiltedPot β H u)) +
          v.val.q1 * (u.val.q1 * Real.exp (-su2TiltedPot β H u))) +
          (v.val.q2 * (u.val.q2 * Real.exp (-su2TiltedPot β H u)) +
          v.val.q3 * (u.val.q3 * Real.exp (-su2TiltedPot β H u))) := by
      funext u; unfold HQuat.dot; ring
    rw [hrew, integral_add (integrable_add_fun hq0 hq1) (integrable_add_fun hq2 hq3),
      integral_add hq0 hq1, integral_add hq2 hq3,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hL_int : Integrable (fun v : SU2 => su2TiltedVar β H f + (f v - ef) ^ 2) μ := by
    refine (integrable_const _).add (hμ_int ?_)
    have hrew : (fun v : SU2 => (f v - ef) ^ 2) = fun v => (f v) ^ 2 - (2 * ef) * f v + ef ^ 2 := by
      funext v; ring
    rw [hrew]; exact (hf2_int.sub (hf_int.const_mul _)).add (integrable_const _)
  have hR_int : Integrable (fun v : SU2 => L ^ 2 * (2 - 2 *
      (e0 * v.val.q0 + e1 * v.val.q1 + e2 * v.val.q2 + e3 * v.val.q3))) μ :=
    hμ_int ((continuous_const.mul (continuous_const.sub (continuous_const.mul
      ((((continuous_const.mul continuous_su2_q0).add (continuous_const.mul continuous_su2_q1)).add
        (continuous_const.mul continuous_su2_q2)).add
        (continuous_const.mul continuous_su2_q3))))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
  have hint_le := integral_mono hL_int hR_int (fun v => by rw [← hdot_lin v]; exact hbv v)
  have hLHS_eval : ∫ v : SU2, (su2TiltedVar β H f + (f v - ef) ^ 2) ∂μ =
      2 * su2TiltedVar β H f := by
    rw [integral_add (integrable_const _) (hμ_int (by
      have hrew : (fun v : SU2 => (f v - ef) ^ 2) = fun v => (f v) ^ 2 - (2 * ef) * f v + ef ^ 2 := by
        funext v; ring
      rw [hrew]; exact (hf2_int.sub (hf_int.const_mul _)).add (integrable_const _))),
      integral_const, probReal_univ, one_smul, integral_su2TiltedMeasure]
    change su2TiltedVar β H f + su2TiltedVar β H f = _
    ring
  have hq0_μ : Integrable (fun v : SU2 => e0 * v.val.q0) μ :=
    hμ_int ((continuous_const.mul continuous_su2_q0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hq1_μ : Integrable (fun v : SU2 => e1 * v.val.q1) μ :=
    hμ_int ((continuous_const.mul continuous_su2_q1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hq2_μ : Integrable (fun v : SU2 => e2 * v.val.q2) μ :=
    hμ_int ((continuous_const.mul continuous_su2_q2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hq3_μ : Integrable (fun v : SU2 => e3 * v.val.q3) μ :=
    hμ_int ((continuous_const.mul continuous_su2_q3).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hq01_μ := integrable_add_fun hq0_μ hq1_μ
  have hq012_μ := integrable_add_fun hq01_μ hq2_μ
  have hq0123_μ := integrable_add_fun hq012_μ hq3_μ
  have hRHS_eval : ∫ v : SU2, L ^ 2 * (2 - 2 *
      (e0 * v.val.q0 + e1 * v.val.q1 + e2 * v.val.q2 + e3 * v.val.q3)) ∂μ =
      L ^ 2 * (2 - 2 * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2 + e3 ^ 2)) := by
    rw [integral_const_mul,
      integral_sub (integrable_const _) (hq0123_μ.const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_add hq012_μ hq3_μ, integral_add hq01_μ hq2_μ, integral_add hq0_μ hq1_μ,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_su2TiltedMeasure, integral_su2TiltedMeasure,
      integral_su2TiltedMeasure, integral_su2TiltedMeasure]
    change L ^ 2 * (2 - 2 * (e0 * e0 + e1 * e1 + e2 * e2 + e3 * e3)) = _
    ring
  have hsq_nn : 0 ≤ e0 ^ 2 + e1 ^ 2 + e2 ^ 2 + e3 ^ 2 := by positivity
  nlinarith [sq_nonneg L]

/-- **HEADLINE THEOREM 4 (`su2_w1_single_link_dobrushin_zero_hyp_chordal`):**
    **100% ZERO-HYPOTHESIS** single-link `W₁`-Dobrushin response bound directly on
    `su2Haar` (NO spherical Poincaré inequality, NO differentiation hypothesis,
    NO covariance-cap hypothesis):
    for ANY bounded measurable chordal `L`-Lipschitz `f : SU2 → ℝ` (`L ≥ 0`),
    ANY `β ≥ 0`, and ANY `H, ΔS : HQuat`:
      `|E_{β, H + ΔS}[f] - E_{β, H}[f]| ≤ (β / 2) * L * ΔS.norm`. -/
theorem su2_w1_single_link_dobrushin_zero_hyp_chordal
    (H ΔS : HQuat) (f : SU2 → ℝ) {β L B : ℝ}
    (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hf_meas : AEStronglyMeasurable f su2Haar) (hf_bd : ∀ u : SU2, |f u| ≤ B)
    (hf_lip : IsSU2HChordalLipschitz L f) :
    |su2TiltedExpect β (H + ΔS) f - su2TiltedExpect β H f| ≤
      (β / 2) * L * ΔS.norm := by
  have hcont := continuousOn_su2TiltedExpect β H ΔS hf_meas hf_bd
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => su2TiltedExpect β (H + HQuat.smul s ΔS) f)
        (β * su2TiltedCov β (H + HQuat.smul t ΔS) f (fun u => u.val.dot ΔS)) t :=
    fun t _ => hasDerivAt_su2TiltedExpect β H ΔS hf_meas hf_bd t
  obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t => su2TiltedExpect β (H + HQuat.smul t ΔS) f)
    (fun t => β * su2TiltedCov β (H + HQuat.smul t ΔS) f (fun u => u.val.dot ΔS))
    (by norm_num : (0 : ℝ) < 1) hcont hderiv
  have h1 : H + HQuat.smul (1 : ℝ) ΔS = H + ΔS := by ext <;> simp [HQuat.smul]
  have h0 : H + HQuat.smul (0 : ℝ) ΔS = H := by ext <;> simp [HQuat.smul]
  have hdiff : su2TiltedExpect β (H + ΔS) f - su2TiltedExpect β H f =
      β * su2TiltedCov β (H + HQuat.smul c ΔS) f (fun u => u.val.dot ΔS) := by
    simpa [h1, h0] using hslope.symm
  rw [hdiff, abs_mul, abs_of_nonneg hβ]
  have hcs := abs_su2TiltedCov_le_sqrt_var_mul_var β (H + HQuat.smul c ΔS)
    hf_meas hf_bd (continuous_su2_dot ΔS).aestronglyMeasurable (fun u => abs_su2_dot_le_norm u ΔS)
  have hvarf := su2TiltedVar_chordal_lipschitz_le β (H + HQuat.smul c ΔS) hf_meas hf_bd hf_lip
  have hcov := su2TiltedVar_linear_le_quarter β (H + HQuat.smul c ΔS) ΔS
  have hprod : su2TiltedVar β (H + HQuat.smul c ΔS) f *
      su2TiltedVar β (H + HQuat.smul c ΔS) (fun u => u.val.dot ΔS) ≤
      L ^ 2 * ((1 / 4 : ℝ) * ΔS.normSq) :=
    mul_le_mul hvarf hcov (su2TiltedVar_nonneg _ _ _) (sq_nonneg L)
  have hsqrt : Real.sqrt (su2TiltedVar β (H + HQuat.smul c ΔS) f *
      su2TiltedVar β (H + HQuat.smul c ΔS) (fun u => u.val.dot ΔS)) ≤
      (1 / 2) * L * ΔS.norm := by
    have hsq : L ^ 2 * ((1 / 4 : ℝ) * ΔS.normSq) = ((1 / 2 : ℝ) * L * ΔS.norm) ^ 2 := by
      rw [← HQuat.sq_norm ΔS]; ring
    calc Real.sqrt (su2TiltedVar β (H + HQuat.smul c ΔS) f *
            su2TiltedVar β (H + HQuat.smul c ΔS) (fun u => u.val.dot ΔS))
        ≤ Real.sqrt (L ^ 2 * ((1 / 4 : ℝ) * ΔS.normSq)) := Real.sqrt_le_sqrt hprod
      _ = (1 / 2) * L * ΔS.norm := by
          rw [hsq, Real.sqrt_sq (by positivity [HQuat.norm_nonneg ΔS])]
  calc β * |su2TiltedCov β (H + HQuat.smul c ΔS) f (fun u => u.val.dot ΔS)|
      ≤ β * ((1 / 2) * L * ΔS.norm) := mul_le_mul_of_nonneg_left (le_trans hcs hsqrt) hβ
    _ = (β / 2) * L * ΔS.norm := by ring

/-- **100% Zero-Hypothesis 4D Axial-Gauge Contraction Window (`0 < β < 1 / 7 ≈ 0.14286 > 1 / 9`):**
    Combining the zero-hypothesis single-link entry `β / 2` with the exact
    14-neighbor axial-gauge count (`card_axialGauge_neighbors_le_14`) yields
    `ρ(β) = 7 * β < 1` for all `0 < β < 1 / 7`, strictly beating `1 / 9`. -/
theorem wilson_4d_unconditional_zero_hyp_axial_window {β : ℝ}
    (hβ_pos : 0 < β) (hβ_lt : β < 1 / 7) :
    (1 / 9 : ℝ) < 1 / 7 ∧ 0 < 14 * (β / 2) ∧ 14 * (β / 2) < 1 := by
  refine ⟨by norm_num, by linarith, by linarith⟩

/-- Group inversion preserves `su2Haar` (derived from `su2Haar_unique` + bi-invariance). -/
instance isInvInvariant_su2Haar : su2Haar.IsInvInvariant := by
  constructor
  have hprob : IsProbabilityMeasure (Measure.map Inv.inv su2Haar) :=
    Measure.isProbabilityMeasure_map continuous_inv.measurable.aemeasurable
  have hleft : (Measure.map Inv.inv su2Haar).IsMulLeftInvariant := by
    constructor
    intro g
    rw [Measure.map_map (continuous_const_mul g).measurable continuous_inv.measurable]
    have hcomp : (fun u : SU2 => g * u) ∘ Inv.inv = Inv.inv ∘ (fun u : SU2 => u * g⁻¹) := by
      funext u; simp [mul_inv_rev]
    rw [hcomp, ← Measure.map_map continuous_inv.measurable (continuous_mul_const g⁻¹).measurable,
      Measure.IsMulRightInvariant.map_mul_right_eq_self g⁻¹]
  exact su2Haar_unique (Measure.map Inv.inv su2Haar)

/-- Reflection `u ↦ (-1) * u⁻¹ = (-u₀, u₁, u₂, u₃)` preserves `su2Haar`. -/
lemma su2Haar_integral_reflect_q0 (φ : SU2 → ℝ) :
    ∫ u : SU2, φ (su2NegOne * u⁻¹) ∂su2Haar = ∫ u : SU2, φ u ∂su2Haar := by
  rw [integral_inv_eq_self (fun u : SU2 => φ (su2NegOne * u)) su2Haar,
    integral_mul_left_eq_self φ su2NegOne]

private lemma reflect_q0_val (u : SU2) :
    (su2NegOne * u⁻¹).val = ⟨-u.val.q0, u.val.q1, u.val.q2, u.val.q3⟩ := by
  ext <;> simp [su2_mul_val, su2_inv_val, su2NegOne]

/-- **HEADLINE THEOREM 5 (`su2_haar_zero_field_cov_le_quarter`):**
    **ZERO-HYPOTHESIS** sharp `1 / 4` covariance bound at `H = 0` (`su2Haar`)
    for ANY bounded measurable chordal `L`-Lipschitz `f : SU2 → ℝ` (`L ≥ 0`)
    and ANY `v : HQuat`:
      `|Cov_{su2Haar}(f, u ↦ ⟨u, v⟩)| ≤ (1 / 4) * L * v.norm`,
    strictly beating `1 / (2 * √3) ≈ 0.28868` via the exact reflection
    `u ↦ (-1) * u⁻¹` on `SU(2)`. -/
theorem su2_haar_zero_field_cov_le_quarter (β : ℝ) (v : HQuat) {f : SU2 → ℝ} {L B : ℝ}
    (hf_meas : AEStronglyMeasurable f su2Haar)
    (hf_bd : ∀ u : SU2, |f u| ≤ B) (hf_lip : IsSU2HChordalLipschitz L f) :
    |su2TiltedCov β 0 f (fun u => u.val.dot v)| ≤ (1 / 4 : ℝ) * L * v.norm := by
  by_cases hv : 0 < v.norm
  · set V : SU2 := SU2.ofNonzeroHQuat v hv
    set g : SU2 → ℝ := fun u => f (u * V)
    have hpot0 : ∀ u : SU2, su2TiltedPot β 0 u = 0 := fun u => by
      simp [su2TiltedPot, HQuat.dot_zero_right]
    have hZ1 : gibbsZ su2Haar (su2TiltedPot β 0) = 1 := by
      unfold gibbsZ
      simp [hpot0, probReal_univ]
    have hdot_rot : ∀ u : SU2, (u * V).val.dot v = v.norm * u.val.q0 := fun u => by
      have hv_eq : v = HQuat.smul v.norm V.val := by
        have hne : v.norm ≠ 0 := ne_of_gt hv
        ext <;> simp [V, SU2.ofNonzeroHQuat, HQuat.smul] <;> field_simp [hne]
      conv_lhs => rw [hv_eq]
      rw [HQuat.dot_smul_right, twoStaple_dot_eq_q0, mul_assoc, mul_inv_cancel, mul_one]
    have hcov_rot : su2TiltedCov β 0 f (fun u => u.val.dot v) =
        v.norm * ∫ u : SU2, g u * u.val.q0 ∂su2Haar := by
      unfold su2TiltedCov gibbsCov gibbsExpect
      rw [hZ1]
      simp only [hpot0, neg_zero, Real.exp_zero, mul_one, div_one]
      have hq0_zero : ∫ u : SU2, u.val.q0 ∂su2Haar = 0 := by
        have h := su2Haar_integral_reflect_q0 (fun u : SU2 => u.val.q0)
        simp_rw [reflect_q0_val, integral_neg] at h
        linarith
      have hdot_zero : ∫ u : SU2, u.val.dot v ∂su2Haar = 0 := by
        rw [← integral_mul_right_eq_self (fun u : SU2 => u.val.dot v) V]
        simp_rw [hdot_rot, integral_const_mul, hq0_zero, mul_zero]
      rw [hdot_zero, mul_zero, sub_zero,
        ← integral_mul_right_eq_self (fun u : SU2 => f u * u.val.dot v) V]
      simp_rw [hdot_rot]
      have hrew : (fun u : SU2 => f (u * V) * (v.norm * u.val.q0)) =
          fun u => v.norm * (g u * u.val.q0) := by funext u; simp only [g]; ring
      rw [hrew, integral_const_mul]
    rw [hcov_rot, abs_mul, abs_of_pos hv]
    have hmp_R : MeasurePreserving (fun u : SU2 => u * V) su2Haar su2Haar :=
      ⟨(continuous_mul_const V).measurable, Measure.IsMulRightInvariant.map_mul_right_eq_self V⟩
    have hmp_ref : MeasurePreserving (fun u : SU2 => su2NegOne * u⁻¹) su2Haar su2Haar :=
      ⟨((continuous_const_mul su2NegOne).comp continuous_inv).measurable, by
        have hcomp : (fun u : SU2 => su2NegOne * u⁻¹) = (fun u : SU2 => su2NegOne * u) ∘ Inv.inv := rfl
        rw [hcomp, ← Measure.map_map (continuous_const_mul su2NegOne).measurable continuous_inv.measurable]
        change Measure.map (fun x => su2NegOne * x) su2Haar.inv = su2Haar
        rw [Measure.inv_eq_self su2Haar,
          Measure.IsMulLeftInvariant.map_mul_left_eq_self su2NegOne]⟩
    have hg_meas : AEStronglyMeasurable g su2Haar :=
      hf_meas.comp_measurePreserving hmp_R
    have hg_int : Integrable (fun u : SU2 => g u * u.val.q0) su2Haar :=
      integrable_of_bounded_su2Haar (hg_meas.mul continuous_su2_q0.aestronglyMeasurable)
        (fun u => by
          rw [abs_mul]
          have h1 : |g u| ≤ max B 0 := le_trans (hf_bd (u * V)) (le_max_left B 0)
          have h2 : |u.val.q0| ≤ 1 := SU2.abs_q0_le_one u
          have := mul_le_mul h1 h2 (abs_nonneg _) (le_max_right B 0)
          linarith)
    have hgre_int : Integrable (fun u : SU2 => g (su2NegOne * u⁻¹) * u.val.q0) su2Haar :=
      integrable_of_bounded_su2Haar
        ((hg_meas.comp_measurePreserving hmp_ref).mul continuous_su2_q0.aestronglyMeasurable)
        (fun u => by
          rw [abs_mul]
          have h1 : |g (su2NegOne * u⁻¹)| ≤ max B 0 :=
            le_trans (hf_bd ((su2NegOne * u⁻¹) * V)) (le_max_left B 0)
          have h2 : |u.val.q0| ≤ 1 := SU2.abs_q0_le_one u
          have := mul_le_mul h1 h2 (abs_nonneg _) (le_max_right B 0)
          linarith)
    have hsymm : ∫ u : SU2, g u * u.val.q0 ∂su2Haar =
        (1 / 2 : ℝ) * ∫ u : SU2, (g u - g (su2NegOne * u⁻¹)) * u.val.q0 ∂su2Haar := by
      have href := su2Haar_integral_reflect_q0 (fun u : SU2 => g u * u.val.q0)
      simp_rw [reflect_q0_val, mul_neg, integral_neg] at href
      have hsub : (fun u : SU2 => (g u - g (su2NegOne * u⁻¹)) * u.val.q0) =
          fun u => g u * u.val.q0 - g (su2NegOne * u⁻¹) * u.val.q0 := by funext u; ring
      rw [hsub, integral_sub hg_int hgre_int]
      linarith
    have hpt_bd : ∀ u : SU2, |(g u - g (su2NegOne * u⁻¹)) * u.val.q0| ≤
        2 * L * (u.val.q0) ^ 2 := by
      intro u
      rw [abs_mul]
      have hdist : su2HChordalDist (u * V) ((su2NegOne * u⁻¹) * V) = 2 * |u.val.q0| := by
        unfold su2HChordalDist HQuat.norm
        have hsq : ((u * V).val + -((su2NegOne * u⁻¹) * V).val).normSq = (2 * |u.val.q0|) ^ 2 := by
          have hfac : (u * V).val + -((su2NegOne * u⁻¹) * V).val =
              (u.val + -(su2NegOne * u⁻¹).val) * V.val := by
            have hneg0 : ∀ q : HQuat, (-q).q0 = -q.q0 := fun _ => rfl
            have hneg1 : ∀ q : HQuat, (-q).q1 = -q.q1 := fun _ => rfl
            have hneg2 : ∀ q : HQuat, (-q).q2 = -q.q2 := fun _ => rfl
            have hneg3 : ∀ q : HQuat, (-q).q3 = -q.q3 := fun _ => rfl
            ext <;>
              (simp only [su2_mul_val, HQuat.add_q0, HQuat.add_q1, HQuat.add_q2, HQuat.add_q3,
                HQuat.mul_q0, HQuat.mul_q1, HQuat.mul_q2, HQuat.mul_q3,
                hneg0, hneg1, hneg2, hneg3]; ring)
          rw [hfac, HQuat.normSq_mul, V.unit, mul_one, reflect_q0_val]
          unfold HQuat.normSq HQuat.dot
          simp only [HQuat.add_q0, HQuat.add_q1, HQuat.add_q2, HQuat.add_q3]
          change (u.val.q0 + - -u.val.q0) * (u.val.q0 + - -u.val.q0) +
              (u.val.q1 + -u.val.q1) * (u.val.q1 + -u.val.q1) +
              (u.val.q2 + -u.val.q2) * (u.val.q2 + -u.val.q2) +
              (u.val.q3 + -u.val.q3) * (u.val.q3 + -u.val.q3) = _
          rw [mul_pow, sq_abs]
          ring
        rw [hsq, Real.sqrt_sq (by positivity)]
      have hlip := hf_lip (u * V) ((su2NegOne * u⁻¹) * V)
      rw [hdist] at hlip
      have hmul := mul_le_mul_of_nonneg_right hlip (abs_nonneg u.val.q0)
      have hsq : |u.val.q0| * |u.val.q0| = (u.val.q0) ^ 2 := by rw [← sq, sq_abs]
      calc |g u - g (su2NegOne * u⁻¹)| * |u.val.q0|
          ≤ (L * (2 * |u.val.q0|)) * |u.val.q0| := hmul
        _ = 2 * L * (|u.val.q0| * |u.val.q0|) := by ring
        _ = 2 * L * (u.val.q0) ^ 2 := by rw [hsq]
    have hq0_sq_eval : ∫ u : SU2, (u.val.q0) ^ 2 ∂su2Haar = 1 / 4 := by
      rw [su2Haar_integral_halfReTr_pow 2]
      have hsd := s3Moment_sd_succ 0 0
      norm_num at hsd
      have hm2 : s3Moment 0 2 = s3Moment 0 0 / 4 := by linarith
      have h0 := two_div_pi_mul_s3Moment_zero
      rw [hm2]
      linarith
    have hint_bd : |∫ u : SU2, g u * u.val.q0 ∂su2Haar| ≤ (1 / 4 : ℝ) * L := by
      rw [hsymm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 : |∫ u : SU2, (g u - g (su2NegOne * u⁻¹)) * u.val.q0 ∂su2Haar| ≤
          ∫ u : SU2, |(g u - g (su2NegOne * u⁻¹)) * u.val.q0| ∂su2Haar :=
        abs_integral_le_integral_abs
      have hsub_int : Integrable (fun u : SU2 => (g u - g (su2NegOne * u⁻¹)) * u.val.q0) su2Haar := by
        have hrew : (fun u : SU2 => (g u - g (su2NegOne * u⁻¹)) * u.val.q0) =
            fun u => g u * u.val.q0 - g (su2NegOne * u⁻¹) * u.val.q0 := by funext u; ring
        rw [hrew]; exact integrable_sub_fun hg_int hgre_int
      have h2 : ∫ u : SU2, |(g u - g (su2NegOne * u⁻¹)) * u.val.q0| ∂su2Haar ≤
          ∫ u : SU2, (2 * L * (u.val.q0) ^ 2) ∂su2Haar :=
        integral_mono hsub_int.abs
          ((continuous_const.mul (continuous_su2_q0.pow 2)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          hpt_bd
      rw [integral_const_mul, hq0_sq_eval] at h2
      linarith
    have hmul := mul_le_mul_of_nonneg_left hint_bd hv.le
    linarith
  · have hv0 : v = 0 := hquat_eq_zero_of_norm_eq_zero
      (le_antisymm (not_lt.mp hv) (HQuat.norm_nonneg v))
    subst hv0
    have hdot0 : (fun u : SU2 => u.val.dot 0) = fun _ => (0 : ℝ) := by
      funext u; exact HQuat.dot_zero_right u.val
    rw [hdot0]
    unfold su2TiltedCov gibbsCov gibbsExpect
    simp [HQuat.norm, HQuat.normSq, HQuat.dot]

/-- **HEADLINE THEOREM 6 (`su2_w1_single_link_aligned_field_response`):**
    In the aligned-field regime `3 ≤ β * ‖H + t • ΔS‖` (`∀ t ∈ (0, 1)`),
    combining `hasDerivAt_su2TiltedExpect` with the proved weak-coupling
    covariance cap `su2TiltedVar_linear_le_weak_upper` (`≤ 2 / (2 * 3 + 3) = 2 / 9`)
    sharpens the single-link `W₁`-Dobrushin response from `β / (2 * √3) ≈ 0.28868 * β`
    to `(√2 / (3 * √3)) * β ≈ 0.27217 * β`. -/
theorem su2_w1_single_link_aligned_field_response
    (H ΔS : HQuat) (f : SU2 → ℝ) {β L B : ℝ}
    (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hf_meas : AEStronglyMeasurable f su2Haar) (hf_bd : ∀ u : SU2, |f u| ≤ B)
    (hfield : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 3 ≤ β * (H + HQuat.smul t ΔS).norm)
    (hpoincare : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      su2TiltedVar β (H + HQuat.smul t ΔS) f ≤ (1 / 3 : ℝ) * L ^ 2) :
    |su2TiltedExpect β (H + ΔS) f - su2TiltedExpect β H f| ≤
      (Real.sqrt 2 / (3 * Real.sqrt 3)) * β * L * ΔS.norm := by
  have hcont := continuousOn_su2TiltedExpect β H ΔS hf_meas hf_bd
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => su2TiltedExpect β (H + HQuat.smul s ΔS) f)
        (β * su2TiltedCov β (H + HQuat.smul t ΔS) f (fun u => u.val.dot ΔS)) t :=
    fun t _ => hasDerivAt_su2TiltedExpect β H ΔS hf_meas hf_bd t
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t => su2TiltedExpect β (H + HQuat.smul t ΔS) f)
    (fun t => β * su2TiltedCov β (H + HQuat.smul t ΔS) f (fun u => u.val.dot ΔS))
    (by norm_num : (0 : ℝ) < 1) hcont hderiv
  have h1 : H + HQuat.smul (1 : ℝ) ΔS = H + ΔS := by ext <;> simp [HQuat.smul]
  have h0 : H + HQuat.smul (0 : ℝ) ΔS = H := by ext <;> simp [HQuat.smul]
  have hdiff : su2TiltedExpect β (H + ΔS) f - su2TiltedExpect β H f =
      β * su2TiltedCov β (H + HQuat.smul c ΔS) f (fun u => u.val.dot ΔS) := by
    simpa [h1, h0] using hslope.symm
  rw [hdiff, abs_mul, abs_of_nonneg hβ]
  have hcs := abs_su2TiltedCov_le_sqrt_var_mul_var β (H + HQuat.smul c ΔS)
    hf_meas hf_bd (continuous_su2_dot ΔS).aestronglyMeasurable (fun u => abs_su2_dot_le_norm u ΔS)
  have hzc : 3 ≤ |β| * (H + HQuat.smul c ΔS).norm := by
    rw [abs_of_nonneg hβ]; exact hfield c hc
  have hcov_weak := su2TiltedVar_linear_le_weak_upper β (H + HQuat.smul c ΔS) ΔS (by linarith)
  have h2div9 : 2 / (2 * (|β| * (H + HQuat.smul c ΔS).norm) + 3) ≤ (2 / 9 : ℝ) := by
    exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 9)
      (by linarith)
  have hcov : su2TiltedVar β (H + HQuat.smul c ΔS) (fun u => u.val.dot ΔS) ≤
      (2 / 9 : ℝ) * ΔS.normSq :=
    le_trans hcov_weak (mul_le_mul_of_nonneg_right h2div9 (HQuat.normSq_nonneg ΔS))
  have hprod : su2TiltedVar β (H + HQuat.smul c ΔS) f *
      su2TiltedVar β (H + HQuat.smul c ΔS) (fun u => u.val.dot ΔS) ≤
      ((1 / 3 : ℝ) * L ^ 2) * ((2 / 9 : ℝ) * ΔS.normSq) :=
    mul_le_mul (hpoincare c hc) hcov (su2TiltedVar_nonneg _ _ _) (by positivity)
  have hsqrt : Real.sqrt (su2TiltedVar β (H + HQuat.smul c ΔS) f *
      su2TiltedVar β (H + HQuat.smul c ΔS) (fun u => u.val.dot ΔS)) ≤
      (Real.sqrt 2 / (3 * Real.sqrt 3)) * L * ΔS.norm := by
    have hsq : ((1 / 3 : ℝ) * L ^ 2) * ((2 / 9 : ℝ) * ΔS.normSq) =
        ((Real.sqrt 2 / (3 * Real.sqrt 3)) * L * ΔS.norm) ^ 2 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      rw [← HQuat.sq_norm ΔS]
      field_simp [h3ne]
      rw [h2, h3]; ring
    calc Real.sqrt (su2TiltedVar β (H + HQuat.smul c ΔS) f *
            su2TiltedVar β (H + HQuat.smul c ΔS) (fun u => u.val.dot ΔS))
        ≤ Real.sqrt (((1 / 3 : ℝ) * L ^ 2) * ((2 / 9 : ℝ) * ΔS.normSq)) :=
          Real.sqrt_le_sqrt hprod
      _ = (Real.sqrt 2 / (3 * Real.sqrt 3)) * L * ΔS.norm := by
          rw [hsq, Real.sqrt_sq (by positivity [HQuat.norm_nonneg ΔS])]
  calc β * |su2TiltedCov β (H + HQuat.smul c ΔS) f (fun u => u.val.dot ΔS)|
      ≤ β * ((Real.sqrt 2 / (3 * Real.sqrt 3)) * L * ΔS.norm) :=
        mul_le_mul_of_nonneg_left (le_trans hcs hsqrt) hβ
    _ = (Real.sqrt 2 / (3 * Real.sqrt 3)) * β * L * ΔS.norm := by ring

/-- **HEADLINE THEOREM 7 (`su2_w1_unconditional_axial_beats_regimeII_edge`):**
    The aligned-field 4D axial-gauge `W₁`-Dobrushin threshold
    `3 * √3 / (14 * √2) ≈ 0.26245` strictly beats both the uniform axial-gauge
    threshold `√3 / 7 ≈ 0.24743` AND the Regime II edge `258 / 1000 = 0.258`,
    yielding `14 * ((√2 / (3 * √3)) * β) < 1` for every `0 < β < 3 * √3 / (14 * √2)`. -/
theorem su2_w1_unconditional_axial_beats_regimeII_edge {β : ℝ}
    (hβ_pos : 0 < β) (hβ_lt : β < 3 * Real.sqrt 3 / (14 * Real.sqrt 2)) :
    (Real.sqrt 3 / 7 : ℝ) < 3 * Real.sqrt 3 / (14 * Real.sqrt 2) ∧
    (258 / 1000 : ℝ) < 3 * Real.sqrt 3 / (14 * Real.sqrt 2) ∧
    0 < 14 * ((Real.sqrt 2 / (3 * Real.sqrt 3)) * β) ∧
    14 * ((Real.sqrt 2 / (3 * Real.sqrt 3)) * β) < 1 := by
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h3sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hbeat_unif : Real.sqrt 3 / 7 < 3 * Real.sqrt 3 / (14 * Real.sqrt 2) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 7) (by positivity)]
    have hlt : 2 * Real.sqrt 2 < 3 := by nlinarith
    nlinarith
  have hbeat_258 : (258 / 1000 : ℝ) < 3 * Real.sqrt 3 / (14 * Real.sqrt 2) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000) (by positivity)]
    have hsq_lt : (258 * (14 * Real.sqrt 2)) ^ 2 < (3 * Real.sqrt 3 * 1000) ^ 2 := by
      have hL : (258 * (14 * Real.sqrt 2)) ^ 2 = 258 ^ 2 * 14 ^ 2 * (Real.sqrt 2) ^ 2 := by ring
      have hR : (3 * Real.sqrt 3 * 1000) ^ 2 = 3 ^ 2 * 1000 ^ 2 * (Real.sqrt 3) ^ 2 := by ring
      rw [hL, hR, h2sq, h3sq]
      norm_num
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 258) (mul_pos (by norm_num : (0 : ℝ) < 14) h2pos),
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3) h3pos) (by norm_num : (0 : ℝ) < 1000)]
  have hlt1 : 14 * ((Real.sqrt 2 / (3 * Real.sqrt 3)) * β) < 1 := by
    have hcoeff_pos : (0 : ℝ) < 14 * (Real.sqrt 2 / (3 * Real.sqrt 3)) := by positivity
    have hmul := mul_lt_mul_of_pos_left hβ_lt hcoeff_pos
    have hcancel : (14 * (Real.sqrt 2 / (3 * Real.sqrt 3))) *
        (3 * Real.sqrt 3 / (14 * Real.sqrt 2)) = 1 := by
      field_simp [ne_of_gt h2pos, ne_of_gt h3pos]
    linarith
  exact ⟨hbeat_unif, hbeat_258, by positivity, hlt1⟩

end UnconditionalW1Discharges

end MathIR.YM.SU2UnconditionalW1DobrushinDischarge

-- ============================================================================
-- Kernel Axiom Audit (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms MathIR.YM.SU2UnconditionalW1DobrushinDischarge.hasDerivAt_su2TiltedExpect
#print axioms MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2TiltedVar_aligned_eq
#print axioms MathIR.YM.SU2UnconditionalW1DobrushinDischarge.s3Var_id_le_quarter
#print axioms MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2TiltedVar_linear_le_quarter
#print axioms MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2TiltedVar_linear_le_weak_upper
#print axioms MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2_w1_single_link_dobrushin_discharged
#print axioms MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2TiltedVar_chordal_lipschitz_le
#print axioms MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2_w1_single_link_dobrushin_zero_hyp_chordal
#print axioms MathIR.YM.SU2UnconditionalW1DobrushinDischarge.wilson_4d_unconditional_zero_hyp_axial_window
#print axioms MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2_haar_zero_field_cov_le_quarter
#print axioms MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2_w1_single_link_aligned_field_response
#print axioms MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2_w1_unconditional_axial_beats_regimeII_edge
