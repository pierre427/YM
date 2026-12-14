/-
  MathIR/YM/ContinuousS3BesselCFBridge.lean
  -----------------------------------------
  Continuous Modified-Bessel Continued-Fraction Bridge & Numerical Closure for
  `P0.1-continuous-s3-integral-bridge` (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorryAx`, zero warnings, standard axioms only).

  Completes the numerical real-analytic closure of `ContinuousS3IntegralBridge`
  by proving, purely from Mathlib Lebesgue interval integration and the
  Fundamental Theorem of Calculus, the exact Poisson-integral 3-term Bessel
  recurrence, the alternating Gauss continued-fraction enclosure for the
  continuous `S³` first-moment ratio `s3Moment z 1 / s3Moment z 0` (which
  equals `I₂(z) / I₁(z)`), and an unconditional rational upper bound on the
  continuous Lebesgue defect probability `s3DefectMass 6 0 / s3Moment 6 0`.

  What this module establishes (proved in Lean with Mathlib):
  1. **Poisson Integral Family (`besselPoisson`, `besselXMoment`):**
     - `besselPoisson m z := ∫ x in (-1)..1, (1 - x²) ^ m * s3Weight z x`.
     - `besselPoisson_zero`: `besselPoisson 0 z = s3Moment z 0`.
     - `besselPoisson_pos`: `0 < besselPoisson m z` for all `m : ℕ`, `z : ℝ`.
  2. **Two Exact FTC Integration-by-Parts Identities & 3-Term Recurrence:**
     - `besselPoisson_ibp_first`:
       `z * besselPoisson (m + 1) z = (2 * m + 3) * besselXMoment m z`
       (at `m = 0`: `3 * s3Moment z 1 = z * besselPoisson 1 z`).
     - `besselPoisson_ibp_second`:
       `(2 * m + 3) * besselPoisson m z = (2 * m + 4) * besselPoisson (m + 1) z + z * besselXMoment (m + 1) z`.
     - `besselPoisson_recurrence`:
       `z^2 * besselPoisson (m + 2) z + (2 * m + 4) * (2 * m + 5) * besselPoisson (m + 1) z = (2 * m + 3) * (2 * m + 5) * besselPoisson m z`.
  3. **Exact Continued-Fraction Functional Equation & Alternating Enclosure:**
     - `besselRatio m z := (z / (2 * m + 3)) * (besselPoisson (m + 1) z / besselPoisson m z)`.
     - `besselRatio_zero`: `besselRatio 0 z = s3Moment z 1 / s3Moment z 0`.
     - `besselRatio_eq_cfStep`: for `0 < z`,
       `besselRatio m z = z / ((2 * m + 4) + z * besselRatio (m + 1) z)`.
     - `cfLower_lt_s3Moment_ratio` & `s3Moment_ratio_lt_cfUpper`: for every depth
       `k : ℕ` and every `0 < z`,
       `cfLower k z < s3Moment z 1 / s3Moment z 0 < cfUpper k z`.
  4. **Unconditional Numerical Rational Bounds at `z = 6`:**
     - `s3Moment_ratio_z6_enclosure`:
       `(3012 / 3949 : ℝ) < s3Moment 6 1 / s3Moment 6 0` and
       `s3Moment 6 1 / s3Moment 6 0 < (295503 / 387430 : ℝ)` (depth 8/9 CF).
     - `house_s3_z6_deg4_continuous_defect_ratio_lt_exact`:
       `s3DefectMass 6 0 / s3Moment 6 0 < (1618653 / 63184000 : ℝ)` (≈ `0.025618`).
     - `house_s3_z6_deg4_continuous_defect_ratio_lt_26_1000`:
       `s3DefectMass 6 0 / s3Moment 6 0 < (26 / 1000 : ℝ)`.

  `what_it_does_not_establish`:
  - Does NOT formalize the power-series definition of modified Bessel functions
    `I_ν(z)` or prove the normalization identity `besselPoisson m z = C_m * I_{m+1}(z) / z^{m+1}`
    (the ratio `s3Moment z 1 / s3Moment z 0` is enclosed directly via its
    integral representation without needing the series normalization).
  - Does NOT lower the degree-6 `z = 6` or `z = 8` Putinar SOS certificates from
    `SU2DegreeSixMomentFunctionalRepair.lean` (uses the degree-4 `z = 6`
    certificate already bridged in `ContinuousS3IntegralBridge`, which yields
    `< 0.02562` rather than the tighter degree-6 bound).
  - Does NOT establish the multi-link / lattice-to-continuum Yang–Mills measure
    or mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge

set_option maxHeartbeats 400000

open MeasureTheory Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.Bridge.HouseCertificateLowering

namespace MathIR.YM.ContinuousS3BesselCFBridge

-- ============================================================================
-- Section 1: Poisson Integral Family for Modified Bessel Moments
-- ============================================================================

/-- Unnormalized Poisson-type modified Bessel integral on `[-1, 1]`:
    `besselPoisson m z = ∫_{-1}^1 (1 - x²) ^ m * exp(z x) * √(1 - x²) dx`.
    Up to a `z`-power and odd-double-factorial constant, this equals `I_{m+1}(z)`. -/
noncomputable def besselPoisson (m : ℕ) (z : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m * s3Weight z x

/-- First-moment partner integral:
    `besselXMoment m z = ∫_{-1}^1 x * (1 - x²) ^ m * exp(z x) * √(1 - x²) dx`. -/
noncomputable def besselXMoment (m : ℕ) (z : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, x * (1 - x ^ 2) ^ m * s3Weight z x

/-- At `m = 0`, `besselPoisson 0 z` is identically `s3Moment z 0`. -/
theorem besselPoisson_zero (z : ℝ) : besselPoisson 0 z = s3Moment z 0 := by
  simp [besselPoisson, s3Moment]

/-- At `m = 0`, `besselXMoment 0 z` is identically `s3Moment z 1`. -/
theorem besselXMoment_zero (z : ℝ) : besselXMoment 0 z = s3Moment z 1 := by
  simp [besselXMoment, s3Moment]

/-- Continuity and interval-integrability of the `besselPoisson` integrand. -/
lemma besselPoisson_integrable (m : ℕ) (z a b : ℝ) :
    IntervalIntegrable (fun x => (1 - x ^ 2) ^ m * s3Weight z x) volume a b := by
  have hcont : Continuous (fun x : ℝ => (1 - x ^ 2) ^ m * s3Weight z x) :=
    ((continuous_const.sub (continuous_pow 2)).pow m).mul (s3Weight_continuous z)
  exact hcont.intervalIntegrable a b

/-- Continuity and interval-integrability of the `besselXMoment` integrand. -/
lemma besselXMoment_integrable (m : ℕ) (z a b : ℝ) :
    IntervalIntegrable (fun x => x * (1 - x ^ 2) ^ m * s3Weight z x) volume a b := by
  have hcont : Continuous (fun x : ℝ => x * (1 - x ^ 2) ^ m * s3Weight z x) :=
    (continuous_id.mul ((continuous_const.sub (continuous_pow 2)).pow m)).mul
      (s3Weight_continuous z)
  exact hcont.intervalIntegrable a b

/-- Every `besselPoisson m z` is strictly positive for all `m : ℕ` and `z : ℝ`. -/
theorem besselPoisson_pos (m : ℕ) (z : ℝ) : 0 < besselPoisson m z := by
  unfold besselPoisson
  have hcont : Continuous (fun x : ℝ => (1 - x ^ 2) ^ m * s3Weight z x) :=
    ((continuous_const.sub (continuous_pow 2)).pow m).mul (s3Weight_continuous z)
  refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
    hcont.continuousOn ?_ ?_
  · intro x hx
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact mul_nonneg (pow_nonneg h1 m) (s3Weight_nonneg z x)
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hpos : 0 < s3Weight z 0 := s3Weight_pos z 0 ⟨by norm_num, by norm_num⟩
    simpa using hpos

-- ============================================================================
-- Section 2: Exact FTC Integration-by-Parts Identities & 3-Term Recurrence
-- ============================================================================

/-- Antiderivative kernel `G_m(x) = (1 - x²)^(m + 1) * √(1 - x²)` on `[-1, 1]`. -/
private noncomputable def besselKernel (m : ℕ) (x : ℝ) : ℝ :=
  (1 - x ^ 2) ^ (m + 1) * Real.sqrt (1 - x ^ 2)

private lemma besselKernel_continuous (m : ℕ) : Continuous (besselKernel m) := by
  unfold besselKernel
  fun_prop

private lemma besselKernel_at_neg_one (m : ℕ) : besselKernel m (-1) = 0 := by
  simp [besselKernel]

private lemma besselKernel_at_one (m : ℕ) : besselKernel m 1 = 0 := by
  simp [besselKernel]

/-- On `(-1, 1)`, `d/dx [(1 - x²)^(m + 1) √(1 - x²)] = -(2 m + 3) x (1 - x²)^m √(1 - x²)`. -/
private lemma hasDerivAt_besselKernel (m : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (besselKernel m)
      (-(2 * (m : ℝ) + 3) * x * (1 - x ^ 2) ^ m * Real.sqrt (1 - x ^ 2)) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hne : 1 - x ^ 2 ≠ 0 := ne_of_gt hpos
  have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := ne_of_gt hsq_pos
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - 2 * x ^ (2 - 1)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub hpow
    convert hsub using 1
    ring
  have hpow : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (1 - x ^ 2) ^ m * (-2 * x)) x := by
    have hcomp := (hasDerivAt_pow (m + 1) (1 - x ^ 2)).comp x h1
    simpa [Function.comp_def] using hcomp
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x :=
    h1.sqrt hne
  have hprod : HasDerivAt (besselKernel m)
      ((((m + 1 : ℕ) : ℝ) * (1 - x ^ 2) ^ m * (-2 * x)) * Real.sqrt (1 - x ^ 2) +
        (1 - x ^ 2) ^ (m + 1) * ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2)))) x :=
    hpow.mul hsqrt
  convert hprod using 1
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hsq_ne]
  rw [hsq]
  push_cast
  ring

/-- First IBP antiderivative `F₁ m z x = besselKernel m x * exp(z x)`. -/
private noncomputable def besselIbpF1 (m : ℕ) (z x : ℝ) : ℝ :=
  besselKernel m x * Real.exp (z * x)

/-- **First Exact IBP Identity (all `m : ℕ`, all `z : ℝ`):**
    `z * besselPoisson (m + 1) z = (2 m + 3) * besselXMoment m z`. -/
theorem besselPoisson_ibp_first (m : ℕ) (z : ℝ) :
    z * besselPoisson (m + 1) z = (2 * (m : ℝ) + 3) * besselXMoment m z := by
  let f : ℝ → ℝ := fun x =>
    z * ((1 - x ^ 2) ^ (m + 1) * s3Weight z x) -
      (2 * (m : ℝ) + 3) * (x * (1 - x ^ 2) ^ m * s3Weight z x)
  have hF_cont : ContinuousOn (besselIbpF1 m z) (Icc (-1 : ℝ) 1) := by
    have : Continuous (besselIbpF1 m z) := by
      unfold besselIbpF1
      exact (besselKernel_continuous m).mul (by fun_prop)
    exact this.continuousOn
  have hF_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (besselIbpF1 m z) (f x) x := by
    intro x hx
    have hk := hasDerivAt_besselKernel m hx
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (z * t)) (Real.exp (z * x) * z) x := by
      have hlin : HasDerivAt (fun t : ℝ => z * t) z x := by
        simpa using (hasDerivAt_id x).const_mul z
      exact hlin.exp
    have hprod : HasDerivAt (besselIbpF1 m z)
        ((-(2 * (m : ℝ) + 3) * x * (1 - x ^ 2) ^ m * Real.sqrt (1 - x ^ 2)) * Real.exp (z * x) +
          besselKernel m x * (Real.exp (z * x) * z)) x :=
      hk.mul hexp
    convert hprod using 1
    simp only [f, besselKernel, s3Weight]
    ring
  have h1 := (besselPoisson_integrable (m + 1) z (-1) 1).const_mul z
  have h2 := (besselXMoment_integrable m z (-1) 1).const_mul (2 * (m : ℝ) + 3)
  have hf_int : IntervalIntegrable f volume (-1) 1 := h1.sub h2
  have hftc : ∫ x in (-1 : ℝ)..1, f x = besselIbpF1 m z 1 - besselIbpF1 m z (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
      hF_cont hF_deriv hf_int
  have hzero : ∫ x in (-1 : ℝ)..1, f x = 0 := by
    rw [hftc]
    unfold besselIbpF1
    rw [besselKernel_at_one, besselKernel_at_neg_one]
    ring
  have hlin : ∫ x in (-1 : ℝ)..1, f x =
      z * besselPoisson (m + 1) z - (2 * (m : ℝ) + 3) * besselXMoment m z := by
    change ∫ x in (-1 : ℝ)..1,
      ((fun x => z * ((1 - x ^ 2) ^ (m + 1) * s3Weight z x)) x -
        (fun x => (2 * (m : ℝ) + 3) * (x * (1 - x ^ 2) ^ m * s3Weight z x)) x) = _
    rw [intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rfl
  linarith

/-- Corollary at `m = 0`: `3 * s3Moment z 1 = z * besselPoisson 1 z`. -/
theorem s3Moment_one_eq_besselPoisson (z : ℝ) :
    3 * s3Moment z 1 = z * besselPoisson 1 z := by
  have h := besselPoisson_ibp_first 0 z
  rw [besselXMoment_zero] at h
  norm_num at h
  linarith

/-- Second IBP antiderivative `F₂ m z x = x * (besselKernel m x * exp(z x))`. -/
private noncomputable def besselIbpF2 (m : ℕ) (z x : ℝ) : ℝ :=
  x * besselIbpF1 m z x

/-- **Second Exact IBP Identity (all `m : ℕ`, all `z : ℝ`):**
    `(2 m + 3) * besselPoisson m z = (2 m + 4) * besselPoisson (m + 1) z + z * besselXMoment (m + 1) z`. -/
theorem besselPoisson_ibp_second (m : ℕ) (z : ℝ) :
    (2 * (m : ℝ) + 3) * besselPoisson m z =
      (2 * (m : ℝ) + 4) * besselPoisson (m + 1) z + z * besselXMoment (m + 1) z := by
  let f : ℝ → ℝ := fun x =>
    (2 * (m : ℝ) + 4) * ((1 - x ^ 2) ^ (m + 1) * s3Weight z x) -
      (2 * (m : ℝ) + 3) * ((1 - x ^ 2) ^ m * s3Weight z x) +
      z * (x * (1 - x ^ 2) ^ (m + 1) * s3Weight z x)
  have hF1_cont : Continuous (besselIbpF1 m z) := by
    unfold besselIbpF1
    exact (besselKernel_continuous m).mul (by fun_prop)
  have hF_cont : ContinuousOn (besselIbpF2 m z) (Icc (-1 : ℝ) 1) :=
    (continuous_id.mul hF1_cont).continuousOn
  have hF_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (besselIbpF2 m z) (f x) x := by
    intro x hx
    have hk := hasDerivAt_besselKernel m hx
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (z * t)) (Real.exp (z * x) * z) x := by
      have hlin : HasDerivAt (fun t : ℝ => z * t) z x := by
        simpa using (hasDerivAt_id x).const_mul z
      exact hlin.exp
    have hF1 : HasDerivAt (besselIbpF1 m z)
        ((-(2 * (m : ℝ) + 3) * x * (1 - x ^ 2) ^ m * Real.sqrt (1 - x ^ 2)) * Real.exp (z * x) +
          besselKernel m x * (Real.exp (z * x) * z)) x :=
      hk.mul hexp
    have hprod : HasDerivAt (besselIbpF2 m z)
        (1 * besselIbpF1 m z x +
          x * ((-(2 * (m : ℝ) + 3) * x * (1 - x ^ 2) ^ m * Real.sqrt (1 - x ^ 2)) *
              Real.exp (z * x) + besselKernel m x * (Real.exp (z * x) * z))) x :=
      (hasDerivAt_id x).mul hF1
    convert hprod using 1
    simp only [f, besselIbpF1, besselKernel, s3Weight, pow_succ]
    ring
  have h1 := (besselPoisson_integrable (m + 1) z (-1) 1).const_mul (2 * (m : ℝ) + 4)
  have h2 := (besselPoisson_integrable m z (-1) 1).const_mul (2 * (m : ℝ) + 3)
  have h3 := (besselXMoment_integrable (m + 1) z (-1) 1).const_mul z
  have hf_int : IntervalIntegrable f volume (-1) 1 := (h1.sub h2).add h3
  have hftc : ∫ x in (-1 : ℝ)..1, f x = besselIbpF2 m z 1 - besselIbpF2 m z (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
      hF_cont hF_deriv hf_int
  have hzero : ∫ x in (-1 : ℝ)..1, f x = 0 := by
    rw [hftc]
    unfold besselIbpF2 besselIbpF1
    rw [besselKernel_at_one, besselKernel_at_neg_one]
    ring
  have hlin : ∫ x in (-1 : ℝ)..1, f x =
      (2 * (m : ℝ) + 4) * besselPoisson (m + 1) z -
        (2 * (m : ℝ) + 3) * besselPoisson m z +
        z * besselXMoment (m + 1) z := by
    change ∫ x in (-1 : ℝ)..1,
      (((fun x => (2 * (m : ℝ) + 4) * ((1 - x ^ 2) ^ (m + 1) * s3Weight z x)) x -
        (fun x => (2 * (m : ℝ) + 3) * ((1 - x ^ 2) ^ m * s3Weight z x)) x) +
        (fun x => z * (x * (1 - x ^ 2) ^ (m + 1) * s3Weight z x)) x) = _
    rw [intervalIntegral.integral_add (h1.sub h2) h3,
        intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rfl
  linarith

/-- **Exact 3-Term Modified-Bessel Recurrence (all `m : ℕ`, all `z : ℝ`):**
    `z² * besselPoisson (m + 2) z + (2 m + 4)(2 m + 5) * besselPoisson (m + 1) z`
    `= (2 m + 3)(2 m + 5) * besselPoisson m z`. -/
theorem besselPoisson_recurrence (m : ℕ) (z : ℝ) :
    z ^ 2 * besselPoisson (m + 2) z +
      (2 * (m : ℝ) + 4) * (2 * (m : ℝ) + 5) * besselPoisson (m + 1) z =
      (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 5) * besselPoisson m z := by
  have h1 : z * besselPoisson (m + 2) z = (2 * (m : ℝ) + 5) * besselXMoment (m + 1) z := by
    have h := besselPoisson_ibp_first (m + 1) z
    push_cast at h
    linarith
  have h2 := besselPoisson_ibp_second m z
  calc
    z ^ 2 * besselPoisson (m + 2) z +
        (2 * (m : ℝ) + 4) * (2 * (m : ℝ) + 5) * besselPoisson (m + 1) z
      = z * (z * besselPoisson (m + 2) z) +
          (2 * (m : ℝ) + 4) * (2 * (m : ℝ) + 5) * besselPoisson (m + 1) z := by ring
    _ = z * ((2 * (m : ℝ) + 5) * besselXMoment (m + 1) z) +
          (2 * (m : ℝ) + 4) * (2 * (m : ℝ) + 5) * besselPoisson (m + 1) z := by rw [h1]
    _ = (2 * (m : ℝ) + 5) *
          ((2 * (m : ℝ) + 4) * besselPoisson (m + 1) z + z * besselXMoment (m + 1) z) := by ring
    _ = (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 5) * besselPoisson m z := by rw [← h2]; ring

-- ============================================================================
-- Section 3: Bessel Ratio and Exact Gauss Continued-Fraction Functional Equation
-- ============================================================================

/-- The `m`-th normalized modified-Bessel ratio (corresponding to `I_{m+2}(z) / I_{m+1}(z)`):
    `besselRatio m z = (z / (2 m + 3)) * (besselPoisson (m + 1) z / besselPoisson m z)`. -/
noncomputable def besselRatio (m : ℕ) (z : ℝ) : ℝ :=
  (z / (2 * (m : ℝ) + 3)) * (besselPoisson (m + 1) z / besselPoisson m z)

/-- At `m = 0`, `besselRatio 0 z` is identically the continuous `S³` first-moment ratio
    `s3Moment z 1 / s3Moment z 0` (for all `z : ℝ`). -/
theorem besselRatio_zero (z : ℝ) :
    besselRatio 0 z = s3Moment z 1 / s3Moment z 0 := by
  unfold besselRatio
  rw [besselPoisson_zero]
  have hm0 : s3Moment z 0 ≠ 0 := ne_of_gt (s3Moment_zero_pos z)
  have h1 := s3Moment_one_eq_besselPoisson z
  norm_num
  field_simp [hm0]
  linarith

/-- For every `m : ℕ` and `0 < z`, `0 < besselRatio m z`. -/
theorem besselRatio_pos (m : ℕ) {z : ℝ} (hz : 0 < z) : 0 < besselRatio m z := by
  unfold besselRatio
  have hden : 0 < 2 * (m : ℝ) + 3 := by positivity
  exact mul_pos (div_pos hz hden)
    (div_pos (besselPoisson_pos (m + 1) z) (besselPoisson_pos m z))

/-- Single Gauss continued-fraction step at index `m`:
    `cfStep m z t = z / ((2 m + 4) + z * t)`. -/
noncomputable def cfStep (m : ℕ) (z t : ℝ) : ℝ :=
  z / ((2 * (m : ℝ) + 4) + z * t)

/-- **Exact Gauss Continued-Fraction Functional Equation (`0 < z`):**
    `besselRatio m z = z / ((2 m + 4) + z * besselRatio (m + 1) z)`. -/
theorem besselRatio_eq_cfStep (m : ℕ) {z : ℝ} (hz : 0 < z) :
    besselRatio m z = cfStep m z (besselRatio (m + 1) z) := by
  have hJ0 : besselPoisson m z ≠ 0 := ne_of_gt (besselPoisson_pos m z)
  have hJ1 : besselPoisson (m + 1) z ≠ 0 := ne_of_gt (besselPoisson_pos (m + 1) z)
  have hd3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  have hd5 : (2 * (m : ℝ) + 5) ≠ 0 := by positivity
  have hr1_pos : 0 < besselRatio (m + 1) z := besselRatio_pos (m + 1) hz
  have hcf_den : (2 * (m : ℝ) + 4) + z * besselRatio (m + 1) z ≠ 0 := by
    have : 0 < (2 * (m : ℝ) + 4) + z * besselRatio (m + 1) z := by positivity
    exact ne_of_gt this
  have hrec := besselPoisson_recurrence m z
  unfold cfStep
  rw [eq_div_iff hcf_den]
  unfold besselRatio
  have hcast : 2 * ((m + 1 : ℕ) : ℝ) + 3 = 2 * (m : ℝ) + 5 := by push_cast; ring
  rw [hcast]
  field_simp [hJ0, hJ1, hd3, hd5]
  nlinarith [hrec]

-- ============================================================================
-- Section 4: Alternating Continued-Fraction Enclosure (All Depths `k`, All `z > 0`)
-- ============================================================================

/-- Finite-depth Gauss continued fraction of depth `d` starting at index `m`
    with terminal seed `t`. -/
noncomputable def cfEval (m : ℕ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, t => t
  | d + 1, z, t => cfStep m z (cfEval (m + 1) d z t)

/-- Nonnegativity of `cfEval` for `0 < z` and `0 ≤ t`. -/
lemma cfEval_nonneg (m d : ℕ) {z t : ℝ} (hz : 0 < z) (ht : 0 ≤ t) :
    0 ≤ cfEval m d z t := by
  induction d generalizing m with
  | zero => exact ht
  | succ d ih =>
    simp only [cfEval, cfStep]
    have hsub : 0 ≤ cfEval (m + 1) d z t := ih (m + 1)
    have hden : 0 < (2 * (m : ℝ) + 4) + z * cfEval (m + 1) d z t := by positivity
    exact div_nonneg hz.le hden.le

/-- `cfStep m z` is strictly antitone on `[0, ∞)` for `0 < z`. -/
lemma cfStep_strictAnti_nonneg (m : ℕ) {z a b : ℝ} (hz : 0 < z) (ha : 0 ≤ a) (hab : a < b) :
    cfStep m z b < cfStep m z a := by
  unfold cfStep
  have hden_a : 0 < (2 * (m : ℝ) + 4) + z * a := by positivity
  have hlt : (2 * (m : ℝ) + 4) + z * a < (2 * (m : ℝ) + 4) + z * b := by
    nlinarith
  exact div_lt_div_of_pos_left hz hden_a hlt

/-- Exact unrolling of `besselRatio m z` to depth `d` with tail `besselRatio (m + d) z`. -/
theorem besselRatio_eq_cfEval (m d : ℕ) {z : ℝ} (hz : 0 < z) :
    besselRatio m z = cfEval m d z (besselRatio (m + d) z) := by
  induction d generalizing m with
  | zero =>
    simp [cfEval]
  | succ d ih =>
    rw [cfEval, besselRatio_eq_cfStep m hz, ih (m + 1)]
    have hidx : m + 1 + d = m + (d + 1) := by omega
    rw [hidx]

/-- Even-depth `cfEval` is strictly increasing in the tail seed, and odd-depth `cfEval`
    is strictly decreasing in the tail seed (on `[0, ∞)` for `0 < z`). -/
lemma cfEval_parity_mono (k : ℕ) {z a b : ℝ} (hz : 0 < z) (ha : 0 ≤ a) (hab : a < b) :
    (∀ m : ℕ, cfEval m (2 * k) z a < cfEval m (2 * k) z b) ∧
    (∀ m : ℕ, cfEval m (2 * k + 1) z b < cfEval m (2 * k + 1) z a) := by
  induction k with
  | zero =>
    refine ⟨fun m => by simpa [cfEval] using hab, fun m => ?_⟩
    simpa [cfEval] using cfStep_strictAnti_nonneg m hz ha hab
  | succ k ih =>
    rcases ih with ⟨_, ih_odd⟩
    have heven : ∀ m : ℕ, cfEval m (2 * (k + 1)) z a < cfEval m (2 * (k + 1)) z b := by
      intro m
      have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hidx, cfEval, cfEval]
      exact cfStep_strictAnti_nonneg m hz
        (cfEval_nonneg (m + 1) (2 * k + 1) hz (le_trans ha hab.le))
        (ih_odd (m + 1))
    refine ⟨heven, fun m => ?_⟩
    rw [cfEval, cfEval]
    exact cfStep_strictAnti_nonneg m hz
      (cfEval_nonneg (m + 1) (2 * (k + 1)) hz ha)
      (heven (m + 1))

/-- Depth-`2k` certified lower convergent for `s3Moment z 1 / s3Moment z 0`. -/
noncomputable def cfLower (k : ℕ) (z : ℝ) : ℝ :=
  cfEval 0 (2 * k) z 0

/-- Depth-`(2k+1)` certified upper convergent for `s3Moment z 1 / s3Moment z 0`. -/
noncomputable def cfUpper (k : ℕ) (z : ℝ) : ℝ :=
  cfEval 0 (2 * k + 1) z 0

/-- **Certified Alternating Lower Bound (all `k : ℕ`, all `0 < z`):**
    `cfLower k z < s3Moment z 1 / s3Moment z 0`. -/
theorem cfLower_lt_s3Moment_ratio (k : ℕ) {z : ℝ} (hz : 0 < z) :
    cfLower k z < s3Moment z 1 / s3Moment z 0 := by
  rw [← besselRatio_zero, besselRatio_eq_cfEval 0 (2 * k) hz]
  exact (cfEval_parity_mono k hz le_rfl (besselRatio_pos (0 + 2 * k) hz)).1 0

/-- **Certified Alternating Upper Bound (all `k : ℕ`, all `0 < z`):**
    `s3Moment z 1 / s3Moment z 0 < cfUpper k z`. -/
theorem s3Moment_ratio_lt_cfUpper (k : ℕ) {z : ℝ} (hz : 0 < z) :
    s3Moment z 1 / s3Moment z 0 < cfUpper k z := by
  rw [← besselRatio_zero, besselRatio_eq_cfEval 0 (2 * k + 1) hz]
  exact (cfEval_parity_mono k hz le_rfl (besselRatio_pos (0 + (2 * k + 1)) hz)).2 0

-- ============================================================================
-- Section 5: Unconditional Numerical Rational Closure at `z = 6`
-- ============================================================================

/-- Exact rational evaluation of the depth-8 lower convergent at `z = 6`:
    `cfLower 4 6 = 3012 / 3949` (≈ `0.76272474`). -/
lemma cfLower_four_six : cfLower 4 6 = (3012 / 3949 : ℝ) := by
  norm_num [cfLower, cfEval, cfStep]

/-- Exact rational evaluation of the depth-9 upper convergent at `z = 6`:
    `cfUpper 4 6 = 295503 / 387430` (≈ `0.76272617`). -/
lemma cfUpper_four_six : cfUpper 4 6 = (295503 / 387430 : ℝ) := by
  norm_num [cfUpper, cfEval, cfStep]

/-- **Headline Theorem 1 (`s3Moment_ratio_z6_enclosure`):**
    Certified rational enclosure of the continuous `S³` first-moment ratio at `z = 6`
    (width `< 1.5 × 10⁻⁶`):
    `3012 / 3949 < s3Moment 6 1 / s3Moment 6 0 < 295503 / 387430`. -/
theorem s3Moment_ratio_z6_enclosure :
    (3012 / 3949 : ℝ) < s3Moment 6 1 / s3Moment 6 0 ∧
    s3Moment 6 1 / s3Moment 6 0 < (295503 / 387430 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [← cfLower_four_six]
    exact cfLower_lt_s3Moment_ratio 4 (by norm_num)
  · rw [← cfUpper_four_six]
    exact s3Moment_ratio_lt_cfUpper 4 (by norm_num)

/-- **Headline Theorem 2 (`house_s3_z6_deg4_continuous_defect_ratio_lt_exact`):**
    Unconditional, purely numerical rational upper bound on the continuous `S³`
    Lebesgue defect probability at `z = 6, τ = 0`, combining House's lowered
    degree-4 Putinar SOS certificate (`ContinuousS3IntegralBridge`) with the
    depth-8 modified-Bessel continued-fraction lower bound:
    `s3DefectMass 6 0 / s3Moment 6 0 < 1618653 / 63184000` (≈ `0.02561808`). -/
theorem house_s3_z6_deg4_continuous_defect_ratio_lt_exact :
    s3DefectMass 6 0 / s3Moment 6 0 < (1618653 / 63184000 : ℝ) := by
  have hcol := house_s3_z6_deg4_continuous_defect_ratio_collapsed
  have hlo : (3012 / 3949 : ℝ) < s3Moment 6 1 / s3Moment 6 0 :=
    s3Moment_ratio_z6_enclosure.1
  have hD : (houseS3Z6Deg4D : ℝ) = (13974720324000000 : ℝ) := by
    norm_num [houseS3Z6Deg4D]
  rw [hD] at hcol
  linarith

/-- **Headline Theorem 3 (`house_s3_z6_deg4_continuous_defect_ratio_lt_26_1000`):**
    Clean decimal corollary: `s3DefectMass 6 0 / s3Moment 6 0 < 26 / 1000`. -/
theorem house_s3_z6_deg4_continuous_defect_ratio_lt_26_1000 :
    s3DefectMass 6 0 / s3Moment 6 0 < (26 / 1000 : ℝ) := by
  have h := house_s3_z6_deg4_continuous_defect_ratio_lt_exact
  linarith

end MathIR.YM.ContinuousS3BesselCFBridge

#print axioms MathIR.YM.ContinuousS3BesselCFBridge.besselPoisson_pos
#print axioms MathIR.YM.ContinuousS3BesselCFBridge.besselPoisson_ibp_first
#print axioms MathIR.YM.ContinuousS3BesselCFBridge.besselPoisson_ibp_second
#print axioms MathIR.YM.ContinuousS3BesselCFBridge.besselPoisson_recurrence
#print axioms MathIR.YM.ContinuousS3BesselCFBridge.besselRatio_zero
#print axioms MathIR.YM.ContinuousS3BesselCFBridge.besselRatio_eq_cfStep
#print axioms MathIR.YM.ContinuousS3BesselCFBridge.cfLower_lt_s3Moment_ratio
#print axioms MathIR.YM.ContinuousS3BesselCFBridge.s3Moment_ratio_lt_cfUpper
#print axioms MathIR.YM.ContinuousS3BesselCFBridge.s3Moment_ratio_z6_enclosure
#print axioms MathIR.YM.ContinuousS3BesselCFBridge.house_s3_z6_deg4_continuous_defect_ratio_lt_exact
#print axioms MathIR.YM.ContinuousS3BesselCFBridge.house_s3_z6_deg4_continuous_defect_ratio_lt_26_1000
