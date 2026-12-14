/-
  MathIR/Bridge/S3SchwingerDysonIntegralBridge.lean
  -------------------------------------------------
  Full Continuous `S³` (`SU(2)`) Schwinger–Dyson Integral, Modified Bessel CF
  Enclosure, and Degree-6 Certificate Lowering Bridge (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorryAx`, zero warnings, standard axioms only).

  Discharges the open obligation `P0.1-continuous-s3-integral-bridge`
  (`ContinuousS3IntegralBridgeObligation` from
  `proofs/lean/SU2DegreeSixMomentFunctionalRepair.lean`) by combining:
  1. **Continuous `S³` Measure & Schwinger–Dyson IBP Moment Recurrence**
     (reusing `MathIR.YM.ContinuousS3IntegralBridge.s3Weight`, `s3Moment`,
     `s3DefectMass`, `s3Moment_zero_pos`, `s3Moment_sd_base`, `s3Moment_sd_succ`,
     and `s3_defect_prob_le_poly_majorant` with zero duplication).
  2. **Continuous Modified Bessel Integral Family & Exact Three-Term Recurrence in `ℝ`:**
     Defines `s3BesselJ z n := ∫ x in (-1)..1, (1 - x^2)^n * s3Weight z x` and
     `s3BesselI z m := (z^m / (2m - 1)!!) * s3BesselJ z (m - 1)` (proportional to the
     modified Bessel function `I_m(z)` via Poisson's integral representation), proves
     strict positivity `0 < s3BesselI z m` for all `z > 0, m ≥ 1`, proves the exact
     three-term Bessel recurrence
       `z * s3BesselI z m = 2 * (m + 1) * s3BesselI z (m + 1) + z * s3BesselI z (m + 2)`
     for all `z : ℝ, m ≥ 1` via Fundamental Theorem of Calculus IBP on `[-1, 1]`,
     proves `s3BesselI z 1 * s3Moment z 1 = s3BesselI z 2 * s3Moment z 0`, and derives
     unconditional CF8/CF9 enclosures on the continuous first-moment ratios
     `s3Moment 6 1 / s3Moment 6 0` and `s3Moment 8 1 / s3Moment 8 0`.
  3. **Lowered Concrete Degree-6 Putinar SOS Certificates (`IntervalSOSCert`):**
     Lowers both `z6_deg6_poly` (support `[-1, 1]`, defect `[-1, 0]` via `u = 2x + 1`)
     and `z8_deg6_poly` (support `[-1, 1]`, defect `[-1, 1/4]` via `u = (8x + 3)/5`)
     from `SU2DegreeSixMomentFunctionalRepair.lean` through `checkIntervalSOS` and
     `PolynomialSOSBridge` to real pointwise majorants and continuous Lebesgue integrals.
  4. **Lowered Concrete Degree-6 Hankel & Localizing Moment Matrices (`LDLCert`):**
     Lowers the `4 × 4` Hankel and `3 × 3` `(1 - x²)`-localizing matrices of both
     `posLinearFunctional6_z6_cf8_witness` and `posLinearFunctional6_z8_cf8_witness`
     through `checkLDLCert` and `MatrixPSDBridge.checkLDLCert_sound_real_psd` to
     genuine real PSD matrices over `ℝ`.
  5. **Unconditional Numerical Continuous Lebesgue Defect-Probability Bounds:**
     - `s3_z6_deg6_continuous_defect_prob_bound`:
       `s3DefectMass 6 0 / s3Moment 6 0 ≤ 549286767 / 24795520000` (`~2.2153%`).
     - `s3_z8_deg6_continuous_defect_prob_bound`:
       `s3DefectMass 8 (1 / 4) / s3Moment 8 0 ≤ 170993971 / 6085120000` (`~2.8100%`).

  `what_it_does_not_establish`:
  - Establishes single-link `S³` (`SU(2)`) continuous Lebesgue defect-probability bounds
    at `z = 6` (`τ = 0`) and `z = 8` (`τ = 1/4`); does NOT establish multi-link lattice
    Dobrushin contraction or the 4D continuum Yang–Mills mass gap
    (`scope: "exploratory_research"`).
  - Does NOT equate `s3BesselI z m` with a power-series definition of `I_m(z)` (only the
    exact Poisson integral family satisfying the identical positivity, ratio, and
    three-term recurrence relations needed for the CF8/CF9 enclosures).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.Core.Schema
import MathIR.Bridge.MatrixPSDBridge
import MathIR.Bridge.PolynomialSOSBridge
import MathIR.YM.ContinuousS3IntegralBridge

set_option maxHeartbeats 600000

open scoped BigOperators
open MeasureTheory Set
open MathIR.Core
open MathIR.Bridge.MatrixPSD
open MathIR.Bridge.PolynomialSOS
open MathIR.YM.ContinuousS3IntegralBridge

namespace MathIR.Bridge.S3SchwingerDysonIntegral

-- ============================================================================
-- Section 1: Continuous Modified Bessel Integral Family & Exact Recurrence
-- ============================================================================

/-- Odd double factorial: `oddDoubleFact 0 = 1`, `oddDoubleFact (m + 1) = (2m + 1) * oddDoubleFact m`.
    For `m ≥ 1`, `oddDoubleFact m = (2m - 1)!!` (`1, 3, 15, 105, ...`). -/
def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 1) * oddDoubleFact m

lemma oddDoubleFact_pos (m : ℕ) : 0 < oddDoubleFact m := by
  induction m with
  | zero => decide
  | succ k ih =>
    unfold oddDoubleFact
    exact Nat.mul_pos (by omega) ih

/-- Unnormalized Poisson–Bessel integral `J_n(z) = ∫_{-1}^1 (1 - x²)^n exp(z x) √(1 - x²) dx`. -/
noncomputable def s3BesselJ (z : ℝ) (n : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ n * s3Weight z x

/-- Normalized continuous modified Bessel integral sequence (`m ≥ 1`):
    `s3BesselI z m = (z^m / (2m - 1)!!) * J_{m-1}(z) = π * I_m(z)`. -/
noncomputable def s3BesselI (z : ℝ) (m : ℕ) : ℝ :=
  (z ^ m / (oddDoubleFact m : ℝ)) * s3BesselJ z (m - 1)

lemma s3BesselJ_zero (z : ℝ) : s3BesselJ z 0 = s3Moment z 0 := by
  simp [s3BesselJ, s3Moment]

lemma s3BesselJ_pos (z : ℝ) (n : ℕ) : 0 < s3BesselJ z n := by
  unfold s3BesselJ
  have hcont : Continuous (fun x => (1 - x ^ 2) ^ n * s3Weight z x) :=
    ((continuous_const.sub (continuous_pow 2)).pow n).mul (s3Weight_continuous z)
  refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
    hcont.continuousOn ?_ ?_
  · intro x hx
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact mul_nonneg (pow_nonneg h1 n) (s3Weight_nonneg z x)
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hpos := s3Weight_pos z 0 ⟨by norm_num, by norm_num⟩
    simpa using hpos

/-- Strict positivity of `s3BesselI z m` for all `z > 0` and all `m : ℕ`. -/
theorem s3BesselI_pos {z : ℝ} (hz : 0 < z) (m : ℕ) : 0 < s3BesselI z m := by
  unfold s3BesselI
  have hden : (0 : ℝ) < (oddDoubleFact m : ℝ) := by exact_mod_cast oddDoubleFact_pos m
  exact mul_pos (div_pos (pow_pos hz m) hden) (s3BesselJ_pos z (m - 1))

private lemma hasDerivAt_one_sub_sq_pow_sqrt (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ (n + 1) * Real.sqrt (1 - t ^ 2))
      (-(((2 * n + 3 : ℕ) : ℝ)) * x * (1 - x ^ 2) ^ n * Real.sqrt (1 - x ^ 2)) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hne : 1 - x ^ 2 ≠ 0 := ne_of_gt hpos
  have hsq_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hbase : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
    have hpow2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - 2 * x ^ (2 - 1)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub hpow2
    convert hsub using 1
    ring
  have hpow : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (1 - x ^ 2) ^ n * (-2 * x)) x :=
    hbase.pow (n + 1)
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x :=
    hbase.sqrt hne
  have hprod : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ (n + 1) * Real.sqrt (1 - t ^ 2))
      ((((n + 1 : ℕ) : ℝ) * (1 - x ^ 2) ^ n * (-2 * x)) * Real.sqrt (1 - x ^ 2) +
        (1 - x ^ 2) ^ (n + 1) * ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2)))) x :=
    hpow.mul hsqrt
  convert hprod using 1
  field_simp [hsq_ne]
  rw [Real.sq_sqrt hpos.le]
  push_cast
  ring

private lemma s3Bessel_integrand_integrable (z : ℝ) (k n : ℕ) :
    IntervalIntegrable (fun x => x ^ k * (1 - x ^ 2) ^ n * s3Weight z x) volume (-1) 1 := by
  have hcont : Continuous (fun x => x ^ k * (1 - x ^ 2) ^ n * s3Weight z x) :=
    ((continuous_pow k).mul ((continuous_const.sub (continuous_pow 2)).pow n)).mul
      (s3Weight_continuous z)
  exact hcont.intervalIntegrable (-1) 1

private lemma hasDerivAt_s3Bessel_antideriv (z : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ (n + 1) * s3Weight z t)
      (z * ((1 - x ^ 2) ^ (n + 1) * s3Weight z x) -
        ((2 * n + 3 : ℕ) : ℝ) * (x * (1 - x ^ 2) ^ n * s3Weight z x)) x := by
  have h1 := hasDerivAt_one_sub_sq_pow_sqrt n hx
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (z * t)) (Real.exp (z * x) * z) x := by
    have hlin : HasDerivAt (fun t : ℝ => z * t) z x := by
      simpa using (hasDerivAt_id x).const_mul z
    exact hlin.exp
  have hprod : HasDerivAt
      (fun t : ℝ => ((1 - t ^ 2) ^ (n + 1) * Real.sqrt (1 - t ^ 2)) * Real.exp (z * t))
      ((-(((2 * n + 3 : ℕ) : ℝ)) * x * (1 - x ^ 2) ^ n * Real.sqrt (1 - x ^ 2)) * Real.exp (z * x) +
        ((1 - x ^ 2) ^ (n + 1) * Real.sqrt (1 - x ^ 2)) * (Real.exp (z * x) * z)) x :=
    h1.mul hexp
  have hFeq : (fun t : ℝ => ((1 - t ^ 2) ^ (n + 1) * Real.sqrt (1 - t ^ 2)) * Real.exp (z * t)) =
      (fun t : ℝ => (1 - t ^ 2) ^ (n + 1) * s3Weight z t) := by
    ext t; simp only [s3Weight]; ring
  rw [hFeq] at hprod
  convert hprod using 1
  simp only [s3Weight]
  push_cast
  ring

/-- First Poisson–Bessel IBP identity:
    `z * s3BesselJ z (n + 1) = (2n + 3) * ∫_{-1}^1 x * (1 - x²)^n * s3Weight z x dx`. -/
lemma s3BesselJ_ibp_first (z : ℝ) (n : ℕ) :
    z * s3BesselJ z (n + 1) =
      ((2 * n + 3 : ℕ) : ℝ) * ∫ x in (-1 : ℝ)..1, x * (1 - x ^ 2) ^ n * s3Weight z x := by
  let F : ℝ → ℝ := fun x => (1 - x ^ 2) ^ (n + 1) * s3Weight z x
  let f : ℝ → ℝ := fun x =>
    z * ((1 - x ^ 2) ^ (n + 1) * s3Weight z x) -
      ((2 * n + 3 : ℕ) : ℝ) * (x * (1 - x ^ 2) ^ n * s3Weight z x)
  have hF_cont : ContinuousOn F (Icc (-1 : ℝ) 1) := by
    have : Continuous F :=
      ((continuous_const.sub (continuous_pow 2)).pow (n + 1)).mul (s3Weight_continuous z)
    exact this.continuousOn
  have hA : IntervalIntegrable (fun x => z * ((1 - x ^ 2) ^ (n + 1) * s3Weight z x)) volume (-1) 1 := by
    simpa using (s3Bessel_integrand_integrable z 0 (n + 1)).const_mul z
  have hB : IntervalIntegrable
      (fun x => ((2 * n + 3 : ℕ) : ℝ) * (x * (1 - x ^ 2) ^ n * s3Weight z x)) volume (-1) 1 := by
    simpa using (s3Bessel_integrand_integrable z 1 n).const_mul ((2 * n + 3 : ℕ) : ℝ)
  have hftc : ∫ x in (-1 : ℝ)..1, f x = F 1 - F (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
      hF_cont (fun x hx => hasDerivAt_s3Bessel_antideriv z n hx) (hA.sub hB)
  have hzero : ∫ x in (-1 : ℝ)..1, f x = 0 := by
    rw [hftc]; simp [F]
  have hlin : ∫ x in (-1 : ℝ)..1, f x =
      z * s3BesselJ z (n + 1) -
        ((2 * n + 3 : ℕ) : ℝ) * ∫ x in (-1 : ℝ)..1, x * (1 - x ^ 2) ^ n * s3Weight z x := by
    change ∫ x in (-1 : ℝ)..1,
      ((fun x => z * ((1 - x ^ 2) ^ (n + 1) * s3Weight z x)) x -
        (fun x => ((2 * n + 3 : ℕ) : ℝ) * (x * (1 - x ^ 2) ^ n * s3Weight z x)) x) = _
    rw [intervalIntegral.integral_sub hA hB,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rfl
  linarith

/-- Second Poisson–Bessel IBP identity (differentiating `x * (1 - x²)^(n+1) * s3Weight z x`):
    `(2n + 3) * J_n(z) = (2n + 4) * J_{n+1}(z) + z * ∫_{-1}^1 x * (1 - x²)^(n+1) * s3Weight z x dx`. -/
lemma s3BesselJ_ibp_second (z : ℝ) (n : ℕ) :
    ((2 * n + 3 : ℕ) : ℝ) * s3BesselJ z n =
      ((2 * n + 4 : ℕ) : ℝ) * s3BesselJ z (n + 1) +
        z * ∫ x in (-1 : ℝ)..1, x * (1 - x ^ 2) ^ (n + 1) * s3Weight z x := by
  let F : ℝ → ℝ := fun x => x * ((1 - x ^ 2) ^ (n + 1) * s3Weight z x)
  let f : ℝ → ℝ := fun x =>
    ((2 * n + 4 : ℕ) : ℝ) * ((1 - x ^ 2) ^ (n + 1) * s3Weight z x) -
      ((2 * n + 3 : ℕ) : ℝ) * ((1 - x ^ 2) ^ n * s3Weight z x) +
      z * (x * (1 - x ^ 2) ^ (n + 1) * s3Weight z x)
  have hF_cont : ContinuousOn F (Icc (-1 : ℝ) 1) := by
    have : Continuous F :=
      continuous_id.mul (((continuous_const.sub (continuous_pow 2)).pow (n + 1)).mul (s3Weight_continuous z))
    exact this.continuousOn
  have hF_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (f x) x := by
    intro x hx
    have hprod : HasDerivAt F
        (1 * ((1 - x ^ 2) ^ (n + 1) * s3Weight z x) +
          x * (z * ((1 - x ^ 2) ^ (n + 1) * s3Weight z x) -
            ((2 * n + 3 : ℕ) : ℝ) * (x * (1 - x ^ 2) ^ n * s3Weight z x))) x :=
      (hasDerivAt_id x).mul (hasDerivAt_s3Bessel_antideriv z n hx)
    convert hprod using 1
    simp only [f]
    push_cast
    ring
  have hA : IntervalIntegrable
      (fun x => ((2 * n + 4 : ℕ) : ℝ) * ((1 - x ^ 2) ^ (n + 1) * s3Weight z x)) volume (-1) 1 := by
    simpa using (s3Bessel_integrand_integrable z 0 (n + 1)).const_mul ((2 * n + 4 : ℕ) : ℝ)
  have hB : IntervalIntegrable
      (fun x => ((2 * n + 3 : ℕ) : ℝ) * ((1 - x ^ 2) ^ n * s3Weight z x)) volume (-1) 1 := by
    simpa using (s3Bessel_integrand_integrable z 0 n).const_mul ((2 * n + 3 : ℕ) : ℝ)
  have hC : IntervalIntegrable
      (fun x => z * (x * (1 - x ^ 2) ^ (n + 1) * s3Weight z x)) volume (-1) 1 := by
    simpa using (s3Bessel_integrand_integrable z 1 (n + 1)).const_mul z
  have hftc : ∫ x in (-1 : ℝ)..1, f x = F 1 - F (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
      hF_cont hF_deriv ((hA.sub hB).add hC)
  have hzero : ∫ x in (-1 : ℝ)..1, f x = 0 := by
    rw [hftc]; simp [F]
  have hlin : ∫ x in (-1 : ℝ)..1, f x =
      ((2 * n + 4 : ℕ) : ℝ) * s3BesselJ z (n + 1) -
        ((2 * n + 3 : ℕ) : ℝ) * s3BesselJ z n +
        z * ∫ x in (-1 : ℝ)..1, x * (1 - x ^ 2) ^ (n + 1) * s3Weight z x := by
    change ∫ x in (-1 : ℝ)..1,
      (((fun x => ((2 * n + 4 : ℕ) : ℝ) * ((1 - x ^ 2) ^ (n + 1) * s3Weight z x)) x -
        (fun x => ((2 * n + 3 : ℕ) : ℝ) * ((1 - x ^ 2) ^ n * s3Weight z x)) x) +
        (fun x => z * (x * (1 - x ^ 2) ^ (n + 1) * s3Weight z x)) x) = _
    rw [intervalIntegral.integral_add (hA.sub hB) hC,
        intervalIntegral.integral_sub hA hB,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rfl
  linarith

/-- **Exact Continuous Modified Bessel Three-Term Recurrence (`s3BesselI_recurrence`):**
    For EVERY `z : ℝ` and EVERY `m ≥ 1`:
      `z * s3BesselI z m = 2 * (m + 1) * s3BesselI z (m + 1) + z * s3BesselI z (m + 2)`. -/
theorem s3BesselI_recurrence (z : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    z * s3BesselI z m =
      2 * ((m + 1 : ℕ) : ℝ) * s3BesselI z (m + 1) + z * s3BesselI z (m + 2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 := s3BesselJ_ibp_first z (n + 1)
  have h2 := s3BesselJ_ibp_second z n
  have hJ :
      ((2 * n + 5 : ℕ) : ℝ) * (((2 * n + 3 : ℕ) : ℝ) * s3BesselJ z n) =
        ((2 * n + 5 : ℕ) : ℝ) * (((2 * n + 4 : ℕ) : ℝ) * s3BesselJ z (n + 1)) +
          z * (z * s3BesselJ z (n + 2)) := by
    have hmul := congrArg (fun t => ((2 * n + 5 : ℕ) : ℝ) * t) h2
    have h1' : ((2 * (n + 1) + 3 : ℕ) : ℝ) = ((2 * n + 5 : ℕ) : ℝ) := by push_cast; ring
    rw [h1'] at h1
    linarith [hmul, congrArg (fun t => z * t) h1]
  have hdf1 : (oddDoubleFact (n + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (oddDoubleFact_pos (n + 1)).ne'
  have hdf2 : (oddDoubleFact (n + 2) : ℝ) = ((2 * n + 3 : ℕ) : ℝ) * (oddDoubleFact (n + 1) : ℝ) := by
    have : oddDoubleFact (n + 2) = (2 * (n + 1) + 1) * oddDoubleFact (n + 1) := rfl
    rw [this]; push_cast; ring
  have hdf3 : (oddDoubleFact (n + 3) : ℝ) =
      ((2 * n + 5 : ℕ) : ℝ) * (((2 * n + 3 : ℕ) : ℝ) * (oddDoubleFact (n + 1) : ℝ)) := by
    have : oddDoubleFact (n + 3) = (2 * (n + 2) + 1) * oddDoubleFact (n + 2) := rfl
    rw [this]
    have hcast25 : ((2 * (n + 2) + 1 : ℕ) : ℝ) = ((2 * n + 5 : ℕ) : ℝ) := by push_cast; ring
    rw [Nat.cast_mul, hcast25, hdf2]
  have h23_ne : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have h25_ne : ((2 * n + 5 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold s3BesselI
  have hsub1 : n + 1 - 1 = n := by omega
  have hsub2 : n + 1 + 1 - 1 = n + 1 := by omega
  have hsub3 : n + 1 + 2 - 1 = n + 2 := by omega
  rw [hsub1, hsub2, hsub3]
  change z * (z ^ (n + 1) / (oddDoubleFact (n + 1) : ℝ) * s3BesselJ z n) =
    2 * ((n + 1 + 1 : ℕ) : ℝ) * (z ^ (n + 2) / (oddDoubleFact (n + 2) : ℝ) * s3BesselJ z (n + 1)) +
    z * (z ^ (n + 3) / (oddDoubleFact (n + 3) : ℝ) * s3BesselJ z (n + 2))
  rw [hdf2, hdf3]
  field_simp [hdf1, h23_ne, h25_ne]
  have hcast : 2 * ((n + 1 + 1 : ℕ) : ℝ) = ((2 * n + 4 : ℕ) : ℝ) := by push_cast; ring
  have hJ' := congrArg (fun t => z ^ (n + 2) * t) hJ
  have hL : z * z ^ (n + 1) * s3BesselJ z n * ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 5 : ℕ) : ℝ) =
      z ^ (n + 2) * (((2 * n + 5 : ℕ) : ℝ) * (((2 * n + 3 : ℕ) : ℝ) * s3BesselJ z n)) := by ring
  have hR : 2 * ((n + 1 + 1 : ℕ) : ℝ) * z ^ (n + 2) * s3BesselJ z (n + 1) * ((2 * n + 5 : ℕ) : ℝ) +
      z * z ^ (n + 3) * s3BesselJ z (n + 2) =
      z ^ (n + 2) * (((2 * n + 5 : ℕ) : ℝ) * (((2 * n + 4 : ℕ) : ℝ) * s3BesselJ z (n + 1)) +
        z * (z * s3BesselJ z (n + 2))) := by
    rw [hcast]; ring
  rw [hL, hR]
  exact hJ'

/-- Exact ratio match between `s3BesselI z 2 / s3BesselI z 1` and `s3Moment z 1 / s3Moment z 0`. -/
theorem s3BesselI_ratio_eq_s3Moment (z : ℝ) :
    s3BesselI z 1 * s3Moment z 1 = s3BesselI z 2 * s3Moment z 0 := by
  have h1 := s3BesselJ_ibp_first z 0
  have hm1 : (∫ x in (-1 : ℝ)..1, x * (1 - x ^ 2) ^ 0 * s3Weight z x) = s3Moment z 1 := by
    simp [s3Moment]
  rw [hm1] at h1
  norm_num at h1
  have hdf1 : oddDoubleFact 1 = 1 := by decide
  have hdf2 : oddDoubleFact 2 = 3 := by decide
  unfold s3BesselI
  rw [hdf1, hdf2]
  simp only [Nat.sub_self, s3BesselJ_zero]
  norm_num
  linarith [congrArg (fun t => z * s3Moment z 0 * t) h1]

-- ============================================================================
-- Section 2: Unconditional Real Continued-Fraction Enclosures (`z = 6`, `z = 8`)
-- ============================================================================

/-- Exact integer Bessel continued-fraction tail convergent `(N, Q)` at order `m`, depth `d`
    (identical to `SU2DegreeSixMomentFunctionalRepair.besselCFTail`). -/
def besselCFTail (z : Int) : ℕ → ℕ → Int × Int
  | _, 0 => (0, 1)
  | m, d + 1 =>
    let (n', q') := besselCFTail z (m + 1) d
    (z * q', (2 * ((m : Int) + 1)) * q' + z * n')

/-- Real-valued alternating continued-fraction enclosure for any positive sequence
    satisfying the modified Bessel three-term recurrence. -/
theorem real_bessel_cf_bounds (z : Int) (I : ℕ → ℝ) (hz : 0 < z) :
    ∀ (d m : ℕ), 1 ≤ m →
      (∀ k, m ≤ k → k ≤ m + d + 1 → 0 < I k) →
      (∀ k, m ≤ k → k < m + d →
        (z : ℝ) * I k = 2 * ((k : ℝ) + 1) * I (k + 1) + (z : ℝ) * I (k + 2)) →
      (d % 2 = 0 → ((besselCFTail z m d).1 : ℝ) * I m ≤ ((besselCFTail z m d).2 : ℝ) * I (m + 1)) ∧
      (d % 2 = 1 → ((besselCFTail z m d).2 : ℝ) * I (m + 1) ≤ ((besselCFTail z m d).1 : ℝ) * I m)
  | 0, m, _, hpos, _ => by
    refine ⟨fun _ => ?_, fun h => by omega⟩
    simp only [besselCFTail, Int.cast_zero, zero_mul, Int.cast_one, one_mul]
    exact (hpos (m + 1) (by omega) (by omega)).le
  | d + 1, m, hm, hpos, hrec => by
    have ih := real_bessel_cf_bounds z I hz d (m + 1) (by omega)
      (fun k hk1 hk2 => hpos k (by omega) (by omega))
      (fun k hk1 hk2 => hrec k (by omega) (by omega))
    have hrm := hrec m (by omega) (by omega)
    have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
    let n' : ℝ := ((besselCFTail z (m + 1) d).1 : ℝ)
    let q' : ℝ := ((besselCFTail z (m + 1) d).2 : ℝ)
    constructor
    · intro heven
      have hub : q' * I (m + 2) ≤ n' * I (m + 1) := ih.2 (by omega)
      have hmul : (z : ℝ) * (q' * I (m + 2)) ≤ (z : ℝ) * (n' * I (m + 1)) :=
        mul_le_mul_of_nonneg_left hub hzR.le
      simp only [besselCFTail]
      push_cast
      change ((z : ℝ) * q') * I m ≤ (2 * ((m : ℝ) + 1) * q' + (z : ℝ) * n') * I (m + 1)
      have hL : ((z : ℝ) * q') * I m = q' * ((z : ℝ) * I m) := by ring
      rw [hL, hrm]
      linarith
    · intro hodd
      have hlb : n' * I (m + 1) ≤ q' * I (m + 2) := ih.1 (by omega)
      have hmul : (z : ℝ) * (n' * I (m + 1)) ≤ (z : ℝ) * (q' * I (m + 2)) :=
        mul_le_mul_of_nonneg_left hlb hzR.le
      simp only [besselCFTail]
      push_cast
      change (2 * ((m : ℝ) + 1) * q' + (z : ℝ) * n') * I (m + 1) ≤ ((z : ℝ) * q') * I m
      have hR : ((z : ℝ) * q') * I m = q' * ((z : ℝ) * I m) := by ring
      rw [hR, hrm]
      linarith

/-- Shared CF8/CF9 continuous moment-ratio enclosure helper for any positive integer `z`. -/
private lemma s3Moment_cf8_cf9_enclosure_of_ident
    (z loN loD hiN hiD : Int) (hz : 0 < z) (hloD : 0 < loD) (hhiD : 0 < hiD)
    (heq8 : loD * (besselCFTail z 1 8).1 = loN * (besselCFTail z 1 8).2)
    (hpos8 : 0 < (besselCFTail z 1 8).2)
    (heq9 : hiD * (besselCFTail z 1 9).1 = hiN * (besselCFTail z 1 9).2)
    (hpos9 : 0 < (besselCFTail z 1 9).2) :
    (loN : ℝ) * s3Moment (z : ℝ) 0 ≤ (loD : ℝ) * s3Moment (z : ℝ) 1 ∧
    (hiD : ℝ) * s3Moment (z : ℝ) 1 ≤ (hiN : ℝ) * s3Moment (z : ℝ) 0 := by
  have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hloDR : (0 : ℝ) < (loD : ℝ) := by exact_mod_cast hloD
  have hhiDR : (0 : ℝ) < (hiD : ℝ) := by exact_mod_cast hhiD
  have hcf8 := (real_bessel_cf_bounds z (s3BesselI (z : ℝ)) hz 8 1 (by decide)
    (fun k _ _ => s3BesselI_pos hzR k)
    (fun k hk _ => by
      have hr := s3BesselI_recurrence (z : ℝ) k hk
      push_cast at hr ⊢
      linarith)).1 (by decide)
  have hcf9 := (real_bessel_cf_bounds z (s3BesselI (z : ℝ)) hz 9 1 (by decide)
    (fun k _ _ => s3BesselI_pos hzR k)
    (fun k hk _ => by
      have hr := s3BesselI_recurrence (z : ℝ) k hk
      push_cast at hr ⊢
      linarith)).2 (by decide)
  have heq8R : (loD : ℝ) * ((besselCFTail z 1 8).1 : ℝ) = (loN : ℝ) * ((besselCFTail z 1 8).2 : ℝ) := by
    exact_mod_cast heq8
  have hpos8R : (0 : ℝ) < ((besselCFTail z 1 8).2 : ℝ) := by exact_mod_cast hpos8
  have heq9R : (hiD : ℝ) * ((besselCFTail z 1 9).1 : ℝ) = (hiN : ℝ) * ((besselCFTail z 1 9).2 : ℝ) := by
    exact_mod_cast heq9
  have hpos9R : (0 : ℝ) < ((besselCFTail z 1 9).2 : ℝ) := by exact_mod_cast hpos9
  have hI1_pos : 0 < s3BesselI (z : ℝ) 1 := s3BesselI_pos hzR 1
  have hm0_pos : 0 < s3Moment (z : ℝ) 0 := s3Moment_zero_pos (z : ℝ)
  have hrat := s3BesselI_ratio_eq_s3Moment (z : ℝ)
  have h8I : (loN : ℝ) * s3BesselI (z : ℝ) 1 ≤ (loD : ℝ) * s3BesselI (z : ℝ) 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hcf8 hloDR.le]
  have h9I : (hiD : ℝ) * s3BesselI (z : ℝ) 2 ≤ (hiN : ℝ) * s3BesselI (z : ℝ) 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hcf9 hhiDR.le]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right h8I hm0_pos.le, hrat],
         by nlinarith [mul_le_mul_of_nonneg_right h9I hm0_pos.le, hrat]⟩

/-- **Unconditional Continuous CF8/CF9 Enclosure at `z = 6`:**
    `3012 / 3949 ≤ s3Moment 6 1 / s3Moment 6 0 ≤ 295503 / 387430`. -/
theorem s3Moment_z6_cf8_cf9_enclosure :
    (3012 : ℝ) * s3Moment 6 0 ≤ (3949 : ℝ) * s3Moment 6 1 ∧
    (387430 : ℝ) * s3Moment 6 1 ≤ (295503 : ℝ) * s3Moment 6 0 := by
  simpa using s3Moment_cf8_cf9_enclosure_of_ident 6 3012 3949 295503 387430
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Unconditional Continuous CF8/CF9 Enclosure at `z = 8`:**
    `45702 / 55787 ≤ s3Moment 8 1 / s3Moment 8 0 ≤ 262894 / 320895`. -/
theorem s3Moment_z8_cf8_cf9_enclosure :
    (45702 : ℝ) * s3Moment 8 0 ≤ (55787 : ℝ) * s3Moment 8 1 ∧
    (320895 : ℝ) * s3Moment 8 1 ≤ (262894 : ℝ) * s3Moment 8 0 := by
  simpa using s3Moment_cf8_cf9_enclosure_of_ident 8 45702 55787 262894 320895
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- ============================================================================
-- Section 3: Exact Degree-6 Schwinger–Dyson Collapse in Mathlib `ℝ`
-- ============================================================================

/-- Exact 5-step Schwinger–Dyson collapse of `s3Moment z 2 .. s3Moment z 6` at `z = 6`. -/
lemma s3Moment_z6_deg6_collapse :
    s3Moment 6 2 = s3Moment 6 0 - (1 / 2 : ℝ) * s3Moment 6 1 ∧
    s3Moment 6 3 = -(1 / 2 : ℝ) * s3Moment 6 0 + (4 / 3 : ℝ) * s3Moment 6 1 ∧
    s3Moment 6 4 = (17 / 12 : ℝ) * s3Moment 6 0 - (23 / 18 : ℝ) * s3Moment 6 1 ∧
    s3Moment 6 5 = -(17 / 12 : ℝ) * s3Moment 6 0 + (85 / 36 : ℝ) * s3Moment 6 1 ∧
    s3Moment 6 6 = (197 / 72 : ℝ) * s3Moment 6 0 - (679 / 216 : ℝ) * s3Moment 6 1 := by
  have h2 := s3Moment_sd_base 6
  have h3 := s3Moment_sd_succ 6 0
  have h4 := s3Moment_sd_succ 6 1
  have h5 := s3Moment_sd_succ 6 2
  have h6 := s3Moment_sd_succ 6 3
  norm_num at h3 h4 h5 h6
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Exact 5-step Schwinger–Dyson collapse of `s3Moment z 2 .. s3Moment z 6` at `z = 8`. -/
lemma s3Moment_z8_deg6_collapse :
    s3Moment 8 2 = s3Moment 8 0 - (3 / 8 : ℝ) * s3Moment 8 1 ∧
    s3Moment 8 3 = -(3 / 8 : ℝ) * s3Moment 8 0 + (19 / 16 : ℝ) * s3Moment 8 1 ∧
    s3Moment 8 4 = (79 / 64 : ℝ) * s3Moment 8 0 - (111 / 128 : ℝ) * s3Moment 8 1 ∧
    s3Moment 8 5 = -(237 / 256 : ℝ) * s3Moment 8 0 + (869 / 512 : ℝ) * s3Moment 8 1 ∧
    s3Moment 8 6 = (3803 / 2048 : ℝ) * s3Moment 8 0 - (7203 / 4096 : ℝ) * s3Moment 8 1 := by
  have h2 := s3Moment_sd_base 8
  have h3 := s3Moment_sd_succ 8 0
  have h4 := s3Moment_sd_succ 8 1
  have h5 := s3Moment_sd_succ 8 2
  have h6 := s3Moment_sd_succ 8 3
  norm_num at h3 h4 h5 h6
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Helper expanding the continuous `S³` integral of any degree-6 `IntPoly` into `s3Moment z 0..6`. -/
lemma s3_integral_deg6_poly (z : ℝ) (c0 c1 c2 c3 c4 c5 c6 : Int) :
    (∫ x in (-1 : ℝ)..1,
      Polynomial.eval x (interpPolyR [c0, c1, c2, c3, c4, c5, c6]) * s3Weight z x) =
      (c0 : ℝ) * s3Moment z 0 + (c1 : ℝ) * s3Moment z 1 + (c2 : ℝ) * s3Moment z 2 +
      (c3 : ℝ) * s3Moment z 3 + (c4 : ℝ) * s3Moment z 4 + (c5 : ℝ) * s3Moment z 5 +
      (c6 : ℝ) * s3Moment z 6 := by
  have hpt : ∀ x : ℝ,
      Polynomial.eval x (interpPolyR [c0, c1, c2, c3, c4, c5, c6]) * s3Weight z x =
        (c0 : ℝ) * (x ^ 0 * s3Weight z x) + (c1 : ℝ) * (x ^ 1 * s3Weight z x) +
        (c2 : ℝ) * (x ^ 2 * s3Weight z x) + (c3 : ℝ) * (x ^ 3 * s3Weight z x) +
        (c4 : ℝ) * (x ^ 4 * s3Weight z x) + (c5 : ℝ) * (x ^ 5 * s3Weight z x) +
        (c6 : ℝ) * (x ^ 6 * s3Weight z x) := by
    intro x
    simp only [eval_interpPolyR_cons, eval_interpPolyR_nil]
    ring
  simp_rw [hpt]
  have i0 := (s3Moment_integrable z 0 (-1) 1).const_mul (c0 : ℝ)
  have i1 := (s3Moment_integrable z 1 (-1) 1).const_mul (c1 : ℝ)
  have i2 := (s3Moment_integrable z 2 (-1) 1).const_mul (c2 : ℝ)
  have i3 := (s3Moment_integrable z 3 (-1) 1).const_mul (c3 : ℝ)
  have i4 := (s3Moment_integrable z 4 (-1) 1).const_mul (c4 : ℝ)
  have i5 := (s3Moment_integrable z 5 (-1) 1).const_mul (c5 : ℝ)
  have i6 := (s3Moment_integrable z 6 (-1) 1).const_mul (c6 : ℝ)
  rw [intervalIntegral.integral_add (((((i0.add i1).add i2).add i3).add i4).add i5) i6,
      intervalIntegral.integral_add ((((i0.add i1).add i2).add i3).add i4) i5,
      intervalIntegral.integral_add (((i0.add i1).add i2).add i3) i4,
      intervalIntegral.integral_add ((i0.add i1).add i2) i3,
      intervalIntegral.integral_add (i0.add i1) i2,
      intervalIntegral.integral_add i0 i1,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rfl

-- ============================================================================
-- Section 4: Lowered Degree-6 Putinar SOS Certificates (`IntervalSOSCert`)
-- ============================================================================

/-- Exact `z = 6` degree-6 denominator `D` from `SU2DegreeSixMomentFunctionalRepair.z6_deg6_D`. -/
def s3Z6Deg6D : Int := 1925397246339421064351082387822927394938931200000

/-- Exact `z = 6` degree-6 SOS majorant `P(x)` on `[-1, 1]` from `z6_deg6_poly`. -/
def s3Z6Deg6Poly : IntPoly :=
  [1925878595651005919617170158419883126787665932800,
   -11595945590734955787687437565962058101944080518400,
   23914155823502986902139574912656191842914627603200,
   -13809911749369497584058138426659946740199484032000,
   -16008474730033324011914030628255251959295376096000,
   24296828526212946838679352537235998662658740179200,
   -8721327501950200138611271560942427501300256236800]

/-- Unit-interval `IntervalSOSCert` for `s3Z6Deg6Poly ≥ 0` on `[-1, 1]`. -/
def s3Z6Deg6SuppCert : IntervalSOSCert where
  c := 1
  c_pos := by decide
  radius := 1
  sqTerms :=
    [(940135374189170441577676947179163767060025, [128, -491, 630, -262]),
     (88968995380824306007161630280984552575, [0, 10567, -12974, 4990]),
     (1397304467330737566738244009320984384, [0, 0, 8150, 4181]),
     (373813512926189594219143809911909914552675776, [0, 0, 0, 1])]
  bndTerms :=
    [(30319306600205043215405051458536901532800, [7938, -23845, 17024]),
     (8038418420967454057851702491790896000, [0, 18859, -10346]),
     (577675325791400882197598595943532474278233600, [0, 0, 1])]

/-- Shifted defect polynomial `Q_def(u) = 64 * (P((u - 1) / 2) - D)` for `u = 2x + 1 ∈ [-1, 1]`. -/
def s3Z6Deg6DefShiftedPoly : IntPoly :=
  [742857968955954397186099826296334236844960272416000,
   -916329281286118254682774076765524137017151319910400,
   -286895501413395982687064338394644641544346015020800,
   806019422248840143063971864602372980706310073600000,
   -437822096711515766513618721299517406983272749728000,
   100921622064127094509026334440126562333119017779200,
   -8721327501950200138611271560942427501300256236800]

/-- Unit-interval `IntervalSOSCert` for `s3Z6Deg6DefShiftedPoly ≥ 0` on `[-1, 1]`. -/
def s3Z6Deg6DefShiftedCert : IntervalSOSCert where
  c := 1
  c_pos := by decide
  radius := 1
  sqTerms :=
    [(120337327896213816521942649238932962183683200, [-40, 24, 44, -12]),
     (1118761357494805988322589080250020566400, [-296820, 111712, 236784, -51676]),
     (747427994846507724795402819840, [3226610528, -3692571994, -2294687596, 2760649062]),
     (1149547806405117991882591142372966494296599040, [-1, 3, -3, 1])]
  bndTerms :=
    [(4991282602136660508179043498991391865600, [342200, -205036, 55712]),
     (106277183302867038738325057881600, [-698369928, 833162714, -134792786]),
     (604023946668589854748541545159389804404448000, [1, -2, 1])]

/-- Exact `z = 8` degree-6 denominator `D` from `SU2DegreeSixMomentFunctionalRepair.z8_deg6_D`. -/
def s3Z8Deg6D : Int := 1556299525689590341016303053448640053461908610051325499801600000

/-- Exact `z = 8` degree-6 SOS majorant `P(x)` on `[-1, 1]` from `z8_deg6_poly`. -/
def s3Z8Deg6Poly : IntPoly :=
  [5132773104444624544068080989214455436320715965237399706189414400,
   -18477555193631083721301312077832341194739875449986874827769446400,
   13682547720621278080931925610686660920022064337774676858958848000,
   17818705516302431210371691532048943482107110576850458998212812800,
   -23370220461877911155569471561581923632812421327479793471692595200,
   -358970212472339572095041651172012882331323357837151047313612800,
   5592367808124831691649457984686006952108685851643181767849574400]

/-- Unit-interval `IntervalSOSCert` for `s3Z8Deg6Poly ≥ 0` on `[-1, 1]`. -/
def s3Z8Deg6SuppCert : IntervalSOSCert where
  c := 1
  c_pos := by decide
  radius := 1
  sqTerms :=
    [(2342110726194369294139626714613749710606207200673200, [1297824, -2055488, -1038336, 1883200]),
     (21941948304875097046744264991696552279131400, [0, 1707859808, -4214686320, 2591426816]),
     (421813052887327268863057518748327762950, [0, 0, 151898502368, -103174913984]),
     (166216789792120268667166000533908013639406562943671726850, [0, 0, 0, 64])]
  bndTerms :=
    [(124453304582070141450928058518951650197256397560043200, [97696, -245984, 151728]),
     (78799084816506619042930310103016478162093484802560, [0, 202160, -100336]),
     (1694510265172904624700261796789544373356134378937593919040, [0, 0, 16])]

/-- Shifted defect polynomial `Q_def(u) = 262144 * (P((5u - 3) / 8) - D)` for `u = (8x + 3) / 5 ∈ [-1, 1]`. -/
def s3Z8Deg6DefShiftedPoly : IntPoly :=
  [2895659781050281865387798774931406649989732327118580974153225515008000,
   -2715954041148416676785613957467081020339891453657437117926547554304000,
   -2481556473147374624261607489430276255987280158892432319437604311040000,
   2974146171212698367723565365391210422927692127165231185580037734400000,
   -436030018729158304332727721167494142553477232529011948656875008000000,
   -323544944518830271957658052917888213114396663100857750624378880000000,
   87380747001950495182022781010718858626698216431924715122649600000000]

/-- Unit-interval `IntervalSOSCert` for `s3Z8Deg6DefShiftedPoly ≥ 0` on `[-1, 1]`. -/
def s3Z8Deg6DefShiftedCert : IntervalSOSCert where
  c := 1
  c_pos := by decide
  radius := 1
  sqTerms :=
    [(10351894586123042225634354911136644181893629624858650, [292001984, -115188160, -238616000, 61816000]),
     (4372836512087958705013164649251450029904571175, [-94074591168, 166435565760, 67560798400, -139391832000]),
     (6748842196691018060030678537769919975066495, [145774096704, -357872147520, -21876980800, 355670856000]),
     (160927685368863046025859859127431410678402440428332009720, [-1728, 8640, -14400, 8000])]
  bndTerms :=
    [(55080047677173216663600675919017053318192843366188800, [186610720, -84233600, 14460000]),
     (75820782362130680090215153341591738494005423872, [-26980175040, 35304836800, 16103536000]),
     (426612418551388472376220000338930119533505043030907453236768, [1440, -4800, 4000])]

theorem s3Z6Deg6_certs_accepted :
    checkIntervalSOS s3Z6Deg6Poly s3Z6Deg6SuppCert = true ∧
    checkIntervalSOS s3Z6Deg6DefShiftedPoly s3Z6Deg6DefShiftedCert = true := by
  decide

theorem s3Z8Deg6_certs_accepted :
    checkIntervalSOS s3Z8Deg6Poly s3Z8Deg6SuppCert = true ∧
    checkIntervalSOS s3Z8Deg6DefShiftedPoly s3Z8Deg6DefShiftedCert = true := by
  decide

private lemma eval_s3Z6Deg6DefShifted_eq (x : ℝ) :
    Polynomial.eval (2 * x + 1) (interpPolyR s3Z6Deg6DefShiftedPoly) =
      64 * (Polynomial.eval x (interpPolyR s3Z6Deg6Poly) - (s3Z6Deg6D : ℝ)) := by
  simp only [s3Z6Deg6DefShiftedPoly, s3Z6Deg6Poly, s3Z6Deg6D,
    eval_interpPolyR_cons, eval_interpPolyR_nil]
  push_cast
  ring

private lemma eval_s3Z8Deg6DefShifted_eq (x : ℝ) :
    Polynomial.eval ((8 / 5 : ℝ) * x + (3 / 5 : ℝ)) (interpPolyR s3Z8Deg6DefShiftedPoly) =
      262144 * (Polynomial.eval x (interpPolyR s3Z8Deg6Poly) - (s3Z8Deg6D : ℝ)) := by
  simp only [s3Z8Deg6DefShiftedPoly, s3Z8Deg6Poly, s3Z8Deg6D,
    eval_interpPolyR_cons, eval_interpPolyR_nil]
  push_cast
  ring

/-- Lowered real pointwise majorant bounds for `z = 6` degree-6 certificate on `[-1, 1]` and `[-1, 0]`. -/
theorem s3_z6_deg6_sos_real_sound :
    (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ Polynomial.eval x (interpPolyR s3Z6Deg6Poly)) ∧
    (∀ x ∈ Icc (-1 : ℝ) 0, (s3Z6Deg6D : ℝ) ≤ Polynomial.eval x (interpPolyR s3Z6Deg6Poly)) := by
  have ⟨hSupp, hDef⟩ := s3Z6Deg6_certs_accepted
  exact ⟨checkIntervalSOS_unit_sound_real s3Z6Deg6Poly s3Z6Deg6SuppCert hSupp rfl,
    checkIntervalSOS_shifted_lower_bound
      s3Z6Deg6Poly s3Z6Deg6DefShiftedPoly s3Z6Deg6DefShiftedCert
      (-1) 0 2 1 (s3Z6Deg6D : ℝ) 64 hDef rfl (by norm_num)
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      eval_s3Z6Deg6DefShifted_eq⟩

/-- Lowered real pointwise majorant bounds for `z = 8` degree-6 certificate on `[-1, 1]` and `[-1, 1/4]`. -/
theorem s3_z8_deg6_sos_real_sound :
    (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ Polynomial.eval x (interpPolyR s3Z8Deg6Poly)) ∧
    (∀ x ∈ Icc (-1 : ℝ) (1 / 4), (s3Z8Deg6D : ℝ) ≤ Polynomial.eval x (interpPolyR s3Z8Deg6Poly)) := by
  have ⟨hSupp, hDef⟩ := s3Z8Deg6_certs_accepted
  exact ⟨checkIntervalSOS_unit_sound_real s3Z8Deg6Poly s3Z8Deg6SuppCert hSupp rfl,
    checkIntervalSOS_shifted_lower_bound
      s3Z8Deg6Poly s3Z8Deg6DefShiftedPoly s3Z8Deg6DefShiftedCert
      (-1) (1 / 4) (8 / 5) (3 / 5) (s3Z8Deg6D : ℝ) 262144 hDef rfl (by norm_num)
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      eval_s3Z8Deg6DefShifted_eq⟩

-- ============================================================================
-- Section 5: Lowered Degree-6 Moment Matrices via `LDLCert` (`MatrixPSDBridge`)
-- ============================================================================

/-- `4 × 4` Hankel matrix of `posLinearFunctional6_z6_cf8_witness` (`m0..m6` over `den = 31592`). -/
def s3Z6Deg6HankelMat4 : RatMat 4 4 where
  entries i j :=
    match i.1 + j.1 with
    | 0 => 31592 | 1 => 24096 | 2 => 19544 | 3 => 16332
    | 4 => 13966 | 5 => 12138 | 6 => 10693 | _ => 0
  den := 31592
  den_pos := by decide

/-- Exact cleared-integer `LDL^T` certificate for `s3Z6Deg6HankelMat4`. -/
def s3Z6Deg6HankelCert4 : LDLCert 4 where
  scale := 172689088001192048
  scale_pos := by decide
  L i j :=
    match i.1, j.1 with
    | 0, 0 => 7898 | 0, 1 => 0       | 0, 2 => 0         | 0, 3 => 0
    | 1, 0 => 6024 | 1, 1 => 2301052 | 1, 2 => 0         | 1, 3 => 0
    | 2, 0 => 4886 | 2, 1 => 2814270 | 2, 2 => 76017104  | 2, 3 => 0
    | 3, 0 => 4083 | 3, 1 => 2979875 | 3, 2 => 108511257 | 3, 3 => 1
    | _, _ => 0
  D k :=
    match k.1 with
    | 0 => 87459654596704 | 1 => 38008552 | 2 => 3949 | 3 => 4533132588112320907
    | _ => 0

/-- `3 × 3` `(1 - x²)`-localizing matrix of `posLinearFunctional6_z6_cf8_witness`. -/
def s3Z6Deg6LocMat3 : RatMat 3 3 where
  entries i j :=
    match i.1 + j.1 with
    | 0 => 12048 | 1 => 7764 | 2 => 5578 | 3 => 4194 | 4 => 3273 | _ => 0
  den := 31592
  den_pos := by decide

/-- Exact cleared-integer `LDL^T` certificate for `s3Z6Deg6LocMat3`. -/
def s3Z6Deg6LocCert3 : LDLCert 3 where
  scale := 434484012
  scale_pos := by decide
  L i j :=
    match i.1, j.1 with
    | 0, 0 => 6024 | 0, 1 => 0      | 0, 2 => 0
    | 1, 0 => 3882 | 1, 1 => 288502 | 1, 2 => 0
    | 2, 0 => 2789 | 2, 1 => 300905 | 2, 2 => 1
    | _, _ => 0
  D k :=
    match k.1 with
    | 0 => 144251 | 1 => 3 | 2 => 28375281430 | _ => 0

/-- `4 × 4` Hankel matrix of `posLinearFunctional6_z8_cf8_witness` (`m0..m6` over `den = 3570368`). -/
def s3Z8Deg6HankelMat4 : RatMat 4 4 where
  entries i j :=
    match i.1 + j.1 with
    | 0 => 3570368 | 1 => 2924928 | 2 => 2473520 | 3 => 2134464
    | 4 => 1870712 | 5 => 1659000 | 6 => 1486319 | _ => 0
  den := 3570368
  den_pos := by decide

/-- Exact cleared-integer `LDL^T` certificate for `s3Z8Deg6HankelMat4`. -/
def s3Z8Deg6HankelCert4 : LDLCert 4 where
  scale := 2032006244252298254050139
  scale_pos := by decide
  L i j :=
    match i.1, j.1 with
    | 0, 0 => 223148 | 0, 1 => 0         | 0, 2 => 0            | 0, 3 => 0
    | 1, 0 => 182808 | 1, 1 => 539400098 | 1, 2 => 0            | 1, 3 => 0
    | 2, 0 => 154595 | 2, 1 => 753816516 | 2, 2 => 135055105153 | 2, 3 => 0
    | 3, 0 => 133404 | 3, 1 => 851517077 | 3, 2 => 216037916418 | 3, 3 => 1
    | _, _ => 0
  D k :=
    match k.1 with
    | 0 => 145697473909857009988 | 1 => 540220420612 | 2 => 669444 | 3 => 4337571437726205323859412929
    | _ => 0

/-- `3 × 3` `(1 - x²)`-localizing matrix of `posLinearFunctional6_z8_cf8_witness`. -/
def s3Z8Deg6LocMat3 : RatMat 3 3 where
  entries i j :=
    match i.1 + j.1 with
    | 0 => 1096848 | 1 => 790464 | 2 => 602808 | 3 => 475464 | 4 => 384393 | _ => 0
  den := 3570368
  den_pos := by decide

/-- Exact cleared-integer `LDL^T` certificate for `s3Z8Deg6LocMat3`. -/
def s3Z8Deg6LocCert3 : LDLCert 3 where
  scale := 240381239223
  scale_pos := by decide
  L i j :=
    match i.1, j.1 with
    | 0, 0 => 45702 | 0, 1 => 0        | 0, 2 => 0
    | 1, 0 => 32936 | 1, 1 => 31558519 | 1, 2 => 0
    | 2, 0 => 25117 | 2, 1 => 39074405 | 2, 2 => 1
    | _, _ => 0
  D k :=
    match k.1 with
    | 0 => 126234076 | 1 => 8 | 2 => 549897816948075 | _ => 0

/-- Lowered real PSD soundness of the concrete degree-6 Hankel (`4 × 4`) and localizing (`3 × 3`)
    moment matrices at `z = 6` and `z = 8` via `LDLCert`. -/
theorem s3_deg6_moment_matrices_real_psd :
    (∀ x : Fin 4 → ℝ, 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, x i * interpR s3Z6Deg6HankelMat4 i j * x j) ∧
    (∀ x : Fin 3 → ℝ, 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, x i * interpR s3Z6Deg6LocMat3 i j * x j) ∧
    (∀ x : Fin 4 → ℝ, 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, x i * interpR s3Z8Deg6HankelMat4 i j * x j) ∧
    (∀ x : Fin 3 → ℝ, 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, x i * interpR s3Z8Deg6LocMat3 i j * x j) := by
  have h1 : checkLDLCert s3Z6Deg6HankelMat4 s3Z6Deg6HankelCert4 = true := by decide
  have h2 : checkLDLCert s3Z6Deg6LocMat3 s3Z6Deg6LocCert3 = true := by decide
  have h3 : checkLDLCert s3Z8Deg6HankelMat4 s3Z8Deg6HankelCert4 = true := by decide
  have h4 : checkLDLCert s3Z8Deg6LocMat3 s3Z8Deg6LocCert3 = true := by decide
  exact ⟨checkLDLCert_sound_real_psd _ _ h1,
         checkLDLCert_sound_real_psd _ _ h2,
         checkLDLCert_sound_real_psd _ _ h3,
         checkLDLCert_sound_real_psd _ _ h4⟩

-- ============================================================================
-- Section 6: Headline Unconditional Continuous Lebesgue Defect-Probability Bounds
-- ============================================================================

/-- **Headline Theorem 1 (`s3_z6_deg6_continuous_defect_prob_bound`):**
    UNCONDITIONAL continuous `S³` Lebesgue defect-probability bound at `z = 6, τ = 0`:
      `(∫_{-1}^0 exp(6x) √(1 - x²) dx) / (∫_{-1}^1 exp(6x) √(1 - x²) dx) ≤ 549286767 / 24795520000`
    (`≈ 2.2153%`), proved directly from:
    1. Continuous `MeasureIndicatorExtension` (`s3_defect_prob_ratio_le_poly_majorant`),
    2. Lowered degree-6 `IntervalSOSCert` (`s3_z6_deg6_sos_real_sound`),
    3. Continuous 5-step Schwinger–Dyson IBP collapse (`s3Moment_z6_deg6_collapse`),
    4. Continuous modified Bessel CF9 upper enclosure (`s3Moment_z6_cf8_cf9_enclosure`). -/
theorem s3_z6_deg6_continuous_defect_prob_bound :
    s3DefectMass 6 0 / s3Moment 6 0 ≤ (549286767 : ℝ) / 24795520000 := by
  have ⟨hSupp, hDef⟩ := s3_z6_deg6_sos_real_sound
  have hD_pos : (0 : ℝ) < (s3Z6Deg6D : ℝ) := by norm_num [s3Z6Deg6D]
  have hm0_pos : 0 < s3Moment 6 0 := s3Moment_zero_pos 6
  have hdom := s3_defect_prob_ratio_le_poly_majorant 6 0 (s3Z6Deg6D : ℝ) hD_pos
    ⟨by norm_num, by norm_num⟩ (interpPolyR s3Z6Deg6Poly) hSupp hDef
  have hint :
      (∫ x in (-1 : ℝ)..1, Polynomial.eval x (interpPolyR s3Z6Deg6Poly) * s3Weight 6 x) =
        (1925878595651005919617170158419883126787665932800 : ℝ) * s3Moment 6 0 +
        (-11595945590734955787687437565962058101944080518400 : ℝ) * s3Moment 6 1 +
        (23914155823502986902139574912656191842914627603200 : ℝ) * s3Moment 6 2 +
        (-13809911749369497584058138426659946740199484032000 : ℝ) * s3Moment 6 3 +
        (-16008474730033324011914030628255251959295376096000 : ℝ) * s3Moment 6 4 +
        (24296828526212946838679352537235998662658740179200 : ℝ) * s3Moment 6 5 +
        (-8721327501950200138611271560942427501300256236800 : ℝ) * s3Moment 6 6 := by
    simpa [s3Z6Deg6Poly] using s3_integral_deg6_poly 6
      1925878595651005919617170158419883126787665932800
      (-11595945590734955787687437565962058101944080518400)
      23914155823502986902139574912656191842914627603200
      (-13809911749369497584058138426659946740199484032000)
      (-16008474730033324011914030628255251959295376096000)
      24296828526212946838679352537235998662658740179200
      (-8721327501950200138611271560942427501300256236800)
  rcases s3Moment_z6_deg6_collapse with ⟨h2, h3, h4, h5, h6⟩
  have hcf9 := s3Moment_z6_cf8_cf9_enclosure.2
  rw [hint, h2, h3, h4, h5, h6] at hdom
  refine le_trans hdom ?_
  rw [div_le_div_iff₀ (mul_pos hD_pos hm0_pos) (by norm_num : (0 : ℝ) < 24795520000)]
  norm_num [s3Z6Deg6D] at *
  linarith

/-- **Headline Theorem 2 (`s3_z8_deg6_continuous_defect_prob_bound`):**
    UNCONDITIONAL continuous `S³` Lebesgue defect-probability bound at `z = 8, τ = 1/4`:
      `(∫_{-1}^{1/4} exp(8x) √(1 - x²) dx) / (∫_{-1}^1 exp(8x) √(1 - x²) dx) ≤ 170993971 / 6085120000`
    (`≈ 2.8100%`), proved directly from the continuous `MeasureIndicatorExtension`,
    lowered degree-6 `IntervalSOSCert`, continuous 5-step Schwinger–Dyson IBP collapse,
    and continuous modified Bessel CF9 upper enclosure. -/
theorem s3_z8_deg6_continuous_defect_prob_bound :
    s3DefectMass 8 (1 / 4) / s3Moment 8 0 ≤ (170993971 : ℝ) / 6085120000 := by
  have ⟨hSupp, hDef⟩ := s3_z8_deg6_sos_real_sound
  have hD_pos : (0 : ℝ) < (s3Z8Deg6D : ℝ) := by norm_num [s3Z8Deg6D]
  have hm0_pos : 0 < s3Moment 8 0 := s3Moment_zero_pos 8
  have hdom := s3_defect_prob_ratio_le_poly_majorant 8 (1 / 4) (s3Z8Deg6D : ℝ) hD_pos
    ⟨by norm_num, by norm_num⟩ (interpPolyR s3Z8Deg6Poly) hSupp hDef
  have hint :
      (∫ x in (-1 : ℝ)..1, Polynomial.eval x (interpPolyR s3Z8Deg6Poly) * s3Weight 8 x) =
        (5132773104444624544068080989214455436320715965237399706189414400 : ℝ) * s3Moment 8 0 +
        (-18477555193631083721301312077832341194739875449986874827769446400 : ℝ) * s3Moment 8 1 +
        (13682547720621278080931925610686660920022064337774676858958848000 : ℝ) * s3Moment 8 2 +
        (17818705516302431210371691532048943482107110576850458998212812800 : ℝ) * s3Moment 8 3 +
        (-23370220461877911155569471561581923632812421327479793471692595200 : ℝ) * s3Moment 8 4 +
        (-358970212472339572095041651172012882331323357837151047313612800 : ℝ) * s3Moment 8 5 +
        (5592367808124831691649457984686006952108685851643181767849574400 : ℝ) * s3Moment 8 6 := by
    simpa [s3Z8Deg6Poly] using s3_integral_deg6_poly 8
      5132773104444624544068080989214455436320715965237399706189414400
      (-18477555193631083721301312077832341194739875449986874827769446400)
      13682547720621278080931925610686660920022064337774676858958848000
      17818705516302431210371691532048943482107110576850458998212812800
      (-23370220461877911155569471561581923632812421327479793471692595200)
      (-358970212472339572095041651172012882331323357837151047313612800)
      5592367808124831691649457984686006952108685851643181767849574400
  rcases s3Moment_z8_deg6_collapse with ⟨h2, h3, h4, h5, h6⟩
  have hcf9 := s3Moment_z8_cf8_cf9_enclosure.2
  rw [hint, h2, h3, h4, h5, h6] at hdom
  refine le_trans hdom ?_
  rw [div_le_div_iff₀ (mul_pos hD_pos hm0_pos) (by norm_num : (0 : ℝ) < 6085120000)]
  norm_num [s3Z8Deg6D] at *
  linarith

end MathIR.Bridge.S3SchwingerDysonIntegral

#print axioms MathIR.Bridge.S3SchwingerDysonIntegral.s3BesselI_pos
#print axioms MathIR.Bridge.S3SchwingerDysonIntegral.s3BesselI_recurrence
#print axioms MathIR.Bridge.S3SchwingerDysonIntegral.s3BesselI_ratio_eq_s3Moment
#print axioms MathIR.Bridge.S3SchwingerDysonIntegral.s3Moment_z6_cf8_cf9_enclosure
#print axioms MathIR.Bridge.S3SchwingerDysonIntegral.s3Moment_z8_cf8_cf9_enclosure
#print axioms MathIR.Bridge.S3SchwingerDysonIntegral.s3_z6_deg6_sos_real_sound
#print axioms MathIR.Bridge.S3SchwingerDysonIntegral.s3_z8_deg6_sos_real_sound
#print axioms MathIR.Bridge.S3SchwingerDysonIntegral.s3_deg6_moment_matrices_real_psd
#print axioms MathIR.Bridge.S3SchwingerDysonIntegral.s3_z6_deg6_continuous_defect_prob_bound
#print axioms MathIR.Bridge.S3SchwingerDysonIntegral.s3_z8_deg6_continuous_defect_prob_bound
