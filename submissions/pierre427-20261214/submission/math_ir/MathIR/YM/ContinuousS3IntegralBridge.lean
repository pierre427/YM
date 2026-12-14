/-
  MathIR/YM/ContinuousS3IntegralBridge.lean
  -----------------------------------------
  Continuous `S³` (`SU(2)`) Single-Link Integral Bridge (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorryAx`, zero warnings, standard axioms only).

  Addresses the open obligation `P0.1-continuous-s3-integral-bridge`
  (`ContinuousS3IntegralBridgeObligation` from
  `proofs/lean/SU2DegreeSixMomentFunctionalRepair.lean`) by formalizing the
  continuous `S³` single-link measure `exp(z x) √(1 - x²) dx` on `[-1, 1]`
  directly in Mathlib Lebesgue interval integration:

  What this module establishes (proved in Lean with Mathlib):
  1. **Continuous `S³` Density & Moments (`s3Weight`, `s3Moment`, `s3DefectMass`):**
     - `s3Weight z x := Real.exp (z * x) * Real.sqrt (1 - x ^ 2)` is continuous
       on `ℝ`, nonnegative everywhere, and strictly positive on `(-1, 1)`.
     - `0 < s3Moment z 0` for every real `z : ℝ` (`s3Moment_zero_pos`).
  2. **Exact Continuous Schwinger–Dyson IBP Moment Recurrence (all `k : ℕ`, all `z : ℝ`):**
     - Proved via the Fundamental Theorem of Calculus on `[-1, 1]` applied to
       `F_k(x) = x^k (1 - x²) √(1 - x²) exp(z x)` (continuous on `[-1, 1]`,
       vanishing at `x = ±1`, differentiable on `(-1, 1)`):
       * Base (`s3Moment_sd_base`):
         `z * s3Moment z 2 = z * s3Moment z 0 - 3 * s3Moment z 1`.
       * General (`s3Moment_sd_succ` / `s3Moment_sd_recurrence`):
         `z * s3Moment z (k + 3) = z * s3Moment z (k + 1) + (k + 1) * s3Moment z k - (k + 4) * s3Moment z (k + 2)`.
  3. **Continuous Hankel & `(1 - x²)`-Localizing Positivity (all degrees):**
     - `s3_hankel_integral_nonneg`: `0 ≤ ∫ x in (-1)..1, (p.eval x)^2 * s3Weight z x`.
     - `s3_localizing_integral_nonneg`: `0 ≤ ∫ x in (-1)..1, (1 - x^2) * (p.eval x)^2 * s3Weight z x`.
     - Matrix quadratic-form corollaries (`s3_hankel_quadform_nonneg`,
       `s3_localizing_quadform_nonneg`) for arbitrary finite dimension `n : ℕ`.
  4. **Continuous `MeasureIndicatorExtension` (`s3_defect_prob_le_poly_majorant`,
     `s3_defect_prob_ratio_le_poly_majorant`):**
     - For any `P : Polynomial ℝ` with `0 ≤ P(x)` on `[-1, 1]` and `D ≤ P(x)` on
       `[-1, τ]` (`τ ∈ [-1, 1]`),
       `D * s3DefectMass z τ ≤ ∫ x in (-1)..1, P.eval x * s3Weight z x`.
  5. **Direct Connection to House's Lowered `z = 6` Degree-4 Putinar SOS Certificate:**
     - Instantiates `s3_defect_prob_le_poly_majorant` with
       `HouseCertificateLowering.houseS3Z6Deg4Poly` and `houseS3Z6Deg4D` at
       `z = 6, τ = 0` (`house_s3_z6_deg4_continuous_defect_bound`), and applies
       the proved Schwinger–Dyson IBP recurrence to collapse the continuous
       integral `∫_{-1}^1 P(x) s3Weight 6 x dx` to an exact integer linear
       combination of `s3Moment 6 0` and `s3Moment 6 1`
       (`house_s3_z6_deg4_continuous_defect_bound_collapsed`).

  `what_it_does_not_establish`:
  - Does NOT yet formalize the continuous Bessel-function identification
    `s3Moment z 1 / s3Moment z 0 = I₂(z) / I₁(z)` or a continuous proof of the
    modified Bessel continued-fraction enclosure `I₂(6)/I₁(6)` (needed to convert
    the exact `(s3Moment 6 0, s3Moment 6 1)` linear bound into a purely numerical
    upper bound on `s3DefectMass 6 0 / s3Moment 6 0`).
  - Does NOT yet lower the degree-6 `z = 6` and `z = 8` Putinar SOS certificates
    from `SU2DegreeSixMomentFunctionalRepair.lean` (only the degree-4 `z = 6`
    certificate already lowered in `HouseCertificateLowering` is instantiated here).
  - Does NOT establish the multi-link / lattice-to-continuum Yang–Mills measure
    or mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.Bridge.PolynomialSOSBridge
import MathIR.Bridge.HouseCertificateLowering

set_option maxHeartbeats 400000

open scoped BigOperators
open MeasureTheory Set
open MathIR.Bridge.PolynomialSOS
open MathIR.Bridge.HouseCertificateLowering

namespace MathIR.YM.ContinuousS3IntegralBridge

-- ============================================================================
-- Section 1: Continuous `S³` Single-Link Density, Moments, and Positivity
-- ============================================================================

/-- Unnormalized continuous `S³` (`SU(2)`) single-link class-angle density on `[-1, 1]`:
    `w_z(x) = exp(z x) √(1 - x²)`. -/
noncomputable def s3Weight (z x : ℝ) : ℝ :=
  Real.exp (z * x) * Real.sqrt (1 - x ^ 2)

/-- Continuous `k`-th unnormalized `S³` moment `m_k(z) = ∫_{-1}^1 x^k exp(z x) √(1 - x²) dx`. -/
noncomputable def s3Moment (z : ℝ) (k : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, x ^ k * s3Weight z x

/-- Continuous unnormalized defect mass on `[-1, τ]`: `∫_{-1}^τ exp(z x) √(1 - x²) dx`. -/
noncomputable def s3DefectMass (z τ : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..τ, s3Weight z x

/-- `s3Weight z` is continuous on all of `ℝ`. -/
theorem s3Weight_continuous (z : ℝ) : Continuous (s3Weight z) := by
  unfold s3Weight
  fun_prop

/-- `s3Weight z x ≥ 0` for all `z, x : ℝ`. -/
theorem s3Weight_nonneg (z x : ℝ) : 0 ≤ s3Weight z x := by
  unfold s3Weight
  exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

/-- `s3Weight z x > 0` for every `x ∈ (-1, 1)`. -/
theorem s3Weight_pos (z x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < s3Weight z x := by
  unfold s3Weight
  have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr h1)

/-- The `0`-th continuous `S³` moment (partition function) is strictly positive for all `z : ℝ`. -/
theorem s3Moment_zero_pos (z : ℝ) : 0 < s3Moment z 0 := by
  have hrew : s3Moment z 0 = ∫ x in (-1 : ℝ)..1, s3Weight z x := by
    simp [s3Moment]
  rw [hrew]
  refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
    (s3Weight_continuous z).continuousOn (fun x _ => s3Weight_nonneg z x) ?_
  refine ⟨0, ⟨by norm_num, by norm_num⟩, s3Weight_pos z 0 ⟨by norm_num, by norm_num⟩⟩

/-- Every monomial integrand `x ↦ x^k * s3Weight z x` is interval-integrable on `[a, b]`. -/
lemma s3Moment_integrable (z : ℝ) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x => x ^ k * s3Weight z x) volume a b := by
  have hcont : Continuous (fun x => x ^ k * s3Weight z x) :=
    (continuous_pow k).mul (s3Weight_continuous z)
  exact hcont.intervalIntegrable a b

-- ============================================================================
-- Section 2: Continuous Schwinger–Dyson IBP Moment Recurrence (All `k`, All `z`)
-- ============================================================================

/-- Antiderivative kernel `g(x) = (1 - x²) √(1 - x²) = (1 - x²)^(3/2)` on `[-1, 1]`. -/
private noncomputable def s3Pow32 (x : ℝ) : ℝ :=
  (1 - x ^ 2) * Real.sqrt (1 - x ^ 2)

private lemma s3Pow32_continuous : Continuous s3Pow32 := by
  unfold s3Pow32
  fun_prop

private lemma s3Pow32_at_neg_one : s3Pow32 (-1) = 0 := by
  simp [s3Pow32]

private lemma s3Pow32_at_one : s3Pow32 1 = 0 := by
  simp [s3Pow32]

/-- On `(-1, 1)`, `d/dx [(1 - x²) √(1 - x²)] = -3 x √(1 - x²)`. -/
private lemma hasDerivAt_s3Pow32 {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt s3Pow32 (-3 * x * Real.sqrt (1 - x ^ 2)) x := by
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
  have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x :=
    h1.sqrt hne
  have hprod : HasDerivAt s3Pow32
      ((-2 * x) * Real.sqrt (1 - x ^ 2) + (1 - x ^ 2) * ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2)))) x :=
    h1.mul h2
  convert hprod using 1
  field_simp [hsq_ne]
  rw [Real.sq_sqrt hpos.le]
  ring

/-- Antiderivative for the `k = 0` Schwinger–Dyson identity:
    `F₀(x) = (1 - x²) √(1 - x²) exp(z x)`. -/
private noncomputable def s3IbpF0 (z x : ℝ) : ℝ :=
  s3Pow32 x * Real.exp (z * x)

/-- The unnormalized flux of the tilted one-link diffusion vanishes at both
endpoints and has this derivative in the open semicircle interval. -/
theorem hasDerivAt_s3DiffusionFlux (z : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y => (1 - y ^ 2) * s3Weight z y)
      ((z * (1 - x ^ 2) - 3 * x) * s3Weight z x) x := by
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (z * t)) (Real.exp (z * x) * z) x := by
    have hlin : HasDerivAt (fun t : ℝ => z * t) z x := by
      simpa using (hasDerivAt_id x).const_mul z
    exact hlin.exp
  have he : s3Pow32 * (fun t => Real.exp (z * t)) =
      (fun y => (1 - y ^ 2) * s3Weight z y) := by
    funext y
    simp only [Pi.mul_apply, s3Pow32, s3Weight]
    ring
  rw [← he]
  exact ((hasDerivAt_s3Pow32 hx).mul hexp).congr_deriv (by
    simp only [s3Pow32, s3Weight]
    ring)

/-- **Continuous Schwinger–Dyson IBP Base Recurrence (`k = 0`, all `z : ℝ`):**
    `z * s3Moment z 2 = z * s3Moment z 0 - 3 * s3Moment z 1`. -/
theorem s3Moment_sd_base (z : ℝ) :
    z * s3Moment z 2 = z * s3Moment z 0 - 3 * s3Moment z 1 := by
  let f : ℝ → ℝ := fun x =>
    z * (x ^ 0 * s3Weight z x) - 3 * (x ^ 1 * s3Weight z x) - z * (x ^ 2 * s3Weight z x)
  have hF_cont : ContinuousOn (s3IbpF0 z) (Icc (-1 : ℝ) 1) := by
    have : Continuous (s3IbpF0 z) := by
      unfold s3IbpF0
      exact s3Pow32_continuous.mul (by fun_prop)
    exact this.continuousOn
  have hF_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (s3IbpF0 z) (f x) x := by
    intro x hx
    have h := hasDerivAt_s3DiffusionFlux z hx
    have he : (fun y => (1 - y ^ 2) * s3Weight z y) = s3IbpF0 z := by
      funext y
      simp only [s3IbpF0, s3Pow32, s3Weight]
      ring
    rw [he] at h
    exact h.congr_deriv (by
      simp only [f, pow_zero, pow_one]
      ring)
  have hf_int : IntervalIntegrable f volume (-1) 1 := by
    have h0 := (s3Moment_integrable z 0 (-1) 1).const_mul z
    have h1 := (s3Moment_integrable z 1 (-1) 1).const_mul 3
    have h2 := (s3Moment_integrable z 2 (-1) 1).const_mul z
    exact (h0.sub h1).sub h2
  have hftc : ∫ x in (-1 : ℝ)..1, f x = s3IbpF0 z 1 - s3IbpF0 z (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
      hF_cont hF_deriv hf_int
  have hzero : ∫ x in (-1 : ℝ)..1, f x = 0 := by
    rw [hftc]
    unfold s3IbpF0
    rw [s3Pow32_at_one, s3Pow32_at_neg_one]
    ring
  have hlin : ∫ x in (-1 : ℝ)..1, f x =
      z * s3Moment z 0 - 3 * s3Moment z 1 - z * s3Moment z 2 := by
    have h0 := (s3Moment_integrable z 0 (-1) 1).const_mul z
    have h1 := (s3Moment_integrable z 1 (-1) 1).const_mul 3
    have h2 := (s3Moment_integrable z 2 (-1) 1).const_mul z
    change ∫ x in (-1 : ℝ)..1,
      ((fun x => z * (x ^ 0 * s3Weight z x) - 3 * (x ^ 1 * s3Weight z x)) x -
        (fun x => z * (x ^ 2 * s3Weight z x)) x) = _
    rw [intervalIntegral.integral_sub (h0.sub h1) h2,
        intervalIntegral.integral_sub h0 h1,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rfl
  linarith

/-- Antiderivative for the general `k + 1` Schwinger–Dyson identity:
    `F_{k+1}(x) = x^(k+1) (1 - x²) √(1 - x²) exp(z x)`. -/
private noncomputable def s3IbpF (z : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  x ^ (k + 1) * (s3Pow32 x * Real.exp (z * x))

/-- **Continuous Schwinger–Dyson IBP General Recurrence (all `k : ℕ`, all `z : ℝ`):**
    `z * s3Moment z (k + 3) = z * s3Moment z (k + 1) + (k + 1) * s3Moment z k - (k + 4) * s3Moment z (k + 2)`. -/
theorem s3Moment_sd_succ (z : ℝ) (k : ℕ) :
    z * s3Moment z (k + 3) =
      z * s3Moment z (k + 1) + ((k + 1 : ℕ) : ℝ) * s3Moment z k -
        ((k + 4 : ℕ) : ℝ) * s3Moment z (k + 2) := by
  let f : ℝ → ℝ := fun x =>
    ((k + 1 : ℕ) : ℝ) * (x ^ k * s3Weight z x) +
      z * (x ^ (k + 1) * s3Weight z x) -
      ((k + 4 : ℕ) : ℝ) * (x ^ (k + 2) * s3Weight z x) -
      z * (x ^ (k + 3) * s3Weight z x)
  have hF_cont : ContinuousOn (s3IbpF z k) (Icc (-1 : ℝ) 1) := by
    have : Continuous (s3IbpF z k) := by
      unfold s3IbpF
      exact (continuous_pow (k + 1)).mul (s3Pow32_continuous.mul (by fun_prop))
    exact this.continuousOn
  have hF_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (s3IbpF z k) (f x) x := by
    intro x hx
    have hxk : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
      simpa using hasDerivAt_pow (k + 1) x
    have hpow := hasDerivAt_s3Pow32 hx
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (z * t)) (Real.exp (z * x) * z) x := by
      have hlin : HasDerivAt (fun t : ℝ => z * t) z x := by
        simpa using (hasDerivAt_id x).const_mul z
      exact hlin.exp
    have hprod : HasDerivAt (s3IbpF z k)
        ((((k + 1 : ℕ) : ℝ) * x ^ k) * (s3Pow32 x * Real.exp (z * x)) +
          x ^ (k + 1) * ((-3 * x * Real.sqrt (1 - x ^ 2)) * Real.exp (z * x) +
            s3Pow32 x * (Real.exp (z * x) * z))) x :=
      hxk.mul (hpow.mul hexp)
    convert hprod using 1
    simp only [f, s3Pow32, s3Weight]
    push_cast
    ring
  have h0 := (s3Moment_integrable z k (-1) 1).const_mul ((k + 1 : ℕ) : ℝ)
  have h1 := (s3Moment_integrable z (k + 1) (-1) 1).const_mul z
  have h2 := (s3Moment_integrable z (k + 2) (-1) 1).const_mul ((k + 4 : ℕ) : ℝ)
  have h3 := (s3Moment_integrable z (k + 3) (-1) 1).const_mul z
  have hf_int : IntervalIntegrable f volume (-1) 1 := ((h0.add h1).sub h2).sub h3
  have hftc : ∫ x in (-1 : ℝ)..1, f x = s3IbpF z k 1 - s3IbpF z k (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
      hF_cont hF_deriv hf_int
  have hzero : ∫ x in (-1 : ℝ)..1, f x = 0 := by
    rw [hftc]
    unfold s3IbpF
    rw [s3Pow32_at_one, s3Pow32_at_neg_one]
    ring
  have hlin : ∫ x in (-1 : ℝ)..1, f x =
      ((k + 1 : ℕ) : ℝ) * s3Moment z k + z * s3Moment z (k + 1) -
        ((k + 4 : ℕ) : ℝ) * s3Moment z (k + 2) - z * s3Moment z (k + 3) := by
    change ∫ x in (-1 : ℝ)..1,
      ((((fun x => ((k + 1 : ℕ) : ℝ) * (x ^ k * s3Weight z x)) x +
          (fun x => z * (x ^ (k + 1) * s3Weight z x)) x) -
          (fun x => ((k + 4 : ℕ) : ℝ) * (x ^ (k + 2) * s3Weight z x)) x) -
          (fun x => z * (x ^ (k + 3) * s3Weight z x)) x) = _
    rw [intervalIntegral.integral_sub ((h0.add h1).sub h2) h3,
        intervalIntegral.integral_sub (h0.add h1) h2,
        intervalIntegral.integral_add h0 h1,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rfl
  linarith

/-- Indexed form matching `SU2DegreeSixMomentFunctionalRepair.lean` (`k ≥ 1`):
    `z * m_{k+2} = z * m_k + k * m_{k-1} - (k + 3) * m_{k+1}`. -/
theorem s3Moment_sd_recurrence (z : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    z * s3Moment z (k + 2) =
      z * s3Moment z k + (k : ℝ) * s3Moment z (k - 1) -
        ((k + 3 : ℕ) : ℝ) * s3Moment z (k + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [Nat.add_assoc] using s3Moment_sd_succ z j

-- ============================================================================
-- Section 3: Continuous Hankel and `(1 - x²)`-Localizing Positivity
-- ============================================================================

/-- Continuous Hankel positivity for every real polynomial `p : Polynomial ℝ`. -/
theorem s3_hankel_integral_nonneg (z : ℝ) (p : Polynomial ℝ) :
    0 ≤ ∫ x in (-1 : ℝ)..1, (p.eval x) ^ 2 * s3Weight z x := by
  refine intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) ?_
  intro x _
  exact mul_nonneg (sq_nonneg _) (s3Weight_nonneg z x)

/-- Continuous `(1 - x²)`-localizing positivity on `[-1, 1]` for every `p : Polynomial ℝ`. -/
theorem s3_localizing_integral_nonneg (z : ℝ) (p : Polynomial ℝ) :
    0 ≤ ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * (p.eval x) ^ 2 * s3Weight z x := by
  refine intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) ?_
  intro x hx
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  exact mul_nonneg (mul_nonneg h1 (sq_nonneg _)) (s3Weight_nonneg z x)

/-- Finite-dimensional Hankel matrix quadratic-form positivity for all `n : ℕ` and `c : Fin n → ℝ`:
    `0 ≤ ∑ i, ∑ j, c i * c j * s3Moment z (i + j)`. -/
theorem s3_hankel_quadform_nonneg (z : ℝ) (n : ℕ) (c : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * s3Moment z (i.1 + j.1) := by
  have hrew :
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * s3Moment z (i.1 + j.1)) =
        ∫ x in (-1 : ℝ)..1, (∑ i : Fin n, c i * x ^ i.1) ^ 2 * s3Weight z x := by
    have hinner : ∀ x : ℝ,
        (∑ i : Fin n, c i * x ^ i.1) ^ 2 * s3Weight z x =
          ∑ i : Fin n, ∑ j : Fin n, c i * c j * (x ^ (i.1 + j.1) * s3Weight z x) := by
      intro x
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul]
        rfl
      · intro j _
        exact (s3Moment_integrable z (i.1 + j.1) (-1) 1).const_mul (c i * c j)
    · intro i _
      have hcont : Continuous (fun x => ∑ j : Fin n, c i * c j * (x ^ (i.1 + j.1) * s3Weight z x)) :=
        continuous_finsetSum Finset.univ fun j _ =>
          continuous_const.mul ((continuous_pow (i.1 + j.1)).mul (s3Weight_continuous z))
      exact hcont.intervalIntegrable (-1) 1
  rw [hrew]
  refine intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) ?_
  intro x _
  exact mul_nonneg (sq_nonneg _) (s3Weight_nonneg z x)

/-- Finite-dimensional `(1 - x²)`-localizing matrix quadratic-form positivity for all `n : ℕ`:
    `0 ≤ ∑ i, ∑ j, c i * c j * (s3Moment z (i + j) - s3Moment z (i + j + 2))`. -/
theorem s3_localizing_quadform_nonneg (z : ℝ) (n : ℕ) (c : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      c i * c j * (s3Moment z (i.1 + j.1) - s3Moment z (i.1 + j.1 + 2)) := by
  have hrew :
      (∑ i : Fin n, ∑ j : Fin n,
        c i * c j * (s3Moment z (i.1 + j.1) - s3Moment z (i.1 + j.1 + 2))) =
        ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * (∑ i : Fin n, c i * x ^ i.1) ^ 2 * s3Weight z x := by
    have hinner : ∀ x : ℝ,
        (1 - x ^ 2) * (∑ i : Fin n, c i * x ^ i.1) ^ 2 * s3Weight z x =
          ∑ i : Fin n, ∑ j : Fin n,
            c i * c j * (x ^ (i.1 + j.1) * s3Weight z x - x ^ (i.1 + j.1 + 2) * s3Weight z x) := by
      intro x
      have hsq : (∑ i : Fin n, c i * x ^ i.1) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, (c i * x ^ i.1) * (c j * x ^ j.1) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      rw [hsq, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add, pow_add]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_sub
              (s3Moment_integrable z (i.1 + j.1) (-1) 1)
              (s3Moment_integrable z (i.1 + j.1 + 2) (-1) 1)]
        rfl
      · intro j _
        exact ((s3Moment_integrable z (i.1 + j.1) (-1) 1).sub
          (s3Moment_integrable z (i.1 + j.1 + 2) (-1) 1)).const_mul (c i * c j)
    · intro i _
      have hcont : Continuous (fun x => ∑ j : Fin n,
          c i * c j * (x ^ (i.1 + j.1) * s3Weight z x - x ^ (i.1 + j.1 + 2) * s3Weight z x)) :=
        continuous_finsetSum Finset.univ fun j _ =>
          continuous_const.mul
            (((continuous_pow (i.1 + j.1)).mul (s3Weight_continuous z)).sub
              ((continuous_pow (i.1 + j.1 + 2)).mul (s3Weight_continuous z)))
      exact hcont.intervalIntegrable (-1) 1
  rw [hrew]
  refine intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) ?_
  intro x hx
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  exact mul_nonneg (mul_nonneg h1 (sq_nonneg _)) (s3Weight_nonneg z x)

-- ============================================================================
-- Section 4: Continuous `MeasureIndicatorExtension`
-- ============================================================================

/-- **Continuous `MeasureIndicatorExtension` (`s3_defect_prob_le_poly_majorant`):**
    If `P : Polynomial ℝ` is nonnegative on `[-1, 1]` and dominates `D` on the
    defect interval `[-1, τ]` (`τ ∈ [-1, 1]`), then
    `D * (∫_{-1}^τ s3Weight z x dx) ≤ ∫_{-1}^1 P(x) s3Weight z x dx`. -/
theorem s3_defect_prob_le_poly_majorant
    (z τ D : ℝ) (hτ : τ ∈ Icc (-1 : ℝ) 1) (P : Polynomial ℝ)
    (hP_nonneg : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ P.eval x)
    (hP_defect : ∀ x ∈ Icc (-1 : ℝ) τ, D ≤ P.eval x) :
    D * s3DefectMass z τ ≤ ∫ x in (-1 : ℝ)..1, P.eval x * s3Weight z x := by
  have hP_cont : Continuous (fun x => P.eval x * s3Weight z x) :=
    P.continuous.mul (s3Weight_continuous z)
  have hsplit :
      (∫ x in (-1 : ℝ)..τ, P.eval x * s3Weight z x) +
        (∫ x in τ..1, P.eval x * s3Weight z x) =
      ∫ x in (-1 : ℝ)..1, P.eval x * s3Weight z x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hP_cont.intervalIntegrable (-1) τ) (hP_cont.intervalIntegrable τ 1)
  have hdef_le :
      D * s3DefectMass z τ ≤ ∫ x in (-1 : ℝ)..τ, P.eval x * s3Weight z x := by
    rw [s3DefectMass, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hτ.1
      (((s3Weight_continuous z).intervalIntegrable (-1) τ).const_mul D)
      (hP_cont.intervalIntegrable (-1) τ) ?_
    intro x hx
    exact mul_le_mul_of_nonneg_right (hP_defect x hx) (s3Weight_nonneg z x)
  have htail_nonneg : 0 ≤ ∫ x in τ..1, P.eval x * s3Weight z x := by
    refine intervalIntegral.integral_nonneg hτ.2 ?_
    intro x hx
    have hx' : x ∈ Icc (-1 : ℝ) 1 := ⟨le_trans hτ.1 hx.1, hx.2⟩
    exact mul_nonneg (hP_nonneg x hx') (s3Weight_nonneg z x)
  linarith

/-- Normalized probability-ratio form of `s3_defect_prob_le_poly_majorant` for `0 < D`:
    `s3DefectMass z τ / s3Moment z 0 ≤ (∫_{-1}^1 P(x) s3Weight z x dx) / (D * s3Moment z 0)`. -/
theorem s3_defect_prob_ratio_le_poly_majorant
    (z τ D : ℝ) (hD : 0 < D) (hτ : τ ∈ Icc (-1 : ℝ) 1) (P : Polynomial ℝ)
    (hP_nonneg : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ P.eval x)
    (hP_defect : ∀ x ∈ Icc (-1 : ℝ) τ, D ≤ P.eval x) :
    s3DefectMass z τ / s3Moment z 0 ≤
      (∫ x in (-1 : ℝ)..1, P.eval x * s3Weight z x) / (D * s3Moment z 0) := by
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hdom := s3_defect_prob_le_poly_majorant z τ D hτ P hP_nonneg hP_defect
  have hEq : s3DefectMass z τ / s3Moment z 0 = (D * s3DefectMass z τ) / (D * s3Moment z 0) := by
    field_simp [ne_of_gt hD, ne_of_gt hm0]
  rw [hEq]
  exact div_le_div_of_nonneg_right hdom (mul_pos hD hm0).le

-- ============================================================================
-- Section 5: Direct Connection to House's Lowered `z = 6` Degree-4 Certificate
-- ============================================================================

/-- Exact Schwinger–Dyson collapse of `s3Moment 6 2`, `s3Moment 6 3`, `s3Moment 6 4`
    into `(s3Moment 6 0, s3Moment 6 1)`. -/
lemma s3Moment_z6_collapse :
    s3Moment 6 2 = s3Moment 6 0 - (1 / 2 : ℝ) * s3Moment 6 1 ∧
    s3Moment 6 3 = -(1 / 2 : ℝ) * s3Moment 6 0 + (4 / 3 : ℝ) * s3Moment 6 1 ∧
    s3Moment 6 4 = (17 / 12 : ℝ) * s3Moment 6 0 - (23 / 18 : ℝ) * s3Moment 6 1 := by
  have h2 := s3Moment_sd_base 6
  have h3 := s3Moment_sd_succ 6 0
  have h4 := s3Moment_sd_succ 6 1
  norm_num at h3 h4
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Exact expansion of the continuous `S³` integral of `houseS3Z6Deg4Poly` at `z = 6`
    into `s3Moment 6 0 .. s3Moment 6 4`. -/
lemma house_s3_z6_deg4_integral_moments :
    (∫ x in (-1 : ℝ)..1,
      Polynomial.eval x (interpPolyR houseS3Z6Deg4Poly) * s3Weight 6 x) =
      (13981707684162000 : ℝ) * s3Moment 6 0 +
      (-77895091085976000 : ℝ) * s3Moment 6 1 +
      (160600979643489000 : ℝ) * s3Moment 6 2 +
      (-144994710721662000 : ℝ) * s3Moment 6 3 +
      (48390962801931000 : ℝ) * s3Moment 6 4 := by
  have hpt : ∀ x : ℝ,
      Polynomial.eval x (interpPolyR houseS3Z6Deg4Poly) * s3Weight 6 x =
        (13981707684162000 : ℝ) * (x ^ 0 * s3Weight 6 x) +
        (-77895091085976000 : ℝ) * (x ^ 1 * s3Weight 6 x) +
        (160600979643489000 : ℝ) * (x ^ 2 * s3Weight 6 x) +
        (-144994710721662000 : ℝ) * (x ^ 3 * s3Weight 6 x) +
        (48390962801931000 : ℝ) * (x ^ 4 * s3Weight 6 x) := by
    intro x
    simp only [houseS3Z6Deg4Poly, eval_interpPolyR_cons, eval_interpPolyR_nil]
    push_cast
    ring
  simp_rw [hpt]
  have i0 := (s3Moment_integrable 6 0 (-1) 1).const_mul (13981707684162000 : ℝ)
  have i1 := (s3Moment_integrable 6 1 (-1) 1).const_mul (-77895091085976000 : ℝ)
  have i2 := (s3Moment_integrable 6 2 (-1) 1).const_mul (160600979643489000 : ℝ)
  have i3 := (s3Moment_integrable 6 3 (-1) 1).const_mul (-144994710721662000 : ℝ)
  have i4 := (s3Moment_integrable 6 4 (-1) 1).const_mul (48390962801931000 : ℝ)
  rw [intervalIntegral.integral_add (((i0.add i1).add i2).add i3) i4,
      intervalIntegral.integral_add ((i0.add i1).add i2) i3,
      intervalIntegral.integral_add (i0.add i1) i2,
      intervalIntegral.integral_add i0 i1,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rfl

/-- Exact Schwinger–Dyson collapse of the continuous `S³` integral of `houseS3Z6Deg4Poly`
    at `z = 6` to an exact integer linear combination of `s3Moment 6 0` and `s3Moment 6 1`:
    `∫_{-1}^1 P(x) s3Weight 6 x dx = 315633906657884250 * s3Moment 6 0 - 413354758783515000 * s3Moment 6 1`. -/
theorem house_s3_z6_deg4_integral_collapsed :
    (∫ x in (-1 : ℝ)..1,
      Polynomial.eval x (interpPolyR houseS3Z6Deg4Poly) * s3Weight 6 x) =
      (315633906657884250 : ℝ) * s3Moment 6 0 +
      (-413354758783515000 : ℝ) * s3Moment 6 1 := by
  rw [house_s3_z6_deg4_integral_moments]
  rcases s3Moment_z6_collapse with ⟨h2, h3, h4⟩
  rw [h2, h3, h4]
  ring

/-- **Headline Bridge Theorem 1 (`house_s3_z6_deg4_continuous_defect_bound`):**
    Unconditional continuous Lebesgue defect-mass bound at `z = 6, τ = 0` from
    House's lowered degree-4 Putinar SOS certificate (`houseS3Z6Deg4Poly`,
    `houseS3Z6Deg4D`), expressed in terms of the continuous moments `s3Moment 6 0..4`. -/
theorem house_s3_z6_deg4_continuous_defect_bound :
    (houseS3Z6Deg4D : ℝ) * s3DefectMass 6 0 ≤
      (13981707684162000 : ℝ) * s3Moment 6 0 +
      (-77895091085976000 : ℝ) * s3Moment 6 1 +
      (160600979643489000 : ℝ) * s3Moment 6 2 +
      (-144994710721662000 : ℝ) * s3Moment 6 3 +
      (48390962801931000 : ℝ) * s3Moment 6 4 := by
  have ⟨hSupp, hDef, _, _⟩ := house_putinar_sos_real_and_lebesgue_sound
  have hdom := s3_defect_prob_le_poly_majorant 6 0 (houseS3Z6Deg4D : ℝ)
    ⟨by norm_num, by norm_num⟩ (interpPolyR houseS3Z6Deg4Poly)
    (fun x hx => hSupp x hx) (fun x hx => hDef x hx)
  rwa [house_s3_z6_deg4_integral_moments] at hdom

/-- **Headline Bridge Theorem 2 (`house_s3_z6_deg4_continuous_defect_bound_collapsed`):**
    Unconditional continuous Lebesgue defect-probability bound at `z = 6, τ = 0`,
    combining House's lowered degree-4 Putinar SOS certificate with the proved
    continuous Schwinger–Dyson IBP moment recurrence:
    `13974720324000000 * s3DefectMass 6 0 ≤ 315633906657884250 * s3Moment 6 0 - 413354758783515000 * s3Moment 6 1`. -/
theorem house_s3_z6_deg4_continuous_defect_bound_collapsed :
    (houseS3Z6Deg4D : ℝ) * s3DefectMass 6 0 ≤
      (315633906657884250 : ℝ) * s3Moment 6 0 +
      (-413354758783515000 : ℝ) * s3Moment 6 1 := by
  have h := house_s3_z6_deg4_continuous_defect_bound
  rw [← house_s3_z6_deg4_integral_moments, house_s3_z6_deg4_integral_collapsed] at h
  exact h

/-- Normalized defect-probability ratio corollary at `z = 6, τ = 0`:
    expresses the continuous defect probability `s3DefectMass 6 0 / s3Moment 6 0`
    solely in terms of the first-moment ratio `s3Moment 6 1 / s3Moment 6 0`. -/
theorem house_s3_z6_deg4_continuous_defect_ratio_collapsed :
    s3DefectMass 6 0 / s3Moment 6 0 ≤
      ((315633906657884250 : ℝ) -
        (413354758783515000 : ℝ) * (s3Moment 6 1 / s3Moment 6 0)) / (houseS3Z6Deg4D : ℝ) := by
  have hm0 : 0 < s3Moment 6 0 := s3Moment_zero_pos 6
  have hD : (0 : ℝ) < (houseS3Z6Deg4D : ℝ) := by
    norm_num [houseS3Z6Deg4D]
  have h := house_s3_z6_deg4_continuous_defect_bound_collapsed
  have hdiv := div_le_div_of_nonneg_right h (mul_pos hD hm0).le
  have hL :
      ((houseS3Z6Deg4D : ℝ) * s3DefectMass 6 0) / ((houseS3Z6Deg4D : ℝ) * s3Moment 6 0) =
        s3DefectMass 6 0 / s3Moment 6 0 := by
    field_simp [ne_of_gt hD, ne_of_gt hm0]
  have hR :
      ((315633906657884250 : ℝ) * s3Moment 6 0 + (-413354758783515000 : ℝ) * s3Moment 6 1) /
          ((houseS3Z6Deg4D : ℝ) * s3Moment 6 0) =
        ((315633906657884250 : ℝ) -
          (413354758783515000 : ℝ) * (s3Moment 6 1 / s3Moment 6 0)) / (houseS3Z6Deg4D : ℝ) := by
    field_simp [ne_of_gt hD, ne_of_gt hm0]
    ring
  rwa [hL, hR] at hdiv

end MathIR.YM.ContinuousS3IntegralBridge

#print axioms MathIR.YM.ContinuousS3IntegralBridge.s3Moment_zero_pos
#print axioms MathIR.YM.ContinuousS3IntegralBridge.s3Moment_sd_base
#print axioms MathIR.YM.ContinuousS3IntegralBridge.s3Moment_sd_succ
#print axioms MathIR.YM.ContinuousS3IntegralBridge.s3Moment_sd_recurrence
#print axioms MathIR.YM.ContinuousS3IntegralBridge.s3_hankel_integral_nonneg
#print axioms MathIR.YM.ContinuousS3IntegralBridge.s3_localizing_integral_nonneg
#print axioms MathIR.YM.ContinuousS3IntegralBridge.s3_hankel_quadform_nonneg
#print axioms MathIR.YM.ContinuousS3IntegralBridge.s3_localizing_quadform_nonneg
#print axioms MathIR.YM.ContinuousS3IntegralBridge.s3_defect_prob_le_poly_majorant
#print axioms MathIR.YM.ContinuousS3IntegralBridge.s3_defect_prob_ratio_le_poly_majorant
#print axioms MathIR.YM.ContinuousS3IntegralBridge.house_s3_z6_deg4_continuous_defect_bound
#print axioms MathIR.YM.ContinuousS3IntegralBridge.house_s3_z6_deg4_continuous_defect_bound_collapsed
#print axioms MathIR.YM.ContinuousS3IntegralBridge.house_s3_z6_deg4_continuous_defect_ratio_collapsed
