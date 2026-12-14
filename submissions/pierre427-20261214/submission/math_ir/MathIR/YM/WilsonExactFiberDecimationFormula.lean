/-
  MathIR/YM/WilsonExactFiberDecimationFormula.lean
  ------------------------------------------------
  Exact Nonperturbative `SU(2)` Two-Plaquette Fiber Decimation, Exact
  Strong-Coupling Area-Law Squaring, and Exact Weak-Coupling Classical + One-Loop
  Haar-Measure Shift Formula Derived Directly from `su2Haar`
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorry`, zero warnings,
  standard axioms only).

  Constructive Yang–Mills Priority D (Category C/D):
  Directly integrates out a single `SU(2)` link `u` shared by two adjacent
  Wilson plaquettes with staples `A, B ∈ SU(2)` against the exact normalized
  bi-invariant Haar probability measure `su2Haar` on `SU(2) ≅ S³`, without
  substituting synthetic models or numerical oracles:

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Exact Two-Staple Norm & `SU(2)` Haar Fiber Integral:**
     - `twoStaple_sum_norm_eq`: for all `A, B ∈ SU2`,
       `‖A + B‖ = √(2 * (1 + c))` where `c = (A * B⁻¹)₀ = ⟨A, B⟩ ∈ [-1, 1]`.
     - `su2Haar_twoPlaq_fiber_integral_eq`: for all `β : ℝ` and `A, B ∈ SU2`,
       `∫ u : SU2, exp(β * (⟨u, A⟩ + ⟨u, B⟩)) ∂su2Haar = (2 / π) * s3Moment (β * √(2 * (1 + c))) 0`
       (covering both `A + B ≠ 0` via right-invariance of `su2Haar` and the
       antipodal singularity `A + B = 0`, `c = -1`).
  2. **Exact `SU(2)` Bessel Ratio `su2BesselRatio z = s3Moment z 1 / s3Moment z 0`
     Bounds Purely from FTC Schwinger–Dyson IBP (Zero Oracles):**
     - `su2BesselRatio_lt_div_four`: exact leading strong-coupling bound
       `0 < su2BesselRatio z < z / 4` for all `z > 0`.
     - `besselRatio_le_weak_upper`: for all `m : ℕ` and `z > 0`,
       `besselRatio m z ≤ 2 * z / (2 * z + 2 * m + 3)`.
     - `su2BesselRatio_weak_coupling_bounds`: exact two-sided 1-loop sandwich
       for all `z > 0`:
         `1 - (3 * z + 20) / (2 * z² + 8 * z + 20) ≤ su2BesselRatio z ≤ 1 - 3 / (2 * z + 3)`
       (both sides matching the exact 1-loop Haar coefficient `-3 / (2 z)` as
       `z → ∞`, and strictly implying `1 - 2 / z < su2BesselRatio z`).
  3. **Exact One-Step Decimated Effective Action & Effective Coupling Formula:**
     - `twoPlaqEffAction β c := log ((2 / π) * s3Moment (β * √(2 * (1 + c))) 0)`.
     - `hasDerivAt_twoPlaqEffAction`: for all `β : ℝ` and `-1 < c`,
       `d/dc [twoPlaqEffAction β c] = (β / √(2 * (1 + c))) * su2BesselRatio (β * √(2 * (1 + c)))`.
     - `twoPlaq_effective_coupling_exact_derivative`: at the small-field point
       `c = 1`, the exact effective coupling is
       `twoPlaqEffCoupling β = (β / 2) * su2BesselRatio (2 * β)`.
     - `twoPlaq_effective_coupling_weak_and_strong_bounds`: for ALL `β > 0`:
       * Strong-coupling area-law squaring: `0 < β_eff(β) < β² / 4` (`< β² / 3`),
       * Weak-coupling classical halving + exact 1-loop Haar-measure shift:
         `β / 2 - β * (3 * β + 10) / (2 * (4 * β² + 8 * β + 10)) ≤ β_eff(β) ≤ β / 2 - 3 * β / (2 * (4 * β + 3))`
         (matching `β / 2 - 3 / 8 + O(1/β)` from BOTH sides, with `β / 2 - 1 / 2 < β_eff(β)`
         for all `β > 0` and `β_eff(β) ≤ β / 2 - 3 / 16` for all `β ≥ 3 / 4`).
  4. **Exact Effective Action Oscillation & Global Lipschitz Bound on `[-1, 1]`:**
     - `twoPlaqEffAction_deriv_bounds`: the `1 / √(2 * (1 + c))` singularity at
       `c → -1⁺` cancels identically against `su2BesselRatio (β r) < β r / 4`,
       yielding `0 < twoPlaqEffAction' β c < β² / 4` on all of `(-1, 1]`.
     - `twoPlaqEffAction_lipschitz`: global Lipschitz bound
       `|twoPlaqEffAction β c₂ - twoPlaqEffAction β c₁| ≤ (β² / 4) * |c₂ - c₁|`
       for all `c₁, c₂ ∈ [-1, 1]` and `β > 0`.
     - `twoPlaqEffAction_oscillation_bounds`: exact monotonicity and oscillation
       `0 ≤ twoPlaqEffAction β c ≤ twoPlaqEffAction β 1 ≤ min (2 * β) (β² / 2)`
       with `twoPlaqEffAction β (-1) = 0`.

  `what_it_does_not_establish`:
  - Establishes the exact single-link 2-plaquette decimation fiber integral,
    effective coupling, one-loop Haar shift, and global oscillation/Lipschitz
    bounds on `SU(2)` directly from `su2Haar`.
  - Does NOT perform full 4D multiscale Balaban block-spin RG decimation across
    coupled 6-staple links or prove continuum 4D Yang–Mills existence or mass
    gap (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3BesselCFBridge
import MathIR.YM.SU2HaarSemicirclePushforward
import MathIR.YM.SU2WilsonInformationGeometryBridge

set_option maxHeartbeats 400000

open MeasureTheory Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.ContinuousS3BesselCFBridge
open MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS
open MathIR.YM.SU2HaarSemicirclePushforward
open MathIR.YM.SU2WilsonInformationGeometryBridge

namespace MathIR.YM.WilsonExactFiberDecimationFormula

-- ============================================================================
-- Section 1: Exact Two-Staple Norm & `SU(2)` Haar Fiber Integral
-- ============================================================================

/-- For `A, B ∈ SU(2)`, the Euclidean inner product `⟨A, B⟩` equals the scalar
    part `(A * B⁻¹)₀ = (1/2) ReTr(A B⁻¹)`. -/
theorem twoStaple_dot_eq_q0 (A B : SU2) :
    A.val.dot B.val = (A * B⁻¹).val.q0 := by
  exact (HQuat.q0_mul_conj A.val B.val).symm

/-- For `A, B ∈ SU(2)`, the relative plaquette cosine `c = (A * B⁻¹)₀` lies in `[-1, 1]`. -/
theorem twoStaple_q0_mem_Icc (A B : SU2) :
    (A * B⁻¹).val.q0 ∈ Icc (-1 : ℝ) 1 := by
  exact abs_le.mp (SU2.abs_q0_le_one (A * B⁻¹))

/-- Exact squared-norm identity for a two-staple sum:
    `‖A + B‖² = 2 * (1 + (A * B⁻¹)₀)`. -/
theorem twoStaple_sum_normSq_eq (A B : SU2) :
    (A.val + B.val).normSq = 2 * (1 + (A * B⁻¹).val.q0) := by
  have hsq : (A.val + B.val).normSq = A.val.normSq + 2 * A.val.dot B.val + B.val.normSq := by
    simp [HQuat.normSq, HQuat.dot]
    ring
  rw [hsq, A.unit, B.unit, twoStaple_dot_eq_q0]
  ring

/-- **HEADLINE LEMMA 1 (`twoStaple_sum_norm_eq`):**
    Exact quaternion norm identity for two unit staples `A, B ∈ SU(2)`:
    `‖A + B‖ = √(2 * (1 + (A * B⁻¹)₀))`. -/
theorem twoStaple_sum_norm_eq (A B : SU2) :
    (A.val + B.val).norm = Real.sqrt (2 * (1 + (A * B⁻¹).val.q0)) := by
  unfold HQuat.norm
  rw [twoStaple_sum_normSq_eq]

/-- Exact normalization of the Wigner semicircle zeroth moment:
    `(2 / π) * s3Moment 0 0 = 1`. -/
theorem two_div_pi_mul_s3Moment_zero :
    (2 / Real.pi) * s3Moment 0 0 = 1 :=
  MathIR.YM.SU2HaarWeylPushforward.two_div_pi_mul_s3Moment_zero

/-- Helper: if a quaternion `q` has `q.normSq = 0`, then `q = 0`. -/
private lemma hquat_eq_zero_of_normSq_eq_zero {q : HQuat} (hq : q.normSq = 0) : q = 0 := by
  unfold HQuat.normSq HQuat.dot at hq
  have h0 : q.q0 = 0 := by
    nlinarith [sq_nonneg q.q0, sq_nonneg q.q1, sq_nonneg q.q2, sq_nonneg q.q3]
  have h1 : q.q1 = 0 := by
    nlinarith [sq_nonneg q.q0, sq_nonneg q.q1, sq_nonneg q.q2, sq_nonneg q.q3]
  have h2 : q.q2 = 0 := by
    nlinarith [sq_nonneg q.q0, sq_nonneg q.q1, sq_nonneg q.q2, sq_nonneg q.q3]
  have h3 : q.q3 = 0 := by
    nlinarith [sq_nonneg q.q0, sq_nonneg q.q1, sq_nonneg q.q2, sq_nonneg q.q3]
  ext <;> simp [h0, h1, h2, h3]

/-- **HEADLINE THEOREM 1 (`su2Haar_twoPlaq_fiber_integral_eq`):**
    Exact nonperturbative `SU(2)` Haar fiber integral over a link `u` shared by
    two adjacent Wilson plaquettes with staples `A, B ∈ SU(2)`:
      `∫ u : SU2, exp(β * (⟨u, A⟩ + ⟨u, B⟩)) ∂su2Haar = (2 / π) * s3Moment (β * √(2 * (1 + (A * B⁻¹)₀))) 0`.
    Holds for ALL `β : ℝ` and ALL `A, B ∈ SU(2)` (including antipodal `A + B = 0`). -/
theorem su2Haar_twoPlaq_fiber_integral_eq (β : ℝ) (A B : SU2) :
    ∫ u : SU2, Real.exp (β * (u.val.dot A.val + u.val.dot B.val)) ∂su2Haar =
      (2 / Real.pi) * s3Moment (β * Real.sqrt (2 * (1 + (A * B⁻¹).val.q0))) 0 := by
  have hdot : ∀ u : SU2, u.val.dot A.val + u.val.dot B.val = u.val.dot (A.val + B.val) :=
    fun u => (HQuat.dot_add_right u.val A.val B.val).symm
  simp_rw [hdot]
  rw [← twoStaple_sum_norm_eq A B]
  set H : HQuat := A.val + B.val
  by_cases hH : 0 < H.norm
  · set V : SU2 := SU2.ofNonzeroHQuat H hH
    have hwt : ∀ u : SU2,
        Real.exp (β * u.val.dot H) = su2CondWeight β H.norm V u := by
      intro u
      unfold su2CondWeight
      congr 1
      have hq0 : (u * V⁻¹).val.q0 = H.norm⁻¹ * u.val.dot H := by
        rw [← twoStaple_dot_eq_q0]
        exact HQuat.dot_smul_right H.norm⁻¹ u.val H
      rw [hq0]
      have hne : H.norm ≠ 0 := ne_of_gt hH
      field_simp [hne]
    simp_rw [hwt]
    exact su2CondPartition_eq β H.norm V
  · have hH0 : H.norm = 0 := le_antisymm (not_lt.mp hH) (HQuat.norm_nonneg H)
    have hsq0 : H.normSq = 0 := by
      rw [← HQuat.sq_norm, hH0]
      ring
    have hHzero : H = 0 := hquat_eq_zero_of_normSq_eq_zero hsq0
    rw [hH0, mul_zero, hHzero]
    simp only [HQuat.dot_zero_right, mul_zero, Real.exp_zero, integral_const,
      probReal_univ, one_smul]
    exact two_div_pi_mul_s3Moment_zero.symm

/-- Trace-form corollary matching the Wilson action convention
    `(β / 2) * (ReTr(u A⁻¹) + ReTr(u B⁻¹))`. -/
theorem su2Haar_twoPlaq_fiber_integral_reTr_eq (β : ℝ) (A B : SU2) :
    ∫ u : SU2, Real.exp ((β / 2) * ((u * A⁻¹).val.reTr + (u * B⁻¹).val.reTr)) ∂su2Haar =
      (2 / Real.pi) * s3Moment (β * Real.sqrt (2 * (1 + (A * B⁻¹).val.q0))) 0 := by
  have hrew : ∀ u : SU2,
      (β / 2) * ((u * A⁻¹).val.reTr + (u * B⁻¹).val.reTr) =
        β * (u.val.dot A.val + u.val.dot B.val) := by
    intro u
    unfold HQuat.reTr
    rw [← twoStaple_dot_eq_q0 u A, ← twoStaple_dot_eq_q0 u B]
    ring
  simp_rw [hrew]
  exact su2Haar_twoPlaq_fiber_integral_eq β A B

-- ============================================================================
-- Section 2: Exact `SU(2)` Bessel Ratio Bounds from FTC Schwinger–Dyson IBP
-- ============================================================================

/-- The physical `SU(2)` single-link Bessel ratio `A_{SU(2)}(z) = I₂(z) / I₁(z) = m₁(z) / m₀(z)`. -/
noncomputable def su2BesselRatio (z : ℝ) : ℝ :=
  s3Moment z 1 / s3Moment z 0

/-- Exact identification with `ContinuousS3BesselCFBridge.besselRatio 0 z`. -/
theorem su2BesselRatio_eq_besselRatio_zero (z : ℝ) :
    su2BesselRatio z = besselRatio 0 z :=
  (besselRatio_zero z).symm

/-- For all `z > 0`, `0 < su2BesselRatio z`. -/
theorem su2BesselRatio_pos {z : ℝ} (hz : 0 < z) : 0 < su2BesselRatio z := by
  rw [su2BesselRatio_eq_besselRatio_zero]
  exact besselRatio_pos 0 hz

/-- For all `z : ℝ`, `su2BesselRatio z < 1`. -/
theorem su2BesselRatio_lt_one (z : ℝ) : su2BesselRatio z < 1 := by
  unfold su2BesselRatio
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  rw [div_lt_one hm0]
  have hdiff : 0 < s3Moment z 0 - s3Moment z 1 := by
    have hrew : s3Moment z 0 - s3Moment z 1 =
        ∫ x in (-1 : ℝ)..1, (1 - x) * s3Weight z x := by
      unfold s3Moment
      rw [← intervalIntegral.integral_sub (s3Moment_integrable z 0 (-1) 1)
        (s3Moment_integrable z 1 (-1) 1)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    rw [hrew]
    have hcont : Continuous (fun x : ℝ => (1 - x) * s3Weight z x) :=
      (continuous_const.sub continuous_id).mul (s3Weight_continuous z)
    refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hcont.continuousOn ?_ ?_
    · intro x hx
      have h1x : 0 ≤ 1 - x := by linarith [hx.2]
      exact mul_nonneg h1x (s3Weight_nonneg z x)
    · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      simpa using s3Weight_pos z 0 ⟨by norm_num, by norm_num⟩
  linarith

/-- **Strong-Coupling Exact Leading Bound (`su2BesselRatio_lt_div_four`):**
    For ALL `z > 0`, `su2BesselRatio z < z / 4` (sharp as `z → 0⁺`, proved in
    three lines from the Gauss continued-fraction identity `besselRatio_eq_cfStep`). -/
theorem su2BesselRatio_lt_div_four {z : ℝ} (hz : 0 < z) :
    su2BesselRatio z < z / 4 := by
  rw [su2BesselRatio_eq_besselRatio_zero, besselRatio_eq_cfStep 0 hz]
  unfold cfStep
  have hr1 : 0 < besselRatio 1 z := besselRatio_pos 1 hz
  have hden : (4 : ℝ) < (2 * ((0 : ℕ) : ℝ) + 4) + z * besselRatio 1 z := by
    norm_num
    nlinarith
  exact div_lt_div_of_pos_left hz (by norm_num : (0 : ℝ) < 4) hden

/-- Non-strict form `su2BesselRatio z ≤ z / 4` for all `z > 0`. -/
theorem su2BesselRatio_le_div_four {z : ℝ} (hz : 0 < z) :
    su2BesselRatio z ≤ z / 4 :=
  (su2BesselRatio_lt_div_four hz).le

/-- Exact ratio representation of `besselRatio m z = besselXMoment m z / besselPoisson m z`. -/
lemma besselRatio_eq_xMoment_div_poisson (m : ℕ) (z : ℝ) :
    besselRatio m z = besselXMoment m z / besselPoisson m z := by
  unfold besselRatio
  have hJ : besselPoisson m z ≠ 0 := ne_of_gt (besselPoisson_pos m z)
  have hd : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  have hibp := besselPoisson_ibp_first m z
  field_simp [hJ, hd]
  linarith

/-- **General 1-Loop Poisson-Bessel Upper Bound (`besselRatio_le_weak_upper`):**
    For EVERY `m : ℕ` and EVERY `z > 0`,
      `besselRatio m z ≤ 2 * z / (2 * z + (2 * m + 3)) = 1 - (2 * m + 3) / (2 * z + 2 * m + 3)`.
    Proved purely from `besselPoisson_ibp_first` and `1 - x² = (1 - x)(1 + x) ≤ 2(1 - x)`
    on `[-1, 1]`. -/
theorem besselRatio_le_weak_upper (m : ℕ) {z : ℝ} (hz : 0 < z) :
    besselRatio m z ≤ 2 * z / (2 * z + (2 * (m : ℝ) + 3)) := by
  have hJpos : 0 < besselPoisson m z := besselPoisson_pos m z
  have hden_pos : 0 < 2 * z + (2 * (m : ℝ) + 3) := by positivity
  have hineq : besselPoisson (m + 1) z ≤ 2 * (besselPoisson m z - besselXMoment m z) := by
    have hrew : 2 * (besselPoisson m z - besselXMoment m z) =
        ∫ x in (-1 : ℝ)..1, 2 * (1 - x) * (1 - x ^ 2) ^ m * s3Weight z x := by
      unfold besselPoisson besselXMoment
      rw [← intervalIntegral.integral_sub (besselPoisson_integrable m z (-1) 1)
        (besselXMoment_integrable m z (-1) 1), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    rw [hrew]
    unfold besselPoisson
    have hcontR : Continuous (fun x : ℝ => 2 * (1 - x) * (1 - x ^ 2) ^ m * s3Weight z x) :=
      (((continuous_const.mul (continuous_const.sub continuous_id)).mul
        ((continuous_const.sub (continuous_pow 2)).pow m)).mul (s3Weight_continuous z))
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (besselPoisson_integrable (m + 1) z (-1) 1) (hcontR.intervalIntegrable (-1) 1) ?_
    intro x hx
    have h1x : 0 ≤ 1 - x := by linarith [hx.2]
    have h1x2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1px : 1 + x ≤ 2 := by linarith [hx.2]
    have hpow : (1 - x ^ 2) ^ (m + 1) ≤ 2 * (1 - x) * (1 - x ^ 2) ^ m := by
      rw [pow_succ]
      have hfactor : 1 - x ^ 2 ≤ 2 * (1 - x) := by nlinarith
      calc
        (1 - x ^ 2) ^ m * (1 - x ^ 2)
            ≤ (1 - x ^ 2) ^ m * (2 * (1 - x)) :=
              mul_le_mul_of_nonneg_left hfactor (pow_nonneg h1x2 m)
        _ = 2 * (1 - x) * (1 - x ^ 2) ^ m := by ring
    exact mul_le_mul_of_nonneg_right hpow (s3Weight_nonneg z x)
  have hibp := besselPoisson_ibp_first m z
  have hmul : (2 * (m : ℝ) + 3) * besselXMoment m z ≤
      2 * z * (besselPoisson m z - besselXMoment m z) := by
    nlinarith
  have hcomb : (2 * z + (2 * (m : ℝ) + 3)) * besselXMoment m z ≤ 2 * z * besselPoisson m z := by
    linarith
  rw [besselRatio_eq_xMoment_div_poisson, div_le_div_iff₀ hJpos hden_pos]
  linarith

/-- **HEADLINE THEOREM 2 (`su2BesselRatio_weak_coupling_bounds`):**
    Exact nonperturbative two-sided 1-loop sandwich for `su2BesselRatio z = I₂(z)/I₁(z)`
    valid for ALL `z > 0` (ZERO oracles):
    1. Upper bound: `su2BesselRatio z ≤ 1 - 3 / (2 * z + 3)` (`= 1 - 3/(2z) + O(1/z²)`),
    2. Sharp 1-loop lower bound: `1 - (3 * z + 20) / (2 * z² + 8 * z + 20) ≤ su2BesselRatio z`
       (`= 1 - 3/(2z) + O(1/z²)` — matching the EXACT one-loop Haar coefficient `-3/(2z)`!),
    3. Clean linear lower bound: `1 - 2 / z < su2BesselRatio z`. -/
theorem su2BesselRatio_weak_coupling_bounds {z : ℝ} (hz : 0 < z) :
    (1 - (3 * z + 20) / (2 * z ^ 2 + 8 * z + 20) ≤ su2BesselRatio z) ∧
    (su2BesselRatio z ≤ 1 - 3 / (2 * z + 3)) ∧
    (1 - 2 / z < su2BesselRatio z) := by
  have hupper : su2BesselRatio z ≤ 1 - 3 / (2 * z + 3) := by
    have h0 := besselRatio_le_weak_upper 0 hz
    rw [← su2BesselRatio_eq_besselRatio_zero] at h0
    norm_num at h0
    have hden : 2 * z + 3 ≠ 0 := by positivity
    have hrew : 2 * z / (2 * z + 3) = 1 - 3 / (2 * z + 3) := by
      field_simp [hden]
      ring
    rwa [hrew] at h0
  have hlower_sharp : 1 - (3 * z + 20) / (2 * z ^ 2 + 8 * z + 20) ≤ su2BesselRatio z := by
    have h1 := besselRatio_le_weak_upper 1 hz
    norm_num at h1
    rw [su2BesselRatio_eq_besselRatio_zero, besselRatio_eq_cfStep 0 hz]
    unfold cfStep
    norm_num
    have hr1_pos : 0 < besselRatio 1 z := besselRatio_pos 1 hz
    have hden1_pos : 0 < 4 + z * besselRatio 1 z := by positivity
    have hden2_pos : 0 < 2 * z + 5 := by positivity
    have hden3_pos : 0 < 2 * z ^ 2 + 8 * z + 20 := by positivity
    have hden_le : 4 + z * besselRatio 1 z ≤ (2 * z ^ 2 + 8 * z + 20) / (2 * z + 5) := by
      have hmul : z * besselRatio 1 z ≤ z * (2 * z / (2 * z + 5)) :=
        mul_le_mul_of_nonneg_left h1 hz.le
      have halg : 4 + z * (2 * z / (2 * z + 5)) = (2 * z ^ 2 + 8 * z + 20) / (2 * z + 5) := by
        field_simp [ne_of_gt hden2_pos]
        ring
      linarith
    have hstep : z / ((2 * z ^ 2 + 8 * z + 20) / (2 * z + 5)) ≤ z / (4 + z * besselRatio 1 z) :=
      div_le_div_of_nonneg_left hz.le hden1_pos hden_le
    have hrew : 1 - (3 * z + 20) / (2 * z ^ 2 + 8 * z + 20) =
        z / ((2 * z ^ 2 + 8 * z + 20) / (2 * z + 5)) := by
      field_simp [ne_of_gt hden2_pos, ne_of_gt hden3_pos]
      ring
    linarith [hstep, hrew]
  have hlower_clean : 1 - 2 / z < su2BesselRatio z := by
    have hden3_pos : 0 < 2 * z ^ 2 + 8 * z + 20 := by positivity
    have hstrict : (3 * z + 20) / (2 * z ^ 2 + 8 * z + 20) < 2 / z := by
      rw [div_lt_div_iff₀ hden3_pos hz]
      nlinarith [sq_nonneg (z - 2)]
    linarith
  exact ⟨hlower_sharp, hupper, hlower_clean⟩

-- ============================================================================
-- Section 3: Exact One-Step Decimated Effective Action & Coupling Formula
-- ============================================================================

/-- Exact two-plaquette decimated effective action obtained by integrating out
    the shared `SU(2)` link `u` against `su2Haar`:
      `S_eff(β, c) = log ((2 / π) * s3Moment (β * √(2 * (1 + c))) 0)`. -/
noncomputable def twoPlaqEffAction (β c : ℝ) : ℝ :=
  Real.log ((2 / Real.pi) * s3Moment (β * Real.sqrt (2 * (1 + c))) 0)

/-- At the antipodal configuration `c = -1` (`A + B = 0`), the decimated
    effective action vanishes identically: `twoPlaqEffAction β (-1) = 0`. -/
theorem twoPlaqEffAction_neg_one (β : ℝ) :
    twoPlaqEffAction β (-1) = 0 := by
  unfold twoPlaqEffAction
  norm_num [two_div_pi_mul_s3Moment_zero]

/-- Exact exponential identity connecting `twoPlaqEffAction` to the `SU(2)` Haar
    two-plaquette fiber integral. -/
theorem twoPlaqEffAction_exp_eq_fiber_integral (β : ℝ) (A B : SU2) :
    Real.exp (twoPlaqEffAction β (A * B⁻¹).val.q0) =
      ∫ u : SU2, Real.exp (β * (u.val.dot A.val + u.val.dot B.val)) ∂su2Haar := by
  rw [su2Haar_twoPlaq_fiber_integral_eq, twoPlaqEffAction]
  have hpos : 0 < (2 / Real.pi) * s3Moment (β * Real.sqrt (2 * (1 + (A * B⁻¹).val.q0))) 0 :=
    mul_pos (by positivity) (s3Moment_zero_pos _)
  exact Real.exp_log hpos

/-- **HEADLINE THEOREM 3 (`hasDerivAt_twoPlaqEffAction`):**
    Exact derivative of the decimated two-plaquette effective action on `(-1, ∞)`:
      `d/dc [twoPlaqEffAction β c] = (β / √(2 * (1 + c))) * su2BesselRatio (β * √(2 * (1 + c)))`. -/
theorem hasDerivAt_twoPlaqEffAction (β : ℝ) {c : ℝ} (hc : -1 < c) :
    HasDerivAt (twoPlaqEffAction β)
      ((β / Real.sqrt (2 * (1 + c))) * su2BesselRatio (β * Real.sqrt (2 * (1 + c)))) c := by
  have hpos : 0 < 2 * (1 + c) := by linarith
  have hne : 2 * (1 + c) ≠ 0 := ne_of_gt hpos
  have hsq_pos : 0 < Real.sqrt (2 * (1 + c)) := Real.sqrt_pos.mpr hpos
  have hsq_ne : Real.sqrt (2 * (1 + c)) ≠ 0 := ne_of_gt hsq_pos
  have hlin : HasDerivAt (fun t : ℝ => 2 * (1 + t)) 2 c := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 c :=
      (hasDerivAt_id c).const_add (1 : ℝ)
    simpa using h1.const_mul 2
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (2 * (1 + t)))
      (2 / (2 * Real.sqrt (2 * (1 + c)))) c :=
    hlin.sqrt hne
  have hz : HasDerivAt (fun t : ℝ => β * Real.sqrt (2 * (1 + t)))
      (β * (2 / (2 * Real.sqrt (2 * (1 + c))))) c :=
    hsqrt.const_mul β
  have hlog : HasDerivAt (fun z : ℝ => Real.log (s3Moment z 0))
      (su2BesselRatio (β * Real.sqrt (2 * (1 + c)))) (β * Real.sqrt (2 * (1 + c))) :=
    hasDerivAt_log_s3Moment_zero (β * Real.sqrt (2 * (1 + c)))
  have hcomp : HasDerivAt (fun t : ℝ => Real.log (s3Moment (β * Real.sqrt (2 * (1 + t))) 0))
      (su2BesselRatio (β * Real.sqrt (2 * (1 + c))) * (β * (2 / (2 * Real.sqrt (2 * (1 + c)))))) c := by
    simpa [Function.comp_def] using hlog.comp c hz
  have hadd : HasDerivAt (fun t : ℝ => Real.log (2 / Real.pi) +
      Real.log (s3Moment (β * Real.sqrt (2 * (1 + t))) 0))
      (su2BesselRatio (β * Real.sqrt (2 * (1 + c))) *
        (β * (2 / (2 * Real.sqrt (2 * (1 + c)))))) c :=
    hcomp.const_add (Real.log (2 / Real.pi))
  have hfun : (fun t : ℝ => Real.log (2 / Real.pi) +
      Real.log (s3Moment (β * Real.sqrt (2 * (1 + t))) 0)) = twoPlaqEffAction β := by
    funext t
    unfold twoPlaqEffAction
    rw [Real.log_mul (by positivity) (ne_of_gt (s3Moment_zero_pos _))]
  rw [hfun] at hadd
  convert hadd using 1
  field_simp [hsq_ne]

/-- Exact one-step decimated effective coupling at the small-field point `c = 1`:
    `β_eff(β) = (β / 2) * su2BesselRatio (2 * β)`. -/
noncomputable def twoPlaqEffCoupling (β : ℝ) : ℝ :=
  (β / 2) * su2BesselRatio (2 * β)

/-- **HEADLINE THEOREM 4 (`twoPlaq_effective_coupling_exact_derivative`):**
    At the small-field point `c = 1` (`A = B`, zero curvature), the exact
    derivative of `twoPlaqEffAction β` is `twoPlaqEffCoupling β = (β / 2) * su2BesselRatio (2 * β)`. -/
theorem twoPlaq_effective_coupling_exact_derivative (β : ℝ) :
    HasDerivAt (twoPlaqEffAction β) (twoPlaqEffCoupling β) 1 := by
  have h := hasDerivAt_twoPlaqEffAction β (by norm_num : (-1 : ℝ) < 1)
  have hsq : Real.sqrt (2 * (1 + (1 : ℝ))) = 2 := by
    have : (2 : ℝ) * (1 + 1) = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq] at h
  convert h using 1
  unfold twoPlaqEffCoupling
  ring_nf

/-- **HEADLINE THEOREM 5 (`twoPlaq_effective_coupling_weak_and_strong_bounds`):**
    Exact nonperturbative strong-coupling and weak-coupling bounds on the
    one-step decimated effective coupling `β_eff(β) = (β / 2) * su2BesselRatio (2 * β)`
    for ALL `β > 0`:
    1. **Strong-coupling area-law squaring:**
       `0 < β_eff(β) < β² / 4` (hence `β_eff(β) ≤ β² / 3`),
    2. **Weak-coupling exact classical halving + 1-loop Haar-measure shift:**
       `β / 2 - β * (3 * β + 10) / (2 * (4 * β² + 8 * β + 10)) ≤ β_eff(β)` and
       `β_eff(β) ≤ β / 2 - 3 * β / (2 * (4 * β + 3))`
       (both matching `β / 2 - 3 / 8 + O(1/β)` as `β → ∞`),
    3. **Global linear lower bound:**
       `β / 2 - 1 / 2 < β_eff(β)` (hence `β / 2 - 1 < β_eff(β)`). -/
theorem twoPlaq_effective_coupling_weak_and_strong_bounds {β : ℝ} (hβ : 0 < β) :
    (0 < twoPlaqEffCoupling β ∧ twoPlaqEffCoupling β < β ^ 2 / 4) ∧
    (β / 2 - β * (3 * β + 10) / (2 * (4 * β ^ 2 + 8 * β + 10)) ≤ twoPlaqEffCoupling β) ∧
    (twoPlaqEffCoupling β ≤ β / 2 - 3 * β / (2 * (4 * β + 3))) ∧
    (β / 2 - 1 / 2 < twoPlaqEffCoupling β) := by
  have h2β : 0 < 2 * β := by positivity
  have hpos : 0 < twoPlaqEffCoupling β :=
    mul_pos (by positivity) (su2BesselRatio_pos h2β)
  have hstrong : twoPlaqEffCoupling β < β ^ 2 / 4 := by
    unfold twoPlaqEffCoupling
    have hlt := su2BesselRatio_lt_div_four h2β
    nlinarith
  rcases su2BesselRatio_weak_coupling_bounds h2β with ⟨hlo, hhi, _⟩
  have hweak_lo :
      β / 2 - β * (3 * β + 10) / (2 * (4 * β ^ 2 + 8 * β + 10)) ≤ twoPlaqEffCoupling β := by
    unfold twoPlaqEffCoupling
    have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ β / 2)
    have hden1 : 2 * (2 * β) ^ 2 + 8 * (2 * β) + 20 ≠ 0 := by positivity
    have hden2 : 2 * (4 * β ^ 2 + 8 * β + 10) ≠ 0 := by positivity
    have halg : β / 2 * (1 - (3 * (2 * β) + 20) / (2 * (2 * β) ^ 2 + 8 * (2 * β) + 20)) =
        β / 2 - β * (3 * β + 10) / (2 * (4 * β ^ 2 + 8 * β + 10)) := by
      field_simp [hden1, hden2]
      ring
    linarith
  have hweak_hi :
      twoPlaqEffCoupling β ≤ β / 2 - 3 * β / (2 * (4 * β + 3)) := by
    unfold twoPlaqEffCoupling
    have hmul := mul_le_mul_of_nonneg_left hhi (by positivity : (0 : ℝ) ≤ β / 2)
    have hden1 : 2 * (2 * β) + 3 ≠ 0 := by positivity
    have hden2 : 2 * (4 * β + 3) ≠ 0 := by positivity
    have halg : β / 2 * (1 - 3 / (2 * (2 * β) + 3)) =
        β / 2 - 3 * β / (2 * (4 * β + 3)) := by
      field_simp [hden1, hden2]
      ring
    linarith
  have hlin_lo : β / 2 - 1 / 2 < twoPlaqEffCoupling β := by
    have hden_pos : 0 < 2 * (4 * β ^ 2 + 8 * β + 10) := by positivity
    have hlt : β * (3 * β + 10) / (2 * (4 * β ^ 2 + 8 * β + 10)) < 1 / 2 := by
      rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [sq_nonneg (β - 1)]
    linarith
  exact ⟨⟨hpos, hstrong⟩, hweak_lo, hweak_hi, hlin_lo⟩

/-- Corollary for `β ≥ 3 / 4`: explicit uniform 1-loop shift window
    `β / 2 - 1 / 2 < twoPlaqEffCoupling β ≤ β / 2 - 3 / 16`. -/
theorem twoPlaq_effective_coupling_window_ge_three_quarters {β : ℝ} (hβ : 3 / 4 ≤ β) :
    β / 2 - 1 / 2 < twoPlaqEffCoupling β ∧ twoPlaqEffCoupling β ≤ β / 2 - 3 / 16 := by
  have hβpos : 0 < β := by linarith
  rcases twoPlaq_effective_coupling_weak_and_strong_bounds hβpos with ⟨_, _, hhi, hlin⟩
  have hshift : (3 / 16 : ℝ) ≤ 3 * β / (2 * (4 * β + 3)) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) (by positivity)]
    linarith
  exact ⟨hlin, by linarith⟩

-- ============================================================================
-- Section 4: Exact Effective Action Oscillation & Global Lipschitz Bound
-- ============================================================================

/-- Continuity of `twoPlaqEffAction β` on all of `ℝ` (including at `c = -1`). -/
theorem continuous_twoPlaqEffAction (β : ℝ) : Continuous (twoPlaqEffAction β) := by
  have hm0_cont : Continuous (fun z : ℝ => s3Moment z 0) :=
    continuous_iff_continuousAt.mpr fun z => (hasDerivAt_s3Moment_zero z).continuousAt
  unfold twoPlaqEffAction
  refine Continuous.log ?_ (fun c => ne_of_gt (mul_pos (by positivity) (s3Moment_zero_pos _)))
  exact continuous_const.mul (hm0_cont.comp (continuous_const.mul
    (Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.add continuous_id)))))

/-- **Exact Singularity-Cancellation Derivative Bound (`twoPlaqEffAction_deriv_bounds`):**
    For ALL `β > 0` and ALL `c > -1`, the `1 / √(2 * (1 + c))` factor cancels
    against `su2BesselRatio (β r) < β r / 4`, giving the uniform derivative bound
      `0 < twoPlaqEffAction' β c < β² / 4`. -/
theorem twoPlaqEffAction_deriv_bounds {β c : ℝ} (hβ : 0 < β) (hc : -1 < c) :
    0 < (β / Real.sqrt (2 * (1 + c))) * su2BesselRatio (β * Real.sqrt (2 * (1 + c))) ∧
    (β / Real.sqrt (2 * (1 + c))) * su2BesselRatio (β * Real.sqrt (2 * (1 + c))) < β ^ 2 / 4 := by
  set r : ℝ := Real.sqrt (2 * (1 + c))
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hβr : 0 < β * r := mul_pos hβ hr
  have hpos : 0 < (β / r) * su2BesselRatio (β * r) :=
    mul_pos (div_pos hβ hr) (su2BesselRatio_pos hβr)
  have hlt : (β / r) * su2BesselRatio (β * r) < β ^ 2 / 4 := by
    have hbr := su2BesselRatio_lt_div_four hβr
    have hmul : (β / r) * su2BesselRatio (β * r) < (β / r) * ((β * r) / 4) :=
      mul_lt_mul_of_pos_left hbr (div_pos hβ hr)
    have hcancel : (β / r) * ((β * r) / 4) = β ^ 2 / 4 := by
      field_simp [ne_of_gt hr]
    linarith
  exact ⟨hpos, hlt⟩

/-- **Strict Monotonicity of `twoPlaqEffAction β` on `[-1, 1]` (`twoPlaqEffAction_strictMono`):**
    For all `β > 0`, `c ↦ twoPlaqEffAction β c` is strictly increasing on `[-1, 1]`. -/
theorem twoPlaqEffAction_strictMono {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (twoPlaqEffAction β) (Icc (-1 : ℝ) 1) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have hcont : ContinuousOn (twoPlaqEffAction β) (Icc c₁ c₂) :=
    (continuous_twoPlaqEffAction β).continuousOn
  have hdiff : ∀ x ∈ Ioo c₁ c₂, HasDerivAt (twoPlaqEffAction β)
      ((β / Real.sqrt (2 * (1 + x))) * su2BesselRatio (β * Real.sqrt (2 * (1 + x)))) x := by
    intro x hx
    exact hasDerivAt_twoPlaqEffAction β (lt_of_le_of_lt hc₁.1 hx.1)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (twoPlaqEffAction β) _ hlt hcont hdiff
  have hpos := (twoPlaqEffAction_deriv_bounds hβ (lt_of_le_of_lt hc₁.1 hξ.1)).1
  have hsub : 0 < c₂ - c₁ := by linarith
  have hdiv : 0 < (twoPlaqEffAction β c₂ - twoPlaqEffAction β c₁) / (c₂ - c₁) := by
    linarith
  have hnum : 0 < twoPlaqEffAction β c₂ - twoPlaqEffAction β c₁ := by
    exact (div_pos_iff_of_pos_right hsub).mp hdiv
  linarith

/-- **HEADLINE THEOREM 6 (`twoPlaqEffAction_lipschitz`):**
    Global Lipschitz bound on the entire interval `[-1, 1]` (including at the
    antipodal point `c = -1`) for ALL `β > 0`:
      `|twoPlaqEffAction β c₂ - twoPlaqEffAction β c₁| ≤ (β² / 4) * |c₂ - c₁|`. -/
theorem twoPlaqEffAction_lipschitz {β : ℝ} (hβ : 0 < β) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Icc (-1 : ℝ) 1) (hc₂ : c₂ ∈ Icc (-1 : ℝ) 1) :
    |twoPlaqEffAction β c₂ - twoPlaqEffAction β c₁| ≤ (β ^ 2 / 4) * |c₂ - c₁| := by
  have haux : ∀ {a b : ℝ}, -1 ≤ a → a < b →
      twoPlaqEffAction β b - twoPlaqEffAction β a ≤ (β ^ 2 / 4) * (b - a) ∧
      0 ≤ twoPlaqEffAction β b - twoPlaqEffAction β a := by
    intro a b ha hab
    have hcont : ContinuousOn (twoPlaqEffAction β) (Icc a b) :=
      (continuous_twoPlaqEffAction β).continuousOn
    have hdiff : ∀ x ∈ Ioo a b, HasDerivAt (twoPlaqEffAction β)
        ((β / Real.sqrt (2 * (1 + x))) * su2BesselRatio (β * Real.sqrt (2 * (1 + x)))) x :=
      fun x hx => hasDerivAt_twoPlaqEffAction β (lt_of_le_of_lt ha hx.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (twoPlaqEffAction β) _ hab hcont hdiff
    have ⟨hpos, hlt⟩ := twoPlaqEffAction_deriv_bounds hβ (lt_of_le_of_lt ha hξ.1)
    have hba : 0 < b - a := by linarith
    have heq : twoPlaqEffAction β b - twoPlaqEffAction β a =
        ((β / Real.sqrt (2 * (1 + ξ))) * su2BesselRatio (β * Real.sqrt (2 * (1 + ξ)))) * (b - a) := by
      have hne : b - a ≠ 0 := ne_of_gt hba
      rw [eq_div_iff hne] at hslope
      linarith
    rw [heq]
    exact ⟨mul_le_mul_of_nonneg_right hlt.le hba.le, mul_nonneg hpos.le hba.le⟩
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · have ⟨hhi, hlo⟩ := haux hc₁.1 hlt
    rw [abs_of_nonneg hlo, abs_of_nonneg (by linarith : 0 ≤ c₂ - c₁)]
    exact hhi
  · simp
  · have ⟨hhi, hlo⟩ := haux hc₂.1 hgt
    rw [abs_sub_comm (twoPlaqEffAction β c₂), abs_sub_comm c₂ c₁,
      abs_of_nonneg hlo, abs_of_nonneg (by linarith : 0 ≤ c₁ - c₂)]
    exact hhi

/-- Upper bound `twoPlaqEffAction β 1 ≤ 2 * β` for all `β ≥ 0`. -/
lemma twoPlaqEffAction_one_le_two_mul {β : ℝ} (hβ : 0 ≤ β) :
    twoPlaqEffAction β 1 ≤ 2 * β := by
  unfold twoPlaqEffAction
  have hsq : Real.sqrt (2 * (1 + (1 : ℝ))) = 2 := by
    have : (2 : ℝ) * (1 + 1) = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq]
  have hmom : s3Moment (β * 2) 0 ≤ Real.exp (2 * β) * s3Moment 0 0 := by
    have hrew : Real.exp (2 * β) * s3Moment 0 0 =
        ∫ x in (-1 : ℝ)..1, Real.exp (2 * β) * (x ^ 0 * s3Weight 0 x) := by
      unfold s3Moment
      rw [intervalIntegral.integral_const_mul]
    rw [hrew]
    unfold s3Moment
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (s3Moment_integrable (β * 2) 0 (-1) 1)
      ((s3Moment_integrable 0 0 (-1) 1).const_mul (Real.exp (2 * β))) ?_
    intro x hx
    simp only [pow_zero, one_mul, s3Weight, zero_mul, Real.exp_zero, one_mul]
    have hexp : Real.exp (β * 2 * x) ≤ Real.exp (2 * β) :=
      Real.exp_le_exp.mpr (by nlinarith [hx.2])
    exact mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _)
  have hprod : (2 / Real.pi) * s3Moment (β * 2) 0 ≤ Real.exp (2 * β) := by
    calc
      (2 / Real.pi) * s3Moment (β * 2) 0
          ≤ (2 / Real.pi) * (Real.exp (2 * β) * s3Moment 0 0) :=
            mul_le_mul_of_nonneg_left hmom (by positivity)
      _ = Real.exp (2 * β) * ((2 / Real.pi) * s3Moment 0 0) := by ring
      _ = Real.exp (2 * β) := by rw [two_div_pi_mul_s3Moment_zero, mul_one]
  have hpos : 0 < (2 / Real.pi) * s3Moment (β * 2) 0 :=
    mul_pos (by positivity) (s3Moment_zero_pos _)
  calc
    Real.log ((2 / Real.pi) * s3Moment (β * 2) 0)
        ≤ Real.log (Real.exp (2 * β)) := Real.log_le_log hpos hprod
    _ = 2 * β := Real.log_exp (2 * β)

/-- **HEADLINE THEOREM 7 (`twoPlaqEffAction_oscillation_bounds`):**
    Exact nonperturbative oscillation bounds for the two-plaquette decimated
    effective action on `c ∈ [-1, 1]` for ALL `β > 0`:
    1. `0 ≤ twoPlaqEffAction β c ≤ twoPlaqEffAction β 1`,
    2. Exact total oscillation `twoPlaqEffAction β 1 - twoPlaqEffAction β (-1) = twoPlaqEffAction β 1`,
    3. Uniform strong/weak upper envelope: `twoPlaqEffAction β 1 ≤ min (2 * β) (β² / 2)`. -/
theorem twoPlaqEffAction_oscillation_bounds {β : ℝ} (hβ : 0 < β) {c : ℝ}
    (hc : c ∈ Icc (-1 : ℝ) 1) :
    0 ≤ twoPlaqEffAction β c ∧
    twoPlaqEffAction β c ≤ twoPlaqEffAction β 1 ∧
    twoPlaqEffAction β 1 - twoPlaqEffAction β (-1) = twoPlaqEffAction β 1 ∧
    twoPlaqEffAction β 1 ≤ min (2 * β) (β ^ 2 / 2) := by
  have hmono := (twoPlaqEffAction_strictMono hβ).monotoneOn
  have h0 : 0 ≤ twoPlaqEffAction β c := by
    rw [← twoPlaqEffAction_neg_one β]
    exact hmono ⟨by norm_num, by norm_num⟩ hc hc.1
  have h1 : twoPlaqEffAction β c ≤ twoPlaqEffAction β 1 :=
    hmono hc ⟨by norm_num, by norm_num⟩ hc.2
  have hosc : twoPlaqEffAction β 1 - twoPlaqEffAction β (-1) = twoPlaqEffAction β 1 := by
    rw [twoPlaqEffAction_neg_one, sub_zero]
  have hle_lin : twoPlaqEffAction β 1 ≤ 2 * β := twoPlaqEffAction_one_le_two_mul hβ.le
  have hle_sq : twoPlaqEffAction β 1 ≤ β ^ 2 / 2 := by
    have hlip := twoPlaqEffAction_lipschitz hβ
      (⟨by norm_num, by norm_num⟩ : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1)
      (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Icc (-1 : ℝ) 1)
    rw [twoPlaqEffAction_neg_one, sub_zero] at hlip
    have h1nonneg : 0 ≤ twoPlaqEffAction β 1 :=
      le_trans h0 h1
    rw [abs_of_nonneg h1nonneg] at hlip
    have habs : |(1 : ℝ) - (-1 : ℝ)| = 2 := by norm_num
    rw [habs] at hlip
    linarith
  exact ⟨h0, h1, hosc, le_min hle_lin hle_sq⟩

end MathIR.YM.WilsonExactFiberDecimationFormula

/-! ## Axiom Audits -/

#print axioms MathIR.YM.WilsonExactFiberDecimationFormula.twoStaple_sum_norm_eq
#print axioms MathIR.YM.WilsonExactFiberDecimationFormula.su2Haar_twoPlaq_fiber_integral_eq
#print axioms MathIR.YM.WilsonExactFiberDecimationFormula.su2Haar_twoPlaq_fiber_integral_reTr_eq
#print axioms MathIR.YM.WilsonExactFiberDecimationFormula.su2BesselRatio_lt_div_four
#print axioms MathIR.YM.WilsonExactFiberDecimationFormula.besselRatio_le_weak_upper
#print axioms MathIR.YM.WilsonExactFiberDecimationFormula.su2BesselRatio_weak_coupling_bounds
#print axioms MathIR.YM.WilsonExactFiberDecimationFormula.hasDerivAt_twoPlaqEffAction
#print axioms MathIR.YM.WilsonExactFiberDecimationFormula.twoPlaq_effective_coupling_exact_derivative
#print axioms MathIR.YM.WilsonExactFiberDecimationFormula.twoPlaq_effective_coupling_weak_and_strong_bounds
#print axioms MathIR.YM.WilsonExactFiberDecimationFormula.twoPlaq_effective_coupling_window_ge_three_quarters
#print axioms MathIR.YM.WilsonExactFiberDecimationFormula.twoPlaqEffAction_deriv_bounds
#print axioms MathIR.YM.WilsonExactFiberDecimationFormula.twoPlaqEffAction_strictMono
#print axioms MathIR.YM.WilsonExactFiberDecimationFormula.twoPlaqEffAction_lipschitz
#print axioms MathIR.YM.WilsonExactFiberDecimationFormula.twoPlaqEffAction_oscillation_bounds
