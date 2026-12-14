/-
  MathIR/YM/WilsonChessboardAndClusterGapBridge.lean
  --------------------------------------------------
  Continuous `SU(2)` Character-Ratio Bounds & Osterwalder–Seiler Reflection-Positivity
  Chessboard Inequality (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`,
  zero warnings, standard axioms only).

  Addresses constructive Yang–Mills Priorities A, B & Alternative Routes (Categories C & D):
  1. **Exact All-Coupling Analytic Bounds on the Continuous `SU(2)` Fundamental Character Ratio
     `u₁(β) = s3Moment β 1 / s3Moment β 0 = I₂(β) / I₁(β)`** directly from the continuous
     `S³` Weyl/Lebesgue integral `ContinuousS3IntegralBridge.s3Moment`:
     - Exact zero-coupling second-moment identity via FTC on `x (1 - x²) √(1 - x²)`:
       `∫_0^1 (x² - 1/4) √(1 - x²) dx = 0`.
     - **Theorem 1 (`s3Moment_two_ge_quarter_zero`):** For all `β ≥ 0`,
       `(1 / 4 : ℝ) * s3Moment β 0 ≤ s3Moment β 2`, proved by reflection-symmetrizing on
       `[0, 1]` and applying the pointwise monotonicity sign-agreement of `(x² - 1/4)` and
       `cosh(β x) - cosh(β / 2)`.
     - **Theorem 2 (`u1_le_beta_div_four`, `u1_nonneg`, `u1_pos`):** Combining the continuous
       Schwinger–Dyson IBP recurrence `s3Moment_sd_base` with Theorem 1 gives
       `0 ≤ u1 β ≤ β / 4` for all `β ≥ 0`, with `0 < u1 β` for all `β > 0`.
     - **Theorem 3 (`u1_riccati_quadratic_bound`, `u1_le_riccati_sqrt`, `u1_lt_one`,
       `u1_at_two_le_half`):** Combining continuous Hankel positivity
       (`s3_hankel_integral_nonneg`) with `s3Moment_sd_base` yields the exact Riccati
       inequality `β * (u1 β)² + 3 * u1 β ≤ β` for all `β ≥ 0`, the closed-form all-coupling
       upper bound `u1 β ≤ (√(9 + 4 β²) - 3) / (2 β)` for all `β > 0`, strict contraction
       `u1 β < 1` for every `β > 0`, and the intermediate-coupling witness `u1 2 ≤ 1 / 2`.
  2. **Osterwalder–Seiler Reflection-Positivity Chessboard Inequality (`OSForm` 2-block &
     `2^k`-block iterated Cauchy–Schwarz):**
     - **Theorem 4 (`chessboard_two_block_bound`, `osterwalderSeiler_chessboard_two_block_bound`):**
       Square-root Cauchy–Schwarz `|F.B f g| ≤ √(F.B f f) * √(F.B g g)` on any `OSForm V`
       and directly on the continuous interacting Boltzmann pairing `osterwalderSeilerOSForm`.
     - **Theorem 5 (`chessboard_iterated_power_bound`, `chessboard_peierls_defect_suppression`):**
       Exact `2^k`-block Chessboard Estimate
       `|E blocks| ^ (2 ^ k) ≤ ∏ i : Fin (2 ^ k), E (constBlock k (blocks i))`
       for any `2^k`-block functional satisfying the dyadic reflection-positivity bound at
       every level `j < k`, together with the volume-uniform Peierls defect-suppression
       corollary `|E blocks| ≤ p ^ (S.card / 2 ^ k)`.

  `what_it_does_not_establish`:
  - Does NOT establish the multi-plaquette 4D `SU(2)` Wilson lattice mass gap or continuum
    limit; it establishes the exact all-coupling single-plaquette `u₁(β)` analytic bounds
    and the general `2^k`-block reflection-positivity chessboard inequality that feed into
    intermediate-coupling Peierls and cluster-expansion arguments.
  - Does NOT construct the periodic `2^k`-block reflection-positive Wilson expectation
    functional itself on `SU(2)^E`; `chessboard_iterated_power_bound` takes the dyadic
    reflection-positivity inequalities as explicit hypotheses.
  - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.OSHilbertCompletionBridge
import MathIR.YM.OsterwalderSeilerReflectionPositivityBridge

open scoped BigOperators
open MeasureTheory Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OsterwalderSeiler

namespace MathIR.YM.WilsonChessboardAndClusterGap

-- ============================================================================
-- Section 1: Exact Continuous `SU(2)` Fundamental Character Ratio `u₁(β)`
-- ============================================================================

/-- Continuous `SU(2)` fundamental character ratio
    `u₁(β) = I₂(β) / I₁(β) = s3Moment β 1 / s3Moment β 0`. -/
noncomputable def u1 (β : ℝ) : ℝ :=
  s3Moment β 1 / s3Moment β 0

/-- Antiderivative `G(x) = x (1 - x²) √(1 - x²)` whose derivative on `(0, 1)` is
    `(1 - 4 x²) √(1 - x²)`. -/
private noncomputable def quarterAnti (x : ℝ) : ℝ :=
  x * ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2))

private lemma quarterAnti_continuous : Continuous quarterAnti := by
  unfold quarterAnti
  fun_prop

private lemma hasDerivAt_quarterAnti {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt quarterAnti ((1 - 4 * x ^ 2) * Real.sqrt (1 - x ^ 2)) x := by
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
  have h3 : HasDerivAt (fun t : ℝ => (1 - t ^ 2) * Real.sqrt (1 - t ^ 2))
      ((-2 * x) * Real.sqrt (1 - x ^ 2) +
        (1 - x ^ 2) * ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2)))) x :=
    h1.mul h2
  have hprod : HasDerivAt quarterAnti
      (1 * ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2)) +
        x * ((-2 * x) * Real.sqrt (1 - x ^ 2) +
          (1 - x ^ 2) * ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))))) x :=
    (hasDerivAt_id x).mul h3
  convert hprod using 1
  field_simp [hsq_ne]
  rw [Real.sq_sqrt hpos.le]
  ring

/-- Exact zero-coupling integral identity via FTC:
    `∫_0^1 (x² - 1/4) √(1 - x²) dx = 0`. -/
lemma integral_zero_one_quarter_sub_sq_sqrt_eq_zero :
    ∫ x in (0 : ℝ)..1, (x ^ 2 - 1 / 4) * Real.sqrt (1 - x ^ 2) = 0 := by
  have hint1 : IntervalIntegrable (fun x : ℝ => (1 - 4 * x ^ 2) * Real.sqrt (1 - x ^ 2))
      volume 0 1 := by
    have hc : Continuous (fun x : ℝ => (1 - 4 * x ^ 2) * Real.sqrt (1 - x ^ 2)) := by fun_prop
    exact hc.intervalIntegrable 0 1
  have hftc : ∫ x in (0 : ℝ)..1, (1 - 4 * x ^ 2) * Real.sqrt (1 - x ^ 2) =
      quarterAnti 1 - quarterAnti 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
      quarterAnti_continuous.continuousOn (fun x hx => hasDerivAt_quarterAnti hx) hint1
  have hzero : ∫ x in (0 : ℝ)..1, (1 - 4 * x ^ 2) * Real.sqrt (1 - x ^ 2) = 0 := by
    rw [hftc]
    simp [quarterAnti]
  have hrew : (fun x : ℝ => (x ^ 2 - 1 / 4) * Real.sqrt (1 - x ^ 2)) =
      fun x : ℝ => (-(1 / 4 : ℝ)) * ((1 - 4 * x ^ 2) * Real.sqrt (1 - x ^ 2)) := by
    funext x
    ring
  rw [hrew, intervalIntegral.integral_const_mul, hzero, mul_zero]

/-- Pointwise sign-agreement lemma on `[0, 1]` for `β ≥ 0`:
    `(x² - 1/4) * (exp(β x) + exp(-β x) - (exp(β / 2) + exp(-β / 2))) ≥ 0`. -/
private lemma quarter_cosh_pointwise_nonneg {β x : ℝ} (hβ : 0 ≤ β)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ (x ^ 2 - 1 / 4) *
      (Real.exp (β * x) + Real.exp (-(β * x)) - (Real.exp (β / 2) + Real.exp (-(β / 2)))) := by
  have hfact :
      Real.exp (β * x) + Real.exp (-(β * x)) - (Real.exp (β / 2) + Real.exp (-(β / 2))) =
        (Real.exp (β * x) - Real.exp (β / 2)) * (1 - Real.exp (-(β * x + β / 2))) := by
    have h1 : Real.exp (β * x) * Real.exp (-(β * x + β / 2)) = Real.exp (-(β / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (β / 2) * Real.exp (-(β * x + β / 2)) = Real.exp (-(β * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  rw [hfact]
  have hsum_nonneg : 0 ≤ β * x + β / 2 := by nlinarith [hβ, hx.1]
  have hone_sub : 0 ≤ 1 - Real.exp (-(β * x + β / 2)) := by
    have hle : Real.exp (-(β * x + β / 2)) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (by linarith)
    simpa using sub_nonneg.mpr hle
  by_cases hhalf : (1 / 2 : ℝ) ≤ x
  · have hq : 0 ≤ x ^ 2 - 1 / 4 := by nlinarith [hx.1, hhalf]
    have hexp : 0 ≤ Real.exp (β * x) - Real.exp (β / 2) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hβ, hhalf]))
    exact mul_nonneg hq (mul_nonneg hexp hone_sub)
  · have hhalf' : x < 1 / 2 := lt_of_not_ge hhalf
    have hq : x ^ 2 - 1 / 4 ≤ 0 := by nlinarith [hx.1, hhalf']
    have hexp : Real.exp (β * x) - Real.exp (β / 2) ≤ 0 :=
      sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith [hβ, hhalf']))
    exact mul_nonneg_of_nonpos_of_nonpos hq (mul_nonpos_of_nonpos_of_nonneg hexp hone_sub)

/-- **Theorem 1 (`s3Moment_two_ge_quarter_zero`):**
    For all `β ≥ 0`, the continuous `S³` second moment satisfies
    `(1 / 4 : ℝ) * s3Moment β 0 ≤ s3Moment β 2`. -/
theorem s3Moment_two_ge_quarter_zero {β : ℝ} (hβ : 0 ≤ β) :
    (1 / 4 : ℝ) * s3Moment β 0 ≤ s3Moment β 2 := by
  let g : ℝ → ℝ := fun x => (x ^ 2 - 1 / 4) * s3Weight β x
  have hg_cont : Continuous g := by
    have : Continuous (fun x : ℝ => x ^ 2 - 1 / 4) := by fun_prop
    exact this.mul (s3Weight_continuous β)
  have hdiff : s3Moment β 2 - (1 / 4 : ℝ) * s3Moment β 0 = ∫ x in (-1 : ℝ)..1, g x := by
    have h0 := (s3Moment_integrable β 0 (-1) 1).const_mul (1 / 4 : ℝ)
    have h2 := s3Moment_integrable β 2 (-1) 1
    have hsub := intervalIntegral.integral_sub h2 h0
    have hpt : (fun x : ℝ => x ^ 2 * s3Weight β x - (1 / 4 : ℝ) * (x ^ 0 * s3Weight β x)) = g := by
      funext x
      simp only [g]
      ring
    rw [hpt, intervalIntegral.integral_const_mul] at hsub
    exact hsub.symm
  have hsplit :
      (∫ x in (-1 : ℝ)..0, g x) + (∫ x in (0 : ℝ)..1, g x) = ∫ x in (-1 : ℝ)..1, g x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-1) 0) (hg_cont.intervalIntegrable 0 1)
  have hneg :
      ∫ x in (-1 : ℝ)..0, g x =
        ∫ x in (0 : ℝ)..1, (x ^ 2 - 1 / 4) * Real.exp (-(β * x)) * Real.sqrt (1 - x ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 : ℝ)) g
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [g, s3Weight]
    have hneg_mul : β * -x = -(β * x) := by ring
    have hneg_sq : (-x) ^ 2 = x ^ 2 := neg_sq x
    rw [hneg_mul, hneg_sq]
    ring
  have hpos_int :
      ∫ x in (0 : ℝ)..1, g x =
        ∫ x in (0 : ℝ)..1, (x ^ 2 - 1 / 4) * Real.exp (β * x) * Real.sqrt (1 - x ^ 2) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [g, s3Weight]
    ring
  have hsymm_int :
      s3Moment β 2 - (1 / 4 : ℝ) * s3Moment β 0 =
        ∫ x in (0 : ℝ)..1,
          (x ^ 2 - 1 / 4) * (Real.exp (β * x) + Real.exp (-(β * x))) * Real.sqrt (1 - x ^ 2) := by
    rw [hdiff, ← hsplit, hneg, hpos_int]
    have hi1 : IntervalIntegrable
        (fun x : ℝ => (x ^ 2 - 1 / 4) * Real.exp (-(β * x)) * Real.sqrt (1 - x ^ 2)) volume 0 1 := by
      have hc : Continuous
          (fun x : ℝ => (x ^ 2 - 1 / 4) * Real.exp (-(β * x)) * Real.sqrt (1 - x ^ 2)) := by
        fun_prop
      exact hc.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable
        (fun x : ℝ => (x ^ 2 - 1 / 4) * Real.exp (β * x) * Real.sqrt (1 - x ^ 2)) volume 0 1 := by
      have hc : Continuous
          (fun x : ℝ => (x ^ 2 - 1 / 4) * Real.exp (β * x) * Real.sqrt (1 - x ^ 2)) := by
        fun_prop
      exact hc.intervalIntegrable 0 1
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  let c : ℝ := Real.exp (β / 2) + Real.exp (-(β / 2))
  have hnonneg :
      0 ≤ ∫ x in (0 : ℝ)..1,
        (x ^ 2 - 1 / 4) * (Real.exp (β * x) + Real.exp (-(β * x)) - c) * Real.sqrt (1 - x ^ 2) := by
    refine intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) ?_
    intro x hx
    exact mul_nonneg (quarter_cosh_pointwise_nonneg hβ hx) (Real.sqrt_nonneg _)
  have hsub_eq :
      (∫ x in (0 : ℝ)..1,
        (x ^ 2 - 1 / 4) * (Real.exp (β * x) + Real.exp (-(β * x)) - c) * Real.sqrt (1 - x ^ 2)) =
      (∫ x in (0 : ℝ)..1,
        (x ^ 2 - 1 / 4) * (Real.exp (β * x) + Real.exp (-(β * x))) * Real.sqrt (1 - x ^ 2)) -
      c * (∫ x in (0 : ℝ)..1, (x ^ 2 - 1 / 4) * Real.sqrt (1 - x ^ 2)) := by
    have hiA : IntervalIntegrable
        (fun x : ℝ => (x ^ 2 - 1 / 4) * (Real.exp (β * x) + Real.exp (-(β * x))) *
          Real.sqrt (1 - x ^ 2)) volume 0 1 := by
      have hc : Continuous (fun x : ℝ =>
          (x ^ 2 - 1 / 4) * (Real.exp (β * x) + Real.exp (-(β * x))) * Real.sqrt (1 - x ^ 2)) := by
        fun_prop
      exact hc.intervalIntegrable 0 1
    have hiB : IntervalIntegrable
        (fun x : ℝ => c * ((x ^ 2 - 1 / 4) * Real.sqrt (1 - x ^ 2))) volume 0 1 := by
      have hc : Continuous (fun x : ℝ => c * ((x ^ 2 - 1 / 4) * Real.sqrt (1 - x ^ 2))) := by
        fun_prop
      exact hc.intervalIntegrable 0 1
    have hpt :
        (fun x : ℝ =>
          (x ^ 2 - 1 / 4) * (Real.exp (β * x) + Real.exp (-(β * x)) - c) * Real.sqrt (1 - x ^ 2)) =
        fun x : ℝ =>
          (x ^ 2 - 1 / 4) * (Real.exp (β * x) + Real.exp (-(β * x))) * Real.sqrt (1 - x ^ 2) -
            c * ((x ^ 2 - 1 / 4) * Real.sqrt (1 - x ^ 2)) := by
      funext x
      ring
    rw [hpt, intervalIntegral.integral_sub hiA hiB, intervalIntegral.integral_const_mul]
  rw [hsub_eq, integral_zero_one_quarter_sub_sq_sqrt_eq_zero, mul_zero, sub_zero, ← hsymm_int]
    at hnonneg
  linarith

/-- Symmetrized `[0, 1]` formula for the first `S³` moment:
    `s3Moment β 1 = ∫_0^1 x (exp(β x) - exp(-β x)) √(1 - x²) dx`. -/
lemma s3Moment_one_eq_sinh_integral (β : ℝ) :
    s3Moment β 1 =
      ∫ x in (0 : ℝ)..1, x * (Real.exp (β * x) - Real.exp (-(β * x))) * Real.sqrt (1 - x ^ 2) := by
  let g : ℝ → ℝ := fun x => x ^ 1 * s3Weight β x
  have hg_cont : Continuous g := by
    have : Continuous (fun x : ℝ => x ^ 1) := by fun_prop
    exact this.mul (s3Weight_continuous β)
  have hsplit :
      (∫ x in (-1 : ℝ)..0, g x) + (∫ x in (0 : ℝ)..1, g x) = s3Moment β 1 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-1) 0) (hg_cont.intervalIntegrable 0 1)
  have hneg :
      ∫ x in (-1 : ℝ)..0, g x =
        ∫ x in (0 : ℝ)..1, -(x * Real.exp (-(β * x)) * Real.sqrt (1 - x ^ 2)) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 : ℝ)) g
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [g, s3Weight]
    have hneg_mul : β * -x = -(β * x) := by ring
    have hneg_sq : (-x) ^ 2 = x ^ 2 := neg_sq x
    rw [hneg_mul, hneg_sq]
    ring
  have hpos_int :
      ∫ x in (0 : ℝ)..1, g x =
        ∫ x in (0 : ℝ)..1, x * Real.exp (β * x) * Real.sqrt (1 - x ^ 2) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [g, s3Weight]
    ring
  rw [← hsplit, hneg, hpos_int]
  have hi1 : IntervalIntegrable
      (fun x : ℝ => -(x * Real.exp (-(β * x)) * Real.sqrt (1 - x ^ 2))) volume 0 1 := by
    have hc : Continuous (fun x : ℝ => -(x * Real.exp (-(β * x)) * Real.sqrt (1 - x ^ 2))) := by
      fun_prop
    exact hc.intervalIntegrable 0 1
  have hi2 : IntervalIntegrable
      (fun x : ℝ => x * Real.exp (β * x) * Real.sqrt (1 - x ^ 2)) volume 0 1 := by
    have hc : Continuous (fun x : ℝ => x * Real.exp (β * x) * Real.sqrt (1 - x ^ 2)) := by
      fun_prop
    exact hc.intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add hi1 hi2]
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

/-- For all `β ≥ 0`, `0 ≤ s3Moment β 1`. -/
theorem s3Moment_one_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ s3Moment β 1 := by
  rw [s3Moment_one_eq_sinh_integral]
  refine intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) ?_
  intro x hx
  have hdiff : 0 ≤ Real.exp (β * x) - Real.exp (-(β * x)) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hβ, hx.1]))
  exact mul_nonneg (mul_nonneg hx.1 hdiff) (Real.sqrt_nonneg _)

/-- For all `β > 0`, `0 < s3Moment β 1`. -/
theorem s3Moment_one_pos {β : ℝ} (hβ : 0 < β) : 0 < s3Moment β 1 := by
  rw [s3Moment_one_eq_sinh_integral]
  have hc : Continuous
      (fun x : ℝ => x * (Real.exp (β * x) - Real.exp (-(β * x))) * Real.sqrt (1 - x ^ 2)) := by
    fun_prop
  refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) hc.continuousOn ?_ ?_
  · intro x hx
    have hdiff : 0 ≤ Real.exp (β * x) - Real.exp (-(β * x)) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hβ.le, hx.1]))
    exact mul_nonneg (mul_nonneg hx.1.le hdiff) (Real.sqrt_nonneg _)
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hdiff : 0 < Real.exp (β * (1 / 2 : ℝ)) - Real.exp (-(β * (1 / 2 : ℝ))) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    have hsq : 0 < Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) :=
      Real.sqrt_pos.mpr (by norm_num)
    exact mul_pos (mul_pos (by norm_num) hdiff) hsq

/-- For all `β ≥ 0`, `0 ≤ u1 β`. -/
theorem u1_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ u1 β :=
  div_nonneg (s3Moment_one_nonneg hβ) (s3Moment_zero_pos β).le

/-- For all `β > 0`, `0 < u1 β`. -/
theorem u1_pos {β : ℝ} (hβ : 0 < β) : 0 < u1 β :=
  div_pos (s3Moment_one_pos hβ) (s3Moment_zero_pos β)

/-- **Theorem 2 (`u1_le_beta_div_four`):**
    For all `β ≥ 0`, the continuous `SU(2)` fundamental character ratio satisfies
    `u1 β ≤ β / 4`. -/
theorem u1_le_beta_div_four {β : ℝ} (hβ : 0 ≤ β) : u1 β ≤ β / 4 := by
  have hm0 : 0 < s3Moment β 0 := s3Moment_zero_pos β
  have hsd := s3Moment_sd_base β
  have hm2 := s3Moment_two_ge_quarter_zero hβ
  have h3m1 : 3 * s3Moment β 1 ≤ (3 / 4 : ℝ) * β * s3Moment β 0 := by
    nlinarith
  have hm1 : s3Moment β 1 ≤ (β / 4) * s3Moment β 0 := by linarith
  unfold u1
  exact (div_le_iff₀ hm0).mpr hm1

/-- Cauchy–Schwarz on `s3Moment` derived directly from `s3_hankel_integral_nonneg`:
    `(s3Moment β 1)² ≤ s3Moment β 0 * s3Moment β 2`. -/
theorem s3Moment_one_sq_le_zero_mul_two (β : ℝ) :
    (s3Moment β 1) ^ 2 ≤ s3Moment β 0 * s3Moment β 2 := by
  let p : Polynomial ℝ :=
    Polynomial.C (s3Moment β 0) * Polynomial.X - Polynomial.C (s3Moment β 1)
  have hhankel := s3_hankel_integral_nonneg β p
  have hexpand :
      (∫ x in (-1 : ℝ)..1, (p.eval x) ^ 2 * s3Weight β x) =
        s3Moment β 0 * (s3Moment β 0 * s3Moment β 2 - (s3Moment β 1) ^ 2) := by
    have hpt :
        (fun x : ℝ => (p.eval x) ^ 2 * s3Weight β x) =
          fun x : ℝ =>
            (s3Moment β 0) ^ 2 * (x ^ 2 * s3Weight β x) -
              (2 * s3Moment β 0 * s3Moment β 1) * (x ^ 1 * s3Weight β x) +
              (s3Moment β 1) ^ 2 * (x ^ 0 * s3Weight β x) := by
      funext x
      simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    rw [hpt]
    have i2 := (s3Moment_integrable β 2 (-1) 1).const_mul ((s3Moment β 0) ^ 2)
    have i1 := (s3Moment_integrable β 1 (-1) 1).const_mul (2 * s3Moment β 0 * s3Moment β 1)
    have i0 := (s3Moment_integrable β 0 (-1) 1).const_mul ((s3Moment β 1) ^ 2)
    rw [intervalIntegral.integral_add (i2.sub i1) i0,
        intervalIntegral.integral_sub i2 i1,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    change (s3Moment β 0) ^ 2 * s3Moment β 2 -
        (2 * s3Moment β 0 * s3Moment β 1) * s3Moment β 1 +
        (s3Moment β 1) ^ 2 * s3Moment β 0 = _
    ring
  rw [hexpand] at hhankel
  have hm0 : 0 < s3Moment β 0 := s3Moment_zero_pos β
  nlinarith

/-- **Theorem 3a (`u1_riccati_quadratic_bound`):**
    For all `β ≥ 0`, `β * (u1 β)² + 3 * u1 β ≤ β`. -/
theorem u1_riccati_quadratic_bound {β : ℝ} (hβ : 0 ≤ β) :
    β * (u1 β) ^ 2 + 3 * u1 β ≤ β := by
  have hm0 : 0 < s3Moment β 0 := s3Moment_zero_pos β
  have hm0_ne : s3Moment β 0 ≠ 0 := ne_of_gt hm0
  have hcs := s3Moment_one_sq_le_zero_mul_two β
  have hsd := s3Moment_sd_base β
  have hu1_sq : (u1 β) ^ 2 ≤ s3Moment β 2 / s3Moment β 0 := by
    unfold u1
    rw [div_pow, div_le_div_iff₀ (pow_pos hm0 2) hm0]
    nlinarith
  have hmul : β * (u1 β) ^ 2 ≤ β * (s3Moment β 2 / s3Moment β 0) :=
    mul_le_mul_of_nonneg_left hu1_sq hβ
  have hsd_div : β * (s3Moment β 2 / s3Moment β 0) = β - 3 * u1 β := by
    unfold u1
    field_simp [hm0_ne]
    linarith
  linarith

/-- **Theorem 3b (`u1_le_riccati_sqrt`):**
    Closed-form all-coupling Riccati upper bound: for all `β > 0`,
    `u1 β ≤ (Real.sqrt (9 + 4 * β ^ 2) - 3) / (2 * β)`. -/
theorem u1_le_riccati_sqrt {β : ℝ} (hβ : 0 < β) :
    u1 β ≤ (Real.sqrt (9 + 4 * β ^ 2) - 3) / (2 * β) := by
  have hquad := u1_riccati_quadratic_bound hβ.le
  have hu1_nn : 0 ≤ u1 β := u1_nonneg hβ.le
  have hsq : (2 * β * u1 β + 3) ^ 2 ≤ 9 + 4 * β ^ 2 := by
    nlinarith
  have hrad_nn : 0 ≤ 9 + 4 * β ^ 2 := by positivity
  have hlin : 2 * β * u1 β + 3 ≤ Real.sqrt (9 + 4 * β ^ 2) := by
    have hsqrt_sq : (Real.sqrt (9 + 4 * β ^ 2)) ^ 2 = 9 + 4 * β ^ 2 := Real.sq_sqrt hrad_nn
    nlinarith [Real.sqrt_nonneg (9 + 4 * β ^ 2), mul_nonneg hβ.le hu1_nn]
  have h2β : 0 < 2 * β := by linarith
  exact (le_div_iff₀ h2β).mpr (by linarith)

/-- **Theorem 3c (`u1_lt_one`):**
    Strict contraction `u1 β < 1` for every `β > 0`. -/
theorem u1_lt_one {β : ℝ} (hβ : 0 < β) : u1 β < 1 := by
  have hquad := u1_riccati_quadratic_bound hβ.le
  have hu1_pos : 0 < u1 β := u1_pos hβ
  by_contra hge
  have hge' : 1 ≤ u1 β := le_of_not_gt hge
  have hsq : 1 ≤ (u1 β) ^ 2 := by nlinarith
  nlinarith

/-- **Theorem 3d (`u1_at_two_le_half`):**
    Exact intermediate-coupling witness: `u1 2 ≤ 1 / 2`. -/
theorem u1_at_two_le_half : u1 2 ≤ 1 / 2 := by
  have h := u1_le_beta_div_four (β := (2 : ℝ)) (by norm_num)
  linarith

-- ============================================================================
-- Section 2: Osterwalder–Seiler Reflection-Positivity Chessboard Inequality
-- ============================================================================

/-- **Theorem 4 (`chessboard_two_block_bound`):**
    Exact square-root 2-block Cauchy–Schwarz bound on any reflection-positive
    pairing `F : OSForm V`:
    `|F.B f g| ≤ Real.sqrt (F.B f f) * Real.sqrt (F.B g g)`. -/
theorem chessboard_two_block_bound {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : OSForm V) (f g : V) :
    |F.B f g| ≤ Real.sqrt (F.B f f) * Real.sqrt (F.B g g) := by
  have hcs := F.cauchy_schwarz f g
  have hff : 0 ≤ F.B f f := F.nonneg f
  have hgg : 0 ≤ F.B g g := F.nonneg g
  have hrhs_sq : (Real.sqrt (F.B f f) * Real.sqrt (F.B g g)) ^ 2 = F.B f f * F.B g g := by
    rw [mul_pow, Real.sq_sqrt hff, Real.sq_sqrt hgg]
  have habs_sq : |F.B f g| ^ 2 = (F.B f g) ^ 2 := sq_abs _
  nlinarith [abs_nonneg (F.B f g),
    mul_nonneg (Real.sqrt_nonneg (F.B f f)) (Real.sqrt_nonneg (F.B g g))]

/-- Direct specialization of `chessboard_two_block_bound` to the continuous interacting
    Boltzmann reflection-positive pairing `osterwalderSeilerOSForm` from
    `OsterwalderSeilerReflectionPositivityBridge`. -/
theorem osterwalderSeiler_chessboard_two_block_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : ℕ} (S_plus : BoundedMeasurableObs Ω)
    (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (A : Fin m → BoundedMeasurableObs Ω)
    (f g : BoundedMeasurableObs Ω) :
    let F := osterwalderSeilerOSForm μ S_plus c hc A
    |F.B f g| ≤ Real.sqrt (F.B f f) * Real.sqrt (F.B g g) :=
  chessboard_two_block_bound (osterwalderSeilerOSForm μ S_plus c hc A) f g

section DyadicChessboard

variable {α : Type*}

/-- Constant (disseminated) `2^k`-block configuration filled with a single block observable `a`. -/
def constBlock (k : ℕ) (a : α) : Fin (2 ^ k) → α :=
  fun _ => a

/-- Concatenation of two `2^j`-block configurations into a `2^(j+1)`-block configuration. -/
def appendBlocks {j : ℕ} (L R : Fin (2 ^ j) → α) : Fin (2 ^ (j + 1)) → α :=
  fun i =>
    if h : i.1 < 2 ^ j then
      L ⟨i.1, h⟩
    else
      R ⟨i.1 - 2 ^ j, by
        have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ', two_mul]
        have hi : i.1 < 2 ^ j + 2 ^ j := hpow ▸ i.2
        omega⟩

/-- Left `2^j`-block half of a `2^(j+1)`-block configuration. -/
def leftHalf {j : ℕ} (b : Fin (2 ^ (j + 1)) → α) : Fin (2 ^ j) → α :=
  fun i => b ⟨i.1, by
    have hi := i.2
    rw [pow_succ']
    omega⟩

/-- Right `2^j`-block half of a `2^(j+1)`-block configuration. -/
def rightHalf {j : ℕ} (b : Fin (2 ^ (j + 1)) → α) : Fin (2 ^ j) → α :=
  fun i => b ⟨2 ^ j + i.1, by
    have hi := i.2
    rw [pow_succ']
    omega⟩

/-- Periodic repetition of a `2^j`-block configuration to fill a `2^k`-block lattice (`j ≤ k`). -/
def repeatBlocks {k : ℕ} (j : ℕ) (_hj : j ≤ k) (b : Fin (2 ^ j) → α) : Fin (2 ^ k) → α :=
  fun i => b ⟨i.1 % 2 ^ j, Nat.mod_lt i.1 (Nat.two_pow_pos j)⟩

lemma appendBlocks_leftHalf_rightHalf {j : ℕ} (b : Fin (2 ^ (j + 1)) → α) :
    appendBlocks (leftHalf b) (rightHalf b) = b := by
  funext i
  unfold appendBlocks leftHalf rightHalf
  by_cases h : i.1 < 2 ^ j
  · simp [h]
  · simp only [h, ↓reduceDIte]
    congr 1
    ext
    change 2 ^ j + (i.1 - 2 ^ j) = i.1
    omega

lemma repeatBlocks_self {k : ℕ} (b : Fin (2 ^ k) → α) :
    repeatBlocks k le_rfl b = b := by
  funext i
  unfold repeatBlocks
  congr 1
  ext
  exact Nat.mod_eq_of_lt i.2

lemma repeatBlocks_zero {k : ℕ} (b : Fin (2 ^ 0) → α) :
    repeatBlocks 0 (Nat.zero_le k) b = constBlock k (b ⟨0, by norm_num⟩) := by
  funext i
  unfold repeatBlocks constBlock
  congr 1
  ext
  change i.1 % 2 ^ 0 = 0
  rw [pow_zero]
  exact Nat.mod_one i.1

lemma repeatBlocks_append_diag {k j : ℕ} (hj : j + 1 ≤ k) (b : Fin (2 ^ j) → α) :
    repeatBlocks (j + 1) hj (appendBlocks b b) = repeatBlocks j (Nat.le_of_succ_le hj) b := by
  funext i
  unfold repeatBlocks appendBlocks
  have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
    rw [pow_succ']
    omega
  have hmod_lt : i.1 % 2 ^ (j + 1) < 2 ^ j + 2 ^ j := by
    rw [← hpow]
    exact Nat.mod_lt i.1 (Nat.two_pow_pos (j + 1))
  have hmod_eq : (i.1 % 2 ^ (j + 1)) % 2 ^ j = i.1 % 2 ^ j :=
    Nat.mod_mod_of_dvd i.1 ⟨2, by rw [pow_succ]⟩
  by_cases h : i.1 % 2 ^ (j + 1) < 2 ^ j
  · simp only [h, ↓reduceDIte]
    congr 1
    ext
    change i.1 % 2 ^ (j + 1) = i.1 % 2 ^ j
    rw [← hmod_eq, Nat.mod_eq_of_lt h]
  · simp only [h, ↓reduceDIte]
    congr 1
    ext
    change i.1 % 2 ^ (j + 1) - 2 ^ j = i.1 % 2 ^ j
    have hlt_sub : i.1 % 2 ^ (j + 1) - 2 ^ j < 2 ^ j := by omega
    have h1 : (i.1 % 2 ^ (j + 1) - 2 ^ j) + 2 ^ j = i.1 % 2 ^ (j + 1) := by omega
    calc
      i.1 % 2 ^ (j + 1) - 2 ^ j
          = (i.1 % 2 ^ (j + 1) - 2 ^ j) % 2 ^ j := (Nat.mod_eq_of_lt hlt_sub).symm
      _ = ((i.1 % 2 ^ (j + 1) - 2 ^ j) + 2 ^ j) % 2 ^ j := (Nat.add_mod_right _ _).symm
      _ = (i.1 % 2 ^ (j + 1)) % 2 ^ j := by rw [h1]
      _ = i.1 % 2 ^ j := hmod_eq

/-- Product of a function over `Fin (2 ^ (j + 1))` splits into left-half and right-half products. -/
lemma prod_fin_two_pow_succ {j : ℕ} (f : Fin (2 ^ (j + 1)) → ℝ) :
    (∏ i : Fin (2 ^ (j + 1)), f i) =
      (∏ i : Fin (2 ^ j), f ⟨i.1, by rw [pow_succ']; omega⟩) *
        (∏ i : Fin (2 ^ j), f ⟨2 ^ j + i.1, by rw [pow_succ']; omega⟩) := by
  let e : Fin (2 ^ j + 2 ^ j) ≃ Fin (2 ^ (j + 1)) :=
    finCongr (by rw [pow_succ']; omega)
  rw [← Equiv.prod_comp e f, Fin.prod_univ_add]
  rfl

/-- Inductive core of the `2^k`-block chessboard estimate at dyadic level `j ≤ k`. -/
private lemma chessboard_iterated_power_bound_aux {k : ℕ}
    (E : (Fin (2 ^ k) → α) → ℝ)
    (hRP : ∀ (j : ℕ) (hj : j + 1 ≤ k) (L R : Fin (2 ^ j) → α),
      (E (repeatBlocks (j + 1) hj (appendBlocks L R))) ^ 2 ≤
        E (repeatBlocks (j + 1) hj (appendBlocks L L)) *
          E (repeatBlocks (j + 1) hj (appendBlocks R R)))
    (hNonneg : ∀ (j : ℕ) (hj : j < k) (b : Fin (2 ^ j) → α),
      0 ≤ E (repeatBlocks j (Nat.le_of_lt hj) b))
    (hConstNonneg : ∀ a : α, 0 ≤ E (constBlock k a)) :
    ∀ (j : ℕ) (hj : j ≤ k) (b : Fin (2 ^ j) → α),
      |E (repeatBlocks j hj b)| ^ (2 ^ j) ≤ ∏ i : Fin (2 ^ j), E (constBlock k (b i)) := by
  intro j
  induction j with
  | zero =>
    intro hj b
    rw [repeatBlocks_zero]
    simp only [pow_zero, pow_one]
    have hnn := hConstNonneg (b ⟨0, by norm_num⟩)
    rw [abs_of_nonneg hnn]
    have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, by norm_num⟩} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
      have hx := x.2
      norm_num at hx
      omega
    rw [huniv, Finset.prod_singleton]
  | succ j ih =>
    intro hj b
    have hj_lt : j < k := hj
    have hj_le : j ≤ k := Nat.le_of_lt hj_lt
    let L := leftHalf b
    let R := rightHalf b
    have hstep := hRP j hj L R
    rw [appendBlocks_leftHalf_rightHalf,
        repeatBlocks_append_diag hj L,
        repeatBlocks_append_diag hj R] at hstep
    have hL_nn : 0 ≤ E (repeatBlocks j hj_le L) := hNonneg j hj_lt L
    have hR_nn : 0 ≤ E (repeatBlocks j hj_le R) := hNonneg j hj_lt R
    have hstep_abs :
        |E (repeatBlocks (j + 1) hj b)| ^ 2 ≤
          |E (repeatBlocks j hj_le L)| * |E (repeatBlocks j hj_le R)| := by
      rw [sq_abs, abs_of_nonneg hL_nn, abs_of_nonneg hR_nn]
      exact hstep
    have hpow_le :
        (|E (repeatBlocks (j + 1) hj b)| ^ 2) ^ (2 ^ j) ≤
          (|E (repeatBlocks j hj_le L)| * |E (repeatBlocks j hj_le R)|) ^ (2 ^ j) :=
      pow_le_pow_left₀ (sq_nonneg _) hstep_abs (2 ^ j)
    have hpow_lhs :
        |E (repeatBlocks (j + 1) hj b)| ^ (2 ^ (j + 1)) =
          (|E (repeatBlocks (j + 1) hj b)| ^ 2) ^ (2 ^ j) := by
      rw [← pow_mul, pow_succ']
    have hihL := ih hj_le L
    have hihR := ih hj_le R
    have hprod_split :
        (∏ i : Fin (2 ^ (j + 1)), E (constBlock k (b i))) =
          (∏ i : Fin (2 ^ j), E (constBlock k (L i))) *
            (∏ i : Fin (2 ^ j), E (constBlock k (R i))) :=
      prod_fin_two_pow_succ (fun i => E (constBlock k (b i)))
    calc
      |E (repeatBlocks (j + 1) hj b)| ^ (2 ^ (j + 1))
          = (|E (repeatBlocks (j + 1) hj b)| ^ 2) ^ (2 ^ j) := hpow_lhs
      _ ≤ (|E (repeatBlocks j hj_le L)| * |E (repeatBlocks j hj_le R)|) ^ (2 ^ j) := hpow_le
      _ = |E (repeatBlocks j hj_le L)| ^ (2 ^ j) * |E (repeatBlocks j hj_le R)| ^ (2 ^ j) :=
            mul_pow _ _ _
      _ ≤ (∏ i : Fin (2 ^ j), E (constBlock k (L i))) *
            (∏ i : Fin (2 ^ j), E (constBlock k (R i))) :=
            mul_le_mul hihL hihR (pow_nonneg (abs_nonneg _) _)
              (Finset.prod_nonneg fun i _ => hConstNonneg (L i))
      _ = ∏ i : Fin (2 ^ (j + 1)), E (constBlock k (b i)) := hprod_split.symm

/-- **Theorem 5 (`chessboard_iterated_power_bound`):**
    Exact `2^k`-block Osterwalder–Seiler Reflection-Positivity Chessboard Estimate:
    for any `2^k`-block functional `E` satisfying the dyadic reflection-positivity
    bound at every level `j < k`,
    `|E blocks| ^ (2 ^ k) ≤ ∏ i : Fin (2 ^ k), E (constBlock k (blocks i))`. -/
theorem chessboard_iterated_power_bound {k : ℕ}
    (E : (Fin (2 ^ k) → α) → ℝ)
    (hRP : ∀ (j : ℕ) (hj : j + 1 ≤ k) (L R : Fin (2 ^ j) → α),
      (E (repeatBlocks (j + 1) hj (appendBlocks L R))) ^ 2 ≤
        E (repeatBlocks (j + 1) hj (appendBlocks L L)) *
          E (repeatBlocks (j + 1) hj (appendBlocks R R)))
    (hNonneg : ∀ (j : ℕ) (hj : j < k) (b : Fin (2 ^ j) → α),
      0 ≤ E (repeatBlocks j (Nat.le_of_lt hj) b))
    (hConstNonneg : ∀ a : α, 0 ≤ E (constBlock k a))
    (blocks : Fin (2 ^ k) → α) :
    |E blocks| ^ (2 ^ k) ≤ ∏ i : Fin (2 ^ k), E (constBlock k (blocks i)) := by
  have h := chessboard_iterated_power_bound_aux E hRP hNonneg hConstNonneg k le_rfl blocks
  rwa [repeatBlocks_self] at h

/-- **Peierls Defect-Suppression Corollary (Power Form):**
    If every defect block `i ∈ S` has disseminated expectation `E (constBlock k (blocks i)) ≤ p`
    and every normal block `i ∉ S` has `E (constBlock k (blocks i)) ≤ 1`, then
    `|E blocks| ^ (2 ^ k) ≤ p ^ S.card`. -/
theorem chessboard_peierls_defect_power_bound {k : ℕ}
    (E : (Fin (2 ^ k) → α) → ℝ)
    (hRP : ∀ (j : ℕ) (hj : j + 1 ≤ k) (L R : Fin (2 ^ j) → α),
      (E (repeatBlocks (j + 1) hj (appendBlocks L R))) ^ 2 ≤
        E (repeatBlocks (j + 1) hj (appendBlocks L L)) *
          E (repeatBlocks (j + 1) hj (appendBlocks R R)))
    (hNonneg : ∀ (j : ℕ) (hj : j < k) (b : Fin (2 ^ j) → α),
      0 ≤ E (repeatBlocks j (Nat.le_of_lt hj) b))
    (hConstNonneg : ∀ a : α, 0 ≤ E (constBlock k a))
    (blocks : Fin (2 ^ k) → α)
    (S : Finset (Fin (2 ^ k))) (p : ℝ)
    (hDef : ∀ i ∈ S, E (constBlock k (blocks i)) ≤ p)
    (hNorm : ∀ i ∉ S, E (constBlock k (blocks i)) ≤ 1) :
    |E blocks| ^ (2 ^ k) ≤ p ^ S.card := by
  have hcb := chessboard_iterated_power_bound E hRP hNonneg hConstNonneg blocks
  have hprod_le :
      (∏ i : Fin (2 ^ k), E (constBlock k (blocks i))) ≤
        ∏ i : Fin (2 ^ k), (if i ∈ S then p else 1) := by
    refine Finset.prod_le_prod (fun i _ => hConstNonneg (blocks i)) ?_
    intro i _
    by_cases hi : i ∈ S
    · simp [hi, hDef i hi]
    · simp [hi, hNorm i hi]
  have hprod_eval :
      (∏ i : Fin (2 ^ k), (if i ∈ S then p else 1)) = p ^ S.card := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hfilt : Finset.filter (fun x : Fin (2 ^ k) => x ∈ S) Finset.univ = S := by
      ext x
      simp
    rw [hfilt]
  exact hcb.trans (hprod_le.trans hprod_eval.le)

/-- **Volume-Uniform Peierls Defect-Suppression Corollary (Root Form):**
    Under the hypotheses of `chessboard_peierls_defect_power_bound` with `0 ≤ p`,
    `|E blocks| ≤ p ^ ((S.card : ℝ) / (2 ^ k : ℝ))`. -/
theorem chessboard_peierls_defect_suppression {k : ℕ}
    (E : (Fin (2 ^ k) → α) → ℝ)
    (hRP : ∀ (j : ℕ) (hj : j + 1 ≤ k) (L R : Fin (2 ^ j) → α),
      (E (repeatBlocks (j + 1) hj (appendBlocks L R))) ^ 2 ≤
        E (repeatBlocks (j + 1) hj (appendBlocks L L)) *
          E (repeatBlocks (j + 1) hj (appendBlocks R R)))
    (hNonneg : ∀ (j : ℕ) (hj : j < k) (b : Fin (2 ^ j) → α),
      0 ≤ E (repeatBlocks j (Nat.le_of_lt hj) b))
    (hConstNonneg : ∀ a : α, 0 ≤ E (constBlock k a))
    (blocks : Fin (2 ^ k) → α)
    (S : Finset (Fin (2 ^ k))) (p : ℝ) (hp : 0 ≤ p)
    (hDef : ∀ i ∈ S, E (constBlock k (blocks i)) ≤ p)
    (hNorm : ∀ i ∉ S, E (constBlock k (blocks i)) ≤ 1) :
    |E blocks| ≤ p ^ ((S.card : ℝ) / (2 ^ k : ℝ)) := by
  have hpow := chessboard_peierls_defect_power_bound E hRP hNonneg hConstNonneg blocks S p hDef hNorm
  have hN_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hinv_nn : 0 ≤ (1 : ℝ) / (2 ^ k : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) hpow hinv_nn
  have hlhs : (|E blocks| ^ (2 ^ k)) ^ ((1 : ℝ) / (2 ^ k : ℝ)) = |E blocks| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    have hmul : ((2 ^ k : ℕ) : ℝ) * ((1 : ℝ) / (2 ^ k : ℝ)) = 1 := by
      push_cast
      field_simp [ne_of_gt hN_pos]
    rw [hmul, Real.rpow_one]
  have hrhs : (p ^ S.card) ^ ((1 : ℝ) / (2 ^ k : ℝ)) = p ^ ((S.card : ℝ) / (2 ^ k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp]
    congr 1
    ring
  rwa [hlhs, hrhs] at hrpow

end DyadicChessboard

end MathIR.YM.WilsonChessboardAndClusterGap

#print axioms MathIR.YM.WilsonChessboardAndClusterGap.s3Moment_two_ge_quarter_zero
#print axioms MathIR.YM.WilsonChessboardAndClusterGap.u1_nonneg
#print axioms MathIR.YM.WilsonChessboardAndClusterGap.u1_pos
#print axioms MathIR.YM.WilsonChessboardAndClusterGap.u1_le_beta_div_four
#print axioms MathIR.YM.WilsonChessboardAndClusterGap.s3Moment_one_sq_le_zero_mul_two
#print axioms MathIR.YM.WilsonChessboardAndClusterGap.u1_riccati_quadratic_bound
#print axioms MathIR.YM.WilsonChessboardAndClusterGap.u1_le_riccati_sqrt
#print axioms MathIR.YM.WilsonChessboardAndClusterGap.u1_lt_one
#print axioms MathIR.YM.WilsonChessboardAndClusterGap.u1_at_two_le_half
#print axioms MathIR.YM.WilsonChessboardAndClusterGap.chessboard_two_block_bound
#print axioms MathIR.YM.WilsonChessboardAndClusterGap.osterwalderSeiler_chessboard_two_block_bound
#print axioms MathIR.YM.WilsonChessboardAndClusterGap.chessboard_iterated_power_bound
#print axioms MathIR.YM.WilsonChessboardAndClusterGap.chessboard_peierls_defect_power_bound
#print axioms MathIR.YM.WilsonChessboardAndClusterGap.chessboard_peierls_defect_suppression
