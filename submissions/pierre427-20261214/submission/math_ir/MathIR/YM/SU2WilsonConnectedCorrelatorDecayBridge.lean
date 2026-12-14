/-
  MathIR/YM/SU2WilsonConnectedCorrelatorDecayBridge.lean
  ------------------------------------------------------
  Unconditional Excited-Sector Non-Triviality on the Physical Finite-Volume
  Product-Haar 4D `SU(2)` Wilson Measure, Exact Higher-Moment Continuous `S³`
  Positivity & Catalan Recursion, and Exact All-Representation `SU(2)` Character
  Ratio Monotonicity & Decay (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero
  `sorry`, zero warnings, standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities B & C):
  1. **Unconditional Excited-Sector Non-Triviality Directly on the Finite-Volume
     Product-Haar 4D `SU(2)` Wilson Measure (`wilsonMeasure (prodHaar lat.L su2HaarOnSU2) β P`):**
     - Defines the exact connected plaquette–plaquette covariance `wilsonPlaqCov lat β P p₁ p₂`
       on the actual continuous product-Haar finite-volume Wilson measure.
     - Proves symmetry (`wilsonPlaqCov_symm`), exact variance representation
       (`wilsonPlaqCov_self_eq_var`), nonnegativity (`wilsonPlaqCov_self_nonneg`),
       variance upper bound `≤ 1` (`wilsonPlaqCov_self_le_one`), Cauchy–Schwarz
       (`wilsonPlaqCov_sq_le_mul`), and uniform-in-volume/coupling bound
       `|wilsonPlaqCov lat β P p₁ p₂| ≤ 1` (`abs_wilsonPlaqCov_le_one`).
     - Proves that for ANY simple plaquette `p` containing a link `l0` once
       (`PlaqContainsOnce l0 p`), the pushforward of `U ↦ SU2.halfTr (plaqHolonomy U p)`
       under `prodHaar lat.L su2HaarOnSU2` is identically `weylSemicircleMeasure`
       (`map_halfTr_plaqHolonomy_prodHaar`), yielding the exact centered second moment
       `∫ U, (halfTr (U_p) - c)² d(prodHaar) = 1 / 4 + c²` (`prodHaar_plaq_centered_sq_eq`).
     - **Theorem 1 (`wilsonPlaqCov_self_ge_quarter_exp`, `wilsonPlaqCov_self_pos_of_single_link`):**
       For EVERY finite lattice `lat`, EVERY plaquette set `P`, EVERY coupling `β : ℝ`,
       and EVERY simple plaquette `p` (`PlaqContainsOnce l0 p`),
       `(1 / 4 : ℝ) * Real.exp (-2 * |β| * P.card) ≤ wilsonPlaqCov lat β P p p`
       and unconditionally `0 < wilsonPlaqCov lat β P p p`.
  2. **Exact Higher-Moment Continuous `S³` Positivity, Zero-Coupling Catalan Recursion,
     and Strict Even-Moment Monotonicity:**
     - Exact zero-coupling even-moment recursion
       `(2 m + 4) * s3Moment 0 (2 m + 2) = (2 m + 1) * s3Moment 0 (2 m)` (`s3Moment_zero_even_rec`),
       yielding exact Catalan-scaled closed values `m₂/m₀ = 1/4`, `m₄/m₀ = 1/8`, `m₆/m₀ = 5/64`.
     - Exact zero-coupling odd-moment vanishing `s3Moment 0 (2 m + 1) = 0`
       (`s3Moment_zero_odd_eq_zero`).
     - Strict all-coupling even-moment positivity `0 < s3Moment z (2 m)` (`s3Moment_even_pos`)
       and strict even-moment monotonicity `s3Moment z (2 m + 2) < s3Moment z (2 m)`
       (`s3Moment_even_strictAnti`).
  3. **Exact All-Representation `SU(2)` Character Ratios `u_n(β) = I_{n+1}(β) / I_1(β)`:**
     - Defines `besselCosInt β n := ∫ θ in 0..π, cos(n θ) exp(β cos θ) dθ` (`= π I_n(β)`),
       `besselSinPowInt β n := ∫ θ in 0..π, (sin θ)^(2n) exp(β cos θ) dθ`, and
       `su2CharRatio β n := besselCosInt β (n + 1) / besselCosInt β 1`.
     - Proves the exact Poisson integral representation
       `besselCosInt β n = (β^n / (2n - 1)!!) * besselSinPowInt β n` (`besselCosInt_eq_poisson`)
       for ALL `n : ℕ` and ALL `β : ℝ` via continuous Schwinger–Dyson integration by parts.
     - Proves `su2CharRatio β 0 = 1`, `su2CharRatio β 1 = u1 β` (linking directly to
       `WilsonChessboardAndClusterGap.u1`), strict positivity `0 < su2CharRatio β n`,
       strict all-coupling representation monotonicity `su2CharRatio β (n + 1) < su2CharRatio β n`
       (`su2CharRatio_strictAnti`), strict contraction `su2CharRatio β n < 1` (`n ≥ 1`),
       super-exponential factorial upper bound `su2CharRatio β n ≤ β^n / (2n + 1)!!`,
       and geometric bound `su2CharRatio β n ≤ (β / 3)^n` for all `β > 0`, `n : ℕ`.

  `what_it_does_not_establish`:
  - The explicit variance lower bound `(1/4) exp(-2 |β| |P|)` is finite-volume; establishing
    a volume-uniform strictly positive lower bound on connected plaquette variance at arbitrary
    coupling `β` requires the thermodynamic limit / reflection-positivity spectral representation.
  - Does not establish spatial exponential decay of connected plaquette–plaquette correlations
    at large coupling `β` or the 4D continuum Yang–Mills mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge
import MathIR.YM.SU2ProductHaarWilsonAreaLawBridge
import MathIR.YM.WilsonChessboardAndClusterGapBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.WilsonChessboardAndClusterGap

namespace MathIR.YM.SU2WilsonConnectedCorrelatorDecay

-- ============================================================================
-- Section 2 First (Zero-Coupling & Higher-Moment Continuous `S³` Identities)
-- ============================================================================
-- Placed before Section 1 so the exact zero-coupling moments `m₁(0) = 0` and
-- `m₂(0) = (1/4) m₀(0)` are immediately available for the product-Haar variance.

section ContinuousS3HigherMoments

/-- Exact all-order zero-coupling `S³` even-moment recursion from continuous Schwinger–Dyson IBP:
    `(2 m + 4) * s3Moment 0 (2 m + 2) = (2 m + 1) * s3Moment 0 (2 m)`. -/
theorem s3Moment_zero_even_rec (m : ℕ) :
    ((2 * m + 4 : ℕ) : ℝ) * s3Moment 0 (2 * m + 2) =
      ((2 * m + 1 : ℕ) : ℝ) * s3Moment 0 (2 * m) := by
  have hsd := s3Moment_sd_succ 0 (2 * m)
  simp only [zero_mul, zero_add] at hsd
  linarith

/-- Exact zero-coupling `S³` second moment ratio: `s3Moment 0 2 / s3Moment 0 0 = 1 / 4`. -/
theorem s3Moment_zero_two_div_zero :
    s3Moment 0 2 / s3Moment 0 0 = 1 / 4 := by
  have h0 : 0 < s3Moment 0 0 := s3Moment_zero_pos 0
  have hrec := s3Moment_zero_even_rec 0
  norm_num at hrec
  rw [div_eq_iff h0.ne']
  linarith

/-- Exact zero-coupling `S³` fourth moment ratio: `s3Moment 0 4 / s3Moment 0 0 = 1 / 8`. -/
theorem s3Moment_zero_four_div_zero :
    s3Moment 0 4 / s3Moment 0 0 = 1 / 8 := by
  have h0 : 0 < s3Moment 0 0 := s3Moment_zero_pos 0
  have hrec0 := s3Moment_zero_even_rec 0
  have hrec1 := s3Moment_zero_even_rec 1
  norm_num at hrec0 hrec1
  rw [div_eq_iff h0.ne']
  linarith

/-- Exact zero-coupling `S³` sixth moment ratio: `s3Moment 0 6 / s3Moment 0 0 = 5 / 64`. -/
theorem s3Moment_zero_six_div_zero :
    s3Moment 0 6 / s3Moment 0 0 = 5 / 64 := by
  have h0 : 0 < s3Moment 0 0 := s3Moment_zero_pos 0
  have hrec0 := s3Moment_zero_even_rec 0
  have hrec1 := s3Moment_zero_even_rec 1
  have hrec2 := s3Moment_zero_even_rec 2
  norm_num at hrec0 hrec1 hrec2
  rw [div_eq_iff h0.ne']
  linarith

/-- Exact zero-coupling odd-moment vanishing on `S³`:
    `s3Moment 0 (2 m + 1) = 0` for every `m : ℕ`. -/
theorem s3Moment_zero_odd_eq_zero (m : ℕ) :
    s3Moment 0 (2 * m + 1) = 0 := by
  unfold s3Moment
  have hsplit :
      (∫ x in (-1 : ℝ)..0, x ^ (2 * m + 1) * s3Weight 0 x) +
        (∫ x in (0 : ℝ)..1, x ^ (2 * m + 1) * s3Weight 0 x) =
      ∫ x in (-1 : ℝ)..1, x ^ (2 * m + 1) * s3Weight 0 x :=
    intervalIntegral.integral_add_adjacent_intervals
      (s3Moment_integrable 0 (2 * m + 1) (-1) 0)
      (s3Moment_integrable 0 (2 * m + 1) 0 1)
  have hneg :
      ∫ x in (-1 : ℝ)..0, x ^ (2 * m + 1) * s3Weight 0 x =
        -(∫ x in (0 : ℝ)..1, x ^ (2 * m + 1) * s3Weight 0 x) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun x : ℝ => x ^ (2 * m + 1) * s3Weight 0 x) (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at hcomp
    have hodd :
        (fun x : ℝ => (-x) ^ (2 * m + 1) * s3Weight 0 (-x)) =
          fun x : ℝ => -(x ^ (2 * m + 1) * s3Weight 0 x) := by
      funext x
      have hpow : (-x) ^ (2 * m + 1) = -(x ^ (2 * m + 1)) := by
        rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
        ring
      have hw : s3Weight 0 (-x) = s3Weight 0 x := by
        simp [s3Weight]
      rw [hpow, hw]
      ring
    rw [hodd, intervalIntegral.integral_neg] at hcomp
    linarith
  linarith

/-- Strict positivity of EVERY even continuous `S³` moment at EVERY coupling `z : ℝ`:
    `0 < s3Moment z (2 * m)`. -/
theorem s3Moment_even_pos (z : ℝ) (m : ℕ) :
    0 < s3Moment z (2 * m) := by
  unfold s3Moment
  have hcont : Continuous (fun x : ℝ => x ^ (2 * m) * s3Weight z x) :=
    (continuous_pow (2 * m)).mul (s3Weight_continuous z)
  refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
    hcont.continuousOn (fun x _ => ?_) ?_
  · have hpow : 0 ≤ x ^ (2 * m) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg x) m
    exact mul_nonneg hpow (s3Weight_nonneg z x)
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * m) := by positivity
    exact mul_pos hpow (s3Weight_pos z (1 / 2) ⟨by norm_num, by norm_num⟩)

/-- Strict monotonicity of even continuous `S³` moments at EVERY coupling `z : ℝ`:
    `s3Moment z (2 * m + 2) < s3Moment z (2 * m)`. -/
theorem s3Moment_even_strictAnti (z : ℝ) (m : ℕ) :
    s3Moment z (2 * m + 2) < s3Moment z (2 * m) := by
  have hdiff :
      s3Moment z (2 * m) - s3Moment z (2 * m + 2) =
        ∫ x in (-1 : ℝ)..1, x ^ (2 * m) * (1 - x ^ 2) * s3Weight z x := by
    unfold s3Moment
    rw [← intervalIntegral.integral_sub
      (s3Moment_integrable z (2 * m) (-1) 1)
      (s3Moment_integrable z (2 * m + 2) (-1) 1)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [pow_add]
    ring
  have hpos : 0 < ∫ x in (-1 : ℝ)..1, x ^ (2 * m) * (1 - x ^ 2) * s3Weight z x := by
    have hcont : Continuous (fun x : ℝ => x ^ (2 * m) * (1 - x ^ 2) * s3Weight z x) :=
      ((continuous_pow (2 * m)).mul (continuous_const.sub (continuous_pow 2))).mul
        (s3Weight_continuous z)
    refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
      hcont.continuousOn (fun x hx => ?_) ?_
    · have hpow : 0 ≤ x ^ (2 * m) := by
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg x) m
      have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      exact mul_nonneg (mul_nonneg hpow h1) (s3Weight_nonneg z x)
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * m) := by positivity
      have h1 : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ 2 := by norm_num
      exact mul_pos (mul_pos hpow h1) (s3Weight_pos z (1 / 2) ⟨by norm_num, by norm_num⟩)
  linarith

end ContinuousS3HigherMoments

-- ============================================================================
-- Section 1: Unconditional Excited-Sector Non-Triviality on Finite-Volume
--            Product-Haar 4D `SU(2)` Wilson Measure
-- ============================================================================

section WilsonPlaqCovariance

/-- Exact connected plaquette–plaquette covariance on the physical finite-volume
    product-Haar `SU(2)` Wilson measure `wilsonMeasure (prodHaar lat.L su2HaarOnSU2) β P`. -/
noncomputable def wilsonPlaqCov (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst))
    (p₁ p₂ : Plaq lat.src lat.dst) : ℝ :=
  letI := lat.fintypeL
  wilsonExpect (prodHaar lat.L su2HaarOnSU2) β P
      (fun U => SU2.halfTr (plaqHolonomy U p₁) * SU2.halfTr (plaqHolonomy U p₂)) -
    wilsonExpect (prodHaar lat.L su2HaarOnSU2) β P
      (fun U => SU2.halfTr (plaqHolonomy U p₁)) *
    wilsonExpect (prodHaar lat.L su2HaarOnSU2) β P
      (fun U => SU2.halfTr (plaqHolonomy U p₂))

/-- Symmetry of connected plaquette–plaquette covariance:
    `wilsonPlaqCov lat β P p₁ p₂ = wilsonPlaqCov lat β P p₂ p₁`. -/
theorem wilsonPlaqCov_symm (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst)) (p₁ p₂ : Plaq lat.src lat.dst) :
    wilsonPlaqCov lat β P p₁ p₂ = wilsonPlaqCov lat β P p₂ p₁ := by
  unfold wilsonPlaqCov
  have hmul :
      (fun U : lat.L → SU2 => SU2.halfTr (plaqHolonomy U p₁) * SU2.halfTr (plaqHolonomy U p₂)) =
        fun U => SU2.halfTr (plaqHolonomy U p₂) * SU2.halfTr (plaqHolonomy U p₁) := by
    funext U; ring
  rw [hmul, mul_comm (wilsonExpect _ _ _ (fun U => SU2.halfTr (plaqHolonomy U p₁)))]

private lemma integrable_plaq_mul_wilsonWeight (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst)) (p : Plaq lat.src lat.dst) :
    letI := lat.fintypeL
    Integrable (fun U : lat.L → SU2 => SU2.halfTr (plaqHolonomy U p) * wilsonWeight β P U)
      (prodHaar lat.L su2HaarOnSU2) := by
  letI := lat.fintypeL
  have hmeas : Measurable (fun U : lat.L → SU2 =>
      SU2.halfTr (plaqHolonomy U p) * wilsonWeight β P U) :=
    (SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)).mul (measurable_wilsonWeight β P)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (Real.exp (|β| * (P.card : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
  calc
    |SU2.halfTr (plaqHolonomy U p)| * wilsonWeight β P U
      ≤ 1 * wilsonWeight β P U :=
        mul_le_mul_of_nonneg_right (SU2.abs_halfTr_le_one _) (wilsonWeight_pos β P U).le
    _ = wilsonWeight β P U := one_mul _
    _ ≤ Real.exp (|β| * (P.card : ℝ)) := (wilsonWeight_pos_and_bounded β P U).2

private lemma integrable_plaq_prod_mul_wilsonWeight (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst)) (p₁ p₂ : Plaq lat.src lat.dst) :
    letI := lat.fintypeL
    Integrable (fun U : lat.L → SU2 =>
      (SU2.halfTr (plaqHolonomy U p₁) * SU2.halfTr (plaqHolonomy U p₂)) * wilsonWeight β P U)
      (prodHaar lat.L su2HaarOnSU2) := by
  letI := lat.fintypeL
  have hmeas : Measurable (fun U : lat.L → SU2 =>
      (SU2.halfTr (plaqHolonomy U p₁) * SU2.halfTr (plaqHolonomy U p₂)) * wilsonWeight β P U) :=
    ((SU2.measurable_halfTr.comp (measurable_plaqHolonomy p₁)).mul
      (SU2.measurable_halfTr.comp (measurable_plaqHolonomy p₂))).mul (measurable_wilsonWeight β P)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (Real.exp (|β| * (P.card : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
  have h12 : |SU2.halfTr (plaqHolonomy U p₁)| * |SU2.halfTr (plaqHolonomy U p₂)| ≤ 1 := by
    calc
      |SU2.halfTr (plaqHolonomy U p₁)| * |SU2.halfTr (plaqHolonomy U p₂)|
        ≤ 1 * 1 := mul_le_mul (SU2.abs_halfTr_le_one _) (SU2.abs_halfTr_le_one _)
          (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc
    |SU2.halfTr (plaqHolonomy U p₁)| * |SU2.halfTr (plaqHolonomy U p₂)| * wilsonWeight β P U
      ≤ 1 * wilsonWeight β P U :=
        mul_le_mul_of_nonneg_right h12 (wilsonWeight_pos β P U).le
    _ = wilsonWeight β P U := one_mul _
    _ ≤ Real.exp (|β| * (P.card : ℝ)) := (wilsonWeight_pos_and_bounded β P U).2

private lemma wilsonPlaqCov_eq_centered (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst)) (p₁ p₂ : Plaq lat.src lat.dst) :
    letI := lat.fintypeL
    let μ := prodHaar lat.L su2HaarOnSU2
    let m₁ := wilsonExpect μ β P (fun U => SU2.halfTr (plaqHolonomy U p₁))
    let m₂ := wilsonExpect μ β P (fun U => SU2.halfTr (plaqHolonomy U p₂))
    wilsonPlaqCov lat β P p₁ p₂ =
      wilsonExpect μ β P (fun U =>
        (SU2.halfTr (plaqHolonomy U p₁) - m₁) * (SU2.halfTr (plaqHolonomy U p₂) - m₂)) := by
  letI := lat.fintypeL
  set μ := prodHaar lat.L su2HaarOnSU2
  set m₁ := wilsonExpect μ β P (fun U => SU2.halfTr (plaqHolonomy U p₁))
  set m₂ := wilsonExpect μ β P (fun U => SU2.halfTr (plaqHolonomy U p₂))
  have hZpos : 0 < wilsonZ μ β P := wilsonZ_pos μ β P
  have hint12 := integrable_plaq_prod_mul_wilsonWeight lat β P p₁ p₂
  have hint1 := (integrable_plaq_mul_wilsonWeight lat β P p₁).const_mul m₂
  have hint2 := (integrable_plaq_mul_wilsonWeight lat β P p₂).const_mul m₁
  have hintw := (integrable_wilsonWeight μ β P).const_mul (m₁ * m₂)
  have hexpand :
      (fun U : lat.L → SU2 =>
        ((SU2.halfTr (plaqHolonomy U p₁) - m₁) * (SU2.halfTr (plaqHolonomy U p₂) - m₂)) *
          wilsonWeight β P U) =
      fun U =>
        (((SU2.halfTr (plaqHolonomy U p₁) * SU2.halfTr (plaqHolonomy U p₂)) * wilsonWeight β P U -
            m₂ * (SU2.halfTr (plaqHolonomy U p₁) * wilsonWeight β P U)) -
            m₁ * (SU2.halfTr (plaqHolonomy U p₂) * wilsonWeight β P U)) +
            (m₁ * m₂) * wilsonWeight β P U := by
    funext U; ring
  unfold wilsonPlaqCov wilsonExpect
  change (wilsonZ μ β P)⁻¹ *
      ∫ U, (SU2.halfTr (plaqHolonomy U p₁) * SU2.halfTr (plaqHolonomy U p₂)) *
        wilsonWeight β P U ∂μ - m₁ * m₂ =
    (wilsonZ μ β P)⁻¹ *
      ∫ U, ((SU2.halfTr (plaqHolonomy U p₁) - m₁) * (SU2.halfTr (plaqHolonomy U p₂) - m₂)) *
        wilsonWeight β P U ∂μ
  rw [hexpand]
  have hsub1 : Integrable (fun U : lat.L → SU2 =>
      (SU2.halfTr (plaqHolonomy U p₁) * SU2.halfTr (plaqHolonomy U p₂)) * wilsonWeight β P U -
        m₂ * (SU2.halfTr (plaqHolonomy U p₁) * wilsonWeight β P U)) μ := hint12.sub hint1
  have hsub2 : Integrable (fun U : lat.L → SU2 =>
      ((SU2.halfTr (plaqHolonomy U p₁) * SU2.halfTr (plaqHolonomy U p₂)) * wilsonWeight β P U -
        m₂ * (SU2.halfTr (plaqHolonomy U p₁) * wilsonWeight β P U)) -
        m₁ * (SU2.halfTr (plaqHolonomy U p₂) * wilsonWeight β P U)) μ := hsub1.sub hint2
  rw [integral_add hsub2 hintw,
      integral_sub hsub1 hint2,
      integral_sub hint12 hint1,
      integral_const_mul, integral_const_mul, integral_const_mul]
  change _ = (wilsonZ μ β P)⁻¹ *
    ((∫ U, (SU2.halfTr (plaqHolonomy U p₁) * SU2.halfTr (plaqHolonomy U p₂)) *
        wilsonWeight β P U ∂μ -
      m₂ * ∫ U, SU2.halfTr (plaqHolonomy U p₁) * wilsonWeight β P U ∂μ -
      m₁ * ∫ U, SU2.halfTr (plaqHolonomy U p₂) * wilsonWeight β P U ∂μ) +
      m₁ * m₂ * wilsonZ μ β P)
  have hm1_eq : (wilsonZ μ β P)⁻¹ *
      ∫ U, SU2.halfTr (plaqHolonomy U p₁) * wilsonWeight β P U ∂μ = m₁ := rfl
  have hm2_eq : (wilsonZ μ β P)⁻¹ *
      ∫ U, SU2.halfTr (plaqHolonomy U p₂) * wilsonWeight β P U ∂μ = m₂ := rfl
  have hZinv : (wilsonZ μ β P)⁻¹ * wilsonZ μ β P = 1 := inv_mul_cancel₀ hZpos.ne'
  linear_combination m₂ * hm1_eq + m₁ * hm2_eq - (m₁ * m₂) * hZinv

/-- Exact variance representation of the diagonal plaquette covariance:
    `wilsonPlaqCov lat β P p p = E[(halfTr(U_p) - E[halfTr(U_p)])²]`. -/
theorem wilsonPlaqCov_self_eq_var (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst)) (p : Plaq lat.src lat.dst) :
    letI := lat.fintypeL
    let μ := prodHaar lat.L su2HaarOnSU2
    let m := wilsonExpect μ β P (fun U => SU2.halfTr (plaqHolonomy U p))
    wilsonPlaqCov lat β P p p =
      wilsonExpect μ β P (fun U => (SU2.halfTr (plaqHolonomy U p) - m) ^ 2) := by
  letI := lat.fintypeL
  simpa [sq] using wilsonPlaqCov_eq_centered lat β P p p

/-- Nonnegativity of diagonal plaquette variance: `0 ≤ wilsonPlaqCov lat β P p p`. -/
theorem wilsonPlaqCov_self_nonneg (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst)) (p : Plaq lat.src lat.dst) :
    0 ≤ wilsonPlaqCov lat β P p p := by
  letI := lat.fintypeL
  rw [wilsonPlaqCov_self_eq_var]
  unfold wilsonExpect
  have hZpos : 0 < wilsonZ (prodHaar lat.L su2HaarOnSU2) β P :=
    wilsonZ_pos (prodHaar lat.L su2HaarOnSU2) β P
  refine mul_nonneg (inv_pos.mpr hZpos).le ?_
  refine integral_nonneg fun U => ?_
  exact mul_nonneg (sq_nonneg _) (wilsonWeight_pos β P U).le

/-- Uniform upper bound on diagonal plaquette variance: `wilsonPlaqCov lat β P p p ≤ 1`. -/
theorem wilsonPlaqCov_self_le_one (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst)) (p : Plaq lat.src lat.dst) :
    wilsonPlaqCov lat β P p p ≤ 1 := by
  letI := lat.fintypeL
  set μ := prodHaar lat.L su2HaarOnSU2
  have hZpos : 0 < wilsonZ μ β P := wilsonZ_pos μ β P
  have hsq_le :
      wilsonExpect μ β P (fun U => SU2.halfTr (plaqHolonomy U p) * SU2.halfTr (plaqHolonomy U p)) ≤ 1 := by
    unfold wilsonExpect
    have hint := integrable_plaq_prod_mul_wilsonWeight lat β P p p
    have hle :
        ∫ U, (SU2.halfTr (plaqHolonomy U p) * SU2.halfTr (plaqHolonomy U p)) *
            wilsonWeight β P U ∂μ ≤ wilsonZ μ β P := by
      refine integral_mono hint (integrable_wilsonWeight μ β P) fun U => ?_
      have h1 : SU2.halfTr (plaqHolonomy U p) * SU2.halfTr (plaqHolonomy U p) ≤ 1 := by
        have habs := SU2.abs_halfTr_le_one (plaqHolonomy U p)
        nlinarith [abs_le.mp habs]
      calc
        (SU2.halfTr (plaqHolonomy U p) * SU2.halfTr (plaqHolonomy U p)) * wilsonWeight β P U
          ≤ 1 * wilsonWeight β P U :=
            mul_le_mul_of_nonneg_right h1 (wilsonWeight_pos β P U).le
        _ = wilsonWeight β P U := one_mul _
    calc
      (wilsonZ μ β P)⁻¹ *
          ∫ U, (SU2.halfTr (plaqHolonomy U p) * SU2.halfTr (plaqHolonomy U p)) *
            wilsonWeight β P U ∂μ
        ≤ (wilsonZ μ β P)⁻¹ * wilsonZ μ β P :=
          mul_le_mul_of_nonneg_left hle (inv_pos.mpr hZpos).le
      _ = 1 := inv_mul_cancel₀ hZpos.ne'
  unfold wilsonPlaqCov
  have hmsq : 0 ≤ wilsonExpect μ β P (fun U => SU2.halfTr (plaqHolonomy U p)) *
      wilsonExpect μ β P (fun U => SU2.halfTr (plaqHolonomy U p)) := mul_self_nonneg _
  linarith

/-- Cauchy–Schwarz inequality for connected plaquette–plaquette covariances:
    `(wilsonPlaqCov lat β P p₁ p₂)² ≤ wilsonPlaqCov lat β P p₁ p₁ * wilsonPlaqCov lat β P p₂ p₂`. -/
theorem wilsonPlaqCov_sq_le_mul (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst)) (p₁ p₂ : Plaq lat.src lat.dst) :
    (wilsonPlaqCov lat β P p₁ p₂) ^ 2 ≤
      wilsonPlaqCov lat β P p₁ p₁ * wilsonPlaqCov lat β P p₂ p₂ := by
  letI := lat.fintypeL
  set μ := prodHaar lat.L su2HaarOnSU2
  set m₁ := wilsonExpect μ β P (fun U => SU2.halfTr (plaqHolonomy U p₁))
  set m₂ := wilsonExpect μ β P (fun U => SU2.halfTr (plaqHolonomy U p₂))
  have hZpos : 0 < wilsonZ μ β P := wilsonZ_pos μ β P
  have hquad : ∀ t : ℝ,
      0 ≤ t ^ 2 * wilsonPlaqCov lat β P p₁ p₁ +
          2 * t * wilsonPlaqCov lat β P p₁ p₂ +
          wilsonPlaqCov lat β P p₂ p₂ := by
    intro t
    have hnonneg :
        0 ≤ (wilsonZ μ β P)⁻¹ *
          ∫ U, (t * (SU2.halfTr (plaqHolonomy U p₁) - m₁) +
              (SU2.halfTr (plaqHolonomy U p₂) - m₂)) ^ 2 * wilsonWeight β P U ∂μ :=
      mul_nonneg (inv_pos.mpr hZpos).le
        (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (wilsonWeight_pos β P U).le)
    have hint_c : ∀ p : Plaq lat.src lat.dst, ∀ m : ℝ,
        Integrable (fun U : lat.L → SU2 =>
          (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 * wilsonWeight β P U) μ := by
      intro p m
      have hmeas : Measurable (fun U : lat.L → SU2 =>
          (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 * wilsonWeight β P U) :=
        (((SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)).sub measurable_const).pow_const 2).mul
          (measurable_wilsonWeight β P)
      refine Integrable.of_bound hmeas.aestronglyMeasurable
        ((1 + |m|) ^ 2 * Real.exp (|β| * (P.card : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (wilsonWeight_pos β P U)]
      have h1 : |SU2.halfTr (plaqHolonomy U p) - m| ≤ 1 + |m| := by
        calc
          |SU2.halfTr (plaqHolonomy U p) - m|
            ≤ |SU2.halfTr (plaqHolonomy U p)| + |m| := abs_sub _ _
          _ ≤ 1 + |m| := by linarith [SU2.abs_halfTr_le_one (plaqHolonomy U p)]
      have hsq : (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 ≤ (1 + |m|) ^ 2 := by
        have h1' : (|SU2.halfTr (plaqHolonomy U p) - m|) ^ 2 ≤ (1 + |m|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa [sq_abs] using h1'
      exact mul_le_mul hsq (wilsonWeight_pos_and_bounded β P U).2
        (wilsonWeight_pos β P U).le (sq_nonneg _)
    have hint_cross :
        Integrable (fun U : lat.L → SU2 =>
          ((SU2.halfTr (plaqHolonomy U p₁) - m₁) * (SU2.halfTr (plaqHolonomy U p₂) - m₂)) *
            wilsonWeight β P U) μ := by
      have hmeas : Measurable (fun U : lat.L → SU2 =>
          ((SU2.halfTr (plaqHolonomy U p₁) - m₁) * (SU2.halfTr (plaqHolonomy U p₂) - m₂)) *
            wilsonWeight β P U) :=
        (((SU2.measurable_halfTr.comp (measurable_plaqHolonomy p₁)).sub measurable_const).mul
          ((SU2.measurable_halfTr.comp (measurable_plaqHolonomy p₂)).sub measurable_const)).mul
          (measurable_wilsonWeight β P)
      refine Integrable.of_bound hmeas.aestronglyMeasurable
        ((1 + |m₁|) * (1 + |m₂|) * Real.exp (|β| * (P.card : ℝ)))
        (Filter.Eventually.of_forall fun U => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
      have h1 : |SU2.halfTr (plaqHolonomy U p₁) - m₁| ≤ 1 + |m₁| :=
        (abs_sub _ _).trans (by linarith [SU2.abs_halfTr_le_one (plaqHolonomy U p₁)])
      have h2 : |SU2.halfTr (plaqHolonomy U p₂) - m₂| ≤ 1 + |m₂| :=
        (abs_sub _ _).trans (by linarith [SU2.abs_halfTr_le_one (plaqHolonomy U p₂)])
      have hprod : |SU2.halfTr (plaqHolonomy U p₁) - m₁| * |SU2.halfTr (plaqHolonomy U p₂) - m₂| ≤
          (1 + |m₁|) * (1 + |m₂|) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      exact mul_le_mul hprod (wilsonWeight_pos_and_bounded β P U).2
        (wilsonWeight_pos β P U).le (by positivity)
    have hexp :
        (fun U : lat.L → SU2 =>
          (t * (SU2.halfTr (plaqHolonomy U p₁) - m₁) +
              (SU2.halfTr (plaqHolonomy U p₂) - m₂)) ^ 2 * wilsonWeight β P U) =
        fun U =>
          (t ^ 2 * ((SU2.halfTr (plaqHolonomy U p₁) - m₁) ^ 2 * wilsonWeight β P U) +
           (2 * t) * (((SU2.halfTr (plaqHolonomy U p₁) - m₁) *
              (SU2.halfTr (plaqHolonomy U p₂) - m₂)) * wilsonWeight β P U)) +
          (SU2.halfTr (plaqHolonomy U p₂) - m₂) ^ 2 * wilsonWeight β P U := by
      funext U; ring
    have hadd1 : Integrable (fun U : lat.L → SU2 =>
        t ^ 2 * ((SU2.halfTr (plaqHolonomy U p₁) - m₁) ^ 2 * wilsonWeight β P U) +
        (2 * t) * (((SU2.halfTr (plaqHolonomy U p₁) - m₁) *
          (SU2.halfTr (plaqHolonomy U p₂) - m₂)) * wilsonWeight β P U)) μ :=
      ((hint_c p₁ m₁).const_mul (t ^ 2)).add (hint_cross.const_mul (2 * t))
    rw [hexp,
        integral_add hadd1 (hint_c p₂ m₂),
        integral_add ((hint_c p₁ m₁).const_mul (t ^ 2)) (hint_cross.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at hnonneg
    have hv1 : wilsonPlaqCov lat β P p₁ p₁ =
        (wilsonZ μ β P)⁻¹ *
          ∫ U, (SU2.halfTr (plaqHolonomy U p₁) - m₁) ^ 2 * wilsonWeight β P U ∂μ :=
      wilsonPlaqCov_self_eq_var lat β P p₁
    have hv2 : wilsonPlaqCov lat β P p₂ p₂ =
        (wilsonZ μ β P)⁻¹ *
          ∫ U, (SU2.halfTr (plaqHolonomy U p₂) - m₂) ^ 2 * wilsonWeight β P U ∂μ :=
      wilsonPlaqCov_self_eq_var lat β P p₂
    have hcov : wilsonPlaqCov lat β P p₁ p₂ =
        (wilsonZ μ β P)⁻¹ *
          ∫ U, (SU2.halfTr (plaqHolonomy U p₁) - m₁) * (SU2.halfTr (plaqHolonomy U p₂) - m₂) *
            wilsonWeight β P U ∂μ :=
      wilsonPlaqCov_eq_centered lat β P p₁ p₂
    have hrew :
        (wilsonZ μ β P)⁻¹ *
          (t ^ 2 * ∫ a, (SU2.halfTr (plaqHolonomy a p₁) - m₁) ^ 2 * wilsonWeight β P a ∂μ +
           2 * t * ∫ a, (SU2.halfTr (plaqHolonomy a p₁) - m₁) *
              (SU2.halfTr (plaqHolonomy a p₂) - m₂) * wilsonWeight β P a ∂μ +
           ∫ a, (SU2.halfTr (plaqHolonomy a p₂) - m₂) ^ 2 * wilsonWeight β P a ∂μ) =
        t ^ 2 * wilsonPlaqCov lat β P p₁ p₁ + 2 * t * wilsonPlaqCov lat β P p₁ p₂ +
          wilsonPlaqCov lat β P p₂ p₂ := by
      rw [hv1, hv2, hcov]
      ring
    linarith
  set a := wilsonPlaqCov lat β P p₁ p₁
  set b := wilsonPlaqCov lat β P p₁ p₂
  set c := wilsonPlaqCov lat β P p₂ p₂
  have ha : 0 ≤ a := wilsonPlaqCov_self_nonneg lat β P p₁
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by
      by_contra hne
      have h := hquad (-(c + 1) / (2 * b))
      rw [ha0] at h
      have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hne
      have hsimp : 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) := by
        field_simp [h2b]
      linarith
    rw [ha0, hb0]; norm_num
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h := hquad (-b / a)
    have hsimp : (-b / a) ^ 2 * a + 2 * (-b / a) * b + c = (a * c - b ^ 2) / a := by
      field_simp [hapos.ne']
      ring
    rw [hsimp, div_nonneg_iff] at h
    rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Uniform-in-volume, all-coupling upper bound on connected plaquette–plaquette covariance:
    `|wilsonPlaqCov lat β P p₁ p₂| ≤ 1` for EVERY lattice `lat`, plaquette set `P`, and `β : ℝ`. -/
theorem abs_wilsonPlaqCov_le_one (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst)) (p₁ p₂ : Plaq lat.src lat.dst) :
    |wilsonPlaqCov lat β P p₁ p₂| ≤ 1 := by
  have hcs := wilsonPlaqCov_sq_le_mul lat β P p₁ p₂
  have h1 := wilsonPlaqCov_self_le_one lat β P p₁
  have h2 := wilsonPlaqCov_self_le_one lat β P p₂
  have h1nn := wilsonPlaqCov_self_nonneg lat β P p₁
  have h2nn := wilsonPlaqCov_self_nonneg lat β P p₂
  have hsq : (wilsonPlaqCov lat β P p₁ p₂) ^ 2 ≤ 1 := by
    calc
      (wilsonPlaqCov lat β P p₁ p₂) ^ 2
        ≤ wilsonPlaqCov lat β P p₁ p₁ * wilsonPlaqCov lat β P p₂ p₂ := hcs
      _ ≤ 1 * 1 := mul_le_mul h1 h2 h2nn zero_le_one
      _ = 1 := one_mul 1
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

-- ============================================================================
-- Section 1B: Exact Product-Haar Single-Link Split & Unconditional Variance Bound
-- ============================================================================

section SingleLinkSplit

variable {V L : Type*} [Fintype L] [DecidableEq L] {src dst : L → V}

/-- Measurable equivalence splitting `L → SU2` into the single link `l0` and the remaining links. -/
private def piSplitAtLink (l0 : L) :
    (L → SU2) ≃ᵐ SU2 × ({l : L // l ≠ l0} → SU2) where
  toFun U := (U l0, fun l => U l.1)
  invFun p l := if h : l = l0 then p.1 else p.2 ⟨l, h⟩
  left_inv U := by
    funext l
    by_cases h : l = l0
    · subst h; simp
    · simp [h]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp
    · funext l
      simp [l.2]
  measurable_toFun :=
    (measurable_pi_apply l0).prodMk
      (measurable_pi_lambda _ fun l => measurable_pi_apply l.1)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun l => ?_
    change Measurable (fun p : SU2 × ({l : L // l ≠ l0} → SU2) =>
      if h : l = l0 then p.1 else p.2 ⟨l, h⟩)
    by_cases h : l = l0
    · simp only [h, ↓reduceDIte]
      exact measurable_fst
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨l, h⟩ : {l : L // l ≠ l0})).comp measurable_snd

/-- `piSplitAtLink l0` pushes `su2HaarOnSU2 × ∏_{l ≠ l0} su2HaarOnSU2` to `prodHaar L su2HaarOnSU2`. -/
private lemma map_piSplitAtLink_symm (l0 : L) (μH : Measure SU2) [IsProbabilityMeasure μH] :
    Measure.map (piSplitAtLink l0).symm
      (μH.prod (Measure.pi (fun _ : {l : L // l ≠ l0} => μH))) =
      prodHaar L μH := by
  unfold prodHaar
  symm
  refine Measure.pi_eq fun t ht => ?_
  rw [Measure.map_apply (piSplitAtLink l0).symm.measurable (MeasurableSet.univ_pi ht)]
  have hpre :
      (piSplitAtLink l0).symm ⁻¹' Set.univ.pi t =
        t l0 ×ˢ Set.univ.pi (fun l : {l : L // l ≠ l0} => t l.1) := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      piSplitAtLink]
    constructor
    · intro h
      refine ⟨by simpa using h l0, fun l => ?_⟩
      simpa [l.2] using h l.1
    · rintro ⟨h0, hv⟩ l
      by_cases h : l = l0
      · subst h; simpa using h0
      · simpa [h] using hv ⟨l, h⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod :
      μH (t l0) * ∏ l : {l : L // l ≠ l0}, μH (t l.1) = ∏ l : L, μH (t l) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun l : L => μH (t l)) (Finset.mem_univ l0)]
    congr 1
    refine Finset.prod_bij (fun (l : {l : L // l ≠ l0}) _ => l.1) ?_ ?_ ?_ ?_
    · intro l _; exact Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ l.1⟩
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro l hl
      rcases Finset.mem_erase.mp hl with ⟨hne, _⟩
      exact ⟨⟨l, hne⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  exact hprod

/-- For a plaquette `p` containing link `l0` once, extracts the complementary 3-link product
    `rest : ({l : L // l ≠ l0} → SU2) → SU2` such that
    `halfTr (plaqHolonomy (e.symm (u, v)) p) = halfTr (SU2.mul u (rest v))`. -/
private def plaqRestOnOtherLinks (l0 : L) (p : Plaq src dst)
    (v : {l : L // l ≠ l0} → SU2) : SU2 :=
  let U : L → SU2 := (piSplitAtLink l0).symm (SU2.one, v)
  if p.e1.link = l0 then
    let rest := SU2.mul (p.e2.eval U) (SU2.mul (p.e3.eval U) (p.e4.eval U))
    if p.e1.dir then rest else SU2.inv rest
  else if p.e2.link = l0 then
    let rest := SU2.mul (p.e3.eval U) (SU2.mul (p.e4.eval U) (p.e1.eval U))
    if p.e2.dir then rest else SU2.inv rest
  else if p.e3.link = l0 then
    let rest := SU2.mul (p.e4.eval U) (SU2.mul (p.e1.eval U) (p.e2.eval U))
    if p.e3.dir then rest else SU2.inv rest
  else
    let rest := SU2.mul (p.e1.eval U) (SU2.mul (p.e2.eval U) (p.e3.eval U))
    if p.e4.dir then rest else SU2.inv rest

omit [Fintype L] in
private lemma eval_piSplitAtLink_eq_of_ne (l0 : L) (u : SU2) (v : {l : L // l ≠ l0} → SU2)
    (e : OrientedLink src dst) (hne : e.link ≠ l0) :
    e.eval ((piSplitAtLink l0).symm (u, v)) =
      e.eval ((piSplitAtLink l0).symm (SU2.one, v)) := by
  unfold OrientedLink.eval
  simp [piSplitAtLink, hne]

omit [Fintype L] in
private lemma piSplitAtLink_symm_self (l0 : L) (u : SU2) (v : {l : L // l ≠ l0} → SU2) :
    (piSplitAtLink l0).symm (u, v) l0 = u := by
  simp [piSplitAtLink]

omit [Fintype L] in
private lemma halfTr_plaqHolonomy_piSplitAtLink (l0 : L) (p : Plaq src dst)
    (honce : PlaqContainsOnce l0 p) (u : SU2) (v : {l : L // l ≠ l0} → SU2) :
    SU2.halfTr (plaqHolonomy ((piSplitAtLink l0).symm (u, v)) p) =
      SU2.halfTr (SU2.mul u (plaqRestOnOtherLinks l0 p v)) := by
  have hinv_case : ∀ a b : SU2, SU2.halfTr (SU2.mul (SU2.inv a) b) =
      SU2.halfTr (SU2.mul a (SU2.inv b)) := fun a b => by
    rw [← SU2.halfTr_inv, SU2.inv_mul_rev, SU2.inv_inv, SU2.halfTr_mul_comm]
  unfold plaqHolonomy plaqRestOnOtherLinks
  rcases honce with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · simp only [h1, ↓reduceIte]
    rw [eval_piSplitAtLink_eq_of_ne l0 u v p.e2 h2,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e3 h3,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e4 h4]
    unfold OrientedLink.eval
    rw [h1, piSplitAtLink_symm_self]
    cases p.e1.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hinv_case _ _
    · simp only [↓reduceIte]
  · simp only [h1, h2, ↓reduceIte]
    have hcyc : ∀ a b c d : SU2,
        SU2.halfTr (SU2.mul a (SU2.mul b (SU2.mul c d))) =
          SU2.halfTr (SU2.mul b (SU2.mul c (SU2.mul d a))) := fun a b c d => by
      rw [SU2.halfTr_mul_comm]; simp only [SU2.mul_assoc]
    rw [hcyc,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e1 h1,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e3 h3,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e4 h4]
    unfold OrientedLink.eval
    rw [h2, piSplitAtLink_symm_self]
    cases p.e2.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hinv_case _ _
    · simp only [↓reduceIte]
  · simp only [h1, h2, h3, ↓reduceIte]
    have hcyc : ∀ a b c d : SU2,
        SU2.halfTr (SU2.mul a (SU2.mul b (SU2.mul c d))) =
          SU2.halfTr (SU2.mul c (SU2.mul d (SU2.mul a b))) := fun a b c d => by
      rw [← SU2.mul_assoc a b, SU2.halfTr_mul_comm, SU2.mul_assoc]
    rw [hcyc,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e1 h1,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e2 h2,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e4 h4]
    unfold OrientedLink.eval
    rw [h3, piSplitAtLink_symm_self]
    cases p.e3.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hinv_case _ _
    · simp only [↓reduceIte]
  · simp only [h1, h2, h3, ↓reduceIte]
    have hcyc : ∀ a b c d : SU2,
        SU2.halfTr (SU2.mul a (SU2.mul b (SU2.mul c d))) =
          SU2.halfTr (SU2.mul d (SU2.mul a (SU2.mul b c))) := fun a b c d => by
      rw [← SU2.mul_assoc, ← SU2.mul_assoc, SU2.halfTr_mul_comm]
      simp only [SU2.mul_assoc]
    rw [hcyc,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e1 h1,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e2 h2,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e3 h3]
    unfold OrientedLink.eval
    rw [h4, piSplitAtLink_symm_self]
    cases p.e4.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hinv_case _ _
    · simp only [↓reduceIte]

/-- **Exact Weyl Semicircle Pushforward of Any Simple Plaquette Under `prodHaar`:**
    Whenever link `l0` occurs once in plaquette `p`, the distribution of
    `U ↦ SU2.halfTr (plaqHolonomy U p)` under `prodHaar L su2HaarOnSU2` is identically
    `weylSemicircleMeasure`. -/
theorem map_halfTr_plaqHolonomy_prodHaar (l0 : L) (p : Plaq src dst)
    (honce : PlaqContainsOnce l0 p) :
    Measure.map (fun U : L → SU2 => SU2.halfTr (plaqHolonomy U p))
      (prodHaar L su2HaarOnSU2) = weylSemicircleMeasure := by
  let Φ : (L → SU2) → ℝ := fun U => SU2.halfTr (plaqHolonomy U p)
  have hΦ_meas : Measurable Φ := SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)
  ext s hs
  rw [Measure.map_apply hΦ_meas hs, ← map_halfTr_su2HaarOnSU2,
      Measure.map_apply SU2.measurable_halfTr hs]
  have heq : prodHaar L su2HaarOnSU2 (Φ ⁻¹' s) =
      ∫⁻ U, (Φ ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) U ∂(prodHaar L su2HaarOnSU2) := by
    rw [lintegral_indicator (hΦ_meas hs), lintegral_one, Measure.restrict_apply_univ]
  rw [heq, ← map_piSplitAtLink_symm l0 su2HaarOnSU2,
      lintegral_map (measurable_const.indicator (hΦ_meas hs))
        (piSplitAtLink l0).symm.measurable,
      lintegral_prod_symm]
  · have hinner : ∀ v : {l : L // l ≠ l0} → SU2,
        ∫⁻ u, (Φ ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) ((piSplitAtLink l0).symm (u, v))
          ∂su2HaarOnSU2 = su2HaarOnSU2 (SU2.halfTr ⁻¹' s) := by
      intro v
      let w : SU2 := plaqRestOnOtherLinks l0 p v
      have hpt : ∀ u : SU2,
          (Φ ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) ((piSplitAtLink l0).symm (u, v)) =
            (SU2.halfTr ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) (SU2.mul u w) := by
        intro u
        have hval : Φ ((piSplitAtLink l0).symm (u, v)) = SU2.halfTr (SU2.mul u w) :=
          halfTr_plaqHolonomy_piSplitAtLink l0 p honce u v
        by_cases hmem : SU2.halfTr (SU2.mul u w) ∈ s
        · rw [Set.indicator_of_mem (by rwa [Set.mem_preimage, hval]),
              Set.indicator_of_mem (by rwa [Set.mem_preimage])]
        · rw [Set.indicator_of_notMem (by rwa [Set.mem_preimage, hval]),
              Set.indicator_of_notMem (by rwa [Set.mem_preimage])]
      simp_rw [hpt]
      rw [← lintegral_map (measurable_const.indicator (SU2.measurable_halfTr hs))
            (measurable_mul_right w),
          su2HaarOnSU2_mul_right_invariant w,
          lintegral_indicator (SU2.measurable_halfTr hs), lintegral_one,
          Measure.restrict_apply_univ]
    simp_rw [hinner]
    rw [lintegral_const, measure_univ, mul_one]
  · exact ((measurable_const.indicator (hΦ_meas hs)).comp
      (piSplitAtLink l0).symm.measurable).aemeasurable

/-- Exact zero-coupling `(2/π) * s3Moment 0 0 = 1` normalization from `su2HaarOnSU2`. -/
private lemma two_div_pi_mul_s3Moment_zero_zero :
    (2 / Real.pi) * s3Moment 0 0 = 1 := by
  have h := su2HaarOnSU2_integral_halfTr_eq_semicircle (f := fun _ => (1 : ℝ)) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, one_mul, probReal_univ] at h
  have hs3 : s3Moment 0 0 = ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
    simp [s3Moment, s3Weight]
  rw [hs3]
  exact h.symm

/-- Exact product-Haar centered second moment of any simple plaquette:
    `∫ U, (halfTr (plaqHolonomy U p) - c)² d(prodHaar L su2HaarOnSU2) = 1 / 4 + c²`. -/
theorem prodHaar_plaq_centered_sq_eq (l0 : L) (p : Plaq src dst)
    (honce : PlaqContainsOnce l0 p) (c : ℝ) :
    ∫ U : L → SU2, (SU2.halfTr (plaqHolonomy U p) - c) ^ 2 ∂(prodHaar L su2HaarOnSU2) =
      1 / 4 + c ^ 2 := by
  have hmeas_p : Measurable (fun U : L → SU2 => SU2.halfTr (plaqHolonomy U p)) :=
    SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)
  have hf_cont : Continuous (fun x : ℝ => (x - c) ^ 2) := by fun_prop
  have hpush :
      ∫ U : L → SU2, (SU2.halfTr (plaqHolonomy U p) - c) ^ 2 ∂(prodHaar L su2HaarOnSU2) =
        ∫ x, (x - c) ^ 2 ∂weylSemicircleMeasure := by
    rw [← map_halfTr_plaqHolonomy_prodHaar l0 p honce,
        integral_map hmeas_p.aemeasurable hf_cont.measurable.aestronglyMeasurable]
  have hsu2 :
      ∫ x, (x - c) ^ 2 ∂weylSemicircleMeasure =
        ∫ u, (SU2.halfTr u - c) ^ 2 ∂su2HaarOnSU2 := by
    rw [← map_halfTr_su2HaarOnSU2,
        integral_map SU2.measurable_halfTr.aemeasurable hf_cont.measurable.aestronglyMeasurable]
  rw [hpush, hsu2, su2HaarOnSU2_integral_halfTr_eq_semicircle hf_cont]
  have hexp :
      ∫ x in (-1 : ℝ)..1, (x - c) ^ 2 * Real.sqrt (1 - x ^ 2) =
        s3Moment 0 2 - 2 * c * s3Moment 0 1 + c ^ 2 * s3Moment 0 0 := by
    have h0 := (s3Moment_integrable 0 0 (-1) 1).const_mul (c ^ 2)
    have h1 := (s3Moment_integrable 0 1 (-1) 1).const_mul (2 * c)
    have h2 := s3Moment_integrable 0 2 (-1) 1
    have hpt :
        (fun x : ℝ => (x - c) ^ 2 * Real.sqrt (1 - x ^ 2)) =
          fun x => (x ^ 2 * s3Weight 0 x - (2 * c) * (x ^ 1 * s3Weight 0 x)) +
            c ^ 2 * (x ^ 0 * s3Weight 0 x) := by
      funext x
      simp only [s3Weight, zero_mul, Real.exp_zero, one_mul]
      ring
    rw [hpt,
        intervalIntegral.integral_add (h2.sub h1) h0,
        intervalIntegral.integral_sub h2 h1,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rfl
  rw [hexp]
  have hm1 : s3Moment 0 1 = 0 := s3Moment_zero_odd_eq_zero 0
  have hm2 : s3Moment 0 2 = (1 / 4 : ℝ) * s3Moment 0 0 := by
    have h := s3Moment_zero_even_rec 0
    norm_num at h
    linarith
  rw [hm1, hm2]
  have hnorm := two_div_pi_mul_s3Moment_zero_zero
  linear_combination (1 / 4 + c ^ 2) * hnorm

end SingleLinkSplit

/-- **Theorem 1 (Quantitative Unconditional Lower Bound on Physical 4D `SU(2)` Wilson
    Plaquette Variance):**
    For EVERY finite lattice `lat`, EVERY plaquette set `P`, EVERY real coupling `β : ℝ`,
    and EVERY simple plaquette `p` containing a link `l0` once (`PlaqContainsOnce l0 p`),
    `wilsonPlaqCov lat β P p p ≥ (1 / 4) * exp(-2 * |β| * P.card)`. -/
theorem wilsonPlaqCov_self_ge_quarter_exp (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst)) (p : Plaq lat.src lat.dst)
    (l0 : lat.L) (honce : PlaqContainsOnce l0 p) :
    (1 / 4 : ℝ) * Real.exp (-2 * |β| * (P.card : ℝ)) ≤ wilsonPlaqCov lat β P p p := by
  letI := lat.fintypeL
  letI := lat.decEqL
  set μ := prodHaar lat.L su2HaarOnSU2
  set m := wilsonExpect μ β P (fun U => SU2.halfTr (plaqHolonomy U p))
  rw [wilsonPlaqCov_self_eq_var]
  unfold wilsonExpect
  have hZpos : 0 < wilsonZ μ β P := wilsonZ_pos μ β P
  have hZle : wilsonZ μ β P ≤ Real.exp (|β| * (P.card : ℝ)) := wilsonZ_le μ β P
  have hZinv_ge : Real.exp (-|β| * (P.card : ℝ)) ≤ (wilsonZ μ β P)⁻¹ := by
    have hexp_inv : Real.exp (-|β| * (P.card : ℝ)) = (Real.exp (|β| * (P.card : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1; ring
    rw [hexp_inv]
    exact inv_anti₀ hZpos hZle
  have hint_sq : Integrable (fun U : lat.L → SU2 => (SU2.halfTr (plaqHolonomy U p) - m) ^ 2) μ := by
    have hmeas : Measurable (fun U : lat.L → SU2 => (SU2.halfTr (plaqHolonomy U p) - m) ^ 2) :=
      ((SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)).sub measurable_const).pow_const 2
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((1 + |m|) ^ 2)
      (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : |SU2.halfTr (plaqHolonomy U p) - m| ≤ 1 + |m| :=
      (abs_sub _ _).trans (by linarith [SU2.abs_halfTr_le_one (plaqHolonomy U p)])
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hint_w :
      Integrable (fun U : lat.L → SU2 =>
        (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 * wilsonWeight β P U) μ := by
    have hmeas : Measurable (fun U : lat.L → SU2 =>
        (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 * wilsonWeight β P U) :=
      (((SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)).sub measurable_const).pow_const 2).mul
        (measurable_wilsonWeight β P)
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      ((1 + |m|) ^ 2 * Real.exp (|β| * (P.card : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (wilsonWeight_pos β P U)]
    have h1 : |SU2.halfTr (plaqHolonomy U p) - m| ≤ 1 + |m| :=
      (abs_sub _ _).trans (by linarith [SU2.abs_halfTr_le_one (plaqHolonomy U p)])
    have hsq : (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 ≤ (1 + |m|) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact mul_le_mul hsq (wilsonWeight_pos_and_bounded β P U).2
      (wilsonWeight_pos β P U).le (sq_nonneg _)
  have hint_lo :
      Real.exp (-|β| * (P.card : ℝ)) *
          ∫ U, (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 ∂μ ≤
        ∫ U, (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 * wilsonWeight β P U ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hint_sq.const_mul _) hint_w fun U => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (wilsonWeight_pos_and_bounded β P U).1 (sq_nonneg _)
  have hhaar : ∫ U, (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 ∂μ = 1 / 4 + m ^ 2 :=
    prodHaar_plaq_centered_sq_eq l0 p honce m
  have hhaar_ge : (1 / 4 : ℝ) ≤ ∫ U, (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 ∂μ := by
    rw [hhaar]; nlinarith [sq_nonneg m]
  have hexp_mul :
      Real.exp (-|β| * (P.card : ℝ)) * Real.exp (-|β| * (P.card : ℝ)) =
        Real.exp (-2 * |β| * (P.card : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    (1 / 4 : ℝ) * Real.exp (-2 * |β| * (P.card : ℝ))
      = Real.exp (-|β| * (P.card : ℝ)) * (Real.exp (-|β| * (P.card : ℝ)) * (1 / 4)) := by
        rw [← hexp_mul]; ring
    _ ≤ Real.exp (-|β| * (P.card : ℝ)) *
          (Real.exp (-|β| * (P.card : ℝ)) *
            ∫ U, (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 ∂μ) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hhaar_ge (Real.exp_pos _).le
    _ ≤ (wilsonZ μ β P)⁻¹ *
          ∫ U, (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 * wilsonWeight β P U ∂μ := by
        refine mul_le_mul hZinv_ge hint_lo ?_ (inv_pos.mpr hZpos).le
        exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun U => sq_nonneg _)

/-- **Theorem 1B (Unconditional Excited-Sector Non-Triviality on Product-Haar Wilson Measure):**
    For EVERY finite lattice `lat`, EVERY plaquette set `P`, EVERY coupling `β : ℝ`, and EVERY
    simple plaquette `p` (`PlaqContainsOnce l0 p`), `0 < wilsonPlaqCov lat β P p p`. -/
theorem wilsonPlaqCov_self_pos_of_single_link (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst)) (p : Plaq lat.src lat.dst)
    (l0 : lat.L) (honce : PlaqContainsOnce l0 p) :
    0 < wilsonPlaqCov lat β P p p := by
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) * Real.exp (-2 * |β| * (P.card : ℝ)) := by positivity
  exact lt_of_lt_of_le hpos (wilsonPlaqCov_self_ge_quarter_exp lat β P p l0 honce)

end WilsonPlaqCovariance

-- ============================================================================
-- Section 3: Exact All-Representation `SU(2)` Character Ratios `u_n(β)`
-- ============================================================================

section HigherRepresentationCharRatios

/-- Odd double factorial `(2 n - 1)!!`: `oddDoubleFact 0 = 1`, `oddDoubleFact (n + 1) = (2 n + 1) * oddDoubleFact n`. -/
def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (2 * n + 1) * oddDoubleFact n

lemma oddDoubleFact_pos : ∀ n : ℕ, 0 < oddDoubleFact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (by omega) (oddDoubleFact_pos n)

lemma three_pow_le_oddDoubleFact_succ : ∀ n : ℕ, 3 ^ n ≤ oddDoubleFact (n + 1)
  | 0 => by decide
  | n + 1 => by
      have ih := three_pow_le_oddDoubleFact_succ n
      change 3 ^ (n + 1) ≤ (2 * (n + 1) + 1) * oddDoubleFact (n + 1)
      rw [pow_succ']
      exact Nat.mul_le_mul (by omega) ih

/-- Continuous Bessel cosine integral `b_n(β) = ∫_0^π cos(n θ) exp(β cos θ) dθ = π I_n(β)`. -/
noncomputable def besselCosInt (β : ℝ) (n : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * θ) * Real.exp (β * Real.cos θ)

/-- Continuous Poisson sine-power integral `K_n(β) = ∫_0^π (sin θ)^(2n) exp(β cos θ) dθ`. -/
noncomputable def besselSinPowInt (β : ℝ) (n : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * n) * Real.exp (β * Real.cos θ)

/-- Normalized `SU(2)` higher-representation character ratio for spin `j = n / 2`:
    `u_n(β) = I_{n+1}(β) / I_1(β) = besselCosInt β (n + 1) / besselCosInt β 1`. -/
noncomputable def su2CharRatio (β : ℝ) (n : ℕ) : ℝ :=
  besselCosInt β (n + 1) / besselCosInt β 1

/-- Strict positivity of `besselSinPowInt β n` for all `β : ℝ` and `n : ℕ`. -/
theorem besselSinPowInt_pos (β : ℝ) (n : ℕ) :
    0 < besselSinPowInt β n := by
  unfold besselSinPowInt
  have hcont : Continuous (fun θ : ℝ => (Real.sin θ) ^ (2 * n) * Real.exp (β * Real.cos θ)) := by
    fun_prop
  refine intervalIntegral.integral_pos Real.pi_pos hcont.continuousOn (fun θ _ => ?_) ?_
  · have hpow : 0 ≤ (Real.sin θ) ^ (2 * n) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
    exact mul_nonneg hpow (Real.exp_pos _).le
  · refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Real.sin_pi_div_two, one_pow, one_mul]
    exact Real.exp_pos _

/-- Strict monotonicity of `besselSinPowInt β n` in `n`: `K_{n+1}(β) < K_n(β)`. -/
theorem besselSinPowInt_strictAnti (β : ℝ) (n : ℕ) :
    besselSinPowInt β (n + 1) < besselSinPowInt β n := by
  have hint_n : IntervalIntegrable
      (fun θ : ℝ => (Real.sin θ) ^ (2 * n) * Real.exp (β * Real.cos θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  have hint_s : IntervalIntegrable
      (fun θ : ℝ => (Real.sin θ) ^ (2 * (n + 1)) * Real.exp (β * Real.cos θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  have hdiff :
      besselSinPowInt β n - besselSinPowInt β (n + 1) =
        ∫ θ in (0 : ℝ)..Real.pi,
          (Real.sin θ) ^ (2 * n) * (Real.cos θ) ^ 2 * Real.exp (β * Real.cos θ) := by
    unfold besselSinPowInt
    rw [← intervalIntegral.integral_sub hint_n hint_s]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hpyth : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [hpyth, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    ring
  have hpos :
      0 < ∫ θ in (0 : ℝ)..Real.pi,
            (Real.sin θ) ^ (2 * n) * (Real.cos θ) ^ 2 * Real.exp (β * Real.cos θ) := by
    have hcont : Continuous
        (fun θ : ℝ => (Real.sin θ) ^ (2 * n) * (Real.cos θ) ^ 2 * Real.exp (β * Real.cos θ)) := by
      fun_prop
    refine intervalIntegral.integral_pos Real.pi_pos hcont.continuousOn (fun θ _ => ?_) ?_
    · have hpow : 0 ≤ (Real.sin θ) ^ (2 * n) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
      exact mul_nonneg (mul_nonneg hpow (sq_nonneg _)) (Real.exp_pos _).le
    · refine ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
      have hs : 0 < Real.sin (Real.pi / 4) := by
        rw [Real.sin_pi_div_four]; positivity
      have hc : 0 < Real.cos (Real.pi / 4) := by
        rw [Real.cos_pi_div_four]; positivity
      exact mul_pos (mul_pos (pow_pos hs _) (pow_pos hc 2)) (Real.exp_pos _)
  linarith

/-- Schwinger–Dyson IBP for `besselCosInt`:
    `β * (b_n(β) - b_{n+2}(β)) = 2 * (n + 1) * b_{n+1}(β)` for all `β : ℝ` and `n : ℕ`. -/
theorem besselCosInt_sd_rec (β : ℝ) (n : ℕ) :
    β * (besselCosInt β n - besselCosInt β (n + 2)) =
      2 * ((n + 1 : ℕ) : ℝ) * besselCosInt β (n + 1) := by
  let F : ℝ → ℝ := fun θ => Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.exp (β * Real.cos θ)
  let f : ℝ → ℝ := fun θ =>
    ((n + 1 : ℕ) : ℝ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.exp (β * Real.cos θ) -
      (β / 2) * (Real.cos ((n : ℝ) * θ) * Real.exp (β * Real.cos θ) -
        Real.cos (((n + 2 : ℕ) : ℝ) * θ) * Real.exp (β * Real.cos θ))
  have hF_deriv : ∀ θ : ℝ, HasDerivAt F (f θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ => ((n + 1 : ℕ) : ℝ) * t) ((n + 1 : ℕ) : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul ((n + 1 : ℕ) : ℝ)
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (((n + 1 : ℕ) : ℝ) * t))
        (Real.cos (((n + 1 : ℕ) : ℝ) * θ) * ((n + 1 : ℕ) : ℝ)) θ := h1.sin
    have hcos : HasDerivAt (fun t : ℝ => β * Real.cos t) (β * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul β
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (β * Real.cos t))
        (Real.exp (β * Real.cos θ) * (β * (-Real.sin θ))) θ := hcos.exp
    have hprod := hsin.mul hexp
    refine hprod.congr_deriv ?_
    have htrig :
        Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ =
          (Real.cos ((n : ℝ) * θ) - Real.cos (((n + 2 : ℕ) : ℝ) * θ)) / 2 := by
      have ha : Real.cos ((n : ℝ) * θ) =
          Real.cos (((n + 1 : ℕ) : ℝ) * θ - θ) := by
        congr 1; push_cast; ring
      have hb : Real.cos (((n + 2 : ℕ) : ℝ) * θ) =
          Real.cos (((n + 1 : ℕ) : ℝ) * θ + θ) := by
        congr 1; push_cast; ring
      rw [ha, hb, Real.cos_sub, Real.cos_add]
      ring
    dsimp only [f]
    linear_combination -β * Real.exp (β * Real.cos θ) * htrig
  have hf_int : IntervalIntegrable f volume 0 Real.pi :=
    (by fun_prop : Continuous f).intervalIntegrable 0 Real.pi
  have hftc : ∫ θ in (0 : ℝ)..Real.pi, f θ = F Real.pi - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hF_deriv θ) hf_int
  have hzero : ∫ θ in (0 : ℝ)..Real.pi, f θ = 0 := by
    rw [hftc]
    dsimp only [F]
    rw [Real.sin_nat_mul_pi (n + 1), mul_zero, Real.sin_zero, zero_mul, zero_mul, sub_zero]
  have hi1 : IntervalIntegrable
      (fun θ : ℝ => ((n + 1 : ℕ) : ℝ) * (Real.cos (((n + 1 : ℕ) : ℝ) * θ) *
        Real.exp (β * Real.cos θ))) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  have hin : IntervalIntegrable
      (fun θ : ℝ => Real.cos ((n : ℝ) * θ) * Real.exp (β * Real.cos θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  have hin2 : IntervalIntegrable
      (fun θ : ℝ => Real.cos (((n + 2 : ℕ) : ℝ) * θ) * Real.exp (β * Real.cos θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  have hlin : ∫ θ in (0 : ℝ)..Real.pi, f θ =
      ((n + 1 : ℕ) : ℝ) * besselCosInt β (n + 1) -
        (β / 2) * (besselCosInt β n - besselCosInt β (n + 2)) := by
    have hpt : f = fun θ =>
        ((n + 1 : ℕ) : ℝ) * (Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.exp (β * Real.cos θ)) -
          (β / 2) * (Real.cos ((n : ℝ) * θ) * Real.exp (β * Real.cos θ) -
            Real.cos (((n + 2 : ℕ) : ℝ) * θ) * Real.exp (β * Real.cos θ)) := by
      funext θ; simp only [f]; ring
    rw [hpt, intervalIntegral.integral_sub hi1 ((hin.sub hin2).const_mul (β / 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hin hin2]
    rfl
  linarith

/-- IBP identity relating `besselSinPowInt β (n + 1)` to `∫ sin^(2n) cos exp(β cos)`:
    `β * K_{n+1}(β) = (2 n + 1) * ∫_0^π (sin θ)^(2n) cos θ exp(β cos θ) dθ`. -/
private lemma beta_mul_besselSinPowInt_succ (β : ℝ) (n : ℕ) :
    β * besselSinPowInt β (n + 1) =
      ((2 * n + 1 : ℕ) : ℝ) *
        ∫ θ in (0 : ℝ)..Real.pi,
          (Real.sin θ) ^ (2 * n) * Real.cos θ * Real.exp (β * Real.cos θ) := by
  let G : ℝ → ℝ := fun θ => (Real.sin θ) ^ (2 * n + 1) * Real.exp (β * Real.cos θ)
  let g : ℝ → ℝ := fun θ =>
    ((2 * n + 1 : ℕ) : ℝ) * ((Real.sin θ) ^ (2 * n) * Real.cos θ * Real.exp (β * Real.cos θ)) -
      β * ((Real.sin θ) ^ (2 * (n + 1)) * Real.exp (β * Real.cos θ))
  have hG_deriv : ∀ θ : ℝ, HasDerivAt G (g θ) θ := by
    intro θ
    have hpow : HasDerivAt (fun t : ℝ => (Real.sin t) ^ (2 * n + 1))
        (((2 * n + 1 : ℕ) : ℝ) * (Real.sin θ) ^ (2 * n) * Real.cos θ) θ := by
      refine ((Real.hasDerivAt_sin θ).pow (2 * n + 1)).congr_deriv ?_
      simp
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (β * Real.cos t))
        (Real.exp (β * Real.cos θ) * (β * (-Real.sin θ))) θ :=
      ((Real.hasDerivAt_cos θ).const_mul β).exp
    have hprod := hpow.mul hexp
    refine hprod.congr_deriv ?_
    dsimp only [g]
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]
    ring
  have hftc : ∫ θ in (0 : ℝ)..Real.pi, g θ = G Real.pi - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hG_deriv θ)
      ((by fun_prop : Continuous g).intervalIntegrable 0 Real.pi)
  have hzero : ∫ θ in (0 : ℝ)..Real.pi, g θ = 0 := by
    rw [hftc]
    simp [G, Real.sin_pi, Real.sin_zero]
  have h1 : IntervalIntegrable
      (fun θ : ℝ => (Real.sin θ) ^ (2 * n) * Real.cos θ * Real.exp (β * Real.cos θ))
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  have h2 : IntervalIntegrable
      (fun θ : ℝ => (Real.sin θ) ^ (2 * (n + 1)) * Real.exp (β * Real.cos θ))
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  have hlin : ∫ θ in (0 : ℝ)..Real.pi, g θ =
      ((2 * n + 1 : ℕ) : ℝ) *
        (∫ θ in (0 : ℝ)..Real.pi,
          (Real.sin θ) ^ (2 * n) * Real.cos θ * Real.exp (β * Real.cos θ)) -
        β * besselSinPowInt β (n + 1) := by
    rw [intervalIntegral.integral_sub (h1.const_mul _) (h2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  linarith

/-- Second IBP identity for `besselSinPowInt` (`n ≥ 1`):
    `(2 n - 1) K_{n-1}(β) - 2 n K_n(β) = (β² / (2 n + 1)) K_{n+1}(β)`. -/
private lemma besselSinPowInt_sd_rec (β : ℝ) (n : ℕ) :
    ((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) * besselSinPowInt β n -
      ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) * besselSinPowInt β (n + 1) =
      β ^ 2 * besselSinPowInt β (n + 2) := by
  let H : ℝ → ℝ := fun θ =>
    (Real.sin θ) ^ (2 * n + 1) * Real.cos θ * Real.exp (β * Real.cos θ)
  let h : ℝ → ℝ := fun θ =>
    ((2 * n + 1 : ℕ) : ℝ) * ((Real.sin θ) ^ (2 * n) * Real.exp (β * Real.cos θ)) -
      ((2 * n + 2 : ℕ) : ℝ) * ((Real.sin θ) ^ (2 * (n + 1)) * Real.exp (β * Real.cos θ)) -
      β * ((Real.sin θ) ^ (2 * (n + 1)) * Real.cos θ * Real.exp (β * Real.cos θ))
  have hH_deriv : ∀ θ : ℝ, HasDerivAt H (h θ) θ := by
    intro θ
    have hpow : HasDerivAt (fun t : ℝ => (Real.sin t) ^ (2 * n + 1))
        (((2 * n + 1 : ℕ) : ℝ) * (Real.sin θ) ^ (2 * n) * Real.cos θ) θ := by
      refine ((Real.hasDerivAt_sin θ).pow (2 * n + 1)).congr_deriv ?_
      simp
    have hsc : HasDerivAt (fun t : ℝ => (Real.sin t) ^ (2 * n + 1) * Real.cos t)
        ((((2 * n + 1 : ℕ) : ℝ) * (Real.sin θ) ^ (2 * n) * Real.cos θ) * Real.cos θ +
          (Real.sin θ) ^ (2 * n + 1) * (-Real.sin θ)) θ :=
      hpow.mul (Real.hasDerivAt_cos θ)
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (β * Real.cos t))
        (Real.exp (β * Real.cos θ) * (β * (-Real.sin θ))) θ :=
      ((Real.hasDerivAt_cos θ).const_mul β).exp
    have hprod := hsc.mul hexp
    refine hprod.congr_deriv ?_
    have hpyth : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hpow1 : (Real.sin θ) ^ (2 * (n + 1)) = (Real.sin θ) ^ (2 * n) * (Real.sin θ) ^ 2 := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    have hpow2 : (Real.sin θ) ^ (2 * n + 1) * Real.sin θ = (Real.sin θ) ^ (2 * (n + 1)) := by
      rw [← pow_succ, show (2 * n + 1) + 1 = 2 * (n + 1) by omega]
    dsimp only [h]
    push_cast
    linear_combination
      ((2 * n + 1 : ℝ) * (Real.sin θ) ^ (2 * n) * Real.exp (β * Real.cos θ)) * hpyth +
      ((2 * n + 2 : ℝ) * Real.exp (β * Real.cos θ)) * hpow1.symm +
      (β * Real.cos θ * Real.exp (β * Real.cos θ) + Real.exp (β * Real.cos θ)) * hpow2.symm
  have hftc : ∫ θ in (0 : ℝ)..Real.pi, h θ = H Real.pi - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hH_deriv θ)
      ((by fun_prop : Continuous h).intervalIntegrable 0 Real.pi)
  have hzero : ∫ θ in (0 : ℝ)..Real.pi, h θ = 0 := by
    rw [hftc]
    simp [H, Real.sin_pi, Real.sin_zero]
  have i1 : IntervalIntegrable
      (fun θ : ℝ => (Real.sin θ) ^ (2 * n) * Real.exp (β * Real.cos θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  have i2 : IntervalIntegrable
      (fun θ : ℝ => (Real.sin θ) ^ (2 * (n + 1)) * Real.exp (β * Real.cos θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  have i3 : IntervalIntegrable
      (fun θ : ℝ => (Real.sin θ) ^ (2 * (n + 1)) * Real.cos θ * Real.exp (β * Real.cos θ))
      volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  have hlin : ∫ θ in (0 : ℝ)..Real.pi, h θ =
      ((2 * n + 1 : ℕ) : ℝ) * besselSinPowInt β n -
        ((2 * n + 2 : ℕ) : ℝ) * besselSinPowInt β (n + 1) -
        β * ∫ θ in (0 : ℝ)..Real.pi,
          (Real.sin θ) ^ (2 * (n + 1)) * Real.cos θ * Real.exp (β * Real.cos θ) := by
    rw [intervalIntegral.integral_sub ((i1.const_mul _).sub (i2.const_mul _)) (i3.const_mul _),
        intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rfl
  have hibp := beta_mul_besselSinPowInt_succ β (n + 1)
  have h23 : ((2 * (n + 1) + 1 : ℕ) : ℝ) = ((2 * n + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [h23] at hibp
  linear_combination ((2 * n + 3 : ℕ) : ℝ) * (hlin.symm.trans hzero) - β * hibp

/-- **Exact Poisson Integral Identity for All Modified Bessel / `SU(2)` Character Integrals:**
    For EVERY `n : ℕ` and EVERY coupling `β : ℝ`,
    `besselCosInt β n = (β ^ n / (oddDoubleFact n : ℝ)) * besselSinPowInt β n`. -/
theorem besselCosInt_eq_poisson (β : ℝ) : ∀ n : ℕ,
    besselCosInt β n = (β ^ n / (oddDoubleFact n : ℝ)) * besselSinPowInt β n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [besselCosInt, besselSinPowInt, oddDoubleFact]
    | 1 =>
      have h1 := beta_mul_besselSinPowInt_succ β 0
      simp only [Nat.mul_zero, zero_add, pow_zero, one_mul, Nat.cast_one] at h1
      change besselCosInt β 1 = (β ^ 1 / (oddDoubleFact 1 : ℝ)) * besselSinPowInt β 1
      have hodd1 : (oddDoubleFact 1 : ℝ) = 1 := by simp [oddDoubleFact]
      rw [hodd1, pow_one, div_one, h1]
      unfold besselCosInt
      simp
    | m + 2 =>
      by_cases hβ : β = 0
      · subst hβ
        rw [zero_pow (by omega), zero_div, zero_mul]
        unfold besselCosInt
        simp only [zero_mul, Real.exp_zero, mul_one]
        have hderiv : ∀ θ : ℝ, HasDerivAt
            (fun t : ℝ => Real.sin (((m + 2 : ℕ) : ℝ) * t) / ((m + 2 : ℕ) : ℝ))
            (Real.cos (((m + 2 : ℕ) : ℝ) * θ)) θ := by
          intro θ
          have h1 : HasDerivAt (fun t : ℝ => ((m + 2 : ℕ) : ℝ) * t) ((m + 2 : ℕ) : ℝ) θ := by
            simpa using (hasDerivAt_id θ).const_mul ((m + 2 : ℕ) : ℝ)
          have h2 := (h1.sin).div_const ((m + 2 : ℕ) : ℝ)
          refine h2.congr_deriv ?_
          have hne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          exact mul_div_cancel_right₀ _ hne
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
          ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)]
        rw [Real.sin_nat_mul_pi (m + 2), mul_zero, Real.sin_zero, zero_div, sub_self]
      · have hm := ih m (by omega)
        have hm1 := ih (m + 1) (by omega)
        have hsd := besselCosInt_sd_rec β m
        have hsin := besselSinPowInt_sd_rec β m
        have hodd_pos : (oddDoubleFact m : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (oddDoubleFact_pos m).ne'
        have hodd1 : (oddDoubleFact (m + 1) : ℝ) =
            ((2 * m + 1 : ℕ) : ℝ) * (oddDoubleFact m : ℝ) := by
          simp [oddDoubleFact, Nat.cast_mul]
        have hodd2 : (oddDoubleFact (m + 2) : ℝ) =
            ((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * (oddDoubleFact m : ℝ) := by
          have : oddDoubleFact (m + 2) = (2 * m + 3) * ((2 * m + 1) * oddDoubleFact m) := by
            change (2 * (m + 1) + 1) * ((2 * m + 1) * oddDoubleFact m) = _
            ring
          rw [this]; push_cast; ring
        have h21 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h23 : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hm, hm1, hodd1] at hsd
        rw [hodd2]
        have htarget :
            β * (β ^ (m + 2) / (((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) *
                (oddDoubleFact m : ℝ)) * besselSinPowInt β (m + 2)) =
            β * (β ^ m / (oddDoubleFact m : ℝ) * besselSinPowInt β m) -
              2 * ((m + 1 : ℕ) : ℝ) *
                (β ^ (m + 1) / (((2 * m + 1 : ℕ) : ℝ) * (oddDoubleFact m : ℝ)) *
                  besselSinPowInt β (m + 1)) := by
          field_simp [hodd_pos, h21, h23]
          have hpow1 : β ^ (m + 2) = β ^ m * β ^ 2 := by rw [pow_add]
          have hpow2 : β ^ (m + 1) = β ^ m * β := by rw [pow_succ]
          rw [hpow1, hpow2]
          have h22 : ((2 * m + 2 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [h22] at hsin
          linear_combination -β * β ^ m * hsin
        apply mul_left_cancel₀ hβ
        linarith

/-- Strict positivity of `besselCosInt β n` for all `β > 0` and `n : ℕ`. -/
theorem besselCosInt_pos {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    0 < besselCosInt β n := by
  rw [besselCosInt_eq_poisson]
  have hodd : (0 : ℝ) < (oddDoubleFact n : ℝ) := Nat.cast_pos.mpr (oddDoubleFact_pos n)
  exact mul_pos (div_pos (pow_pos hβ n) hodd) (besselSinPowInt_pos β n)

/-- Strict monotonicity of `besselCosInt β n` in `n` for all `β > 0`:
    `besselCosInt β (n + 1) < besselCosInt β n`. -/
theorem besselCosInt_strictAnti {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    besselCosInt β (n + 1) < besselCosInt β n := by
  rw [besselCosInt_eq_poisson β n, besselCosInt_eq_poisson β (n + 1)]
  have hodd_pos : (0 : ℝ) < (oddDoubleFact n : ℝ) := Nat.cast_pos.mpr (oddDoubleFact_pos n)
  have hodd1 : (oddDoubleFact (n + 1) : ℝ) =
      ((2 * n + 1 : ℕ) : ℝ) * (oddDoubleFact n : ℝ) := by
    simp [oddDoubleFact, Nat.cast_mul]
  have h21 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  rw [hodd1]
  have hibp := beta_mul_besselSinPowInt_succ β n
  have hdiff_int :
      0 < ∫ θ in (0 : ℝ)..Real.pi,
            (1 - Real.cos θ) * (Real.sin θ) ^ (2 * n) * Real.exp (β * Real.cos θ) := by
    have hcont : Continuous
        (fun θ : ℝ => (1 - Real.cos θ) * (Real.sin θ) ^ (2 * n) * Real.exp (β * Real.cos θ)) := by
      fun_prop
    refine intervalIntegral.integral_pos Real.pi_pos hcont.continuousOn (fun θ _ => ?_) ?_
    · have h1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
      have hpow : 0 ≤ (Real.sin θ) ^ (2 * n) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
      exact mul_nonneg (mul_nonneg h1 hpow) (Real.exp_pos _).le
    · refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, one_pow, sub_zero, one_mul, one_mul]
      exact Real.exp_pos _
  have hsplit :
      ∫ θ in (0 : ℝ)..Real.pi,
          (1 - Real.cos θ) * (Real.sin θ) ^ (2 * n) * Real.exp (β * Real.cos θ) =
        besselSinPowInt β n -
          ∫ θ in (0 : ℝ)..Real.pi,
            (Real.sin θ) ^ (2 * n) * Real.cos θ * Real.exp (β * Real.cos θ) := by
    have i1 : IntervalIntegrable
        (fun θ : ℝ => (Real.sin θ) ^ (2 * n) * Real.exp (β * Real.cos θ)) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
    have i2 : IntervalIntegrable
        (fun θ : ℝ => (Real.sin θ) ^ (2 * n) * Real.cos θ * Real.exp (β * Real.cos θ))
        volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
    unfold besselSinPowInt
    rw [← intervalIntegral.integral_sub i1 i2]
    refine intervalIntegral.integral_congr fun θ _ => by ring
  have hlt : β / ((2 * n + 1 : ℕ) : ℝ) * besselSinPowInt β (n + 1) < besselSinPowInt β n := by
    have h1 : ∫ θ in (0 : ℝ)..Real.pi,
        (Real.sin θ) ^ (2 * n) * Real.cos θ * Real.exp (β * Real.cos θ) =
        β / ((2 * n + 1 : ℕ) : ℝ) * besselSinPowInt β (n + 1) := by
      rw [div_mul_eq_mul_div, eq_div_iff h21.ne']
      linarith
    linarith
  have hfac : (0 : ℝ) < β ^ n / (oddDoubleFact n : ℝ) := div_pos (pow_pos hβ n) hodd_pos
  have hrew :
      β ^ (n + 1) / (((2 * n + 1 : ℕ) : ℝ) * (oddDoubleFact n : ℝ)) * besselSinPowInt β (n + 1) =
        (β ^ n / (oddDoubleFact n : ℝ)) *
          (β / ((2 * n + 1 : ℕ) : ℝ) * besselSinPowInt β (n + 1)) := by
    rw [pow_succ]; ring
  rw [hrew]
  exact mul_lt_mul_of_pos_left hlt hfac

/-- Exact normalization at `n = 0`: `su2CharRatio β 0 = 1` for all `β > 0`. -/
theorem su2CharRatio_zero {β : ℝ} (hβ : 0 < β) :
    su2CharRatio β 0 = 1 := by
  unfold su2CharRatio
  exact div_self (besselCosInt_pos hβ 1).ne'

/-- Exact substitution lemma connecting the angle integral to `s3Moment`:
    `∫_0^π (cos θ)^k (sin θ)² exp(β cos θ) dθ = s3Moment β k`. -/
private lemma integral_cos_pow_sin_sq_eq_s3Moment (β : ℝ) (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ k * (Real.sin θ) ^ 2 * Real.exp (β * Real.cos θ) =
      s3Moment β k := by
  let g : ℝ → ℝ := fun x => x ^ k * s3Weight β x
  have hg_cont : Continuous g := (continuous_pow k).mul (s3Weight_continuous β)
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun θ => -Real.sin θ) (g := g)
    (fun θ _ => Real.hasDerivAt_cos θ)
    (Real.continuous_sin.neg.continuousOn)
    hg_cont.continuousOn
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  simp only [Function.comp_apply] at hsub
  have hpt :
      ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * (-Real.sin θ) =
        -(∫ θ in (0 : ℝ)..Real.pi,
          (Real.cos θ) ^ k * (Real.sin θ) ^ 2 * Real.exp (β * Real.cos θ)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hsqrt : Real.sqrt (1 - (Real.cos θ) ^ 2) = Real.sin θ := by
      have h1 : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      rw [h1, Real.sqrt_sq hsin_nn]
    simp only [g, s3Weight, hsqrt]
    ring
  rw [hpt] at hsub
  unfold s3Moment
  linarith

/-- Exact identification of the fundamental character ratio (`n = 1`, spin `j = 1/2`):
    `su2CharRatio β 1 = u1 β` for all `β > 0`. -/
theorem su2CharRatio_one_eq_u1 {β : ℝ} (hβ : 0 < β) :
    su2CharRatio β 1 = u1 β := by
  have hb1 : besselCosInt β 1 = β * s3Moment β 0 := by
    rw [besselCosInt_eq_poisson β 1]
    have hodd1 : (oddDoubleFact 1 : ℝ) = 1 := by simp [oddDoubleFact]
    rw [hodd1, pow_one, div_one]
    congr 1
    simpa [besselSinPowInt] using integral_cos_pow_sin_sq_eq_s3Moment β 0
  have hb2 : besselCosInt β 2 = β * s3Moment β 1 := by
    have h1 := besselCosInt_eq_poisson β 2
    have hodd2 : (oddDoubleFact 2 : ℝ) = 3 := by simp [oddDoubleFact]
    rw [hodd2] at h1
    have hibp := beta_mul_besselSinPowInt_succ β 1
    norm_num at hibp
    have hs1 : ∫ θ in (0 : ℝ)..Real.pi,
        (Real.sin θ) ^ 2 * Real.cos θ * Real.exp (β * Real.cos θ) = s3Moment β 1 := by
      have h := integral_cos_pow_sin_sq_eq_s3Moment β 1
      rw [← h]
      refine intervalIntegral.integral_congr fun θ _ => by ring
    rw [hs1] at hibp
    rw [h1]
    have : β ^ 2 / 3 * besselSinPowInt β 2 = β * (β * besselSinPowInt β 2 / 3) := by ring
    rw [this, hibp]
    ring
  unfold su2CharRatio u1
  rw [hb2, hb1, mul_div_mul_left _ _ hβ.ne']

/-- **Theorem 2A (Strict Positivity of All Higher-Representation `SU(2)` Character Ratios):**
    For EVERY `β > 0` and EVERY spin `j = n / 2` (`n : ℕ`), `0 < su2CharRatio β n`. -/
theorem su2CharRatio_pos {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    0 < su2CharRatio β n :=
  div_pos (besselCosInt_pos hβ (n + 1)) (besselCosInt_pos hβ 1)

/-- **Theorem 2B (Exact All-Coupling Representation Monotonicity):**
    For EVERY `β > 0` and EVERY `n : ℕ`, `su2CharRatio β (n + 1) < su2CharRatio β n`. -/
theorem su2CharRatio_strictAnti {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    su2CharRatio β (n + 1) < su2CharRatio β n :=
  div_lt_div_of_pos_right (besselCosInt_strictAnti hβ (n + 1)) (besselCosInt_pos hβ 1)

/-- Strict contraction `su2CharRatio β n < 1` for every `β > 0` and every nontrivial
    representation `n ≥ 1` (`j ≥ 1/2`). -/
theorem su2CharRatio_lt_one {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) :
    su2CharRatio β n < 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simpa [su2CharRatio_zero hβ] using su2CharRatio_strictAnti hβ 0
    · exact (su2CharRatio_strictAnti hβ k).trans (ih (by omega))

/-- **Theorem 2C (Exact Super-Exponential Factorial Decay in Representation Index `n`):**
    For EVERY `β > 0` and EVERY `n : ℕ`,
    `su2CharRatio β n ≤ β ^ n / (oddDoubleFact (n + 1) : ℝ)`. -/
theorem su2CharRatio_le_pow_div_doubleFact {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    su2CharRatio β n ≤ β ^ n / (oddDoubleFact (n + 1) : ℝ) := by
  unfold su2CharRatio
  rw [besselCosInt_eq_poisson β (n + 1), besselCosInt_eq_poisson β 1]
  have hodd1 : (oddDoubleFact 1 : ℝ) = 1 := by simp [oddDoubleFact]
  rw [hodd1, pow_one, div_one]
  have hK_le : besselSinPowInt β (n + 1) ≤ besselSinPowInt β 1 := by
    induction n with
    | zero => exact le_rfl
    | succ k ih => exact (besselSinPowInt_strictAnti β (k + 1)).le.trans ih
  have hK1_pos : 0 < besselSinPowInt β 1 := besselSinPowInt_pos β 1
  have hodd_pos : (0 : ℝ) < (oddDoubleFact (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (oddDoubleFact_pos (n + 1))
  have hrew :
      (β ^ (n + 1) / (oddDoubleFact (n + 1) : ℝ) * besselSinPowInt β (n + 1)) /
          (β * besselSinPowInt β 1) =
        (β ^ n / (oddDoubleFact (n + 1) : ℝ)) *
          (besselSinPowInt β (n + 1) / besselSinPowInt β 1) := by
    rw [pow_succ]
    field_simp [hβ.ne', hK1_pos.ne', hodd_pos.ne']
  rw [hrew]
  have hratio_le : besselSinPowInt β (n + 1) / besselSinPowInt β 1 ≤ 1 :=
    (div_le_one hK1_pos).mpr hK_le
  calc
    (β ^ n / (oddDoubleFact (n + 1) : ℝ)) * (besselSinPowInt β (n + 1) / besselSinPowInt β 1)
      ≤ (β ^ n / (oddDoubleFact (n + 1) : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hratio_le (by positivity)
    _ = β ^ n / (oddDoubleFact (n + 1) : ℝ) := mul_one _

/-- **Theorem 2D (All-Order Geometric Character-Ratio Bound):**
    For EVERY `β > 0` and EVERY `n : ℕ`, `su2CharRatio β n ≤ (β / 3) ^ n`. -/
theorem su2CharRatio_le_beta_div_three_pow {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    su2CharRatio β n ≤ (β / 3) ^ n := by
  have h1 := su2CharRatio_le_pow_div_doubleFact hβ n
  have h3 : ((3 : ℝ) ^ n) ≤ (oddDoubleFact (n + 1) : ℝ) := by
    exact_mod_cast three_pow_le_oddDoubleFact_succ n
  rw [div_pow]
  exact h1.trans (div_le_div_of_nonneg_left (pow_nonneg hβ.le n) (by positivity) h3)

end HigherRepresentationCharRatios

end MathIR.YM.SU2WilsonConnectedCorrelatorDecay

#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.wilsonPlaqCov_symm
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.wilsonPlaqCov_self_eq_var
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.wilsonPlaqCov_self_nonneg
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.wilsonPlaqCov_self_le_one
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.wilsonPlaqCov_sq_le_mul
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.abs_wilsonPlaqCov_le_one
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.map_halfTr_plaqHolonomy_prodHaar
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.prodHaar_plaq_centered_sq_eq
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.wilsonPlaqCov_self_ge_quarter_exp
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.wilsonPlaqCov_self_pos_of_single_link
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.s3Moment_zero_even_rec
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.s3Moment_zero_two_div_zero
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.s3Moment_zero_four_div_zero
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.s3Moment_zero_six_div_zero
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.s3Moment_zero_odd_eq_zero
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.s3Moment_even_pos
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.s3Moment_even_strictAnti
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.besselCosInt_sd_rec
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.besselCosInt_eq_poisson
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.su2CharRatio_one_eq_u1
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.su2CharRatio_pos
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.su2CharRatio_strictAnti
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.su2CharRatio_lt_one
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.su2CharRatio_le_pow_div_doubleFact
#print axioms MathIR.YM.SU2WilsonConnectedCorrelatorDecay.su2CharRatio_le_beta_div_three_pow
