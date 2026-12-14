/-
  MathIR/YM/SU2WilsonPolynomialVarianceLowerBoundBridge.lean
  ----------------------------------------------------------
  Polynomial-in-`1/β`, Volume-Uniform Lower Bound on the
  Physical 4D Product-Haar `SU(2)` Wilson Plaquette Variance and Rescaled
  Local Variance Along the Supplied Trajectory `β(a) → +∞`
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`,
  zero warnings, standard axioms only).

  Constructive Yang–Mills Wave (finite-volume Category C — Priorities A, B, C & E of
  `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`):
  Upgrades the volume-uniform plaquette variance lower bound on the actual
  physical 4D product-Haar `SU(2)` Wilson lattice gauge measure from the
  exponentially decaying `(1 / 4) * Real.exp (-12 * |β|)` to the
  **polynomial lower bound `1 / (18 + 180 * β ^ 2)`** for
  EVERY real coupling `β : ℝ` on finite lattices with the stated incidence assumptions,
  proving that the variance of the rescaled local observable
  `G_p(U) = β * (SU2.halfTr (plaqHolonomy U p) - E[SU2.halfTr (plaqHolonomy U p)])`
  stays uniformly bounded below (`≥ 1 / 198 > 0`) when `|β| ≥ 1`, including
  evaluation at `su2Beta1Loop Λ a`. The infinite-volume OS corollary additionally
  assumes the limit state, moment convergence, and positivity. No continuum limit
  or sharp two-sided asymptotic is constructed.

  1. **Section 1 — Exact `S³` Schwinger–Dyson + `(1 ± x)` Cauchy–Schwarz Polynomial
     Variance Bounds (All `z : ℝ`):**
     - Proves `(1 - m₁) * (m₂ - m₃) ≥ (m₁ - m₂)²` and
       `(1 + m₁) * (m₂ + m₃) ≥ (m₁ + m₂)²` directly from nonnegativity of
       `∫_{-1}^1 (1 ∓ x) (a x + b)² s3Weight z x dx`.
     - Combines with `s3Moment_sd_base` and `s3Moment_sd_succ z 0` to prove:
       - `s3_parallel_var_exact_u1_lower_bound`:
         `(1 - u1 z) ^ 2 * (1 + u1 z) / (4 - u1 z) ≤ s3HalfTrVar z` (`z ≥ 0`).
       - `s3_transverse_var_exact_u1_lower_bound`:
         `(1 - (u1 z) ^ 2) / (4 + u1 z) ≤ s3TransverseVar z` (`z ≥ 0`).
       - `s3_parallel_and_transverse_var_poly_lower_bound`:
         `1 / (18 + 5 * z ^ 2) ≤ s3HalfTrVar z ∧ 1 / (18 + 5 * z ^ 2) ≤ s3TransverseVar z`
         for all `z ≥ 0`, extended via exact `z ↦ -z` reflection symmetry to ALL `z : ℝ`
         (`s3_parallel_and_transverse_var_poly_lower_bound_all`).
  2. **Section 2 — Exact `SU2 ≅ S³` Arbitrary-Direction Tilted Conditional Variance
     Lower Bound:**
     - Uses pure `SU(2)` conjugation invariance of `su2HaarOnSU2` by `i, j, k` and
       `(1 + i + j + k) / 2` to prove exact vanishing of all transverse first moments
       and off-diagonal cross moments and exact isotropy of the three transverse
       second moments `E_r[a₁²] = E_r[a₂²] = E_r[a₃²] = s3TransverseVar r`.
     - `su2_tilted_any_direction_var_ge`: for EVERY staple vector `H : Fin 4 → ℝ`,
       EVERY unit direction `S : Fin 4 → ℝ` (`∑ i, (S i)^2 = 1`), and EVERY `c : ℝ`:
       `1 / (18 + 5 * (∑ i, (H i) ^ 2)) ≤ (∫ u, (inner4 u S - c)² * exp(inner4 u H) ∂su2HaarOnSU2) / (∫ u, exp(inner4 u H) ∂su2HaarOnSU2)`.
  3. **Section 3 — Polynomial-in-`1/β`, Volume-Uniform Lower Bound on the Physical
     4D Product-Haar Wilson Measure & Rescaled Local Variance:**
     - `wilsonPlaqCov_polynomial_uniform_lower_bound`: for any finite lattice `lat`,
       plaquette set `P`, simple plaquette `p` containing `l0` once, and all incident
       plaquettes containing `l0` once:
       `1 / (18 + 5 * ((incidentPlaqs l0 P).card : ℝ) ^ 2 * β ^ 2) ≤ wilsonPlaqCov lat β P p p`.
     - `wilsonPlaqCov_4d_polynomial_uniform_lower_bound`: for every 4D lattice
       (`(incidentPlaqs l0 P).card ≤ 6`) and EVERY `β : ℝ`:
       `1 / (18 + 180 * β ^ 2) ≤ wilsonPlaqCov lat β P p p`.
     - `renormalized_glueball_var_uniform_lower_bound_all_scales`: for EVERY finite 4D
       lattice volume and EVERY `|β| ≥ 1`:
       `1 / 198 ≤ β ^ 2 * wilsonPlaqCov lat β P p p`.
     - `renormalized_glueball_noncollapse_along_continuum_trajectory` &
       `infinite_vol_os_hilbert_renormalized_glueball_noncollapse_along_continuum_trajectory`:
       for any `Λ > 0` and all `0 < a ≤ Λ⁻¹ * Real.exp (-(8 * su2B0)⁻¹)`, both in
       every eligible finite 4D volume and, under the limit hypotheses, in the infinite-volume Osterwalder–Schrader Hilbert
       space `OSHilbert` at `β(a) = su2Beta1Loop Λ a`:
       `1 / 198 ≤ (su2Beta1Loop Λ a) ^ 2 * wilsonPlaqCov lat (su2Beta1Loop Λ a) P p p`
       and `1 / 198 ≤ ‖(su2Beta1Loop Λ a) • (Φ_p - ω_{β(a)}(i_p) • Ω)‖ ^ 2`.

  `what_it_does_not_establish`:
  - Establishes an `Ω(β⁻²)` volume-uniform lower bound on the
    connected plaquette variance (total excited-sector spectral weight) and uniform
    non-collapse `≥ 1/198` of the `β`-renormalized glueball norm along `β(a) → +∞`;
    does NOT establish spatial exponential decay of connected plaquette–plaquette
    correlations at large `β`, uniqueness of the infinite-volume Gibbs state, or
    the 4D continuum Yang–Mills mass gap (`scope: "exploratory_research"`).
  - Only the LOWER bound is proved; no matching upper bound or optimal asymptotic
    coefficient is proved here. The historically named "continuum glueball non-collapse"
    statements are the fixed-`β`, single-plaquette
    variance bound evaluated at `β = su2Beta1Loop Λ a` and multiplied by `β²`; the factor `β`
    is a chosen rescaling, not a derived field-strength renormalization, and nothing is shown to
    converge as `a → 0`. "Infinite volume" means a limit state `ω_β` supplied through the
    hypotheses (`hConv`, `hRP`, …) of the `OSHilbert` theorem, not a constructed one.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.WilsonChessboardAndClusterGapBridge
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge
import MathIR.YM.SU2ProductHaarWilsonAreaLawBridge
import MathIR.YM.SU2WilsonConnectedCorrelatorDecayBridge
import MathIR.YM.SU2WilsonUniformVarianceAndSpectralWeightBridge
import MathIR.YM.SU2ContinuumTrajectoryAndLowerBoundBridge
import MathIR.YM.WilsonThermodynamicLimitAndGapPersistenceBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal RealInnerProductSpace
open MeasureTheory Filter Topology Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.WilsonChessboardAndClusterGap
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.SU2WilsonConnectedCorrelatorDecay
open MathIR.YM.SU2WilsonUniformVarianceAndSpectralWeight
open MathIR.YM.SU2ContinuumTrajectoryAndLowerBound
open MathIR.YM.WilsonThermodynamicLimitAndGapPersistence
open MathIR.YM.ContinuumSchwingerSubsequence
open MathIR.YM.OSHilbertCompletion

namespace MathIR.YM.SU2WilsonPolynomialVarianceLowerBound

-- ============================================================================
-- Section 1: Exact `S³` Schwinger–Dyson + `(1 ± x)` Cauchy–Schwarz Polynomial
--            Variance Bounds (All `z : ℝ`)
-- ============================================================================

section S3PolynomialVarianceBounds

/-- Transverse coordinate variance `E_z[a_m²] = (1 - E_z[a_0²]) / 3` (`m ∈ {1, 2, 3}`)
    of the tilted continuous `S³` single-link measure `s3Weight z`. -/
noncomputable def s3TransverseVar (z : ℝ) : ℝ :=
  (1 - s3Moment z 2 / s3Moment z 0) / 3

/-- Exact `(1 - x)` quadratic-form positivity on `s3Weight z`:
    `0 ≤ a² (m₂ - m₃) + 2 a b (m₁ - m₂) + b² (m₀ - m₁)`. -/
lemma s3_one_sub_quad_nonneg (z a b : ℝ) :
    0 ≤ a ^ 2 * (s3Moment z 2 - s3Moment z 3) +
      2 * a * b * (s3Moment z 1 - s3Moment z 2) +
      b ^ 2 * (s3Moment z 0 - s3Moment z 1) := by
  have hnonneg :
      0 ≤ ∫ x in (-1 : ℝ)..1, (1 - x) * (a * x + b) ^ 2 * s3Weight z x := by
    refine intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) ?_
    intro x hx
    have h1x : 0 ≤ 1 - x := by linarith [hx.2]
    exact mul_nonneg (mul_nonneg h1x (sq_nonneg _)) (s3Weight_nonneg z x)
  have hpt :
      (fun x : ℝ => (1 - x) * (a * x + b) ^ 2 * s3Weight z x) =
        fun x =>
          (a ^ 2 * (x ^ 2 * s3Weight z x) - a ^ 2 * (x ^ 3 * s3Weight z x)) +
          ((2 * a * b) * (x ^ 1 * s3Weight z x) - (2 * a * b) * (x ^ 2 * s3Weight z x)) +
          (b ^ 2 * (x ^ 0 * s3Weight z x) - b ^ 2 * (x ^ 1 * s3Weight z x)) := by
    funext x; ring
  have i0 := (s3Moment_integrable z 0 (-1) 1).const_mul (b ^ 2)
  have i1b := (s3Moment_integrable z 1 (-1) 1).const_mul (b ^ 2)
  have i1 := (s3Moment_integrable z 1 (-1) 1).const_mul (2 * a * b)
  have i2ab := (s3Moment_integrable z 2 (-1) 1).const_mul (2 * a * b)
  have i2 := (s3Moment_integrable z 2 (-1) 1).const_mul (a ^ 2)
  have i3 := (s3Moment_integrable z 3 (-1) 1).const_mul (a ^ 2)
  rw [hpt,
      intervalIntegral.integral_add ((i2.sub i3).add (i1.sub i2ab)) (i0.sub i1b),
      intervalIntegral.integral_add (i2.sub i3) (i1.sub i2ab),
      intervalIntegral.integral_sub i2 i3,
      intervalIntegral.integral_sub i1 i2ab,
      intervalIntegral.integral_sub i0 i1b,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hnonneg
  change 0 ≤ (a ^ 2 * s3Moment z 2 - a ^ 2 * s3Moment z 3) +
      (2 * a * b * s3Moment z 1 - 2 * a * b * s3Moment z 2) +
      (b ^ 2 * s3Moment z 0 - b ^ 2 * s3Moment z 1) at hnonneg
  linarith

/-- Exact `(1 + x)` quadratic-form positivity on `s3Weight z`:
    `0 ≤ a² (m₂ + m₃) + 2 a b (m₁ + m₂) + b² (m₀ + m₁)`. -/
lemma s3_one_add_quad_nonneg (z a b : ℝ) :
    0 ≤ a ^ 2 * (s3Moment z 2 + s3Moment z 3) +
      2 * a * b * (s3Moment z 1 + s3Moment z 2) +
      b ^ 2 * (s3Moment z 0 + s3Moment z 1) := by
  have hnonneg :
      0 ≤ ∫ x in (-1 : ℝ)..1, (1 + x) * (a * x + b) ^ 2 * s3Weight z x := by
    refine intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) ?_
    intro x hx
    have h1x : 0 ≤ 1 + x := by linarith [hx.1]
    exact mul_nonneg (mul_nonneg h1x (sq_nonneg _)) (s3Weight_nonneg z x)
  have hpt :
      (fun x : ℝ => (1 + x) * (a * x + b) ^ 2 * s3Weight z x) =
        fun x =>
          (a ^ 2 * (x ^ 2 * s3Weight z x) + a ^ 2 * (x ^ 3 * s3Weight z x)) +
          ((2 * a * b) * (x ^ 1 * s3Weight z x) + (2 * a * b) * (x ^ 2 * s3Weight z x)) +
          (b ^ 2 * (x ^ 0 * s3Weight z x) + b ^ 2 * (x ^ 1 * s3Weight z x)) := by
    funext x; ring
  have i0 := (s3Moment_integrable z 0 (-1) 1).const_mul (b ^ 2)
  have i1b := (s3Moment_integrable z 1 (-1) 1).const_mul (b ^ 2)
  have i1 := (s3Moment_integrable z 1 (-1) 1).const_mul (2 * a * b)
  have i2ab := (s3Moment_integrable z 2 (-1) 1).const_mul (2 * a * b)
  have i2 := (s3Moment_integrable z 2 (-1) 1).const_mul (a ^ 2)
  have i3 := (s3Moment_integrable z 3 (-1) 1).const_mul (a ^ 2)
  rw [hpt,
      intervalIntegral.integral_add ((i2.add i3).add (i1.add i2ab)) (i0.add i1b),
      intervalIntegral.integral_add (i2.add i3) (i1.add i2ab),
      intervalIntegral.integral_add i2 i3,
      intervalIntegral.integral_add i1 i2ab,
      intervalIntegral.integral_add i0 i1b,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hnonneg
  change 0 ≤ (a ^ 2 * s3Moment z 2 + a ^ 2 * s3Moment z 3) +
      (2 * a * b * s3Moment z 1 + 2 * a * b * s3Moment z 2) +
      (b ^ 2 * s3Moment z 0 + b ^ 2 * s3Moment z 1) at hnonneg
  linarith

/-- Strict inequality `s3Moment z 1 < s3Moment z 0` for every `z : ℝ`. -/
lemma s3Moment_one_lt_zero (z : ℝ) : s3Moment z 1 < s3Moment z 0 := by
  have hdiff : s3Moment z 0 - s3Moment z 1 = ∫ x in (-1 : ℝ)..1, (1 - x) * s3Weight z x := by
    unfold s3Moment
    rw [← intervalIntegral.integral_sub
      (s3Moment_integrable z 0 (-1) 1) (s3Moment_integrable z 1 (-1) 1)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  have hpos : 0 < ∫ x in (-1 : ℝ)..1, (1 - x) * s3Weight z x := by
    have hc : Continuous (fun x : ℝ => (1 - x) * s3Weight z x) :=
      (continuous_const.sub continuous_id).mul (s3Weight_continuous z)
    refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
      hc.continuousOn (fun x hx => mul_nonneg (by linarith [hx.2]) (s3Weight_nonneg z x)) ?_
    exact ⟨0, ⟨by norm_num, by norm_num⟩,
      mul_pos (by norm_num) (s3Weight_pos z 0 ⟨by norm_num, by norm_num⟩)⟩
  linarith

/-- Strict inequality `-s3Moment z 0 < s3Moment z 1` for every `z : ℝ`. -/
lemma neg_s3Moment_zero_lt_one (z : ℝ) : -s3Moment z 0 < s3Moment z 1 := by
  have hsum : s3Moment z 0 + s3Moment z 1 = ∫ x in (-1 : ℝ)..1, (1 + x) * s3Weight z x := by
    unfold s3Moment
    rw [← intervalIntegral.integral_add
      (s3Moment_integrable z 0 (-1) 1) (s3Moment_integrable z 1 (-1) 1)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  have hpos : 0 < ∫ x in (-1 : ℝ)..1, (1 + x) * s3Weight z x := by
    have hc : Continuous (fun x : ℝ => (1 + x) * s3Weight z x) :=
      (continuous_const.add continuous_id).mul (s3Weight_continuous z)
    refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
      hc.continuousOn (fun x hx => mul_nonneg (by linarith [hx.1]) (s3Weight_nonneg z x)) ?_
    exact ⟨0, ⟨by norm_num, by norm_num⟩,
      mul_pos (by norm_num) (s3Weight_pos z 0 ⟨by norm_num, by norm_num⟩)⟩
  linarith

/-- Exact `(1 - x)` Cauchy–Schwarz moment inequality on `s3Weight z`:
    `(m₁ - m₂)² ≤ (1 - m₁) * (m₂ - m₃)`. -/
theorem s3_one_sub_cauchy_schwarz (z : ℝ) :
    (s3Moment z 1 / s3Moment z 0 - s3Moment z 2 / s3Moment z 0) ^ 2 ≤
      (1 - s3Moment z 1 / s3Moment z 0) *
        (s3Moment z 2 / s3Moment z 0 - s3Moment z 3 / s3Moment z 0) := by
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hpos : 0 < s3Moment z 0 - s3Moment z 1 := sub_pos.mpr (s3Moment_one_lt_zero z)
  have hq := s3_one_sub_quad_nonneg z (s3Moment z 0 - s3Moment z 1) (-(s3Moment z 1 - s3Moment z 2))
  have hfact :
      (s3Moment z 0 - s3Moment z 1) ^ 2 * (s3Moment z 2 - s3Moment z 3) +
        2 * (s3Moment z 0 - s3Moment z 1) * -(s3Moment z 1 - s3Moment z 2) *
          (s3Moment z 1 - s3Moment z 2) +
        (-(s3Moment z 1 - s3Moment z 2)) ^ 2 * (s3Moment z 0 - s3Moment z 1) =
      (s3Moment z 0 - s3Moment z 1) *
        ((s3Moment z 0 - s3Moment z 1) * (s3Moment z 2 - s3Moment z 3) -
          (s3Moment z 1 - s3Moment z 2) ^ 2) := by ring
  rw [hfact] at hq
  have hraw : (s3Moment z 1 - s3Moment z 2) ^ 2 ≤
      (s3Moment z 0 - s3Moment z 1) * (s3Moment z 2 - s3Moment z 3) := by nlinarith
  have hm0sq : 0 < (s3Moment z 0) ^ 2 := sq_pos_of_pos hm0
  have hdiv := div_le_div_of_nonneg_right hraw hm0sq.le
  have hL : (s3Moment z 1 / s3Moment z 0 - s3Moment z 2 / s3Moment z 0) ^ 2 =
      (s3Moment z 1 - s3Moment z 2) ^ 2 / (s3Moment z 0) ^ 2 := by
    field_simp [hm0.ne']
  have hR : (1 - s3Moment z 1 / s3Moment z 0) *
      (s3Moment z 2 / s3Moment z 0 - s3Moment z 3 / s3Moment z 0) =
      (s3Moment z 0 - s3Moment z 1) * (s3Moment z 2 - s3Moment z 3) / (s3Moment z 0) ^ 2 := by
    field_simp [hm0.ne']
  rw [hL, hR]
  exact hdiv

/-- Exact `(1 + x)` Cauchy–Schwarz moment inequality on `s3Weight z`:
    `(m₁ + m₂)² ≤ (1 + m₁) * (m₂ + m₃)`. -/
theorem s3_one_add_cauchy_schwarz (z : ℝ) :
    (s3Moment z 1 / s3Moment z 0 + s3Moment z 2 / s3Moment z 0) ^ 2 ≤
      (1 + s3Moment z 1 / s3Moment z 0) *
        (s3Moment z 2 / s3Moment z 0 + s3Moment z 3 / s3Moment z 0) := by
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hpos : 0 < s3Moment z 0 + s3Moment z 1 := by linarith [neg_s3Moment_zero_lt_one z]
  have hq := s3_one_add_quad_nonneg z (s3Moment z 0 + s3Moment z 1) (-(s3Moment z 1 + s3Moment z 2))
  have hfact :
      (s3Moment z 0 + s3Moment z 1) ^ 2 * (s3Moment z 2 + s3Moment z 3) +
        2 * (s3Moment z 0 + s3Moment z 1) * -(s3Moment z 1 + s3Moment z 2) *
          (s3Moment z 1 + s3Moment z 2) +
        (-(s3Moment z 1 + s3Moment z 2)) ^ 2 * (s3Moment z 0 + s3Moment z 1) =
      (s3Moment z 0 + s3Moment z 1) *
        ((s3Moment z 0 + s3Moment z 1) * (s3Moment z 2 + s3Moment z 3) -
          (s3Moment z 1 + s3Moment z 2) ^ 2) := by ring
  rw [hfact] at hq
  have hraw : (s3Moment z 1 + s3Moment z 2) ^ 2 ≤
      (s3Moment z 0 + s3Moment z 1) * (s3Moment z 2 + s3Moment z 3) := by nlinarith
  have hm0sq : 0 < (s3Moment z 0) ^ 2 := sq_pos_of_pos hm0
  have hdiv := div_le_div_of_nonneg_right hraw hm0sq.le
  have hL : (s3Moment z 1 / s3Moment z 0 + s3Moment z 2 / s3Moment z 0) ^ 2 =
      (s3Moment z 1 + s3Moment z 2) ^ 2 / (s3Moment z 0) ^ 2 := by
    field_simp [hm0.ne']
  have hR : (1 + s3Moment z 1 / s3Moment z 0) *
      (s3Moment z 2 / s3Moment z 0 + s3Moment z 3 / s3Moment z 0) =
      (s3Moment z 0 + s3Moment z 1) * (s3Moment z 2 + s3Moment z 3) / (s3Moment z 0) ^ 2 := by
    field_simp [hm0.ne']
  rw [hL, hR]
  exact hdiv

/-- **Theorem 1 (`s3_parallel_var_exact_u1_lower_bound`):**
    Combining `(1 - x)` Cauchy–Schwarz with the continuous Schwinger–Dyson recurrences
    `s3Moment_sd_base` and `s3Moment_sd_succ z 0` yields, for EVERY `z ≥ 0`:
    `(1 - u1 z) ^ 2 * (1 + u1 z) / (4 - u1 z) ≤ s3HalfTrVar z`. -/
theorem s3_parallel_var_exact_u1_lower_bound {z : ℝ} (hz : 0 ≤ z) :
    (1 - u1 z) ^ 2 * (1 + u1 z) / (4 - u1 z) ≤ s3HalfTrVar z := by
  rcases eq_or_lt_of_le hz with rfl | hzpos
  · rw [u1_zero, s3HalfTrVar_zero]; norm_num
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  set u := u1 z
  set m2 := s3Moment z 2 / s3Moment z 0
  set m3 := s3Moment z 3 / s3Moment z 0
  have hu_lt : u < 1 := u1_lt_one hzpos
  have h4u : 0 < 4 - u := by linarith
  have hm2_lt : m2 < 1 := by
    have hlt := s3Moment_even_strictAnti z 0
    exact (div_lt_one hm0).mpr (by simpa using hlt)
  have h1m2 : 0 < 1 - m2 := sub_pos.mpr hm2_lt
  have hsd0 : z * (1 - m2) = 3 * u := by
    have h := s3Moment_sd_base z
    have hdiv : z * m2 = z - 3 * u := by
      dsimp only [m2, u, u1]
      field_simp [hm0.ne']
      linarith
    linarith
  have hsd1 : z * (u - m3) = 4 * m2 - 1 := by
    have h := s3Moment_sd_succ z 0
    norm_num at h
    have hdiv : z * m3 = z * u + 1 - 4 * m2 := by
      dsimp only [m3, m2, u, u1]
      field_simp [hm0.ne']
      linarith
    linarith
  have hcs : (u - m2) ^ 2 ≤ (1 - u) * (m2 - m3) := s3_one_sub_cauchy_schwarz z
  have hcs_z : z * (u - m2) ^ 2 ≤ (1 - u) * (z * (m2 - m3)) := by
    have := mul_le_mul_of_nonneg_left hcs hzpos.le
    linarith
  have hzm23 : z * (m2 - m3) = 4 * m2 - 1 - z * (u - m2) := by linarith [hsd1]
  rw [hzm23] at hcs_z
  have hmul :
      z * (1 - m2) * (u - m2) ^ 2 ≤
        (1 - u) * ((4 * m2 - 1) * (1 - m2) - z * (1 - m2) * (u - m2)) := by
    have := mul_le_mul_of_nonneg_left hcs_z h1m2.le
    linarith
  rw [hsd0] at hmul
  have hfact :
      (1 - u) * ((4 * m2 - 1) * (1 - m2) - 3 * u * (u - m2)) - 3 * u * (u - m2) ^ 2 =
        (1 - m2) * ((4 - u) * (m2 - u ^ 2) - (1 - u) ^ 2 * (1 + u)) := by ring
  have hcore : 0 ≤ (1 - m2) * ((4 - u) * (m2 - u ^ 2) - (1 - u) ^ 2 * (1 + u)) := by
    linarith
  have hineq : (1 - u) ^ 2 * (1 + u) ≤ (4 - u) * (m2 - u ^ 2) := by nlinarith
  rw [div_le_iff₀ h4u]
  unfold s3HalfTrVar
  linarith

/-- **Theorem 2 (`s3_transverse_var_exact_u1_lower_bound`):**
    Combining `(1 + x)` Cauchy–Schwarz with `s3Moment_sd_base` and `s3Moment_sd_succ z 0`
    yields, for EVERY `z ≥ 0`:
    `(1 - (u1 z) ^ 2) / (4 + u1 z) ≤ s3TransverseVar z`. -/
theorem s3_transverse_var_exact_u1_lower_bound {z : ℝ} (hz : 0 ≤ z) :
    (1 - (u1 z) ^ 2) / (4 + u1 z) ≤ s3TransverseVar z := by
  rcases eq_or_lt_of_le hz with rfl | hzpos
  · unfold s3TransverseVar
    rw [u1_zero, s3Moment_zero_two_div_zero]
    norm_num
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  set u := u1 z
  set m2 := s3Moment z 2 / s3Moment z 0
  set m3 := s3Moment z 3 / s3Moment z 0
  have hu_nn : 0 ≤ u := u1_nonneg hz
  have h4u : 0 < 4 + u := by linarith
  have hm2_lt : m2 < 1 := by
    have hlt := s3Moment_even_strictAnti z 0
    exact (div_lt_one hm0).mpr (by simpa using hlt)
  have h1m2 : 0 < 1 - m2 := sub_pos.mpr hm2_lt
  have hsd0 : z * (1 - m2) = 3 * u := by
    have h := s3Moment_sd_base z
    have hdiv : z * m2 = z - 3 * u := by
      dsimp only [m2, u, u1]
      field_simp [hm0.ne']
      linarith
    linarith
  have hsd1 : z * (u - m3) = 4 * m2 - 1 := by
    have h := s3Moment_sd_succ z 0
    norm_num at h
    have hdiv : z * m3 = z * u + 1 - 4 * m2 := by
      dsimp only [m3, m2, u, u1]
      field_simp [hm0.ne']
      linarith
    linarith
  have hcs : (u + m2) ^ 2 ≤ (1 + u) * (m2 + m3) := s3_one_add_cauchy_schwarz z
  have hcs_z : z * (u + m2) ^ 2 ≤ (1 + u) * (z * (m2 + m3)) := by
    have := mul_le_mul_of_nonneg_left hcs hzpos.le
    linarith
  have hzm23 : z * (m2 + m3) = z * (u + m2) - (4 * m2 - 1) := by linarith [hsd1]
  rw [hzm23] at hcs_z
  have hmul :
      z * (1 - m2) * (u + m2) ^ 2 ≤
        (1 + u) * (z * (1 - m2) * (u + m2) - (4 * m2 - 1) * (1 - m2)) := by
    have := mul_le_mul_of_nonneg_left hcs_z h1m2.le
    linarith
  rw [hsd0] at hmul
  have hfact :
      (1 + u) * (3 * u * (u + m2) - (4 * m2 - 1) * (1 - m2)) - 3 * u * (u + m2) ^ 2 =
        (1 - m2) * ((4 + u) * (1 - m2) - 3 * (1 - u ^ 2)) := by ring
  have hcore : 0 ≤ (1 - m2) * ((4 + u) * (1 - m2) - 3 * (1 - u ^ 2)) := by
    linarith
  have hineq : 3 * (1 - u ^ 2) ≤ (4 + u) * (1 - m2) := by nlinarith
  unfold s3TransverseVar
  rw [div_le_div_iff₀ h4u (by norm_num : (0 : ℝ) < 3)]
  linarith

/-- **Theorem 3 (`s3_parallel_and_transverse_var_poly_lower_bound`):**
    For EVERY `z ≥ 0`, both the parallel (`s3HalfTrVar z`) and transverse
    (`s3TransverseVar z`) variances of the continuous tilted `S³` measure satisfy
    the polynomial lower bound `1 / (18 + 5 * z ^ 2)`. -/
theorem s3_parallel_and_transverse_var_poly_lower_bound {z : ℝ} (hz : 0 ≤ z) :
    1 / (18 + 5 * z ^ 2) ≤ s3HalfTrVar z ∧ 1 / (18 + 5 * z ^ 2) ≤ s3TransverseVar z := by
  have hden : 0 < 18 + 5 * z ^ 2 := by positivity
  set u := u1 z
  have hu_nn : 0 ≤ u := u1_nonneg hz
  have hpar := s3_parallel_var_exact_u1_lower_bound hz
  have htr := s3_transverse_var_exact_u1_lower_bound hz
  by_cases hhalf : u ≤ 1 / 2
  · have h4u_pos : 0 < 4 - u := by linarith
    have h4up_pos : 0 < 4 + u := by linarith
    have h1 : 1 / (18 + 5 * z ^ 2) ≤ (1 - u) ^ 2 * (1 + u) / (4 - u) := by
      have h16 : (1 / 16 : ℝ) ≤ (1 - u) ^ 2 * (1 + u) / (4 - u) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) h4u_pos]
        nlinarith [sq_nonneg (u - 1 / 2)]
      have h18 : 1 / (18 + 5 * z ^ 2) ≤ (1 / 16 : ℝ) := by
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 16)]
        nlinarith [sq_nonneg z]
      exact h18.trans h16
    have h2 : 1 / (18 + 5 * z ^ 2) ≤ (1 - u ^ 2) / (4 + u) := by
      have h6 : (1 / 6 : ℝ) ≤ (1 - u ^ 2) / (4 + u) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 6) h4up_pos]
        nlinarith [sq_nonneg (u - 1 / 2)]
      have h18 : 1 / (18 + 5 * z ^ 2) ≤ (1 / 6 : ℝ) := by
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 6)]
        nlinarith [sq_nonneg z]
      exact h18.trans h6
    exact ⟨h1.trans hpar, h2.trans htr⟩
  · have hu_gt : 1 / 2 < u := lt_of_not_ge hhalf
    have hric : z * u ^ 2 + 3 * u ≤ z := u1_riccati_quadratic_bound hz
    have hzpos : 0 < z := by
      rcases eq_or_lt_of_le hz with rfl | h
      · exfalso; linarith
      · exact h
    have hu_lt : u < 1 := u1_lt_one hzpos
    have h4u_pos : 0 < 4 - u := by linarith
    have h4up_pos : 0 < 4 + u := by linarith
    have h1u_pos : 0 < 1 + u := by linarith
    have h1u2 : 3 * u ≤ z * (1 - u ^ 2) := by linarith
    have h1 : 1 / (18 + 5 * z ^ 2) ≤ (1 - u) ^ 2 * (1 + u) / (4 - u) := by
      have h5z2 : 0 < 5 * z ^ 2 := by positivity
      have hstep : 1 / (5 * z ^ 2) ≤ (1 - u) ^ 2 * (1 + u) / (4 - u) := by
        rw [div_le_div_iff₀ h5z2 h4u_pos]
        have hsq_ric : 9 * u ^ 2 ≤ z ^ 2 * (1 - u ^ 2) ^ 2 := by
          have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 3 * u) h1u2 2
          nlinarith
        have hpoly : (1 + u) * (4 - u) ≤ 45 * u ^ 2 := by
          nlinarith [sq_nonneg (u - 1 / 2)]
        have hid : 5 * z ^ 2 * ((1 - u) ^ 2 * (1 + u)) * (1 + u) =
            5 * (z ^ 2 * (1 - u ^ 2) ^ 2) := by ring
        have hmul : (4 - u) * (1 + u) ≤ 5 * z ^ 2 * ((1 - u) ^ 2 * (1 + u)) * (1 + u) := by
          rw [hid]
          nlinarith
        nlinarith
      have hle : 1 / (18 + 5 * z ^ 2) ≤ 1 / (5 * z ^ 2) := by
        rw [div_le_div_iff₀ hden h5z2]; linarith
      exact hle.trans hstep
    have h2 : 1 / (18 + 5 * z ^ 2) ≤ (1 - u ^ 2) / (4 + u) := by
      have hstep1 : 3 / (10 * z) ≤ (1 - u ^ 2) / (4 + u) := by
        rw [div_le_div_iff₀ (by positivity : 0 < 10 * z) h4up_pos]
        have h1 : 3 * (4 + u) ≤ 30 * u := by linarith
        nlinarith
      have hstep2 : 1 / (18 + 5 * z ^ 2) ≤ 3 / (10 * z) := by
        rw [div_le_div_iff₀ hden (by positivity : 0 < 10 * z)]
        nlinarith [sq_nonneg (z - 1 / 3)]
      exact hstep2.trans hstep1
    exact ⟨h1.trans hpar, h2.trans htr⟩

/-- Parity of `s3Moment (-z) k`: `s3Moment (-z) k = (-1)^k * s3Moment z k`. -/
lemma s3Moment_neg (z : ℝ) (k : ℕ) : s3Moment (-z) k = (-1 : ℝ) ^ k * s3Moment z k := by
  unfold s3Moment
  have hcomp := intervalIntegral.integral_comp_neg
    (f := fun x : ℝ => x ^ k * s3Weight (-z) x) (a := (-1 : ℝ)) (b := 1)
  have hrew :
      (fun x : ℝ => (-x) ^ k * s3Weight (-z) (-x)) =
        fun x => (-1 : ℝ) ^ k * (x ^ k * s3Weight z x) := by
    funext x
    unfold s3Weight
    rw [neg_pow, neg_sq]
    have hmul : (-z) * (-x) = z * x := by ring
    rw [hmul]
    ring
  rw [hrew, intervalIntegral.integral_const_mul] at hcomp
  simpa using hcomp.symm

/-- Exact reflection symmetry `u1 (-z) = -u1 z`. -/
theorem u1_neg (z : ℝ) : u1 (-z) = -u1 z := by
  unfold u1
  rw [s3Moment_neg z 1, s3Moment_neg z 0]
  simp [neg_div]

/-- Exact reflection symmetry `s3HalfTrVar (-z) = s3HalfTrVar z`. -/
theorem s3HalfTrVar_neg (z : ℝ) : s3HalfTrVar (-z) = s3HalfTrVar z := by
  unfold s3HalfTrVar
  rw [s3Moment_neg z 2, s3Moment_neg z 0, u1_neg]
  norm_num

/-- Exact reflection symmetry `s3TransverseVar (-z) = s3TransverseVar z`. -/
theorem s3TransverseVar_neg (z : ℝ) : s3TransverseVar (-z) = s3TransverseVar z := by
  unfold s3TransverseVar
  rw [s3Moment_neg z 2, s3Moment_neg z 0]
  norm_num

/-- **All-Real-`z` Polynomial Lower Bound on Both Parallel and Transverse `S³` Variances:**
    For EVERY `z : ℝ` (positive, zero, or negative):
    `1 / (18 + 5 * z ^ 2) ≤ s3HalfTrVar z ∧ 1 / (18 + 5 * z ^ 2) ≤ s3TransverseVar z`. -/
theorem s3_parallel_and_transverse_var_poly_lower_bound_all (z : ℝ) :
    1 / (18 + 5 * z ^ 2) ≤ s3HalfTrVar z ∧ 1 / (18 + 5 * z ^ 2) ≤ s3TransverseVar z := by
  rcases le_total 0 z with hz | hz
  · exact s3_parallel_and_transverse_var_poly_lower_bound hz
  · have h := s3_parallel_and_transverse_var_poly_lower_bound (z := -z) (by linarith)
    rw [neg_sq, s3HalfTrVar_neg, s3TransverseVar_neg] at h
    exact h

end S3PolynomialVarianceBounds

-- ============================================================================
-- Section 2: Exact `SU2 ≅ S³` Arbitrary-Direction Tilted Conditional Variance
--            Lower Bound (Via Pure `SU(2)` Conjugation Invariance)
-- ============================================================================

section SU2TiltedArbitraryDirectionVariance

/-- Conjugation action `u ↦ g * u * g⁻¹` on `SU2`. -/
private def su2Conj (g u : SU2) : SU2 :=
  SU2.mul (SU2.mul g u) (SU2.inv g)

private lemma measurable_su2Conj (g : SU2) : Measurable (su2Conj g) :=
  (measurable_mul_right (SU2.inv g)).comp (measurable_mul_left g)

/-- Conjugation preserves `su2HaarOnSU2` directly from left- and right-invariance. -/
private lemma su2HaarOnSU2_conj_invariant (g : SU2) :
    Measure.map (su2Conj g) su2HaarOnSU2 = su2HaarOnSU2 := by
  have hcomp : su2Conj g = (fun u => SU2.mul u (SU2.inv g)) ∘ (SU2.mul g) := rfl
  rw [hcomp, ← Measure.map_map (measurable_mul_right (SU2.inv g)) (measurable_mul_left g),
      su2HaarOnSU2_mul_left_invariant g, su2HaarOnSU2_mul_right_invariant (SU2.inv g)]

/-- Integral invariance under `SU2` conjugation. -/
private lemma integral_su2Conj (g : SU2) {f : SU2 → ℝ} (hf : Measurable f) :
    ∫ u, f (su2Conj g u) ∂su2HaarOnSU2 = ∫ u, f u ∂su2HaarOnSU2 := by
  conv_rhs => rw [← su2HaarOnSU2_conj_invariant g]
  exact (integral_map (measurable_su2Conj g).aemeasurable hf.aestronglyMeasurable).symm

private def su2Qi : SU2 := ⟨0, 1, 0, 0, by norm_num⟩
private def su2Qj : SU2 := ⟨0, 0, 1, 0, by norm_num⟩
private def su2Qk : SU2 := ⟨0, 0, 0, 1, by norm_num⟩
private noncomputable def su2Qcyc : SU2 := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2, by norm_num⟩

private lemma su2Conj_qi (u : SU2) :
    su2Conj su2Qi u = ⟨u.a0, u.a1, -u.a2, -u.a3, by linarith [u.norm_sq, neg_sq u.a2, neg_sq u.a3]⟩ := by
  ext <;> simp [su2Conj, su2Qi, SU2.mul, SU2.inv]

private lemma su2Conj_qj (u : SU2) :
    su2Conj su2Qj u = ⟨u.a0, -u.a1, u.a2, -u.a3, by linarith [u.norm_sq, neg_sq u.a1, neg_sq u.a3]⟩ := by
  ext <;> simp [su2Conj, su2Qj, SU2.mul, SU2.inv]

private lemma su2Conj_qk (u : SU2) :
    su2Conj su2Qk u = ⟨u.a0, -u.a1, -u.a2, u.a3, by linarith [u.norm_sq, neg_sq u.a1, neg_sq u.a2]⟩ := by
  ext <;> simp [su2Conj, su2Qk, SU2.mul, SU2.inv]

private lemma su2Conj_qcyc (u : SU2) :
    su2Conj su2Qcyc u = ⟨u.a0, u.a2, u.a3, u.a1, by linarith [u.norm_sq]⟩ := by
  ext <;> simp [su2Conj, su2Qcyc, SU2.mul, SU2.inv] <;> ring

private lemma abs_a0_le_one (u : SU2) : |u.a0| ≤ 1 := SU2.abs_halfTr_le_one u

private lemma abs_a1_le_one (u : SU2) : |u.a1| ≤ 1 := by
  have h : u.a1 ^ 2 ≤ 1 := by nlinarith [u.norm_sq, sq_nonneg u.a0, sq_nonneg u.a2, sq_nonneg u.a3]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma abs_a2_le_one (u : SU2) : |u.a2| ≤ 1 := by
  have h : u.a2 ^ 2 ≤ 1 := by nlinarith [u.norm_sq, sq_nonneg u.a0, sq_nonneg u.a1, sq_nonneg u.a3]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma abs_a3_le_one (u : SU2) : |u.a3| ≤ 1 := by
  have h : u.a3 ^ 2 ≤ 1 := by nlinarith [u.norm_sq, sq_nonneg u.a0, sq_nonneg u.a1, sq_nonneg u.a2]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma exp_r_a0_le (r : ℝ) (u : SU2) : Real.exp (r * u.a0) ≤ Real.exp |r| := by
  apply Real.exp_le_exp.mpr
  have h1 : r * u.a0 ≤ |r * u.a0| := le_abs_self _
  rw [abs_mul] at h1
  have h2 : |r| * |u.a0| ≤ |r| * 1 := mul_le_mul_of_nonneg_left (abs_a0_le_one u) (abs_nonneg r)
  linarith

/-- Oddness helper under conjugation: if `f (su2Conj g u) = -f u`, its Haar integral vanishes. -/
private lemma integral_eq_zero_of_su2Conj_neg (g : SU2) {f : SU2 → ℝ}
    (hf : Measurable f) (hneg : ∀ u, f (su2Conj g u) = -f u) :
    ∫ u, f u ∂su2HaarOnSU2 = 0 := by
  have h := integral_su2Conj g hf
  simp_rw [hneg] at h
  rw [integral_neg] at h
  linarith

/-- Exact Weyl-integral evaluation of `∫ u, u.a0^k * exp(r * u.a0) ∂su2HaarOnSU2`. -/
lemma su2HaarOnSU2_integral_a0_pow_exp (r : ℝ) (k : ℕ) :
    ∫ u, u.a0 ^ k * Real.exp (r * u.a0) ∂su2HaarOnSU2 = (2 / Real.pi) * s3Moment r k := by
  have hf : Continuous (fun x : ℝ => x ^ k * Real.exp (r * x)) := by fun_prop
  have h := su2HaarOnSU2_integral_halfTr_eq_semicircle hf
  rw [show (fun u : SU2 => u.a0 ^ k * Real.exp (r * u.a0)) =
      fun u => (SU2.halfTr u) ^ k * Real.exp (r * SU2.halfTr u) from rfl, h]
  unfold s3Moment s3Weight
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

/-- Strict positivity of `∫ u, exp(r * u.a0) ∂su2HaarOnSU2` for every `r : ℝ`. -/
lemma su2HaarOnSU2_integral_exp_a0_pos (r : ℝ) :
    0 < ∫ u, Real.exp (r * u.a0) ∂su2HaarOnSU2 := by
  have h := su2HaarOnSU2_integral_a0_pow_exp r 0
  simp only [pow_zero, one_mul] at h
  rw [h]
  exact mul_pos (div_pos (by norm_num) Real.pi_pos) (s3Moment_zero_pos r)

/-- Exact isotropy of the three transverse second moments under `exp(r * u.a0)`:
    `∫ u, u.a1² * exp(r * u.a0) = ∫ u, u.a2² * exp(r * u.a0) = ∫ u, u.a3² * exp(r * u.a0)`
    `= (2 / π) * s3Moment r 0 * s3TransverseVar r`. -/
lemma su2HaarOnSU2_transverse_second_moments (r : ℝ) :
    (∫ u, u.a1 ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2 =
        (2 / Real.pi) * s3Moment r 0 * s3TransverseVar r) ∧
    (∫ u, u.a2 ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2 =
        (2 / Real.pi) * s3Moment r 0 * s3TransverseVar r) ∧
    (∫ u, u.a3 ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2 =
        (2 / Real.pi) * s3Moment r 0 * s3TransverseVar r) := by
  have hexp_meas : Measurable (fun u : SU2 => Real.exp (r * u.a0)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0)
  have h12 : ∫ u, u.a2 ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2 =
      ∫ u, u.a1 ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2 := by
    have h := integral_su2Conj su2Qcyc (f := fun u : SU2 => u.a1 ^ 2 * Real.exp (r * u.a0))
      ((SU2.measurable_a1.pow_const 2).mul hexp_meas)
    simpa only [su2Conj_qcyc] using h
  have h23 : ∫ u, u.a3 ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2 =
      ∫ u, u.a2 ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2 := by
    have h := integral_su2Conj su2Qcyc (f := fun u : SU2 => u.a2 ^ 2 * Real.exp (r * u.a0))
      ((SU2.measurable_a2.pow_const 2).mul hexp_meas)
    simpa only [su2Conj_qcyc] using h
  have hint_a : ∀ (coord : SU2 → ℝ), Measurable coord → (∀ u, |coord u| ≤ 1) →
      Integrable (fun u : SU2 => (coord u) ^ 2 * Real.exp (r * u.a0)) su2HaarOnSU2 := by
    intro coord hc hbd
    refine Integrable.of_bound ((hc.pow_const 2).mul hexp_meas).aestronglyMeasurable
      (Real.exp |r|) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    have hsq : (coord u) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hbd u) 2
      simpa [sq_abs] using this
    exact (mul_le_mul hsq (exp_r_a0_le r u) (Real.exp_pos _).le (by norm_num)).trans (by simp)
  have hi0 := hint_a SU2.a0 SU2.measurable_a0 abs_a0_le_one
  have hi1 := hint_a SU2.a1 SU2.measurable_a1 abs_a1_le_one
  have hi2 := hint_a SU2.a2 SU2.measurable_a2 abs_a2_le_one
  have hi3 := hint_a SU2.a3 SU2.measurable_a3 abs_a3_le_one
  have hiw : Integrable (fun u : SU2 => Real.exp (r * u.a0)) su2HaarOnSU2 :=
    Integrable.of_bound hexp_meas.aestronglyMeasurable (Real.exp |r|)
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact exp_r_a0_le r u)
  have hi12 : Integrable (fun u : SU2 => u.a1 ^ 2 * Real.exp (r * u.a0) + u.a2 ^ 2 * Real.exp (r * u.a0)) su2HaarOnSU2 :=
    hi1.add hi2
  have hsum :
      (∫ u, u.a1 ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2) +
      (∫ u, u.a2 ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2) +
      (∫ u, u.a3 ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2) =
      (∫ u, Real.exp (r * u.a0) ∂su2HaarOnSU2) -
      (∫ u, u.a0 ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2) := by
    rw [← integral_add hi1 hi2, ← integral_add hi12 hi3, ← integral_sub hiw hi0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    linear_combination u.norm_sq * Real.exp (r * u.a0)
  have hm0 : (∫ u, Real.exp (r * u.a0) ∂su2HaarOnSU2) = (2 / Real.pi) * s3Moment r 0 := by
    simpa using su2HaarOnSU2_integral_a0_pow_exp r 0
  have hm2 : (∫ u, u.a0 ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2) = (2 / Real.pi) * s3Moment r 2 :=
    su2HaarOnSU2_integral_a0_pow_exp r 2
  have hm0_ne : s3Moment r 0 ≠ 0 := (s3Moment_zero_pos r).ne'
  have hval : ∫ u, u.a1 ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2 =
      (2 / Real.pi) * s3Moment r 0 * s3TransverseVar r := by
    unfold s3TransverseVar
    rw [h23, h12, hm0, hm2] at hsum
    have h3 : (∫ u, u.a1 ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2) =
        ((2 / Real.pi) * s3Moment r 0 - (2 / Real.pi) * s3Moment r 2) / 3 := by linarith
    rw [h3]
    field_simp [hm0_ne, Real.pi_ne_zero]
  exact ⟨hval, by rw [h12, hval], by rw [h23, h12, hval]⟩

/-- Aligned-field exact variance decomposition and polynomial lower bound on `su2HaarOnSU2`:
    for EVERY `r : ℝ`, EVERY unit vector `S : Fin 4 → ℝ` (`∑ i, (S i)^2 = 1`), and EVERY `c : ℝ`:
    `1 / (18 + 5 * r ^ 2) ≤ (∫ u, (inner4 u S - c)^2 * exp(r * u.a0) ∂su2HaarOnSU2) / (∫ u, exp(r * u.a0) ∂su2HaarOnSU2)`. -/
lemma su2_tilted_aligned_var_ge (r : ℝ) (S : Fin 4 → ℝ) (hS : ∑ i : Fin 4, (S i) ^ 2 = 1) (c : ℝ) :
    1 / (18 + 5 * r ^ 2) ≤
      (∫ u, (SU2.inner4 u S - c) ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2) /
        (∫ u, Real.exp (r * u.a0) ∂su2HaarOnSU2) := by
  have hexp_meas : Measurable (fun u : SU2 => Real.exp (r * u.a0)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0)
  have hint_bd : ∀ (f : SU2 → ℝ) (M : ℝ), Measurable f → (∀ u, |f u| ≤ M) →
      Integrable (fun u : SU2 => f u * Real.exp (r * u.a0)) su2HaarOnSU2 := by
    intro f M hf hM
    refine Integrable.of_bound (hf.mul hexp_meas).aestronglyMeasurable
      (M * Real.exp |r|) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hM u) (exp_r_a0_le r u) (Real.exp_pos _).le (le_trans (abs_nonneg _) (hM u))
  -- Vanishing of all odd / off-diagonal moments via conjugation by `su2Qi, su2Qj, su2Qk`.
  have h1_0 : ∫ u, u.a1 * Real.exp (r * u.a0) ∂su2HaarOnSU2 = 0 :=
    integral_eq_zero_of_su2Conj_neg su2Qj (SU2.measurable_a1.mul hexp_meas)
      (fun u => by simp [su2Conj_qj])
  have h2_0 : ∫ u, u.a2 * Real.exp (r * u.a0) ∂su2HaarOnSU2 = 0 :=
    integral_eq_zero_of_su2Conj_neg su2Qk (SU2.measurable_a2.mul hexp_meas)
      (fun u => by simp [su2Conj_qk])
  have h3_0 : ∫ u, u.a3 * Real.exp (r * u.a0) ∂su2HaarOnSU2 = 0 :=
    integral_eq_zero_of_su2Conj_neg su2Qi (SU2.measurable_a3.mul hexp_meas)
      (fun u => by simp [su2Conj_qi])
  have h01_0 : ∫ u, (u.a0 * u.a1) * Real.exp (r * u.a0) ∂su2HaarOnSU2 = 0 :=
    integral_eq_zero_of_su2Conj_neg su2Qj ((SU2.measurable_a0.mul SU2.measurable_a1).mul hexp_meas)
      (fun u => by simp [su2Conj_qj])
  have h02_0 : ∫ u, (u.a0 * u.a2) * Real.exp (r * u.a0) ∂su2HaarOnSU2 = 0 :=
    integral_eq_zero_of_su2Conj_neg su2Qk ((SU2.measurable_a0.mul SU2.measurable_a2).mul hexp_meas)
      (fun u => by simp [su2Conj_qk])
  have h03_0 : ∫ u, (u.a0 * u.a3) * Real.exp (r * u.a0) ∂su2HaarOnSU2 = 0 :=
    integral_eq_zero_of_su2Conj_neg su2Qi ((SU2.measurable_a0.mul SU2.measurable_a3).mul hexp_meas)
      (fun u => by simp [su2Conj_qi])
  have h12_0 : ∫ u, (u.a1 * u.a2) * Real.exp (r * u.a0) ∂su2HaarOnSU2 = 0 :=
    integral_eq_zero_of_su2Conj_neg su2Qi ((SU2.measurable_a1.mul SU2.measurable_a2).mul hexp_meas)
      (fun u => by simp [su2Conj_qi])
  have h13_0 : ∫ u, (u.a1 * u.a3) * Real.exp (r * u.a0) ∂su2HaarOnSU2 = 0 :=
    integral_eq_zero_of_su2Conj_neg su2Qi ((SU2.measurable_a1.mul SU2.measurable_a3).mul hexp_meas)
      (fun u => by simp [su2Conj_qi])
  have h23_0 : ∫ u, (u.a2 * u.a3) * Real.exp (r * u.a0) ∂su2HaarOnSU2 = 0 :=
    integral_eq_zero_of_su2Conj_neg su2Qj ((SU2.measurable_a2.mul SU2.measurable_a3).mul hexp_meas)
      (fun u => by simp [su2Conj_qj])
  -- Integrability of each expanded term.
  have hi_par : Integrable (fun u : SU2 => (S 0 * u.a0 - c) ^ 2 * Real.exp (r * u.a0)) su2HaarOnSU2 :=
    hint_bd _ ((|S 0| + |c|) ^ 2) (((measurable_const.mul SU2.measurable_a0).sub measurable_const).pow_const 2)
      (fun u => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 : |S 0 * u.a0 - c| ≤ |S 0| + |c| :=
          (abs_sub _ _).trans (by
            rw [abs_mul]
            have := mul_le_mul_of_nonneg_left (abs_a0_le_one u) (abs_nonneg (S 0))
            linarith)
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2)
  have hi_11 := (hint_bd (fun u => u.a1 ^ 2) 1 (SU2.measurable_a1.pow_const 2)
    (fun u => by rw [abs_of_nonneg (sq_nonneg _)]; simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_a1_le_one u) 2)).const_mul (S 1 ^ 2)
  have hi_22 := (hint_bd (fun u => u.a2 ^ 2) 1 (SU2.measurable_a2.pow_const 2)
    (fun u => by rw [abs_of_nonneg (sq_nonneg _)]; simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_a2_le_one u) 2)).const_mul (S 2 ^ 2)
  have hi_33 := (hint_bd (fun u => u.a3 ^ 2) 1 (SU2.measurable_a3.pow_const 2)
    (fun u => by rw [abs_of_nonneg (sq_nonneg _)]; simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_a3_le_one u) 2)).const_mul (S 3 ^ 2)
  have hi_1 := (hint_bd SU2.a1 1 SU2.measurable_a1 abs_a1_le_one).const_mul (-2 * c * S 1)
  have hi_2 := (hint_bd SU2.a2 1 SU2.measurable_a2 abs_a2_le_one).const_mul (-2 * c * S 2)
  have hi_3 := (hint_bd SU2.a3 1 SU2.measurable_a3 abs_a3_le_one).const_mul (-2 * c * S 3)
  have hi_01 := (hint_bd (fun u => u.a0 * u.a1) 1 (SU2.measurable_a0.mul SU2.measurable_a1)
    (fun u => by rw [abs_mul]; exact mul_le_one₀ (abs_a0_le_one u) (abs_nonneg _) (abs_a1_le_one u))).const_mul (2 * S 0 * S 1)
  have hi_02 := (hint_bd (fun u => u.a0 * u.a2) 1 (SU2.measurable_a0.mul SU2.measurable_a2)
    (fun u => by rw [abs_mul]; exact mul_le_one₀ (abs_a0_le_one u) (abs_nonneg _) (abs_a2_le_one u))).const_mul (2 * S 0 * S 2)
  have hi_03 := (hint_bd (fun u => u.a0 * u.a3) 1 (SU2.measurable_a0.mul SU2.measurable_a3)
    (fun u => by rw [abs_mul]; exact mul_le_one₀ (abs_a0_le_one u) (abs_nonneg _) (abs_a3_le_one u))).const_mul (2 * S 0 * S 3)
  have hi_12 := (hint_bd (fun u => u.a1 * u.a2) 1 (SU2.measurable_a1.mul SU2.measurable_a2)
    (fun u => by rw [abs_mul]; exact mul_le_one₀ (abs_a1_le_one u) (abs_nonneg _) (abs_a2_le_one u))).const_mul (2 * S 1 * S 2)
  have hi_13 := (hint_bd (fun u => u.a1 * u.a3) 1 (SU2.measurable_a1.mul SU2.measurable_a3)
    (fun u => by rw [abs_mul]; exact mul_le_one₀ (abs_a1_le_one u) (abs_nonneg _) (abs_a3_le_one u))).const_mul (2 * S 1 * S 3)
  have hi_23 := (hint_bd (fun u => u.a2 * u.a3) 1 (SU2.measurable_a2.mul SU2.measurable_a3)
    (fun u => by rw [abs_mul]; exact mul_le_one₀ (abs_a2_le_one u) (abs_nonneg _) (abs_a3_le_one u))).const_mul (2 * S 2 * S 3)
  -- Exact decomposition of the numerator integral.
  have hnum_eq :
      ∫ u, (SU2.inner4 u S - c) ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2 =
        (∫ u, (S 0 * u.a0 - c) ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2) +
        S 1 ^ 2 * (∫ u, u.a1 ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2) +
        S 2 ^ 2 * (∫ u, u.a2 ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2) +
        S 3 ^ 2 * (∫ u, u.a3 ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2) := by
    have hsplit : ∀ {f g : SU2 → ℝ}, Integrable f su2HaarOnSU2 → Integrable g su2HaarOnSU2 →
        ∫ u, (f u + g u) ∂su2HaarOnSU2 = (∫ u, f u ∂su2HaarOnSU2) + ∫ u, g u ∂su2HaarOnSU2 :=
      fun hf hg => integral_add hf hg
    have hexp_pt :
        (fun u : SU2 => (SU2.inner4 u S - c) ^ 2 * Real.exp (r * u.a0)) =
          fun u =>
            ((((((((((((S 0 * u.a0 - c) ^ 2 * Real.exp (r * u.a0) +
              S 1 ^ 2 * (u.a1 ^ 2 * Real.exp (r * u.a0))) +
              S 2 ^ 2 * (u.a2 ^ 2 * Real.exp (r * u.a0))) +
              S 3 ^ 2 * (u.a3 ^ 2 * Real.exp (r * u.a0))) +
              (-2 * c * S 1) * (u.a1 * Real.exp (r * u.a0))) +
              (-2 * c * S 2) * (u.a2 * Real.exp (r * u.a0))) +
              (-2 * c * S 3) * (u.a3 * Real.exp (r * u.a0))) +
              (2 * S 0 * S 1) * ((u.a0 * u.a1) * Real.exp (r * u.a0))) +
              (2 * S 0 * S 2) * ((u.a0 * u.a2) * Real.exp (r * u.a0))) +
              (2 * S 0 * S 3) * ((u.a0 * u.a3) * Real.exp (r * u.a0))) +
              (2 * S 1 * S 2) * ((u.a1 * u.a2) * Real.exp (r * u.a0))) +
              (2 * S 1 * S 3) * ((u.a1 * u.a3) * Real.exp (r * u.a0))) +
              (2 * S 2 * S 3) * ((u.a2 * u.a3) * Real.exp (r * u.a0)) := by
      funext u; unfold SU2.inner4; ring
    have hadd_i : ∀ {f g : SU2 → ℝ}, Integrable f su2HaarOnSU2 → Integrable g su2HaarOnSU2 →
        Integrable (fun u => f u + g u) su2HaarOnSU2 := fun hf hg => hf.add hg
    have h_i1 := hadd_i hi_par hi_11
    have h_i2 := hadd_i h_i1 hi_22
    have h_i3 := hadd_i h_i2 hi_33
    have h_i4 := hadd_i h_i3 hi_1
    have h_i5 := hadd_i h_i4 hi_2
    have h_i6 := hadd_i h_i5 hi_3
    have h_i7 := hadd_i h_i6 hi_01
    have h_i8 := hadd_i h_i7 hi_02
    have h_i9 := hadd_i h_i8 hi_03
    have h_i10 := hadd_i h_i9 hi_12
    have h_i11 := hadd_i h_i10 hi_13
    rw [hexp_pt,
        hsplit h_i11 hi_23, hsplit h_i10 hi_13, hsplit h_i9 hi_12, hsplit h_i8 hi_03,
        hsplit h_i7 hi_02, hsplit h_i6 hi_01, hsplit h_i5 hi_3, hsplit h_i4 hi_2,
        hsplit h_i3 hi_1, hsplit h_i2 hi_33, hsplit h_i1 hi_22, hsplit hi_par hi_11,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_const_mul,
        h1_0, h2_0, h3_0, h01_0, h02_0, h03_0, h12_0, h13_0, h23_0]
    ring
  -- Evaluate the parallel term via `su2HaarOnSU2_integral_a0_pow_exp`.
  have hpar_eval :
      ∫ u, (S 0 * u.a0 - c) ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2 =
        (2 / Real.pi) * s3Moment r 0 * (S 0 ^ 2 * s3HalfTrVar r + (S 0 * u1 r - c) ^ 2) := by
    have ha2 := (hint_bd (fun u => u.a0 ^ 2) 1 (SU2.measurable_a0.pow_const 2)
      (fun u => by rw [abs_of_nonneg (sq_nonneg _)]; simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_a0_le_one u) 2)).const_mul (S 0 ^ 2)
    have ha1 := (hint_bd SU2.a0 1 SU2.measurable_a0 abs_a0_le_one).const_mul (2 * S 0 * c)
    have ha0 := (hint_bd (fun _ => (1 : ℝ)) 1 measurable_const (fun _ => by norm_num)).const_mul (c ^ 2)
    have ha21 : Integrable (fun u : SU2 =>
        S 0 ^ 2 * (u.a0 ^ 2 * Real.exp (r * u.a0)) - 2 * S 0 * c * (u.a0 * Real.exp (r * u.a0))) su2HaarOnSU2 :=
      ha2.sub ha1
    have hpt2 :
        (fun u : SU2 => (S 0 * u.a0 - c) ^ 2 * Real.exp (r * u.a0)) =
          fun u =>
            (S 0 ^ 2 * (u.a0 ^ 2 * Real.exp (r * u.a0)) -
              (2 * S 0 * c) * (u.a0 * Real.exp (r * u.a0))) +
              c ^ 2 * ((1 : ℝ) * Real.exp (r * u.a0)) := by
      funext u; ring
    rw [hpt2, integral_add ha21 ha0, integral_sub ha2 ha1,
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hm0 := su2HaarOnSU2_integral_a0_pow_exp r 0
    have hm1 := su2HaarOnSU2_integral_a0_pow_exp r 1
    have hm2 := su2HaarOnSU2_integral_a0_pow_exp r 2
    simp only [pow_zero, pow_one] at hm0 hm1
    rw [hm0, hm1, hm2]
    unfold s3HalfTrVar u1
    have hm0_ne : s3Moment r 0 ≠ 0 := (s3Moment_zero_pos r).ne'
    field_simp [hm0_ne]
    ring
  -- Combine parallel + transverse terms and apply Theorem 3.
  rcases su2HaarOnSU2_transverse_second_moments r with ⟨ht1, ht2, ht3⟩
  have hden_eq : ∫ u, Real.exp (r * u.a0) ∂su2HaarOnSU2 = (2 / Real.pi) * s3Moment r 0 := by
    simpa using su2HaarOnSU2_integral_a0_pow_exp r 0
  have hden_pos : 0 < (2 / Real.pi) * s3Moment r 0 :=
    mul_pos (div_pos (by norm_num) Real.pi_pos) (s3Moment_zero_pos r)
  rw [hnum_eq, hpar_eval, ht1, ht2, ht3, hden_eq]
  have hratio :
      ((2 / Real.pi) * s3Moment r 0 * (S 0 ^ 2 * s3HalfTrVar r + (S 0 * u1 r - c) ^ 2) +
        S 1 ^ 2 * ((2 / Real.pi) * s3Moment r 0 * s3TransverseVar r) +
        S 2 ^ 2 * ((2 / Real.pi) * s3Moment r 0 * s3TransverseVar r) +
        S 3 ^ 2 * ((2 / Real.pi) * s3Moment r 0 * s3TransverseVar r)) /
        ((2 / Real.pi) * s3Moment r 0) =
      S 0 ^ 2 * s3HalfTrVar r + (S 0 * u1 r - c) ^ 2 +
        (S 1 ^ 2 + S 2 ^ 2 + S 3 ^ 2) * s3TransverseVar r := by
    have hm0_ne : s3Moment r 0 ≠ 0 := (s3Moment_zero_pos r).ne'
    field_simp [hden_pos.ne', hm0_ne, Real.pi_ne_zero]
    ring
  rw [hratio]
  rcases s3_parallel_and_transverse_var_poly_lower_bound_all r with ⟨hb_par, hb_tr⟩
  have hS4 : S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 + S 3 ^ 2 = 1 := by
    simpa [Fin.sum_univ_four] using hS
  have h1 : S 0 ^ 2 * (1 / (18 + 5 * r ^ 2)) ≤ S 0 ^ 2 * s3HalfTrVar r :=
    mul_le_mul_of_nonneg_left hb_par (sq_nonneg _)
  have h2 : (S 1 ^ 2 + S 2 ^ 2 + S 3 ^ 2) * (1 / (18 + 5 * r ^ 2)) ≤
      (S 1 ^ 2 + S 2 ^ 2 + S 3 ^ 2) * s3TransverseVar r :=
    mul_le_mul_of_nonneg_left hb_tr (by positivity)
  have hsum :
      S 0 ^ 2 * (1 / (18 + 5 * r ^ 2)) + (S 1 ^ 2 + S 2 ^ 2 + S 3 ^ 2) * (1 / (18 + 5 * r ^ 2)) =
        1 / (18 + 5 * r ^ 2) := by
    linear_combination hS4 * (1 / (18 + 5 * r ^ 2))
  linarith [h1, h2, hsum, sq_nonneg (S 0 * u1 r - c)]

/-- **Theorem 4 (`su2_tilted_any_direction_var_ge`):**
    For EVERY staple vector `H : Fin 4 → ℝ`, EVERY unit vector `S : Fin 4 → ℝ`
    (`∑ i : Fin 4, (S i) ^ 2 = 1`), and EVERY real constant `c : ℝ`:
    `1 / (18 + 5 * (∑ i : Fin 4, (H i) ^ 2)) ≤`
      `(∫ u, (SU2.inner4 u S - c) ^ 2 * Real.exp (SU2.inner4 u H) ∂su2HaarOnSU2) /`
        `(∫ u, Real.exp (SU2.inner4 u H) ∂su2HaarOnSU2)`. -/
theorem su2_tilted_any_direction_var_ge (H S : Fin 4 → ℝ)
    (hS : ∑ i : Fin 4, (S i) ^ 2 = 1) (c : ℝ) :
    1 / (18 + 5 * (∑ i : Fin 4, (H i) ^ 2)) ≤
      (∫ u, (SU2.inner4 u S - c) ^ 2 * Real.exp (SU2.inner4 u H) ∂su2HaarOnSU2) /
        (∫ u, Real.exp (SU2.inner4 u H) ∂su2HaarOnSU2) := by
  have hS4 : S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 + S 3 ^ 2 = 1 := by
    simpa [Fin.sum_univ_four] using hS
  let s_su2 : SU2 := ⟨S 0, S 1, S 2, S 3, hS4⟩
  have hH_nn : 0 ≤ ∑ i : Fin 4, (H i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases eq_or_lt_of_le hH_nn with hH0 | hHpos
  · -- Zero field `H = 0`: reduces directly to the untitled Haar variance `1/4 + c^2 ≥ 1/18`.
    have hH4 : H 0 ^ 2 + H 1 ^ 2 + H 2 ^ 2 + H 3 ^ 2 = 0 := by
      simpa [Fin.sum_univ_four] using hH0.symm
    have hHi0 : H 0 = 0 ∧ H 1 = 0 ∧ H 2 = 0 ∧ H 3 = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        nlinarith [sq_nonneg (H 0), sq_nonneg (H 1), sq_nonneg (H 2), sq_nonneg (H 3)]
    have hinnerH : ∀ u : SU2, SU2.inner4 u H = 0 := fun u => by
      unfold SU2.inner4; rw [hHi0.1, hHi0.2.1, hHi0.2.2.1, hHi0.2.2.2]; ring
    simp_rw [hinnerH, Real.exp_zero, mul_one]
    have hden : ∫ _ : SU2, (1 : ℝ) ∂su2HaarOnSU2 = 1 := by simp
    rw [hden, div_one, ← hH0]
    have hinnerS : ∀ u : SU2, SU2.inner4 u S = SU2.halfTr (SU2.mul u (SU2.inv s_su2)) := fun u => by
      simp [SU2.inner4, SU2.halfTr, SU2.mul, SU2.inv, s_su2]
    simp_rw [hinnerS]
    have hright :
        ∫ u, (SU2.halfTr (SU2.mul u (SU2.inv s_su2)) - c) ^ 2 ∂su2HaarOnSU2 =
          ∫ u, (SU2.halfTr u - c) ^ 2 ∂su2HaarOnSU2 := by
      have hg_meas : Measurable (fun u : SU2 => (SU2.halfTr u - c) ^ 2) :=
        (SU2.measurable_halfTr.sub measurable_const).pow_const 2
      conv_rhs => rw [← su2HaarOnSU2_mul_right_invariant (SU2.inv s_su2)]
      exact (integral_map (measurable_mul_right (SU2.inv s_su2)).aemeasurable
        hg_meas.aestronglyMeasurable).symm
    rw [hright, su2HaarOnSU2_halfTr_centered_sq_eq c]
    nlinarith [sq_nonneg c]
  · -- Nonzero field `H ≠ 0`: rotate `u ↦ u * h` via `su2HaarOnSU2_mul_right_invariant h`.
    set r : ℝ := vec4Norm H
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hHpos
    have hr_sq : r ^ 2 = ∑ i : Fin 4, (H i) ^ 2 := Real.sq_sqrt hHpos.le
    have hH_norm : (H 0 / r) ^ 2 + (H 1 / r) ^ 2 + (H 2 / r) ^ 2 + (H 3 / r) ^ 2 = 1 := by
      have hH4 : H 0 ^ 2 + H 1 ^ 2 + H 2 ^ 2 + H 3 ^ 2 = r ^ 2 := by
        rw [hr_sq]; simp [Fin.sum_univ_four]
      field_simp [hr_pos.ne']
      linarith
    let h_su2 : SU2 := ⟨H 0 / r, H 1 / r, H 2 / r, H 3 / r, hH_norm⟩
    let S' : Fin 4 → ℝ := SU2.toVec4 (SU2.mul s_su2 (SU2.inv h_su2))
    have hS' : ∑ i : Fin 4, (S' i) ^ 2 = 1 := by
      simp only [Fin.sum_univ_four, S', SU2.toVec4, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three]
      exact (SU2.mul s_su2 (SU2.inv h_su2)).norm_sq
    have hrotH : ∀ u : SU2, SU2.inner4 (SU2.mul u h_su2) H = r * u.a0 := fun u => by
      have h1 : (SU2.mul u h_su2).a0 * (H 0 / r) + (SU2.mul u h_su2).a1 * (H 1 / r) +
          (SU2.mul u h_su2).a2 * (H 2 / r) + (SU2.mul u h_su2).a3 * (H 3 / r) = u.a0 := by
        have := SU2.halfTr_mul_inv (SU2.mul u h_su2) h_su2
        rw [SU2.mul_assoc, SU2.mul_inv_cancel, SU2.mul_one] at this
        exact this.symm
      unfold SU2.inner4
      have hrne : r ≠ 0 := hr_pos.ne'
      have hmul := congrArg (fun x => r * x) h1
      have hrew :
          r * ((SU2.mul u h_su2).a0 * (H 0 / r) + (SU2.mul u h_su2).a1 * (H 1 / r) +
               (SU2.mul u h_su2).a2 * (H 2 / r) + (SU2.mul u h_su2).a3 * (H 3 / r)) =
            (SU2.mul u h_su2).a0 * H 0 + (SU2.mul u h_su2).a1 * H 1 +
            (SU2.mul u h_su2).a2 * H 2 + (SU2.mul u h_su2).a3 * H 3 := by
        field_simp [hrne]
      linarith
    have hrotS : ∀ u : SU2, SU2.inner4 (SU2.mul u h_su2) S = SU2.inner4 u S' := fun u => by
      have h1 : SU2.inner4 (SU2.mul u h_su2) S =
          SU2.halfTr (SU2.mul (SU2.mul u h_su2) (SU2.inv s_su2)) := by
        simp [SU2.inner4, SU2.halfTr, SU2.mul, SU2.inv, s_su2]
      have h2 : SU2.inner4 u S' =
          SU2.halfTr (SU2.mul u (SU2.inv (SU2.mul s_su2 (SU2.inv h_su2)))) := by
        simp [SU2.inner4, S', SU2.toVec4, SU2.halfTr, SU2.mul, SU2.inv]; ring
      rw [h1, h2, SU2.inv_mul_rev, SU2.inv_inv, SU2.mul_assoc]
    have hmeas_inner : ∀ v : Fin 4 → ℝ, Measurable (fun u : SU2 => SU2.inner4 u v) := fun v => by
      unfold SU2.inner4
      exact (((SU2.measurable_a0.mul measurable_const).add (SU2.measurable_a1.mul measurable_const)).add
        (SU2.measurable_a2.mul measurable_const)).add (SU2.measurable_a3.mul measurable_const)
    have hnum_rot :
        ∫ u, (SU2.inner4 u S - c) ^ 2 * Real.exp (SU2.inner4 u H) ∂su2HaarOnSU2 =
          ∫ u, (SU2.inner4 u S' - c) ^ 2 * Real.exp (r * u.a0) ∂su2HaarOnSU2 := by
      have hf : Measurable (fun u : SU2 => (SU2.inner4 u S - c) ^ 2 * Real.exp (SU2.inner4 u H)) :=
        (((hmeas_inner S).sub measurable_const).pow_const 2).mul
          (Real.continuous_exp.measurable.comp (hmeas_inner H))
      conv_lhs => rw [← su2HaarOnSU2_mul_right_invariant h_su2]
      rw [integral_map (measurable_mul_right h_su2).aemeasurable hf.aestronglyMeasurable]
      simp_rw [hrotS, hrotH]
    have hden_rot :
        ∫ u, Real.exp (SU2.inner4 u H) ∂su2HaarOnSU2 =
          ∫ u, Real.exp (r * u.a0) ∂su2HaarOnSU2 := by
      have hf : Measurable (fun u : SU2 => Real.exp (SU2.inner4 u H)) :=
        Real.continuous_exp.measurable.comp (hmeas_inner H)
      conv_lhs => rw [← su2HaarOnSU2_mul_right_invariant h_su2]
      rw [integral_map (measurable_mul_right h_su2).aemeasurable hf.aestronglyMeasurable]
      simp_rw [hrotH]
    rw [hnum_rot, hden_rot, ← hr_sq]
    exact su2_tilted_aligned_var_ge r S' hS' c

end SU2TiltedArbitraryDirectionVariance

-- ============================================================================
-- Section 3: Polynomial-in-`1/β`, Volume-Uniform Lower Bound on the Physical
--            4D Product-Haar Wilson Measure & Continuum Glueball Non-Collapse
-- ============================================================================

section Wilson4DPolynomialLowerBound

variable {V L : Type*} {src dst : L → V}

/-- Measurable equivalence splitting `L → SU2` into the single link `l0` and remaining links. -/
private def piSplitLink [DecidableEq L] (l0 : L) :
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
    · funext l; simp [l.2]
  measurable_toFun :=
    (measurable_pi_apply l0).prodMk
      (measurable_pi_lambda _ fun l => measurable_pi_apply l.1)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun l => ?_
    change Measurable (fun p : SU2 × ({l : L // l ≠ l0} → SU2) =>
      if h : l = l0 then p.1 else p.2 ⟨l, h⟩)
    by_cases h : l = l0
    · simp only [h, ↓reduceDIte]; exact measurable_fst
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨l, h⟩ : {l : L // l ≠ l0})).comp measurable_snd

private lemma map_piSplitLink_symm [Fintype L] [DecidableEq L]
    (l0 : L) (μH : Measure SU2) [IsProbabilityMeasure μH] :
    Measure.map (piSplitLink l0).symm
      (μH.prod (Measure.pi (fun _ : {l : L // l ≠ l0} => μH))) =
      prodHaar L μH := by
  unfold prodHaar
  symm
  refine Measure.pi_eq fun t ht => ?_
  rw [Measure.map_apply (piSplitLink l0).symm.measurable (MeasurableSet.univ_pi ht)]
  have hpre :
      (piSplitLink l0).symm ⁻¹' Set.univ.pi t =
        t l0 ×ˢ Set.univ.pi (fun l : {l : L // l ≠ l0} => t l.1) := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      piSplitLink]
    constructor
    · intro h
      refine ⟨by simpa using h l0, fun l => ?_⟩
      simpa [l.2] using h l.1
    · rintro ⟨h0, hv⟩ l
      by_cases h : l = l0
      · subst h; simpa using h0
      · simpa [h] using hv ⟨l, h⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun l : L => μH (t l)) (Finset.mem_univ l0)]
  congr 1
  refine Finset.prod_bij (fun (l : {l : L // l ≠ l0}) _ => l.1) ?_ ?_ ?_ ?_
  · intro l _; exact Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ l.1⟩
  · intro a _ b _ hab; exact Subtype.ext hab
  · intro l hl
    rcases Finset.mem_erase.mp hl with ⟨hne, _⟩
    exact ⟨⟨l, hne⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

private lemma piSplitLink_symm_eq_update [DecidableEq L]
    (l0 : L) (u : SU2) (v : {l : L // l ≠ l0} → SU2) :
    (piSplitLink l0).symm (u, v) = Function.update ((piSplitLink l0).symm (SU2.one, v)) l0 u := by
  funext l
  by_cases h : l = l0
  · subst h; simp [piSplitLink]
  · simp [piSplitLink, h]

/-- Every single-plaquette staple vector for a plaquette containing `l0` once is a unit vector. -/
lemma plaqStapleVec_sum_sq_eq_one [DecidableEq L]
    (l0 : L) (U : L → SU2) (p : Plaq src dst) (honce : PlaqContainsOnce l0 p) :
    ∑ i : Fin 4, (plaqStapleVec l0 U p i) ^ 2 = 1 := by
  have htoVec4 : ∀ q : SU2, ∑ i : Fin 4, (SU2.toVec4 q i) ^ 2 = 1 := fun q => by
    simp only [Fin.sum_univ_four, SU2.toVec4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    exact q.norm_sq
  unfold plaqStapleVec
  rcases honce with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · simp only [h1, ↓reduceIte]; cases p.e1.dir <;> simpa using htoVec4 _
  · simp only [h1, h2, ↓reduceIte]; cases p.e2.dir <;> simpa using htoVec4 _
  · simp only [h1, h2, h3, ↓reduceIte]; cases p.e3.dir <;> simpa using htoVec4 _
  · simp only [h1, h2, h3, h4, ↓reduceIte]; cases p.e4.dir <;> simpa using htoVec4 _

/-- Elementary finite-sum Cauchy–Schwarz: `(∑ x ∈ s, f x)² ≤ s.card * ∑ x ∈ s, (f x)²`. -/
private lemma sq_sum_le_card_mul_sum_sq' {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
      intro x _
      have hpt : ∀ y, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * f x * f y + (f y) ^ 2 := fun y => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ s, 2 * f x = 2 * ∑ x ∈ s, f x := (Finset.mul_sum _ _ _).symm
    rw [h2]
    ring
  linarith

/-- Exact Cauchy–Schwarz bound on the squared Euclidean norm of the scaled staple sum:
    `∑ i : Fin 4, (β * stapleSum l0 P_inc U i)² ≤ β² * (P_inc.card)²`. -/
lemma stapleSum_scaled_norm_sq_le [DecidableEq L]
    (β : ℝ) (l0 : L) (P_inc : Finset (Plaq src dst)) (U : L → SU2)
    (hinc : ∀ q ∈ P_inc, PlaqContainsOnce l0 q) :
    ∑ i : Fin 4, (β * stapleSum l0 P_inc U i) ^ 2 ≤ β ^ 2 * (P_inc.card : ℝ) ^ 2 := by
  have h1 :
      ∑ i : Fin 4, (β * stapleSum l0 P_inc U i) ^ 2 =
        β ^ 2 * ∑ i : Fin 4, (∑ q ∈ P_inc, plaqStapleVec l0 U q i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold stapleSum; ring
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
  calc
    ∑ i : Fin 4, (∑ q ∈ P_inc, plaqStapleVec l0 U q i) ^ 2
        ≤ ∑ i : Fin 4, (P_inc.card : ℝ) * ∑ q ∈ P_inc, (plaqStapleVec l0 U q i) ^ 2 :=
          Finset.sum_le_sum fun i _ => sq_sum_le_card_mul_sum_sq' P_inc (fun q => plaqStapleVec l0 U q i)
    _ = (P_inc.card : ℝ) * ∑ i : Fin 4, ∑ q ∈ P_inc, (plaqStapleVec l0 U q i) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
    _ = (P_inc.card : ℝ) * ∑ q ∈ P_inc, ∑ i : Fin 4, (plaqStapleVec l0 U q i) ^ 2 := by
          rw [Finset.sum_comm]
    _ = (P_inc.card : ℝ) * ∑ q ∈ P_inc, (1 : ℝ) := by
          congr 1
          exact Finset.sum_congr rfl fun q hq => plaqStapleVec_sum_sq_eq_one l0 U q (hinc q hq)
    _ = (P_inc.card : ℝ) ^ 2 := by simp [sq]

/-- **General Local-Degree Polynomial-in-`1/β`, Volume-Uniform Lower Bound on the
    Physical Product-Haar `SU(2)` Wilson Connected Plaquette Variance:**
    For EVERY finite lattice `lat`, EVERY plaquette set `P`, EVERY real coupling `β : ℝ`,
    and EVERY simple plaquette `p` containing link `l0` once (with all incident plaquettes
    in `incidentPlaqs l0 P` also containing `l0` once):
    `1 / (18 + 5 * ((incidentPlaqs l0 P).card : ℝ) ^ 2 * β ^ 2) ≤ wilsonPlaqCov lat β P p p`. -/
theorem wilsonPlaqCov_polynomial_uniform_lower_bound (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst)) (p : Plaq lat.src lat.dst)
    (l0 : lat.L) (honce : PlaqContainsOnce l0 p)
    (hinc_once : letI := lat.decEqL; ∀ q ∈ incidentPlaqs l0 P, PlaqContainsOnce l0 q) :
    letI := lat.decEqL
    1 / (18 + 5 * ((incidentPlaqs l0 P).card : ℝ) ^ 2 * β ^ 2) ≤
      wilsonPlaqCov lat β P p p := by
  letI := lat.fintypeL
  letI := lat.decEqL
  classical
  set μ := prodHaar lat.L su2HaarOnSU2
  set P_inc := incidentPlaqs l0 P
  set P_rest := disjointPlaqs l0 P
  set m := wilsonExpect μ β P (fun U => SU2.halfTr (plaqHolonomy U p))
  set c_lo : ℝ := 1 / (18 + 5 * (P_inc.card : ℝ) ^ 2 * β ^ 2)
  have hc_pos : 0 < c_lo := by positivity
  have hZpos : 0 < wilsonZ μ β P := wilsonZ_pos μ β P
  have hdisj : Disjoint P_inc P_rest := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    exact (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hq2).2
  have hunion : P_inc ∪ P_rest = P := by
    ext q
    simp only [P_inc, P_rest, incidentPlaqs,
      SU2WilsonUniformVarianceAndSpectralWeight.disjointPlaqs, Finset.mem_union, Finset.mem_filter]
    tauto
  have hrest : ∀ q ∈ P_rest, PlaqDisjointLink l0 q := fun q hq => (Finset.mem_filter.mp hq).2
  let e := piSplitLink (L := lat.L) l0
  let μ_rest : Measure ({l : lat.L // l ≠ l0} → SU2) :=
    Measure.pi (fun _ : {l : lat.L // l ≠ l0} => su2HaarOnSU2)
  let F : (lat.L → SU2) → ℝ :=
    fun U => (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 * wilsonWeight β P U
  have hF_meas : Measurable F :=
    (((SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)).sub measurable_const).pow_const 2).mul
      (measurable_wilsonWeight β P)
  have hInt_F_prod : Integrable (fun uv : SU2 × ({l : lat.L // l ≠ l0} → SU2) => F (e.symm uv))
      (su2HaarOnSU2.prod μ_rest) := by
    refine Integrable.of_bound (hF_meas.comp e.symm.measurable).aestronglyMeasurable
      ((1 + |m|) ^ 2 * Real.exp (|β| * (P.card : ℝ))) (Filter.Eventually.of_forall fun uv => ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (wilsonWeight_pos β P (e.symm uv))]
    have h1 : |SU2.halfTr (plaqHolonomy (e.symm uv) p) - m| ≤ 1 + |m| :=
      (abs_sub _ _).trans (by linarith [SU2.abs_halfTr_le_one (plaqHolonomy (e.symm uv) p)])
    have hsq : (SU2.halfTr (plaqHolonomy (e.symm uv) p) - m) ^ 2 ≤ (1 + |m|) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact mul_le_mul hsq (wilsonWeight_pos_and_bounded β P (e.symm uv)).2
      (wilsonWeight_pos β P (e.symm uv)).le (sq_nonneg _)
  have hInt_W_prod : Integrable
      (fun uv : SU2 × ({l : lat.L // l ≠ l0} → SU2) => wilsonWeight β P (e.symm uv))
      (su2HaarOnSU2.prod μ_rest) :=
    Integrable.of_bound ((measurable_wilsonWeight β P).comp e.symm.measurable).aestronglyMeasurable
      (Real.exp (|β| * (P.card : ℝ)))
      (Filter.Eventually.of_forall fun uv => by
        rw [Real.norm_eq_abs, abs_of_pos (wilsonWeight_pos β P (e.symm uv))]
        exact (wilsonWeight_pos_and_bounded β P (e.symm uv)).2)
  -- Pointwise conditional inequality for every background configuration `v`.
  have hcond : ∀ v : {l : lat.L // l ≠ l0} → SU2,
      c_lo * (∫ u, wilsonWeight β P (e.symm (u, v)) ∂su2HaarOnSU2) ≤
        ∫ u, F (e.symm (u, v)) ∂su2HaarOnSU2 := by
    intro v
    set U0 : lat.L → SU2 := e.symm (SU2.one, v)
    set H : Fin 4 → ℝ := fun i => β * stapleSum l0 P_inc U0 i
    set S : Fin 4 → ℝ := plaqStapleVec l0 U0 p
    set Wrest : ℝ := wilsonWeight β P_rest U0
    have hWrest_pos : 0 < Wrest := wilsonWeight_pos β P_rest U0
    have hS : ∑ i : Fin 4, (S i) ^ 2 = 1 := plaqStapleVec_sum_sq_eq_one l0 U0 p honce
    have hW_factor : ∀ u : SU2,
        wilsonWeight β P (e.symm (u, v)) = Real.exp (SU2.inner4 u H) * Wrest := by
      intro u
      have hupd : e.symm (u, v) = Function.update U0 l0 u := piSplitLink_symm_eq_update l0 u v
      rw [← hunion, wilsonWeight_staple_factorization β l0 P_inc P_rest (e.symm (u, v)) hdisj hinc_once]
      rw [hupd, stapleSum_update_eq l0 u P_inc U0 hinc_once]
      have hWrest_eq : wilsonWeight β P_rest (Function.update U0 l0 u) = Wrest := by
        dsimp only [Wrest]
        unfold wilsonWeight
        rw [wilsonAction_update_eq_of_disjoint l0 u P_rest U0 hrest]
      rw [hWrest_eq]
      congr 1
      have hlin : β * SU2.inner4 (Function.update U0 l0 u l0) (stapleSum l0 P_inc U0) =
          SU2.inner4 u H := by
        rw [Function.update_self]
        unfold SU2.inner4 H
        ring
      rw [hlin]
    have hF_factor : ∀ u : SU2,
        F (e.symm (u, v)) = ((SU2.inner4 u S - m) ^ 2 * Real.exp (SU2.inner4 u H)) * Wrest := by
      intro u
      dsimp only [F]
      rw [hW_factor u]
      have hupd : e.symm (u, v) = Function.update U0 l0 u := piSplitLink_symm_eq_update l0 u v
      have htr : SU2.halfTr (plaqHolonomy (e.symm (u, v)) p) = SU2.inner4 u S := by
        rw [halfTr_plaqHolonomy_eq_inner4 l0 (e.symm (u, v)) p honce, hupd,
            Function.update_self, plaqStapleVec_update_eq l0 u U0 p honce]
      rw [htr]
      ring
    simp_rw [hW_factor, hF_factor, integral_mul_const]
    have hH_le : ∑ i : Fin 4, (H i) ^ 2 ≤ β ^ 2 * (P_inc.card : ℝ) ^ 2 :=
      stapleSum_scaled_norm_sq_le β l0 P_inc U0 hinc_once
    have hc_le : c_lo ≤ 1 / (18 + 5 * (∑ i : Fin 4, (H i) ^ 2)) := by
      have hden1 : 0 < 18 + 5 * (∑ i : Fin 4, (H i) ^ 2) := by
        have hnn : 0 ≤ ∑ i : Fin 4, (H i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (H i)
        linarith
      have hden2 : 0 < 18 + 5 * (P_inc.card : ℝ) ^ 2 * β ^ 2 := by positivity
      dsimp only [c_lo]
      rw [div_le_div_iff₀ hden2 hden1]
      nlinarith
    have htilted := su2_tilted_any_direction_var_ge H S hS m
    have hZ_u_pos : 0 < ∫ u, Real.exp (SU2.inner4 u H) ∂su2HaarOnSU2 := by
      have hmeas_e : Measurable (fun u : SU2 => Real.exp (SU2.inner4 u H)) := by
        refine Real.continuous_exp.measurable.comp ?_
        unfold SU2.inner4
        exact (((SU2.measurable_a0.mul measurable_const).add (SU2.measurable_a1.mul measurable_const)).add
          (SU2.measurable_a2.mul measurable_const)).add (SU2.measurable_a3.mul measurable_const)
      have hB : ∀ u : SU2, |SU2.inner4 u H| ≤ |H 0| + |H 1| + |H 2| + |H 3| := fun u => by
        unfold SU2.inner4
        have h0 : |u.a0 * H 0| ≤ |H 0| := by rw [abs_mul]; nlinarith [abs_a0_le_one u, abs_nonneg (H 0)]
        have h1 : |u.a1 * H 1| ≤ |H 1| := by rw [abs_mul]; nlinarith [abs_a1_le_one u, abs_nonneg (H 1)]
        have h2 : |u.a2 * H 2| ≤ |H 2| := by rw [abs_mul]; nlinarith [abs_a2_le_one u, abs_nonneg (H 2)]
        have h3 : |u.a3 * H 3| ≤ |H 3| := by rw [abs_mul]; nlinarith [abs_a3_le_one u, abs_nonneg (H 3)]
        have t1 := abs_add_le (u.a0 * H 0 + u.a1 * H 1 + u.a2 * H 2) (u.a3 * H 3)
        have t2 := abs_add_le (u.a0 * H 0 + u.a1 * H 1) (u.a2 * H 2)
        have t3 := abs_add_le (u.a0 * H 0) (u.a1 * H 1)
        linarith
      set B : ℝ := |H 0| + |H 1| + |H 2| + |H 3|
      have hint_e : Integrable (fun u : SU2 => Real.exp (SU2.inner4 u H)) su2HaarOnSU2 :=
        Integrable.of_bound hmeas_e.aestronglyMeasurable (Real.exp B)
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB u)))
      have hlo : Real.exp (-B) ≤ ∫ u, Real.exp (SU2.inner4 u H) ∂su2HaarOnSU2 := by
        have hc : ∫ _ : SU2, Real.exp (-B) ∂su2HaarOnSU2 = Real.exp (-B) := by simp
        rw [← hc]
        refine integral_mono (integrable_const _) hint_e fun u => ?_
        apply Real.exp_le_exp.mpr
        linarith [(abs_le.mp (hB u)).1]
      exact lt_of_lt_of_le (Real.exp_pos (-B)) hlo
    have hmul_u :
        c_lo * (∫ u, Real.exp (SU2.inner4 u H) ∂su2HaarOnSU2) ≤
          ∫ u, (SU2.inner4 u S - m) ^ 2 * Real.exp (SU2.inner4 u H) ∂su2HaarOnSU2 :=
      (le_div_iff₀ hZ_u_pos).mp (hc_le.trans htilted)
    have hmul_W := mul_le_mul_of_nonneg_right hmul_u hWrest_pos.le
    linarith
  -- Integrate the conditional bound over the background links `v` via Fubini.
  have hNum_vs_Z :
      c_lo * wilsonZ μ β P ≤ ∫ U, F U ∂μ := by
    have hLHS :
        wilsonZ μ β P =
          ∫ v, (∫ u, wilsonWeight β P (e.symm (u, v)) ∂su2HaarOnSU2) ∂μ_rest := by
      unfold wilsonZ
      dsimp only [μ]
      rw [← map_piSplitLink_symm l0 su2HaarOnSU2,
          integral_map e.symm.measurable.aemeasurable (measurable_wilsonWeight β P).aestronglyMeasurable,
          integral_prod_symm _ hInt_W_prod]
    have hRHS :
        ∫ U, F U ∂μ =
          ∫ v, (∫ u, F (e.symm (u, v)) ∂su2HaarOnSU2) ∂μ_rest := by
      dsimp only [μ]
      rw [← map_piSplitLink_symm l0 su2HaarOnSU2,
          integral_map e.symm.measurable.aemeasurable hF_meas.aestronglyMeasurable,
          integral_prod_symm _ hInt_F_prod]
    rw [hLHS, hRHS, ← integral_const_mul]
    exact integral_mono (hInt_W_prod.integral_prod_right.const_mul c_lo)
      hInt_F_prod.integral_prod_right hcond
  -- Divide by `wilsonZ μ β P > 0`.
  rw [wilsonPlaqCov_self_eq_var]
  unfold wilsonExpect
  have hdiv := mul_le_mul_of_nonneg_left hNum_vs_Z (inv_pos.mpr hZpos).le
  have hcancel : (wilsonZ μ β P)⁻¹ * (c_lo * wilsonZ μ β P) = c_lo := by
    rw [mul_comm ((wilsonZ μ β P)⁻¹), mul_assoc, mul_inv_cancel₀ hZpos.ne', mul_one]
  rwa [hcancel] at hdiv

/-- **Theorem 5 (`wilsonPlaqCov_4d_polynomial_uniform_lower_bound`):**
    On ANY 4D hypercubic lattice (or any finite lattice where link `l0` touches at most
    `6` plaquettes in `P`, each traversing `l0` once), the physical product-Haar `SU(2)`
    Wilson connected plaquette variance satisfies the **polynomial,
    volume-uniform lower bound**
    `1 / (18 + 180 * β ^ 2) ≤ wilsonPlaqCov lat β P p p`
    for EVERY finite lattice volume and EVERY real coupling `β : ℝ`! -/
theorem wilsonPlaqCov_4d_polynomial_uniform_lower_bound (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst)) (p : Plaq lat.src lat.dst)
    (l0 : lat.L) (honce : PlaqContainsOnce l0 p)
    (hinc_once : letI := lat.decEqL; ∀ q ∈ incidentPlaqs l0 P, PlaqContainsOnce l0 q)
    (hdeg : letI := lat.decEqL; (incidentPlaqs l0 P).card ≤ 6) :
    1 / (18 + 180 * β ^ 2) ≤ wilsonPlaqCov lat β P p p := by
  letI := lat.decEqL
  have hcard : ((incidentPlaqs l0 P).card : ℝ) ≤ 6 := by exact_mod_cast hdeg
  have hden1 : 0 < 18 + 5 * ((incidentPlaqs l0 P).card : ℝ) ^ 2 * β ^ 2 := by positivity
  have hden2 : 0 < 18 + 180 * β ^ 2 := by positivity
  have hle :
      1 / (18 + 180 * β ^ 2) ≤ 1 / (18 + 5 * ((incidentPlaqs l0 P).card : ℝ) ^ 2 * β ^ 2) := by
    rw [div_le_div_iff₀ hden2 hden1]
    have hsq : ((incidentPlaqs l0 P).card : ℝ) ^ 2 ≤ 36 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (incidentPlaqs l0 P).card]
    nlinarith [sq_nonneg β]
  exact hle.trans (wilsonPlaqCov_polynomial_uniform_lower_bound lat β P p l0 honce hinc_once)

/-- **Theorem 6 (`renormalized_glueball_var_uniform_lower_bound_all_scales`):**
    For the `β`-renormalized glueball operator
    `G_p(U) = β * (SU2.halfTr (plaqHolonomy U p) - E[SU2.halfTr (plaqHolonomy U p)])`,
    for EVERY finite 4D lattice volume and EVERY coupling with `1 ≤ |β|`:
    `1 / 198 ≤ β ^ 2 * wilsonPlaqCov lat β P p p`. -/
theorem renormalized_glueball_var_uniform_lower_bound_all_scales (lat : FiniteLattice) (β : ℝ)
    (hβ : 1 ≤ |β|)
    (P : Finset (Plaq lat.src lat.dst)) (p : Plaq lat.src lat.dst)
    (l0 : lat.L) (honce : PlaqContainsOnce l0 p)
    (hinc_once : letI := lat.decEqL; ∀ q ∈ incidentPlaqs l0 P, PlaqContainsOnce l0 q)
    (hdeg : letI := lat.decEqL; (incidentPlaqs l0 P).card ≤ 6) :
    (1 / 198 : ℝ) ≤ β ^ 2 * wilsonPlaqCov lat β P p p := by
  have hbase := wilsonPlaqCov_4d_polynomial_uniform_lower_bound lat β P p l0 honce hinc_once hdeg
  have hβ2 : 1 ≤ β ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hβ 2
    simpa [sq_abs] using this
  have hden : 0 < 18 + 180 * β ^ 2 := by positivity
  have hstep : (1 / 198 : ℝ) ≤ β ^ 2 * (1 / (18 + 180 * β ^ 2)) := by
    rw [mul_one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 198) hden]
    linarith
  exact hstep.trans (mul_le_mul_of_nonneg_left hbase (sq_nonneg β))

/-- Along the 1-loop 4D `SU(2)` continuum coupling trajectory `su2Beta1Loop Λ a`,
    we have `1 ≤ su2Beta1Loop Λ a` for all `0 < a ≤ Λ⁻¹ * Real.exp (-(8 * su2B0)⁻¹)`. -/
lemma one_le_su2Beta1Loop {Λ a : ℝ} (hΛ : 0 < Λ) (ha : 0 < a)
    (ha_le : a ≤ Λ⁻¹ * Real.exp (-(8 * su2B0)⁻¹)) :
    1 ≤ su2Beta1Loop Λ a := by
  unfold su2Beta1Loop
  have hb0 : 0 < su2B0 := su2B0_pos
  have haΛ_pos : 0 < a * Λ := mul_pos ha hΛ
  have haΛ_le : a * Λ ≤ Real.exp (-(8 * su2B0)⁻¹) := by
    have h := mul_le_mul_of_nonneg_right ha_le hΛ.le
    calc
      a * Λ ≤ Λ⁻¹ * Real.exp (-(8 * su2B0)⁻¹) * Λ := h
      _ = (Λ⁻¹ * Λ) * Real.exp (-(8 * su2B0)⁻¹) := by ring
      _ = Real.exp (-(8 * su2B0)⁻¹) := by rw [inv_mul_cancel₀ hΛ.ne', one_mul]
  have hinv_ge : Real.exp ((8 * su2B0)⁻¹) ≤ 1 / (a * Λ) := by
    rw [le_div_iff₀ haΛ_pos]
    calc
      Real.exp ((8 * su2B0)⁻¹) * (a * Λ)
          ≤ Real.exp ((8 * su2B0)⁻¹) * Real.exp (-(8 * su2B0)⁻¹) :=
            mul_le_mul_of_nonneg_left haΛ_le (Real.exp_pos _).le
      _ = Real.exp ((8 * su2B0)⁻¹ + -(8 * su2B0)⁻¹) := (Real.exp_add _ _).symm
      _ = 1 := by simp
  have hlog_ge : (8 * su2B0)⁻¹ ≤ Real.log (1 / (a * Λ)) := by
    have h := Real.log_le_log (Real.exp_pos _) hinv_ge
    rwa [Real.log_exp] at h
  have hmul := mul_le_mul_of_nonneg_left hlog_ge (by positivity : (0 : ℝ) ≤ 8 * su2B0)
  have hcancel : (8 * su2B0) * (8 * su2B0)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  linarith

/-- **Theorem 7a (`renormalized_glueball_noncollapse_along_continuum_trajectory`):**
    Specializing directly to the 4D `SU(2)` 1-loop asymptotic-freedom continuum coupling
    trajectory `su2Beta1Loop Λ a`, for EVERY `Λ > 0`, EVERY lattice spacing
    `0 < a ≤ Λ⁻¹ * Real.exp (-(8 * su2B0)⁻¹)`, and EVERY finite 4D lattice volume:
    `1 / 198 ≤ (su2Beta1Loop Λ a) ^ 2 * wilsonPlaqCov lat (su2Beta1Loop Λ a) P p p`. -/
theorem renormalized_glueball_noncollapse_along_continuum_trajectory
    {Λ a : ℝ} (hΛ : 0 < Λ) (ha : 0 < a)
    (ha_le : a ≤ Λ⁻¹ * Real.exp (-(8 * su2B0)⁻¹))
    (lat : FiniteLattice)
    (P : Finset (Plaq lat.src lat.dst)) (p : Plaq lat.src lat.dst)
    (l0 : lat.L) (honce : PlaqContainsOnce l0 p)
    (hinc_once : letI := lat.decEqL; ∀ q ∈ incidentPlaqs l0 P, PlaqContainsOnce l0 q)
    (hdeg : letI := lat.decEqL; (incidentPlaqs l0 P).card ≤ 6) :
    (1 / 198 : ℝ) ≤ (su2Beta1Loop Λ a) ^ 2 * wilsonPlaqCov lat (su2Beta1Loop Λ a) P p p := by
  have hβ1 : 1 ≤ su2Beta1Loop Λ a := one_le_su2Beta1Loop hΛ ha ha_le
  have hβ_abs : 1 ≤ |su2Beta1Loop Λ a| := hβ1.trans (le_abs_self _)
  exact renormalized_glueball_var_uniform_lower_bound_all_scales lat (su2Beta1Loop Λ a) hβ_abs
    P p l0 honce hinc_once hdeg

/-- Infinite-volume thermodynamic-limit upgrade of `wilsonPlaqCov_4d_polynomial_uniform_lower_bound`:
    for EVERY `β : ℝ` and ANY infinite-volume thermodynamic limit `ω_β` of 4D finite-volume
    Wilson measures, `1 / (18 + 180 * β ^ 2) ≤ ω_β i_p2 - (ω_β i_p) ^ 2`. -/
theorem infinite_vol_wilson_plaq_var_poly_lower_bound_all_beta
    {ι : Type*}
    (lat : ℕ → FiniteLattice)
    (obs : ι → (∀ n : ℕ, ((lat n).L → SU2) → ℝ))
    (β : ℝ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ω_β : ι → ℝ}
    (hConv : ∀ i, Tendsto (fun k => finiteVolWilsonExpect (lat (φ k)) β (obs i (φ k)))
      atTop (nhds (ω_β i)))
    (i_p i_p2 : ι) {N₀ : ℕ}
    (hPlaq : ∀ n, N₀ ≤ n →
      ∃ (p : Plaq (lat n).src (lat n).dst) (l0 : (lat n).L),
        PlaqContainsOnce l0 p ∧
        (letI := (lat n).decEqL; ∀ q ∈ incidentPlaqs l0 (lat n).plaqs, PlaqContainsOnce l0 q) ∧
        (letI := (lat n).decEqL; (incidentPlaqs l0 (lat n).plaqs).card ≤ 6) ∧
        (∀ U, obs i_p n U = SU2.halfTr (plaqHolonomy U p)) ∧
        (∀ U, obs i_p2 n U = (SU2.halfTr (plaqHolonomy U p)) ^ 2)) :
    1 / (18 + 180 * β ^ 2) ≤ ω_β i_p2 - (ω_β i_p) ^ 2 := by
  have hLim :
      Tendsto
        (fun k =>
          finiteVolWilsonExpect (lat (φ k)) β (obs i_p2 (φ k)) -
            (finiteVolWilsonExpect (lat (φ k)) β (obs i_p (φ k))) ^ 2)
        atTop (nhds (ω_β i_p2 - (ω_β i_p) ^ 2)) :=
    (hConv i_p2).sub ((hConv i_p).pow 2)
  have hEv : ∀ᶠ k in atTop,
      1 / (18 + 180 * β ^ 2) ≤
        finiteVolWilsonExpect (lat (φ k)) β (obs i_p2 (φ k)) -
          (finiteVolWilsonExpect (lat (φ k)) β (obs i_p (φ k))) ^ 2 := by
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun k hk => ?_⟩
    have hkn : N₀ ≤ φ k := hk.trans (hφ.id_le k)
    rcases hPlaq (φ k) hkn with ⟨p, l0, honce, hinc_once, hdeg, hp, hp2⟩
    have hbound := wilsonPlaqCov_4d_polynomial_uniform_lower_bound (lat (φ k)) β
      (lat (φ k)).plaqs p l0 honce hinc_once hdeg
    have heq :
        finiteVolWilsonExpect (lat (φ k)) β (obs i_p2 (φ k)) -
          (finiteVolWilsonExpect (lat (φ k)) β (obs i_p (φ k))) ^ 2 =
        wilsonPlaqCov (lat (φ k)) β (lat (φ k)).plaqs p p := by
      have hfp : obs i_p (φ k) = fun U => SU2.halfTr (plaqHolonomy U p) := funext hp
      have hfp2 : obs i_p2 (φ k) =
          fun U => SU2.halfTr (plaqHolonomy U p) * SU2.halfTr (plaqHolonomy U p) := by
        funext U; rw [hp2 U, sq]
      unfold finiteVolWilsonExpect wilsonPlaqCov
      rw [hfp, hfp2, sq]
    rwa [heq]
  exact ge_of_tendsto hLim hEv

/-- **Theorem 7b (`infinite_vol_os_hilbert_renormalized_glueball_noncollapse_along_continuum_trajectory`):**
    In the infinite-volume Osterwalder–Schrader Hilbert space `OSHilbert` at coupling
    `β(a) = su2Beta1Loop Λ a` (`Λ > 0`, `0 < a ≤ Λ⁻¹ * Real.exp (-(8 * su2B0)⁻¹)`),
    the `β(a)`-renormalized vacuum-subtracted glueball vector
    `ψ_G = (su2Beta1Loop Λ a) • (Φ_p - ω_{β(a)}(i_p) • Ω)`
    is orthogonal to the vacuum `Ω` and satisfies the **uniform-in-`a`, uniform-in-volume
    non-collapse bound**
    `1 / 198 ≤ ‖ψ_G‖ ^ 2` along the entire 4D `SU(2)` continuum trajectory `a → 0⁺`! -/
theorem infinite_vol_os_hilbert_renormalized_glueball_noncollapse_along_continuum_trajectory
    {ι : Type*} (pair : ι → ι → ι)
    (lat : ℕ → FiniteLattice)
    (obs : ι → (∀ n : ℕ, ((lat n).L → SU2) → ℝ))
    {Λ a : ℝ} (hΛ : 0 < Λ) (ha : 0 < a)
    (ha_le : a ≤ Λ⁻¹ * Real.exp (-(8 * su2B0)⁻¹))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ω_β : ι → ℝ}
    (hConv : ∀ i, Tendsto (fun k => finiteVolWilsonExpect (lat (φ k)) (su2Beta1Loop Λ a) (obs i (φ k)))
      atTop (nhds (ω_β i)))
    (hSymm : ∀ n i j,
      finiteVolWilsonExpect (lat n) (su2Beta1Loop Λ a) (obs (pair i j) n) =
        finiteVolWilsonExpect (lat n) (su2Beta1Loop Λ a) (obs (pair j i) n))
    (hRP : ∀ n (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        finiteVolWilsonExpect (lat n) (su2Beta1Loop Λ a) (obs (pair i j) n))
    (i_1 i_p i_p2 : ι) {N₁ N₀ : ℕ}
    (hOne : ∀ n, N₁ ≤ n → ∀ U, obs i_1 n U = 1)
    (hPair11 : pair i_1 i_1 = i_1)
    (hPairP1 : pair i_p i_1 = i_p)
    (hPairPP : pair i_p i_p = i_p2)
    (hPlaq : ∀ n, N₀ ≤ n →
      ∃ (p : Plaq (lat n).src (lat n).dst) (l0 : (lat n).L),
        PlaqContainsOnce l0 p ∧
        (letI := (lat n).decEqL; ∀ q ∈ incidentPlaqs l0 (lat n).plaqs, PlaqContainsOnce l0 q) ∧
        (letI := (lat n).decEqL; (incidentPlaqs l0 (lat n).plaqs).card ≤ 6) ∧
        (∀ U, obs i_p n U = SU2.halfTr (plaqHolonomy U p)) ∧
        (∀ U, obs i_p2 n U = (SU2.halfTr (plaqHolonomy U p)) ^ 2)) :
    let β := su2Beta1Loop Λ a
    let h := infinite_vol_reflection_positive pair lat obs β hConv hSymm hRP
    let F := continuumOSForm pair ω_β h.1 h.2
    let Ω := osToHilbert F (osMk F (Finsupp.single i_1 1))
    let Φ_p := osToHilbert F (osMk F (Finsupp.single i_p 1))
    let ψ_G := β • (Φ_p - ω_β i_p • Ω)
    ⟪ψ_G, Ω⟫ = 0 ∧ (1 / 198 : ℝ) ≤ ‖ψ_G‖ ^ 2 := by
  dsimp only
  set β := su2Beta1Loop Λ a
  set h := infinite_vol_reflection_positive pair lat obs β hConv hSymm hRP
  set F := continuumOSForm pair ω_β h.1 h.2
  set Ω := osToHilbert F (osMk F (Finsupp.single i_1 1))
  set Φ_p := osToHilbert F (osMk F (Finsupp.single i_p 1))
  set ψ_exc := Φ_p - ω_β i_p • Ω
  set ψ_G := β • ψ_exc
  have hω1 : ω_β i_1 = 1 := infinite_vol_normalization lat obs β hφ hConv i_1 hOne
  have hΩΩ : ⟪Ω, Ω⟫ = 1 := by
    have h11 := continuumOSHilbert_inner_single pair ω_β h.1 h.2 i_1 i_1
    rw [hPair11, hω1] at h11
    exact h11
  have hPΩ : ⟪Φ_p, Ω⟫ = ω_β i_p := by
    have hp1 := continuumOSHilbert_inner_single pair ω_β h.1 h.2 i_p i_1
    rw [hPairP1] at hp1
    exact hp1
  have hΩP : ⟪Ω, Φ_p⟫ = ω_β i_p := by rw [real_inner_comm, hPΩ]
  have hPP : ⟪Φ_p, Φ_p⟫ = ω_β i_p2 := by
    have hpp := continuumOSHilbert_inner_single pair ω_β h.1 h.2 i_p i_p
    rw [hPairPP] at hpp
    exact hpp
  have horth_exc : ⟪ψ_exc, Ω⟫ = 0 := by
    simp only [ψ_exc, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hPΩ, hΩΩ]
    ring
  have horth_G : ⟪ψ_G, Ω⟫ = 0 := by
    simp only [ψ_G, inner_smul_left, RCLike.conj_to_real, horth_exc, mul_zero]
  have hnorm_exc : ‖ψ_exc‖ ^ 2 = ω_β i_p2 - (ω_β i_p) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [ψ_exc, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hPP, hPΩ, hΩP, hΩΩ]
    ring
  have hnorm_G : ‖ψ_G‖ ^ 2 = β ^ 2 * (ω_β i_p2 - (ω_β i_p) ^ 2) := by
    rw [← hnorm_exc, show ψ_G = β • ψ_exc from rfl, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hvar_ge := infinite_vol_wilson_plaq_var_poly_lower_bound_all_beta
    lat obs β hφ hConv i_p i_p2 hPlaq
  have hβ1 : 1 ≤ β := one_le_su2Beta1Loop hΛ ha ha_le
  have hβ2 : 1 ≤ β ^ 2 := by nlinarith
  have hden : 0 < 18 + 180 * β ^ 2 := by positivity
  have hstep : (1 / 198 : ℝ) ≤ β ^ 2 * (1 / (18 + 180 * β ^ 2)) := by
    rw [mul_one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 198) hden]
    linarith
  refine ⟨horth_G, ?_⟩
  rw [hnorm_G]
  exact hstep.trans (mul_le_mul_of_nonneg_left hvar_ge (sq_nonneg β))

end Wilson4DPolynomialLowerBound

end MathIR.YM.SU2WilsonPolynomialVarianceLowerBound

-- ============================================================================
-- Kernel Axiom Audit (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms MathIR.YM.SU2WilsonPolynomialVarianceLowerBound.s3_parallel_var_exact_u1_lower_bound
#print axioms MathIR.YM.SU2WilsonPolynomialVarianceLowerBound.s3_transverse_var_exact_u1_lower_bound
#print axioms MathIR.YM.SU2WilsonPolynomialVarianceLowerBound.s3_parallel_and_transverse_var_poly_lower_bound
#print axioms MathIR.YM.SU2WilsonPolynomialVarianceLowerBound.s3_parallel_and_transverse_var_poly_lower_bound_all
#print axioms MathIR.YM.SU2WilsonPolynomialVarianceLowerBound.su2_tilted_any_direction_var_ge
#print axioms MathIR.YM.SU2WilsonPolynomialVarianceLowerBound.wilsonPlaqCov_polynomial_uniform_lower_bound
#print axioms MathIR.YM.SU2WilsonPolynomialVarianceLowerBound.wilsonPlaqCov_4d_polynomial_uniform_lower_bound
#print axioms MathIR.YM.SU2WilsonPolynomialVarianceLowerBound.renormalized_glueball_var_uniform_lower_bound_all_scales
#print axioms MathIR.YM.SU2WilsonPolynomialVarianceLowerBound.renormalized_glueball_noncollapse_along_continuum_trajectory
#print axioms MathIR.YM.SU2WilsonPolynomialVarianceLowerBound.infinite_vol_wilson_plaq_var_poly_lower_bound_all_beta
#print axioms MathIR.YM.SU2WilsonPolynomialVarianceLowerBound.infinite_vol_os_hilbert_renormalized_glueball_noncollapse_along_continuum_trajectory
