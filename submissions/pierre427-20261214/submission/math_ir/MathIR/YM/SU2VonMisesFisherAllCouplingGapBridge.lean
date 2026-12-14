/-
  MathIR/YM/SU2VonMisesFisherAllCouplingGapBridge.lean
  ---------------------------------------------------
  Exact All-Coupling `SU(2) ≅ S³` von Mises–Fisher Spectral Gap Lower Bound
  `λ₁(μ_z) ≥ max(3, z - 3/2)` for ALL `z ≥ 0`, Exact All-`z` Coordinate Variance
  Bounds, and Holley–Stroock-Free Volume-Uniform 4D `SU(2)` Spectral Gap
  `γ_unif(β) = 3 * (1 - 9 * |β|)²` for `|β| < 1/9` (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorry`, zero warnings, standard axioms only).

  Mathematical scope (`scope: "exploratory_research"` — Constructive Yang–Mills
  Categories C & D):
  1. **Part 1 — Exact All-`z` Variational Barta–Picone Spectral Gap on `S³`
     for `w_z(θ) = sin²(θ) * exp(z * cos θ)` (Zero Eigenfunction Assumptions):**
     - Algebraic Barta–Picone potential bounds (`bartaPot1_ge_three`,
       `bartaPot0_ge_three`, `bartaPot1_ge_z_sub_three_halves`,
       `bartaPot0_ge_two_z_sub_six`, `min_vmf_gap_eq`).
     - Exact Picone integration-by-parts theorem on `[ε, π - ε]` and `ε → 0⁺`
       limit yielding the exact non-zonal (`l ≥ 1`) variational Poincaré
       inequalities `vmf_nonzonal_poincare_ge_three` (all `z : ℝ`) and
       `vmf_nonzonal_poincare_all_z` (`λ₁ ≥ max 3 (z - 3/2)` for all `z ≥ 0`).
     - Exact integrated-flux identity for zonal (`l = 0`) mean-zero `C¹`
       observables eliminating the `∫ w_z G²` term before passing `ε → 0⁺`,
       yielding `vmf_radial_poincare_ge_three` (all `z : ℝ`) and
       `vmf_radial_poincare_all_z` (`λ₀ ≥ max 3 (2*z - 6)` for all `z ≥ 0`).
  2. **Part 2 — Exact All-`z` `SU(2)` Coordinate Variances:**
     - `s3_second_moment_ge_quarter`: `1 / 4 ≤ s3Moment z 2 / s3Moment z 0`
       for ALL `z : ℝ` via FKG/Chebyshev monotonicity at `x = 1/2`.
     - `s3_transverse_var_le_quarter`: `s3TransverseVar z ≤ 1 / 4` for ALL `z : ℝ`,
       plus the exact Schwinger–Dyson identity `s3TransverseVar_eq_mean_div`
       (`s3TransverseVar z = s3Mean z / z` for `z ≠ 0`).
     - `s3Var_le_three_div_gap_mul_transverseVar` & `s3Var_le_quarter`:
       applying `vmf_radial_poincare_all_z` to `f(θ) = cos θ - s3Mean z` proves
       `s3Var z ≤ (3 / max 3 (2 * z - 6)) * s3TransverseVar z ≤ 1 / 4` for ALL
       `z ≥ 0` (and `s3Var z ≤ 1 / 4` for ALL `z : ℝ`).
     - Weak-coupling decay `s3TransverseVar_le_weak` (`≤ 8 / (3 * (z + 4))`)
       and `s3Var_le_weak_all_z` (`≤ 8 / ((z + 4) * max 3 (2 * z - 6))`), plus
       `s3_directional_var_le_quarter` for every unit vector `w ∈ S³`.
  3. **Part 3 — Holley–Stroock-Free Volume-Uniform 4D `SU(2)` Spectral Gap:**
     - Derives the exact `L²`-gradient Dobrushin coefficient
       `l2DobrushinCoeff β k_shared = (|β| / 2) * k_shared` from
       `√(3 * (1/4) / 3) = 1/2`.
     - Proves `l2Dobrushin_4d_row_sum_le` (`≤ 9 * |β| < 1` for `|β| < 1/9`)
       and plugs `C_link = 1/3` (zero Holley–Stroock exponential factor) into
       `DobrushinUniformVolumePoincare.dobrushin_l2_uniform_poincare_constant`,
       establishing `su2_4d_vmf_l2_dobrushin_uniform_gap`:
       `γ_unif(β) = 3 * (1 - 9 * |β|)² > 0` uniformly in lattice volume `N`,
       strictly beating the Holley–Stroock-penalized `3 * exp(-12|β|) * (1 - 18|β|)²`.
     - Proves the weak-coupling saturation diagnostic
       `su2_4d_l2_dobrushin_weak_coupling_limit`, demonstrating rigorously why
       single-link `L²` Dobrushin saturates above `1` at `z = 6β → ∞` and why
       gauge-fixed / multiscale coarse-graining is required at weak coupling.

  `what_it_does_not_establish`:
  - Does not construct the multi-link 4D `SU(2)` Wilson Gibbs measure on
    `(S³)^{|E|}` or derive the pairwise `L²`-gradient Dobrushin recursion
    `d i ≤ g i + (A.mulVec d) i` from conditional expectations of the full
    multi-link 4D Wilson action.
  - Does not close the weak-coupling (`β ≫ 1`) spin-wave barrier, establish
    Osterwalder–Schrader reflection positivity, or construct the 4D continuum
    Yang–Mills mass gap.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.SU2WilsonMeasureAndSusceptibility
import MathIR.YM.WilsonWeakCouplingLargeFieldSuppression
import MathIR.YM.DobrushinUniformVolumePoincareBridge

set_option maxHeartbeats 400000

open scoped BigOperators Topology
open Filter MeasureTheory Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2WilsonMeasureAndSusceptibility
open MathIR.YM.WilsonWeakCouplingLargeFieldSuppression
open MathIR.YM.DobrushinUniformVolumePoincare

namespace MathIR.YM.SU2VonMisesFisherAllCouplingGap

-- ============================================================================
-- Part 1: Exact All-`z` Variational Barta–Picone Spectral Gap on `S³`
-- ============================================================================

section BartaPiconeAlgebra

/-- Exact Barta–Picone potential for `l = 1` non-zonal modes on `u = cos θ ∈ [-1, 1]`,
    with trial exponent `φ(u) = -a * u + (b / 2) * u²` (`φ'(u) = -a + b * u`, `φ''(u) = b`). -/
def bartaPot1 (z a b u : ℝ) : ℝ :=
  3 + z * u + 5 * u * (-a + b * u) -
    (1 - u ^ 2) * (z * (-a + b * u) + b + (-a + b * u) ^ 2)

/-- Exact Barta–Picone potential for `l = 0` radial modes (via integrated flux) on
    `u = cos θ ∈ [-1, 1]`. -/
def bartaPot0 (z a b u : ℝ) : ℝ :=
  3 + 2 * z * u + 5 * u * (-a + b * u) -
    (1 - u ^ 2) * (z * (-a + b * u) + b + (-a + b * u) ^ 2)

/-- Exact closed form of `bartaPot1` at `a = z / 5, b = 0`:
    `bartaPot1 z (z / 5) 0 u = 3 + (4 / 25) * z² * (1 - u²)`. -/
lemma bartaPot1_linear_eq (z u : ℝ) :
    bartaPot1 z (z / 5) 0 u = 3 + (4 / 25) * z ^ 2 * (1 - u ^ 2) := by
  unfold bartaPot1
  ring

/-- **Uniform Lower Bound `≥ 3` for `l ≥ 1` (all `z : ℝ`, all `u ∈ [-1, 1]`):** -/
theorem bartaPot1_ge_three (z u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
    3 ≤ bartaPot1 z (z / 5) 0 u := by
  rw [bartaPot1_linear_eq]
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  nlinarith [sq_nonneg z]

/-- Exact closed form of `bartaPot0` at `a = 2 * z / 5, b = 0`:
    `bartaPot0 z (2 * z / 5) 0 u = 3 + (6 / 25) * z² * (1 - u²)`. -/
lemma bartaPot0_linear_eq (z u : ℝ) :
    bartaPot0 z (2 * z / 5) 0 u = 3 + (6 / 25) * z ^ 2 * (1 - u ^ 2) := by
  unfold bartaPot0
  ring

/-- **Uniform Lower Bound `≥ 3` for `l = 0` (all `z : ℝ`, all `u ∈ [-1, 1]`):** -/
theorem bartaPot0_ge_three (z u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
    3 ≤ bartaPot0 z (2 * z / 5) 0 u := by
  rw [bartaPot0_linear_eq]
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  nlinarith [sq_nonneg z]

/-- **All-`z` Weak-Coupling Lower Bound `≥ z - 3/2` for `l ≥ 1` (all `z ≥ 0`, `u ∈ [-1, 1]`):** -/
theorem bartaPot1_ge_z_sub_three_halves {z u : ℝ} (hz : 0 ≤ z) (hu : u ∈ Icc (-1 : ℝ) 1) :
    z - 3 / 2 ≤ bartaPot1 z (z / 5) (z / 5) u := by
  set s : ℝ := 1 - u
  set t : ℝ := z * s
  have hs0 : 0 ≤ s := by dsimp [s]; linarith [hu.2]
  have hs2 : s ≤ 2 := by dsimp [s]; linarith [hu.1]
  have h2ms : 0 ≤ 2 - s := by linarith
  have ht0 : 0 ≤ t := mul_nonneg hz hs0
  have hid :
      bartaPot1 z (z / 5) (z / 5) u - (z - 3 / 2) =
        9 / 2 + (2 - s) / 25 * ((4 + u) * t ^ 2 - 30 * t) := by
    dsimp [bartaPot1, s, t]
    ring
  have hdiff : 0 ≤ bartaPot1 z (z / 5) (z / 5) u - (z - 3 / 2) := by
    rw [hid]
    by_cases hu0 : 0 ≤ u
    · have h2ms_le : 2 - s ≤ 2 := by dsimp [s]; linarith
      have hquad : -(225 / 4 : ℝ) ≤ (4 + u) * t ^ 2 - 30 * t := by
        nlinarith [sq_nonneg (2 * t - 15 / 2), sq_nonneg t]
      nlinarith
    · push Not at hu0
      have h2ms_le : 2 - s ≤ 1 := by dsimp [s]; linarith
      have h4u : 3 ≤ 4 + u := by linarith [hu.1]
      have hquad : (-75 : ℝ) ≤ (4 + u) * t ^ 2 - 30 * t := by
        nlinarith [sq_nonneg (t - 5), sq_nonneg t]
      nlinarith
  linarith

/-- **All-`z` Weak-Coupling Lower Bound `≥ 2*z - 6` for `l = 0` (all `z ≥ 0`, `u ∈ [-1, 1]`):** -/
theorem bartaPot0_ge_two_z_sub_six {z u : ℝ} (_hz : 0 ≤ z) (hu : u ∈ Icc (-1 : ℝ) 1) :
    2 * z - 6 ≤ bartaPot0 z (2 * z / 5) (2 * z / 5) u := by
  set s : ℝ := 1 - u
  set t : ℝ := z * s
  have hs2 : 0 ≤ 2 - s := by dsimp [s]; linarith [hu.1]
  have hden : 0 < 25 * (10 - 4 * s) := by dsimp [s]; linarith [hu.1]
  have hid :
      25 * (10 - 4 * s) * (bartaPot0 z (2 * z / 5) (2 * z / 5) u - (2 * z - 6)) =
        (2 - s) * ((10 - 4 * s) * t - 30) ^ 2 + 450 := by
    dsimp [bartaPot0, s, t]
    ring
  have hprod : 0 ≤ 25 * (10 - 4 * s) * (bartaPot0 z (2 * z / 5) (2 * z / 5) u - (2 * z - 6)) := by
    rw [hid]
    nlinarith [sq_nonneg ((10 - 4 * s) * t - 30)]
  have hdiff : 0 ≤ bartaPot0 z (2 * z / 5) (2 * z / 5) u - (2 * z - 6) :=
    nonneg_of_mul_nonneg_right hprod hden
  linarith

/-- **Exact Minimum of Radial (`l = 0`) and Non-Zonal (`l ≥ 1`) Spectral Gap Lower Bounds:**
    For ALL `z ≥ 0`, `min (max 3 (2 * z - 6)) (max 3 (z - 3 / 2)) = max 3 (z - 3 / 2)`. -/
theorem min_vmf_gap_eq {z : ℝ} (_hz : 0 ≤ z) :
    min (max (3 : ℝ) (2 * z - 6)) (max (3 : ℝ) (z - 3 / 2)) = max (3 : ℝ) (z - 3 / 2) := by
  by_cases h : z ≤ 9 / 2
  · have h1 : 2 * z - 6 ≤ 3 := by linarith
    have h2 : z - 3 / 2 ≤ 3 := by linarith
    simp [max_eq_left h1, max_eq_left h2]
  · push Not at h
    have h1 : (3 : ℝ) ≤ 2 * z - 6 := by linarith
    have h2 : (3 : ℝ) ≤ z - 3 / 2 := by linarith
    have h3 : z - 3 / 2 ≤ 2 * z - 6 := by linarith
    rw [max_eq_right h1, max_eq_right h2, min_eq_right h3]

end BartaPiconeAlgebra

-- ============================================================================
-- Section 1.2: Exact Variational Picone Identity on `[ε, π - ε]` and `ε → 0⁺`
-- ============================================================================

section VariationalPicone

/-- Unnormalized `S³` von Mises–Fisher radial weight `w_z(θ) = sin²(θ) * exp(z * cos θ)`. -/
noncomputable def vmfWeight (z θ : ℝ) : ℝ :=
  Real.sin θ ^ 2 * Real.exp (z * Real.cos θ)

/-- Smooth Barta–Picone positive trial function on `(0, π)`:
    `h_{a,b}(θ) = sin θ * exp(-a * cos θ + (b / 2) * cos² θ)`. -/
noncomputable def bartaTrial (a b θ : ℝ) : ℝ :=
  Real.sin θ * Real.exp (-a * Real.cos θ + (b / 2) * Real.cos θ ^ 2)

/-- Log-derivative `ψ_{a,b}(θ) = h'(θ) / h(θ) = cos θ / sin θ - sin θ * (-a + b * cos θ)`. -/
noncomputable def bartaLogDeriv (a b θ : ℝ) : ℝ :=
  Real.cos θ / Real.sin θ - Real.sin θ * (-a + b * Real.cos θ)

/-- Smooth weighted Barta–Picone boundary flux `w_z(θ) * ψ_{a,b}(θ)`,
    continuous on all of `ℝ` and vanishing at `θ = 0` and `θ = π`. -/
noncomputable def bartaFlux (z a b θ : ℝ) : ℝ :=
  (Real.sin θ * Real.cos θ - Real.sin θ ^ 3 * (-a + b * Real.cos θ)) * Real.exp (z * Real.cos θ)

lemma continuous_vmfWeight (z : ℝ) : Continuous (vmfWeight z) := by
  unfold vmfWeight; fun_prop

lemma vmfWeight_nonneg (z θ : ℝ) : 0 ≤ vmfWeight z θ := by
  unfold vmfWeight
  exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

lemma vmfWeight_pos (z : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    0 < vmfWeight z θ := by
  unfold vmfWeight
  exact mul_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)) (Real.exp_pos _)

lemma bartaTrial_pos (a b : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    0 < bartaTrial a b θ := by
  unfold bartaTrial
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) (Real.exp_pos _)

lemma continuous_bartaFlux (z a b : ℝ) : Continuous (bartaFlux z a b) := by
  unfold bartaFlux; fun_prop

lemma bartaFlux_zero (z a b : ℝ) : bartaFlux z a b 0 = 0 := by
  simp [bartaFlux]

lemma bartaFlux_pi (z a b : ℝ) : bartaFlux z a b Real.pi = 0 := by
  simp [bartaFlux]

lemma vmfWeight_mul_bartaLogDeriv (z a b : ℝ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    vmfWeight z θ * bartaLogDeriv a b θ = bartaFlux z a b θ := by
  unfold vmfWeight bartaLogDeriv bartaFlux
  field_simp [hsin]

/-- Derivative of the smooth weighted Barta–Picone flux `bartaFlux z a b`. -/
lemma hasDerivAt_bartaFlux (z a b θ : ℝ) :
    HasDerivAt (bartaFlux z a b)
      ((Real.cos θ ^ 2 - Real.sin θ ^ 2 -
        3 * Real.sin θ ^ 2 * Real.cos θ * (-a + b * Real.cos θ) +
        b * Real.sin θ ^ 4 -
        z * Real.sin θ ^ 2 * Real.cos θ +
        z * Real.sin θ ^ 4 * (-a + b * Real.cos θ)) * Real.exp (z * Real.cos θ)) θ := by
  have h1 : HasDerivAt (fun t => Real.sin t * Real.cos t)
      (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
  have h2a : HasDerivAt (fun t => Real.sin t ^ 3) (3 * Real.sin θ ^ 2 * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 3
  have h2b : HasDerivAt (fun t => -a + b * Real.cos t) (b * (-Real.sin θ)) θ := by
    simpa using (hasDerivAt_const θ (-a)).fun_add ((Real.hasDerivAt_cos θ).const_mul b)
  have h2 : HasDerivAt (fun t => Real.sin t ^ 3 * (-a + b * Real.cos t))
      (3 * Real.sin θ ^ 2 * Real.cos θ * (-a + b * Real.cos θ) +
        Real.sin θ ^ 3 * (b * (-Real.sin θ))) θ :=
    h2a.mul h2b
  have hexp : HasDerivAt (fun t => Real.exp (z * Real.cos t))
      (Real.exp (z * Real.cos θ) * (z * (-Real.sin θ))) θ :=
    ((Real.hasDerivAt_cos θ).const_mul z).exp
  have hprod := (h1.fun_sub h2).mul hexp
  refine hprod.congr_deriv ?_
  ring

/-- **Pointwise Picone Algebraic Identity on `(0, π)`:**
    For any `θ` with `sin θ ≠ 0` and any `g_val, g'_val : ℝ`:
    `w_z(θ) * (g'² + (2 / sin² θ) * g²) - w_z(θ) * bartaPot1 z a b (cos θ) * g²`
    `= w_z(θ) * (g' - ψ(θ) * g)² + (bartaFlux' * g² + 2 * bartaFlux * g * g')`. -/
lemma pointwise_picone_identity (z a b θ g_val g'_val : ℝ) (hsin : Real.sin θ ≠ 0) :
    vmfWeight z θ * (g'_val ^ 2 + (2 / Real.sin θ ^ 2) * g_val ^ 2) -
      vmfWeight z θ * bartaPot1 z a b (Real.cos θ) * g_val ^ 2 =
    vmfWeight z θ * (g'_val - bartaLogDeriv a b θ * g_val) ^ 2 +
      (((Real.cos θ ^ 2 - Real.sin θ ^ 2 -
          3 * Real.sin θ ^ 2 * Real.cos θ * (-a + b * Real.cos θ) +
          b * Real.sin θ ^ 4 -
          z * Real.sin θ ^ 2 * Real.cos θ +
          z * Real.sin θ ^ 4 * (-a + b * Real.cos θ)) * Real.exp (z * Real.cos θ)) * g_val ^ 2 +
        bartaFlux z a b θ * (2 * g_val * g'_val)) := by
  unfold vmfWeight bartaPot1 bartaLogDeriv bartaFlux
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h1c : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith
  rw [h1c]
  field_simp [hsin]
  nlinarith [hsc]

/-- **Exact Picone Integration-by-Parts Inequality on `[ε, π - ε]`:**
    For any `0 < ε < π / 2` and any `C¹` function `(g, g')` on `[ε, π - ε]`:
    `∫_ε^{π-ε} w_z * bartaPot1(cos θ) * g² + [bartaFlux * g²]_ε^{π-ε} ≤ ∫_ε^{π-ε} w_z * (g'² + (2 / sin² θ) * g²)`. -/
theorem picone_ibp_subinterval (z a b : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2)
    {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc ε (Real.pi - ε)))
    (hg'_cont : ContinuousOn g' (Icc ε (Real.pi - ε)))
    (hg_deriv : ∀ θ ∈ Icc ε (Real.pi - ε), HasDerivAt g (g' θ) θ) :
    (∫ θ in ε..(Real.pi - ε), vmfWeight z θ * bartaPot1 z a b (Real.cos θ) * g θ ^ 2) +
      (bartaFlux z a b (Real.pi - ε) * g (Real.pi - ε) ^ 2 -
        bartaFlux z a b ε * g ε ^ 2) ≤
      ∫ θ in ε..(Real.pi - ε),
        vmfWeight z θ * (g' θ ^ 2 + (2 / Real.sin θ ^ 2) * g θ ^ 2) := by
  have hle : ε ≤ Real.pi - ε := by linarith
  have hsin_ne : ∀ θ ∈ Icc ε (Real.pi - ε), Real.sin θ ≠ 0 := by
    intro θ hθ
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2]))
  let D : ℝ → ℝ := fun θ =>
    ((Real.cos θ ^ 2 - Real.sin θ ^ 2 -
        3 * Real.sin θ ^ 2 * Real.cos θ * (-a + b * Real.cos θ) +
        b * Real.sin θ ^ 4 -
        z * Real.sin θ ^ 2 * Real.cos θ +
        z * Real.sin θ ^ 4 * (-a + b * Real.cos θ)) * Real.exp (z * Real.cos θ)) * g θ ^ 2 +
      bartaFlux z a b θ * (2 * g θ * g' θ)
  have hB_deriv : ∀ θ ∈ uIcc ε (Real.pi - ε),
      HasDerivAt (fun t => bartaFlux z a b t * g t ^ 2) (D θ) θ := by
    intro θ hθ
    rw [uIcc_of_le hle] at hθ
    have h1 := hasDerivAt_bartaFlux z a b θ
    have h2 : HasDerivAt (fun t => g t ^ 2) (2 * g θ * g' θ) θ := by
      have hp := (hg_deriv θ hθ).pow 2
      exact hp.congr_deriv (by ring)
    exact h1.mul h2
  have hD_cont : ContinuousOn D (Icc ε (Real.pi - ε)) := by
    have hbf_cont : ContinuousOn (bartaFlux z a b) (Icc ε (Real.pi - ε)) :=
      (continuous_bartaFlux z a b).continuousOn
    have hcoef_cont : ContinuousOn (fun θ =>
        (Real.cos θ ^ 2 - Real.sin θ ^ 2 -
          3 * Real.sin θ ^ 2 * Real.cos θ * (-a + b * Real.cos θ) +
          b * Real.sin θ ^ 4 -
          z * Real.sin θ ^ 2 * Real.cos θ +
          z * Real.sin θ ^ 4 * (-a + b * Real.cos θ)) * Real.exp (z * Real.cos θ))
        (Icc ε (Real.pi - ε)) := by
      have : Continuous (fun θ =>
          (Real.cos θ ^ 2 - Real.sin θ ^ 2 -
            3 * Real.sin θ ^ 2 * Real.cos θ * (-a + b * Real.cos θ) +
            b * Real.sin θ ^ 4 -
            z * Real.sin θ ^ 2 * Real.cos θ +
            z * Real.sin θ ^ 4 * (-a + b * Real.cos θ)) * Real.exp (z * Real.cos θ)) := by
        fun_prop
      exact this.continuousOn
    exact (hcoef_cont.mul (hg_cont.pow 2)).add
      (hbf_cont.mul ((continuousOn_const.mul hg_cont).mul hg'_cont))
  have hD_int : IntervalIntegrable D volume ε (Real.pi - ε) :=
    hD_cont.intervalIntegrable_of_Icc hle
  have hftc : ∫ θ in ε..(Real.pi - ε), D θ =
      bartaFlux z a b (Real.pi - ε) * g (Real.pi - ε) ^ 2 -
        bartaFlux z a b ε * g ε ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv hD_int
  have hpot_cont : ContinuousOn (fun θ => vmfWeight z θ * bartaPot1 z a b (Real.cos θ) * g θ ^ 2)
      (Icc ε (Real.pi - ε)) := by
    have hp : Continuous (fun θ => vmfWeight z θ * bartaPot1 z a b (Real.cos θ)) := by
      unfold vmfWeight bartaPot1; fun_prop
    exact hp.continuousOn.mul (hg_cont.pow 2)
  have hpot_int : IntervalIntegrable
      (fun θ => vmfWeight z θ * bartaPot1 z a b (Real.cos θ) * g θ ^ 2) volume ε (Real.pi - ε) :=
    hpot_cont.intervalIntegrable_of_Icc hle
  have hrhs_cont : ContinuousOn
      (fun θ => vmfWeight z θ * (g' θ ^ 2 + (2 / Real.sin θ ^ 2) * g θ ^ 2))
      (Icc ε (Real.pi - ε)) := by
    refine (continuous_vmfWeight z).continuousOn.mul ?_
    refine (hg'_cont.pow 2).add ?_
    refine (continuousOn_const.div (Real.continuous_sin.continuousOn.pow 2) ?_).mul (hg_cont.pow 2)
    intro θ hθ
    exact pow_ne_zero 2 (hsin_ne θ hθ)
  have hrhs_int : IntervalIntegrable
      (fun θ => vmfWeight z θ * (g' θ ^ 2 + (2 / Real.sin θ ^ 2) * g θ ^ 2))
      volume ε (Real.pi - ε) :=
    hrhs_cont.intervalIntegrable_of_Icc hle
  rw [← hftc, ← intervalIntegral.integral_add hpot_int hD_int]
  refine intervalIntegral.integral_mono_on hle (hpot_int.add hD_int) hrhs_int ?_
  intro θ hθ
  have hid := pointwise_picone_identity z a b θ (g θ) (g' θ) (hsin_ne θ hθ)
  have hsq : 0 ≤ vmfWeight z θ * (g' θ - bartaLogDeriv a b θ * g θ) ^ 2 :=
    mul_nonneg (vmfWeight_nonneg z θ) (sq_nonneg _)
  linarith

/-- Helper: for any interval-integrable function `h` on `[0, π]`,
    `∫ θ in ε..(π - ε), h θ → ∫ θ in 0..π, h θ` as `ε → 0⁺`. -/
lemma tendsto_intervalIntegral_subinterval {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume 0 Real.pi) :
    Tendsto (fun ε => ∫ θ in ε..(Real.pi - ε), h θ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ θ in (0 : ℝ)..Real.pi, h θ)) := by
  let H : ℝ → ℝ := fun t => ∫ θ in (0 : ℝ)..t, h θ
  have hH_cont : ContinuousOn H (uIcc (0 : ℝ) Real.pi) := by
    refine intervalIntegral.continuousOn_primitive_interval ?_
    rw [uIcc_of_le Real.pi_pos.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mp hh
  have hH_cont' : ContinuousOn H (Icc (0 : ℝ) Real.pi) := by
    rwa [uIcc_of_le Real.pi_pos.le] at hH_cont
  have hH0 : H 0 = 0 := intervalIntegral.integral_same
  have h1 : Tendsto (fun ε => H (Real.pi - ε)) (𝓝[>] (0 : ℝ)) (𝓝 (H Real.pi)) := by
    have hcont_pi : ContinuousWithinAt H (Icc (0 : ℝ) Real.pi) Real.pi :=
      hH_cont' Real.pi (right_mem_Icc.mpr Real.pi_pos.le)
    have hmap : Tendsto (fun ε : ℝ => Real.pi - ε) (𝓝[>] (0 : ℝ)) (𝓝[Icc (0 : ℝ) Real.pi] Real.pi) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun ε : ℝ => Real.pi - ε) (𝓝 (0 : ℝ)) (𝓝 (Real.pi - 0)) :=
          tendsto_const_nhds.sub tendsto_id
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
        exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
    exact hcont_pi.tendsto.comp hmap
  have h2 : Tendsto (fun ε => H ε) (𝓝[>] (0 : ℝ)) (𝓝 (H 0)) := by
    have hcont_0 : ContinuousWithinAt H (Icc (0 : ℝ) Real.pi) 0 :=
      hH_cont' 0 (left_mem_Icc.mpr Real.pi_pos.le)
    have hmap : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝[Icc (0 : ℝ) Real.pi] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
      exact ⟨le_of_lt hε.1, le_of_lt hε.2⟩
    exact hcont_0.tendsto.comp hmap
  have hsub : Tendsto (fun ε => H (Real.pi - ε) - H ε) (𝓝[>] (0 : ℝ)) (𝓝 (H Real.pi - H 0)) :=
    h1.sub h2
  rw [hH0, sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε
  have h0ε : IntervalIntegrable h volume 0 ε :=
    hh.mono_set (uIcc_subset_uIcc (left_mem_uIcc) (by
      rw [uIcc_of_le Real.pi_pos.le]; exact ⟨le_of_lt hε.1, by linarith [hε.2, Real.pi_pos]⟩))
  have hεpi : IntervalIntegrable h volume ε (Real.pi - ε) :=
    hh.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le Real.pi_pos.le]; exact ⟨le_of_lt hε.1, by linarith [hε.2, Real.pi_pos]⟩)
      (by rw [uIcc_of_le Real.pi_pos.le]; exact ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩))
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0ε hεpi
  dsimp only [H]
  linarith

/-- Helper: on `(0, π)`, `vmfWeight z θ * (c / sin² θ * g θ ^ 2) = exp(z cos θ) * c * g θ ^ 2`,
    which is continuous on `[0, π]`, so the singular-looking integral is interval-integrable and
    equals the continuous integral. -/
lemma vmf_centrifugal_integrable (z c : ℝ) {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (0 : ℝ) Real.pi))
    (hg'_cont : ContinuousOn g' (Icc (0 : ℝ) Real.pi)) :
    IntervalIntegrable
      (fun θ => vmfWeight z θ * (g' θ ^ 2 + c / Real.sin θ ^ 2 * g θ ^ 2))
      volume 0 Real.pi := by
  let h : ℝ → ℝ := fun θ =>
    vmfWeight z θ * g' θ ^ 2 + Real.exp (z * Real.cos θ) * c * g θ ^ 2
  have hh_cont : ContinuousOn h (Icc (0 : ℝ) Real.pi) := by
    have hexp : Continuous (fun θ => Real.exp (z * Real.cos θ) * c) := by fun_prop
    exact ((continuous_vmfWeight z).continuousOn.mul (hg'_cont.pow 2)).add
      (hexp.continuousOn.mul (hg_cont.pow 2))
  have hh_int : IntervalIntegrable h volume 0 Real.pi :=
    hh_cont.intervalIntegrable_of_Icc Real.pi_pos.le
  refine hh_int.congr_ae ?_
  have hne : ∀ᵐ θ ∂(volume.restrict (uIoc (0 : ℝ) Real.pi)), θ ≠ Real.pi := by
    rw [ae_iff]
    have hsub : {θ : ℝ | ¬ θ ≠ Real.pi} = {Real.pi} := by ext θ; simp
    rw [hsub]
    have hle : (volume.restrict (uIoc (0 : ℝ) Real.pi)) {Real.pi} ≤ volume {Real.pi} :=
      Measure.restrict_le_self {Real.pi}
    simp only [Real.volume_singleton] at hle
    exact nonpos_iff_eq_zero.mp hle
  filter_upwards [ae_restrict_mem measurableSet_uIoc, hne] with θ hθ hne_pi
  rw [uIoc_of_le Real.pi_pos.le] at hθ
  have hsin : Real.sin θ ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_ne hθ.2 hne_pi))
  dsimp only [h, vmfWeight]
  field_simp [hsin]

/-- Generic non-zonal (`l ≥ 1`) variational Poincaré inequality from any Barta–Picone
    potential lower bound `∀ u ∈ [-1, 1], lam ≤ bartaPot1 z a b u`. -/
theorem vmf_nonzonal_poincare_of_bartaPot1 (z a b lam : ℝ)
    (hpot : ∀ u ∈ Icc (-1 : ℝ) 1, lam ≤ bartaPot1 z a b u)
    {l : ℕ} (hl : 1 ≤ l)
    {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (0 : ℝ) Real.pi))
    (hg'_cont : ContinuousOn g' (Icc (0 : ℝ) Real.pi))
    (hg_deriv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt g (g' θ) θ) :
    lam * (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * g θ ^ 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi,
        vmfWeight z θ * (g' θ ^ 2 + ((l * (l + 1) : ℕ) : ℝ) / Real.sin θ ^ 2 * g θ ^ 2) := by
  have hl2 : (2 : ℝ) ≤ ((l * (l + 1) : ℕ) : ℝ) := by
    have : 2 ≤ l * (l + 1) := by nlinarith
    exact_mod_cast this
  have hL_int : IntervalIntegrable (fun θ => vmfWeight z θ * g θ ^ 2) volume 0 Real.pi :=
    ((continuous_vmfWeight z).continuousOn.mul (hg_cont.pow 2)).intervalIntegrable_of_Icc
      Real.pi_pos.le
  have hR_int : IntervalIntegrable
      (fun θ => vmfWeight z θ * (g' θ ^ 2 + ((l * (l + 1) : ℕ) : ℝ) / Real.sin θ ^ 2 * g θ ^ 2))
      volume 0 Real.pi :=
    vmf_centrifugal_integrable z ((l * (l + 1) : ℕ) : ℝ) hg_cont hg'_cont
  let B : ℝ → ℝ := fun ε =>
    bartaFlux z a b (Real.pi - ε) * g (Real.pi - ε) ^ 2 - bartaFlux z a b ε * g ε ^ 2
  have hB_tendsto : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun ε => bartaFlux z a b (Real.pi - ε) * g (Real.pi - ε) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (bartaFlux z a b Real.pi * g Real.pi ^ 2)) := by
      have hbf : Tendsto (fun ε => bartaFlux z a b (Real.pi - ε)) (𝓝[>] (0 : ℝ))
          (𝓝 (bartaFlux z a b Real.pi)) := by
        have hc := (continuous_bartaFlux z a b).continuousAt (x := Real.pi)
        have hm : Tendsto (fun ε : ℝ => Real.pi - ε) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
          have : Tendsto (fun ε : ℝ => Real.pi - ε) (𝓝 (0 : ℝ)) (𝓝 (Real.pi - 0)) :=
            tendsto_const_nhds.sub tendsto_id
          simpa using this.mono_left nhdsWithin_le_nhds
        exact hc.tendsto.comp hm
      have hgpi : Tendsto (fun ε => g (Real.pi - ε) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (g Real.pi ^ 2)) := by
        have hc := (hg_cont Real.pi (right_mem_Icc.mpr Real.pi_pos.le)).pow 2
        have hm : Tendsto (fun ε : ℝ => Real.pi - ε) (𝓝[>] (0 : ℝ))
            (𝓝[Icc (0 : ℝ) Real.pi] Real.pi) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have : Tendsto (fun ε : ℝ => Real.pi - ε) (𝓝 (0 : ℝ)) (𝓝 (Real.pi - 0)) :=
              tendsto_const_nhds.sub tendsto_id
            simpa using this.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
            exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
        exact hc.tendsto.comp hm
      exact hbf.mul hgpi
    have h2 : Tendsto (fun ε => bartaFlux z a b ε * g ε ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (bartaFlux z a b 0 * g 0 ^ 2)) := by
      have hbf : Tendsto (fun ε => bartaFlux z a b ε) (𝓝[>] (0 : ℝ)) (𝓝 (bartaFlux z a b 0)) :=
        (continuous_bartaFlux z a b).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hg0 : Tendsto (fun ε => g ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (g 0 ^ 2)) := by
        have hc := (hg_cont 0 (left_mem_Icc.mpr Real.pi_pos.le)).pow 2
        have hm : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝[Icc (0 : ℝ) Real.pi] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
          exact ⟨le_of_lt hε.1, le_of_lt hε.2⟩
        exact hc.tendsto.comp hm
      exact hbf.mul hg0
    simpa [B, bartaFlux_pi, bartaFlux_zero] using h1.sub h2
  have hLHS_tendsto :
      Tendsto (fun ε => lam * (∫ θ in ε..(Real.pi - ε), vmfWeight z θ * g θ ^ 2) + B ε)
        (𝓝[>] (0 : ℝ))
        (𝓝 (lam * (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * g θ ^ 2))) := by
    simpa using ((tendsto_intervalIntegral_subinterval hL_int).const_mul lam).add hB_tendsto
  have hRHS_tendsto :
      Tendsto (fun ε => ∫ θ in ε..(Real.pi - ε),
          vmfWeight z θ * (g' θ ^ 2 + ((l * (l + 1) : ℕ) : ℝ) / Real.sin θ ^ 2 * g θ ^ 2))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ θ in (0 : ℝ)..Real.pi,
          vmfWeight z θ * (g' θ ^ 2 + ((l * (l + 1) : ℕ) : ℝ) / Real.sin θ ^ 2 * g θ ^ 2))) :=
    tendsto_intervalIntegral_subinterval hR_int
  refine le_of_tendsto_of_tendsto hLHS_tendsto hRHS_tendsto ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε
  have hsub : Icc ε (Real.pi - ε) ⊆ Icc (0 : ℝ) Real.pi :=
    fun θ hθ => ⟨by linarith [hε.1, hθ.1], by linarith [hε.1, hθ.2]⟩
  have hsub_oo : Icc ε (Real.pi - ε) ⊆ Ioo (0 : ℝ) Real.pi :=
    fun θ hθ => ⟨by linarith [hε.1, hθ.1], by linarith [hε.1, hθ.2]⟩
  have hle : ε ≤ Real.pi - ε := by linarith [hε.2]
  have hpic := picone_ibp_subinterval z a b hε.1 hε.2
    (hg_cont.mono hsub) (hg'_cont.mono hsub) (fun θ hθ => hg_deriv θ (hsub_oo hθ))
  have hpot_le :
      lam * (∫ θ in ε..(Real.pi - ε), vmfWeight z θ * g θ ^ 2) ≤
        ∫ θ in ε..(Real.pi - ε), vmfWeight z θ * bartaPot1 z a b (Real.cos θ) * g θ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    have h1_int : IntervalIntegrable (fun θ => lam * (vmfWeight z θ * g θ ^ 2))
        volume ε (Real.pi - ε) :=
      ((continuousOn_const.mul ((continuous_vmfWeight z).continuousOn.mul
        ((hg_cont.mono hsub).pow 2))).intervalIntegrable_of_Icc hle)
    have h2_int : IntervalIntegrable
        (fun θ => vmfWeight z θ * bartaPot1 z a b (Real.cos θ) * g θ ^ 2)
        volume ε (Real.pi - ε) := by
      have hp : Continuous (fun θ => vmfWeight z θ * bartaPot1 z a b (Real.cos θ)) := by
        unfold vmfWeight bartaPot1; fun_prop
      exact (hp.continuousOn.mul ((hg_cont.mono hsub).pow 2)).intervalIntegrable_of_Icc hle
    refine intervalIntegral.integral_mono_on hle h1_int h2_int fun θ _ => ?_
    have hcos : Real.cos θ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have hp := hpot (Real.cos θ) hcos
    have hw : 0 ≤ vmfWeight z θ * g θ ^ 2 := mul_nonneg (vmfWeight_nonneg z θ) (sq_nonneg _)
    nlinarith
  have hcent_le :
      (∫ θ in ε..(Real.pi - ε), vmfWeight z θ * (g' θ ^ 2 + (2 / Real.sin θ ^ 2) * g θ ^ 2)) ≤
        ∫ θ in ε..(Real.pi - ε),
          vmfWeight z θ * (g' θ ^ 2 + ((l * (l + 1) : ℕ) : ℝ) / Real.sin θ ^ 2 * g θ ^ 2) := by
    have h1_int : IntervalIntegrable
        (fun θ => vmfWeight z θ * (g' θ ^ 2 + (2 / Real.sin θ ^ 2) * g θ ^ 2))
        volume ε (Real.pi - ε) :=
      (vmf_centrifugal_integrable z 2 hg_cont hg'_cont).mono_set
        (uIcc_subset_uIcc
          (by rw [uIcc_of_le Real.pi_pos.le]; exact ⟨le_of_lt hε.1, by linarith [hε.2, Real.pi_pos]⟩)
          (by rw [uIcc_of_le Real.pi_pos.le]; exact ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩))
    have h2_int : IntervalIntegrable
        (fun θ => vmfWeight z θ * (g' θ ^ 2 + ((l * (l + 1) : ℕ) : ℝ) / Real.sin θ ^ 2 * g θ ^ 2))
        volume ε (Real.pi - ε) :=
      hR_int.mono_set
        (uIcc_subset_uIcc
          (by rw [uIcc_of_le Real.pi_pos.le]; exact ⟨le_of_lt hε.1, by linarith [hε.2, Real.pi_pos]⟩)
          (by rw [uIcc_of_le Real.pi_pos.le]; exact ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩))
    refine intervalIntegral.integral_mono_on hle h1_int h2_int fun θ _ => ?_
    have hsin_sq : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
    have hdiv : 2 / Real.sin θ ^ 2 ≤ ((l * (l + 1) : ℕ) : ℝ) / Real.sin θ ^ 2 :=
      div_le_div_of_nonneg_right hl2 hsin_sq
    have hw : 0 ≤ vmfWeight z θ := vmfWeight_nonneg z θ
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv (sq_nonneg (g θ)))) hw
  dsimp only [B]
  linarith

/-- **Exact Non-Zonal (`l ≥ 1`) Variational Poincaré Inequality (Uniform `λ₁ ≥ 3`, all `z : ℝ`):** -/
theorem vmf_nonzonal_poincare_ge_three (z : ℝ) {l : ℕ} (hl : 1 ≤ l)
    {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (0 : ℝ) Real.pi))
    (hg'_cont : ContinuousOn g' (Icc (0 : ℝ) Real.pi))
    (hg_deriv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt g (g' θ) θ) :
    3 * (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * g θ ^ 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi,
        vmfWeight z θ * (g' θ ^ 2 + ((l * (l + 1) : ℕ) : ℝ) / Real.sin θ ^ 2 * g θ ^ 2) :=
  vmf_nonzonal_poincare_of_bartaPot1 z (z / 5) 0 3 (bartaPot1_ge_three z) hl
    hg_cont hg'_cont hg_deriv

/-- **Exact All-`z` Non-Zonal (`l ≥ 1`) Variational Poincaré Inequality (`λ₁ ≥ max(3, z - 3/2)`):** -/
theorem vmf_nonzonal_poincare_all_z {z : ℝ} (hz : 0 ≤ z) {l : ℕ} (hl : 1 ≤ l)
    {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (0 : ℝ) Real.pi))
    (hg'_cont : ContinuousOn g' (Icc (0 : ℝ) Real.pi))
    (hg_deriv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt g (g' θ) θ) :
    max (3 : ℝ) (z - 3 / 2) * (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * g θ ^ 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi,
        vmfWeight z θ * (g' θ ^ 2 + ((l * (l + 1) : ℕ) : ℝ) / Real.sin θ ^ 2 * g θ ^ 2) := by
  have h1 := vmf_nonzonal_poincare_ge_three z hl hg_cont hg'_cont hg_deriv
  have h2 := vmf_nonzonal_poincare_of_bartaPot1 z (z / 5) (z / 5) (z - 3 / 2)
    (fun u hu => bartaPot1_ge_z_sub_three_halves hz hu) hl hg_cont hg'_cont hg_deriv
  rcases le_total (3 : ℝ) (z - 3 / 2) with hle | hle
  · rwa [max_eq_right hle]
  · rwa [max_eq_left hle]

end VariationalPicone

-- ============================================================================
-- Section 1.3: Exact Zonal (`l = 0`) Variational Poincaré Inequality (Integrated Flux)
-- ============================================================================

section ZonalIntegratedFlux

/-- Derivative of `vmfWeight z`: `w_z'(θ) = (2 sin θ cos θ - z sin³ θ) * exp(z cos θ)`. -/
noncomputable def vmfWeightDeriv (z θ : ℝ) : ℝ :=
  (2 * Real.sin θ * Real.cos θ - z * Real.sin θ ^ 3) * Real.exp (z * Real.cos θ)

lemma continuous_vmfWeightDeriv (z : ℝ) : Continuous (vmfWeightDeriv z) := by
  unfold vmfWeightDeriv; fun_prop

lemma hasDerivAt_vmfWeight (z θ : ℝ) :
    HasDerivAt (vmfWeight z) (vmfWeightDeriv z θ) θ := by
  have h1 : HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 2
  have h2 : HasDerivAt (fun t => Real.exp (z * Real.cos t))
      (Real.exp (z * Real.cos θ) * (z * (-Real.sin θ))) θ :=
    ((Real.hasDerivAt_cos θ).const_mul z).exp
  have hprod := h1.mul h2
  refine hprod.congr_deriv ?_
  unfold vmfWeightDeriv
  ring

/-- Second derivative of `vmfWeight z` (explicitly computed for the integrated-flux identity). -/
lemma hasDerivAt_vmfWeightDeriv (z θ : ℝ) :
    HasDerivAt (vmfWeightDeriv z)
      (((2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) - 3 * z * Real.sin θ ^ 2 * Real.cos θ) -
        z * Real.sin θ * (2 * Real.sin θ * Real.cos θ - z * Real.sin θ ^ 3)) *
        Real.exp (z * Real.cos θ)) θ := by
  have h1 : HasDerivAt (fun t => 2 * Real.sin t * Real.cos t)
      (2 * Real.cos θ * Real.cos θ + 2 * Real.sin θ * (-Real.sin θ)) θ :=
    ((Real.hasDerivAt_sin θ).const_mul 2).mul (Real.hasDerivAt_cos θ)
  have h2 : HasDerivAt (fun t => z * Real.sin t ^ 3)
      (z * (3 * Real.sin θ ^ 2 * Real.cos θ)) θ := by
    simpa using ((Real.hasDerivAt_sin θ).fun_pow 3).const_mul z
  have hexp : HasDerivAt (fun t => Real.exp (z * Real.cos t))
      (Real.exp (z * Real.cos θ) * (z * (-Real.sin θ))) θ :=
    ((Real.hasDerivAt_cos θ).const_mul z).exp
  have hprod := (h1.fun_sub h2).mul hexp
  refine hprod.congr_deriv ?_
  ring

/-- **Pointwise Integrated-Flux + Picone Identity for `l = 0` on `(0, π)`:**
    With `G = F / w_z` and `G' = f - (w_z' / w_z) * G`, we have:
    `w_z * f² - w_z * bartaPot0 z a b (cos θ) * G²`
    `= w_z * (G' - ψ * G)² + d/dθ ((w_z' + bartaFlux) * G²)`. -/
lemma pointwise_zonal_flux_picone (z a b θ f_val G_val : ℝ) (hsin : Real.sin θ ≠ 0) :
    let G'_val : ℝ := f_val - (vmfWeightDeriv z θ / vmfWeight z θ) * G_val
    let w'' : ℝ := ((2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) - 3 * z * Real.sin θ ^ 2 * Real.cos θ) -
        z * Real.sin θ * (2 * Real.sin θ * Real.cos θ - z * Real.sin θ ^ 3)) *
        Real.exp (z * Real.cos θ)
    let bf' : ℝ := (Real.cos θ ^ 2 - Real.sin θ ^ 2 -
        3 * Real.sin θ ^ 2 * Real.cos θ * (-a + b * Real.cos θ) +
        b * Real.sin θ ^ 4 -
        z * Real.sin θ ^ 2 * Real.cos θ +
        z * Real.sin θ ^ 4 * (-a + b * Real.cos θ)) * Real.exp (z * Real.cos θ)
    vmfWeight z θ * f_val ^ 2 - vmfWeight z θ * bartaPot0 z a b (Real.cos θ) * G_val ^ 2 =
      vmfWeight z θ * (G'_val - bartaLogDeriv a b θ * G_val) ^ 2 +
        ((w'' + bf') * G_val ^ 2 + (vmfWeightDeriv z θ + bartaFlux z a b θ) * (2 * G_val * G'_val)) := by
  intro G'_val w'' bf'
  have hw_ne : vmfWeight z θ ≠ 0 := by
    unfold vmfWeight
    exact mul_ne_zero (pow_ne_zero 2 hsin) (ne_of_gt (Real.exp_pos _))
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h1c : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith
  have hstep1 :
      vmfWeight z θ * f_val ^ 2 =
        vmfWeight z θ * (G'_val ^ 2 + (2 / Real.sin θ ^ 2 + z * Real.cos θ) * G_val ^ 2) +
          (w'' * G_val ^ 2 + vmfWeightDeriv z θ * (2 * G_val * G'_val)) := by
    dsimp only [G'_val, w'', vmfWeight, vmfWeightDeriv]
    field_simp [hsin, ne_of_gt (Real.exp_pos (z * Real.cos θ))]
    nlinarith [hsc]
  have hstep2 := pointwise_picone_identity z a b θ G_val G'_val hsin
  have hpot0 : bartaPot0 z a b (Real.cos θ) = bartaPot1 z a b (Real.cos θ) + z * Real.cos θ := by
    unfold bartaPot0 bartaPot1; ring
  rw [hpot0]
  dsimp only [bf']
  linarith

/-- Near `θ = 0`, `|F(θ)| ≤ (M * exp |z| / 3) * θ³` for `F(θ) = ∫_0^θ w_z * f` with `|f| ≤ M`. -/
lemma abs_flux_le_cube_near_zero (z M : ℝ) (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) Real.pi))
    (hf_bdd : ∀ t ∈ Icc (0 : ℝ) Real.pi, |f t| ≤ M)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    |∫ t in (0 : ℝ)..θ, vmfWeight z t * f t| ≤ (M * Real.exp |z| / 3) * θ ^ 3 := by
  have hsub : Icc (0 : ℝ) θ ⊆ Icc (0 : ℝ) Real.pi := fun t ht => ⟨ht.1, le_trans ht.2 hθpi⟩
  have hcont : ContinuousOn (fun t => vmfWeight z t * f t) (Icc (0 : ℝ) θ) :=
    (continuous_vmfWeight z).continuousOn.mul (hf_cont.mono hsub)
  have h1 : |∫ t in (0 : ℝ)..θ, vmfWeight z t * f t| ≤
      ∫ t in (0 : ℝ)..θ, |vmfWeight z t * f t| :=
    intervalIntegral.abs_integral_le_integral_abs hθ0
  have h2 : (∫ t in (0 : ℝ)..θ, |vmfWeight z t * f t|) ≤
      ∫ t in (0 : ℝ)..θ, (M * Real.exp |z|) * t ^ 2 := by
    refine intervalIntegral.integral_mono_on hθ0
      (hcont.abs.intervalIntegrable_of_Icc hθ0)
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 θ) ?_
    intro t ht
    rw [abs_mul, abs_of_nonneg (vmfWeight_nonneg z t)]
    have hft : |f t| ≤ M := hf_bdd t (hsub ht)
    have hsin : Real.sin t ^ 2 ≤ t ^ 2 := by
      have hs0 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (le_trans ht.2 hθpi)
      have hsl : Real.sin t ≤ t := Real.sin_le ht.1
      nlinarith
    have hexp : Real.exp (z * Real.cos t) ≤ Real.exp |z| := by
      refine Real.exp_le_exp.mpr ?_
      calc z * Real.cos t ≤ |z * Real.cos t| := le_abs_self _
        _ = |z| * |Real.cos t| := abs_mul z (Real.cos t)
        _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg z)
        _ = |z| := mul_one _
    have hw : vmfWeight z t ≤ Real.exp |z| * t ^ 2 := by
      unfold vmfWeight
      nlinarith [Real.exp_pos (z * Real.cos t), sq_nonneg (Real.sin t), sq_nonneg t]
    nlinarith [vmfWeight_nonneg z t, Real.exp_pos |z|, sq_nonneg t]
  have h3 : (∫ t in (0 : ℝ)..θ, (M * Real.exp |z|) * t ^ 2) = (M * Real.exp |z| / 3) * θ ^ 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  linarith

/-- Near `θ = π`, `|F(θ)| ≤ (M * exp |z| / 3) * (π - θ)³` when `F(π) = 0`. -/
lemma abs_flux_le_cube_near_pi (z M : ℝ) (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) Real.pi))
    (hf_bdd : ∀ t ∈ Icc (0 : ℝ) Real.pi, |f t| ≤ M)
    (hmean : ∫ t in (0 : ℝ)..Real.pi, vmfWeight z t * f t = 0)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    |∫ t in (0 : ℝ)..θ, vmfWeight z t * f t| ≤ (M * Real.exp |z| / 3) * (Real.pi - θ) ^ 3 := by
  have hint_full : IntervalIntegrable (fun t => vmfWeight z t * f t) volume 0 Real.pi :=
    ((continuous_vmfWeight z).continuousOn.mul hf_cont).intervalIntegrable_of_Icc Real.pi_pos.le
  have hint1 : IntervalIntegrable (fun t => vmfWeight z t * f t) volume 0 θ :=
    hint_full.mono_set (uIcc_subset_uIcc left_mem_uIcc (by
      rw [uIcc_of_le Real.pi_pos.le]; exact ⟨hθ0, hθpi⟩))
  have hint2 : IntervalIntegrable (fun t => vmfWeight z t * f t) volume θ Real.pi :=
    hint_full.mono_set (uIcc_subset_uIcc (by
      rw [uIcc_of_le Real.pi_pos.le]; exact ⟨hθ0, hθpi⟩) right_mem_uIcc)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have heq : (∫ t in (0 : ℝ)..θ, vmfWeight z t * f t) =
      -(∫ t in θ..Real.pi, vmfWeight z t * f t) := by linarith
  rw [heq, abs_neg]
  have h1 : |∫ t in θ..Real.pi, vmfWeight z t * f t| ≤
      ∫ t in θ..Real.pi, |vmfWeight z t * f t| :=
    intervalIntegral.abs_integral_le_integral_abs hθpi
  have hsub : Icc θ Real.pi ⊆ Icc (0 : ℝ) Real.pi := fun t ht => ⟨le_trans hθ0 ht.1, ht.2⟩
  have hcont2 : ContinuousOn (fun t => vmfWeight z t * f t) (Icc θ Real.pi) :=
    (continuous_vmfWeight z).continuousOn.mul (hf_cont.mono hsub)
  have h2 : (∫ t in θ..Real.pi, |vmfWeight z t * f t|) ≤
      ∫ t in θ..Real.pi, (M * Real.exp |z|) * (Real.pi - t) ^ 2 := by
    refine intervalIntegral.integral_mono_on hθpi
      (hcont2.abs.intervalIntegrable_of_Icc hθpi)
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable θ Real.pi) ?_
    intro t ht
    rw [abs_mul, abs_of_nonneg (vmfWeight_nonneg z t)]
    have hft : |f t| ≤ M := hf_bdd t (hsub ht)
    have hsin : Real.sin t ^ 2 ≤ (Real.pi - t) ^ 2 := by
      have hs0 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi (le_trans hθ0 ht.1) ht.2
      have hsl : Real.sin t ≤ Real.pi - t := by
        rw [← Real.sin_pi_sub]
        exact Real.sin_le (by linarith [ht.2])
      nlinarith
    have hexp : Real.exp (z * Real.cos t) ≤ Real.exp |z| := by
      refine Real.exp_le_exp.mpr ?_
      calc z * Real.cos t ≤ |z * Real.cos t| := le_abs_self _
        _ = |z| * |Real.cos t| := abs_mul z (Real.cos t)
        _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg z)
        _ = |z| := mul_one _
    have hw : vmfWeight z t ≤ Real.exp |z| * (Real.pi - t) ^ 2 := by
      unfold vmfWeight
      nlinarith [Real.exp_pos (z * Real.cos t), sq_nonneg (Real.sin t), sq_nonneg (Real.pi - t)]
    nlinarith [vmfWeight_nonneg z t, Real.exp_pos |z|, sq_nonneg (Real.pi - t)]
  have h3 : (∫ t in θ..Real.pi, (M * Real.exp |z|) * (Real.pi - t) ^ 2) =
      (M * Real.exp |z| / 3) * (Real.pi - θ) ^ 3 := by
    have hd : ∀ t ∈ uIcc θ Real.pi,
        HasDerivAt (fun s => -(M * Real.exp |z| / 3) * (Real.pi - s) ^ 3)
          ((M * Real.exp |z|) * (Real.pi - t) ^ 2) t := by
      intro t _
      have hsub_d : HasDerivAt (fun s => Real.pi - s) (-1) t := by
        simpa using (hasDerivAt_const t Real.pi).fun_sub (hasDerivAt_id t)
      have hpow_d := hsub_d.fun_pow 3
      have hmul_d := hpow_d.const_mul (-(M * Real.exp |z| / 3))
      exact hmul_d.congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable θ Real.pi)
    rw [hftc]
    ring
  linarith

/-- Generic zonal (`l = 0`) variational Poincaré inequality (ZERO eigenfunction assumption!)
    from any positive Barta–Picone potential lower bound `∀ u ∈ [-1, 1], lam ≤ bartaPot0 z a b u`. -/
theorem vmf_radial_poincare_of_bartaPot0 (z a b lam : ℝ) (hlam : 0 < lam)
    (hpot : ∀ u ∈ Icc (-1 : ℝ) 1, lam ≤ bartaPot0 z a b u)
    {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) Real.pi))
    (hf'_cont : ContinuousOn f' (Icc (0 : ℝ) Real.pi))
    (hf_deriv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt f (f' θ) θ)
    (hmean : ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * f θ = 0) :
    lam * (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * f θ ^ 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * f' θ ^ 2 := by
  let F : ℝ → ℝ := fun θ => ∫ t in (0 : ℝ)..θ, vmfWeight z t * f t
  let G : ℝ → ℝ := fun θ => F θ / vmfWeight z θ
  let B : ℝ → ℝ := fun θ => (vmfWeightDeriv z θ + bartaFlux z a b θ) * G θ ^ 2
  have hwf_cont : ContinuousOn (fun t => vmfWeight z t * f t) (Icc (0 : ℝ) Real.pi) :=
    (continuous_vmfWeight z).continuousOn.mul hf_cont
  have hwf_int : IntervalIntegrable (fun t => vmfWeight z t * f t) volume 0 Real.pi :=
    hwf_cont.intervalIntegrable_of_Icc Real.pi_pos.le
  have hF_deriv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt F (vmfWeight z θ * f θ) θ := by
    intro θ hθ
    have hint : IntervalIntegrable (fun t => vmfWeight z t * f t) volume 0 θ :=
      hwf_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by
        rw [uIcc_of_le Real.pi_pos.le]; exact ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩))
    have hcont_at : ContinuousAt (fun t => vmfWeight z t * f t) θ :=
      hwf_cont.continuousAt (Icc_mem_nhds hθ.1 hθ.2)
    have hmeas : StronglyMeasurableAtFilter (fun t => vmfWeight z t * f t) (𝓝 θ) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hwf_cont.mono Ioo_subset_Icc_self) θ hθ
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
  -- Boundedness of `f` on compact `[0, π]`.
  obtain ⟨M, hM_bdd⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) Real.pi, |f t| ≤ M := by
    have hne : (Icc (0 : ℝ) Real.pi).Nonempty := ⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩
    obtain ⟨c, _, hc_max⟩ := isCompact_Icc.exists_isMaxOn hne hf_cont.abs
    exact ⟨|f c|, abs_nonneg _, fun t ht => hc_max ht⟩
  -- Key subinterval inequality on `[ε, π - ε]` with `∫ w_z G²` cancelled!
  have hsub_ineq : ∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
      lam * (∫ θ in ε..(Real.pi - ε), vmfWeight z θ * f θ ^ 2) ≤
        lam * (2 * (F (Real.pi - ε) * f (Real.pi - ε) - F ε * f ε) -
          (B (Real.pi - ε) - B ε)) +
        ∫ θ in ε..(Real.pi - ε), vmfWeight z θ * f' θ ^ 2 := by
    intro ε hε0 hεpi
    have hle : ε ≤ Real.pi - ε := by linarith
    have hsub : Icc ε (Real.pi - ε) ⊆ Icc (0 : ℝ) Real.pi :=
      fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hsub_oo : Icc ε (Real.pi - ε) ⊆ Ioo (0 : ℝ) Real.pi :=
      fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hsin_ne : ∀ θ ∈ Icc ε (Real.pi - ε), Real.sin θ ≠ 0 :=
      fun θ hθ => ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (hsub_oo hθ).1 (hsub_oo hθ).2)
    have hw_ne : ∀ θ ∈ Icc ε (Real.pi - ε), vmfWeight z θ ≠ 0 :=
      fun θ hθ => ne_of_gt (vmfWeight_pos z (hsub_oo hθ))
    let G' : ℝ → ℝ := fun θ => f θ - (vmfWeightDeriv z θ / vmfWeight z θ) * G θ
    have hF_cont_sub : ContinuousOn F (Icc ε (Real.pi - ε)) :=
      fun θ hθ => (hF_deriv θ (hsub_oo hθ)).continuousAt.continuousWithinAt
    have hG_deriv : ∀ θ ∈ Icc ε (Real.pi - ε), HasDerivAt G (G' θ) θ := by
      intro θ hθ
      have hd := (hF_deriv θ (hsub_oo hθ)).div (hasDerivAt_vmfWeight z θ) (hw_ne θ hθ)
      refine hd.congr_deriv ?_
      dsimp only [G', G]
      field_simp [hw_ne θ hθ]
    have hG_cont : ContinuousOn G (Icc ε (Real.pi - ε)) :=
      fun θ hθ => (hG_deriv θ hθ).continuousAt.continuousWithinAt
    have hG'_cont : ContinuousOn G' (Icc ε (Real.pi - ε)) :=
      (hf_cont.mono hsub).sub
        (((continuous_vmfWeightDeriv z).continuousOn.div
          (continuous_vmfWeight z).continuousOn hw_ne).mul hG_cont)
    -- Step A: Integrated-flux + Picone bound `lam * ∫ w_z G² + (B(π-ε) - B(ε)) ≤ ∫ w_z f²`.
    let DB : ℝ → ℝ := fun θ =>
      (((2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) - 3 * z * Real.sin θ ^ 2 * Real.cos θ) -
          z * Real.sin θ * (2 * Real.sin θ * Real.cos θ - z * Real.sin θ ^ 3)) *
          Real.exp (z * Real.cos θ) +
        (Real.cos θ ^ 2 - Real.sin θ ^ 2 -
          3 * Real.sin θ ^ 2 * Real.cos θ * (-a + b * Real.cos θ) +
          b * Real.sin θ ^ 4 -
          z * Real.sin θ ^ 2 * Real.cos θ +
          z * Real.sin θ ^ 4 * (-a + b * Real.cos θ)) * Real.exp (z * Real.cos θ)) * G θ ^ 2 +
      (vmfWeightDeriv z θ + bartaFlux z a b θ) * (2 * G θ * G' θ)
    have hB_deriv : ∀ θ ∈ uIcc ε (Real.pi - ε), HasDerivAt B (DB θ) θ := by
      intro θ hθ
      rw [uIcc_of_le hle] at hθ
      have h1 := (hasDerivAt_vmfWeightDeriv z θ).add (hasDerivAt_bartaFlux z a b θ)
      have h2 : HasDerivAt (fun t => G t ^ 2) (2 * G θ * G' θ) θ :=
        ((hG_deriv θ hθ).pow 2).congr_deriv (by ring)
      exact h1.mul h2
    have hDB_cont : ContinuousOn DB (Icc ε (Real.pi - ε)) := by
      have hc1 : Continuous (fun θ =>
          (((2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) - 3 * z * Real.sin θ ^ 2 * Real.cos θ) -
            z * Real.sin θ * (2 * Real.sin θ * Real.cos θ - z * Real.sin θ ^ 3)) *
            Real.exp (z * Real.cos θ) +
          (Real.cos θ ^ 2 - Real.sin θ ^ 2 -
            3 * Real.sin θ ^ 2 * Real.cos θ * (-a + b * Real.cos θ) +
            b * Real.sin θ ^ 4 -
            z * Real.sin θ ^ 2 * Real.cos θ +
            z * Real.sin θ ^ 4 * (-a + b * Real.cos θ)) * Real.exp (z * Real.cos θ))) := by
        fun_prop
      have hc2 : Continuous (fun θ => vmfWeightDeriv z θ + bartaFlux z a b θ) :=
        (continuous_vmfWeightDeriv z).add (continuous_bartaFlux z a b)
      exact (hc1.continuousOn.mul (hG_cont.pow 2)).add
        (hc2.continuousOn.mul ((continuousOn_const.mul hG_cont).mul hG'_cont))
    have hDB_int : IntervalIntegrable DB volume ε (Real.pi - ε) :=
      hDB_cont.intervalIntegrable_of_Icc hle
    have hftc_B : ∫ θ in ε..(Real.pi - ε), DB θ = B (Real.pi - ε) - B ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv hDB_int
    have hwG2_int : IntervalIntegrable (fun θ => vmfWeight z θ * G θ ^ 2) volume ε (Real.pi - ε) :=
      ((continuous_vmfWeight z).continuousOn.mul (hG_cont.pow 2)).intervalIntegrable_of_Icc hle
    have hwf2_int : IntervalIntegrable (fun θ => vmfWeight z θ * f θ ^ 2) volume ε (Real.pi - ε) :=
      ((continuous_vmfWeight z).continuousOn.mul ((hf_cont.mono hsub).pow 2)).intervalIntegrable_of_Icc hle
    have hwf'2_int : IntervalIntegrable (fun θ => vmfWeight z θ * f' θ ^ 2) volume ε (Real.pi - ε) :=
      ((continuous_vmfWeight z).continuousOn.mul ((hf'_cont.mono hsub).pow 2)).intervalIntegrable_of_Icc hle
    have hStepA :
        lam * (∫ θ in ε..(Real.pi - ε), vmfWeight z θ * G θ ^ 2) + (B (Real.pi - ε) - B ε) ≤
          ∫ θ in ε..(Real.pi - ε), vmfWeight z θ * f θ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul, ← hftc_B,
          ← intervalIntegral.integral_add (hwG2_int.const_mul lam) hDB_int]
      refine intervalIntegral.integral_mono_on hle
        ((hwG2_int.const_mul lam).add hDB_int) hwf2_int ?_
      intro θ hθ
      have hid := pointwise_zonal_flux_picone z a b θ (f θ) (G θ) (hsin_ne θ hθ)
      have hcos : Real.cos θ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      have hp := hpot (Real.cos θ) hcos
      have hwG : 0 ≤ vmfWeight z θ * G θ ^ 2 := mul_nonneg (vmfWeight_nonneg z θ) (sq_nonneg _)
      have hsq : 0 ≤ vmfWeight z θ * (G' θ - bartaLogDeriv a b θ * G θ) ^ 2 :=
        mul_nonneg (vmfWeight_nonneg z θ) (sq_nonneg _)
      dsimp only [DB, G'] at hid ⊢
      nlinarith
    -- Step B: IBP on `F * f` + Young's inequality with parameter `lam`.
    have hFf_deriv : ∀ θ ∈ uIcc ε (Real.pi - ε),
        HasDerivAt (fun t => F t * f t) (vmfWeight z θ * f θ ^ 2 + F θ * f' θ) θ := by
      intro θ hθ
      rw [uIcc_of_le hle] at hθ
      have hd := (hF_deriv θ (hsub_oo hθ)).mul (hf_deriv θ (hsub_oo hθ))
      exact hd.congr_deriv (by ring)
    have hFf'_int : IntervalIntegrable (fun θ => F θ * f' θ) volume ε (Real.pi - ε) :=
      (hF_cont_sub.mul (hf'_cont.mono hsub)).intervalIntegrable_of_Icc hle
    have hftc_Ff :
        (∫ θ in ε..(Real.pi - ε), vmfWeight z θ * f θ ^ 2) +
          (∫ θ in ε..(Real.pi - ε), F θ * f' θ) =
        F (Real.pi - ε) * f (Real.pi - ε) - F ε * f ε := by
      rw [← intervalIntegral.integral_add hwf2_int hFf'_int]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hFf_deriv (hwf2_int.add hFf'_int)
    have hYoung :
        -(∫ θ in ε..(Real.pi - ε), F θ * f' θ) ≤
          (lam / 2) * (∫ θ in ε..(Real.pi - ε), vmfWeight z θ * G θ ^ 2) +
            (1 / (2 * lam)) * (∫ θ in ε..(Real.pi - ε), vmfWeight z θ * f' θ ^ 2) := by
      rw [← intervalIntegral.integral_neg,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hwG2_int.const_mul (lam / 2))
            (hwf'2_int.const_mul (1 / (2 * lam)))]
      refine intervalIntegral.integral_mono_on hle hFf'_int.neg
        ((hwG2_int.const_mul (lam / 2)).add (hwf'2_int.const_mul (1 / (2 * lam)))) ?_
      intro θ hθ
      have hFG : F θ = vmfWeight z θ * G θ := by
        dsimp only [G]
        exact (mul_div_cancel₀ (F θ) (hw_ne θ hθ)).symm
      rw [hFG]
      have hw : 0 ≤ vmfWeight z θ := vmfWeight_nonneg z θ
      have hsq : 0 ≤ (lam * G θ + f' θ) ^ 2 := sq_nonneg _
      have hpt : -(G θ * f' θ) ≤ (lam / 2) * G θ ^ 2 + (1 / (2 * lam)) * f' θ ^ 2 := by
        have hmul : 0 ≤ (1 / (2 * lam)) * (lam * G θ + f' θ) ^ 2 :=
          mul_nonneg (by positivity) hsq
        have hexp : (1 / (2 * lam)) * (lam * G θ + f' θ) ^ 2 =
            (lam / 2) * G θ ^ 2 + G θ * f' θ + (1 / (2 * lam)) * f' θ ^ 2 := by
          field_simp [ne_of_gt hlam]
          ring
        linarith
      nlinarith
    -- Combine Step A and Step B: `∫ w_z G²` cancels completely!
    have hStepB :
        ∫ θ in ε..(Real.pi - ε), vmfWeight z θ * f θ ^ 2 ≤
          (F (Real.pi - ε) * f (Real.pi - ε) - F ε * f ε) +
          (lam / 2) * (∫ θ in ε..(Real.pi - ε), vmfWeight z θ * G θ ^ 2) +
          (1 / (2 * lam)) * (∫ θ in ε..(Real.pi - ε), vmfWeight z θ * f' θ ^ 2) := by
      linarith
    have h2inv : 2 * (1 / (2 * lam)) = 1 / lam := by
      field_simp [ne_of_gt hlam]
    have hcomb :
        ∫ θ in ε..(Real.pi - ε), vmfWeight z θ * f θ ^ 2 ≤
          2 * (F (Real.pi - ε) * f (Real.pi - ε) - F ε * f ε) -
            (B (Real.pi - ε) - B ε) +
          (1 / lam) * (∫ θ in ε..(Real.pi - ε), vmfWeight z θ * f' θ ^ 2) := by
      rw [← h2inv]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hlam.le
    have hcancel : lam * ((1 / lam) * ∫ θ in ε..(Real.pi - ε), vmfWeight z θ * f' θ ^ 2) =
        ∫ θ in ε..(Real.pi - ε), vmfWeight z θ * f' θ ^ 2 := by
      field_simp [ne_of_gt hlam]
    linarith
  -- Now pass `ε → 0⁺`!
  -- Boundary term 1: `F(π - ε) * f(π - ε) - F(ε) * f(ε) → 0`.
  have hFf_zero : Tendsto (fun ε => F ε * f ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have h0 : Tendsto (fun ε : ℝ => ((M * Real.exp |z| / 3) * M) * ε ^ 3) (𝓝[>] (0 : ℝ))
          (𝓝 (((M * Real.exp |z| / 3) * M) * (0 : ℝ) ^ 3)) :=
        ((tendsto_id.pow 3).const_mul _).mono_left nhdsWithin_le_nhds
      simpa using h0)
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    rw [Real.norm_eq_abs, abs_mul]
    have hF := abs_flux_le_cube_near_zero z M hM_bdd.1 hf_cont hM_bdd.2 hε.1.le hε.2.le
    have hf := hM_bdd.2 ε ⟨hε.1.le, hε.2.le⟩
    nlinarith [abs_nonneg (F ε), abs_nonneg (f ε), hM_bdd.1, Real.exp_pos |z|]
  have hFf_pi : Tendsto (fun ε => F (Real.pi - ε) * f (Real.pi - ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have h0 : Tendsto (fun ε : ℝ => ((M * Real.exp |z| / 3) * M) * ε ^ 3) (𝓝[>] (0 : ℝ))
          (𝓝 (((M * Real.exp |z| / 3) * M) * (0 : ℝ) ^ 3)) :=
        ((tendsto_id.pow 3).const_mul _).mono_left nhdsWithin_le_nhds
      simpa using h0)
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    rw [Real.norm_eq_abs, abs_mul]
    have hF := abs_flux_le_cube_near_pi z M hM_bdd.1 hf_cont hM_bdd.2 hmean
      (θ := Real.pi - ε) (by linarith [hε.2]) (by linarith [hε.1])
    have hpi_sub : Real.pi - (Real.pi - ε) = ε := by ring
    rw [hpi_sub] at hF
    have hf := hM_bdd.2 (Real.pi - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩
    nlinarith [abs_nonneg (F (Real.pi - ε)), abs_nonneg (f (Real.pi - ε)), hM_bdd.1, Real.exp_pos |z|]
  -- Boundary term 2: `B(ε) → 0` and `B(π - ε) → 0` (since `|B(θ)| = O(θ³)` / `O((π - θ)³)`).
  set C_coef : ℝ := (3 + |z| + |a| + |b|) * Real.exp |z|
  have hcoef_bdd : ∀ θ : ℝ,
      |vmfWeightDeriv z θ + bartaFlux z a b θ| ≤ C_coef * |Real.sin θ| := by
    intro θ
    have hrew : vmfWeightDeriv z θ + bartaFlux z a b θ =
        Real.sin θ * ((3 * Real.cos θ - z * Real.sin θ ^ 2 -
          Real.sin θ ^ 2 * (-a + b * Real.cos θ)) * Real.exp (z * Real.cos θ)) := by
      unfold vmfWeightDeriv bartaFlux; ring
    rw [hrew, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |3 * Real.cos θ - z * Real.sin θ ^ 2 - Real.sin θ ^ 2 * (-a + b * Real.cos θ)| ≤
        3 + |z| + |a| + |b| := by
      have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      have hs0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
      have hab : |-a + b * Real.cos θ| ≤ |a| + |b| := by
        calc |-a + b * Real.cos θ| ≤ |-a| + |b * Real.cos θ| := abs_add_le _ _
          _ = |a| + |b| * |Real.cos θ| := by rw [abs_neg, abs_mul]
          _ ≤ |a| + |b| * 1 := by gcongr
          _ = |a| + |b| := by ring
      calc |3 * Real.cos θ - z * Real.sin θ ^ 2 - Real.sin θ ^ 2 * (-a + b * Real.cos θ)|
          ≤ |3 * Real.cos θ - z * Real.sin θ ^ 2| + |Real.sin θ ^ 2 * (-a + b * Real.cos θ)| :=
            abs_sub _ _
        _ ≤ (|3 * Real.cos θ| + |z * Real.sin θ ^ 2|) + |Real.sin θ ^ 2 * (-a + b * Real.cos θ)| := by
            gcongr; exact abs_sub _ _
        _ = 3 * |Real.cos θ| + |z| * Real.sin θ ^ 2 + Real.sin θ ^ 2 * |-a + b * Real.cos θ| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
                abs_of_nonneg hs0]
        _ ≤ 3 * 1 + |z| * 1 + 1 * (|a| + |b|) := by
            nlinarith [abs_nonneg z, abs_nonneg a, abs_nonneg b]
        _ = 3 + |z| + |a| + |b| := by ring
    have hexp : Real.exp (z * Real.cos θ) ≤ Real.exp |z| := by
      refine Real.exp_le_exp.mpr ?_
      calc z * Real.cos θ ≤ |z * Real.cos θ| := le_abs_self _
        _ = |z| * |Real.cos θ| := abs_mul z (Real.cos θ)
        _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg z)
        _ = |z| := mul_one _
    have hprod : |3 * Real.cos θ - z * Real.sin θ ^ 2 - Real.sin θ ^ 2 * (-a + b * Real.cos θ)| *
        Real.exp (z * Real.cos θ) ≤ C_coef := by
      dsimp only [C_coef]
      exact mul_le_mul h1 hexp (Real.exp_pos _).le (by linarith [abs_nonneg z, abs_nonneg a, abs_nonneg b])
    nlinarith [abs_nonneg (Real.sin θ)]
  set K_B : ℝ := C_coef * ((M * Real.exp |z| / 3) * (Real.pi ^ 2 / 4) * Real.exp |z|) ^ 2
  have hB_zero : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have h0 : Tendsto (fun ε : ℝ => K_B * ε ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 (K_B * (0 : ℝ) ^ 3)) :=
        ((tendsto_id.pow 3).const_mul K_B).mono_left nhdsWithin_le_nhds
      simpa using h0)
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε
    rw [Real.norm_eq_abs]
    dsimp only [B]
    rw [abs_mul, abs_sq]
    have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2, Real.pi_pos])
    have hsin_le : |Real.sin ε| ≤ ε := by
      rw [abs_of_pos hsin_pos]; exact Real.sin_le hε.1.le
    have hsin_ge : (2 / Real.pi) * ε ≤ Real.sin ε := Real.mul_le_sin hε.1.le hε.2.le
    have hw_ge : ((4 / Real.pi ^ 2) * Real.exp (-|z|)) * ε ^ 2 ≤ vmfWeight z ε := by
      unfold vmfWeight
      have hsq : (4 / Real.pi ^ 2) * ε ^ 2 ≤ Real.sin ε ^ 2 := by
        have h0 : 0 ≤ (2 / Real.pi) * ε := by have := Real.pi_pos; have := hε.1; positivity
        have h2 : ((2 / Real.pi) * ε) ^ 2 ≤ Real.sin ε ^ 2 := by nlinarith
        have heq : ((2 / Real.pi) * ε) ^ 2 = (4 / Real.pi ^ 2) * ε ^ 2 := by ring
        linarith
      have hexp : Real.exp (-|z|) ≤ Real.exp (z * Real.cos ε) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : -(z * Real.cos ε) ≤ |z| := by
          calc -(z * Real.cos ε) ≤ |z * Real.cos ε| := neg_le_abs _
            _ = |z| * |Real.cos ε| := abs_mul z (Real.cos ε)
            _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ε) (abs_nonneg z)
            _ = |z| := mul_one _
        linarith
      have hmul := mul_le_mul hsq hexp (Real.exp_pos _).le (sq_nonneg _)
      linarith
    have hF_le := abs_flux_le_cube_near_zero z M hM_bdd.1 hf_cont hM_bdd.2 (θ := ε)
      hε.1.le (by linarith [hε.2, Real.pi_pos])
    have hG_le : |G ε| ≤ ((M * Real.exp |z| / 3) * (Real.pi ^ 2 / 4) * Real.exp |z|) * ε := by
      dsimp only [G]
      rw [abs_div, abs_of_pos (vmfWeight_pos z ⟨hε.1, by linarith [hε.2, Real.pi_pos]⟩)]
      have hden_pos : 0 < ((4 / Real.pi ^ 2) * Real.exp (-|z|)) * ε ^ 2 := by
        have hε_pos := hε.1; have := Real.pi_pos; positivity
      have hnum_nn : 0 ≤ (M * Real.exp |z| / 3) * ε ^ 3 := by
        have hM0 := hM_bdd.1; have hε_pos := hε.1; positivity
      have hdiv : |F ε| / vmfWeight z ε ≤
          ((M * Real.exp |z| / 3) * ε ^ 3) / (((4 / Real.pi ^ 2) * Real.exp (-|z|)) * ε ^ 2) :=
        div_le_div₀ hnum_nn hF_le hden_pos hw_ge
      have hrew : ((M * Real.exp |z| / 3) * ε ^ 3) /
            (((4 / Real.pi ^ 2) * Real.exp (-|z|)) * ε ^ 2) =
          ((M * Real.exp |z| / 3) * (Real.pi ^ 2 / 4) * Real.exp |z|) * ε := by
        rw [Real.exp_neg]
        field_simp [ne_of_gt hε.1, Real.pi_ne_zero, ne_of_gt (Real.exp_pos |z|)]
      linarith
    have hC_nn : 0 ≤ C_coef := by
      dsimp only [C_coef]
      exact mul_nonneg (by linarith [abs_nonneg z, abs_nonneg a, abs_nonneg b]) (Real.exp_pos _).le
    have hcoef := le_trans (hcoef_bdd ε) (mul_le_mul_of_nonneg_left hsin_le hC_nn)
    have hG2_le : G ε ^ 2 ≤ (((M * Real.exp |z| / 3) * (Real.pi ^ 2 / 4) * Real.exp |z|) * ε) ^ 2 := by
      rw [← sq_abs (G ε)]
      nlinarith [abs_nonneg (G ε)]
    have hmul := mul_le_mul hcoef hG2_le (sq_nonneg _) (mul_nonneg hC_nn hε.1.le)
    calc |vmfWeightDeriv z ε + bartaFlux z a b ε| * G ε ^ 2
        ≤ (C_coef * ε) * (((M * Real.exp |z| / 3) * (Real.pi ^ 2 / 4) * Real.exp |z|) * ε) ^ 2 := hmul
      _ = K_B * ε ^ 3 := by dsimp only [K_B]; ring
  have hB_pi : Tendsto (fun ε => B (Real.pi - ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have h0 : Tendsto (fun ε : ℝ => K_B * ε ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 (K_B * (0 : ℝ) ^ 3)) :=
        ((tendsto_id.pow 3).const_mul K_B).mono_left nhdsWithin_le_nhds
      simpa using h0)
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε
    rw [Real.norm_eq_abs]
    dsimp only [B]
    rw [abs_mul, abs_sq]
    have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2, Real.pi_pos])
    have hsin_le : |Real.sin (Real.pi - ε)| ≤ ε := by
      rw [Real.sin_pi_sub, abs_of_pos hsin_pos]; exact Real.sin_le hε.1.le
    have hsin_ge : (2 / Real.pi) * ε ≤ Real.sin ε := Real.mul_le_sin hε.1.le hε.2.le
    have hw_ge : ((4 / Real.pi ^ 2) * Real.exp (-|z|)) * ε ^ 2 ≤ vmfWeight z (Real.pi - ε) := by
      unfold vmfWeight
      rw [Real.sin_pi_sub]
      have hsq : (4 / Real.pi ^ 2) * ε ^ 2 ≤ Real.sin ε ^ 2 := by
        have h0 : 0 ≤ (2 / Real.pi) * ε := by have := Real.pi_pos; have := hε.1; positivity
        have h2 : ((2 / Real.pi) * ε) ^ 2 ≤ Real.sin ε ^ 2 := by nlinarith
        have heq : ((2 / Real.pi) * ε) ^ 2 = (4 / Real.pi ^ 2) * ε ^ 2 := by ring
        linarith
      have hexp : Real.exp (-|z|) ≤ Real.exp (z * Real.cos (Real.pi - ε)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : -(z * Real.cos (Real.pi - ε)) ≤ |z| := by
          calc -(z * Real.cos (Real.pi - ε)) ≤ |z * Real.cos (Real.pi - ε)| := neg_le_abs _
            _ = |z| * |Real.cos (Real.pi - ε)| := abs_mul z _
            _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg z)
            _ = |z| := mul_one _
        linarith
      have hmul := mul_le_mul hsq hexp (Real.exp_pos _).le (sq_nonneg _)
      linarith
    have hF_le := abs_flux_le_cube_near_pi z M hM_bdd.1 hf_cont hM_bdd.2 hmean
      (θ := Real.pi - ε) (by linarith [hε.2, Real.pi_pos]) (by linarith [hε.1])
    have hpi_sub : Real.pi - (Real.pi - ε) = ε := by ring
    rw [hpi_sub] at hF_le
    have hG_le : |G (Real.pi - ε)| ≤
        ((M * Real.exp |z| / 3) * (Real.pi ^ 2 / 4) * Real.exp |z|) * ε := by
      dsimp only [G]
      rw [abs_div, abs_of_pos (vmfWeight_pos z ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩)]
      have hden_pos : 0 < ((4 / Real.pi ^ 2) * Real.exp (-|z|)) * ε ^ 2 := by
        have hε_pos := hε.1; have := Real.pi_pos; positivity
      have hnum_nn : 0 ≤ (M * Real.exp |z| / 3) * ε ^ 3 := by
        have hM0 := hM_bdd.1; have hε_pos := hε.1; positivity
      have hdiv : |F (Real.pi - ε)| / vmfWeight z (Real.pi - ε) ≤
          ((M * Real.exp |z| / 3) * ε ^ 3) / (((4 / Real.pi ^ 2) * Real.exp (-|z|)) * ε ^ 2) :=
        div_le_div₀ hnum_nn hF_le hden_pos hw_ge
      have hrew : ((M * Real.exp |z| / 3) * ε ^ 3) /
            (((4 / Real.pi ^ 2) * Real.exp (-|z|)) * ε ^ 2) =
          ((M * Real.exp |z| / 3) * (Real.pi ^ 2 / 4) * Real.exp |z|) * ε := by
        rw [Real.exp_neg]
        field_simp [ne_of_gt hε.1, Real.pi_ne_zero, ne_of_gt (Real.exp_pos |z|)]
      linarith
    have hC_nn : 0 ≤ C_coef := by
      dsimp only [C_coef]
      exact mul_nonneg (by linarith [abs_nonneg z, abs_nonneg a, abs_nonneg b]) (Real.exp_pos _).le
    have hcoef := le_trans (hcoef_bdd (Real.pi - ε)) (mul_le_mul_of_nonneg_left hsin_le hC_nn)
    have hG2_le : G (Real.pi - ε) ^ 2 ≤
        (((M * Real.exp |z| / 3) * (Real.pi ^ 2 / 4) * Real.exp |z|) * ε) ^ 2 := by
      rw [← sq_abs (G (Real.pi - ε))]
      nlinarith [abs_nonneg (G (Real.pi - ε))]
    have hmul := mul_le_mul hcoef hG2_le (sq_nonneg _) (mul_nonneg hC_nn hε.1.le)
    calc |vmfWeightDeriv z (Real.pi - ε) + bartaFlux z a b (Real.pi - ε)| * G (Real.pi - ε) ^ 2
        ≤ (C_coef * ε) * (((M * Real.exp |z| / 3) * (Real.pi ^ 2 / 4) * Real.exp |z|) * ε) ^ 2 := hmul
      _ = K_B * ε ^ 3 := by dsimp only [K_B]; ring
  have hwf2_full : IntervalIntegrable (fun θ => vmfWeight z θ * f θ ^ 2) volume 0 Real.pi :=
    ((continuous_vmfWeight z).continuousOn.mul (hf_cont.pow 2)).intervalIntegrable_of_Icc
      Real.pi_pos.le
  have hwf'2_full : IntervalIntegrable (fun θ => vmfWeight z θ * f' θ ^ 2) volume 0 Real.pi :=
    ((continuous_vmfWeight z).continuousOn.mul (hf'_cont.pow 2)).intervalIntegrable_of_Icc
      Real.pi_pos.le
  have hLHS_t :
      Tendsto (fun ε => lam * (∫ θ in ε..(Real.pi - ε), vmfWeight z θ * f θ ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (lam * (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * f θ ^ 2))) :=
    (tendsto_intervalIntegral_subinterval hwf2_full).const_mul lam
  have hbdry_t :
      Tendsto (fun ε => lam * (2 * (F (Real.pi - ε) * f (Real.pi - ε) - F ε * f ε) -
          (B (Real.pi - ε) - B ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := ((hFf_pi.sub hFf_zero).const_mul 2).sub (hB_pi.sub hB_zero)
    simpa using h1.const_mul lam
  have hRHS_t :
      Tendsto (fun ε => lam * (2 * (F (Real.pi - ε) * f (Real.pi - ε) - F ε * f ε) -
          (B (Real.pi - ε) - B ε)) +
          ∫ θ in ε..(Real.pi - ε), vmfWeight z θ * f' θ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * f' θ ^ 2)) := by
    simpa using hbdry_t.add (tendsto_intervalIntegral_subinterval hwf'2_full)
  refine le_of_tendsto_of_tendsto hLHS_t hRHS_t ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε
  exact hsub_ineq ε hε.1 hε.2

/-- **Exact Zonal (`l = 0`) Variational Poincaré Inequality (Uniform `λ₀ ≥ 3`, all `z : ℝ`):** -/
theorem vmf_radial_poincare_ge_three (z : ℝ)
    {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) Real.pi))
    (hf'_cont : ContinuousOn f' (Icc (0 : ℝ) Real.pi))
    (hf_deriv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt f (f' θ) θ)
    (hmean : ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * f θ = 0) :
    3 * (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * f θ ^ 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * f' θ ^ 2 :=
  vmf_radial_poincare_of_bartaPot0 z (2 * z / 5) 0 3 (by norm_num)
    (bartaPot0_ge_three z) hf_cont hf'_cont hf_deriv hmean

/-- **Exact All-`z` Zonal (`l = 0`) Variational Poincaré Inequality (`λ₀ ≥ max(3, 2*z - 6)`):** -/
theorem vmf_radial_poincare_all_z {z : ℝ} (hz : 0 ≤ z)
    {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) Real.pi))
    (hf'_cont : ContinuousOn f' (Icc (0 : ℝ) Real.pi))
    (hf_deriv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt f (f' θ) θ)
    (hmean : ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * f θ = 0) :
    max (3 : ℝ) (2 * z - 6) * (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * f θ ^ 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * f' θ ^ 2 := by
  have h1 := vmf_radial_poincare_ge_three z hf_cont hf'_cont hf_deriv hmean
  rcases le_total (2 * z - 6) (3 : ℝ) with hle | hle
  · rwa [max_eq_left hle]
  · rw [max_eq_right hle]
    exact vmf_radial_poincare_of_bartaPot0 z (2 * z / 5) (2 * z / 5) (2 * z - 6)
      (by linarith) (fun u hu => bartaPot0_ge_two_z_sub_six hz hu)
      hf_cont hf'_cont hf_deriv hmean

end ZonalIntegratedFlux

-- ============================================================================
-- Part 2: Exact All-`z` `SU(2)` Coordinate Variances
-- ============================================================================

section CoordinateVariances

/-- Exact angle-integral representation of `s3Moment z k` using `vmfWeight z`. -/
theorem s3Moment_eq_vmfIntegral (z : ℝ) (k : ℕ) :
    s3Moment z k = ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ k * vmfWeight z θ := by
  rw [s3Moment_eq_weylAvg z k]
  unfold MathIR.YM.SU2WeylCharacter.su2WeylAvg vmfWeight
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfun : (fun θ => Real.cos θ ^ k * Real.exp (z * Real.cos θ) * Real.sin θ ^ 2) =
      fun θ => Real.cos θ ^ k * (Real.sin θ ^ 2 * Real.exp (z * Real.cos θ)) := by
    funext θ; ring
  rw [hfun]
  field_simp [hpi]

/-- Transverse coordinate variance `Var_{μ_z}(u_⊥) = (1 - E[u_0²]) / 3` on `S³`. -/
noncomputable def s3TransverseVar (z : ℝ) : ℝ :=
  (1 - s3Moment z 2 / s3Moment z 0) / 3

/-- Exact Schwinger–Dyson identity for the transverse variance (`z ≠ 0`):
    `s3TransverseVar z = s3Mean z / z`. -/
theorem s3TransverseVar_eq_mean_div {z : ℝ} (hz : z ≠ 0) :
    s3TransverseVar z = s3Mean z / z := by
  have hm0 : s3Moment z 0 ≠ 0 := ne_of_gt (s3Moment_zero_pos z)
  have hsd := s3Moment_sd_base z
  unfold s3TransverseVar s3Mean
  field_simp [hz, hm0]
  linarith

/-- Nonnegativity of `s3TransverseVar z` for all `z : ℝ`. -/
theorem s3TransverseVar_nonneg (z : ℝ) : 0 ≤ s3TransverseVar z := by
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hm2_le : s3Moment z 2 ≤ s3Moment z 0 := by
    unfold s3Moment
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (s3Moment_integrable z 2 (-1) 1) (s3Moment_integrable z 0 (-1) 1) ?_
    intro x hx
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hw := s3Weight_nonneg z x
    simp only [pow_zero, one_mul]
    nlinarith
  unfold s3TransverseVar
  have hdiv : s3Moment z 2 / s3Moment z 0 ≤ 1 := (div_le_one hm0).mpr hm2_le
  linarith

/-- Even-moment folding `[-1, 1] → [0, 1]` with symmetric kernel `exp(z x) + exp(-z x)`. -/
private lemma s3Moment_even_fold (z : ℝ) (m : ℕ) :
    s3Moment z (2 * m) =
      ∫ x in (0 : ℝ)..1,
        x ^ (2 * m) * (Real.exp (z * x) + Real.exp (-(z * x))) * Real.sqrt (1 - x ^ 2) := by
  unfold s3Moment s3Weight
  have hint1 : IntervalIntegrable
      (fun x => x ^ (2 * m) * (Real.exp (z * x) * Real.sqrt (1 - x ^ 2))) volume (-1) 0 :=
    s3Moment_integrable z (2 * m) (-1) 0
  have hint2 : IntervalIntegrable
      (fun x => x ^ (2 * m) * (Real.exp (z * x) * Real.sqrt (1 - x ^ 2))) volume 0 1 :=
    s3Moment_integrable z (2 * m) 0 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hneg :
      (∫ x in (-1 : ℝ)..0, x ^ (2 * m) * (Real.exp (z * x) * Real.sqrt (1 - x ^ 2))) =
        ∫ x in (0 : ℝ)..1, x ^ (2 * m) * (Real.exp (-(z * x)) * Real.sqrt (1 - x ^ 2)) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun x => x ^ (2 * m) * (Real.exp (z * x) * Real.sqrt (1 - x ^ 2))) (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at hcomp
    have hneg_simp :
        (fun x : ℝ => (-x) ^ (2 * m) * (Real.exp (z * -x) * Real.sqrt (1 - (-x) ^ 2))) =
          fun x => x ^ (2 * m) * (Real.exp (-(z * x)) * Real.sqrt (1 - x ^ 2)) := by
      funext x
      have heven : (-x) ^ (2 * m) = x ^ (2 * m) := Even.neg_pow ⟨m, by ring⟩ x
      rw [heven, neg_sq, mul_neg]
    rw [hneg_simp] at hcomp
    exact hcomp.symm
  rw [hneg]
  have hint_neg : IntervalIntegrable
      (fun x => x ^ (2 * m) * (Real.exp (-(z * x)) * Real.sqrt (1 - x ^ 2))) volume 0 1 := by
    have : Continuous (fun x => x ^ (2 * m) * (Real.exp (-(z * x)) * Real.sqrt (1 - x ^ 2))) := by
      fun_prop
    exact this.intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add hint_neg hint2]
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

/-- Monotonicity of `x ↦ exp(z x) + exp(-z x)` on `[0, ∞)` for ALL `z : ℝ`. -/
private lemma exp_add_exp_neg_mono (z : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp (z * x) + Real.exp (-(z * x)) ≤ Real.exp (z * y) + Real.exp (-(z * y)) := by
  have hfac :
      (Real.exp (z * y) + Real.exp (-(z * y))) - (Real.exp (z * x) + Real.exp (-(z * x))) =
        (Real.exp (z * y) - Real.exp (z * x)) * (1 - Real.exp (-(z * (x + y)))) := by
    have h1 : Real.exp (z * y) * Real.exp (-(z * (x + y))) = Real.exp (-(z * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (z * x) * Real.exp (-(z * (x + y))) = Real.exp (-(z * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hdiff : 0 ≤ (Real.exp (z * y) + Real.exp (-(z * y))) -
      (Real.exp (z * x) + Real.exp (-(z * x))) := by
    rw [hfac]
    rcases le_total 0 z with hz | hz
    · have h1 : 0 ≤ Real.exp (z * y) - Real.exp (z * x) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hz))
      have h2 : 0 ≤ 1 - Real.exp (-(z * (x + y))) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
      exact mul_nonneg h1 h2
    · have h1 : Real.exp (z * y) - Real.exp (z * x) ≤ 0 :=
        sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy hz))
      have h2 : 1 - Real.exp (-(z * (x + y))) ≤ 0 :=
        sub_nonpos.mpr (Real.one_le_exp (by nlinarith))
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  linarith

/-- **FKG/Chebyshev Second-Moment Lower Bound (ALL `z : ℝ`):**
    `1 / 4 ≤ s3Moment z 2 / s3Moment z 0`. -/
theorem s3_second_moment_ge_quarter (z : ℝ) :
    1 / 4 ≤ s3Moment z 2 / s3Moment z 0 := by
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  rw [le_div_iff₀ hm0]
  have hgoal : 0 ≤ 4 * s3Moment z 2 - s3Moment z 0 := by
    rw [s3Moment_even_fold z 1, s3Moment_even_fold z 0]
    let h : ℝ → ℝ := fun x => Real.exp (z * x) + Real.exp (-(z * x))
    have hh_cont : Continuous h := by dsimp only [h]; fun_prop
    have hi2 : IntervalIntegrable (fun x => x ^ 2 * h x * Real.sqrt (1 - x ^ 2)) volume 0 1 :=
      (((continuous_pow 2).mul hh_cont).mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).intervalIntegrable 0 1
    have hi0 : IntervalIntegrable (fun x => 1 * h x * Real.sqrt (1 - x ^ 2)) volume 0 1 :=
      ((continuous_const.mul hh_cont).mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).intervalIntegrable 0 1
    have hrew :
        4 * (∫ x in (0 : ℝ)..1, x ^ (2 * 1) * h x * Real.sqrt (1 - x ^ 2)) -
          (∫ x in (0 : ℝ)..1, x ^ (2 * 0) * h x * Real.sqrt (1 - x ^ 2)) =
          ∫ x in (0 : ℝ)..1, (4 * x ^ 2 - 1) * h x * Real.sqrt (1 - x ^ 2) := by
      simp only [mul_one, mul_zero, pow_zero]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hi2.const_mul 4) hi0]
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    rw [hrew]
    have hpt :
        (∫ x in (0 : ℝ)..1, h (1 / 2) * ((4 * x ^ 2 - 1) * Real.sqrt (1 - x ^ 2))) ≤
          ∫ x in (0 : ℝ)..1, (4 * x ^ 2 - 1) * h x * Real.sqrt (1 - x ^ 2) := by
      refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        ((continuous_const.mul (((continuous_const.mul (continuous_pow 2)).sub continuous_const).mul
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))))).intervalIntegrable 0 1)
        ((((continuous_const.mul (continuous_pow 2)).sub continuous_const).mul hh_cont).mul
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))) |>.intervalIntegrable 0 1) ?_
      intro x hx
      have hsq_nn : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
      have hcmp : h (1 / 2) * (4 * x ^ 2 - 1) ≤ (4 * x ^ 2 - 1) * h x := by
        rcases le_total x (1 / 2) with hx12 | hx12
        · have hle : h x ≤ h (1 / 2) := exp_add_exp_neg_mono z hx.1 hx12
          have hneg : 4 * x ^ 2 - 1 ≤ 0 := by nlinarith [hx.1]
          nlinarith
        · have hge : h (1 / 2) ≤ h x := exp_add_exp_neg_mono z (by norm_num) hx12
          have hpos : 0 ≤ 4 * x ^ 2 - 1 := by nlinarith
          nlinarith
      nlinarith
    have hzero_int : (∫ x in (0 : ℝ)..1, (4 * x ^ 2 - 1) * Real.sqrt (1 - x ^ 2)) = 0 := by
      have hz2 := s3Moment_even_fold 0 1
      have hz0 := s3Moment_even_fold 0 0
      rw [s3Moment_zero_two] at hz2
      rw [s3Moment_zero_zero] at hz0
      simp only [mul_one, mul_zero, pow_zero, zero_mul, neg_zero, Real.exp_zero, one_mul] at hz2 hz0
      have hi2' : IntervalIntegrable (fun x => x ^ 2 * (1 + 1) * Real.sqrt (1 - x ^ 2)) volume 0 1 := by
        have : Continuous (fun x => x ^ 2 * (1 + 1) * Real.sqrt (1 - x ^ 2)) := by fun_prop
        exact this.intervalIntegrable 0 1
      have hi0' : IntervalIntegrable (fun x => (1 + 1) * Real.sqrt (1 - x ^ 2)) volume 0 1 := by
        have : Continuous (fun x => (1 + 1) * Real.sqrt (1 - x ^ 2)) := by fun_prop
        exact this.intervalIntegrable 0 1
      have hcomb :
          2 * (∫ x in (0 : ℝ)..1, (4 * x ^ 2 - 1) * Real.sqrt (1 - x ^ 2)) =
            4 * (∫ x in (0 : ℝ)..1, x ^ 2 * (1 + 1) * Real.sqrt (1 - x ^ 2)) -
              (∫ x in (0 : ℝ)..1, (1 + 1) * Real.sqrt (1 - x ^ 2)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_sub (hi2'.const_mul 4) hi0']
        refine intervalIntegral.integral_congr fun x _ => ?_
        ring
      rw [← hz2, ← hz0] at hcomb
      linarith
    rw [intervalIntegral.integral_const_mul, hzero_int, mul_zero] at hpt
    exact hpt
  linarith

/-- **Exact Uniform Transverse Variance Upper Bound (ALL `z : ℝ`):**
    `s3TransverseVar z ≤ 1 / 4`. -/
theorem s3_transverse_var_le_quarter (z : ℝ) :
    s3TransverseVar z ≤ 1 / 4 := by
  have h := s3_second_moment_ge_quarter z
  unfold s3TransverseVar
  linarith

/-- Helper: applying any radial Poincaré gap `lam > 0` to `f(θ) = cos θ - s3Mean z` gives
    `lam * s3Var z ≤ 3 * s3TransverseVar z`. -/
private lemma s3Var_le_of_radial_poincare (z lam : ℝ)
    (hpoinc : lam * (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * (Real.cos θ - s3Mean z) ^ 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * (-Real.sin θ) ^ 2) :
    lam * s3Var z ≤ 3 * s3TransverseVar z := by
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hvar_int :
      (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * (Real.cos θ - s3Mean z) ^ 2) =
        s3Moment z 0 * s3Var z := by
    have hpt : ∀ θ : ℝ,
        vmfWeight z θ * (Real.cos θ - s3Mean z) ^ 2 =
          (Real.cos θ ^ 2 * vmfWeight z θ - 2 * s3Mean z * (Real.cos θ ^ 1 * vmfWeight z θ)) +
            s3Mean z ^ 2 * (Real.cos θ ^ 0 * vmfWeight z θ) := by
      intro θ; ring
    have i0 : IntervalIntegrable (fun θ => Real.cos θ ^ 0 * vmfWeight z θ) volume 0 Real.pi := by
      have : Continuous (fun θ => Real.cos θ ^ 0 * vmfWeight z θ) :=
        (Real.continuous_cos.pow 0).mul (continuous_vmfWeight z)
      exact this.intervalIntegrable 0 Real.pi
    have i1 : IntervalIntegrable (fun θ => Real.cos θ ^ 1 * vmfWeight z θ) volume 0 Real.pi := by
      have : Continuous (fun θ => Real.cos θ ^ 1 * vmfWeight z θ) :=
        (Real.continuous_cos.pow 1).mul (continuous_vmfWeight z)
      exact this.intervalIntegrable 0 Real.pi
    have i2 : IntervalIntegrable (fun θ => Real.cos θ ^ 2 * vmfWeight z θ) volume 0 Real.pi := by
      have : Continuous (fun θ => Real.cos θ ^ 2 * vmfWeight z θ) :=
        (Real.continuous_cos.pow 2).mul (continuous_vmfWeight z)
      exact this.intervalIntegrable 0 Real.pi
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (i2.sub (i1.const_mul (2 * s3Mean z)))
          (i0.const_mul (s3Mean z ^ 2)),
        intervalIntegral.integral_sub i2 (i1.const_mul (2 * s3Mean z)),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        ← s3Moment_eq_vmfIntegral z 2,
        ← s3Moment_eq_vmfIntegral z 1,
        ← s3Moment_eq_vmfIntegral z 0]
    unfold s3Var s3Mean
    field_simp [ne_of_gt hm0]
    ring
  have hdir_int :
      (∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * (-Real.sin θ) ^ 2) =
        3 * s3Moment z 0 * s3TransverseVar z := by
    have hpt : ∀ θ : ℝ,
        vmfWeight z θ * (-Real.sin θ) ^ 2 =
          Real.cos θ ^ 0 * vmfWeight z θ - Real.cos θ ^ 2 * vmfWeight z θ := by
      intro θ
      have hsc := Real.sin_sq_add_cos_sq θ
      have hs : (-Real.sin θ) ^ 2 = 1 - Real.cos θ ^ 2 := by nlinarith
      rw [hs, pow_zero, one_mul]
      ring
    have i0 : IntervalIntegrable (fun θ => Real.cos θ ^ 0 * vmfWeight z θ) volume 0 Real.pi :=
      ((Real.continuous_cos.pow 0).mul (continuous_vmfWeight z)).intervalIntegrable 0 Real.pi
    have i2 : IntervalIntegrable (fun θ => Real.cos θ ^ 2 * vmfWeight z θ) volume 0 Real.pi :=
      ((Real.continuous_cos.pow 2).mul (continuous_vmfWeight z)).intervalIntegrable 0 Real.pi
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub i0 i2,
        ← s3Moment_eq_vmfIntegral z 0,
        ← s3Moment_eq_vmfIntegral z 2]
    unfold s3TransverseVar
    field_simp [ne_of_gt hm0]
  rw [hvar_int, hdir_int] at hpoinc
  have hmul : s3Moment z 0 * (lam * s3Var z) ≤ s3Moment z 0 * (3 * s3TransverseVar z) := by
    linarith
  exact le_of_mul_le_mul_left hmul hm0

private lemma cos_sub_s3Mean_centered (z : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, vmfWeight z θ * (Real.cos θ - s3Mean z) = 0 := by
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hpt : ∀ θ : ℝ,
      vmfWeight z θ * (Real.cos θ - s3Mean z) =
        Real.cos θ ^ 1 * vmfWeight z θ - s3Mean z * (Real.cos θ ^ 0 * vmfWeight z θ) := by
    intro θ; ring
  have i0 : IntervalIntegrable (fun θ => Real.cos θ ^ 0 * vmfWeight z θ) volume 0 Real.pi :=
    ((Real.continuous_cos.pow 0).mul (continuous_vmfWeight z)).intervalIntegrable 0 Real.pi
  have i1 : IntervalIntegrable (fun θ => Real.cos θ ^ 1 * vmfWeight z θ) volume 0 Real.pi :=
    ((Real.continuous_cos.pow 1).mul (continuous_vmfWeight z)).intervalIntegrable 0 Real.pi
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub i1 (i0.const_mul (s3Mean z)),
      intervalIntegral.integral_const_mul,
      ← s3Moment_eq_vmfIntegral z 1,
      ← s3Moment_eq_vmfIntegral z 0]
  unfold s3Mean
  field_simp [ne_of_gt hm0]
  ring

/-- **Exact All-`z` Longitudinal-vs-Transverse Variance Bound (`z ≥ 0`):**
    `s3Var z ≤ (3 / max 3 (2 * z - 6)) * s3TransverseVar z`. -/
theorem s3Var_le_three_div_gap_mul_transverseVar {z : ℝ} (hz : 0 ≤ z) :
    s3Var z ≤ (3 / max (3 : ℝ) (2 * z - 6)) * s3TransverseVar z := by
  have hpoinc := vmf_radial_poincare_all_z hz
    (f := fun θ => Real.cos θ - s3Mean z)
    (f' := fun θ => -Real.sin θ)
    (Real.continuous_cos.sub continuous_const).continuousOn
    Real.continuous_sin.neg.continuousOn
    (fun θ _ => (Real.hasDerivAt_cos θ).sub_const (s3Mean z))
    (cos_sub_s3Mean_centered z)
  have hle := s3Var_le_of_radial_poincare z (max (3 : ℝ) (2 * z - 6)) hpoinc
  have hgap_pos : 0 < max (3 : ℝ) (2 * z - 6) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hgap_pos]
  linarith

/-- **Exact Uniform Longitudinal Variance Upper Bound (ALL `z : ℝ`):**
    `s3Var z ≤ s3TransverseVar z ≤ 1 / 4`. -/
theorem s3Var_le_quarter (z : ℝ) : s3Var z ≤ 1 / 4 := by
  have hpoinc := vmf_radial_poincare_ge_three z
    (f := fun θ => Real.cos θ - s3Mean z)
    (f' := fun θ => -Real.sin θ)
    (Real.continuous_cos.sub continuous_const).continuousOn
    Real.continuous_sin.neg.continuousOn
    (fun θ _ => (Real.hasDerivAt_cos θ).sub_const (s3Mean z))
    (cos_sub_s3Mean_centered z)
  have hle := s3Var_le_of_radial_poincare z 3 hpoinc
  have ht := s3_transverse_var_le_quarter z
  linarith

/-- **Weak-Coupling `O(1 / (z + 4))` Transverse Variance Bound (`z ≥ 0`):**
    `s3TransverseVar z ≤ 8 / (3 * (z + 4))`. -/
theorem s3TransverseVar_le_weak {z : ℝ} (hz : 0 ≤ z) :
    s3TransverseVar z ≤ 8 / (3 * (z + 4)) := by
  have h1m : 1 - s3Mean z ≤ 4 / (z + 4) := one_sub_s3Mean_le_rational_weak hz
  have hlt1 : s3Mean z < 1 := s3Mean_lt_one z
  have hvar_nn : 0 ≤ s3Var z := (s3Var_pos z).le
  have hm2 : (s3Mean z) ^ 2 ≤ s3Moment z 2 / s3Moment z 0 := by
    unfold s3Var at hvar_nn; linarith
  have h1msq : 1 - (s3Mean z) ^ 2 ≤ 8 / (z + 4) := by
    have hfac : 1 - (s3Mean z) ^ 2 = (1 - s3Mean z) * (1 + s3Mean z) := by ring
    have h1m_nn : 0 ≤ 1 - s3Mean z := by linarith
    have h1p_le : 1 + s3Mean z ≤ 2 := by linarith
    have h8 : 2 * (4 / (z + 4)) = 8 / (z + 4) := by ring
    nlinarith
  unfold s3TransverseVar
  have h83 : (8 / (z + 4)) / 3 = 8 / (3 * (z + 4)) := by
    rw [div_div, mul_comm]
  linarith

/-- **Weak-Coupling `O(1 / z²)` Longitudinal Variance Bound (`z ≥ 0`):**
    `s3Var z ≤ 8 / ((z + 4) * max 3 (2 * z - 6))`. -/
theorem s3Var_le_weak_all_z {z : ℝ} (hz : 0 ≤ z) :
    s3Var z ≤ 8 / ((z + 4) * max (3 : ℝ) (2 * z - 6)) := by
  have h1 := s3Var_le_three_div_gap_mul_transverseVar hz
  have h2 := s3TransverseVar_le_weak hz
  have hgap_pos : 0 < max (3 : ℝ) (2 * z - 6) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hz4_pos : 0 < z + 4 := by linarith
  have hmul : (3 / max (3 : ℝ) (2 * z - 6)) * s3TransverseVar z ≤
      (3 / max (3 : ℝ) (2 * z - 6)) * (8 / (3 * (z + 4))) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hrew : (3 / max (3 : ℝ) (2 * z - 6)) * (8 / (3 * (z + 4))) =
      8 / ((z + 4) * max (3 : ℝ) (2 * z - 6)) := by
    field_simp [ne_of_gt hgap_pos, ne_of_gt hz4_pos]
  linarith

/-- **Exact Uniform Directional Variance Bound on `S³` (ALL `z : ℝ`, ALL unit vectors `w ∈ S³`):**
    For any `c, s : ℝ` with `c² + s² = 1`,
    `c² * s3Var z + s² * s3TransverseVar z ≤ 1 / 4`. -/
theorem s3_directional_var_le_quarter (z c s : ℝ) (hunit : c ^ 2 + s ^ 2 = 1) :
    c ^ 2 * s3Var z + s ^ 2 * s3TransverseVar z ≤ 1 / 4 := by
  have h0 := s3Var_le_quarter z
  have h1 := s3_transverse_var_le_quarter z
  nlinarith [sq_nonneg c, sq_nonneg s]

end CoordinateVariances

-- ============================================================================
-- Part 3: Holley–Stroock-Free Volume-Uniform 4D `SU(2)` Spectral Gap
-- ============================================================================

section HolleyStroockFree4DGap

/-- Exact `L²`-gradient Dobrushin coupling coefficient for `k_shared` shared plaquettes:
    `(|β| / 2) * k_shared`. -/
noncomputable def l2DobrushinCoeff (β : ℝ) (k_shared : ℕ) : ℝ :=
  (|β| / 2) * (k_shared : ℝ)

/-- Exact derivation of the `1 / 2` factor from `3` orthonormal tangent directions on `S³`,
    each with variance `≤ 1 / 4`, divided by the all-coupling vMF spectral gap `λ₁ ≥ 3`:
    `√((v₀ + v₁ + v₂) / λ₁) ≤ 1 / 2`. -/
theorem l2Dobrushin_factor_derivation {v₀ v₁ v₂ lam : ℝ}
    (hv₀ : v₀ ≤ 1 / 4) (hv₁ : v₁ ≤ 1 / 4) (hv₂ : v₂ ≤ 1 / 4) (hlam : 3 ≤ lam) :
    Real.sqrt ((v₀ + v₁ + v₂) / lam) ≤ 1 / 2 := by
  have hlam_pos : 0 < lam := by linarith
  have hdiv : (v₀ + v₁ + v₂) / lam ≤ (1 / 2) ^ 2 := by
    rw [div_le_iff₀ hlam_pos]
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, hdiv⟩

/-- **4D Lattice `L²`-Gradient Dobrushin Row-Sum Bound (`|β| < 1 / 9`):**
    If each link has at most `6` incident plaquettes (`∑ j, k_shared i j ≤ 18`), then
    `∑ j, A i j ≤ 9 * |β|`. -/
theorem l2Dobrushin_4d_row_sum_le {N : ℕ} {β : ℝ}
    {A : Matrix (Fin N) (Fin N) ℝ} {k_shared : Fin N → Fin N → ℕ}
    (hA_le : ∀ i j, A i j ≤ l2DobrushinCoeff β (k_shared i j))
    (hdeg : ∀ i, ∑ j : Fin N, k_shared i j ≤ 18) (i : Fin N) :
    ∑ j : Fin N, A i j ≤ 9 * |β| := by
  calc ∑ j : Fin N, A i j
      ≤ ∑ j : Fin N, l2DobrushinCoeff β (k_shared i j) :=
        Finset.sum_le_sum fun j _ => hA_le i j
    _ = (|β| / 2) * ∑ j : Fin N, (k_shared i j : ℝ) := by
        unfold l2DobrushinCoeff
        rw [← Finset.mul_sum]
    _ ≤ (|β| / 2) * 18 := by
        have hsum : (∑ j : Fin N, (k_shared i j : ℝ)) ≤ 18 := by
          exact_mod_cast hdeg i
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 9 * |β| := by ring

/-- **Headline Theorem (`su2_4d_vmf_l2_dobrushin_uniform_gap`):**
    Holley–Stroock-free volume-uniform 4D `SU(2)` spectral gap for ALL `|β| < 1 / 9`
    and ANY lattice volume `N`:
    - Single-link Poincaré constant `C_link = 1 / 3` (ZERO `exp(12 |β|)` penalty!).
    - Volume-uniform Poincaré constant `C_unif(β) = (1 / 3) / (1 - 9 * |β|)²`.
    - Volume-uniform spectral gap `γ_unif(β) = 3 * (1 - 9 * |β|)² > 0`.
    This is an abstract scalar Dobrushin–Poincaré template: the matrix bound `hA_le`, the
    recursion `hrec`, the single-link variance bound `hvar` (constant `1/3`) and `henergy`
    are hypotheses on arbitrary reals `Var, d, g, E_Γ`; no Wilson measure appears in the
    statement (see `what_it_does_not_establish`). -/
theorem su2_4d_vmf_l2_dobrushin_uniform_gap {N : ℕ} {β Var : ℝ}
    (hβ : |β| < 1 / 9)
    {A : Matrix (Fin N) (Fin N) ℝ} {k_shared : Fin N → Fin N → ℕ}
    (hA_nn : ∀ i j, 0 ≤ A i j)
    (hA_le : ∀ i j, A i j ≤ l2DobrushinCoeff β (k_shared i j))
    (hdeg_row : ∀ i, ∑ j : Fin N, k_shared i j ≤ 18)
    (hdeg_col : ∀ j, ∑ i : Fin N, k_shared i j ≤ 18)
    {d g E_Γ : Fin N → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + (A.mulVec d) i)
    (hvar : Var ≤ (1 / 3 : ℝ) * ∑ i : Fin N, (d i) ^ 2)
    (henergy : ∑ i : Fin N, (g i) ^ 2 ≤ ∑ i : Fin N, E_Γ i) :
    Var ≤ ((1 / 3 : ℝ) / (1 - 9 * |β|) ^ 2) * ∑ i : Fin N, E_Γ i ∧
      0 < 3 * (1 - 9 * |β|) ^ 2 ∧
      (3 * (1 - 9 * |β|) ^ 2) * Var ≤ ∑ i : Fin N, E_Γ i := by
  set ρ : ℝ := 9 * |β|
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ :=
    fun i => l2Dobrushin_4d_row_sum_le hA_le hdeg_row i
  have hcol : ∀ j, ∑ i : Fin N, A i j ≤ ρ := by
    intro j
    calc ∑ i : Fin N, A i j
        ≤ ∑ i : Fin N, l2DobrushinCoeff β (k_shared i j) :=
          Finset.sum_le_sum fun i _ => hA_le i j
      _ = (|β| / 2) * ∑ i : Fin N, (k_shared i j : ℝ) := by
          unfold l2DobrushinCoeff; rw [← Finset.mul_sum]
      _ ≤ (|β| / 2) * 18 := by
          have hsum : (∑ i : Fin N, (k_shared i j : ℝ)) ≤ 18 := by exact_mod_cast hdeg_col j
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ρ := by dsimp [ρ]; ring
  have hPI := dobrushin_l2_uniform_poincare_constant (C_blk := (1 / 3 : ℝ))
    hA_nn (by norm_num) hρ0 hρ1 hrow hcol hd_nn hrec hvar henergy
  unfold uniformPoincareConst at hPI
  have hgap_pos : 0 < 3 * (1 - 9 * |β|) ^ 2 := by
    have h1 : 0 < 1 - 9 * |β| := by linarith
    positivity
  refine ⟨hPI, hgap_pos, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hPI hgap_pos.le
  have hcancel : (3 * (1 - 9 * |β|) ^ 2) * ((1 / 3 : ℝ) / (1 - 9 * |β|) ^ 2) = 1 := by
    have hne1 : 1 - 9 * |β| ≠ 0 := by linarith
    field_simp [hne1]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  exact hmul

/-- **Strict Dominance over Holley–Stroock Strong-Coupling Gap:**
    For every `β ≠ 0` with `|β| < 1 / 18`, the Holley–Stroock-free vMF gap strictly
    exceeds `3 * exp(-12 * |β|) * (1 - 18 * |β|)²`. -/
theorem su2_4d_vmf_gap_strictly_beats_holley_stroock {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| < 1 / 18) :
    3 * Real.exp (-12 * |β|) * (1 - 18 * |β|) ^ 2 < 3 * (1 - 9 * |β|) ^ 2 := by
  have habs : 0 < |β| := abs_pos.mpr hβ0
  have hexp_lt : Real.exp (-12 * |β|) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsq_lt : (1 - 18 * |β|) ^ 2 < (1 - 9 * |β|) ^ 2 := by nlinarith
  have hsq_nn : 0 ≤ (1 - 18 * |β|) ^ 2 := sq_nonneg _
  nlinarith [Real.exp_pos (-12 * |β|)]

/-- **Weak-Coupling Saturation Diagnostic (`z = 6 * β → ∞`):**
    Even using the exact all-`z` weak-coupling variance decay `3 * Var(u_⊥) ≤ 8 / (6β + 4)`
    and spectral gap `λ₁ ≥ 6β - 3/2`, the single-link 4D `L²`-gradient Dobrushin squared
    coefficient `β² * (8 / (6β + 4)) / (6β - 3/2)` approaches `2 / 9` as `β → ∞`
    (so the 18-neighbor row sum approaches `18 * √(2 / 9) = 6 * √2 > 1`), AND the
    exact lower bound `3 * s3TransverseVar (6β) = 3 * s3Mean (6β) / (6β) ≥ 3 / (6β + 4)`
    confirms the `O(1)` spin-wave saturation at weak coupling. -/
theorem su2_4d_l2_dobrushin_weak_coupling_limit :
    Tendsto (fun β : ℝ => β ^ 2 * (8 / (6 * β + 4)) / (6 * β - 3 / 2)) atTop (𝓝 (2 / 9)) ∧
      (1 : ℝ) < 18 * Real.sqrt (2 / 9) ∧
      ∀ β : ℝ, 0 < β → 3 / (6 * β + 4) ≤ 3 * s3TransverseVar (6 * β) := by
  refine ⟨?_, ?_, ?_⟩
  · have hrew : ∀ᶠ β : ℝ in atTop,
        β ^ 2 * (8 / (6 * β + 4)) / (6 * β - 3 / 2) =
          8 / ((6 + 4 / β) * (6 - (3 / 2) / β)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with β hβ
      have hβ0 : β ≠ 0 := by linarith
      have h1 : 6 * β + 4 ≠ 0 := by linarith
      have h2 : 6 * β - 3 / 2 ≠ 0 := by linarith
      have h3 : 6 + 4 / β ≠ 0 := by positivity
      have h4 : 6 - (3 / 2) / β ≠ 0 := by
        have : (3 / 2) / β < 3 / 2 := div_lt_self (by norm_num) hβ
        linarith
      field_simp [hβ0, h1, h2, h3, h4]
    refine Filter.Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    have hinv : Tendsto (fun β : ℝ => β⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h1 : Tendsto (fun β : ℝ => 6 + 4 / β) atTop (𝓝 6) := by
      have : (fun β : ℝ => 6 + 4 / β) = fun β => 6 + 4 * β⁻¹ := by funext β; ring
      rw [this]
      simpa using tendsto_const_nhds.add (hinv.const_mul 4)
    have h2 : Tendsto (fun β : ℝ => 6 - (3 / 2) / β) atTop (𝓝 6) := by
      have : (fun β : ℝ => 6 - (3 / 2) / β) = fun β => 6 - (3 / 2) * β⁻¹ := by funext β; ring
      rw [this]
      simpa using tendsto_const_nhds.sub (hinv.const_mul (3 / 2))
    have hden : Tendsto (fun β : ℝ => (6 + 4 / β) * (6 - (3 / 2) / β)) atTop (𝓝 36) := by
      simpa [show (6 : ℝ) * 6 = 36 by norm_num] using h1.mul h2
    have hdiv : Tendsto (fun β : ℝ => 8 / ((6 + 4 / β) * (6 - (3 / 2) / β))) atTop (𝓝 (8 / 36)) :=
      tendsto_const_nhds.div hden (by norm_num)
    simpa [show (8 : ℝ) / 36 = 2 / 9 by norm_num] using hdiv
  · have hsq : (1 : ℝ) < (18 * Real.sqrt (2 / 9)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 9)]
      norm_num
    nlinarith [Real.sqrt_nonneg (2 / 9)]
  · intro β hβ
    have hz : 0 < 6 * β := by linarith
    rw [s3TransverseVar_eq_mean_div (ne_of_gt hz)]
    have hm := s3Mean_ge_rational_weak hz.le
    have hmul : 3 / (6 * β) * (6 * β / (6 * β + 4)) ≤ 3 / (6 * β) * s3Mean (6 * β) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have h1 : 3 / (6 * β) * (6 * β / (6 * β + 4)) = 3 / (6 * β + 4) := by
      field_simp [ne_of_gt hz, ne_of_gt (by linarith : 0 < 6 * β + 4)]
    have h2 : 3 / (6 * β) * s3Mean (6 * β) = 3 * (s3Mean (6 * β) / (6 * β)) := by ring
    linarith

end HolleyStroockFree4DGap

-- ============================================================================
-- Axiom Audit
-- ============================================================================

#print axioms bartaPot1_ge_three
#print axioms bartaPot0_ge_three
#print axioms bartaPot1_ge_z_sub_three_halves
#print axioms bartaPot0_ge_two_z_sub_six
#print axioms min_vmf_gap_eq
#print axioms vmf_nonzonal_poincare_ge_three
#print axioms vmf_nonzonal_poincare_all_z
#print axioms vmf_radial_poincare_ge_three
#print axioms vmf_radial_poincare_all_z
#print axioms s3_second_moment_ge_quarter
#print axioms s3_transverse_var_le_quarter
#print axioms s3Var_le_three_div_gap_mul_transverseVar
#print axioms s3Var_le_quarter
#print axioms s3TransverseVar_le_weak
#print axioms s3Var_le_weak_all_z
#print axioms s3_directional_var_le_quarter
#print axioms l2Dobrushin_4d_row_sum_le
#print axioms su2_4d_vmf_l2_dobrushin_uniform_gap
#print axioms su2_4d_vmf_gap_strictly_beats_holley_stroock
#print axioms su2_4d_l2_dobrushin_weak_coupling_limit

end MathIR.YM.SU2VonMisesFisherAllCouplingGap
