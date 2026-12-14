/-
  MathIR/YM/SU2S3ExactPoincareSpectralGap.lean
  --------------------------------------------
  Exact Continuous `S³ ≅ SU(2)` Laplace–Beltrami / Sturm–Liouville Spectral Gap
  `λ₁ = 3` (Sharp Poincaré Constant `C_{S³} = 1 / 3`) on the Weyl Half-Trace Measure
  and Explicit Parameter-Free Holley–Stroock Bound `(1 / 3) * exp (12 * |β|)` for the
  Single-Link Six-Staple 4D `SU(2)` Wilson Marginal (`leanprover/lean4:v4.32.0`).

  Mathematical scope (`exploratory_research` — Constructive Yang–Mills Priorities A & B):
    Works directly on the actual continuous `SU(2) ≅ S³` Weyl class-function
    probability measure `dν(θ) = (2 / π) sin²(θ) dθ` on `[0, π]`, proved equal via
    exact change of variables `x = cos θ` to the half-trace measure
    `dν(x) = (2 / π) √(1 - x²) dx` on `[-1, 1]` from `ContinuousS3IntegralBridge`:

    1. **Exact Change of Variables (`halfTrace_integral_eq_su2WeylAvg`):**
       - For every continuous `g : ℝ → ℝ`,
         `(2 / π) * ∫ x in (-1)..1, g x * s3Weight 0 x = su2WeylAvg (fun θ => g (cos θ))`.
    2. **Exact Derivatives & Sturm–Liouville Eigenvalue Identity for `SU(2)` Characters:**
       - `su2CharDeriv n θ` with `hasDerivAt_su2Char` and `continuous_su2CharDeriv`
         everywhere on `ℝ` (no removable `0 / 0` singularities at `θ = 0, π`).
       - Exact identity `su2CharDeriv n θ * sin²(θ) = (n + 1) sin θ cos((n + 1) θ) - cos θ sin((n + 1) θ)`
         for all `n : ℕ, θ : ℝ`.
       - **Exact Radial Laplace–Beltrami Eigenvalue Identity (`hasDerivAt_sin_sq_mul_su2CharDeriv`):**
         `d/dθ (sin²(θ) * u_n'(θ)) = -n (n + 2) * sin²(θ) * u_n(θ)` for all `n : ℕ, θ : ℝ`.
    3. **Exact Integration by Parts & Diagonalization of the `S³` Dirichlet Form:**
       - `su2_sturm_liouville_ibp`: boundary terms `sin²(0) = sin²(π) = 0` vanish identically,
         yielding `∫_0^π sin²(θ) f'(θ) g'(θ) dθ = ∫_0^π L_f(θ) g(θ) dθ`.
       - `su2DirichletBilin_su2Char`: exact orthogonality of derivatives
         `su2WeylAvg (fun θ => u_m'(θ) * u_n'(θ)) = if m = n then m (m + 2) else 0`.
       - For every finite character expansion `f(θ) = ∑_{n=0}^N a_n u_n(θ)`:
         * `su2WeylAvg_charCombo`: `E_ν[f] = a_0`,
         * `su2WeylVar_charCombo`: `Var_ν(f) = ∑_{n=1}^N a_n²`,
         * `su2DirichletEnergy_charCombo`: `E_{S³}(f) = ∑_{n=1}^N n(n + 2) a_n²`.
    4. **Exact Sharp `S³ ≅ SU(2)` Spectral Gap / Poincaré Inequality:**
       - `su2_s3_class_poincare_exact`: `3 * su2WeylVar f ≤ su2DirichletEnergy f'`
         (equivalently `su2WeylVar f ≤ (1 / 3) * su2DirichletEnergy f'`) for every finite
         `SU(2)` character expansion `f`.
       - `su2_s3_poincare_sharp`: exact equality witness at `f = su2Char 1` (`2 cos θ`)
         with `su2WeylVar (su2Char 1) = 1` and `su2DirichletEnergy (su2CharDeriv 1) = 3`.
    5. **Mathlib Probability Measure `su2WeylMeasure` & Parameter-Free Physical
       Holley–Stroock Corollaries:**
       - `su2WeylMeasure : Measure ℝ` with `IsProbabilityMeasure su2WeylMeasure` and
         `integral_su2WeylMeasure_eq_su2WeylAvg`.
       - `su2_weyl_holley_stroock_poincare_explicit`: plugging `C_{S³} = 1 / 3` directly into
         `CoarseBlockHolleyStroock.holley_stroock_poincare` yields
         `gibbsVariance su2WeylMeasure V f ≤ ((1 / 3) * exp (M - m)) * gibbsExpect su2WeylMeasure V (f'²)`.
       - `su2_wilson_single_link_six_staple_explicit_poincare`: plugs `C_{S³} = 1 / 3`
         directly into `WilsonSixStapleEffectiveAction.wilson_single_link_six_staple_poincare`,
         eliminating the abstract `C_base` and `hPoincare` hypotheses for any single-link
         measure `μ_int` with Weyl class-angle pushforward `su2WeylMeasure`, yielding the
         explicit, volume-uniform, parameter-free physical Poincaré constant
         `(1 / 3) * exp (12 * |β|)`.

  `what_it_does_not_establish`:
    - Proves the sharp Poincaré inequality `Var_ν(f) ≤ (1 / 3) E_{S³}(f)` for all finite
      `SU(2)` character expansions (dense in `H¹(S³, class functions)`), not yet via a
      full Sobolev-space `H¹` density closure on all `L²` class functions or non-class
      (non-radial) functions on `S³`.
    - Takes the Weyl integration formula (that the class-angle pushforward of Haar measure
      on `SU(2) ≅ S³` equals `su2WeylMeasure`) as an explicit pushforward hypothesis
      `hWeyl : Measure.map (fun U => Real.arccos (halfTr (U l₀))) μ_int = su2WeylMeasure`
      in the `L_int → SU2Elem` specialization.
    - Does not prove the Log-Sobolev constant `C_LSI` on `S³`, multi-link Dobrushin
      contraction at intermediate coupling, or the 4D continuum Yang–Mills mass gap.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.SU2WeylCharacterBridge
import MathIR.YM.CoarseBlockHolleyStroockBridge
import MathIR.YM.WilsonSixStapleEffectiveActionBridge

open scoped BigOperators
open MeasureTheory Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.WilsonSixStapleEffectiveAction

namespace MathIR.YM.SU2S3ExactPoincareSpectralGap

-- ============================================================================
-- 1. Exact Change of Variables: Half-Trace [-1, 1] ↔ Class Angle [0, π]
-- ============================================================================

/-- **Exact Weyl Half-Trace Change of Variables:**
    For every continuous observable `g : ℝ → ℝ`, the half-trace integral with respect to
    `(2 / π) √(1 - x²) dx` on `[-1, 1]` equals `su2WeylAvg (fun θ => g (cos θ))` on `[0, π]`. -/
theorem halfTrace_integral_eq_su2WeylAvg (g : ℝ → ℝ) (hg : Continuous g) :
    (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, g x * s3Weight 0 x =
      su2WeylAvg (fun θ => g (Real.cos θ)) := by
  unfold su2WeylAvg
  congr 1
  have hcos_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt Real.cos (-Real.sin θ) θ :=
    fun θ _ => Real.hasDerivAt_cos θ
  have hsin_cont : ContinuousOn (fun θ => -Real.sin θ) (Set.uIcc (0 : ℝ) Real.pi) :=
    Real.continuous_sin.neg.continuousOn
  have hg_cont : Continuous (fun x => g x * s3Weight 0 x) :=
    hg.mul (s3Weight_continuous 0)
  have hsub := intervalIntegral.integral_comp_mul_deriv hcos_deriv hsin_cont hg_cont
  rw [Real.cos_zero, Real.cos_pi] at hsub
  have hsymm :
      ∫ x in (1 : ℝ)..(-1 : ℝ), g x * s3Weight 0 x =
        -(∫ x in (-1 : ℝ)..1, g x * s3Weight 0 x) :=
    intervalIntegral.integral_symm (-1 : ℝ) 1
  rw [hsymm] at hsub
  have hneg :
      ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * s3Weight 0 (Real.cos θ) * (-Real.sin θ) =
        -(∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * (Real.sin θ) ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    have hθ' : θ ∈ Set.Icc (0 : ℝ) Real.pi := by
      rwa [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hsin_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1 hθ'.2
    have h1m : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      linarith
    simp only [s3Weight, zero_mul, Real.exp_zero, one_mul, h1m, Real.sqrt_sq hsin_nonneg]
    ring
  simp only [Function.comp_apply] at hsub
  rw [hneg] at hsub
  linarith

-- ============================================================================
-- 2. Exact Derivatives & Sturm–Liouville Eigenvalue Identity for SU(2) Characters
-- ============================================================================

/-- Smooth derivative `u_n'(θ)` of the `n`-th `SU(2)` irreducible character `su2Char n θ`,
    defined everywhere on `ℝ` via the Chebyshev recurrence (no `0 / 0` singularity). -/
noncomputable def su2CharDeriv : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, θ => -2 * Real.sin θ
  | n + 2, θ =>
      -2 * Real.sin θ * su2Char (n + 1) θ +
        2 * Real.cos θ * su2CharDeriv (n + 1) θ -
        su2CharDeriv n θ

/-- Every `su2CharDeriv n` is continuous on `ℝ`. -/
theorem continuous_su2CharDeriv : ∀ n : ℕ, Continuous (su2CharDeriv n)
  | 0 => continuous_const
  | 1 => continuous_const.mul Real.continuous_sin
  | n + 2 =>
      (((continuous_const.mul Real.continuous_sin).mul (continuous_su2Char (n + 1))).add
        ((continuous_const.mul Real.continuous_cos).mul (continuous_su2CharDeriv (n + 1)))).sub
        (continuous_su2CharDeriv n)

/-- Exact derivative `HasDerivAt (su2Char n) (su2CharDeriv n θ) θ` for all `n : ℕ, θ : ℝ`. -/
theorem hasDerivAt_su2Char : ∀ (n : ℕ) (θ : ℝ),
    HasDerivAt (su2Char n) (su2CharDeriv n θ) θ
  | 0, θ => by
      simpa [su2Char, su2CharDeriv] using hasDerivAt_const θ (1 : ℝ)
  | 1, θ => by
      have h : HasDerivAt (fun x : ℝ => 2 * Real.cos x) (2 * (-Real.sin θ)) θ :=
        (Real.hasDerivAt_cos θ).const_mul (2 : ℝ)
      have hfun : su2Char 1 = fun x : ℝ => 2 * Real.cos x := by
        funext x; rfl
      rw [hfun]
      exact h.congr_deriv (by simp [su2CharDeriv])
  | n + 2, θ => by
      have hcos : HasDerivAt (fun x : ℝ => 2 * Real.cos x) (2 * (-Real.sin θ)) θ :=
        (Real.hasDerivAt_cos θ).const_mul (2 : ℝ)
      have h1 := hasDerivAt_su2Char (n + 1) θ
      have h0 := hasDerivAt_su2Char n θ
      have hmul : HasDerivAt
          (fun x : ℝ => 2 * Real.cos x * su2Char (n + 1) x - su2Char n x)
          (2 * (-Real.sin θ) * su2Char (n + 1) θ + 2 * Real.cos θ * su2CharDeriv (n + 1) θ -
            su2CharDeriv n θ) θ :=
        (hcos.mul h1).sub h0
      have hfun : su2Char (n + 2) =
          fun x : ℝ => 2 * Real.cos x * su2Char (n + 1) x - su2Char n x := by
        funext x; rfl
      rw [hfun]
      exact hmul.congr_deriv (by simp [su2CharDeriv])

/-- Differentiated Weyl character formula:
    `u_n'(θ) * sin θ + u_n(θ) * cos θ = (n + 1) * cos ((n + 1) * θ)` for all `n : ℕ, θ : ℝ`. -/
theorem su2CharDeriv_mul_sin_add (n : ℕ) (θ : ℝ) :
    su2CharDeriv n θ * Real.sin θ + su2Char n θ * Real.cos θ =
      ((n + 1 : ℕ) : ℝ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) := by
  have hlhs : HasDerivAt (fun x => su2Char n x * Real.sin x)
      (su2CharDeriv n θ * Real.sin θ + su2Char n θ * Real.cos θ) θ :=
    (hasDerivAt_su2Char n θ).mul (Real.hasDerivAt_sin θ)
  have hlin : HasDerivAt (fun x : ℝ => ((n + 1 : ℕ) : ℝ) * x) ((n + 1 : ℕ) : ℝ) θ := by
    simpa using (hasDerivAt_id θ).const_mul ((n + 1 : ℕ) : ℝ)
  have hrhs : HasDerivAt (fun x => Real.sin (((n + 1 : ℕ) : ℝ) * x))
      (Real.cos (((n + 1 : ℕ) : ℝ) * θ) * ((n + 1 : ℕ) : ℝ)) θ :=
    (Real.hasDerivAt_sin (((n + 1 : ℕ) : ℝ) * θ)).comp θ hlin
  have hfun : (fun x => su2Char n x * Real.sin x) =
      fun x => Real.sin (((n + 1 : ℕ) : ℝ) * x) := by
    funext x
    exact su2Char_mul_sin n x
  rw [hfun] at hlhs
  have heq := hlhs.unique hrhs
  linarith

/-- Exact weighted-derivative formula on all of `ℝ`:
    `sin²(θ) * u_n'(θ) = (n + 1) sin θ cos((n + 1) θ) - cos θ sin((n + 1) θ)`. -/
theorem sin_sq_mul_su2CharDeriv (n : ℕ) (θ : ℝ) :
    (Real.sin θ) ^ 2 * su2CharDeriv n θ =
      ((n + 1 : ℕ) : ℝ) * Real.sin θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ) -
        Real.cos θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
  have h1 := su2CharDeriv_mul_sin_add n θ
  have h2 := su2Char_mul_sin n θ
  have hmul := congrArg (fun t => t * Real.sin θ) h1
  have h3 : (su2CharDeriv n θ * Real.sin θ + su2Char n θ * Real.cos θ) * Real.sin θ =
      (Real.sin θ) ^ 2 * su2CharDeriv n θ + Real.cos θ * (su2Char n θ * Real.sin θ) := by
    ring
  rw [h3, h2] at hmul
  linarith

/-- **Exact `S³ ≅ SU(2)` Radial Laplace–Beltrami / Sturm–Liouville Eigenvalue Identity:**
    For every `n : ℕ` and every `θ : ℝ`,
    `d/dθ (sin²(θ) * u_n'(θ)) = - (n * (n + 2)) * sin²(θ) * u_n(θ)`. -/
theorem hasDerivAt_sin_sq_mul_su2CharDeriv (n : ℕ) (θ : ℝ) :
    HasDerivAt (fun x => (Real.sin x) ^ 2 * su2CharDeriv n x)
      (-((n * (n + 2) : ℕ) : ℝ) * (Real.sin θ) ^ 2 * su2Char n θ) θ := by
  have hfun : (fun x => (Real.sin x) ^ 2 * su2CharDeriv n x) =
      fun x => ((n + 1 : ℕ) : ℝ) * Real.sin x * Real.cos (((n + 1 : ℕ) : ℝ) * x) -
        Real.cos x * Real.sin (((n + 1 : ℕ) : ℝ) * x) := by
    funext x
    exact sin_sq_mul_su2CharDeriv n x
  rw [hfun]
  have hlin : HasDerivAt (fun x : ℝ => ((n + 1 : ℕ) : ℝ) * x) ((n + 1 : ℕ) : ℝ) θ := by
    simpa using (hasDerivAt_id θ).const_mul ((n + 1 : ℕ) : ℝ)
  have hsin_n : HasDerivAt (fun x => Real.sin (((n + 1 : ℕ) : ℝ) * x))
      (Real.cos (((n + 1 : ℕ) : ℝ) * θ) * ((n + 1 : ℕ) : ℝ)) θ :=
    (Real.hasDerivAt_sin (((n + 1 : ℕ) : ℝ) * θ)).comp θ hlin
  have hcos_n : HasDerivAt (fun x => Real.cos (((n + 1 : ℕ) : ℝ) * x))
      (-Real.sin (((n + 1 : ℕ) : ℝ) * θ) * ((n + 1 : ℕ) : ℝ)) θ :=
    (Real.hasDerivAt_cos (((n + 1 : ℕ) : ℝ) * θ)).comp θ hlin
  have hterm1 : HasDerivAt
      (fun x => ((n + 1 : ℕ) : ℝ) * Real.sin x * Real.cos (((n + 1 : ℕ) : ℝ) * x))
      (((n + 1 : ℕ) : ℝ) * Real.cos θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ) +
        ((n + 1 : ℕ) : ℝ) * Real.sin θ * (-Real.sin (((n + 1 : ℕ) : ℝ) * θ) * ((n + 1 : ℕ) : ℝ))) θ :=
    ((Real.hasDerivAt_sin θ).const_mul ((n + 1 : ℕ) : ℝ)).mul hcos_n
  have hterm2 : HasDerivAt
      (fun x => Real.cos x * Real.sin (((n + 1 : ℕ) : ℝ) * x))
      ((-Real.sin θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) +
        Real.cos θ * (Real.cos (((n + 1 : ℕ) : ℝ) * θ) * ((n + 1 : ℕ) : ℝ))) θ :=
    (Real.hasDerivAt_cos θ).mul hsin_n
  have hdiff : HasDerivAt
      (fun x => ((n + 1 : ℕ) : ℝ) * Real.sin x * Real.cos (((n + 1 : ℕ) : ℝ) * x) -
        Real.cos x * Real.sin (((n + 1 : ℕ) : ℝ) * x))
      ((((n + 1 : ℕ) : ℝ) * Real.cos θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ) +
        ((n + 1 : ℕ) : ℝ) * Real.sin θ * (-Real.sin (((n + 1 : ℕ) : ℝ) * θ) * ((n + 1 : ℕ) : ℝ))) -
       ((-Real.sin θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) +
        Real.cos θ * (Real.cos (((n + 1 : ℕ) : ℝ) * θ) * ((n + 1 : ℕ) : ℝ)))) θ :=
    hterm1.sub hterm2
  refine hdiff.congr_deriv ?_
  have hw := su2Char_mul_sin n θ
  rw [← hw]
  push_cast
  ring

-- ============================================================================
-- 3. Exact Sturm–Liouville Integration by Parts & Dirichlet Form Diagonalization
-- ============================================================================

/-- Exact `S³` radial Dirichlet bilinear form in `θ`-coordinates:
    `E_{S³}(df, dg) = (2 / π) * ∫_0^π df(θ) * dg(θ) * sin²(θ) dθ`. -/
noncomputable def su2DirichletBilin (df dg : ℝ → ℝ) : ℝ :=
  su2WeylAvg (fun θ => df θ * dg θ)

/-- Exact `S³` radial Dirichlet energy of a function with derivative `df`:
    `E_{S³}(f) = (2 / π) * ∫_0^π (df(θ))² * sin²(θ) dθ`. -/
noncomputable def su2DirichletEnergy (df : ℝ → ℝ) : ℝ :=
  su2WeylAvg (fun θ => (df θ) ^ 2)

/-- Exact variance under the `SU(2)` Weyl class-function measure `su2WeylAvg`:
    `Var_ν(f) = su2WeylAvg (fun θ => (f θ - su2WeylAvg f) ^ 2)`. -/
noncomputable def su2WeylVar (f : ℝ → ℝ) : ℝ :=
  su2WeylAvg (fun θ => (f θ - su2WeylAvg f) ^ 2)

/-- **Exact Sturm–Liouville Integration-by-Parts Identity on `[0, π]`:**
    Because `sin²(0) = sin²(π) = 0`, all boundary terms vanish identically:
    if `d/dθ (sin²(θ) df(θ)) = -Lf(θ)` and `g' = dg`, then
    `∫_0^π sin²(θ) df(θ) dg(θ) dθ = ∫_0^π Lf(θ) g(θ) dθ`. -/
theorem su2_sturm_liouville_ibp {df Lf g dg : ℝ → ℝ}
    (hLf_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x => (Real.sin x) ^ 2 * df x) (-Lf θ) θ)
    (hg_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt g (dg θ) θ)
    (hLf_cont : Continuous (fun θ => Lf θ * g θ))
    (hgrad_cont : Continuous (fun θ => (Real.sin θ) ^ 2 * df θ * dg θ)) :
    ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 * df θ * dg θ =
      ∫ θ in (0 : ℝ)..Real.pi, Lf θ * g θ := by
  let H : ℝ → ℝ := fun θ => ((Real.sin θ) ^ 2 * df θ) * g θ
  have hH_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt H ((Real.sin θ) ^ 2 * df θ * dg θ - Lf θ * g θ) θ := by
    intro θ hθ
    have hmul : HasDerivAt H ((-Lf θ) * g θ + ((Real.sin θ) ^ 2 * df θ) * dg θ) θ :=
      (hLf_deriv θ hθ).mul (hg_deriv θ hθ)
    exact hmul.congr_deriv (by ring)
  have hint1 : IntervalIntegrable (fun θ => (Real.sin θ) ^ 2 * df θ * dg θ) volume 0 Real.pi :=
    hgrad_cont.intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable (fun θ => Lf θ * g θ) volume 0 Real.pi :=
    hLf_cont.intervalIntegrable 0 Real.pi
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hint1.sub hint2)
  have hH0 : H 0 = 0 := by simp [H]
  have hHpi : H Real.pi = 0 := by simp [H]
  rw [hHpi, hH0, sub_self, intervalIntegral.integral_sub hint1 hint2] at hftc
  linarith

/-- **Exact Diagonalization of the `S³` Dirichlet Form on `SU(2)` Characters:**
    For all `m n : ℕ`,
    `su2DirichletBilin (su2CharDeriv m) (su2CharDeriv n) = if m = n then m * (m + 2) else 0`. -/
theorem su2DirichletBilin_su2Char (m n : ℕ) :
    su2DirichletBilin (su2CharDeriv m) (su2CharDeriv n) =
      if m = n then ((m * (m + 2) : ℕ) : ℝ) else 0 := by
  unfold su2DirichletBilin su2WeylAvg
  have hrew :
      (∫ θ in (0 : ℝ)..Real.pi, su2CharDeriv m θ * su2CharDeriv n θ * (Real.sin θ) ^ 2) =
        ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 * su2CharDeriv m θ * su2CharDeriv n θ := by
    congr 1; funext θ; ring
  rw [hrew]
  have hibp := su2_sturm_liouville_ibp
    (df := su2CharDeriv m)
    (Lf := fun θ => ((m * (m + 2) : ℕ) : ℝ) * (Real.sin θ) ^ 2 * su2Char m θ)
    (g := su2Char n)
    (dg := su2CharDeriv n)
    (fun θ _ => by
      simpa [neg_mul] using hasDerivAt_sin_sq_mul_su2CharDeriv m θ)
    (fun θ _ => hasDerivAt_su2Char n θ)
    ((continuous_const.mul (Real.continuous_sin.pow 2)).mul (continuous_su2Char m) |>.mul
      (continuous_su2Char n))
    (((Real.continuous_sin.pow 2).mul (continuous_su2CharDeriv m)).mul
      (continuous_su2CharDeriv n))
  rw [hibp]
  have hpull :
      (∫ θ in (0 : ℝ)..Real.pi,
        ((m * (m + 2) : ℕ) : ℝ) * (Real.sin θ) ^ 2 * su2Char m θ * su2Char n θ) =
      ((m * (m + 2) : ℕ) : ℝ) *
        ∫ θ in (0 : ℝ)..Real.pi, (su2Char m θ * su2Char n θ) * (Real.sin θ) ^ 2 := by
    have hfun :
        (fun θ => ((m * (m + 2) : ℕ) : ℝ) * (Real.sin θ) ^ 2 * su2Char m θ * su2Char n θ) =
        fun θ => ((m * (m + 2) : ℕ) : ℝ) * ((su2Char m θ * su2Char n θ) * (Real.sin θ) ^ 2) := by
      funext θ; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hpull]
  have horth := su2Char_orthogonality m n
  unfold su2WeylAvg at horth
  calc
    (2 / Real.pi) *
        (((m * (m + 2) : ℕ) : ℝ) *
          ∫ θ in (0 : ℝ)..Real.pi, (su2Char m θ * su2Char n θ) * (Real.sin θ) ^ 2)
      = ((m * (m + 2) : ℕ) : ℝ) *
          ((2 / Real.pi) *
            ∫ θ in (0 : ℝ)..Real.pi, (su2Char m θ * su2Char n θ) * (Real.sin θ) ^ 2) := by
        ring
    _ = ((m * (m + 2) : ℕ) : ℝ) * (if m = n then 1 else 0) := by rw [horth]
    _ = if m = n then ((m * (m + 2) : ℕ) : ℝ) else 0 := by split_ifs <;> ring

-- ============================================================================
-- 4. Finite Character Expansions: Exact Variance, Dirichlet Energy & Gap λ₁ = 3
-- ============================================================================

/-- Finite `SU(2)` character expansion `f(θ) = ∑_{n=0}^N a_n * su2Char n θ`. -/
noncomputable def su2CharCombo (N : ℕ) (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), a n * su2Char n θ

/-- Exact derivative `f'(θ) = ∑_{n=0}^N a_n * su2CharDeriv n θ` of `su2CharCombo N a`. -/
noncomputable def su2CharComboDeriv (N : ℕ) (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), a n * su2CharDeriv n θ

theorem continuous_su2CharCombo (N : ℕ) (a : ℕ → ℝ) :
    Continuous (su2CharCombo N a) := by
  unfold su2CharCombo
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_su2Char n)

theorem continuous_su2CharComboDeriv (N : ℕ) (a : ℕ → ℝ) :
    Continuous (su2CharComboDeriv N a) := by
  unfold su2CharComboDeriv
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_su2CharDeriv n)

theorem hasDerivAt_su2CharCombo (N : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (su2CharCombo N a) (su2CharComboDeriv N a θ) θ := by
  unfold su2CharCombo su2CharComboDeriv
  simpa using HasDerivAt.fun_sum (u := Finset.range (N + 1)) fun n _ =>
    (hasDerivAt_su2Char n θ).const_mul (a n)

/-- Linearity of `su2WeylAvg` over finite sums of continuous functions. -/
lemma su2WeylAvg_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, Continuous (F i)) :
    su2WeylAvg (fun θ => ∑ i ∈ s, F i θ) = ∑ i ∈ s, su2WeylAvg (F i) := by
  unfold su2WeylAvg
  have hfun : (fun θ => (∑ i ∈ s, F i θ) * (Real.sin θ) ^ 2) =
      fun θ => ∑ i ∈ s, F i θ * (Real.sin θ) ^ 2 := by
    funext θ
    exact Finset.sum_mul s (fun i => F i θ) ((Real.sin θ) ^ 2)
  rw [hfun, intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
  · intro i hi
    exact ((hF i hi).mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi

/-- Exact Weyl average of a finite character expansion: `E_ν[∑_{n=0}^N a_n u_n] = a_0`. -/
theorem su2WeylAvg_su2CharCombo (N : ℕ) (a : ℕ → ℝ) :
    su2WeylAvg (su2CharCombo N a) = a 0 := by
  unfold su2CharCombo
  rw [su2WeylAvg_finset_sum (Finset.range (N + 1)) (fun n θ => a n * su2Char n θ)
    (fun n _ => continuous_const.mul (continuous_su2Char n))]
  have hterm : ∀ n ∈ Finset.range (N + 1),
      su2WeylAvg (fun θ => a n * su2Char n θ) = if n = 0 then a 0 else 0 := by
    intro n _
    rw [su2WeylAvg_const_mul]
    cases n with
    | zero =>
      simp [su2Char, su2WeylAvg_one]
    | succ k =>
      have h0 : su2WeylAvg (su2Char (k + 1)) = 0 := su2WeylAvg_su2Char_eq_zero (Nat.succ_pos k)
      simp [h0]
  rw [Finset.sum_congr rfl hterm]
  simp

/-- Exact Parseval / Variance Identity for a finite `SU(2)` character expansion:
    `Var_ν(∑_{n=0}^N a_n u_n) = ∑_{n=0}^{N-1} a_{n+1}²` (sum over nontrivial irreps `1 ≤ n ≤ N`). -/
theorem su2WeylVar_su2CharCombo (N : ℕ) (a : ℕ → ℝ) :
    su2WeylVar (su2CharCombo N a) = ∑ n ∈ Finset.range N, (a (n + 1)) ^ 2 := by
  unfold su2WeylVar
  rw [su2WeylAvg_su2CharCombo]
  have hdiff : ∀ θ : ℝ,
      su2CharCombo N a θ - a 0 = ∑ n ∈ Finset.range N, a (n + 1) * su2Char (n + 1) θ := by
    intro θ
    unfold su2CharCombo
    rw [Finset.sum_range_succ']
    simp [su2Char]
  have hsq : (fun θ => (su2CharCombo N a θ - a 0) ^ 2) =
      fun θ => ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (a (m + 1) * a (n + 1)) * (su2Char (m + 1) θ * su2Char (n + 1) θ) := by
    funext θ
    rw [hdiff θ, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hsq]
  rw [su2WeylAvg_finset_sum (Finset.range N)
    (fun m θ => ∑ n ∈ Finset.range N,
      (a (m + 1) * a (n + 1)) * (su2Char (m + 1) θ * su2Char (n + 1) θ))
    (fun m _ => continuous_finsetSum _ fun n _ =>
      continuous_const.mul ((continuous_su2Char (m + 1)).mul (continuous_su2Char (n + 1))))]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [su2WeylAvg_finset_sum (Finset.range N)
    (fun n θ => (a (m + 1) * a (n + 1)) * (su2Char (m + 1) θ * su2Char (n + 1) θ))
    (fun n _ => continuous_const.mul ((continuous_su2Char (m + 1)).mul (continuous_su2Char (n + 1))))]
  have hinner : ∀ n ∈ Finset.range N,
      su2WeylAvg (fun θ => (a (m + 1) * a (n + 1)) * (su2Char (m + 1) θ * su2Char (n + 1) θ)) =
        if m = n then (a (m + 1)) ^ 2 else 0 := by
    intro n _
    rw [su2WeylAvg_const_mul, su2Char_orthogonality (m + 1) (n + 1)]
    by_cases hmn : m = n
    · subst hmn; simp; ring
    · simp [hmn]
  rw [Finset.sum_congr rfl hinner]
  simp [hm]

/-- Exact Diagonalized `S³` Dirichlet Energy for a finite `SU(2)` character expansion:
    `E_{S³}(∑_{n=0}^N a_n u_n) = ∑_{n=0}^{N-1} (n + 1)(n + 3) a_{n+1}²`. -/
theorem su2DirichletEnergy_su2CharCombo (N : ℕ) (a : ℕ → ℝ) :
    su2DirichletEnergy (su2CharComboDeriv N a) =
      ∑ n ∈ Finset.range N, (((n + 1) * (n + 3) : ℕ) : ℝ) * (a (n + 1)) ^ 2 := by
  unfold su2DirichletEnergy
  have hderiv_shift : ∀ θ : ℝ,
      su2CharComboDeriv N a θ = ∑ n ∈ Finset.range N, a (n + 1) * su2CharDeriv (n + 1) θ := by
    intro θ
    unfold su2CharComboDeriv
    rw [Finset.sum_range_succ']
    simp [su2CharDeriv]
  have hsq : (fun θ => (su2CharComboDeriv N a θ) ^ 2) =
      fun θ => ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (a (m + 1) * a (n + 1)) * (su2CharDeriv (m + 1) θ * su2CharDeriv (n + 1) θ) := by
    funext θ
    rw [hderiv_shift θ, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hsq]
  rw [su2WeylAvg_finset_sum (Finset.range N)
    (fun m θ => ∑ n ∈ Finset.range N,
      (a (m + 1) * a (n + 1)) * (su2CharDeriv (m + 1) θ * su2CharDeriv (n + 1) θ))
    (fun m _ => continuous_finsetSum _ fun n _ =>
      continuous_const.mul ((continuous_su2CharDeriv (m + 1)).mul (continuous_su2CharDeriv (n + 1))))]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [su2WeylAvg_finset_sum (Finset.range N)
    (fun n θ => (a (m + 1) * a (n + 1)) * (su2CharDeriv (m + 1) θ * su2CharDeriv (n + 1) θ))
    (fun n _ => continuous_const.mul ((continuous_su2CharDeriv (m + 1)).mul (continuous_su2CharDeriv (n + 1))))]
  have hinner : ∀ n ∈ Finset.range N,
      su2WeylAvg (fun θ => (a (m + 1) * a (n + 1)) * (su2CharDeriv (m + 1) θ * su2CharDeriv (n + 1) θ)) =
        if m = n then (((m + 1) * (m + 3) : ℕ) : ℝ) * (a (m + 1)) ^ 2 else 0 := by
    intro n _
    rw [su2WeylAvg_const_mul]
    have hbilin := su2DirichletBilin_su2Char (m + 1) (n + 1)
    unfold su2DirichletBilin at hbilin
    rw [hbilin]
    by_cases hmn : m = n
    · subst hmn; simp; ring
    · simp [hmn]
  rw [Finset.sum_congr rfl hinner]
  simp [hm]

/-- **Exact Sharp `S³ ≅ SU(2)` Spectral Gap / Poincaré Inequality (`λ₁ = 3`):**
    For every finite `SU(2)` character expansion `f = su2CharCombo N a`,
    `3 * su2WeylVar f ≤ su2DirichletEnergy f'`. -/
theorem su2_s3_class_poincare_exact (N : ℕ) (a : ℕ → ℝ) :
    3 * su2WeylVar (su2CharCombo N a) ≤
      su2DirichletEnergy (su2CharComboDeriv N a) := by
  rw [su2WeylVar_su2CharCombo, su2DirichletEnergy_su2CharCombo, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have hlam : (3 : ℝ) ≤ (((n + 1) * (n + 3) : ℕ) : ℝ) := by
    have hnat : 3 ≤ (n + 1) * (n + 3) := by nlinarith
    exact_mod_cast hnat
  exact mul_le_mul_of_nonneg_right hlam (sq_nonneg (a (n + 1)))

/-- Poincaré constant form (`C_{S³} = 1 / 3`):
    `su2WeylVar f ≤ (1 / 3) * su2DirichletEnergy f'`. -/
theorem su2_s3_class_poincare_const (N : ℕ) (a : ℕ → ℝ) :
    su2WeylVar (su2CharCombo N a) ≤
      (1 / 3 : ℝ) * su2DirichletEnergy (su2CharComboDeriv N a) := by
  linarith [su2_s3_class_poincare_exact N a]

/-- **Exact Sharpness Witness (`λ₁ = 3` is Attained by `u₁(θ) = 2 cos θ`):**
    `su2WeylVar (su2Char 1) = 1` and `su2DirichletEnergy (su2CharDeriv 1) = 3`,
    so `3 * su2WeylVar (su2Char 1) = su2DirichletEnergy (su2CharDeriv 1)`. -/
theorem su2_s3_poincare_sharp :
    su2WeylVar (su2Char 1) = 1 ∧
    su2DirichletEnergy (su2CharDeriv 1) = 3 ∧
    3 * su2WeylVar (su2Char 1) = su2DirichletEnergy (su2CharDeriv 1) := by
  let a : ℕ → ℝ := fun n => if n = 1 then 1 else 0
  have hf : su2CharCombo 1 a = su2Char 1 := by
    funext θ
    simp [su2CharCombo, a]
  have hdf : su2CharComboDeriv 1 a = su2CharDeriv 1 := by
    funext θ
    simp [su2CharComboDeriv, a]
  have hvar : su2WeylVar (su2Char 1) = 1 := by
    rw [← hf, su2WeylVar_su2CharCombo]
    simp [a]
  have hdir : su2DirichletEnergy (su2CharDeriv 1) = 3 := by
    rw [← hdf, su2DirichletEnergy_su2CharCombo]
    simp [a]
  refine ⟨hvar, hdir, by linarith⟩

-- ============================================================================
-- 5. Mathlib Probability Measure `su2WeylMeasure` & Parameter-Free Holley–Stroock
-- ============================================================================

/-- Nonnegative `ENNReal` Weyl density `(2 / π) sin²(θ)` on `ℝ`. -/
noncomputable def su2WeylDensity (θ : ℝ) : ENNReal :=
  ENNReal.ofReal ((2 / Real.pi) * (Real.sin θ) ^ 2)

lemma su2WeylDensity_measurable : Measurable su2WeylDensity := by
  unfold su2WeylDensity
  exact ENNReal.measurable_ofReal.comp
    (continuous_const.mul (Real.continuous_sin.pow 2)).measurable

/-- Actual Mathlib Borel probability measure `dν(θ) = (2 / π) sin²(θ) 1_{(0, π]}(θ) dθ`
    on `ℝ`, representing the continuous `SU(2) ≅ S³` Weyl class-angle distribution. -/
noncomputable def su2WeylMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).withDensity su2WeylDensity

/-- Exact equivalence between Bochner integration against `su2WeylMeasure` and `su2WeylAvg`
    for every function `f : ℝ → ℝ`. -/
theorem integral_su2WeylMeasure_eq_su2WeylAvg (f : ℝ → ℝ) :
    ∫ θ, f θ ∂su2WeylMeasure = su2WeylAvg f := by
  unfold su2WeylMeasure
  rw [integral_withDensity_eq_integral_toReal_smul su2WeylDensity_measurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hsmul : (fun θ => (su2WeylDensity θ).toReal • f θ) =
      fun θ => (2 / Real.pi) * (f θ * (Real.sin θ) ^ 2) := by
    funext θ
    unfold su2WeylDensity
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    ring
  rw [hsmul, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_const_mul]
  rfl

/-- Every continuous function `f : ℝ → ℝ` is integrable with respect to `su2WeylMeasure`. -/
theorem integrable_su2WeylMeasure (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable f su2WeylMeasure := by
  unfold su2WeylMeasure
  rw [integrable_withDensity_iff_integrable_smul₀' su2WeylDensity_measurable.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hsmul : (fun θ => (su2WeylDensity θ).toReal • f θ) =
      fun θ => (2 / Real.pi) * (f θ * (Real.sin θ) ^ 2) := by
    funext θ
    unfold su2WeylDensity
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    ring
  rw [hsmul]
  have hint : IntervalIntegrable (fun θ => (2 / Real.pi) * (f θ * (Real.sin θ) ^ 2)) volume 0 Real.pi :=
    (continuous_const.mul (hf.mul (Real.continuous_sin.pow 2))).intervalIntegrable 0 Real.pi
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hint

/-- `su2WeylMeasure` is a genuine Mathlib `IsProbabilityMeasure`. -/
instance isProbabilityMeasure_su2WeylMeasure : IsProbabilityMeasure su2WeylMeasure := by
  constructor
  unfold su2WeylMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnonneg : ∀ θ, 0 ≤ (2 / Real.pi) * (Real.sin θ) ^ 2 := fun _ => by positivity
  have hint : IntegrableOn (fun θ => (2 / Real.pi) * (Real.sin θ) ^ 2) (Set.Ioc (0 : ℝ) Real.pi) volume := by
    have h : IntervalIntegrable (fun θ => (2 / Real.pi) * (Real.sin θ) ^ 2) volume 0 Real.pi :=
      (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp h
  unfold su2WeylDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg)]
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_const_mul, integral_sin_sq_zero_pi]
  have hone : (2 / Real.pi) * (Real.pi / 2) = 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hone, ENNReal.ofReal_one]

/-- Exact match between `probVariance su2WeylMeasure f` and `su2WeylVar f`. -/
theorem probVariance_su2WeylMeasure_eq (f : ℝ → ℝ) :
    probVariance su2WeylMeasure f = su2WeylVar f := by
  unfold probVariance su2WeylVar
  rw [integral_su2WeylMeasure_eq_su2WeylAvg f]
  exact integral_su2WeylMeasure_eq_su2WeylAvg (fun θ => (f θ - su2WeylAvg f) ^ 2)

/-- **Measure-Theoretic `S³ ≅ SU(2)` Poincaré Inequality (`C_{S³} = 1 / 3`):**
    Directly stated in `CoarseBlockHolleyStroock.probVariance` form on `su2WeylMeasure`. -/
theorem su2WeylMeasure_poincare_exact (N : ℕ) (a : ℕ → ℝ) :
    probVariance su2WeylMeasure (su2CharCombo N a) ≤
      (1 / 3 : ℝ) * ∫ θ, (su2CharComboDeriv N a θ) ^ 2 ∂su2WeylMeasure := by
  rw [probVariance_su2WeylMeasure_eq,
    integral_su2WeylMeasure_eq_su2WeylAvg (fun θ => (su2CharComboDeriv N a θ) ^ 2)]
  exact su2_s3_class_poincare_const N a

/-- **Parameter-Free Holley–Stroock Poincaré Inequality on `su2WeylMeasure`:**
    For any bounded measurable radial potential `m ≤ V θ ≤ M` on `[0, π]`, the Gibbs
    perturbation of `su2WeylMeasure` by `exp (-V)` satisfies Poincaré with explicit
    constant `(1 / 3) * exp (M - m)` (no abstract `C_base` hypothesis). -/
theorem su2_weyl_holley_stroock_poincare_explicit
    {V : ℝ → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V su2WeylMeasure)
    (hV_lo : ∀ θ, m ≤ V θ) (hV_hi : ∀ θ, V θ ≤ M)
    (N : ℕ) (a : ℕ → ℝ) :
    gibbsVariance su2WeylMeasure V (su2CharCombo N a) ≤
      ((1 / 3 : ℝ) * Real.exp (M - m)) *
      gibbsExpect su2WeylMeasure V (fun θ => (su2CharComboDeriv N a θ) ^ 2) :=
  holley_stroock_poincare su2WeylMeasure hV_meas hV_lo hV_hi
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (integrable_su2WeylMeasure _ (continuous_su2CharCombo N a))
    (integrable_su2WeylMeasure _ ((continuous_su2CharCombo N a).pow 2))
    (integrable_su2WeylMeasure _ ((continuous_su2CharComboDeriv N a).pow 2))
    (fun θ => sq_nonneg _)
    (su2WeylMeasure_poincare_exact N a)

-- ============================================================================
-- 6. Direct Elimination of `C_base` in `WilsonSixStapleEffectiveActionBridge`
-- ============================================================================

/-- Class-angle coordinate `θ(U) = arccos (halfTr (U l₀)) ∈ [0, π]` of a single link `l₀`. -/
noncomputable def linkClassAngle {L_int : Type*} (l₀ : L_int) (U : L_int → SU2Elem) : ℝ :=
  Real.arccos (halfTr (U l₀))

/-- **Explicit, Parameter-Free Physical Poincaré Inequality for the 4D `SU(2)` Single-Link
    Six-Staple Wilson Marginal (Discharging `C_base = 1 / 3`):**
    Plugs the proved exact `S³ ≅ SU(2)` spectral gap `λ₁ = 3` (`C_{S³} = 1 / 3`) directly
    into `WilsonSixStapleEffectiveAction.wilson_single_link_six_staple_poincare`,
    completely eliminating the abstract `C_base` and `hPoincare` hypotheses for every
    single-link base measure `μ_int` whose class-angle pushforward is `su2WeylMeasure`,
    and yielding the explicit volume-uniform physical Poincaré constant `(1 / 3) * exp (12 * |β|)`. -/
theorem su2_wilson_single_link_six_staple_explicit_poincare
    {L_int L_ext ι : Type*}
    [MeasurableSpace (L_int → SU2Elem)] [MeasurableSpace (L_ext → SU2Elem)]
    (μ_int : Measure (L_int → SU2Elem)) [IsProbabilityMeasure μ_int]
    (μ_ext : Measure (L_ext → SU2Elem)) [IsProbabilityMeasure μ_ext]
    (l₀ : L_int)
    (hAngle_meas : AEMeasurable (linkClassAngle l₀) μ_int)
    (hWeyl : Measure.map (linkClassAngle l₀) μ_int = su2WeylMeasure)
    (β : ℝ) (plaq : ι → Plaquette (L_int ⊕ L_ext)) (P : Finset ι)
    (hInt0 : (intPlaqs plaq P).card = 0)
    (hBdy6 : (bdyPlaqs plaq P).card = 6)
    (hV_meas : AEStronglyMeasurable (effectivePotential μ_ext β plaq P) μ_int)
    (hbulk_meas : AEStronglyMeasurable (bulkAction β plaq P) μ_ext)
    (hbdy_meas : ∀ U_int, AEStronglyMeasurable
      (fun U_ext => wilsonAction β plaq (bdyPlaqs plaq P) (Sum.elim U_int U_ext)) μ_ext)
    (N : ℕ) (a : ℕ → ℝ) :
    gibbsVariance μ_int (effectivePotential μ_ext β plaq P)
      (fun U => su2CharCombo N a (linkClassAngle l₀ U)) ≤
      ((1 / 3 : ℝ) * Real.exp (12 * |β|)) *
      gibbsExpect μ_int (effectivePotential μ_ext β plaq P)
        (fun U => (su2CharComboDeriv N a (linkClassAngle l₀ U)) ^ 2) := by
  let f : ℝ → ℝ := su2CharCombo N a
  let df2 : ℝ → ℝ := fun θ => (su2CharComboDeriv N a θ) ^ 2
  have hf_cont : Continuous f := continuous_su2CharCombo N a
  have hdf2_cont : Continuous df2 := (continuous_su2CharComboDeriv N a).pow 2
  have hf_int_weyl : Integrable f su2WeylMeasure := integrable_su2WeylMeasure f hf_cont
  have hf2_int_weyl : Integrable (fun θ => (f θ) ^ 2) su2WeylMeasure :=
    integrable_su2WeylMeasure _ (hf_cont.pow 2)
  have hdf2_int_weyl : Integrable df2 su2WeylMeasure := integrable_su2WeylMeasure df2 hdf2_cont
  have hf_int : Integrable (fun U => f (linkClassAngle l₀ U)) μ_int := by
    rw [← hWeyl] at hf_int_weyl
    exact (integrable_map_measure hf_int_weyl.aestronglyMeasurable hAngle_meas).mp hf_int_weyl
  have hf2_int : Integrable (fun U => (f (linkClassAngle l₀ U)) ^ 2) μ_int := by
    rw [← hWeyl] at hf2_int_weyl
    exact (integrable_map_measure hf2_int_weyl.aestronglyMeasurable hAngle_meas).mp hf2_int_weyl
  have hdf2_int : Integrable (fun U => df2 (linkClassAngle l₀ U)) μ_int := by
    rw [← hWeyl] at hdf2_int_weyl
    exact (integrable_map_measure hdf2_int_weyl.aestronglyMeasurable hAngle_meas).mp hdf2_int_weyl
  have hmean : ∫ U, f (linkClassAngle l₀ U) ∂μ_int = ∫ θ, f θ ∂su2WeylMeasure := by
    rw [← hWeyl, integral_map hAngle_meas (hf_cont.aestronglyMeasurable)]
  have hvar_eq : probVariance μ_int (fun U => f (linkClassAngle l₀ U)) =
      probVariance su2WeylMeasure f := by
    unfold probVariance
    rw [hmean]
    let g : ℝ → ℝ := fun θ => (f θ - ∫ y, f y ∂su2WeylMeasure) ^ 2
    have hg_cont : Continuous g := (hf_cont.sub continuous_const).pow 2
    have hmap := integral_map hAngle_meas hg_cont.aestronglyMeasurable
    rw [hWeyl] at hmap
    exact hmap.symm
  have hdir_eq : ∫ U, df2 (linkClassAngle l₀ U) ∂μ_int = ∫ θ, df2 θ ∂su2WeylMeasure := by
    rw [← hWeyl, integral_map hAngle_meas (hdf2_cont.aestronglyMeasurable)]
  have hPoincare :
      probVariance μ_int (fun U => f (linkClassAngle l₀ U)) ≤
        (1 / 3 : ℝ) * ∫ U, df2 (linkClassAngle l₀ U) ∂μ_int := by
    rw [hvar_eq, hdir_eq]
    exact su2WeylMeasure_poincare_exact N a
  exact wilson_single_link_six_staple_poincare μ_int μ_ext β plaq P hInt0 hBdy6
    hV_meas hbulk_meas hbdy_meas (by norm_num : (0 : ℝ) ≤ 1 / 3)
    hf_int hf2_int hdf2_int (fun U => sq_nonneg _) hPoincare

end MathIR.YM.SU2S3ExactPoincareSpectralGap

#print axioms MathIR.YM.SU2S3ExactPoincareSpectralGap.halfTrace_integral_eq_su2WeylAvg
#print axioms MathIR.YM.SU2S3ExactPoincareSpectralGap.hasDerivAt_sin_sq_mul_su2CharDeriv
#print axioms MathIR.YM.SU2S3ExactPoincareSpectralGap.su2_sturm_liouville_ibp
#print axioms MathIR.YM.SU2S3ExactPoincareSpectralGap.su2DirichletBilin_su2Char
#print axioms MathIR.YM.SU2S3ExactPoincareSpectralGap.su2WeylVar_su2CharCombo
#print axioms MathIR.YM.SU2S3ExactPoincareSpectralGap.su2DirichletEnergy_su2CharCombo
#print axioms MathIR.YM.SU2S3ExactPoincareSpectralGap.su2_s3_class_poincare_exact
#print axioms MathIR.YM.SU2S3ExactPoincareSpectralGap.su2_s3_poincare_sharp
#print axioms MathIR.YM.SU2S3ExactPoincareSpectralGap.su2WeylMeasure_poincare_exact
#print axioms MathIR.YM.SU2S3ExactPoincareSpectralGap.su2_weyl_holley_stroock_poincare_explicit
#print axioms MathIR.YM.SU2S3ExactPoincareSpectralGap.su2_wilson_single_link_six_staple_explicit_poincare
