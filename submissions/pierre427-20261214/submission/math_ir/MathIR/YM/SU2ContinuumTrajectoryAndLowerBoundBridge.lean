/-
  MathIR/YM/SU2ContinuumTrajectoryAndLowerBoundBridge.lean
  --------------------------------------------------------
  4D `SU(2)` Asymptotic-Freedom Continuum Coupling Trajectory `β(a)` (1-Loop &
  2-Loop) and Unconditional Positivity, Explicit Lower Bounds, & Non-Gaussianity
  of the Continuous `SU(2)` Wilson / Haar Measure (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorry`, zero warnings, standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D — Priorities A, D & E of
  `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`):

  1. **Actual 4D `SU(2)` Asymptotic-Freedom Continuum Coupling Trajectory `β(a)`:**
     - Reuses `BalabanSmallLargeFieldRG.ymBeta0` (`b₀ = 11 / (24 π²) > 0`) and
       `WilsonGaugeCovariantRGBlocking.ymBeta1` (`b₁ = 17 / (96 π⁴) > 0`).
     - Constructs the explicit 1-loop continuum trajectory
       `su2Beta1Loop Λ a := 8 * su2B0 * Real.log (1 / (a * Λ))`
       and 2-loop continuum trajectory
       `su2Beta2Loop Λ a := 8 * su2B0 * Real.log (1 / (a * Λ)) + (4 * su2B1 / su2B0) * Real.log (2 * su2B0 * Real.log (1 / (a * Λ)))`.
     - Proves positivity for `0 < a < Λ⁻¹` (`su2Beta1Loop_pos`), UV divergence
       `β(a) → +∞` as `a → 0⁺` (`su2Beta1Loop_tendsto_atTop`), exact dimensional-
       transmutation scaling `Real.exp (-su2Beta1Loop Λ a / (8 * su2B0)) / a = Λ`
       (`su2Beta1Loop_exact_scaling`), and exact RG derivative
       `HasDerivAt (su2Beta1Loop Λ) (-8 * su2B0 / a) a` (`su2Beta1Loop_hasDerivAt`).
     - Defines `su2G1Loop Λ a := Real.sqrt (4 / su2Beta1Loop Λ a)` and proves
       it solves the exact 1-loop Callan–Symanzik equation
       `HasDerivAt (su2G1Loop Λ) (su2B0 * (su2G1Loop Λ a) ^ 3 / a) a`, plugging
       directly into `WilsonGaugeCovariantRGBlocking.Lambda1Loop` with exact
       identity `Lambda1Loop su2B0 a (su2G1Loop Λ) = Λ`.
     - Proves `su2_asymptotic_scaling_implies_positive_continuum_gap`: any
       lattice mass `m_lat` satisfying asymptotic scaling
       `c₁ * exp(-β / (8 b₀)) ≤ m_lat β` for `β ≥ β₀` automatically satisfies
       `c₁ * Λ * a ≤ m_lat (su2Beta1Loop Λ a)` for all `0 < a ≤ Λ⁻¹ * exp(-β₀ / (8 b₀))`.
     - Proves `su2Beta2Loop_gt_1Loop` (for `a Λ < exp(-1/(2 b₀))`) and `su2Beta2Loop_tendsto_atTop`.
       Alignment note (lane L5a, 2026-12-03): inverting the standard two-loop
       `a Λ_L = (b₀ g²)^(-b₁/(2b₀²)) exp(-1/(2 b₀ g²))` gives
       `β = 4/g² ≈ 8 b₀ ℓ + (4 b₁/b₀) log(2ℓ)`, with `ℓ = log(1/(aΛ))`. The `log(2 b₀ ℓ)` used here differs
       by the constant `(4 b₁/b₀) log b₀ ≈ -0.48`, i.e. a rescaled `Λ`. The coefficients
       `b₀ = 11/(24π²)` and `b₁ = 17/(96π⁴)` match the standard SU(2) values (mirror:
       `tests/test_align_l5a_lean_grp02_cpu.py`).

  2. **Unconditional Strict Positivity, Explicit Lower Bound & Haar Non-Gaussianity
     of the Continuous `S³` / `SU(2)` Wilson Plaquette Distribution:**
     - Defines `s3HalfTrVar β := s3Moment β 2 / s3Moment β 0 - (u1 β) ^ 2`
       reusing `ContinuousS3IntegralBridge.s3Moment` and
       `WilsonChessboardAndClusterGap.u1`.
     - `s3HalfTrVar_eq_integral_sq`: exact variance integral identity
       `s3HalfTrVar β = (∫ x in (-1)..1, (x - u1 β)² * s3Weight β x) / s3Moment β 0`.
     - `s3HalfTrVar_pos_all_beta`: **unconditional strict positivity**
       `0 < s3HalfTrVar β` for **every** `β : ℝ` (all couplings, positive,
       zero, or negative), discharging single-plaquette non-degeneracy directly
       on the continuous `SU(2)` measure.
     - `s3HalfTrVar_explicit_lower_bound`: for all `β ≥ 0`,
       `1 / 4 - β ^ 2 / 16 ≤ s3HalfTrVar β`, with `s3HalfTrVar 0 = 1 / 4`,
       `3 / 16 ≤ s3HalfTrVar 1`, and strict explicit positivity on `[0, 2)`.
     - `su2Haar_exact_fourth_cumulant`: proves exact continuous Haar moments on
       `SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2` (`m_0 = π/2`, `E[x] = 0`,
       `E[x²] = 1/4`, `E[x⁴] = 1/8`) directly via `s3Moment_sd_base` and
       `s3Moment_sd_succ`, establishing the exact continuous `SU(2)` Haar fourth
       cumulant `κ₄(0) = E[x⁴] - 3 (E[x²])² = -1/16 ≠ 0` (unconditional
       continuous Haar non-Gaussianity).

  `what_it_does_not_establish`:
  - Does NOT prove non-perturbatively that the actual 4D interacting `SU(2)`
    Wilson lattice mass gap `m_lat(β)` obeys the asymptotic-scaling lower bound
    `c₁ * exp(-β / (8 b₀)) ≤ m_lat(β)` at arbitrarily large `β`; that remains
    the core open UV-to-IR constructive RG obligation.
  - Does NOT prove positive connected variance or non-Gaussianity of the
    4D continuum limit Schwinger functions themselves; Section 2 discharges
    strict variance positivity and fourth-cumulant non-Gaussianity directly on
    the single-plaquette / continuous Haar `SU(2)` measure.
  - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/`
    runtime code.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.BalabanSmallLargeFieldRGBridge
import MathIR.YM.WilsonGaugeCovariantRGBlockingBridge
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.WilsonChessboardAndClusterGapBridge
import MathIR.YM.SU2ProductHaarWilsonAreaLawBridge

open Filter Topology MeasureTheory Set
open MathIR.YM.BalabanSmallLargeFieldRG
open MathIR.YM.WilsonGaugeCovariantRGBlocking
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.WilsonChessboardAndClusterGap
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonAreaLaw

namespace MathIR.YM.SU2ContinuumTrajectoryAndLowerBound

-- ============================================================================
-- Section 1: Actual 4D SU(2) Asymptotic-Freedom Continuum Coupling Trajectory
-- ============================================================================

/-- Exact 1-loop 4D `SU(2)` Yang–Mills beta-function coefficient `b₀ = 11 / (24 π²)`. -/
noncomputable def su2B0 : ℝ := ymBeta0 2

/-- Exact 2-loop 4D `SU(2)` Yang–Mills beta-function coefficient `b₁ = 17 / (96 π⁴)`. -/
noncomputable def su2B1 : ℝ := ymBeta1 2

theorem su2B0_eq : su2B0 = 11 / (24 * Real.pi ^ 2) := by
  unfold su2B0 ymBeta0
  norm_num
  ring

theorem su2B0_pos : 0 < su2B0 := ymBeta0_two_pos

theorem su2B1_eq : su2B1 = 17 / (96 * Real.pi ^ 4) := by
  unfold su2B1 ymBeta1
  norm_num
  ring

theorem su2B1_pos : 0 < su2B1 := ymBeta1_pos (by decide)

/-- Actual 1-loop 4D `SU(2)` asymptotic-freedom continuum coupling trajectory
    `β₁(Λ, a) = 8 b₀ log(1 / (a Λ))` for physical mass scale `Λ > 0` and
    lattice spacing `a > 0`. -/
noncomputable def su2Beta1Loop (Λ a : ℝ) : ℝ :=
  8 * su2B0 * Real.log (1 / (a * Λ))

/-- Actual 2-loop 4D `SU(2)` asymptotic-freedom continuum coupling trajectory
    `β₂(Λ, a) = 8 b₀ log(1 / (a Λ)) + (4 b₁ / b₀) log(2 b₀ log(1 / (a Λ)))`. -/
noncomputable def su2Beta2Loop (Λ a : ℝ) : ℝ :=
  8 * su2B0 * Real.log (1 / (a * Λ)) +
    (4 * su2B1 / su2B0) * Real.log (2 * su2B0 * Real.log (1 / (a * Λ)))

/-- 1-loop bare gauge coupling `g₁(Λ, a) = √(4 / β₁(Λ, a))` corresponding to `β = 4 / g²`. -/
noncomputable def su2G1Loop (Λ a : ℝ) : ℝ :=
  Real.sqrt (4 / su2Beta1Loop Λ a)

/-- Positivity of the 1-loop trajectory `β₁(Λ, a) > 0` for all `0 < a < Λ⁻¹`. -/
theorem su2Beta1Loop_pos {Λ a : ℝ} (hΛ : 0 < Λ) (ha : 0 < a) (ha_lt : a < Λ⁻¹) :
    0 < su2Beta1Loop Λ a := by
  unfold su2Beta1Loop
  have hb0 : 0 < su2B0 := su2B0_pos
  have haΛ_pos : 0 < a * Λ := mul_pos ha hΛ
  have haΛ_lt : a * Λ < 1 := by
    have h := mul_lt_mul_of_pos_right ha_lt hΛ
    rwa [inv_mul_cancel₀ (ne_of_gt hΛ)] at h
  have hinv_gt : 1 < 1 / (a * Λ) := (one_lt_div haΛ_pos).mpr haΛ_lt
  have hlog_pos : 0 < Real.log (1 / (a * Λ)) := Real.log_pos hinv_gt
  positivity

/-- UV asymptotic freedom: `su2Beta1Loop Λ a → +∞` as `a → 0⁺`. -/
theorem su2Beta1Loop_tendsto_atTop {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (su2Beta1Loop Λ) (𝓝[>] 0) atTop := by
  unfold su2Beta1Loop
  have hmul : Tendsto (fun a : ℝ => a * Λ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Tendsto (fun a : ℝ => a * Λ) (𝓝 0) (𝓝 (0 * Λ)) :=
        (continuous_id.mul continuous_const).tendsto 0
      simpa [zero_mul] using hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact mul_pos ha hΛ
  have hinv : Tendsto (fun a : ℝ => 1 / (a * Λ)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hmul
  have hlog : Tendsto (fun a : ℝ => Real.log (1 / (a * Λ))) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hcoef : 0 < 8 * su2B0 := by have := su2B0_pos; positivity
  exact Tendsto.const_mul_atTop hcoef hlog

/-- Exact 1-loop dimensional-transmutation scaling identity:
    `exp(-β₁(Λ, a) / (8 b₀)) / a = Λ` for all `Λ > 0`, `a > 0`. -/
theorem su2Beta1Loop_exact_scaling {Λ a : ℝ} (hΛ : 0 < Λ) (ha : 0 < a) :
    Real.exp (-su2Beta1Loop Λ a / (8 * su2B0)) / a = Λ := by
  unfold su2Beta1Loop
  have hb0_ne : su2B0 ≠ 0 := ne_of_gt su2B0_pos
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have haΛ_pos : 0 < a * Λ := mul_pos ha hΛ
  have harg : -(8 * su2B0 * Real.log (1 / (a * Λ))) / (8 * su2B0) = Real.log (a * Λ) := by
    have hdiv : -(8 * su2B0 * Real.log (1 / (a * Λ))) / (8 * su2B0) = -Real.log (1 / (a * Λ)) := by
      field_simp [hb0_ne]
    rw [hdiv, one_div, Real.log_inv, neg_neg]
  rw [harg, Real.exp_log haΛ_pos]
  field_simp [ha_ne]

/-- Exact RG derivative of the 1-loop continuum coupling trajectory:
    `dβ₁/da = -8 b₀ / a` for all `Λ > 0`, `a > 0`. -/
theorem su2Beta1Loop_hasDerivAt {Λ a : ℝ} (hΛ : 0 < Λ) (ha : 0 < a) :
    HasDerivAt (su2Beta1Loop Λ) (-8 * su2B0 / a) a := by
  unfold su2Beta1Loop
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hΛ_ne : Λ ≠ 0 := ne_of_gt hΛ
  have haΛ_ne : a * Λ ≠ 0 := mul_ne_zero ha_ne hΛ_ne
  have hinv_ne : (a * Λ)⁻¹ ≠ 0 := inv_ne_zero haΛ_ne
  have hlin : HasDerivAt (fun x : ℝ => x * Λ) Λ a := by
    simpa using (hasDerivAt_id a).mul_const Λ
  have hinv : HasDerivAt (fun x : ℝ => (x * Λ)⁻¹) (-Λ / (a * Λ) ^ 2) a :=
    hlin.inv haΛ_ne
  have hlog : HasDerivAt (fun x : ℝ => Real.log ((x * Λ)⁻¹))
      ((-Λ / (a * Λ) ^ 2) / (a * Λ)⁻¹) a :=
    hinv.log hinv_ne
  have hmul : HasDerivAt (fun x : ℝ => 8 * su2B0 * Real.log (1 / (x * Λ)))
      (8 * su2B0 * ((-Λ / (a * Λ) ^ 2) / (a * Λ)⁻¹)) a := by
    simpa [one_div] using hlog.const_mul (8 * su2B0)
  convert hmul using 1
  field_simp [ha_ne, hΛ_ne]

/-- Strict positivity of `su2G1Loop Λ a = √(4 / β₁(Λ, a))` for `0 < a < Λ⁻¹`. -/
theorem su2G1Loop_pos {Λ a : ℝ} (hΛ : 0 < Λ) (ha : 0 < a) (ha_lt : a < Λ⁻¹) :
    0 < su2G1Loop Λ a := by
  unfold su2G1Loop
  have hβ : 0 < su2Beta1Loop Λ a := su2Beta1Loop_pos hΛ ha ha_lt
  exact Real.sqrt_pos.mpr (by positivity)

/-- Exact 1-loop Callan–Symanzik ODE satisfied by `su2G1Loop Λ`:
    `a * g'(a) = b₀ * g(a)³`, connecting directly to
    `WilsonGaugeCovariantRGBlocking.one_loop_rg_invariant_scale`. -/
theorem su2G1Loop_hasDerivAt {Λ a : ℝ} (hΛ : 0 < Λ) (ha : 0 < a) (ha_lt : a < Λ⁻¹) :
    HasDerivAt (su2G1Loop Λ) (su2B0 * (su2G1Loop Λ a) ^ 3 / a) a := by
  unfold su2G1Loop
  have hβ_pos : 0 < su2Beta1Loop Λ a := su2Beta1Loop_pos hΛ ha ha_lt
  have hβ_ne : su2Beta1Loop Λ a ≠ 0 := ne_of_gt hβ_pos
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hq_pos : 0 < 4 / su2Beta1Loop Λ a := by positivity
  have hq_ne : 4 / su2Beta1Loop Λ a ≠ 0 := ne_of_gt hq_pos
  have hsq_pos : 0 < Real.sqrt (4 / su2Beta1Loop Λ a) := Real.sqrt_pos.mpr hq_pos
  have hsq_ne : Real.sqrt (4 / su2Beta1Loop Λ a) ≠ 0 := ne_of_gt hsq_pos
  have hβd : HasDerivAt (su2Beta1Loop Λ) (-8 * su2B0 / a) a :=
    su2Beta1Loop_hasDerivAt hΛ ha
  have hquot : HasDerivAt (fun x : ℝ => 4 / su2Beta1Loop Λ x)
      (4 * (-(-8 * su2B0 / a) / (su2Beta1Loop Λ a) ^ 2)) a := by
    simpa [div_eq_mul_inv] using (hβd.inv hβ_ne).const_mul (4 : ℝ)
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (4 / su2Beta1Loop Λ x))
      ((4 * (-(-8 * su2B0 / a) / (su2Beta1Loop Λ a) ^ 2)) /
        (2 * Real.sqrt (4 / su2Beta1Loop Λ a))) a :=
    hquot.sqrt hq_ne
  convert hsqrt using 1
  have hsq_id : (Real.sqrt (4 / su2Beta1Loop Λ a)) ^ 2 = 4 / su2Beta1Loop Λ a :=
    Real.sq_sqrt hq_pos.le
  have hcube : (Real.sqrt (4 / su2Beta1Loop Λ a)) ^ 3 =
      (4 / su2Beta1Loop Λ a) * Real.sqrt (4 / su2Beta1Loop Λ a) := by
    calc
      (Real.sqrt (4 / su2Beta1Loop Λ a)) ^ 3
          = (Real.sqrt (4 / su2Beta1Loop Λ a)) ^ 2 * Real.sqrt (4 / su2Beta1Loop Λ a) := by ring
      _ = (4 / su2Beta1Loop Λ a) * Real.sqrt (4 / su2Beta1Loop Λ a) := by rw [hsq_id]
  rw [hcube]
  field_simp [ha_ne, hβ_ne, hsq_ne]
  rw [hsq_id]
  field_simp [hβ_ne]
  ring

/-- Exact consistency with `WilsonGaugeCovariantRGBlocking.Lambda1Loop`:
    along `su2G1Loop Λ`, `Lambda1Loop su2B0 a (su2G1Loop Λ) = Λ` identically for `0 < a < Λ⁻¹`. -/
theorem su2G1Loop_Lambda1Loop_eq {Λ a : ℝ} (hΛ : 0 < Λ) (ha : 0 < a) (ha_lt : a < Λ⁻¹) :
    Lambda1Loop su2B0 a (su2G1Loop Λ) = Λ := by
  unfold Lambda1Loop su2G1Loop
  have hβ_pos : 0 < su2Beta1Loop Λ a := su2Beta1Loop_pos hΛ ha ha_lt
  have hq_nn : 0 ≤ 4 / su2Beta1Loop Λ a := by positivity
  rw [Real.sq_sqrt hq_nn]
  have hb0_ne : su2B0 ≠ 0 := ne_of_gt su2B0_pos
  have hβ_ne : su2Beta1Loop Λ a ≠ 0 := ne_of_gt hβ_pos
  have harg : -(2 * su2B0 * (4 / su2Beta1Loop Λ a))⁻¹ = -su2Beta1Loop Λ a / (8 * su2B0) := by
    field_simp [hb0_ne, hβ_ne]
    ring
  rw [harg, ← div_eq_inv_mul]
  exact su2Beta1Loop_exact_scaling hΛ ha

/-- **Asymptotic Scaling Implies Uniform Positive Continuum Mass Gap:**
    If a lattice mass function `m_lat : ℝ → ℝ` obeys 1-loop 4D `SU(2)` asymptotic
    scaling `c₁ * exp(-β / (8 b₀)) ≤ m_lat β` (`c₁ > 0`) for all `β ≥ β₀`, then
    along the explicit trajectory `su2Beta1Loop Λ a` (`Λ > 0`), for every
    `0 < a ≤ Λ⁻¹ * exp(-β₀ / (8 b₀))`,
    `c₁ * Λ * a ≤ m_lat (su2Beta1Loop Λ a)`.
    This discharges `m_k ≥ M_phys * a_k` with physical mass `M_phys = c₁ * Λ > 0`. -/
theorem su2_asymptotic_scaling_implies_positive_continuum_gap
    {m_lat : ℝ → ℝ} {c₁ β₀ Λ : ℝ}
    (hc₁ : 0 < c₁) (hΛ : 0 < Λ)
    (hscale : ∀ β : ℝ, β₀ ≤ β → c₁ * Real.exp (-β / (8 * su2B0)) ≤ m_lat β) :
    ∃ a₀ > 0, ∀ a : ℝ, 0 < a → a ≤ a₀ → c₁ * Λ * a ≤ m_lat (su2Beta1Loop Λ a) := by
  refine ⟨Λ⁻¹ * Real.exp (-β₀ / (8 * su2B0)), by positivity, ?_⟩
  intro a ha ha_le
  have hb0 : 0 < su2B0 := su2B0_pos
  have haΛ_pos : 0 < a * Λ := mul_pos ha hΛ
  have haΛ_le : a * Λ ≤ Real.exp (-β₀ / (8 * su2B0)) := by
    have h := mul_le_mul_of_nonneg_right ha_le hΛ.le
    calc
      a * Λ ≤ Λ⁻¹ * Real.exp (-β₀ / (8 * su2B0)) * Λ := h
      _ = (Λ⁻¹ * Λ) * Real.exp (-β₀ / (8 * su2B0)) := by ring
      _ = Real.exp (-β₀ / (8 * su2B0)) := by rw [inv_mul_cancel₀ (ne_of_gt hΛ), one_mul]
  have hinv_ge : Real.exp (β₀ / (8 * su2B0)) ≤ 1 / (a * Λ) := by
    rw [le_div_iff₀ haΛ_pos]
    calc
      Real.exp (β₀ / (8 * su2B0)) * (a * Λ)
          ≤ Real.exp (β₀ / (8 * su2B0)) * Real.exp (-β₀ / (8 * su2B0)) :=
            mul_le_mul_of_nonneg_left haΛ_le (Real.exp_pos _).le
      _ = Real.exp (β₀ / (8 * su2B0) + -β₀ / (8 * su2B0)) := (Real.exp_add _ _).symm
      _ = 1 := by
            have hz : β₀ / (8 * su2B0) + -β₀ / (8 * su2B0) = 0 := by ring
            rw [hz, Real.exp_zero]
  have hlog_ge : β₀ / (8 * su2B0) ≤ Real.log (1 / (a * Λ)) := by
    have h := Real.log_le_log (Real.exp_pos _) hinv_ge
    rwa [Real.log_exp] at h
  have hβ_ge : β₀ ≤ su2Beta1Loop Λ a := by
    unfold su2Beta1Loop
    have h8 : 0 < 8 * su2B0 := by positivity
    have h := mul_le_mul_of_nonneg_left hlog_ge h8.le
    have hsimp : 8 * su2B0 * (β₀ / (8 * su2B0)) = β₀ := by field_simp [ne_of_gt h8]
    linarith
  have hm := hscale (su2Beta1Loop Λ a) hβ_ge
  have hexp_eq : Real.exp (-su2Beta1Loop Λ a / (8 * su2B0)) = Λ * a := by
    have hsc := su2Beta1Loop_exact_scaling hΛ ha
    exact (div_eq_iff (ne_of_gt ha)).mp hsc
  rw [hexp_eq] at hm
  have hc_pos := hc₁
  linarith

/-- The 2-loop 4D `SU(2)` trajectory strictly exceeds the 1-loop trajectory
    whenever `a * Λ < exp(-(2 b₀)⁻¹)`. -/
theorem su2Beta2Loop_gt_1Loop {Λ a : ℝ} (hΛ : 0 < Λ) (ha : 0 < a)
    (hsmall : a * Λ < Real.exp (-(2 * su2B0)⁻¹)) :
    su2Beta1Loop Λ a < su2Beta2Loop Λ a := by
  unfold su2Beta1Loop su2Beta2Loop
  have hb0 : 0 < su2B0 := su2B0_pos
  have hb1 : 0 < su2B1 := su2B1_pos
  have haΛ_pos : 0 < a * Λ := mul_pos ha hΛ
  have hinv_gt : Real.exp ((2 * su2B0)⁻¹) < 1 / (a * Λ) := by
    rw [lt_div_iff₀ haΛ_pos]
    calc
      Real.exp ((2 * su2B0)⁻¹) * (a * Λ)
          < Real.exp ((2 * su2B0)⁻¹) * Real.exp (-(2 * su2B0)⁻¹) :=
            mul_lt_mul_of_pos_left hsmall (Real.exp_pos _)
      _ = Real.exp ((2 * su2B0)⁻¹ + -(2 * su2B0)⁻¹) := (Real.exp_add _ _).symm
      _ = 1 := by rw [add_neg_cancel, Real.exp_zero]
  have hlog_gt : (2 * su2B0)⁻¹ < Real.log (1 / (a * Λ)) := by
    have h := Real.log_lt_log (Real.exp_pos _) hinv_gt
    rwa [Real.log_exp] at h
  have h2b0_gt : 1 < 2 * su2B0 * Real.log (1 / (a * Λ)) := by
    have h := mul_lt_mul_of_pos_left hlog_gt (by positivity : 0 < 2 * su2B0)
    rwa [mul_inv_cancel₀ (by positivity : 2 * su2B0 ≠ 0)] at h
  have hlog2_pos : 0 < Real.log (2 * su2B0 * Real.log (1 / (a * Λ))) :=
    Real.log_pos h2b0_gt
  have hcorr_pos : 0 < (4 * su2B1 / su2B0) * Real.log (2 * su2B0 * Real.log (1 / (a * Λ))) := by
    positivity
  linarith

/-- UV asymptotic freedom of the 2-loop trajectory:
    `su2Beta2Loop Λ a → +∞` as `a → 0⁺`. -/
theorem su2Beta2Loop_tendsto_atTop {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (su2Beta2Loop Λ) (𝓝[>] 0) atTop := by
  have h1 := su2Beta1Loop_tendsto_atTop hΛ
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ h1
  have hmul : Tendsto (fun a : ℝ => a * Λ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun a : ℝ => a * Λ) (𝓝 0) (𝓝 (0 * Λ)) :=
      (continuous_id.mul continuous_const).tendsto 0
    simpa [zero_mul] using hc.mono_left nhdsWithin_le_nhds
  have hsmall_ev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a * Λ < Real.exp (-(2 * su2B0)⁻¹) :=
    hmul.eventually (gt_mem_nhds (Real.exp_pos _))
  filter_upwards [self_mem_nhdsWithin, hsmall_ev] with a ha hsmall
  exact (su2Beta2Loop_gt_1Loop hΛ ha hsmall).le

-- ============================================================================
-- Section 2: Unconditional Positivity, Explicit Lower Bound & Haar Non-Gaussianity
-- ============================================================================

/-- Continuous `S³` (`SU(2)`) Wilson half-trace variance at any coupling `β : ℝ`:
    `Var_β(x) = E_β[x²] - (E_β[x])² = s3Moment β 2 / s3Moment β 0 - (u1 β)²`. -/
noncomputable def s3HalfTrVar (β : ℝ) : ℝ :=
  s3Moment β 2 / s3Moment β 0 - (u1 β) ^ 2

/-- **Theorem 1 (`s3HalfTrVar_eq_integral_sq`):**
    Exact centered-square integral representation of the continuous `S³` Wilson
    half-trace variance for every `β : ℝ`:
    `s3HalfTrVar β = (∫ x in (-1)..1, (x - u1 β)² * s3Weight β x) / s3Moment β 0`. -/
theorem s3HalfTrVar_eq_integral_sq (β : ℝ) :
    s3HalfTrVar β =
      (∫ x in (-1 : ℝ)..1, (x - u1 β) ^ 2 * s3Weight β x) / s3Moment β 0 := by
  have hm0 : 0 < s3Moment β 0 := s3Moment_zero_pos β
  have hm0_ne : s3Moment β 0 ≠ 0 := ne_of_gt hm0
  have hpt :
      (fun x : ℝ => (x - u1 β) ^ 2 * s3Weight β x) =
        fun x : ℝ =>
          (x ^ 2 * s3Weight β x - (2 * u1 β) * (x ^ 1 * s3Weight β x)) +
            (u1 β) ^ 2 * (x ^ 0 * s3Weight β x) := by
    funext x
    ring
  have i2 : IntervalIntegrable (fun x : ℝ => x ^ 2 * s3Weight β x) volume (-1) 1 :=
    s3Moment_integrable β 2 (-1) 1
  have i1 : IntervalIntegrable (fun x : ℝ => (2 * u1 β) * (x ^ 1 * s3Weight β x)) volume (-1) 1 :=
    (s3Moment_integrable β 1 (-1) 1).const_mul (2 * u1 β)
  have i0 : IntervalIntegrable (fun x : ℝ => (u1 β) ^ 2 * (x ^ 0 * s3Weight β x)) volume (-1) 1 :=
    (s3Moment_integrable β 0 (-1) 1).const_mul ((u1 β) ^ 2)
  rw [hpt,
      intervalIntegral.integral_add (i2.sub i1) i0,
      intervalIntegral.integral_sub i2 i1,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  change s3HalfTrVar β =
    (s3Moment β 2 - 2 * u1 β * s3Moment β 1 + (u1 β) ^ 2 * s3Moment β 0) / s3Moment β 0
  unfold s3HalfTrVar u1
  field_simp [hm0_ne]
  ring

/-- **Theorem 2 (`s3HalfTrVar_pos_all_beta` — Unconditional All-Coupling Non-Degeneracy):**
    For **every** coupling `β : ℝ` (positive, zero, or negative), the continuous
    `S³` (`SU(2)`) Wilson half-trace variance is strictly positive: `0 < s3HalfTrVar β`. -/
theorem s3HalfTrVar_pos_all_beta (β : ℝ) : 0 < s3HalfTrVar β := by
  rw [s3HalfTrVar_eq_integral_sq]
  refine div_pos ?_ (s3Moment_zero_pos β)
  have hcont : Continuous (fun x : ℝ => (x - u1 β) ^ 2 * s3Weight β x) :=
    ((continuous_id.sub continuous_const).pow 2).mul (s3Weight_continuous β)
  refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
    hcont.continuousOn (fun x _ => mul_nonneg (sq_nonneg _) (s3Weight_nonneg β x)) ?_
  by_cases hle : u1 β ≤ 0
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hsq : 0 < ((1 / 2 : ℝ) - u1 β) ^ 2 := by nlinarith
    exact mul_pos hsq (s3Weight_pos β (1 / 2) ⟨by norm_num, by norm_num⟩)
  · have hpos : 0 < u1 β := lt_of_not_ge hle
    refine ⟨-1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hsq : 0 < ((-1 / 2 : ℝ) - u1 β) ^ 2 := by nlinarith
    exact mul_pos hsq (s3Weight_pos β (-1 / 2) ⟨by norm_num, by norm_num⟩)

/-- **Theorem 3 (`s3HalfTrVar_explicit_lower_bound`):**
    For every `β ≥ 0`, the continuous `S³` (`SU(2)`) Wilson half-trace variance
    satisfies the explicit quantitative lower bound
    `1 / 4 - β ^ 2 / 16 ≤ s3HalfTrVar β`. -/
theorem s3HalfTrVar_explicit_lower_bound {β : ℝ} (hβ : 0 ≤ β) :
    1 / 4 - β ^ 2 / 16 ≤ s3HalfTrVar β := by
  unfold s3HalfTrVar
  have hm0 : 0 < s3Moment β 0 := s3Moment_zero_pos β
  have hm2 : (1 / 4 : ℝ) ≤ s3Moment β 2 / s3Moment β 0 :=
    (le_div_iff₀ hm0).mpr (by linarith [s3Moment_two_ge_quarter_zero hβ])
  have hu1_nn : 0 ≤ u1 β := u1_nonneg hβ
  have hu1_ub : u1 β ≤ β / 4 := u1_le_beta_div_four hβ
  have hu1_sq : (u1 β) ^ 2 ≤ β ^ 2 / 16 := by
    have h : (u1 β) ^ 2 ≤ (β / 4) ^ 2 :=
      pow_le_pow_left₀ hu1_nn hu1_ub 2
    linarith [h]
  linarith

/-- Exact continuous Haar first moment vanishes: `s3Moment 0 1 = 0`. -/
theorem s3Moment_zero_one : s3Moment 0 1 = 0 := by
  have hsd := s3Moment_sd_base 0
  linarith

/-- Exact continuous Haar fundamental character ratio vanishes: `u1 0 = 0`. -/
theorem u1_zero : u1 0 = 0 := by
  unfold u1
  rw [s3Moment_zero_one, zero_div]

/-- Exact continuous Haar second moment identity via `s3Moment_sd_succ`:
    `s3Moment 0 2 = (1 / 4) * s3Moment 0 0`. -/
theorem s3Moment_zero_two : s3Moment 0 2 = (1 / 4 : ℝ) * s3Moment 0 0 := by
  have hsd := s3Moment_sd_succ 0 0
  norm_num at hsd
  linarith

/-- Exact continuous Haar fourth moment identity via `s3Moment_sd_succ`:
    `s3Moment 0 4 = (1 / 8) * s3Moment 0 0`. -/
theorem s3Moment_zero_four : s3Moment 0 4 = (1 / 8 : ℝ) * s3Moment 0 0 := by
  have hsd := s3Moment_sd_succ 0 2
  norm_num at hsd
  linarith [s3Moment_zero_two]

/-- Exact zero-coupling (`SU(2)` Haar) half-trace variance: `s3HalfTrVar 0 = 1 / 4`. -/
theorem s3HalfTrVar_zero : s3HalfTrVar 0 = 1 / 4 := by
  unfold s3HalfTrVar
  have hm0_ne : s3Moment 0 0 ≠ 0 := ne_of_gt (s3Moment_zero_pos 0)
  rw [s3Moment_zero_two, u1_zero]
  field_simp [hm0_ne]
  ring

/-- Concrete strong-coupling numerical witness at `β = 1`: `3 / 16 ≤ s3HalfTrVar 1`. -/
theorem s3HalfTrVar_one_ge : (3 / 16 : ℝ) ≤ s3HalfTrVar 1 := by
  have h := s3HalfTrVar_explicit_lower_bound (β := (1 : ℝ)) (by norm_num)
  linarith

/-- Explicit positive lower bound for all `0 ≤ β < 2`:
    `0 < 1 / 4 - β ^ 2 / 16 ≤ s3HalfTrVar β`. -/
theorem s3HalfTrVar_explicit_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β < 2) :
    0 < 1 / 4 - β ^ 2 / 16 ∧ 1 / 4 - β ^ 2 / 16 ≤ s3HalfTrVar β :=
  ⟨by nlinarith, s3HalfTrVar_explicit_lower_bound hβ0⟩

/-- Exact normalization of the zero-coupling `S³` integral via `su2HaarOnSU2`:
    `s3Moment 0 0 = Real.pi / 2`. -/
theorem s3Moment_zero_zero : s3Moment 0 0 = Real.pi / 2 := by
  have h1 := su2HaarOnSU2_integral_halfTr_eq_semicircle (f := fun _ : ℝ => (1 : ℝ)) continuous_const
  have hlhs : ∫ _ : SU2, (1 : ℝ) ∂su2HaarOnSU2 = 1 := by simp
  have hrhs : (∫ x in (-1 : ℝ)..1, (1 : ℝ) * Real.sqrt (1 - x ^ 2)) = s3Moment 0 0 := by
    unfold s3Moment s3Weight
    simp
  rw [hlhs, hrhs] at h1
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi_ne] at h1 ⊢
  linarith

/-- Exact bridge from `su2HaarOnSU2` polynomial moments to `s3Moment 0 k / s3Moment 0 0`:
    `∫ u, (SU2.halfTr u)^k ∂su2HaarOnSU2 = s3Moment 0 k / s3Moment 0 0`. -/
theorem su2HaarOnSU2_integral_halfTr_pow (k : ℕ) :
    ∫ u, (SU2.halfTr u) ^ k ∂su2HaarOnSU2 = s3Moment 0 k / s3Moment 0 0 := by
  have h := su2HaarOnSU2_integral_halfTr_eq_semicircle (f := fun x : ℝ => x ^ k) (continuous_pow k)
  have hrhs : (∫ x in (-1 : ℝ)..1, x ^ k * Real.sqrt (1 - x ^ 2)) = s3Moment 0 k := by
    unfold s3Moment s3Weight
    simp
  rw [hrhs] at h
  rw [h, s3Moment_zero_zero]
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi_ne]

/-- **Theorem 4 (`su2Haar_exact_fourth_cumulant` — Unconditional Continuous Haar Non-Gaussianity):**
    Directly on the continuous normalized Haar measure `su2HaarOnSU2` over `SU(2)`:
    - `E[x] = 0`, `E[x²] = 1/4`, `E[x⁴] = 1/8`, and
    - the exact fourth cumulant is `κ₄(0) = E[x⁴] - 3 (E[x²])² = -1/16 ≠ 0`,
    certifying unconditional non-Gaussianity of the continuous `SU(2)` Haar measure. -/
theorem su2Haar_exact_fourth_cumulant :
    (∫ u, SU2.halfTr u ∂su2HaarOnSU2) = 0 ∧
    (∫ u, (SU2.halfTr u) ^ 2 ∂su2HaarOnSU2) = 1 / 4 ∧
    (∫ u, (SU2.halfTr u) ^ 4 ∂su2HaarOnSU2) = 1 / 8 ∧
    (∫ u, (SU2.halfTr u) ^ 4 ∂su2HaarOnSU2) -
      3 * (∫ u, (SU2.halfTr u) ^ 2 ∂su2HaarOnSU2) ^ 2 = -(1 / 16 : ℝ) ∧
    (∫ u, (SU2.halfTr u) ^ 4 ∂su2HaarOnSU2) -
      3 * (∫ u, (SU2.halfTr u) ^ 2 ∂su2HaarOnSU2) ^ 2 ≠ 0 := by
  have hm0_ne : s3Moment 0 0 ≠ 0 := ne_of_gt (s3Moment_zero_pos 0)
  have h1 : (∫ u, SU2.halfTr u ∂su2HaarOnSU2) = 0 := by
    have hp := su2HaarOnSU2_integral_halfTr_pow 1
    simp only [pow_one] at hp
    rw [hp, s3Moment_zero_one, zero_div]
  have h2 : (∫ u, (SU2.halfTr u) ^ 2 ∂su2HaarOnSU2) = 1 / 4 := by
    rw [su2HaarOnSU2_integral_halfTr_pow 2, s3Moment_zero_two]
    field_simp [hm0_ne]
  have h4 : (∫ u, (SU2.halfTr u) ^ 4 ∂su2HaarOnSU2) = 1 / 8 := by
    rw [su2HaarOnSU2_integral_halfTr_pow 4, s3Moment_zero_four]
    field_simp [hm0_ne]
  refine ⟨h1, h2, h4, ?_, ?_⟩
  · rw [h2, h4]; norm_num
  · rw [h2, h4]; norm_num

end MathIR.YM.SU2ContinuumTrajectoryAndLowerBound

-- ============================================================================
-- Axiom Audit for All Headline Theorems
-- ============================================================================

#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.su2B0_eq
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.su2B0_pos
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.su2B1_eq
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.su2B1_pos
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.su2Beta1Loop_pos
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.su2Beta1Loop_tendsto_atTop
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.su2Beta1Loop_exact_scaling
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.su2Beta1Loop_hasDerivAt
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.su2G1Loop_hasDerivAt
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.su2G1Loop_Lambda1Loop_eq
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.su2_asymptotic_scaling_implies_positive_continuum_gap
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.su2Beta2Loop_gt_1Loop
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.su2Beta2Loop_tendsto_atTop
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.s3HalfTrVar_eq_integral_sq
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.s3HalfTrVar_pos_all_beta
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.s3HalfTrVar_explicit_lower_bound
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.s3HalfTrVar_zero
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.s3HalfTrVar_one_ge
#print axioms MathIR.YM.SU2ContinuumTrajectoryAndLowerBound.su2Haar_exact_fourth_cumulant
