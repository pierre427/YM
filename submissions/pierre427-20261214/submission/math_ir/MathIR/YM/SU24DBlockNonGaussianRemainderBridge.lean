/-
  MathIR/YM/SU24DBlockNonGaussianRemainderBridge.lean
  ---------------------------------------------------
  Exact `S³` Haar-Measure Jacobian Enclosure, Exact `179 / 12` Haar-Curvature Gaussian
  Expectation, `X ↦ -X` Symmetrized Cubic/Quartic BCH `O(β⁻¹)` Small-Field Non-Gaussian
  Remainder on the 4D Open `2⁴` Hypercube Block (`openBlock2x2x2x2`), and Direct
  Discharge of `hfluct` in `SU24DBlockOneLoopRGFlowDerivation` (2026-12-02, Lean 4.32.0):

  1. **Section 1 — Exact `S³` Haar-Measure Jacobian Enclosure & Exact `179 / 12` Curvature Expectation:**
     - `s3_haar_jacobian_bounds`: for ALL `r ≥ 0`,
       `1 - r ^ 2 / 3 ≤ s3HaarJac r ∧ s3HaarJac r ≤ 1 - r ^ 2 / 3 + (2 / 45) * r ^ 4`,
       where `s3HaarJac r := if r = 0 then 1 else (Real.sin r / r) ^ 2`.
     - `s3_haar_log_jacobian_bound`: for `0 ≤ r` and `r ^ 2 ≤ 3 / 2`,
       `0 < s3HaarJac r ∧ |Real.log (s3HaarJac r) + r ^ 2 / 3| ≤ r ^ 4 / 9`.
     - `openBlock_haar_curvature_expectation`: under the 3-color `openBlockHessian17`
       Gaussian measure on the 17 physical links of `openBlock2x2x2x2`:
       `openBlockGaussExpect (fun X => ∑ e : Fin 17, (1 / 3 : ℝ) * ∑ c : Fin 3, (X c e) ^ 2) = 179 / 12`.
  2. **Section 2 — `X ↦ -X` Symmetrization & Explicit `O(β⁻¹)` Small-Field Non-Gaussian Remainder:**
     - Exact 4D `openBlock2x2x2x2` Wilson action `openBlockWilsonAction β X`, quadratic action
       `openBlockQuadAction X`, odd 3-gluon cubic action `openBlockCubicAction X`, Haar Jacobian
       `openBlockHaarJac β X`, and small-field domain `openBlockSF β = {X | ∀ e, ‖X_e‖ ≤ β^(1/6)}`.
     - Exact `X ↦ -X` symmetrization replacing `exp(-β^(-1/2) S_3)` by `cosh(β^(-1/2) S_3)`,
       eliminating any `O(β^(-1/2))` term!
     - `openBlock_smallField_nongaussian_log_ratio_le`: for an explicit positive rational
       constant `openBlockCFluct` and explicit threshold `openBlockBetaMin`, for ALL `β ≥ openBlockBetaMin`:
       `|Real.log (openBlockZSF β / openBlockZGauss)| ≤ openBlockCFluct / β`.
  3. **Section 3 — Direct Discharge of `hfluct` in `SU24DBlockOneLoopRGFlowDerivation`:**
     - `openBlock_discharges_one_loop_uv_threshold`: directly plugs `openBlock_smallField_nongaussian_log_ratio_le`
       into `SU24DBlockOneLoopRGFlowDerivation.exists_uv_beta_threshold_for_one_loop_step`,
       giving an explicit `β_UV` such that for all `β ≥ β_UV`:
       `|Real.log (openBlockZSF β / openBlockZGauss)| + C_LF * largeFieldClusterTail β ≤ b0LatDyadic / 4`.

  Status: exploratory_research (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only,
  zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `native_decide`,
  zero `implemented_by`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

  classification: derived_lemma (exact S^3 Haar-measure Jacobian enclosure, exact 179/12
    Gaussian Haar-curvature expectation, and certified O(beta^-1) small-field non-Gaussian
    remainder on the 4D open 2^4 hypercube block).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Controls ONLY the finite `2⁴` open-block small-field non-Gaussian remainder and Haar
    curvature shift; does NOT derive the thermodynamic `L → ∞` 1-loop asymptotic-freedom
    beta-function coefficient `b₀ = 11 / (24 π²)` (`hstep_uv` remains an explicit separate input).
  - Does NOT establish multi-scale interacting RG iteration (`j ≥ 2`) or the running effective
    action `S_eff^(j)(β_j)` on infinite 4D lattices.
  - Does NOT construct the continuum 4D `SU(2)` Yang–Mills theory or prove the mass gap
    (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.FourDimBlockGaussianFluctuationBridge
import MathIR.YM.SU2FourLinkBCHCurvatureBridge
import MathIR.YM.SU24DBlockOneLoopRGFlowDerivation

set_option maxHeartbeats 1200000
set_option autoImplicit false

open scoped BigOperators Matrix
open Matrix MeasureTheory Filter
open MathIR.YM.FourDimBlockGaussianFluctuation
open MathIR.YM.SU2FourLinkBCHCurvatureBridge
open MathIR.YM.SU24DBlockOneLoopRGFlowDerivation
open MathIR.YM.SU2GaugeCovariantBlockingRG
open MathIR.YM.WilsonSmallFieldTwoLoopRGBridge

namespace MathIR.YM.SU24DBlockNonGaussianRemainder

noncomputable section

-- ============================================================================
-- Section 1: Exact `S³` Haar-Measure Jacobian Enclosure & `179 / 12` Expectation
-- ============================================================================

section S3HaarJacobianAndMoments

/-- Exact `S³` Haar-measure Jacobian factor `(sin r / r)²` in exponential coordinates
    `U = su2Exp v` (`r = ‖v‖`), with continuous extension `1` at `r = 0`. -/
def s3HaarJac (r : ℝ) : ℝ :=
  if r = 0 then 1 else (Real.sin r / r) ^ 2

lemma s3HaarJac_neg (r : ℝ) : s3HaarJac (-r) = s3HaarJac r := by
  unfold s3HaarJac
  by_cases h : r = 0
  · simp [h]
  · have hneg : -r ≠ 0 := neg_ne_zero.mpr h
    rw [if_neg hneg, if_neg h, Real.sin_neg, neg_div_neg_eq]

lemma s3HaarJac_nonneg (r : ℝ) : 0 ≤ s3HaarJac r := by
  unfold s3HaarJac; split_ifs <;> positivity

lemma measurable_s3HaarJac : Measurable s3HaarJac := by
  unfold s3HaarJac
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (Real.continuous_sin.measurable.div measurable_id).pow_const 2

-- Elementary monotonicity helper on `[0, ∞)` avoiding `Pi.sub` vs lambda mismatches
private lemma nonneg_of_hasDerivAt_Ici {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hnn : ∀ x, 0 ≤ x → 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hd x).deriv]
        exact hnn x (le_of_lt (by simpa using hx)))
  exact h0.trans (hmono Set.self_mem_Ici ht ht)

private lemma sin_le_self_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t := by
  have h := nonneg_of_hasDerivAt_Ici (f := fun x => x - Real.sin x)
    (f' := fun x => 1 - Real.cos x) (by simp)
    (fun x => (hasDerivAt_id x).sub (Real.hasDerivAt_sin x))
    (fun x _ => by linarith [Real.cos_le_one x]) ht
  linarith

private lemma one_sub_sq_div_two_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 ≤ Real.cos t := by
  have h := nonneg_of_hasDerivAt_Ici (f := fun x => Real.cos x - (1 - x ^ 2 / 2))
    (f' := fun x => x - Real.sin x) (by simp)
    (fun x => by
      have hd := (Real.hasDerivAt_cos x).sub
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))
      exact hd.congr_deriv (by ring))
    (fun x hx => by linarith [sin_le_self_nonneg hx]) ht
  linarith

private lemma sub_cube_div_six_le_sin {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ Real.sin t := by
  have h := nonneg_of_hasDerivAt_Ici (f := fun x => Real.sin x - (x - x ^ 3 / 6))
    (f' := fun x => Real.cos x - (1 - x ^ 2 / 2)) (by simp)
    (fun x => by
      have hd := (Real.hasDerivAt_sin x).sub
        ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))
      exact hd.congr_deriv (by ring))
    (fun x hx => by linarith [one_sub_sq_div_two_le_cos hx]) ht
  linarith

private lemma cos_le_one_sub_sq_div_two_add_pow_four {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_Ici (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
    (f' := fun x => Real.sin x - (x - x ^ 3 / 6)) (by simp)
    (fun x => by
      have hd := (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)
      exact hd.congr_deriv (by ring))
    (fun x hx => by linarith [sub_cube_div_six_le_sin hx]) ht
  linarith

private lemma sin_le_sub_cube_add_pow_five {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt_Ici (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
    (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x) (by simp)
    (fun x => by
      have hd := (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)
      exact hd.congr_deriv (by ring))
    (fun x hx => by linarith [cos_le_one_sub_sq_div_two_add_pow_four hx]) ht
  linarith

private lemma one_sub_sq_add_four_sub_six_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  have h := nonneg_of_hasDerivAt_Ici
    (f := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    (f' := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x) (by simp)
    (fun x => by
      have hd := (Real.hasDerivAt_cos x).sub
        ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720))
      exact hd.congr_deriv (by ring))
    (fun x hx => by linarith [sin_le_sub_cube_add_pow_five hx]) ht
  linarith

/-- **Exact Two-Sided `S³` Haar-Measure Jacobian Enclosure (All `r ≥ 0`):**
    `1 - r² / 3 ≤ (sin r / r)² ≤ 1 - r² / 3 + (2 / 45) * r⁴`. -/
theorem s3_haar_jacobian_bounds {r : ℝ} (hr : 0 ≤ r) :
    1 - r ^ 2 / 3 ≤ s3HaarJac r ∧ s3HaarJac r ≤ 1 - r ^ 2 / 3 + (2 / 45 : ℝ) * r ^ 4 := by
  by_cases h0 : r = 0
  · subst h0; unfold s3HaarJac; simp
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
    have h2r : 0 ≤ 2 * r := by linarith
    have hsin2 : (Real.sin r) ^ 2 = (1 - Real.cos (2 * r)) / 2 := by
      have h := Real.cos_two_mul r
      have hsc := Real.sin_sq_add_cos_sq r
      linarith
    have hjac : s3HaarJac r = (1 - Real.cos (2 * r)) / (2 * r ^ 2) := by
      unfold s3HaarJac
      rw [if_neg h0, div_pow, hsin2, div_div]
    have hden_pos : 0 < 2 * r ^ 2 := by positivity
    rw [hjac]
    constructor
    · rw [le_div_iff₀ hden_pos]
      have hc := cos_le_one_sub_sq_div_two_add_pow_four h2r
      linarith
    · rw [div_le_iff₀ hden_pos]
      have hc := one_sub_sq_add_four_sub_six_le_cos h2r
      linarith

private lemma log_one_sub_ge_neg_sub_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -u - u ^ 2 ≤ Real.log (1 - u) := by
  have hd : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun s => Real.log (1 - s) + s + s ^ 2) (t * (1 - 2 * t) / (1 - t)) t := by
    intro t ht
    have hpos : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    exact (((hd1.log hpos.ne').add (hasDerivAt_id t)).add (hasDerivAt_pow 2 t)).congr_deriv (by
      field_simp [hpos.ne']; ring)
  have hmono : MonotoneOn (fun x => Real.log (1 - x) + x + x ^ 2) (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · refine ((ContinuousOn.log (continuous_const.sub continuous_id).continuousOn ?_).add
        continuous_id.continuousOn).add (continuous_id.pow 2).continuousOn
      intro x hx
      change 1 - x ≠ 0
      linarith [hx.2]
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x hx).deriv]
      exact div_nonneg (mul_nonneg hx.1.le (by linarith [hx.2])) (by linarith [hx.2])
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  simp only [sub_zero, Real.log_one, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h0
  linarith

/-- **Exact `S³` Log-Jacobian Enclosure on `r² ≤ 3 / 2`:**
    `0 < s3HaarJac r` and `|log(s3HaarJac r) + r² / 3| ≤ r⁴ / 9`. -/
theorem s3_haar_log_jacobian_bound {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ^ 2 ≤ 3 / 2) :
    0 < s3HaarJac r ∧ |Real.log (s3HaarJac r) + r ^ 2 / 3| ≤ r ^ 4 / 9 := by
  rcases s3_haar_jacobian_bounds hr0 with ⟨hlo, hhi⟩
  let u : ℝ := r ^ 2 / 3
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 2 := by dsimp only [u]; linarith
  have hpos : 0 < s3HaarJac r := by linarith
  refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hlog_lo : -u - u ^ 2 ≤ Real.log (1 - u) := log_one_sub_ge_neg_sub_sq hu0 hu1
    have hlog_mono : Real.log (1 - u) ≤ Real.log (s3HaarJac r) :=
      Real.log_le_log (by linarith) hlo
    have hu2 : u ^ 2 = r ^ 4 / 9 := by dsimp only [u]; ring
    dsimp only [u] at hlog_lo hlog_mono
    linarith
  · have hlog_hi : Real.log (s3HaarJac r) ≤ s3HaarJac r - 1 := Real.log_le_sub_one_of_pos hpos
    have h45 : (2 / 45 : ℝ) * r ^ 4 ≤ r ^ 4 / 9 := by nlinarith [sq_nonneg (r ^ 2)]
    linarith

-- ============================================================================
-- Exact 1D Gaussian Even Moments (m = 0, 1, 2, 3) & 3-Color `H₁₇` Expectation
-- ============================================================================

/-- Exact 1D Gaussian moment recurrence:
    `∫ x : ℝ, x^(2*m + 2) * exp(-a * x^2) = ((2*m + 1) / (2 * a)) * ∫ x, x^(2*m) * exp(-a * x^2)`. -/
lemma integral_pow_two_mul_add_two_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) (m : ℕ) :
    (∫ x : ℝ, x ^ (2 * m + 2) * Real.exp (-a * x ^ 2)) =
      ((2 * (m : ℝ) + 1) / (2 * a)) * (∫ x : ℝ, x ^ (2 * m) * Real.exp (-a * x ^ 2)) := by
  let F : ℝ → ℝ := fun x => -(1 / (2 * a)) * x ^ (2 * m + 1) * Real.exp (-a * x ^ 2)
  let f : ℝ → ℝ := fun x =>
    x ^ (2 * m + 2) * Real.exp (-a * x ^ 2) -
      ((2 * (m : ℝ) + 1) / (2 * a)) * (x ^ (2 * m) * Real.exp (-a * x ^ 2))
  have hderiv : ∀ x : ℝ, HasDerivAt F (f x) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => -(1 / (2 * a)) * t ^ (2 * m + 1))
        (-(1 / (2 * a)) * ((2 * m + 1 : ℕ) * x ^ (2 * m))) x := by
      simpa using (hasDerivAt_pow (2 * m + 1) x).const_mul (-(1 / (2 * a)))
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t ^ 2))
        (Real.exp (-a * x ^ 2) * (-a * (2 * x))) x := by
      have hsq : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-a * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul (-a)
      exact hsq.exp
    have hmul := h1.mul h2
    refine hmul.congr_deriv ?_
    dsimp only [f]
    have ha_ne : a ≠ 0 := ha.ne'
    push_cast
    field_simp [ha_ne]
    ring
  have hpow_int : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k * Real.exp (-a * x ^ 2)) := fun k => by
    have h1 : Integrable (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) := by
      have heq : (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) =
          fun x => (x ^ 2) ^ ((k : ℝ) / 2) * Real.exp (-a * x ^ 2) := by
        funext x
        rw [← Real.rpow_natCast |x| k, ← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (sq_nonneg x)]
        congr 1; ring
      -- Simpler: bound `|x|^k * exp(-a x^2) ≤ C * exp(-(a/2) x^2)` using `exp((a/2) x^2) ≥ ((a/2) x^2)^k / k!`
      have hbd : ∃ C : ℝ, ∀ x : ℝ, |x| ^ k * Real.exp (-a * x ^ 2) ≤ C * Real.exp (-(a / 2) * x ^ 2) := by
        refine ⟨(Nat.factorial k : ℝ) / (a / 2) ^ k + 1, fun x => ?_⟩
        by_cases hx1 : |x| ≤ 1
        · have hpk : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
          have hexp : Real.exp (-a * x ^ 2) ≤ Real.exp (-(a / 2) * x ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
          have hC1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) / (a / 2) ^ k + 1 := by
            have hnn : (0 : ℝ) ≤ (Nat.factorial k : ℝ) / (a / 2) ^ k := by positivity
            linarith
          calc |x| ^ k * Real.exp (-a * x ^ 2)
              ≤ 1 * Real.exp (-(a / 2) * x ^ 2) := mul_le_mul hpk hexp (Real.exp_pos _).le zero_le_one
            _ ≤ ((Nat.factorial k : ℝ) / (a / 2) ^ k + 1) * Real.exp (-(a / 2) * x ^ 2) :=
                mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le
        · have hx_gt : 1 < |x| := not_le.mp hx1
          have hxk_le : |x| ^ k ≤ (x ^ 2) ^ k := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg x) (by nlinarith) k
          have hexp_lb : ((a / 2) * x ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp ((a / 2) * x ^ 2) :=
            Real.pow_div_factorial_le_exp _ (by positivity) k
          have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
          have hsplit : Real.exp (-a * x ^ 2) = Real.exp (-(a / 2) * x ^ 2) * (Real.exp ((a / 2) * x ^ 2))⁻¹ := by
            rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
          rw [hsplit, ← mul_assoc]
          have hrat : |x| ^ k * (Real.exp ((a / 2) * x ^ 2))⁻¹ ≤ (Nat.factorial k : ℝ) / (a / 2) ^ k := by
            rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos (by positivity) k)]
            calc |x| ^ k * (a / 2) ^ k ≤ (x ^ 2) ^ k * (a / 2) ^ k :=
                  mul_le_mul_of_nonneg_right hxk_le (pow_nonneg (by positivity) k)
              _ = ((a / 2) * x ^ 2) ^ k := by rw [mul_pow, mul_comm]
              _ ≤ (Nat.factorial k : ℝ) * Real.exp ((a / 2) * x ^ 2) := by
                  have h := (div_le_iff₀ hfac_pos).mp hexp_lb; linarith
          calc |x| ^ k * Real.exp (-(a / 2) * x ^ 2) * (Real.exp ((a / 2) * x ^ 2))⁻¹
              = (|x| ^ k * (Real.exp ((a / 2) * x ^ 2))⁻¹) * Real.exp (-(a / 2) * x ^ 2) := by ring
            _ ≤ ((Nat.factorial k : ℝ) / (a / 2) ^ k + 1) * Real.exp (-(a / 2) * x ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      rcases hbd with ⟨C, hC⟩
      exact ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul C).mono'
        ((continuous_abs.pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)]
          exact hC x)
    exact h1.mono'
      (((continuous_id.pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)])
  have hf_int : Integrable f := (hpow_int (2 * m + 2)).sub ((hpow_int (2 * m)).const_mul _)
  -- Show `F(x) → 0` as `x → ±∞` via `|F x| ≤ C / |x|` for `|x| ≥ 1`
  have hF_lim : Tendsto F atTop (nhds 0) ∧ Tendsto F atBot (nhds 0) := by
    let C : ℝ := (1 / (2 * a)) * ((Nat.factorial (2 * m + 2) : ℝ) / a ^ (2 * m + 2))
    have hbd_large : ∀ x : ℝ, 1 ≤ |x| → ‖F x‖ ≤ C * |x|⁻¹ := by
      intro x hx1
      have hx_pos : 0 < |x| := by linarith
      have hexp : (a * x ^ 2) ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ) ≤ Real.exp (a * x ^ 2) :=
        Real.pow_div_factorial_le_exp _ (by positivity) (2 * m + 2)
      have hfac : (0 : ℝ) < (Nat.factorial (2 * m + 2) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hx2pos : 0 < x ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hx_pos
      have hinv_exp : Real.exp (-a * x ^ 2) ≤ (Nat.factorial (2 * m + 2) : ℝ) / (a * x ^ 2) ^ (2 * m + 2) := by
        rw [neg_mul, Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos (mul_pos ha hx2pos) _), one_mul]
        have h := (div_le_iff₀ hfac).mp hexp; linarith
      have hpow_le : |x| ^ (2 * m + 1) ≤ (x ^ 2) ^ (2 * m + 2) * |x|⁻¹ := by
        rw [le_mul_inv_iff₀ hx_pos, ← pow_succ, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg x) (by nlinarith) _
      rw [Real.norm_eq_abs]
      dsimp only [F, C]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a)),
        abs_pow, abs_of_pos (Real.exp_pos _), mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 1 / (2 * a))
      calc |x| ^ (2 * m + 1) * Real.exp (-a * x ^ 2)
          ≤ ((x ^ 2) ^ (2 * m + 2) * |x|⁻¹) *
              ((Nat.factorial (2 * m + 2) : ℝ) / (a * x ^ 2) ^ (2 * m + 2)) :=
            mul_le_mul hpow_le hinv_exp (Real.exp_pos _).le (by positivity)
        _ = ((Nat.factorial (2 * m + 2) : ℝ) / a ^ (2 * m + 2)) * |x|⁻¹ := by
            rw [mul_pow]
            have hx2ne : (x ^ 2) ^ (2 * m + 2) ≠ 0 := by
              rw [← sq_abs]; exact (pow_pos (sq_pos_of_pos hx_pos) _).ne'
            have hane : a ^ (2 * m + 2) ≠ 0 := (pow_pos ha _).ne'
            field_simp [hx2ne, hane]
    constructor
    · refine squeeze_zero_norm' (a := fun x => C * |x|⁻¹) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        exact hbd_large x (by rwa [abs_of_nonneg (by linarith)])
      · have h0 : Tendsto (fun x : ℝ => C * |x|⁻¹) atTop (nhds (C * 0)) :=
          (tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop).const_mul C
        simpa using h0
    · refine squeeze_zero_norm' (a := fun x => C * |x|⁻¹) ?_ ?_
      · filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
        exact hbd_large x (by rw [abs_of_nonpos (by linarith)]; linarith)
      · have h0 : Tendsto (fun x : ℝ => C * |x|⁻¹) atBot (nhds (C * 0)) :=
          (tendsto_inv_atTop_zero.comp tendsto_abs_atBot_atTop).const_mul C
        simpa using h0
  have hzero : ∫ x : ℝ, f x = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hderiv hf_int hF_lim.2 hF_lim.1
    simpa using h
  have hsplit : ∫ x : ℝ, f x =
      (∫ x : ℝ, x ^ (2 * m + 2) * Real.exp (-a * x ^ 2)) -
        ((2 * (m : ℝ) + 1) / (2 * a)) * (∫ x : ℝ, x ^ (2 * m) * Real.exp (-a * x ^ 2)) := by
    dsimp only [f]
    rw [integral_sub (hpow_int (2 * m + 2)) ((hpow_int (2 * m)).const_mul _), integral_const_mul]
  linarith

/-- Exact 1D Gaussian moments for `k = 2, 4, 6`. -/
lemma integral_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2)) = (1 / (2 * a)) * Real.sqrt (Real.pi / a) := by
  have h := integral_pow_two_mul_add_two_exp_neg_mul_sq ha 0
  simp only [mul_zero, zero_add, pow_zero, one_mul, Nat.cast_zero] at h
  rw [h, integral_gaussian]

lemma integral_pow4_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, x ^ 4 * Real.exp (-a * x ^ 2)) = (3 / (4 * a ^ 2)) * Real.sqrt (Real.pi / a) := by
  have h := integral_pow_two_mul_add_two_exp_neg_mul_sq ha 1
  rw [show 2 * 1 + 2 = 4 by rfl, show 2 * 1 = 2 by rfl, integral_sq_mul_exp_neg_mul_sq ha] at h
  rw [h]; field_simp [ha.ne']; ring

lemma integral_pow6_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, x ^ 6 * Real.exp (-a * x ^ 2)) = (15 / (8 * a ^ 3)) * Real.sqrt (Real.pi / a) := by
  have h := integral_pow_two_mul_add_two_exp_neg_mul_sq ha 2
  rw [show 2 * 2 + 2 = 6 by rfl, show 2 * 2 = 4 by rfl, integral_pow4_mul_exp_neg_mul_sq ha] at h
  rw [h]; field_simp [ha.ne']; ring

/-- Odd 1D Gaussian moment vanishes identically: `∫ x, x * exp(-a x^2) = 0`. -/
lemma integral_mul_exp_neg_mul_sq (a : ℝ) :
    (∫ x : ℝ, x * Real.exp (-a * x ^ 2)) = 0 := by
  have hneg : (∫ x : ℝ, x * Real.exp (-a * x ^ 2)) =
      -(∫ x : ℝ, x * Real.exp (-a * x ^ 2)) := by
    conv_lhs => rw [← integral_neg_eq_self (fun x : ℝ => x * Real.exp (-a * x ^ 2))]
    rw [← integral_neg]
    congr 1; funext x; ring_nf
  linarith

/-- 3-color quadratic Gaussian action `S₂(X) = (1/2) ∑_c ⟨X_c, H₁₇ X_c⟩` on `Fin 3 → Fin 17 → ℝ`. -/
def openBlockQuadAction (X : Fin 3 → Fin 17 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ c : Fin 3, dotProduct (X c) (openBlockHessian17.mulVec (X c))

/-- 3-color Gaussian partition function `Z_Gauss = ∫ X, exp(-S₂(X))`. -/
def openBlockZGauss : ℝ :=
  ∫ X : Fin 3 → Fin 17 → ℝ, Real.exp (-openBlockQuadAction X)

/-- Normalized 3-color Gaussian expectation on `Fin 3 → Fin 17 → ℝ`. -/
def openBlockGaussExpect (F : (Fin 3 → Fin 17 → ℝ) → ℝ) : ℝ :=
  (∫ X : Fin 3 → Fin 17 → ℝ, F X * Real.exp (-openBlockQuadAction X)) / openBlockZGauss

/-- Exact unit-determinant `L D Lᵀ` linear equivalence `x ↦ openBlockL17ᵀ *ᵥ x` on `Fin 17 → ℝ`. -/
def openBlockLDLTLinearEquiv : (Fin 17 → ℝ) ≃ₗ[ℝ] (Fin 17 → ℝ) :=
  { toFun := fun x => openBlockL17ᵀ.mulVec x
    invFun := fun y => openBlockV17.mulVec y
    map_add' := fun x y => Matrix.mulVec_add _ x y
    map_smul' := fun c x => Matrix.mulVec_smul _ c x
    left_inv := fun x => by
      change openBlockV17.mulVec (openBlockL17ᵀ.mulVec x) = x
      rw [Matrix.mulVec_mulVec, openBlockV17_mul_L17T, Matrix.one_mulVec]
    right_inv := fun y => by
      have hmul : openBlockL17ᵀ * openBlockV17 = 1 :=
        mul_eq_one_comm.mp openBlockV17_mul_L17T
      change openBlockL17ᵀ.mulVec (openBlockV17.mulVec y) = y
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] }

/-- Measurable equivalence version of `openBlockLDLTLinearEquiv`. -/
def openBlockLDLTMeasEquiv : (Fin 17 → ℝ) ≃ᵐ (Fin 17 → ℝ) :=
  openBlockLDLTLinearEquiv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

lemma measurePreserving_openBlockLDLT :
    MeasurePreserving openBlockLDLTMeasEquiv volume volume := by
  have hdet : openBlockL17ᵀ.det = 1 := by
    rw [Matrix.det_transpose, Matrix.det_of_lowerTriangular _ openBlockL17_lowerTriangular]
    simp [openBlockL17_diag_one]
  have hdet_v : openBlockV17.det = 1 := by
    have hmul : openBlockV17.det * openBlockL17ᵀ.det = 1 := by
      rw [← Matrix.det_mul, openBlockV17_mul_L17T, Matrix.det_one]
    rw [hdet, mul_one] at hmul
    exact hmul
  have hdet_symm : LinearMap.det (openBlockLDLTLinearEquiv.symm : (Fin 17 → ℝ) →ₗ[ℝ] (Fin 17 → ℝ)) = 1 := by
    have hto : (openBlockLDLTLinearEquiv.symm : (Fin 17 → ℝ) →ₗ[ℝ] (Fin 17 → ℝ)) =
        Matrix.toLin' openBlockV17 := rfl
    rw [hto, LinearMap.det_toLin', hdet_v]
  refine ⟨openBlockLDLTMeasEquiv.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply openBlockLDLTMeasEquiv.measurable hs]
  have hpre := Measure.addHaar_preimage_linearEquiv (μ := (volume : Measure (Fin 17 → ℝ)))
    openBlockLDLTLinearEquiv s
  change volume (openBlockLDLTLinearEquiv ⁻¹' s) = volume s
  rw [hpre, hdet_symm]
  simp

/-- Measure-preserving 3-color `L D Lᵀ` coordinate equivalence on `Fin 3 → Fin 17 → ℝ`. -/
def openBlockLDLT3Equiv : (Fin 3 → Fin 17 → ℝ) ≃ᵐ (Fin 3 → Fin 17 → ℝ) :=
  MeasurableEquiv.piCongrRight fun _ => openBlockLDLTMeasEquiv

lemma openBlockLDLT3Equiv_apply (X : Fin 3 → Fin 17 → ℝ) (c : Fin 3) :
    openBlockLDLT3Equiv X c = openBlockL17ᵀ.mulVec (X c) := rfl

lemma openBlockLDLT3Equiv_symm_apply (Y : Fin 3 → Fin 17 → ℝ) (c : Fin 3) :
    openBlockLDLT3Equiv.symm Y c = openBlockV17.mulVec (Y c) := rfl

lemma measurePreserving_openBlockLDLT3 :
    MeasurePreserving openBlockLDLT3Equiv volume volume := by
  refine ⟨openBlockLDLT3Equiv.measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply openBlockLDLT3Equiv.measurable (MeasurableSet.univ_pi hs)]
  have hpre : openBlockLDLT3Equiv ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun c : Fin 3 => openBlockLDLTMeasEquiv ⁻¹' s c) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    rfl
  rw [hpre]
  change Measure.pi (fun _ : Fin 3 => (volume : Measure (Fin 17 → ℝ)))
      (Set.univ.pi fun c : Fin 3 => openBlockLDLTMeasEquiv ⁻¹' s c) = ∏ c : Fin 3, volume (s c)
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun c _ => ?_
  exact measurePreserving_openBlockLDLT.measure_preimage (hs c).nullMeasurableSet

/-- Diagonal 1-color Gaussian weight on `Fin 17 → ℝ`. -/
def diagWeight17 (y : Fin 17 → ℝ) : ℝ :=
  ∏ k : Fin 17, Real.exp (-(openBlockD17 k / 2) * (y k) ^ 2)

/-- Diagonal 3-color Gaussian weight on `Fin 3 → Fin 17 → ℝ`. -/
def diagWeight3 (Y : Fin 3 → Fin 17 → ℝ) : ℝ :=
  ∏ c : Fin 3, diagWeight17 (Y c)

lemma openBlockQuadAction_eq_diag (X : Fin 3 → Fin 17 → ℝ) :
    openBlockQuadAction X =
      ∑ c : Fin 3, ∑ k : Fin 17, (openBlockD17 k / 2) * (openBlockLDLT3Equiv X c k) ^ 2 := by
  unfold openBlockQuadAction
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [openBlockHessian17_quadForm_eq_ldlt (X c), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [openBlockLDLT3Equiv_apply]
  ring

lemma exp_neg_openBlockQuadAction_eq_diag (X : Fin 3 → Fin 17 → ℝ) :
    Real.exp (-openBlockQuadAction X) = diagWeight3 (openBlockLDLT3Equiv X) := by
  rw [openBlockQuadAction_eq_diag]
  unfold diagWeight3 diagWeight17
  simp_rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Exact value and positivity of `openBlockZGauss`. -/
lemma openBlockZGauss_eq_prod :
    openBlockZGauss = (∏ k : Fin 17, Real.sqrt (Real.pi / (openBlockD17 k / 2))) ^ 3 := by
  unfold openBlockZGauss
  simp_rw [exp_neg_openBlockQuadAction_eq_diag]
  rw [measurePreserving_openBlockLDLT3.integral_comp' (g := diagWeight3)]
  unfold diagWeight3 diagWeight17
  have h3 := integral_pi_prod_eq_prod (α := Fin 17 → ℝ) 3
    (fun _ y => ∏ k : Fin 17, Real.exp (-(openBlockD17 k / 2) * (y k) ^ 2))
  rw [h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have h17 := integral_pi_prod_eq_prod (α := ℝ) 17
    (fun k t => Real.exp (-(openBlockD17 k / 2) * t ^ 2))
  rw [h17]
  refine Finset.prod_congr rfl fun k _ => ?_
  simpa [neg_mul] using integral_gaussian (openBlockD17 k / 2)

lemma openBlockZGauss_pos : 0 < openBlockZGauss := by
  rw [openBlockZGauss_eq_prod]
  refine pow_pos (Finset.prod_pos fun k _ => Real.sqrt_pos.mpr (div_pos Real.pi_pos ?_)) 3
  have := openBlockD17_pos k; positivity

/-- 1D product factor lemma: integrating `h (y k₀) * diagWeight17 y` over `Fin 17 → ℝ`. -/
lemma integral_coord_mul_diagWeight17 (k₀ : Fin 17) (h : ℝ → ℝ) :
    (∫ y : Fin 17 → ℝ, h (y k₀) * diagWeight17 y) =
      (∫ t : ℝ, h t * Real.exp (-(openBlockD17 k₀ / 2) * t ^ 2)) *
        (∏ k ∈ Finset.univ.erase k₀, Real.sqrt (Real.pi / (openBlockD17 k / 2))) := by
  let g : Fin 17 → ℝ → ℝ := fun k t =>
    (if k = k₀ then h t else 1) * Real.exp (-(openBlockD17 k / 2) * t ^ 2)
  have hrew : (fun y : Fin 17 → ℝ => h (y k₀) * diagWeight17 y) = fun y => ∏ k : Fin 17, g k (y k) := by
    funext y
    unfold diagWeight17
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase Finset.univ (fun k => g k (y k)) (Finset.mem_univ k₀)]
    have h0 : g k₀ (y k₀) = h (y k₀) * Real.exp (-(openBlockD17 k₀ / 2) * (y k₀) ^ 2) := by simp [g]
    rw [h0, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun k hk => by simp [g, (Finset.mem_erase.mp hk).1]
  rw [hrew, integral_pi_prod_eq_prod 17 g, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  congr 1
  · simp [g]
  · refine Finset.prod_congr rfl fun k hk => ?_
    simp only [g, (Finset.mem_erase.mp hk).1, ↓reduceIte, one_mul]
    simpa [neg_mul] using integral_gaussian (openBlockD17 k / 2)

/-- Cross-coordinate product `y j * y l` (`j ≠ l`) has zero expectation under `diagWeight17`. -/
lemma integral_cross_mul_diagWeight17 {j l : Fin 17} (hjl : j ≠ l) :
    (∫ y : Fin 17 → ℝ, (y j * y l) * diagWeight17 y) = 0 := by
  let g : Fin 17 → ℝ → ℝ := fun k t =>
    (if k = j then t else if k = l then t else 1) * Real.exp (-(openBlockD17 k / 2) * t ^ 2)
  have hrew : (fun y : Fin 17 → ℝ => (y j * y l) * diagWeight17 y) = fun y => ∏ k : Fin 17, g k (y k) := by
    funext y
    unfold diagWeight17
    have hj_mem : j ∈ Finset.univ := Finset.mem_univ j
    have hl_mem : l ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_univ l⟩
    rw [← Finset.mul_prod_erase Finset.univ _ hj_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase j) _ hl_mem,
      ← Finset.mul_prod_erase Finset.univ (fun k => g k (y k)) hj_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase j) (fun k => g k (y k)) hl_mem]
    have hg1 : g j (y j) = y j * Real.exp (-(openBlockD17 j / 2) * (y j) ^ 2) := by simp [g]
    have hg2 : g l (y l) = y l * Real.exp (-(openBlockD17 l / 2) * (y l) ^ 2) := by simp [g, hjl.symm]
    have hrest : ∏ k ∈ (Finset.univ.erase j).erase l, g k (y k) =
        ∏ k ∈ (Finset.univ.erase j).erase l, Real.exp (-(openBlockD17 k / 2) * (y k) ^ 2) :=
      Finset.prod_congr rfl fun k hk => by
        have h1 : k ≠ l := (Finset.mem_erase.mp hk).1
        have h2 : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [g, h1, h2]
    rw [hg1, hg2, hrest]; ring
  rw [hrew, integral_pi_prod_eq_prod 17 g]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp only [g, ↓reduceIte]
  simpa [neg_mul] using integral_mul_exp_neg_mul_sq (openBlockD17 j / 2)

/-- Exact ratio for integrating `h (Y c₀ k₀)` under `openBlockGaussExpect`:
    `openBlockGaussExpect (fun X => h (openBlockLDLT3Equiv X c₀ k₀)) = (∫ t, h t * exp(-(D k₀ / 2) t²)) / √(π / (D k₀ / 2))`. -/
lemma openBlockGaussExpect_diag_coord (c₀ : Fin 3) (k₀ : Fin 17) (h : ℝ → ℝ) :
    openBlockGaussExpect (fun X => h (openBlockLDLT3Equiv X c₀ k₀)) =
      (∫ t : ℝ, h t * Real.exp (-(openBlockD17 k₀ / 2) * t ^ 2)) /
        Real.sqrt (Real.pi / (openBlockD17 k₀ / 2)) := by
  unfold openBlockGaussExpect
  simp_rw [exp_neg_openBlockQuadAction_eq_diag]
  rw [measurePreserving_openBlockLDLT3.integral_comp' (g := fun Y => h (Y c₀ k₀) * diagWeight3 Y)]
  let G : Fin 3 → (Fin 17 → ℝ) → ℝ := fun c y =>
    (if c = c₀ then h (y k₀) else 1) * diagWeight17 y
  have hrew : (fun Y : Fin 3 → Fin 17 → ℝ => h (Y c₀ k₀) * diagWeight3 Y) = fun Y => ∏ c : Fin 3, G c (Y c) := by
    funext Y; unfold diagWeight3
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀),
      ← Finset.mul_prod_erase Finset.univ (fun c => G c (Y c)) (Finset.mem_univ c₀)]
    have h0 : G c₀ (Y c₀) = h (Y c₀ k₀) * diagWeight17 (Y c₀) := by simp [G]
    rw [h0, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun c hc => by simp [G, (Finset.mem_erase.mp hc).1]
  rw [hrew, integral_pi_prod_eq_prod 3 G, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀)]
  have hG0 : ∫ y : Fin 17 → ℝ, G c₀ y =
      (∫ t : ℝ, h t * Real.exp (-(openBlockD17 k₀ / 2) * t ^ 2)) *
        (∏ k ∈ Finset.univ.erase k₀, Real.sqrt (Real.pi / (openBlockD17 k / 2))) := by
    simp only [G, ↓reduceIte]; exact integral_coord_mul_diagWeight17 k₀ h
  have hZ1 : ∫ y : Fin 17 → ℝ, diagWeight17 y = ∏ k : Fin 17, Real.sqrt (Real.pi / (openBlockD17 k / 2)) := by
    unfold diagWeight17
    rw [integral_pi_prod_eq_prod 17 (fun k t => Real.exp (-(openBlockD17 k / 2) * t ^ 2))]
    refine Finset.prod_congr rfl fun k _ => by simpa [neg_mul] using integral_gaussian (openBlockD17 k / 2)
  have hGrest : ∏ c ∈ Finset.univ.erase c₀, ∫ y : Fin 17 → ℝ, G c y =
      (∏ k : Fin 17, Real.sqrt (Real.pi / (openBlockD17 k / 2))) ^ 2 := by
    have hcongr : ∏ c ∈ Finset.univ.erase c₀, ∫ y : Fin 17 → ℝ, G c y =
        ∏ _c ∈ Finset.univ.erase c₀, ∏ k : Fin 17, Real.sqrt (Real.pi / (openBlockD17 k / 2)) :=
      Finset.prod_congr rfl fun c hc => by simp only [G, (Finset.mem_erase.mp hc).1, ↓reduceIte, one_mul]; exact hZ1
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin]
  rw [hG0, hGrest, openBlockZGauss_eq_prod]
  let P1 : ℝ := ∏ k : Fin 17, Real.sqrt (Real.pi / (openBlockD17 k / 2))
  let s0 : ℝ := Real.sqrt (Real.pi / (openBlockD17 k₀ / 2))
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr (div_pos Real.pi_pos (by have := openBlockD17_pos k₀; positivity))
  have hP1_pos : 0 < P1 := Finset.prod_pos fun k _ => Real.sqrt_pos.mpr (div_pos Real.pi_pos (by have := openBlockD17_pos k; positivity))
  let I0 : ℝ := ∫ t : ℝ, h t * Real.exp (-(openBlockD17 k₀ / 2) * t ^ 2)
  let R0 : ℝ := ∏ k ∈ Finset.univ.erase k₀, Real.sqrt (Real.pi / (openBlockD17 k / 2))
  have hP1_split : s0 * R0 = P1 :=
    Finset.mul_prod_erase Finset.univ (fun k : Fin 17 => Real.sqrt (Real.pi / (openBlockD17 k / 2))) (Finset.mem_univ k₀)
  change (I0 * R0 * P1 ^ 2) / P1 ^ 3 = I0 / s0
  have hP1ne : P1 ≠ 0 := hP1_pos.ne'
  have hs0ne : s0 ≠ 0 := hs0_pos.ne'
  rw [div_eq_div_iff (pow_ne_zero 3 hP1ne) hs0ne]
  calc I0 * R0 * P1 ^ 2 * s0 = I0 * (s0 * R0) * P1 ^ 2 := by ring
    _ = I0 * P1 * P1 ^ 2 := by rw [hP1_split]
    _ = I0 * P1 ^ 3 := by ring

/-- Exact `2m`-th Gaussian moment of the rescaled diagonal coordinate `D_k * (Y c k)²` for `m = 1, 2, 3`. -/
lemma openBlockGaussExpect_diag_sq (c : Fin 3) (k : Fin 17) :
    openBlockGaussExpect (fun X => (openBlockLDLT3Equiv X c k) ^ 2) = 1 / openBlockD17 k := by
  rw [openBlockGaussExpect_diag_coord c k (fun t => t ^ 2)]
  have ha : 0 < openBlockD17 k / 2 := by have := openBlockD17_pos k; positivity
  rw [integral_sq_mul_exp_neg_mul_sq ha]
  have hsne : Real.sqrt (Real.pi / (openBlockD17 k / 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)).ne'
  rw [mul_div_cancel_right₀ _ hsne]
  have hdne : openBlockD17 k ≠ 0 := (openBlockD17_pos k).ne'
  field_simp [hdne]

/-- Separable product integrability on `(Fin n → α, volume)`. -/
lemma integrable_pi_prod {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)] :
    ∀ (n : ℕ) (f : Fin n → α → ℝ), (∀ i, Integrable (f i)) →
      Integrable (fun x : Fin n → α => ∏ i : Fin n, f i (x i))
  | 0, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      haveI : IsFiniteMeasure (volume : Measure (Fin 0 → α)) := by
        constructor
        have h1 : (volume : Measure (Fin 0 → α)) Set.univ = 1 := by
          have hpi : (volume : Measure (Fin 0 → α)) = Measure.pi (fun _ : Fin 0 => (volume : Measure α)) := rfl
          rw [hpi, show (Set.univ : Set (Fin 0 → α)) = Set.univ.pi (fun _ => Set.univ) by ext; simp,
            Measure.pi_pi]
          simp
        rw [h1]; exact ENNReal.one_lt_top
      exact integrable_const (1 : ℝ)
  | n + 1, f, hf => by
      have hmp : MeasurePreserving
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0)
          (volume : Measure (Fin (n + 1) → α))
          ((volume : Measure α).prod (volume : Measure (Fin n → α))) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure α)) 0
      have hprod : Integrable (fun p : α × (Fin n → α) =>
          f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i))
          ((volume : Measure α).prod (volume : Measure (Fin n → α))) :=
        (hf 0).mul_prod (integrable_pi_prod n (fun i => f i.succ) fun i => hf i.succ)
      have hcomp := hmp.integrable_comp_emb
        (g := fun p : α × (Fin n → α) => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i))
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).measurableEmbedding
      have hcomp' := hcomp.mpr hprod
      refine hcomp'.congr (Eventually.of_forall fun x => ?_)
      change f 0 (x 0) * ∏ i : Fin n, f i.succ (x i.succ) = ∏ i : Fin (n + 1), f i (x i)
      exact (Fin.prod_univ_succ (fun i => f i (x i))).symm

lemma openBlockGaussExpect_diag_pow4 (c : Fin 3) (k : Fin 17) :
    openBlockGaussExpect (fun X => (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ 2) = 3 := by
  have hrew : (fun X : Fin 3 → Fin 17 → ℝ => (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ 2) =
      fun X => openBlockD17 k ^ 2 * (openBlockLDLT3Equiv X c k) ^ 4 := by funext X; ring
  rw [hrew]
  have h := openBlockGaussExpect_diag_coord c k (fun t => openBlockD17 k ^ 2 * t ^ 4)
  rw [h]
  have ha : 0 < openBlockD17 k / 2 := by have := openBlockD17_pos k; positivity
  have hmul : (∫ t : ℝ, openBlockD17 k ^ 2 * t ^ 4 * Real.exp (-(openBlockD17 k / 2) * t ^ 2)) =
      openBlockD17 k ^ 2 * ∫ t : ℝ, t ^ 4 * Real.exp (-(openBlockD17 k / 2) * t ^ 2) := by
    simp_rw [mul_assoc]; exact integral_const_mul _ _
  rw [hmul, integral_pow4_mul_exp_neg_mul_sq ha, ← mul_assoc]
  have hsne : Real.sqrt (Real.pi / (openBlockD17 k / 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)).ne'
  rw [mul_div_cancel_right₀ _ hsne]
  have hdne : openBlockD17 k ≠ 0 := (openBlockD17_pos k).ne'
  field_simp [hdne]; norm_num

lemma openBlockGaussExpect_diag_pow6 (c : Fin 3) (k : Fin 17) :
    openBlockGaussExpect (fun X => (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ 3) = 15 := by
  have hrew : (fun X : Fin 3 → Fin 17 → ℝ => (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ 3) =
      fun X => openBlockD17 k ^ 3 * (openBlockLDLT3Equiv X c k) ^ 6 := by funext X; ring
  rw [hrew]
  have h := openBlockGaussExpect_diag_coord c k (fun t => openBlockD17 k ^ 3 * t ^ 6)
  rw [h]
  have ha : 0 < openBlockD17 k / 2 := by have := openBlockD17_pos k; positivity
  have hmul : (∫ t : ℝ, openBlockD17 k ^ 3 * t ^ 6 * Real.exp (-(openBlockD17 k / 2) * t ^ 2)) =
      openBlockD17 k ^ 3 * ∫ t : ℝ, t ^ 6 * Real.exp (-(openBlockD17 k / 2) * t ^ 2) := by
    simp_rw [mul_assoc]; exact integral_const_mul _ _
  rw [hmul, integral_pow6_mul_exp_neg_mul_sq ha, ← mul_assoc]
  have hsne : Real.sqrt (Real.pi / (openBlockD17 k / 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)).ne'
  rw [mul_div_cancel_right₀ _ hsne]
  have hdne : openBlockD17 k ≠ 0 := (openBlockD17_pos k).ne'
  field_simp [hdne]; norm_num

/-- Exact trace identity `∑ e, ∑ k, V₁₇(e, k)² / D₁₇(k) = 179 / 12` (from `openBlock_tr_H17_inv_int`). -/
lemma openBlock_tr_H17_inv_eq :
    (∑ e : Fin 17, ∑ k : Fin 17, (openBlockV17 e k) ^ 2 / openBlockD17 k) = (179 / 12 : ℝ) := by
  have hterm : ∀ i j : Fin 17,
      (openBlockV17 i j) ^ 2 / openBlockD17 j =
        ((openBlockWTr j * (openBlockV17Num i j) ^ 2 : ℤ) : ℝ) / 203747040 := by
    intro i j
    simp only [openBlockV17, openBlockD17]
    have hVden : (openBlockV17Den j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (openBlockV17Den_pos j))
    have hDnum : (openBlockD17Num j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (openBlockD17Num_pos j))
    have hDden : (openBlockD17Den j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (openBlockD17Den_pos j))
    have hspec : (openBlockWTr j : ℝ) * ((openBlockV17Den j : ℝ) ^ 2 * (openBlockD17Num j : ℝ)) =
        203747040 * (openBlockD17Den j : ℝ) := by
      exact_mod_cast openBlockWTr_spec j
    push_cast
    field_simp [hVden, hDnum, hDden]
    linear_combination -(openBlockV17Num i j : ℝ) ^ 2 * hspec
  simp_rw [hterm, ← Finset.sum_div, ← Int.cast_sum, openBlock_tr_H17_inv_int]
  norm_num

/-- **Exact `S³` Haar-Curvature Gaussian Expectation on `openBlock2x2x2x2`:**
    Under the 3-color `openBlockHessian17` Gaussian measure on the 17 physical links:
    `E_γ[∑_{e=1}^{17} (1 / 3) * ‖X_e‖²] = Tr(H₁₇⁻¹) = 179 / 12`. -/
theorem openBlock_haar_curvature_expectation :
    openBlockGaussExpect (fun X => ∑ e : Fin 17, (1 / 3 : ℝ) * ∑ c : Fin 3, (X c e) ^ 2) =
      (179 / 12 : ℝ) := by
  -- Helper: integrability of `(Y c k)^m * diagWeight3 Y` for any `m : ℕ`
  have hint_1d : ∀ (a : ℝ), 0 < a → ∀ m : ℕ, Integrable (fun t : ℝ => t ^ m * Real.exp (-a * t ^ 2)) := by
    intro a ha m
    have hbd : ∃ C : ℝ, ∀ x : ℝ, |x| ^ m * Real.exp (-a * x ^ 2) ≤ C * Real.exp (-(a / 2) * x ^ 2) := by
      refine ⟨(Nat.factorial m : ℝ) / (a / 2) ^ m + 1, fun x => ?_⟩
      by_cases hx1 : |x| ≤ 1
      · have hpk : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
        have hexp : Real.exp (-a * x ^ 2) ≤ Real.exp (-(a / 2) * x ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
        have hC1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) / (a / 2) ^ m + 1 := by
          have hnn : 0 ≤ (Nat.factorial m : ℝ) / (a / 2) ^ m := by positivity
          linarith
        calc |x| ^ m * Real.exp (-a * x ^ 2)
            ≤ 1 * Real.exp (-(a / 2) * x ^ 2) := mul_le_mul hpk hexp (Real.exp_pos _).le zero_le_one
          _ ≤ ((Nat.factorial m : ℝ) / (a / 2) ^ m + 1) * Real.exp (-(a / 2) * x ^ 2) :=
              mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le
      · have hx_gt : 1 < |x| := not_le.mp hx1
        have hxk_le : |x| ^ m ≤ (x ^ 2) ^ m := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) (by nlinarith) m
        have hexp_lb : ((a / 2) * x ^ 2) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp ((a / 2) * x ^ 2) :=
          Real.pow_div_factorial_le_exp _ (by positivity) m
        have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
        have hsplit : Real.exp (-a * x ^ 2) = Real.exp (-(a / 2) * x ^ 2) * (Real.exp ((a / 2) * x ^ 2))⁻¹ := by
          rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
        rw [hsplit, ← mul_assoc]
        have hrat : |x| ^ m * (Real.exp ((a / 2) * x ^ 2))⁻¹ ≤ (Nat.factorial m : ℝ) / (a / 2) ^ m := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos (by positivity) m)]
          calc |x| ^ m * (a / 2) ^ m ≤ (x ^ 2) ^ m * (a / 2) ^ m :=
                mul_le_mul_of_nonneg_right hxk_le (pow_nonneg (by positivity) m)
            _ = ((a / 2) * x ^ 2) ^ m := by rw [mul_pow, mul_comm]
            _ ≤ (Nat.factorial m : ℝ) * Real.exp ((a / 2) * x ^ 2) := by
                have h := (div_le_iff₀ hfac_pos).mp hexp_lb; linarith
        calc |x| ^ m * Real.exp (-(a / 2) * x ^ 2) * (Real.exp ((a / 2) * x ^ 2))⁻¹
            = (|x| ^ m * (Real.exp ((a / 2) * x ^ 2))⁻¹) * Real.exp (-(a / 2) * x ^ 2) := by ring
          _ ≤ ((Nat.factorial m : ℝ) / (a / 2) ^ m + 1) * Real.exp (-(a / 2) * x ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    rcases hbd with ⟨C, hC⟩
    exact ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul C).mono'
      ((continuous_id.pow m).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]; exact hC x)
  have hint_prod : ∀ (c : Fin 3) (j l : Fin 17),
      Integrable (fun Y : Fin 3 → Fin 17 → ℝ => (Y c j * Y c l) * diagWeight3 Y) := by
    intro c j l
    let g17 : Fin 17 → ℝ → ℝ := fun k t =>
      (if k = j then t else 1) * (if k = l then t else 1) * Real.exp (-(openBlockD17 k / 2) * t ^ 2)
    have hrew17 : ∀ y : Fin 17 → ℝ, (y j * y l) * diagWeight17 y = ∏ k : Fin 17, g17 k (y k) := fun y => by
      unfold diagWeight17
      by_cases hjl : j = l
      · subst hjl
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun k => g17 k (y k)) (Finset.mem_univ j)]
        have h0 : g17 j (y j) = (y j * y j) * Real.exp (-(openBlockD17 j / 2) * (y j) ^ 2) := by simp [g17]
        have hrest : ∏ k ∈ Finset.univ.erase j, g17 k (y k) =
            ∏ k ∈ Finset.univ.erase j, Real.exp (-(openBlockD17 k / 2) * (y k) ^ 2) :=
          Finset.prod_congr rfl fun k hk => by simp [g17, (Finset.mem_erase.mp hk).1]
        rw [h0, hrest]; ring
      · have hj_mem : j ∈ Finset.univ := Finset.mem_univ j
        have hl_mem : l ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjl, Finset.mem_univ l⟩
        rw [← Finset.mul_prod_erase Finset.univ _ hj_mem,
          ← Finset.mul_prod_erase (Finset.univ.erase j) _ hl_mem,
          ← Finset.mul_prod_erase Finset.univ (fun k => g17 k (y k)) hj_mem,
          ← Finset.mul_prod_erase (Finset.univ.erase j) (fun k => g17 k (y k)) hl_mem]
        have hg1 : g17 j (y j) = y j * Real.exp (-(openBlockD17 j / 2) * (y j) ^ 2) := by simp [g17, hjl]
        have hg2 : g17 l (y l) = y l * Real.exp (-(openBlockD17 l / 2) * (y l) ^ 2) := by simp [g17, Ne.symm hjl]
        have hrest : ∏ k ∈ (Finset.univ.erase j).erase l, g17 k (y k) =
            ∏ k ∈ (Finset.univ.erase j).erase l, Real.exp (-(openBlockD17 k / 2) * (y k) ^ 2) :=
          Finset.prod_congr rfl fun k hk => by
            have h1 : k ≠ l := (Finset.mem_erase.mp hk).1
            have h2 : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [g17, h1, h2]
        rw [hg1, hg2, hrest]; ring
    have hint17 : Integrable (fun y : Fin 17 → ℝ => (y j * y l) * diagWeight17 y) := by
      simp_rw [hrew17]
      refine integrable_pi_prod 17 g17 fun k => ?_
      have ha : 0 < openBlockD17 k / 2 := by have := openBlockD17_pos k; positivity
      by_cases hkj : k = j <;> by_cases hkl : k = l
      · subst hkj; subst hkl; simpa [g17, sq] using hint_1d _ ha 2
      · subst hkj; simpa [g17, hkl] using hint_1d _ ha 1
      · subst hkl; simpa [g17, hkj] using hint_1d _ ha 1
      · simpa [g17, hkj, hkl] using hint_1d _ ha 0
    have hint_w17 : Integrable diagWeight17 := by
      unfold diagWeight17
      refine integrable_pi_prod 17 (fun k t => Real.exp (-(openBlockD17 k / 2) * t ^ 2)) fun k => ?_
      have ha : 0 < openBlockD17 k / 2 := by have := openBlockD17_pos k; positivity
      simpa [neg_mul] using integrable_exp_neg_mul_sq ha
    let G3 : Fin 3 → (Fin 17 → ℝ) → ℝ := fun c' y =>
      (if c' = c then (y j * y l) else 1) * diagWeight17 y
    have hrew3 : (fun Y : Fin 3 → Fin 17 → ℝ => (Y c j * Y c l) * diagWeight3 Y) =
        fun Y => ∏ c' : Fin 3, G3 c' (Y c') := by
      funext Y; unfold diagWeight3
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c),
        ← Finset.mul_prod_erase Finset.univ (fun c' => G3 c' (Y c')) (Finset.mem_univ c)]
      have h0 : G3 c (Y c) = (Y c j * Y c l) * diagWeight17 (Y c) := by simp [G3]
      have hrest : ∏ c' ∈ Finset.univ.erase c, G3 c' (Y c') =
          ∏ c' ∈ Finset.univ.erase c, diagWeight17 (Y c') :=
        Finset.prod_congr rfl fun c' hc' => by simp [G3, (Finset.mem_erase.mp hc').1]
      rw [h0, hrest]; ring
    rw [hrew3]
    refine integrable_pi_prod 3 G3 fun c' => ?_
    by_cases hc' : c' = c
    · simpa [G3, hc'] using hint17
    · simpa [G3, hc'] using hint_w17
  -- Now evaluate `openBlockGaussExpect (fun X => (X c e)^2)` via `X c = V₁₇ *ᵥ Y c`
  have hsingle : ∀ (c : Fin 3) (e : Fin 17),
      openBlockGaussExpect (fun X => (X c e) ^ 2) =
        ∑ k : Fin 17, (openBlockV17 e k) ^ 2 / openBlockD17 k := by
    intro c e
    have hexpand : ∀ X : Fin 3 → Fin 17 → ℝ,
        (X c e) ^ 2 = ∑ j : Fin 17, ∑ l : Fin 17,
          (openBlockV17 e j * openBlockV17 e l) *
            (openBlockLDLT3Equiv X c j * openBlockLDLT3Equiv X c l) := fun X => by
      have hX : X c = openBlockV17.mulVec (openBlockLDLT3Equiv X c) := by
        rw [openBlockLDLT3Equiv_apply, Matrix.mulVec_mulVec, openBlockV17_mul_L17T, Matrix.one_mulVec]
      have hXe : X c e = ∑ j : Fin 17, openBlockV17 e j * openBlockLDLT3Equiv X c j := by
        conv_lhs => rw [hX]
        simp [Matrix.mulVec, dotProduct]
      rw [hXe, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    unfold openBlockGaussExpect
    simp_rw [hexpand, exp_neg_openBlockQuadAction_eq_diag]
    rw [measurePreserving_openBlockLDLT3.integral_comp'
      (g := fun Y => (∑ j : Fin 17, ∑ l : Fin 17, (openBlockV17 e j * openBlockV17 e l) * (Y c j * Y c l)) * diagWeight3 Y)]
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum Finset.univ (fun j _ => integrable_finsetSum Finset.univ (fun l _ => by
      have h := (hint_prod c j l).const_mul (openBlockV17 e j * openBlockV17 e l)
      simpa [mul_assoc] using h)), Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum Finset.univ (fun l _ => by
      have h := (hint_prod c j l).const_mul (openBlockV17 e j * openBlockV17 e l)
      simpa [mul_assoc] using h), Finset.sum_div]
    rw [Finset.sum_eq_single j]
    · have hsq : (∫ Y : Fin 3 → Fin 17 → ℝ,
          (openBlockV17 e j * openBlockV17 e j) * (Y c j * Y c j) * diagWeight3 Y) / openBlockZGauss =
          (openBlockV17 e j) ^ 2 * openBlockGaussExpect (fun X => (openBlockLDLT3Equiv X c j) ^ 2) := by
        unfold openBlockGaussExpect
        simp_rw [exp_neg_openBlockQuadAction_eq_diag]
        rw [measurePreserving_openBlockLDLT3.integral_comp' (g := fun Y => (Y c j) ^ 2 * diagWeight3 Y)]
        have hrew : (fun Y : Fin 3 → Fin 17 → ℝ =>
            (openBlockV17 e j * openBlockV17 e j) * (Y c j * Y c j) * diagWeight3 Y) =
            fun Y => (openBlockV17 e j) ^ 2 * ((Y c j) ^ 2 * diagWeight3 Y) := by funext Y; ring
        rw [hrew, integral_const_mul, mul_div_assoc]
      rw [hsq, openBlockGaussExpect_diag_sq c j, mul_one_div]
    · intro l _ hlj
      have hrew : (fun Y : Fin 3 → Fin 17 → ℝ =>
          (openBlockV17 e j * openBlockV17 e l) * (Y c j * Y c l) * diagWeight3 Y) =
          fun Y => (openBlockV17 e j * openBlockV17 e l) * ((Y c j * Y c l) * diagWeight3 Y) := by funext Y; ring
      rw [hrew, integral_const_mul]
      let G3 : Fin 3 → (Fin 17 → ℝ) → ℝ := fun c' y =>
        (if c' = c then (y j * y l) else 1) * diagWeight17 y
      have hrew3 : (fun Y : Fin 3 → Fin 17 → ℝ => (Y c j * Y c l) * diagWeight3 Y) =
          fun Y => ∏ c' : Fin 3, G3 c' (Y c') := by
        funext Y; unfold diagWeight3
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c),
          ← Finset.mul_prod_erase Finset.univ (fun c' => G3 c' (Y c')) (Finset.mem_univ c)]
        have h0 : G3 c (Y c) = (Y c j * Y c l) * diagWeight17 (Y c) := by simp [G3]
        have hrest : ∏ c' ∈ Finset.univ.erase c, G3 c' (Y c') =
            ∏ c' ∈ Finset.univ.erase c, diagWeight17 (Y c') :=
          Finset.prod_congr rfl fun c' hc' => by simp [G3, (Finset.mem_erase.mp hc').1]
        rw [h0, hrest]; ring
      rw [hrew3, integral_pi_prod_eq_prod 3 G3]
      have hzero : ∏ c' : Fin 3, ∫ y : Fin 17 → ℝ, G3 c' y = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ c) (by simp only [G3, ↓reduceIte]; exact integral_cross_mul_diagWeight17 hlj.symm)
      rw [hzero, mul_zero, zero_div]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  -- Finally sum over `e : Fin 17` and `c : Fin 3`!
  have hint_sq : ∀ (c : Fin 3) (e : Fin 17),
      Integrable (fun X : Fin 3 → Fin 17 → ℝ => (X c e) ^ 2 * Real.exp (-openBlockQuadAction X)) := by
    intro c e
    have hmp_symm := measurePreserving_openBlockLDLT3.symm openBlockLDLT3Equiv
    rw [← hmp_symm.integrable_comp_emb openBlockLDLT3Equiv.symm.measurableEmbedding]
    have hrew : (fun Y : Fin 3 → Fin 17 → ℝ =>
        ((openBlockLDLT3Equiv.symm Y) c e) ^ 2 * Real.exp (-openBlockQuadAction (openBlockLDLT3Equiv.symm Y))) =
        fun Y => ∑ j : Fin 17, ∑ l : Fin 17,
          (openBlockV17 e j * openBlockV17 e l) * ((Y c j * Y c l) * diagWeight3 Y) := by
      funext Y
      rw [exp_neg_openBlockQuadAction_eq_diag, openBlockLDLT3Equiv.apply_symm_apply]
      have hXe : openBlockLDLT3Equiv.symm Y c e = ∑ j : Fin 17, openBlockV17 e j * Y c j := by
        rw [openBlockLDLT3Equiv_symm_apply]; simp [Matrix.mulVec, dotProduct]
      rw [hXe, sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by ring
    change Integrable (fun Y : Fin 3 → Fin 17 → ℝ =>
        ((openBlockLDLT3Equiv.symm Y) c e) ^ 2 * Real.exp (-openBlockQuadAction (openBlockLDLT3Equiv.symm Y)))
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun j _ => integrable_finsetSum Finset.univ fun l _ =>
      (hint_prod c j l).const_mul (openBlockV17 e j * openBlockV17 e l)
  unfold openBlockGaussExpect
  have hsum_rew : (fun X : Fin 3 → Fin 17 → ℝ =>
      (∑ e : Fin 17, (1 / 3 : ℝ) * ∑ c : Fin 3, (X c e) ^ 2) * Real.exp (-openBlockQuadAction X)) =
      fun X => ∑ e : Fin 17, ∑ c : Fin 3, (1 / 3 : ℝ) * ((X c e) ^ 2 * Real.exp (-openBlockQuadAction X)) := by
    funext X
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hsum_rew, integral_finsetSum Finset.univ (fun e _ => integrable_finsetSum Finset.univ (fun c _ =>
    (hint_sq c e).const_mul (1 / 3 : ℝ))), Finset.sum_div]
  have hterm_e : ∀ e : Fin 17,
      (∫ X : Fin 3 → Fin 17 → ℝ, ∑ c : Fin 3, (1 / 3 : ℝ) * ((X c e) ^ 2 * Real.exp (-openBlockQuadAction X))) /
        openBlockZGauss = ∑ k : Fin 17, (openBlockV17 e k) ^ 2 / openBlockD17 k := fun e => by
    rw [integral_finsetSum Finset.univ (fun c _ => (hint_sq c e).const_mul (1 / 3 : ℝ)), Finset.sum_div]
    have hc_eq : ∀ c : Fin 3,
        (∫ X : Fin 3 → Fin 17 → ℝ, (1 / 3 : ℝ) * ((X c e) ^ 2 * Real.exp (-openBlockQuadAction X))) /
          openBlockZGauss = (1 / 3 : ℝ) * ∑ k : Fin 17, (openBlockV17 e k) ^ 2 / openBlockD17 k := fun c => by
      rw [integral_const_mul, mul_div_assoc]
      exact congrArg ((1 / 3 : ℝ) * ·) (hsingle c e)
    simp_rw [hc_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hterm_e]
  exact openBlock_tr_H17_inv_eq

end S3HaarJacobianAndMoments

-- ============================================================================
-- Section 2: `X ↦ -X` Symmetrization & Explicit `O(β⁻¹)` Small-Field Remainder
-- ============================================================================

section SmallFieldNonGaussianRemainder

/-- Upper bound `s3HaarJac r ≤ 1` for all `r : ℝ`. -/
lemma s3HaarJac_le_one (r : ℝ) : s3HaarJac r ≤ 1 := by
  unfold s3HaarJac
  by_cases hr : r = 0
  · simp [hr]
  · rw [if_neg hr]
    have hsin : |Real.sin r| ≤ |r| := Real.abs_sin_le_abs
    have hdiv : |Real.sin r / r| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr hr)]
      exact hsin
    have hsq : |Real.sin r / r| ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hdiv 2
    simpa [sq_abs] using hsq

/-- Elementary `cosh` lower bound: `1 ≤ (exp a + exp (-a)) / 2` for all `a : ℝ`. -/
lemma one_le_avg_exp_neg (a : ℝ) : 1 ≤ (Real.exp a + Real.exp (-a)) / 2 := by
  have hpos : 0 < Real.exp a := Real.exp_pos a
  have hinv : Real.exp (-a) = (Real.exp a)⁻¹ := Real.exp_neg a
  rw [hinv]
  have hsq : 0 ≤ (Real.exp a - 1) ^ 2 := sq_nonneg _
  have hmul : 2 * Real.exp a ≤ Real.exp a * Real.exp a + 1 := by nlinarith
  have hdiv : 2 ≤ Real.exp a + (Real.exp a)⁻¹ := by
    have := (div_le_div_iff_of_pos_right hpos).mpr hmul
    field_simp [hpos.ne'] at this ⊢
    linarith
  linarith

/-- Elementary `cosh` exponential bound: `(exp a + exp (-a)) / 2 ≤ exp |a|`. -/
lemma avg_exp_neg_le_exp_abs (a : ℝ) : (Real.exp a + Real.exp (-a)) / 2 ≤ Real.exp |a| := by
  have h1 : Real.exp a ≤ Real.exp |a| := Real.exp_le_exp.mpr (le_abs_self a)
  have h2 : Real.exp (-a) ≤ Real.exp |a| := Real.exp_le_exp.mpr (neg_le_abs a)
  linarith

/-- Elementary Gaussian domination of `cosh`: `(exp a + exp (-a)) / 2 ≤ exp (a^2 / 2)` for all `a : ℝ`. -/
lemma avg_exp_neg_le_exp_half_sq (a : ℝ) :
    (Real.exp a + Real.exp (-a)) / 2 ≤ Real.exp (a ^ 2 / 2) := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) by
    rcases le_total 0 a with ha | ha
    · exact hnonneg a ha
    · have h := hnonneg (-a) (by linarith)
      simpa [neg_neg, neg_sq, add_comm] using h
  intro t ht
  have hk : ∀ s : ℝ, 0 ≤ s → 0 ≤ (1 + s) - (1 - s) * Real.exp (2 * s) := fun s hs => by
    refine nonneg_of_hasDerivAt_Ici (f := fun x => (1 + x) - (1 - x) * Real.exp (2 * x))
      (f' := fun x => 1 - (1 - 2 * x) * Real.exp (2 * x)) (by norm_num) ?_ ?_ hs
    · intro x
      have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have h3 : HasDerivAt (fun y : ℝ => Real.exp (2 * y)) (Real.exp (2 * x) * 2) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).exp
      exact (h1.sub (h2.mul h3)).congr_deriv (by ring)
    · intro x _
      have hexp := Real.add_one_le_exp (-2 * x)
      have hmul : (1 - 2 * x) * Real.exp (2 * x) ≤ Real.exp (-2 * x) * Real.exp (2 * x) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      have hcancel : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by
        rw [← Real.exp_add]; simp
      linarith
  have hh : 0 ≤ 1 - Real.exp (-(t ^ 2 / 2)) * ((Real.exp t + Real.exp (-t)) / 2) := by
    refine nonneg_of_hasDerivAt_Ici
      (f := fun x => 1 - Real.exp (-(x ^ 2 / 2)) * ((Real.exp x + Real.exp (-x)) / 2))
      (f' := fun x => Real.exp (-(x ^ 2 / 2)) * (((1 + x) * Real.exp (-x) - (1 - x) * Real.exp x) / 2))
      (by norm_num) ?_ ?_ ht
    · intro x
      have h1 : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))
          (Real.exp (-(x ^ 2 / 2)) * (-x)) x := by
        have hsq : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
          have hd := ((hasDerivAt_pow 2 x).div_const (2 : ℝ)).neg
          exact hd.congr_deriv (by ring)
        exact hsq.exp
      have h2 : HasDerivAt (fun y : ℝ => (Real.exp y + Real.exp (-y)) / 2)
          ((Real.exp x - Real.exp (-x)) / 2) x := by
        have he1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
        have he2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_id x).neg.exp
        exact ((he1.add he2).div_const 2).congr_deriv (by ring)
      exact ((hasDerivAt_const x (1 : ℝ)).sub (h1.mul h2)).congr_deriv (by ring)
    · intro x hx
      refine mul_nonneg (Real.exp_pos _).le (div_nonneg ?_ (by norm_num))
      have hkx := hk x hx
      have hmul := mul_le_mul_of_nonneg_right hkx (Real.exp_pos (-x)).le
      have hsimp : ((1 + x) - (1 - x) * Real.exp (2 * x)) * Real.exp (-x) =
          (1 + x) * Real.exp (-x) - (1 - x) * Real.exp x := by
        rw [sub_mul, mul_assoc, ← Real.exp_add]
        congr 2; congr 1; ring
      linarith
  have hle : Real.exp (-(t ^ 2 / 2)) * ((Real.exp t + Real.exp (-t)) / 2) ≤ 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (t ^ 2 / 2)).le
  have hcancel : Real.exp (t ^ 2 / 2) * (Real.exp (-(t ^ 2 / 2)) * ((Real.exp t + Real.exp (-t)) / 2)) =
      (Real.exp t + Real.exp (-t)) / 2 := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  linarith

/-- Elementary bound `exp u ≤ 1 + 2 * u` for `0 ≤ u ≤ 1 / 2` (from `1 - u ≤ exp (-u)`). -/
lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos : 0 < 1 - u := by linarith
  have hmul : (1 - u) * Real.exp u ≤ 1 := by
    calc (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [← one_div, le_div_iff₀ hpos]; linarith
  have h3 : (1 - u)⁻¹ ≤ 1 + 2 * u := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  exact h2.trans h3

/-- Elementary bound `Real.exp 1 ≤ 4` (from `1/2 ≤ exp (-1/2)`). -/
lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    linarith
  have hsq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  rw [hsq]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- Total squared Euclidean norm `‖X‖₂² = ∑ c, ∑ i, (X c i)²` on `Fin 3 → Fin 17 → ℝ`. -/
def openBlockNormSq (X : Fin 3 → Fin 17 → ℝ) : ℝ :=
  ∑ c : Fin 3, ∑ i : Fin 17, (X c i) ^ 2

lemma openBlockNormSq_nonneg (X : Fin 3 → Fin 17 → ℝ) : 0 ≤ openBlockNormSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma openBlockNormSq_neg (X : Fin 3 → Fin 17 → ℝ) : openBlockNormSq (-X) = openBlockNormSq X := by
  unfold openBlockNormSq
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.neg_apply]

lemma continuous_openBlockNormSq : Continuous openBlockNormSq := by
  unfold openBlockNormSq
  exact continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_apply c)).pow 2

lemma vec3NormSq_link_le_openBlockNormSq (X : Fin 3 → Fin 17 → ℝ) (i : Fin 17) :
    vec3NormSq (fun c => X c i) ≤ openBlockNormSq X := by
  unfold vec3NormSq openBlockNormSq
  rw [Fin.sum_univ_three]
  have h0 : (X 0 i) ^ 2 ≤ ∑ j : Fin 17, (X 0 j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (X 0 j)) (Finset.mem_univ i)
  have h1 : (X 1 i) ^ 2 ≤ ∑ j : Fin 17, (X 1 j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (X 1 j)) (Finset.mem_univ i)
  have h2 : (X 2 i) ^ 2 ≤ ∑ j : Fin 17, (X 2 j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (X 2 j)) (Finset.mem_univ i)
  linarith

lemma sum_vec3NormSq_eq_openBlockNormSq (X : Fin 3 → Fin 17 → ℝ) :
    (∑ i : Fin 17, vec3NormSq (fun c => X c i)) = openBlockNormSq X := by
  unfold vec3NormSq openBlockNormSq
  rw [Fin.sum_univ_three, Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- Embedding of the 17 gauge-fixed physical link variables into all 32 links of `openBlock2x2x2x2`
    (axial maximal-tree links are set to `0`, physical cotree links carry `X · i`). -/
def openBlockLinkVec (X : Fin 3 → Fin 17 → ℝ) (e : Fin 32) : Fin 3 → ℝ :=
  fun c => ∑ i : Fin 17, if openBlockPhysEdge i = e then X c i else 0

lemma openBlockLinkVec_neg (X : Fin 3 → Fin 17 → ℝ) (e : Fin 32) :
    openBlockLinkVec (-X) e = -openBlockLinkVec X e := by
  funext c
  unfold openBlockLinkVec
  simp only [Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma openBlockLinkVec_phys (X : Fin 3 → Fin 17 → ℝ) (i : Fin 17) :
    openBlockLinkVec X (openBlockPhysEdge i) = fun c => X c i := by
  funext c
  unfold openBlockLinkVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : openBlockPhysEdge j ≠ openBlockPhysEdge i := fun h => hji (openBlockPhysEdge.injective h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma openBlockLinkVec_norm_le {X : Fin 3 → Fin 17 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hX : ∀ i : Fin 17, vec3Norm (fun c => X c i) ≤ M) (e : Fin 32) :
    vec3Norm (openBlockLinkVec X e) ≤ M := by
  by_cases ht : isOpenBlockTreeEdge e = false
  · rcases openBlockPhysEdge_surj_cotree e ht with ⟨i, rfl⟩
    rw [openBlockLinkVec_phys]
    exact hX i
  · have hzero : openBlockLinkVec X e = 0 := by
      funext c
      unfold openBlockLinkVec
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : openBlockPhysEdge i ≠ e := by
        intro h; rw [← h] at ht; exact ht (openBlockPhysEdge_is_cotree i)
      simp [hne]
    rw [hzero]
    have h0 : vec3Norm (0 : Fin 3 → ℝ) = 0 := by
      unfold vec3Norm vec3NormSq; simp
    linarith

lemma openBlockLinkVec_norm_le_sqrt (X : Fin 3 → Fin 17 → ℝ) (e : Fin 32) :
    vec3Norm (openBlockLinkVec X e) ≤ Real.sqrt (openBlockNormSq X) := by
  refine openBlockLinkVec_norm_le (Real.sqrt_nonneg _) (fun i => ?_) e
  unfold vec3Norm
  exact Real.sqrt_le_sqrt (vec3NormSq_link_le_openBlockNormSq X i)

/-- Exact identification of the 4-link linearized plaquette curvature `plaqLinearCurv` on
    `openBlock2x2x2x2` with `openBlockD1Phys *ᵥ (X c)`. -/
lemma plaqLinearCurv_openBlock_eq (X : Fin 3 → Fin 17 → ℝ) (p : Fin 24) (c : Fin 3) :
    plaqLinearCurv
      (openBlockLinkVec X (openBlockPlaqEdges p 0))
      (openBlockLinkVec X (openBlockPlaqEdges p 1))
      (openBlockLinkVec X (openBlockPlaqEdges p 2))
      (openBlockLinkVec X (openBlockPlaqEdges p 3)) c =
      openBlockD1Phys.mulVec (X c) p := by
  unfold plaqLinearCurv openBlockLinkVec
  simp only [Matrix.mulVec, dotProduct, openBlockD1Phys_eq_cast,
    openBlockD1PhysInt, Fin.sum_univ_four]
  simp only [openBlockPlaqSigns, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  have h3 : ¬ ((3 : Fin 4).val < 2) := by decide
  simp only [show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
    show ¬ ((2 : ℕ) < 2) by decide, h3]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h0 : openBlockPlaqEdges p 0 = openBlockPhysEdge i <;>
  by_cases h1 : openBlockPlaqEdges p 1 = openBlockPhysEdge i <;>
  by_cases h2 : openBlockPlaqEdges p 2 = openBlockPhysEdge i <;>
  by_cases h3' : openBlockPlaqEdges p 3 = openBlockPhysEdge i <;>
  simp [h0, h1, h2, h3', eq_comm] <;> ring

/-- Exact identity `openBlockQuadAction X = ∑ p, (1/2) * ‖F_lin,p(X)‖²`. -/
lemma openBlockQuadAction_eq_sum_plaqLinearCurv (X : Fin 3 → Fin 17 → ℝ) :
    openBlockQuadAction X =
      ∑ p : Fin 24, (1 / 2 : ℝ) * vec3NormSq (plaqLinearCurv
        (openBlockLinkVec X (openBlockPlaqEdges p 0))
        (openBlockLinkVec X (openBlockPlaqEdges p 1))
        (openBlockLinkVec X (openBlockPlaqEdges p 2))
        (openBlockLinkVec X (openBlockPlaqEdges p 3))) := by
  unfold openBlockQuadAction
  rw [Finset.mul_sum]
  have h1 : ∀ c : Fin 3,
      dotProduct (X c) (openBlockHessian17.mulVec (X c)) =
        ∑ p : Fin 24, (openBlockD1Phys.mulVec (X c) p) ^ 2 := fun c => by
    calc dotProduct (X c) (openBlockHessian17.mulVec (X c))
        = dotProduct (X c) (openBlockD1Physᵀ.mulVec (openBlockD1Phys.mulVec (X c))) := by
          rw [mulVec_mulVec]; rfl
      _ = dotProduct (vecMul (X c) openBlockD1Physᵀ) (openBlockD1Phys.mulVec (X c)) := by
          rw [dotProduct_mulVec]
      _ = dotProduct (openBlockD1Phys.mulVec (X c)) (openBlockD1Phys.mulVec (X c)) := by
          rw [vecMul_transpose]
      _ = ∑ p : Fin 24, (openBlockD1Phys.mulVec (X c) p) ^ 2 := by simp [dotProduct, sq]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum, Fin.sum_univ_three]
  unfold vec3NormSq
  simp_rw [plaqLinearCurv_openBlock_eq]

/-- Coercivity lower bound `(6 / 179) * openBlockNormSq X ≤ openBlockQuadAction X`. -/
lemma openBlockQuadAction_ge_normSq (X : Fin 3 → Fin 17 → ℝ) :
    (6 / 179 : ℝ) * openBlockNormSq X ≤ openBlockQuadAction X := by
  have hcoerc := openBlockHessian17_su2_coercivity X
  have hquad : openBlockQuadAction X =
      (1 / 2 : ℝ) * ∑ c : Fin 3, ∑ p : Fin 24, (openBlockD1Phys.mulVec (X c) p) ^ 2 := by
    rw [openBlockQuadAction_eq_sum_plaqLinearCurv, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fin.sum_univ_three]
    unfold vec3NormSq
    simp_rw [plaqLinearCurv_openBlock_eq]
  rw [hquad]
  unfold openBlockNormSq
  linarith

lemma openBlockQuadAction_nonneg (X : Fin 3 → Fin 17 → ℝ) : 0 ≤ openBlockQuadAction X := by
  linarith [openBlockQuadAction_ge_normSq X, openBlockNormSq_nonneg X]

lemma openBlockQuadAction_neg (X : Fin 3 → Fin 17 → ℝ) :
    openBlockQuadAction (-X) = openBlockQuadAction X := by
  unfold openBlockQuadAction
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  have hneg : (-X) c = -(X c) := rfl
  rw [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- Scaled `su(2)` link field `β^(-1/2) * X_e` on edge `k` of plaquette `p`. -/
def openBlockPlaqA (β : ℝ) (X : Fin 3 → Fin 17 → ℝ) (p : Fin 24) (k : Fin 4) : Fin 3 → ℝ :=
  fun c => β ^ (-(1 / 2 : ℝ)) * openBlockLinkVec X (openBlockPlaqEdges p k) c

/-- Exact 4-link `SU(2)` Wilson action on `openBlock2x2x2x2` in rescaled coordinates `A = β^(-1/2) X`. -/
def openBlockWilsonAction (β : ℝ) (X : Fin 3 → Fin 17 → ℝ) : ℝ :=
  ∑ p : Fin 24, β * (1 - halfTr (plaqHolonomy
    (openBlockPlaqA β X p 0) (openBlockPlaqA β X p 1)
    (openBlockPlaqA β X p 2) (openBlockPlaqA β X p 3)))

/-- Exact 3-gluon cubic BCH action `S₃(X) = ∑_p ⟨F_lin,p(X), F_comm,p(X)⟩` on `openBlock2x2x2x2`. -/
def openBlockCubicAction (X : Fin 3 → Fin 17 → ℝ) : ℝ :=
  ∑ p : Fin 24, vec3Dot
    (plaqLinearCurv
      (openBlockLinkVec X (openBlockPlaqEdges p 0))
      (openBlockLinkVec X (openBlockPlaqEdges p 1))
      (openBlockLinkVec X (openBlockPlaqEdges p 2))
      (openBlockLinkVec X (openBlockPlaqEdges p 3)))
    (plaqCommCurv
      (openBlockLinkVec X (openBlockPlaqEdges p 0))
      (openBlockLinkVec X (openBlockPlaqEdges p 1))
      (openBlockLinkVec X (openBlockPlaqEdges p 2))
      (openBlockLinkVec X (openBlockPlaqEdges p 3)))

/-- Exact oddness of the 3-gluon cubic action under `X ↦ -X`. -/
lemma openBlockCubicAction_neg (X : Fin 3 → Fin 17 → ℝ) :
    openBlockCubicAction (-X) = -openBlockCubicAction X := by
  unfold openBlockCubicAction
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [openBlockLinkVec_neg]
  have hlin : ∀ A₁ A₂ A₃ A₄ : Fin 3 → ℝ,
      plaqLinearCurv (-A₁) (-A₂) (-A₃) (-A₄) = -plaqLinearCurv A₁ A₂ A₃ A₄ := fun A₁ A₂ A₃ A₄ => by
    funext c; unfold plaqLinearCurv; simp only [Pi.neg_apply]; ring
  have hcomm : ∀ A₁ A₂ A₃ A₄ : Fin 3 → ℝ,
      plaqCommCurv (-A₁) (-A₂) (-A₃) (-A₄) = plaqCommCurv A₁ A₂ A₃ A₄ := fun A₁ A₂ A₃ A₄ => by
    funext c; fin_cases c <;> simp [plaqCommCurv, su2Bracket, vec3Cross] <;> ring
  rw [hlin, hcomm]
  unfold vec3Dot
  simp only [Pi.neg_apply]
  ring

/-- Exact 17-link `S³` Haar-measure Jacobian product on `openBlock2x2x2x2` at coupling `β`. -/
def openBlockHaarJac (β : ℝ) (X : Fin 3 → Fin 17 → ℝ) : ℝ :=
  ∏ i : Fin 17, s3HaarJac (β ^ (-(1 / 2 : ℝ)) * vec3Norm (fun c => X c i))

lemma openBlockHaarJac_neg (β : ℝ) (X : Fin 3 → Fin 17 → ℝ) :
    openBlockHaarJac β (-X) = openBlockHaarJac β X := by
  unfold openBlockHaarJac
  refine Finset.prod_congr rfl fun i _ => ?_
  have hv : (fun c : Fin 3 => (-X) c i) = -(fun c : Fin 3 => X c i) := rfl
  rw [hv, vec3Norm_neg]

lemma openBlockHaarJac_nonneg (β : ℝ) (X : Fin 3 → Fin 17 → ℝ) :
    0 ≤ openBlockHaarJac β X :=
  Finset.prod_nonneg fun _ _ => s3HaarJac_nonneg _

lemma openBlockHaarJac_le_one (β : ℝ) (X : Fin 3 → Fin 17 → ℝ) :
    openBlockHaarJac β X ≤ 1 :=
  Finset.prod_le_one (fun _ _ => s3HaarJac_nonneg _) (fun _ _ => s3HaarJac_le_one _)

/-- Small-field domain `Ω_SF(β) = {X | ∀ i : Fin 17, ‖X_i‖ ≤ β^(1/6)}`. -/
def openBlockSF (β : ℝ) : Set (Fin 3 → Fin 17 → ℝ) :=
  {X | ∀ i : Fin 17, vec3Norm (fun c => X c i) ≤ β ^ (1 / 6 : ℝ)}

lemma openBlockSF_neg (β : ℝ) (X : Fin 3 → Fin 17 → ℝ) :
    -X ∈ openBlockSF β ↔ X ∈ openBlockSF β := by
  unfold openBlockSF
  simp only [Set.mem_setOf_eq]
  refine forall_congr' fun i => ?_
  have hv : (fun c : Fin 3 => (-X) c i) = -(fun c : Fin 3 => X c i) := rfl
  rw [hv, vec3Norm_neg]

lemma measurableSet_openBlockSF (β : ℝ) : MeasurableSet (openBlockSF β) := by
  have h : openBlockSF β = ⋂ i : Fin 17, {X : Fin 3 → Fin 17 → ℝ | vec3Norm (fun c => X c i) ≤ β ^ (1 / 6 : ℝ)} := by
    ext X; simp [openBlockSF]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  have hcont : Continuous (fun X : Fin 3 → Fin 17 → ℝ => vec3Norm (fun c => X c i)) := by
    unfold vec3Norm vec3NormSq
    have hcoord : ∀ c : Fin 3, Continuous (fun X : Fin 3 → Fin 17 → ℝ => X c i) := fun c =>
      (continuous_apply i).comp (continuous_apply c)
    exact Real.continuous_sqrt.comp ((((hcoord 0).pow 2).add ((hcoord 1).pow 2)).add ((hcoord 2).pow 2))
  exact isClosed_le hcont continuous_const |>.measurableSet

/-- Exact small-field non-Gaussian partition function `Z_SF(β)` on `openBlock2x2x2x2`
    including both the exact 4-link `SU(2)` Wilson action and the exact 17-link `S³` Haar Jacobian. -/
def openBlockZSF (β : ℝ) : ℝ :=
  ∫ X in openBlockSF β, openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X)

-- Exact quartic action remainder, cubic bounds, and Haar lower bound on `openBlockSF β`

lemma openBlock_wilsonAction_quartic_bound {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M)
    {X : Fin 3 → Fin 17 → ℝ} (hX : ∀ i : Fin 17, vec3Norm (fun c => X c i) ≤ M) :
    |openBlockWilsonAction β X - (openBlockQuadAction X + β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction X)| ≤
      (2128 / 3 : ℝ) * M ^ 4 / β := by
  have hs_pos : 0 < β ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hβ _
  have hs2 : (β ^ (-(1 / 2 : ℝ))) ^ 2 = β⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
    norm_num [Real.rpow_neg_one]
  have hs3 : (β ^ (-(1 / 2 : ℝ))) ^ 3 = β⁻¹ * β ^ (-(1 / 2 : ℝ)) := by
    rw [pow_succ, hs2]
  have hs4 : (β ^ (-(1 / 2 : ℝ))) ^ 4 = β⁻¹ * β⁻¹ := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hs2]
  have hplaq : ∀ p : Fin 24,
      |β * (1 - halfTr (plaqHolonomy (openBlockPlaqA β X p 0) (openBlockPlaqA β X p 1)
          (openBlockPlaqA β X p 2) (openBlockPlaqA β X p 3))) -
        ((1 / 2 : ℝ) * vec3NormSq (plaqLinearCurv
          (openBlockLinkVec X (openBlockPlaqEdges p 0))
          (openBlockLinkVec X (openBlockPlaqEdges p 1))
          (openBlockLinkVec X (openBlockPlaqEdges p 2))
          (openBlockLinkVec X (openBlockPlaqEdges p 3))) +
          β ^ (-(1 / 2 : ℝ)) * vec3Dot
            (plaqLinearCurv
              (openBlockLinkVec X (openBlockPlaqEdges p 0))
              (openBlockLinkVec X (openBlockPlaqEdges p 1))
              (openBlockLinkVec X (openBlockPlaqEdges p 2))
              (openBlockLinkVec X (openBlockPlaqEdges p 3)))
            (plaqCommCurv
              (openBlockLinkVec X (openBlockPlaqEdges p 0))
              (openBlockLinkVec X (openBlockPlaqEdges p 1))
              (openBlockLinkVec X (openBlockPlaqEdges p 2))
              (openBlockLinkVec X (openBlockPlaqEdges p 3))))| ≤
        (266 / 9 : ℝ) * M ^ 4 / β := fun p => by
    have hnorm : ∀ k : Fin 4, vec3Norm (openBlockPlaqA β X p k) ≤ β ^ (-(1 / 2 : ℝ)) * M := fun k => by
      unfold openBlockPlaqA
      rw [vec3Norm_smul, abs_of_pos hs_pos]
      exact mul_le_mul_of_nonneg_left (openBlockLinkVec_norm_le hM hX _) hs_pos.le
    have hq := fourLink_plaq_quartic_remainder_bound (hnorm 0) (hnorm 1) (hnorm 2) (hnorm 3)
    unfold plaqQuarticRemainder at hq
    have hlin_s : plaqLinearCurv (openBlockPlaqA β X p 0) (openBlockPlaqA β X p 1)
        (openBlockPlaqA β X p 2) (openBlockPlaqA β X p 3) =
        fun c => β ^ (-(1 / 2 : ℝ)) * plaqLinearCurv
          (openBlockLinkVec X (openBlockPlaqEdges p 0))
          (openBlockLinkVec X (openBlockPlaqEdges p 1))
          (openBlockLinkVec X (openBlockPlaqEdges p 2))
          (openBlockLinkVec X (openBlockPlaqEdges p 3)) c := by
      funext c; unfold plaqLinearCurv openBlockPlaqA; ring
    have hcomm_s : plaqCommCurv (openBlockPlaqA β X p 0) (openBlockPlaqA β X p 1)
        (openBlockPlaqA β X p 2) (openBlockPlaqA β X p 3) =
        fun c => (β ^ (-(1 / 2 : ℝ))) ^ 2 * plaqCommCurv
          (openBlockLinkVec X (openBlockPlaqEdges p 0))
          (openBlockLinkVec X (openBlockPlaqEdges p 1))
          (openBlockLinkVec X (openBlockPlaqEdges p 2))
          (openBlockLinkVec X (openBlockPlaqEdges p 3)) c := by
      funext c; fin_cases c <;> simp [plaqCommCurv, su2Bracket, vec3Cross, openBlockPlaqA] <;> ring
    have hnsq : vec3NormSq (plaqLinearCurv (openBlockPlaqA β X p 0) (openBlockPlaqA β X p 1)
        (openBlockPlaqA β X p 2) (openBlockPlaqA β X p 3)) =
        β⁻¹ * vec3NormSq (plaqLinearCurv
          (openBlockLinkVec X (openBlockPlaqEdges p 0))
          (openBlockLinkVec X (openBlockPlaqEdges p 1))
          (openBlockLinkVec X (openBlockPlaqEdges p 2))
          (openBlockLinkVec X (openBlockPlaqEdges p 3))) := by
      rw [hlin_s]; unfold vec3NormSq; rw [← hs2]; ring
    have hdot : vec3Dot (plaqLinearCurv (openBlockPlaqA β X p 0) (openBlockPlaqA β X p 1)
        (openBlockPlaqA β X p 2) (openBlockPlaqA β X p 3))
        (plaqCommCurv (openBlockPlaqA β X p 0) (openBlockPlaqA β X p 1)
        (openBlockPlaqA β X p 2) (openBlockPlaqA β X p 3)) =
        β⁻¹ * β ^ (-(1 / 2 : ℝ)) * vec3Dot
          (plaqLinearCurv
            (openBlockLinkVec X (openBlockPlaqEdges p 0))
            (openBlockLinkVec X (openBlockPlaqEdges p 1))
            (openBlockLinkVec X (openBlockPlaqEdges p 2))
            (openBlockLinkVec X (openBlockPlaqEdges p 3)))
          (plaqCommCurv
            (openBlockLinkVec X (openBlockPlaqEdges p 0))
            (openBlockLinkVec X (openBlockPlaqEdges p 1))
            (openBlockLinkVec X (openBlockPlaqEdges p 2))
            (openBlockLinkVec X (openBlockPlaqEdges p 3))) := by
      rw [hlin_s, hcomm_s]; unfold vec3Dot; rw [← hs3]; ring
    have hmul : |β * (1 - halfTr (plaqHolonomy (openBlockPlaqA β X p 0) (openBlockPlaqA β X p 1)
          (openBlockPlaqA β X p 2) (openBlockPlaqA β X p 3)) -
          (1 / 2 * vec3NormSq (plaqLinearCurv (openBlockPlaqA β X p 0) (openBlockPlaqA β X p 1)
            (openBlockPlaqA β X p 2) (openBlockPlaqA β X p 3)) +
          vec3Dot (plaqLinearCurv (openBlockPlaqA β X p 0) (openBlockPlaqA β X p 1)
            (openBlockPlaqA β X p 2) (openBlockPlaqA β X p 3))
            (plaqCommCurv (openBlockPlaqA β X p 0) (openBlockPlaqA β X p 1)
            (openBlockPlaqA β X p 2) (openBlockPlaqA β X p 3))))| ≤
        β * ((266 / 9 : ℝ) * (β ^ (-(1 / 2 : ℝ)) * M) ^ 4) := by
      rw [abs_mul, abs_of_pos hβ]
      exact mul_le_mul_of_nonneg_left hq hβ.le
    rw [hnsq, hdot] at hmul
    have hβne : β ≠ 0 := hβ.ne'
    have hlhs : β * (1 - halfTr (plaqHolonomy (openBlockPlaqA β X p 0) (openBlockPlaqA β X p 1)
        (openBlockPlaqA β X p 2) (openBlockPlaqA β X p 3)) -
        (1 / 2 * (β⁻¹ * vec3NormSq (plaqLinearCurv
          (openBlockLinkVec X (openBlockPlaqEdges p 0))
          (openBlockLinkVec X (openBlockPlaqEdges p 1))
          (openBlockLinkVec X (openBlockPlaqEdges p 2))
          (openBlockLinkVec X (openBlockPlaqEdges p 3)))) +
        β⁻¹ * β ^ (-(1 / 2 : ℝ)) * vec3Dot
          (plaqLinearCurv
            (openBlockLinkVec X (openBlockPlaqEdges p 0))
            (openBlockLinkVec X (openBlockPlaqEdges p 1))
            (openBlockLinkVec X (openBlockPlaqEdges p 2))
            (openBlockLinkVec X (openBlockPlaqEdges p 3)))
          (plaqCommCurv
            (openBlockLinkVec X (openBlockPlaqEdges p 0))
            (openBlockLinkVec X (openBlockPlaqEdges p 1))
            (openBlockLinkVec X (openBlockPlaqEdges p 2))
            (openBlockLinkVec X (openBlockPlaqEdges p 3))))) =
      β * (1 - halfTr (plaqHolonomy (openBlockPlaqA β X p 0) (openBlockPlaqA β X p 1)
        (openBlockPlaqA β X p 2) (openBlockPlaqA β X p 3))) -
        ((1 / 2 : ℝ) * vec3NormSq (plaqLinearCurv
          (openBlockLinkVec X (openBlockPlaqEdges p 0))
          (openBlockLinkVec X (openBlockPlaqEdges p 1))
          (openBlockLinkVec X (openBlockPlaqEdges p 2))
          (openBlockLinkVec X (openBlockPlaqEdges p 3))) +
          β ^ (-(1 / 2 : ℝ)) * vec3Dot
            (plaqLinearCurv
              (openBlockLinkVec X (openBlockPlaqEdges p 0))
              (openBlockLinkVec X (openBlockPlaqEdges p 1))
              (openBlockLinkVec X (openBlockPlaqEdges p 2))
              (openBlockLinkVec X (openBlockPlaqEdges p 3)))
            (plaqCommCurv
              (openBlockLinkVec X (openBlockPlaqEdges p 0))
              (openBlockLinkVec X (openBlockPlaqEdges p 1))
              (openBlockLinkVec X (openBlockPlaqEdges p 2))
              (openBlockLinkVec X (openBlockPlaqEdges p 3)))) := by
      field_simp [hβne]
    have hrhs : β * ((266 / 9 : ℝ) * (β ^ (-(1 / 2 : ℝ)) * M) ^ 4) = (266 / 9 : ℝ) * M ^ 4 / β := by
      rw [mul_pow, hs4]; field_simp [hβne]
    rw [hlhs, hrhs] at hmul
    exact hmul
  unfold openBlockWilsonAction openBlockCubicAction
  rw [openBlockQuadAction_eq_sum_plaqLinearCurv, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  calc |∑ p : Fin 24, _|
      ≤ ∑ p : Fin 24, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Fin 24, (266 / 9 : ℝ) * M ^ 4 / β := Finset.sum_le_sum fun p _ => hplaq p
    _ = (2128 / 3 : ℝ) * M ^ 4 / β := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Pointwise cubic-squared bound: `(openBlockCubicAction X)^2 ≤ 9216 * (openBlockNormSq X)^3`. -/
lemma openBlockCubicAction_sq_le (X : Fin 3 → Fin 17 → ℝ) :
    (openBlockCubicAction X) ^ 2 ≤ 9216 * (openBlockNormSq X) ^ 3 := by
  have habs : |openBlockCubicAction X| ≤ 96 * (Real.sqrt (openBlockNormSq X)) ^ 3 := by
    unfold openBlockCubicAction
    calc |∑ p : Fin 24, _|
        ≤ ∑ p : Fin 24, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Fin 24, 4 * (Real.sqrt (openBlockNormSq X)) ^ 3 :=
          Finset.sum_le_sum fun p _ =>
            abs_vec3Dot_plaqLinearCurv_plaqCommCurv_le
              (openBlockLinkVec_norm_le_sqrt X _) (openBlockLinkVec_norm_le_sqrt X _)
              (openBlockLinkVec_norm_le_sqrt X _) (openBlockLinkVec_norm_le_sqrt X _)
      _ = 96 * (Real.sqrt (openBlockNormSq X)) ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsq : |openBlockCubicAction X| ^ 2 ≤ (96 * (Real.sqrt (openBlockNormSq X)) ^ 3) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs] at hsq
  have hpow : ((Real.sqrt (openBlockNormSq X)) ^ 3) ^ 2 = (openBlockNormSq X) ^ 3 := by
    rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (openBlockNormSq_nonneg X)]
  calc (openBlockCubicAction X) ^ 2
      ≤ (96 * (Real.sqrt (openBlockNormSq X)) ^ 3) ^ 2 := hsq
    _ = 9216 * ((Real.sqrt (openBlockNormSq X)) ^ 3) ^ 2 := by ring
    _ = 9216 * (openBlockNormSq X) ^ 3 := by rw [hpow]

/-- Young's inequality bound on the cubic action:
    `β^(-1/2) * |S₃(X)| ≤ (1 / 2) * S₂(X) + (864 / β) * M^4`. -/
lemma openBlock_cubic_young_bound {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M)
    {X : Fin 3 → Fin 17 → ℝ} (hX : ∀ i : Fin 17, vec3Norm (fun c => X c i) ≤ M) :
    β ^ (-(1 / 2 : ℝ)) * |openBlockCubicAction X| ≤
      (1 / 2 : ℝ) * openBlockQuadAction X + (864 / β) * M ^ 4 := by
  have hs_pos : 0 < β ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hβ _
  have hs2 : (β ^ (-(1 / 2 : ℝ))) ^ 2 = β⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
    norm_num [Real.rpow_neg_one]
  have hplaq : ∀ p : Fin 24,
      β ^ (-(1 / 2 : ℝ)) * |vec3Dot
        (plaqLinearCurv
          (openBlockLinkVec X (openBlockPlaqEdges p 0))
          (openBlockLinkVec X (openBlockPlaqEdges p 1))
          (openBlockLinkVec X (openBlockPlaqEdges p 2))
          (openBlockLinkVec X (openBlockPlaqEdges p 3)))
        (plaqCommCurv
          (openBlockLinkVec X (openBlockPlaqEdges p 0))
          (openBlockLinkVec X (openBlockPlaqEdges p 1))
          (openBlockLinkVec X (openBlockPlaqEdges p 2))
          (openBlockLinkVec X (openBlockPlaqEdges p 3)))| ≤
      (1 / 4 : ℝ) * vec3NormSq (plaqLinearCurv
          (openBlockLinkVec X (openBlockPlaqEdges p 0))
          (openBlockLinkVec X (openBlockPlaqEdges p 1))
          (openBlockLinkVec X (openBlockPlaqEdges p 2))
          (openBlockLinkVec X (openBlockPlaqEdges p 3))) + (36 / β) * M ^ 4 := fun p => by
    set Flin := plaqLinearCurv
      (openBlockLinkVec X (openBlockPlaqEdges p 0))
      (openBlockLinkVec X (openBlockPlaqEdges p 1))
      (openBlockLinkVec X (openBlockPlaqEdges p 2))
      (openBlockLinkVec X (openBlockPlaqEdges p 3))
    set Fcomm := plaqCommCurv
      (openBlockLinkVec X (openBlockPlaqEdges p 0))
      (openBlockLinkVec X (openBlockPlaqEdges p 1))
      (openBlockLinkVec X (openBlockPlaqEdges p 2))
      (openBlockLinkVec X (openBlockPlaqEdges p 3))
    have hcs : |vec3Dot Flin Fcomm| ≤ vec3Norm Flin * vec3Norm Fcomm :=
      abs_vec3Dot_le Flin Fcomm
    have hcomm : vec3Norm Fcomm ≤ 6 * M ^ 2 :=
      plaqCommCurv_norm_le
        (openBlockLinkVec_norm_le hM hX _) (openBlockLinkVec_norm_le hM hX _)
        (openBlockLinkVec_norm_le hM hX _) (openBlockLinkVec_norm_le hM hX _)
    have h1 : β ^ (-(1 / 2 : ℝ)) * |vec3Dot Flin Fcomm| ≤
        vec3Norm Flin * (6 * β ^ (-(1 / 2 : ℝ)) * M ^ 2) := by
      calc β ^ (-(1 / 2 : ℝ)) * |vec3Dot Flin Fcomm|
          ≤ β ^ (-(1 / 2 : ℝ)) * (vec3Norm Flin * vec3Norm Fcomm) :=
            mul_le_mul_of_nonneg_left hcs hs_pos.le
        _ ≤ β ^ (-(1 / 2 : ℝ)) * (vec3Norm Flin * (6 * M ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomm (Real.sqrt_nonneg _)) hs_pos.le
        _ = vec3Norm Flin * (6 * β ^ (-(1 / 2 : ℝ)) * M ^ 2) := by ring
    have hyoung : vec3Norm Flin * (6 * β ^ (-(1 / 2 : ℝ)) * M ^ 2) ≤
        (1 / 4 : ℝ) * (vec3Norm Flin) ^ 2 + (6 * β ^ (-(1 / 2 : ℝ)) * M ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * vec3Norm Flin - 6 * β ^ (-(1 / 2 : ℝ)) * M ^ 2)]
    have hsq_lin : (vec3Norm Flin) ^ 2 = vec3NormSq Flin := Real.sq_sqrt (vec3NormSq_nonneg Flin)
    have hsq_r : (6 * β ^ (-(1 / 2 : ℝ)) * M ^ 2) ^ 2 = (36 / β) * M ^ 4 := by
      calc (6 * β ^ (-(1 / 2 : ℝ)) * M ^ 2) ^ 2
          = 36 * (β ^ (-(1 / 2 : ℝ))) ^ 2 * M ^ 4 := by ring
        _ = 36 * β⁻¹ * M ^ 4 := by rw [hs2]
        _ = (36 / β) * M ^ 4 := by ring
    linarith
  calc β ^ (-(1 / 2 : ℝ)) * |openBlockCubicAction X|
      ≤ β ^ (-(1 / 2 : ℝ)) * ∑ p : Fin 24, |_| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hs_pos.le
    _ = ∑ p : Fin 24, β ^ (-(1 / 2 : ℝ)) * |_| := Finset.mul_sum _ _ _
    _ ≤ ∑ p : Fin 24, ((1 / 4 : ℝ) * vec3NormSq (plaqLinearCurv
          (openBlockLinkVec X (openBlockPlaqEdges p 0))
          (openBlockLinkVec X (openBlockPlaqEdges p 1))
          (openBlockLinkVec X (openBlockPlaqEdges p 2))
          (openBlockLinkVec X (openBlockPlaqEdges p 3))) + (36 / β) * M ^ 4) :=
        Finset.sum_le_sum fun p _ => hplaq p
    _ = (1 / 2 : ℝ) * openBlockQuadAction X + (864 / β) * M ^ 4 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, openBlockQuadAction_eq_sum_plaqLinearCurv, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun p _ => by ring
        · ring

/-- Lower bound on the 17-link `S³` Haar Jacobian on `openBlockSF β` (for `β ≥ 1`):
    `exp (-(4 / (9 * β)) * openBlockNormSq X) ≤ openBlockHaarJac β X`. -/
lemma openBlockHaarJac_ge_exp_on_SF {β : ℝ} (hβ : 1 ≤ β) {X : Fin 3 → Fin 17 → ℝ}
    (hX : X ∈ openBlockSF β) :
    Real.exp (-(4 / (9 * β)) * openBlockNormSq X) ≤ openBlockHaarJac β X := by
  have hβ_pos : 0 < β := by linarith
  have hs_pos : 0 < β ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hβ_pos _
  have hs2 : (β ^ (-(1 / 2 : ℝ))) ^ 2 = β⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
    norm_num [Real.rpow_neg_one]
  have hlink : ∀ i : Fin 17,
      Real.exp (-(4 / (9 * β)) * vec3NormSq (fun c => X c i)) ≤
        s3HaarJac (β ^ (-(1 / 2 : ℝ)) * vec3Norm (fun c => X c i)) := fun i => by
    set r : ℝ := β ^ (-(1 / 2 : ℝ)) * vec3Norm (fun c => X c i)
    have hr0 : 0 ≤ r := mul_nonneg hs_pos.le (Real.sqrt_nonneg _)
    have hr_le1 : r ≤ 1 := by
      have hi := hX i
      have hmul : r ≤ β ^ (-(1 / 2 : ℝ)) * β ^ (1 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_left hi hs_pos.le
      have hpow : β ^ (-(1 / 2 : ℝ)) * β ^ (1 / 6 : ℝ) = β ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add hβ_pos]; congr 1; norm_num
      have hle : β ^ (-(1 / 3 : ℝ)) ≤ 1 := by
        have := Real.rpow_le_rpow_of_exponent_le hβ (show -(1 / 3 : ℝ) ≤ 0 by norm_num)
        simpa using this
      linarith
    have hr2_le1 : r ^ 2 ≤ 1 := by nlinarith
    have hr2 : r ^ 2 ≤ 3 / 2 := by linarith
    rcases s3_haar_log_jacobian_bound hr0 hr2 with ⟨hpos, hlog⟩
    have hlog_lo : -(r ^ 2 / 3 + r ^ 4 / 9) ≤ Real.log (s3HaarJac r) := by
      have := (abs_le.mp hlog).1; linarith
    have hr4_le : r ^ 4 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
    have hsq_eq : r ^ 2 = vec3NormSq (fun c => X c i) / β := by
      dsimp only [r]; unfold vec3Norm
      rw [mul_pow, hs2, Real.sq_sqrt (vec3NormSq_nonneg _), inv_mul_eq_div]
    have hexp_le : -(4 / (9 * β)) * vec3NormSq (fun c => X c i) ≤ Real.log (s3HaarJac r) := by
      rw [hsq_eq] at hlog_lo hr4_le
      have h49 : -(4 / (9 * β)) * vec3NormSq (fun c => X c i) =
          -(vec3NormSq (fun c => X c i) / β / 3 + vec3NormSq (fun c => X c i) / β / 9) := by ring
      linarith
    calc Real.exp (-(4 / (9 * β)) * vec3NormSq (fun c => X c i))
        ≤ Real.exp (Real.log (s3HaarJac r)) := Real.exp_le_exp.mpr hexp_le
      _ = s3HaarJac r := Real.exp_log hpos
  calc Real.exp (-(4 / (9 * β)) * openBlockNormSq X)
      = Real.exp (∑ i : Fin 17, -(4 / (9 * β)) * vec3NormSq (fun c => X c i)) := by
          rw [← Finset.mul_sum, sum_vec3NormSq_eq_openBlockNormSq]
    _ = ∏ i : Fin 17, Real.exp (-(4 / (9 * β)) * vec3NormSq (fun c => X c i)) := Real.exp_sum _ _
    _ ≤ ∏ i : Fin 17, s3HaarJac (β ^ (-(1 / 2 : ℝ)) * vec3Norm (fun c => X c i)) :=
        Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) (fun i _ => hlink i)

-- Gaussian moments & exact exponential moment `E_γ[exp((3/4) S₂)] = 2^51`

lemma sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

lemma sum_cube_le_card_sq_mul_sum_cube {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ 3 ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, (f i) ^ 3 := by
  by_cases hs : s = ∅
  · subst hs; simp
  · have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs).card_pos
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ 3) := convexOn_pow 3
    have hmem : ∀ i ∈ s, f i ∈ Set.Ici (0 : ℝ) := fun i hi => hf i hi
    have hj := hconv.map_sum_le (t := s) (w := fun _ => (1 : ℝ) / s.card) (p := f)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hpos.ne'])
      hmem
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (pow_nonneg hpos.le 3)
    have hne : (s.card : ℝ) ≠ 0 := hpos.ne'
    have hlhs : (s.card : ℝ) ^ 3 * ((1 / (s.card : ℝ)) * ∑ i ∈ s, f i) ^ 3 = (∑ i ∈ s, f i) ^ 3 := by
      rw [mul_pow]; field_simp [hne]
    have hrhs : (s.card : ℝ) ^ 3 * ((1 / (s.card : ℝ)) * ∑ i ∈ s, (f i) ^ 3) =
        (s.card : ℝ) ^ 2 * ∑ i ∈ s, (f i) ^ 3 := by
      field_simp [hne]
    linarith

/-- Integrability of `(2 * openBlockQuadAction X)^m * exp(-openBlockQuadAction X)` for `m = 1, 2, 3`
    and exact Gaussian moment bounds for `(openBlockNormSq X)^2` and `(openBlockNormSq X)^3`. -/
lemma integrable_diag_coord_pow_mul_exp (c : Fin 3) (k : Fin 17) (m : ℕ) :
    Integrable (fun X : Fin 3 → Fin 17 → ℝ =>
      (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ m * Real.exp (-openBlockQuadAction X)) := by
  have hcomp := measurePreserving_openBlockLDLT3.symm.integrable_comp_emb
    openBlockLDLT3Equiv.symm.measurableEmbedding
    (g := fun X : Fin 3 → Fin 17 → ℝ =>
      (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ m * Real.exp (-openBlockQuadAction X))
  rw [← hcomp]
  have hrew : (fun Y : Fin 3 → Fin 17 → ℝ =>
      (openBlockD17 k * (openBlockLDLT3Equiv (openBlockLDLT3Equiv.symm Y) c k) ^ 2) ^ m *
        Real.exp (-openBlockQuadAction (openBlockLDLT3Equiv.symm Y))) =
      fun Y => (openBlockD17 k) ^ m * ((Y c k) ^ (2 * m) * diagWeight3 Y) := by
    funext Y
    rw [exp_neg_openBlockQuadAction_eq_diag, openBlockLDLT3Equiv.apply_symm_apply, mul_pow, ← pow_mul]
    ring
  change Integrable (fun Y : Fin 3 → Fin 17 → ℝ =>
    (openBlockD17 k * (openBlockLDLT3Equiv (openBlockLDLT3Equiv.symm Y) c k) ^ 2) ^ m *
      Real.exp (-openBlockQuadAction (openBlockLDLT3Equiv.symm Y)))
  rw [hrew]
  refine Integrable.const_mul ?_ _
  have hint_1d : ∀ (a : ℝ) (_ : 0 < a) (p : ℕ),
      Integrable (fun t : ℝ => t ^ p * Real.exp (-a * t ^ 2)) := fun a ha p => by
    have hbd : ∀ t : ℝ, |t| ^ p * Real.exp (-a * t ^ 2) ≤
        ((Nat.factorial p : ℝ) / (a / 2) ^ p + 1) * Real.exp (-(a / 2) * t ^ 2) := fun t => by
      by_cases ht1 : |t| ≤ 1
      · have hpt : |t| ^ p ≤ 1 := pow_le_one₀ (abs_nonneg t) ht1
        have hexp : Real.exp (-a * t ^ 2) ≤ Real.exp (-(a / 2) * t ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
        have hC1 : (1 : ℝ) ≤ (Nat.factorial p : ℝ) / (a / 2) ^ p + 1 := by
          have : (0 : ℝ) ≤ (Nat.factorial p : ℝ) / (a / 2) ^ p := by positivity
          linarith
        calc |t| ^ p * Real.exp (-a * t ^ 2)
            ≤ 1 * Real.exp (-(a / 2) * t ^ 2) := mul_le_mul hpt hexp (Real.exp_pos _).le zero_le_one
          _ ≤ ((Nat.factorial p : ℝ) / (a / 2) ^ p + 1) * Real.exp (-(a / 2) * t ^ 2) :=
              mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le
      · have ht_gt : 1 < |t| := not_le.mp ht1
        have htp : |t| ^ p ≤ (t ^ 2) ^ p := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) (by nlinarith) p
        have hexp_lb : ((a / 2) * t ^ 2) ^ p / (Nat.factorial p : ℝ) ≤ Real.exp ((a / 2) * t ^ 2) :=
          Real.pow_div_factorial_le_exp _ (by positivity) p
        have hfac : (0 : ℝ) < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
        have hsplit : Real.exp (-a * t ^ 2) = Real.exp (-(a / 2) * t ^ 2) * (Real.exp ((a / 2) * t ^ 2))⁻¹ := by
          rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
        rw [hsplit, ← mul_assoc]
        have hrat : |t| ^ p * (Real.exp ((a / 2) * t ^ 2))⁻¹ ≤ (Nat.factorial p : ℝ) / (a / 2) ^ p := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos (by positivity) p)]
          calc |t| ^ p * (a / 2) ^ p ≤ (t ^ 2) ^ p * (a / 2) ^ p :=
                mul_le_mul_of_nonneg_right htp (pow_nonneg (by positivity) p)
            _ = ((a / 2) * t ^ 2) ^ p := by rw [mul_pow, mul_comm]
            _ ≤ (Nat.factorial p : ℝ) * Real.exp ((a / 2) * t ^ 2) := by
                have h := (div_le_iff₀ hfac).mp hexp_lb; linarith
        calc |t| ^ p * Real.exp (-(a / 2) * t ^ 2) * (Real.exp ((a / 2) * t ^ 2))⁻¹
            = (|t| ^ p * (Real.exp ((a / 2) * t ^ 2))⁻¹) * Real.exp (-(a / 2) * t ^ 2) := by ring
          _ ≤ ((Nat.factorial p : ℝ) / (a / 2) ^ p + 1) * Real.exp (-(a / 2) * t ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    exact ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul _).mono'
      (((continuous_id.pow p).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable)
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
        exact hbd t)
  let g17 : Fin 17 → ℝ → ℝ := fun j t => (if j = k then t ^ (2 * m) else 1) * Real.exp (-(openBlockD17 j / 2) * t ^ 2)
  have hint17 : Integrable (fun y : Fin 17 → ℝ => (y k) ^ (2 * m) * diagWeight17 y) := by
    have hrew17 : (fun y : Fin 17 → ℝ => (y k) ^ (2 * m) * diagWeight17 y) = fun y => ∏ j : Fin 17, g17 j (y j) := by
      funext y; unfold diagWeight17
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ (fun j => g17 j (y j)) (Finset.mem_univ k)]
      have h0 : g17 k (y k) = (y k) ^ (2 * m) * Real.exp (-(openBlockD17 k / 2) * (y k) ^ 2) := by simp [g17]
      have hr : ∏ j ∈ Finset.univ.erase k, g17 j (y j) =
          ∏ j ∈ Finset.univ.erase k, Real.exp (-(openBlockD17 j / 2) * (y j) ^ 2) :=
        Finset.prod_congr rfl fun j hj => by simp [g17, (Finset.mem_erase.mp hj).1]
      rw [h0, hr]; ring
    rw [hrew17]
    refine integrable_pi_prod 17 g17 fun j => ?_
    have ha : 0 < openBlockD17 j / 2 := by have := openBlockD17_pos j; positivity
    by_cases hjk : j = k
    · subst hjk; simpa [g17] using hint_1d _ ha (2 * m)
    · simpa [g17, hjk] using hint_1d _ ha 0
  have hint_w17 : Integrable diagWeight17 := by
    unfold diagWeight17
    refine integrable_pi_prod 17 (fun j t => Real.exp (-(openBlockD17 j / 2) * t ^ 2)) fun j => ?_
    have ha : 0 < openBlockD17 j / 2 := by have := openBlockD17_pos j; positivity
    simpa [neg_mul] using integrable_exp_neg_mul_sq ha
  let G3 : Fin 3 → (Fin 17 → ℝ) → ℝ := fun c' y => (if c' = c then (y k) ^ (2 * m) else 1) * diagWeight17 y
  have hrew3 : (fun Y : Fin 3 → Fin 17 → ℝ => (Y c k) ^ (2 * m) * diagWeight3 Y) = fun Y => ∏ c' : Fin 3, G3 c' (Y c') := by
    funext Y; unfold diagWeight3
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c),
      ← Finset.mul_prod_erase Finset.univ (fun c' => G3 c' (Y c')) (Finset.mem_univ c)]
    have h0 : G3 c (Y c) = (Y c k) ^ (2 * m) * diagWeight17 (Y c) := by simp [G3]
    have hr : ∏ c' ∈ Finset.univ.erase c, G3 c' (Y c') = ∏ c' ∈ Finset.univ.erase c, diagWeight17 (Y c') :=
      Finset.prod_congr rfl fun c' hc' => by simp [G3, (Finset.mem_erase.mp hc').1]
    rw [h0, hr]; ring
  rw [hrew3]
  refine integrable_pi_prod 3 G3 fun c' => ?_
  by_cases hcc : c' = c
  · subst hcc; simpa [G3] using hint17
  · simpa [G3, hcc] using hint_w17

lemma integrable_exp_neg_openBlockQuadAction :
    Integrable (fun X : Fin 3 → Fin 17 → ℝ => Real.exp (-openBlockQuadAction X)) := by
  simpa using integrable_diag_coord_pow_mul_exp 0 0 0

lemma integrable_openBlockNormSq_pow_mul_exp (m : ℕ) (hm : m ≤ 3) :
    Integrable (fun X : Fin 3 → Fin 17 → ℝ =>
      (openBlockNormSq X) ^ m * Real.exp (-openBlockQuadAction X)) := by
  have hdom_int : Integrable (fun X : Fin 3 → Fin 17 → ℝ =>
      ((179 / 12 : ℝ) ^ m * (51 : ℝ) ^ (m - 1)) *
        (∑ c : Fin 3, ∑ k : Fin 17,
          (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ m * Real.exp (-openBlockQuadAction X))) := by
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum Finset.univ fun c _ => integrable_finsetSum Finset.univ fun k _ =>
      integrable_diag_coord_pow_mul_exp c k m
  have hmeas : AEStronglyMeasurable
      (fun X : Fin 3 → Fin 17 → ℝ => (openBlockNormSq X) ^ m * Real.exp (-openBlockQuadAction X)) volume := by
    have hq_cont : Continuous openBlockQuadAction := by
      unfold openBlockQuadAction
      refine continuous_const.mul (continuous_finsetSum _ fun c _ => ?_)
      have hdot : (fun X : Fin 3 → Fin 17 → ℝ => dotProduct (X c) (openBlockHessian17.mulVec (X c))) =
          fun X => ∑ i : Fin 17, X c i * ∑ j : Fin 17, openBlockHessian17 i j * X c j := by
        funext X; simp [dotProduct, Matrix.mulVec]
      rw [hdot]
      have hcoord : ∀ (i : Fin 17), Continuous (fun X : Fin 3 → Fin 17 → ℝ => X c i) := fun i =>
        (continuous_apply i).comp (continuous_apply c)
      exact continuous_finsetSum _ fun i _ =>
        (hcoord i).mul (continuous_finsetSum _ fun j _ => continuous_const.mul (hcoord j))
    exact ((continuous_openBlockNormSq.pow m).mul (Real.continuous_exp.comp hq_cont.neg)).aestronglyMeasurable
  refine hdom_int.mono' hmeas (Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (openBlockNormSq_nonneg X) m) (Real.exp_pos _).le)]
  have hQ_eq : 2 * openBlockQuadAction X =
      ∑ p : Fin 3 × Fin 17, openBlockD17 p.2 * (openBlockLDLT3Equiv X p.1 p.2) ^ 2 := by
    rw [openBlockQuadAction_eq_diag, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Fintype.sum_prod_type' (fun c k => openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2)]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring
  have hN_le : openBlockNormSq X ≤ (179 / 12 : ℝ) * (2 * openBlockQuadAction X) := by
    linarith [openBlockQuadAction_ge_normSq X]
  have hpow_le : (openBlockNormSq X) ^ m ≤ (179 / 12 : ℝ) ^ m * (2 * openBlockQuadAction X) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (openBlockNormSq_nonneg X) hN_le m
  have hsum_le : (2 * openBlockQuadAction X) ^ m ≤
      (51 : ℝ) ^ (m - 1) * ∑ c : Fin 3, ∑ k : Fin 17, (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ m := by
    rw [hQ_eq]
    have hcard : ((Finset.univ : Finset (Fin 3 × Fin 17)).card : ℝ) = 51 := by norm_num
    have hnn : ∀ p : Fin 3 × Fin 17, 0 ≤ openBlockD17 p.2 * (openBlockLDLT3Equiv X p.1 p.2) ^ 2 := fun p =>
      mul_nonneg (openBlockD17_pos p.2).le (sq_nonneg _)
    have hrew_sum : (∑ p : Fin 3 × Fin 17, (openBlockD17 p.2 * (openBlockLDLT3Equiv X p.1 p.2) ^ 2) ^ m) =
        ∑ c : Fin 3, ∑ k : Fin 17, (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ m :=
      Fintype.sum_prod_type' (fun c k => (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ m)
    rw [← hrew_sum]
    interval_cases m
    · simp
    · simp
    · simpa [hcard] using sum_sq_le_card_mul_sum_sq (Finset.univ : Finset (Fin 3 × Fin 17))
        (fun p => openBlockD17 p.2 * (openBlockLDLT3Equiv X p.1 p.2) ^ 2)
    · simpa [hcard] using sum_cube_le_card_sq_mul_sum_cube (Finset.univ : Finset (Fin 3 × Fin 17))
        (fun p _ => hnn p)
  have hcomb : (openBlockNormSq X) ^ m ≤
      ((179 / 12 : ℝ) ^ m * (51 : ℝ) ^ (m - 1)) *
        ∑ c : Fin 3, ∑ k : Fin 17, (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ m := by
    calc (openBlockNormSq X) ^ m
        ≤ (179 / 12 : ℝ) ^ m * (2 * openBlockQuadAction X) ^ m := hpow_le
      _ ≤ (179 / 12 : ℝ) ^ m * ((51 : ℝ) ^ (m - 1) *
            ∑ c : Fin 3, ∑ k : Fin 17, (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ m) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = _ := by ring
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-openBlockQuadAction X)).le
  simpa [Finset.sum_mul, mul_assoc] using hmul

/-- Exact Gaussian expectation of `openBlockNormSq X`: `E_γ[‖X‖₂²] = 179 / 4`. -/
lemma openBlockGaussExpect_normSq :
    openBlockGaussExpect openBlockNormSq = 179 / 4 := by
  have h := openBlock_haar_curvature_expectation
  have hrew : (fun X : Fin 3 → Fin 17 → ℝ => ∑ e : Fin 17, (1 / 3 : ℝ) * ∑ c : Fin 3, (X c e) ^ 2) =
      fun X => (1 / 3 : ℝ) * openBlockNormSq X := by
    funext X; unfold openBlockNormSq
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hrew] at h
  unfold openBlockGaussExpect at h ⊢
  simp_rw [mul_assoc] at h
  rw [integral_const_mul, mul_div_assoc] at h
  linarith

/-- Explicit Gaussian moment bound `E_γ[‖X‖₂⁴] ≤ (179 / 12)² * 7803`. -/
lemma openBlockGaussExpect_normSq_sq_le :
    openBlockGaussExpect (fun X => (openBlockNormSq X) ^ 2) ≤ (179 / 12 : ℝ) ^ 2 * 7803 := by
  unfold openBlockGaussExpect
  rw [div_le_iff₀ openBlockZGauss_pos]
  have hpt : ∀ X : Fin 3 → Fin 17 → ℝ,
      (openBlockNormSq X) ^ 2 * Real.exp (-openBlockQuadAction X) ≤
        ((179 / 12 : ℝ) ^ 2 * 51) *
          (∑ c : Fin 3, ∑ k : Fin 17,
            (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ 2 * Real.exp (-openBlockQuadAction X)) := fun X => by
    have hQ_eq : 2 * openBlockQuadAction X =
        ∑ p : Fin 3 × Fin 17, openBlockD17 p.2 * (openBlockLDLT3Equiv X p.1 p.2) ^ 2 := by
      rw [openBlockQuadAction_eq_diag, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Fintype.sum_prod_type' (fun c k => openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2)]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring
    have hN : (openBlockNormSq X) ^ 2 ≤ (179 / 12 : ℝ) ^ 2 * (2 * openBlockQuadAction X) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (openBlockNormSq_nonneg X) (by linarith [openBlockQuadAction_ge_normSq X]) 2
    have hcard : ((Finset.univ : Finset (Fin 3 × Fin 17)).card : ℝ) = 51 := by norm_num
    have hS : (2 * openBlockQuadAction X) ^ 2 ≤
        51 * ∑ c : Fin 3, ∑ k : Fin 17, (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ 2 := by
      rw [hQ_eq, ← Fintype.sum_prod_type']
      simpa [hcard] using sum_sq_le_card_mul_sum_sq (Finset.univ : Finset (Fin 3 × Fin 17))
        (fun p => openBlockD17 p.2 * (openBlockLDLT3Equiv X p.1 p.2) ^ 2)
    have hcomb : (openBlockNormSq X) ^ 2 ≤
        ((179 / 12 : ℝ) ^ 2 * 51) * ∑ c : Fin 3, ∑ k : Fin 17, (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (179 / 12 : ℝ)]
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-openBlockQuadAction X)).le
    simpa [Finset.sum_mul, mul_assoc] using hmul
  have hint_rhs : Integrable (fun X : Fin 3 → Fin 17 → ℝ =>
      ((179 / 12 : ℝ) ^ 2 * 51) *
        (∑ c : Fin 3, ∑ k : Fin 17,
          (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ 2 * Real.exp (-openBlockQuadAction X))) :=
    (integrable_finsetSum Finset.univ fun c _ => integrable_finsetSum Finset.univ fun k _ =>
      integrable_diag_coord_pow_mul_exp c k 2).const_mul _
  have hle := integral_mono (integrable_openBlockNormSq_pow_mul_exp 2 (by omega)) hint_rhs hpt
  rw [integral_const_mul,
    integral_finsetSum Finset.univ (fun c _ => integrable_finsetSum Finset.univ (fun k _ =>
      integrable_diag_coord_pow_mul_exp c k 2))] at hle
  have hterm : ∀ c : Fin 3,
      (∫ X : Fin 3 → Fin 17 → ℝ, ∑ k : Fin 17,
          (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ 2 * Real.exp (-openBlockQuadAction X)) =
        51 * openBlockZGauss := fun c => by
    rw [integral_finsetSum Finset.univ (fun k _ => integrable_diag_coord_pow_mul_exp c k 2)]
    have hk : ∀ k : Fin 17,
        (∫ X : Fin 3 → Fin 17 → ℝ,
          (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ 2 * Real.exp (-openBlockQuadAction X)) =
          3 * openBlockZGauss := fun k => by
      have h := openBlockGaussExpect_diag_pow4 c k
      unfold openBlockGaussExpect at h
      exact (div_eq_iff openBlockZGauss_pos.ne').mp h
    simp_rw [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  linarith

/-- Explicit Gaussian moment bound `E_γ[‖X‖₂⁶] ≤ (179 / 12)³ * 1989765`. -/
lemma openBlockGaussExpect_normSq_cube_le :
    openBlockGaussExpect (fun X => (openBlockNormSq X) ^ 3) ≤ (179 / 12 : ℝ) ^ 3 * 1989765 := by
  unfold openBlockGaussExpect
  rw [div_le_iff₀ openBlockZGauss_pos]
  have hpt : ∀ X : Fin 3 → Fin 17 → ℝ,
      (openBlockNormSq X) ^ 3 * Real.exp (-openBlockQuadAction X) ≤
        ((179 / 12 : ℝ) ^ 3 * 51 ^ 2) *
          (∑ c : Fin 3, ∑ k : Fin 17,
            (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ 3 * Real.exp (-openBlockQuadAction X)) := fun X => by
    have hQ_eq : 2 * openBlockQuadAction X =
        ∑ p : Fin 3 × Fin 17, openBlockD17 p.2 * (openBlockLDLT3Equiv X p.1 p.2) ^ 2 := by
      rw [openBlockQuadAction_eq_diag, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Fintype.sum_prod_type' (fun c k => openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2)]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring
    have hN : (openBlockNormSq X) ^ 3 ≤ (179 / 12 : ℝ) ^ 3 * (2 * openBlockQuadAction X) ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (openBlockNormSq_nonneg X) (by linarith [openBlockQuadAction_ge_normSq X]) 3
    have hcard : ((Finset.univ : Finset (Fin 3 × Fin 17)).card : ℝ) = 51 := by norm_num
    have hS : (2 * openBlockQuadAction X) ^ 3 ≤
        51 ^ 2 * ∑ c : Fin 3, ∑ k : Fin 17, (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ 3 := by
      rw [hQ_eq, ← Fintype.sum_prod_type']
      simpa [hcard] using sum_cube_le_card_sq_mul_sum_cube (Finset.univ : Finset (Fin 3 × Fin 17))
        (fun p _ => mul_nonneg (openBlockD17_pos p.2).le (sq_nonneg _))
    have hcomb : (openBlockNormSq X) ^ 3 ≤
        ((179 / 12 : ℝ) ^ 3 * 51 ^ 2) * ∑ c : Fin 3, ∑ k : Fin 17, (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ 3 := by
      calc (openBlockNormSq X) ^ 3
          ≤ (179 / 12 : ℝ) ^ 3 * (2 * openBlockQuadAction X) ^ 3 := hN
        _ ≤ (179 / 12 : ℝ) ^ 3 * (51 ^ 2 *
              ∑ c : Fin 3, ∑ k : Fin 17, (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ 3) :=
            mul_le_mul_of_nonneg_left hS (by positivity)
        _ = _ := by ring
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-openBlockQuadAction X)).le
    simpa [Finset.sum_mul, mul_assoc] using hmul
  have hint_rhs : Integrable (fun X : Fin 3 → Fin 17 → ℝ =>
      ((179 / 12 : ℝ) ^ 3 * 51 ^ 2) *
        (∑ c : Fin 3, ∑ k : Fin 17,
          (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ 3 * Real.exp (-openBlockQuadAction X))) :=
    (integrable_finsetSum Finset.univ fun c _ => integrable_finsetSum Finset.univ fun k _ =>
      integrable_diag_coord_pow_mul_exp c k 3).const_mul _
  have hle := integral_mono (integrable_openBlockNormSq_pow_mul_exp 3 (by omega)) hint_rhs hpt
  rw [integral_const_mul,
    integral_finsetSum Finset.univ (fun c _ => integrable_finsetSum Finset.univ (fun k _ =>
      integrable_diag_coord_pow_mul_exp c k 3))] at hle
  have hterm : ∀ c : Fin 3,
      (∫ X : Fin 3 → Fin 17 → ℝ, ∑ k : Fin 17,
          (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ 3 * Real.exp (-openBlockQuadAction X)) =
        255 * openBlockZGauss := fun c => by
    rw [integral_finsetSum Finset.univ (fun k _ => integrable_diag_coord_pow_mul_exp c k 3)]
    have hk : ∀ k : Fin 17,
        (∫ X : Fin 3 → Fin 17 → ℝ,
          (openBlockD17 k * (openBlockLDLT3Equiv X c k) ^ 2) ^ 3 * Real.exp (-openBlockQuadAction X)) =
          15 * openBlockZGauss := fun k => by
      have h := openBlockGaussExpect_diag_pow6 c k
      unfold openBlockGaussExpect at h
      exact (div_eq_iff openBlockZGauss_pos.ne').mp h
    simp_rw [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  linarith

/-- Exact exponential moment `∫ X, exp(-(1/4) S₂(X)) = 2^51 * openBlockZGauss`,
    together with integrability of `exp(-(1/4) S₂(X))`. -/
private def quarterDiagWeight3 (Y : Fin 3 → Fin 17 → ℝ) : ℝ :=
  ∏ c : Fin 3, ∏ k : Fin 17, Real.exp (-(openBlockD17 k / 8) * (Y c k) ^ 2)

lemma integrable_exp_neg_quarter_quad :
    Integrable (fun X : Fin 3 → Fin 17 → ℝ => Real.exp (-(1 / 4 : ℝ) * openBlockQuadAction X)) := by
  have h17 : Integrable (fun y : Fin 17 → ℝ => ∏ k : Fin 17, Real.exp (-(openBlockD17 k / 8) * (y k) ^ 2)) := by
    refine integrable_pi_prod (α := ℝ) 17 (fun k t => Real.exp (-(openBlockD17 k / 8) * t ^ 2)) fun k => ?_
    have ha : 0 < openBlockD17 k / 8 := by have := openBlockD17_pos k; positivity
    simpa [neg_mul] using integrable_exp_neg_mul_sq ha
  have hg_int : Integrable quarterDiagWeight3 := by
    unfold quarterDiagWeight3
    exact integrable_pi_prod (α := Fin 17 → ℝ) 3
      (fun _ y => ∏ k : Fin 17, Real.exp (-(openBlockD17 k / 8) * (y k) ^ 2)) (fun _ => h17)
  have hcomp : Integrable (quarterDiagWeight3 ∘ openBlockLDLT3Equiv) :=
    (measurePreserving_openBlockLDLT3.integrable_comp_emb openBlockLDLT3Equiv.measurableEmbedding).mpr hg_int
  have hrew : (fun X : Fin 3 → Fin 17 → ℝ => Real.exp (-(1 / 4 : ℝ) * openBlockQuadAction X)) =
      quarterDiagWeight3 ∘ openBlockLDLT3Equiv := by
    funext X
    simp only [Function.comp_apply, quarterDiagWeight3]
    rw [openBlockQuadAction_eq_diag]
    simp_rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrew]
  exact hcomp

lemma integral_exp_neg_quarter_quad :
    (∫ X : Fin 3 → Fin 17 → ℝ, Real.exp (-(1 / 4 : ℝ) * openBlockQuadAction X)) =
      (2 : ℝ) ^ 51 * openBlockZGauss := by
  have hrew : (fun X : Fin 3 → Fin 17 → ℝ => Real.exp (-(1 / 4 : ℝ) * openBlockQuadAction X)) =
      fun X => (fun Y : Fin 3 → Fin 17 → ℝ =>
        ∏ c : Fin 3, ∏ k : Fin 17, Real.exp (-(openBlockD17 k / 8) * (Y c k) ^ 2))
        (openBlockLDLT3Equiv X) := by
    funext X
    rw [openBlockQuadAction_eq_diag]
    simp_rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrew, measurePreserving_openBlockLDLT3.integral_comp'
    (g := fun Y : Fin 3 → Fin 17 → ℝ => ∏ c : Fin 3, ∏ k : Fin 17, Real.exp (-(openBlockD17 k / 8) * (Y c k) ^ 2))]
  have h3 := integral_pi_prod_eq_prod (α := Fin 17 → ℝ) 3
    (fun _ y => ∏ k : Fin 17, Real.exp (-(openBlockD17 k / 8) * (y k) ^ 2))
  rw [h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h17 := integral_pi_prod_eq_prod (α := ℝ) 17
    (fun k t => Real.exp (-(openBlockD17 k / 8) * t ^ 2))
  rw [h17, openBlockZGauss_eq_prod]
  have hfactor : ∀ k : Fin 17,
      (∫ t : ℝ, Real.exp (-(openBlockD17 k / 8) * t ^ 2)) =
        2 * Real.sqrt (Real.pi / (openBlockD17 k / 2)) := fun k => by
    have hg := integral_gaussian (openBlockD17 k / 8)
    simp only [neg_mul] at hg ⊢
    rw [hg]
    have hdiv : Real.pi / (openBlockD17 k / 8) = 4 * (Real.pi / (openBlockD17 k / 2)) := by
      have hne : openBlockD17 k ≠ 0 := (openBlockD17_pos k).ne'
      field_simp [hne]; ring
    rw [hdiv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  norm_num

/-- Negation symmetry on a symmetric measurable set `S` (`-X ∈ S ↔ X ∈ S`):
    `∫ X in S, F X = (1 / 2) * ∫ X in S, (F X + F (-X))`. -/
lemma setIntegral_symm_neg {S : Set (Fin 3 → Fin 17 → ℝ)} (hSm : MeasurableSet S)
    (hS : ∀ X, -X ∈ S ↔ X ∈ S) (F : (Fin 3 → Fin 17 → ℝ) → ℝ)
    (hF : IntegrableOn F S) :
    (∫ X in S, F X) = (1 / 2 : ℝ) * ∫ X in S, (F X + F (-X)) := by
  have hcomp : S.indicator (fun Y => F (-Y)) = fun X => S.indicator F (-X) := by
    funext X
    by_cases hX : X ∈ S
    · rw [Set.indicator_of_mem hX, Set.indicator_of_mem ((hS X).mpr hX)]
    · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem (mt (hS X).mp hX)]
  have hneg_eq : (∫ X in S, F (-X)) = ∫ X in S, F X := by
    rw [← integral_indicator hSm, ← integral_indicator hSm, hcomp]
    exact integral_neg_eq_self (S.indicator F) volume
  have hF_neg : IntegrableOn (fun X => F (-X)) S := by
    rw [← integrable_indicator_iff hSm] at hF ⊢
    rw [hcomp]
    exact hF.comp_neg
  rw [integral_add hF hF_neg, hneg_eq]
  ring

/-- Elementary cubic tail bound: for `c > 0` and `β > 0`, `exp (-c * β^(1/3)) ≤ 6 / (c^3 * β)`. -/
lemma exp_neg_mul_rpow_one_third_le {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    Real.exp (-c * β ^ (1 / 3 : ℝ)) ≤ 6 / (c ^ 3 * β) := by
  have hβ13 : 0 < β ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hβ _
  have hcube : (β ^ (1 / 3 : ℝ)) ^ 3 = β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
    norm_num
  have hpow := Real.pow_div_factorial_le_exp (c * β ^ (1 / 3 : ℝ)) (by positivity) 3
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [hfac, mul_pow, hcube] at hpow
  have hmul : (c ^ 3 * β / 6) * Real.exp (-c * β ^ (1 / 3 : ℝ)) ≤ 1 := by
    calc (c ^ 3 * β / 6) * Real.exp (-c * β ^ (1 / 3 : ℝ))
        ≤ Real.exp (c * β ^ (1 / 3 : ℝ)) * Real.exp (-c * β ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hc3β : 0 < c ^ 3 * β := by positivity
  rw [le_div_iff₀ hc3β]
  linarith

/-- Pointwise small-field domination on `openBlockSF β` for `β ≥ 1600^3`:
    `openBlockHaarJac β X * exp(-openBlockWilsonAction β X) ≤ 4 * exp(-(1/2) * openBlockQuadAction X)`. -/
lemma openBlockSF_integrand_le_four_exp_neg_half {β : ℝ} (hβ : (1600 : ℝ) ^ 3 ≤ β)
    {X : Fin 3 → Fin 17 → ℝ} (hX : X ∈ openBlockSF β) :
    openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X) ≤
      4 * Real.exp (-(1 / 2 : ℝ) * openBlockQuadAction X) := by
  have hβ_pos : 0 < β := by linarith
  have hM_nn : 0 ≤ β ^ (1 / 6 : ℝ) := Real.rpow_nonneg hβ_pos.le _
  have hq := openBlock_wilsonAction_quartic_bound hβ_pos hM_nn hX
  have hy := openBlock_cubic_young_bound hβ_pos hM_nn hX
  have hM4 : (β ^ (1 / 6 : ℝ)) ^ 4 / β = β ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one,
      ← Real.rpow_add hβ_pos]
    congr 1; norm_num
  have hβ13_ge : (1600 : ℝ) ≤ β ^ (1 / 3 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (1600 : ℝ) ^ 3) hβ (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have h2 : ((1600 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 1600 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1600)]; norm_num
    linarith
  have hβm13_le : β ^ (-(1 / 3 : ℝ)) ≤ 1 / 1600 := by
    rw [Real.rpow_neg hβ_pos.le]
    have hinv : (β ^ (1 / 3 : ℝ))⁻¹ ≤ (1600 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hβ13_ge
    simpa [one_div] using hinv
  have hact_lb : (1 / 2 : ℝ) * openBlockQuadAction X - 1 ≤ openBlockWilsonAction β X := by
    have hq1 := (abs_le.mp hq).1
    have hcub_lb : -(β ^ (-(1 / 2 : ℝ)) * |openBlockCubicAction X|) ≤
        β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction X := by
      have hs : 0 ≤ β ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hβ_pos.le _
      have := neg_abs_le (openBlockCubicAction X)
      nlinarith
    have h864 : (864 / β) * (β ^ (1 / 6 : ℝ)) ^ 4 = 864 * β ^ (-(1 / 3 : ℝ)) := by
      rw [div_mul_eq_mul_div, mul_div_assoc, hM4]
    have h2128 : (2128 / 3 : ℝ) * (β ^ (1 / 6 : ℝ)) ^ 4 / β = (2128 / 3 : ℝ) * β ^ (-(1 / 3 : ℝ)) := by
      rw [mul_div_assoc, hM4]
    rw [h864] at hy
    rw [h2128] at hq1
    linarith
  have hexp_le : Real.exp (-openBlockWilsonAction β X) ≤
      Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * openBlockQuadAction X) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X)
      ≤ 1 * Real.exp (-openBlockWilsonAction β X) :=
        mul_le_mul_of_nonneg_right (openBlockHaarJac_le_one β X) (Real.exp_pos _).le
    _ = Real.exp (-openBlockWilsonAction β X) := one_mul _
    _ ≤ Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * openBlockQuadAction X) := hexp_le
    _ ≤ 4 * Real.exp (-(1 / 2 : ℝ) * openBlockQuadAction X) :=
        mul_le_mul_of_nonneg_right exp_one_le_four (Real.exp_pos _).le

lemma measurable_openBlockHaarJac (β : ℝ) : Measurable (openBlockHaarJac β) := by
  unfold openBlockHaarJac
  refine Finset.measurable_prod Finset.univ fun i _ => ?_
  refine measurable_s3HaarJac.comp (measurable_const.mul ?_)
  have hcont : Continuous (fun X : Fin 3 → Fin 17 → ℝ => vec3Norm (fun c => X c i)) := by
    unfold vec3Norm vec3NormSq
    have hcoord : ∀ c : Fin 3, Continuous (fun X : Fin 3 → Fin 17 → ℝ => X c i) := fun c =>
      (continuous_apply i).comp (continuous_apply c)
    exact Real.continuous_sqrt.comp ((((hcoord 0).pow 2).add ((hcoord 1).pow 2)).add ((hcoord 2).pow 2))
  exact hcont.measurable

lemma measurable_openBlockWilsonAction (β : ℝ) : Measurable (openBlockWilsonAction β) := by
  have hlink_cont : ∀ e : Fin 32, Continuous (fun X : Fin 3 → Fin 17 → ℝ => openBlockLinkVec X e) := fun e => by
    refine continuous_pi fun c => ?_
    unfold openBlockLinkVec
    refine continuous_finsetSum _ fun i _ => ?_
    by_cases h : openBlockPhysEdge i = e
    · simp only [h, ↓reduceIte]; exact (continuous_apply i).comp (continuous_apply c)
    · simp only [h, ↓reduceIte]; exact continuous_const
  have hnorm : Measurable (fun v : Fin 3 → ℝ => vec3Norm v) := by
    unfold vec3Norm vec3NormSq
    exact (Real.continuous_sqrt.comp ((((continuous_apply (0 : Fin 3)).pow 2).add
      ((continuous_apply (1 : Fin 3)).pow 2)).add
      ((continuous_apply (2 : Fin 3)).pow 2))).measurable
  have hsinc : Measurable (fun t : ℝ => su2Sinc t) := by
    unfold su2Sinc
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact Real.continuous_sin.measurable.div measurable_id
  have hq_exp : ∀ (p : Fin 24) (k : Fin 4),
      let q : (Fin 3 → Fin 17 → ℝ) → Quaternion ℝ := fun X => (su2Exp (openBlockPlaqA β X p k)).val
      Measurable (fun X => (q X).re) ∧ Measurable (fun X => (q X).imI) ∧
      Measurable (fun X => (q X).imJ) ∧ Measurable (fun X => (q X).imK) := fun p k => by
    have hplaqA : Measurable (fun X : Fin 3 → Fin 17 → ℝ => openBlockPlaqA β X p k) :=
      measurable_pi_lambda _ fun c => measurable_const.mul ((continuous_apply c).comp (hlink_cont _)).measurable
    have hn : Measurable (fun X => vec3Norm (openBlockPlaqA β X p k)) := hnorm.comp hplaqA
    have hs : Measurable (fun X => su2Sinc (vec3Norm (openBlockPlaqA β X p k))) := hsinc.comp hn
    have hzero : ∀ v : Fin 3 → ℝ, vec3Norm v = 0 → ∀ c : Fin 3, v c = 0 := fun v hv c => by
      have hsq : vec3NormSq v = 0 := by
        have := congrArg (· ^ 2) hv
        unfold vec3Norm at this
        rwa [Real.sq_sqrt (vec3NormSq_nonneg v), zero_pow (by norm_num)] at this
      unfold vec3NormSq at hsq
      match c with
      | 0 => nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      | 1 => nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      | 2 => nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have heq : (fun X => (su2Exp (openBlockPlaqA β X p k)).val.re) =
          fun X => Real.cos (vec3Norm (openBlockPlaqA β X p k)) := by
        funext X; unfold su2Exp; dsimp only; split_ifs with h
        · simp [h]; rfl
        · rfl
      rw [heq]; exact Real.continuous_cos.measurable.comp hn
    · have heq : (fun X => (su2Exp (openBlockPlaqA β X p k)).val.imI) =
          fun X => su2Sinc (vec3Norm (openBlockPlaqA β X p k)) * openBlockPlaqA β X p k 0 := by
        funext X; unfold su2Exp su2Sinc; dsimp only
        split_ifs with h
        · simp [hzero _ h 0]; rfl
        · rfl
      rw [heq]; exact hs.mul ((continuous_apply (0 : Fin 3)).measurable.comp hplaqA)
    · have heq : (fun X => (su2Exp (openBlockPlaqA β X p k)).val.imJ) =
          fun X => su2Sinc (vec3Norm (openBlockPlaqA β X p k)) * openBlockPlaqA β X p k 1 := by
        funext X; unfold su2Exp su2Sinc; dsimp only
        split_ifs with h
        · simp [hzero _ h 1]; rfl
        · rfl
      rw [heq]; exact hs.mul ((continuous_apply (1 : Fin 3)).measurable.comp hplaqA)
    · have heq : (fun X => (su2Exp (openBlockPlaqA β X p k)).val.imK) =
          fun X => su2Sinc (vec3Norm (openBlockPlaqA β X p k)) * openBlockPlaqA β X p k 2 := by
        funext X; unfold su2Exp su2Sinc; dsimp only
        split_ifs with h
        · simp [hzero _ h 2]; rfl
        · rfl
      rw [heq]; exact hs.mul ((continuous_apply (2 : Fin 3)).measurable.comp hplaqA)
  have hq_star : ∀ {q : (Fin 3 → Fin 17 → ℝ) → Quaternion ℝ},
      (Measurable (fun X => (q X).re) ∧ Measurable (fun X => (q X).imI) ∧
       Measurable (fun X => (q X).imJ) ∧ Measurable (fun X => (q X).imK)) →
      (Measurable (fun X => (star (q X)).re) ∧ Measurable (fun X => (star (q X)).imI) ∧
       Measurable (fun X => (star (q X)).imJ) ∧ Measurable (fun X => (star (q X)).imK)) := fun h =>
    ⟨by simpa using h.1, by simpa using h.2.1, by simpa using h.2.2.1, by simpa using h.2.2.2⟩
  have hq_mul : ∀ {q₁ q₂ : (Fin 3 → Fin 17 → ℝ) → Quaternion ℝ},
      (Measurable (fun X => (q₁ X).re) ∧ Measurable (fun X => (q₁ X).imI) ∧
       Measurable (fun X => (q₁ X).imJ) ∧ Measurable (fun X => (q₁ X).imK)) →
      (Measurable (fun X => (q₂ X).re) ∧ Measurable (fun X => (q₂ X).imI) ∧
       Measurable (fun X => (q₂ X).imJ) ∧ Measurable (fun X => (q₂ X).imK)) →
      (Measurable (fun X => (q₁ X * q₂ X).re) ∧ Measurable (fun X => (q₁ X * q₂ X).imI) ∧
       Measurable (fun X => (q₁ X * q₂ X).imJ) ∧ Measurable (fun X => (q₁ X * q₂ X).imK)) := by
    intro q₁ q₂ h1 h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert (((h1.1.mul h2.1).sub (h1.2.1.mul h2.2.1)).sub (h1.2.2.1.mul h2.2.2.1)).sub (h1.2.2.2.mul h2.2.2.2) using 1
      funext X; simp
    · convert (((h1.1.mul h2.2.1).add (h1.2.1.mul h2.1)).add (h1.2.2.1.mul h2.2.2.2)).sub (h1.2.2.2.mul h2.2.2.1) using 1
      funext X; simp
    · convert (((h1.1.mul h2.2.2.1).sub (h1.2.1.mul h2.2.2.2)).add (h1.2.2.1.mul h2.1)).add (h1.2.2.2.mul h2.2.1) using 1
      funext X; simp
    · convert (((h1.1.mul h2.2.2.2).add (h1.2.1.mul h2.2.2.1)).sub (h1.2.2.1.mul h2.2.1)).add (h1.2.2.2.mul h2.1) using 1
      funext X; simp
  unfold openBlockWilsonAction
  refine Finset.measurable_sum Finset.univ fun p _ => measurable_const.mul (measurable_const.sub ?_)
  exact (hq_mul (hq_mul (hq_mul (hq_exp p 0) (hq_exp p 1)) (hq_star (hq_exp p 2))) (hq_star (hq_exp p 3))).1

lemma integrableOn_openBlockSF_integrand {β : ℝ} (hβ : (1600 : ℝ) ^ 3 ≤ β)
    {S : Set (Fin 3 → Fin 17 → ℝ)} (hSm : MeasurableSet S) (hS : S ⊆ openBlockSF β) :
    IntegrableOn (fun X => openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X)) S := by
  have hdom : IntegrableOn (fun X : Fin 3 → Fin 17 → ℝ =>
      4 * Real.exp (-(1 / 4 : ℝ) * openBlockQuadAction X)) S :=
    (integrable_exp_neg_quarter_quad.const_mul 4).integrableOn
  refine hdom.mono'
    ((measurable_openBlockHaarJac β).mul (Real.continuous_exp.measurable.comp
      (measurable_openBlockWilsonAction β).neg)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hSm] with X hX
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (openBlockHaarJac_nonneg β X) (Real.exp_pos _).le)]
  have h1 := openBlockSF_integrand_le_four_exp_neg_half hβ (hS hX)
  have h2 : Real.exp (-(1 / 2 : ℝ) * openBlockQuadAction X) ≤
      Real.exp (-(1 / 4 : ℝ) * openBlockQuadAction X) :=
    Real.exp_le_exp.mpr (by linarith [openBlockQuadAction_nonneg X])
  linarith

/-- Explicit lower-bound `O(β⁻¹)` constant `C_lo` for `Z_SF(β) / Z_Gauss ≥ 1 - C_lo / β`. -/
def openBlockCLo : ℝ :=
  179 / 9 + (2128 / 3 : ℝ) * (179 / 12 : ℝ) ^ 2 * 7803 + (2 : ℝ) ^ 51 * 6 / (9 / 358 : ℝ) ^ 3

/-- Explicit upper-bound `O(β⁻¹)` constant `C_hi` for `Z_SF(β) / Z_Gauss ≤ 1 + C_hi / β`. -/
def openBlockCHi : ℝ :=
  2 * (4608 * (179 / 12 : ℝ) ^ 3 * 1989765 + (2128 / 3 : ℝ) * (179 / 12 : ℝ) ^ 2 * 7803) +
    4 * (2 : ℝ) ^ 51 * 6 * (3580 : ℝ) ^ 3

/-- Explicit non-Gaussian small-field remainder constant `C_fluct` on `openBlock2x2x2x2`. -/
def openBlockCFluct : ℝ :=
  max (2 * openBlockCLo) openBlockCHi

/-- Explicit UV coupling threshold `β_min` above which the exact `O(β⁻¹)` small-field
    non-Gaussian remainder bound holds on `openBlock2x2x2x2`. -/
def openBlockBetaMin : ℝ :=
  max ((1600 : ℝ) ^ 3) (2 * openBlockCLo)

lemma openBlockCLo_pos : 0 < openBlockCLo := by unfold openBlockCLo; positivity
lemma openBlockCHi_pos : 0 < openBlockCHi := by unfold openBlockCHi; positivity
lemma openBlockCFluct_pos : 0 < openBlockCFluct := by
  unfold openBlockCFluct; exact lt_of_lt_of_le (by linarith [openBlockCLo_pos]) (le_max_left _ _)
lemma openBlockBetaMin_pos : 0 < openBlockBetaMin := by
  unfold openBlockBetaMin; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- **Small-Field Non-Gaussian Lower Bound on `openBlock2x2x2x2`:**
    For all `β ≥ openBlockBetaMin`, `1 - openBlockCLo / β ≤ openBlockZSF β / openBlockZGauss`. -/
theorem openBlockZSF_div_ZGauss_ge {β : ℝ} (hβ : openBlockBetaMin ≤ β) :
    1 - openBlockCLo / β ≤ openBlockZSF β / openBlockZGauss := by
  have hβ1600 : (1600 : ℝ) ^ 3 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hSF_meas : MeasurableSet (openBlockSF β) := measurableSet_openBlockSF β
  have hF_int : IntegrableOn (fun X => openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X))
      (openBlockSF β) :=
    integrableOn_openBlockSF_integrand hβ1600 hSF_meas Set.Subset.rfl
  -- Symmetrize `X ↦ -X`
  have hsymm : openBlockZSF β = (1 / 2 : ℝ) * ∫ X in openBlockSF β,
      (openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X) +
        openBlockHaarJac β (-X) * Real.exp (-openBlockWilsonAction β (-X))) :=
    setIntegral_symm_neg hSF_meas (openBlockSF_neg β) _ hF_int
  -- Define the even lower-bound remainder `R_lo X := H X + E4 X`
  let Rlo : (Fin 3 → Fin 17 → ℝ) → ℝ := fun X =>
    (4 / (9 * β)) * openBlockNormSq X + (2128 / 3 : ℝ) * (openBlockNormSq X) ^ 2 / β
  have hRlo_nn : ∀ X, 0 ≤ Rlo X := fun X =>
    add_nonneg (mul_nonneg (by positivity) (openBlockNormSq_nonneg X))
      (div_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hβ_pos.le)
  have hpt_lb : ∀ X ∈ openBlockSF β,
      (1 - Rlo X) * Real.exp (-openBlockQuadAction X) ≤
        (1 / 2 : ℝ) * (openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X) +
          openBlockHaarJac β (-X) * Real.exp (-openBlockWilsonAction β (-X))) := fun X hX => by
    have hXneg : -X ∈ openBlockSF β := (openBlockSF_neg β X).mpr hX
    have hM : ∀ Y : Fin 3 → Fin 17 → ℝ, ∀ i : Fin 17,
        vec3Norm (fun c => Y c i) ≤ Real.sqrt (openBlockNormSq Y) := fun Y i => by
      unfold vec3Norm; exact Real.sqrt_le_sqrt (vec3NormSq_link_le_openBlockNormSq Y i)
    have hsqrt4 : ∀ Y, (Real.sqrt (openBlockNormSq Y)) ^ 4 = (openBlockNormSq Y) ^ 2 := fun Y => by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (openBlockNormSq_nonneg Y)]
    have hterm : ∀ Y ∈ openBlockSF β,
        Real.exp (-Rlo Y) * Real.exp (-(β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction Y)) *
          Real.exp (-openBlockQuadAction Y) ≤
          openBlockHaarJac β Y * Real.exp (-openBlockWilsonAction β Y) := fun Y hY => by
      have hq := (abs_le.mp (openBlock_wilsonAction_quartic_bound hβ_pos (Real.sqrt_nonneg _) (hM Y))).2
      rw [hsqrt4 Y] at hq
      have hhaar := openBlockHaarJac_ge_exp_on_SF hβ1 hY
      have hexp : Real.exp (-(2128 / 3 : ℝ) * (openBlockNormSq Y) ^ 2 / β) *
          Real.exp (-(β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction Y)) * Real.exp (-openBlockQuadAction Y) ≤
          Real.exp (-openBlockWilsonAction β Y) := by
        rw [← Real.exp_add, ← Real.exp_add]
        have hneg_eq : -(2128 / 3 : ℝ) * (openBlockNormSq Y) ^ 2 / β =
            -((2128 / 3 : ℝ) * (openBlockNormSq Y) ^ 2 / β) := by ring
        exact Real.exp_le_exp.mpr (by linarith)
      have hmul := mul_le_mul hhaar hexp (by positivity) (openBlockHaarJac_nonneg β Y)
      have hcomb : Real.exp (-Rlo Y) * Real.exp (-(β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction Y)) *
            Real.exp (-openBlockQuadAction Y) =
          Real.exp (-(4 / (9 * β)) * openBlockNormSq Y) *
            (Real.exp (-(2128 / 3 : ℝ) * (openBlockNormSq Y) ^ 2 / β) *
              Real.exp (-(β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction Y)) * Real.exp (-openBlockQuadAction Y)) := by
        dsimp only [Rlo]
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      linarith
    have h1 := hterm X hX
    have h2 := hterm (-X) hXneg
    have hRlo_neg : Rlo (-X) = Rlo X := by dsimp only [Rlo]; rw [openBlockNormSq_neg]
    rw [hRlo_neg, openBlockCubicAction_neg, openBlockQuadAction_neg] at h2
    have hcosh := one_le_avg_exp_neg (β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction X)
    have h1r : 1 - Rlo X ≤ Real.exp (-Rlo X) := by linarith [Real.add_one_le_exp (-Rlo X)]
    calc (1 - Rlo X) * Real.exp (-openBlockQuadAction X)
        ≤ Real.exp (-Rlo X) * Real.exp (-openBlockQuadAction X) :=
          mul_le_mul_of_nonneg_right h1r (Real.exp_pos _).le
      _ ≤ Real.exp (-Rlo X) *
            ((Real.exp (β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction X) +
              Real.exp (-(β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction X))) / 2) *
            Real.exp (-openBlockQuadAction X) := by
          have := mul_le_mul_of_nonneg_left hcosh (Real.exp_pos (-Rlo X)).le
          nlinarith [Real.exp_pos (-openBlockQuadAction X)]
      _ = (1 / 2 : ℝ) * (Real.exp (-Rlo X) * Real.exp (-(β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction X)) *
              Real.exp (-openBlockQuadAction X) +
            Real.exp (-Rlo X) * Real.exp (-(β ^ (-(1 / 2 : ℝ)) * (-openBlockCubicAction X))) *
              Real.exp (-openBlockQuadAction X)) := by
          rw [mul_neg, neg_neg]; ring
      _ ≤ (1 / 2 : ℝ) * (openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X) +
            openBlockHaarJac β (-X) * Real.exp (-openBlockWilsonAction β (-X))) := by
          linarith
  have hRlo_int : Integrable (fun X => Rlo X * Real.exp (-openBlockQuadAction X)) := by
    have hrew : (fun X => Rlo X * Real.exp (-openBlockQuadAction X)) =
        fun X => (4 / (9 * β)) * (openBlockNormSq X * Real.exp (-openBlockQuadAction X)) +
          ((2128 / 3 : ℝ) / β) * ((openBlockNormSq X) ^ 2 * Real.exp (-openBlockQuadAction X)) := by
      funext X; dsimp only [Rlo]; ring
    rw [hrew]
    exact ((integrable_openBlockNormSq_pow_mul_exp 1 (by omega)).congr
      (Eventually.of_forall fun X => by simp)).const_mul _ |>.add
      ((integrable_openBlockNormSq_pow_mul_exp 2 (by omega)).const_mul _)
  have hlhs_int : IntegrableOn (fun X => (1 - Rlo X) * Real.exp (-openBlockQuadAction X)) (openBlockSF β) := by
    have hrew : (fun X => (1 - Rlo X) * Real.exp (-openBlockQuadAction X)) =
        fun X => Real.exp (-openBlockQuadAction X) - Rlo X * Real.exp (-openBlockQuadAction X) := by
      funext X; ring
    rw [hrew]
    exact (integrable_exp_neg_openBlockQuadAction.sub hRlo_int).integrableOn
  have hrhs_int : IntegrableOn (fun X => (1 / 2 : ℝ) *
      (openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X) +
        openBlockHaarJac β (-X) * Real.exp (-openBlockWilsonAction β (-X)))) (openBlockSF β) := by
    have hF_neg : IntegrableOn (fun X => openBlockHaarJac β (-X) * Real.exp (-openBlockWilsonAction β (-X)))
        (openBlockSF β) := by
      rw [← integrable_indicator_iff hSF_meas] at hF_int ⊢
      have hcomp : (openBlockSF β).indicator (fun Y => openBlockHaarJac β (-Y) * Real.exp (-openBlockWilsonAction β (-Y))) =
          fun X => (openBlockSF β).indicator (fun Y => openBlockHaarJac β Y * Real.exp (-openBlockWilsonAction β Y)) (-X) := by
        funext X
        by_cases hX : X ∈ openBlockSF β
        · rw [Set.indicator_of_mem hX, Set.indicator_of_mem ((openBlockSF_neg β X).mpr hX)]
        · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem (mt (openBlockSF_neg β X).mp hX)]
      rw [hcomp]; exact hF_int.comp_neg
    exact (hF_int.add hF_neg).const_mul _
  have hmono : (∫ X in openBlockSF β, (1 - Rlo X) * Real.exp (-openBlockQuadAction X)) ≤ openBlockZSF β := by
    rw [hsymm, ← integral_const_mul]
    exact setIntegral_mono_on hlhs_int hrhs_int hSF_meas hpt_lb
  -- Split `∫_{SF} (1 - Rlo) exp(-S₂) = Z_G - ∫_{SFᶜ} exp(-S₂) - ∫_{SF} Rlo exp(-S₂)`
  have hsplit : (∫ X in openBlockSF β, (1 - Rlo X) * Real.exp (-openBlockQuadAction X)) =
      (∫ X in openBlockSF β, Real.exp (-openBlockQuadAction X)) -
        (∫ X in openBlockSF β, Rlo X * Real.exp (-openBlockQuadAction X)) := by
    have hrew : (fun X => (1 - Rlo X) * Real.exp (-openBlockQuadAction X)) =
        fun X => Real.exp (-openBlockQuadAction X) - Rlo X * Real.exp (-openBlockQuadAction X) := by
      funext X; ring
    rw [hrew, integral_sub integrable_exp_neg_openBlockQuadAction.integrableOn hRlo_int.integrableOn]
  have hcompl : (∫ X in openBlockSF β, Real.exp (-openBlockQuadAction X)) +
      (∫ X in (openBlockSF β)ᶜ, Real.exp (-openBlockQuadAction X)) = openBlockZGauss :=
    integral_add_compl hSF_meas integrable_exp_neg_openBlockQuadAction
  have hRlo_le : (∫ X in openBlockSF β, Rlo X * Real.exp (-openBlockQuadAction X)) ≤
      ∫ X, Rlo X * Real.exp (-openBlockQuadAction X) :=
    setIntegral_le_integral hRlo_int (Eventually.of_forall fun X => mul_nonneg (hRlo_nn X) (Real.exp_pos _).le)
  -- Bound the tail `∫_{SFᶜ} exp(-S₂) ≤ (2^51 * 6 / (9/358)^3 / β) * Z_G`
  have htail_le : (∫ X in (openBlockSF β)ᶜ, Real.exp (-openBlockQuadAction X)) ≤
      ((2 : ℝ) ^ 51 * 6 / (9 / 358 : ℝ) ^ 3 / β) * openBlockZGauss := by
    have hpt_tail : ∀ X ∈ (openBlockSF β)ᶜ,
        Real.exp (-openBlockQuadAction X) ≤
          Real.exp (-(9 / 358 : ℝ) * β ^ (1 / 3 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * openBlockQuadAction X) := by
      intro X hX
      simp only [Set.mem_compl_iff, openBlockSF, Set.mem_setOf_eq, not_forall, not_le] at hX
      rcases hX with ⟨i, hi⟩
      have hsq : β ^ (1 / 3 : ℝ) < vec3NormSq (fun c => X c i) := by
        have h1 : (β ^ (1 / 6 : ℝ)) ^ 2 < (vec3Norm (fun c => X c i)) ^ 2 :=
          pow_lt_pow_left₀ hi (Real.rpow_nonneg hβ_pos.le _) (by norm_num)
        unfold vec3Norm at h1
        rw [Real.sq_sqrt (vec3NormSq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le] at h1
        norm_num at h1; exact h1
      have hN : β ^ (1 / 3 : ℝ) ≤ openBlockNormSq X := le_trans hsq.le (vec3NormSq_link_le_openBlockNormSq X i)
      have hS2 : (6 / 179 : ℝ) * β ^ (1 / 3 : ℝ) ≤ openBlockQuadAction X :=
        le_trans (mul_le_mul_of_nonneg_left hN (by norm_num)) (openBlockQuadAction_ge_normSq X)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hmono_t := setIntegral_mono_on integrable_exp_neg_openBlockQuadAction.integrableOn
      (integrable_exp_neg_quarter_quad.const_mul _).integrableOn hSF_meas.compl hpt_tail
    have hle_full : (∫ X in (openBlockSF β)ᶜ,
        Real.exp (-(9 / 358 : ℝ) * β ^ (1 / 3 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * openBlockQuadAction X)) ≤
        Real.exp (-(9 / 358 : ℝ) * β ^ (1 / 3 : ℝ)) * ((2 : ℝ) ^ 51 * openBlockZGauss) := by
      calc (∫ X in (openBlockSF β)ᶜ,
            Real.exp (-(9 / 358 : ℝ) * β ^ (1 / 3 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * openBlockQuadAction X))
          ≤ ∫ X, Real.exp (-(9 / 358 : ℝ) * β ^ (1 / 3 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * openBlockQuadAction X) :=
            setIntegral_le_integral (integrable_exp_neg_quarter_quad.const_mul _)
              (Eventually.of_forall fun _ => by positivity)
        _ = Real.exp (-(9 / 358 : ℝ) * β ^ (1 / 3 : ℝ)) * ((2 : ℝ) ^ 51 * openBlockZGauss) := by
            rw [integral_const_mul, integral_exp_neg_quarter_quad]
    have hexp_c := exp_neg_mul_rpow_one_third_le (c := (9 / 358 : ℝ)) (by norm_num) hβ_pos
    have hfin : Real.exp (-(9 / 358 : ℝ) * β ^ (1 / 3 : ℝ)) * ((2 : ℝ) ^ 51 * openBlockZGauss) ≤
        ((2 : ℝ) ^ 51 * 6 / (9 / 358 : ℝ) ^ 3 / β) * openBlockZGauss := by
      have hmul := mul_le_mul_of_nonneg_right hexp_c (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 51) openBlockZGauss_pos.le)
      have hrw : 6 / ((9 / 358 : ℝ) ^ 3 * β) * ((2 : ℝ) ^ 51 * openBlockZGauss) =
          ((2 : ℝ) ^ 51 * 6 / (9 / 358 : ℝ) ^ 3 / β) * openBlockZGauss := by ring
      linarith
    exact (hmono_t.trans hle_full).trans hfin
  -- Bound `∫ Rlo * exp(-S₂) / Z_G`
  have hRlo_bound : (∫ X, Rlo X * Real.exp (-openBlockQuadAction X)) / openBlockZGauss ≤
      (179 / 9 + (2128 / 3 : ℝ) * (179 / 12 : ℝ) ^ 2 * 7803) / β := by
    have hrew : (fun X => Rlo X * Real.exp (-openBlockQuadAction X)) =
        fun X => (4 / (9 * β)) * (openBlockNormSq X * Real.exp (-openBlockQuadAction X)) +
          ((2128 / 3 : ℝ) / β) * ((openBlockNormSq X) ^ 2 * Real.exp (-openBlockQuadAction X)) := by
      funext X; dsimp only [Rlo]; ring
    rw [hrew, integral_add
      (((integrable_openBlockNormSq_pow_mul_exp 1 (by omega)).congr
        (Eventually.of_forall fun X => by simp)).const_mul _)
      ((integrable_openBlockNormSq_pow_mul_exp 2 (by omega)).const_mul _),
      integral_const_mul, integral_const_mul, add_div, mul_div_assoc, mul_div_assoc]
    have h1 : (∫ X, openBlockNormSq X * Real.exp (-openBlockQuadAction X)) / openBlockZGauss = 179 / 4 :=
      openBlockGaussExpect_normSq
    have h2 : (∫ X, (openBlockNormSq X) ^ 2 * Real.exp (-openBlockQuadAction X)) / openBlockZGauss ≤
        (179 / 12 : ℝ) ^ 2 * 7803 := openBlockGaussExpect_normSq_sq_le
    rw [h1]
    have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2128 / 3 : ℝ) / β)
    have halg : (4 / (9 * β)) * (179 / 4 : ℝ) + ((2128 / 3 : ℝ) / β) * ((179 / 12 : ℝ) ^ 2 * 7803) =
        (179 / 9 + (2128 / 3 : ℝ) * (179 / 12 : ℝ) ^ 2 * 7803) / β := by ring
    linarith
  have hZpos := openBlockZGauss_pos
  have hdiv_le : openBlockZGauss - (∫ X in (openBlockSF β)ᶜ, Real.exp (-openBlockQuadAction X)) -
      (∫ X, Rlo X * Real.exp (-openBlockQuadAction X)) ≤ openBlockZSF β := by linarith
  have hdiv := (div_le_div_iff_of_pos_right hZpos).mpr hdiv_le
  rw [sub_div, sub_div, div_self hZpos.ne'] at hdiv
  have htail_div : (∫ X in (openBlockSF β)ᶜ, Real.exp (-openBlockQuadAction X)) / openBlockZGauss ≤
      (2 : ℝ) ^ 51 * 6 / (9 / 358 : ℝ) ^ 3 / β :=
    (div_le_iff₀ hZpos).mpr htail_le
  unfold openBlockCLo
  have halg : (179 / 9 + (2128 / 3 : ℝ) * (179 / 12 : ℝ) ^ 2 * 7803 + (2 : ℝ) ^ 51 * 6 / (9 / 358 : ℝ) ^ 3) / β =
      (179 / 9 + (2128 / 3 : ℝ) * (179 / 12 : ℝ) ^ 2 * 7803) / β + (2 : ℝ) ^ 51 * 6 / (9 / 358 : ℝ) ^ 3 / β := by ring
  linarith

/-- **Small-Field Non-Gaussian Upper Bound on `openBlock2x2x2x2`:**
    For all `β ≥ openBlockBetaMin`, `openBlockZSF β / openBlockZGauss ≤ 1 + openBlockCHi / β`. -/
theorem openBlockZSF_div_ZGauss_le {β : ℝ} (hβ : openBlockBetaMin ≤ β) :
    openBlockZSF β / openBlockZGauss ≤ 1 + openBlockCHi / β := by
  have hβ1600 : (1600 : ℝ) ^ 3 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_pos : 0 < β := by linarith
  have hSF_meas : MeasurableSet (openBlockSF β) := measurableSet_openBlockSF β
  let core : Set (Fin 3 → Fin 17 → ℝ) := openBlockSF β ∩ {X | openBlockNormSq X ≤ β ^ (1 / 3 : ℝ) / 30}
  let shell : Set (Fin 3 → Fin 17 → ℝ) := openBlockSF β \ core
  have hcore_meas : MeasurableSet core :=
    hSF_meas.inter (isClosed_le continuous_openBlockNormSq continuous_const).measurableSet
  have hshell_meas : MeasurableSet shell := hSF_meas.diff hcore_meas
  have hcore_sub : core ⊆ openBlockSF β := Set.inter_subset_left
  have hshell_sub : shell ⊆ openBlockSF β := Set.sdiff_subset
  have hunion : openBlockSF β = core ∪ shell := (Set.union_sdiff_cancel hcore_sub).symm
  have hdisj : Disjoint core shell := disjoint_sdiff_self_right
  have hF_core : IntegrableOn (fun X => openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X)) core :=
    integrableOn_openBlockSF_integrand hβ1600 hcore_meas hcore_sub
  have hF_shell : IntegrableOn (fun X => openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X)) shell :=
    integrableOn_openBlockSF_integrand hβ1600 hshell_meas hshell_sub
  have hZ_split : openBlockZSF β =
      (∫ X in core, openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X)) +
        (∫ X in shell, openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X)) := by
    unfold openBlockZSF
    rw [hunion, setIntegral_union hdisj hshell_meas hF_core hF_shell]
  -- Core bound via `X ↦ -X` symmetrization + `cosh(a) ≤ exp(a²/2)` + `exp(u) ≤ 1 + 2u`
  have hcore_symm : ∀ X, -X ∈ core ↔ X ∈ core := fun X => by
    simp only [core, Set.mem_inter_iff, Set.mem_setOf_eq, openBlockSF_neg, openBlockNormSq_neg]
  let U : (Fin 3 → Fin 17 → ℝ) → ℝ := fun X =>
    (4608 / β) * (openBlockNormSq X) ^ 3 + (2128 / (3 * β)) * (openBlockNormSq X) ^ 2
  have hU_nn : ∀ X, 0 ≤ U X := fun X =>
    add_nonneg (mul_nonneg (by positivity) (pow_nonneg (openBlockNormSq_nonneg X) 3))
      (mul_nonneg (by positivity) (sq_nonneg _))
  have hU_int : Integrable (fun X => U X * Real.exp (-openBlockQuadAction X)) := by
    have hrew : (fun X => U X * Real.exp (-openBlockQuadAction X)) =
        fun X => (4608 / β) * ((openBlockNormSq X) ^ 3 * Real.exp (-openBlockQuadAction X)) +
          (2128 / (3 * β)) * ((openBlockNormSq X) ^ 2 * Real.exp (-openBlockQuadAction X)) := by
      funext X; dsimp only [U]; ring
    rw [hrew]
    exact ((integrable_openBlockNormSq_pow_mul_exp 3 (by omega)).const_mul _).add
      ((integrable_openBlockNormSq_pow_mul_exp 2 (by omega)).const_mul _)
  have hcore_pt : ∀ X ∈ core,
      (1 / 2 : ℝ) * (openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X) +
          openBlockHaarJac β (-X) * Real.exp (-openBlockWilsonAction β (-X))) ≤
        (1 + 2 * U X) * Real.exp (-openBlockQuadAction X) := fun X hX => by
    have hM : ∀ Y : Fin 3 → Fin 17 → ℝ, ∀ i : Fin 17,
        vec3Norm (fun c => Y c i) ≤ Real.sqrt (openBlockNormSq Y) := fun Y i => by
      unfold vec3Norm; exact Real.sqrt_le_sqrt (vec3NormSq_link_le_openBlockNormSq Y i)
    have hsqrt4 : ∀ Y, (Real.sqrt (openBlockNormSq Y)) ^ 4 = (openBlockNormSq Y) ^ 2 := fun Y => by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (openBlockNormSq_nonneg Y)]
    have hterm : ∀ Y : Fin 3 → Fin 17 → ℝ,
        openBlockHaarJac β Y * Real.exp (-openBlockWilsonAction β Y) ≤
          Real.exp ((2128 / (3 * β)) * (openBlockNormSq Y) ^ 2) *
            Real.exp (-(β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction Y)) * Real.exp (-openBlockQuadAction Y) := fun Y => by
      have hq := (abs_le.mp (openBlock_wilsonAction_quartic_bound hβ_pos (Real.sqrt_nonneg _) (hM Y))).1
      rw [hsqrt4 Y] at hq
      have hexp : Real.exp (-openBlockWilsonAction β Y) ≤
          Real.exp ((2128 / (3 * β)) * (openBlockNormSq Y) ^ 2) *
            Real.exp (-(β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction Y)) * Real.exp (-openBlockQuadAction Y) := by
        rw [← Real.exp_add, ← Real.exp_add]
        have hrew : (2128 / 3 : ℝ) * (openBlockNormSq Y) ^ 2 / β =
            (2128 / (3 * β)) * (openBlockNormSq Y) ^ 2 := by ring
        exact Real.exp_le_exp.mpr (by linarith)
      calc openBlockHaarJac β Y * Real.exp (-openBlockWilsonAction β Y)
          ≤ 1 * Real.exp (-openBlockWilsonAction β Y) :=
            mul_le_mul_of_nonneg_right (openBlockHaarJac_le_one β Y) (Real.exp_pos _).le
        _ = Real.exp (-openBlockWilsonAction β Y) := one_mul _
        _ ≤ _ := hexp
    have h1 := hterm X
    have h2 := hterm (-X)
    rw [openBlockNormSq_neg, openBlockCubicAction_neg, openBlockQuadAction_neg] at h2
    have hcosh := avg_exp_neg_le_exp_half_sq (β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction X)
    have hcub_sq : (β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction X) ^ 2 / 2 ≤
        (4608 / β) * (openBlockNormSq X) ^ 3 := by
      have hs2 : (β ^ (-(1 / 2 : ℝ))) ^ 2 = β⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]; norm_num [Real.rpow_neg_one]
      rw [mul_pow, hs2]
      have hcs := openBlockCubicAction_sq_le X
      have h1' := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hβ_pos.le)
      have halg : β⁻¹ * (9216 * (openBlockNormSq X) ^ 3) / 2 = (4608 / β) * (openBlockNormSq X) ^ 3 := by ring
      linarith
    have hU_le_half : U X ≤ 1 / 2 := by
      have hN_le : openBlockNormSq X ≤ β ^ (1 / 3 : ℝ) / 30 := hX.2
      have hN_nn : 0 ≤ openBlockNormSq X := openBlockNormSq_nonneg X
      have hcube : (β ^ (1 / 3 : ℝ)) ^ 3 = β := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]; norm_num
      have hN3 : (openBlockNormSq X) ^ 3 / β ≤ 1 / 27000 := by
        have h1' : (openBlockNormSq X) ^ 3 ≤ (β ^ (1 / 3 : ℝ) / 30) ^ 3 :=
          pow_le_pow_left₀ hN_nn hN_le 3
        rw [div_pow, hcube] at h1'
        rw [div_le_iff₀ hβ_pos]; linarith
      have hβ13_ge : (1600 : ℝ) ≤ β ^ (1 / 3 : ℝ) := by
        have ha := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (1600 : ℝ) ^ 3) hβ1600 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have hb : ((1600 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 1600 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1600)]; norm_num
        linarith
      have hN2 : (openBlockNormSq X) ^ 2 / β ≤ 1 / (900 * 1600) := by
        have h1' : (openBlockNormSq X) ^ 2 ≤ (β ^ (1 / 3 : ℝ) / 30) ^ 2 :=
          pow_le_pow_left₀ hN_nn hN_le 2
        have h2' : (β ^ (1 / 3 : ℝ)) ^ 2 * 1600 ≤ β := by
          have := mul_le_mul_of_nonneg_left hβ13_ge (sq_nonneg (β ^ (1 / 3 : ℝ)))
          have h3' : (β ^ (1 / 3 : ℝ)) ^ 2 * β ^ (1 / 3 : ℝ) = β := by
            rw [← pow_succ, hcube]
          linarith
        rw [div_le_iff₀ hβ_pos]
        have hsq' : (openBlockNormSq X) ^ 2 ≤ (β ^ (1 / 3 : ℝ)) ^ 2 / 900 := by
          rw [div_pow] at h1'; norm_num at h1'; exact h1'
        linarith
      dsimp only [U]
      have hrew1 : 4608 / β * openBlockNormSq X ^ 3 = 4608 * (openBlockNormSq X ^ 3 / β) := by ring
      have hrew2 : 2128 / (3 * β) * openBlockNormSq X ^ 2 = (2128 / 3 : ℝ) * (openBlockNormSq X ^ 2 / β) := by ring
      rw [hrew1, hrew2]; linarith
    have hexp_u := exp_le_one_add_two_mul (hU_nn X) hU_le_half
    calc (1 / 2 : ℝ) * (openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X) +
            openBlockHaarJac β (-X) * Real.exp (-openBlockWilsonAction β (-X)))
        ≤ Real.exp ((2128 / (3 * β)) * (openBlockNormSq X) ^ 2) *
            ((Real.exp (β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction X) +
              Real.exp (-(β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction X))) / 2) *
            Real.exp (-openBlockQuadAction X) := by
          have halg : (1 / 2 : ℝ) * (Real.exp ((2128 / (3 * β)) * (openBlockNormSq X) ^ 2) *
              Real.exp (-(β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction X)) * Real.exp (-openBlockQuadAction X) +
            Real.exp ((2128 / (3 * β)) * (openBlockNormSq X) ^ 2) *
              Real.exp (-(β ^ (-(1 / 2 : ℝ)) * (-openBlockCubicAction X))) * Real.exp (-openBlockQuadAction X)) =
            Real.exp ((2128 / (3 * β)) * (openBlockNormSq X) ^ 2) *
              ((Real.exp (β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction X) +
                Real.exp (-(β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction X))) / 2) *
              Real.exp (-openBlockQuadAction X) := by rw [mul_neg, neg_neg]; ring
          linarith
      _ ≤ Real.exp ((2128 / (3 * β)) * (openBlockNormSq X) ^ 2) *
            Real.exp ((β ^ (-(1 / 2 : ℝ)) * openBlockCubicAction X) ^ 2 / 2) *
            Real.exp (-openBlockQuadAction X) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le) (Real.exp_pos _).le
      _ ≤ Real.exp (U X) * Real.exp (-openBlockQuadAction X) := by
          rw [← Real.exp_add]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
          dsimp only [U]; linarith
      _ ≤ (1 + 2 * U X) * Real.exp (-openBlockQuadAction X) :=
          mul_le_mul_of_nonneg_right hexp_u (Real.exp_pos _).le
  have hcore_int : (∫ X in core, openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X)) / openBlockZGauss ≤
      1 + (2 * (4608 * (179 / 12 : ℝ) ^ 3 * 1989765 + (2128 / 3 : ℝ) * (179 / 12 : ℝ) ^ 2 * 7803)) / β := by
    have hsymm := setIntegral_symm_neg hcore_meas hcore_symm _ hF_core
    have hF_core_neg : IntegrableOn (fun X => openBlockHaarJac β (-X) * Real.exp (-openBlockWilsonAction β (-X))) core := by
      rw [← integrable_indicator_iff hcore_meas] at hF_core ⊢
      have hcomp : core.indicator (fun Y => openBlockHaarJac β (-Y) * Real.exp (-openBlockWilsonAction β (-Y))) =
          fun X => core.indicator (fun Y => openBlockHaarJac β Y * Real.exp (-openBlockWilsonAction β Y)) (-X) := by
        funext X
        by_cases hX : X ∈ core
        · rw [Set.indicator_of_mem hX, Set.indicator_of_mem ((hcore_symm X).mpr hX)]
        · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem (mt (hcore_symm X).mp hX)]
      rw [hcomp]; exact hF_core.comp_neg
    have hdom_int : Integrable (fun X => (1 + 2 * U X) * Real.exp (-openBlockQuadAction X)) := by
      have hrew : (fun X => (1 + 2 * U X) * Real.exp (-openBlockQuadAction X)) =
          fun X => Real.exp (-openBlockQuadAction X) + 2 * (U X * Real.exp (-openBlockQuadAction X)) := by
        funext X; ring
      rw [hrew]; exact integrable_exp_neg_openBlockQuadAction.add (hU_int.const_mul 2)
    have hle1 : (∫ X in core, openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X)) ≤
        ∫ X in core, (1 + 2 * U X) * Real.exp (-openBlockQuadAction X) := by
      rw [hsymm, ← integral_const_mul]
      exact setIntegral_mono_on ((hF_core.add hF_core_neg).const_mul _) hdom_int.integrableOn hcore_meas hcore_pt
    have hle2 : (∫ X in core, (1 + 2 * U X) * Real.exp (-openBlockQuadAction X)) ≤
        ∫ X, (1 + 2 * U X) * Real.exp (-openBlockQuadAction X) :=
      setIntegral_le_integral hdom_int (Eventually.of_forall fun X => by
        have := hU_nn X; positivity)
    have hrew_full : (∫ X, (1 + 2 * U X) * Real.exp (-openBlockQuadAction X)) =
        openBlockZGauss + 2 * (∫ X, U X * Real.exp (-openBlockQuadAction X)) := by
      have hrew : (fun X => (1 + 2 * U X) * Real.exp (-openBlockQuadAction X)) =
          fun X => Real.exp (-openBlockQuadAction X) + 2 * (U X * Real.exp (-openBlockQuadAction X)) := by
        funext X; ring
      rw [hrew, integral_add integrable_exp_neg_openBlockQuadAction (hU_int.const_mul 2), integral_const_mul]
      rfl
    have hU_exp : (∫ X, U X * Real.exp (-openBlockQuadAction X)) / openBlockZGauss ≤
        (4608 * (179 / 12 : ℝ) ^ 3 * 1989765 + (2128 / 3 : ℝ) * (179 / 12 : ℝ) ^ 2 * 7803) / β := by
      have hrew : (fun X => U X * Real.exp (-openBlockQuadAction X)) =
          fun X => (4608 / β) * ((openBlockNormSq X) ^ 3 * Real.exp (-openBlockQuadAction X)) +
            (2128 / (3 * β)) * ((openBlockNormSq X) ^ 2 * Real.exp (-openBlockQuadAction X)) := by
        funext X; dsimp only [U]; ring
      rw [hrew, integral_add
        ((integrable_openBlockNormSq_pow_mul_exp 3 (by omega)).const_mul _)
        ((integrable_openBlockNormSq_pow_mul_exp 2 (by omega)).const_mul _),
        integral_const_mul, integral_const_mul, add_div, mul_div_assoc, mul_div_assoc]
      have h3 := mul_le_mul_of_nonneg_left openBlockGaussExpect_normSq_cube_le (by positivity : (0 : ℝ) ≤ 4608 / β)
      have h2 := mul_le_mul_of_nonneg_left openBlockGaussExpect_normSq_sq_le (by positivity : (0 : ℝ) ≤ 2128 / (3 * β))
      have halg : (4608 / β) * ((179 / 12 : ℝ) ^ 3 * 1989765) +
            (2128 / (3 * β)) * ((179 / 12 : ℝ) ^ 2 * 7803) =
          (4608 * (179 / 12 : ℝ) ^ 3 * 1989765 + (2128 / 3 : ℝ) * (179 / 12 : ℝ) ^ 2 * 7803) / β := by ring
      unfold openBlockGaussExpect at h3 h2
      linarith
    have hdiv := (div_le_div_iff_of_pos_right openBlockZGauss_pos).mpr ((hle1.trans hle2).trans hrew_full.le)
    rw [add_div, div_self openBlockZGauss_pos.ne', mul_div_assoc] at hdiv
    have halg : 2 * ((4608 * (179 / 12 : ℝ) ^ 3 * 1989765 + (2128 / 3 : ℝ) * (179 / 12 : ℝ) ^ 2 * 7803) / β) =
        2 * (4608 * (179 / 12 : ℝ) ^ 3 * 1989765 + (2128 / 3 : ℝ) * (179 / 12 : ℝ) ^ 2 * 7803) / β := by ring
    linarith
  -- Shell bound via Young's inequality + exponential Markov with `exp(-(1/4) S₂)`
  have hshell_int : (∫ X in shell, openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X)) / openBlockZGauss ≤
      (4 * (2 : ℝ) ^ 51 * 6 * (3580 : ℝ) ^ 3) / β := by
    have hpt_sh : ∀ X ∈ shell,
        openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X) ≤
          (4 * Real.exp (-(1 / 3580 : ℝ) * β ^ (1 / 3 : ℝ))) *
            Real.exp (-(1 / 4 : ℝ) * openBlockQuadAction X) := fun X hX => by
      have hXsf : X ∈ openBlockSF β := hX.1
      have hXgt : β ^ (1 / 3 : ℝ) / 30 < openBlockNormSq X := by
        have hnot : X ∉ core := hX.2
        simp only [core, Set.mem_inter_iff, Set.mem_setOf_eq, not_and, not_le] at hnot
        exact hnot hXsf
      have hS2 : (1 / 895 : ℝ) * β ^ (1 / 3 : ℝ) ≤ openBlockQuadAction X := by
        have := openBlockQuadAction_ge_normSq X
        linarith
      have h1 := openBlockSF_integrand_le_four_exp_neg_half hβ1600 hXsf
      have h2 : Real.exp (-(1 / 2 : ℝ) * openBlockQuadAction X) ≤
          Real.exp (-(1 / 3580 : ℝ) * β ^ (1 / 3 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * openBlockQuadAction X) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc openBlockHaarJac β X * Real.exp (-openBlockWilsonAction β X)
          ≤ 4 * Real.exp (-(1 / 2 : ℝ) * openBlockQuadAction X) := h1
        _ ≤ 4 * (Real.exp (-(1 / 3580 : ℝ) * β ^ (1 / 3 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * openBlockQuadAction X)) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = _ := by ring
    have hle1 := setIntegral_mono_on hF_shell (integrable_exp_neg_quarter_quad.const_mul _).integrableOn
      hshell_meas hpt_sh
    have hle2 : (∫ X in shell, (4 * Real.exp (-(1 / 3580 : ℝ) * β ^ (1 / 3 : ℝ))) *
          Real.exp (-(1 / 4 : ℝ) * openBlockQuadAction X)) ≤
        (4 * Real.exp (-(1 / 3580 : ℝ) * β ^ (1 / 3 : ℝ))) * ((2 : ℝ) ^ 51 * openBlockZGauss) := by
      calc (∫ X in shell, (4 * Real.exp (-(1 / 3580 : ℝ) * β ^ (1 / 3 : ℝ))) *
            Real.exp (-(1 / 4 : ℝ) * openBlockQuadAction X))
          ≤ ∫ X, (4 * Real.exp (-(1 / 3580 : ℝ) * β ^ (1 / 3 : ℝ))) *
              Real.exp (-(1 / 4 : ℝ) * openBlockQuadAction X) :=
            setIntegral_le_integral (integrable_exp_neg_quarter_quad.const_mul _)
              (Eventually.of_forall fun _ => by positivity)
        _ = (4 * Real.exp (-(1 / 3580 : ℝ) * β ^ (1 / 3 : ℝ))) * ((2 : ℝ) ^ 51 * openBlockZGauss) := by
            rw [integral_const_mul, integral_exp_neg_quarter_quad]
    have hexp_c := exp_neg_mul_rpow_one_third_le (c := (1 / 3580 : ℝ)) (by norm_num) hβ_pos
    have hdiv := (div_le_div_iff_of_pos_right openBlockZGauss_pos).mpr (hle1.trans hle2)
    rw [← mul_assoc, mul_div_cancel_right₀ _ openBlockZGauss_pos.ne'] at hdiv
    have hfin : (4 * Real.exp (-(1 / 3580 : ℝ) * β ^ (1 / 3 : ℝ))) * (2 : ℝ) ^ 51 ≤
        (4 * (2 : ℝ) ^ 51 * 6 * (3580 : ℝ) ^ 3) / β := by
      have hmul := mul_le_mul_of_nonneg_left hexp_c (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ 51)
      have hrw : 4 * (2 : ℝ) ^ 51 * (6 / ((1 / 3580 : ℝ) ^ 3 * β)) =
          (4 * (2 : ℝ) ^ 51 * 6 * (3580 : ℝ) ^ 3) / β := by ring
      linarith
    linarith
  rw [hZ_split, add_div]
  unfold openBlockCHi
  have halg : (2 * (4608 * (179 / 12 : ℝ) ^ 3 * 1989765 + (2128 / 3 : ℝ) * (179 / 12 : ℝ) ^ 2 * 7803) +
      4 * (2 : ℝ) ^ 51 * 6 * (3580 : ℝ) ^ 3) / β =
      2 * (4608 * (179 / 12 : ℝ) ^ 3 * 1989765 + (2128 / 3 : ℝ) * (179 / 12 : ℝ) ^ 2 * 7803) / β +
      4 * (2 : ℝ) ^ 51 * 6 * (3580 : ℝ) ^ 3 / β := by ring
  linarith

/-- **Headline Theorem (Section 2): Exact `O(β⁻¹)` Small-Field Non-Gaussian Log-Ratio Bound:**
    Including BOTH the exact 17-link `S³` Haar-measure Jacobian AND the exact 4-link non-Abelian
    `SU(2)` Wilson action on `openBlock2x2x2x2`, for ALL `β ≥ openBlockBetaMin`:
      `|Real.log (openBlockZSF β / openBlockZGauss)| ≤ openBlockCFluct / β`.
    Notice the complete absence of any `O(β^(-1/2))` term (cancelled identically by `X ↦ -X`
    symmetrization of the 3-gluon cubic vertex). -/
theorem openBlock_smallField_nongaussian_log_ratio_le {β : ℝ} (hβ : openBlockBetaMin ≤ β) :
    |Real.log (openBlockZSF β / openBlockZGauss)| ≤ openBlockCFluct / β := by
  have hβ_pos : 0 < β := lt_of_lt_of_le openBlockBetaMin_pos hβ
  have h2Clo : 2 * openBlockCLo ≤ β := le_trans (le_max_right _ _) hβ
  have hlo := openBlockZSF_div_ZGauss_ge hβ
  have hhi := openBlockZSF_div_ZGauss_le hβ
  set u : ℝ := openBlockCLo / β
  have hu0 : 0 ≤ u := div_nonneg openBlockCLo_pos.le hβ_pos.le
  have hu1 : u ≤ 1 / 2 := by
    dsimp only [u]; rw [div_le_iff₀ hβ_pos]; linarith
  have hR_pos : 0 < openBlockZSF β / openBlockZGauss := by
    have : (1 / 2 : ℝ) ≤ 1 - u := by linarith
    linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hlog_u := log_one_sub_ge_neg_sub_sq hu0 hu1
    have hlog_mono : Real.log (1 - u) ≤ Real.log (openBlockZSF β / openBlockZGauss) :=
      Real.log_le_log (by linarith) hlo
    have hu2 : u ^ 2 ≤ u := by nlinarith
    have hC1 : 2 * openBlockCLo ≤ openBlockCFluct := le_max_left _ _
    have hdiv : 2 * u ≤ openBlockCFluct / β := by
      dsimp only [u]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hC1 hβ_pos.le
    linarith
  · have hlog_hi := Real.log_le_sub_one_of_pos hR_pos
    have hC2 : openBlockCHi ≤ openBlockCFluct := le_max_right _ _
    have hdiv : openBlockCHi / β ≤ openBlockCFluct / β :=
      div_le_div_of_nonneg_right hC2 hβ_pos.le
    linarith

end SmallFieldNonGaussianRemainder

-- ============================================================================
-- Section 3: Direct Discharge of `hfluct` in `SU24DBlockOneLoopRGFlowDerivation`
-- ============================================================================

section OneLoopRGFlowDischarge

/-- **Headline Theorem (Section 3): Direct Discharge of the Small-Field Fluctuation Input `hfluct`
    in `SU24DBlockOneLoopRGFlowDerivation.exists_uv_beta_threshold_for_one_loop_step`:**
    For any large-field coupling factor `C_LF ≥ 0`, there exists an explicit volume-uniform UV
    threshold `β_UV ≥ max 64 (3 * b0LatDyadic)` such that for ALL `β ≥ β_UV`, the actual
    non-Gaussian small-field log-ratio `|log(Z_SF(β) / Z_Gauss)|` on `openBlock2x2x2x2` plus the
    volume-uniform 4D large-field cluster tail is bounded by `b0LatDyadic / 4`:
      `|Real.log (openBlockZSF β / openBlockZGauss)| + C_LF * largeFieldClusterTail β ≤ b0LatDyadic / 4`.
    This closes the `O(β⁻¹)` small-field non-Gaussian remainder gap on the `2^4` block; the
    infinite-volume one-loop decrement in the running-coupling equation remains a separate
    input. The bound uses the smaller half-Wilson decrement as a sufficient tolerance. -/
theorem openBlock_discharges_one_loop_uv_threshold {C_LF : ℝ} (hCLF : 0 ≤ C_LF) :
    ∃ β_UV : ℝ, max 64 (3 * b0LatDyadic) ≤ β_UV ∧ openBlockBetaMin ≤ β_UV ∧
      ∀ β : ℝ, β_UV ≤ β →
        |Real.log (openBlockZSF β / openBlockZGauss)| + C_LF * largeFieldClusterTail β ≤
          b0LatDyadic / 4 := by
  rcases exists_uv_beta_threshold_for_one_loop_step openBlockCFluct_pos.le hCLF with
    ⟨β₀, hβ₀_ge, hβ₀_bound⟩
  refine ⟨max β₀ openBlockBetaMin, le_trans hβ₀_ge (le_max_left _ _), le_max_right _ _, ?_⟩
  intro β hβ
  have h1 := openBlock_smallField_nongaussian_log_ratio_le (le_trans (le_max_right _ _) hβ)
  have h2 := hβ₀_bound β (le_trans (le_max_left _ _) hβ)
  linarith

end OneLoopRGFlowDischarge

end

#print axioms s3_haar_jacobian_bounds
#print axioms s3_haar_log_jacobian_bound
#print axioms openBlock_haar_curvature_expectation
#print axioms openBlock_smallField_nongaussian_log_ratio_le
#print axioms openBlock_discharges_one_loop_uv_threshold

end MathIR.YM.SU24DBlockNonGaussianRemainder
