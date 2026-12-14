/-
  MathIR/YM/SU2FluctuationDobrushinImprovementBridge.lean
  -------------------------------------------------------
  Exact Universal `S³` Schwinger–Dyson Variance Collapse on `SU(2)` and
  Fluctuation-Response 4× Improvement of the 4D `SU(2)` Dobrushin Uniqueness Threshold
  (`leanprover/lean4:v4.32.0`, targeted Mathlib submodules, zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Directive (Categories C & D — Priorities A, B & C):
  Reuses `ContinuousS3IntegralBridge` (`s3Weight`, `s3Moment`, `s3Moment_zero_pos`,
  `s3Moment_sd_base`, `s3Moment_sd_succ`),
  `SU2HaarWeylPushforwardBridge` (`su2Haar`, `halfReTr`),
  `PhysicalSixStapleMarginalBridge` (`gibbsCov`, `gibbsCov_sq_le`, `gibbsVariance_popoviciu`,
  `hasDerivAt_integral_mul_exp_linear`), and
  `SU2WilsonPhysicalMixingAndGapBridge` (`gibbsAvg`, `wilsonLinkPot`,
  `wilsonLinkPot_single_staple_perturbation`, `su2Wilson4DDobrushinThreshold`,
  `su2Wilson4DDobrushinCoeff`, `su2Wilson4DDobrushinMass`),
  plus `DobrushinUniformVolumePoincareBridge` and `YMMasterSynthesisBridge`.

  What IS formally proved in this module:
    1. **Exact Universal `S³` Schwinger–Dyson First-Moment Bounds & Variance Collapse (Section 1):**
       - Defines `s3Mean z := s3Moment z 1 / s3Moment z 0` and
         `s3Var z := s3Moment z 2 / s3Moment z 0 - (s3Mean z) ^ 2`.
       - Proves `s3Var_eq_integral`, `s3Var_pos`, `s3Mean_zero`, `s3Var_zero` (`= 1 / 4` directly
         from `s3Moment_sd_succ 0 0`), `s3Mean_pos` (`z > 0`), `s3Mean_nonneg` (`z ≥ 0`),
         `s3Mean_lt_one`, `s3Mean_le_one`, and the exact Schwinger–Dyson identity
         `s3Var_sd_identity`: `s3Var z = 1 - (3 / z) * s3Mean z - (s3Mean z)^2` (`z ≠ 0`).
       - Proves the exact `S³` magnetization quadratic inequality `s3Mean_sd_quadratic`:
         `z * (s3Mean z)^2 + 3 * s3Mean z < z` and sharp upper bound `s3Mean_lt_quadratic_upper`:
         `s3Mean z < (-3 + Real.sqrt (9 + 4 * z ^ 2)) / (2 * z)` for all `z > 0`.
       - Establishes the higher-order Schwinger–Dyson IBP identities and Gauss continued-fraction
         functional equation `s3BesselRatio m z = z / ((2 m + 4) + z * s3BesselRatio (m + 1) z)` (`s3BesselRatio_eq_cfStep`, `z > 0`)
         for the `S³` Poisson moments `∫_{-1}^1 (1 - x²)^m s3Weight z x dx`, proving:
         * `s3BesselRatio_sd_quadratic` (private, `z > 0`): `z * (s3BesselRatio m z)^2 + (2 m + 3) * s3BesselRatio m z ≤ z`;
         * `s3Mean_gt_div_add_four`: **`z / (z + 4) < s3Mean z`** for ALL `z > 0`;
         * `s3Mean_ge_div_add_two`: **`z / (z + 2) ≤ s3Mean z`** for ALL `z ≥ 6`;
         * `s3Var_lt_five_mul_div_sq`: `s3Var z < (5 * z + 4) / (z + 4)^2` for ALL `z > 0`;
         * `s3Var_le_sub_two_div_sq`: **`s3Var z ≤ (z - 2) / (z + 2)^2 < 1 / z`** for ALL `z ≥ 6`;
         * `s3Var_neg`: `s3Var (-z) = s3Var z` for ALL `z : ℝ`;
         * `s3Var_le_one_fourth`: **`s3Var z ≤ 1 / 4`** for ALL `z : ℝ` (sharp global ceiling,
           attained at `z = 0`);
         * `s3Var_le_three_halves_div` & `s3Var_le_three_div`:
           **`s3Var z ≤ (3 / 2) / z ≤ 3 / z`** for ALL `z > 0`;
         * `s3Var_le_min_one_fourth_three_div`: `s3Var z ≤ min (1 / 4) (3 / z)` for ALL `z > 0`;
         * `tendsto_s3Var_atTop`: `Filter.Tendsto s3Var Filter.atTop (nhds 0)` (exact universal
           variance collapse as `z → ∞`);
         * `tendsto_s3Mean_atTop`: `Filter.Tendsto s3Mean Filter.atTop (nhds 1)`.
    2. **Transfer of Variance Collapse to Tilted `SU(2)` Wilson Measures (Section 2):**
       - Transfers `s3Mean` and `s3Var` directly to tilted single-link Wilson expectations and
         variances on `SU2Mat` (`tiltedSU2MatExpect`, `tiltedSU2MatVar`) for any probability
         measure `μ` satisfying the Weyl semicircle pushforward law `HasSU2MatWeylLaw μ`.
    3. **Fluctuation-Response Mean-Value Dobrushin Contraction Bound (Section 3):**
       - `hasDerivAt_gibbsExpect_linear_cross`: exact cross-observable fluctuation-response
         derivative `d/dt E_t[f] = Cov_t(f, A)` for any bounded measurable `f, A, S` on `(G, μ)`.
       - `abs_gibbsCov_le_popoviciu`: `|Cov_V(f, A)| ≤ (1 / 4) * (d - c) * (b - a)` via
         Cauchy–Schwarz (`gibbsCov_sq_le`) and Popoviciu (`gibbsVariance_popoviciu`).
       - `gibbsAvg_diff_le_quarter_osc`: Mean Value Theorem contraction
         `|gibbsAvg μ h₁ f - gibbsAvg μ h₂ f| ≤ (1 / 4) * (d - c) * (b - a)` for
         `c ≤ h₁ - h₂ ≤ d`, `a ≤ f ≤ b`, yielding `≤ (δ / 2) * (b - a)` under `|h₁ - h₂| ≤ δ`
         (4× sharper than the pointwise density-ratio bound `1 - exp(-2 * δ) ≈ 2 * δ`).
       - `su2_wilson_single_link_fluctuation_dobrushin` &
         `su2Haar_wilson_single_link_fluctuation_dobrushin`: unconditional instantiation on the
         physical 4D `SU(2)` single-link potential `wilsonLinkPot` with the canonical normalized
         Haar probability measure `su2Haar`, proving **`C_{ℓ,ℓ'} ≤ β`** for all `β ≥ 0`.
    4. **Nearly 4× Expanded 4D `SU(2)` Uniform-in-Volume Dobrushin Uniqueness & Gap (Section 4):**
       - `su2Wilson4DImprovedThreshold := 1 / 18` (`≈ 0.05556`),
         `su2Wilson4DImprovedCoeff β := 18 * β`,
         `su2Wilson4DImprovedMass β := Real.log (1 / (18 * β))`.
       - `su2_wilson_4d_threshold_strictly_improved`: proves
         `su2Wilson4DDobrushinThreshold < su2Wilson4DImprovedThreshold` and
         `(34 / 9) * su2Wilson4DDobrushinThreshold ≤ su2Wilson4DImprovedThreshold`
         (strictly > 3.77×, numerically 3.887× expansion over `(1/4) log(18/17) ≈ 0.01429`).
       - `su2_wilson_4d_improved_contraction_strictly_sharper`: proves `18 * β < 18 * (1 - exp(-4β))`
         for all `0 < β < 1 / 18`, strictly improving both the spatial decay mass and the
         uniform-in-volume Poincaré spectral gap across the entire prior regime.
       - `su2_wilson_4d_improved_uniform_mixing_and_poincare` & `su2_wilson_4d_improved_os_mass_gap`:
         plugs `α'(β) = 18 * β < 1` directly into `DobrushinUniformVolumePoincareBridge` and
         `YMMasterSynthesisBridge` across the expanded uniform-in-volume regime `0 < β < 1 / 18`.

  `what_it_does_not_establish`:
    - The uniform-in-volume 4D Dobrushin uniqueness regime is expanded from `[0, (1/4) log(18/17))`
      to `[0, 1/18)`; this remains a strong-coupling regime and does NOT establish Dobrushin
      uniqueness, mixing, or a mass gap at intermediate/weak coupling (`β → ∞`) or in the 4D
      continuum limit (`a → 0`).
    - In `su2Mat_tilted_var_collapse`, the Weyl semicircle pushforward identity `HasSU2MatWeylLaw`
      is an explicit hypothesis for `SU2Mat` measures (while the fluctuation-response single-link
      Dobrushin bound `su2Haar_wilson_single_link_fluctuation_dobrushin` is 100% unconditional
      on `SU2HaarWeylPushforward.su2Haar`).
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.SU2HaarWeylPushforwardBridge
import MathIR.YM.PhysicalSixStapleMarginalBridge
import MathIR.YM.SU2WilsonPhysicalMixingAndGapBridge

set_option maxHeartbeats 600000

open scoped BigOperators RealInnerProductSpace
open MeasureTheory Set Filter
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.PhysicalSixStapleMarginal
open MathIR.YM.DobrushinUniformVolumePoincare
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.YMMasterSynthesis
open MathIR.YM.SU2WilsonPhysicalMixingAndGap

namespace MathIR.YM.SU2FluctuationDobrushinImprovement

-- ============================================================================
-- Section 1: Exact Universal `S³` Schwinger–Dyson First-Moment Bounds &
--            Universal Variance Collapse (`s3Var z ≤ min(1/4, (3/2)/z) → 0`)
-- ============================================================================

section S3VarianceCollapse

/-- Continuous single-link `S³` magnetization (mean half-trace) `μ(z) = m₁(z) / m₀(z)`. -/
noncomputable def s3Mean (z : ℝ) : ℝ :=
  s3Moment z 1 / s3Moment z 0

/-- Continuous single-link `S³` susceptibility (variance of half-trace)
    `χ(z) = m₂(z) / m₀(z) - μ(z)²`. -/
noncomputable def s3Var (z : ℝ) : ℝ :=
  s3Moment z 2 / s3Moment z 0 - (s3Mean z) ^ 2

/-- Centered-square integral formula for `s3Var z`. -/
theorem s3Var_eq_integral (z : ℝ) :
    s3Var z = (∫ x in (-1 : ℝ)..1, (x - s3Mean z) ^ 2 * s3Weight z x) / s3Moment z 0 := by
  set μ : ℝ := s3Mean z
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hpt : ∀ x : ℝ,
      (x - μ) ^ 2 * s3Weight z x =
        (x ^ 2 * s3Weight z x - (2 * μ) * (x ^ 1 * s3Weight z x)) +
          (μ ^ 2) * (x ^ 0 * s3Weight z x) := fun x => by ring
  have i0 := (s3Moment_integrable z 0 (-1) 1).const_mul (μ ^ 2)
  have i1 := (s3Moment_integrable z 1 (-1) 1).const_mul (2 * μ)
  have i2 := s3Moment_integrable z 2 (-1) 1
  have hint :
      (∫ x in (-1 : ℝ)..1, (x - μ) ^ 2 * s3Weight z x) =
        s3Moment z 2 - 2 * μ * s3Moment z 1 + μ ^ 2 * s3Moment z 0 := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (i2.sub i1) i0,
        intervalIntegral.integral_sub i2 i1,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rfl
  rw [hint]
  unfold s3Var
  have hμ : μ * s3Moment z 0 = s3Moment z 1 := div_mul_cancel₀ _ (ne_of_gt hm0)
  have hμ_eq : μ = s3Mean z := rfl
  field_simp [ne_of_gt hm0]
  rw [← hμ, ← hμ_eq]
  ring

/-- Strict positivity of the continuous `S³` variance: `0 < s3Var z` for every `z : ℝ`. -/
theorem s3Var_pos (z : ℝ) : 0 < s3Var z := by
  rw [s3Var_eq_integral]
  refine div_pos ?_ (s3Moment_zero_pos z)
  have hcont : Continuous (fun x : ℝ => (x - s3Mean z) ^ 2 * s3Weight z x) :=
    ((continuous_id.sub continuous_const).pow 2).mul (s3Weight_continuous z)
  refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
    hcont.continuousOn (fun x _ => mul_nonneg (sq_nonneg _) (s3Weight_nonneg z x)) ?_
  by_cases h0 : s3Mean z = 0
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [h0, sub_zero]
    exact mul_pos (by norm_num) (s3Weight_pos z (1 / 2) ⟨by norm_num, by norm_num⟩)
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hsq : 0 < (0 - s3Mean z) ^ 2 := by rw [zero_sub, neg_sq]; exact sq_pos_of_ne_zero h0
    exact mul_pos hsq (s3Weight_pos z 0 ⟨by norm_num, by norm_num⟩)

/-- **Exact Continuous Schwinger–Dyson Variance Identity (`z ≠ 0`):**
    `s3Var z = 1 - (3 / z) * s3Mean z - (s3Mean z)²`. -/
theorem s3Var_sd_identity {z : ℝ} (hz : z ≠ 0) :
    s3Var z = 1 - (3 / z) * s3Mean z - (s3Mean z) ^ 2 := by
  have hm0 : s3Moment z 0 ≠ 0 := ne_of_gt (s3Moment_zero_pos z)
  have hsd := s3Moment_sd_base z
  unfold s3Var s3Mean
  have hm2 : s3Moment z 2 / s3Moment z 0 = 1 - (3 / z) * (s3Moment z 1 / s3Moment z 0) := by
    field_simp [hz, hm0]
    linarith
  rw [hm2]

/-- Parity of `s3Moment` under sign flip `z ↦ -z`:
    `s3Moment (-z) k = (-1)^k * s3Moment z k`. -/
lemma s3Moment_neg (z : ℝ) (k : ℕ) : s3Moment (-z) k = (-1 : ℝ) ^ k * s3Moment z k := by
  unfold s3Moment
  have hcomp := intervalIntegral.integral_comp_neg
    (f := fun x : ℝ => x ^ k * s3Weight (-z) x) (a := (-1 : ℝ)) (b := 1)
  norm_num at hcomp
  rw [← hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  unfold s3Weight
  have hneg : (-x) ^ k = (-1 : ℝ) ^ k * x ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  have hexp : -z * -x = z * x := by ring
  have hsq : (-x) ^ 2 = x ^ 2 := neg_sq x
  rw [hneg, hexp, hsq]
  ring

/-- Exact zero-field mean: `s3Mean 0 = 0`. -/
theorem s3Mean_zero : s3Mean 0 = 0 := by
  have h1 : s3Moment 0 1 = -s3Moment 0 1 := by
    have h := s3Moment_neg 0 1
    simpa using h
  unfold s3Mean
  have h0 : s3Moment 0 1 = 0 := by linarith
  rw [h0, zero_div]

/-- Exact zero-field variance: `s3Var 0 = 1 / 4`, proved in 2 lines from `s3Moment_sd_succ 0 0`. -/
theorem s3Var_zero : s3Var 0 = 1 / 4 := by
  have hsd := s3Moment_sd_succ 0 0
  norm_num at hsd
  have hm0 : s3Moment 0 0 ≠ 0 := ne_of_gt (s3Moment_zero_pos 0)
  unfold s3Var
  rw [s3Mean_zero]
  field_simp [hm0]
  linarith

/-- Parity of `s3Mean` under sign flip: `s3Mean (-z) = -s3Mean z`. -/
theorem s3Mean_neg (z : ℝ) : s3Mean (-z) = -s3Mean z := by
  unfold s3Mean
  rw [s3Moment_neg z 1, s3Moment_neg z 0]
  ring

/-- Exact even symmetry of `s3Var`: `s3Var (-z) = s3Var z` for all `z : ℝ`. -/
theorem s3Var_neg (z : ℝ) : s3Var (-z) = s3Var z := by
  unfold s3Var
  rw [s3Moment_neg z 2, s3Moment_neg z 0, s3Mean_neg z]
  ring

-- Higher-order `S³` Poisson moments and Gauss continued-fraction identity (IBP)

/-- Higher-order `S³` Poisson moment `J_m(z) = ∫_{-1}^1 (1 - x²)^m s3Weight z x dx`. -/
private noncomputable def s3Poisson (m : ℕ) (z : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m * s3Weight z x

/-- Weighted first moment `X_m(z) = ∫_{-1}^1 x * (1 - x²)^m * s3Weight z x dx`. -/
private noncomputable def s3XPoisson (m : ℕ) (z : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, x * (1 - x ^ 2) ^ m * s3Weight z x

/-- Normalized ratio `r_m(z) = (z / (2 m + 3)) * (J_{m+1}(z) / J_m(z))`. -/
private noncomputable def s3BesselRatio (m : ℕ) (z : ℝ) : ℝ :=
  (z / (2 * (m : ℝ) + 3)) * (s3Poisson (m + 1) z / s3Poisson m z)

private lemma s3Poisson_integrable (m : ℕ) (z : ℝ) :
    IntervalIntegrable (fun x => (1 - x ^ 2) ^ m * s3Weight z x) volume (-1) 1 :=
  (((continuous_const.sub (continuous_pow 2)).pow m).mul (s3Weight_continuous z)).intervalIntegrable
    (-1) 1

private lemma s3XPoisson_integrable (m : ℕ) (z : ℝ) :
    IntervalIntegrable (fun x => x * (1 - x ^ 2) ^ m * s3Weight z x) volume (-1) 1 :=
  ((continuous_id.mul ((continuous_const.sub (continuous_pow 2)).pow m)).mul
    (s3Weight_continuous z)).intervalIntegrable (-1) 1

private lemma s3Poisson_pos (m : ℕ) (z : ℝ) : 0 < s3Poisson m z := by
  have hcont : Continuous (fun x : ℝ => (1 - x ^ 2) ^ m * s3Weight z x) :=
    ((continuous_const.sub (continuous_pow 2)).pow m).mul (s3Weight_continuous z)
  refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hcont.continuousOn
    (fun x hx => mul_nonneg (pow_nonneg (by nlinarith [hx.1, hx.2]) m) (s3Weight_nonneg z x))
    ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
  simpa using s3Weight_pos z 0 ⟨by norm_num, by norm_num⟩

private noncomputable def s3Kernel (m : ℕ) (x : ℝ) : ℝ :=
  (1 - x ^ 2) ^ (m + 1) * Real.sqrt (1 - x ^ 2)

private lemma hasDerivAt_s3Kernel (m : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (s3Kernel m)
      (-(2 * (m : ℝ) + 3) * x * (1 - x ^ 2) ^ m * Real.sqrt (1 - x ^ 2)) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hne : 1 - x ^ 2 ≠ 0 := ne_of_gt hpos
  have hsq_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - (2 : ℕ) * x ^ (2 - 1)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
    convert hsub using 1
    norm_num
  have hpow : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (1 - x ^ 2) ^ m * (-2 * x)) x := by
    simpa [Nat.add_sub_cancel] using h1.fun_pow (m + 1)
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x := h1.sqrt hne
  have hmul : HasDerivAt (s3Kernel m)
      ((((m + 1 : ℕ) : ℝ) * (1 - x ^ 2) ^ m * (-2 * x)) * Real.sqrt (1 - x ^ 2) +
        (1 - x ^ 2) ^ (m + 1) * ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2)))) x :=
    hpow.mul hsqrt
  convert hmul using 1
  rw [pow_succ]
  field_simp [hsq_ne]
  rw [Real.sq_sqrt hpos.le]
  push_cast
  ring

/-- First exact higher-order IBP identity:
    `z * s3Poisson (m + 1) z = (2 m + 3) * s3XPoisson m z`. -/
private lemma s3Poisson_ibp_first (m : ℕ) (z : ℝ) :
    z * s3Poisson (m + 1) z = (2 * (m : ℝ) + 3) * s3XPoisson m z := by
  let F : ℝ → ℝ := fun x => s3Kernel m x * Real.exp (z * x)
  let f : ℝ → ℝ := fun x =>
    z * ((1 - x ^ 2) ^ (m + 1) * s3Weight z x) -
      (2 * (m : ℝ) + 3) * (x * (1 - x ^ 2) ^ m * s3Weight z x)
  have hF_cont : ContinuousOn F (Icc (-1 : ℝ) 1) := by
    have : Continuous F := by
      unfold F s3Kernel; fun_prop
    exact this.continuousOn
  have hF_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (f x) x := by
    intro x hx
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (z * t)) (Real.exp (z * x) * z) x := by
      simpa using ((hasDerivAt_id x).const_mul z).exp
    have hprod : HasDerivAt F
        ((-(2 * (m : ℝ) + 3) * x * (1 - x ^ 2) ^ m * Real.sqrt (1 - x ^ 2)) * Real.exp (z * x) +
          s3Kernel m x * (Real.exp (z * x) * z)) x :=
      (hasDerivAt_s3Kernel m hx).mul hexp
    convert hprod using 1
    simp only [f, s3Kernel, s3Weight]; ring
  have h1 := (s3Poisson_integrable (m + 1) z).const_mul z
  have h2 := (s3XPoisson_integrable m z).const_mul (2 * (m : ℝ) + 3)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hF_cont hF_deriv (h1.sub h2)
  have hzero : ∫ x in (-1 : ℝ)..1, f x = 0 := by
    rw [hftc]
    dsimp only [F, s3Kernel]
    norm_num
  have hlin : ∫ x in (-1 : ℝ)..1, f x =
      z * s3Poisson (m + 1) z - (2 * (m : ℝ) + 3) * s3XPoisson m z := by
    change ∫ x in (-1 : ℝ)..1,
      ((fun x => z * ((1 - x ^ 2) ^ (m + 1) * s3Weight z x)) x -
        (fun x => (2 * (m : ℝ) + 3) * (x * (1 - x ^ 2) ^ m * s3Weight z x)) x) = _
    rw [intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  linarith

/-- Second exact higher-order IBP identity:
    `(2 m + 3) * s3Poisson m z = (2 m + 4) * s3Poisson (m + 1) z + z * s3XPoisson (m + 1) z`. -/
private lemma s3Poisson_ibp_second (m : ℕ) (z : ℝ) :
    (2 * (m : ℝ) + 3) * s3Poisson m z =
      (2 * (m : ℝ) + 4) * s3Poisson (m + 1) z + z * s3XPoisson (m + 1) z := by
  let F : ℝ → ℝ := fun x => x * (s3Kernel m x * Real.exp (z * x))
  let f : ℝ → ℝ := fun x =>
    ((2 * (m : ℝ) + 4) * ((1 - x ^ 2) ^ (m + 1) * s3Weight z x) -
      (2 * (m : ℝ) + 3) * ((1 - x ^ 2) ^ m * s3Weight z x)) +
      z * (x * (1 - x ^ 2) ^ (m + 1) * s3Weight z x)
  have hF_cont : ContinuousOn F (Icc (-1 : ℝ) 1) := by
    have : Continuous F := by
      unfold F s3Kernel; fun_prop
    exact this.continuousOn
  have hF_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (f x) x := by
    intro x hx
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (z * t)) (Real.exp (z * x) * z) x := by
      simpa using ((hasDerivAt_id x).const_mul z).exp
    have hprod : HasDerivAt F
        (1 * (s3Kernel m x * Real.exp (z * x)) +
          x * ((-(2 * (m : ℝ) + 3) * x * (1 - x ^ 2) ^ m * Real.sqrt (1 - x ^ 2)) * Real.exp (z * x) +
            s3Kernel m x * (Real.exp (z * x) * z))) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_s3Kernel m hx).mul hexp)
    convert hprod using 1
    simp only [f, s3Kernel, s3Weight, pow_succ]; ring
  have h1 := (s3Poisson_integrable (m + 1) z).const_mul (2 * (m : ℝ) + 4)
  have h2 := (s3Poisson_integrable m z).const_mul (2 * (m : ℝ) + 3)
  have h3 := (s3XPoisson_integrable (m + 1) z).const_mul z
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hF_cont hF_deriv ((h1.sub h2).add h3)
  have hzero : ∫ x in (-1 : ℝ)..1, f x = 0 := by
    rw [hftc]
    dsimp only [F, s3Kernel]
    norm_num
  have hlin : ∫ x in (-1 : ℝ)..1, f x =
      (2 * (m : ℝ) + 4) * s3Poisson (m + 1) z - (2 * (m : ℝ) + 3) * s3Poisson m z +
        z * s3XPoisson (m + 1) z := by
    change ∫ x in (-1 : ℝ)..1,
      (((fun x => (2 * (m : ℝ) + 4) * ((1 - x ^ 2) ^ (m + 1) * s3Weight z x)) x -
        (fun x => (2 * (m : ℝ) + 3) * ((1 - x ^ 2) ^ m * s3Weight z x)) x) +
        (fun x => z * (x * (1 - x ^ 2) ^ (m + 1) * s3Weight z x)) x) = _
    rw [intervalIntegral.integral_add (h1.sub h2) h3,
        intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rfl
  linarith

private lemma s3BesselRatio_zero (z : ℝ) : s3BesselRatio 0 z = s3Mean z := by
  unfold s3BesselRatio s3Mean
  have h0 : s3Poisson 0 z = s3Moment z 0 := by simp [s3Poisson, s3Moment]
  have hX0 : s3XPoisson 0 z = s3Moment z 1 := by simp [s3XPoisson, s3Moment]
  have hibp := s3Poisson_ibp_first 0 z
  rw [hX0] at hibp
  rw [h0]
  have hm0 : s3Moment z 0 ≠ 0 := ne_of_gt (s3Moment_zero_pos z)
  norm_num at hibp ⊢
  field_simp [hm0]
  linarith

private lemma s3BesselRatio_eq_div (m : ℕ) (z : ℝ) :
    s3BesselRatio m z = s3XPoisson m z / s3Poisson m z := by
  unfold s3BesselRatio
  have hJ0 : s3Poisson m z ≠ 0 := ne_of_gt (s3Poisson_pos m z)
  have hden : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  have hibp := s3Poisson_ibp_first m z
  field_simp [hJ0, hden]
  linarith

private lemma s3BesselRatio_pos (m : ℕ) {z : ℝ} (hz : 0 < z) : 0 < s3BesselRatio m z := by
  unfold s3BesselRatio
  have hden : 0 < 2 * (m : ℝ) + 3 := by positivity
  exact mul_pos (div_pos hz hden) (div_pos (s3Poisson_pos (m + 1) z) (s3Poisson_pos m z))

private lemma s3BesselRatio_lt_one (m : ℕ) (z : ℝ) : s3BesselRatio m z < 1 := by
  rw [s3BesselRatio_eq_div, div_lt_one (s3Poisson_pos m z)]
  have hdiff : s3Poisson m z - s3XPoisson m z =
      ∫ x in (-1 : ℝ)..1, (1 - x) * (1 - x ^ 2) ^ m * s3Weight z x := by
    unfold s3Poisson s3XPoisson
    rw [← intervalIntegral.integral_sub (s3Poisson_integrable m z) (s3XPoisson_integrable m z)]
    refine intervalIntegral.integral_congr fun x _ => by ring
  have hpos : 0 < s3Poisson m z - s3XPoisson m z := by
    rw [hdiff]
    have hcont : Continuous (fun x : ℝ => (1 - x) * (1 - x ^ 2) ^ m * s3Weight z x) :=
      ((continuous_const.sub continuous_id).mul
        ((continuous_const.sub (continuous_pow 2)).pow m)).mul (s3Weight_continuous z)
    refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hcont.continuousOn
      (fun x hx => mul_nonneg (mul_nonneg (by linarith [hx.2])
        (pow_nonneg (by nlinarith [hx.1, hx.2]) m)) (s3Weight_nonneg z x))
      ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    simpa using s3Weight_pos z 0 ⟨by norm_num, by norm_num⟩
  linarith

/-- Exact Gauss continued-fraction step:
    `s3BesselRatio m z = z / ((2 m + 4) + z * s3BesselRatio (m + 1) z)`. -/
private lemma s3BesselRatio_eq_cfStep (m : ℕ) {z : ℝ} (hz : 0 < z) :
    s3BesselRatio m z = z / ((2 * (m : ℝ) + 4) + z * s3BesselRatio (m + 1) z) := by
  have hJ0 : s3Poisson m z ≠ 0 := ne_of_gt (s3Poisson_pos m z)
  have hJ1 : s3Poisson (m + 1) z ≠ 0 := ne_of_gt (s3Poisson_pos (m + 1) z)
  have hd3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  have hr1_pos : 0 < s3BesselRatio (m + 1) z := s3BesselRatio_pos (m + 1) hz
  have hden : (2 * (m : ℝ) + 4) + z * s3BesselRatio (m + 1) z ≠ 0 := by positivity
  rw [eq_div_iff hden, s3BesselRatio_eq_div (m + 1) z]
  unfold s3BesselRatio
  have h2 := s3Poisson_ibp_second m z
  field_simp [hJ0, hJ1, hd3]
  linarith

/-- For every `z > 0`, `0 < s3Mean z`. -/
theorem s3Mean_pos {z : ℝ} (hz : 0 < z) : 0 < s3Mean z := by
  rw [← s3BesselRatio_zero]
  exact s3BesselRatio_pos 0 hz

/-- For every `z ≥ 0`, `0 ≤ s3Mean z`. -/
theorem s3Mean_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ s3Mean z := by
  rcases eq_or_lt_of_le hz with rfl | hpos
  · rw [s3Mean_zero]
  · exact le_of_lt (s3Mean_pos hpos)

/-- For every `z : ℝ`, `s3Mean z < 1`. -/
theorem s3Mean_lt_one (z : ℝ) : s3Mean z < 1 := by
  rw [← s3BesselRatio_zero]
  exact s3BesselRatio_lt_one 0 z

/-- For every `z : ℝ`, `s3Mean z ≤ 1`. -/
theorem s3Mean_le_one (z : ℝ) : s3Mean z ≤ 1 :=
  le_of_lt (s3Mean_lt_one z)

/-- **General Higher-Order Schwinger–Dyson Quadratic Inequality (`m : ℕ`, `z > 0`):**
    `z * (s3BesselRatio m z)^2 + (2 * m + 3) * s3BesselRatio m z ≤ z`. -/
private lemma s3BesselRatio_sd_quadratic (m : ℕ) {z : ℝ} (hz : 0 < z) :
    z * (s3BesselRatio m z) ^ 2 + (2 * (m : ℝ) + 3) * s3BesselRatio m z ≤ z := by
  set r : ℝ := s3BesselRatio m z
  have hJ0_pos : 0 < s3Poisson m z := s3Poisson_pos m z
  have hJ0_ne : s3Poisson m z ≠ 0 := ne_of_gt hJ0_pos
  have hr_eq : r * s3Poisson m z = s3XPoisson m z := by
    rw [show r = s3XPoisson m z / s3Poisson m z from s3BesselRatio_eq_div m z]
    exact div_mul_cancel₀ _ hJ0_ne
  have hvar_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, (x - r) ^ 2 * (1 - x ^ 2) ^ m * s3Weight z x := by
    refine intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun x hx => ?_
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by nlinarith [hx.1, hx.2]) m))
      (s3Weight_nonneg z x)
  have hpt : ∀ x : ℝ,
      (x - r) ^ 2 * (1 - x ^ 2) ^ m * s3Weight z x =
        ((1 + r ^ 2) * ((1 - x ^ 2) ^ m * s3Weight z x) -
          (1 - x ^ 2) ^ (m + 1) * s3Weight z x) -
          (2 * r) * (x * (1 - x ^ 2) ^ m * s3Weight z x) := fun x => by
    rw [pow_succ]; ring
  have h1 := (s3Poisson_integrable m z).const_mul (1 + r ^ 2)
  have h2 := s3Poisson_integrable (m + 1) z
  have h3 := (s3XPoisson_integrable m z).const_mul (2 * r)
  have heval :
      (∫ x in (-1 : ℝ)..1, (x - r) ^ 2 * (1 - x ^ 2) ^ m * s3Weight z x) =
        (1 + r ^ 2) * s3Poisson m z - s3Poisson (m + 1) z - 2 * r * s3XPoisson m z := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub (h1.sub h2) h3,
        intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [heval, ← hr_eq] at hvar_nn
  have hmul_z := mul_nonneg hz.le hvar_nn
  have hibp : z * s3Poisson (m + 1) z = (2 * (m : ℝ) + 3) * (r * s3Poisson m z) := by
    rw [s3Poisson_ibp_first m z, hr_eq]
  have hfac :
      z * ((1 + r ^ 2) * s3Poisson m z - s3Poisson (m + 1) z - 2 * r * (r * s3Poisson m z)) =
      (z - z * r ^ 2 - (2 * (m : ℝ) + 3) * r) * s3Poisson m z := by
    linarith [hibp]
  rw [hfac] at hmul_z
  have hnonneg : 0 ≤ z - z * r ^ 2 - (2 * (m : ℝ) + 3) * r :=
    nonneg_of_mul_nonneg_left hmul_z hJ0_pos
  linarith

/-- **Exact `S³` Schwinger–Dyson Quadratic Inequality (`z > 0`):**
    `z * (s3Mean z)^2 + 3 * s3Mean z < z`. -/
theorem s3Mean_sd_quadratic {z : ℝ} (hz : 0 < z) :
    z * (s3Mean z) ^ 2 + 3 * s3Mean z < z := by
  have hpos := s3Var_pos z
  rw [s3Var_sd_identity (ne_of_gt hz)] at hpos
  have hmul : 0 < z * (1 - (3 / z) * s3Mean z - (s3Mean z) ^ 2) := mul_pos hz hpos
  have hrew : z * (1 - (3 / z) * s3Mean z - (s3Mean z) ^ 2) =
      z - 3 * s3Mean z - z * (s3Mean z) ^ 2 := by
    field_simp [ne_of_gt hz]
  linarith

/-- **Sharp Universal Quadratic Upper Bound on `s3Mean z` (`z > 0`):**
    `s3Mean z < (-3 + √(9 + 4 z²)) / (2 z)`. -/
theorem s3Mean_lt_quadratic_upper {z : ℝ} (hz : 0 < z) :
    s3Mean z < (-3 + Real.sqrt (9 + 4 * z ^ 2)) / (2 * z) := by
  have hq := s3Mean_sd_quadratic hz
  have h2z : 0 < 2 * z := by positivity
  rw [lt_div_iff₀ h2z]
  have hsq : (2 * z * s3Mean z + 3) ^ 2 < 9 + 4 * z ^ 2 := by nlinarith
  have hsqrt_lt : 2 * z * s3Mean z + 3 < Real.sqrt (9 + 4 * z ^ 2) :=
    Real.lt_sqrt_of_sq_lt hsq
  linarith

/-- **Exact Universal `S³` First-Moment Lower Bound (`z > 0`):**
    `z / (z + 4) < s3Mean z`, proved directly from the Gauss continued-fraction identity
    `s3Mean z = z / (4 + z * s3BesselRatio 1 z)` and `s3BesselRatio 1 z < 1`. -/
theorem s3Mean_gt_div_add_four {z : ℝ} (hz : 0 < z) :
    z / (z + 4) < s3Mean z := by
  have hcf := s3BesselRatio_eq_cfStep 0 hz
  rw [s3BesselRatio_zero] at hcf
  have hlt1 : s3BesselRatio 1 z < 1 := s3BesselRatio_lt_one 1 z
  have hr1_pos : 0 < s3BesselRatio 1 z := s3BesselRatio_pos 1 hz
  rw [hcf]
  norm_num
  have hden_pos : 0 < 4 + z * s3BesselRatio 1 z := by positivity
  have hden_lt : 4 + z * s3BesselRatio 1 z < z + 4 := by nlinarith
  exact div_lt_div_of_pos_left hz hden_pos hden_lt

/-- Higher-order asymptotic upper bound `s3BesselRatio 1 z ≤ 1 - 2 / z` for `z ≥ 6`. -/
private lemma s3BesselRatio_one_le_one_sub_two_div {z : ℝ} (hz : 6 ≤ z) :
    s3BesselRatio 1 z ≤ 1 - 2 / z := by
  have hz_pos : 0 < z := by linarith
  have hq := s3BesselRatio_sd_quadratic 1 hz_pos
  norm_num at hq
  by_contra hgt
  have hgt' : 1 - 2 / z < s3BesselRatio 1 z := not_le.mp hgt
  have hpos_rhs : 0 < 1 - 2 / z := by
    rw [sub_pos, div_lt_one hz_pos]; linarith
  have hsq : (1 - 2 / z) ^ 2 < (s3BesselRatio 1 z) ^ 2 := by nlinarith
  have heval : z * (1 - 2 / z) ^ 2 + 5 * (1 - 2 / z) = z + (z - 6) / z := by
    field_simp [ne_of_gt hz_pos]; ring
  have hnonneg : 0 ≤ (z - 6) / z := div_nonneg (by linarith) hz_pos.le
  nlinarith

/-- **Sharp Asymptotic `S³` First-Moment Lower Bound (`z ≥ 6`):**
    `z / (z + 2) ≤ s3Mean z`. -/
theorem s3Mean_ge_div_add_two {z : ℝ} (hz : 6 ≤ z) :
    z / (z + 2) ≤ s3Mean z := by
  have hz_pos : 0 < z := by linarith
  have hcf := s3BesselRatio_eq_cfStep 0 hz_pos
  rw [s3BesselRatio_zero] at hcf
  have hr1_le := s3BesselRatio_one_le_one_sub_two_div hz
  have hr1_pos : 0 < s3BesselRatio 1 z := s3BesselRatio_pos 1 hz_pos
  rw [hcf]
  norm_num
  have hden_pos : 0 < 4 + z * s3BesselRatio 1 z := by positivity
  have hden_le : 4 + z * s3BesselRatio 1 z ≤ z + 2 := by
    have hmul : z * s3BesselRatio 1 z ≤ z * (1 - 2 / z) :=
      mul_le_mul_of_nonneg_left hr1_le hz_pos.le
    have hrew : z * (1 - 2 / z) = z - 2 := by field_simp [ne_of_gt hz_pos]
    linarith
  exact div_le_div_of_nonneg_left hz_pos.le hden_pos hden_le

/-- **Universal Rational Variance Upper Bound (`z > 0`):**
    `s3Var z < (5 * z + 4) / (z + 4)^2`. -/
theorem s3Var_lt_five_mul_div_sq {z : ℝ} (hz : 0 < z) :
    s3Var z < (5 * z + 4) / (z + 4) ^ 2 := by
  rw [s3Var_sd_identity (ne_of_gt hz)]
  have hlo := s3Mean_gt_div_add_four hz
  have hpos : 0 < z / (z + 4) := by positivity
  have hsq : (z / (z + 4)) ^ 2 < (s3Mean z) ^ 2 := by nlinarith
  have hlin : (3 / z) * (z / (z + 4)) < (3 / z) * s3Mean z :=
    mul_lt_mul_of_pos_left hlo (by positivity)
  have hident : 1 - (3 / z) * (z / (z + 4)) - (z / (z + 4)) ^ 2 =
      (5 * z + 4) / (z + 4) ^ 2 := by
    have hz4 : z + 4 ≠ 0 := by positivity
    field_simp [ne_of_gt hz, hz4]; ring
  linarith

/-- **Sharp Asymptotic Variance Collapse Bound (`z ≥ 6`):**
    `s3Var z ≤ (z - 2) / (z + 2)^2`, which is strictly smaller than `1 / z`. -/
theorem s3Var_le_sub_two_div_sq {z : ℝ} (hz : 6 ≤ z) :
    s3Var z ≤ (z - 2) / (z + 2) ^ 2 := by
  have hz_pos : 0 < z := by linarith
  rw [s3Var_sd_identity (ne_of_gt hz_pos)]
  have hlo := s3Mean_ge_div_add_two hz
  have hpos : 0 < z / (z + 2) := by positivity
  have hsq : (z / (z + 2)) ^ 2 ≤ (s3Mean z) ^ 2 := by nlinarith
  have hlin : (3 / z) * (z / (z + 2)) ≤ (3 / z) * s3Mean z :=
    mul_le_mul_of_nonneg_left hlo (by positivity)
  have hident : 1 - (3 / z) * (z / (z + 2)) - (z / (z + 2)) ^ 2 =
      (z - 2) / (z + 2) ^ 2 := by
    have hz2 : z + 2 ≠ 0 := by positivity
    field_simp [ne_of_gt hz_pos, hz2]; ring
  linarith

/-- For every `z ≥ 6`, `s3Var z < 1 / z`. -/
theorem s3Var_lt_one_div_of_ge_six {z : ℝ} (hz : 6 ≤ z) :
    s3Var z < 1 / z := by
  have hz_pos : 0 < z := by linarith
  have h1 := s3Var_le_sub_two_div_sq hz
  have h2 : (z - 2) / (z + 2) ^ 2 < 1 / z := by
    rw [div_lt_div_iff₀ (by positivity) hz_pos]
    nlinarith
  exact lt_of_le_of_lt h1 h2

/-- Depth-4 continued-fraction lower bound `16 z (z² + 30) / (z⁴ + 144 z² + 1920) < s3Mean z`
    for all `z > 0`, obtained by 4 alternating applications of `s3BesselRatio_eq_cfStep`. -/
private lemma cfLower_two_lt_s3Mean {z : ℝ} (hz : 0 < z) :
    16 * z * (z ^ 2 + 30) / (z ^ 4 + 144 * z ^ 2 + 1920) < s3Mean z := by
  have hr4 : 0 < s3BesselRatio 4 z := s3BesselRatio_pos 4 hz
  have hr3_lt : s3BesselRatio 3 z < z / 10 := by
    rw [s3BesselRatio_eq_cfStep 3 hz]
    norm_num
    exact div_lt_div_of_pos_left hz (by norm_num) (by nlinarith)
  have hr3_pos : 0 < s3BesselRatio 3 z := s3BesselRatio_pos 3 hz
  have hr2_gt : z / (8 + z * (z / 10)) < s3BesselRatio 2 z := by
    rw [s3BesselRatio_eq_cfStep 2 hz]
    norm_num
    exact div_lt_div_of_pos_left hz (by positivity) (by nlinarith)
  have hr2_pos : 0 < s3BesselRatio 2 z := s3BesselRatio_pos 2 hz
  have hr1_lt : s3BesselRatio 1 z < z / (6 + z * (z / (8 + z * (z / 10)))) := by
    rw [s3BesselRatio_eq_cfStep 1 hz]
    norm_num
    exact div_lt_div_of_pos_left hz (by positivity) (by nlinarith)
  have hr1_pos : 0 < s3BesselRatio 1 z := s3BesselRatio_pos 1 hz
  have hr0_gt : z / (4 + z * (z / (6 + z * (z / (8 + z * (z / 10)))))) < s3Mean z := by
    rw [← s3BesselRatio_zero, s3BesselRatio_eq_cfStep 0 hz]
    norm_num
    exact div_lt_div_of_pos_left hz (by positivity) (by nlinarith)
  have hEq :
      z / (4 + z * (z / (6 + z * (z / (8 + z * (z / 10)))))) =
        16 * z * (z ^ 2 + 30) / (z ^ 4 + 144 * z ^ 2 + 1920) := by
    have h1 : (10 : ℝ) ≠ 0 := by norm_num
    have h2 : 8 + z * (z / 10) ≠ 0 := by positivity
    have h3 : 6 + z * (z / (8 + z * (z / 10))) ≠ 0 := by positivity
    have h4 : 4 + z * (z / (6 + z * (z / (8 + z * (z / 10))))) ≠ 0 := by positivity
    have h5 : z ^ 4 + 144 * z ^ 2 + 1920 ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4, h5]
    ring
  rwa [hEq] at hr0_gt

/-- On `(0, 12]`, `s3Var z ≤ 1 / 4` via `cfLower_two_lt_s3Mean`. -/
private lemma s3Var_le_one_fourth_of_pos_le_twelve {z : ℝ} (hz : 0 < z) (hz12 : z ≤ 12) :
    s3Var z ≤ 1 / 4 := by
  rw [s3Var_sd_identity (ne_of_gt hz)]
  have hcf := cfLower_two_lt_s3Mean hz
  set r : ℝ := 16 * z * (z ^ 2 + 30) / (z ^ 4 + 144 * z ^ 2 + 1920)
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hsq : r ^ 2 ≤ (s3Mean z) ^ 2 := by nlinarith
  have hlin : (3 / z) * r ≤ (3 / z) * s3Mean z :=
    mul_le_mul_of_nonneg_left hcf.le (by positivity)
  have hbound : 1 - (3 / z) * r - r ^ 2 ≤ 1 / 4 := by
    have hden_pos : 0 < z ^ 4 + 144 * z ^ 2 + 1920 := by positivity
    have hdiff :
        (1 / 4 : ℝ) - (1 - (3 / z) * r - r ^ 2) =
          z ^ 2 * (460800 + 21120 * z ^ 2 + 352 * z ^ 4 - 3 * z ^ 6) /
            (4 * (z ^ 4 + 144 * z ^ 2 + 1920) ^ 2) := by
      dsimp only [r]
      field_simp [ne_of_gt hz, ne_of_gt hden_pos]
      ring
    have hz2_le : z ^ 2 ≤ 144 := by nlinarith
    have hpoly_nn : 0 ≤ 460800 + 21120 * z ^ 2 + 352 * z ^ 4 - 3 * z ^ 6 := by
      have h1 : 3 * z ^ 6 ≤ 432 * z ^ 4 := by nlinarith [pow_nonneg hz.le 4]
      have h2 : 80 * z ^ 4 ≤ 11520 * z ^ 2 := by nlinarith [sq_nonneg z]
      nlinarith [sq_nonneg z]
    have hfrac_nn :
        0 ≤ z ^ 2 * (460800 + 21120 * z ^ 2 + 352 * z ^ 4 - 3 * z ^ 6) /
          (4 * (z ^ 4 + 144 * z ^ 2 + 1920) ^ 2) :=
      div_nonneg (mul_nonneg (sq_nonneg z) hpoly_nn) (by positivity)
    linarith
  linarith

/-- **Sharp Universal `S³` Variance Ceiling (`∀ z : ℝ, s3Var z ≤ 1 / 4`):**
    Attained at `z = 0` (`s3Var 0 = 1 / 4`). Holds for ALL real fields `z : ℝ`! -/
theorem s3Var_le_one_fourth (z : ℝ) : s3Var z ≤ 1 / 4 := by
  have hpos_case : ∀ w : ℝ, 0 < w → s3Var w ≤ 1 / 4 := by
    intro w hw
    by_cases h12 : w ≤ 12
    · exact s3Var_le_one_fourth_of_pos_le_twelve hw h12
    · have h12' : 12 < w := not_le.mp h12
      have h1 := s3Var_lt_five_mul_div_sq hw
      have h2 : (5 * w + 4) / (w + 4) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        nlinarith
      exact le_trans h1.le h2
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [← s3Var_neg z]
    exact hpos_case (-z) (neg_pos.mpr hz)
  · rw [s3Var_zero]
  · exact hpos_case z hz

/-- **Universal `O(1/z)` Variance Collapse (`∀ z > 0, s3Var z ≤ (3 / 2) / z`):**
    Combines `s3Var z ≤ 1 / 4` on `(0, 6]` with `s3Var z < 1 / z` on `[6, ∞)`. -/
theorem s3Var_le_three_halves_div {z : ℝ} (hz : 0 < z) :
    s3Var z ≤ (3 / 2) / z := by
  by_cases h6 : z ≤ 6
  · have h1 := s3Var_le_one_fourth z
    have h2 : (1 / 4 : ℝ) ≤ (3 / 2) / z := by
      rw [le_div_iff₀ hz]
      linarith
    exact le_trans h1 h2
  · have h6' : 6 < z := not_le.mp h6
    have h1 := s3Var_lt_one_div_of_ge_six h6'.le
    have h2 : 1 / z ≤ (3 / 2) / z := div_le_div_of_nonneg_right (by norm_num) hz.le
    exact le_trans h1.le h2

/-- **Universal `3 / z` Variance Collapse (`∀ z > 0, s3Var z ≤ 3 / z`).** -/
theorem s3Var_le_three_div {z : ℝ} (hz : 0 < z) :
    s3Var z ≤ 3 / z :=
  le_trans (s3Var_le_three_halves_div hz) (div_le_div_of_nonneg_right (by norm_num) hz.le)

/-- **Combined Universal Variance Envelope (`∀ z > 0, s3Var z ≤ min (1 / 4) (3 / z)`).** -/
theorem s3Var_le_min_one_fourth_three_div {z : ℝ} (hz : 0 < z) :
    s3Var z ≤ min (1 / 4) (3 / z) :=
  le_min (s3Var_le_one_fourth z) (s3Var_le_three_div hz)

/-- **Exact Universal Variance Collapse Limit (`s3Var z → 0` as `z → ∞`):**
    Squeezed between `0 < s3Var z` and `s3Var z ≤ (3 / 2) / z`. -/
theorem tendsto_s3Var_atTop : Filter.Tendsto s3Var Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun z : ℝ => (3 / 2 : ℝ) * z⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (3 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Filter.Eventually.of_forall fun z => le_of_lt (s3Var_pos z)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with z hz
    simpa [div_eq_mul_inv] using s3Var_le_three_halves_div hz

/-- **Exact Magnetization Saturation Limit (`s3Mean z → 1` as `z → ∞`):**
    Squeezed between `z / (z + 4) < s3Mean z` and `s3Mean z ≤ 1`. -/
theorem tendsto_s3Mean_atTop : Filter.Tendsto s3Mean Filter.atTop (nhds 1) := by
  have hlower : Filter.Tendsto (fun z : ℝ => (1 : ℝ) - 4 * z⁻¹) Filter.atTop (nhds 1) := by
    have h4 : Filter.Tendsto (fun z : ℝ => (4 : ℝ) * z⁻¹) Filter.atTop (nhds 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (4 : ℝ)
    simpa using tendsto_const_nhds.sub h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with z hz
    have hgt := s3Mean_gt_div_add_four hz
    have hle : 1 - 4 * z⁻¹ ≤ z / (z + 4) := by
      have hz4 : 0 < z + 4 := by positivity
      rw [← div_eq_mul_inv, sub_le_iff_le_add]
      have hsub : 1 - z / (z + 4) = 4 / (z + 4) := by field_simp [ne_of_gt hz4]; ring
      have h4le : 4 / (z + 4) ≤ 4 / z := div_le_div_of_nonneg_left (by norm_num) hz (by linarith)
      linarith
    exact le_trans hle hgt.le
  · exact Filter.Eventually.of_forall s3Mean_le_one

end S3VarianceCollapse

-- ============================================================================
-- Section 2: Direct Transfer of Variance Collapse to Tilted `SU(2)` Measures
-- ============================================================================

section TiltedSU2Transfer

/-- Weyl semicircle pushforward law on `SU2Mat` (with `halfReTr` from
    `SU2HaarWeylPushforwardBridge`). -/
def HasSU2MatWeylLaw (μ : Measure SU2Mat) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g →
    ∫ U, g (halfReTr U) ∂μ = (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, g x * Real.sqrt (1 - x ^ 2)

/-- Tilted single-link expectation on `SU2Mat` with field `z`. -/
noncomputable def tiltedSU2MatExpect (μ : Measure SU2Mat) (z : ℝ) (f : SU2Mat → ℝ) : ℝ :=
  gibbsAvg μ (fun U => z * halfReTr U) f

/-- Tilted single-link variance on `SU2Mat` with field `z`. -/
noncomputable def tiltedSU2MatVar (μ : Measure SU2Mat) (z : ℝ) (f : SU2Mat → ℝ) : ℝ :=
  gibbsVariance μ (fun U => -(z * halfReTr U)) f

/-- For any `μ : Measure SU2Mat` satisfying `HasSU2MatWeylLaw μ`, the tilted
    `halfReTr` expectation equals `s3Mean z`. -/
theorem su2Mat_tilted_mean_eq_s3Mean
    (μ : Measure SU2Mat) (hLaw : HasSU2MatWeylLaw μ) (z : ℝ) :
    tiltedSU2MatExpect μ z halfReTr = s3Mean z := by
  unfold tiltedSU2MatExpect gibbsAvg gibbsExpect gibbsZ s3Mean
  simp only [neg_neg]
  have h1 := hLaw (fun x => x * Real.exp (z * x))
    (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have h0 := hLaw (fun x => Real.exp (z * x))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  rw [h1, h0]
  have hpi : (2 / Real.pi : ℝ) ≠ 0 := div_ne_zero (by norm_num) Real.pi_ne_zero
  rw [mul_div_mul_left _ _ hpi]
  unfold s3Moment s3Weight
  congr 1 <;> refine intervalIntegral.integral_congr fun x _ => by ring

/-- For any `μ : Measure SU2Mat` satisfying `HasSU2MatWeylLaw μ`, the tilted
    `halfReTr` variance equals `s3Var z`. -/
theorem su2Mat_tilted_var_eq_s3Var
    (μ : Measure SU2Mat) (hLaw : HasSU2MatWeylLaw μ) (z : ℝ) :
    tiltedSU2MatVar μ z halfReTr = s3Var z := by
  have hmean : gibbsExpect μ (fun U => -(z * halfReTr U)) halfReTr = s3Mean z :=
    su2Mat_tilted_mean_eq_s3Mean μ hLaw z
  unfold tiltedSU2MatVar gibbsVariance
  rw [hmean]
  unfold gibbsExpect gibbsZ
  simp only [neg_neg]
  have hnum := hLaw (fun x => (x - s3Mean z) ^ 2 * Real.exp (z * x))
    (((continuous_id.sub continuous_const).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hden := hLaw (fun x => Real.exp (z * x))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  rw [hnum, hden]
  have hpi : (2 / Real.pi : ℝ) ≠ 0 := div_ne_zero (by norm_num) Real.pi_ne_zero
  rw [mul_div_mul_left _ _ hpi, s3Var_eq_integral]
  unfold s3Moment s3Weight
  congr 1 <;> refine intervalIntegral.integral_congr fun x _ => by ring

/-- **Tilted `SU2Mat` Variance Collapse Theorem:**
    Transfers all exact Schwinger–Dyson variance collapse bounds to `tiltedSU2MatVar`. -/
theorem su2Mat_tilted_var_collapse
    (μ : Measure SU2Mat) (hLaw : HasSU2MatWeylLaw μ) :
    (∀ z : ℝ, tiltedSU2MatVar μ z halfReTr ≤ 1 / 4) ∧
    (∀ z : ℝ, 0 < z → tiltedSU2MatVar μ z halfReTr ≤ (3 / 2) / z) ∧
    (∀ z : ℝ, 6 ≤ z → tiltedSU2MatVar μ z halfReTr ≤ (z - 2) / (z + 2) ^ 2) ∧
    Filter.Tendsto (fun z => tiltedSU2MatVar μ z halfReTr) Filter.atTop (nhds 0) := by
  have hEq : ∀ z : ℝ, tiltedSU2MatVar μ z halfReTr = s3Var z :=
    fun z => su2Mat_tilted_var_eq_s3Var μ hLaw z
  simp_rw [hEq]
  exact ⟨s3Var_le_one_fourth, fun _ hz => s3Var_le_three_halves_div hz,
    fun _ hz => s3Var_le_sub_two_div_sq hz, tendsto_s3Var_atTop⟩

end TiltedSU2Transfer

-- ============================================================================
-- Section 3: Fluctuation-Response Mean-Value Dobrushin Contraction Bound
--            (|E_{h₁}[f] - E_{h₂}[f]| ≤ (1/4) * osc(h₁ - h₂) * osc(f))
-- ============================================================================

section FluctuationResponseDobrushin

variable {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

/-- **Exact Cross-Observable Fluctuation-Response Derivative (`d/dt E_t[f] = Cov_t(f, A)`):**
    Reuses `PhysicalSixStapleMarginal.hasDerivAt_integral_mul_exp_linear` for an arbitrary
    bounded measurable observable `f` and bounded measurable tilt `A`. -/
theorem hasDerivAt_gibbsExpect_linear_cross
    {f A S : G → ℝ} {M_f M_A m_S M_S : ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hf_bdd : ∀ x, |f x| ≤ M_f)
    (hA_meas : AEStronglyMeasurable A μ) (hA_bdd : ∀ x, |A x| ≤ M_A)
    (hS_meas : AEStronglyMeasurable S μ) (hS_lo : ∀ x, m_S ≤ S x) (hS_hi : ∀ x, S x ≤ M_S)
    (hMf : 0 ≤ M_f) (hMA : 0 ≤ M_A) (t₀ : ℝ) :
    HasDerivAt (fun t => gibbsExpect μ (fun x => -(t * A x) + S x) f)
      (gibbsCov μ (fun x => -(t₀ * A x) + S x) f A) t₀ := by
  let N : ℝ → ℝ := fun t => ∫ x, f x * Real.exp (t * A x - S x) ∂μ
  let D : ℝ → ℝ := fun t => ∫ x, (1 : ℝ) * Real.exp (t * A x - S x) ∂μ
  have hN_deriv : HasDerivAt N
      (∫ x, (f x * A x) * Real.exp (t₀ * A x - S x) ∂μ) t₀ :=
    hasDerivAt_integral_mul_exp_linear μ hf_meas hf_bdd hA_meas hA_bdd
      hS_meas hS_lo hMf hMA t₀
  have hD_deriv : HasDerivAt D
      (∫ x, ((1 : ℝ) * A x) * Real.exp (t₀ * A x - S x) ∂μ) t₀ :=
    hasDerivAt_integral_mul_exp_linear μ
      (g := fun _ => (1 : ℝ)) (M_g := 1) aestronglyMeasurable_const (fun _ => by norm_num)
      hA_meas hA_bdd hS_meas hS_lo zero_le_one hMA t₀
  set V₀ : G → ℝ := fun x => -(t₀ * A x) + S x
  have hV_meas : AEStronglyMeasurable V₀ μ := (hA_meas.const_mul t₀).neg.add hS_meas
  have hV_lo : ∀ x, -(|t₀| * M_A) + m_S ≤ V₀ x := fun x => by
    have h1 : |t₀ * A x| ≤ |t₀| * M_A := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_bdd x) (abs_nonneg t₀)
    dsimp only [V₀]; linarith [(abs_le.mp h1).2, hS_lo x]
  have hV_hi : ∀ x, V₀ x ≤ |t₀| * M_A + M_S := fun x => by
    have h1 : |t₀ * A x| ≤ |t₀| * M_A := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_bdd x) (abs_nonneg t₀)
    dsimp only [V₀]; linarith [(abs_le.mp h1).1, hS_hi x]
  have hZ_pos : 0 < gibbsZ μ V₀ := gibbsZ_pos μ hV_meas hV_lo hV_hi
  have hZ_ne : gibbsZ μ V₀ ≠ 0 := ne_of_gt hZ_pos
  have hD_eq : D t₀ = gibbsZ μ V₀ := by
    simp only [D, gibbsZ, V₀, one_mul]; congr 1; funext x; congr 1; ring
  have hD_ne : D t₀ ≠ 0 := by rw [hD_eq]; exact hZ_ne
  have hdiv := hN_deriv.div hD_deriv hD_ne
  have hfun_eq : (N / D) = fun t => gibbsExpect μ (fun x => -(t * A x) + S x) f := by
    funext t; simp only [Pi.div_apply, gibbsExpect, gibbsZ, N, D, one_mul]
    congr 1
    · congr 1; funext x; congr 1; ring
    · congr 1; funext x; congr 1; ring
  rw [hfun_eq] at hdiv
  set μf := gibbsExpect μ V₀ f
  set μA := gibbsExpect μ V₀ A
  have hf_int : Integrable f μ :=
    (integrable_const M_f).mono' hf_meas (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hf_bdd x)
  have hA_int : Integrable A μ :=
    (integrable_const M_A).mono' hA_meas (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hA_bdd x)
  have hfA_int : Integrable (fun x => f x * A x) μ :=
    (integrable_const (M_f * M_A)).mono' (hf_meas.mul hA_meas)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf_bdd x) (hA_bdd x) (abs_nonneg _) hMf)
  have hcov_expand : gibbsCov μ V₀ f A =
      gibbsExpect μ V₀ (fun x => f x * A x) - μf * μA := by
    change (∫ x, ((f x - μf) * (A x - μA)) * Real.exp (-V₀ x) ∂μ) / gibbsZ μ V₀ =
      (∫ x, (f x * A x) * Real.exp (-V₀ x) ∂μ) / gibbsZ μ V₀ - μf * μA
    have hpt : (fun x => ((f x - μf) * (A x - μA)) * Real.exp (-V₀ x)) =
        fun x => (((f x * A x) * Real.exp (-V₀ x) - μA * (f x * Real.exp (-V₀ x))) -
          μf * (A x * Real.exp (-V₀ x))) + (μf * μA) * Real.exp (-V₀ x) := by
      funext x; ring
    rw [hpt]
    have iFA := integrable_mul_gibbsWeight μ hV_meas hV_lo hV_hi hfA_int
    have iF := (integrable_mul_gibbsWeight μ hV_meas hV_lo hV_hi hf_int).const_mul μA
    have iA := (integrable_mul_gibbsWeight μ hV_meas hV_lo hV_hi hA_int).const_mul μf
    have i1 := (integrable_gibbsWeight μ hV_meas hV_lo hV_hi).const_mul (μf * μA)
    have hsub1 : Integrable (fun x => f x * A x * Real.exp (-V₀ x) -
        μA * (f x * Real.exp (-V₀ x))) μ := iFA.sub iF
    have hsub2 : Integrable (fun x => (f x * A x * Real.exp (-V₀ x) -
        μA * (f x * Real.exp (-V₀ x))) - μf * (A x * Real.exp (-V₀ x))) μ := hsub1.sub iA
    rw [integral_add hsub2 i1,
        integral_sub hsub1 iA,
        integral_sub iFA iF,
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hZ_def : ∫ x, Real.exp (-V₀ x) ∂μ = gibbsZ μ V₀ := rfl
    have hμf_def : ∫ x, f x * Real.exp (-V₀ x) ∂μ = μf * gibbsZ μ V₀ := by
      dsimp only [μf, gibbsExpect]; exact (div_mul_cancel₀ _ hZ_ne).symm
    have hμA_def : ∫ x, A x * Real.exp (-V₀ x) ∂μ = μA * gibbsZ μ V₀ := by
      dsimp only [μA, gibbsExpect]; exact (div_mul_cancel₀ _ hZ_ne).symm
    rw [hZ_def, hμf_def, hμA_def]
    field_simp [hZ_ne]
    ring
  have hN_eq : N t₀ = ∫ x, f x * Real.exp (-V₀ x) ∂μ := by
    simp only [N, V₀]; congr 1; funext x; congr 1; ring
  have hN'_eq : (∫ x, (f x * A x) * Real.exp (t₀ * A x - S x) ∂μ) =
      ∫ x, (f x * A x) * Real.exp (-V₀ x) ∂μ := by
    congr 1; funext x; dsimp only [V₀]; congr 1; ring
  have hD'_eq : (∫ x, ((1 : ℝ) * A x) * Real.exp (t₀ * A x - S x) ∂μ) =
      ∫ x, A x * Real.exp (-V₀ x) ∂μ := by
    congr 1; funext x; simp only [one_mul, V₀]; congr 1; ring
  have hderiv_eq :
      ((∫ x, (f x * A x) * Real.exp (t₀ * A x - S x) ∂μ) * D t₀ -
        N t₀ * (∫ x, ((1 : ℝ) * A x) * Real.exp (t₀ * A x - S x) ∂μ)) / (D t₀) ^ 2 =
      gibbsCov μ V₀ f A := by
    rw [hcov_expand, hN'_eq, hD'_eq, hN_eq, hD_eq]
    dsimp only [μf, μA, gibbsExpect]
    field_simp [hZ_ne]
  rwa [hderiv_eq] at hdiv

/-- **Sharp Popoviciu–Cauchy–Schwarz Covariance Bound:**
    If `a ≤ f x ≤ b` and `c ≤ A x ≤ d` everywhere, then
    `|Cov_V(f, A)| ≤ (1 / 4) * (d - c) * (b - a)`. -/
theorem abs_gibbsCov_le_popoviciu
    {V f A : G → ℝ} {m_V M_V a b c d : ℝ}
    (hV_meas : AEStronglyMeasurable V μ) (hV_lo : ∀ x, m_V ≤ V x) (hV_hi : ∀ x, V x ≤ M_V)
    (hf_meas : AEStronglyMeasurable f μ) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    (hA_meas : AEStronglyMeasurable A μ) (hAc : ∀ x, c ≤ A x) (hAd : ∀ x, A x ≤ d) :
    |gibbsCov μ V f A| ≤ (1 / 4 : ℝ) * (d - c) * (b - a) := by
  have hab : 0 ≤ b - a := by
    by_cases hne : Nonempty G
    · obtain ⟨x₀⟩ := hne; linarith [hfa x₀, hfb x₀]
    · exfalso
      haveI : IsEmpty G := not_nonempty_iff.mp hne
      have hμ1 : μ Set.univ = 1 := measure_univ
      rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at hμ1
      exact zero_ne_one hμ1
  have hcd : 0 ≤ d - c := by
    by_cases hne : Nonempty G
    · obtain ⟨x₀⟩ := hne; linarith [hAc x₀, hAd x₀]
    · exfalso
      haveI : IsEmpty G := not_nonempty_iff.mp hne
      have hμ1 : μ Set.univ = 1 := measure_univ
      rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at hμ1
      exact zero_ne_one hμ1
  have hf_bdd : ∀ x, |f x| ≤ max |a| |b| := fun x =>
    abs_le.mpr ⟨by linarith [hfa x, neg_abs_le a, le_max_left |a| |b|],
      by linarith [hfb x, le_abs_self b, le_max_right |a| |b|]⟩
  have hA_bdd : ∀ x, |A x| ≤ max |c| |d| := fun x =>
    abs_le.mpr ⟨by linarith [hAc x, neg_abs_le c, le_max_left |c| |d|],
      by linarith [hAd x, le_abs_self d, le_max_right |c| |d|]⟩
  have hcs := gibbsCov_sq_le μ hV_meas hV_lo hV_hi hf_meas hf_bdd hA_meas hA_bdd
  have hvarf := gibbsVariance_popoviciu μ hV_meas hV_lo hV_hi hf_meas hfa hfb
  have hvarA := gibbsVariance_popoviciu μ hV_meas hV_lo hV_hi hA_meas hAc hAd
  have hvarf_nn : 0 ≤ gibbsVariance μ V f :=
    gibbsExpect_nonneg μ hV_meas hV_lo hV_hi (fun _ => sq_nonneg _)
  have hvarA_nn : 0 ≤ gibbsVariance μ V A :=
    gibbsExpect_nonneg μ hV_meas hV_lo hV_hi (fun _ => sq_nonneg _)
  have hsq : (gibbsCov μ V f A) ^ 2 ≤ ((1 / 4 : ℝ) * (d - c) * (b - a)) ^ 2 := by
    calc
      (gibbsCov μ V f A) ^ 2
          ≤ gibbsVariance μ V f * gibbsVariance μ V A := hcs
      _ ≤ ((b - a) / 2) ^ 2 * ((d - c) / 2) ^ 2 :=
            mul_le_mul hvarf hvarA hvarA_nn (sq_nonneg _)
      _ = ((1 / 4 : ℝ) * (d - c) * (b - a)) ^ 2 := by ring
  have hrhs_nn : 0 ≤ (1 / 4 : ℝ) * (d - c) * (b - a) := by positivity
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hrhs_nn)

/-- **Fluctuation-Response Mean-Value Dobrushin Contraction Inequality:**
    For any probability measure `μ`, bounded measurable potentials `h₁, h₂ : G → ℝ` with
    `c ≤ h₁ x - h₂ x ≤ d`, and bounded measurable observable `f : G → ℝ` with `a ≤ f x ≤ b`:
    `|gibbsAvg μ h₁ f - gibbsAvg μ h₂ f| ≤ (1 / 4) * (d - c) * (b - a)`.

    Proved by applying the Mean Value Theorem on `[0, 1]` to the linear interpolation
    `φ(t) = gibbsAvg μ (h₂ + t • (h₁ - h₂)) f`, whose derivative is `Cov_t(f, h₁ - h₂)`. -/
theorem gibbsAvg_diff_le_quarter_osc
    {h₁ h₂ f : G → ℝ} {m₂ M₂ c d a b : ℝ}
    (h₁_meas : AEStronglyMeasurable h₁ μ)
    (h₂_meas : AEStronglyMeasurable h₂ μ) (h₂_lo : ∀ x, m₂ ≤ h₂ x) (h₂_hi : ∀ x, h₂ x ≤ M₂)
    (hdiff_lo : ∀ x, c ≤ h₁ x - h₂ x) (hdiff_hi : ∀ x, h₁ x - h₂ x ≤ d)
    (hf_meas : AEStronglyMeasurable f μ) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    |gibbsAvg μ h₁ f - gibbsAvg μ h₂ f| ≤ (1 / 4 : ℝ) * (d - c) * (b - a) := by
  let A : G → ℝ := fun x => h₁ x - h₂ x
  let S : G → ℝ := fun x => -h₂ x
  let φ : ℝ → ℝ := fun t => gibbsExpect μ (fun x => -(t * A x) + S x) f
  have hA_meas : AEStronglyMeasurable A μ := h₁_meas.sub h₂_meas
  have hS_meas : AEStronglyMeasurable S μ := h₂_meas.neg
  have hS_lo : ∀ x, -M₂ ≤ S x := fun x => neg_le_neg (h₂_hi x)
  have hS_hi : ∀ x, S x ≤ -m₂ := fun x => neg_le_neg (h₂_lo x)
  have hMf_nn : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  have hMA_nn : 0 ≤ max |c| |d| := le_trans (abs_nonneg c) (le_max_left _ _)
  have hf_bdd : ∀ x, |f x| ≤ max |a| |b| := fun x =>
    abs_le.mpr ⟨by linarith [hfa x, neg_abs_le a, le_max_left |a| |b|],
      by linarith [hfb x, le_abs_self b, le_max_right |a| |b|]⟩
  have hA_bdd : ∀ x, |A x| ≤ max |c| |d| := fun x =>
    abs_le.mpr ⟨by linarith [hdiff_lo x, neg_abs_le c, le_max_left |c| |d|],
      by linarith [hdiff_hi x, le_abs_self d, le_max_right |c| |d|]⟩
  have hderiv : ∀ t : ℝ, HasDerivAt φ (gibbsCov μ (fun x => -(t * A x) + S x) f A) t :=
    fun t => hasDerivAt_gibbsExpect_linear_cross μ hf_meas hf_bdd hA_meas hA_bdd
      hS_meas hS_lo hS_hi hMf_nn hMA_nn t
  have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
  obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun t => gibbsCov μ (fun x => -(t * A x) + S x) f A)
    (by norm_num : (0 : ℝ) < 1) hcont (fun t _ => hderiv t)
  have hφ1 : φ 1 = gibbsAvg μ h₁ f := by
    dsimp only [φ, A, S]; unfold gibbsAvg; congr 1; funext x; ring
  have hφ0 : φ 0 = gibbsAvg μ h₂ f := by
    dsimp only [φ, A, S]; unfold gibbsAvg; congr 1; funext x; ring
  rw [hφ1, hφ0, sub_zero, div_one] at hslope
  rw [← hslope]
  have hV_meas : AEStronglyMeasurable (fun x => -(ξ * A x) + S x) μ :=
    (hA_meas.const_mul ξ).neg.add hS_meas
  have hV_lo : ∀ x, -(|ξ| * max |c| |d|) + (-M₂) ≤ -(ξ * A x) + S x := fun x => by
    have h1 : |ξ * A x| ≤ |ξ| * max |c| |d| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_bdd x) (abs_nonneg ξ)
    linarith [(abs_le.mp h1).2, hS_lo x]
  have hV_hi : ∀ x, -(ξ * A x) + S x ≤ |ξ| * max |c| |d| + (-m₂) := fun x => by
    have h1 : |ξ * A x| ≤ |ξ| * max |c| |d| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_bdd x) (abs_nonneg ξ)
    linarith [(abs_le.mp h1).1, hS_hi x]
  exact abs_gibbsCov_le_popoviciu μ hV_meas hV_lo hV_hi hf_meas hfa hfb hA_meas hdiff_lo hdiff_hi

/-- **4× Sharper Symmetric-Perturbation Corollary (`|h₁ - h₂| ≤ δ`):**
    `|gibbsAvg μ h₁ f - gibbsAvg μ h₂ f| ≤ (δ / 2) * (b - a)`,
    improving the pointwise density-ratio bound `(1 - exp(-2 * δ)) * (b - a) ≈ 2 * δ * (b - a)`
    by a full factor of 4! -/
theorem gibbsAvg_diff_le_half_delta_osc
    {h₁ h₂ f : G → ℝ} {m₂ M₂ δ a b : ℝ}
    (h₁_meas : AEStronglyMeasurable h₁ μ)
    (h₂_meas : AEStronglyMeasurable h₂ μ) (h₂_lo : ∀ x, m₂ ≤ h₂ x) (h₂_hi : ∀ x, h₂ x ≤ M₂)
    (hdiff : ∀ x, |h₁ x - h₂ x| ≤ δ)
    (hf_meas : AEStronglyMeasurable f μ) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    |gibbsAvg μ h₁ f - gibbsAvg μ h₂ f| ≤ (δ / 2) * (b - a) := by
  have h := gibbsAvg_diff_le_quarter_osc μ h₁_meas h₂_meas h₂_lo h₂_hi
    (fun x => (abs_le.mp (hdiff x)).1) (fun x => (abs_le.mp (hdiff x)).2)
    hf_meas hfa hfb
  linarith

/-- Continuity of `wilsonLinkPot β staples` on `SU2Mat`. -/
lemma continuous_wilsonLinkPot (β : ℝ) (staples : Fin 6 → SU2Mat) :
    Continuous (wilsonLinkPot β staples) := by
  unfold wilsonLinkPot
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun j _ => ?_)
  have hmul : Continuous (fun U : SU2Mat => U * (staples j)⁻¹) :=
    continuous_mul_const (staples j)⁻¹
  have hrew : (fun U : SU2Mat => (Matrix.trace (U.val * star (staples j).val)).re) =
      fun U : SU2Mat => 2 * halfReTr (U * (staples j)⁻¹) := by
    funext U
    unfold halfReTr
    change (Matrix.trace (U.val * star (staples j).val)).re =
      2 * ((Matrix.trace (U.val * star (staples j).val)).re / 2)
    ring
  rw [hrew]
  exact continuous_const.mul (continuous_halfReTr.comp hmul)

/-- **Physical 4D `SU(2)` Single-Link Fluctuation-Response Dobrushin Bound (`C_{ℓ,ℓ'} ≤ β`):**
    Under ANY probability measure `μ` on `SU2Mat`, modifying a single incident staple
    shifts the physical 4D Wilson conditional expectation by at most `β * (b - a)`
    (improving `su2_wilson_single_link_osc_contraction`'s `1 - exp(-4 * β) ≈ 4 * β` by 4×!). -/
theorem su2_wilson_single_link_fluctuation_dobrushin
    [MeasurableSpace SU2Mat] (μ : Measure SU2Mat) [IsProbabilityMeasure μ]
    {β a b : ℝ} (hβ : 0 ≤ β) (staples₁ staples₂ : Fin 6 → SU2Mat)
    (h₁_meas : AEStronglyMeasurable (wilsonLinkPot β staples₁) μ)
    (h₂_meas : AEStronglyMeasurable (wilsonLinkPot β staples₂) μ)
    (j₀ : Fin 6) (hagree : ∀ j : Fin 6, j ≠ j₀ → staples₁ j = staples₂ j)
    {f : SU2Mat → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hfa : ∀ U, a ≤ f U) (hfb : ∀ U, f U ≤ b) :
    |gibbsAvg μ (wilsonLinkPot β staples₁) f - gibbsAvg μ (wilsonLinkPot β staples₂) f| ≤
      β * (b - a) := by
  have h := gibbsAvg_diff_le_half_delta_osc μ (δ := 2 * β)
    h₁_meas h₂_meas (wilsonLinkPot_lo hβ staples₂) (wilsonLinkPot_hi hβ staples₂)
    (wilsonLinkPot_single_staple_perturbation hβ staples₁ staples₂ j₀ hagree)
    hf_meas hfa hfb
  linarith

/-- **Unconditional Haar-Measure Specialization (`su2Haar`):**
    Instantiates `su2_wilson_single_link_fluctuation_dobrushin` directly on the canonical
    normalized Haar probability measure `SU2HaarWeylPushforward.su2Haar` on `SU2Mat`,
    automatically discharging measurability of `wilsonLinkPot` via continuity. -/
theorem su2Haar_wilson_single_link_fluctuation_dobrushin
    {β a b : ℝ} (hβ : 0 ≤ β) (staples₁ staples₂ : Fin 6 → SU2Mat)
    (j₀ : Fin 6) (hagree : ∀ j : Fin 6, j ≠ j₀ → staples₁ j = staples₂ j)
    {f : SU2Mat → ℝ} (hf_meas : AEStronglyMeasurable f su2Haar)
    (hfa : ∀ U, a ≤ f U) (hfb : ∀ U, f U ≤ b) :
    |gibbsAvg su2Haar (wilsonLinkPot β staples₁) f -
      gibbsAvg su2Haar (wilsonLinkPot β staples₂) f| ≤ β * (b - a) :=
  su2_wilson_single_link_fluctuation_dobrushin su2Haar hβ staples₁ staples₂
    (continuous_wilsonLinkPot β staples₁).aestronglyMeasurable
    (continuous_wilsonLinkPot β staples₂).aestronglyMeasurable
    j₀ hagree hf_meas hfa hfb

end FluctuationResponseDobrushin

-- ============================================================================
-- Section 4: Nearly 4× Improved 4D `SU(2)` Uniform-in-Volume Dobrushin
--            Uniqueness Threshold (`β < 1 / 18`), Mixing & Spectral Gap
-- ============================================================================

section Improved4DDobrushinThreshold

/-- **Improved 4D `SU(2)` Wilson Dobrushin Uniqueness Threshold:**
    `β_D' = 1 / 18` (`≈ 0.05556`), obtained from the fluctuation-response single-link
    bound `C_{ℓ,ℓ'} ≤ β` and exact 4D hypercubic neighbor degree `18`. -/
noncomputable def su2Wilson4DImprovedThreshold : ℝ :=
  1 / 18

/-- **Improved 4D `SU(2)` Wilson Dobrushin Contraction Coefficient:**
    `α'(β) = 18 * β`. -/
noncomputable def su2Wilson4DImprovedCoeff (β : ℝ) : ℝ :=
  18 * β

/-- **Improved 4D `SU(2)` Wilson Dobrushin Spatial Decay Mass:**
    `m_D'(β) = Real.log (1 / (18 * β))`. -/
noncomputable def su2Wilson4DImprovedMass (β : ℝ) : ℝ :=
  Real.log (1 / su2Wilson4DImprovedCoeff β)

/-- **Strict Nearly-4× Threshold Expansion Theorem:**
    Proves both `(1 / 4) * Real.log (18 / 17) < 1 / 18` AND the quantitative ratio bound
    `(34 / 9) * ((1 / 4) * Real.log (18 / 17)) ≤ 1 / 18` (> 3.77× strictly proved,
    numerically ≈ 3.887×!). -/
theorem su2_wilson_4d_threshold_strictly_improved :
    su2Wilson4DDobrushinThreshold < su2Wilson4DImprovedThreshold ∧
      (34 / 9 : ℝ) * su2Wilson4DDobrushinThreshold ≤ su2Wilson4DImprovedThreshold := by
  unfold su2Wilson4DDobrushinThreshold su2Wilson4DImprovedThreshold
  have hlog_le : Real.log (18 / 17 : ℝ) ≤ 1 / 17 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 18 / 17)
    linarith
  exact ⟨by linarith, by linarith⟩

/-- For all `0 ≤ β < 1 / 18`, the improved 4D Dobrushin coefficient satisfies `0 ≤ α'(β) < 1`. -/
theorem su2_wilson_4d_improved_contraction {β : ℝ}
    (hβ0 : 0 ≤ β) (hβD : β < su2Wilson4DImprovedThreshold) :
    0 ≤ su2Wilson4DImprovedCoeff β ∧ su2Wilson4DImprovedCoeff β < 1 := by
  unfold su2Wilson4DImprovedThreshold at hβD
  unfold su2Wilson4DImprovedCoeff
  exact ⟨by linarith, by linarith⟩

/-- For all `0 < β < 1 / 18`, the improved Dobrushin spatial decay mass is strictly positive
    and satisfies `Real.exp (-m_D'(β)) = 18 * β`. -/
theorem su2Wilson4DImprovedMass_pos_and_exp {β : ℝ}
    (hβ0 : 0 < β) (hβD : β < su2Wilson4DImprovedThreshold) :
    0 < su2Wilson4DImprovedMass β ∧
      Real.exp (-su2Wilson4DImprovedMass β) = su2Wilson4DImprovedCoeff β := by
  have hpos : 0 < su2Wilson4DImprovedCoeff β := by
    unfold su2Wilson4DImprovedCoeff; linarith
  have hlt : su2Wilson4DImprovedCoeff β < 1 :=
    (su2_wilson_4d_improved_contraction (le_of_lt hβ0) hβD).2
  unfold su2Wilson4DImprovedMass
  constructor
  · exact Real.log_pos ((one_lt_div hpos).mpr hlt)
  · rw [one_div, Real.log_inv, neg_neg, Real.exp_log hpos]

/-- **Strict Dominance Over the Prior Boltzmann-TV Contraction Rate Across `(0, 1/18)`:**
    1. For EVERY `0 < β < 1 / 18`: `18 * β < 18 * (1 - Real.exp (-4 * β))`
       (strictly smaller contraction rate);
    2. For EVERY `0 < β < su2Wilson4DDobrushinThreshold` and `C_blk > 0`:
       both the spatial decay mass `m_D'(β)` and the uniform-in-volume Poincaré spectral gap
       `uniformSpectralGap C_blk (18 * β)` strictly dominate the prior bounds! -/
theorem su2_wilson_4d_improved_contraction_strictly_sharper :
    (∀ β : ℝ, 0 < β → β < su2Wilson4DImprovedThreshold →
      su2Wilson4DImprovedCoeff β < su2Wilson4DDobrushinCoeff β) ∧
    (∀ β C_blk : ℝ, 0 < β → β < su2Wilson4DDobrushinThreshold → 0 < C_blk →
      su2Wilson4DDobrushinMass β < su2Wilson4DImprovedMass β ∧
      uniformSpectralGap C_blk (su2Wilson4DDobrushinCoeff β) <
        uniformSpectralGap C_blk (su2Wilson4DImprovedCoeff β)) := by
  have hstrict : ∀ β : ℝ, 0 < β → β < su2Wilson4DImprovedThreshold →
      su2Wilson4DImprovedCoeff β < su2Wilson4DDobrushinCoeff β := by
    intro β hβ0 hβD
    unfold su2Wilson4DImprovedThreshold at hβD
    unfold su2Wilson4DImprovedCoeff su2Wilson4DDobrushinCoeff
    have h1 : 1 + 4 * β ≤ Real.exp (4 * β) := by
      have h := Real.add_one_le_exp (4 * β)
      linarith
    have hpos : 0 < 1 + 4 * β := by linarith
    have hexp_neg : Real.exp (-4 * β) ≤ 1 / (1 + 4 * β) := by
      rw [show -4 * β = -(4 * β) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ hpos h1
    have hfrac_lt : 1 / (1 + 4 * β) < 1 - β := by
      rw [div_lt_iff₀ hpos]
      nlinarith
    linarith
  refine ⟨hstrict, ?_⟩
  intro β C_blk hβ0 hβold hC
  have hβnew : β < su2Wilson4DImprovedThreshold :=
    lt_trans hβold su2_wilson_4d_threshold_strictly_improved.1
  have hα_lt : su2Wilson4DImprovedCoeff β < su2Wilson4DDobrushinCoeff β :=
    hstrict β hβ0 hβnew
  have hαnew_pos : 0 < su2Wilson4DImprovedCoeff β := by
    unfold su2Wilson4DImprovedCoeff; linarith
  have hαold_pos : 0 < su2Wilson4DDobrushinCoeff β := su2Wilson4DDobrushinCoeff_pos hβ0
  have hαold_lt1 : su2Wilson4DDobrushinCoeff β < 1 :=
    (su2_wilson_4d_dobrushin_uniform_contraction (le_of_lt hβ0) hβold).2
  constructor
  · unfold su2Wilson4DDobrushinMass su2Wilson4DImprovedMass
    exact Real.log_lt_log (one_div_pos.mpr hαold_pos)
      (one_div_lt_one_div_of_lt hαnew_pos hα_lt)
  · unfold uniformSpectralGap
    refine div_lt_div_of_pos_right ?_ hC
    have h1 : 0 < 1 - su2Wilson4DDobrushinCoeff β := by linarith
    have h2 : 1 - su2Wilson4DDobrushinCoeff β < 1 - su2Wilson4DImprovedCoeff β := by linarith
    nlinarith

/-- Derived row-sum bound for any 4D `SU(2)` Wilson link-to-link interdependence matrix
    with entrywise fluctuation-response bound `A i j ≤ β` and degree `≤ 18`. -/
theorem su2_wilson_4d_improved_row_sum_le {N : ℕ} {β : ℝ}
    (hβ0 : 0 ≤ β) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA_entry : ∀ i j, A i j ≤ β)
    (hA_deg : ∀ i, (Finset.univ.filter (fun j : Fin N => A i j ≠ 0)).card ≤ 18)
    (i : Fin N) :
    ∑ j : Fin N, A i j ≤ su2Wilson4DImprovedCoeff β := by
  set S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => A i j ≠ 0)
  have hsum_eq : ∑ j : Fin N, A i j = ∑ j ∈ S, A i j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro j _ hjS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjS
    exact hjS
  rw [hsum_eq]
  calc
    ∑ j ∈ S, A i j ≤ ∑ _j ∈ S, β := Finset.sum_le_sum fun j _ => hA_entry i j
    _ = (S.card : ℝ) * β := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (18 : ℝ) * β := mul_le_mul_of_nonneg_right (by exact_mod_cast hA_deg i) hβ0
    _ = su2Wilson4DImprovedCoeff β := rfl

/-- **Expanded Uniform-in-Volume 4D `SU(2)` Wilson Dobrushin Mixing, Exponential Decay,
    and Poincaré Spectral Gap Across `0 < β < 1 / 18`:**
    Plugs the fluctuation-response 4D Dobrushin contraction rate `α'(β) = 18 * β < 1`
    directly into `DobrushinUniformVolumePoincareBridge` for ANY finite volume `N : ℕ`. -/
theorem su2_wilson_4d_improved_uniform_mixing_and_poincare
    {N R : ℕ} {β C₀ Var : ℝ}
    (hβ0 : 0 < β) (hβD : β < su2Wilson4DImprovedThreshold)
    (hR : 0 < R) (hC₀ : 0 < C₀)
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    {A : Matrix (Fin N) (Fin N) ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j)
    (hA_entry : ∀ i j, A i j ≤ β)
    (hA_rowdeg : ∀ i, (Finset.univ.filter (fun j : Fin N => A i j ≠ 0)).card ≤ 18)
    (hA_coldeg : ∀ j, (Finset.univ.filter (fun i : Fin N => A i j ≠ 0)).card ≤ 18)
    (hrange : ∀ i j, R < dist i j → A i j = 0)
    {d g E_Γ : Fin N → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + (A.mulVec d) i)
    (hvar : Var ≤ (C₀ * Real.exp (2 * β * (6 : ℕ))) * ∑ i : Fin N, (d i) ^ 2)
    (henergy : ∑ i : Fin N, (g i) ^ 2 ≤ ∑ i : Fin N, E_Γ i) :
    let α := su2Wilson4DImprovedCoeff β
    let C_blk := C₀ * Real.exp (2 * β * (6 : ℕ))
    (∀ (K : ℕ) (δ : Fin N → ℝ),
      ‖(neumannPartialSum A K).mulVec δ‖ ≤ (1 / (1 - α)) * ‖δ‖) ∧
    (0 < su2Wilson4DImprovedMass β ∧
      ∀ (K : ℕ) (i j : Fin N),
        (neumannPartialSum A K) i j ≤
          Real.exp (-su2Wilson4DImprovedMass β * ((dist i j / R : ℕ) : ℝ)) / (1 - α)) ∧
    (Var ≤ uniformPoincareConst C_blk α * ∑ i : Fin N, E_Γ i ∧
      0 < uniformSpectralGap C_blk α ∧
      uniformSpectralGap C_blk α * Var ≤ ∑ i : Fin N, E_Γ i) := by
  have hα_pos : 0 < su2Wilson4DImprovedCoeff β := by
    unfold su2Wilson4DImprovedCoeff; linarith
  have hα_lt : su2Wilson4DImprovedCoeff β < 1 :=
    (su2_wilson_4d_improved_contraction (le_of_lt hβ0) hβD).2
  have hrow : ∀ i, ∑ j : Fin N, A i j ≤ su2Wilson4DImprovedCoeff β :=
    su2_wilson_4d_improved_row_sum_le (le_of_lt hβ0) hA_entry hA_rowdeg
  have hcol : ∀ j, ∑ i : Fin N, A i j ≤ su2Wilson4DImprovedCoeff β := by
    intro j
    have hAT := su2_wilson_4d_improved_row_sum_le (le_of_lt hβ0) (A := A.transpose)
      (fun r c => hA_entry c r) (fun r => hA_coldeg r) j
    simpa [Matrix.transpose_apply] using hAT
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro K δ
    exact dobrushin_neumann_uniform_bound hA_nn (le_of_lt hα_pos) hα_lt hrow K δ
  · refine ⟨(su2Wilson4DImprovedMass_pos_and_exp hβ0 hβD).1, ?_⟩
    intro K i j
    exact (finite_range_neumann_exp_rate dist hdist_self hdist_tri hR hA_nn
      hα_pos hα_lt hrow hrange K i j).2
  · exact wilson_uniform_volume_poincare_and_gap (P := 6) hA_nn hC₀
      (le_of_lt hα_pos) hα_lt hrow hcol hd_nn hrec hvar henergy

/-- **Expanded 4D `SU(2)` Wilson Dobrushin OS Transfer-Matrix Spectral Gap (`0 < β < 1 / 18`):**
    Composes `α'(β) = 18 * β = exp(-m_D'(β)) < 1` directly with
    `YMMasterSynthesis.vacOrtho_mass_gap_iff_correlator_exp_decay`. -/
theorem su2_wilson_4d_improved_os_mass_gap
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {Ω : H} {β : ℝ}
    (hβ0 : 0 < β) (hβD : β < su2Wilson4DImprovedThreshold)
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    (hVac : T Ω = Ω)
    (hClust : ∀ ψ ∈ vacOrtho Ω, ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, |⟪ψ, (T ^ k) ψ⟫| ≤ C * (su2Wilson4DImprovedCoeff β) ^ k) :
    0 < su2Wilson4DImprovedMass β ∧
      ∀ ψ ∈ vacOrtho Ω, ‖T ψ‖ ≤ Real.exp (-su2Wilson4DImprovedMass β) * ‖ψ‖ := by
  obtain ⟨hm_pos, hexp⟩ := su2Wilson4DImprovedMass_pos_and_exp hβ0 hβD
  refine ⟨hm_pos, ?_⟩
  refine (vacOrtho_mass_gap_iff_correlator_exp_decay hSymm hVac).mpr ?_
  intro ψ hψ
  rcases hClust ψ hψ with ⟨C, hC, hCorr⟩
  refine ⟨C, hC, fun k => ?_⟩
  have hpow : (su2Wilson4DImprovedCoeff β) ^ k =
      Real.exp (-su2Wilson4DImprovedMass β * (k : ℝ)) := by
    rw [← hexp, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [← hpow]
  exact hCorr k

end Improved4DDobrushinThreshold

-- ============================================================================
-- Kernel Axiom Audits (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms s3Var_sd_identity
#print axioms s3Mean_sd_quadratic
#print axioms s3Mean_lt_quadratic_upper
#print axioms s3Mean_gt_div_add_four
#print axioms s3Mean_ge_div_add_two
#print axioms s3Var_le_one_fourth
#print axioms s3Var_le_sub_two_div_sq
#print axioms s3Var_le_three_halves_div
#print axioms s3Var_le_three_div
#print axioms s3Var_le_min_one_fourth_three_div
#print axioms tendsto_s3Var_atTop
#print axioms tendsto_s3Mean_atTop
#print axioms su2Mat_tilted_var_collapse
#print axioms hasDerivAt_gibbsExpect_linear_cross
#print axioms abs_gibbsCov_le_popoviciu
#print axioms gibbsAvg_diff_le_quarter_osc
#print axioms gibbsAvg_diff_le_half_delta_osc
#print axioms su2_wilson_single_link_fluctuation_dobrushin
#print axioms su2Haar_wilson_single_link_fluctuation_dobrushin
#print axioms su2_wilson_4d_threshold_strictly_improved
#print axioms su2_wilson_4d_improved_contraction_strictly_sharper
#print axioms su2_wilson_4d_improved_uniform_mixing_and_poincare
#print axioms su2_wilson_4d_improved_os_mass_gap

end MathIR.YM.SU2FluctuationDobrushinImprovement
