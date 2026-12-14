/-
  MathIR/YM/SU2WilsonMeasureAndSusceptibility.lean
  ------------------------------------------------
  Continuous `S³` (`SU(2)`) Weyl–Lebesgue Change of Variables, Catalan Moments,
  Exact Single-Link Susceptibility / Fluctuation-Dissipation Theorem, and
  Volume-Uniform Strong-Coupling Dobrushin Threshold Plug-In (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorryAx`, zero warnings, standard axioms only).

  Mathematical scope (`scope: "exploratory_research"` — Yang–Mills Priorities A + C):
    1. **Exact Weyl–Lebesgue & Catalan Bridge (Priority A):**
       - Proves the exact change-of-variables identity `x = cos θ` linking
         `SU2WeylCharacter.su2WeylAvg` on `[0, π]` to `ContinuousS3IntegralBridge.s3Moment`
         and `s3Weight` on `[-1, 1]`:
         * `s3Integral_eq_weylAvg`: for every continuous `g : ℝ → ℝ`,
           `∫ x in (-1)..1, g x * √(1 - x²) = (π / 2) * su2WeylAvg (fun θ => g (cos θ))`.
         * `s3Moment_eq_weylAvg`: `s3Moment z k = (π / 2) * su2WeylAvg (fun θ => (cos θ)^k * exp (z cos θ))`.
         * `s3Moment_zero_zero`: `s3Moment 0 0 = π / 2`.
         * `s3Moment_zero_eq_wilsonCharCoeff`: `s3Moment z 0 = (π / 2) * wilsonCharCoeff z 0` (all `z : ℝ`).
         * `s3Moment_zero_odd`: `s3Moment 0 (2 * n + 1) = 0` for all `n : ℕ`.
         * `s3Moment_zero_even_recurrence`: `(2 * n + 4) * s3Moment 0 (2 * n + 2) = (2 * n + 1) * s3Moment 0 (2 * n)`
           derived directly from `s3Moment_sd_succ 0`.
         * Exact closed-form Catalan moments: `s3Moment 0 2 = π / 8`, `s3Moment 0 4 = π / 16`,
           `s3Moment 0 6 = 5 * π / 128`.
    2. **Exact Continuous Single-Link Susceptibility / Variance (Priority A + C):**
       - Defines `s3Mean z := s3Moment z 1 / s3Moment z 0` and
         `s3Var z := s3Moment z 2 / s3Moment z 0 - (s3Mean z)^2`.
       - Proves `s3Var_eq_integral` and strict positivity `s3Var_pos : 0 < s3Var z` for all `z : ℝ`.
       - Proves the exact Schwinger–Dyson variance identity (`z ≠ 0`):
         `s3Var_sd_identity : s3Var z = 1 - (3 / z) * s3Mean z - (s3Mean z)^2`.
       - Proves differentiation under the integral sign
         `hasDerivAt_s3Moment : HasDerivAt (fun t => s3Moment t k) (s3Moment z (k + 1)) z`
         and deduces the exact fluctuation-dissipation theorem
         `hasDerivAt_s3Mean : HasDerivAt s3Mean (s3Var z) z` (plus `strictMono_s3Mean`).
       - Proves unconditional quantitative susceptibility bounds:
         * `s3Var_zero : s3Var 0 = 1 / 4` (exact zero-coupling susceptibility).
         * `s3Var_le_one_sub_mean_sq : s3Var z ≤ 1 - (s3Mean z)^2` and `s3Var_le_one : s3Var z ≤ 1`.
         * Sharp unconditional numerical enclosures at `z = 6` and `z = 8` via
           `s3Moment_z6_cf8_cf9_enclosure` and `s3Moment_z8_cf8_cf9_enclosure`:
           `s3Var 6 ≤ 575263 / 15594601` (`< 0.0369`) and `s3Var 8 ≤ 269700049 / 12448757476` (`< 0.0217`).
    3. **Volume-Uniform Strong-Coupling Dobrushin Threshold Plug-In (Priority C):**
       - Plugs `s3Var` into `DobrushinUniformVolumePoincare` on any finite 4D lattice of `N` links
         with interaction degree `≤ 18` (each link shares 6 plaquettes × 3 other links = 18 neighbors)
         and range `R = 1`.
       - `wilson_4d_strong_coupling_dobrushin_gap_and_decay`: for any uniform variance bound `M > 0`
         and coupling `0 ≤ β < 1 / (18 * M)`, the contraction factor `ρ = 18 * β * M < 1` yields a
         strictly positive, volume-independent spectral gap `γ_unif = (1 - ρ)^2 / C_blk > 0` and
         volume-independent exponential decay of block-to-block influence.
       - `wilson_4d_strong_coupling_s3Var_plug_in`: unconditional specialization using `s3Var_le_one`
         (`M = 1`, explicit strong-coupling window `0 ≤ β < 1 / 18`) when pairwise link influences
         are bounded by `β * s3Var (z i j)`.

  `what_it_does_not_establish`:
    - Does not construct the multi-link 4D `SU(2)` Wilson Gibbs measure on `(S³)^{|E|}` or
      derive the pairwise link-to-link Dobrushin influence bound `A i j ≤ β * s3Var (z i j)`
      from conditional expectations of the multi-link Wilson action.
    - Does not establish Dobrushin contraction at intermediate or weak coupling (`β ≫ 1`),
      renormalization-group blocking, continuum scaling (`a → 0`), or the 4D Yang–Mills mass gap.
-/

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.SU2WeylCharacterBridge
import MathIR.Bridge.S3SchwingerDysonIntegralBridge
import MathIR.YM.DobrushinUniformVolumePoincareBridge

set_option maxHeartbeats 400000

open scoped BigOperators Topology
open MeasureTheory Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2WeylCharacter
open MathIR.Bridge.S3SchwingerDysonIntegral
open MathIR.YM.DobrushinUniformVolumePoincare

namespace MathIR.YM.SU2WilsonMeasureAndSusceptibility

-- ============================================================================
-- Section 1: Exact Weyl–Lebesgue Change of Variables & Catalan Moments
-- ============================================================================

/-- **Exact Weyl–Lebesgue Change of Variables (`x = cos θ`):**
    For every continuous `g : ℝ → ℝ`,
    `∫ x in (-1)..1, g x * √(1 - x²) = (π / 2) * su2WeylAvg (fun θ => g (cos θ))`. -/
theorem s3Integral_eq_weylAvg {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in (-1 : ℝ)..1, g x * Real.sqrt (1 - x ^ 2)) =
      (Real.pi / 2) * su2WeylAvg (fun θ => g (Real.cos θ)) := by
  have hf_cont : Continuous (fun x : ℝ => g x * Real.sqrt (1 - x ^ 2)) :=
    hg.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi)
    (f := Real.cos) (f' := fun θ => -Real.sin θ)
    (g := fun x : ℝ => g x * Real.sqrt (1 - x ^ 2))
    (fun θ _ => Real.hasDerivAt_cos θ)
    Real.continuous_sin.neg.continuousOn
    hf_cont
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  have hneg :
      (∫ θ in (0 : ℝ)..Real.pi,
          ((fun x : ℝ => g x * Real.sqrt (1 - x ^ 2)) ∘ Real.cos) θ * (-Real.sin θ)) =
        -(∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * (Real.sin θ) ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have h1mc : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      linarith
    simp only [Function.comp_apply, h1mc, Real.sqrt_sq hsin_nn]
    ring
  have hint_eq :
      (∫ x in (-1 : ℝ)..1, g x * Real.sqrt (1 - x ^ 2)) =
        ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * (Real.sin θ) ^ 2 := by
    linarith
  rw [hint_eq]
  unfold su2WeylAvg
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- Exact Weyl-average representation of every continuous `S³` moment `s3Moment z k`. -/
theorem s3Moment_eq_weylAvg (z : ℝ) (k : ℕ) :
    s3Moment z k =
      (Real.pi / 2) * su2WeylAvg (fun θ => (Real.cos θ) ^ k * Real.exp (z * Real.cos θ)) := by
  have hrew : s3Moment z k =
      ∫ x in (-1 : ℝ)..1, (x ^ k * Real.exp (z * x)) * Real.sqrt (1 - x ^ 2) := by
    unfold s3Moment s3Weight
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  rw [hrew]
  exact s3Integral_eq_weylAvg
    ((continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))

/-- Exact zero-coupling partition function: `s3Moment 0 0 = π / 2`. -/
theorem s3Moment_zero_zero : s3Moment 0 0 = Real.pi / 2 := by
  rw [s3Moment_eq_weylAvg 0 0]
  simp [su2WeylAvg_one]

/-- Exact Weyl–Lebesgue partition-function identity for all `z : ℝ`:
    `s3Moment z 0 = (π / 2) * wilsonCharCoeff z 0`. -/
theorem s3Moment_zero_eq_wilsonCharCoeff (z : ℝ) :
    s3Moment z 0 = (Real.pi / 2) * wilsonCharCoeff z 0 := by
  rw [s3Moment_eq_weylAvg z 0]
  unfold wilsonCharCoeff
  congr 1
  congr 1
  funext θ
  simp [su2Char]

/-- Exact first-moment Weyl–Lebesgue identity for all `z : ℝ`:
    `s3Moment z 1 = (π / 4) * wilsonCharCoeff z 1`. -/
theorem s3Moment_one_eq_wilsonCharCoeff (z : ℝ) :
    s3Moment z 1 = (Real.pi / 4) * wilsonCharCoeff z 1 := by
  rw [s3Moment_eq_weylAvg z 1]
  unfold wilsonCharCoeff
  have hfn : (fun θ => Real.exp (z * Real.cos θ) * su2Char 1 θ) =
      fun θ => (2 : ℝ) * ((Real.cos θ) ^ 1 * Real.exp (z * Real.cos θ)) := by
    funext θ
    simp only [su2Char, pow_one]
    ring
  rw [hfn, su2WeylAvg_const_mul]
  ring

/-- All odd moments vanish identically at `z = 0`: `s3Moment 0 (2 * n + 1) = 0`. -/
theorem s3Moment_zero_odd (n : ℕ) : s3Moment 0 (2 * n + 1) = 0 := by
  rw [s3Moment_eq_weylAvg 0 (2 * n + 1)]
  have hrefl := su2WeylAvg_pi_sub (fun θ => (Real.cos θ) ^ (2 * n + 1) * Real.exp (0 * Real.cos θ))
  have hneg :
      (fun θ => (Real.cos (Real.pi - θ)) ^ (2 * n + 1) * Real.exp (0 * Real.cos (Real.pi - θ))) =
        fun θ => (-1 : ℝ) * ((Real.cos θ) ^ (2 * n + 1) * Real.exp (0 * Real.cos θ)) := by
    funext θ
    rw [Real.cos_pi_sub, neg_pow]
    have hodd : (-1 : ℝ) ^ (2 * n + 1) = -1 := Odd.neg_one_pow ⟨n, rfl⟩
    rw [hodd]
    simp
  rw [hneg, su2WeylAvg_const_mul] at hrefl
  have hzero : su2WeylAvg (fun θ => (Real.cos θ) ^ (2 * n + 1) * Real.exp (0 * Real.cos θ)) = 0 := by
    linarith
  rw [hzero, mul_zero]

/-- **Exact Even-Moment Catalan Recurrence at `z = 0`** (derived directly from `s3Moment_sd_succ 0`):
    `(2 * n + 4) * s3Moment 0 (2 * n + 2) = (2 * n + 1) * s3Moment 0 (2 * n)`. -/
theorem s3Moment_zero_even_recurrence (n : ℕ) :
    (2 * (n : ℝ) + 4) * s3Moment 0 (2 * n + 2) =
      (2 * (n : ℝ) + 1) * s3Moment 0 (2 * n) := by
  have hsd := s3Moment_sd_succ 0 (2 * n)
  simp only [zero_mul, zero_add] at hsd
  push_cast at hsd
  linarith

/-- Exact closed-form second Catalan moment: `s3Moment 0 2 = π / 8`. -/
theorem s3Moment_zero_two : s3Moment 0 2 = Real.pi / 8 := by
  have h := s3Moment_zero_even_recurrence 0
  simp only [Nat.cast_zero, mul_zero, zero_add] at h
  rw [s3Moment_zero_zero] at h
  linarith

/-- Exact closed-form fourth Catalan moment: `s3Moment 0 4 = π / 16`. -/
theorem s3Moment_zero_four : s3Moment 0 4 = Real.pi / 16 := by
  have h := s3Moment_zero_even_recurrence 1
  norm_num at h
  rw [s3Moment_zero_two] at h
  linarith

/-- Exact closed-form sixth Catalan moment: `s3Moment 0 6 = 5 * π / 128`. -/
theorem s3Moment_zero_six : s3Moment 0 6 = 5 * Real.pi / 128 := by
  have h := s3Moment_zero_even_recurrence 2
  norm_num at h
  rw [s3Moment_zero_four] at h
  linarith

-- ============================================================================
-- Section 2: Exact Continuous Single-Link Susceptibility / Variance
-- ============================================================================

/-- Continuous single-link `S³` magnetization (mean half-trace) `μ(z) = m₁(z) / m₀(z)`. -/
noncomputable def s3Mean (z : ℝ) : ℝ :=
  s3Moment z 1 / s3Moment z 0

/-- Continuous single-link `S³` susceptibility (variance of half-trace)
    `χ(z) = m₂(z) / m₀(z) - μ(z)²`. -/
noncomputable def s3Var (z : ℝ) : ℝ :=
  s3Moment z 2 / s3Moment z 0 - (s3Mean z) ^ 2

/-- Centered-square integral formula for the continuous `S³` variance:
    `s3Var z = (∫_{-1}^1 (x - s3Mean z)² * s3Weight z x dx) / s3Moment z 0`. -/
theorem s3Var_eq_integral (z : ℝ) :
    s3Var z = (∫ x in (-1 : ℝ)..1, (x - s3Mean z) ^ 2 * s3Weight z x) / s3Moment z 0 := by
  set μ : ℝ := s3Mean z
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hpt : ∀ x : ℝ,
      (x - μ) ^ 2 * s3Weight z x =
        (x ^ 2 * s3Weight z x - (2 * μ) * (x ^ 1 * s3Weight z x)) +
          (μ ^ 2) * (x ^ 0 * s3Weight z x) := by
    intro x
    ring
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

/-- **Strict Positivity of the Continuous `S³` Single-Link Susceptibility:**
    `0 < s3Var z` for EVERY `z : ℝ`. -/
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
    have hsq : 0 < (0 - s3Mean z) ^ 2 := by
      rw [zero_sub, neg_sq]
      exact sq_pos_of_ne_zero h0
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

/-- **Differentiation Under the Integral Sign for `s3Moment`:**
    For every `z : ℝ` and every `k : ℕ`,
    `HasDerivAt (fun t => s3Moment t k) (s3Moment z (k + 1)) z`. -/
theorem hasDerivAt_s3Moment (z : ℝ) (k : ℕ) :
    HasDerivAt (fun t => s3Moment t k) (s3Moment z (k + 1)) z := by
  let F : ℝ → ℝ → ℝ := fun t x => x ^ k * s3Weight t x
  let F' : ℝ → ℝ → ℝ := fun t x => x ^ (k + 1) * s3Weight t x
  let bound : ℝ → ℝ := fun _ => Real.exp (|z| + 1)
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (-1 : ℝ)) (b := 1) (x₀ := z)
    (s := Metric.ball z 1) (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds z zero_lt_one)
    (Filter.Eventually.of_forall fun t =>
      ((continuous_pow k).mul (s3Weight_continuous t)).aestronglyMeasurable)
    (s3Moment_integrable z k (-1) 1)
    (((continuous_pow (k + 1)).mul (s3Weight_continuous z)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x hx t ht => by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨le_of_lt hx.1, hx.2⟩
      have ht_abs : |t| ≤ |z| + 1 := by
        have hdist : |t - z| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        have htri : |t| ≤ |t - z| + |z| := by
          have : t = (t - z) + z := by ring
          calc |t| = |(t - z) + z| := by rw [← this]
            _ ≤ |t - z| + |z| := abs_add_le _ _
        linarith
      have htx : t * x ≤ |z| + 1 := by
        calc t * x ≤ |t * x| := le_abs_self _
          _ = |t| * |x| := abs_mul t x
          _ ≤ (|z| + 1) * 1 := mul_le_mul ht_abs hx_abs (abs_nonneg x) (by positivity)
          _ = |z| + 1 := mul_one _
      have hexp : Real.exp (t * x) ≤ Real.exp (|z| + 1) := Real.exp_le_exp.mpr htx
      have hsqrt : Real.sqrt (1 - x ^ 2) ≤ 1 := by
        calc Real.sqrt (1 - x ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
          _ = 1 := Real.sqrt_one
      have hpow : |x| ^ (k + 1) ≤ 1 := pow_le_one₀ (abs_nonneg x) hx_abs
      simp only [F', bound, s3Weight, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _)]
      have hprod1 : Real.exp (t * x) * Real.sqrt (1 - x ^ 2) ≤ Real.exp (|z| + 1) := by
        calc Real.exp (t * x) * Real.sqrt (1 - x ^ 2)
            ≤ Real.exp (|z| + 1) * 1 :=
              mul_le_mul hexp hsqrt (Real.sqrt_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (|z| + 1) := mul_one _
      calc |x| ^ (k + 1) * (Real.exp (t * x) * Real.sqrt (1 - x ^ 2))
          ≤ 1 * Real.exp (|z| + 1) :=
            mul_le_mul hpow hprod1
              (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) zero_le_one
        _ = Real.exp (|z| + 1) := one_mul _)
    (continuous_const.intervalIntegrable (-1) 1)
    (Filter.Eventually.of_forall fun x _ t _ => by
      have hlin : HasDerivAt (fun u : ℝ => u * x) x t := by
        simpa using (hasDerivAt_id t).mul_const x
      have hexp : HasDerivAt (fun u : ℝ => Real.exp (u * x)) (Real.exp (t * x) * x) t :=
        hlin.exp
      have hmul := (hexp.mul_const (Real.sqrt (1 - x ^ 2))).const_mul (x ^ k)
      have heq : x ^ k * (Real.exp (t * x) * x * Real.sqrt (1 - x ^ 2)) = F' t x := by
        dsimp only [F', s3Weight]
        rw [pow_succ]
        ring
      rwa [heq] at hmul)
  exact hres.2

/-- **Exact Fluctuation-Dissipation Theorem for the Continuous `S³` Wilson Measure:**
    For every `z : ℝ`, `d/dz (s3Mean z) = s3Var z`. -/
theorem hasDerivAt_s3Mean (z : ℝ) : HasDerivAt s3Mean (s3Var z) z := by
  have hm0 : s3Moment z 0 ≠ 0 := ne_of_gt (s3Moment_zero_pos z)
  have hdiv := (hasDerivAt_s3Moment z 1).div (hasDerivAt_s3Moment z 0) hm0
  have heq : (s3Moment z 2 * s3Moment z 0 - s3Moment z 1 * s3Moment z 1) / s3Moment z 0 ^ 2 =
      s3Var z := by
    unfold s3Var s3Mean
    field_simp [hm0]
  rwa [heq] at hdiv

/-- Strict monotonicity of the single-link magnetization `s3Mean` in the field `z`. -/
theorem strictMono_s3Mean : StrictMono s3Mean :=
  strictMono_of_deriv_pos fun z => by
    rw [(hasDerivAt_s3Mean z).deriv]
    exact s3Var_pos z

-- ============================================================================
-- Section 3: Unconditional Quantitative Susceptibility Bounds
-- ============================================================================

/-- Exact zero-coupling mean: `s3Mean 0 = 0`. -/
theorem s3Mean_zero : s3Mean 0 = 0 := by
  unfold s3Mean
  have h1 : s3Moment 0 1 = 0 := s3Moment_zero_odd 0
  rw [h1, zero_div]

/-- **Exact Zero-Coupling Susceptibility:** `s3Var 0 = 1 / 4`. -/
theorem s3Var_zero : s3Var 0 = 1 / 4 := by
  unfold s3Var
  rw [s3Moment_zero_two, s3Moment_zero_zero, s3Mean_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  norm_num

/-- Sharp elementary bound `s3Moment z 2 ≤ s3Moment z 0` for all `z : ℝ`. -/
lemma s3Moment_two_le_zero (z : ℝ) : s3Moment z 2 ≤ s3Moment z 0 := by
  unfold s3Moment
  refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    (s3Moment_integrable z 2 (-1) 1) (s3Moment_integrable z 0 (-1) 1) ?_
  intro x hx
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  simpa using mul_le_mul_of_nonneg_right hx2 (s3Weight_nonneg z x)

/-- Unconditional bound `s3Var z ≤ 1 - (s3Mean z)²` for all `z : ℝ`. -/
theorem s3Var_le_one_sub_mean_sq (z : ℝ) : s3Var z ≤ 1 - (s3Mean z) ^ 2 := by
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hdiv : s3Moment z 2 / s3Moment z 0 ≤ 1 :=
    (div_le_one hm0).mpr (s3Moment_two_le_zero z)
  unfold s3Var
  linarith

/-- Unconditional uniform susceptibility bound: `s3Var z ≤ 1` for all `z : ℝ`. -/
theorem s3Var_le_one (z : ℝ) : s3Var z ≤ 1 := by
  linarith [s3Var_le_one_sub_mean_sq z, sq_nonneg (s3Mean z)]

/-- **Unconditional Numerical Susceptibility Upper Bound at `z = 6`:**
    Derived directly from `s3Var_sd_identity` and `s3Moment_z6_cf8_cf9_enclosure`:
    `s3Var 6 ≤ 575263 / 15594601` (`≈ 0.03689`). -/
theorem s3Var_z6_le : s3Var 6 ≤ 575263 / 15594601 := by
  have hsd := s3Var_sd_identity (z := 6) (by norm_num)
  have hcf := s3Moment_z6_cf8_cf9_enclosure.1
  have hm0 : 0 < s3Moment 6 0 := s3Moment_zero_pos 6
  have hμ_ge : (3012 : ℝ) / 3949 ≤ s3Mean 6 := by
    unfold s3Mean
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3949) hm0]
    linarith
  rw [hsd]
  nlinarith

/-- **Unconditional Numerical Susceptibility Upper Bound at `z = 8`:**
    Derived directly from `s3Var_sd_identity` and `s3Moment_z8_cf8_cf9_enclosure`:
    `s3Var 8 ≤ 269700049 / 12448757476` (`≈ 0.02166`). -/
theorem s3Var_z8_le : s3Var 8 ≤ 269700049 / 12448757476 := by
  have hsd := s3Var_sd_identity (z := 8) (by norm_num)
  have hcf := s3Moment_z8_cf8_cf9_enclosure.1
  have hm0 : 0 < s3Moment 8 0 := s3Moment_zero_pos 8
  have hμ_ge : (45702 : ℝ) / 55787 ≤ s3Mean 8 := by
    unfold s3Mean
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 55787) hm0]
    linarith
  rw [hsd]
  nlinarith

-- ============================================================================
-- Section 4: Volume-Uniform Strong-Coupling 4D Dobrushin Threshold Plug-In
-- ============================================================================

/-- Row/column sum bound for a nonnegative matrix supported on neighbor sets of size `≤ 18`
    with entrywise bound `c ≥ 0`. -/
private lemma matrix_sum_le_of_card_le_18 {N : ℕ}
    {f : Fin N → ℝ} {nbrs : Finset (Fin N)} {c : ℝ}
    (hc : 0 ≤ c) (hcard : nbrs.card ≤ 18)
    (hsupp : ∀ j, j ∉ nbrs → f j = 0)
    (hbound : ∀ j, f j ≤ c) :
    ∑ j : Fin N, f j ≤ 18 * c := by
  have hsum_eq : ∑ j : Fin N, f j = ∑ j ∈ nbrs, f j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ nbrs) ?_
    intro j _ hj
    exact hsupp j hj
  rw [hsum_eq]
  calc
    ∑ j ∈ nbrs, f j ≤ ∑ _j ∈ nbrs, c := Finset.sum_le_sum fun j _ => hbound j
    _ = (nbrs.card : ℝ) * c := by simp
    _ ≤ 18 * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc

/-- **Volume-Uniform Strong-Coupling 4D Dobrushin Spectral Gap & Exponential Influence Decay:**
    On ANY finite 4D lattice of `N` links where each link interacts with at most `18` neighbors
    (6 plaquettes × 3 other links per plaquette = 18) at range `R = 1`, if pairwise link-to-link
    Dobrushin influence satisfies `0 ≤ A i j ≤ β * M` (where `M > 0` bounds the single-link
    susceptibility `s3Var`) and `0 ≤ β < 1 / (18 * M)`, then with contraction factor
    `ρ = 18 * β * M < 1`:
    1. `0 ≤ ρ < 1` (independent of lattice volume `N`).
    2. The volume-independent Poincaré inequality and strictly positive spectral gap
       `γ_unif = (1 - ρ)² / (C₀ * exp (2 * β * P)) > 0` hold uniformly in `N`.
    3. For every truncation `K : ℕ` and every pair of links `i, j : Fin N`, the Neumann
       influence propagation decays exponentially in `dist i j`:
       `(neumannPartialSum A K) i j ≤ ρ ^ (dist i j) / (1 - ρ)`,
       completely independent of `N` and `K`. -/
theorem wilson_4d_strong_coupling_dobrushin_gap_and_decay {N P : ℕ}
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (rowNbrs colNbrs : Fin N → Finset (Fin N))
    (hrow_deg : ∀ i, (rowNbrs i).card ≤ 18)
    (hcol_deg : ∀ j, (colNbrs j).card ≤ 18)
    {A : Matrix (Fin N) (Fin N) ℝ} {β M C₀ Var : ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j)
    (hrow_supp : ∀ i j, j ∉ rowNbrs i → A i j = 0)
    (hcol_supp : ∀ i j, i ∉ colNbrs j → A i j = 0)
    (hrange : ∀ i j, 1 < dist i j → A i j = 0)
    (hM : 0 < M) (hβ0 : 0 ≤ β) (hβ_lt : β < 1 / (18 * M))
    (hA_le : ∀ i j, A i j ≤ β * M)
    (hC₀ : 0 < C₀)
    {d g E_Γ : Fin N → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + (A.mulVec d) i)
    (hvar : Var ≤ (C₀ * Real.exp (2 * β * (P : ℝ))) * ∑ i : Fin N, (d i) ^ 2)
    (henergy : ∑ i : Fin N, (g i) ^ 2 ≤ ∑ i : Fin N, E_Γ i) :
    let ρ : ℝ := 18 * β * M
    let C_blk : ℝ := C₀ * Real.exp (2 * β * (P : ℝ))
    0 ≤ ρ ∧ ρ < 1 ∧
      Var ≤ uniformPoincareConst C_blk ρ * ∑ i : Fin N, E_Γ i ∧
      0 < uniformSpectralGap C_blk ρ ∧
      uniformSpectralGap C_blk ρ * Var ≤ ∑ i : Fin N, E_Γ i ∧
      (∀ (K : ℕ) (i j : Fin N),
        (neumannPartialSum A K) i j ≤ ρ ^ (dist i j) / (1 - ρ)) := by
  intro ρ C_blk
  have h18M_pos : 0 < 18 * M := by positivity
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ < 1 := by
    have hmul := (lt_div_iff₀ h18M_pos).mp hβ_lt
    dsimp only [ρ]
    linarith
  have hrow : ∀ i : Fin N, ∑ j : Fin N, A i j ≤ ρ := by
    intro i
    have h := matrix_sum_le_of_card_le_18 (mul_nonneg hβ0 hM.le) (hrow_deg i)
      (fun j hj => hrow_supp i j hj) (fun j => hA_le i j)
    dsimp only [ρ]
    linarith
  have hcol : ∀ j : Fin N, ∑ i : Fin N, A i j ≤ ρ := by
    intro j
    have h := matrix_sum_le_of_card_le_18 (mul_nonneg hβ0 hM.le) (hcol_deg j)
      (fun i hi => hcol_supp i j hi) (fun i => hA_le i j)
    dsimp only [ρ]
    linarith
  have ⟨hPI, hgap_pos, hgap_ineq⟩ :=
    wilson_uniform_volume_poincare_and_gap hA_nn hC₀ hρ0 hρ1 hrow hcol hd_nn hrec hvar henergy
  refine ⟨hρ0, hρ1, hPI, hgap_pos, hgap_ineq, ?_⟩
  intro K i j
  have hdec := finite_range_neumann_exp_decay dist hdist_self hdist_tri (R := 1)
    Nat.one_pos hA_nn hρ0 hρ1 hrow hrange K i j
  simpa [Nat.div_one] using hdec

/-- **Unconditional Single-Link `s3Var` Strong-Coupling Plug-In (`0 ≤ β < 1 / 18`):**
    Uses the proved global susceptibility bound `s3Var_le_one : ∀ z, s3Var z ≤ 1` directly:
    whenever pairwise 4D link influences satisfy `A i j ≤ β * s3Var (z i j)` for arbitrary
    local effective fields `z : Fin N → Fin N → ℝ`, every coupling `0 ≤ β < 1 / 18` yields
    a volume-independent Poincaré constant, a strictly positive volume-independent spectral gap,
    and volume-independent exponential spatial decay of influence with contraction `ρ = 18 * β < 1`
    (and explicit positive spatial mass `Real.log (1 / (18 * β)) > 0` for `0 < β < 1 / 18`). -/
theorem wilson_4d_strong_coupling_s3Var_plug_in {N P : ℕ}
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (rowNbrs colNbrs : Fin N → Finset (Fin N))
    (hrow_deg : ∀ i, (rowNbrs i).card ≤ 18)
    (hcol_deg : ∀ j, (colNbrs j).card ≤ 18)
    {A : Matrix (Fin N) (Fin N) ℝ} (z : Fin N → Fin N → ℝ) {β C₀ Var : ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j)
    (hrow_supp : ∀ i j, j ∉ rowNbrs i → A i j = 0)
    (hcol_supp : ∀ i j, i ∉ colNbrs j → A i j = 0)
    (hrange : ∀ i j, 1 < dist i j → A i j = 0)
    (hβ0 : 0 < β) (hβ_lt : β < 1 / 18)
    (hA_le : ∀ i j, A i j ≤ β * s3Var (z i j))
    (hC₀ : 0 < C₀)
    {d g E_Γ : Fin N → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + (A.mulVec d) i)
    (hvar : Var ≤ (C₀ * Real.exp (2 * β * (P : ℝ))) * ∑ i : Fin N, (d i) ^ 2)
    (henergy : ∑ i : Fin N, (g i) ^ 2 ≤ ∑ i : Fin N, E_Γ i) :
    let ρ : ℝ := 18 * β
    let C_blk : ℝ := C₀ * Real.exp (2 * β * (P : ℝ))
    0 < ρ ∧ ρ < 1 ∧
      Var ≤ uniformPoincareConst C_blk ρ * ∑ i : Fin N, E_Γ i ∧
      0 < uniformSpectralGap C_blk ρ ∧
      uniformSpectralGap C_blk ρ * Var ≤ ∑ i : Fin N, E_Γ i ∧
      0 < Real.log (1 / ρ) ∧
      (∀ (K : ℕ) (i j : Fin N),
        (neumannPartialSum A K) i j ≤
          Real.exp (-Real.log (1 / ρ) * (dist i j : ℝ)) / (1 - ρ)) := by
  intro ρ C_blk
  have hA_le1 : ∀ i j, A i j ≤ β * 1 := fun i j =>
    le_trans (hA_le i j) (mul_le_mul_of_nonneg_left (s3Var_le_one (z i j)) hβ0.le)
  have hmain := wilson_4d_strong_coupling_dobrushin_gap_and_decay dist hdist_self hdist_tri
    rowNbrs colNbrs hrow_deg hcol_deg hA_nn hrow_supp hcol_supp hrange
    zero_lt_one hβ0.le (by linarith) hA_le1 hC₀ hd_nn hrec hvar henergy
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ_eq : 18 * β * 1 = ρ := by dsimp only [ρ]; ring
  rw [hρ_eq] at hmain
  rcases hmain with ⟨_, hρ1, hPI, hgap_pos, hgap_ineq, _⟩
  have hrow : ∀ i : Fin N, ∑ j : Fin N, A i j ≤ ρ := by
    intro i
    have h := matrix_sum_le_of_card_le_18 hβ0.le (hrow_deg i)
      (fun j hj => hrow_supp i j hj) (fun j => by simpa using hA_le1 i j)
    dsimp only [ρ]
    linarith
  have hmass_pos : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ_pos).mpr hρ1)
  refine ⟨hρ_pos, hρ1, hPI, hgap_pos, hgap_ineq, hmass_pos, ?_⟩
  intro K i j
  have hrate := finite_range_neumann_exp_rate dist hdist_self hdist_tri (R := 1)
    Nat.one_pos hA_nn hρ_pos hρ1 hrow hrange K i j
  simpa [Nat.div_one] using hrate.2

end MathIR.YM.SU2WilsonMeasureAndSusceptibility

#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.s3Integral_eq_weylAvg
#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.s3Moment_zero_zero
#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.s3Moment_zero_eq_wilsonCharCoeff
#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.s3Moment_zero_odd
#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.s3Moment_zero_even_recurrence
#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.s3Moment_zero_two
#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.s3Moment_zero_four
#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.s3Moment_zero_six
#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.s3Var_pos
#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.s3Var_sd_identity
#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.hasDerivAt_s3Moment
#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.hasDerivAt_s3Mean
#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.s3Var_zero
#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.s3Var_le_one
#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.s3Var_z6_le
#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.s3Var_z8_le
#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.wilson_4d_strong_coupling_dobrushin_gap_and_decay
#print axioms MathIR.YM.SU2WilsonMeasureAndSusceptibility.wilson_4d_strong_coupling_s3Var_plug_in
