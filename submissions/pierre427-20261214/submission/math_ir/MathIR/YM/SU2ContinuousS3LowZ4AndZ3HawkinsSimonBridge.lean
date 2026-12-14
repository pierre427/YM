/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.ContinuousS3BesselCFBridge
import MathIR.YM.SU2HawkinsSimonPutinarSOSContractionBridge
import MathIR.YM.SU2ContinuousS3BesselPutinarHawkinsSimonBridge

/-!
# Wave 7 Bridge: Pulling Unconditional Bare Continuous `S³` Heat-Bath Defect + Hawkins–Simon Contraction Down to `z = 4` (`< 1 / 32`), `z = 3` (`< 1 / 8`), and `(z = 6, τ = 1/2)` (`< 1 / 8`)

Extends Wave 6's `SU2ContinuousS3BesselPutinarHawkinsSimonBridge` (`z = 6, τ = 0`) by pulling
the unconditional bare continuous single-link `S³` heat-bath defect probability
`s3HeatBathDefectProb z τ = (∫_{-1}^τ exp(z x) √(1 - x²) dx) / (∫_{-1}^1 exp(z x) √(1 - x²) dx)`
down by `1.5×–2×` in staple strength `z`, with **zero abstract moment hypotheses**:

### Why Direct Piecewise-Linear Exponential Integration Beats Low-Degree Polynomial SOS Here
At `z = 4, τ = 0`, the exact defect probability is `3.0237% < 1/32 = 3.125%`, whereas even the
optimal degree-6 polynomial majorant on `[-1, 1]` has `8.89% > 1/32` (and at `z = 3, τ = 0`,
exact is `7.0416% < 1/8 = 12.5%` while optimal degree-6 polynomial majorant is `16.78% > 1/8`).
By instead bounding the concave semicircle `√(1 - x²)` from **above by rational tangents** on
`[-1, τ]` and from **below by rational secant chords** on `[τ, 1]`, and integrating
`(c0 + c1 * x) * exp(z * (x + 1))` **in exact closed form via the Fundamental Theorem of Calculus**
using a single `Real.exp_bound` bracket for `exp(1 / 16)`, we eliminate polynomial-degree slack
completely while staying 100% elementary and exact.

### Main Results (Zero Abstract Moment Hypotheses!)
1. **Certified Modified-Bessel Continued-Fraction Enclosures at `z = 4` and `z = 3`:**
   - `s3Moment_ratio_z4_enclosure`: `585 / 889 < s3Moment 4 1 / s3Moment 4 0 < 1247 / 1895`
     (width `< 4.8 × 10⁻⁶`).
   - `s3Moment_ratio_z3_enclosure`: `39210 / 69041 < s3Moment 3 1 / s3Moment 3 0 < 651363 / 1146920`
     (width `< 2.5 × 10⁻⁷`).
2. **Unconditional Continuous `S³` Heat-Bath Defect Bounds:**
   - `s3HeatBathDefectProb_z4_bounds`: `0 ≤ s3HeatBathDefectProb 4 0 < 31 / 1000 < 1 / 32`
     (enters the strict `a_d = 3` Hawkins–Simon cone!).
   - `s3HeatBathDefectProb_z3_bounds`: `0 ≤ s3HeatBathDefectProb 3 0 < 1 / 10 < 1 / 8`
     (enters the `a_d = 2` Hawkins–Simon cone!).
   - `s3HeatBathDefectProb_z6_half_bounds`: `0 ≤ s3HeatBathDefectProb 6 (1 / 2) < 11 / 100 < 1 / 8`
     (enters the `a_d = 2` Hawkins–Simon cone at the tighter small-field cap `τ = 1 / 2`!).
3. **Unconditional Hawkins–Simon Positive Lyapunov Sub-Eigenvectors & All-`k` Geometric Decay:**
   - `unconditional_s3_z4_explicit_lyapunov_geom_decay`: `(100, 241)` contracts by
     `≤ (99933 / 100000)^k` at `a_d = 3` for every `k : ℕ`.
   - `unconditional_s3_z3_explicit_lyapunov_geom_decay`: `(10, 13)` contracts by
     `≤ (49 / 50)^k` at `a_d = 2` for every `k : ℕ`.
   - `unconditional_s3_z6_half_explicit_lyapunov_geom_decay`: `(10, 13)` contracts by
     `≤ (499 / 500)^k` at `a_d = 2` for every `k : ℕ`.
4. **Unconditional Product-Replica Screening Margins (`< 1 / 24`) & Wall 2 Contract Snaps:**
   - At `z = 4`: `2 * p^2 < 1 / 500 < 1 / 24` (`bulkInteriorScreeningContract_of_s3_z4_product_defect`).
   - At `z = 3`: `2 * p^2 < 1 / 50 < 1 / 24` (`bulkInteriorScreeningContract_of_s3_z3_product_defect`).
   - At `(z = 6, τ = 1/2)`: `2 * p^2 < 1 / 40 < 1 / 24`.

### `what_it_does_not_establish` (Honest Scope Boundary)
- **Single-link conditional vs. joint 4D bulk Wilson measure:** `exp(z x) √(1 - x²) dx` is still
  the **single-link conditional** (staple-field `z = β ‖∑_{p ∋ e} S_p‖`) heat-bath measure on `S³`.
  Pulling the threshold down from `z = 6` to `z = 4` (`a_d = 3`) and `z = 3` (`a_d = 2`) cuts the
  required local staple alignment by `1.5×–2×`, but does **not** by itself prove that the
  unconditional joint multi-link 4D bulk Wilson measure in `β ∈ [1.5, 15]` satisfies `z ≥ 3` or
  `z ≥ 4` everywhere or discharges `c_scr < 1 / 24` on the full 4D intermediate-coupling canyon.
- Does not by itself establish the continuum 4D Yang–Mills mass gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge

open MathIR.StatMech.AveragedSeamDeterminant
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanStage15
open MathIR.YM.BalabanStage15SeparatedBlocks
open MathIR.YM.BalabanBulkExteriorScreeningBridge
open MathIR.YM.SU2BulkInteriorCovarianceScreening
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2GoodBadEventBulkScreeningBridge
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.ContinuousS3BesselCFBridge
open MathIR.YM.SU2HawkinsSimonPutinarSOSContractionBridge
open MathIR.YM.SU2ContinuousS3BesselPutinarHawkinsSimonBridge

/-! ## Section 1: Certified Modified-Bessel Continued-Fraction Enclosures at `z = 4` and `z = 3` -/

lemma cfLower_three_four : cfLower 3 4 = (585 / 889 : ℝ) := by
  norm_num [cfLower, cfEval, cfStep]

lemma cfUpper_three_four : cfUpper 3 4 = (1247 / 1895 : ℝ) := by
  norm_num [cfUpper, cfEval, cfStep]

lemma cfLower_three_three : cfLower 3 3 = (39210 / 69041 : ℝ) := by
  norm_num [cfLower, cfEval, cfStep]

lemma cfUpper_three_three : cfUpper 3 3 = (651363 / 1146920 : ℝ) := by
  norm_num [cfUpper, cfEval, cfStep]

/-- Certified depth-6/7 modified-Bessel continued-fraction enclosure of `I₂(4)/I₁(4)`:
    `585 / 889 < s3Moment 4 1 / s3Moment 4 0 < 1247 / 1895` (width `< 4.8 × 10⁻⁶`). -/
theorem s3Moment_ratio_z4_enclosure :
    (585 / 889 : ℝ) < s3Moment 4 1 / s3Moment 4 0 ∧
    s3Moment 4 1 / s3Moment 4 0 < (1247 / 1895 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [← cfLower_three_four]
    exact cfLower_lt_s3Moment_ratio 3 (by norm_num)
  · rw [← cfUpper_three_four]
    exact s3Moment_ratio_lt_cfUpper 3 (by norm_num)

/-- Certified depth-6/7 modified-Bessel continued-fraction enclosure of `I₂(3)/I₁(3)`:
    `39210 / 69041 < s3Moment 3 1 / s3Moment 3 0 < 651363 / 1146920` (width `< 2.5 × 10⁻⁷`). -/
theorem s3Moment_ratio_z3_enclosure :
    (39210 / 69041 : ℝ) < s3Moment 3 1 / s3Moment 3 0 ∧
    s3Moment 3 1 / s3Moment 3 0 < (651363 / 1146920 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [← cfLower_three_three]
    exact cfLower_lt_s3Moment_ratio 3 (by norm_num)
  · rw [← cfUpper_three_three]
    exact s3Moment_ratio_lt_cfUpper 3 (by norm_num)

/-! ## Section 2: General Piecewise-Linear Exponential Integral Engine on `S³` -/

/-- Shifted continuous `S³` weight `exp(z (x + 1)) √(1 - x²) = exp(z) * s3Weight z x`.
    Shifting by `+1` keeps all endpoint exponentials `≥ 1` so rational brackets stay positive. -/
noncomputable def shiftedS3Weight (z x : ℝ) : ℝ :=
  Real.exp (z * (x + 1)) * Real.sqrt (1 - x ^ 2)

lemma shiftedS3Weight_eq (z x : ℝ) :
    shiftedS3Weight z x = Real.exp z * s3Weight z x := by
  unfold shiftedS3Weight s3Weight
  have h : z * (x + 1) = z + z * x := by ring
  rw [h, Real.exp_add]
  ring

lemma shiftedS3Weight_continuous (z : ℝ) : Continuous (shiftedS3Weight z) := by
  have h : shiftedS3Weight z = fun x => Real.exp z * s3Weight z x :=
    funext (shiftedS3Weight_eq z)
  rw [h]
  exact continuous_const.mul (s3Weight_continuous z)

lemma shiftedS3Weight_integrable (z a b : ℝ) :
    IntervalIntegrable (shiftedS3Weight z) volume a b :=
  (shiftedS3Weight_continuous z).intervalIntegrable a b

lemma shiftedS3Weight_nonneg (z x : ℝ) : 0 ≤ shiftedS3Weight z x := by
  rw [shiftedS3Weight_eq]
  exact mul_nonneg (Real.exp_pos z).le (s3Weight_nonneg z x)

/-- Ratio comparison: if `N = ∫_{-1}^τ shiftedS3Weight z ≤ U` and
    `0 < L ≤ P = ∫_τ^1 shiftedS3Weight z`, then `s3HeatBathDefectProb z τ ≤ U / (U + L)`. -/
theorem s3HeatBathDefectProb_le_of_shifted_bounds
    {z τ U L : ℝ} (hτ1 : -1 ≤ τ)
    (hU_nn : 0 ≤ U) (hL_pos : 0 < L)
    (hN_le : ∫ x in (-1 : ℝ)..τ, shiftedS3Weight z x ≤ U)
    (hP_ge : L ≤ ∫ x in τ..1, shiftedS3Weight z x) :
    s3HeatBathDefectProb z τ ≤ U / (U + L) := by
  have hN_eq : ∫ x in (-1 : ℝ)..τ, shiftedS3Weight z x = Real.exp z * s3DefectMass z τ := by
    have hfun : shiftedS3Weight z = fun x => Real.exp z * s3Weight z x :=
      funext (shiftedS3Weight_eq z)
    rw [hfun, intervalIntegral.integral_const_mul]
    rfl
  have hTot_eq : ∫ x in (-1 : ℝ)..1, shiftedS3Weight z x = Real.exp z * s3Moment z 0 := by
    have hfun : shiftedS3Weight z = fun x => Real.exp z * s3Weight z x :=
      funext (shiftedS3Weight_eq z)
    rw [hfun, intervalIntegral.integral_const_mul]
    simp [s3Moment]
  have hSplit :
      (∫ x in (-1 : ℝ)..τ, shiftedS3Weight z x) + (∫ x in τ..1, shiftedS3Weight z x) =
        ∫ x in (-1 : ℝ)..1, shiftedS3Weight z x :=
    intervalIntegral.integral_add_adjacent_intervals
      (shiftedS3Weight_integrable z (-1) τ) (shiftedS3Weight_integrable z τ 1)
  have hN_nn : 0 ≤ ∫ x in (-1 : ℝ)..τ, shiftedS3Weight z x :=
    intervalIntegral.integral_nonneg hτ1 (fun x _ => shiftedS3Weight_nonneg z x)
  have hP_pos : 0 < ∫ x in τ..1, shiftedS3Weight z x := lt_of_lt_of_le hL_pos hP_ge
  have hDen_pos : 0 < ∫ x in (-1 : ℝ)..1, shiftedS3Weight z x := by linarith
  have hUL_pos : 0 < U + L := by linarith
  have hexp_pos : 0 < Real.exp z := Real.exp_pos z
  have hprob :
      s3HeatBathDefectProb z τ =
        (∫ x in (-1 : ℝ)..τ, shiftedS3Weight z x) /
          (∫ x in (-1 : ℝ)..1, shiftedS3Weight z x) := by
    unfold s3HeatBathDefectProb
    rw [hN_eq, hTot_eq, mul_div_mul_left _ _ hexp_pos.ne']
  rw [hprob, div_le_div_iff₀ hDen_pos hUL_pos]
  nlinarith

/-- Exact closed-form FTC integral of `(c0 + c1 * x) * exp(z * (x + 1))` on `[a, b]`. -/
lemma integral_lin_mul_exp_shifted (z c0 c1 a b : ℝ) (hz : z ≠ 0) :
    ∫ x in a..b, (c0 + c1 * x) * Real.exp (z * (x + 1)) =
      ((c0 + c1 * b) / z - c1 / z ^ 2) * Real.exp (z * (b + 1)) -
      ((c0 + c1 * a) / z - c1 / z ^ 2) * Real.exp (z * (a + 1)) := by
  let F : ℝ → ℝ := fun x => ((c0 + c1 * x) / z - c1 / z ^ 2) * Real.exp (z * (x + 1))
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt F ((c0 + c1 * x) * Real.exp (z * (x + 1))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (c0 + c1 * t) / z - c1 / z ^ 2) (c1 / z) x := by
      have ha : HasDerivAt (fun t : ℝ => c0 + c1 * t) c1 x := by
        simpa [mul_one] using ((hasDerivAt_id x).const_mul c1).const_add c0
      exact (ha.div_const z).sub_const (c1 / z ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (z * (t + 1)))
        (Real.exp (z * (x + 1)) * z) x := by
      have hb : HasDerivAt (fun t : ℝ => z * (t + 1)) z x := by
        simpa [mul_one] using ((hasDerivAt_id x).add_const (1 : ℝ)).const_mul z
      exact hb.exp
    have hprod := h1.mul h2
    have hsimp :
        (c1 / z) * Real.exp (z * (x + 1)) +
          ((c0 + c1 * x) / z - c1 / z ^ 2) * (Real.exp (z * (x + 1)) * z) =
        (c0 + c1 * x) * Real.exp (z * (x + 1)) := by
      field_simp [hz]
      ring
    exact hprod.congr_deriv hsimp
  have hint : IntervalIntegrable (fun x => (c0 + c1 * x) * Real.exp (z * (x + 1))) volume a b := by
    have hcont : Continuous (fun x : ℝ => (c0 + c1 * x) * Real.exp (z * (x + 1))) :=
      (continuous_const.add (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.add continuous_const)))
    exact hcont.intervalIntegrable a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Pointwise rational tangent upper bound on `√(1 - x²)` over `[-1, 1]`:
    for any `m ∈ [-1, 1]` and `0 < s` with `s² ≤ 1 - m²`,
    `√(1 - x²) ≤ (1 / s) + (-m / s) * x`. -/
lemma sqrt_one_sub_sq_le_tangent {m s x : ℝ}
    (hm1 : -1 ≤ m) (hm2 : m ≤ 1) (hs : 0 < s) (hs2 : s ^ 2 ≤ 1 - m ^ 2)
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    Real.sqrt (1 - x ^ 2) ≤ (1 / s) + (-m / s) * x := by
  have hlin_nn : 0 ≤ (1 / s) + (-m / s) * x := by
    have hnum : 0 ≤ 1 - m * x := by nlinarith
    have heq : (1 / s) + (-m / s) * x = (1 - m * x) / s := by ring
    rw [heq]
    exact div_nonneg hnum hs.le
  rw [Real.sqrt_le_iff]
  refine ⟨hlin_nn, ?_⟩
  have h1 : 1 - x ^ 2 ≤ (1 - m * x) ^ 2 / s ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hs)]
    have hsq : 0 ≤ (x - m) ^ 2 := sq_nonneg (x - m)
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith
    nlinarith
  have heq : ((1 / s) + (-m / s) * x) ^ 2 = (1 - m * x) ^ 2 / s ^ 2 := by
    field_simp [hs.ne']
    ring
  linarith

/-- Pointwise rational secant-chord lower bound on `√(1 - x²)` over `[a, b]`:
    if `0 ≤ ya, yb`, `ya² ≤ 1 - a²`, `yb² ≤ 1 - b²`, then the chord connecting `(a, ya)` to
    `(b, yb)` lies below `√(1 - x²)` everywhere on `[a, b]`. -/
lemma chord_le_sqrt_one_sub_sq {a b ya yb x : ℝ}
    (hab : a < b)
    (ha2 : ya ^ 2 ≤ 1 - a ^ 2) (hb2 : yb ^ 2 ≤ 1 - b ^ 2)
    (hx1 : a ≤ x) (hx2 : x ≤ b) :
    (ya - ((yb - ya) / (b - a)) * a) + ((yb - ya) / (b - a)) * x ≤ Real.sqrt (1 - x ^ 2) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let t : ℝ := (x - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx1) hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hx2 a)
  have hx_eq : x = (1 - t) * a + t * b := by
    dsimp [t]; field_simp [hba.ne']; ring
  have hval_eq :
      (ya - ((yb - ya) / (b - a)) * a) + ((yb - ya) / (b - a)) * x =
        (1 - t) * ya + t * yb := by
    dsimp [t]; field_simp [hba.ne']; ring
  rw [hval_eq]
  apply Real.le_sqrt_of_sq_le
  rw [hx_eq]
  have hcross : 2 * (ya * yb + a * b) ≤ (ya ^ 2 + a ^ 2) + (yb ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (ya - yb), sq_nonneg (a - b)]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hsum :
      ((1 - t) * ya + t * yb) ^ 2 + ((1 - t) * a + t * b) ^ 2 =
        (1 - t) ^ 2 * (ya ^ 2 + a ^ 2) + t ^ 2 * (yb ^ 2 + b ^ 2) +
          2 * (1 - t) * t * (ya * yb + a * b) := by ring
  have hbound :
      (1 - t) ^ 2 * (ya ^ 2 + a ^ 2) + t ^ 2 * (yb ^ 2 + b ^ 2) +
        2 * (1 - t) * t * (ya * yb + a * b) ≤ 1 := by
    nlinarith [sq_nonneg (1 - t), sq_nonneg t, mul_nonneg h1t ht0]
  linarith

/-- One-subinterval rational tangent upper bound on `∫_a^b shiftedS3Weight z x dx`. -/
lemma integral_shiftedS3Weight_le_tangent
    {z a b m s ea_lo ea_hi eb_lo eb_hi U : ℝ}
    (hz : z ≠ 0) (hab : a ≤ b) (ha1 : -1 ≤ a) (hb1 : b ≤ 1)
    (hm1 : -1 ≤ m) (hm2 : m ≤ 1) (hs : 0 < s) (hs2 : s ^ 2 ≤ 1 - m ^ 2)
    (hea : ea_lo ≤ Real.exp (z * (a + 1)) ∧ Real.exp (z * (a + 1)) ≤ ea_hi)
    (heb : eb_lo ≤ Real.exp (z * (b + 1)) ∧ Real.exp (z * (b + 1)) ≤ eb_hi)
    (hU : ∀ ea eb : ℝ, ea_lo ≤ ea → ea ≤ ea_hi → eb_lo ≤ eb → eb ≤ eb_hi →
      ((1 / s + (-m / s) * b) / z - (-m / s) / z ^ 2) * eb -
      ((1 / s + (-m / s) * a) / z - (-m / s) / z ^ 2) * ea ≤ U) :
    ∫ x in a..b, shiftedS3Weight z x ≤ U := by
  have hle :
      ∫ x in a..b, shiftedS3Weight z x ≤
        ∫ x in a..b, ((1 / s) + (-m / s) * x) * Real.exp (z * (x + 1)) := by
    apply intervalIntegral.integral_mono_on hab (shiftedS3Weight_integrable z a b)
    · have hcont : Continuous (fun x : ℝ => ((1 / s) + (-m / s) * x) * Real.exp (z * (x + 1))) :=
        (continuous_const.add (continuous_const.mul continuous_id)).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_id.add continuous_const)))
      exact hcont.intervalIntegrable a b
    · intro x hx
      unfold shiftedS3Weight
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (sqrt_one_sub_sq_le_tangent hm1 hm2 hs hs2 (by linarith [hx.1]) (by linarith [hx.2]))
        (Real.exp_pos _).le
  rw [integral_lin_mul_exp_shifted z (1 / s) (-m / s) a b hz] at hle
  exact hle.trans (hU _ _ hea.1 hea.2 heb.1 heb.2)

/-- One-subinterval rational secant-chord lower bound on `∫_a^b shiftedS3Weight z x dx`. -/
lemma chord_le_integral_shiftedS3Weight
    {z a b ya yb ea_lo ea_hi eb_lo eb_hi L : ℝ}
    (hz : z ≠ 0) (hab : a < b)
    (ha2 : ya ^ 2 ≤ 1 - a ^ 2) (hb2 : yb ^ 2 ≤ 1 - b ^ 2)
    (hea : ea_lo ≤ Real.exp (z * (a + 1)) ∧ Real.exp (z * (a + 1)) ≤ ea_hi)
    (heb : eb_lo ≤ Real.exp (z * (b + 1)) ∧ Real.exp (z * (b + 1)) ≤ eb_hi)
    (hL : ∀ ea eb : ℝ, ea_lo ≤ ea → ea ≤ ea_hi → eb_lo ≤ eb → eb ≤ eb_hi →
      L ≤ (((ya - ((yb - ya) / (b - a)) * a) + ((yb - ya) / (b - a)) * b) / z -
            ((yb - ya) / (b - a)) / z ^ 2) * eb -
          (((ya - ((yb - ya) / (b - a)) * a) + ((yb - ya) / (b - a)) * a) / z -
            ((yb - ya) / (b - a)) / z ^ 2) * ea) :
    L ≤ ∫ x in a..b, shiftedS3Weight z x := by
  let slope : ℝ := (yb - ya) / (b - a)
  let c0 : ℝ := ya - slope * a
  have hge :
      ∫ x in a..b, (c0 + slope * x) * Real.exp (z * (x + 1)) ≤
        ∫ x in a..b, shiftedS3Weight z x := by
    apply intervalIntegral.integral_mono_on hab.le
    · have hcont : Continuous (fun x : ℝ => (c0 + slope * x) * Real.exp (z * (x + 1))) :=
        (continuous_const.add (continuous_const.mul continuous_id)).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_id.add continuous_const)))
      exact hcont.intervalIntegrable a b
    · exact shiftedS3Weight_integrable z a b
    · intro x hx
      unfold shiftedS3Weight
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right
        (chord_le_sqrt_one_sub_sq hab ha2 hb2 hx.1 hx.2)
        (Real.exp_pos _).le
  rw [integral_lin_mul_exp_shifted z c0 slope a b hz] at hge
  exact (hL _ _ hea.1 hea.2 heb.1 heb.2).trans hge

/-! ## Section 3: Certified Rational `Real.exp` Bracket Table (from `Real.exp_bound` at `1 / 16`) -/

lemma exp_bracket_mul {a b c la ha lb hb lc hc : ℝ}
    (hsum : a + b = c)
    (ha_nn : 0 ≤ la) (hb_nn : 0 ≤ lb)
    (hA : la ≤ Real.exp a ∧ Real.exp a ≤ ha)
    (hB : lb ≤ Real.exp b ∧ Real.exp b ≤ hb)
    (hlo : lc ≤ la * lb) (hhi : ha * hb ≤ hc) :
    lc ≤ Real.exp c ∧ Real.exp c ≤ hc := by
  rw [← hsum, Real.exp_add]
  refine ⟨hlo.trans (mul_le_mul hA.1 hB.1 hb_nn (ha_nn.trans hA.1)), ?_⟩
  exact (mul_le_mul hA.2 hB.2 (Real.exp_pos b).le (ha_nn.trans (hA.1.trans hA.2))).trans hhi

lemma exp_0_bracket : (1 : ℝ) ≤ Real.exp 0 ∧ Real.exp 0 ≤ 1 := by
  simp

/-- Base bracket for `exp(1 / 16)` proved directly from Mathlib's `Real.exp_bound` (degree 6). -/
lemma exp_1_16_bracket :
    (665309 / 625000 : ℝ) ≤ Real.exp (1 / 16 : ℝ) ∧
    Real.exp (1 / 16 : ℝ) ≤ (2128989 / 2000000 : ℝ) := by
  have hb := Real.exp_bound (x := (1 / 16 : ℝ)) (n := 6) (by norm_num) (by norm_num)
  rw [abs_le] at hb
  simp [Finset.sum_range_succ, Nat.factorial] at hb
  constructor <;> linarith

lemma exp_1_8_bracket :
    (11331483 / 10000000 : ℝ) ≤ Real.exp (1 / 8 : ℝ) ∧
    Real.exp (1 / 8 : ℝ) ≤ (5665743 / 5000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_1_16_bracket exp_1_16_bracket
    (by norm_num) (by norm_num)

lemma exp_1_4_bracket :
    (51361 / 40000 : ℝ) ≤ Real.exp (1 / 4 : ℝ) ∧
    Real.exp (1 / 4 : ℝ) ≤ (6420129 / 5000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_1_8_bracket exp_1_8_bracket
    (by norm_num) (by norm_num)

lemma exp_1_2_bracket :
    (8243601 / 5000000 : ℝ) ≤ Real.exp (1 / 2 : ℝ) ∧
    Real.exp (1 / 2 : ℝ) ≤ (16487223 / 10000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_1_4_bracket exp_1_4_bracket
    (by norm_num) (by norm_num)

lemma exp_1_bracket :
    (13591391 / 5000000 : ℝ) ≤ Real.exp (1 : ℝ) ∧
    Real.exp (1 : ℝ) ≤ (27182853 / 10000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_1_2_bracket exp_1_2_bracket
    (by norm_num) (by norm_num)

lemma exp_2_bracket :
    (73890363 / 10000000 : ℝ) ≤ Real.exp (2 : ℝ) ∧
    Real.exp (2 : ℝ) ≤ (295563 / 40000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_1_bracket exp_1_bracket
    (by norm_num) (by norm_num)

lemma exp_4_bracket :
    (272989287 / 5000000 : ℝ) ≤ Real.exp (4 : ℝ) ∧
    Real.exp (4 : ℝ) ≤ (272992147 / 5000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_2_bracket exp_2_bracket
    (by norm_num) (by norm_num)

lemma exp_8_bracket :
    (14904630163 / 5000000 : ℝ) ≤ Real.exp (8 : ℝ) ∧
    Real.exp (8 : ℝ) ≤ (2980988493 / 1000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_4_bracket exp_4_bracket
    (by norm_num) (by norm_num)

lemma exp_3_8_bracket :
    (14549907 / 10000000 : ℝ) ≤ Real.exp (3 / 8 : ℝ) ∧
    Real.exp (3 / 8 : ℝ) ≤ (14549921 / 10000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_1_4_bracket exp_1_8_bracket
    (by norm_num) (by norm_num)

lemma exp_3_4_bracket :
    (21169979 / 10000000 : ℝ) ≤ Real.exp (3 / 4 : ℝ) ∧
    Real.exp (3 / 4 : ℝ) ≤ (1058501 / 500000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_1_2_bracket exp_1_4_bracket
    (by norm_num) (by norm_num)

lemma exp_3_2_bracket :
    (44816801 / 10000000 : ℝ) ≤ Real.exp (3 / 2 : ℝ) ∧
    Real.exp (3 / 2 : ℝ) ≤ (2801061 / 625000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_1_bracket exp_1_2_bracket
    (by norm_num) (by norm_num)

lemma exp_3_bracket :
    (100427281 / 5000000 : ℝ) ≤ Real.exp (3 : ℝ) ∧
    Real.exp (3 : ℝ) ≤ (10042807 / 500000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_2_bracket exp_1_bracket
    (by norm_num) (by norm_num)

lemma exp_9_2_bracket :
    (900165903 / 10000000 : ℝ) ≤ Real.exp (9 / 2 : ℝ) ∧
    Real.exp (9 / 2 : ℝ) ≤ (900176481 / 10000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_4_bracket exp_1_2_bracket
    (by norm_num) (by norm_num)

lemma exp_5_bracket :
    (296824331 / 2000000 : ℝ) ≤ Real.exp (5 : ℝ) ∧
    Real.exp (5 : ℝ) ≤ (1484141081 / 10000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_4_bracket exp_1_bracket
    (by norm_num) (by norm_num)

lemma exp_6_bracket :
    (2017127751 / 5000000 : ℝ) ≤ Real.exp (6 : ℝ) ∧
    Real.exp (6 : ℝ) ≤ (2017159449 / 5000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_4_bracket exp_2_bracket
    (by norm_num) (by norm_num)

lemma exp_7_bracket :
    (685389299 / 625000 : ℝ) ≤ Real.exp (7 : ℝ) ∧
    Real.exp (7 : ℝ) ≤ (2741607439 / 2500000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_6_bracket exp_1_bracket
    (by norm_num) (by norm_num)

lemma exp_15_2_bracket :
    (9040121457 / 5000000 : ℝ) ≤ Real.exp (15 / 2 : ℝ) ∧
    Real.exp (15 / 2 : ℝ) ≤ (18080597291 / 10000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_7_bracket exp_1_2_bracket
    (by norm_num) (by norm_num)

lemma exp_31_4_bracket :
    (23215483907 / 10000000 : ℝ) ≤ Real.exp (31 / 4 : ℝ) ∧
    Real.exp (31 / 4 : ℝ) ≤ (11607976701 / 5000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_15_2_bracket exp_1_4_bracket
    (by norm_num) (by norm_num)

lemma exp_63_8_bracket :
    (13153293061 / 5000000 : ℝ) ≤ Real.exp (63 / 8 : ℝ) ∧
    Real.exp (63 / 8 : ℝ) ≤ (3288390637 / 1250000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_31_4_bracket exp_1_8_bracket
    (by norm_num) (by norm_num)

lemma exp_127_16_bracket :
    (28003213609 / 10000000 : ℝ) ≤ Real.exp (127 / 16 : ℝ) ∧
    Real.exp (127 / 16 : ℝ) ≤ (3500473747 / 1250000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_63_8_bracket exp_1_16_bracket
    (by norm_num) (by norm_num)

lemma exp_9_bracket :
    (40514931251 / 5000000 : ℝ) ≤ Real.exp (9 : ℝ) ∧
    Real.exp (9 : ℝ) ≤ (20257943 / 2500 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_8_bracket exp_1_bracket
    (by norm_num) (by norm_num)

lemma exp_21_2_bracket :
    (9078748057 / 250000 : ℝ) ≤ Real.exp (21 / 2 : ℝ) ∧
    Real.exp (21 / 2 : ℝ) ≤ (363159898097 / 10000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_9_bracket exp_3_2_bracket
    (by norm_num) (by norm_num)

lemma exp_45_4_bracket :
    (768787622851 / 10000000 : ℝ) ≤ Real.exp (45 / 4 : ℝ) ∧
    Real.exp (45 / 4 : ℝ) ≤ (12012659853 / 156250 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_21_2_bracket exp_3_4_bracket
    (by norm_num) (by norm_num)

lemma exp_93_8_bracket :
    (1118578841523 / 10000000 : ℝ) ≤ Real.exp (93 / 8 : ℝ) ∧
    Real.exp (93 / 8 : ℝ) ≤ (1118612811911 / 10000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_45_4_bracket exp_3_8_bracket
    (by norm_num) (by norm_num)

lemma exp_12_bracket :
    (813760872239 / 5000000 : ℝ) ≤ Real.exp (12 : ℝ) ∧
    Real.exp (12 : ℝ) ≤ (1627572897773 / 10000000 : ℝ) :=
  exp_bracket_mul (by norm_num) (by norm_num) (by norm_num) exp_8_bracket exp_4_bracket
    (by norm_num) (by norm_num)

/-! ## Section 4: Unconditional Continuous `S³` Heat-Bath Defect Bounds at `z = 4`, `z = 3`, and `(z = 6, τ = 1 / 2)` -/

/-- Unconditional upper bound on the shifted numerator at `z = 4, τ = 0`. -/
lemma shiftedS3_z4_neg_le :
    ∫ x in (-1 : ℝ)..0, shiftedS3Weight 4 x ≤ (31881 / 2500 : ℝ) := by
  have h1 : ∫ x in (-1 : ℝ)..(-1 / 2 : ℝ), shiftedS3Weight 4 x ≤ (11991 / 10000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := -3 / 4) (s := 661 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (-1 + 1) = 0 by norm_num]; exact exp_0_bracket)
      (by rw [show (4 : ℝ) * (-1 / 2 + 1) = 2 by norm_num]; exact exp_2_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have h2 : ∫ x in (-1 / 2 : ℝ)..(-1 / 4 : ℝ), shiftedS3Weight 4 x ≤ (2969 / 1000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := -3 / 8) (s := 927 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (-1 / 2 + 1) = 2 by norm_num]; exact exp_2_bracket)
      (by rw [show (4 : ℝ) * (-1 / 4 + 1) = 3 by norm_num]; exact exp_3_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have h3 : ∫ x in (-1 / 4 : ℝ)..0, shiftedS3Weight 4 x ≤ (85843 / 10000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := -1 / 8) (s := 124 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (-1 / 4 + 1) = 3 by norm_num]; exact exp_3_bracket)
      (by rw [show (4 : ℝ) * (0 + 1) = 4 by norm_num]; exact exp_4_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 4 (-1) (-1 / 2)) (shiftedS3Weight_integrable 4 (-1 / 2) (-1 / 4))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 4 (-1) (-1 / 4)) (shiftedS3Weight_integrable 4 (-1 / 4) 0)
  linarith

/-- Unconditional lower bound on the shifted positive-half integral at `z = 4, τ = 0`. -/
lemma shiftedS3_z4_pos_ge :
    (1997811 / 5000 : ℝ) ≤ ∫ x in (0 : ℝ)..1, shiftedS3Weight 4 x := by
  have h1 : (115083 / 5000 : ℝ) ≤ ∫ x in (0 : ℝ)..(1 / 4 : ℝ), shiftedS3Weight 4 x :=
    chord_le_integral_shiftedS3Weight (ya := 1) (yb := 121 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (0 + 1) = 4 by norm_num]; exact exp_4_bracket)
      (by rw [show (4 : ℝ) * (1 / 4 + 1) = 5 by norm_num]; exact exp_5_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have h2 : (289641 / 5000 : ℝ) ≤ ∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ), shiftedS3Weight 4 x :=
    chord_le_integral_shiftedS3Weight (ya := 121 / 125) (yb := 433 / 500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (1 / 4 + 1) = 5 by norm_num]; exact exp_5_bracket)
      (by rw [show (4 : ℝ) * (1 / 2 + 1) = 6 by norm_num]; exact exp_6_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have h3 : (1293999 / 10000 : ℝ) ≤ ∫ x in (1 / 2 : ℝ)..(3 / 4 : ℝ), shiftedS3Weight 4 x :=
    chord_le_integral_shiftedS3Weight (ya := 433 / 500) (yb := 661 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (1 / 2 + 1) = 6 by norm_num]; exact exp_6_bracket)
      (by rw [show (4 : ℝ) * (3 / 4 + 1) = 7 by norm_num]; exact exp_7_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have h4 : (1005079 / 10000 : ℝ) ≤ ∫ x in (3 / 4 : ℝ)..(7 / 8 : ℝ), shiftedS3Weight 4 x :=
    chord_le_integral_shiftedS3Weight (ya := 661 / 1000) (yb := 121 / 250)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (3 / 4 + 1) = 7 by norm_num]; exact exp_7_bracket)
      (by rw [show (4 : ℝ) * (7 / 8 + 1) = 15 / 2 by norm_num]; exact exp_15_2_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have h5 : (52967 / 1000 : ℝ) ≤ ∫ x in (7 / 8 : ℝ)..(15 / 16 : ℝ), shiftedS3Weight 4 x :=
    chord_le_integral_shiftedS3Weight (ya := 121 / 250) (yb := 347 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (7 / 8 + 1) = 15 / 2 by norm_num]; exact exp_15_2_bracket)
      (by rw [show (4 : ℝ) * (15 / 16 + 1) = 31 / 4 by norm_num]; exact exp_31_4_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have h6 : (228969 / 10000 : ℝ) ≤ ∫ x in (15 / 16 : ℝ)..(31 / 32 : ℝ), shiftedS3Weight 4 x :=
    chord_le_integral_shiftedS3Weight (ya := 347 / 1000) (yb := 31 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (15 / 16 + 1) = 31 / 4 by norm_num]; exact exp_31_4_bracket)
      (by rw [show (4 : ℝ) * (31 / 32 + 1) = 63 / 8 by norm_num]; exact exp_63_8_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have h7 : (89573 / 10000 : ℝ) ≤ ∫ x in (31 / 32 : ℝ)..(63 / 64 : ℝ), shiftedS3Weight 4 x :=
    chord_le_integral_shiftedS3Weight (ya := 31 / 125) (yb := 22 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (31 / 32 + 1) = 63 / 8 by norm_num]; exact exp_63_8_bracket)
      (by rw [show (4 : ℝ) * (63 / 64 + 1) = 127 / 16 by norm_num]; exact exp_127_16_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have h8 : (9721 / 2500 : ℝ) ≤ ∫ x in (63 / 64 : ℝ)..1, shiftedS3Weight 4 x :=
    chord_le_integral_shiftedS3Weight (ya := 22 / 125) (yb := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (4 : ℝ) * (63 / 64 + 1) = 127 / 16 by norm_num]; exact exp_127_16_bracket)
      (by rw [show (4 : ℝ) * (1 + 1) = 8 by norm_num]; exact exp_8_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 4 0 (1 / 4)) (shiftedS3Weight_integrable 4 (1 / 4) (1 / 2))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 4 0 (1 / 2)) (shiftedS3Weight_integrable 4 (1 / 2) (3 / 4))
  have hs3 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 4 0 (3 / 4)) (shiftedS3Weight_integrable 4 (3 / 4) (7 / 8))
  have hs4 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 4 0 (7 / 8)) (shiftedS3Weight_integrable 4 (7 / 8) (15 / 16))
  have hs5 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 4 0 (15 / 16)) (shiftedS3Weight_integrable 4 (15 / 16) (31 / 32))
  have hs6 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 4 0 (31 / 32)) (shiftedS3Weight_integrable 4 (31 / 32) (63 / 64))
  have hs7 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 4 0 (63 / 64)) (shiftedS3Weight_integrable 4 (63 / 64) 1)
  linarith

/-- **Headline Theorem 1 (`s3HeatBathDefectProb_z4_bounds`):**
    Unconditional bare continuous `S³` heat-bath defect bound at `z = 4, τ = 0`:
    `0 ≤ s3HeatBathDefectProb 4 0 < 31 / 1000 < 1 / 32` (`3.125%`, strict `a_d = 3` cone!). -/
theorem s3HeatBathDefectProb_z4_bounds :
    0 ≤ s3HeatBathDefectProb 4 0 ∧
    s3HeatBathDefectProb 4 0 < 31 / 1000 ∧
    s3HeatBathDefectProb 4 0 < 1 / 32 ∧
    s3HeatBathDefectProb 4 0 ≤ 1 := by
  have hnn : 0 ≤ s3HeatBathDefectProb 4 0 := s3HeatBathDefectProb_nonneg 4 0 (by norm_num)
  have hle : s3HeatBathDefectProb 4 0 ≤
      (31881 / 2500 : ℝ) / ((31881 / 2500 : ℝ) + (1997811 / 5000 : ℝ)) :=
    s3HeatBathDefectProb_le_of_shifted_bounds (by norm_num)
      (by norm_num) (by norm_num) shiftedS3_z4_neg_le shiftedS3_z4_pos_ge
  have h31 : (31881 / 2500 : ℝ) / ((31881 / 2500 : ℝ) + (1997811 / 5000 : ℝ)) < 31 / 1000 := by
    norm_num
  exact ⟨hnn, lt_of_le_of_lt hle h31, by linarith, by linarith⟩

/-- Unconditional upper bound on the shifted numerator at `z = 3, τ = 0`. -/
lemma shiftedS3_z3_neg_le :
    ∫ x in (-1 : ℝ)..0, shiftedS3Weight 3 x ≤ (2983 / 500 : ℝ) := by
  have h1 : ∫ x in (-1 : ℝ)..(-1 / 2 : ℝ), shiftedS3Weight 3 x ≤ (2119 / 2500 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := -3 / 4) (s := 661 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (3 : ℝ) * (-1 + 1) = 0 by norm_num]; exact exp_0_bracket)
      (by rw [show (3 : ℝ) * (-1 / 2 + 1) = 3 / 2 by norm_num]; exact exp_3_2_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have h2 : ∫ x in (-1 / 2 : ℝ)..0, shiftedS3Weight 3 x ≤ (3199 / 625 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := -1 / 4) (s := 121 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (3 : ℝ) * (-1 / 2 + 1) = 3 / 2 by norm_num]; exact exp_3_2_bracket)
      (by rw [show (3 : ℝ) * (0 + 1) = 3 by norm_num]; exact exp_3_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 3 (-1) (-1 / 2)) (shiftedS3Weight_integrable 3 (-1 / 2) 0)
  linarith

/-- Unconditional lower bound on the shifted positive-half integral at `z = 3, τ = 0`. -/
lemma shiftedS3_z3_pos_ge :
    (139251 / 2500 : ℝ) ≤ ∫ x in (0 : ℝ)..1, shiftedS3Weight 3 x := by
  have h1 : (213719 / 10000 : ℝ) ≤ ∫ x in (0 : ℝ)..(1 / 2 : ℝ), shiftedS3Weight 3 x :=
    chord_le_integral_shiftedS3Weight (ya := 1) (yb := 433 / 500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (3 : ℝ) * (0 + 1) = 3 by norm_num]; exact exp_3_bracket)
      (by rw [show (3 : ℝ) * (1 / 2 + 1) = 9 / 2 by norm_num]; exact exp_9_2_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have h2 : (68657 / 2000 : ℝ) ≤ ∫ x in (1 / 2 : ℝ)..1, shiftedS3Weight 3 x :=
    chord_le_integral_shiftedS3Weight (ya := 433 / 500) (yb := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (3 : ℝ) * (1 / 2 + 1) = 9 / 2 by norm_num]; exact exp_9_2_bracket)
      (by rw [show (3 : ℝ) * (1 + 1) = 6 by norm_num]; exact exp_6_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 3 0 (1 / 2)) (shiftedS3Weight_integrable 3 (1 / 2) 1)
  linarith

/-- **Headline Theorem 2 (`s3HeatBathDefectProb_z3_bounds`):**
    Unconditional bare continuous `S³` heat-bath defect bound at `z = 3, τ = 0`:
    `0 ≤ s3HeatBathDefectProb 3 0 < 1 / 10 < 1 / 8` (`12.5%`, `a_d = 2` cone!). -/
theorem s3HeatBathDefectProb_z3_bounds :
    0 ≤ s3HeatBathDefectProb 3 0 ∧
    s3HeatBathDefectProb 3 0 < 1 / 10 ∧
    s3HeatBathDefectProb 3 0 < 1 / 8 ∧
    s3HeatBathDefectProb 3 0 ≤ 1 := by
  have hnn : 0 ≤ s3HeatBathDefectProb 3 0 := s3HeatBathDefectProb_nonneg 3 0 (by norm_num)
  have hle : s3HeatBathDefectProb 3 0 ≤
      (2983 / 500 : ℝ) / ((2983 / 500 : ℝ) + (139251 / 2500 : ℝ)) :=
    s3HeatBathDefectProb_le_of_shifted_bounds (by norm_num)
      (by norm_num) (by norm_num) shiftedS3_z3_neg_le shiftedS3_z3_pos_ge
  have h10 : (2983 / 500 : ℝ) / ((2983 / 500 : ℝ) + (139251 / 2500 : ℝ)) < 1 / 10 := by
    norm_num
  exact ⟨hnn, lt_of_le_of_lt hle h10, by linarith, by linarith⟩

/-- Unconditional upper bound on the shifted numerator at `z = 6, τ = 1 / 2`. -/
lemma shiftedS3_z6_half_neg_le :
    ∫ x in (-1 : ℝ)..(1 / 2 : ℝ), shiftedS3Weight 6 x ≤ (12574663 / 10000 : ℝ) := by
  have h1 : ∫ x in (-1 : ℝ)..(-1 / 2 : ℝ), shiftedS3Weight 6 x ≤ (1563 / 625 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := -3 / 4) (s := 661 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (-1 + 1) = 0 by norm_num]; exact exp_0_bracket)
      (by rw [show (6 : ℝ) * (-1 / 2 + 1) = 3 by norm_num]; exact exp_3_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have h2 : ∫ x in (-1 / 2 : ℝ)..0, shiftedS3Weight 6 x ≤ (318427 / 5000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := -1 / 4) (s := 121 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (-1 / 2 + 1) = 3 by norm_num]; exact exp_3_bracket)
      (by rw [show (6 : ℝ) * (0 + 1) = 6 by norm_num]; exact exp_6_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have h3 : ∫ x in (0 : ℝ)..(1 / 4 : ℝ), shiftedS3Weight 6 x ≤ (2314173 / 10000 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 1 / 8) (s := 124 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (0 + 1) = 6 by norm_num]; exact exp_6_bracket)
      (by rw [show (6 : ℝ) * (1 / 4 + 1) = 15 / 2 by norm_num]; exact exp_15_2_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have h4 : ∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ), shiftedS3Weight 6 x ≤ (2399657 / 2500 : ℝ) :=
    integral_shiftedS3Weight_le_tangent (m := 3 / 8) (s := 927 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (1 / 4 + 1) = 15 / 2 by norm_num]; exact exp_15_2_bracket)
      (by rw [show (6 : ℝ) * (1 / 2 + 1) = 9 by norm_num]; exact exp_9_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 6 (-1) (-1 / 2)) (shiftedS3Weight_integrable 6 (-1 / 2) 0)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 6 (-1) 0) (shiftedS3Weight_integrable 6 0 (1 / 4))
  have hs3 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 6 (-1) (1 / 4)) (shiftedS3Weight_integrable 6 (1 / 4) (1 / 2))
  linarith

/-- Unconditional lower bound on the shifted `[1 / 2, 1]` integral at `z = 6`. -/
lemma shiftedS3_z6_half_pos_ge :
    (13807791 / 1250 : ℝ) ≤ ∫ x in (1 / 2 : ℝ)..1, shiftedS3Weight 6 x := by
  have h1 : (6947491 / 2000 : ℝ) ≤ ∫ x in (1 / 2 : ℝ)..(3 / 4 : ℝ), shiftedS3Weight 6 x :=
    chord_le_integral_shiftedS3Weight (ya := 433 / 500) (yb := 661 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (1 / 2 + 1) = 9 by norm_num]; exact exp_9_bracket)
      (by rw [show (6 : ℝ) * (3 / 4 + 1) = 21 / 2 by norm_num]; exact exp_21_2_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have h2 : (37962109 / 10000 : ℝ) ≤ ∫ x in (3 / 4 : ℝ)..(7 / 8 : ℝ), shiftedS3Weight 6 x :=
    chord_le_integral_shiftedS3Weight (ya := 661 / 1000) (yb := 121 / 250)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (3 / 4 + 1) = 21 / 2 by norm_num]; exact exp_21_2_bracket)
      (by rw [show (6 : ℝ) * (7 / 8 + 1) = 45 / 4 by norm_num]; exact exp_45_4_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have h3 : (11985403 / 5000 : ℝ) ≤ ∫ x in (7 / 8 : ℝ)..(15 / 16 : ℝ), shiftedS3Weight 6 x :=
    chord_le_integral_shiftedS3Weight (ya := 121 / 250) (yb := 347 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (7 / 8 + 1) = 45 / 4 by norm_num]; exact exp_45_4_bracket)
      (by rw [show (6 : ℝ) * (15 / 16 + 1) = 93 / 8 by norm_num]; exact exp_93_8_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have h4 : (6895979 / 5000 : ℝ) ≤ ∫ x in (15 / 16 : ℝ)..1, shiftedS3Weight 6 x :=
    chord_le_integral_shiftedS3Weight (ya := 347 / 1000) (yb := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) * (15 / 16 + 1) = 93 / 8 by norm_num]; exact exp_93_8_bracket)
      (by rw [show (6 : ℝ) * (1 + 1) = 12 by norm_num]; exact exp_12_bracket)
      (fun ea eb h1 h2 h3 h4 => by linarith)
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 6 (1 / 2) (3 / 4)) (shiftedS3Weight_integrable 6 (3 / 4) (7 / 8))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 6 (1 / 2) (7 / 8)) (shiftedS3Weight_integrable 6 (7 / 8) (15 / 16))
  have hs3 := intervalIntegral.integral_add_adjacent_intervals
    (shiftedS3Weight_integrable 6 (1 / 2) (15 / 16)) (shiftedS3Weight_integrable 6 (15 / 16) 1)
  linarith

/-- **Headline Theorem 3 (`s3HeatBathDefectProb_z6_half_bounds`):**
    Unconditional bare continuous `S³` heat-bath defect bound at the tighter small-field cap
    `z = 6, τ = 1 / 2`: `0 ≤ s3HeatBathDefectProb 6 (1 / 2) < 11 / 100 < 1 / 8`. -/
theorem s3HeatBathDefectProb_z6_half_bounds :
    0 ≤ s3HeatBathDefectProb 6 (1 / 2) ∧
    s3HeatBathDefectProb 6 (1 / 2) < 11 / 100 ∧
    s3HeatBathDefectProb 6 (1 / 2) < 1 / 8 ∧
    s3HeatBathDefectProb 6 (1 / 2) ≤ 1 := by
  have hnn : 0 ≤ s3HeatBathDefectProb 6 (1 / 2) :=
    s3HeatBathDefectProb_nonneg 6 (1 / 2) (by norm_num)
  have hle : s3HeatBathDefectProb 6 (1 / 2) ≤
      (12574663 / 10000 : ℝ) / ((12574663 / 10000 : ℝ) + (13807791 / 1250 : ℝ)) :=
    s3HeatBathDefectProb_le_of_shifted_bounds (by norm_num)
      (by norm_num) (by norm_num) shiftedS3_z6_half_neg_le shiftedS3_z6_half_pos_ge
  have h11 :
      (12574663 / 10000 : ℝ) / ((12574663 / 10000 : ℝ) + (13807791 / 1250 : ℝ)) < 11 / 100 := by
    norm_num
  exact ⟨hnn, lt_of_le_of_lt hle h11, by linarith, by linarith⟩

/-! ## Section 5: Unconditional Hawkins–Simon Lyapunov Contraction & Explicit All-`k` Geometric Decay -/

/-- Unconditional Hawkins–Simon positive Lyapunov sub-eigenvectors at `z = 4, τ = 0`
    in BOTH the strict `a_d = 3` cone (`p < 1 / 32`) and the `a_d = 2` cone (`p < 1 / 8`). -/
theorem unconditional_s3_z4_hawkins_simon_lyapunov :
    let p := s3HeatBathDefectProb 4 0
    (∃ w0 w1 : ℝ, 0 < w0 ∧ 0 < w1 ∧
      (1 - p) * (4 / 5 : ℝ) * w0 + p * 3 * w1 < w0 ∧
      (1 - 1 / 4 : ℝ) * (4 / 5 : ℝ) * w0 + (1 / 4 : ℝ) * 3 * w1 < w1) ∧
    (∃ w0 w1 : ℝ, 0 < w0 ∧ 0 < w1 ∧
      (1 - p) * (4 / 5 : ℝ) * w0 + p * 2 * w1 < w0 ∧
      (1 - 1 / 4 : ℝ) * (4 / 5 : ℝ) * w0 + (1 / 4 : ℝ) * 2 * w1 < w1) := by
  intro p
  have hb := s3HeatBathDefectProb_z4_bounds
  have hceil := wall1_hawkins_simon_defect_ceilings (p01 := p) hb.1 hb.2.2.2
  exact ⟨hceil.1.mpr hb.2.2.1, hceil.2.mpr (by linarith [hb.2.2.1])⟩

/-- Explicit Lyapunov vector `(100, 241)` & all-`k` geometric decay (`ρ = 99933 / 100000 < 1`)
    on bare continuous `S³` at `z = 4, τ = 0` (`a_d = 3`). -/
theorem unconditional_s3_z4_explicit_lyapunov_geom_decay :
    ∀ k : ℕ,
      (iterTiltedR (4 / 5) 3 (s3HeatBathDefectProb 4 0) (1 / 4) k (100, 241)).1 ≤
        (99933 / 100000 : ℝ) ^ k * 100 ∧
      (iterTiltedR (4 / 5) 3 (s3HeatBathDefectProb 4 0) (1 / 4) k (100, 241)).2 ≤
        (99933 / 100000 : ℝ) ^ k * 241 := by
  have hb := s3HeatBathDefectProb_z4_bounds
  exact real_lyapunov_geom_decay
    (by norm_num) (by norm_num) hb.1 hb.2.2.2 (by norm_num) (by norm_num) (by norm_num)
    (by linarith [hb.2.1]) (by norm_num)

/-- Unconditional Hawkins–Simon positive Lyapunov sub-eigenvector at `z = 3, τ = 0` (`a_d = 2`). -/
theorem unconditional_s3_z3_hawkins_simon_lyapunov :
    let p := s3HeatBathDefectProb 3 0
    ∃ w0 w1 : ℝ, 0 < w0 ∧ 0 < w1 ∧
      (1 - p) * (4 / 5 : ℝ) * w0 + p * 2 * w1 < w0 ∧
      (1 - 1 / 4 : ℝ) * (4 / 5 : ℝ) * w0 + (1 / 4 : ℝ) * 2 * w1 < w1 := by
  intro p
  have hb := s3HeatBathDefectProb_z3_bounds
  exact (wall1_hawkins_simon_defect_ceilings (p01 := p) hb.1 hb.2.2.2).2.mpr hb.2.2.1

/-- Explicit Lyapunov vector `(10, 13)` & all-`k` geometric decay (`ρ = 49 / 50 < 1`)
    on bare continuous `S³` at `z = 3, τ = 0` (`a_d = 2`). -/
theorem unconditional_s3_z3_explicit_lyapunov_geom_decay :
    ∀ k : ℕ,
      (iterTiltedR (4 / 5) 2 (s3HeatBathDefectProb 3 0) (1 / 4) k (10, 13)).1 ≤
        (49 / 50 : ℝ) ^ k * 10 ∧
      (iterTiltedR (4 / 5) 2 (s3HeatBathDefectProb 3 0) (1 / 4) k (10, 13)).2 ≤
        (49 / 50 : ℝ) ^ k * 13 := by
  have hb := s3HeatBathDefectProb_z3_bounds
  exact real_lyapunov_geom_decay
    (by norm_num) (by norm_num) hb.1 hb.2.2.2 (by norm_num) (by norm_num) (by norm_num)
    (by linarith [hb.2.1]) (by norm_num)

/-- Unconditional Hawkins–Simon positive Lyapunov sub-eigenvector at `z = 6, τ = 1 / 2` (`a_d = 2`). -/
theorem unconditional_s3_z6_half_hawkins_simon_lyapunov :
    let p := s3HeatBathDefectProb 6 (1 / 2)
    ∃ w0 w1 : ℝ, 0 < w0 ∧ 0 < w1 ∧
      (1 - p) * (4 / 5 : ℝ) * w0 + p * 2 * w1 < w0 ∧
      (1 - 1 / 4 : ℝ) * (4 / 5 : ℝ) * w0 + (1 / 4 : ℝ) * 2 * w1 < w1 := by
  intro p
  have hb := s3HeatBathDefectProb_z6_half_bounds
  exact (wall1_hawkins_simon_defect_ceilings (p01 := p) hb.1 hb.2.2.2).2.mpr hb.2.2.1

/-- Explicit Lyapunov vector `(10, 13)` & all-`k` geometric decay (`ρ = 499 / 500 < 1`)
    on bare continuous `S³` at `z = 6, τ = 1 / 2` (`a_d = 2`). -/
theorem unconditional_s3_z6_half_explicit_lyapunov_geom_decay :
    ∀ k : ℕ,
      (iterTiltedR (4 / 5) 2 (s3HeatBathDefectProb 6 (1 / 2)) (1 / 4) k (10, 13)).1 ≤
        (499 / 500 : ℝ) ^ k * 10 ∧
      (iterTiltedR (4 / 5) 2 (s3HeatBathDefectProb 6 (1 / 2)) (1 / 4) k (10, 13)).2 ≤
        (499 / 500 : ℝ) ^ k * 13 := by
  have hb := s3HeatBathDefectProb_z6_half_bounds
  exact real_lyapunov_geom_decay
    (by norm_num) (by norm_num) hb.1 hb.2.2.2 (by norm_num) (by norm_num) (by norm_num)
    (by linarith [hb.2.1]) (by norm_num)

/-! ## Section 6: Unconditional Product-Replica `< 1 / 24` Screening Margins & Wall 2 Contract Snaps -/

/-- Unconditional product-replica screening margin at `z = 4, τ = 0`:
    `2 * (s3HeatBathDefectProb 4 0)^2 < 1 / 500 < 1 / 24 = bulkScreeningThreshold`. -/
theorem unconditional_s3_z4_product_defect_margin_lt_bulkThreshold :
    2 * (s3HeatBathDefectProb 4 0) ^ 2 < 1 / 500 ∧
    (1 / 500 : ℝ) < bulkScreeningThreshold := by
  have hb := s3HeatBathDefectProb_z4_bounds
  have hsq : (s3HeatBathDefectProb 4 0) ^ 2 ≤ (31 / 1000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hb.1 hb.2.1.le 2
  unfold bulkScreeningThreshold
  constructor
  · norm_num at hsq; linarith
  · norm_num

/-- Unconditional product-replica screening margin at `z = 3, τ = 0`:
    `2 * (s3HeatBathDefectProb 3 0)^2 < 1 / 50 < 1 / 24 = bulkScreeningThreshold`. -/
theorem unconditional_s3_z3_product_defect_margin_lt_bulkThreshold :
    2 * (s3HeatBathDefectProb 3 0) ^ 2 < 1 / 50 ∧
    (1 / 50 : ℝ) < bulkScreeningThreshold := by
  have hb := s3HeatBathDefectProb_z3_bounds
  have hsq : (s3HeatBathDefectProb 3 0) ^ 2 < (1 / 10 : ℝ) ^ 2 := by
    nlinarith [hb.1, hb.2.1]
  unfold bulkScreeningThreshold
  constructor
  · norm_num at hsq; linarith
  · norm_num

/-- Unconditional product-replica screening margin at `z = 6, τ = 1 / 2`:
    `2 * (s3HeatBathDefectProb 6 (1 / 2))^2 < 1 / 40 < 1 / 24 = bulkScreeningThreshold`. -/
theorem unconditional_s3_z6_half_product_defect_margin_lt_bulkThreshold :
    2 * (s3HeatBathDefectProb 6 (1 / 2)) ^ 2 < 1 / 40 ∧
    (1 / 40 : ℝ) < bulkScreeningThreshold := by
  have hb := s3HeatBathDefectProb_z6_half_bounds
  have hsq : (s3HeatBathDefectProb 6 (1 / 2)) ^ 2 ≤ (11 / 100 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hb.1 hb.2.1.le 2
  unfold bulkScreeningThreshold
  constructor
  · norm_num at hsq; linarith
  · norm_num

/-- Direct Wall 2 `BulkInteriorScreeningContract` snap from the unconditional `z = 4`
    continuous `S³` heat-bath product-defect bound (`3 / 80 + 1 / 500 = 79 / 2000 < 1 / 24`). -/
noncomputable def bulkInteriorScreeningContract_of_s3_z4_product_defect
    {d s N : ℕ} [NeZero s] [NeZero N] (β : ℝ)
    (v : Block d N × Fin d → SU2) (q r : Block d N) (hSep : ¬ InCollar q r)
    (ρ : Measure (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2))))
    (d_rep c_rep : (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2))) → ℝ≥0)
    (hd : Measurable d_rep) (hc : Measurable c_rep)
    (di : Integrable (fun w => (d_rep w : ℝ)) ρ)
    (ci : Integrable (fun w => (c_rep w : ℝ)) ρ)
    (hD_law : (twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r) =
      ρ.withDensity (fun w => (d_rep w : ℝ≥0∞)))
    (hC_law : Measure.map cross ((twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r)) =
      ρ.withDensity (fun w => (c_rep w : ℝ≥0∞)))
    {B : Set (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2)))}
    (hB : MeasurableSet B) (hInv : ∀ w, cross w ∈ B ↔ w ∈ B)
    {t : ℝ} (ht : 1 ≤ t)
    (hgood_cr : ∀ w ∉ B,
      (d_rep w : ℝ) ≤ t * (c_rep w : ℝ) ∧ (c_rep w : ℝ) ≤ t * (d_rep w : ℝ))
    (hB_le : (((twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r)) B).toReal ≤
      (s3HeatBathDefectProb 4 0) ^ 2)
    (ht_budget : 2 * ((t - 1) / (t + 1)) ≤ 3 / 80) :
    BulkInteriorScreeningContract d s N β v q r := by
  have hm := unconditional_s3_z4_product_defect_margin_lt_bulkThreshold.1
  have hlt : 2 * ((t - 1) / (t + 1)) +
      2 * (((twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r)) B).toReal <
      bulkScreeningThreshold := by
    unfold bulkScreeningThreshold
    linarith
  exact bulkInteriorScreeningContract_of_crossRatio_invariant β v q r hSep ρ d_rep c_rep
    hd hc di ci hD_law hC_law hB hInv ht hgood_cr hlt

/-- Direct Wall 2 `BulkInteriorScreeningContract` snap from the unconditional `z = 3`
    continuous `S³` heat-bath product-defect bound (`1 / 50 + 1 / 50 = 1 / 25 < 1 / 24`). -/
noncomputable def bulkInteriorScreeningContract_of_s3_z3_product_defect
    {d s N : ℕ} [NeZero s] [NeZero N] (β : ℝ)
    (v : Block d N × Fin d → SU2) (q r : Block d N) (hSep : ¬ InCollar q r)
    (ρ : Measure (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2))))
    (d_rep c_rep : (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2))) → ℝ≥0)
    (hd : Measurable d_rep) (hc : Measurable c_rep)
    (di : Integrable (fun w => (d_rep w : ℝ)) ρ)
    (ci : Integrable (fun w => (c_rep w : ℝ)) ρ)
    (hD_law : (twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r) =
      ρ.withDensity (fun w => (d_rep w : ℝ≥0∞)))
    (hC_law : Measure.map cross ((twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r)) =
      ρ.withDensity (fun w => (c_rep w : ℝ≥0∞)))
    {B : Set (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2)))}
    (hB : MeasurableSet B) (hInv : ∀ w, cross w ∈ B ↔ w ∈ B)
    {t : ℝ} (ht : 1 ≤ t)
    (hgood_cr : ∀ w ∉ B,
      (d_rep w : ℝ) ≤ t * (c_rep w : ℝ) ∧ (c_rep w : ℝ) ≤ t * (d_rep w : ℝ))
    (hB_le : (((twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r)) B).toReal ≤
      (s3HeatBathDefectProb 3 0) ^ 2)
    (ht_budget : 2 * ((t - 1) / (t + 1)) ≤ 1 / 50) :
    BulkInteriorScreeningContract d s N β v q r := by
  have hm := unconditional_s3_z3_product_defect_margin_lt_bulkThreshold.1
  have hlt : 2 * ((t - 1) / (t + 1)) +
      2 * (((twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r)) B).toReal <
      bulkScreeningThreshold := by
    unfold bulkScreeningThreshold
    linarith
  exact bulkInteriorScreeningContract_of_crossRatio_invariant β v q r hSep ρ d_rep c_rep
    hd hc di ci hD_law hC_law hB hInv ht hgood_cr hlt

/-- **Master Wave 7 Unconditional Theorem (`unconditional_s3_lowz_hawkins_simon_master`):**
    Packages the entire zero-moment-hypothesis low-`z` continuous `S³` heat-bath chain at
    `z = 4` (`< 1 / 32`, `a_d = 3`), `z = 3` (`< 1 / 8`, `a_d = 2`), and `(z = 6, τ = 1 / 2)`
    (`< 1 / 8`, `a_d = 2`), together with exact depth-6/7 Bessel CF enclosures, explicit
    all-`k` Lyapunov geometric decay, and `< 1 / 24` product-replica screening margins. -/
theorem unconditional_s3_lowz_hawkins_simon_master :
    ((585 / 889 : ℝ) < s3Moment 4 1 / s3Moment 4 0 ∧
      s3Moment 4 1 / s3Moment 4 0 < (1247 / 1895 : ℝ)) ∧
    ((39210 / 69041 : ℝ) < s3Moment 3 1 / s3Moment 3 0 ∧
      s3Moment 3 1 / s3Moment 3 0 < (651363 / 1146920 : ℝ)) ∧
    (s3HeatBathDefectProb 4 0 < 31 / 1000 ∧ s3HeatBathDefectProb 4 0 < 1 / 32) ∧
    (s3HeatBathDefectProb 3 0 < 1 / 10 ∧ s3HeatBathDefectProb 3 0 < 1 / 8) ∧
    (s3HeatBathDefectProb 6 (1 / 2) < 11 / 100 ∧ s3HeatBathDefectProb 6 (1 / 2) < 1 / 8) ∧
    (∀ k : ℕ,
      (iterTiltedR (4 / 5) 3 (s3HeatBathDefectProb 4 0) (1 / 4) k (100, 241)).1 ≤
        (99933 / 100000 : ℝ) ^ k * 100 ∧
      (iterTiltedR (4 / 5) 3 (s3HeatBathDefectProb 4 0) (1 / 4) k (100, 241)).2 ≤
        (99933 / 100000 : ℝ) ^ k * 241) ∧
    (∀ k : ℕ,
      (iterTiltedR (4 / 5) 2 (s3HeatBathDefectProb 3 0) (1 / 4) k (10, 13)).1 ≤
        (49 / 50 : ℝ) ^ k * 10 ∧
      (iterTiltedR (4 / 5) 2 (s3HeatBathDefectProb 3 0) (1 / 4) k (10, 13)).2 ≤
        (49 / 50 : ℝ) ^ k * 13) ∧
    (2 * (s3HeatBathDefectProb 4 0) ^ 2 < 1 / 500 ∧
      2 * (s3HeatBathDefectProb 3 0) ^ 2 < 1 / 50 ∧
      2 * (s3HeatBathDefectProb 6 (1 / 2)) ^ 2 < 1 / 40) :=
  ⟨s3Moment_ratio_z4_enclosure,
   s3Moment_ratio_z3_enclosure,
   ⟨s3HeatBathDefectProb_z4_bounds.2.1, s3HeatBathDefectProb_z4_bounds.2.2.1⟩,
   ⟨s3HeatBathDefectProb_z3_bounds.2.1, s3HeatBathDefectProb_z3_bounds.2.2.1⟩,
   ⟨s3HeatBathDefectProb_z6_half_bounds.2.1, s3HeatBathDefectProb_z6_half_bounds.2.2.1⟩,
   unconditional_s3_z4_explicit_lyapunov_geom_decay,
   unconditional_s3_z3_explicit_lyapunov_geom_decay,
   ⟨unconditional_s3_z4_product_defect_margin_lt_bulkThreshold.1,
    unconditional_s3_z3_product_defect_margin_lt_bulkThreshold.1,
    unconditional_s3_z6_half_product_defect_margin_lt_bulkThreshold.1⟩⟩

#print axioms MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge.s3Moment_ratio_z4_enclosure
#print axioms MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge.s3Moment_ratio_z3_enclosure
#print axioms MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge.s3HeatBathDefectProb_z4_bounds
#print axioms MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge.s3HeatBathDefectProb_z3_bounds
#print axioms MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge.s3HeatBathDefectProb_z6_half_bounds
#print axioms MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge.unconditional_s3_z4_explicit_lyapunov_geom_decay
#print axioms MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge.unconditional_s3_z3_explicit_lyapunov_geom_decay
#print axioms MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge.unconditional_s3_z6_half_explicit_lyapunov_geom_decay
#print axioms MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge.bulkInteriorScreeningContract_of_s3_z4_product_defect
#print axioms MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge.bulkInteriorScreeningContract_of_s3_z3_product_defect
#print axioms MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge.unconditional_s3_lowz_hawkins_simon_master

end MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge
