/-
  MathIR/YM/SU2WilsonAllCouplingPolynomialVarianceBridge.lean
  ----------------------------------------------------------
  Exact `S³` Schwinger–Dyson Riccati ODE, Algebraic Sub- and Supersolution Barriers,
  Quaternion-Conjugation Orthogonal Variance Decomposition on `SU(2)`,
  Unconditional 4D-Volume-Uniform All-Coupling Polynomial Variance Lower Bound
  `1 / (16 (1 + 3 |β|)²)` on the Physical 4D `SU(2)` Wilson Measure, and
  Continuum-Limit (`β → ∞`) Survival of the Renormalized Plaquette Energy
  Excited-Sector Spectral Weight in `OSHilbert` (`leanprover/lean4:v4.32.0`,
  targeted Mathlib imports only, zero `sorry`, zero warnings, standard axioms only).

  Constructive Yang–Mills Discovery (Categories C & D):
  1. **Part 1 — Exact `S³` Schwinger–Dyson Riccati ODE & Algebraic Barrier Bounds:**
     - Defines `s3Mean z := s3Moment z 1 / s3Moment z 0`,
       `s3Var0 z := s3Moment z 2 / s3Moment z 0 - (s3Mean z)²`,
       `s3Var1 z := (1 - s3Moment z 2 / s3Moment z 0) / 3`.
     - Proves `hasDerivAt_s3Moment`, `hasDerivAt_s3Mean`, the exact Riccati ODE
       `s3Var0_eq_riccati : s3Var0 z = 1 - (3 / z) * s3Mean z - (s3Mean z)²`,
       and `s3Var1_eq_mean_div : s3Var1 z = s3Mean z / z` for `z > 0`.
     - Proves a 1D Riccati comparison principle (`riccati_comparison_lt`,
       `riccati_comparison_sub`), the smooth subsolution barrier
       `uSub a z := z / (a + √(a² + z²))` (`a > 2`) yielding the exact directional
       variance ordering `s3Var0_le_s3Var1 : s3Var0 z ≤ s3Var1 z` for all `z ≥ 0`,
       and the rational supersolution barrier
       `uSup z := (6 z² + 6 z) / (6 z² + 15 z + 20)` yielding:
       * `s3Var0_ge_rational`: `(40 - 30 z + 51 z²) / (6 z² + 15 z + 20)² ≤ s3Var0 z`,
       * `s3Var0_ge_inv_sq`: `1 / (4 * (z + 2)²) ≤ s3Var0 z`,
       * `s3Var0_ge_inv_twelve_sq`: `1 / (12 * (1 + z)²) ≤ s3Var0 z`.
  2. **Part 2 — Exact Quaternion-Conjugation Orthogonal Variance Decomposition on `SU(2)`:**
     - Uses conjugation invariance of `su2HaarOnSU2` under `qi, qj, qk, qcyc ∈ SU(2)`
       to prove exact vanishing of all off-diagonal tilted moments and isotropy of
       the three imaginary directions (`a1², a2², a3²`).
     - Proves the exact tilted variance identity on `SU2` for arbitrary `q : SU2`, `z ≥ 0`, `c : ℝ`,
       yielding `s3Var0 z * Z(z) ≤ ∫ (halfTr(v * q) - c)² exp(z * halfTr v) dH(v)`,
       and extends by right-invariance to any staple vector `w : Fin 4 → ℝ` and any `β : ℝ`:
       `1 / (4 * (|β| * vec4Norm w + 2)²) * ∫ exp(β ⟨u, w⟩) dH ≤ ∫ (halfTr(u * s₀) - c)² exp(β ⟨u, w⟩) dH`.
  3. **Part 3 — Unconditional 4D-Volume-Uniform All-Coupling Polynomial Variance Lower Bound:**
     - Disintegrates both numerator and denominator at link `l0` via `piSplitAtLink`,
       keeping the exact single-link conditional partition function intact:
       * `wilsonPlaqCov_self_ge_poly_incident_card`:
         `1 / (4 * (|β| * |P_inc| + 2)²) ≤ wilsonPlaqCov lat β P p p`,
       * `wilsonPlaqCov_4d_volume_uniform_poly_lower_bound` (for 4D `|P_inc| ≤ 6`):
         `1 / (16 * (1 + 3 |β|)²) ≤ wilsonPlaqCov lat β P p p`,
       * `poly_lower_bound_gt_exp_lower_bound`: strictly beats `(1 / 4) exp(-12 |β|)`
         for all `1 ≤ |β|`.
  4. **Part 4 — Infinite-Volume & Continuum-Limit (`β → ∞`) Survival in `OSHilbert`:**
     - `infinite_vol_wilson_plaq_var_poly_all_beta`:
       `1 / (16 * (1 + 3 |β|)²) ≤ ω_β i_p2 - (ω_β i_p)²` at every `β : ℝ`.
     - `infinite_vol_renormalized_plaq_energy_os_norm_sq_uniform_all_beta`:
       In `OSHilbert`, the vacuum-orthogonal renormalized plaquette energy state
       `β • (Φ_p - ω_β i_p • Ω)` satisfies
       `β² / (16 * (1 + 3 |β|)²) ≤ ‖β • (Φ_p - ω_β i_p • Ω)‖²` for every `β : ℝ`,
       and `1 / 256 ≤ ‖β • (Φ_p - ω_β i_p • Ω)‖²` uniformly for every `1 ≤ |β|`
       (hence along ANY weak-coupling continuum trajectory `β(a_n) → ∞`).

  `what_it_does_not_establish`:
  - Establishes a uniform-in-volume and uniform-in-weak-coupling (`β → ∞`) lower bound
    on the renormalized plaquette energy variance (total excited-sector spectral weight)
    in `OSHilbert`; does not establish spatial exponential decay of connected correlations
    at large `β` or the 4D continuum Yang–Mills mass gap (`scope: "exploratory_research"`).
  - "Continuum-limit survival" names a bound that holds at each fixed `β` with `1 ≤ |β|`;
    no continuum limit (`a → 0`) is taken. `ω_β` is an assumed subsequential limit of
    finite-volume expectations (`hConv`), and the Gram positivity `hRP` and symmetry `hSymm`
    defining `OSHilbert (continuumOSForm ...)` are hypotheses on an abstract pairing `pair`.
    The `1 / 256` bound is `β² · Var ≥ β² / (16 (1 + 3|β|)²)`, i.e. the variance bound
    rescaled by `β²`.
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge
import MathIR.YM.SU2ProductHaarWilsonAreaLawBridge
import MathIR.YM.SU2WilsonConnectedCorrelatorDecayBridge
import MathIR.YM.SU2WilsonUniformVarianceAndSpectralWeightBridge
import MathIR.YM.WilsonThermodynamicLimitAndGapPersistenceBridge

set_option maxHeartbeats 600000

open scoped BigOperators ENNReal RealInnerProductSpace
open MeasureTheory Filter Topology Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.SU2WilsonConnectedCorrelatorDecay
open MathIR.YM.SU2WilsonUniformVarianceAndSpectralWeight
open MathIR.YM.WilsonThermodynamicLimitAndGapPersistence
open MathIR.YM.ContinuumSchwingerSubsequence
open MathIR.YM.OSHilbertCompletion
open MathIR.Bridge.S3SchwingerDysonIntegral

namespace MathIR.YM.SU2WilsonAllCouplingPolynomialVariance

-- ============================================================================
-- Part 1: Exact `S³` Schwinger–Dyson Riccati ODE & Algebraic Barrier Bounds
-- ============================================================================

section S3RiccatiAndBarriers

/-- Mean of `x` under the tilted `S³` measure `exp(z x) √(1 - x²) dx` on `[-1, 1]`. -/
noncomputable def s3Mean (z : ℝ) : ℝ :=
  s3Moment z 1 / s3Moment z 0

/-- Longitudinal variance `Var(x) = E[x²] - E[x]²` under the tilted `S³` measure. -/
noncomputable def s3Var0 (z : ℝ) : ℝ :=
  s3Moment z 2 / s3Moment z 0 - (s3Mean z) ^ 2

/-- Transverse directional variance `E[(1 - x²) / 3]` under the tilted `S³` measure. -/
noncomputable def s3Var1 (z : ℝ) : ℝ :=
  (1 - s3Moment z 2 / s3Moment z 0) / 3

/-- Differentiation under the integral sign for `s3Moment`:
    `d/dz s3Moment z k = s3Moment z (k + 1)` for all `z : ℝ` and `k : ℕ`. -/
theorem hasDerivAt_s3Moment (z : ℝ) (k : ℕ) :
    HasDerivAt (fun t => s3Moment t k) (s3Moment z (k + 1)) z := by
  let F : ℝ → ℝ → ℝ := fun t x => x ^ k * s3Weight t x
  let F' : ℝ → ℝ → ℝ := fun t x => x ^ (k + 1) * s3Weight t x
  let bound : ℝ → ℝ := fun _ => Real.exp (|z| + 1)
  have hmeas : ∀ᶠ t in 𝓝 z, AEStronglyMeasurable (F t) (volume.restrict (uIoc (-1 : ℝ) 1)) :=
    Filter.Eventually.of_forall fun t =>
      ((continuous_pow k).mul (s3Weight_continuous t)).aestronglyMeasurable
  have hint : IntervalIntegrable (F z) volume (-1) 1 :=
    s3Moment_integrable z k (-1) 1
  have hmeas' : AEStronglyMeasurable (F' z) (volume.restrict (uIoc (-1 : ℝ) 1)) :=
    ((continuous_pow (k + 1)).mul (s3Weight_continuous z)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume, x ∈ uIoc (-1 : ℝ) 1 → ∀ t ∈ Metric.ball z 1, ‖F' t x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x hx t ht => ?_
    have hx_abs : |x| ≤ 1 := by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      exact abs_le.mpr ⟨hx.1.le, hx.2⟩
    have hpow : |x ^ (k + 1)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg x) hx_abs
    have hsqrt : Real.sqrt (1 - x ^ 2) ≤ 1 := by
      have hle : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
      calc Real.sqrt (1 - x ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
        _ = 1 := Real.sqrt_one
    have ht_abs : |t| ≤ |z| + 1 := by
      have hdist : |t - z| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have htri : |t| ≤ |t - z| + |z| := by
        simpa [sub_add_cancel] using abs_add_le (t - z) z
      linarith
    have htx : t * x ≤ |z| + 1 := by
      calc t * x ≤ |t * x| := le_abs_self _
        _ = |t| * |x| := abs_mul t x
        _ ≤ (|z| + 1) * 1 := mul_le_mul ht_abs hx_abs (abs_nonneg x) (by positivity)
        _ = |z| + 1 := mul_one _
    have hexp : Real.exp (t * x) ≤ Real.exp (|z| + 1) := Real.exp_le_exp.mpr htx
    dsimp only [F', bound, s3Weight]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos (t * x)), abs_of_nonneg (Real.sqrt_nonneg _)]
    calc |x ^ (k + 1)| * (Real.exp (t * x) * Real.sqrt (1 - x ^ 2))
        ≤ 1 * (Real.exp (|z| + 1) * 1) := by
          apply mul_le_mul hpow
          · exact mul_le_mul hexp hsqrt (Real.sqrt_nonneg _) (Real.exp_pos _).le
          · exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
          · norm_num
      _ = Real.exp (|z| + 1) := by ring
  have hbound_int : IntervalIntegrable bound volume (-1) 1 :=
    intervalIntegrable_const
  have hderiv : ∀ᵐ x ∂volume, x ∈ uIoc (-1 : ℝ) 1 →
      ∀ t ∈ Metric.ball z 1, HasDerivAt (fun s => F s x) (F' t x) t := by
    refine Filter.Eventually.of_forall fun x _ t _ => ?_
    have hlin : HasDerivAt (fun s : ℝ => s * x) x t := by
      simpa using (hasDerivAt_id t).mul_const x
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (s * x)) (Real.exp (t * x) * x) t :=
      hlin.exp
    have hw : HasDerivAt (fun s : ℝ => s3Weight s x) (Real.exp (t * x) * x * Real.sqrt (1 - x ^ 2)) t :=
      hexp.mul_const (Real.sqrt (1 - x ^ 2))
    have hF : HasDerivAt (fun s : ℝ => F s x) (x ^ k * (Real.exp (t * x) * x * Real.sqrt (1 - x ^ 2))) t :=
      hw.const_mul (x ^ k)
    convert hF using 1
    dsimp only [F', s3Weight]
    rw [pow_succ]
    ring
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z zero_lt_one) hmeas hint hmeas' hbound hbound_int hderiv
  exact h.2

/-- Exact derivative of the `S³` mean: `(s3Mean)'(z) = s3Var0 z`. -/
theorem hasDerivAt_s3Mean (z : ℝ) : HasDerivAt s3Mean (s3Var0 z) z := by
  have h0 : s3Moment z 0 ≠ 0 := (s3Moment_zero_pos z).ne'
  have hdiv : HasDerivAt s3Mean
      ((s3Moment z 2 * s3Moment z 0 - s3Moment z 1 * s3Moment z 1) / (s3Moment z 0) ^ 2) z :=
    (hasDerivAt_s3Moment z 1).div (hasDerivAt_s3Moment z 0) h0
  refine hdiv.congr_deriv ?_
  unfold s3Var0 s3Mean
  field_simp [h0]

/-- Exact `S³` Schwinger–Dyson Riccati ODE for `z > 0`:
    `s3Var0 z = 1 - (3 / z) * s3Mean z - (s3Mean z)²`. -/
theorem s3Var0_eq_riccati {z : ℝ} (hz : 0 < z) :
    s3Var0 z = 1 - (3 / z) * s3Mean z - (s3Mean z) ^ 2 := by
  have hm0 : s3Moment z 0 ≠ 0 := (s3Moment_zero_pos z).ne'
  have hz' : z ≠ 0 := hz.ne'
  have hsd := s3Moment_sd_base z
  have hm2 : s3Moment z 2 / s3Moment z 0 = 1 - (3 / z) * s3Mean z := by
    unfold s3Mean
    field_simp [hm0, hz']
    linarith
  unfold s3Var0
  rw [hm2]

/-- Exact transverse variance identity for `z > 0`: `s3Var1 z = s3Mean z / z`. -/
theorem s3Var1_eq_mean_div {z : ℝ} (hz : 0 < z) :
    s3Var1 z = s3Mean z / z := by
  have hm0 : s3Moment z 0 ≠ 0 := (s3Moment_zero_pos z).ne'
  have hz' : z ≠ 0 := hz.ne'
  have hsd := s3Moment_sd_base z
  unfold s3Var1 s3Mean
  field_simp [hm0, hz']
  linarith

/-- Nonnegativity of the `S³` longitudinal variance `s3Var0 z ≥ 0` for all `z : ℝ`. -/
theorem s3Var0_nonneg (z : ℝ) : 0 ≤ s3Var0 z := by
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  set μ := s3Mean z
  have hint_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, (x - μ) ^ 2 * s3Weight z x :=
    intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun x _ =>
      mul_nonneg (sq_nonneg _) (s3Weight_nonneg z x)
  have hexp :
      ∫ x in (-1 : ℝ)..1, (x - μ) ^ 2 * s3Weight z x =
        s3Moment z 2 - 2 * μ * s3Moment z 1 + μ ^ 2 * s3Moment z 0 := by
    have h0 := (s3Moment_integrable z 0 (-1) 1).const_mul (μ ^ 2)
    have h1 := (s3Moment_integrable z 1 (-1) 1).const_mul (2 * μ)
    have h2 := s3Moment_integrable z 2 (-1) 1
    have hpt :
        (fun x : ℝ => (x - μ) ^ 2 * s3Weight z x) =
          fun x => (x ^ 2 * s3Weight z x - (2 * μ) * (x ^ 1 * s3Weight z x)) +
            μ ^ 2 * (x ^ 0 * s3Weight z x) := by
      funext x; ring
    rw [hpt,
      intervalIntegral.integral_add (h2.sub h1) h0,
      intervalIntegral.integral_sub h2 h1,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  rw [hexp] at hint_nn
  have hprod : s3Moment z 2 - 2 * μ * s3Moment z 1 + μ ^ 2 * s3Moment z 0 =
      s3Moment z 0 * s3Var0 z := by
    unfold s3Var0
    dsimp only [μ, s3Mean]
    field_simp [hm0.ne']
    ring
  rw [hprod] at hint_nn
  exact nonneg_of_mul_nonneg_right hint_nn hm0

theorem s3Mean_zero : s3Mean 0 = 0 := by
  unfold s3Mean
  rw [s3Moment_zero_odd_eq_zero 0, zero_div]

theorem s3Var0_zero : s3Var0 0 = 1 / 4 := by
  have hm0 : s3Moment 0 0 ≠ 0 := (s3Moment_zero_pos 0).ne'
  have hm2 : s3Moment 0 2 = (1 / 4 : ℝ) * s3Moment 0 0 := by
    have h := s3Moment_zero_even_rec 0
    norm_num at h
    linarith
  unfold s3Var0
  rw [s3Mean_zero, hm2]
  field_simp [hm0]
  ring

theorem s3Var1_zero : s3Var1 0 = 1 / 4 := by
  have hm0 : s3Moment 0 0 ≠ 0 := (s3Moment_zero_pos 0).ne'
  have hm2 : s3Moment 0 2 = (1 / 4 : ℝ) * s3Moment 0 0 := by
    have h := s3Moment_zero_even_rec 0
    norm_num at h
    linarith
  unfold s3Var1
  rw [hm2]
  field_simp [hm0]
  ring

/-- Monotonicity and nonnegativity of `s3Mean z` for `z ≥ 0`. -/
theorem s3Mean_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ s3Mean z := by
  have hmono : Monotone s3Mean := by
    refine monotone_of_deriv_nonneg (fun t => (hasDerivAt_s3Mean t).differentiableAt) ?_
    intro t
    rw [(hasDerivAt_s3Mean t).deriv]
    exact s3Var0_nonneg t
  simpa [s3Mean_zero] using hmono hz

/-- Helper: if `h 0 = 0`, `HasDerivAt h d0 0` with `0 < d0`, then `h > 0` on `(0, δ)` for some `δ > 0`. -/
private lemma pos_near_zero_of_hasDerivAt_pos {h : ℝ → ℝ} {d0 : ℝ}
    (h0 : h 0 = 0) (hd : HasDerivAt h d0 0) (hd_pos : 0 < d0) :
    ∃ δ > 0, ∀ z, 0 < z → z < δ → 0 < h z := by
  have htend := hasDerivAt_iff_tendsto_slope.mp hd
  have hmem : Ioi (0 : ℝ) ∈ 𝓝 d0 := Ioi_mem_nhds hd_pos
  have hev := htend.eventually hmem
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun z hz0 hzδ => ?_⟩
  have hz_ball : z ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz0]
    exact hzδ
  have hslope : 0 < slope h 0 z := hball hz_ball (Set.mem_compl_singleton_iff.mpr hz0.ne')
  rw [slope_def_field, h0, sub_zero, sub_zero] at hslope
  exact (div_pos_iff_of_pos_right hz0).mp hslope

/-- Helper: if `h z₀ = 0` and `HasDerivAt h d z₀` with `0 < d`, then `h z < 0` for `z < z₀` near `z₀`. -/
private lemma neg_left_of_hasDerivAt_pos {h : ℝ → ℝ} {z₀ d : ℝ}
    (hz₀ : h z₀ = 0) (hd : HasDerivAt h d z₀) (hd_pos : 0 < d) :
    ∃ ε > 0, ∀ z, z₀ - ε < z → z < z₀ → h z < 0 := by
  have htend := hasDerivAt_iff_tendsto_slope.mp hd
  have hmem : Ioi (0 : ℝ) ∈ 𝓝 d := Ioi_mem_nhds hd_pos
  have hev := htend.eventually hmem
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, fun z hz1 hz2 => ?_⟩
  have hz_ball : z ∈ Metric.ball z₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hz2)]
    linarith
  have hslope : 0 < slope h z₀ z := hball hz_ball (Set.mem_compl_singleton_iff.mpr hz2.ne)
  rw [slope_def_field, hz₀, sub_zero] at hslope
  have hneg : z - z₀ < 0 := sub_neg.mpr hz2
  nlinarith [div_mul_cancel₀ (h z) hneg.ne]

/-- **1D Riccati Supersolution Comparison Principle:**
    If `f` solves `f' = 1 - (3/z) f - f²` on `(0, ∞)` and `g` is a strict supersolution
    with `f 0 = g 0` and `f'(0) < g'(0)`, then `f z < g z` for all `z > 0`. -/
theorem riccati_comparison_lt {f g dg : ℝ → ℝ} {df0 dg0 : ℝ}
    (hfg0 : f 0 = g 0)
    (hf0 : HasDerivAt f df0 0) (hg0 : HasDerivAt g dg0 0) (hd0 : df0 < dg0)
    (hf : ∀ z > 0, HasDerivAt f (1 - (3 / z) * f z - (f z) ^ 2) z)
    (hg : ∀ z > 0, HasDerivAt g (dg z) z)
    (hdom : ∀ z > 0, 1 - (3 / z) * g z - (g z) ^ 2 < dg z) :
    ∀ z > 0, f z < g z := by
  let h : ℝ → ℝ := fun z => g z - f z
  have hh0 : h 0 = 0 := by simp [h, hfg0]
  have hhd0 : HasDerivAt h (dg0 - df0) 0 := hg0.sub hf0
  obtain ⟨δ, hδ, hpos_near⟩ := pos_near_zero_of_hasDerivAt_pos hh0 hhd0 (sub_pos.mpr hd0)
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨z₁, hz₁_pos, hz₁_le⟩
  let S : Set ℝ := {z : ℝ | 0 < z ∧ h z ≤ 0}
  have hS_ne : S.Nonempty := ⟨z₁, hz₁_pos, sub_nonpos.mpr hz₁_le⟩
  have hS_bdd : BddBelow S := ⟨0, fun z hz => hz.1.le⟩
  let z₀ := sInf S
  have hz₀_ge_δ : δ ≤ z₀ := by
    refine le_csInf hS_ne fun z hz => ?_
    by_contra hlt
    push Not at hlt
    exact (hpos_near z hz.1 hlt).not_ge hz.2
  have hz₀_pos : 0 < z₀ := lt_of_lt_of_le hδ hz₀_ge_δ
  have hpos_before : ∀ z, 0 < z → z < z₀ → 0 < h z := by
    intro z hz_pos hz_lt
    by_contra hle
    push Not at hle
    exact hz_lt.not_ge (csInf_le hS_bdd ⟨hz_pos, hle⟩)
  have hh_deriv_z₀ : HasDerivAt h (dg z₀ - (1 - (3 / z₀) * f z₀ - (f z₀) ^ 2)) z₀ :=
    (hg z₀ hz₀_pos).sub (hf z₀ hz₀_pos)
  have hh_cont_z₀ : ContinuousAt h z₀ := hh_deriv_z₀.continuousAt
  have hh_z₀_le : h z₀ ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have hev : ∀ᶠ z in 𝓝 z₀, 0 < h z := hh_cont_z₀.eventually (Ioi_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨ε, hε, hball⟩
    obtain ⟨w, hwS, hw_lt⟩ := Real.lt_sInf_add_pos hS_ne hε
    have hw_ge : z₀ ≤ w := csInf_le hS_bdd hwS
    have hw_ball : w ∈ Metric.ball z₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hw_ge)]
      linarith
    exact (hball hw_ball).not_ge hwS.2
  have hh_z₀_ge : 0 ≤ h z₀ := by
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ z in 𝓝 z₀, h z < 0 := hh_cont_z₀.eventually (Iio_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨ε, hε, hball⟩
    let w := z₀ - min (z₀ / 2) (ε / 2)
    have hw_pos : 0 < w := by
      dsimp only [w]
      have : min (z₀ / 2) (ε / 2) ≤ z₀ / 2 := min_le_left _ _
      linarith
    have hw_lt : w < z₀ := by
      dsimp only [w]
      have : 0 < min (z₀ / 2) (ε / 2) := lt_min (half_pos hz₀_pos) (half_pos hε)
      linarith
    have hw_ball : w ∈ Metric.ball z₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hw_lt)]
      have : min (z₀ / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
      dsimp only [w]
      linarith
    exact (hpos_before w hw_pos hw_lt).not_gt (hball hw_ball)
  have hh_z₀_eq : h z₀ = 0 := le_antisymm hh_z₀_le hh_z₀_ge
  have hfg_z₀ : f z₀ = g z₀ := by linarith [show g z₀ - f z₀ = 0 from hh_z₀_eq]
  have hd_z₀_pos : 0 < dg z₀ - (1 - (3 / z₀) * f z₀ - (f z₀) ^ 2) := by
    rw [hfg_z₀]
    exact sub_pos.mpr (hdom z₀ hz₀_pos)
  obtain ⟨ε, hε, hneg_left⟩ := neg_left_of_hasDerivAt_pos hh_z₀_eq hh_deriv_z₀ hd_z₀_pos
  let w := z₀ - min (z₀ / 2) (ε / 2)
  have hw_pos : 0 < w := by
    dsimp only [w]; linarith [min_le_left (z₀ / 2) (ε / 2)]
  have hw_lt : w < z₀ := by
    dsimp only [w]; linarith [lt_min (half_pos hz₀_pos) (half_pos hε)]
  have hw_gt : z₀ - ε < w := by
    dsimp only [w]; linarith [min_le_right (z₀ / 2) (ε / 2)]
  exact (hpos_before w hw_pos hw_lt).not_gt (hneg_left w hw_gt hw_lt)

/-- **1D Riccati Subsolution Comparison Principle:**
    If `f` solves `f' = 1 - (3/z) f - f²` on `(0, ∞)` and `g` is a strict subsolution
    with `f 0 = g 0` and `g'(0) < f'(0)`, then `g z < f z` for all `z > 0`. -/
theorem riccati_comparison_sub {f g dg : ℝ → ℝ} {df0 dg0 : ℝ}
    (hfg0 : f 0 = g 0)
    (hf0 : HasDerivAt f df0 0) (hg0 : HasDerivAt g dg0 0) (hd0 : dg0 < df0)
    (hf : ∀ z > 0, HasDerivAt f (1 - (3 / z) * f z - (f z) ^ 2) z)
    (hg : ∀ z > 0, HasDerivAt g (dg z) z)
    (hsub : ∀ z > 0, dg z < 1 - (3 / z) * g z - (g z) ^ 2) :
    ∀ z > 0, g z < f z := by
  let h : ℝ → ℝ := fun z => f z - g z
  have hh0 : h 0 = 0 := by simp [h, hfg0]
  have hhd0 : HasDerivAt h (df0 - dg0) 0 := hf0.sub hg0
  obtain ⟨δ, hδ, hpos_near⟩ := pos_near_zero_of_hasDerivAt_pos hh0 hhd0 (sub_pos.mpr hd0)
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨z₁, hz₁_pos, hz₁_le⟩
  let S : Set ℝ := {z : ℝ | 0 < z ∧ h z ≤ 0}
  have hS_ne : S.Nonempty := ⟨z₁, hz₁_pos, sub_nonpos.mpr hz₁_le⟩
  have hS_bdd : BddBelow S := ⟨0, fun z hz => hz.1.le⟩
  let z₀ := sInf S
  have hz₀_ge_δ : δ ≤ z₀ := by
    refine le_csInf hS_ne fun z hz => ?_
    by_contra hlt
    push Not at hlt
    exact (hpos_near z hz.1 hlt).not_ge hz.2
  have hz₀_pos : 0 < z₀ := lt_of_lt_of_le hδ hz₀_ge_δ
  have hpos_before : ∀ z, 0 < z → z < z₀ → 0 < h z := by
    intro z hz_pos hz_lt
    by_contra hle
    push Not at hle
    exact hz_lt.not_ge (csInf_le hS_bdd ⟨hz_pos, hle⟩)
  have hh_deriv_z₀ : HasDerivAt h ((1 - (3 / z₀) * f z₀ - (f z₀) ^ 2) - dg z₀) z₀ :=
    (hf z₀ hz₀_pos).sub (hg z₀ hz₀_pos)
  have hh_cont_z₀ : ContinuousAt h z₀ := hh_deriv_z₀.continuousAt
  have hh_z₀_le : h z₀ ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have hev : ∀ᶠ z in 𝓝 z₀, 0 < h z := hh_cont_z₀.eventually (Ioi_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨ε, hε, hball⟩
    obtain ⟨w, hwS, hw_lt⟩ := Real.lt_sInf_add_pos hS_ne hε
    have hw_ge : z₀ ≤ w := csInf_le hS_bdd hwS
    have hw_ball : w ∈ Metric.ball z₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hw_ge)]
      linarith
    exact (hball hw_ball).not_ge hwS.2
  have hh_z₀_ge : 0 ≤ h z₀ := by
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ z in 𝓝 z₀, h z < 0 := hh_cont_z₀.eventually (Iio_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨ε, hε, hball⟩
    let w := z₀ - min (z₀ / 2) (ε / 2)
    have hw_pos : 0 < w := by
      dsimp only [w]; linarith [min_le_left (z₀ / 2) (ε / 2)]
    have hw_lt : w < z₀ := by
      dsimp only [w]; linarith [lt_min (half_pos hz₀_pos) (half_pos hε)]
    have hw_ball : w ∈ Metric.ball z₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hw_lt)]
      dsimp only [w]; linarith [min_le_right (z₀ / 2) (ε / 2)]
    exact (hpos_before w hw_pos hw_lt).not_gt (hball hw_ball)
  have hh_z₀_eq : h z₀ = 0 := le_antisymm hh_z₀_le hh_z₀_ge
  have hfg_z₀ : f z₀ = g z₀ := by linarith [show f z₀ - g z₀ = 0 from hh_z₀_eq]
  have hd_z₀_pos : 0 < (1 - (3 / z₀) * f z₀ - (f z₀) ^ 2) - dg z₀ := by
    rw [hfg_z₀]
    exact sub_pos.mpr (hsub z₀ hz₀_pos)
  obtain ⟨ε, hε, hneg_left⟩ := neg_left_of_hasDerivAt_pos hh_z₀_eq hh_deriv_z₀ hd_z₀_pos
  let w := z₀ - min (z₀ / 2) (ε / 2)
  have hw_pos : 0 < w := by
    dsimp only [w]; linarith [min_le_left (z₀ / 2) (ε / 2)]
  have hw_lt : w < z₀ := by
    dsimp only [w]; linarith [lt_min (half_pos hz₀_pos) (half_pos hε)]
  have hw_gt : z₀ - ε < w := by
    dsimp only [w]; linarith [min_le_right (z₀ / 2) (ε / 2)]
  exact (hpos_before w hw_pos hw_lt).not_gt (hneg_left w hw_gt hw_lt)

/-- Smooth subsolution barrier `uSub a z = z / (a + √(a² + z²))` (no singularity at `z = 0`). -/
noncomputable def uSub (a z : ℝ) : ℝ :=
  z / (a + Real.sqrt (a ^ 2 + z ^ 2))

private lemma hasDerivAt_uSub {a : ℝ} (ha : 0 < a) (z : ℝ) :
    HasDerivAt (uSub a) (a / (Real.sqrt (a ^ 2 + z ^ 2) * (a + Real.sqrt (a ^ 2 + z ^ 2)))) z := by
  have hrad_pos : 0 < a ^ 2 + z ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (a ^ 2 + z ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hden_pos : 0 < a + Real.sqrt (a ^ 2 + z ^ 2) := by positivity
  have h1 : HasDerivAt (fun t : ℝ => a ^ 2 + t ^ 2) (2 * z) z := by
    have hadd := (hasDerivAt_const z (a ^ 2)).add (hasDerivAt_pow 2 z)
    refine hadd.congr_deriv ?_
    norm_num
  have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (a ^ 2 + t ^ 2))
      ((2 * z) / (2 * Real.sqrt (a ^ 2 + z ^ 2))) z :=
    h1.sqrt hrad_pos.ne'
  have hden : HasDerivAt (fun t : ℝ => a + Real.sqrt (a ^ 2 + t ^ 2))
      ((2 * z) / (2 * Real.sqrt (a ^ 2 + z ^ 2))) z := by
    refine ((hasDerivAt_const z a).add h2).congr_deriv ?_
    ring
  have hq : HasDerivAt (uSub a)
      ((1 * (a + Real.sqrt (a ^ 2 + z ^ 2)) - z * ((2 * z) / (2 * Real.sqrt (a ^ 2 + z ^ 2)))) /
        (a + Real.sqrt (a ^ 2 + z ^ 2)) ^ 2) z :=
    (hasDerivAt_id z).div hden hden_pos.ne'
  refine hq.congr_deriv ?_
  have hsq : Real.sqrt (a ^ 2 + z ^ 2) ^ 2 = a ^ 2 + z ^ 2 := Real.sq_sqrt hrad_pos.le
  field_simp [hs_pos.ne', hden_pos.ne']
  nlinarith [hsq]

/-- Exact sharp lower bound `z / (2 + √(4 + z²)) ≤ s3Mean z` for all `z ≥ 0`. -/
theorem uSub_two_le_s3Mean {z : ℝ} (hz : 0 ≤ z) :
    uSub 2 z ≤ s3Mean z := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · simp [uSub, s3Mean_zero]
  have hlt : ∀ a : ℝ, 2 < a → uSub a z < s3Mean z := fun a ha => by
    have ha_pos : 0 < a := by linarith
    refine riccati_comparison_sub (f := s3Mean) (g := uSub a)
      (dg := fun t => a / (Real.sqrt (a ^ 2 + t ^ 2) * (a + Real.sqrt (a ^ 2 + t ^ 2))))
      (df0 := 1 / 4) (dg0 := 1 / (2 * a)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ z hz_pos
    · simp [uSub, s3Mean_zero]
    · simpa [s3Var0_zero] using hasDerivAt_s3Mean 0
    · have h0 := hasDerivAt_uSub ha_pos 0
      convert h0 using 1
      have hsq : Real.sqrt (a ^ 2 + 0 ^ 2) = a := by
        simpa using Real.sqrt_sq ha_pos.le
      rw [hsq]
      field_simp [ha_pos.ne']
      ring
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · intro t ht
      rw [← s3Var0_eq_riccati ht]
      exact hasDerivAt_s3Mean t
    · intro t _
      exact hasDerivAt_uSub ha_pos t
    · intro t ht
      set s := Real.sqrt (a ^ 2 + t ^ 2)
      have hrad_pos : 0 < a ^ 2 + t ^ 2 := by positivity
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
      have hs_gt_a : a < s := by
        have hsq : a ^ 2 < a ^ 2 + t ^ 2 := by nlinarith
        calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha_pos.le).symm
          _ < Real.sqrt (a ^ 2 + t ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg a) hsq
      have hden_pos : 0 < a + s := by positivity
      have hs2 : s ^ 2 = a ^ 2 + t ^ 2 := Real.sq_sqrt hrad_pos.le
      have hdiff :
          (1 - (3 / t) * uSub a t - (uSub a t) ^ 2) - a / (s * (a + s)) =
            ((2 * a - 3) * s - a) / (s * (a + s)) := by
        unfold uSub
        change (1 - (3 / t) * (t / (a + s)) - (t / (a + s)) ^ 2) - a / (s * (a + s)) = _
        field_simp [ht.ne', hs_pos.ne', hden_pos.ne']
        nlinarith [hs2]
      have hnum_pos : 0 < (2 * a - 3) * s - a := by nlinarith
      have hpos : 0 < ((2 * a - 3) * s - a) / (s * (a + s)) :=
        div_pos hnum_pos (mul_pos hs_pos hden_pos)
      linarith
  have htend : Tendsto (fun n : ℕ => uSub (2 + 1 / ((n : ℝ) + 1)) z) atTop (nhds (uSub 2 z)) := by
    have ha_tend : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (nhds (2 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hcont : ContinuousAt (fun a : ℝ => uSub a z) 2 := by
      unfold uSub
      refine ContinuousAt.div continuousAt_const ?_ ?_
      · exact continuousAt_id.add
          (Real.continuous_sqrt.continuousAt.comp
            ((continuous_pow 2).continuousAt.add continuousAt_const))
      · exact (by positivity : (0 : ℝ) < 2 + Real.sqrt (2 ^ 2 + z ^ 2)).ne'
    exact hcont.tendsto.comp ha_tend
  exact le_of_tendsto htend (Filter.Eventually.of_forall fun n =>
    (hlt (2 + 1 / ((n : ℝ) + 1)) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])).le)

/-- **Exact Directional Variance Ordering (`s3Var0_le_s3Var1`):**
    For every `z ≥ 0`, the longitudinal variance is at most the transverse variance:
    `s3Var0 z ≤ s3Var1 z`. -/
theorem s3Var0_le_s3Var1 (z : ℝ) (hz : 0 ≤ z) : s3Var0 z ≤ s3Var1 z := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · rw [s3Var0_zero, s3Var1_zero]
  rw [s3Var0_eq_riccati hz_pos, s3Var1_eq_mean_div hz_pos]
  set u := s3Mean z
  set u0 := uSub 2 z
  have hu0_nn : 0 ≤ u0 := by unfold u0 uSub; positivity
  have hu0_le : u0 ≤ u := uSub_two_le_s3Mean hz_pos.le
  have hroot : u0 ^ 2 + (4 / z) * u0 - 1 = 0 := by
    unfold u0 uSub
    set s := Real.sqrt ((2 : ℝ) ^ 2 + z ^ 2)
    have hrad : (0 : ℝ) < 2 ^ 2 + z ^ 2 := by positivity
    have hs2 : s ^ 2 = 2 ^ 2 + z ^ 2 := Real.sq_sqrt hrad.le
    have hden : (2 : ℝ) + s ≠ 0 := by positivity
    field_simp [hz_pos.ne', hden]
    nlinarith [hs2]
  have hquad : 0 ≤ u ^ 2 + (4 / z) * u - 1 := by
    have h1 : u0 ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith) hu0_le
    have h2 : (4 / z) * u0 ≤ (4 / z) * u :=
      mul_le_mul_of_nonneg_left hu0_le (by positivity)
    linarith
  have hsplit : (4 / z) * u = (3 / z) * u + u / z := by ring
  linarith

/-- Rational supersolution barrier `uSup z = (6 z² + 6 z) / (6 z² + 15 z + 20)`. -/
noncomputable def uSup (z : ℝ) : ℝ :=
  (6 * z ^ 2 + 6 * z) / (6 * z ^ 2 + 15 * z + 20)

private lemma uSup_den_pos {z : ℝ} (hz : 0 ≤ z) : 0 < 6 * z ^ 2 + 15 * z + 20 := by
  nlinarith

private lemma hasDerivAt_uSup {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt uSup ((54 * z ^ 2 + 240 * z + 120) / (6 * z ^ 2 + 15 * z + 20) ^ 2) z := by
  have hden : 6 * z ^ 2 + 15 * z + 20 ≠ 0 := (uSup_den_pos hz).ne'
  have hnum : HasDerivAt (fun t : ℝ => 6 * t ^ 2 + 6 * t) (12 * z + 6) z := by
    have h1 := (hasDerivAt_pow 2 z).const_mul (6 : ℝ)
    have h2 := (hasDerivAt_id z).const_mul (6 : ℝ)
    refine (h1.add h2).congr_deriv ?_
    norm_num; ring
  have hden_d : HasDerivAt (fun t : ℝ => 6 * t ^ 2 + 15 * t + 20) (12 * z + 15) z := by
    have h1 := (hasDerivAt_pow 2 z).const_mul (6 : ℝ)
    have h2 := (hasDerivAt_id z).const_mul (15 : ℝ)
    refine ((h1.add h2).add (hasDerivAt_const z (20 : ℝ))).congr_deriv ?_
    norm_num; ring
  have hq : HasDerivAt uSup
      (((12 * z + 6) * (6 * z ^ 2 + 15 * z + 20) - (6 * z ^ 2 + 6 * z) * (12 * z + 15)) /
        (6 * z ^ 2 + 15 * z + 20) ^ 2) z :=
    hnum.div hden_d hden
  refine hq.congr_deriv ?_
  field_simp [hden]
  ring

/-- Strict rational upper bound on `s3Mean z` for all `z > 0`: `s3Mean z < uSup z`. -/
theorem s3Mean_lt_uSup {z : ℝ} (hz : 0 < z) : s3Mean z < uSup z := by
  refine riccati_comparison_lt (f := s3Mean) (g := uSup)
    (dg := fun t => (54 * t ^ 2 + 240 * t + 120) / (6 * t ^ 2 + 15 * t + 20) ^ 2)
    (df0 := 1 / 4) (dg0 := 3 / 10) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ z hz
  · simp [uSup, s3Mean_zero]
  · simpa [s3Var0_zero] using hasDerivAt_s3Mean 0
  · convert hasDerivAt_uSup (le_refl (0 : ℝ)) using 1
    norm_num
  · intro t ht
    rw [← s3Var0_eq_riccati ht]
    exact hasDerivAt_s3Mean t
  · intro t ht
    exact hasDerivAt_uSup ht.le
  · intro t ht
    have hden : 0 < 6 * t ^ 2 + 15 * t + 20 := uSup_den_pos ht.le
    have hdiff :
        (54 * t ^ 2 + 240 * t + 120) / (6 * t ^ 2 + 15 * t + 20) ^ 2 -
          (1 - (3 / t) * uSup t - (uSup t) ^ 2) =
        (80 + 270 * t + 3 * t ^ 2) / (6 * t ^ 2 + 15 * t + 20) ^ 2 := by
      unfold uSup
      field_simp [ht.ne', hden.ne']
      ring
    have hpos : 0 < (80 + 270 * t + 3 * t ^ 2) / (6 * t ^ 2 + 15 * t + 20) ^ 2 := by positivity
    linarith

/-- Sharp rational lower bound on `s3Var0 z` for all `z ≥ 0`. -/
theorem s3Var0_ge_rational (z : ℝ) (hz : 0 ≤ z) :
    (40 - 30 * z + 51 * z ^ 2) / (6 * z ^ 2 + 15 * z + 20) ^ 2 ≤ s3Var0 z := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · rw [s3Var0_zero]; norm_num
  rw [s3Var0_eq_riccati hz_pos]
  have hden : 0 < 6 * z ^ 2 + 15 * z + 20 := uSup_den_pos hz_pos.le
  have hident :
      1 - (3 / z) * uSup z - (uSup z) ^ 2 =
        (40 - 30 * z + 51 * z ^ 2) / (6 * z ^ 2 + 15 * z + 20) ^ 2 := by
    unfold uSup
    field_simp [hz_pos.ne', hden.ne']
    ring
  rw [← hident]
  have hlt : s3Mean z < uSup z := s3Mean_lt_uSup hz_pos
  have hnn : 0 ≤ s3Mean z := s3Mean_nonneg hz_pos.le
  have hsq : (s3Mean z) ^ 2 ≤ (uSup z) ^ 2 := sq_le_sq' (by linarith) hlt.le
  have hlin : (3 / z) * s3Mean z ≤ (3 / z) * uSup z :=
    mul_le_mul_of_nonneg_left hlt.le (by positivity)
  linarith

/-- Clean polynomial inverse-square lower bound `1 / (4 * (z + 2)²) ≤ s3Var0 z` for all `z ≥ 0`. -/
theorem s3Var0_ge_inv_sq (z : ℝ) (hz : 0 ≤ z) :
    1 / (4 * (z + 2) ^ 2) ≤ s3Var0 z := by
  refine le_trans ?_ (s3Var0_ge_rational z hz)
  have hden1 : 0 < 4 * (z + 2) ^ 2 := by positivity
  have hden2 : 0 < (6 * z ^ 2 + 15 * z + 20) ^ 2 := sq_pos_of_pos (uSup_den_pos hz)
  rw [div_le_div_iff₀ hden1 hden2]
  have hpoly :
      0 ≤ 168 * z ^ 4 + 516 * z ^ 3 + 31 * z ^ 2 - 440 * z + 240 := by
    have h1 : 0 ≤ 516 * z * (z - 1 / 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ (547 * z - 569 / 2) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ 168 * z ^ 4 := by positivity
    nlinarith
  nlinarith

/-- Alternative polynomial inverse-square lower bound `1 / (12 * (1 + z)²) ≤ s3Var0 z` for all `z ≥ 0`. -/
theorem s3Var0_ge_inv_twelve_sq (z : ℝ) (hz : 0 ≤ z) :
    1 / (12 * (1 + z) ^ 2) ≤ s3Var0 z := by
  refine le_trans ?_ (s3Var0_ge_rational z hz)
  have hden1 : 0 < 12 * (1 + z) ^ 2 := by positivity
  have hden2 : 0 < (6 * z ^ 2 + 15 * z + 20) ^ 2 := sq_pos_of_pos (uSup_den_pos hz)
  rw [div_le_div_iff₀ hden1 hden2]
  have hpoly : 0 ≤ 576 * z ^ 4 + 684 * z ^ 3 - 93 * z ^ 2 + 80 := by
    have h1 : 0 ≤ 30 * (z ^ 2 - 31 / 20) ^ 2 := by positivity
    have h2 : 0 ≤ 546 * z ^ 4 := by positivity
    have h3 : 0 ≤ 684 * z ^ 3 := by positivity
    nlinarith
  nlinarith

end S3RiccatiAndBarriers

-- ============================================================================
-- Part 2: Exact Quaternion-Conjugation Orthogonal Variance Decomposition on `SU2`
-- ============================================================================

section SU2OrthogonalVariance

/-- Conjugation by `g ∈ SU2` preserves `su2HaarOnSU2`. -/
private lemma su2HaarOnSU2_conj_invariant (g : SU2) :
    Measure.map (fun u : SU2 => SU2.mul g (SU2.mul u (SU2.inv g))) su2HaarOnSU2 = su2HaarOnSU2 := by
  have hcomp :
      (fun u : SU2 => SU2.mul g (SU2.mul u (SU2.inv g))) =
        SU2.mul g ∘ (fun u : SU2 => SU2.mul u (SU2.inv g)) := rfl
  rw [hcomp, ← Measure.map_map (measurable_mul_left g) (measurable_mul_right (SU2.inv g)),
    su2HaarOnSU2_mul_right_invariant (SU2.inv g), su2HaarOnSU2_mul_left_invariant g]

/-- Integral invariance under conjugation by `g ∈ SU2`. -/
private lemma integral_su2HaarOnSU2_conj (g : SU2) {f : SU2 → ℝ} (hf : Measurable f) :
    ∫ u, f (SU2.mul g (SU2.mul u (SU2.inv g))) ∂su2HaarOnSU2 = ∫ u, f u ∂su2HaarOnSU2 := by
  have hconj_meas : Measurable (fun u : SU2 => SU2.mul g (SU2.mul u (SU2.inv g))) :=
    (measurable_mul_left g).comp (measurable_mul_right (SU2.inv g))
  conv_rhs => rw [← su2HaarOnSU2_conj_invariant g]
  exact (integral_map hconj_meas.aemeasurable hf.aestronglyMeasurable).symm

/-- Explicit unit quaternions `qi, qj, qk, qcyc ∈ SU2` for coordinate sign flips and cyclic permutation. -/
private def qi : SU2 := ⟨0, 1, 0, 0, by norm_num⟩
private def qj : SU2 := ⟨0, 0, 1, 0, by norm_num⟩
private def qk : SU2 := ⟨0, 0, 0, 1, by norm_num⟩
private noncomputable def qcyc : SU2 := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2, by norm_num⟩

private lemma conj_qi (v : SU2) :
    SU2.mul qi (SU2.mul v (SU2.inv qi)) = ⟨v.a0, v.a1, -v.a2, -v.a3, by
      have h := v.norm_sq; linarith [neg_sq v.a2, neg_sq v.a3]⟩ := by
  ext <;> simp [qi, SU2.mul, SU2.inv]

private lemma conj_qj (v : SU2) :
    SU2.mul qj (SU2.mul v (SU2.inv qj)) = ⟨v.a0, -v.a1, v.a2, -v.a3, by
      have h := v.norm_sq; linarith [neg_sq v.a1, neg_sq v.a3]⟩ := by
  ext <;> simp [qj, SU2.mul, SU2.inv]

private lemma conj_qcyc (v : SU2) :
    SU2.mul qcyc (SU2.mul v (SU2.inv qcyc)) = ⟨v.a0, v.a2, v.a3, v.a1, by
      have h := v.norm_sq; linarith⟩ := by
  ext <;> simp [qcyc, SU2.mul, SU2.inv] <;> ring

private lemma abs_a0_le_one (v : SU2) : |v.a0| ≤ 1 := by
  have h := v.norm_sq
  have hsq : v.a0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg v.a1, sq_nonneg v.a2, sq_nonneg v.a3]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma abs_a1_le_one (v : SU2) : |v.a1| ≤ 1 := by
  have h := v.norm_sq
  have hsq : v.a1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg v.a0, sq_nonneg v.a2, sq_nonneg v.a3]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma abs_a2_le_one (v : SU2) : |v.a2| ≤ 1 := by
  have h := v.norm_sq
  have hsq : v.a2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg v.a0, sq_nonneg v.a1, sq_nonneg v.a3]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma abs_a3_le_one (v : SU2) : |v.a3| ≤ 1 := by
  have h := v.norm_sq
  have hsq : v.a3 ^ 2 ≤ 1 := by nlinarith [sq_nonneg v.a0, sq_nonneg v.a1, sq_nonneg v.a2]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma exp_z_a0_le (z : ℝ) (v : SU2) : Real.exp (z * v.a0) ≤ Real.exp |z| := by
  apply Real.exp_le_exp.mpr
  calc z * v.a0 ≤ |z * v.a0| := le_abs_self _
    _ = |z| * |v.a0| := abs_mul z v.a0
    _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (abs_a0_le_one v) (abs_nonneg z)
    _ = |z| := mul_one _

private lemma integrable_su2_bounded {f : SU2 → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ v, |f v| ≤ C) : Integrable f su2HaarOnSU2 :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hC v)

/-- Connection of tilted `a0^k` integrals on `SU2` to `(2 / π) * s3Moment z k`. -/
theorem su2HaarOnSU2_integral_a0_pow_mul_exp (z : ℝ) (k : ℕ) :
    ∫ v : SU2, v.a0 ^ k * Real.exp (z * v.a0) ∂su2HaarOnSU2 =
      (2 / Real.pi) * s3Moment z k := by
  have hf : Continuous (fun x : ℝ => x ^ k * Real.exp (z * x)) := by fun_prop
  have h := su2HaarOnSU2_integral_halfTr_eq_semicircle hf
  simpa only [SU2.halfTr, s3Moment, s3Weight, mul_assoc] using h

private lemma integral_exp_pos (z : ℝ) :
    0 < ∫ v : SU2, Real.exp (z * SU2.halfTr v) ∂su2HaarOnSU2 := by
  have h := su2HaarOnSU2_integral_a0_pow_mul_exp z 0
  simp only [pow_zero, one_mul] at h
  change 0 < ∫ v : SU2, Real.exp (z * v.a0) ∂su2HaarOnSU2
  rw [h]
  exact mul_pos (div_pos two_pos Real.pi_pos) (s3Moment_zero_pos z)

/-- Odd-sign helper: if `f (conj g v) = -f v` for all `v`, then `∫ f ∂su2HaarOnSU2 = 0`. -/
private lemma integral_eq_zero_of_conj_neg (g : SU2) {f : SU2 → ℝ} (hf : Measurable f)
    (hneg : ∀ v : SU2, f (SU2.mul g (SU2.mul v (SU2.inv g))) = -f v) :
    ∫ v : SU2, f v ∂su2HaarOnSU2 = 0 := by
  have h := integral_su2HaarOnSU2_conj g hf
  simp_rw [hneg] at h
  rw [integral_neg] at h
  linarith

private lemma integral_a1_mul_exp (z : ℝ) :
    ∫ v : SU2, v.a1 * Real.exp (z * v.a0) ∂su2HaarOnSU2 = 0 :=
  integral_eq_zero_of_conj_neg qj
    (SU2.measurable_a1.mul (Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0)))
    (fun v => by rw [conj_qj]; ring)

private lemma integral_a2_mul_exp (z : ℝ) :
    ∫ v : SU2, v.a2 * Real.exp (z * v.a0) ∂su2HaarOnSU2 = 0 :=
  integral_eq_zero_of_conj_neg qi
    (SU2.measurable_a2.mul (Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0)))
    (fun v => by rw [conj_qi]; ring)

private lemma integral_a3_mul_exp (z : ℝ) :
    ∫ v : SU2, v.a3 * Real.exp (z * v.a0) ∂su2HaarOnSU2 = 0 :=
  integral_eq_zero_of_conj_neg qi
    (SU2.measurable_a3.mul (Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0)))
    (fun v => by rw [conj_qi]; ring)

private lemma integral_a0_a1_mul_exp (z : ℝ) :
    ∫ v : SU2, v.a0 * v.a1 * Real.exp (z * v.a0) ∂su2HaarOnSU2 = 0 :=
  integral_eq_zero_of_conj_neg qj
    ((SU2.measurable_a0.mul SU2.measurable_a1).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0)))
    (fun v => by rw [conj_qj]; ring)

private lemma integral_a0_a2_mul_exp (z : ℝ) :
    ∫ v : SU2, v.a0 * v.a2 * Real.exp (z * v.a0) ∂su2HaarOnSU2 = 0 :=
  integral_eq_zero_of_conj_neg qi
    ((SU2.measurable_a0.mul SU2.measurable_a2).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0)))
    (fun v => by rw [conj_qi]; ring)

private lemma integral_a0_a3_mul_exp (z : ℝ) :
    ∫ v : SU2, v.a0 * v.a3 * Real.exp (z * v.a0) ∂su2HaarOnSU2 = 0 :=
  integral_eq_zero_of_conj_neg qi
    ((SU2.measurable_a0.mul SU2.measurable_a3).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0)))
    (fun v => by rw [conj_qi]; ring)

private lemma integral_a1_a2_mul_exp (z : ℝ) :
    ∫ v : SU2, v.a1 * v.a2 * Real.exp (z * v.a0) ∂su2HaarOnSU2 = 0 :=
  integral_eq_zero_of_conj_neg qi
    ((SU2.measurable_a1.mul SU2.measurable_a2).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0)))
    (fun v => by rw [conj_qi]; ring)

private lemma integral_a1_a3_mul_exp (z : ℝ) :
    ∫ v : SU2, v.a1 * v.a3 * Real.exp (z * v.a0) ∂su2HaarOnSU2 = 0 :=
  integral_eq_zero_of_conj_neg qi
    ((SU2.measurable_a1.mul SU2.measurable_a3).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0)))
    (fun v => by rw [conj_qi]; ring)

private lemma integral_a2_a3_mul_exp (z : ℝ) :
    ∫ v : SU2, v.a2 * v.a3 * Real.exp (z * v.a0) ∂su2HaarOnSU2 = 0 :=
  integral_eq_zero_of_conj_neg qj
    ((SU2.measurable_a2.mul SU2.measurable_a3).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0)))
    (fun v => by rw [conj_qj]; ring)

private lemma integral_imag_sq_eq (z : ℝ) :
    (∫ v : SU2, v.a1 ^ 2 * Real.exp (z * v.a0) ∂su2HaarOnSU2 =
      s3Var1 z * ∫ v : SU2, Real.exp (z * v.a0) ∂su2HaarOnSU2) ∧
    (∫ v : SU2, v.a2 ^ 2 * Real.exp (z * v.a0) ∂su2HaarOnSU2 =
      s3Var1 z * ∫ v : SU2, Real.exp (z * v.a0) ∂su2HaarOnSU2) ∧
    (∫ v : SU2, v.a3 ^ 2 * Real.exp (z * v.a0) ∂su2HaarOnSU2 =
      s3Var1 z * ∫ v : SU2, Real.exp (z * v.a0) ∂su2HaarOnSU2) := by
  have hm1 : Measurable (fun v : SU2 => v.a1 ^ 2 * Real.exp (z * v.a0)) :=
    (SU2.measurable_a1.pow_const 2).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0))
  have hm2 : Measurable (fun v : SU2 => v.a2 ^ 2 * Real.exp (z * v.a0)) :=
    (SU2.measurable_a2.pow_const 2).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0))
  have hm3 : Measurable (fun v : SU2 => v.a3 ^ 2 * Real.exp (z * v.a0)) :=
    (SU2.measurable_a3.pow_const 2).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0))
  have h21 : ∫ v : SU2, v.a2 ^ 2 * Real.exp (z * v.a0) ∂su2HaarOnSU2 =
      ∫ v : SU2, v.a1 ^ 2 * Real.exp (z * v.a0) ∂su2HaarOnSU2 := by
    have h := integral_su2HaarOnSU2_conj qcyc hm1
    simpa only [conj_qcyc] using h
  have h32 : ∫ v : SU2, v.a3 ^ 2 * Real.exp (z * v.a0) ∂su2HaarOnSU2 =
      ∫ v : SU2, v.a2 ^ 2 * Real.exp (z * v.a0) ∂su2HaarOnSU2 := by
    have h := integral_su2HaarOnSU2_conj qcyc hm2
    simpa only [conj_qcyc] using h
  have hi1 : Integrable (fun v : SU2 => v.a1 ^ 2 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    integrable_su2_bounded hm1 fun v => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
      have hsq : v.a1 ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_a1_le_one v) 2
      exact (mul_le_mul hsq (exp_z_a0_le z v) (Real.exp_pos _).le zero_le_one).trans (by rw [one_mul])
  have hi2 : Integrable (fun v : SU2 => v.a2 ^ 2 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    integrable_su2_bounded hm2 fun v => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
      have hsq : v.a2 ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_a2_le_one v) 2
      exact (mul_le_mul hsq (exp_z_a0_le z v) (Real.exp_pos _).le zero_le_one).trans (by rw [one_mul])
  have hi3 : Integrable (fun v : SU2 => v.a3 ^ 2 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    integrable_su2_bounded hm3 fun v => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
      have hsq : v.a3 ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_a3_le_one v) 2
      exact (mul_le_mul hsq (exp_z_a0_le z v) (Real.exp_pos _).le zero_le_one).trans (by rw [one_mul])
  have hi0 : Integrable (fun v : SU2 => Real.exp (z * v.a0)) su2HaarOnSU2 :=
    integrable_su2_bounded (Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0))
      fun v => by rw [abs_of_pos (Real.exp_pos _)]; exact exp_z_a0_le z v
  have hi02 : Integrable (fun v : SU2 => v.a0 ^ 2 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    integrable_su2_bounded
      ((SU2.measurable_a0.pow_const 2).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0)))
      fun v => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
        have hsq : v.a0 ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_a0_le_one v) 2
        exact (mul_le_mul hsq (exp_z_a0_le z v) (Real.exp_pos _).le zero_le_one).trans (by rw [one_mul])
  have hi12 : Integrable (fun v : SU2 => v.a1 ^ 2 * Real.exp (z * v.a0) + v.a2 ^ 2 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    hi1.add hi2
  have hsum :
      (∫ v : SU2, v.a1 ^ 2 * Real.exp (z * v.a0) ∂su2HaarOnSU2) +
      (∫ v : SU2, v.a2 ^ 2 * Real.exp (z * v.a0) ∂su2HaarOnSU2) +
      (∫ v : SU2, v.a3 ^ 2 * Real.exp (z * v.a0) ∂su2HaarOnSU2) =
      (∫ v : SU2, Real.exp (z * v.a0) ∂su2HaarOnSU2) -
      (∫ v : SU2, v.a0 ^ 2 * Real.exp (z * v.a0) ∂su2HaarOnSU2) := by
    rw [← integral_add hi1 hi2, ← integral_add hi12 hi3, ← integral_sub hi0 hi02]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    have hnorm := v.norm_sq
    nlinarith [Real.exp_pos (z * v.a0)]
  have hI0 := su2HaarOnSU2_integral_a0_pow_mul_exp z 0
  simp only [pow_zero, one_mul] at hI0
  have hI2 := su2HaarOnSU2_integral_a0_pow_mul_exp z 2
  have hrhs :
      (∫ v : SU2, Real.exp (z * v.a0) ∂su2HaarOnSU2) -
      (∫ v : SU2, v.a0 ^ 2 * Real.exp (z * v.a0) ∂su2HaarOnSU2) =
      3 * (s3Var1 z * ∫ v : SU2, Real.exp (z * v.a0) ∂su2HaarOnSU2) := by
    rw [hI0, hI2]
    unfold s3Var1
    have hm0 : s3Moment z 0 ≠ 0 := (s3Moment_zero_pos z).ne'
    field_simp [hm0]
  have hval1 : ∫ v : SU2, v.a1 ^ 2 * Real.exp (z * v.a0) ∂su2HaarOnSU2 =
      s3Var1 z * ∫ v : SU2, Real.exp (z * v.a0) ∂su2HaarOnSU2 := by
    linarith
  exact ⟨hval1, by linarith, by linarith⟩

/-- **Exact Tilted `SU(2)` Orthogonal Variance Decomposition:**
    For any `q : SU2`, `z : ℝ`, and `c : ℝ`:
    `∫ (halfTr(v * q) - c)² exp(z * halfTr v) dH(v)`
    `= (q.a0² * s3Var0 z + (q.a1² + q.a2² + q.a3²) * s3Var1 z + (q.a0 * s3Mean z - c)²) * ∫ exp(z * halfTr v) dH(v)`. -/
theorem su2HaarOnSU2_tilted_centered_sq_eq (q : SU2) (z c : ℝ) :
    ∫ v : SU2, (SU2.halfTr (SU2.mul v q) - c) ^ 2 * Real.exp (z * SU2.halfTr v) ∂su2HaarOnSU2 =
      (q.a0 ^ 2 * s3Var0 z + (q.a1 ^ 2 + q.a2 ^ 2 + q.a3 ^ 2) * s3Var1 z +
        (q.a0 * s3Mean z - c) ^ 2) *
      ∫ v : SU2, Real.exp (z * SU2.halfTr v) ∂su2HaarOnSU2 := by
  have hexp_m : Measurable (fun v : SU2 => Real.exp (z * v.a0)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0)
  have mk_int : ∀ (g : SU2 → ℝ), Measurable g → (∀ v, |g v| ≤ 1) →
      Integrable (fun v : SU2 => g v * Real.exp (z * v.a0)) su2HaarOnSU2 := fun g hg hgb =>
    integrable_su2_bounded (hg.mul hexp_m) fun v => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (hgb v) (exp_z_a0_le z v) (Real.exp_pos _).le zero_le_one).trans (by rw [one_mul])
  have i_1 : Integrable (fun v : SU2 => Real.exp (z * v.a0)) su2HaarOnSU2 := by
    simpa using mk_int (fun _ => 1) measurable_const (fun _ => by simp)
  have i_a0 : Integrable (fun v : SU2 => v.a0 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    mk_int SU2.a0 SU2.measurable_a0 abs_a0_le_one
  have i_a1 : Integrable (fun v : SU2 => v.a1 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    mk_int SU2.a1 SU2.measurable_a1 abs_a1_le_one
  have i_a2 : Integrable (fun v : SU2 => v.a2 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    mk_int SU2.a2 SU2.measurable_a2 abs_a2_le_one
  have i_a3 : Integrable (fun v : SU2 => v.a3 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    mk_int SU2.a3 SU2.measurable_a3 abs_a3_le_one
  have i_00 : Integrable (fun v : SU2 => v.a0 ^ 2 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    mk_int (fun v => v.a0 ^ 2) (SU2.measurable_a0.pow_const 2)
      (fun v => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_a0_le_one v))
  have i_11 : Integrable (fun v : SU2 => v.a1 ^ 2 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    mk_int (fun v => v.a1 ^ 2) (SU2.measurable_a1.pow_const 2)
      (fun v => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_a1_le_one v))
  have i_22 : Integrable (fun v : SU2 => v.a2 ^ 2 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    mk_int (fun v => v.a2 ^ 2) (SU2.measurable_a2.pow_const 2)
      (fun v => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_a2_le_one v))
  have i_33 : Integrable (fun v : SU2 => v.a3 ^ 2 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    mk_int (fun v => v.a3 ^ 2) (SU2.measurable_a3.pow_const 2)
      (fun v => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_a3_le_one v))
  have i_01 : Integrable (fun v : SU2 => v.a0 * v.a1 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    mk_int (fun v => v.a0 * v.a1) (SU2.measurable_a0.mul SU2.measurable_a1)
      (fun v => by rw [abs_mul]; exact (mul_le_mul (abs_a0_le_one v) (abs_a1_le_one v) (abs_nonneg _) zero_le_one).trans (by norm_num))
  have i_02 : Integrable (fun v : SU2 => v.a0 * v.a2 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    mk_int (fun v => v.a0 * v.a2) (SU2.measurable_a0.mul SU2.measurable_a2)
      (fun v => by rw [abs_mul]; exact (mul_le_mul (abs_a0_le_one v) (abs_a2_le_one v) (abs_nonneg _) zero_le_one).trans (by norm_num))
  have i_03 : Integrable (fun v : SU2 => v.a0 * v.a3 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    mk_int (fun v => v.a0 * v.a3) (SU2.measurable_a0.mul SU2.measurable_a3)
      (fun v => by rw [abs_mul]; exact (mul_le_mul (abs_a0_le_one v) (abs_a3_le_one v) (abs_nonneg _) zero_le_one).trans (by norm_num))
  have i_12 : Integrable (fun v : SU2 => v.a1 * v.a2 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    mk_int (fun v => v.a1 * v.a2) (SU2.measurable_a1.mul SU2.measurable_a2)
      (fun v => by rw [abs_mul]; exact (mul_le_mul (abs_a1_le_one v) (abs_a2_le_one v) (abs_nonneg _) zero_le_one).trans (by norm_num))
  have i_13 : Integrable (fun v : SU2 => v.a1 * v.a3 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    mk_int (fun v => v.a1 * v.a3) (SU2.measurable_a1.mul SU2.measurable_a3)
      (fun v => by rw [abs_mul]; exact (mul_le_mul (abs_a1_le_one v) (abs_a3_le_one v) (abs_nonneg _) zero_le_one).trans (by norm_num))
  have i_23 : Integrable (fun v : SU2 => v.a2 * v.a3 * Real.exp (z * v.a0)) su2HaarOnSU2 :=
    mk_int (fun v => v.a2 * v.a3) (SU2.measurable_a2.mul SU2.measurable_a3)
      (fun v => by rw [abs_mul]; exact (mul_le_mul (abs_a2_le_one v) (abs_a3_le_one v) (abs_nonneg _) zero_le_one).trans (by norm_num))
  -- Expand `(halfTr(v * q) - c)^2 * exp(z * v.a0)` into a linear combination of the 15 basis functions.
  have hpt :
      (fun v : SU2 => (SU2.halfTr (SU2.mul v q) - c) ^ 2 * Real.exp (z * SU2.halfTr v)) =
      fun v =>
        ((((((((((((((q.a0 ^ 2 * (v.a0 ^ 2 * Real.exp (z * v.a0)) +
          q.a1 ^ 2 * (v.a1 ^ 2 * Real.exp (z * v.a0))) +
          q.a2 ^ 2 * (v.a2 ^ 2 * Real.exp (z * v.a0))) +
          q.a3 ^ 2 * (v.a3 ^ 2 * Real.exp (z * v.a0))) +
          (-2 * q.a0 * c) * (v.a0 * Real.exp (z * v.a0))) +
          c ^ 2 * Real.exp (z * v.a0)) +
          (2 * q.a1 * c) * (v.a1 * Real.exp (z * v.a0))) +
          (2 * q.a2 * c) * (v.a2 * Real.exp (z * v.a0))) +
          (2 * q.a3 * c) * (v.a3 * Real.exp (z * v.a0))) +
          (-2 * q.a0 * q.a1) * (v.a0 * v.a1 * Real.exp (z * v.a0))) +
          (-2 * q.a0 * q.a2) * (v.a0 * v.a2 * Real.exp (z * v.a0))) +
          (-2 * q.a0 * q.a3) * (v.a0 * v.a3 * Real.exp (z * v.a0))) +
          (2 * q.a1 * q.a2) * (v.a1 * v.a2 * Real.exp (z * v.a0))) +
          (2 * q.a1 * q.a3) * (v.a1 * v.a3 * Real.exp (z * v.a0))) +
          (2 * q.a2 * q.a3) * (v.a2 * v.a3 * Real.exp (z * v.a0))) := by
    funext v
    simp only [SU2.halfTr, SU2.mul]
    ring
  rw [hpt]
  have h_add : ∀ {f g : SU2 → ℝ}, Integrable f su2HaarOnSU2 → Integrable g su2HaarOnSU2 →
      Integrable (fun v => f v + g v) su2HaarOnSU2 := fun hf hg => hf.add hg
  have s1 := h_add (i_00.const_mul (q.a0 ^ 2)) (i_11.const_mul (q.a1 ^ 2))
  have s2 := h_add s1 (i_22.const_mul (q.a2 ^ 2))
  have s3 := h_add s2 (i_33.const_mul (q.a3 ^ 2))
  have s4 := h_add s3 (i_a0.const_mul (-2 * q.a0 * c))
  have s5 := h_add s4 (i_1.const_mul (c ^ 2))
  have s6 := h_add s5 (i_a1.const_mul (2 * q.a1 * c))
  have s7 := h_add s6 (i_a2.const_mul (2 * q.a2 * c))
  have s8 := h_add s7 (i_a3.const_mul (2 * q.a3 * c))
  have s9 := h_add s8 (i_01.const_mul (-2 * q.a0 * q.a1))
  have s10 := h_add s9 (i_02.const_mul (-2 * q.a0 * q.a2))
  have s11 := h_add s10 (i_03.const_mul (-2 * q.a0 * q.a3))
  have s12 := h_add s11 (i_12.const_mul (2 * q.a1 * q.a2))
  have s13 := h_add s12 (i_13.const_mul (2 * q.a1 * q.a3))
  rw [integral_add s13 (i_23.const_mul _),
      integral_add s12 (i_13.const_mul _),
      integral_add s11 (i_12.const_mul _),
      integral_add s10 (i_03.const_mul _),
      integral_add s9 (i_02.const_mul _),
      integral_add s8 (i_01.const_mul _),
      integral_add s7 (i_a3.const_mul _),
      integral_add s6 (i_a2.const_mul _),
      integral_add s5 (i_a1.const_mul _),
      integral_add s4 (i_1.const_mul _),
      integral_add s3 (i_a0.const_mul _),
      integral_add s2 (i_33.const_mul _),
      integral_add s1 (i_22.const_mul _),
      integral_add (i_00.const_mul _) (i_11.const_mul _)]
  simp only [integral_const_mul,
    integral_a1_mul_exp, integral_a2_mul_exp, integral_a3_mul_exp,
    integral_a0_a1_mul_exp, integral_a0_a2_mul_exp, integral_a0_a3_mul_exp,
    integral_a1_a2_mul_exp, integral_a1_a3_mul_exp, integral_a2_a3_mul_exp,
    mul_zero, add_zero]
  rcases integral_imag_sq_eq z with ⟨h11, h22, h33⟩
  rw [h11, h22, h33]
  have hI0 := su2HaarOnSU2_integral_a0_pow_mul_exp z 0
  simp only [pow_zero, one_mul] at hI0
  have hI1 := su2HaarOnSU2_integral_a0_pow_mul_exp z 1
  simp only [pow_one] at hI1
  have hI2 := su2HaarOnSU2_integral_a0_pow_mul_exp z 2
  change _ = _ * ∫ v : SU2, Real.exp (z * v.a0) ∂su2HaarOnSU2
  rw [hI2, hI1, hI0]
  unfold s3Var0 s3Mean
  have hm0 : s3Moment z 0 ≠ 0 := (s3Moment_zero_pos z).ne'
  field_simp [hm0]
  ring

/-- Directional-variance lower bound on tilted `SU(2)` Haar for any `q : SU2`, `z ≥ 0`, `c : ℝ`. -/
theorem su2HaarOnSU2_tilted_centered_sq_ge_s3Var0 (q : SU2) {z : ℝ} (hz : 0 ≤ z) (c : ℝ) :
    s3Var0 z * (∫ v : SU2, Real.exp (z * SU2.halfTr v) ∂su2HaarOnSU2) ≤
      ∫ v : SU2, (SU2.halfTr (SU2.mul v q) - c) ^ 2 * Real.exp (z * SU2.halfTr v) ∂su2HaarOnSU2 := by
  rw [su2HaarOnSU2_tilted_centered_sq_eq q z c]
  refine mul_le_mul_of_nonneg_right ?_ (integral_exp_pos z).le
  have hord := s3Var0_le_s3Var1 z hz
  have hq := q.norm_sq
  have him_nn : 0 ≤ q.a1 ^ 2 + q.a2 ^ 2 + q.a3 ^ 2 := by positivity
  have h1 : (q.a1 ^ 2 + q.a2 ^ 2 + q.a3 ^ 2) * s3Var0 z ≤
      (q.a1 ^ 2 + q.a2 ^ 2 + q.a3 ^ 2) * s3Var1 z :=
    mul_le_mul_of_nonneg_left hord him_nn
  have hsq : 0 ≤ (q.a0 * s3Mean z - c) ^ 2 := sq_nonneg _
  have hsum_v : q.a0 ^ 2 * s3Var0 z + (q.a1 ^ 2 + q.a2 ^ 2 + q.a3 ^ 2) * s3Var0 z = s3Var0 z := by
    linear_combination s3Var0 z * hq
  linarith

/-- **Single-Link Tilted Staple Polynomial Variance Lower Bound (All `β : ℝ`, All `w : Fin 4 → ℝ`):**
    For ANY staple vector `w : Fin 4 → ℝ` with norm `R = vec4Norm w`, ANY real coupling `β : ℝ`,
    ANY complementary holonomy `s₀ : SU2`, and ANY constant `c : ℝ`:
    `1 / (4 * (|β| * R + 2)²) * ∫ exp(β ⟨u, w⟩) dH(u) ≤ ∫ (halfTr(u * s₀) - c)² exp(β ⟨u, w⟩) dH(u)`. -/
theorem su2HaarOnSU2_staple_centered_sq_ge_inv_sq
    (β : ℝ) (w : Fin 4 → ℝ) (s₀ : SU2) (c : ℝ) :
    (1 / (4 * (|β| * vec4Norm w + 2) ^ 2)) *
        (∫ u : SU2, Real.exp (β * SU2.inner4 u w) ∂su2HaarOnSU2) ≤
      ∫ u : SU2, (SU2.halfTr (SU2.mul u s₀) - c) ^ 2 *
        Real.exp (β * SU2.inner4 u w) ∂su2HaarOnSU2 := by
  set R := vec4Norm w
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  by_cases hzero : |β| * R = 0
  · have hβw : ∀ u : SU2, β * SU2.inner4 u w = 0 := by
      intro u
      rcases mul_eq_zero.mp hzero with hβ | hR
      · rw [abs_eq_zero.mp hβ, zero_mul]
      · have hsum0 : ∑ i : Fin 4, (w i) ^ 2 = 0 := by
          have hnn : 0 ≤ ∑ i : Fin 4, (w i) ^ 2 :=
            Finset.sum_nonneg fun i _ => sq_nonneg (w i)
          have hsq : R ^ 2 = ∑ i : Fin 4, (w i) ^ 2 := Real.sq_sqrt hnn
          rw [hR] at hsq
          linarith
        have hsum4 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 0 := by
          simpa [Fin.sum_univ_four] using hsum0
        have hw0 : w 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)])
        have hw1 : w 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)])
        have hw2 : w 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)])
        have hw3 : w 3 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)])
        simp [SU2.inner4, hw0, hw1, hw2, hw3]
    simp_rw [hβw, Real.exp_zero, mul_one]
    rw [hzero, zero_add]
    rw [integral_const, probReal_univ, one_smul, mul_one]
    have hright :
        ∫ u : SU2, (SU2.halfTr (SU2.mul u s₀) - c) ^ 2 ∂su2HaarOnSU2 =
          ∫ u : SU2, (SU2.halfTr u - c) ^ 2 ∂su2HaarOnSU2 := by
      have hg_meas : Measurable (fun u : SU2 => (SU2.halfTr u - c) ^ 2) :=
        (SU2.measurable_halfTr.sub measurable_const).pow_const 2
      conv_rhs => rw [← su2HaarOnSU2_mul_right_invariant s₀]
      exact (integral_map (measurable_mul_right s₀).aemeasurable hg_meas.aestronglyMeasurable).symm
    rw [hright, su2HaarOnSU2_halfTr_centered_sq_eq c]
    nlinarith [sq_nonneg c]
  · have hz_pos : 0 < |β| * R := lt_of_le_of_ne (mul_nonneg (abs_nonneg β) hR_nn) (Ne.symm hzero)
    have hR_pos : 0 < R := by
      by_contra hle
      push Not at hle
      have : R = 0 := le_antisymm hle hR_nn
      rw [this, mul_zero] at hz_pos
      exact lt_irrefl 0 hz_pos
    have hR2 : R ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
      have hnn : 0 ≤ ∑ i : Fin 4, (w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (w i)
      unfold R vec4Norm
      simpa [Fin.sum_univ_four] using Real.sq_sqrt hnn
    let sgn : ℝ := if 0 ≤ β then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by
      dsimp only [sgn]; split_ifs <;> norm_num
    have hsgn_mul_abs : |β| * sgn = β := by
      dsimp only [sgn]
      split_ifs with hβ
      · rw [abs_of_nonneg hβ, mul_one]
      · rw [abs_of_neg (lt_of_not_ge hβ)]; ring
    let h : SU2 := ⟨sgn * w 0 / R, sgn * w 1 / R, sgn * w 2 / R, sgn * w 3 / R, by
      have hRne : R ≠ 0 := hR_pos.ne'
      field_simp [hRne]
      have hsum : sgn ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) = R ^ 2 := by
        rw [hsgn_sq, one_mul, hR2]
      linarith⟩
    have hinner_eq : ∀ v : SU2, β * SU2.inner4 (SU2.mul v h) w = (|β| * R) * SU2.halfTr v := by
      intro v
      have h1 : SU2.inner4 (SU2.mul v h) w = sgn * R * SU2.halfTr v := by
        simp only [SU2.inner4, SU2.mul, SU2.halfTr, h]
        have hRne : R ≠ 0 := hR_pos.ne'
        field_simp [hRne]
        linear_combination -v.a0 * sgn * hR2
      rw [h1]
      calc β * (sgn * R * SU2.halfTr v) = (|β| * sgn) * (sgn * R * SU2.halfTr v) := by rw [hsgn_mul_abs]
        _ = |β| * sgn ^ 2 * R * SU2.halfTr v := by ring
        _ = (|β| * R) * SU2.halfTr v := by rw [hsgn_sq]; ring
    have hf_meas : Measurable (fun u : SU2 =>
        (SU2.halfTr (SU2.mul u s₀) - c) ^ 2 * Real.exp (β * SU2.inner4 u w)) := by
      have hm_inner : Measurable (fun u : SU2 => SU2.inner4 u w) := by
        unfold SU2.inner4
        exact (((SU2.measurable_a0.mul measurable_const).add (SU2.measurable_a1.mul measurable_const)).add
          (SU2.measurable_a2.mul measurable_const)).add (SU2.measurable_a3.mul measurable_const)
      exact (((SU2.measurable_halfTr.comp (measurable_mul_right s₀)).sub measurable_const).pow_const 2).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hm_inner))
    have hg_meas : Measurable (fun u : SU2 => Real.exp (β * SU2.inner4 u w)) := by
      have hm_inner : Measurable (fun u : SU2 => SU2.inner4 u w) := by
        unfold SU2.inner4
        exact (((SU2.measurable_a0.mul measurable_const).add (SU2.measurable_a1.mul measurable_const)).add
          (SU2.measurable_a2.mul measurable_const)).add (SU2.measurable_a3.mul measurable_const)
      exact Real.continuous_exp.measurable.comp (measurable_const.mul hm_inner)
    have hL :
        ∫ u : SU2, (SU2.halfTr (SU2.mul u s₀) - c) ^ 2 * Real.exp (β * SU2.inner4 u w) ∂su2HaarOnSU2 =
          ∫ v : SU2, (SU2.halfTr (SU2.mul v (SU2.mul h s₀)) - c) ^ 2 *
            Real.exp ((|β| * R) * SU2.halfTr v) ∂su2HaarOnSU2 := by
      conv_lhs => rw [← su2HaarOnSU2_mul_right_invariant h]
      rw [integral_map (measurable_mul_right h).aemeasurable hf_meas.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only
      rw [hinner_eq v, SU2.mul_assoc]
    have hR_int :
        ∫ u : SU2, Real.exp (β * SU2.inner4 u w) ∂su2HaarOnSU2 =
          ∫ v : SU2, Real.exp ((|β| * R) * SU2.halfTr v) ∂su2HaarOnSU2 := by
      conv_lhs => rw [← su2HaarOnSU2_mul_right_invariant h]
      rw [integral_map (measurable_mul_right h).aemeasurable hg_meas.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only
      rw [hinner_eq v]
    rw [hL, hR_int]
    have hvar := su2HaarOnSU2_tilted_centered_sq_ge_s3Var0 (SU2.mul h s₀) hz_pos.le c
    have hpoly := s3Var0_ge_inv_sq (|β| * R) hz_pos.le
    exact (mul_le_mul_of_nonneg_right hpoly (integral_exp_pos (|β| * R)).le).trans hvar

end SU2OrthogonalVariance

-- ============================================================================
-- Part 3: Unconditional 4D-Volume-Uniform All-Coupling Polynomial Variance Bound
-- ============================================================================

section VolumeUniformPolynomialVariance

variable {V L : Type*} {src dst : L → V}

/-- Measurable equivalence splitting `L → SU2` into link `l0` and remaining links. -/
private def piSplitAtLink [DecidableEq L] (l0 : L) :
    (L → SU2) ≃ᵐ SU2 × ({l : L // l ≠ l0} → SU2) where
  toFun U := (U l0, fun l => U l.1)
  invFun p l := if h : l = l0 then p.1 else p.2 ⟨l, h⟩
  left_inv U := by
    funext l
    by_cases h : l = l0
    · subst h; simp
    · simp [h]
  right_inv p := by
    refine Prod.ext (by simp) (by funext l; simp [l.2])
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

private lemma map_piSplitAtLink_symm [Fintype L] [DecidableEq L]
    (l0 : L) (μH : Measure SU2) [IsProbabilityMeasure μH] :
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
      refine ⟨by simpa using h l0, fun l => by simpa [l.2] using h l.1⟩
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

/-- Complementary 3-link product `rest(v)` for a plaquette `p` containing `l0` once. -/
private def plaqRestOnOtherLinks [DecidableEq L] (l0 : L) (p : Plaq src dst)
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

private lemma eval_piSplitAtLink_eq_of_ne [DecidableEq L]
    (l0 : L) (u : SU2) (v : {l : L // l ≠ l0} → SU2)
    (e : OrientedLink src dst) (hne : e.link ≠ l0) :
    e.eval ((piSplitAtLink l0).symm (u, v)) =
      e.eval ((piSplitAtLink l0).symm (SU2.one, v)) := by
  unfold OrientedLink.eval
  simp [piSplitAtLink, hne]

private lemma piSplitAtLink_symm_eq_update [DecidableEq L]
    (l0 : L) (u : SU2) (v : {l : L // l ≠ l0} → SU2) :
    (piSplitAtLink l0).symm (u, v) =
      Function.update ((piSplitAtLink l0).symm (SU2.one, v)) l0 u := by
  funext l
  by_cases h : l = l0
  · subst h; simp [piSplitAtLink]
  · simp [piSplitAtLink, h]

private lemma piSplitAtLink_symm_self [DecidableEq L]
    (l0 : L) (u : SU2) (v : {l : L // l ≠ l0} → SU2) :
    (piSplitAtLink l0).symm (u, v) l0 = u := by
  simp [piSplitAtLink]

private lemma halfTr_plaqHolonomy_piSplitAtLink [DecidableEq L]
    (l0 : L) (p : Plaq src dst) (honce : PlaqContainsOnce l0 p)
    (u : SU2) (v : {l : L // l ≠ l0} → SU2) :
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
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv_case _ _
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
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv_case _ _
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
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv_case _ _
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
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv_case _ _
    · simp only [↓reduceIte]

/-- Triangle inequality for `vec4Norm` on `Fin 4 → ℝ`. -/
private lemma vec4Norm_add_le (a b : Fin 4 → ℝ) :
    vec4Norm (fun i => a i + b i) ≤ vec4Norm a + vec4Norm b := by
  have hnn : 0 ≤ vec4Norm a + vec4Norm b := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [vec4Norm, Real.sqrt_le_iff]
  refine ⟨hnn, ?_⟩
  have ha2 : (vec4Norm a) ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 := by
    have h : 0 ≤ ∑ i : Fin 4, (a i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    unfold vec4Norm
    simpa [Fin.sum_univ_four] using Real.sq_sqrt h
  have hb2 : (vec4Norm b) ^ 2 = b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2 := by
    have h : 0 ≤ ∑ i : Fin 4, (b i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    unfold vec4Norm
    simpa [Fin.sum_univ_four] using Real.sq_sqrt h
  have hcs :
      (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 ≤
        (vec4Norm a * vec4Norm b) ^ 2 := by
    rw [mul_pow, ha2, hb2]
    have hlag :
        (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2) -
        (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 =
        (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
        (a 0 * b 3 - a 3 * b 0) ^ 2 + (a 1 * b 2 - a 2 * b 1) ^ 2 +
        (a 1 * b 3 - a 3 * b 1) ^ 2 + (a 2 * b 3 - a 3 * b 2) ^ 2 := by ring
    nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
               sq_nonneg (a 0 * b 3 - a 3 * b 0), sq_nonneg (a 1 * b 2 - a 2 * b 1),
               sq_nonneg (a 1 * b 3 - a 3 * b 1), sq_nonneg (a 2 * b 3 - a 3 * b 2)]
  have hnn_prod : 0 ≤ vec4Norm a * vec4Norm b :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hdot : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 ≤ vec4Norm a * vec4Norm b := by
    nlinarith
  simp only [Fin.sum_univ_four]
  nlinarith [ha2, hb2]

private lemma vec4Norm_toVec4 (q : SU2) : vec4Norm (SU2.toVec4 q) = 1 := by
  unfold vec4Norm SU2.toVec4
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [q.norm_sq, Real.sqrt_one]

private lemma vec4Norm_plaqStapleVec_le_one [DecidableEq L]
    (l0 : L) (U : L → SU2) (q : Plaq src dst) :
    vec4Norm (plaqStapleVec l0 U q) ≤ 1 := by
  unfold plaqStapleVec
  split_ifs
  all_goals try (rw [vec4Norm_toVec4])
  unfold vec4Norm
  simp

private lemma vec4Norm_stapleSum_le_card [DecidableEq L]
    (l0 : L) (P_inc : Finset (Plaq src dst)) (U : L → SU2) :
    vec4Norm (stapleSum l0 P_inc U) ≤ (P_inc.card : ℝ) := by
  classical
  induction P_inc using Finset.induction_on with
  | empty =>
    unfold stapleSum vec4Norm
    simp
  | @insert q s hq ih =>
    have hfun :
        stapleSum l0 (insert q s) U =
          fun i => plaqStapleVec l0 U q i + stapleSum l0 s U i := by
      funext i
      unfold stapleSum
      exact Finset.sum_insert hq
    rw [hfun, Finset.card_insert_of_notMem hq, Nat.cast_add, Nat.cast_one]
    have h1 := vec4Norm_add_le (plaqStapleVec l0 U q) (stapleSum l0 s U)
    have h2 := vec4Norm_plaqStapleVec_le_one l0 U q
    linarith

/-- **Theorem 1 (`wilsonPlaqCov_self_ge_poly_incident_card` — Unconditional Volume-Uniform
    All-Coupling Polynomial Variance Lower Bound):**
    For EVERY finite lattice `lat`, EVERY plaquette set `P`, EVERY real coupling `β : ℝ`,
    and EVERY simple plaquette `p` containing link `l0` once such that every plaquette in
    `incidentPlaqs l0 P` contains `l0` once:
    `1 / (4 * (|β| * |incidentPlaqs l0 P| + 2)²) ≤ wilsonPlaqCov lat β P p p`. -/
theorem wilsonPlaqCov_self_ge_poly_incident_card (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst)) (p : Plaq lat.src lat.dst)
    (l0 : lat.L) (honce : PlaqContainsOnce l0 p)
    (hinc : letI := lat.decEqL; ∀ q ∈ incidentPlaqs l0 P, PlaqContainsOnce l0 q) :
    letI := lat.decEqL
    1 / (4 * (|β| * ((incidentPlaqs l0 P).card : ℝ) + 2) ^ 2) ≤
      wilsonPlaqCov lat β P p p := by
  letI := lat.fintypeL
  letI := lat.decEqL
  set μ := prodHaar lat.L su2HaarOnSU2
  set P_inc := incidentPlaqs l0 P
  set P_rest := disjointPlaqs l0 P
  set m := wilsonExpect μ β P (fun U => SU2.halfTr (plaqHolonomy U p))
  set C := (1 : ℝ) / (4 * (|β| * (P_inc.card : ℝ) + 2) ^ 2)
  have hrest : ∀ q ∈ P_rest, PlaqDisjointLink l0 q := fun q hq => (Finset.mem_filter.mp hq).2
  have hZpos : 0 < wilsonZ μ β P := wilsonZ_pos μ β P
  let e := piSplitAtLink (L := lat.L) l0
  let μ_rest : Measure ({l : lat.L // l ≠ l0} → SU2) :=
    Measure.pi (fun _ : {l : lat.L // l ≠ l0} => su2HaarOnSU2)
  let F : (lat.L → SU2) → ℝ :=
    fun U => (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 * wilsonWeight β P U
  have hF_meas : Measurable F :=
    (((SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)).sub measurable_const).pow_const 2).mul
      (measurable_wilsonWeight β P)
  have hInt_F_prod : Integrable (fun uv : SU2 × ({l : lat.L // l ≠ l0} → SU2) => F (e.symm uv))
      (su2HaarOnSU2.prod μ_rest) :=
    Integrable.of_bound (hF_meas.comp e.symm.measurable).aestronglyMeasurable
      ((1 + |m|) ^ 2 * Real.exp (|β| * (P.card : ℝ)))
      (Filter.Eventually.of_forall fun uv => by
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_of_pos (wilsonWeight_pos β P (e.symm uv))]
        have h1 : |SU2.halfTr (plaqHolonomy (e.symm uv) p) - m| ≤ 1 + |m| :=
          (abs_sub _ _).trans (by linarith [SU2.abs_halfTr_le_one (plaqHolonomy (e.symm uv) p)])
        have hsq : (SU2.halfTr (plaqHolonomy (e.symm uv) p) - m) ^ 2 ≤ (1 + |m|) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        exact mul_le_mul hsq (wilsonWeight_pos_and_bounded β P (e.symm uv)).2
          (wilsonWeight_pos β P (e.symm uv)).le (sq_nonneg _))
  have hInt_W_prod : Integrable
      (fun uv : SU2 × ({l : lat.L // l ≠ l0} → SU2) => wilsonWeight β P (e.symm uv))
      (su2HaarOnSU2.prod μ_rest) :=
    Integrable.of_bound ((measurable_wilsonWeight β P).comp e.symm.measurable).aestronglyMeasurable
      (Real.exp (|β| * (P.card : ℝ)))
      (Filter.Eventually.of_forall fun uv => by
        rw [Real.norm_eq_abs, abs_of_pos (wilsonWeight_pos β P (e.symm uv))]
        exact (wilsonWeight_pos_and_bounded β P (e.symm uv)).2)
  have hW_split : ∀ (u : SU2) (v : {l : lat.L // l ≠ l0} → SU2),
      wilsonWeight β P (e.symm (u, v)) =
        Real.exp (β * SU2.inner4 u (stapleSum l0 P_inc (e.symm (SU2.one, v)))) *
          wilsonWeight β P_rest (e.symm (SU2.one, v)) := by
    intro u v
    rw [wilsonWeight_eq_incident_mul_disjoint β l0 P (e.symm (u, v))]
    congr 1
    · unfold wilsonWeight wilsonAction
      congr 2
      have hsum :
          ∑ q ∈ P_inc, SU2.halfTr (plaqHolonomy (e.symm (u, v)) q) =
            ∑ q ∈ P_inc, SU2.inner4 u (plaqStapleVec l0 (e.symm (u, v)) q) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have h1 := halfTr_plaqHolonomy_eq_inner4 l0 (e.symm (u, v)) q (hinc q hq)
        have hl0 : e.symm (u, v) l0 = u := by simp [e, piSplitAtLink]
        rwa [hl0] at h1
      rw [hsum]
      have hupd : stapleSum l0 P_inc (e.symm (u, v)) = stapleSum l0 P_inc (e.symm (SU2.one, v)) := by
        rw [piSplitAtLink_symm_eq_update l0 u v]
        exact stapleSum_update_eq l0 u P_inc (e.symm (SU2.one, v)) hinc
      rw [← hupd]
      unfold SU2.inner4 stapleSum
      simp only [Finset.mul_sum, Finset.sum_add_distrib]
    · unfold wilsonWeight
      congr 2
      rw [piSplitAtLink_symm_eq_update l0 u v]
      exact wilsonAction_update_eq_of_disjoint l0 u P_rest (e.symm (SU2.one, v)) hrest
  have hNum_ge : C * wilsonZ μ β P ≤ ∫ U, F U ∂μ := by
    have hLHS :
        ∫ U, F U ∂μ = ∫ v, (∫ u, F (e.symm (u, v)) ∂su2HaarOnSU2) ∂μ_rest := by
      dsimp only [μ]
      rw [← map_piSplitAtLink_symm l0 su2HaarOnSU2,
        integral_map e.symm.measurable.aemeasurable hF_meas.aestronglyMeasurable,
        integral_prod_symm _ hInt_F_prod]
    have hRHS :
        wilsonZ μ β P = ∫ v, (∫ u, wilsonWeight β P (e.symm (u, v)) ∂su2HaarOnSU2) ∂μ_rest := by
      unfold wilsonZ
      dsimp only [μ]
      rw [← map_piSplitAtLink_symm l0 su2HaarOnSU2,
        integral_map e.symm.measurable.aemeasurable (measurable_wilsonWeight β P).aestronglyMeasurable,
        integral_prod_symm _ hInt_W_prod]
    rw [hLHS, hRHS, ← integral_const_mul]
    refine integral_mono ((hInt_W_prod.integral_prod_right).const_mul C)
      hInt_F_prod.integral_prod_right fun v => ?_
    let w := stapleSum l0 P_inc (e.symm (SU2.one, v))
    let s₀ := plaqRestOnOtherLinks l0 p v
    let W_rest := wilsonWeight β P_rest (e.symm (SU2.one, v))
    have hW_rest_pos : 0 < W_rest := wilsonWeight_pos β P_rest (e.symm (SU2.one, v))
    have hF_v :
        ∫ u, F (e.symm (u, v)) ∂su2HaarOnSU2 =
          (∫ u, (SU2.halfTr (SU2.mul u s₀) - m) ^ 2 *
            Real.exp (β * SU2.inner4 u w) ∂su2HaarOnSU2) * W_rest := by
      have hpt :
          (fun u : SU2 => F (e.symm (u, v))) =
            fun u => ((SU2.halfTr (SU2.mul u s₀) - m) ^ 2 *
              Real.exp (β * SU2.inner4 u w)) * W_rest := by
        funext u
        simp only [F, w, s₀, W_rest]
        rw [halfTr_plaqHolonomy_piSplitAtLink l0 p honce u v, hW_split u v]
        ring
      rw [hpt, integral_mul_const]
    have hW_v :
        ∫ u, wilsonWeight β P (e.symm (u, v)) ∂su2HaarOnSU2 =
          (∫ u, Real.exp (β * SU2.inner4 u w) ∂su2HaarOnSU2) * W_rest := by
      have hpt :
          (fun u : SU2 => wilsonWeight β P (e.symm (u, v))) =
            fun u => Real.exp (β * SU2.inner4 u w) * W_rest := by
        funext u
        exact hW_split u v
      rw [hpt, integral_mul_const]
    rw [hF_v, hW_v, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hW_rest_pos.le
    have hR_le : vec4Norm w ≤ (P_inc.card : ℝ) :=
      vec4Norm_stapleSum_le_card l0 P_inc (e.symm (SU2.one, v))
    have hC_le : C ≤ 1 / (4 * (|β| * vec4Norm w + 2) ^ 2) := by
      dsimp only [C]
      have hw_nn : 0 ≤ vec4Norm w := Real.sqrt_nonneg _
      have h1 : |β| * vec4Norm w + 2 ≤ |β| * (P_inc.card : ℝ) + 2 := by
        nlinarith [abs_nonneg β]
      have h2 : 0 < 4 * (|β| * vec4Norm w + 2) ^ 2 := by positivity
      have h3 : 0 ≤ |β| * vec4Norm w + 2 := by positivity
      exact one_div_le_one_div_of_le h2 (by nlinarith)
    have hexp_nn : 0 ≤ ∫ u : SU2, Real.exp (β * SU2.inner4 u w) ∂su2HaarOnSU2 :=
      integral_nonneg fun u => (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_right hC_le hexp_nn).trans
      (su2HaarOnSU2_staple_centered_sq_ge_inv_sq β w s₀ m)
  rw [wilsonPlaqCov_self_eq_var]
  unfold wilsonExpect
  have hdiv := mul_le_mul_of_nonneg_left hNum_ge (inv_pos.mpr hZpos).le
  have hcancel : (wilsonZ μ β P)⁻¹ * (C * wilsonZ μ β P) = C := by
    rw [mul_comm ((wilsonZ μ β P)⁻¹), mul_assoc, mul_inv_cancel₀ hZpos.ne', mul_one]
  rwa [hcancel] at hdiv

/-- **Theorem 2 (`wilsonPlaqCov_4d_volume_uniform_poly_lower_bound`):**
    On ANY 4D hypercubic lattice (where link `l0` touches at most `6` simple plaquettes
    in `P`), the physical `SU(2)` Wilson connected plaquette variance satisfies the
    **exact volume-uniform all-coupling polynomial lower bound**
    `1 / (16 * (1 + 3 * |β|)²) ≤ wilsonPlaqCov lat β P p p`
    for EVERY finite 4D lattice volume `|Λ|` and EVERY real coupling `β : ℝ`! -/
theorem wilsonPlaqCov_4d_volume_uniform_poly_lower_bound (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst)) (p : Plaq lat.src lat.dst)
    (l0 : lat.L) (honce : PlaqContainsOnce l0 p)
    (hinc : letI := lat.decEqL; ∀ q ∈ incidentPlaqs l0 P, PlaqContainsOnce l0 q)
    (hdeg : letI := lat.decEqL; (incidentPlaqs l0 P).card ≤ 6) :
    1 / (16 * (1 + 3 * |β|) ^ 2) ≤ wilsonPlaqCov lat β P p p := by
  letI := lat.decEqL
  have hcard : ((incidentPlaqs l0 P).card : ℝ) ≤ 6 := by exact_mod_cast hdeg
  have h1 : 1 / (16 * (1 + 3 * |β|) ^ 2) ≤
      1 / (4 * (|β| * ((incidentPlaqs l0 P).card : ℝ) + 2) ^ 2) := by
    have hpos : 0 < 4 * (|β| * ((incidentPlaqs l0 P).card : ℝ) + 2) ^ 2 := by positivity
    refine one_div_le_one_div_of_le hpos ?_
    have hle : |β| * ((incidentPlaqs l0 P).card : ℝ) + 2 ≤ 2 * (1 + 3 * |β|) := by
      nlinarith [abs_nonneg β]
    have hnn : 0 ≤ |β| * ((incidentPlaqs l0 P).card : ℝ) + 2 := by positivity
    nlinarith
  exact h1.trans (wilsonPlaqCov_self_ge_poly_incident_card lat β P p l0 honce hinc)

/-- **Strict Exponential Superiority Over the Previous Bound:**
    For every `1 ≤ |β|`, the polynomial bound `1 / (16 * (1 + 3 * |β|)²)` strictly exceeds
    the previous exponential bound `(1 / 4) * Real.exp (-12 * |β|)`. -/
theorem poly_lower_bound_gt_exp_lower_bound {β : ℝ} (hβ : 1 ≤ |β|) :
    (1 / 4 : ℝ) * Real.exp (-12 * |β|) < 1 / (16 * (1 + 3 * |β|) ^ 2) := by
  set x := |β|
  have hx : 1 ≤ x := hβ
  have hexp_ge : 1 + 12 * x + (12 * x) ^ 2 / 2 + (12 * x) ^ 3 / 6 ≤ Real.exp (12 * x) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 12 * x) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at hsum
    linarith
  have hstrict : 4 * (1 + 3 * x) ^ 2 < Real.exp (12 * x) := by
    have hpoly : 4 * (1 + 3 * x) ^ 2 < 1 + 12 * x + (12 * x) ^ 2 / 2 + (12 * x) ^ 3 / 6 := by
      nlinarith [sq_nonneg (x - 1)]
    linarith
  have hden_pos : 0 < 16 * (1 + 3 * x) ^ 2 := by positivity
  have hexp_neg : Real.exp (-12 * x) = (Real.exp (12 * x))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp_neg]
  have h1 : (1 / 4 : ℝ) * (Real.exp (12 * x))⁻¹ = 1 / (4 * Real.exp (12 * x)) := by
    field_simp [(Real.exp_pos (12 * x)).ne']
  rw [h1]
  exact one_div_lt_one_div_of_lt hden_pos (by linarith)

end VolumeUniformPolynomialVariance

-- ============================================================================
-- Part 4: Infinite-Volume Persistence & Continuum-Limit (`β → ∞`) Survival
--         of the Renormalized Plaquette Energy Excited-Sector Weight in `OSHilbert`
-- ============================================================================

section InfiniteVolumeAndContinuumSurvival

/-- **Theorem 3 (`infinite_vol_wilson_plaq_var_poly_all_beta`):**
    Upgrades `infinite_vol_wilson_plaq_var_pos_all_beta` to the exact polynomial lower bound
    `1 / (16 * (1 + 3 * |β|)²) ≤ ω_β i_p2 - (ω_β i_p)²` at every real coupling `β : ℝ`. -/
theorem infinite_vol_wilson_plaq_var_poly_all_beta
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
    1 / (16 * (1 + 3 * |β|) ^ 2) ≤ ω_β i_p2 - (ω_β i_p) ^ 2 ∧
      0 < ω_β i_p2 - (ω_β i_p) ^ 2 := by
  have hLim :
      Tendsto
        (fun k =>
          finiteVolWilsonExpect (lat (φ k)) β (obs i_p2 (φ k)) -
            (finiteVolWilsonExpect (lat (φ k)) β (obs i_p (φ k))) ^ 2)
        atTop (nhds (ω_β i_p2 - (ω_β i_p) ^ 2)) :=
    (hConv i_p2).sub ((hConv i_p).pow 2)
  have hEv : ∀ᶠ k in atTop,
      1 / (16 * (1 + 3 * |β|) ^ 2) ≤
        finiteVolWilsonExpect (lat (φ k)) β (obs i_p2 (φ k)) -
          (finiteVolWilsonExpect (lat (φ k)) β (obs i_p (φ k))) ^ 2 := by
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun k hk => ?_⟩
    have hkn : N₀ ≤ φ k := hk.trans (hφ.id_le k)
    rcases hPlaq (φ k) hkn with ⟨p, l0, honce, hinc, hdeg, hp, hp2⟩
    have hbound := wilsonPlaqCov_4d_volume_uniform_poly_lower_bound (lat (φ k)) β
      (lat (φ k)).plaqs p l0 honce hinc hdeg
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
  have hge : 1 / (16 * (1 + 3 * |β|) ^ 2) ≤ ω_β i_p2 - (ω_β i_p) ^ 2 :=
    ge_of_tendsto hLim hEv
  have hpos : (0 : ℝ) < 1 / (16 * (1 + 3 * |β|) ^ 2) := by positivity
  exact ⟨hge, lt_of_lt_of_le hpos hge⟩

/-- **Theorem 4 (`infinite_vol_renormalized_plaq_energy_os_norm_sq_uniform_all_beta` —
    Continuum-Limit `β → ∞` Survival of Renormalized Plaquette Energy Excited-Sector Weight):**
    In the infinite-volume Osterwalder–Schrader Hilbert space
    `OSHilbert (continuumOSForm pair ω_β hSymm hRP)`, the vacuum-orthogonal centered
    renormalized plaquette energy vector `ψ_ren := β • (Φ_p - ω_β i_p • Ω)` satisfies:
    1. Exact vacuum orthogonality: `⟪ψ_ren, Ω⟫ = 0`.
    2. All-coupling lower bound: `β ^ 2 / (16 * (1 + 3 * |β|) ^ 2) ≤ ‖ψ_ren‖ ^ 2` for every `β : ℝ`.
    3. Uniform weak-coupling / continuum-limit survival: for every `1 ≤ |β|` (including along
       ANY continuum-limit trajectory `β(a_n) → ∞`), `(1 / 256 : ℝ) ≤ ‖ψ_ren‖ ^ 2` uniformly in
       BOTH 4D lattice volume `|Λ| → ∞` AND weak coupling `β → ∞`!
    Scope: the statement is at fixed `β`; `ω_β` is a supplied subsequential limit (`hConv`)
    and `hSymm`/`hRP` are hypotheses on the abstract pairing. No continuum limit is taken. -/
theorem infinite_vol_renormalized_plaq_energy_os_norm_sq_uniform_all_beta
    {ι : Type*} (pair : ι → ι → ι)
    (lat : ℕ → FiniteLattice)
    (obs : ι → (∀ n : ℕ, ((lat n).L → SU2) → ℝ))
    (β : ℝ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ω_β : ι → ℝ}
    (hConv : ∀ i, Tendsto (fun k => finiteVolWilsonExpect (lat (φ k)) β (obs i (φ k)))
      atTop (nhds (ω_β i)))
    (hSymm : ∀ n i j,
      finiteVolWilsonExpect (lat n) β (obs (pair i j) n) =
        finiteVolWilsonExpect (lat n) β (obs (pair j i) n))
    (hRP : ∀ n (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        finiteVolWilsonExpect (lat n) β (obs (pair i j) n))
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
    let h := infinite_vol_reflection_positive pair lat obs β hConv hSymm hRP
    let F := continuumOSForm pair ω_β h.1 h.2
    let Ω := osToHilbert F (osMk F (Finsupp.single i_1 1))
    let Φ_p := osToHilbert F (osMk F (Finsupp.single i_p 1))
    let ψ_ren := β • (Φ_p - ω_β i_p • Ω)
    ⟪ψ_ren, Ω⟫ = 0 ∧
      β ^ 2 / (16 * (1 + 3 * |β|) ^ 2) ≤ ‖ψ_ren‖ ^ 2 ∧
      (1 ≤ |β| → (1 / 256 : ℝ) ≤ ‖ψ_ren‖ ^ 2) := by
  dsimp only
  set h := infinite_vol_reflection_positive pair lat obs β hConv hSymm hRP
  set F := continuumOSForm pair ω_β h.1 h.2
  set Ω := osToHilbert F (osMk F (Finsupp.single i_1 1))
  set Φ_p := osToHilbert F (osMk F (Finsupp.single i_p 1))
  set ψ_exc := Φ_p - ω_β i_p • Ω
  set ψ_ren := β • ψ_exc
  have hω1 : ω_β i_1 = 1 := infinite_vol_normalization lat obs β hφ hConv i_1 hOne
  have hΩΩ : ⟪Ω, Ω⟫ = 1 := by
    have h11 := continuumOSHilbert_inner_single pair ω_β h.1 h.2 i_1 i_1
    rw [hPair11, hω1] at h11
    exact h11
  have hPΩ : ⟪Φ_p, Ω⟫ = ω_β i_p := by
    have hp1 := continuumOSHilbert_inner_single pair ω_β h.1 h.2 i_p i_1
    rw [hPairP1] at hp1
    exact hp1
  have hΩP : ⟪Ω, Φ_p⟫ = ω_β i_p := by
    rw [real_inner_comm, hPΩ]
  have hPP : ⟪Φ_p, Φ_p⟫ = ω_β i_p2 := by
    have hpp := continuumOSHilbert_inner_single pair ω_β h.1 h.2 i_p i_p
    rw [hPairPP] at hpp
    exact hpp
  have horth_exc : ⟪ψ_exc, Ω⟫ = 0 := by
    simp only [ψ_exc, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hPΩ, hΩΩ]
    ring
  have horth : ⟪ψ_ren, Ω⟫ = 0 := by
    simp only [ψ_ren, inner_smul_left, RCLike.conj_to_real, horth_exc, mul_zero]
  have hnorm_exc : ‖ψ_exc‖ ^ 2 = ω_β i_p2 - (ω_β i_p) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [ψ_exc, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hPP, hPΩ, hΩP, hΩΩ]
    ring
  have hnorm_ren : ‖ψ_ren‖ ^ 2 = β ^ 2 * (ω_β i_p2 - (ω_β i_p) ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [ψ_ren, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hnorm_exc]
    ring
  obtain ⟨hge, _⟩ :=
    infinite_vol_wilson_plaq_var_poly_all_beta lat obs β hφ hConv i_p i_p2 hPlaq
  have hall : β ^ 2 / (16 * (1 + 3 * |β|) ^ 2) ≤ ‖ψ_ren‖ ^ 2 := by
    rw [hnorm_ren]
    have hmul := mul_le_mul_of_nonneg_left hge (sq_nonneg β)
    simpa only [mul_one_div] using hmul
  refine ⟨horth, hall, fun hβ => ?_⟩
  refine le_trans ?_ hall
  have hden_pos : 0 < 16 * (1 + 3 * |β|) ^ 2 := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 256) hden_pos]
  have hsq : |β| ^ 2 = β ^ 2 := sq_abs β
  nlinarith [hsq]

end InfiniteVolumeAndContinuumSurvival

end MathIR.YM.SU2WilsonAllCouplingPolynomialVariance
