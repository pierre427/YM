/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.Techniques.BlockDynamicsGap
import MathIR.YM.SU2MultiShellNestedDLRScreeningBridge
import MathIR.YM.SU2AnisotropicGershgorinCoarseBlockScreeningBridge

/-!
# Martinelli Overlap-Averaging & Multiscale Uniform Poincaré Bridge on Measurable `SU(2)` Configs (Wall 2, Wave 6)

Mines `MathIR.Techniques.BlockDynamicsGap` (`two_block`, `split_average`, `mlConst`,
`mlConst_le_exp`, `multiscale_poincare`, `multiscale_uniform_poincare`) and lifts the core
Martinelli two-block approximate tensorization and multiscale uniform Poincaré recursion from
finite-state `PosProb (Cfg S)` to **general measurable probability spaces `(Ω, μ)`** (including
`Ω := Link d s N → SU2` with `specKR β v R e` and `condLaw5 β v`), wiring directly into Wave 4's
`SU2MultiShellNestedDLRScreeningBridge` and Wave 5's
`SU2AnisotropicGershgorinCoarseBlockScreeningBridge`:

1. **Measurable Two-Block Approximate Tensorization in `L²(μ)` (Section 1):**
   - `variance_sub_eq_integral_sq_sub`: exact Law of Total Variance identity
     `variance f μ - variance a μ = ∫ ω, (f ω - a ω)^2 ∂μ` for any `L²(μ)` orthogonal projection
     `a = E_A[f]` (`∫ a = ∫ f`, `∫ f * a = ∫ a^2`).
   - `two_block_approx_tensorization_measure`: for any probability measure `μ` on any
     `[MeasurableSpace Ω]`, `f, a, b ∈ L²(μ)` with `a = E_A[f]`, `b = E_B[f]` (`L²` projections)
     and `|covariance a b μ| ≤ ε * √(variance a μ) * √(variance b μ)` (`0 ≤ ε < 1`):
       `variance f μ ≤ (1 - ε)⁻¹ * ((variance f μ - variance a μ) + (variance f μ - variance b μ))`
     (equivalently `variance f μ ≤ (1 - ε)⁻¹ * (∫ (f - a)^2 ∂μ + ∫ (f - b)^2 ∂μ)`).
   - `decorrelated_of_opNorm_measure`: proves `L²` operator-norm mixing
     `variance w μ ≤ ε^2 * variance b μ` implies `|covariance a b μ| ≤ ε * √(variance a μ) * √(variance b μ)`
     on any measurable probability space `(Ω, μ)`.

2. **Measurable Overlap-Averaging (`split_average_measure`) & Multiscale Uniform Poincaré
   (`multiscale_poincare_measure` / `multiscale_uniform_poincare_measure`) (Section 2):**
   - `MeasurableBlockVarianceSystem`: abstracts a family of nonnegative local conditional
     variances `locVar`, conditional expectations `condExp`, and single-site variances `siteVar`
     on an arbitrary measurable configuration space `Ω` (no `Fintype Ω` required!).
   - `split_average_measure`: Martinelli's `k`-split disjoint-overlap averaging step, yielding
     uniform Poincaré constant `(1 - ε)⁻¹ * (1 + 1 / k) * c`.
   - `multiscale_poincare_measure` & `multiscale_uniform_poincare_measure`: inductive Martinelli
     recursion reusing `BlockDynamicsGap.mlConst` and `BlockDynamicsGap.mlConst_le_exp`, proving
     that `0 ≤ ε_m ≤ 1/2` and `∑_{m < n} (2 * ε_m + 1 / k_m) ≤ Ssum` yield a **volume-uniform**
     Poincaré constant `c0 * Real.exp Ssum` (hence strictly positive spectral gap
     `(c0 * Real.exp Ssum)⁻¹ > 0`) uniformly across ALL scales `n : ℕ`!

3. **Exact `SU(2)` `specKR` Wiring to Wave 4 `k`-Shell Screening & Wave 5 Anisotropic Gershgorin (Section 3):**
   - `specKR_nested_region_mean_eq`: connects `SU2MultiShellNestedDLRScreeningBridge.integral_specKR_nested_region`
     to the exact mean-preservation hypothesis of `two_block_approx_tensorization_measure` on
     `specKR β v R₂ e`.
   - `kshell_geometric_overlap_summable_bound`: proves that feeding Wave 4's geometric `k`-shell
     screening `ε_m = ((1/4) * β * D)^(m + k₀ + 1) * osc_f` (for `0 ≤ β < 4 / D`, `r := (1/4) * β * D < 1`)
     with dyadic splits `k_m = 2^(m + 1)` into Martinelli's sum gives the explicit finite uniform
     bound `∑_{m < n} (2 * ε_m + 1 / k_m) ≤ 1 / (1 - r) + 1` for EVERY `n : ℕ`!
   - `martinelli_multiscale_with_anisotropic_gershgorin_and_gateC_master`: unifies the measurable
     Martinelli uniform multiscale Poincaré gap, Wave 4's `k`-shell geometric overlap summability,
     Wave 5's anisotropic two-zone coarse-block spectral gap (`c_ib^2 < lam_int * (lam_bdy - κ_ext)`),
     the `4×` non-Abelian `SU(2)` Haar commutator suppression, and the `0 < β_IR < 1/7` IR anchor.

## `what_it_does_not_establish` (Gate-C Honesty)

- Martinelli overlap-averaging (`two_block_approx_tensorization_measure`, `split_average_measure`,
  `multiscale_uniform_poincare_measure`) is an **Abelian-blind** multiscale functional-analytic
  engine: it applies identically to Abelian 4D `U(1)` and non-Abelian 4D `SU(2)`.
- Discharging bare-measure `L²` overlap mixing `ε_m ≤ 1/2` with `∑ ε_m < ∞` across the
  intermediate-coupling canyon `β ∈ [1.5, 15]` (past 4D `U(1)`'s Coulomb transition `β_c ≈ 1.01`)
  still requires genuinely non-Abelian `SU(2) ≠ U(1)` input.
- This module does not establish the unconditional continuum 4D Yang–Mills mass gap or close Wall 1.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Topology

namespace MathIR.YM.SU2MartinelliBlockDynamicsPoincareBridge

open MathIR.Techniques.BlockDynamicsGap (mlConst mlConst_le_exp)
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.LQG.BFTheoryAndPonzanoRegge (chiJ)
open MathIR.YM.SU2HaarWeylPushforward (halfReTr su2Haar)
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage15
open MathIR.YM.BalabanBulkExteriorScreeningBridge
open MathIR.YM.BalabanOttoReznikoffToRS7Bridge
open MathIR.YM.BalabanRS7ToGroundedMassGapBridge
open MathIR.YM.GroundedMassGapTop
open MathIR.YM.SU2AsymptoticFreedomMassScaling
open MathIR.YM.SU2LQGNonAbelianCommutatorAndSubdivisionBridge
open MathIR.YM.SU2MultiShellNestedDLRScreeningBridge
open MathIR.YM.SU2AnisotropicGershgorinCoarseBlockScreeningBridge
open MathIR.YM.SU2WilsonMeasureAndGauge

-- ============================================================================
-- Section 1: Measurable Two-Block Approximate Tensorization in `L²(μ)`
-- ============================================================================

section MeasurableTwoBlock

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Exact Law of Total Variance Identity for an `L²(μ)` Orthogonal Projection:**
    If `f, a ∈ L²(μ)` satisfy `∫ a ∂μ = ∫ f ∂μ` and `∫ f * a ∂μ = ∫ a² ∂μ`, then
      `variance f μ - variance a μ = ∫ ω, (f ω - a ω) ^ 2 ∂μ`. -/
theorem variance_sub_eq_integral_sq_sub (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f a : Ω → ℝ) (hf : MemLp f 2 μ) (ha : MemLp a 2 μ)
    (hmean : ∫ ω, a ω ∂μ = ∫ ω, f ω ∂μ)
    (hproj : ∫ ω, f ω * a ω ∂μ = ∫ ω, a ω ^ 2 ∂μ) :
    variance f μ - variance a μ = ∫ ω, (f ω - a ω) ^ 2 ∂μ := by
  have hvf : variance f μ = (∫ ω, f ω ^ 2 ∂μ) - (∫ ω, f ω ∂μ) ^ 2 :=
    variance_eq_sub hf
  have hva : variance a μ = (∫ ω, a ω ^ 2 ∂μ) - (∫ ω, a ω ∂μ) ^ 2 :=
    variance_eq_sub ha
  have hf2 : Integrable (fun ω => f ω ^ 2) μ := hf.integrable_sq
  have ha2 : Integrable (fun ω => a ω ^ 2) μ := ha.integrable_sq
  have hfa : Integrable (fun ω => f ω * a ω) μ := hf.integrable_mul ha
  have hpt : (fun ω => (f ω - a ω) ^ 2) = fun ω => (f ω ^ 2 - 2 * (f ω * a ω)) + a ω ^ 2 := by
    funext ω; ring
  have h1 : ∫ ω, (f ω - a ω) ^ 2 ∂μ =
      (∫ ω, f ω ^ 2 ∂μ) - 2 * (∫ ω, f ω * a ω ∂μ) + ∫ ω, a ω ^ 2 ∂μ := by
    rw [hpt, integral_add (f := fun ω => f ω ^ 2 - 2 * (f ω * a ω)) (g := fun ω => a ω ^ 2)
        (hf2.sub (hfa.const_mul 2)) ha2,
      integral_sub (f := fun ω => f ω ^ 2) (g := fun ω => 2 * (f ω * a ω))
        hf2 (hfa.const_mul 2),
      integral_const_mul]
  rw [hvf, hva, hmean, h1, hproj]
  ring

/-- Cauchy–Schwarz for covariance on any measurable probability space:
    `(covariance X Y μ) ^ 2 ≤ variance X μ * variance Y μ`. -/
private theorem covariance_sq_le_mul_variance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    covariance X Y μ ^ 2 ≤ variance X μ * variance Y μ := by
  have hXc : MemLp (fun ω => X ω - ∫ x, X x ∂μ) 2 μ := hX.sub (memLp_const _)
  have hYc : MemLp (fun ω => Y ω - ∫ x, Y x ∂μ) 2 μ := hY.sub (memLp_const _)
  have hA : Integrable (fun ω => (X ω - ∫ x, X x ∂μ) ^ 2) μ := hXc.integrable_sq
  have hB : Integrable (fun ω => (Y ω - ∫ x, Y x ∂μ) ^ 2) μ := hYc.integrable_sq
  have hAB : Integrable (fun ω => (X ω - ∫ x, X x ∂μ) * (Y ω - ∫ x, Y x ∂μ)) μ :=
    hXc.integrable_mul hYc
  have hVX : variance X μ = ∫ ω, (X ω - ∫ x, X x ∂μ) ^ 2 ∂μ := by
    have h1 : variance X μ = (∫ ω, X ω ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2 := variance_eq_sub hX
    have hX2 := hX.integrable_sq
    have hXi := hX.integrable one_le_two
    have hpt : (fun ω => (X ω - ∫ x, X x ∂μ) ^ 2) =
        fun ω => (X ω ^ 2 - (2 * ∫ x, X x ∂μ) * X ω) + (∫ x, X x ∂μ) ^ 2 := by funext ω; ring
    rw [h1, hpt,
      integral_add (f := fun ω => X ω ^ 2 - (2 * ∫ x, X x ∂μ) * X ω)
        (g := fun _ => (∫ x, X x ∂μ) ^ 2) (hX2.sub (hXi.const_mul _)) (integrable_const _),
      integral_sub (f := fun ω => X ω ^ 2) (g := fun ω => (2 * ∫ x, X x ∂μ) * X ω)
        hX2 (hXi.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  have hVY : variance Y μ = ∫ ω, (Y ω - ∫ x, Y x ∂μ) ^ 2 ∂μ := by
    have h1 : variance Y μ = (∫ ω, Y ω ^ 2 ∂μ) - (∫ ω, Y ω ∂μ) ^ 2 := variance_eq_sub hY
    have hY2 := hY.integrable_sq
    have hYi := hY.integrable one_le_two
    have hpt : (fun ω => (Y ω - ∫ x, Y x ∂μ) ^ 2) =
        fun ω => (Y ω ^ 2 - (2 * ∫ x, Y x ∂μ) * Y ω) + (∫ x, Y x ∂μ) ^ 2 := by funext ω; ring
    rw [h1, hpt,
      integral_add (f := fun ω => Y ω ^ 2 - (2 * ∫ x, Y x ∂μ) * Y ω)
        (g := fun _ => (∫ x, Y x ∂μ) ^ 2) (hY2.sub (hYi.const_mul _)) (integrable_const _),
      integral_sub (f := fun ω => Y ω ^ 2) (g := fun ω => (2 * ∫ x, Y x ∂μ) * Y ω)
        hY2 (hYi.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  have hC : covariance X Y μ = ∫ ω, (X ω - ∫ x, X x ∂μ) * (Y ω - ∫ x, Y x ∂μ) ∂μ := by
    have h1 : covariance X Y μ = (∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) :=
      covariance_eq_sub hX hY
    have hXY := hX.integrable_mul hY
    have hXi := hX.integrable one_le_two
    have hYi := hY.integrable one_le_two
    have hpt : (fun ω => (X ω - ∫ x, X x ∂μ) * (Y ω - ∫ x, Y x ∂μ)) =
        fun ω => ((X ω * Y ω - (∫ x, Y x ∂μ) * X ω) - (∫ x, X x ∂μ) * Y ω) +
          (∫ x, X x ∂μ) * (∫ x, Y x ∂μ) := by funext ω; ring
    rw [h1, hpt,
      integral_add (f := fun ω => (X ω * Y ω - (∫ x, Y x ∂μ) * X ω) - (∫ x, X x ∂μ) * Y ω)
        (g := fun _ => (∫ x, X x ∂μ) * (∫ x, Y x ∂μ))
        ((hXY.sub (hXi.const_mul _)).sub (hYi.const_mul _)) (integrable_const _),
      integral_sub (f := fun ω => X ω * Y ω - (∫ x, Y x ∂μ) * X ω)
        (g := fun ω => (∫ x, X x ∂μ) * Y ω) (hXY.sub (hXi.const_mul _)) (hYi.const_mul _),
      integral_sub (f := fun ω => X ω * Y ω) (g := fun ω => (∫ x, Y x ∂μ) * X ω)
        hXY (hXi.const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  rw [hC, hVX, hVY]
  set A_q := ∫ ω, (X ω - ∫ x, X x ∂μ) ^ 2 ∂μ
  set B_q := ∫ ω, (Y ω - ∫ x, Y x ∂μ) ^ 2 ∂μ
  set C_q := ∫ ω, (X ω - ∫ x, X x ∂μ) * (Y ω - ∫ x, Y x ∂μ) ∂μ
  have hexp : ∀ t : ℝ, 0 ≤ A_q + 2 * t * C_q + t ^ 2 * B_q := fun t => by
    have hq : 0 ≤ ∫ ω, ((X ω - ∫ x, X x ∂μ) + t * (Y ω - ∫ x, Y x ∂μ)) ^ 2 ∂μ :=
      integral_nonneg fun ω => sq_nonneg _
    have hpt : (fun ω => ((X ω - ∫ x, X x ∂μ) + t * (Y ω - ∫ x, Y x ∂μ)) ^ 2) =
        fun ω => ((X ω - ∫ x, X x ∂μ) ^ 2 +
          (2 * t) * ((X ω - ∫ x, X x ∂μ) * (Y ω - ∫ x, Y x ∂μ))) +
          (t ^ 2) * (Y ω - ∫ x, Y x ∂μ) ^ 2 := by funext ω; ring
    have heq : ∫ ω, ((X ω - ∫ x, X x ∂μ) + t * (Y ω - ∫ x, Y x ∂μ)) ^ 2 ∂μ =
        A_q + 2 * t * C_q + t ^ 2 * B_q := by
      rw [hpt,
        integral_add
          (f := fun ω => (X ω - ∫ x, X x ∂μ) ^ 2 +
            (2 * t) * ((X ω - ∫ x, X x ∂μ) * (Y ω - ∫ x, Y x ∂μ)))
          (g := fun ω => (t ^ 2) * (Y ω - ∫ x, Y x ∂μ) ^ 2)
          (hA.add (hAB.const_mul (2 * t))) (hB.const_mul (t ^ 2)),
        integral_add (f := fun ω => (X ω - ∫ x, X x ∂μ) ^ 2)
          (g := fun ω => (2 * t) * ((X ω - ∫ x, X x ∂μ) * (Y ω - ∫ x, Y x ∂μ)))
          hA (hAB.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    linarith
  have hB0 : 0 ≤ B_q := integral_nonneg fun ω => sq_nonneg _
  rcases hB0.eq_or_lt with hBz | hBp
  · have hC0 : C_q = 0 := by
      by_contra hne
      have ht := hexp (-(A_q + 1) / (2 * C_q))
      rw [← hBz] at ht
      have h2ne : 2 * C_q ≠ 0 := mul_ne_zero two_ne_zero hne
      have : 2 * (-(A_q + 1) / (2 * C_q)) * C_q = -(A_q + 1) := by field_simp
      linarith
    rw [hC0, ← hBz]; norm_num
  · have ht := hexp (-C_q / B_q)
    have hBne : B_q ≠ 0 := hBp.ne'
    have hmul : 0 ≤ B_q * (A_q + 2 * (-C_q / B_q) * C_q + (-C_q / B_q) ^ 2 * B_q) :=
      mul_nonneg hBp.le ht
    have halg : B_q * (A_q + 2 * (-C_q / B_q) * C_q + (-C_q / B_q) ^ 2 * B_q) =
        A_q * B_q - C_q ^ 2 := by field_simp; ring
    linarith

/-- **Measurable Two-Block Approximate Tensorization (`L²(μ)` Lift of `BlockDynamicsGap.two_block`):**
    On ANY measurable probability space `(Ω, μ)`, let `f, a, b ∈ L²(μ)` where `a = E_A[f]` and
    `b = E_B[f]` satisfy the `L²` conditional-expectation projection identities
    (`∫ a = ∫ f`, `∫ b = ∫ f`, `∫ f * a = ∫ a²`, `∫ f * b = ∫ b²`) and `ε`-decorrelation
    `|covariance a b μ| ≤ ε * √(variance a μ) * √(variance b μ)` with `0 ≤ ε < 1`.
    Then:
      `variance f μ ≤ (1 - ε)⁻¹ * ((variance f μ - variance a μ) + (variance f μ - variance b μ))`
    and equivalently:
      `variance f μ ≤ (1 - ε)⁻¹ * ((∫ ω, (f ω - a ω) ^ 2 ∂μ) + (∫ ω, (f ω - b ω) ^ 2 ∂μ))`. -/
theorem two_block_approx_tensorization_measure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f a b : Ω → ℝ) (hf : MemLp f 2 μ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (ha_mean : ∫ ω, a ω ∂μ = ∫ ω, f ω ∂μ) (hb_mean : ∫ ω, b ω ∂μ = ∫ ω, f ω ∂μ)
    (ha_proj : ∫ ω, f ω * a ω ∂μ = ∫ ω, a ω ^ 2 ∂μ)
    (hb_proj : ∫ ω, f ω * b ω ∂μ = ∫ ω, b ω ^ 2 ∂μ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hdec : |covariance a b μ| ≤ ε * Real.sqrt (variance a μ) * Real.sqrt (variance b μ)) :
    variance f μ ≤ (1 - ε)⁻¹ * ((variance f μ - variance a μ) + (variance f μ - variance b μ)) ∧
    variance f μ ≤ (1 - ε)⁻¹ * ((∫ ω, (f ω - a ω) ^ 2 ∂μ) + ∫ ω, (f ω - b ω) ^ 2 ∂μ) := by
  have hab : MemLp (fun ω => a ω + b ω) 2 μ := ha.add hb
  have hVf : 0 ≤ variance f μ := variance_nonneg f μ
  have hVA : 0 ≤ variance a μ := variance_nonneg a μ
  have hVB : 0 ≤ variance b μ := variance_nonneg b μ
  have hva_sub : variance a μ = (∫ ω, a ω ^ 2 ∂μ) - (∫ ω, a ω ∂μ) ^ 2 := variance_eq_sub ha
  have hvb_sub : variance b μ = (∫ ω, b ω ^ 2 ∂μ) - (∫ ω, b ω ∂μ) ^ 2 := variance_eq_sub hb
  have hvab_sub : variance (fun ω => a ω + b ω) μ =
      (∫ ω, (a ω + b ω) ^ 2 ∂μ) - (∫ ω, (a ω + b ω) ∂μ) ^ 2 := variance_eq_sub hab
  have hkey1 : covariance f (fun ω => a ω + b ω) μ = variance a μ + variance b μ := by
    have h1 : covariance f (fun ω => a ω + b ω) μ =
        (∫ ω, f ω * (a ω + b ω) ∂μ) - (∫ ω, f ω ∂μ) * (∫ ω, (a ω + b ω) ∂μ) :=
      covariance_eq_sub hf hab
    have hfa_i : Integrable (fun ω => f ω * a ω) μ := hf.integrable_mul ha
    have hfb_i : Integrable (fun ω => f ω * b ω) μ := hf.integrable_mul hb
    have ha_i : Integrable a μ := ha.integrable one_le_two
    have hb_i : Integrable b μ := hb.integrable one_le_two
    have hmul : (fun ω => f ω * (a ω + b ω)) = fun ω => f ω * a ω + f ω * b ω := by
      funext ω; ring
    rw [h1, hmul, integral_add hfa_i hfb_i, integral_add ha_i hb_i,
      ha_proj, hb_proj, hva_sub, hvb_sub, ha_mean, hb_mean]
    ring
  have hkey2 : variance (fun ω => a ω + b ω) μ =
      variance a μ + variance b μ + 2 * covariance a b μ := by
    rw [hvab_sub, hva_sub, hvb_sub]
    have hcov_ab : covariance a b μ = (∫ ω, a ω * b ω ∂μ) - (∫ ω, a ω ∂μ) * (∫ ω, b ω ∂μ) :=
      covariance_eq_sub ha hb
    rw [hcov_ab]
    have ha2 : Integrable (fun ω => a ω ^ 2) μ := ha.integrable_sq
    have hb2 : Integrable (fun ω => b ω ^ 2) μ := hb.integrable_sq
    have hab_i : Integrable (fun ω => a ω * b ω) μ := ha.integrable_mul hb
    have ha_i : Integrable a μ := ha.integrable one_le_two
    have hb_i : Integrable b μ := hb.integrable one_le_two
    have hsq : (fun ω => (a ω + b ω) ^ 2) = fun ω => (a ω ^ 2 + 2 * (a ω * b ω)) + b ω ^ 2 := by
      funext ω; ring
    rw [hsq,
      integral_add (f := fun ω => a ω ^ 2 + 2 * (a ω * b ω)) (g := fun ω => b ω ^ 2)
        (ha2.add (hab_i.const_mul 2)) hb2,
      integral_add (f := fun ω => a ω ^ 2) (g := fun ω => 2 * (a ω * b ω))
        ha2 (hab_i.const_mul 2),
      integral_const_mul, integral_add ha_i hb_i]
    ring
  have hcs : covariance f (fun ω => a ω + b ω) μ ^ 2 ≤
      variance f μ * variance (fun ω => a ω + b ω) μ :=
    covariance_sq_le_mul_variance μ f (fun ω => a ω + b ω) hf hab
  rw [hkey1, hkey2] at hcs
  have hamgm : 2 * (Real.sqrt (variance a μ) * Real.sqrt (variance b μ)) ≤
      variance a μ + variance b μ := by
    nlinarith [sq_nonneg (Real.sqrt (variance a μ) - Real.sqrt (variance b μ)),
      Real.sq_sqrt hVA, Real.sq_sqrt hVB]
  have hc2 : 2 * covariance a b μ ≤ ε * (variance a μ + variance b μ) := by
    have h1 : covariance a b μ ≤ ε * (Real.sqrt (variance a μ) * Real.sqrt (variance b μ)) := by
      have := (abs_le.mp hdec).2
      linarith [mul_assoc ε (Real.sqrt (variance a μ)) (Real.sqrt (variance b μ))]
    nlinarith
  have hT : 0 ≤ variance a μ + variance b μ := add_nonneg hVA hVB
  have hTle : variance a μ + variance b μ ≤ (1 + ε) * variance f μ := by
    rcases hT.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have h1 : (variance a μ + variance b μ) * (variance a μ + variance b μ) ≤
          ((1 + ε) * variance f μ) * (variance a μ + variance b μ) := by
        have h2 : variance f μ * (variance a μ + variance b μ + 2 * covariance a b μ) ≤
            variance f μ * ((variance a μ + variance b μ) + ε * (variance a μ + variance b μ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hVf
        nlinarith
      exact le_of_mul_le_mul_right h1 hpos
  have hmain : variance f μ ≤
      (1 - ε)⁻¹ * ((variance f μ - variance a μ) + (variance f μ - variance b μ)) := by
    rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
    nlinarith
  refine ⟨hmain, ?_⟩
  rw [← variance_sub_eq_integral_sq_sub μ f a hf ha ha_mean ha_proj,
    ← variance_sub_eq_integral_sq_sub μ f b hf hb hb_mean hb_proj]
  exact hmain

/-- **Operator-Norm Mixing ⇒ `L²(μ)` Decorrelation on Any Measurable Probability Space:**
    If `w = E_A[E_B[f]] ∈ L²(μ)` satisfies `∫ a * w = ∫ a * b`, `∫ w = ∫ b`, and
    `variance w μ ≤ ε^2 * variance b μ` (`0 ≤ ε`), then
    `|covariance a b μ| ≤ ε * √(variance a μ) * √(variance b μ)`. -/
theorem decorrelated_of_opNorm_measure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b w : Ω → ℝ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (hw : MemLp w 2 μ)
    (h1 : ∫ ω, a ω * w ω ∂μ = ∫ ω, a ω * b ω ∂μ)
    (h2 : ∫ ω, w ω ∂μ = ∫ ω, b ω ∂μ)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hop : variance w μ ≤ ε ^ 2 * variance b μ) :
    |covariance a b μ| ≤ ε * Real.sqrt (variance a μ) * Real.sqrt (variance b μ) := by
  have hcov : covariance a b μ = covariance a w μ := by
    have hcb : covariance a b μ = (∫ ω, a ω * b ω ∂μ) - (∫ ω, a ω ∂μ) * (∫ ω, b ω ∂μ) :=
      covariance_eq_sub ha hb
    have hcw : covariance a w μ = (∫ ω, a ω * w ω ∂μ) - (∫ ω, a ω ∂μ) * (∫ ω, w ω ∂μ) :=
      covariance_eq_sub ha hw
    rw [hcb, hcw, h1, h2]
  rw [hcov]
  have hcs : covariance a w μ ^ 2 ≤ variance a μ * variance w μ :=
    covariance_sq_le_mul_variance μ a w ha hw
  have ha0 : 0 ≤ variance a μ := variance_nonneg a μ
  have habs : |covariance a w μ| ≤ Real.sqrt (variance a μ) * Real.sqrt (variance w μ) := by
    rw [← Real.sqrt_mul ha0, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs
  have hsw : Real.sqrt (variance w μ) ≤ ε * Real.sqrt (variance b μ) := by
    calc Real.sqrt (variance w μ) ≤ Real.sqrt (ε ^ 2 * variance b μ) := Real.sqrt_le_sqrt hop
      _ = ε * Real.sqrt (variance b μ) := by
          rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0]
  calc |covariance a w μ| ≤ Real.sqrt (variance a μ) * Real.sqrt (variance w μ) := habs
    _ ≤ Real.sqrt (variance a μ) * (ε * Real.sqrt (variance b μ)) :=
        mul_le_mul_of_nonneg_left hsw (Real.sqrt_nonneg _)
    _ = ε * Real.sqrt (variance a μ) * Real.sqrt (variance b μ) := by ring

end MeasurableTwoBlock

-- ============================================================================
-- Section 2: Measurable Overlap-Averaging & Multiscale Uniform Poincaré
-- ============================================================================

section MeasurableMultiscalePoincare

/-- Abstract measurable block-variance system on an arbitrary configuration space `Ω`
    (such as `Link d s N → SU2`, with no `Fintype Ω` requirement), indexed by finite blocks
    `W : Finset ι`. Captures the exact properties of conditional variance `locVar`, conditional
    expectation `condExp`, and single-site variance `siteVar` used in Martinelli's overlap-
    averaging recursion. -/
structure MeasurableBlockVarianceSystem (ι : Type*) [DecidableEq ι] (Ω : Type*) where
  locVar : Finset ι → (Ω → ℝ) → Ω → ℝ
  condExp : Finset ι → (Ω → ℝ) → Ω → ℝ
  siteVar : ι → (Ω → ℝ) → Ω → ℝ
  siteVar_nonneg : ∀ i f ω, 0 ≤ siteVar i f ω
  condExp_nonneg : ∀ V g ω, (∀ y, 0 ≤ g y) → 0 ≤ condExp V g ω
  condExp_mono : ∀ V g₁ g₂ ω, (∀ y, g₁ y ≤ g₂ y) → condExp V g₁ ω ≤ condExp V g₂ ω
  condExp_const_mul : ∀ V (c : ℝ) g ω, condExp V (fun y => c * g y) ω = c * condExp V g ω
  condExp_sum : ∀ V (S : Finset ι) (F : ι → Ω → ℝ) ω,
    condExp V (fun y => ∑ i ∈ S, F i y) ω = ∑ i ∈ S, condExp V (F i) ω
  condExp_tower : ∀ {W V : Finset ι}, W ⊆ V → ∀ g ω,
    condExp V (condExp W g) ω = condExp V g ω

variable {ι Ω : Type*} [DecidableEq ι]

/-- Boundary-uniform Poincaré inequality on `W : Finset ι` with constant `c` for a measurable
    block-variance system. -/
def UnifPoincareMeas (S : MeasurableBlockVarianceSystem ι Ω) (W : Finset ι) (c : ℝ) : Prop :=
  ∀ (f : Ω → ℝ) (ω : Ω),
    S.locVar W f ω ≤ c * ∑ i ∈ W, S.condExp W (S.siteVar i f) ω

theorem UnifPoincareMeas.mono {S : MeasurableBlockVarianceSystem ι Ω} {W : Finset ι} {c c' : ℝ}
    (h : UnifPoincareMeas S W c) (hcc : c ≤ c') : UnifPoincareMeas S W c' := by
  intro f ω
  have h0 : 0 ≤ ∑ i ∈ W, S.condExp W (S.siteVar i f) ω :=
    Finset.sum_nonneg fun i _ => S.condExp_nonneg W _ ω (S.siteVar_nonneg i f)
  exact (h f ω).trans (mul_le_mul_of_nonneg_right hcc h0)

/-- Averaging a boundary-uniform Poincaré inequality on `W ⊆ V` against `S.condExp V`. -/
theorem avg_locVar_le_meas (S : MeasurableBlockVarianceSystem ι Ω) {W V : Finset ι} (hWV : W ⊆ V)
    {c : ℝ} (hP : UnifPoincareMeas S W c) (f : Ω → ℝ) (ω : Ω) :
    S.condExp V (S.locVar W f) ω ≤ c * ∑ i ∈ W, S.condExp V (S.siteVar i f) ω := by
  calc S.condExp V (S.locVar W f) ω
      ≤ S.condExp V (fun y => c * ∑ i ∈ W, S.condExp W (S.siteVar i f) y) ω :=
        S.condExp_mono V _ _ ω fun y => hP f y
    _ = c * ∑ i ∈ W, S.condExp V (S.condExp W (S.siteVar i f)) ω := by
        rw [S.condExp_const_mul, S.condExp_sum]
    _ = c * ∑ i ∈ W, S.condExp V (S.siteVar i f) ω := by
        congr 1; exact Finset.sum_congr rfl fun i _ => S.condExp_tower hWV _ ω

/-- **Martinelli One-Level Overlap-Averaging Recursion on Measurable Spaces (`split_average_measure`):**
    If `V` is split in `k ≥ 1` ways into `A_j, B_j ⊆ V` with pairwise disjoint overlaps `A_j ∩ B_j`,
    each pair satisfies two-block approximate tensorization with parameter `ε ∈ [0, 1)` (discharged
    on any `L²(μ)` specification by `two_block_approx_tensorization_measure`), and every `A_j, B_j`
    obeys `UnifPoincareMeas S _ c`, then `V` obeys
    `UnifPoincareMeas S V ((1 - ε)⁻¹ * (1 + 1 / k) * c)`. -/
theorem split_average_measure (S : MeasurableBlockVarianceSystem ι Ω)
    {V : Finset ι} {k : ℕ} (hk : 0 < k) (A B : Fin k → Finset ι)
    (hA : ∀ j, A j ⊆ V) (hB : ∀ j, B j ⊆ V)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (A j ∩ B j) (A j' ∩ B j'))
    {ε : ℝ} (hε1 : ε < 1)
    (htwo : ∀ (j : Fin k) (f : Ω → ℝ) (ω : Ω),
      S.locVar V f ω ≤ (1 - ε)⁻¹ * (S.condExp V (S.locVar (A j) f) ω +
        S.condExp V (S.locVar (B j) f) ω))
    {c : ℝ} (hc : 0 ≤ c)
    (hPA : ∀ j, UnifPoincareMeas S (A j) c) (hPB : ∀ j, UnifPoincareMeas S (B j) c) :
    UnifPoincareMeas S V ((1 - ε)⁻¹ * (1 + 1 / (k : ℝ)) * c) := by
  intro f ω
  set a : ι → ℝ := fun i => S.condExp V (S.siteVar i f) ω
  have ha : ∀ i, 0 ≤ a i := fun i => S.condExp_nonneg V _ ω (S.siteVar_nonneg i f)
  set K := (1 - ε)⁻¹ * c
  have hK : 0 ≤ K := mul_nonneg (inv_nonneg.2 (by linarith)) hc
  have hX : ∀ j, S.locVar V f ω ≤ K * (∑ i ∈ A j, a i + ∑ i ∈ B j, a i) := by
    intro j
    have h2 := htwo j f ω
    have h3 := avg_locVar_le_meas S (hA j) (hPA j) f ω
    have h4 := avg_locVar_le_meas S (hB j) (hPB j) f ω
    calc S.locVar V f ω
        ≤ (1 - ε)⁻¹ * (S.condExp V (S.locVar (A j) f) ω + S.condExp V (S.locVar (B j) f) ω) := h2
      _ ≤ (1 - ε)⁻¹ * (c * ∑ i ∈ A j, a i + c * ∑ i ∈ B j, a i) :=
          mul_le_mul_of_nonneg_left (add_le_add h3 h4) (inv_nonneg.2 (by linarith))
      _ = K * (∑ i ∈ A j, a i + ∑ i ∈ B j, a i) := by simp only [K]; ring
  have hpair : ∀ j, ∑ i ∈ A j, a i + ∑ i ∈ B j, a i ≤
      ∑ i ∈ V, a i + ∑ i ∈ A j ∩ B j, a i := by
    intro j
    rw [← Finset.sum_union_inter]
    have : ∑ i ∈ A j ∪ B j, a i ≤ ∑ i ∈ V, a i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset (hA j) (hB j))
        fun i _ _ => ha i
    linarith
  have hover : ∑ j, ∑ i ∈ A j ∩ B j, a i ≤ ∑ i ∈ V, a i := by
    rw [← Finset.sum_biUnion (fun j _ j' _ hjj' => hdisj j j' hjj')]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => ha i
    intro i hi
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hi
    exact hA j (Finset.mem_inter.1 hj).1
  have hsum : (k : ℝ) * S.locVar V f ω ≤ K * (((k : ℝ) + 1) * ∑ i ∈ V, a i) := by
    calc (k : ℝ) * S.locVar V f ω = ∑ _j : Fin k, S.locVar V f ω := by simp
      _ ≤ ∑ j : Fin k, K * (∑ i ∈ A j, a i + ∑ i ∈ B j, a i) := Finset.sum_le_sum fun j _ => hX j
      _ ≤ ∑ j : Fin k, K * (∑ i ∈ V, a i + ∑ i ∈ A j ∩ B j, a i) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpair j) hK
      _ = K * ((k : ℝ) * ∑ i ∈ V, a i + ∑ j, ∑ i ∈ A j ∩ B j, a i) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp
      _ ≤ K * ((k : ℝ) * ∑ i ∈ V, a i + ∑ i ∈ V, a i) := by gcongr
      _ = K * (((k : ℝ) + 1) * ∑ i ∈ V, a i) := by ring
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (1 - ε)⁻¹ * (1 + 1 / (k : ℝ)) * c * ∑ i ∈ V, a i =
      K * (((k : ℝ) + 1) * ∑ i ∈ V, a i) / k := by
    simp only [K]; field_simp
  rw [e, le_div_iff₀ hkpos]
  linarith

/-- A `k`-fold disjoint-overlap split of `W` into level-`n` volumes obeying two-block approximate
    tensorization with mixing parameter `ε`. -/
def GoodSplitMeas (S : MeasurableBlockVarianceSystem ι Ω)
    (Level : Finset ι → Prop) (W : Finset ι) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ A B : Fin k → Finset ι, (∀ j, A j ⊆ W) ∧ (∀ j, B j ⊆ W) ∧
    (∀ j, Level (A j)) ∧ (∀ j, Level (B j)) ∧
    (∀ j j', j ≠ j' → Disjoint (A j ∩ B j) (A j' ∩ B j')) ∧
    ∀ (j : Fin k) (f : Ω → ℝ) (ω : Ω),
      S.locVar W f ω ≤ (1 - ε)⁻¹ * (S.condExp W (S.locVar (A j) f) ω +
        S.condExp W (S.locVar (B j) f) ω)

/-- **Inductive Martinelli Multiscale Poincaré Recursion on Measurable Spaces:**
    Every level-`n` volume satisfies `UnifPoincareMeas S W (mlConst c0 ε k n)`. -/
theorem multiscale_poincare_measure (S : MeasurableBlockVarianceSystem ι Ω)
    (Level : ℕ → Finset ι → Prop) {c0 : ℝ} (hc0 : 0 ≤ c0)
    {ε : ℕ → ℝ} {k : ℕ → ℕ} (hε1 : ∀ n, ε n < 1) (hk : ∀ n, 0 < k n)
    (hbase : ∀ W, Level 0 W → UnifPoincareMeas S W c0)
    (hstep : ∀ n W, Level (n + 1) W → GoodSplitMeas S (Level n) W (k n) (ε n)) :
    ∀ n W, Level n W → UnifPoincareMeas S W (mlConst c0 ε k n) := by
  intro n
  induction n with
  | zero => intro W hW; simpa [mlConst] using hbase W hW
  | succ n ih =>
    intro W hW
    obtain ⟨A, B, hA, hB, hLA, hLB, hdisj, htwo⟩ := hstep n W hW
    have hcn : 0 ≤ mlConst c0 ε k n := by
      unfold mlConst
      refine mul_nonneg hc0 (Finset.prod_nonneg fun m _ => ?_)
      have := hε1 m
      have : (0 : ℝ) ≤ 1 / (k m : ℝ) := by positivity
      exact mul_nonneg (inv_nonneg.2 (by linarith)) (by linarith)
    have h := split_average_measure S (hk n) A B hA hB hdisj (hε1 n) htwo hcn
      (fun j => ih _ (hLA j)) (fun j => ih _ (hLB j))
    convert h using 1
    unfold mlConst
    rw [Finset.prod_range_succ]; ring

/-- **Martinelli Volume-Uniform Multiscale Poincaré & Strictly Positive Uniform Spectral Gap:**
    When `0 ≤ ε_m ≤ 1/2` and `∑_{m < n} (2 * ε_m + 1 / k_m) ≤ Ssum` for all `n`, EVERY volume of
    EVERY scale `n` satisfies `UnifPoincareMeas S W (c0 * Real.exp Ssum)` (with strictly positive
    uniform spectral gap `(c0 * Real.exp Ssum)⁻¹ > 0` whenever `c0 > 0`). -/
theorem multiscale_uniform_poincare_measure (S : MeasurableBlockVarianceSystem ι Ω)
    (Level : ℕ → Finset ι → Prop) {c0 : ℝ} (hc0 : 0 < c0)
    {ε : ℕ → ℝ} {k : ℕ → ℕ} (hε0 : ∀ n, 0 ≤ ε n) (hε : ∀ n, ε n ≤ 1 / 2) (hk : ∀ n, 0 < k n)
    {Ssum : ℝ} (hsum : ∀ n, ∑ m ∈ Finset.range n, (2 * ε m + 1 / (k m : ℝ)) ≤ Ssum)
    (hbase : ∀ W, Level 0 W → UnifPoincareMeas S W c0)
    (hstep : ∀ n W, Level (n + 1) W → GoodSplitMeas S (Level n) W (k n) (ε n)) :
    0 < (c0 * Real.exp Ssum)⁻¹ ∧
    ∀ n W, Level n W → UnifPoincareMeas S W (c0 * Real.exp Ssum) := by
  refine ⟨inv_pos.mpr (mul_pos hc0 (Real.exp_pos Ssum)), fun n W hW => ?_⟩
  have h := multiscale_poincare_measure S Level hc0.le (fun m => by linarith [hε m]) hk
    hbase hstep n W hW
  exact h.mono ((mlConst_le_exp hc0.le hε0 hε n).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hsum n)) hc0.le))

end MeasurableMultiscalePoincare

-- ============================================================================
-- Section 3: Wiring to `SU(2)` `specKR`, Wave 4 `k`-Shell & Wave 5 Gershgorin
-- ============================================================================

section SU2MartinelliWiring

/-- **Exact Mean-Preservation on `specKR β v R₂ e` (`R₁ ⊆ R₂`):**
    Directly discharges the `L²` mean-preservation identity `∫ a = ∫ f` of
    `two_block_approx_tensorization_measure` from Wave 4's `integral_specKR_nested_region`. -/
theorem specKR_nested_region_mean_eq {d s N : ℕ} [NeZero s] [NeZero N]
    (β : ℝ) (v : Block d N × Fin d → SU2)
    (R₁ R₂ : Finset (Block d N)) (hsub : R₁ ⊆ R₂) (e : XL d s N R₂ → SU2)
    (f : (RL d s N R₁ → SU2) → ℝ) (hf : Measurable f) (lo hi : ℝ)
    (hlo : ∀ a, lo ≤ f a) (hhi : ∀ a, f a ≤ hi) :
    (∫ A, (∫ a, f a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) ∂specKR β v R₂ e) =
      ∫ A, f (restrictRegion R₁ R₂ hsub A) ∂specKR β v R₂ e :=
  (integral_specKR_nested_region β v R₁ R₂ hsub e f hf lo hi hlo hhi).symm

/-- **Wave 4 `k`-Shell Geometric Overlap Decay Feeds Martinelli Summability Directly:**
    For ANY `0 ≤ β < 4 / D` (`D > 0`, `osc_f > 0`, so `r := (1/4) * β * D ∈ [0, 1)`), choose a
    base shell depth `k₀` with `kShellScreeningBound k₀ β D osc_f ≤ 1 / 2` (which exists by
    `kShellScreeningBound_eventually_lt_bulkThreshold` since `1 / 24 < 1 / 2`!).
    Then the `k`-shell overlap sequence `ε_m := kShellScreeningBound (m + k₀) β D osc_f` with
    dyadic split count `k_m := 2 ^ (m + 1)` obeys BOTH `0 ≤ ε_m ≤ 1 / 2` AND the explicit
    volume-independent Martinelli summability bound
      `∀ n, ∑ m ∈ Finset.range n, (2 * ε_m + 1 / (k_m : ℝ)) ≤ 1 / (1 - r) + 1`! -/
theorem kshell_geometric_overlap_summable_bound {β D osc_f : ℝ}
    (hβ0 : 0 ≤ β) (hD : 0 < D) (hosc : 0 < osc_f) (hβlt : β < 4 / D) :
    ∃ k₀ : ℕ,
      let ε : ℕ → ℝ := fun m => kShellScreeningBound (m + k₀) β D osc_f
      let k : ℕ → ℕ := fun m => 2 ^ (m + 1)
      (∀ m, 0 ≤ ε m) ∧ (∀ m, ε m ≤ 1 / 2) ∧ (∀ m, 0 < k m) ∧
      ∀ n : ℕ, ∑ m ∈ Finset.range n, (2 * ε m + 1 / (k m : ℝ)) ≤
        1 / (1 - (1 / 4 : ℝ) * β * D) + 1 := by
  obtain ⟨k₀, hk₀⟩ := kShellScreeningBound_eventually_lt_bulkThreshold hβ0 hD hosc hβlt
  refine ⟨k₀, ?_, ?_, fun m => by positivity, ?_⟩
  · intro m; unfold kShellScreeningBound; positivity
  · intro m
    set r : ℝ := (1 / 4 : ℝ) * β * D
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by
      have hmul : β * D < 4 := (lt_div_iff₀ hD).mp hβlt
      dsimp [r]; linarith
    have hpow : r ^ m ≤ 1 := pow_le_one₀ hr0 hr1.le
    have hbase : kShellScreeningBound k₀ β D osc_f ≤ 1 / 2 := by
      have : bulkScreeningThreshold ≤ 1 / 2 := by unfold bulkScreeningThreshold; norm_num
      linarith
    have hstep : kShellScreeningBound (m + k₀) β D osc_f =
        r ^ m * kShellScreeningBound k₀ β D osc_f := by
      unfold kShellScreeningBound
      have hexp : m + k₀ + 1 = m + (k₀ + 1) := by omega
      rw [hexp, pow_add]; ring
    dsimp only
    rw [hstep]
    have h0 : 0 ≤ kShellScreeningBound k₀ β D osc_f := by unfold kShellScreeningBound; positivity
    calc r ^ m * kShellScreeningBound k₀ β D osc_f
        ≤ 1 * kShellScreeningBound k₀ β D osc_f := mul_le_mul_of_nonneg_right hpow h0
      _ ≤ 1 / 2 := by linarith
  · intro n
    set r : ℝ := (1 / 4 : ℝ) * β * D
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by
      have hmul : β * D < 4 := (lt_div_iff₀ hD).mp hβlt
      dsimp [r]; linarith
    have hbase : kShellScreeningBound k₀ β D osc_f ≤ 1 / 2 := by
      have : bulkScreeningThreshold ≤ 1 / 2 := by unfold bulkScreeningThreshold; norm_num
      linarith
    have hsum1 : ∑ m ∈ Finset.range n, 2 * kShellScreeningBound (m + k₀) β D osc_f ≤
        1 / (1 - r) := by
      have hle : ∑ m ∈ Finset.range n, 2 * kShellScreeningBound (m + k₀) β D osc_f ≤
          ∑ m ∈ Finset.range n, r ^ m := by
        refine Finset.sum_le_sum fun m _ => ?_
        have hstep : kShellScreeningBound (m + k₀) β D osc_f =
            r ^ m * kShellScreeningBound k₀ β D osc_f := by
          unfold kShellScreeningBound
          have hexp : m + k₀ + 1 = m + (k₀ + 1) := by omega
          rw [hexp, pow_add]; ring
        rw [hstep]
        have hr_pow0 : 0 ≤ r ^ m := pow_nonneg hr0 m
        nlinarith
      have hgeom : ∑ m ∈ Finset.range n, r ^ m ≤ 1 / (1 - r) := by
        rw [geom_sum_eq (ne_of_lt hr1)]
        have h1mr : 0 < 1 - r := by linarith
        rw [show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
          have : r - 1 ≠ 0 := by linarith
          have : 1 - r ≠ 0 := by linarith
          field_simp; ring]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) h1mr.le
      exact hle.trans hgeom
    have hsum2 : ∑ m ∈ Finset.range n, (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 1 := by
      have heq : ∑ m ∈ Finset.range n, (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) =
          (1 / 2 : ℝ) * ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        push_cast [pow_succ]
        have h2m : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
        have h2pos : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
        linarith
      rw [heq, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hpow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      have halg : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ n := by
        ring
      rw [halg]
      linarith
    rw [Finset.sum_add_distrib]
    linarith

/-- **Wave-6 Master Bridge (Martinelli Multiscale Uniform Poincaré + Wave 4 `k`-Shell Overlap
    Summability + Wave 5 Anisotropic Two-Zone Gap + Gate-C `4×` Non-Abelian Suppression):**
    Packages into one unified theorem:
    1. Volume-uniform Martinelli multiscale Poincaré inequality `c0 * Real.exp (1/(1-r) + 1)` with
       strictly positive uniform spectral gap `0 < (c0 * Real.exp (1/(1-r) + 1))⁻¹` across ALL
       scales `n : ℕ` whenever Wave 4's `k`-shell overlap mixing `ε_m` holds on a `GoodSplitMeas`
       hierarchy (`0 ≤ β_ks < 4 / D`),
    2. Wave 5's anisotropic two-zone coarse-block spectral gap `γ > 0` under
       `c_ib^2 < lam_int * (lam_bdy - κ_ext)`,
    3. Exact `4×` non-Abelian `SU(2)` Haar commutator suppression (`1/2` vs `2`) and `3/4 > 0`
       Wilson defect (vs `0` for any commuting/Abelian pair), AND
    4. Unconditional `0 < β_IR < 1/7` IR transfer gap + 2-loop AF spacing. -/
theorem martinelli_multiscale_with_anisotropic_gershgorin_and_gateC_master
    {ι Ω : Type*} [DecidableEq ι]
    (S : MeasurableBlockVarianceSystem ι Ω) (Level : ℕ → Finset ι → Prop)
    {c0 β_ks D osc_f : ℝ} (hc0 : 0 < c0)
    (hβ_ks0 : 0 ≤ β_ks) (hD : 0 < D) (hosc : 0 < osc_f) (hβ_kslt : β_ks < 4 / D)
    (hbase : ∀ W, Level 0 W → UnifPoincareMeas S W c0)
    (hstep_all : ∀ k₀ n W, Level (n + 1) W →
      GoodSplitMeas S (Level n) W (2 ^ (n + 1)) (kShellScreeningBound (n + k₀) β_ks D osc_f))
    {lam_int lam_bdy c_ib κ_ext β_IR Λ_lat : ℝ}
    (hli : 0 < lam_int) (hlb : 0 < lam_bdy - κ_ext) (hcib : 0 ≤ c_ib)
    (hdet : c_ib ^ 2 < lam_int * (lam_bdy - κ_ext))
    (hβ_IR : 0 < β_IR) (h7 : 7 * β_IR < 1) (hΛ : 0 < Λ_lat)
    (L_tr : ℕ) [NeZero L_tr] (hL_tr : 3 ≤ L_tr) :
    let Ssum := 1 / (1 - (1 / 4 : ℝ) * β_ks * D) + 1
    (0 < (c0 * Real.exp Ssum)⁻¹ ∧
      ∀ n W, Level n W → UnifPoincareMeas S W (c0 * Real.exp Ssum)) ∧
    (∃ w_int w_bdy γ : ℝ, 0 < w_int ∧ 0 < w_bdy ∧ 0 < γ ∧
      ∀ v_int v_bdy : ℝ,
        γ * (v_int ^ 2 + v_bdy ^ 2) ≤
          lam_int * v_int ^ 2 - 2 * c_ib * v_int * v_bdy + (lam_bdy - κ_ext) * v_bdy ^ 2) ∧
    ((∫ a, (∫ b, chiJ 1 (a * b * a⁻¹ * b⁻¹) ∂su2Haar) ∂su2Haar = 1 / 2) ∧
     (∫ a, (∫ b, (1 - halfReTr (a * b * a⁻¹ * b⁻¹)) ∂su2Haar) ∂su2Haar = 3 / 4) ∧
     (∀ a b : SU2Mat, a * b = b * a →
       chiJ 1 (a * b * a⁻¹ * b⁻¹) = 2 ∧
       (∫ x, (∫ y, chiJ 1 (x * y * x⁻¹ * y⁻¹) ∂su2Haar) ∂su2Haar) * 4 =
         chiJ 1 (a * b * a⁻¹ * b⁻¹) ∧
       1 - halfReTr (a * b * a⁻¹ * b⁻¹) = 0)) ∧
    (HasTransferGap L_tr β_IR (-Real.log (7 * β_IR)) ∧
     0 < latSpacing2Loop Λ_lat β_IR ∧
     Tendsto (latSpacing2Loop Λ_lat) atTop (𝓝 0)) := by
  obtain ⟨k₀, hε0, hε_half, hk_pos, hsum⟩ :=
    kshell_geometric_overlap_summable_bound hβ_ks0 hD hosc hβ_kslt
  have hmart := multiscale_uniform_poincare_measure S Level hc0 hε0 hε_half hk_pos hsum
    hbase (hstep_all k₀)
  have hIR := grounded_ir_transferGap_with_twoLoop_af_spacing hβ_IR h7 hΛ L_tr hL_tr
  exact ⟨hmart,
    two_zone_optimal_weight_pos_gap_of_det hli hlb hcib hdet,
    gateC_su2_vs_abelian_commutator_suppression,
    hIR.1, hIR.2.1, hIR.2.2⟩

end SU2MartinelliWiring

#print axioms variance_sub_eq_integral_sq_sub
#print axioms two_block_approx_tensorization_measure
#print axioms decorrelated_of_opNorm_measure
#print axioms split_average_measure
#print axioms multiscale_poincare_measure
#print axioms multiscale_uniform_poincare_measure
#print axioms specKR_nested_region_mean_eq
#print axioms kshell_geometric_overlap_summable_bound
#print axioms martinelli_multiscale_with_anisotropic_gershgorin_and_gateC_master

end MathIR.YM.SU2MartinelliBlockDynamicsPoincareBridge
