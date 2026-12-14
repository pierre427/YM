/-
  MathIR/YM/SU2Wilson4DUVStabilityAndSchwingerDysonBridge.lean
  ------------------------------------------------------------
  All-Coupling, Volume-Uniform 4D UV Small-Field Stability, Unconditional
  Plaquette Concentration Along the Continuum Trajectory, and Exact
  Non-Perturbative 4D Lattice Yang–Mills Equation of Motion (Schwinger–Dyson
  Identity) on the Actual Product-Haar `SU(2)` Wilson Measure
  (`Lean 4.32.0`, targeted Mathlib imports only, zero `sorry`, zero warnings,
  standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D):
  Proves two major all-coupling, volume-uniform theorems directly on the actual
  4D product-Haar `SU(2)` Wilson lattice gauge measure
  `wilsonMeasure (prodHaar L su2HaarOnSU2) β P`:

  PART A — All-Coupling, Volume-Uniform 4D UV Small-Field Stability &
           Plaquette Concentration:
  1. **Euclidean Chordal Metric on `SU2 ≃ S³ ⊂ ℝ⁴` & 4-Link Plaquette Defect
     Triangle Inequality:**
     - `chordSq_eq_two_mul_one_sub_halfTr_mul_inv`:
       `‖p - q‖² = 2 * (1 - SU2.halfTr (SU2.mul p (SU2.inv q)))`, hence
       `chordSq_one`: `‖g - 1‖² = 2 * (1 - SU2.halfTr g)`.
     - Exact left-, right-, and inversion-invariance of `chordSq` and `chordDist`,
       plus the 4D Euclidean triangle inequality `chordDist_triangle`.
     - `plaquette_defect_four_link_le`: if `1 - SU2.halfTr gᵢ ≤ δ` (`δ ≥ 0`)
       for `i = 1, 2, 3, 4`, then
       `1 - SU2.halfTr (SU2.mul g₁ (SU2.mul g₂ (SU2.mul (SU2.inv g₃) (SU2.inv g₄)))) ≤ 16 * δ`.
     - `plaqHolonomy_defect_le_sixteen_mul`: for any oriented plaquette `p` and
       any gauge configuration `U` with `∀ l, 1 - δ ≤ SU2.halfTr (U l)`,
       `1 - SU2.halfTr (plaqHolonomy U p) ≤ 16 * δ`.
  2. **Exact Algebraic `SU(2)` Haar Ball Volume Lower Bound:**
     - `su2HaarOnSU2_small_field_ball_lower_bound`: for all `δ ∈ [0, 1]`,
       `(4 / (3 * Real.pi)) * δ ^ (3 / 2 : ℝ) ≤ (su2HaarOnSU2 {g | 1 - δ ≤ SU2.halfTr g}).toReal`,
       proved directly from `map_halfTr_su2HaarOnSU2` (`weylSemicircleMeasure`),
       `√(1 - x²) ≥ √(1 - x)` on `[0, 1]`, and exact FTC evaluation
       `∫_{1-δ}^1 √(1 - x) dx = (2 / 3) * δ ^ (3 / 2 : ℝ)`.
  3. **All-Coupling, Volume-Uniform 4D Wilson Free-Energy UV Lower Bound:**
     - `wilson_free_energy_uv_lower_bound`: for every `β ≥ 1` and every finite
       lattice `(L, P)` with `P.Nonempty`, restricting the product-Haar integral
       to the small-field cube `∀ l, 1 - 1 / (16 * β) ≤ SU2.halfTr (U l)` yields
       `β - (1 / (P.card : ℝ)) * Real.log (wilsonZ (prodHaar L su2HaarOnSU2) β P) ≤`
       `  1 + ((Fintype.card L : ℝ) / (P.card : ℝ)) * ((3 / 2 : ℝ) * Real.log β + 6)`.
  4. **Free-Energy Convexity & Unconditional UV Plaquette Concentration:**
     - `hasDerivAt_wilsonFreeEnergy`: `d/dβ [(1 / |P|) log Z(β)] = avgPlaqExpect μ β P`.
     - `hasDerivAt_avgPlaqExpect`:
       `d/dβ [avgPlaqExpect μ β P] = (1 / |P|) * Var_{β,P}(S_P) ≥ 0`.
     - `wilson_uv_plaquette_concentration_all_beta`: for ALL `β ≥ 1` and ALL
       finite lattices `(L, P)` with `P.Nonempty`:
       `0 ≤ 1 - avgPlaqExpect (prodHaar L su2HaarOnSU2) β P ∧`
       `1 - avgPlaqExpect (prodHaar L su2HaarOnSU2) β P ≤`
       `  (1 + ((Fintype.card L : ℝ) / (P.card : ℝ)) * ((3 / 2 : ℝ) * Real.log β + 6)) / β`.
  5. **Continuum Trajectory Specialization (`su2Beta1Loop Λ a → +∞`):**
     - `uvPlaqDefectBound_tendsto_zero_continuum`: along `su2Beta1Loop Λ a`,
       the uniform upper bound tends to `0` as `a → 0⁺`.
     - `wilson_uv_plaquette_concentration_continuum_trajectory` &
       `infinite_vol_uv_plaquette_concentration_continuum`: uniform-in-volume
       convergence `1 - avgPlaqExpect → 0` as `a → 0⁺`, passing directly to
       infinite-volume subsequential limits.

  PART B — Exact Non-Perturbative 4D Lattice Yang–Mills Equation of Motion
           (Schwinger–Dyson Identity):
  6. **Single-Link Lattice Schwinger–Dyson Identity:**
     - `su2HaarOnSU2_single_link_sd_identity`: for EVERY `S : Fin 4 → ℝ` and
       EVERY `β : ℝ`:
       `β * ∫ u, ((∑ i, (S i)²) - (inner4 u S)²) * exp(β * inner4 u S) ∂su2HaarOnSU2 =`
       `  3 * ∫ u, inner4 u S * exp(β * inner4 u S) ∂su2HaarOnSU2`.
     - `wilson_single_link_schwinger_dyson`: via single-link disintegration onto
       `su2HaarOnSU2`, for EVERY link `l ∈ L`, EVERY `β : ℝ`, and EVERY finite
       lattice `(L, P)` (where incident plaquettes contain `l` once):
       `β * E_{β,P}[ linkCovDivSq l P ] = 3 * E_{β,P}[ ∑_{p ∈ incidentPlaqs l P} halfTr(U_p) ]`
       where `linkCovDivSq l P U = ‖S_l(U)‖² - (∑_{p ∋ l} halfTr(U_p))² = |∇_l S(U)|²`.
  7. **Exact 4D Lattice Yang–Mills Equation of Motion & Two-Sided Weak-Coupling Law:**
     - `wilson_4d_yang_mills_eom_exact`: summing over all links `l ∈ L` (when
       every `p ∈ P` has 4 distinct links) gives:
       `(β / (P.card : ℝ)) * ∑ l : L, E_{β,P}[ linkCovDivSq l P ] = 12 * avgPlaqExpect ... β P`
       and `≤ 12`.
     - `wilson_4d_yang_mills_eom_two_sided_weak_coupling`: combining Part A and
       Part B yields, for ALL `β ≥ 1` and ALL finite lattices `(L, P)` with
       `P.Nonempty` and 4-distinct-link plaquettes:
       `12 * (1 - (1 + (|L| / |P|) * ((3 / 2) * Real.log β + 6)) / β) ≤`
       `  (β / |P|) * ∑ l : L, E_{β,P}[ linkCovDivSq l P ] ≤ 12`.

  `what_it_does_not_establish`:
  - Establishes exact non-perturbative UV plaquette concentration (small-field
    stability of the average action density) and the exact lattice Yang–Mills
    Schwinger–Dyson equation of motion across all couplings and all finite/infinite
    volumes; does NOT establish pointwise small-field localization of individual
    plaquettes, uniform-in-volume exponential clustering at large `β`, or the 4D
    continuum Yang–Mills mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge
import MathIR.YM.SU2ProductHaarWilsonAreaLawBridge
import MathIR.YM.SU2WilsonUniformVarianceAndSpectralWeightBridge
import MathIR.YM.SU2ContinuumTrajectoryAndLowerBoundBridge
import MathIR.YM.SU2WilsonPolynomialVarianceLowerBoundBridge

set_option maxHeartbeats 600000

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.SU2WilsonUniformVarianceAndSpectralWeight
open MathIR.YM.SU2ContinuumTrajectoryAndLowerBound
open MathIR.YM.SU2WilsonPolynomialVarianceLowerBound

namespace MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson

-- ============================================================================
-- PART A, Section 1: Euclidean Chordal Metric on `SU2 ≃ S³ ⊂ ℝ⁴` &
--                    Exact 4-Link Plaquette Defect Triangle Inequality
-- ============================================================================

section ChordalMetricAndPlaquetteDefect

/-- Squared Euclidean chordal distance `‖p - q‖²` on `SU2 ⊂ ℝ⁴`. -/
def chordSq (p q : SU2) : ℝ :=
  (p.a0 - q.a0) ^ 2 + (p.a1 - q.a1) ^ 2 + (p.a2 - q.a2) ^ 2 + (p.a3 - q.a3) ^ 2

/-- Euclidean chordal distance `‖p - q‖` on `SU2 ⊂ ℝ⁴`. -/
noncomputable def chordDist (p q : SU2) : ℝ :=
  Real.sqrt (chordSq p q)

lemma chordSq_nonneg (p q : SU2) : 0 ≤ chordSq p q := by
  unfold chordSq
  positivity

lemma chordDist_nonneg (p q : SU2) : 0 ≤ chordDist p q :=
  Real.sqrt_nonneg _

lemma chordDist_sq (p q : SU2) : chordDist p q ^ 2 = chordSq p q :=
  Real.sq_sqrt (chordSq_nonneg p q)

/-- Exact algebraic identity: `‖p - q‖² = 2 * (1 - SU2.halfTr (SU2.mul p (SU2.inv q)))`. -/
theorem chordSq_eq_two_mul_one_sub_halfTr_mul_inv (p q : SU2) :
    chordSq p q = 2 * (1 - SU2.halfTr (SU2.mul p (SU2.inv q))) := by
  unfold chordSq
  rw [SU2.halfTr_mul_inv]
  linear_combination p.norm_sq + q.norm_sq

/-- Exact chordal-norm identity at the identity element `1 ∈ SU(2)`:
    `‖g - 1‖² = 2 * (1 - SU2.halfTr g)`. -/
theorem chordSq_one (g : SU2) :
    chordSq g SU2.one = 2 * (1 - SU2.halfTr g) := by
  rw [chordSq_eq_two_mul_one_sub_halfTr_mul_inv, inv_one, SU2.mul_one]

/-- Exact left-invariance of `chordSq` under `SU(2)` multiplication. -/
theorem chordSq_mul_left (h p q : SU2) :
    chordSq (SU2.mul h p) (SU2.mul h q) = chordSq p q := by
  rw [chordSq_eq_two_mul_one_sub_halfTr_mul_inv, chordSq_eq_two_mul_one_sub_halfTr_mul_inv]
  congr 2
  rw [SU2.inv_mul_rev, ← SU2.mul_assoc, SU2.mul_assoc h p (SU2.inv q), SU2.halfTr_conj]

/-- Exact right-invariance of `chordSq` under `SU(2)` multiplication. -/
theorem chordSq_mul_right (h p q : SU2) :
    chordSq (SU2.mul p h) (SU2.mul q h) = chordSq p q := by
  rw [chordSq_eq_two_mul_one_sub_halfTr_mul_inv, chordSq_eq_two_mul_one_sub_halfTr_mul_inv]
  congr 2
  rw [SU2.inv_mul_rev, SU2.mul_assoc, ← SU2.mul_assoc h (SU2.inv h),
      SU2.mul_inv_cancel, SU2.one_mul]

/-- Exact inversion-invariance of `chordSq` at the identity. -/
theorem chordSq_inv_one (g : SU2) :
    chordSq (SU2.inv g) SU2.one = chordSq g SU2.one := by
  rw [chordSq_one, chordSq_one, SU2.halfTr_inv]

theorem chordDist_mul_left (h p q : SU2) :
    chordDist (SU2.mul h p) (SU2.mul h q) = chordDist p q := by
  unfold chordDist; rw [chordSq_mul_left]

theorem chordDist_mul_right (h p q : SU2) :
    chordDist (SU2.mul p h) (SU2.mul q h) = chordDist p q := by
  unfold chordDist; rw [chordSq_mul_right]

theorem chordDist_inv_one (g : SU2) :
    chordDist (SU2.inv g) SU2.one = chordDist g SU2.one := by
  unfold chordDist; rw [chordSq_inv_one]

/-- Exact 4D Euclidean triangle inequality for `chordDist` on `SU2 ⊂ ℝ⁴`. -/
theorem chordDist_triangle (p q r : SU2) :
    chordDist p r ≤ chordDist p q + chordDist q r := by
  set x0 := p.a0 - q.a0
  set x1 := p.a1 - q.a1
  set x2 := p.a2 - q.a2
  set x3 := p.a3 - q.a3
  set y0 := q.a0 - r.a0
  set y1 := q.a1 - r.a1
  set y2 := q.a2 - r.a2
  set y3 := q.a3 - r.a3
  have hlag :
      (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3) ^ 2 ≤
        (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
    have hid :
        (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) -
          (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3) ^ 2 =
        (x0 * y1 - x1 * y0) ^ 2 + (x0 * y2 - x2 * y0) ^ 2 + (x0 * y3 - x3 * y0) ^ 2 +
        (x1 * y2 - x2 * y1) ^ 2 + (x1 * y3 - x3 * y1) ^ 2 + (x2 * y3 - x3 * y2) ^ 2 := by ring
    nlinarith [sq_nonneg (x0 * y1 - x1 * y0), sq_nonneg (x0 * y2 - x2 * y0),
               sq_nonneg (x0 * y3 - x3 * y0), sq_nonneg (x1 * y2 - x2 * y1),
               sq_nonneg (x1 * y3 - x3 * y1), sq_nonneg (x2 * y3 - x3 * y2)]
  have hcs : x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 ≤ chordDist p q * chordDist q r := by
    have hsq_le_prod : (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3) ^ 2 ≤ chordSq p q * chordSq q r := hlag
    have hsqrt := Real.le_sqrt_of_sq_le hsq_le_prod
    rwa [Real.sqrt_mul (chordSq_nonneg p q)] at hsqrt
  have hsum :
      chordSq p r = chordSq p q + chordSq q r + 2 * (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3) := by
    unfold chordSq
    dsimp only [x0, x1, x2, x3, y0, y1, y2, y3]
    ring
  have hsq_le : chordSq p r ≤ (chordDist p q + chordDist q r) ^ 2 := by
    have hsq_expand :
        (chordDist p q + chordDist q r) ^ 2 =
          chordSq p q + chordSq q r + 2 * (chordDist p q * chordDist q r) := by
      rw [add_sq, chordDist_sq, chordDist_sq]
      ring
    linarith [hsum, hsq_expand, hcs]
  have hnn : 0 ≤ chordDist p q + chordDist q r :=
    add_nonneg (chordDist_nonneg p q) (chordDist_nonneg q r)
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq hnn] at hsqrt

/-- Subadditivity of chordal distance from the identity under `SU(2)` multiplication:
    `‖g₁ * g₂ - 1‖ ≤ ‖g₁ - 1‖ + ‖g₂ - 1‖`. -/
theorem chordDist_mul_one_le (g₁ g₂ : SU2) :
    chordDist (SU2.mul g₁ g₂) SU2.one ≤ chordDist g₁ SU2.one + chordDist g₂ SU2.one := by
  have htri := chordDist_triangle (SU2.mul g₁ g₂) g₁ SU2.one
  have hleft : chordDist (SU2.mul g₁ g₂) g₁ = chordDist g₂ SU2.one := by
    have h := chordDist_mul_left g₁ g₂ SU2.one
    rwa [SU2.mul_one] at h
  linarith

/-- Subadditivity of chordal distance from the identity for a 4-link product. -/
theorem chordDist_mul4_one_le (g₁ g₂ g₃ g₄ : SU2) :
    chordDist (SU2.mul g₁ (SU2.mul g₂ (SU2.mul g₃ g₄))) SU2.one ≤
      chordDist g₁ SU2.one + chordDist g₂ SU2.one + chordDist g₃ SU2.one + chordDist g₄ SU2.one := by
  have h1 := chordDist_mul_one_le g₁ (SU2.mul g₂ (SU2.mul g₃ g₄))
  have h2 := chordDist_mul_one_le g₂ (SU2.mul g₃ g₄)
  have h3 := chordDist_mul_one_le g₃ g₄
  linarith

/-- **Exact 4-Link Plaquette Defect Triangle Inequality (General 4-Product Form):**
    if `1 - SU2.halfTr gᵢ ≤ δ` (`δ ≥ 0`) for `i = 1, 2, 3, 4`, then
    `1 - SU2.halfTr (g₁ * g₂ * g₃ * g₄) ≤ 16 * δ`. -/
theorem plaquette_defect_mul4_le {δ : ℝ} (hδ : 0 ≤ δ) {g₁ g₂ g₃ g₄ : SU2}
    (h1 : 1 - SU2.halfTr g₁ ≤ δ) (h2 : 1 - SU2.halfTr g₂ ≤ δ)
    (h3 : 1 - SU2.halfTr g₃ ≤ δ) (h4 : 1 - SU2.halfTr g₄ ≤ δ) :
    1 - SU2.halfTr (SU2.mul g₁ (SU2.mul g₂ (SU2.mul g₃ g₄))) ≤ 16 * δ := by
  have hb : ∀ g : SU2, 1 - SU2.halfTr g ≤ δ → chordDist g SU2.one ≤ Real.sqrt (2 * δ) := by
    intro g hg
    unfold chordDist
    rw [chordSq_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hd : chordDist (SU2.mul g₁ (SU2.mul g₂ (SU2.mul g₃ g₄))) SU2.one ≤ 4 * Real.sqrt (2 * δ) := by
    have htri := chordDist_mul4_one_le g₁ g₂ g₃ g₄
    linarith [hb g₁ h1, hb g₂ h2, hb g₃ h3, hb g₄ h4]
  have hsq : chordSq (SU2.mul g₁ (SU2.mul g₂ (SU2.mul g₃ g₄))) SU2.one ≤ 32 * δ := by
    have hpow := pow_le_pow_left₀ (chordDist_nonneg _ _) hd 2
    rw [chordDist_sq, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * δ)] at hpow
    linarith
  rw [chordSq_one] at hsq
  linarith

/-- **Exact 4-Link Plaquette Defect Triangle Inequality (`g₁ * g₂ * g₃⁻¹ * g₄⁻¹`):**
    if `1 - SU2.halfTr gᵢ ≤ δ` (`δ ≥ 0`) for `i = 1, 2, 3, 4`, then
    `1 - SU2.halfTr (g₁ * g₂ * g₃⁻¹ * g₄⁻¹) ≤ 16 * δ`. -/
theorem plaquette_defect_four_link_le {δ : ℝ} (hδ : 0 ≤ δ) {g₁ g₂ g₃ g₄ : SU2}
    (h1 : 1 - SU2.halfTr g₁ ≤ δ) (h2 : 1 - SU2.halfTr g₂ ≤ δ)
    (h3 : 1 - SU2.halfTr g₃ ≤ δ) (h4 : 1 - SU2.halfTr g₄ ≤ δ) :
    1 - SU2.halfTr (SU2.mul g₁ (SU2.mul g₂ (SU2.mul (SU2.inv g₃) (SU2.inv g₄)))) ≤ 16 * δ :=
  plaquette_defect_mul4_le hδ h1 h2 (by rwa [SU2.halfTr_inv]) (by rwa [SU2.halfTr_inv])

/-- Oriented-plaquette version: if every link `U l` lies in the small-field ball
    `1 - δ ≤ SU2.halfTr (U l)` (`δ ≥ 0`), then every plaquette satisfies
    `1 - SU2.halfTr (plaqHolonomy U p) ≤ 16 * δ`. -/
theorem plaqHolonomy_defect_le_sixteen_mul {V L : Type*} {src dst : L → V}
    {δ : ℝ} (hδ : 0 ≤ δ) (U : L → SU2)
    (hU : ∀ l : L, 1 - δ ≤ SU2.halfTr (U l)) (p : Plaq src dst) :
    1 - SU2.halfTr (plaqHolonomy U p) ≤ 16 * δ := by
  have he : ∀ e : OrientedLink src dst, 1 - SU2.halfTr (e.eval U) ≤ δ := by
    intro e
    unfold OrientedLink.eval
    cases e.dir
    · simp only [Bool.false_eq_true, ↓reduceIte, SU2.halfTr_inv]
      linarith [hU e.link]
    · simp only [↓reduceIte]
      linarith [hU e.link]
  unfold plaqHolonomy
  exact plaquette_defect_mul4_le hδ (he p.e1) (he p.e2) (he p.e3) (he p.e4)

end ChordalMetricAndPlaquetteDefect

-- ============================================================================
-- PART A, Section 2: Exact Algebraic `SU(2)` Haar Ball Volume Lower Bound
-- ============================================================================

section HaarBallVolumeLowerBound

/-- Antiderivative `F(x) = -(2 / 3) * (1 - x) * √(1 - x)` for `√(1 - x)` on `[1 - δ, 1]`. -/
private noncomputable def sqrtOneSubAnti (x : ℝ) : ℝ :=
  -(2 / 3 : ℝ) * (1 - x) * Real.sqrt (1 - x)

private lemma hasDerivAt_sqrtOneSubAnti {x : ℝ} (hx : x < 1) :
    HasDerivAt sqrtOneSubAnti (Real.sqrt (1 - x)) x := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx
  have hsq_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr hpos
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    have hsub : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    simpa using hsub
  have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t))
      ((-1) / (2 * Real.sqrt (1 - x))) x :=
    h1.sqrt hpos.ne'
  have hprod : HasDerivAt (fun t : ℝ => (1 - t) * Real.sqrt (1 - t))
      ((-1) * Real.sqrt (1 - x) + (1 - x) * ((-1) / (2 * Real.sqrt (1 - x)))) x :=
    h1.mul h2
  have hmul : HasDerivAt (fun t : ℝ => -(2 / 3 : ℝ) * ((1 - t) * Real.sqrt (1 - t)))
      (-(2 / 3 : ℝ) * ((-1) * Real.sqrt (1 - x) + (1 - x) * ((-1) / (2 * Real.sqrt (1 - x))))) x :=
    hprod.const_mul (-(2 / 3 : ℝ))
  have hfun : (fun t : ℝ => -(2 / 3 : ℝ) * ((1 - t) * Real.sqrt (1 - t))) = sqrtOneSubAnti := by
    funext t; unfold sqrtOneSubAnti; ring
  rw [hfun] at hmul
  convert hmul using 1
  field_simp [hsq_pos.ne']
  rw [Real.sq_sqrt hpos.le]
  ring

/-- Exact interval integral `∫_{1-δ}^1 √(1 - x) dx = (2 / 3) * δ ^ (3 / 2 : ℝ)` for `δ ≥ 0`. -/
theorem integral_sqrt_one_sub {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ x in (1 - δ)..1, Real.sqrt (1 - x) = (2 / 3 : ℝ) * δ ^ (3 / 2 : ℝ) := by
  have hcont : ContinuousOn sqrtOneSubAnti (Icc (1 - δ) 1) := by
    have hc : Continuous sqrtOneSubAnti := by unfold sqrtOneSubAnti; fun_prop
    exact hc.continuousOn
  have hderiv : ∀ x ∈ Ioo (1 - δ) 1, HasDerivAt sqrtOneSubAnti (Real.sqrt (1 - x)) x :=
    fun x hx => hasDerivAt_sqrtOneSubAnti hx.2
  have hint : IntervalIntegrable (fun x : ℝ => Real.sqrt (1 - x)) volume (1 - δ) 1 :=
    (show Continuous (fun x : ℝ => Real.sqrt (1 - x)) by fun_prop).intervalIntegrable (1 - δ) 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : 1 - δ ≤ 1)
    hcont hderiv hint
  rw [hftc]
  unfold sqrtOneSubAnti
  have h1 : (1 : ℝ) - (1 - δ) = δ := by ring
  rw [h1]
  have hrpow : δ * Real.sqrt δ = δ ^ (3 / 2 : ℝ) := by
    rcases eq_or_lt_of_le hδ with rfl | hpos
    · norm_num
    · rw [Real.sqrt_eq_rpow]
      calc
        δ * δ ^ (1 / 2 : ℝ) = δ ^ (1 : ℝ) * δ ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = δ ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hpos 1 (1 / 2)).symm
        _ = δ ^ (3 / 2 : ℝ) := by norm_num
  have h0 : -(2 / 3 : ℝ) * (1 - 1) * Real.sqrt (1 - 1) = 0 := by norm_num
  rw [h0, zero_sub]
  linarith [hrpow]

/-- **Exact Algebraic `SU(2)` Haar Ball Volume Lower Bound (`ENNReal` form):**
    for every `δ ∈ [0, 1]`,
    `ENNReal.ofReal ((4 / (3 * Real.pi)) * δ ^ (3 / 2 : ℝ)) ≤ su2HaarOnSU2 {g | 1 - δ ≤ SU2.halfTr g}`. -/
theorem su2HaarOnSU2_small_field_ball_lower_bound_ennreal {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ENNReal.ofReal ((4 / (3 * Real.pi)) * δ ^ (3 / 2 : ℝ)) ≤
      su2HaarOnSU2 {g : SU2 | 1 - δ ≤ SU2.halfTr g} := by
  have hset : {g : SU2 | 1 - δ ≤ SU2.halfTr g} = SU2.halfTr ⁻¹' Ici (1 - δ) := rfl
  rw [hset, ← Measure.map_apply SU2.measurable_halfTr measurableSet_Ici, map_halfTr_su2HaarOnSU2]
  unfold weylSemicircleMeasure
  rw [withDensity_apply _ measurableSet_Ici]
  have hsub : Ioc (1 - δ) 1 ⊆ Ici (1 - δ) := fun x hx => le_of_lt hx.1
  have hstep1 :
      ∫⁻ x in Ioc (1 - δ) 1,
        ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) ∂volume ≤
      ∫⁻ x in Ici (1 - δ),
        ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) ∂volume :=
    lintegral_mono_set hsub
  have hstep2 :
      ∫⁻ x in Ioc (1 - δ) 1,
        ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x)) ∂volume ≤
      ∫⁻ x in Ioc (1 - δ) 1,
        ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) ∂volume := by
    refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun x hx => ?_)
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.sqrt_le_sqrt
    have hx0 : 0 ≤ x := by linarith [hx.1, hδ1]
    have hx1 : x ≤ 1 := hx.2
    nlinarith
  have hcont : Continuous (fun x : ℝ => (2 / Real.pi) * Real.sqrt (1 - x)) := by fun_prop
  have hint_Ioc :
      IntegrableOn (fun x : ℝ => (2 / Real.pi) * Real.sqrt (1 - x)) (Ioc (1 - δ) 1) volume :=
    hcont.integrableOn_Ioc
  have hlint_eq :
      ∫⁻ x in Ioc (1 - δ) 1,
        ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x)) ∂volume =
      ENNReal.ofReal (∫ x in (1 - δ)..1, (2 / Real.pi) * Real.sqrt (1 - x)) := by
    rw [intervalIntegral.integral_of_le (by linarith : 1 - δ ≤ 1)]
    exact (ofReal_integral_eq_lintegral_ofReal hint_Ioc
      (Filter.Eventually.of_forall fun x => mul_nonneg (by positivity) (Real.sqrt_nonneg _))).symm
  have heval :
      ∫ x in (1 - δ)..1, (2 / Real.pi) * Real.sqrt (1 - x) =
        (4 / (3 * Real.pi)) * δ ^ (3 / 2 : ℝ) := by
    rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub hδ0]
    ring
  rw [hlint_eq, heval] at hstep2
  exact hstep2.trans hstep1

/-- **Exact Algebraic `SU(2)` Haar Ball Volume Lower Bound (Real form):**
    for every `δ ∈ [0, 1]`,
    `(4 / (3 * Real.pi)) * δ ^ (3 / 2 : ℝ) ≤ (su2HaarOnSU2 {g | 1 - δ ≤ SU2.halfTr g}).toReal`. -/
theorem su2HaarOnSU2_small_field_ball_lower_bound {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (4 / (3 * Real.pi)) * δ ^ (3 / 2 : ℝ) ≤
      (su2HaarOnSU2 {g : SU2 | 1 - δ ≤ SU2.halfTr g}).toReal := by
  have h := su2HaarOnSU2_small_field_ball_lower_bound_ennreal hδ0 hδ1
  have hne : su2HaarOnSU2 {g : SU2 | 1 - δ ≤ SU2.halfTr g} ≠ ⊤ := measure_ne_top _ _
  have hnn : 0 ≤ (4 / (3 * Real.pi)) * δ ^ (3 / 2 : ℝ) := by positivity
  rw [← ENNReal.toReal_ofReal hnn]
  exact ENNReal.toReal_mono hne h

end HaarBallVolumeLowerBound

-- ============================================================================
-- PART A, Section 3: All-Coupling, Volume-Uniform 4D Wilson Free-Energy UV
--                    Lower Bound
-- ============================================================================

section WilsonUVFreeEnergyBound

/-- Elementary numerical bound `48 * Real.pi ≤ Real.exp 6` (used for the explicit
    constant `6` in the UV free-energy bound). -/
private lemma forty_eight_mul_pi_le_exp_six : 48 * Real.pi ≤ Real.exp 6 := by
  have hstep : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
    have h := Real.add_one_le_exp (1 / 4 : ℝ)
    linarith
  have hpow : (5 / 4 : ℝ) ^ 24 ≤ (Real.exp (1 / 4 : ℝ)) ^ 24 :=
    pow_le_pow_left₀ (by norm_num) hstep 24
  have hexp24 : (Real.exp (1 / 4 : ℝ)) ^ 24 = Real.exp 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hnum : (192 : ℝ) ≤ (5 / 4 : ℝ) ^ 24 := by norm_num
  have hpi : 48 * Real.pi < 192 := by linarith [Real.pi_lt_four]
  linarith [hpow, hexp24]

/-- Exact logarithmic lower bound on the single-link Haar ball volume at `δ = 1 / (16 * β)`
    for every `β ≥ 1`:
    `-((3 / 2) * Real.log β + 6) ≤ Real.log ((4 / (3 * Real.pi)) * (1 / (16 * β)) ^ (3 / 2 : ℝ))`. -/
private lemma log_haar_ball_at_inv_16_beta {β : ℝ} (hβ : 1 ≤ β) :
    -((3 / 2 : ℝ) * Real.log β + 6) ≤
      Real.log ((4 / (3 * Real.pi)) * (1 / (16 * β)) ^ (3 / 2 : ℝ)) := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have h16_rpow : (16 : ℝ) ^ (3 / 2 : ℝ) = 64 := by
    have h1 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
      rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : (16 : ℝ) ^ (3 / 2 : ℝ) = (16 : ℝ) * (16 : ℝ) ^ (1 / 2 : ℝ) := by
      conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 16),
        Real.rpow_one]
    rw [h2, h1]
    norm_num
  have hrewrite :
      (4 / (3 * Real.pi)) * (1 / (16 * β)) ^ (3 / 2 : ℝ) =
        (48 * Real.pi)⁻¹ * β ^ (-(3 / 2 : ℝ)) := by
    rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by norm_num) hβpos.le,
        h16_rpow, Real.rpow_neg hβpos.le]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hrewrite, Real.log_mul (by positivity) (by positivity), Real.log_inv,
      Real.log_rpow hβpos]
  have hlog48 : Real.log (48 * Real.pi) ≤ 6 := by
    have h := Real.log_le_log (by positivity) forty_eight_mul_pi_le_exp_six
    rwa [Real.log_exp] at h
  linarith

/-- **Headline Theorem A1 (`wilson_free_energy_uv_lower_bound`):**
    For ALL `β ≥ 1` and ALL finite lattices `(L, P)` with `P.Nonempty`, restricting
    the product-Haar integral to the small-field cube `∀ l, 1 - 1 / (16 * β) ≤ halfTr (U l)`
    yields the unconditional, volume-uniform UV free-energy bound:
    `β - (1 / (P.card : ℝ)) * Real.log (wilsonZ (prodHaar L su2HaarOnSU2) β P) ≤`
    `  1 + ((Fintype.card L : ℝ) / (P.card : ℝ)) * ((3 / 2 : ℝ) * Real.log β + 6)`. -/
theorem wilson_free_energy_uv_lower_bound {V L : Type*} [Fintype L] {src dst : L → V}
    {β : ℝ} (hβ : 1 ≤ β) (P : Finset (Plaq src dst)) (hP : P.Nonempty) :
    β - (1 / (P.card : ℝ)) * Real.log (wilsonZ (prodHaar L su2HaarOnSU2) β P) ≤
      1 + ((Fintype.card L : ℝ) / (P.card : ℝ)) * ((3 / 2 : ℝ) * Real.log β + 6) := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  set δ : ℝ := 1 / (16 * β)
  have hδ0 : 0 ≤ δ := by positivity
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]
    rw [div_le_one (by positivity)]
    linarith
  set B : Set SU2 := {g : SU2 | 1 - δ ≤ SU2.halfTr g}
  have hB_meas : MeasurableSet B := measurableSet_le measurable_const SU2.measurable_halfTr
  set Cube : Set (L → SU2) := Set.univ.pi (fun _ : L => B)
  have hCube_meas : MeasurableSet Cube := MeasurableSet.univ_pi (fun _ => hB_meas)
  -- Lower bound `wilsonWeight β P U ≥ exp(|P| * (β - 1))` on the small-field cube.
  have hW_on_cube : ∀ U ∈ Cube, Real.exp ((P.card : ℝ) * (β - 1)) ≤ wilsonWeight β P U := by
    intro U hU
    have hU' : ∀ l : L, 1 - δ ≤ SU2.halfTr (U l) := fun l => hU l (Set.mem_univ l)
    have hact : (P.card : ℝ) * (1 - 1 / β) ≤ wilsonAction P U := by
      unfold wilsonAction
      have hterm : ∀ p ∈ P, (1 - 1 / β : ℝ) ≤ SU2.halfTr (plaqHolonomy U p) := by
        intro p _
        have hdef := plaqHolonomy_defect_le_sixteen_mul hδ0 U hU' p
        have h16 : 16 * δ = 1 / β := by
          dsimp only [δ]
          field_simp [hβpos.ne']
        linarith
      calc
        (P.card : ℝ) * (1 - 1 / β) = ∑ _p ∈ P, (1 - 1 / β : ℝ) := by simp; ring
        _ ≤ ∑ p ∈ P, SU2.halfTr (plaqHolonomy U p) := Finset.sum_le_sum hterm
    unfold wilsonWeight
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hact hβpos.le
    have hsimp : β * ((P.card : ℝ) * (1 - 1 / β)) = (P.card : ℝ) * (β - 1) := by
      field_simp [hβpos.ne']
    linarith
  -- Restrict `wilsonZ` integral to `Cube`.
  set μ := prodHaar L su2HaarOnSU2
  have hZ_ge_cube :
      Real.exp ((P.card : ℝ) * (β - 1)) * (μ Cube).toReal ≤ wilsonZ μ β P := by
    have h1 :
        ∫ U in Cube, Real.exp ((P.card : ℝ) * (β - 1)) ∂μ ≤
          ∫ U in Cube, wilsonWeight β P U ∂μ := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ Cube))
        (integrable_wilsonWeight μ β P).integrableOn hCube_meas hW_on_cube
    have h2 : ∫ U in Cube, wilsonWeight β P U ∂μ ≤ ∫ U, wilsonWeight β P U ∂μ :=
      setIntegral_le_integral (integrable_wilsonWeight μ β P)
        (Filter.Eventually.of_forall fun U => (wilsonWeight_pos β P U).le)
    have hconst :
        ∫ _U in Cube, Real.exp ((P.card : ℝ) * (β - 1)) ∂μ =
          (μ Cube).toReal * Real.exp ((P.card : ℝ) * (β - 1)) := by
      simp [Measure.real, smul_eq_mul]
    rw [hconst, mul_comm] at h1
    exact h1.trans h2
  -- Evaluate `μ Cube = (su2HaarOnSU2 B) ^ |L|` and apply the Haar ball volume lower bound.
  have hCube_vol :
      ((4 / (3 * Real.pi)) * δ ^ (3 / 2 : ℝ)) ^ (Fintype.card L) ≤ (μ Cube).toReal := by
    have hpi : μ Cube = (su2HaarOnSU2 B) ^ (Fintype.card L) := by
      dsimp only [μ, prodHaar, Cube]
      rw [Measure.pi_pi]
      simp [Finset.prod_const]
    rw [hpi, ENNReal.toReal_pow]
    exact pow_le_pow_left₀ (by positivity) (su2HaarOnSU2_small_field_ball_lower_bound hδ0 hδ1) _
  have hvol_pos : 0 < (4 / (3 * Real.pi)) * δ ^ (3 / 2 : ℝ) := by positivity
  have hZ_lower :
      Real.exp ((P.card : ℝ) * (β - 1)) *
        ((4 / (3 * Real.pi)) * δ ^ (3 / 2 : ℝ)) ^ (Fintype.card L) ≤ wilsonZ μ β P :=
    (mul_le_mul_of_nonneg_left hCube_vol (Real.exp_pos _).le).trans hZ_ge_cube
  -- Take logarithms and divide by `|P| > 0`.
  have hlog := Real.log_le_log (by positivity) hZ_lower
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hvol_pos _).ne',
      Real.log_exp, Real.log_pow] at hlog
  have hlog_ball := log_haar_ball_at_inv_16_beta hβ
  have hL_nn : (0 : ℝ) ≤ (Fintype.card L : ℝ) := Nat.cast_nonneg _
  have hL_bound :
      (Fintype.card L : ℝ) * -((3 / 2 : ℝ) * Real.log β + 6) ≤
        (Fintype.card L : ℝ) * Real.log ((4 / (3 * Real.pi)) * δ ^ (3 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog_ball hL_nn
  have hcomb :
      (P.card : ℝ) * (β - 1) - (Fintype.card L : ℝ) * ((3 / 2 : ℝ) * Real.log β + 6) ≤
        Real.log (wilsonZ μ β P) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hcomb hPpos.le
  have hL_simp :
      ((P.card : ℝ) * (β - 1) - (Fintype.card L : ℝ) * ((3 / 2 : ℝ) * Real.log β + 6)) / (P.card : ℝ) =
        β - 1 - ((Fintype.card L : ℝ) / (P.card : ℝ)) * ((3 / 2 : ℝ) * Real.log β + 6) := by
    field_simp [hPpos.ne']
  rw [hL_simp] at hdiv
  rw [one_div_mul_eq_div]
  linarith

end WilsonUVFreeEnergyBound

-- ============================================================================
-- PART A, Section 4: Free-Energy Convexity & Unconditional All-Coupling
--                    Volume-Uniform UV Plaquette Concentration
-- ============================================================================

section FreeEnergyConvexityAndPlaquetteConcentration

variable {V L : Type*} {src dst : L → V}

/-- Average plaquette expectation
    `(1 / |P|) * ∑_{p ∈ P} E_{β,P}[SU2.halfTr (plaqHolonomy U p)]`. -/
noncomputable def avgPlaqExpect (μ₀ : Measure (L → SU2)) (β : ℝ)
    (P : Finset (Plaq src dst)) : ℝ :=
  (1 / (P.card : ℝ)) * ∑ p ∈ P, wilsonExpect μ₀ β P (fun U => SU2.halfTr (plaqHolonomy U p))

/-- Normalized Wilson free energy `(1 / |P|) * Real.log (wilsonZ μ₀ β P)`. -/
noncomputable def wilsonFreeEnergy (μ₀ : Measure (L → SU2)) (P : Finset (Plaq src dst))
    (β : ℝ) : ℝ :=
  (1 / (P.card : ℝ)) * Real.log (wilsonZ μ₀ β P)

/-- Exact identity relating `avgPlaqExpect` to the expectation of `wilsonAction P`. -/
lemma avgPlaqExpect_eq_div_card_mul_action (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) :
    avgPlaqExpect μ₀ β P = (1 / (P.card : ℝ)) * wilsonExpect μ₀ β P (wilsonAction P) := by
  unfold avgPlaqExpect wilsonExpect wilsonAction
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  have hint : ∀ p ∈ P, Integrable (fun U => SU2.halfTr (plaqHolonomy U p) * wilsonWeight β P U) μ₀ := by
    intro p _
    refine Integrable.of_bound
      ((SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)).mul
        (measurable_wilsonWeight β P)).aestronglyMeasurable
      (Real.exp (|β| * (P.card : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
    exact (mul_le_mul_of_nonneg_right (SU2.abs_halfTr_le_one _) (wilsonWeight_pos β P U).le).trans
      (by simpa using (wilsonWeight_pos_and_bounded β P U).2)
  rw [← integral_finsetSum P hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [Finset.sum_mul]

/-- Exact derivative of the partition function `wilsonZ μ₀ β P` with respect to `β`:
    `d/dβ [Z(β)] = ∫ S_P(U) exp(β S_P(U)) dμ₀(U)`. -/
theorem hasDerivAt_wilsonZ (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (P : Finset (Plaq src dst)) (β₀ : ℝ) :
    HasDerivAt (fun β => wilsonZ μ₀ β P)
      (∫ U, wilsonAction P U * wilsonWeight β₀ P U ∂μ₀) β₀ := by
  let F : ℝ → (L → SU2) → ℝ := fun β U => wilsonWeight β P U
  let F' : ℝ → (L → SU2) → ℝ := fun β U => wilsonAction P U * wilsonWeight β P U
  let B : (L → SU2) → ℝ := fun _ => (P.card : ℝ) * Real.exp ((|β₀| + 1) * (P.card : ℝ))
  have h1 : ∀ᶠ β in 𝓝 β₀, AEStronglyMeasurable (F β) μ₀ :=
    Filter.Eventually.of_forall fun β => (measurable_wilsonWeight β P).aestronglyMeasurable
  have h2 : Integrable (F β₀) μ₀ := integrable_wilsonWeight μ₀ β₀ P
  have h3 : AEStronglyMeasurable (F' β₀) μ₀ :=
    ((measurable_wilsonAction P).mul (measurable_wilsonWeight β₀ P)).aestronglyMeasurable
  have h4 : ∀ᵐ U ∂μ₀, ∀ β ∈ Metric.ball β₀ 1, ‖F' β U‖ ≤ B U := by
    refine Filter.Eventually.of_forall fun U β hβ => ?_
    dsimp only [F', B]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
    have hβabs : |β| ≤ |β₀| + 1 := by
      have hdist : |β - β₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hβ
      have htri : |β| ≤ |β - β₀| + |β₀| := by simpa using abs_add_le (β - β₀) β₀
      linarith
    have hw : wilsonWeight β P U ≤ Real.exp ((|β₀| + 1) * (P.card : ℝ)) :=
      (wilsonWeight_pos_and_bounded β P U).2.trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβabs (Nat.cast_nonneg _)))
    exact mul_le_mul (abs_wilsonAction_le P U) hw (wilsonWeight_pos β P U).le (Nat.cast_nonneg _)
  have h5 : Integrable B μ₀ := integrable_const _
  have h6 : ∀ᵐ U ∂μ₀, ∀ β ∈ Metric.ball β₀ 1, HasDerivAt (fun b => F b U) (F' β U) β := by
    refine Filter.Eventually.of_forall fun U β _ => ?_
    dsimp only [F, F', wilsonWeight]
    have hlin : HasDerivAt (fun b : ℝ => b * wilsonAction P U) (wilsonAction P U) β := by
      simpa using (hasDerivAt_id β).mul_const (wilsonAction P U)
    simpa [mul_comm] using hlin.exp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds β₀ zero_lt_one)
    h1 h2 h3 h4 h5 h6).2

/-- Exact derivative of `∫ S_P(U) exp(β S_P(U)) dμ₀(U)` with respect to `β`:
    equals `∫ S_P(U)² exp(β S_P(U)) dμ₀(U)`. -/
private lemma hasDerivAt_wilsonAction_integral (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (P : Finset (Plaq src dst)) (β₀ : ℝ) :
    HasDerivAt (fun β => ∫ U, wilsonAction P U * wilsonWeight β P U ∂μ₀)
      (∫ U, (wilsonAction P U) ^ 2 * wilsonWeight β₀ P U ∂μ₀) β₀ := by
  let F : ℝ → (L → SU2) → ℝ := fun β U => wilsonAction P U * wilsonWeight β P U
  let F' : ℝ → (L → SU2) → ℝ := fun β U => (wilsonAction P U) ^ 2 * wilsonWeight β P U
  let B : (L → SU2) → ℝ := fun _ => (P.card : ℝ) ^ 2 * Real.exp ((|β₀| + 1) * (P.card : ℝ))
  have h1 : ∀ᶠ β in 𝓝 β₀, AEStronglyMeasurable (F β) μ₀ :=
    Filter.Eventually.of_forall fun β =>
      ((measurable_wilsonAction P).mul (measurable_wilsonWeight β P)).aestronglyMeasurable
  have h2 : Integrable (F β₀) μ₀ := by
    refine Integrable.of_bound
      ((measurable_wilsonAction P).mul (measurable_wilsonWeight β₀ P)).aestronglyMeasurable
      ((P.card : ℝ) * Real.exp (|β₀| * (P.card : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β₀ P U)]
    exact mul_le_mul (abs_wilsonAction_le P U) (wilsonWeight_pos_and_bounded β₀ P U).2
      (wilsonWeight_pos β₀ P U).le (Nat.cast_nonneg _)
  have h3 : AEStronglyMeasurable (F' β₀) μ₀ :=
    (((measurable_wilsonAction P).pow_const 2).mul (measurable_wilsonWeight β₀ P)).aestronglyMeasurable
  have h4 : ∀ᵐ U ∂μ₀, ∀ β ∈ Metric.ball β₀ 1, ‖F' β U‖ ≤ B U := by
    refine Filter.Eventually.of_forall fun U β hβ => ?_
    dsimp only [F', B]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (wilsonWeight_pos β P U)]
    have hβabs : |β| ≤ |β₀| + 1 := by
      have hdist : |β - β₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hβ
      have htri : |β| ≤ |β - β₀| + |β₀| := by simpa using abs_add_le (β - β₀) β₀
      linarith
    have hw : wilsonWeight β P U ≤ Real.exp ((|β₀| + 1) * (P.card : ℝ)) :=
      (wilsonWeight_pos_and_bounded β P U).2.trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβabs (Nat.cast_nonneg _)))
    have hsq : (wilsonAction P U) ^ 2 ≤ (P.card : ℝ) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_wilsonAction_le P U) 2
    exact mul_le_mul hsq hw (wilsonWeight_pos β P U).le (sq_nonneg _)
  have h5 : Integrable B μ₀ := integrable_const _
  have h6 : ∀ᵐ U ∂μ₀, ∀ β ∈ Metric.ball β₀ 1, HasDerivAt (fun b => F b U) (F' β U) β := by
    refine Filter.Eventually.of_forall fun U β _ => ?_
    dsimp only [F, F', wilsonWeight]
    have hlin : HasDerivAt (fun b : ℝ => b * wilsonAction P U) (wilsonAction P U) β := by
      simpa using (hasDerivAt_id β).mul_const (wilsonAction P U)
    have hprod := hlin.exp.const_mul (wilsonAction P U)
    have hderiv_eq : wilsonAction P U * (Real.exp (β * wilsonAction P U) * wilsonAction P U) =
        wilsonAction P U ^ 2 * Real.exp (β * wilsonAction P U) := by ring
    rwa [hderiv_eq] at hprod
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds β₀ zero_lt_one)
    h1 h2 h3 h4 h5 h6).2

/-- **First Derivative of the Wilson Free Energy:**
    `d/dβ [wilsonFreeEnergy μ₀ P β] = avgPlaqExpect μ₀ β P`. -/
theorem hasDerivAt_wilsonFreeEnergy (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (P : Finset (Plaq src dst)) (β : ℝ) :
    HasDerivAt (wilsonFreeEnergy μ₀ P) (avgPlaqExpect μ₀ β P) β := by
  have hZ := hasDerivAt_wilsonZ μ₀ P β
  have hZpos : 0 < wilsonZ μ₀ β P := wilsonZ_pos μ₀ β P
  have hlog := (hZ.log hZpos.ne').const_mul (1 / (P.card : ℝ))
  rw [avgPlaqExpect_eq_div_card_mul_action]
  unfold wilsonFreeEnergy wilsonExpect
  have hderiv_eq :
      1 / (P.card : ℝ) * ((∫ U, wilsonAction P U * wilsonWeight β P U ∂μ₀) / wilsonZ μ₀ β P) =
        1 / (P.card : ℝ) * ((wilsonZ μ₀ β P)⁻¹ * ∫ U, wilsonAction P U * wilsonWeight β P U ∂μ₀) := by
    ring
  rwa [hderiv_eq] at hlog

/-- **Second Derivative of the Wilson Free Energy (Convexity):**
    `d/dβ [avgPlaqExpect μ₀ β P] = (1 / |P|) * Var_{β,P}(S_P) ≥ 0`. -/
theorem hasDerivAt_avgPlaqExpect (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (P : Finset (Plaq src dst)) (β : ℝ) :
    HasDerivAt (fun b => avgPlaqExpect μ₀ b P)
      ((1 / (P.card : ℝ)) *
        wilsonExpect μ₀ β P (fun U => (wilsonAction P U - wilsonExpect μ₀ β P (wilsonAction P)) ^ 2)) β := by
  have hfun : (fun b => avgPlaqExpect μ₀ b P) =
      fun b => (1 / (P.card : ℝ)) * ((∫ U, wilsonAction P U * wilsonWeight b P U ∂μ₀) / wilsonZ μ₀ b P) := by
    funext b
    rw [avgPlaqExpect_eq_div_card_mul_action]
    unfold wilsonExpect
    ring
  rw [hfun]
  have hZ := hasDerivAt_wilsonZ μ₀ P β
  have hN := hasDerivAt_wilsonAction_integral μ₀ P β
  have hZpos : 0 < wilsonZ μ₀ β P := wilsonZ_pos μ₀ β P
  have hquot := (hN.div hZ hZpos.ne').const_mul (1 / (P.card : ℝ))
  -- Expand `wilsonExpect μ₀ β P (fun U => (S_P U - m)²)` into `E[S_P²] - m²`.
  set m := wilsonExpect μ₀ β P (wilsonAction P)
  have hi2 : Integrable (fun U => (wilsonAction P U) ^ 2 * wilsonWeight β P U) μ₀ := by
    refine Integrable.of_bound
      (((measurable_wilsonAction P).pow_const 2).mul (measurable_wilsonWeight β P)).aestronglyMeasurable
      ((P.card : ℝ) ^ 2 * Real.exp (|β| * (P.card : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (wilsonWeight_pos β P U)]
    have hsq : (wilsonAction P U) ^ 2 ≤ (P.card : ℝ) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_wilsonAction_le P U) 2
    exact mul_le_mul hsq (wilsonWeight_pos_and_bounded β P U).2 (wilsonWeight_pos β P U).le (sq_nonneg _)
  have hi1 : Integrable (fun U => (2 * m) * (wilsonAction P U * wilsonWeight β P U)) μ₀ := by
    refine (Integrable.of_bound
      ((measurable_wilsonAction P).mul (measurable_wilsonWeight β P)).aestronglyMeasurable
      ((P.card : ℝ) * Real.exp (|β| * (P.card : ℝ))) (Filter.Eventually.of_forall fun U => ?_)).const_mul (2 * m)
    change |wilsonAction P U * wilsonWeight β P U| ≤ _
    rw [abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
    exact mul_le_mul (abs_wilsonAction_le P U) (wilsonWeight_pos_and_bounded β P U).2
      (wilsonWeight_pos β P U).le (Nat.cast_nonneg _)
  have hi0 : Integrable (fun U => m ^ 2 * wilsonWeight β P U) μ₀ :=
    (integrable_wilsonWeight μ₀ β P).const_mul (m ^ 2)
  have hi21 : Integrable (fun U =>
      (wilsonAction P U) ^ 2 * wilsonWeight β P U -
        (2 * m) * (wilsonAction P U * wilsonWeight β P U)) μ₀ := hi2.sub hi1
  have hvar_eq :
      wilsonExpect μ₀ β P (fun U => (wilsonAction P U - m) ^ 2) =
        ((∫ U, (wilsonAction P U) ^ 2 * wilsonWeight β P U ∂μ₀) * wilsonZ μ₀ β P -
          (∫ U, wilsonAction P U * wilsonWeight β P U ∂μ₀) *
            (∫ U, wilsonAction P U * wilsonWeight β P U ∂μ₀)) / (wilsonZ μ₀ β P) ^ 2 := by
    unfold wilsonExpect
    have hpt :
        (fun U => (wilsonAction P U - m) ^ 2 * wilsonWeight β P U) =
          fun U =>
            ((wilsonAction P U) ^ 2 * wilsonWeight β P U -
              (2 * m) * (wilsonAction P U * wilsonWeight β P U)) +
              m ^ 2 * wilsonWeight β P U := by
      funext U; ring
    rw [hpt, integral_add hi21 hi0, integral_sub hi2 hi1,
        integral_const_mul, integral_const_mul]
    change (wilsonZ μ₀ β P)⁻¹ *
      ((∫ U, (wilsonAction P U) ^ 2 * wilsonWeight β P U ∂μ₀) -
        2 * m * (∫ U, wilsonAction P U * wilsonWeight β P U ∂μ₀) +
        m ^ 2 * wilsonZ μ₀ β P) = _
    dsimp only [m]
    unfold wilsonExpect
    field_simp [hZpos.ne']
    ring
  rw [hvar_eq]
  exact hquot

/-- Exact Gibbs / Jensen free-energy tangent inequality for any probability measure `μ₀`
    and any coupling `β : ℝ`:
    `Real.log (wilsonZ μ₀ β P) ≤ β * wilsonExpect μ₀ β P (wilsonAction P)`. -/
theorem log_wilsonZ_le_beta_mul_expect_action (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) :
    Real.log (wilsonZ μ₀ β P) ≤ β * wilsonExpect μ₀ β P (wilsonAction P) := by
  have hZpos : 0 < wilsonZ μ₀ β P := wilsonZ_pos μ₀ β P
  set m := wilsonExpect μ₀ β P (wilsonAction P)
  have hpt : ∀ U : L → SU2,
      Real.exp (-β * m) * (1 - β * (wilsonAction P U - m)) * wilsonWeight β P U ≤ 1 := by
    intro U
    have hexp_ge : 1 - β * (wilsonAction P U - m) ≤ Real.exp (-β * (wilsonAction P U - m)) := by
      have h := Real.add_one_le_exp (-β * (wilsonAction P U - m))
      linarith
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos (-β * m)).le
    rw [← Real.exp_add] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul (wilsonWeight_pos β P U).le
    unfold wilsonWeight at hmul2 ⊢
    rw [← Real.exp_add] at hmul2
    have hzero : -β * m + -β * (wilsonAction P U - m) + β * wilsonAction P U = 0 := by ring
    rwa [hzero, Real.exp_zero] at hmul2
  have hiS : Integrable (fun U => wilsonAction P U * wilsonWeight β P U) μ₀ := by
    refine Integrable.of_bound
      ((measurable_wilsonAction P).mul (measurable_wilsonWeight β P)).aestronglyMeasurable
      ((P.card : ℝ) * Real.exp (|β| * (P.card : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
    exact mul_le_mul (abs_wilsonAction_le P U) (wilsonWeight_pos_and_bounded β P U).2
      (wilsonWeight_pos β P U).le (Nat.cast_nonneg _)
  have hiL :
      Integrable (fun U => Real.exp (-β * m) * (1 - β * (wilsonAction P U - m)) * wilsonWeight β P U) μ₀ := by
    have hrew :
        (fun U => Real.exp (-β * m) * (1 - β * (wilsonAction P U - m)) * wilsonWeight β P U) =
          fun U =>
            (Real.exp (-β * m) * (1 + β * m)) * wilsonWeight β P U -
              (Real.exp (-β * m) * β) * (wilsonAction P U * wilsonWeight β P U) := by
      funext U; ring
    rw [hrew]
    exact ((integrable_wilsonWeight μ₀ β P).const_mul _).sub (hiS.const_mul _)
  have hint := integral_mono hiL (integrable_const (1 : ℝ)) hpt
  have hrhs : ∫ _U : L → SU2, (1 : ℝ) ∂μ₀ = 1 := by simp
  have hlhs :
      ∫ U, Real.exp (-β * m) * (1 - β * (wilsonAction P U - m)) * wilsonWeight β P U ∂μ₀ =
        Real.exp (-β * m) * wilsonZ μ₀ β P := by
    have hrew :
        (fun U => Real.exp (-β * m) * (1 - β * (wilsonAction P U - m)) * wilsonWeight β P U) =
          fun U =>
            (Real.exp (-β * m) * (1 + β * m)) * wilsonWeight β P U -
              (Real.exp (-β * m) * β) * (wilsonAction P U * wilsonWeight β P U) := by
      funext U; ring
    rw [hrew, integral_sub ((integrable_wilsonWeight μ₀ β P).const_mul _) (hiS.const_mul _),
        integral_const_mul, integral_const_mul]
    have hm_eq : ∫ U, wilsonAction P U * wilsonWeight β P U ∂μ₀ = m * wilsonZ μ₀ β P := by
      dsimp only [m]
      unfold wilsonExpect
      field_simp [hZpos.ne']
    change Real.exp (-β * m) * (1 + β * m) * wilsonZ μ₀ β P -
      Real.exp (-β * m) * β * (∫ U, wilsonAction P U * wilsonWeight β P U ∂μ₀) = _
    rw [hm_eq]
    ring
  rw [hlhs, hrhs] at hint
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hZpos) hint
  rw [Real.log_mul (Real.exp_pos _).ne' hZpos.ne', Real.log_exp, Real.log_one] at hlog
  linarith

/-- Uniform lower bound `0 ≤ 1 - avgPlaqExpect μ₀ β P` for any probability measure `μ₀`. -/
theorem one_sub_avgPlaqExpect_nonneg (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) (hP : P.Nonempty) :
    0 ≤ 1 - avgPlaqExpect μ₀ β P := by
  have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  unfold avgPlaqExpect
  have hsum :
      ∑ p ∈ P, wilsonExpect μ₀ β P (fun U => SU2.halfTr (plaqHolonomy U p)) ≤ (P.card : ℝ) := by
    calc
      ∑ p ∈ P, wilsonExpect μ₀ β P (fun U => SU2.halfTr (plaqHolonomy U p))
          ≤ ∑ _p ∈ P, (1 : ℝ) :=
            Finset.sum_le_sum fun p _ => (abs_le.mp (abs_wilsonExpect_plaq_le_one μ₀ β P p)).2
      _ = (P.card : ℝ) := by simp
  have havg : (1 / (P.card : ℝ)) *
      ∑ p ∈ P, wilsonExpect μ₀ β P (fun U => SU2.halfTr (plaqHolonomy U p)) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one hPpos]
    exact hsum
  linarith

/-- **Headline Theorem A2 (`wilson_uv_plaquette_concentration_all_beta`):**
    UNCONDITIONAL ALL-COUPLING, VOLUME-UNIFORM UV PLAQUETTE CONCENTRATION BOUND:
    for ALL `β ≥ 1` and ALL finite lattices `(L, P)` with `P.Nonempty`:
    `0 ≤ 1 - avgPlaqExpect (prodHaar L su2HaarOnSU2) β P ∧`
    `1 - avgPlaqExpect (prodHaar L su2HaarOnSU2) β P ≤`
    `  (1 + ((Fintype.card L : ℝ) / (P.card : ℝ)) * ((3 / 2 : ℝ) * Real.log β + 6)) / β`. -/
theorem wilson_uv_plaquette_concentration_all_beta [Fintype L]
    {β : ℝ} (hβ : 1 ≤ β) (P : Finset (Plaq src dst)) (hP : P.Nonempty) :
    0 ≤ 1 - avgPlaqExpect (prodHaar L su2HaarOnSU2) β P ∧
    1 - avgPlaqExpect (prodHaar L su2HaarOnSU2) β P ≤
      (1 + ((Fintype.card L : ℝ) / (P.card : ℝ)) * ((3 / 2 : ℝ) * Real.log β + 6)) / β := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  refine ⟨one_sub_avgPlaqExpect_nonneg (prodHaar L su2HaarOnSU2) β P hP, ?_⟩
  have hfree := wilson_free_energy_uv_lower_bound (L := L) hβ P hP
  have hgibbs := log_wilsonZ_le_beta_mul_expect_action (prodHaar L su2HaarOnSU2) β P
  have hdiv_gibbs :
      (1 / (P.card : ℝ)) * Real.log (wilsonZ (prodHaar L su2HaarOnSU2) β P) ≤
        β * avgPlaqExpect (prodHaar L su2HaarOnSU2) β P := by
    rw [avgPlaqExpect_eq_div_card_mul_action]
    have hmul := mul_le_mul_of_nonneg_left hgibbs (by positivity : (0 : ℝ) ≤ 1 / (P.card : ℝ))
    linarith
  have hbeta_mul :
      β * (1 - avgPlaqExpect (prodHaar L su2HaarOnSU2) β P) ≤
        1 + ((Fintype.card L : ℝ) / (P.card : ℝ)) * ((3 / 2 : ℝ) * Real.log β + 6) := by
    linarith
  exact (le_div_iff₀ hβpos).mpr (by linarith)

end FreeEnergyConvexityAndPlaquetteConcentration

-- ============================================================================
-- PART A, Section 5: Continuum Trajectory Specialization (`su2Beta1Loop Λ a → +∞`)
-- ============================================================================

section ContinuumTrajectoryUVConcentration

/-- Explicit volume-uniform UV plaquette defect upper bound for link-to-plaquette
    ratio bound `R` and coupling `β`:
    `uvPlaqDefectBound R β = (1 + R * ((3 / 2) * Real.log β + 6)) / β`. -/
noncomputable def uvPlaqDefectBound (R β : ℝ) : ℝ :=
  (1 + R * ((3 / 2 : ℝ) * Real.log β + 6)) / β

/-- Elementary asymptotic limit `Real.log β / β → 0` as `β → +∞`. -/
private lemma tendsto_log_div_self_atTop :
    Tendsto (fun β : ℝ => Real.log β / β) atTop (𝓝 0) := by
  have hupper : Tendsto (fun β : ℝ => 2 / Real.sqrt β) atTop (𝓝 0) := by
    have hsqrt : Tendsto Real.sqrt atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨max b 0 ^ 2, fun x hx => by
        have h := Real.sqrt_le_sqrt hx
        rw [Real.sqrt_sq (le_max_right b 0)] at h
        exact (le_max_left b 0).trans h⟩
    have hinv : Tendsto (fun β : ℝ => (Real.sqrt β)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    simpa [div_eq_mul_inv] using hinv.const_mul (2 : ℝ)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    exact div_nonneg (Real.log_nonneg hβ) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
    have hsq_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβpos
    have hlog_sq : Real.log β = 2 * Real.log (Real.sqrt β) := by
      conv_lhs => rw [← Real.sq_sqrt hβpos.le]
      rw [Real.log_pow]
      norm_num
    have hle : Real.log (Real.sqrt β) ≤ Real.sqrt β :=
      (Real.log_le_sub_one_of_pos hsq_pos).trans (by linarith)
    rw [hlog_sq, div_le_div_iff₀ hβpos hsq_pos]
    have hsq_eq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβpos.le
    nlinarith

/-- `uvPlaqDefectBound R β → 0` as `β → +∞` for every ratio bound `R : ℝ`. -/
theorem tendsto_uvPlaqDefectBound_atTop (R : ℝ) :
    Tendsto (fun β : ℝ => uvPlaqDefectBound R β) atTop (𝓝 0) := by
  have hrew :
      (fun β : ℝ => uvPlaqDefectBound R β) =
        fun β => (1 + 6 * R) * β⁻¹ + ((3 / 2 : ℝ) * R) * (Real.log β / β) := by
    funext β
    unfold uvPlaqDefectBound
    ring
  rw [hrew]
  have h1 : Tendsto (fun β : ℝ => (1 + 6 * R) * β⁻¹) atTop (𝓝 ((1 + 6 * R) * 0)) :=
    tendsto_inv_atTop_zero.const_mul (1 + 6 * R)
  have h2 : Tendsto (fun β : ℝ => ((3 / 2 : ℝ) * R) * (Real.log β / β)) atTop
      (𝓝 (((3 / 2 : ℝ) * R) * 0)) :=
    tendsto_log_div_self_atTop.const_mul ((3 / 2 : ℝ) * R)
  simpa using h1.add h2

/-- Along the 4D `SU(2)` 1-loop continuum trajectory `su2Beta1Loop Λ a`,
    `uvPlaqDefectBound R (su2Beta1Loop Λ a) → 0` as `a → 0⁺`. -/
theorem uvPlaqDefectBound_tendsto_zero_continuum {Λ : ℝ} (hΛ : 0 < Λ) (R : ℝ) :
    Tendsto (fun a : ℝ => uvPlaqDefectBound R (su2Beta1Loop Λ a)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_uvPlaqDefectBound_atTop R).comp (su2Beta1Loop_tendsto_atTop hΛ)

/-- **Headline Theorem A3 (`wilson_uv_plaquette_concentration_continuum_trajectory`):**
    Uniform-in-volume UV plaquette concentration along the 4D `SU(2)` 1-loop
    continuum trajectory `β(a) = su2Beta1Loop Λ a`: for any `Λ > 0`, any ratio
    bound `R ≥ 0`, every lattice spacing `0 < a ≤ Λ⁻¹ * Real.exp (-(8 * su2B0)⁻¹)`,
    and EVERY finite lattice `(L, P)` with `P.Nonempty` and `|L| / |P| ≤ R`:
    `0 ≤ 1 - avgPlaqExpect (prodHaar L su2HaarOnSU2) (su2Beta1Loop Λ a) P ≤ uvPlaqDefectBound R (su2Beta1Loop Λ a)`,
    where `uvPlaqDefectBound R (su2Beta1Loop Λ a) → 0` as `a → 0⁺`. -/
theorem wilson_uv_plaquette_concentration_continuum_trajectory
    {V L : Type*} [Fintype L] {src dst : L → V}
    {Λ a R : ℝ} (hΛ : 0 < Λ) (ha : 0 < a)
    (ha_le : a ≤ Λ⁻¹ * Real.exp (-(8 * su2B0)⁻¹))
    (P : Finset (Plaq src dst)) (hP : P.Nonempty)
    (hR : (Fintype.card L : ℝ) / (P.card : ℝ) ≤ R) :
    0 ≤ 1 - avgPlaqExpect (prodHaar L su2HaarOnSU2) (su2Beta1Loop Λ a) P ∧
    1 - avgPlaqExpect (prodHaar L su2HaarOnSU2) (su2Beta1Loop Λ a) P ≤
      uvPlaqDefectBound R (su2Beta1Loop Λ a) := by
  have hβ : 1 ≤ su2Beta1Loop Λ a := one_le_su2Beta1Loop hΛ ha ha_le
  have hβpos : 0 < su2Beta1Loop Λ a := lt_of_lt_of_le zero_lt_one hβ
  have hconc := wilson_uv_plaquette_concentration_all_beta (L := L) hβ P hP
  refine ⟨hconc.1, hconc.2.trans ?_⟩
  unfold uvPlaqDefectBound
  apply div_le_div_of_nonneg_right _ hβpos.le
  have hlog_nn : 0 ≤ (3 / 2 : ℝ) * Real.log (su2Beta1Loop Λ a) + 6 := by
    have := Real.log_nonneg hβ
    linarith
  nlinarith

/-- **Headline Theorem A4 (`infinite_vol_uv_plaquette_concentration_continuum`):**
    Passing to infinite-volume subsequential limits: if for every `β ≥ 1`, `ω_avg β`
    is a subsequential limit of finite-volume average plaquette expectations on a
    sequence of lattices with uniform link-to-plaquette ratio `|L_n| / |P_n| ≤ R`,
    then `0 ≤ 1 - ω_avg β ≤ uvPlaqDefectBound R β` for all `β ≥ 1`, and along the
    continuum trajectory `su2Beta1Loop Λ a`, `1 - ω_avg (su2Beta1Loop Λ a) → 0`
    as `a → 0⁺`. -/
theorem infinite_vol_uv_plaquette_concentration_continuum
    (lat : ℕ → FiniteLattice) (R : ℝ)
    (hNonempty : ∀ n, (lat n).plaqs.Nonempty)
    (hRatio : ∀ n, letI := (lat n).fintypeL;
      (Fintype.card (lat n).L : ℝ) / ((lat n).plaqs.card : ℝ) ≤ R)
    (ω_avg : ℝ → ℝ)
    (hSubseq : ∀ β : ℝ, 1 ≤ β →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k =>
          letI := (lat (φ k)).fintypeL
          avgPlaqExpect (prodHaar (lat (φ k)).L su2HaarOnSU2) β (lat (φ k)).plaqs)
          atTop (𝓝 (ω_avg β))) :
    (∀ β : ℝ, 1 ≤ β → 0 ≤ 1 - ω_avg β ∧ 1 - ω_avg β ≤ uvPlaqDefectBound R β) ∧
    (∀ {Λ : ℝ}, 0 < Λ →
      Tendsto (fun a : ℝ => 1 - ω_avg (su2Beta1Loop Λ a)) (𝓝[>] 0) (𝓝 0)) := by
  have hbound : ∀ β : ℝ, 1 ≤ β → 0 ≤ 1 - ω_avg β ∧ 1 - ω_avg β ≤ uvPlaqDefectBound R β := by
    intro β hβ
    rcases hSubseq β hβ with ⟨φ, _, hconv⟩
    have hlim :
        Tendsto (fun k =>
          letI := (lat (φ k)).fintypeL
          1 - avgPlaqExpect (prodHaar (lat (φ k)).L su2HaarOnSU2) β (lat (φ k)).plaqs)
          atTop (𝓝 (1 - ω_avg β)) :=
      tendsto_const_nhds.sub hconv
    have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
    have hlog_nn : 0 ≤ (3 / 2 : ℝ) * Real.log β + 6 := by linarith [Real.log_nonneg hβ]
    have hge : ∀ k,
        letI := (lat (φ k)).fintypeL
        0 ≤ 1 - avgPlaqExpect (prodHaar (lat (φ k)).L su2HaarOnSU2) β (lat (φ k)).plaqs := by
      intro k
      letI := (lat (φ k)).fintypeL
      exact (wilson_uv_plaquette_concentration_all_beta (L := (lat (φ k)).L) hβ
        (lat (φ k)).plaqs (hNonempty (φ k))).1
    have hle : ∀ k,
        letI := (lat (φ k)).fintypeL
        1 - avgPlaqExpect (prodHaar (lat (φ k)).L su2HaarOnSU2) β (lat (φ k)).plaqs ≤
          uvPlaqDefectBound R β := by
      intro k
      letI := (lat (φ k)).fintypeL
      have hc := (wilson_uv_plaquette_concentration_all_beta (L := (lat (φ k)).L) hβ
        (lat (φ k)).plaqs (hNonempty (φ k))).2
      refine hc.trans ?_
      unfold uvPlaqDefectBound
      apply div_le_div_of_nonneg_right _ hβpos.le
      have hr := hRatio (φ k)
      nlinarith
    exact ⟨ge_of_tendsto hlim (Filter.Eventually.of_forall hge),
           le_of_tendsto hlim (Filter.Eventually.of_forall hle)⟩
  refine ⟨hbound, ?_⟩
  intro Λ hΛ
  have hβ_ev : ∀ᶠ a in 𝓝[>] (0 : ℝ), 1 ≤ su2Beta1Loop Λ a :=
    (su2Beta1Loop_tendsto_atTop hΛ).eventually (eventually_ge_atTop (1 : ℝ))
  refine squeeze_zero' ?_ ?_ (uvPlaqDefectBound_tendsto_zero_continuum hΛ R)
  · filter_upwards [hβ_ev] with a ha
    exact (hbound (su2Beta1Loop Λ a) ha).1
  · filter_upwards [hβ_ev] with a ha
    exact (hbound (su2Beta1Loop Λ a) ha).2

end ContinuumTrajectoryUVConcentration

-- ============================================================================
-- PART B, Section 6: Exact Non-Perturbative Single-Link Lattice Yang–Mills
--                    Schwinger–Dyson Identity
-- ============================================================================

section SingleLinkSchwingerDyson

/-- **Single-Link `SU(2)` Haar Schwinger–Dyson Identity (All `S : Fin 4 → ℝ`, All `β : ℝ`):**
    `β * ∫ u, ((∑ i, (S i)²) - (inner4 u S)²) * exp(β * inner4 u S) ∂su2HaarOnSU2 =`
    `  3 * ∫ u, inner4 u S * exp(β * inner4 u S) ∂su2HaarOnSU2`. -/
theorem su2HaarOnSU2_single_link_sd_identity (β : ℝ) (S : Fin 4 → ℝ) :
    β * ∫ u, ((∑ i : Fin 4, (S i) ^ 2) - (SU2.inner4 u S) ^ 2) *
        Real.exp (β * SU2.inner4 u S) ∂su2HaarOnSU2 =
      3 * ∫ u, SU2.inner4 u S * Real.exp (β * SU2.inner4 u S) ∂su2HaarOnSU2 := by
  have hS_nn : 0 ≤ ∑ i : Fin 4, (S i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (S i)
  rcases eq_or_lt_of_le hS_nn with hS0 | hSpos
  · -- Zero staple vector `S = 0`: both sides vanish identically.
    have hS4 : S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 + S 3 ^ 2 = 0 := by
      simpa [Fin.sum_univ_four] using hS0.symm
    have hSi0 : S 0 = 0 ∧ S 1 = 0 ∧ S 2 = 0 ∧ S 3 = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        nlinarith [sq_nonneg (S 0), sq_nonneg (S 1), sq_nonneg (S 2), sq_nonneg (S 3)]
    have hinner0 : ∀ u : SU2, SU2.inner4 u S = 0 := fun u => by
      unfold SU2.inner4; rw [hSi0.1, hSi0.2.1, hSi0.2.2.1, hSi0.2.2.2]; ring
    simp_rw [← hS0, hinner0]
    simp
  · -- Nonzero staple vector `S ≠ 0`: rotate `u ↦ u * h_su2` to align `S` with `a0`.
    set r : ℝ := vec4Norm S
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hSpos
    have hr_sq : r ^ 2 = ∑ i : Fin 4, (S i) ^ 2 := Real.sq_sqrt hSpos.le
    have hS_norm : (S 0 / r) ^ 2 + (S 1 / r) ^ 2 + (S 2 / r) ^ 2 + (S 3 / r) ^ 2 = 1 := by
      have hS4 : S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 + S 3 ^ 2 = r ^ 2 := by
        rw [hr_sq]; simp [Fin.sum_univ_four]
      field_simp [hr_pos.ne']
      linarith
    let h_su2 : SU2 := ⟨S 0 / r, S 1 / r, S 2 / r, S 3 / r, hS_norm⟩
    have hrot : ∀ u : SU2, SU2.inner4 (SU2.mul u h_su2) S = r * u.a0 := fun u => by
      have h1 : (SU2.mul u h_su2).a0 * (S 0 / r) + (SU2.mul u h_su2).a1 * (S 1 / r) +
          (SU2.mul u h_su2).a2 * (S 2 / r) + (SU2.mul u h_su2).a3 * (S 3 / r) = u.a0 := by
        have := SU2.halfTr_mul_inv (SU2.mul u h_su2) h_su2
        rw [SU2.mul_assoc, SU2.mul_inv_cancel, SU2.mul_one] at this
        exact this.symm
      unfold SU2.inner4
      have hmul := congrArg (fun x => r * x) h1
      have hrew :
          r * ((SU2.mul u h_su2).a0 * (S 0 / r) + (SU2.mul u h_su2).a1 * (S 1 / r) +
               (SU2.mul u h_su2).a2 * (S 2 / r) + (SU2.mul u h_su2).a3 * (S 3 / r)) =
            (SU2.mul u h_su2).a0 * S 0 + (SU2.mul u h_su2).a1 * S 1 +
            (SU2.mul u h_su2).a2 * S 2 + (SU2.mul u h_su2).a3 * S 3 := by
        field_simp [hr_pos.ne']
      linarith
    have hmeas_in : Measurable (fun u : SU2 => SU2.inner4 u S) := by
      unfold SU2.inner4
      exact (((SU2.measurable_a0.mul measurable_const).add (SU2.measurable_a1.mul measurable_const)).add
        (SU2.measurable_a2.mul measurable_const)).add (SU2.measurable_a3.mul measurable_const)
    -- Rotate the LHS integral to `a0`.
    have hLHS_rot :
        ∫ u, ((∑ i : Fin 4, (S i) ^ 2) - (SU2.inner4 u S) ^ 2) *
            Real.exp (β * SU2.inner4 u S) ∂su2HaarOnSU2 =
          r ^ 2 * ((2 / Real.pi) * s3Moment (β * r) 0 - (2 / Real.pi) * s3Moment (β * r) 2) := by
      have hf : Measurable (fun u : SU2 =>
          ((∑ i : Fin 4, (S i) ^ 2) - (SU2.inner4 u S) ^ 2) * Real.exp (β * SU2.inner4 u S)) :=
        (measurable_const.sub (hmeas_in.pow_const 2)).mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul hmeas_in))
      conv_lhs => rw [← su2HaarOnSU2_mul_right_invariant h_su2]
      rw [integral_map (measurable_mul_right h_su2).aemeasurable hf.aestronglyMeasurable]
      simp_rw [hrot, ← hr_sq]
      have hpt :
          (fun u : SU2 => (r ^ 2 - (r * u.a0) ^ 2) * Real.exp (β * (r * u.a0))) =
            fun u => r ^ 2 * (Real.exp ((β * r) * u.a0) - u.a0 ^ 2 * Real.exp ((β * r) * u.a0)) := by
        funext u; rw [← mul_assoc]; ring
      rw [hpt, integral_const_mul]
      have hexp_meas : Measurable (fun u : SU2 => Real.exp ((β * r) * u.a0)) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_a0)
      have hexp_bd : ∀ u : SU2, Real.exp ((β * r) * u.a0) ≤ Real.exp |β * r| := fun u => by
        apply Real.exp_le_exp.mpr
        have h1 : (β * r) * u.a0 ≤ |(β * r) * u.a0| := le_abs_self _
        rw [abs_mul] at h1
        have hu0 : |u.a0| ≤ 1 := SU2.abs_halfTr_le_one u
        have h2 := mul_le_mul_of_nonneg_left hu0 (abs_nonneg (β * r))
        linarith
      have hi0 : Integrable (fun u : SU2 => Real.exp ((β * r) * u.a0)) su2HaarOnSU2 :=
        Integrable.of_bound hexp_meas.aestronglyMeasurable (Real.exp |β * r|)
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hexp_bd u)
      have hi2 : Integrable (fun u : SU2 => u.a0 ^ 2 * Real.exp ((β * r) * u.a0)) su2HaarOnSU2 :=
        Integrable.of_bound ((SU2.measurable_a0.pow_const 2).mul hexp_meas).aestronglyMeasurable
          (Real.exp |β * r|) (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
            have hu0 : |u.a0| ≤ 1 := SU2.abs_halfTr_le_one u
            have hsq : u.a0 ^ 2 ≤ 1 := by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg u.a0) hu0 2
            exact (mul_le_mul hsq (hexp_bd u) (Real.exp_pos _).le (by norm_num)).trans (by simp))
      rw [integral_sub hi0 hi2]
      have hm0 : ∫ u, Real.exp ((β * r) * u.a0) ∂su2HaarOnSU2 = (2 / Real.pi) * s3Moment (β * r) 0 := by
        simpa using su2HaarOnSU2_integral_a0_pow_exp (β * r) 0
      have hm2 : ∫ u, u.a0 ^ 2 * Real.exp ((β * r) * u.a0) ∂su2HaarOnSU2 = (2 / Real.pi) * s3Moment (β * r) 2 :=
        su2HaarOnSU2_integral_a0_pow_exp (β * r) 2
      rw [hm0, hm2]
    -- Rotate the RHS integral to `a0`.
    have hRHS_rot :
        ∫ u, SU2.inner4 u S * Real.exp (β * SU2.inner4 u S) ∂su2HaarOnSU2 =
          r * ((2 / Real.pi) * s3Moment (β * r) 1) := by
      have hf : Measurable (fun u : SU2 => SU2.inner4 u S * Real.exp (β * SU2.inner4 u S)) :=
        hmeas_in.mul (Real.continuous_exp.measurable.comp (measurable_const.mul hmeas_in))
      conv_lhs => rw [← su2HaarOnSU2_mul_right_invariant h_su2]
      rw [integral_map (measurable_mul_right h_su2).aemeasurable hf.aestronglyMeasurable]
      simp_rw [hrot]
      have hpt :
          (fun u : SU2 => r * u.a0 * Real.exp (β * (r * u.a0))) =
            fun u => r * (u.a0 * Real.exp ((β * r) * u.a0)) := by
        funext u; rw [← mul_assoc]; ring
      rw [hpt, integral_const_mul]
      have hm1 : ∫ u, u.a0 * Real.exp ((β * r) * u.a0) ∂su2HaarOnSU2 = (2 / Real.pi) * s3Moment (β * r) 1 := by
        simpa using su2HaarOnSU2_integral_a0_pow_exp (β * r) 1
      rw [hm1]
    -- Apply `s3Moment_sd_base (β * r)`!
    rw [hLHS_rot, hRHS_rot]
    have hsd := s3Moment_sd_base (β * r)
    linear_combination -r * (2 / Real.pi) * hsd

variable {V L : Type*} {src dst : L → V}

/-- Exact squared lattice covariant divergence `|∇_l S(U)|² = ‖S_l(U)‖² - (∑_{p ∋ l} halfTr(U_p))²`
    at link `l`. -/
def linkCovDivSq [DecidableEq L] (l : L) (P : Finset (Plaq src dst)) (U : L → SU2) : ℝ :=
  (∑ i : Fin 4, (stapleSum l (incidentPlaqs l P) U i) ^ 2) -
    (∑ p ∈ incidentPlaqs l P, SU2.halfTr (plaqHolonomy U p)) ^ 2

/-- Measurability of `plaqStapleVec l · p i`. -/
private lemma measurable_plaqStapleVec_coord [DecidableEq L]
    (l : L) (p : Plaq src dst) (i : Fin 4) :
    Measurable (fun U : L → SU2 => plaqStapleVec l U p i) := by
  have hcoord : ∀ f : (L → SU2) → SU2, Measurable f →
      Measurable (fun U => SU2.toVec4 (f U) i) := fun f hf =>
    ((measurable_pi_apply i).comp SU2.measurable_toVec4).comp hf
  have h1 := p.e1.measurable_eval
  have h2 := p.e2.measurable_eval
  have h3 := p.e3.measurable_eval
  have h4 := p.e4.measurable_eval
  have hmul3 : ∀ {a b c : (L → SU2) → SU2}, Measurable a → Measurable b → Measurable c →
      Measurable (fun U => SU2.mul (a U) (SU2.mul (b U) (c U))) := fun ha hb hc =>
    SU2.measurable_mul.comp (ha.prodMk (SU2.measurable_mul.comp (hb.prodMk hc)))
  unfold plaqStapleVec
  by_cases c1 : p.e1.link = l
  · simp only [c1, ↓reduceIte]
    cases p.e1.dir
    · simpa using hcoord _ (hmul3 h2 h3 h4)
    · simpa using hcoord _ (SU2.measurable_inv.comp (hmul3 h2 h3 h4))
  · simp only [c1, ↓reduceIte]
    by_cases c2 : p.e2.link = l
    · simp only [c2, ↓reduceIte]
      cases p.e2.dir
      · simpa using hcoord _ (hmul3 h3 h4 h1)
      · simpa using hcoord _ (SU2.measurable_inv.comp (hmul3 h3 h4 h1))
    · simp only [c2, ↓reduceIte]
      by_cases c3 : p.e3.link = l
      · simp only [c3, ↓reduceIte]
        cases p.e3.dir
        · simpa using hcoord _ (hmul3 h4 h1 h2)
        · simpa using hcoord _ (SU2.measurable_inv.comp (hmul3 h4 h1 h2))
      · simp only [c3, ↓reduceIte]
        by_cases c4 : p.e4.link = l
        · simp only [c4, ↓reduceIte]
          cases p.e4.dir
          · simpa using hcoord _ (hmul3 h1 h2 h3)
          · simpa using hcoord _ (SU2.measurable_inv.comp (hmul3 h1 h2 h3))
        · simp only [c4, ↓reduceIte]; exact measurable_const

private lemma measurable_stapleSum_coord [DecidableEq L]
    (l : L) (P_inc : Finset (Plaq src dst)) (i : Fin 4) :
    Measurable (fun U : L → SU2 => stapleSum l P_inc U i) := by
  unfold stapleSum
  exact Finset.measurable_sum P_inc fun p _ => measurable_plaqStapleVec_coord l p i

private lemma measurable_linkCovDivSq [DecidableEq L]
    (l : L) (P : Finset (Plaq src dst)) :
    Measurable (linkCovDivSq l P) := by
  unfold linkCovDivSq
  refine (Finset.measurable_sum Finset.univ fun i _ =>
    (measurable_stapleSum_coord l (incidentPlaqs l P) i).pow_const 2).sub ?_
  exact (Finset.measurable_sum (incidentPlaqs l P) fun p _ =>
    SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)).pow_const 2

/-- Nonnegativity of `linkCovDivSq l P U`: `0 ≤ |∇_l S(U)|²`. -/
theorem linkCovDivSq_nonneg [DecidableEq L]
    (l : L) (P : Finset (Plaq src dst)) (U : L → SU2)
    (hinc : ∀ p ∈ incidentPlaqs l P, PlaqContainsOnce l p) :
    0 ≤ linkCovDivSq l P U := by
  unfold linkCovDivSq
  have hsum :
      ∑ p ∈ incidentPlaqs l P, SU2.halfTr (plaqHolonomy U p) =
        SU2.inner4 (U l) (stapleSum l (incidentPlaqs l P) U) := by
    have h1 :
        ∑ p ∈ incidentPlaqs l P, SU2.halfTr (plaqHolonomy U p) =
          ∑ p ∈ incidentPlaqs l P, SU2.inner4 (U l) (plaqStapleVec l U p) :=
      Finset.sum_congr rfl fun p hp => halfTr_plaqHolonomy_eq_inner4 l U p (hinc p hp)
    rw [h1]
    unfold SU2.inner4 stapleSum
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
  rw [hsum]
  set S := stapleSum l (incidentPlaqs l P) U
  set u := U l
  have hcs :
      (SU2.inner4 u S) ^ 2 ≤
        (u.a0 ^ 2 + u.a1 ^ 2 + u.a2 ^ 2 + u.a3 ^ 2) *
          (S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 + S 3 ^ 2) := by
    unfold SU2.inner4
    have hlag :
        (u.a0 ^ 2 + u.a1 ^ 2 + u.a2 ^ 2 + u.a3 ^ 2) *
          (S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 + S 3 ^ 2) -
        (u.a0 * S 0 + u.a1 * S 1 + u.a2 * S 2 + u.a3 * S 3) ^ 2 =
        (u.a0 * S 1 - u.a1 * S 0) ^ 2 + (u.a0 * S 2 - u.a2 * S 0) ^ 2 +
        (u.a0 * S 3 - u.a3 * S 0) ^ 2 + (u.a1 * S 2 - u.a2 * S 1) ^ 2 +
        (u.a1 * S 3 - u.a3 * S 1) ^ 2 + (u.a2 * S 3 - u.a3 * S 2) ^ 2 := by ring
    nlinarith [sq_nonneg (u.a0 * S 1 - u.a1 * S 0), sq_nonneg (u.a0 * S 2 - u.a2 * S 0),
               sq_nonneg (u.a0 * S 3 - u.a3 * S 0), sq_nonneg (u.a1 * S 2 - u.a2 * S 1),
               sq_nonneg (u.a1 * S 3 - u.a3 * S 1), sq_nonneg (u.a2 * S 3 - u.a3 * S 2)]
  rw [u.norm_sq, one_mul] at hcs
  have hsum4 : ∑ i : Fin 4, (S i) ^ 2 = S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 + S 3 ^ 2 := by
    simp [Fin.sum_univ_four]
  linarith

/-- Uniform upper bound `|linkCovDivSq l P U| ≤ 2 * (incidentPlaqs l P).card ^ 2`. -/
private lemma abs_linkCovDivSq_le [DecidableEq L]
    (l : L) (P : Finset (Plaq src dst)) (U : L → SU2)
    (hinc : ∀ p ∈ incidentPlaqs l P, PlaqContainsOnce l p) :
    |linkCovDivSq l P U| ≤ 2 * ((incidentPlaqs l P).card : ℝ) ^ 2 := by
  have hnn := linkCovDivSq_nonneg l P U hinc
  rw [abs_of_nonneg hnn]
  unfold linkCovDivSq
  have h1 := stapleSum_scaled_norm_sq_le 1 l (incidentPlaqs l P) U hinc
  simp only [one_mul, one_pow] at h1
  nlinarith [sq_nonneg (∑ p ∈ incidentPlaqs l P, SU2.halfTr (plaqHolonomy U p)),
             sq_nonneg ((incidentPlaqs l P).card : ℝ)]

/-- Measurable equivalence splitting `L → SU2` into link `l0` and remaining links. -/
private def splitLinkEquiv [DecidableEq L] (l0 : L) :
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

private lemma map_splitLinkEquiv_symm [Fintype L] [DecidableEq L] (l0 : L) :
    Measure.map (splitLinkEquiv l0).symm
      (su2HaarOnSU2.prod (Measure.pi (fun _ : {l : L // l ≠ l0} => su2HaarOnSU2))) =
      prodHaar L su2HaarOnSU2 := by
  unfold prodHaar
  symm
  refine Measure.pi_eq fun t ht => ?_
  rw [Measure.map_apply (splitLinkEquiv l0).symm.measurable (MeasurableSet.univ_pi ht)]
  have hpre :
      (splitLinkEquiv l0).symm ⁻¹' Set.univ.pi t =
        t l0 ×ˢ Set.univ.pi (fun l : {l : L // l ≠ l0} => t l.1) := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      splitLinkEquiv]
    constructor
    · intro h
      refine ⟨by simpa using h l0, fun l => ?_⟩
      simpa [l.2] using h l.1
    · rintro ⟨h0, hv⟩ l
      by_cases h : l = l0
      · subst h; simpa using h0
      · simpa [h] using hv ⟨l, h⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun l : L => su2HaarOnSU2 (t l)) (Finset.mem_univ l0)]
  congr 1
  refine Finset.prod_bij (fun (l : {l : L // l ≠ l0}) _ => l.1) ?_ ?_ ?_ ?_
  · intro l _; exact Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ l.1⟩
  · intro a _ b _ hab; exact Subtype.ext hab
  · intro l hl
    rcases Finset.mem_erase.mp hl with ⟨hne, _⟩
    exact ⟨⟨l, hne⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

private lemma splitLinkEquiv_symm_eq_update [DecidableEq L]
    (l0 : L) (u : SU2) (v : {l : L // l ≠ l0} → SU2) :
    (splitLinkEquiv l0).symm (u, v) = Function.update ((splitLinkEquiv l0).symm (SU2.one, v)) l0 u := by
  funext l
  by_cases h : l = l0
  · subst h; simp [splitLinkEquiv]
  · simp [splitLinkEquiv, h]

/-- **Headline Theorem B1 (`wilson_single_link_schwinger_dyson`):**
    EXACT NON-PERTURBATIVE SINGLE-LINK LATTICE SCHWINGER–DYSON IDENTITY:
    For EVERY finite lattice `(L, P)`, EVERY link `l ∈ L` whose incident plaquettes
    each traverse `l` once, and EVERY real coupling `β : ℝ`:
    `β * wilsonExpect (prodHaar L su2HaarOnSU2) β P (linkCovDivSq l P) =`
    `  3 * wilsonExpect (prodHaar L su2HaarOnSU2) β P (fun U => ∑ p ∈ incidentPlaqs l P, SU2.halfTr (plaqHolonomy U p))`. -/
theorem wilson_single_link_schwinger_dyson [Fintype L] [DecidableEq L]
    (β : ℝ) (P : Finset (Plaq src dst)) (l : L)
    (hinc : ∀ p ∈ incidentPlaqs l P, PlaqContainsOnce l p) :
    β * wilsonExpect (prodHaar L su2HaarOnSU2) β P (linkCovDivSq l P) =
      3 * wilsonExpect (prodHaar L su2HaarOnSU2) β P
        (fun U => ∑ p ∈ incidentPlaqs l P, SU2.halfTr (plaqHolonomy U p)) := by
  classical
  set μ := prodHaar L su2HaarOnSU2
  set P_inc := incidentPlaqs l P
  set P_rest := SU2WilsonUniformVarianceAndSpectralWeight.disjointPlaqs l P
  have hdisj : Disjoint P_inc P_rest := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    exact (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hq2).2
  have hunion : P_inc ∪ P_rest = P := by
    ext q
    simp only [P_inc, P_rest, incidentPlaqs,
      SU2WilsonUniformVarianceAndSpectralWeight.disjointPlaqs, Finset.mem_union, Finset.mem_filter]
    tauto
  have hrest : ∀ q ∈ P_rest, PlaqDisjointLink l q := fun q hq => (Finset.mem_filter.mp hq).2
  let e := splitLinkEquiv (L := L) l
  let μ_rest : Measure ({l' : L // l' ≠ l} → SU2) :=
    Measure.pi (fun _ : {l' : L // l' ≠ l} => su2HaarOnSU2)
  let F₁ : (L → SU2) → ℝ := fun U => linkCovDivSq l P U * wilsonWeight β P U
  let F₂ : (L → SU2) → ℝ :=
    fun U => (∑ p ∈ P_inc, SU2.halfTr (plaqHolonomy U p)) * wilsonWeight β P U
  have hF₁_meas : Measurable F₁ := (measurable_linkCovDivSq l P).mul (measurable_wilsonWeight β P)
  have hF₂_meas : Measurable F₂ :=
    (Finset.measurable_sum P_inc fun p _ =>
      SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)).mul (measurable_wilsonWeight β P)
  have hInt_F₁ : Integrable (fun uv => F₁ (e.symm uv)) (su2HaarOnSU2.prod μ_rest) := by
    refine Integrable.of_bound (hF₁_meas.comp e.symm.measurable).aestronglyMeasurable
      ((2 * (P_inc.card : ℝ) ^ 2) * Real.exp (|β| * (P.card : ℝ)))
      (Filter.Eventually.of_forall fun uv => ?_)
    dsimp only [F₁]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β P (e.symm uv))]
    exact mul_le_mul (abs_linkCovDivSq_le l P (e.symm uv) hinc)
      (wilsonWeight_pos_and_bounded β P (e.symm uv)).2
      (wilsonWeight_pos β P (e.symm uv)).le (by positivity)
  have hInt_F₂ : Integrable (fun uv => F₂ (e.symm uv)) (su2HaarOnSU2.prod μ_rest) := by
    refine Integrable.of_bound (hF₂_meas.comp e.symm.measurable).aestronglyMeasurable
      ((P_inc.card : ℝ) * Real.exp (|β| * (P.card : ℝ)))
      (Filter.Eventually.of_forall fun uv => ?_)
    dsimp only [F₂]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β P (e.symm uv))]
    have hsum_le : |∑ p ∈ P_inc, SU2.halfTr (plaqHolonomy (e.symm uv) p)| ≤ (P_inc.card : ℝ) := by
      calc
        |∑ p ∈ P_inc, SU2.halfTr (plaqHolonomy (e.symm uv) p)|
            ≤ ∑ p ∈ P_inc, |SU2.halfTr (plaqHolonomy (e.symm uv) p)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ P_inc, (1 : ℝ) := Finset.sum_le_sum fun p _ => SU2.abs_halfTr_le_one _
        _ = (P_inc.card : ℝ) := by simp
    exact mul_le_mul hsum_le (wilsonWeight_pos_and_bounded β P (e.symm uv)).2
      (wilsonWeight_pos β P (e.symm uv)).le (Nat.cast_nonneg _)
  -- Pointwise single-link Schwinger–Dyson identity for every background configuration `v`.
  have hcond : ∀ v : {l' : L // l' ≠ l} → SU2,
      β * (∫ u, F₁ (e.symm (u, v)) ∂su2HaarOnSU2) =
        3 * (∫ u, F₂ (e.symm (u, v)) ∂su2HaarOnSU2) := by
    intro v
    set U0 : L → SU2 := e.symm (SU2.one, v)
    set S : Fin 4 → ℝ := stapleSum l P_inc U0
    set Wrest : ℝ := wilsonWeight β P_rest U0
    have hW_factor : ∀ u : SU2,
        wilsonWeight β P (e.symm (u, v)) = Real.exp (β * SU2.inner4 u S) * Wrest := by
      intro u
      have hupd : e.symm (u, v) = Function.update U0 l u := splitLinkEquiv_symm_eq_update l u v
      rw [← hunion, wilsonWeight_staple_factorization β l P_inc P_rest (e.symm (u, v)) hdisj hinc,
          hupd, stapleSum_update_eq l u P_inc U0 hinc, Function.update_self]
      congr 1
      dsimp only [Wrest]
      unfold wilsonWeight
      rw [wilsonAction_update_eq_of_disjoint l u P_rest U0 hrest]
    have hsum_eq : ∀ u : SU2,
        ∑ p ∈ P_inc, SU2.halfTr (plaqHolonomy (e.symm (u, v)) p) = SU2.inner4 u S := by
      intro u
      have hupd : e.symm (u, v) = Function.update U0 l u := splitLinkEquiv_symm_eq_update l u v
      have h1 :
          ∑ p ∈ P_inc, SU2.halfTr (plaqHolonomy (e.symm (u, v)) p) =
            ∑ p ∈ P_inc, SU2.inner4 (e.symm (u, v) l) (plaqStapleVec l (e.symm (u, v)) p) :=
        Finset.sum_congr rfl fun p hp => halfTr_plaqHolonomy_eq_inner4 l (e.symm (u, v)) p (hinc p hp)
      rw [h1, hupd, Function.update_self]
      have h2 :
          ∑ p ∈ P_inc, SU2.inner4 u (plaqStapleVec l (Function.update U0 l u) p) =
            SU2.inner4 u (stapleSum l P_inc (Function.update U0 l u)) := by
        unfold SU2.inner4 stapleSum
        simp only [Finset.mul_sum, Finset.sum_add_distrib]
      rw [h2, stapleSum_update_eq l u P_inc U0 hinc]
    have hF₁_factor : ∀ u : SU2,
        F₁ (e.symm (u, v)) =
          (((∑ i : Fin 4, (S i) ^ 2) - (SU2.inner4 u S) ^ 2) * Real.exp (β * SU2.inner4 u S)) * Wrest := by
      intro u
      dsimp only [F₁]
      rw [hW_factor u]
      unfold linkCovDivSq
      have hupd : e.symm (u, v) = Function.update U0 l u := splitLinkEquiv_symm_eq_update l u v
      have hstap : stapleSum l P_inc (e.symm (u, v)) = S := by
        rw [hupd, stapleSum_update_eq l u P_inc U0 hinc]
      change ((∑ i : Fin 4, (stapleSum l P_inc (e.symm (u, v)) i) ^ 2) -
        (∑ p ∈ P_inc, SU2.halfTr (plaqHolonomy (e.symm (u, v)) p)) ^ 2) *
        (Real.exp (β * SU2.inner4 u S) * Wrest) = _
      rw [hstap, hsum_eq u]
      ring
    have hF₂_factor : ∀ u : SU2,
        F₂ (e.symm (u, v)) = (SU2.inner4 u S * Real.exp (β * SU2.inner4 u S)) * Wrest := by
      intro u
      dsimp only [F₂]
      rw [hW_factor u, hsum_eq u]
      ring
    simp_rw [hF₁_factor, hF₂_factor, integral_mul_const]
    have hsd := su2HaarOnSU2_single_link_sd_identity β S
    linear_combination hsd * Wrest
  -- Integrate over the background links `v` via Fubini and divide by `wilsonZ μ β P`.
  have hInt_eq : β * ∫ U, F₁ U ∂μ = 3 * ∫ U, F₂ U ∂μ := by
    have h1 : ∫ U, F₁ U ∂μ = ∫ v, (∫ u, F₁ (e.symm (u, v)) ∂su2HaarOnSU2) ∂μ_rest := by
      dsimp only [μ]
      rw [← map_splitLinkEquiv_symm l,
          integral_map e.symm.measurable.aemeasurable hF₁_meas.aestronglyMeasurable,
          integral_prod_symm _ hInt_F₁]
    have h2 : ∫ U, F₂ U ∂μ = ∫ v, (∫ u, F₂ (e.symm (u, v)) ∂su2HaarOnSU2) ∂μ_rest := by
      dsimp only [μ]
      rw [← map_splitLinkEquiv_symm l,
          integral_map e.symm.measurable.aemeasurable hF₂_meas.aestronglyMeasurable,
          integral_prod_symm _ hInt_F₂]
    rw [h1, h2, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hcond)
  unfold wilsonExpect
  change β * ((wilsonZ μ β P)⁻¹ * ∫ U, F₁ U ∂μ) = 3 * ((wilsonZ μ β P)⁻¹ * ∫ U, F₂ U ∂μ)
  linear_combination (wilsonZ μ β P)⁻¹ * hInt_eq

end SingleLinkSchwingerDyson

-- ============================================================================
-- PART B, Section 7: Exact 4D Lattice Yang–Mills Equation of Motion &
--                    Two-Sided Exact Weak-Coupling Asymptotic Law
-- ============================================================================

section LatticeYangMillsEOM

variable {V L : Type*} {src dst : L → V}

/-- Predicate asserting that a plaquette `p` traverses four pairwise distinct links
    (true for every elementary square plaquette of a 4D hypercubic lattice). -/
def PlaqFourDistinctLinks (p : Plaq src dst) : Prop :=
  p.e1.link ≠ p.e2.link ∧ p.e1.link ≠ p.e3.link ∧ p.e1.link ≠ p.e4.link ∧
  p.e2.link ≠ p.e3.link ∧ p.e2.link ≠ p.e4.link ∧ p.e3.link ≠ p.e4.link

/-- Every plaquette with four distinct links traverses any incident link `l` exactly once. -/
lemma plaqContainsOnce_of_fourDistinctLinks [DecidableEq L]
    {l : L} {p : Plaq src dst} (hdist : PlaqFourDistinctLinks p)
    (hinc : ¬ PlaqDisjointLink l p) :
    PlaqContainsOnce l p := by
  rcases hdist with ⟨h12, h13, h14, h23, h24, h34⟩
  unfold PlaqDisjointLink at hinc
  push Not at hinc
  unfold PlaqContainsOnce
  by_cases c1 : p.e1.link = l
  · left; exact ⟨c1, by rw [← c1]; exact h12.symm, by rw [← c1]; exact h13.symm, by rw [← c1]; exact h14.symm⟩
  · by_cases c2 : p.e2.link = l
    · right; left; exact ⟨c1, c2, by rw [← c2]; exact h23.symm, by rw [← c2]; exact h24.symm⟩
    · by_cases c3 : p.e3.link = l
      · right; right; left; exact ⟨c1, c2, c3, by rw [← c3]; exact h34.symm⟩
      · right; right; right; exact ⟨c1, c2, c3, hinc c1 c2 c3⟩

/-- Double-counting identity: if every plaquette in `P` has 4 distinct links, then
    summing incident plaquette traces over all links `l : L` yields `4 * wilsonAction P U`. -/
lemma sum_links_incident_halfTr_eq_four_mul_action [Fintype L] [DecidableEq L]
    (P : Finset (Plaq src dst)) (hdist : ∀ p ∈ P, PlaqFourDistinctLinks p) (U : L → SU2) :
    ∑ l : L, ∑ p ∈ incidentPlaqs l P, SU2.halfTr (plaqHolonomy U p) =
      4 * wilsonAction P U := by
  have hfilter :
      ∑ l : L, ∑ p ∈ incidentPlaqs l P, SU2.halfTr (plaqHolonomy U p) =
        ∑ l : L, ∑ p ∈ P, if ¬ PlaqDisjointLink l p then SU2.halfTr (plaqHolonomy U p) else 0 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold incidentPlaqs
    exact Finset.sum_filter _ _
  rw [hfilter, Finset.sum_comm]
  unfold wilsonAction
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_filter]
  have hset :
      Finset.univ.filter (fun l : L => ¬ PlaqDisjointLink l p) =
        ({p.e1.link, p.e2.link, p.e3.link, p.e4.link} : Finset L) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, PlaqDisjointLink,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hset, Finset.sum_const]
  rcases hdist p hp with ⟨h12, h13, h14, h23, h24, h34⟩
  have hcard : ({p.e1.link, p.e2.link, p.e3.link, p.e4.link} : Finset L).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]),
        Finset.card_singleton]
  rw [hcard, nsmul_eq_mul]
  norm_num

/-- **Headline Theorem B2 (`wilson_4d_yang_mills_eom_exact`):**
    EXACT NON-PERTURBATIVE 4D LATTICE YANG–MILLS EQUATION OF MOTION:
    For EVERY finite lattice `(L, P)` with `P.Nonempty` whose plaquettes each
    traverse 4 distinct links, and EVERY real coupling `β : ℝ`:
    `(β / (P.card : ℝ)) * ∑ l : L, wilsonExpect (prodHaar L su2HaarOnSU2) β P (linkCovDivSq l P) =`
    `  12 * avgPlaqExpect (prodHaar L su2HaarOnSU2) β P`
    and
    `(β / (P.card : ℝ)) * ∑ l : L, wilsonExpect (prodHaar L su2HaarOnSU2) β P (linkCovDivSq l P) ≤ 12`. -/
theorem wilson_4d_yang_mills_eom_exact [Fintype L] [DecidableEq L]
    (β : ℝ) (P : Finset (Plaq src dst)) (hP : P.Nonempty)
    (hdist : ∀ p ∈ P, PlaqFourDistinctLinks p) :
    (β / (P.card : ℝ)) *
        ∑ l : L, wilsonExpect (prodHaar L su2HaarOnSU2) β P (linkCovDivSq l P) =
      12 * avgPlaqExpect (prodHaar L su2HaarOnSU2) β P ∧
    (β / (P.card : ℝ)) *
        ∑ l : L, wilsonExpect (prodHaar L su2HaarOnSU2) β P (linkCovDivSq l P) ≤ 12 := by
  set μ := prodHaar L su2HaarOnSU2
  have hsum_sd :
      β * ∑ l : L, wilsonExpect μ β P (linkCovDivSq l P) =
        12 * wilsonExpect μ β P (wilsonAction P) := by
    rw [Finset.mul_sum]
    have hterm : ∀ l : L,
        β * wilsonExpect μ β P (linkCovDivSq l P) =
          3 * wilsonExpect μ β P
            (fun U => ∑ p ∈ incidentPlaqs l P, SU2.halfTr (plaqHolonomy U p)) := fun l =>
      wilson_single_link_schwinger_dyson β P l fun p hp =>
        plaqContainsOnce_of_fourDistinctLinks (hdist p (Finset.mem_filter.mp hp).1)
          (Finset.mem_filter.mp hp).2
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have hlin :
        ∑ l : L, wilsonExpect μ β P
            (fun U => ∑ p ∈ incidentPlaqs l P, SU2.halfTr (plaqHolonomy U p)) =
          4 * wilsonExpect μ β P (wilsonAction P) := by
      unfold wilsonExpect
      rw [← Finset.mul_sum]
      have hint : ∀ l : L,
          Integrable (fun U => (∑ p ∈ incidentPlaqs l P, SU2.halfTr (plaqHolonomy U p)) *
            wilsonWeight β P U) μ := fun l => by
        refine Integrable.of_bound
          ((Finset.measurable_sum (incidentPlaqs l P) fun p _ =>
            SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)).mul
            (measurable_wilsonWeight β P)).aestronglyMeasurable
          (((incidentPlaqs l P).card : ℝ) * Real.exp (|β| * (P.card : ℝ)))
          (Filter.Eventually.of_forall fun U => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
        have hsum_le : |∑ p ∈ incidentPlaqs l P, SU2.halfTr (plaqHolonomy U p)| ≤
            ((incidentPlaqs l P).card : ℝ) := by
          calc
            |∑ p ∈ incidentPlaqs l P, SU2.halfTr (plaqHolonomy U p)|
                ≤ ∑ p ∈ incidentPlaqs l P, |SU2.halfTr (plaqHolonomy U p)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _p ∈ incidentPlaqs l P, (1 : ℝ) :=
                  Finset.sum_le_sum fun p _ => SU2.abs_halfTr_le_one _
            _ = ((incidentPlaqs l P).card : ℝ) := by simp
        exact mul_le_mul hsum_le (wilsonWeight_pos_and_bounded β P U).2
          (wilsonWeight_pos β P U).le (Nat.cast_nonneg _)
      rw [← integral_finsetSum Finset.univ (fun l _ => hint l)]
      have hpt :
          (fun U : L → SU2 =>
            ∑ l : L, (∑ p ∈ incidentPlaqs l P, SU2.halfTr (plaqHolonomy U p)) * wilsonWeight β P U) =
          fun U => 4 * (wilsonAction P U * wilsonWeight β P U) := by
        funext U
        rw [← Finset.sum_mul, sum_links_incident_halfTr_eq_four_mul_action P hdist U]
        ring
      rw [hpt, integral_const_mul]
      ring
    rw [hlin]
    ring
  have heq :
      (β / (P.card : ℝ)) * ∑ l : L, wilsonExpect μ β P (linkCovDivSq l P) =
        12 * avgPlaqExpect μ β P := by
    rw [avgPlaqExpect_eq_div_card_mul_action]
    calc
      (β / (P.card : ℝ)) * ∑ l : L, wilsonExpect μ β P (linkCovDivSq l P)
          = (1 / (P.card : ℝ)) * (β * ∑ l : L, wilsonExpect μ β P (linkCovDivSq l P)) := by ring
      _ = (1 / (P.card : ℝ)) * (12 * wilsonExpect μ β P (wilsonAction P)) := by rw [hsum_sd]
      _ = 12 * ((1 / (P.card : ℝ)) * wilsonExpect μ β P (wilsonAction P)) := by ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have h1 := one_sub_avgPlaqExpect_nonneg μ β P hP
  linarith

/-- **Headline Theorem B3 (`wilson_4d_yang_mills_eom_two_sided_weak_coupling`):**
    TWO-SIDED EXACT WEAK-COUPLING ASYMPTOTIC LAW FOR THE 4D LATTICE YANG–MILLS
    EQUATION OF MOTION:
    For ALL `β ≥ 1` and ALL finite lattices `(L, P)` with `P.Nonempty` whose
    plaquettes each traverse 4 distinct links:
    `12 * (1 - (1 + ((Fintype.card L : ℝ) / (P.card : ℝ)) * ((3 / 2 : ℝ) * Real.log β + 6)) / β)`
    `  ≤ (β / (P.card : ℝ)) * ∑ l : L, wilsonExpect (prodHaar L su2HaarOnSU2) β P (linkCovDivSq l P)`
    `  ≤ 12`. -/
theorem wilson_4d_yang_mills_eom_two_sided_weak_coupling [Fintype L] [DecidableEq L]
    {β : ℝ} (hβ : 1 ≤ β) (P : Finset (Plaq src dst)) (hP : P.Nonempty)
    (hdist : ∀ p ∈ P, PlaqFourDistinctLinks p) :
    12 * (1 - (1 + ((Fintype.card L : ℝ) / (P.card : ℝ)) * ((3 / 2 : ℝ) * Real.log β + 6)) / β) ≤
      (β / (P.card : ℝ)) *
        ∑ l : L, wilsonExpect (prodHaar L su2HaarOnSU2) β P (linkCovDivSq l P) ∧
    (β / (P.card : ℝ)) *
        ∑ l : L, wilsonExpect (prodHaar L su2HaarOnSU2) β P (linkCovDivSq l P) ≤ 12 := by
  rcases wilson_4d_yang_mills_eom_exact β P hP hdist with ⟨heq, hle⟩
  refine ⟨?_, hle⟩
  rw [heq]
  have hconc := (wilson_uv_plaquette_concentration_all_beta (L := L) hβ P hP).2
  linarith

/-- Continuum-trajectory specialization of the two-sided Yang–Mills equation of motion:
    for `Λ > 0`, `0 < a ≤ Λ⁻¹ * Real.exp (-(8 * su2B0)⁻¹)`, and any finite lattice `(L, P)`
    with `P.Nonempty`, 4-distinct-link plaquettes, and `|L| / |P| ≤ R`:
    `12 * (1 - uvPlaqDefectBound R (su2Beta1Loop Λ a)) ≤ (β(a) / |P|) * ∑ l, E[|∇_l S|²] ≤ 12`,
    pinning the normalized Yang–Mills equation of motion to `12` uniformly in the lattice
    volume as `a → 0⁺`. -/
theorem wilson_4d_yang_mills_eom_continuum_trajectory [Fintype L] [DecidableEq L]
    {Λ a R : ℝ} (hΛ : 0 < Λ) (ha : 0 < a)
    (ha_le : a ≤ Λ⁻¹ * Real.exp (-(8 * su2B0)⁻¹))
    (P : Finset (Plaq src dst)) (hP : P.Nonempty)
    (hdist : ∀ p ∈ P, PlaqFourDistinctLinks p)
    (hR : (Fintype.card L : ℝ) / (P.card : ℝ) ≤ R) :
    12 * (1 - uvPlaqDefectBound R (su2Beta1Loop Λ a)) ≤
      (su2Beta1Loop Λ a / (P.card : ℝ)) *
        ∑ l : L, wilsonExpect (prodHaar L su2HaarOnSU2) (su2Beta1Loop Λ a) P (linkCovDivSq l P) ∧
    (su2Beta1Loop Λ a / (P.card : ℝ)) *
        ∑ l : L, wilsonExpect (prodHaar L su2HaarOnSU2) (su2Beta1Loop Λ a) P (linkCovDivSq l P) ≤ 12 := by
  rcases wilson_4d_yang_mills_eom_exact (su2Beta1Loop Λ a) P hP hdist with ⟨heq, hle⟩
  refine ⟨?_, hle⟩
  rw [heq]
  have hconc := (wilson_uv_plaquette_concentration_continuum_trajectory (L := L)
    hΛ ha ha_le P hP hR).2
  linarith

end LatticeYangMillsEOM

end MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson

-- ============================================================================
-- Axiom Audit for All Headline Theorems
-- ============================================================================

#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.chordSq_one
#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.chordSq_mul_left
#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.chordSq_mul_right
#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.plaquette_defect_four_link_le
#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.plaqHolonomy_defect_le_sixteen_mul
#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.su2HaarOnSU2_small_field_ball_lower_bound
#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.wilson_free_energy_uv_lower_bound
#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.hasDerivAt_wilsonFreeEnergy
#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.hasDerivAt_avgPlaqExpect
#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.wilson_uv_plaquette_concentration_all_beta
#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.uvPlaqDefectBound_tendsto_zero_continuum
#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.wilson_uv_plaquette_concentration_continuum_trajectory
#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.infinite_vol_uv_plaquette_concentration_continuum
#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.su2HaarOnSU2_single_link_sd_identity
#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.wilson_single_link_schwinger_dyson
#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.wilson_4d_yang_mills_eom_exact
#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.wilson_4d_yang_mills_eom_two_sided_weak_coupling
#print axioms MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson.wilson_4d_yang_mills_eom_continuum_trajectory
