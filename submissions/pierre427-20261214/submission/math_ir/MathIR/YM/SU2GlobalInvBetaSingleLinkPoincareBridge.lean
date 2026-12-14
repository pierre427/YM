/- U(1)-FILTER AUDIT (2026-12-02) alignment note (lane L5a, 2026-12-03): `proofs/audits/YM_U1_FILTER_AUDIT_2026_12_02.md` §3
   classes this module "P (name overclaims)": the `β`-scaling comes from the `r cos θ` term, which U(1) also has; S³ curvature adds only `+2`.
   Read its "volume-uniform", "unconditional" and "non-Abelian" wording in that light. -/
/-
  MathIR/YM/SU2GlobalInvBetaSingleLinkPoincareBridge.lean
  -------------------------------------------------------
  Exact Radial Effective-Potential Convexity on the Cosine `SU(2)` Wilson Action
  (`Ψ_r''(θ) = r cos θ + 2 / sin² θ ≥ r / 2 + 2` on `(0, π/3]`), Small-Field Cap
  `O(1 / r)` Brascamp–Lieb Poincaré Inequality, Two-Scale Conditional-Variance Merger
  with 1D Weighted Muckenhoupt Collar-Crossing Bridge & Explicit Crossover Against
  Holley–Stroock `(4/3) exp(2 r)`, and Regular 6-Staple `O(1 / (c₀ β))` Specialization
  + Volume-Independent Product Tensorization on `spatialTorus3D L` (`Lean 4.32.0`).

  What IS formally proved (kernel-checked, zero `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`,
  targeted Mathlib imports only, standard axioms `[propext, Classical.choice, Quot.sound]` only):

  1. **Section 1 — Exact Radial Effective Potential Convexity on the Cosine Wilson Action
     `Ψ_r(θ) = -r cos θ - 2 log(sin θ)` & Small-Field Cap `O(1 / r)` Brascamp–Lieb Poincaré:**
     - `wilsonRadialPot`, `wilsonRadialPotDeriv`, `wilsonRadialPotSecondDeriv`, and
       `exp_neg_wilsonRadialPot_eq`: exact identity
       `exp(-Ψ_r(θ)) = exp(r cos θ) * sin² θ` on `(0, π)` (matching the exact `S³`
       Weyl radial density of `singleLinkWilsonMeasure r 1`).
     - `hasDerivAt_wilsonRadialPot` & `hasDerivAt_wilsonRadialPot_deriv`:
       exact derivatives `Ψ_r'(θ) = r sin θ - 2 cos θ / sin θ` and
       `Ψ_r''(θ) = r cos θ + 2 / sin² θ` on `(0, π)`.
     - `wilsonRadialPot_secondDeriv_ge` & `wilsonRadialPot_secondDeriv_ge_capPiDivThree`:
       for every `r ≥ 0` and `0 < θ₀ < π / 2`, `Ψ_r''(θ) ≥ r cos θ₀ + 2` on `(0, θ₀]`,
       and specifically `Ψ_r''(θ) ≥ r / 2 + 2` on `(0, π / 3]`.
     - `wilsonRadial_smallField_brascampLieb_poincare_Icc` &
       `wilsonRadial_capPiDivThree_brascampLieb_poincare_Icc`: instantiating
       `BrascampLiebTruncatedGaussianPoincare.brascampLieb_poincare_Icc` on any `[a, b] ⊂ (0, θ₀]`,
       `Var_{μ_{r,[a,b]}}(g) ≤ (r cos θ₀ + 2)⁻¹ * E[(g')²]` (and `≤ (2 / (r + 4)) * E[(g')²]`
       on `[a, b] ⊂ (0, π / 3]`), with ZERO exponential-in-`r` blowup.

  2. **Section 2 — Two-Scale Conditional-Variance Merger, 1D Radial Muckenhoupt Bridge,
     and Explicit Crossover Against Holley–Stroock `(4 / 3) exp(2 r)`:**
     - `condProbMeasure`: normalized conditional probability measure `(μ A)⁻¹ • μ.restrict A`.
     - `law_of_total_variance_twoRegion`: exact two-region variance decomposition on any
       probability space `(Ω, μ)` partitioned into `S` and `L = Sᶜ` (`0 < p_S, p_L < 1`):
       `Var_μ(f) = p_S Var_{μ_S}(f) + p_L Var_{μ_L}(f) + p_S p_L (E_{μ_S}[f] - E_{μ_L}[f])²`.
     - `twoScale_poincare_merger_fullEnergy` & `twoScale_poincare_merger_condEnergy`:
       exact two-scale Poincaré merger theorems combining a small-field Poincaré constant `C_S`
       with large-field variance and inter-region mean-difference bridge bounds into
       `Var_μ(f) ≤ (C_S + p_L * (C_L + p_S * C_bridge)) * E_μ[G]`.
     - `radial_collar_cauchy_schwarz`, `radial_weighted_muckenhoupt_bridge`, and
       `radial_twoRegion_meanDiff_muckenhoupt_bound`: exact 1D collar-crossing Cauchy–Schwarz
       `|f(θ₂) - f(θ₁)|² ≤ (θ₂ - θ₁) ∫ |f'|²`, weighted Muckenhoupt bridge
       `|f(θ₂) - f(θ₁)|² ≤ (∫ w⁻¹) (∫ (f')² w)`, and two-region mean-difference bound
       `(E_{μ_S}[f] - E_{μ_L}[f])² ≤ (∫ p⁻¹) E_μ[(f')²]` on `[a, b]`.
     - `singleLinkWilsonMeasure_capPiDivThree_tail_le`: specialization of
       `singleLinkWilsonMeasure_largeField_tail_le` to `ε = 1 - cos(π / 3) = 1 / 2`, giving
       `p_L(r) ≤ (8 √2 π) exp(-r / 4)`.
     - `twoScale_globalConst_le_inv_r`, `twoScale_globalConst_tendsto_zero`, and
       `twoScale_globalConst_lt_holleyStroock`: proves `C_global(r) = 2 / (r + 4) + A exp(-c r)`
       satisfies `C_global(r) ≤ (2 + A / c) / r = O(1 / r)` for all `r > 0`, `C_global(r) → 0`
       as `r → ∞`, and strictly beats `(4 / 3) exp(2 r)` for all `r ≥ (6 A) / (5 c)`.

  3. **Section 3 — Regular 6-Staple `O(1 / (c₀ β))` Specialization & Volume-Independent
     Product Tensorization on `spatialTorus3D L`:**
     - `isRegularSixStaple c₀ S`: regular staple event `c₀ ≤ sixStapleNorm S`.
     - `sixStaple_regular_smallField_poincare_invBeta` & `sixStaple_regular_largeField_tail_expDecay`:
       on regular 6-staple configurations (`c₀ ≤ sixStapleNorm S`), the radial small-field cap
       satisfies Brascamp–Lieb Poincaré with constant `2 / (c₀ β + 4) < 2 / (c₀ β)` and the
       full-manifold large-field complement (`θ ≥ π / 3`) has tail `≤ (8 √2 π) exp(-(c₀ β) / 4)`.
     - `spatialTorus3D_product_radialSmallField_poincare_invBeta`: unconditional volume-independent
       `O(1 / (c₀ β))` product Poincaré inequality on `(spatialTorus3D L).Edge → ℝ` for products
       of regular 6-staple radial small-field Wilson measures via `efronStein_product_tensorization`.
     - `spatialTorus3D_product_invBeta_poincare_casimir`: volume-independent `O(1 / (c₀ β))`
       product tensorization on `SU2Mat^{(spatialTorus3D L).Edge}` via
       `spatialTorus3D_efronStein_product_tensorization`, transferring any single-link `O(1 / β)`
       Casimir Poincaré bound to the product measure with zero `3 L³` blowup.

  what_it_does_not_establish:
  - Does NOT prove an unconditional full-manifold 3D non-radial `O(1 / r)` Poincaré inequality
    on all of `SU(2) ≅ S³` for arbitrary non-radial `ContDiff ℝ 2` functions without radial
    symmetry: controlling the non-radial angular `S²` modes on the large-field cap `θ > π / 3`
    and upgrading the 1D radial Muckenhoupt bridge to a full 3D non-radial `S³` collar-crossing
    bridge with `O(1 / r)` constant (free of `exp(2 r)` in `C_L` and `C_bridge`) remains open.
  - Does NOT tensorize across *coupled* links on `threeSliceLaw E` at weak coupling `β ≫ 1`
    (Section 3 tensorizes *product* measures of single-link conditional laws).
  - Does NOT construct the continuum 4D `SU(2)` Yang–Mills theory or prove the mass gap.
  - Makes no claim about `src/mlx2/` runtime code.

  classification: derived_lemma (exact cosine-action radial potential convexity on (0, pi/3],
    small-field cap O(1/r) Brascamp-Lieb Poincare inequality, two-scale conditional-variance
    merger with 1D Muckenhoupt bridge and crossover vs Holley-Stroock, regular 6-staple O(1/beta)
    specialization, and volume-independent product tensorization on spatialTorus3D L).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.BrascampLiebTruncatedGaussianPoincareBridge
import MathIR.YM.SU2FullManifoldSingleLinkPoincareAndTensorBridge
import MathIR.YM.SU2VolumeUniformHaarJacobianConvexityBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Set Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.S3PoincareTensorization
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU2ChartConvexPinnedPoincareAndAnchorGap
open MathIR.YM.BrascampLiebTruncatedGaussianPoincare
open MathIR.YM.SU2FullManifoldSingleLinkPoincareAndTensor
open MathIR.YM.SU2VolumeUniformHaarJacobianConvexity
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2ProductPoincareAndWilson

namespace MathIR.YM.SU2GlobalInvBetaSingleLinkPoincare

noncomputable section

-- ============================================================================
-- Section 1: Exact Radial Effective Potential Convexity on the Cosine Wilson
--            Action & Small-Field Cap `O(1 / r)` Brascamp–Lieb Poincaré
-- ============================================================================

section RadialWilsonConvexity

/-- Exact radial effective potential on `(0, π)` for the `S³` / `SU(2)` single-link
    Wilson density `exp(r * cos θ) * sin² θ`:
    `Ψ_r(θ) = -r * cos θ - 2 * log (sin θ)`. -/
def wilsonRadialPot (r θ : ℝ) : ℝ :=
  -r * Real.cos θ - 2 * Real.log (Real.sin θ)

/-- Exact first derivative `Ψ_r'(θ) = r * sin θ - 2 * cos θ / sin θ` on `(0, π)`. -/
def wilsonRadialPotDeriv (r θ : ℝ) : ℝ :=
  r * Real.sin θ - 2 * Real.cos θ / Real.sin θ

/-- Exact second derivative `Ψ_r''(θ) = r * cos θ + 2 / sin² θ` on `(0, π)`. -/
def wilsonRadialPotSecondDeriv (r θ : ℝ) : ℝ :=
  r * Real.cos θ + 2 / (Real.sin θ) ^ 2

/-- Exact exponential identity matching the `S³` Weyl radial density of
    `singleLinkWilsonMeasure r 1`:
    `exp (-Ψ_r(θ)) = exp (r * cos θ) * (sin θ) ^ 2` for every `θ ∈ (0, π)`. -/
theorem exp_neg_wilsonRadialPot_eq (r : ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    Real.exp (-wilsonRadialPot r θ) = Real.exp (r * Real.cos θ) * (Real.sin θ) ^ 2 := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  unfold wilsonRadialPot
  have hexp : -(-r * Real.cos θ - 2 * Real.log (Real.sin θ)) =
      r * Real.cos θ + (2 : ℕ) * Real.log (Real.sin θ) := by
    push_cast; ring
  rw [hexp, Real.exp_add, Real.exp_nat_mul, Real.exp_log hsin]

/-- **Exact First Derivative of `wilsonRadialPot r` on `(0, π)`:**
    `HasDerivAt (wilsonRadialPot r) (r * sin θ - 2 * cos θ / sin θ) θ`. -/
theorem hasDerivAt_wilsonRadialPot (r : ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    HasDerivAt (wilsonRadialPot r) (wilsonRadialPotDeriv r θ) θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have h1 : HasDerivAt (fun t => -r * Real.cos t) (-r * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).const_mul (-r)
  have h2 : HasDerivAt (fun t => 2 * Real.log (Real.sin t)) (2 * (Real.cos θ / Real.sin θ)) θ :=
    ((Real.hasDerivAt_sin θ).log hsin.ne').const_mul 2
  refine (h1.sub h2).congr_deriv ?_
  unfold wilsonRadialPotDeriv
  ring

/-- **Exact Second Derivative of `wilsonRadialPot r` on `(0, π)`:**
    `HasDerivAt (wilsonRadialPotDeriv r) (r * cos θ + 2 / sin² θ) θ`. -/
theorem hasDerivAt_wilsonRadialPot_deriv (r : ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    HasDerivAt (wilsonRadialPotDeriv r) (wilsonRadialPotSecondDeriv r θ) θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have h1 : HasDerivAt (fun t => r * Real.sin t) (r * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul r
  have h2 : HasDerivAt (fun t => 2 * Real.cos t / Real.sin t)
      (((2 * (-Real.sin θ)) * Real.sin θ - (2 * Real.cos θ) * Real.cos θ) / (Real.sin θ) ^ 2) θ :=
    ((Real.hasDerivAt_cos θ).const_mul 2).div (Real.hasDerivAt_sin θ) hsin.ne'
  refine (h1.sub h2).congr_deriv ?_
  unfold wilsonRadialPotSecondDeriv
  have hpyth : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hnum : (2 * (-Real.sin θ)) * Real.sin θ - (2 * Real.cos θ) * Real.cos θ = -2 := by
    nlinarith
  rw [hnum]
  field_simp [hsin.ne']
  ring

/-- **Strict Uniform Convexity Floor on Any Small-Field Cap `(0, θ₀]` (`0 < θ₀ < π / 2`):**
    For EVERY `r ≥ 0`, `0 < θ₀ < π / 2`, and `θ ∈ (0, θ₀]`:
    `r * cos θ₀ + 2 ≤ Ψ_r''(θ) = r * cos θ + 2 / sin² θ`. -/
theorem wilsonRadialPot_secondDeriv_ge {r θ₀ θ : ℝ} (hr : 0 ≤ r)
    (hθ₀_lt : θ₀ < Real.pi / 2) (hθ0 : 0 < θ) (hθ_le : θ ≤ θ₀) :
    r * Real.cos θ₀ + 2 ≤ wilsonRadialPotSecondDeriv r θ := by
  have hθpi : θ < Real.pi := by linarith [Real.pi_pos]
  have hθ₀_pi : θ₀ ≤ Real.pi := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hsin_sq_le : (Real.sin θ) ^ 2 ≤ 1 := by nlinarith
  have hsin_sq_pos : 0 < (Real.sin θ) ^ 2 := sq_pos_of_pos hsin_pos
  have hinv_ge : (1 : ℝ) ≤ 1 / (Real.sin θ) ^ 2 := by
    rw [le_div_iff₀ hsin_sq_pos, one_mul]
    exact hsin_sq_le
  have hcos_ge : Real.cos θ₀ ≤ Real.cos θ :=
    Real.strictAntiOn_cos.antitoneOn ⟨hθ0.le, hθpi.le⟩ ⟨hθ0.le.trans hθ_le, hθ₀_pi⟩ hθ_le
  unfold wilsonRadialPotSecondDeriv
  have hrcos : r * Real.cos θ₀ ≤ r * Real.cos θ := mul_le_mul_of_nonneg_left hcos_ge hr
  have h2sin : (2 : ℝ) ≤ 2 / (Real.sin θ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hinv_ge (by norm_num : (0 : ℝ) ≤ 2)
    rw [mul_one, mul_one_div] at h
    exact h
  linarith

/-- **Strict Uniform Convexity Floor on the Small-Field Cap `(0, π / 3]`:**
    Since `cos (π / 3) = 1 / 2`, for EVERY `r ≥ 0` and `θ ∈ (0, π / 3]`:
    `r / 2 + 2 ≤ Ψ_r''(θ)`. -/
theorem wilsonRadialPot_secondDeriv_ge_capPiDivThree {r θ : ℝ} (hr : 0 ≤ r)
    (hθ0 : 0 < θ) (hθ_le : θ ≤ Real.pi / 3) :
    r / 2 + 2 ≤ wilsonRadialPotSecondDeriv r θ := by
  have hpi3 : Real.pi / 3 < Real.pi / 2 := by linarith [Real.pi_pos]
  have h := wilsonRadialPot_secondDeriv_ge hr hpi3 hθ0 hθ_le
  rw [Real.cos_pi_div_three] at h
  linarith

/-- **Headline Theorem 1 — Exact Small-Field Cap `O(1 / r)` Brascamp–Lieb Radial Poincaré
    Inequality on `[a, b] ⊂ (0, θ₀]` (`0 < θ₀ < π / 2`):**
    For EVERY `r ≥ 0`, every cap angle `0 < θ₀ < π / 2`, every `[a, b] ⊂ (0, θ₀]` (`0 < a < b ≤ θ₀`),
    and every `C¹` observable `g` on `[a, b]`:
    `Var_{μ_{r,[a,b]}}(g) ≤ (r * cos θ₀ + 2)⁻¹ * E_{μ_{r,[a,b]}}[(g')²]`,
    with ZERO exponential-in-`r` blowup and zero dependence on `[a, b]`. -/
theorem wilsonRadial_smallField_brascampLieb_poincare_Icc
    {r θ₀ a b : ℝ} (hr : 0 ≤ r) (hθ₀_lt : θ₀ < Real.pi / 2)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ θ₀)
    {g g' : ℝ → ℝ}
    (hg' : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc a b)) :
    letI : IsProbabilityMeasure (tiltedIccMeasure a b (wilsonRadialPot r)) :=
      isProbabilityMeasure_tiltedIccMeasure hab
        (fun t ht => (hasDerivAt_wilsonRadialPot r
          (lt_of_lt_of_le ha ht.1)
          (lt_of_le_of_lt (ht.2.trans hb) (by linarith [Real.pi_pos]))).continuousAt.continuousWithinAt)
    probVariance (tiltedIccMeasure a b (wilsonRadialPot r)) g ≤
      (r * Real.cos θ₀ + 2)⁻¹ *
        ∫ t, (g' t) ^ 2 ∂(tiltedIccMeasure a b (wilsonRadialPot r)) := by
  have hθ₀_pos : 0 < θ₀ := ha.trans (hab.trans_le hb)
  have hcos_pos : 0 < Real.cos θ₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₀_lt⟩
  have hα_pos : 0 < r * Real.cos θ₀ + 2 := by positivity
  have hV' : ∀ t ∈ Set.Icc a b, HasDerivAt (wilsonRadialPot r) (wilsonRadialPotDeriv r t) t := by
    intro t ht
    exact hasDerivAt_wilsonRadialPot r
      (lt_of_lt_of_le ha ht.1)
      (lt_of_le_of_lt (ht.2.trans hb) (by linarith [Real.pi_pos]))
  have hV'' : ∀ t ∈ Set.Icc a b,
      HasDerivAt (wilsonRadialPotDeriv r) (wilsonRadialPotSecondDeriv r t) t := by
    intro t ht
    exact hasDerivAt_wilsonRadialPot_deriv r
      (lt_of_lt_of_le ha ht.1)
      (lt_of_le_of_lt (ht.2.trans hb) (by linarith [Real.pi_pos]))
  have hV''_cont : ContinuousOn (wilsonRadialPotSecondDeriv r) (Set.Icc a b) := by
    unfold wilsonRadialPotSecondDeriv
    refine (continuousOn_const.mul Real.continuous_cos.continuousOn).add ?_
    refine continuousOn_const.div (Real.continuous_sin.continuousOn.pow 2) ?_
    intro t ht
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi
      (lt_of_lt_of_le ha ht.1)
      (lt_of_le_of_lt (ht.2.trans hb) (by linarith [Real.pi_pos]))
    exact pow_ne_zero 2 hsin.ne'
  have hV''_ge : ∀ t ∈ Set.Icc a b, r * Real.cos θ₀ + 2 ≤ wilsonRadialPotSecondDeriv r t := by
    intro t ht
    exact wilsonRadialPot_secondDeriv_ge hr hθ₀_lt
      (lt_of_lt_of_le ha ht.1) (ht.2.trans hb)
  have hBL := brascampLieb_poincare_Icc hab hα_pos hV' hV'' hV''_cont hV''_ge hg' hg'_cont
  simpa [one_div] using hBL

/-- **Exact Small-Field Cap `(0, π / 3]` Brascamp–Lieb Poincaré Inequality (`C_S(r) = 2 / (r + 4)`):**
    For EVERY `r ≥ 0`, every `[a, b] ⊂ (0, π / 3]`, and every `C¹` observable `g` on `[a, b]`:
    `Var_{μ_{r,[a,b]}}(g) ≤ (2 / (r + 4)) * E_{μ_{r,[a,b]}}[(g')²]`. -/
theorem wilsonRadial_capPiDivThree_brascampLieb_poincare_Icc
    {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hab : a < b) (hb : b ≤ Real.pi / 3)
    {g g' : ℝ → ℝ}
    (hg' : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc a b)) :
    letI : IsProbabilityMeasure (tiltedIccMeasure a b (wilsonRadialPot r)) :=
      isProbabilityMeasure_tiltedIccMeasure hab
        (fun t ht => (hasDerivAt_wilsonRadialPot r
          (lt_of_lt_of_le ha ht.1)
          (lt_of_le_of_lt (ht.2.trans hb) (by linarith [Real.pi_pos]))).continuousAt.continuousWithinAt)
    probVariance (tiltedIccMeasure a b (wilsonRadialPot r)) g ≤
      (2 / (r + 4)) *
        ∫ t, (g' t) ^ 2 ∂(tiltedIccMeasure a b (wilsonRadialPot r)) := by
  have hpi3 : Real.pi / 3 < Real.pi / 2 := by linarith [Real.pi_pos]
  have h := wilsonRadial_smallField_brascampLieb_poincare_Icc hr hpi3 ha hab hb hg' hg'_cont
  rw [Real.cos_pi_div_three] at h
  have hconst : (r * (1 / 2 : ℝ) + 2)⁻¹ = 2 / (r + 4) := by
    have hpos : r + 4 ≠ 0 := by linarith
    field_simp [hpos]
    ring
  rwa [hconst] at h

/-- Elementary decay comparisons for the small-field cap Poincaré constant `2 / (r + 4)`. -/
theorem capPiDivThree_const_bounds {r : ℝ} (hr : 0 < r) :
    2 / (r + 4) < 2 / r ∧ 2 / (r + 4) < (4 / 3 : ℝ) * Real.exp (2 * r) := by
  have h1 : 2 / (r + 4) < 2 / r := by
    rw [div_lt_div_iff₀ (by linarith) hr]
    linarith
  have hexp : (1 : ℝ) ≤ Real.exp (2 * r) := by
    have := Real.add_one_le_exp (2 * r)
    linarith
  have h2 : 2 / (r + 4) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact ⟨h1, by linarith⟩

end RadialWilsonConvexity

-- ============================================================================
-- Section 2: Two-Scale Conditional-Variance Merger, 1D Radial Muckenhoupt
--            Collar-Crossing Bridge & Explicit Crossover vs Holley–Stroock
-- ============================================================================

section TwoScaleMergerAndMuckenhouptBridge

/-- Normalized conditional probability measure `(μ A)⁻¹ • μ.restrict A` on a measurable set `A`. -/
def condProbMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω) : Measure Ω :=
  (μ A)⁻¹ • μ.restrict A

lemma isProbabilityMeasure_condProbMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Set Ω}
    (hA_pos : 0 < (μ A).toReal) :
    IsProbabilityMeasure (condProbMeasure μ A) := by
  constructor
  have hne_top : μ A ≠ ⊤ := measure_ne_top μ A
  have hne_zero : μ A ≠ 0 := by
    intro h0
    rw [h0, ENNReal.toReal_zero] at hA_pos
    exact lt_irrefl _ hA_pos
  unfold condProbMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hne_zero hne_top

lemma integral_condProbMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Set Ω}
    (f : Ω → ℝ) :
    ∫ x, f x ∂(condProbMeasure μ A) = ((μ A).toReal)⁻¹ * ∫ x in A, f x ∂μ := by
  unfold condProbMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

lemma integrable_condProbMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Set Ω}
    (hA_pos : 0 < (μ A).toReal) {f : Ω → ℝ} (hf : Integrable f μ) :
    Integrable f (condProbMeasure μ A) := by
  have hne_zero : μ A ≠ 0 := by
    intro h0
    rw [h0, ENNReal.toReal_zero] at hA_pos
    exact lt_irrefl _ hA_pos
  unfold condProbMeasure
  exact hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hne_zero)

/-- Exact two-region expectation split on a probability space `(Ω, μ)` partitioned into `S` and `Sᶜ`:
    `E_μ[f] = p_S * E_{μ_S}[f] + p_L * E_{μ_L}[f]`. -/
theorem integral_twoRegion_split {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S)
    (hpS_pos : 0 < (μ S).toReal) (hpL_pos : 0 < (μ Sᶜ).toReal)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    ∫ x, f x ∂μ =
      (μ S).toReal * (∫ x, f x ∂(condProbMeasure μ S)) +
      (μ Sᶜ).toReal * (∫ x, f x ∂(condProbMeasure μ Sᶜ)) := by
  rw [integral_condProbMeasure, integral_condProbMeasure]
  rw [← mul_assoc, mul_inv_cancel₀ hpS_pos.ne', one_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hpL_pos.ne', one_mul]
  exact (integral_add_compl hS hf).symm

/-- **Exact Law of Total Variance (Two-Region Conditional-Variance Decomposition):**
    For ANY probability space `(Ω, μ)`, ANY measurable partition `S ∪ Sᶜ = Ω` with
    `p_S = μ(S) > 0` and `p_L = μ(Sᶜ) > 0`, and ANY square-integrable `f : Ω → ℝ`:
    `Var_μ(f) = p_S * Var_{μ_S}(f) + p_L * Var_{μ_L}(f) + p_S * p_L * (E_{μ_S}[f] - E_{μ_L}[f])²`. -/
theorem law_of_total_variance_twoRegion {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S)
    (hpS_pos : 0 < (μ S).toReal) (hpL_pos : 0 < (μ Sᶜ).toReal)
    {f : Ω → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun x => (f x) ^ 2) μ) :
    let μ_S := condProbMeasure μ S
    let μ_L := condProbMeasure μ Sᶜ
    let p_S := (μ S).toReal
    let p_L := (μ Sᶜ).toReal
    centeredVar μ f =
      p_S * centeredVar μ_S f +
      p_L * centeredVar μ_L f +
      p_S * p_L * ((∫ x, f x ∂μ_S) - (∫ x, f x ∂μ_L)) ^ 2 := by
  intro μ_S μ_L p_S p_L
  letI : IsProbabilityMeasure μ_S := isProbabilityMeasure_condProbMeasure μ hpS_pos
  letI : IsProbabilityMeasure μ_L := isProbabilityMeasure_condProbMeasure μ hpL_pos
  have hsum_p : p_S + p_L = 1 := by
    have hadd := measure_add_measure_compl (μ := μ) hS
    rw [measure_univ] at hadd
    have htoReal := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top μ S) (measure_ne_top μ Sᶜ), ENNReal.toReal_one] at htoReal
    exact htoReal
  have hf_S : Integrable f μ_S := integrable_condProbMeasure μ hpS_pos hf
  have hf_L : Integrable f μ_L := integrable_condProbMeasure μ hpL_pos hf
  have hf2_S : Integrable (fun x => (f x) ^ 2) μ_S := integrable_condProbMeasure μ hpS_pos hf2
  have hf2_L : Integrable (fun x => (f x) ^ 2) μ_L := integrable_condProbMeasure μ hpL_pos hf2
  have hmean : ∫ x, f x ∂μ = p_S * (∫ x, f x ∂μ_S) + p_L * (∫ x, f x ∂μ_L) :=
    integral_twoRegion_split μ hS hpS_pos hpL_pos hf
  have hmean2 : ∫ x, (f x) ^ 2 ∂μ =
      p_S * (∫ x, (f x) ^ 2 ∂μ_S) + p_L * (∫ x, (f x) ^ 2 ∂μ_L) :=
    integral_twoRegion_split μ hS hpS_pos hpL_pos hf2
  rw [centeredVar_eq_probVariance, centeredVar_eq_probVariance, centeredVar_eq_probVariance]
  rw [probVariance_eq_integral_sq_sub_sq_integral μ hf hf2]
  rw [probVariance_eq_integral_sq_sub_sq_integral μ_S hf_S hf2_S]
  rw [probVariance_eq_integral_sq_sub_sq_integral μ_L hf_L hf2_L]
  rw [hmean, hmean2]
  have hpL_eq : p_L = 1 - p_S := by linarith
  rw [hpL_eq]
  ring

/-- **Headline Theorem 2 — Two-Scale Poincaré Merger (Full-Energy Large-Field & Bridge Control):**
    On ANY probability space `(Ω, μ)` partitioned into small-field `S` and large-field `Sᶜ`:
    if `μ_S` satisfies a Poincaré inequality with constant `C_S`, `Var_{μ_L}(f) ≤ C_L * E_μ[G]`,
    and `(E_{μ_S}[f] - E_{μ_L}[f])² ≤ C_bridge * E_μ[G]` for a nonnegative integrable Dirichlet
    integrand `G`, then:
    `Var_μ(f) ≤ (C_S + p_L * (C_L + p_S * C_bridge)) * E_μ[G]`. -/
theorem twoScale_poincare_merger_fullEnergy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S)
    (hpS_pos : 0 < (μ S).toReal) (hpL_pos : 0 < (μ Sᶜ).toReal)
    {f G : Ω → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hG_nn : ∀ x, 0 ≤ G x) (hG_int : Integrable G μ)
    {C_S C_L C_bridge : ℝ} (hCS_nn : 0 ≤ C_S)
    (hPoinc_S : centeredVar (condProbMeasure μ S) f ≤
      C_S * ∫ x, G x ∂(condProbMeasure μ S))
    (hVar_L : centeredVar (condProbMeasure μ Sᶜ) f ≤ C_L * ∫ x, G x ∂μ)
    (hBridge : ((∫ x, f x ∂(condProbMeasure μ S)) - (∫ x, f x ∂(condProbMeasure μ Sᶜ))) ^ 2 ≤
      C_bridge * ∫ x, G x ∂μ) :
    let p_S := (μ S).toReal
    let p_L := (μ Sᶜ).toReal
    centeredVar μ f ≤ (C_S + p_L * (C_L + p_S * C_bridge)) * ∫ x, G x ∂μ := by
  intro p_S p_L
  have hLTV := law_of_total_variance_twoRegion μ hS hpS_pos hpL_pos hf hf2
  have hG_S_le : p_S * (∫ x, G x ∂(condProbMeasure μ S)) ≤ ∫ x, G x ∂μ := by
    have hsplit := integral_twoRegion_split μ hS hpS_pos hpL_pos hG_int
    have hGL_nn : 0 ≤ p_L * ∫ x, G x ∂(condProbMeasure μ Sᶜ) :=
      mul_nonneg hpL_pos.le (integral_nonneg hG_nn)
    linarith
  have hterm_S : p_S * centeredVar (condProbMeasure μ S) f ≤ C_S * ∫ x, G x ∂μ := by
    calc p_S * centeredVar (condProbMeasure μ S) f
        ≤ p_S * (C_S * ∫ x, G x ∂(condProbMeasure μ S)) :=
          mul_le_mul_of_nonneg_left hPoinc_S hpS_pos.le
      _ = C_S * (p_S * ∫ x, G x ∂(condProbMeasure μ S)) := by ring
      _ ≤ C_S * ∫ x, G x ∂μ := mul_le_mul_of_nonneg_left hG_S_le hCS_nn
  have hterm_L : p_L * centeredVar (condProbMeasure μ Sᶜ) f ≤ (p_L * C_L) * ∫ x, G x ∂μ := by
    calc p_L * centeredVar (condProbMeasure μ Sᶜ) f
        ≤ p_L * (C_L * ∫ x, G x ∂μ) := mul_le_mul_of_nonneg_left hVar_L hpL_pos.le
      _ = (p_L * C_L) * ∫ x, G x ∂μ := by ring
  have hterm_B : p_S * p_L *
      ((∫ x, f x ∂(condProbMeasure μ S)) - (∫ x, f x ∂(condProbMeasure μ Sᶜ))) ^ 2 ≤
      (p_S * p_L * C_bridge) * ∫ x, G x ∂μ := by
    calc p_S * p_L *
          ((∫ x, f x ∂(condProbMeasure μ S)) - (∫ x, f x ∂(condProbMeasure μ Sᶜ))) ^ 2
        ≤ p_S * p_L * (C_bridge * ∫ x, G x ∂μ) :=
          mul_le_mul_of_nonneg_left hBridge (mul_nonneg hpS_pos.le hpL_pos.le)
      _ = (p_S * p_L * C_bridge) * ∫ x, G x ∂μ := by ring
  linarith

/-- **Two-Scale Poincaré Merger (Conditional-Energy Variant):**
    When both `μ_S` and `μ_L` satisfy conditional Poincaré inequalities with constants `C_S`
    and `C_L` respectively, and `(E_{μ_S}[f] - E_{μ_L}[f])² ≤ C_bridge * E_μ[G]`, then:
    `Var_μ(f) ≤ (max C_S C_L + p_S * p_L * C_bridge) * E_μ[G]`. -/
theorem twoScale_poincare_merger_condEnergy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S)
    (hpS_pos : 0 < (μ S).toReal) (hpL_pos : 0 < (μ Sᶜ).toReal)
    {f G : Ω → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hG_nn : ∀ x, 0 ≤ G x) (hG_int : Integrable G μ)
    {C_S C_L C_bridge : ℝ}
    (hPoinc_S : centeredVar (condProbMeasure μ S) f ≤
      C_S * ∫ x, G x ∂(condProbMeasure μ S))
    (hPoinc_L : centeredVar (condProbMeasure μ Sᶜ) f ≤
      C_L * ∫ x, G x ∂(condProbMeasure μ Sᶜ))
    (hBridge : ((∫ x, f x ∂(condProbMeasure μ S)) - (∫ x, f x ∂(condProbMeasure μ Sᶜ))) ^ 2 ≤
      C_bridge * ∫ x, G x ∂μ) :
    let p_S := (μ S).toReal
    let p_L := (μ Sᶜ).toReal
    centeredVar μ f ≤ (max C_S C_L + p_S * p_L * C_bridge) * ∫ x, G x ∂μ := by
  intro p_S p_L
  have hLTV := law_of_total_variance_twoRegion μ hS hpS_pos hpL_pos hf hf2
  have hsplit := integral_twoRegion_split μ hS hpS_pos hpL_pos hG_int
  have hGS_nn : 0 ≤ ∫ x, G x ∂(condProbMeasure μ S) := integral_nonneg hG_nn
  have hGL_nn : 0 ≤ ∫ x, G x ∂(condProbMeasure μ Sᶜ) := integral_nonneg hG_nn
  have hterm_S : p_S * centeredVar (condProbMeasure μ S) f ≤
      max C_S C_L * (p_S * ∫ x, G x ∂(condProbMeasure μ S)) := by
    calc p_S * centeredVar (condProbMeasure μ S) f
        ≤ p_S * (C_S * ∫ x, G x ∂(condProbMeasure μ S)) :=
          mul_le_mul_of_nonneg_left hPoinc_S hpS_pos.le
      _ = C_S * (p_S * ∫ x, G x ∂(condProbMeasure μ S)) := by ring
      _ ≤ max C_S C_L * (p_S * ∫ x, G x ∂(condProbMeasure μ S)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hpS_pos.le hGS_nn)
  have hterm_L : p_L * centeredVar (condProbMeasure μ Sᶜ) f ≤
      max C_S C_L * (p_L * ∫ x, G x ∂(condProbMeasure μ Sᶜ)) := by
    calc p_L * centeredVar (condProbMeasure μ Sᶜ) f
        ≤ p_L * (C_L * ∫ x, G x ∂(condProbMeasure μ Sᶜ)) :=
          mul_le_mul_of_nonneg_left hPoinc_L hpL_pos.le
      _ = C_L * (p_L * ∫ x, G x ∂(condProbMeasure μ Sᶜ)) := by ring
      _ ≤ max C_S C_L * (p_L * ∫ x, G x ∂(condProbMeasure μ Sᶜ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hpL_pos.le hGL_nn)
  have hterm_B : p_S * p_L *
      ((∫ x, f x ∂(condProbMeasure μ S)) - (∫ x, f x ∂(condProbMeasure μ Sᶜ))) ^ 2 ≤
      (p_S * p_L * C_bridge) * ∫ x, G x ∂μ := by
    calc p_S * p_L *
          ((∫ x, f x ∂(condProbMeasure μ S)) - (∫ x, f x ∂(condProbMeasure μ Sᶜ))) ^ 2
        ≤ p_S * p_L * (C_bridge * ∫ x, G x ∂μ) :=
          mul_le_mul_of_nonneg_left hBridge (mul_nonneg hpS_pos.le hpL_pos.le)
      _ = (p_S * p_L * C_bridge) * ∫ x, G x ∂μ := by ring
  have hSL : max C_S C_L * (p_S * ∫ x, G x ∂(condProbMeasure μ S)) +
      max C_S C_L * (p_L * ∫ x, G x ∂(condProbMeasure μ Sᶜ)) =
      max C_S C_L * ∫ x, G x ∂μ := by
    rw [← mul_add]
    congr 1
    exact hsplit.symm
  linarith

-- ---- 1D Radial Collar-Crossing Cauchy–Schwarz & Weighted Muckenhoupt Bridge ----

/-- Elementary 1D weighted Cauchy–Schwarz inequality on `[θ₁, θ₂]`:
    for any continuous `u, v` on `[θ₁, θ₂]` (`θ₁ ≤ θ₂`),
    `(∫ t in θ₁..θ₂, u t * v t)² ≤ (∫ t in θ₁..θ₂, (u t)²) * (∫ t in θ₁..θ₂, (v t)²)`. -/
lemma intervalIntegral_cauchy_schwarz {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc θ₁ θ₂)) (hv : ContinuousOn v (Set.Icc θ₁ θ₂)) :
    (∫ t in θ₁..θ₂, u t * v t) ^ 2 ≤
      (∫ t in θ₁..θ₂, (u t) ^ 2) * (∫ t in θ₁..θ₂, (v t) ^ 2) := by
  have hu2_int : IntervalIntegrable (fun t => (u t) ^ 2) volume θ₁ θ₂ := by
    rw [← Set.uIcc_of_le hθ] at hu
    exact (hu.pow 2).intervalIntegrable
  have hv2_int : IntervalIntegrable (fun t => (v t) ^ 2) volume θ₁ θ₂ := by
    rw [← Set.uIcc_of_le hθ] at hv
    exact (hv.pow 2).intervalIntegrable
  have huv_int : IntervalIntegrable (fun t => u t * v t) volume θ₁ θ₂ := by
    rw [← Set.uIcc_of_le hθ] at hu hv
    exact (hu.mul hv).intervalIntegrable
  let A : ℝ := ∫ t in θ₁..θ₂, (u t) ^ 2
  let B : ℝ := ∫ t in θ₁..θ₂, u t * v t
  let C : ℝ := ∫ t in θ₁..θ₂, (v t) ^ 2
  have hquad : ∀ s : ℝ, 0 ≤ A * s ^ 2 - 2 * B * s + C := by
    intro s
    have hnn : 0 ≤ ∫ t in θ₁..θ₂, (s * u t - v t) ^ 2 :=
      intervalIntegral.integral_nonneg hθ fun t _ => sq_nonneg _
    have hexp : (fun t => (s * u t - v t) ^ 2) =
        fun t => (s ^ 2 * (u t) ^ 2 - (2 * s) * (u t * v t)) + (v t) ^ 2 := by
      funext t; ring
    rw [hexp,
      intervalIntegral.integral_add ((hu2_int.const_mul _).sub (huv_int.const_mul _)) hv2_int,
      intervalIntegral.integral_sub (hu2_int.const_mul _) (huv_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    dsimp only [A, B, C]
    linarith
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hθ fun t _ => sq_nonneg _
  by_cases hA0 : A = 0
  · have hlin : ∀ s : ℝ, 0 ≤ -2 * B * s + C := fun s => by
      have := hquad s; rw [hA0] at this; linarith
    have hB0 : B = 0 := by
      by_contra hBne
      have := hlin ((C + 1) / (2 * B))
      have hcalc : -2 * B * ((C + 1) / (2 * B)) + C = -1 := by
        field_simp [hBne]; ring
      linarith
    change B ^ 2 ≤ A * C
    rw [hB0, hA0]
    norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hmin := hquad (B / A)
    have hcalc : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hcalc, le_div_iff₀ hA_pos, zero_mul] at hmin
    linarith

/-- **Exact 1D Radial Collar-Crossing Cauchy–Schwarz Bound:**
    For any `C¹` function `f` on `[θ₁, θ₂]` (`θ₁ ≤ θ₂`):
    `(f θ₂ - f θ₁)² ≤ (θ₂ - θ₁) * ∫ t in θ₁..θ₂, (f' t)²`. -/
theorem radial_collar_cauchy_schwarz {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    {f f' : ℝ → ℝ}
    (hf' : ∀ t ∈ Set.Icc θ₁ θ₂, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc θ₁ θ₂)) :
    (f θ₂ - f θ₁) ^ 2 ≤ (θ₂ - θ₁) * ∫ t in θ₁..θ₂, (f' t) ^ 2 := by
  have hf'_int : IntervalIntegrable f' volume θ₁ θ₂ := by
    rw [← Set.uIcc_of_le hθ] at hf'_cont
    exact hf'_cont.intervalIntegrable
  have hftc : ∫ t in θ₁..θ₂, f' t = f θ₂ - f θ₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
      rw [Set.uIcc_of_le hθ] at ht
      exact hf' t ht) hf'_int
  have hcs := intervalIntegral_cauchy_schwarz hθ
    (u := fun _ => (1 : ℝ)) (v := f') continuousOn_const hf'_cont
  simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
  rwa [hftc] at hcs

/-- **Exact 1D Weighted Muckenhoupt Radial Bridge Bound:**
    For any strictly positive continuous weight `w` on `[θ₁, θ₂]` (`θ₁ ≤ θ₂`) and any `C¹`
    function `f` on `[θ₁, θ₂]`:
    `(f θ₂ - f θ₁)² ≤ (∫ t in θ₁..θ₂, (w t)⁻¹) * (∫ t in θ₁..θ₂, (f' t)² * w t)`. -/
theorem radial_weighted_muckenhoupt_bridge {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    {w f f' : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Icc θ₁ θ₂))
    (hw_pos : ∀ t ∈ Set.Icc θ₁ θ₂, 0 < w t)
    (hf' : ∀ t ∈ Set.Icc θ₁ θ₂, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc θ₁ θ₂)) :
    (f θ₂ - f θ₁) ^ 2 ≤
      (∫ t in θ₁..θ₂, (w t)⁻¹) * (∫ t in θ₁..θ₂, (f' t) ^ 2 * w t) := by
  have hf'_int : IntervalIntegrable f' volume θ₁ θ₂ := by
    rw [← Set.uIcc_of_le hθ] at hf'_cont
    exact hf'_cont.intervalIntegrable
  have hftc : ∫ t in θ₁..θ₂, f' t = f θ₂ - f θ₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
      rw [Set.uIcc_of_le hθ] at ht
      exact hf' t ht) hf'_int
  let u : ℝ → ℝ := fun t => (Real.sqrt (w t))⁻¹
  let v : ℝ → ℝ := fun t => f' t * Real.sqrt (w t)
  have hsqrt_cont : ContinuousOn (fun t => Real.sqrt (w t)) (Set.Icc θ₁ θ₂) :=
    Real.continuous_sqrt.comp_continuousOn hw_cont
  have hu_cont : ContinuousOn u (Set.Icc θ₁ θ₂) :=
    hsqrt_cont.inv₀ fun t ht => (Real.sqrt_pos.mpr (hw_pos t ht)).ne'
  have hv_cont : ContinuousOn v (Set.Icc θ₁ θ₂) := hf'_cont.mul hsqrt_cont
  have hcs := intervalIntegral_cauchy_schwarz hθ hu_cont hv_cont
  have hmul : ∫ t in θ₁..θ₂, u t * v t = ∫ t in θ₁..θ₂, f' t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hθ] at ht
    have hsq_ne : Real.sqrt (w t) ≠ 0 := (Real.sqrt_pos.mpr (hw_pos t ht)).ne'
    dsimp only [u, v]
    field_simp [hsq_ne]
  have hu2 : ∫ t in θ₁..θ₂, (u t) ^ 2 = ∫ t in θ₁..θ₂, (w t)⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hθ] at ht
    dsimp only [u]
    rw [inv_pow, Real.sq_sqrt (hw_pos t ht).le]
  have hv2 : ∫ t in θ₁..θ₂, (v t) ^ 2 = ∫ t in θ₁..θ₂, (f' t) ^ 2 * w t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hθ] at ht
    dsimp only [v]
    rw [mul_pow, Real.sq_sqrt (hw_pos t ht).le]
  rw [hmul, hftc, hu2, hv2] at hcs
  exact hcs

/-- **Exact 1D Weighted Muckenhoupt Two-Region Mean-Difference Bridge on `tiltedIccMeasure a b V`:**
    For any `a < c < b`, continuous potential `V` on `[a, b]`, and `C¹` observable `f` on `[a, b]`,
    the two-region mean difference between `S = Icc a c` and `L = Sᶜ` under
    `μ = tiltedIccMeasure a b V` satisfies:
    `(E_{μ_S}[f] - E_{μ_L}[f])² ≤ (Z_V(a, b) * ∫ t in a..b, exp (V t)) * E_μ[(f')²]`. -/
theorem radial_twoRegion_meanDiff_muckenhoupt_bound
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    {V f f' : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Icc a b))
    (hf' : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc a b)) :
    let μ := tiltedIccMeasure a b V
    let S := Set.Icc a c
    ((∫ t, f t ∂(condProbMeasure μ S)) - (∫ t, f t ∂(condProbMeasure μ Sᶜ))) ^ 2 ≤
      (tiltedIccZ a b V * ∫ t in a..b, Real.exp (V t)) * ∫ t, (f' t) ^ 2 ∂μ := by
  intro μ S
  have hab : a < b := hac.trans hcb
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_tiltedIccMeasure hab hV_cont
  have hZ_pos : 0 < tiltedIccZ a b V := tiltedIccZ_pos hab hV_cont
  have hp_cont : ContinuousOn (fun t => Real.exp (-V t)) (Set.Icc a b) :=
    Real.continuous_exp.comp_continuousOn hV_cont.neg
  have hinv_cont : ContinuousOn (fun t => Real.exp (V t)) (Set.Icc a b) :=
    Real.continuous_exp.comp_continuousOn hV_cont
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    fun t ht => (hf' t ht).continuousAt.continuousWithinAt
  -- Step 1: Pointwise bound `|f θ₁ - f θ₂| ≤ √(M * E_μ[(f')²])` for all `θ₁, θ₂ ∈ [a, b]`
  let M : ℝ := tiltedIccZ a b V * ∫ t in a..b, Real.exp (V t)
  let E : ℝ := ∫ t, (f' t) ^ 2 ∂μ
  have hE_eq : E = (tiltedIccZ a b V)⁻¹ * ∫ t in a..b, (f' t) ^ 2 * Real.exp (-V t) :=
    integral_tiltedIccMeasure hab hV_cont (fun t => (f' t) ^ 2)
  have hE_nn : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hM_nn : 0 ≤ M := mul_nonneg hZ_pos.le
    (intervalIntegral.integral_nonneg hab.le fun _ _ => (Real.exp_pos _).le)
  have hpt_sq : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, (f θ₁ - f θ₂) ^ 2 ≤ M * E := by
    intro θ₁ hθ₁ θ₂ hθ₂
    have hordered : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
        (f v - f u) ^ 2 ≤ M * E := by
      intro u v hu hv huv
      have hsub : Set.Icc u v ⊆ Set.Icc a b := fun t ht => ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
      have hbr := radial_weighted_muckenhoupt_bridge huv
        (hp_cont.mono hsub) (fun t _ => Real.exp_pos _)
        (fun t ht => hf' t (hsub ht)) (hf'_cont.mono hsub)
      have hinv_le : ∫ t in u..v, (Real.exp (-V t))⁻¹ ≤ ∫ t in a..b, Real.exp (V t) := by
        have hrew : ∀ t, (Real.exp (-V t))⁻¹ = Real.exp (V t) := fun t => by
          rw [Real.exp_neg, inv_inv]
        simp_rw [hrew]
        have hint_au : IntervalIntegrable (fun t => Real.exp (V t)) volume a u :=
          (hinv_cont.mono (by rw [Set.uIcc_of_le hu.1]; exact fun t ht => ⟨ht.1, ht.2.trans hu.2⟩)).intervalIntegrable
        have hint_uv : IntervalIntegrable (fun t => Real.exp (V t)) volume u v :=
          (hinv_cont.mono (by rw [Set.uIcc_of_le huv]; exact hsub)).intervalIntegrable
        have hint_vb : IntervalIntegrable (fun t => Real.exp (V t)) volume v b :=
          (hinv_cont.mono (by rw [Set.uIcc_of_le hv.2]; exact fun t ht => ⟨hv.1.trans ht.1, ht.2⟩)).intervalIntegrable
        have h1 := intervalIntegral.integral_add_adjacent_intervals hint_au hint_uv
        have h2 := intervalIntegral.integral_add_adjacent_intervals (hint_au.trans hint_uv) hint_vb
        have hnn1 : 0 ≤ ∫ t in a..u, Real.exp (V t) :=
          intervalIntegral.integral_nonneg hu.1 fun _ _ => (Real.exp_pos _).le
        have hnn2 : 0 ≤ ∫ t in v..b, Real.exp (V t) :=
          intervalIntegral.integral_nonneg hv.2 fun _ _ => (Real.exp_pos _).le
        linarith
      have hdir_le : ∫ t in u..v, (f' t) ^ 2 * Real.exp (-V t) ≤
          ∫ t in a..b, (f' t) ^ 2 * Real.exp (-V t) := by
        have hcont_g : ContinuousOn (fun t => (f' t) ^ 2 * Real.exp (-V t)) (Set.Icc a b) :=
          (hf'_cont.pow 2).mul hp_cont
        have hint_au : IntervalIntegrable (fun t => (f' t) ^ 2 * Real.exp (-V t)) volume a u :=
          (hcont_g.mono (by rw [Set.uIcc_of_le hu.1]; exact fun t ht => ⟨ht.1, ht.2.trans hu.2⟩)).intervalIntegrable
        have hint_uv : IntervalIntegrable (fun t => (f' t) ^ 2 * Real.exp (-V t)) volume u v :=
          (hcont_g.mono (by rw [Set.uIcc_of_le huv]; exact hsub)).intervalIntegrable
        have hint_vb : IntervalIntegrable (fun t => (f' t) ^ 2 * Real.exp (-V t)) volume v b :=
          (hcont_g.mono (by rw [Set.uIcc_of_le hv.2]; exact fun t ht => ⟨hv.1.trans ht.1, ht.2⟩)).intervalIntegrable
        have h1 := intervalIntegral.integral_add_adjacent_intervals hint_au hint_uv
        have h2 := intervalIntegral.integral_add_adjacent_intervals (hint_au.trans hint_uv) hint_vb
        have hnn1 : 0 ≤ ∫ t in a..u, (f' t) ^ 2 * Real.exp (-V t) :=
          intervalIntegral.integral_nonneg hu.1 fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
        have hnn2 : 0 ≤ ∫ t in v..b, (f' t) ^ 2 * Real.exp (-V t) :=
          intervalIntegral.integral_nonneg hv.2 fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
        linarith
      have hME : M * E = (∫ t in a..b, Real.exp (V t)) *
          ∫ t in a..b, (f' t) ^ 2 * Real.exp (-V t) := by
        dsimp only [M]
        rw [hE_eq]
        field_simp [hZ_pos.ne']
      rw [hME]
      exact hbr.trans (mul_le_mul hinv_le hdir_le
        (intervalIntegral.integral_nonneg huv fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        (intervalIntegral.integral_nonneg hab.le fun _ _ => (Real.exp_pos _).le))
    rcases le_total θ₁ θ₂ with hle | hle
    · have := hordered θ₁ θ₂ hθ₁ hθ₂ hle
      rwa [show (f θ₁ - f θ₂) ^ 2 = (f θ₂ - f θ₁) ^ 2 by ring]
    · exact hordered θ₂ θ₁ hθ₂ hθ₁ hle
  -- Step 2: Check both regions have positive mass under `μ`
  have hS_pos : 0 < (μ S).toReal := by
    have hZ_ac : 0 < tiltedIccZ a c V :=
      tiltedIccZ_pos hac (hV_cont.mono fun t ht => ⟨ht.1, ht.2.trans hcb.le⟩)
    have hμS : (μ S).toReal = (tiltedIccZ a b V)⁻¹ * tiltedIccZ a c V := by
      have h1 : (μ S).toReal = ∫ t, S.indicator (fun _ => (1 : ℝ)) t ∂μ := by
        rw [integral_indicator measurableSet_Icc, integral_const, smul_eq_mul, mul_one,
          Measure.real, Measure.restrict_apply_univ]
      rw [h1, integral_tiltedIccMeasure hab hV_cont]
      congr 1
      have hint_left : IntervalIntegrable
          (fun t => S.indicator (fun _ => (1 : ℝ)) t * Real.exp (-V t)) volume a c := by
        have hbase : IntervalIntegrable (fun t => Real.exp (-V t)) volume a c :=
          (hp_cont.mono (by rw [Set.uIcc_of_le hac.le]; exact fun t ht => ⟨ht.1, ht.2.trans hcb.le⟩)).intervalIntegrable
        refine hbase.congr ?_
        intro t ht
        rw [Set.uIoc_of_le hac.le] at ht
        have hmem : t ∈ S := ⟨ht.1.le, ht.2⟩
        simp [Set.indicator_of_mem hmem]
      have hint_right : IntervalIntegrable
          (fun t => S.indicator (fun _ => (1 : ℝ)) t * Real.exp (-V t)) volume c b := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
        intro t ht
        rw [Set.uIoc_of_le hcb.le] at ht
        have hnot : t ∉ S := fun h => not_lt_of_ge h.2 ht.1
        simp [Set.indicator_of_notMem hnot]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
      rw [← hsplit]
      have hleft : ∫ t in a..c, S.indicator (fun _ => (1 : ℝ)) t * Real.exp (-V t) =
          tiltedIccZ a c V := by
        unfold tiltedIccZ
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
        rw [Set.uIoc_of_le hac.le] at ht
        have hmem : t ∈ S := ⟨ht.1.le, ht.2⟩
        simp [Set.indicator_of_mem hmem]
      have hright : ∫ t in c..b, S.indicator (fun _ => (1 : ℝ)) t * Real.exp (-V t) = 0 := by
        calc ∫ t in c..b, S.indicator (fun _ => (1 : ℝ)) t * Real.exp (-V t)
            = ∫ _ in c..b, (0 : ℝ) := by
              refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
              rw [Set.uIoc_of_le hcb.le] at ht
              have hnot : t ∉ S := fun h => not_lt_of_ge h.2 ht.1
              simp [Set.indicator_of_notMem hnot]
          _ = 0 := intervalIntegral.integral_zero
      rw [hleft, hright, add_zero]
    rw [hμS]
    exact mul_pos (inv_pos.mpr hZ_pos) hZ_ac
  have hL_pos : 0 < (μ Sᶜ).toReal := by
    have hZ_cb : 0 < tiltedIccZ c b V :=
      tiltedIccZ_pos hcb (hV_cont.mono fun t ht => ⟨hac.le.trans ht.1, ht.2⟩)
    have hμL : (μ Sᶜ).toReal = (tiltedIccZ a b V)⁻¹ * tiltedIccZ c b V := by
      have h1 : (μ Sᶜ).toReal = ∫ t, Sᶜ.indicator (fun _ => (1 : ℝ)) t ∂μ := by
        rw [integral_indicator measurableSet_Icc.compl, integral_const, smul_eq_mul, mul_one,
          Measure.real, Measure.restrict_apply_univ]
      rw [h1, integral_tiltedIccMeasure hab hV_cont]
      congr 1
      have hint_left : IntervalIntegrable
          (fun t => Sᶜ.indicator (fun _ => (1 : ℝ)) t * Real.exp (-V t)) volume a c := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
        intro t ht
        rw [Set.uIoc_of_le hac.le] at ht
        have hmem : t ∈ S := ⟨ht.1.le, ht.2⟩
        simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
      have hint_right : IntervalIntegrable
          (fun t => Sᶜ.indicator (fun _ => (1 : ℝ)) t * Real.exp (-V t)) volume c b := by
        have hbase : IntervalIntegrable (fun t => Real.exp (-V t)) volume c b :=
          (hp_cont.mono (by rw [Set.uIcc_of_le hcb.le]; exact fun t ht => ⟨hac.le.trans ht.1, ht.2⟩)).intervalIntegrable
        refine hbase.congr ?_
        intro t ht
        rw [Set.uIoc_of_le hcb.le] at ht
        have hnot : t ∉ S := fun h => not_lt_of_ge h.2 ht.1
        simp [Set.indicator_of_mem (Set.mem_compl hnot)]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
      rw [← hsplit]
      have hleft : ∫ t in a..c, Sᶜ.indicator (fun _ => (1 : ℝ)) t * Real.exp (-V t) = 0 := by
        calc ∫ t in a..c, Sᶜ.indicator (fun _ => (1 : ℝ)) t * Real.exp (-V t)
            = ∫ _ in a..c, (0 : ℝ) := by
              refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
              rw [Set.uIoc_of_le hac.le] at ht
              have hmem : t ∈ S := ⟨ht.1.le, ht.2⟩
              simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
          _ = 0 := intervalIntegral.integral_zero
      have hright : ∫ t in c..b, Sᶜ.indicator (fun _ => (1 : ℝ)) t * Real.exp (-V t) =
          tiltedIccZ c b V := by
        unfold tiltedIccZ
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
        rw [Set.uIoc_of_le hcb.le] at ht
        have hnot : t ∉ S := fun h => not_lt_of_ge h.2 ht.1
        simp [Set.indicator_of_mem (Set.mem_compl hnot)]
      rw [hleft, hright, zero_add]
    rw [hμL]
    exact mul_pos (inv_pos.mpr hZ_pos) hZ_cb
  -- Step 3: Average `|f θ₁ - f θ₂| ≤ √(M * E)` over `μ_S` and `μ_L`
  letI : IsProbabilityMeasure (condProbMeasure μ S) :=
    isProbabilityMeasure_condProbMeasure μ hS_pos
  letI : IsProbabilityMeasure (condProbMeasure μ Sᶜ) :=
    isProbabilityMeasure_condProbMeasure μ hL_pos
  have hf_int : Integrable f μ := integrable_tiltedIccMeasure_of_continuousOn hab hV_cont hf_cont
  have hf_S : Integrable f (condProbMeasure μ S) := integrable_condProbMeasure μ hS_pos hf_int
  have hf_L : Integrable f (condProbMeasure μ Sᶜ) := integrable_condProbMeasure μ hL_pos hf_int
  let B : ℝ := Real.sqrt (M * E)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hB_sq : B ^ 2 = M * E := Real.sq_sqrt (mul_nonneg hM_nn hE_nn)
  have hpt_abs : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, |f θ₁ - f θ₂| ≤ B := by
    intro θ₁ hθ₁ θ₂ hθ₂
    have hsq := hpt_sq θ₁ hθ₁ θ₂ hθ₂
    rw [← hB_sq] at hsq
    exact abs_le_of_sq_le_sq hsq hB_nn
  have hae_Icc : ∀ᵐ t ∂μ, t ∈ Set.Icc a b := tiltedIccMeasure_ae_mem_Icc a b V
  have hae_S : ∀ᵐ t ∂(condProbMeasure μ S), t ∈ Set.Icc a b := by
    unfold condProbMeasure
    rw [ae_iff, Measure.smul_apply, smul_eq_mul]
    have h0 : μ.restrict S {t | t ∉ Set.Icc a b} = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans (ae_iff.mp hae_Icc).le)
    rw [h0, mul_zero]
  have hae_L : ∀ᵐ t ∂(condProbMeasure μ Sᶜ), t ∈ Set.Icc a b := by
    unfold condProbMeasure
    rw [ae_iff, Measure.smul_apply, smul_eq_mul]
    have h0 : μ.restrict Sᶜ {t | t ∉ Set.Icc a b} = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans (ae_iff.mp hae_Icc).le)
    rw [h0, mul_zero]
  -- For every `θ₁ ∈ [a, b]`, `|f θ₁ - E_L[f]| ≤ B`
  have hdiff_L : ∀ θ₁ ∈ Set.Icc a b, |f θ₁ - ∫ t, f t ∂(condProbMeasure μ Sᶜ)| ≤ B := by
    intro θ₁ hθ₁
    have heq : f θ₁ - ∫ t, f t ∂(condProbMeasure μ Sᶜ) =
        ∫ t, (f θ₁ - f t) ∂(condProbMeasure μ Sᶜ) := by
      rw [integral_sub (integrable_const _) hf_L, integral_const, probReal_univ, one_smul]
    rw [heq]
    calc |∫ t, (f θ₁ - f t) ∂(condProbMeasure μ Sᶜ)|
        ≤ ∫ t, |f θ₁ - f t| ∂(condProbMeasure μ Sᶜ) := abs_integral_le_integral_abs
      _ ≤ ∫ _, B ∂(condProbMeasure μ Sᶜ) := by
          refine integral_mono_ae ((integrable_const _).sub hf_L).abs (integrable_const B) ?_
          filter_upwards [hae_L] with t ht
          exact hpt_abs θ₁ hθ₁ t ht
      _ = B := by rw [integral_const, probReal_univ, one_smul]
  have hdiff_SL : |(∫ t, f t ∂(condProbMeasure μ S)) - (∫ t, f t ∂(condProbMeasure μ Sᶜ))| ≤ B := by
    have heq : (∫ t, f t ∂(condProbMeasure μ S)) - (∫ t, f t ∂(condProbMeasure μ Sᶜ)) =
        ∫ t, (f t - ∫ s, f s ∂(condProbMeasure μ Sᶜ)) ∂(condProbMeasure μ S) := by
      rw [integral_sub hf_S (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [heq]
    calc |∫ t, (f t - ∫ s, f s ∂(condProbMeasure μ Sᶜ)) ∂(condProbMeasure μ S)|
        ≤ ∫ t, |f t - ∫ s, f s ∂(condProbMeasure μ Sᶜ)| ∂(condProbMeasure μ S) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _, B ∂(condProbMeasure μ S) := by
          refine integral_mono_ae (hf_S.sub (integrable_const _)).abs (integrable_const B) ?_
          filter_upwards [hae_S] with t ht
          exact hdiff_L t ht
      _ = B := by rw [integral_const, probReal_univ, one_smul]
  have hsq_le : ((∫ t, f t ∂(condProbMeasure μ S)) - (∫ t, f t ∂(condProbMeasure μ Sᶜ))) ^ 2 ≤
      B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff_SL 2
  rwa [hB_sq] at hsq_le

-- ---- Exponential Tail on `θ ≥ π / 3` & Explicit Crossover vs Holley–Stroock ----

/-- **Specialization of the Unconditional `SU(2)` Large-Field Tail Bound to `θ₀ = π / 3`
    (`ε = 1 - cos(π / 3) = 1 / 2`):**
    For ALL `r ≥ 0` and ALL `R : SU2Mat`:
    `μ_{r, R}({u | 1 - halfReTr (u * R⁻¹) ≥ 1 / 2}) ≤ (8 * √2 * π) * exp (-r / 4)`. -/
theorem singleLinkWilsonMeasure_capPiDivThree_tail_le {r : ℝ} (hr : 0 ≤ r) (R : SU2Mat) :
    (singleLinkWilsonMeasure r R (singleLinkLargeFieldEvent R (1 / 2))).toReal ≤
      (8 * Real.sqrt 2 * Real.pi) * Real.exp (-r / 4) := by
  have h := singleLinkWilsonMeasure_largeField_tail_le hr
    (ε := (1 / 2 : ℝ)) (by norm_num) (by norm_num) R
  have hsqrt : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h2_ne]
    nlinarith
  have hcoeff : 4 * Real.pi / ((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) =
      8 * Real.sqrt 2 * Real.pi := by
    rw [hsqrt]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h2_ne]
    nlinarith
  have hexp : -(1 / 2 / 2 : ℝ) * r = -r / 4 := by ring
  rwa [hcoeff, hexp] at h

/-- Two-scale global Poincaré constant `C_global(r) = 2 / (r + 4) + A * exp (-c * r)`. -/
def twoScaleGlobalConst (A c r : ℝ) : ℝ :=
  2 / (r + 4) + A * Real.exp (-c * r)

/-- **Explicit `O(1 / r)` Upper Bound for ALL `r > 0`:**
    For any `A ≥ 0`, `c > 0`, and `r > 0`:
    `twoScaleGlobalConst A c r ≤ (2 + A / c) / r`. -/
theorem twoScale_globalConst_le_inv_r {A c r : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hr : 0 < r) :
    twoScaleGlobalConst A c r ≤ (2 + A / c) / r := by
  unfold twoScaleGlobalConst
  have h1 : 2 / (r + 4) ≤ 2 / r := by
    rw [div_le_div_iff₀ (by linarith) hr]
    linarith
  have hcr_pos : 0 < c * r := mul_pos hc hr
  have hexp_ge : c * r ≤ Real.exp (c * r) := by
    have := Real.add_one_le_exp (c * r)
    linarith
  have hexp_inv : Real.exp (-c * r) ≤ 1 / (c * r) := by
    rw [show -c * r = -(c * r) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ hcr_pos hexp_ge
  have h2 : A * Real.exp (-c * r) ≤ (A / c) / r := by
    calc A * Real.exp (-c * r)
        ≤ A * (1 / (c * r)) := mul_le_mul_of_nonneg_left hexp_inv hA
      _ = (A / c) / r := by field_simp [hc.ne', hr.ne']
  calc 2 / (r + 4) + A * Real.exp (-c * r)
      ≤ 2 / r + (A / c) / r := add_le_add h1 h2
    _ = (2 + A / c) / r := by ring

/-- **Asymptotic Decay to Zero (`C_global(r) → 0` as `r → ∞`):**
    For any `A ≥ 0` and `c > 0`, `twoScaleGlobalConst A c r → 0` as `r → ∞`. -/
theorem twoScale_globalConst_tendsto_zero {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    Tendsto (twoScaleGlobalConst A c) atTop (nhds 0) := by
  have hbound : ∀ᶠ r in atTop,
      0 ≤ twoScaleGlobalConst A c r ∧ twoScaleGlobalConst A c r ≤ (2 + A / c) / r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    refine ⟨by unfold twoScaleGlobalConst; positivity, twoScale_globalConst_le_inv_r hA hc hr⟩
  have htop : Tendsto (fun r : ℝ => (2 + A / c) / r) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := 2 + A / c)).mul tendsto_inv_atTop_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

/-- **Explicit Crossover Threshold Against Holley–Stroock `(4 / 3) * exp (2 * r)`:**
    For any `A ≥ 0` and `c > 0`, above the explicit threshold `r_star = (6 * A) / (5 * c)`
    (for every `r ≥ (6 * A) / (5 * c)`):
    `twoScaleGlobalConst A c r < (4 / 3) * Real.exp (2 * r)`. -/
theorem twoScale_globalConst_lt_holleyStroock {A c r : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hr : (6 * A) / (5 * c) ≤ r) :
    twoScaleGlobalConst A c r < (4 / 3 : ℝ) * Real.exp (2 * r) := by
  have hr_nn : 0 ≤ r := le_trans (by positivity) hr
  have h1 : 2 / (r + 4) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hcr_ge : (6 * A) / 5 ≤ c * r := by
    have := mul_le_mul_of_nonneg_left hr hc.le
    have hsimp : c * ((6 * A) / (5 * c)) = (6 * A) / 5 := by field_simp [hc.ne']
    linarith
  have hexp_ge : 1 + c * r ≤ Real.exp (c * r) := by
    linarith [Real.add_one_le_exp (c * r)]
  have h2 : A * Real.exp (-c * r) < 5 / 6 := by
    have hpos : 0 < 1 + c * r := by nlinarith
    have hinv : Real.exp (-c * r) ≤ (1 + c * r)⁻¹ := by
      rw [show -c * r = -(c * r) by ring, Real.exp_neg]
      exact inv_anti₀ hpos hexp_ge
    have hmul : A * Real.exp (-c * r) ≤ A / (1 + c * r) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv hA
    have hstrict : A / (1 + c * r) < 5 / 6 := by
      rw [div_lt_div_iff₀ hpos (by norm_num)]
      linarith
    exact lt_of_le_of_lt hmul hstrict
  have hhs_ge : (4 / 3 : ℝ) ≤ (4 / 3 : ℝ) * Real.exp (2 * r) := by
    have : (1 : ℝ) ≤ Real.exp (2 * r) := by linarith [Real.add_one_le_exp (2 * r)]
    linarith
  unfold twoScaleGlobalConst
  linarith

end TwoScaleMergerAndMuckenhouptBridge

-- ============================================================================
-- Section 3: Regular 6-Staple `O(1 / (c₀ β))` Specialization & Volume-Independent
--            Product Tensorization on `spatialTorus3D L`
-- ============================================================================

section SixStapleInvBetaAndTensorization

/-- Regular 6-staple event: the 6-staple Euclidean resultant norm is bounded below by `c₀`. -/
def isRegularSixStaple (c₀ : ℝ) (S : Fin 6 → SU2Mat) : Prop :=
  c₀ ≤ sixStapleNorm S

/-- **Regular 6-Staple Small-Field Cap `O(1 / (c₀ β))` Brascamp–Lieb Poincaré Inequality:**
    For EVERY `β > 0`, `c₀ > 0`, EVERY regular 6-staple configuration `S` with
    `c₀ ≤ sixStapleNorm S`, EVERY `[a, b] ⊂ (0, π / 3]`, and EVERY `C¹` observable `g`:
    `Var_{μ_{r,[a,b]}}(g) ≤ (2 / (c₀ * β + 4)) * E[(g')²]`
    with `r = β * sixStapleNorm S ∈ [c₀ β, 6 β]` and `2 / (c₀ * β + 4) < 2 / (c₀ * β)`
    (ZERO lattice volume `L` dependence!). -/
theorem sixStaple_regular_smallField_poincare_invBeta
    {β c₀ a b : ℝ} (hβ : 0 < β) (hc₀ : 0 < c₀)
    {S : Fin 6 → SU2Mat} (hreg : isRegularSixStaple c₀ S)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ Real.pi / 3)
    {g g' : ℝ → ℝ}
    (hg' : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc a b)) :
    let r := β * sixStapleNorm S
    letI : IsProbabilityMeasure (tiltedIccMeasure a b (wilsonRadialPot r)) :=
      isProbabilityMeasure_tiltedIccMeasure hab
        (fun t ht => (hasDerivAt_wilsonRadialPot r
          (lt_of_lt_of_le ha ht.1)
          (lt_of_le_of_lt (ht.2.trans hb) (by linarith [Real.pi_pos]))).continuousAt.continuousWithinAt)
    probVariance (tiltedIccMeasure a b (wilsonRadialPot r)) g ≤
      (2 / (c₀ * β + 4)) *
        ∫ t, (g' t) ^ 2 ∂(tiltedIccMeasure a b (wilsonRadialPot r)) := by
  intro r
  have hr_ge : c₀ * β ≤ r := by
    dsimp only [r]
    unfold isRegularSixStaple at hreg
    nlinarith
  have hr_nn : 0 ≤ r := le_trans (by positivity) hr_ge
  have h1 := wilsonRadial_capPiDivThree_brascampLieb_poincare_Icc hr_nn ha hab hb hg' hg'_cont
  have hconst : 2 / (r + 4) ≤ 2 / (c₀ * β + 4) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have hE_nn : 0 ≤ ∫ t, (g' t) ^ 2 ∂(tiltedIccMeasure a b (wilsonRadialPot r)) :=
    integral_nonneg fun _ => sq_nonneg _
  exact h1.trans (mul_le_mul_of_nonneg_right hconst hE_nn)

/-- **Regular 6-Staple Exponential Large-Field Tail Decay (`≤ 8 √2 π exp(-(c₀ β) / 4)`):**
    For EVERY `β ≥ 0`, `c₀ ≥ 0`, and regular 6-staple configuration `S` with `c₀ ≤ sixStapleNorm S`:
    the full-manifold 6-staple conditional law `sixStapleCondMeasure β S` satisfies
    `μ_{β, S}(largeField (1 / 2)) ≤ (8 * √2 * π) * exp (-(c₀ * β) / 4)`. -/
theorem sixStaple_regular_largeField_tail_expDecay
    {β c₀ : ℝ} (hβ : 0 ≤ β) {S : Fin 6 → SU2Mat} (hreg : isRegularSixStaple c₀ S) :
    (sixStapleCondMeasure β S (singleLinkLargeFieldEvent (sixStapleDir S) (1 / 2))).toReal ≤
      (8 * Real.sqrt 2 * Real.pi) * Real.exp (-(c₀ * β) / 4) := by
  rw [sixStapleCondMeasure_eq_singleLinkWilsonMeasure hβ S]
  have hr_nn : 0 ≤ β * sixStapleNorm S := mul_nonneg hβ (sixStapleNorm_nonneg S)
  have h1 := singleLinkWilsonMeasure_capPiDivThree_tail_le hr_nn (sixStapleDir S)
  have hr_ge : c₀ * β ≤ β * sixStapleNorm S := by
    unfold isRegularSixStaple at hreg
    nlinarith
  have hexp : Real.exp (-(β * sixStapleNorm S) / 4) ≤ Real.exp (-(c₀ * β) / 4) :=
    Real.exp_le_exp.mpr (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- Helper: single-coordinate Fubini collapse on a finite product probability space `Measure.pi μ`. -/
private lemma integral_update_eq_integral_local {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (e : ι) {g : (ι → Ω) → ℝ} (hg : Integrable g (Measure.pi μ)) :
    Integrable (fun U => ∫ u, g (Function.update U e u) ∂(μ e)) (Measure.pi μ) ∧
    ∫ U, (∫ u, g (Function.update U e u) ∂(μ e)) ∂(Measure.pi μ) = ∫ U, g U ∂(Measure.pi μ) := by
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨e⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
  let eFin : ι ≃ Fin (m + 1) := (Fintype.equivFin ι).trans (finCongr hm)
  let μM : Fin (m + 1) → Measure Ω := fun k => μ (eFin.symm k)
  let eM : (ι → Ω) ≃ᵐ (Fin (m + 1) → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => Ω) eFin
  have hμ_eqM : (fun j => μM (eFin j)) = μ := funext fun j => by simp [μM]
  have hmpM : MeasurePreserving eM (Measure.pi μ) (Measure.pi μM) := by
    simpa [hμ_eqM] using MeasureTheory.measurePreserving_piCongrLeft μM eFin
  let k₀ : Fin (m + 1) := eFin e
  let eSplit : (Fin (m + 1) → Ω) ≃ᵐ Ω × (Fin m → Ω) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Ω) k₀
  let μTail : Measure (Fin m → Ω) := Measure.pi (fun j : Fin m => μM (k₀.succAbove j))
  have hmpSplit : MeasurePreserving eSplit (Measure.pi μM) ((μM k₀).prod μTail) :=
    MeasureTheory.measurePreserving_piFinSuccAbove μM k₀
  have hμk₀ : μM k₀ = μ e := by simp [μM, k₀]
  let gProd : Ω × (Fin m → Ω) → ℝ := fun p => g (eM.symm (eSplit.symm p))
  have hgProd_int : Integrable gProd ((μM k₀).prod μTail) := by
    have h1 := (hmpM.symm eM).integrable_comp_of_integrable hg
    exact (hmpSplit.symm eSplit).integrable_comp_of_integrable h1
  have hpt : ∀ (U : ι → Ω) (u : Ω),
      eM.symm (eSplit.symm (u, (eSplit (eM U)).2)) = Function.update U e u := by
    intro U u
    funext j
    by_cases hje : j = e
    · subst hje
      simp [eM, eSplit, k₀, MeasurableEquiv.piCongrLeft]
    · have hne : eFin j ≠ k₀ := eFin.injective.ne hje
      obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hne
      have h1 : (eSplit.symm (u, (eSplit (eM U)).2)) (eFin j) = (eM U) (eFin j) := by
        rw [← hj']
        simp [eSplit]
        rfl
      have h2 : (eM.symm (eSplit.symm (u, (eSplit (eM U)).2))) j =
          (eSplit.symm (u, (eSplit (eM U)).2)) (eFin j) := by
        simp [eM, MeasurableEquiv.piCongrLeft]
      have h3 : (eM U) (eFin j) = U j := by
        simp [eM, MeasurableEquiv.piCongrLeft]
      rw [h2, h1, h3, Function.update_of_ne hje]
  have h1 : Integrable (fun y : Fin m → Ω => ∫ u, gProd (u, y) ∂(μM k₀)) μTail :=
    hgProd_int.integral_prod_right
  have h2 : Integrable (fun p : Ω × (Fin m → Ω) =>
      ∫ u, gProd (u, p.2) ∂(μM k₀)) ((μM k₀).prod μTail) :=
    h1.comp_snd (μM k₀)
  have hinner_int : Integrable (fun U => ∫ u, g (Function.update U e u) ∂(μ e)) (Measure.pi μ) := by
    have h3 := (hmpSplit.comp hmpM).integrable_comp_of_integrable h2
    rw [hμk₀] at h3
    refine h3.congr (Eventually.of_forall fun U => ?_)
    dsimp only [Function.comp_apply, gProd]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [hpt U u]
  have hfubini : ∫ U, (∫ u, g (Function.update U e u) ∂(μ e)) ∂(Measure.pi μ) =
      ∫ U, g U ∂(Measure.pi μ) := by
    have hL : ∫ U, (∫ u, g (Function.update U e u) ∂(μ e)) ∂(Measure.pi μ) =
        ∫ p : Ω × (Fin m → Ω), (∫ u, gProd (u, p.2) ∂(μM k₀)) ∂((μM k₀).prod μTail) := by
      rw [← (hmpSplit.comp hmpM).integral_comp (eM.trans eSplit).measurableEmbedding]
      rw [hμk₀]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only [MeasurableEquiv.trans_apply, gProd]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only [Function.comp_apply]
      rw [hpt U u]
    have hR : ∫ U, g U ∂(Measure.pi μ) = ∫ p, gProd p ∂((μM k₀).prod μTail) := by
      rw [← (hmpSplit.comp hmpM).integral_comp (eM.trans eSplit).measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      simp [gProd]
    rw [hL, hR, integral_prod _ h2]
    dsimp only
    rw [integral_const, probReal_univ, one_smul, integral_prod_symm _ hgProd_int]
  exact ⟨hinner_int, hfubini⟩

/-- Helper: integrability of `U ↦ centeredVar (μ e) (fun u => f (Function.update U e u))`
    on `Measure.pi μ` for any finite product of probability spaces. -/
private lemma integrable_singleCoord_centeredVar_local {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (e : ι) {f : (ι → Ω) → ℝ}
    (hf : Integrable f (Measure.pi μ))
    (hf2 : Integrable (fun U => (f U) ^ 2) (Measure.pi μ)) :
    Integrable (fun U => centeredVar (μ e) (fun u => f (Function.update U e u))) (Measure.pi μ) := by
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨e⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
  let eFin : ι ≃ Fin (m + 1) := (Fintype.equivFin ι).trans (finCongr hm)
  let μM : Fin (m + 1) → Measure Ω := fun k => μ (eFin.symm k)
  let eM : (ι → Ω) ≃ᵐ (Fin (m + 1) → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => Ω) eFin
  have hμ_eqM : (fun j => μM (eFin j)) = μ := funext fun j => by simp [μM]
  have hmpM : MeasurePreserving eM (Measure.pi μ) (Measure.pi μM) := by
    simpa [hμ_eqM] using MeasureTheory.measurePreserving_piCongrLeft μM eFin
  let k₀ : Fin (m + 1) := eFin e
  let eSplit : (Fin (m + 1) → Ω) ≃ᵐ Ω × (Fin m → Ω) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Ω) k₀
  let μTail : Measure (Fin m → Ω) := Measure.pi (fun j : Fin m => μM (k₀.succAbove j))
  have hmpSplit : MeasurePreserving eSplit (Measure.pi μM) ((μM k₀).prod μTail) :=
    MeasureTheory.measurePreserving_piFinSuccAbove μM k₀
  have hμk₀ : μM k₀ = μ e := by simp [μM, k₀]
  let fProd : Ω × (Fin m → Ω) → ℝ := fun p => f (eM.symm (eSplit.symm p))
  have hfProd : Integrable fProd ((μM k₀).prod μTail) :=
    (hmpSplit.symm eSplit).integrable_comp_of_integrable
      ((hmpM.symm eM).integrable_comp_of_integrable hf)
  have hfProd2 : Integrable (fun p => (fProd p) ^ 2) ((μM k₀).prod μTail) :=
    (hmpSplit.symm eSplit).integrable_comp_of_integrable
      ((hmpM.symm eM).integrable_comp_of_integrable hf2)
  have hms := Measure.measurePreserving_swap (μ := μTail) (ν := μM k₀)
  have hfS : Integrable (fun p : (Fin m → Ω) × Ω => fProd (p.2, p.1)) (μTail.prod (μM k₀)) :=
    hms.integrable_comp_of_integrable hfProd
  have hfS2 : Integrable (fun p : (Fin m → Ω) × Ω => (fProd (p.2, p.1)) ^ 2)
      (μTail.prod (μM k₀)) :=
    hms.integrable_comp_of_integrable hfProd2
  have hg2 : Integrable (fun y => (∫ u, fProd (u, y) ∂(μM k₀)) ^ 2) μTail :=
    integrable_sq_integral_prod_left μTail (μM k₀) hfS hfS2
  have hsq : Integrable (fun y => ∫ u, (fProd (u, y)) ^ 2 ∂(μM k₀)) μTail :=
    hfS2.integral_prod_left
  have hvar_tail : Integrable (fun y => centeredVar (μM k₀) (fun u => fProd (u, y))) μTail := by
    refine (hsq.sub hg2).congr ?_
    filter_upwards [hfS.prod_right_ae, hfS2.prod_right_ae] with y hfy hfy2
    symm
    rw [centeredVar_eq_probVariance]
    exact probVariance_eq_integral_sq_sub_sq_integral (μM k₀) hfy hfy2
  have hprod_int : Integrable (fun p : Ω × (Fin m → Ω) =>
      centeredVar (μM k₀) (fun u => fProd (u, p.2))) ((μM k₀).prod μTail) :=
    hvar_tail.comp_snd (μM k₀)
  have hpull := (hmpSplit.comp hmpM).integrable_comp_of_integrable hprod_int
  rw [hμk₀] at hpull
  refine hpull.congr (Eventually.of_forall fun U => ?_)
  dsimp only [Function.comp_apply]
  congr 1
  funext u
  dsimp only [fProd]
  congr 1
  funext j
  by_cases hje : j = e
  · subst hje
    simp [eM, eSplit, k₀, MeasurableEquiv.piCongrLeft]
  · have hne : eFin j ≠ k₀ := eFin.injective.ne hje
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hne
    have h1 : (eSplit.symm (u, (eSplit (eM U)).2)) (eFin j) = (eM U) (eFin j) := by
      rw [← hj']
      simp [eSplit]
      rfl
    have h2 : (eM.symm (eSplit.symm (u, (eSplit (eM U)).2))) j =
        (eSplit.symm (u, (eSplit (eM U)).2)) (eFin j) := by
      simp [eM, MeasurableEquiv.piCongrLeft]
    have h3 : (eM U) (eFin j) = U j := by
      simp [eM, MeasurableEquiv.piCongrLeft]
    rw [h2, h1, h3, Function.update_of_ne hje]

/-- **Headline Theorem 3 — Unconditional Volume-Independent `O(1 / (c₀ β))` Product Poincaré
    Inequality for Regular 6-Staple Radial Small-Field Wilson Measures on `spatialTorus3D L`:**
    For EVERY `L ≥ 1`, EVERY `β > 0`, `c₀ > 0`, EVERY family of regular 6-staple configurations
    `S : (spatialTorus3D L).Edge → (Fin 6 → SU2Mat)` (`c₀ ≤ sixStapleNorm (S e)`), EVERY
    `[a, b] ⊂ (0, π / 3]`, and EVERY `ContDiff ℝ 1` observable `F : ((spatialTorus3D L).Edge → ℝ) → ℝ`:
    `Var_{∏ μ_e}(F) ≤ (2 / (c₀ * β + 4)) * E_{∏ μ_e}[∑ e, (∂_e F)²]`,
    with ZERO spatial volume `L` blowup and explicit `O(1 / (c₀ β))` decay as `β → ∞`. -/
theorem spatialTorus3D_product_radialSmallField_poincare_invBeta (L : ℕ) [NeZero L]
    {β c₀ a b : ℝ} (hβ : 0 < β) (hc₀ : 0 < c₀)
    (S : (spatialTorus3D L).Edge → (Fin 6 → SU2Mat))
    (hreg : ∀ e, isRegularSixStaple c₀ (S e))
    (ha : 0 < a) (hab : a < b) (hb : b ≤ Real.pi / 3)
    {F : ((spatialTorus3D L).Edge → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) :
    let μ : (spatialTorus3D L).Edge → Measure ℝ :=
      fun e => tiltedIccMeasure a b (wilsonRadialPot (β * sixStapleNorm (S e)))
    centeredVar (Measure.pi μ) F ≤
      (2 / (c₀ * β + 4)) *
        ∫ θ, (∑ e : (spatialTorus3D L).Edge, (fderiv ℝ F θ (Pi.single e 1)) ^ 2) ∂(Measure.pi μ) := by
  intro μ
  have hV_cont : ∀ e, ContinuousOn (wilsonRadialPot (β * sixStapleNorm (S e))) (Set.Icc a b) :=
    fun e t ht => (hasDerivAt_wilsonRadialPot (β * sixStapleNorm (S e))
      (lt_of_lt_of_le ha ht.1)
      (lt_of_le_of_lt (ht.2.trans hb) (by linarith [Real.pi_pos]))).continuousAt.continuousWithinAt
  haveI : ∀ e, IsProbabilityMeasure (μ e) := fun e =>
    isProbabilityMeasure_tiltedIccMeasure hab (hV_cont e)
  -- Support of `Measure.pi μ` lies in the compact box `[a, b]^Edge`
  let box : Set ((spatialTorus3D L).Edge → ℝ) := Set.univ.pi (fun _ => Set.Icc a b)
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hbox_ae : ∀ᵐ θ ∂(Measure.pi μ), θ ∈ box := by
    have hcoord : ∀ e : (spatialTorus3D L).Edge,
        ∀ᵐ θ ∂(Measure.pi μ), θ e ∈ Set.Icc a b := by
      intro e
      have hev := tiltedIccMeasure_ae_mem_Icc a b (wilsonRadialPot (β * sixStapleNorm (S e)))
      have hmp := MeasureTheory.measurePreserving_eval μ e
      exact hmp.quasiMeasurePreserving.ae hev
    rw [← ae_all_iff] at hcoord
    filter_upwards [hcoord] with θ hθ
    intro e _
    exact hθ e
  have hint_of_cont : ∀ {g : ((spatialTorus3D L).Edge → ℝ) → ℝ}, Continuous g →
      Integrable g (Measure.pi μ) := by
    intro g hg
    obtain ⟨C, hC⟩ := hbox_compact.exists_bound_of_continuousOn hg.continuousOn
    refine Integrable.of_bound hg.aestronglyMeasurable C ?_
    filter_upwards [hbox_ae] with θ hθ
    exact hC θ hθ
  have hF_int : Integrable F (Measure.pi μ) := hint_of_cont hF.continuous
  have hF2_int : Integrable (fun θ => (F θ) ^ 2) (Measure.pi μ) :=
    hint_of_cont (hF.continuous.pow 2)
  have hES := efronStein_product_tensorization μ hF_int hF2_int
  have hpartial_cont : ∀ e : (spatialTorus3D L).Edge,
      Continuous (fun θ : (spatialTorus3D L).Edge → ℝ => (fderiv ℝ F θ (Pi.single e 1)) ^ 2) := by
    intro e
    have hfd : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
    exact ((hfd.clm_apply continuous_const).pow 2)
  have hslice : ∀ (e : (spatialTorus3D L).Edge) (θ : (spatialTorus3D L).Edge → ℝ),
      centeredVar (μ e) (fun u => F (Function.update θ e u)) ≤
        (2 / (c₀ * β + 4)) *
          ∫ u, (fderiv ℝ F (Function.update θ e u) (Pi.single e 1)) ^ 2 ∂(μ e) := by
    intro e θ
    let g : ℝ → ℝ := fun u => F (Function.update θ e u)
    let g' : ℝ → ℝ := fun u => fderiv ℝ F (Function.update θ e u) (Pi.single e 1)
    have hupd_deriv : ∀ u : ℝ, HasDerivAt (fun s : ℝ => Function.update θ e s) (Pi.single e 1) u := by
      intro u
      rw [hasDerivAt_pi]
      intro j
      by_cases hje : j = e
      · subst hje
        simpa [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' u
      · simpa [Function.update_of_ne hje, Pi.single_eq_of_ne hje] using hasDerivAt_const u (θ j)
    have hg' : ∀ u ∈ Set.Icc a b, HasDerivAt g (g' u) u := by
      intro u _
      have hF_diff : HasFDerivAt F (fderiv ℝ F (Function.update θ e u)) (Function.update θ e u) :=
        (hF.differentiable (by norm_num) _).hasFDerivAt
      exact hF_diff.comp_hasDerivAt u (hupd_deriv u)
    have hg'_cont : ContinuousOn g' (Set.Icc a b) := by
      have hfd : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
      have hupd_cont : Continuous (fun u : ℝ => Function.update θ e u) := by
        rw [continuous_pi_iff]
        intro j
        by_cases hje : j = e
        · subst hje
          simp only [Function.update_self]
          exact continuous_id
        · simp only [Function.update_of_ne hje]
          exact continuous_const
      exact ((hfd.comp hupd_cont).clm_apply continuous_const).continuousOn
    rw [centeredVar_eq_probVariance]
    exact sixStaple_regular_smallField_poincare_invBeta hβ hc₀ (hreg e) ha hab hb hg' hg'_cont
  have hcoord_le : ∀ e : (spatialTorus3D L).Edge,
      ∫ θ, centeredVar (μ e) (fun u => F (Function.update θ e u)) ∂(Measure.pi μ) ≤
        (2 / (c₀ * β + 4)) *
          ∫ θ, (fderiv ℝ F θ (Pi.single e 1)) ^ 2 ∂(Measure.pi μ) := by
    intro e
    have hint_ge : Integrable (fun θ => (fderiv ℝ F θ (Pi.single e 1)) ^ 2) (Measure.pi μ) :=
      hint_of_cont (hpartial_cont e)
    have hvar_int := integrable_singleCoord_centeredVar_local μ e hF_int hF2_int
    obtain ⟨hinner_int, hfubini⟩ := integral_update_eq_integral_local μ e hint_ge
    calc ∫ θ, centeredVar (μ e) (fun u => F (Function.update θ e u)) ∂(Measure.pi μ)
        ≤ ∫ θ, (2 / (c₀ * β + 4)) *
            (∫ u, (fderiv ℝ F (Function.update θ e u) (Pi.single e 1)) ^ 2 ∂(μ e))
            ∂(Measure.pi μ) :=
          integral_mono hvar_int (hinner_int.const_mul _) (fun θ => hslice e θ)
      _ = (2 / (c₀ * β + 4)) *
            ∫ θ, (∫ u, (fderiv ℝ F (Function.update θ e u) (Pi.single e 1)) ^ 2 ∂(μ e))
            ∂(Measure.pi μ) := integral_const_mul _ _
      _ = (2 / (c₀ * β + 4)) *
            ∫ θ, (fderiv ℝ F θ (Pi.single e 1)) ^ 2 ∂(Measure.pi μ) := by rw [hfubini]
  calc centeredVar (Measure.pi μ) F
      ≤ ∑ e : (spatialTorus3D L).Edge,
          ∫ θ, centeredVar (μ e) (fun u => F (Function.update θ e u)) ∂(Measure.pi μ) := hES
    _ ≤ ∑ e : (spatialTorus3D L).Edge,
          (2 / (c₀ * β + 4)) * ∫ θ, (fderiv ℝ F θ (Pi.single e 1)) ^ 2 ∂(Measure.pi μ) :=
        Finset.sum_le_sum fun e _ => hcoord_le e
    _ = (2 / (c₀ * β + 4)) *
          ∑ e : (spatialTorus3D L).Edge,
            ∫ θ, (fderiv ℝ F θ (Pi.single e 1)) ^ 2 ∂(Measure.pi μ) := by
        rw [← Finset.mul_sum]
    _ = (2 / (c₀ * β + 4)) *
          ∫ θ, (∑ e : (spatialTorus3D L).Edge, (fderiv ℝ F θ (Pi.single e 1)) ^ 2)
            ∂(Measure.pi μ) := by
        rw [integral_finsetSum _ fun e _ => hint_of_cont (hpartial_cont e)]

/-- **Headline Theorem 4 — Volume-Independent `O(1 / (c₀ β))` Product Tensorization on
    `SU2Mat^{(spatialTorus3D L).Edge}` via `spatialTorus3D_efronStein_product_tensorization`:**
    Given ANY family of single-link probability measures `μ : (spatialTorus3D L).Edge → Measure SU2Mat`
    whose single-link Casimir Poincaré constants are uniformly bounded by `twoScaleGlobalConst A c (c₀ * β)`
    (e.g., regular 6-staple conditional laws once upgraded to full-manifold `O(1 / r)`), the product
    measure `Measure.pi μ` satisfies the volume-independent `O(1 / (c₀ β))` Poincaré inequality:
    `Var_{∏ μ_e}(F) ≤ ((2 + A / c) / (c₀ * β)) * E_{∏ μ_e}[su2ProductCasimirGradSq F]`
    with ZERO `3 L³` volume blowup! -/
theorem spatialTorus3D_product_invBeta_poincare_casimir (L : ℕ) [NeZero L]
    (μ : (spatialTorus3D L).Edge → Measure SU2Mat)
    [∀ e, IsProbabilityMeasure (μ e)]
    {A c c₀ β : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hc₀ : 0 < c₀) (hβ : 0 < β)
    (hSingle : ∀ (e : (spatialTorus3D L).Edge) {f : (Fin 4 → ℝ) → ℝ}, ContDiff ℝ 2 f →
      centeredVar (μ e) (fun u => f (su2ToS3 u).1) ≤
        twoScaleGlobalConst A c (c₀ * β) *
          ∫ u, su2CasimirGradSq f (su2ToS3 u).1 ∂(μ e))
    {F : ((spatialTorus3D L).Edge → (Fin 4 → ℝ)) → ℝ} (hF : ContDiff ℝ 2 F) :
    centeredVar (Measure.pi μ) (fun U => F (su2ToS3Vec U)) ≤
      ((2 + A / c) / (c₀ * β)) *
        ∫ U, su2ProductCasimirGradSq F U ∂(Measure.pi μ) := by
  have hcont_F : Continuous (fun U : (spatialTorus3D L).Edge → SU2Mat => F (su2ToS3Vec U)) :=
    hF.continuous.comp continuous_su2ToS3Vec
  have hF_int : Integrable (fun U => F (su2ToS3Vec U)) (Measure.pi μ) :=
    hcont_F.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF2_int : Integrable (fun U => (F (su2ToS3Vec U)) ^ 2) (Measure.pi μ) :=
    (hcont_F.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hES := spatialTorus3D_efronStein_product_tensorization L μ hF_int hF2_int
  have hC_le : twoScaleGlobalConst A c (c₀ * β) ≤ (2 + A / c) / (c₀ * β) :=
    twoScale_globalConst_le_inv_r hA hc (mul_pos hc₀ hβ)
  have hslice : ∀ (e : (spatialTorus3D L).Edge) (U : (spatialTorus3D L).Edge → SU2Mat),
      centeredVar (μ e) (fun u => F (su2ToS3Vec (Function.update U e u))) ≤
        ((2 + A / c) / (c₀ * β)) *
          ∫ u, su2CasimirGradSq (fun v => F (Function.update (su2ToS3Vec U) e v))
            (su2ToS3 u).1 ∂(μ e) := by
    intro e U
    let f_e : (Fin 4 → ℝ) → ℝ := fun v => F (Function.update (su2ToS3Vec U) e v)
    have hf_e : ContDiff ℝ 2 f_e := by
      have hupd : ContDiff ℝ 2 (fun v : Fin 4 → ℝ => Function.update (su2ToS3Vec U) e v) := by
        rw [contDiff_pi]
        intro j
        by_cases hje : j = e
        · subst hje; simp only [Function.update_self]; exact contDiff_id
        · simpa [Function.update_of_ne hje] using contDiff_const
      exact hF.comp hupd
    have hfun : (fun u : SU2Mat => F (su2ToS3Vec (Function.update U e u))) =
        fun u => f_e (su2ToS3 u).1 := by
      funext u
      dsimp only [f_e]
      congr 1
      funext j
      by_cases hje : j = e
      · subst hje; simp [su2ToS3Vec]
      · simp [su2ToS3Vec, Function.update_of_ne hje]
    rw [hfun]
    have hpoinc := hSingle e hf_e
    have hG_nn : 0 ≤ ∫ u, su2CasimirGradSq f_e (su2ToS3 u).1 ∂(μ e) :=
      integral_nonneg fun u => su2CasimirGradSq_nonneg f_e (su2ToS3 u).1
    exact hpoinc.trans (mul_le_mul_of_nonneg_right hC_le hG_nn)
  have hcoord_le : ∀ e : (spatialTorus3D L).Edge,
      ∫ U, centeredVar (μ e) (fun u => F (su2ToS3Vec (Function.update U e u))) ∂(Measure.pi μ) ≤
        ((2 + A / c) / (c₀ * β)) *
          ∫ U, su2CasimirGradSq (fun v => F (Function.update (su2ToS3Vec U) e v))
            (su2ToS3 (U e)).1 ∂(Measure.pi μ) := by
    intro e
    let g_e : ((spatialTorus3D L).Edge → SU2Mat) → ℝ := fun U =>
      su2CasimirGradSq (fun v => F (Function.update (su2ToS3Vec U) e v)) (su2ToS3 (U e)).1
    have hint_ge : Integrable g_e (Measure.pi μ) :=
      (continuous_const.mul (continuous_su2GradSq_coord hF e)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hvar_int := integrable_singleCoord_centeredVar_local μ e hF_int hF2_int
    obtain ⟨hinner_int, hfubini⟩ := integral_update_eq_integral_local μ e hint_ge
    have hg_upd : ∀ (U : (spatialTorus3D L).Edge → SU2Mat) (u : SU2Mat),
        g_e (Function.update U e u) =
          su2CasimirGradSq (fun v => F (Function.update (su2ToS3Vec U) e v)) (su2ToS3 u).1 := by
      intro U u
      dsimp only [g_e]
      have h1 : (su2ToS3 (Function.update U e u e)).1 = (su2ToS3 u).1 := by simp
      have h2 : (fun v => F (Function.update (su2ToS3Vec (Function.update U e u)) e v)) =
          fun v => F (Function.update (su2ToS3Vec U) e v) := by
        funext v
        congr 1
        funext j
        by_cases hje : j = e
        · subst hje; simp
        · simp [su2ToS3Vec, Function.update_of_ne hje]
      rw [h1, h2]
    calc ∫ U, centeredVar (μ e) (fun u => F (su2ToS3Vec (Function.update U e u))) ∂(Measure.pi μ)
        ≤ ∫ U, ((2 + A / c) / (c₀ * β)) *
            (∫ u, g_e (Function.update U e u) ∂(μ e)) ∂(Measure.pi μ) := by
          refine integral_mono hvar_int (hinner_int.const_mul _) fun U => ?_
          simpa [hg_upd] using hslice e U
      _ = ((2 + A / c) / (c₀ * β)) *
            ∫ U, (∫ u, g_e (Function.update U e u) ∂(μ e)) ∂(Measure.pi μ) :=
          integral_const_mul _ _
      _ = ((2 + A / c) / (c₀ * β)) * ∫ U, g_e U ∂(Measure.pi μ) := by rw [hfubini]
  have hsum_int : ∀ e : (spatialTorus3D L).Edge,
      Integrable (fun U =>
        su2CasimirGradSq (fun v => F (Function.update (su2ToS3Vec U) e v)) (su2ToS3 (U e)).1)
        (Measure.pi μ) := fun e =>
    (continuous_const.mul (continuous_su2GradSq_coord hF e)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc centeredVar (Measure.pi μ) (fun U => F (su2ToS3Vec U))
      ≤ ∑ e : (spatialTorus3D L).Edge,
          ∫ U, centeredVar (μ e) (fun u => F (su2ToS3Vec (Function.update U e u)))
            ∂(Measure.pi μ) := hES
    _ ≤ ∑ e : (spatialTorus3D L).Edge,
          ((2 + A / c) / (c₀ * β)) *
            ∫ U, su2CasimirGradSq (fun v => F (Function.update (su2ToS3Vec U) e v))
              (su2ToS3 (U e)).1 ∂(Measure.pi μ) :=
        Finset.sum_le_sum fun e _ => hcoord_le e
    _ = ((2 + A / c) / (c₀ * β)) *
          ∑ e : (spatialTorus3D L).Edge,
            ∫ U, su2CasimirGradSq (fun v => F (Function.update (su2ToS3Vec U) e v))
              (su2ToS3 (U e)).1 ∂(Measure.pi μ) := by
        rw [← Finset.mul_sum]
    _ = ((2 + A / c) / (c₀ * β)) *
          ∫ U, su2ProductCasimirGradSq F U ∂(Measure.pi μ) := by
        unfold su2ProductCasimirGradSq
        rw [integral_finsetSum _ fun e _ => hsum_int e]

end SixStapleInvBetaAndTensorization

end

end MathIR.YM.SU2GlobalInvBetaSingleLinkPoincare
