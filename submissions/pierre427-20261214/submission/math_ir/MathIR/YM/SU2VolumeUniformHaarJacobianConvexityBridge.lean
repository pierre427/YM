/-
  MathIR/YM/SU2VolumeUniformHaarJacobianConvexityBridge.lean
  ----------------------------------------------------------
  Exact Strict Convexity and Uniform Positive Curvature (`≥ 2 / 3`) of the `S³`
  Haar-Jacobian Potential `φ(r) = -2 log(sin r / r)` on `(0, π)`, 3D Euclidean &
  Multi-Link Volume-Uniform Effective-Potential Hessian Lower Bound `(β + 2 / 3) I`
  (and `((5 / 4) β + 2 / 3) I`), and Elimination of the `(r₀ / sin r₀)^(6 L³)`
  Holley–Stroock Volume Blowup (2026-12-03, Lean 4.32.0):

  In `SU2CoupledChartBrascampLiebPoincareBridge.lean`, treating the `S³` Haar Jacobian
  `J(r) = (sin r / r)² = exp(-φ(r))` as a Holley–Stroock perturbation incurred an
  exponentially volume-growing factor `(r₀ / sin r₀)^(2 * |E|) = (r₀ / sin r₀)^(6 L³)`.
  This module absorbs `φ(r) = -2 log(sin r / r)` directly into the effective potential
  and proves that the Haar-Jacobian potential is *strictly convex* with a uniform
  positive curvature floor `≥ 2 / 3` everywhere on `B(0, π) ⊂ ℝ³ ≅ su(2)`, strictly
  improving the Hessian floor from `β` to `β + 2 / 3` (and from `(5 / 4) β` to
  `(5 / 4) β + 2 / 3`) with ZERO `L`-dependence.

  What IS formally proved (all kernel-checked, zero `sorry`, standard axioms only):

  1. **Section 1 — Exact Strict Convexity & Positive Curvature of `φ(r) = -2 log(sin r / r)`
     on `(0, π)`:**
     - `haarJacPot`, `haarJacPot0`, `haarJacPotDeriv`, `haarJacPotSecondDeriv`, and the
       exact identity `exp(-haarJacPot0 r) = s3HaarJac r` for all `r ∈ [0, π)`.
     - `hasDerivAt_haarJacPot`: `φ'(r) = 2 * (1 / r - cos r / sin r)` on `(0, π)`.
     - `haarJacPot_deriv_pos`: `0 < φ'(r)` on `(0, π)` (from `sin r > r cos r`).
     - `hasDerivAt_haarJacPot_deriv`: `φ''(r) = 2 * (1 / sin² r - 1 / r²)` on `(0, π)`.
     - `haarJacPot_secondDeriv_pos`: `0 < φ''(r)` on `(0, π)` (from `0 < sin r < r`).
     - `haarJacPot_deriv_div_r_gt_two_thirds` & `haarJacPot_deriv_div_r_ge_two_thirds`:
       `2 / 3 < φ'(r) / r` for every `r ∈ (0, π)` (via `u(r) = (3 - r²) sin r - 3 r cos r`,
       `u(0) = 0`, `u'(r) = r (sin r - r cos r) > 0`).
     - `haarJacPot_secondDeriv_gt_deriv_div_r`: `φ'(r) / r < φ''(r)` for every `r ∈ (0, π)`
       (via `v(r) = r² + r sin r cos r - 2 sin² r`, `v(0) = v'(0) = 0`,
       `v''(r) = 4 sin r (sin r - r cos r) > 0`).
     - `haarJacPot_secondDeriv_ge_two_thirds`: `2 / 3 ≤ φ''(r)` for every `r ∈ (0, π)`.

  2. **Section 2 — Exact 3D Euclidean & Multi-Link Volume-Uniform Effective-Potential
     Hessian Lower Bound (`(β + 2 / 3) I` and `((5 / 4) β + 2 / 3) I`):**
     - `haarJacHessian3D X v`: exact 3D Euclidean Hessian quadratic form
       `φ''(r) ⟨X/r, v⟩² + (φ'(r)/r) (‖v‖² - ⟨X/r, v⟩²)` for `X ≠ 0` (and `(2 / 3) ‖v‖²`
       at `X = 0`).
     - `hasDerivAt_haarJacPot_line` & `hasDerivAt_haarJacPot_line_deriv`: proves that for
       every `X ∈ B(0, π) \ {0}` and every direction `v : Vec3`, `haarJacHessian3D X v` is
       the exact second directional derivative `d²/dt²|_{t=0} haarJacPot ‖X + t v‖`.
     - `haarJacHessian3D_ge_two_thirds`: `(2 / 3) * ‖v‖² ≤ haarJacHessian3D X v` for all
       `X ∈ B(0, π)` and all `v : Vec3`.
     - `effectivePinnedHessian_ge_beta_add_two_thirds` &
       `effectivePinnedHessian_ge_five_fourths_beta_add_two_thirds` (plus diagonal `(X, X)`
       and `chartSmallFieldBall L r₀` specializations): summing over all `|E| = 3 L³` links on
       `spatialTorus3D L` (`L ≥ 2`) and combining with `twoNeighborPinnedHessian_ge_beta_normSq`
       and `twoNeighborPinnedHessian_ge_five_fourths_beta_normSq` on
       `pinnedSmallFieldCollar L δ ε U_prev U_next U₀` (`0 ≤ δ ≤ 1/8`, `0 ≤ ε ≤ 1/1152`)
       proves the volume-uniform effective-potential Hessian lower bounds
       `(β + 2 / 3) * ∑_e ‖v_e‖²` and `((5 / 4) * β + 2 / 3) * ∑_e ‖v_e‖²`.

  3. **Section 3 — Volume-Uniform Log-Concave Poincaré Consequence & Elimination of the
     `(r₀ / sin r₀)^(6 L³)` Factor:**
     - `radialEffective_brascampLieb_poincare_Icc` &
       `radialEffective_brascampLieb_poincare_Icc_five_fourths`: concrete 1D Brascamp–Lieb
       Poincaré inequalities for `V(r) = (β / 2) r² + φ(r)` on any `[a, b] ⊂ (0, π)` with
       exact constants `(β + 2 / 3)⁻¹` and `((5 / 4) β + 2 / 3)⁻¹` (valid for all `β ≥ 0`).
     - `card_spatialTorus3D_edge`, `inv_beta_add_two_thirds_lt_inv_beta`, and
       `haar_holleyStroock_blowup_gt_one`: proves `2 * |E| = 6 L³`,
       `(β + 2 / 3)⁻¹ < β⁻¹ < (r₀ / sin r₀)^(6 L³) / β`, and
       `((5 / 4) β + 2 / 3)⁻¹ < ((5 / 4) β)⁻¹ < (r₀ / sin r₀)^(6 L³) / ((5 / 4) β)`
       for all `L ≥ 2`, `0 < β`, `0 < r₀ < π`.
     - `effectiveChart_bch_poincare_no_haar_blowup`: for any uniformly log-concave
       effective-potential measure `μ_eff` satisfying Brascamp–Lieb Poincaré with constant
       `(β + 2 / 3)⁻¹` (or `((5 / 4) β + 2 / 3)⁻¹`), reweighting by ONLY the BCH remainder
       `exp(-(S_pin - S_quad))` (`|S_pin - S_quad| ≤ Δ_BCH`) yields the Haar-blowup-free
       Poincaré constant `exp(2 Δ_BCH) / (β + 2 / 3)`, strictly improving upon the earlier
       `(r₀ / sin r₀)^(6 L³) * exp(2 Δ_BCH) / β` Holley–Stroock bound.

  Status: exploratory_research (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only,
  zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `native_decide`,
  zero `implemented_by`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

  classification: derived_lemma (exact strict convexity and 2/3 curvature floor of the S^3
    Haar-Jacobian potential on (0, pi), exact 3D Euclidean and multi-link effective-potential
    Hessian lower bounds (beta + 2/3) I and ((5/4) beta + 2/3) I on spatialTorus3D L, and
    volume-uniform log-concave Poincare consequences eliminating the (r_0 / sin r_0)^(6 L^3)
    Holley-Stroock volume blowup).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT prove a multi-dimensional Brascamp–Lieb / Bakry–Émery Poincaré inequality
    directly on a non-product curved domain `B(0, r₀)^m` for a coupled non-quadratic
    potential (the concrete Brascamp–Lieb theorem proved here is 1D via
    `brascampLieb_poincare_Icc`, and the multi-link Poincaré transfer in Section 3 takes
    the uniformly log-concave `μ_eff` Brascamp–Lieb Poincaré inequality as its input).
  - Does NOT bound the cubic/quartic Baker–Campbell–Hausdorff remainder `Δ_BCH` on the full
    3D torus `spatialTorus3D L` uniformly in `(L, β)`.
  - Does NOT control the large-field tail outside `B(0, r₀)` on `SU(2)^{|E|}`.
  - Does NOT prove the weak-coupling non-Abelian `O(a)` anchor covariance bound `h_anc`
    (`C_anc`, `ε_anc`) on `threeSliceLaw E`.
  - Does NOT construct the continuum 4D `SU(2)` Yang–Mills theory or prove the mass gap
    (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.BrascampLiebTruncatedGaussianPoincareBridge
import MathIR.YM.SU2ChartConvexPinnedPoincareAndAnchorGapBridge
import MathIR.YM.SU2TwoNeighborPinnedHessianConvexityBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal Matrix
open MeasureTheory ProbabilityTheory Filter Topology
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.SU24DBlockNonGaussianRemainder
open MathIR.YM.BrascampLiebTruncatedGaussianPoincare
open MathIR.YM.SU2TwoNeighborPinnedHessianConvexity
open MathIR.YM.SU2ChartConvexPinnedPoincareAndAnchorGap

namespace MathIR.YM.SU2VolumeUniformHaarJacobianConvexity

noncomputable section

-- ============================================================================
-- Section 1: Exact Strict Convexity & Positive Curvature (`≥ 2 / 3`) of the
--            `S³` Haar-Jacobian Potential `φ(r) = -2 log(sin r / r)` on `(0, π)`
-- ============================================================================

section HaarJacobianPotentialConvexity

/-- The `S³` Haar-Jacobian effective potential `φ(r) = -2 log(sin r / r)` on `(0, π)`,
    so that the `S³` Haar Jacobian density is `J(r) = (sin r / r)² = exp(-φ(r))`. -/
def haarJacPot (r : ℝ) : ℝ :=
  -2 * Real.log (Real.sin r / r)

/-- Smooth extension `φ₀` of `haarJacPot` to `[0, π)` with `haarJacPot0 0 = 0`. -/
def haarJacPot0 (r : ℝ) : ℝ :=
  if r = 0 then 0 else haarJacPot r

/-- Exact first derivative `φ'(r) = 2 * (1 / r - cos r / sin r)` on `(0, π)`. -/
def haarJacPotDeriv (r : ℝ) : ℝ :=
  2 * (1 / r - Real.cos r / Real.sin r)

/-- Exact second derivative `φ''(r) = 2 * (1 / sin² r - 1 / r²)` on `(0, π)`. -/
def haarJacPotSecondDeriv (r : ℝ) : ℝ :=
  2 * (1 / (Real.sin r) ^ 2 - 1 / r ^ 2)

/-- Exact exponential identity `exp(-φ(r)) = s3HaarJac r` on `(0, π)`. -/
theorem exp_neg_haarJacPot_eq_s3HaarJac {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    Real.exp (-haarJacPot r) = s3HaarJac r := by
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 hrpi
  have hdiv : 0 < Real.sin r / r := div_pos hsin hr0
  unfold haarJacPot s3HaarJac
  rw [if_neg hr0.ne']
  have hmul : -(-2 * Real.log (Real.sin r / r)) = (2 : ℕ) * Real.log (Real.sin r / r) := by
    push_cast; ring
  rw [hmul, Real.exp_nat_mul, Real.exp_log hdiv]

/-- Exact exponential identity `exp(-φ₀(r)) = s3HaarJac r` on `[0, π)`. -/
theorem exp_neg_haarJacPot0_eq_s3HaarJac {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r < Real.pi) :
    Real.exp (-haarJacPot0 r) = s3HaarJac r := by
  by_cases h0 : r = 0
  · subst h0
    simp [haarJacPot0, s3HaarJac]
  · unfold haarJacPot0
    rw [if_neg h0]
    exact exp_neg_haarJacPot_eq_s3HaarJac (lt_of_le_of_ne hr0 (Ne.symm h0)) hrpi

/-- **Exact First Derivative of `haarJacPot` on `(0, π)`:**
    `HasDerivAt haarJacPot (2 * (1 / r - cos r / sin r)) r`. -/
theorem hasDerivAt_haarJacPot {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    HasDerivAt haarJacPot (2 * (1 / r - Real.cos r / Real.sin r)) r := by
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 hrpi
  have hdiv_pos : 0 < Real.sin r / r := div_pos hsin hr0
  have hdiv : HasDerivAt (fun x => Real.sin x / x)
      ((Real.cos r * r - Real.sin r * 1) / r ^ 2) r :=
    (Real.hasDerivAt_sin r).div (hasDerivAt_id r) hr0.ne'
  have hlog : HasDerivAt (fun x => Real.log (Real.sin x / x))
      (((Real.cos r * r - Real.sin r * 1) / r ^ 2) / (Real.sin r / r)) r :=
    hdiv.log hdiv_pos.ne'
  have hmul := hlog.const_mul (-2)
  refine hmul.congr_deriv ?_
  field_simp [hr0.ne', hsin.ne']
  ring

/-- Strict elementary inequality `r * cos r < sin r` for every `r ∈ (0, π)`. -/
lemma sin_sub_mul_cos_pos {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    0 < Real.sin r - r * Real.cos r := by
  have hd : ∀ x : ℝ, HasDerivAt (fun s => Real.sin s - s * Real.cos s) (x * Real.sin x) x := by
    intro x
    have h1 := Real.hasDerivAt_sin x
    have h2 := (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    exact (h1.sub h2).congr_deriv (by simp [id_eq])
  have hmono : StrictMonoOn (fun s => Real.sin s - s * Real.cos s) (Set.Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r)
      (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
      (fun x hx => ?_)
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans hrpi))
  have h0 := hmono ⟨le_rfl, hr0.le⟩ ⟨hr0.le, le_rfl⟩ hr0
  simpa using h0

/-- **Strict Positivity of the First Derivative `φ'(r) > 0` on `(0, π)`:** -/
theorem haarJacPot_deriv_pos {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    0 < 2 * (1 / r - Real.cos r / Real.sin r) := by
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 hrpi
  have hnum : 0 < Real.sin r - r * Real.cos r := sin_sub_mul_cos_pos hr0 hrpi
  have heq : 2 * (1 / r - Real.cos r / Real.sin r) =
      2 * (Real.sin r - r * Real.cos r) / (r * Real.sin r) := by
    field_simp [hr0.ne', hsin.ne']
  rw [heq]
  positivity

/-- **Exact Second Derivative of `haarJacPot` on `(0, π)`:**
    `HasDerivAt (fun r => 2 * (1 / r - cos r / sin r)) (2 * (1 / sin² r - 1 / r²)) r`. -/
theorem hasDerivAt_haarJacPot_deriv {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    HasDerivAt (fun x => 2 * (1 / x - Real.cos x / Real.sin x))
      (2 * (1 / (Real.sin r) ^ 2 - 1 / r ^ 2)) r := by
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 hrpi
  have h1 : HasDerivAt (fun x : ℝ => 1 / x) ((0 * r - 1 * 1) / r ^ 2) r :=
    (hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_id r) hr0.ne'
  have h2 : HasDerivAt (fun x : ℝ => Real.cos x / Real.sin x)
      ((-Real.sin r * Real.sin r - Real.cos r * Real.cos r) / (Real.sin r) ^ 2) r :=
    (Real.hasDerivAt_cos r).div (Real.hasDerivAt_sin r) hsin.ne'
  have hsub := (h1.sub h2).const_mul 2
  refine hsub.congr_deriv ?_
  have hpyth : Real.sin r ^ 2 + Real.cos r ^ 2 = 1 := Real.sin_sq_add_cos_sq r
  have hnum : -Real.sin r * Real.sin r - Real.cos r * Real.cos r = -1 := by nlinarith
  rw [hnum]
  field_simp [hr0.ne', hsin.ne']
  ring

/-- **Strict Positivity of the Second Derivative `φ''(r) > 0` on `(0, π)`:** -/
theorem haarJacPot_secondDeriv_pos {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    0 < 2 * (1 / (Real.sin r) ^ 2 - 1 / r ^ 2) := by
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 hrpi
  have hlt : Real.sin r < r := Real.sin_lt hr0
  have hsq : (Real.sin r) ^ 2 < r ^ 2 := by nlinarith
  have heq : 2 * (1 / (Real.sin r) ^ 2 - 1 / r ^ 2) =
      2 * (r ^ 2 - (Real.sin r) ^ 2) / ((Real.sin r) ^ 2 * r ^ 2) := by
    field_simp [hr0.ne', hsin.ne']
  rw [heq]
  have hnum : 0 < r ^ 2 - (Real.sin r) ^ 2 := sub_pos.mpr hsq
  positivity

/-- Auxiliary positivity lemma: `(3 - r²) * sin r - 3 * r * cos r > 0` for all `r ∈ (0, π)`.
    Proof: `u(0) = 0` and `u'(r) = r * (sin r - r * cos r) > 0` on `(0, π)`. -/
private lemma radial_slope_aux_pos {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    0 < (3 - r ^ 2) * Real.sin r - 3 * r * Real.cos r := by
  let u : ℝ → ℝ := fun s => (3 - s ^ 2) * Real.sin s - 3 * s * Real.cos s
  have hd : ∀ x : ℝ, HasDerivAt u (x * (Real.sin x - x * Real.cos x)) x := by
    intro x
    have hpoly : HasDerivAt (fun s : ℝ => 3 - s ^ 2) (0 - (2 : ℕ) * x ^ (2 - 1) * 1) x :=
      (hasDerivAt_const x (3 : ℝ)).sub ((hasDerivAt_id x).pow 2)
    have h1 : HasDerivAt (fun s : ℝ => (3 - s ^ 2) * Real.sin s)
        ((0 - (2 : ℕ) * x ^ (2 - 1) * 1) * Real.sin x + (3 - x ^ 2) * Real.cos x) x :=
      hpoly.mul (Real.hasDerivAt_sin x)
    have h2 : HasDerivAt (fun s : ℝ => 3 * s * Real.cos s)
        ((3 * 1) * Real.cos x + 3 * x * (-Real.sin x)) x :=
      ((hasDerivAt_id x).const_mul 3).mul (Real.hasDerivAt_cos x)
    exact (h1.sub h2).congr_deriv (by norm_num; ring)
  have hmono : StrictMonoOn u (Set.Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r)
      (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
      (fun x hx => ?_)
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_pos hx.1 (sin_sub_mul_cos_pos hx.1 (hx.2.trans hrpi))
  have h0 := hmono ⟨le_rfl, hr0.le⟩ ⟨hr0.le, le_rfl⟩ hr0
  simpa [u] using h0

/-- **Exact Uniform Tangential Curvature Floor (`2 / 3 < φ'(r) / r` on ALL of `(0, π)`):**
    For every `r ∈ (0, π)`, the tangential eigenvalue `φ'(r) / r` of the 3D Hessian
    `∇² φ(‖X‖)` strictly exceeds `2 / 3`. -/
theorem haarJacPot_deriv_div_r_gt_two_thirds {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    (2 / 3 : ℝ) < haarJacPotDeriv r / r := by
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 hrpi
  have hu : 0 < (3 - r ^ 2) * Real.sin r - 3 * r * Real.cos r :=
    radial_slope_aux_pos hr0 hrpi
  have hdiff : haarJacPotDeriv r / r - 2 / 3 =
      2 * ((3 - r ^ 2) * Real.sin r - 3 * r * Real.cos r) / (3 * r ^ 2 * Real.sin r) := by
    unfold haarJacPotDeriv
    field_simp [hr0.ne', hsin.ne']
    ring
  have hpos : 0 < haarJacPotDeriv r / r - 2 / 3 := by
    rw [hdiff]; positivity
  linarith

/-- Non-strict tangential curvature floor `2 / 3 ≤ φ'(r) / r` on `(0, π)`. -/
theorem haarJacPot_deriv_div_r_ge_two_thirds {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    (2 / 3 : ℝ) ≤ haarJacPotDeriv r / r :=
  (haarJacPot_deriv_div_r_gt_two_thirds hr0 hrpi).le

/-- Auxiliary positivity lemma: `v(r) = r² + r * sin r * cos r - 2 * sin² r > 0` on `(0, π)`.
    Proof: `v(0) = 0`, `v'(0) = 0`, and `v''(r) = 4 * sin r * (sin r - r * cos r) > 0` on `(0, π)`. -/
private lemma radial_dominates_tangential_aux_pos {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    0 < r ^ 2 + r * Real.sin r * Real.cos r - 2 * (Real.sin r) ^ 2 := by
  let v : ℝ → ℝ := fun s => s ^ 2 + s * Real.sin s * Real.cos s - 2 * (Real.sin s) ^ 2
  let v' : ℝ → ℝ := fun s => 3 * s - 2 * s * (Real.sin s) ^ 2 - 3 * Real.sin s * Real.cos s
  have hdv : ∀ x : ℝ, HasDerivAt v (v' x) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) ((2 : ℕ) * x ^ (2 - 1) * 1) x :=
      (hasDerivAt_id x).pow 2
    have h2 : HasDerivAt (fun s : ℝ => s * Real.sin s * Real.cos s)
        ((1 * Real.sin x + x * Real.cos x) * Real.cos x +
          x * Real.sin x * (-Real.sin x)) x :=
      ((hasDerivAt_id x).mul (Real.hasDerivAt_sin x)).mul (Real.hasDerivAt_cos x)
    have h3 : HasDerivAt (fun s : ℝ => 2 * (Real.sin s) ^ 2)
        (2 * ((2 : ℕ) * (Real.sin x) ^ (2 - 1) * Real.cos x)) x :=
      ((Real.hasDerivAt_sin x).pow 2).const_mul 2
    refine ((h1.add h2).sub h3).congr_deriv ?_
    have hpyth : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    dsimp only [v']
    have hx : x * (Real.sin x ^ 2 + Real.cos x ^ 2) = x := by rw [hpyth, mul_one]
    norm_num
    linarith
  have hdv' : ∀ x : ℝ, HasDerivAt v' (4 * Real.sin x * (Real.sin x - x * Real.cos x)) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => 3 * s) (3 * 1) x := (hasDerivAt_id x).const_mul 3
    have h2 : HasDerivAt (fun s : ℝ => 2 * s * (Real.sin s) ^ 2)
        ((2 * 1) * (Real.sin x) ^ 2 +
          2 * x * ((2 : ℕ) * (Real.sin x) ^ (2 - 1) * Real.cos x)) x :=
      ((hasDerivAt_id x).const_mul 2).mul ((Real.hasDerivAt_sin x).pow 2)
    have h3 : HasDerivAt (fun s : ℝ => 3 * Real.sin s * Real.cos s)
        ((3 * Real.cos x) * Real.cos x + 3 * Real.sin x * (-Real.sin x)) x :=
      ((Real.hasDerivAt_sin x).const_mul 3).mul (Real.hasDerivAt_cos x)
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    have hpyth : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    norm_num
    nlinarith
  have hv'_mono : StrictMonoOn v' (Set.Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r)
      (continuous_iff_continuousAt.mpr fun x => (hdv' x).continuousAt).continuousOn
      (fun x hx => ?_)
    rw [interior_Icc] at hx
    rw [(hdv' x).deriv]
    have hsin_x : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans hrpi)
    have hsc_x : 0 < Real.sin x - x * Real.cos x := sin_sub_mul_cos_pos hx.1 (hx.2.trans hrpi)
    positivity
  have hv'_pos : ∀ x ∈ Set.Ioo 0 r, 0 < v' x := by
    intro x hx
    have h0 := hv'_mono ⟨le_rfl, hr0.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    simpa [v'] using h0
  have hv_mono : StrictMonoOn v (Set.Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r)
      (continuous_iff_continuousAt.mpr fun x => (hdv x).continuousAt).continuousOn
      (fun x hx => ?_)
    rw [interior_Icc] at hx
    rw [(hdv x).deriv]
    exact hv'_pos x hx
  have h0 := hv_mono ⟨le_rfl, hr0.le⟩ ⟨hr0.le, le_rfl⟩ hr0
  simpa [v] using h0

/-- **Exact Curvature Ordering (`φ'(r) / r < φ''(r)` on ALL of `(0, π)`):**
    Everywhere on `(0, π)`, the radial curvature `φ''(r)` strictly dominates the
    tangential curvature `φ'(r) / r`. -/
theorem haarJacPot_secondDeriv_gt_deriv_div_r {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    haarJacPotDeriv r / r < haarJacPotSecondDeriv r := by
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 hrpi
  have hv : 0 < r ^ 2 + r * Real.sin r * Real.cos r - 2 * (Real.sin r) ^ 2 :=
    radial_dominates_tangential_aux_pos hr0 hrpi
  have hdiff : haarJacPotSecondDeriv r - haarJacPotDeriv r / r =
      2 * (r ^ 2 + r * Real.sin r * Real.cos r - 2 * (Real.sin r) ^ 2) /
        (r ^ 2 * (Real.sin r) ^ 2) := by
    unfold haarJacPotSecondDeriv haarJacPotDeriv
    field_simp [hr0.ne', hsin.ne']
    ring
  have hpos : 0 < haarJacPotSecondDeriv r - haarJacPotDeriv r / r := by
    rw [hdiff]; positivity
  linarith

/-- **Headline Exact Quantitative Uniform Curvature Floor (`2 / 3 ≤ φ''(r)` on ALL of `(0, π)`):**
    For every `r ∈ (0, π)`, `2 / 3 ≤ 2 * (1 / sin² r - 1 / r²)` (and in fact strictly
    `2 / 3 < φ'(r) / r < φ''(r)`). -/
theorem haarJacPot_secondDeriv_ge_two_thirds {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    (2 / 3 : ℝ) ≤ 2 * (1 / (Real.sin r) ^ 2 - 1 / r ^ 2) :=
  ((haarJacPot_deriv_div_r_gt_two_thirds hr0 hrpi).trans
    (haarJacPot_secondDeriv_gt_deriv_div_r hr0 hrpi)).le

end HaarJacobianPotentialConvexity

-- ============================================================================
-- Section 2: Exact 3D Euclidean & Multi-Link Volume-Uniform Effective-Potential
--            Hessian Lower Bound (`(β + 2 / 3) I` and `((5 / 4) β + 2 / 3) I`)
-- ============================================================================

section MultiLinkEffectiveHessian

/-- Exact 3D Euclidean Hessian quadratic form `⟨v, ∇²(φ₀ ∘ ‖·‖)(X) v⟩` of the radial
    `S³` Haar-Jacobian potential `X ↦ haarJacPot0 (vec3Norm X)` on `B(0, π) ⊂ ℝ³`:
    - at `X = 0`: `(2 / 3) * ‖v‖²` (since `φ₀(r) = r² / 3 + O(r⁴)`),
    - for `0 < ‖X‖ < π`: `φ''(r) * ⟨X / r, v⟩² + (φ'(r) / r) * (‖v‖² - ⟨X / r, v⟩²)`. -/
def haarJacHessian3D (X v : Vec3) : ℝ :=
  if vec3Norm X = 0 then
    (2 / 3 : ℝ) * vec3NormSq v
  else
    let r := vec3Norm X
    let proj := vec3Dot X v / r
    haarJacPotSecondDeriv r * proj ^ 2 +
      (haarJacPotDeriv r / r) * (vec3NormSq v - proj ^ 2)

/-- Exact first directional derivative of `t ↦ vec3NormSq (X + t • v)`. -/
private lemma hasDerivAt_vec3NormSq_line (X v : Vec3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => vec3NormSq (X + s • v)) (2 * vec3Dot (X + t • v) v) t := by
  have heq : (fun s : ℝ => vec3NormSq (X + s • v)) =
      fun s => vec3NormSq X + 2 * vec3Dot X v * s + vec3NormSq v * s ^ 2 := by
    funext s
    unfold vec3NormSq vec3Dot
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ => vec3NormSq X + 2 * vec3Dot X v * s)
      (0 + 2 * vec3Dot X v * 1) t :=
    (hasDerivAt_const t (vec3NormSq X)).add ((hasDerivAt_id t).const_mul (2 * vec3Dot X v))
  have h2 : HasDerivAt (fun s : ℝ => vec3NormSq v * s ^ 2)
      (vec3NormSq v * ((2 : ℕ) * t ^ (2 - 1) * 1)) t :=
    ((hasDerivAt_id t).pow 2).const_mul (vec3NormSq v)
  refine (h1.add h2).congr_deriv ?_
  unfold vec3Dot vec3NormSq
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

/-- Exact first directional derivative of `t ↦ vec3Norm (X + t • v)` whenever `vec3Norm (X + t • v) > 0`. -/
private lemma hasDerivAt_vec3Norm_line {X v : Vec3} {t : ℝ} (hpos : 0 < vec3Norm (X + t • v)) :
    HasDerivAt (fun s : ℝ => vec3Norm (X + s • v))
      (vec3Dot (X + t • v) v / vec3Norm (X + t • v)) t := by
  have hsq_pos : 0 < vec3NormSq (X + t • v) := by
    rw [← vec3Norm_sq]
    exact pow_pos hpos 2
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (vec3NormSq (X + s • v)))
      ((2 * vec3Dot (X + t • v) v) / (2 * Real.sqrt (vec3NormSq (X + t • v)))) t :=
    (hasDerivAt_vec3NormSq_line X v t).sqrt hsq_pos.ne'
  refine hsqrt.congr_deriv ?_
  change 2 * vec3Dot (X + t • v) v / (2 * vec3Norm (X + t • v)) =
    vec3Dot (X + t • v) v / vec3Norm (X + t • v)
  field_simp [hpos.ne']

/-- **Exact First Directional Derivative of `t ↦ haarJacPot ‖X + t v‖` on `B(0, π) \ {0}`:** -/
theorem hasDerivAt_haarJacPot_line {X v : Vec3} {t : ℝ}
    (hpos : 0 < vec3Norm (X + t • v)) (hpi : vec3Norm (X + t • v) < Real.pi) :
    HasDerivAt (fun s : ℝ => haarJacPot (vec3Norm (X + s • v)))
      ((haarJacPotDeriv (vec3Norm (X + t • v)) / vec3Norm (X + t • v)) *
        vec3Dot (X + t • v) v) t := by
  have hcomp : HasDerivAt (haarJacPot ∘ fun s : ℝ => vec3Norm (X + s • v))
      (haarJacPotDeriv (vec3Norm (X + t • v)) *
        (vec3Dot (X + t • v) v / vec3Norm (X + t • v))) t :=
    HasDerivAt.comp t (hasDerivAt_haarJacPot hpos hpi) (hasDerivAt_vec3Norm_line hpos)
  refine hcomp.congr_deriv ?_
  ring

/-- **Exact Second Directional Derivative of `t ↦ haarJacPot ‖X + t v‖` Equals `haarJacHessian3D`:**
    At every `X + t • v ∈ B(0, π) \ {0}`, the second derivative along `s ↦ X + s • v`
    equals `haarJacHessian3D (X + t • v) v`. -/
theorem hasDerivAt_haarJacPot_line_deriv {X v : Vec3} {t : ℝ}
    (hpos : 0 < vec3Norm (X + t • v)) (hpi : vec3Norm (X + t • v) < Real.pi) :
    HasDerivAt (fun s : ℝ =>
        (haarJacPotDeriv (vec3Norm (X + s • v)) / vec3Norm (X + s • v)) *
          vec3Dot (X + s • v) v)
      (haarJacHessian3D (X + t • v) v) t := by
  set r := vec3Norm (X + t • v)
  set d := vec3Dot (X + t • v) v
  have hr : HasDerivAt (fun s : ℝ => vec3Norm (X + s • v)) (d / r) t :=
    hasDerivAt_vec3Norm_line hpos
  have hd_dot : HasDerivAt (fun s : ℝ => vec3Dot (X + s • v) v) (vec3NormSq v) t := by
    have heq : (fun s : ℝ => vec3Dot (X + s • v) v) = fun s => vec3Dot X v + vec3NormSq v * s := by
      funext s
      unfold vec3Dot vec3NormSq
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    refine ((hasDerivAt_const t (vec3Dot X v)).add
      ((hasDerivAt_id t).const_mul (vec3NormSq v))).congr_deriv ?_
    ring
  have hphi' : HasDerivAt (haarJacPotDeriv ∘ fun s : ℝ => vec3Norm (X + s • v))
      (haarJacPotSecondDeriv r * (d / r)) t :=
    HasDerivAt.comp t (hasDerivAt_haarJacPot_deriv hpos hpi) hr
  have hquot : HasDerivAt (fun s : ℝ => haarJacPotDeriv (vec3Norm (X + s • v)) /
        vec3Norm (X + s • v))
      (((haarJacPotSecondDeriv r * (d / r)) * r - haarJacPotDeriv r * (d / r)) / r ^ 2) t :=
    hphi'.div hr hpos.ne'
  have hprod := hquot.mul hd_dot
  refine hprod.congr_deriv ?_
  unfold haarJacHessian3D
  rw [if_neg hpos.ne']
  dsimp only [r, d]
  have hne : vec3Norm (X + t • v) ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

/-- **Exact 3D Euclidean Uniform Curvature Floor (`haarJacHessian3D X v ≥ (2 / 3) * ‖v‖²`):**
    For EVERY `X ∈ B(0, π) ⊂ ℝ³` (including `X = 0`) and EVERY direction `v : Vec3`,
    the 3D Hessian quadratic form of `φ₀(‖X‖)` satisfies
    `(2 / 3) * vec3NormSq v ≤ haarJacHessian3D X v`. -/
theorem haarJacHessian3D_ge_two_thirds {X : Vec3} (hX : vec3Norm X < Real.pi) (v : Vec3) :
    (2 / 3 : ℝ) * vec3NormSq v ≤ haarJacHessian3D X v := by
  unfold haarJacHessian3D
  by_cases h0 : vec3Norm X = 0
  · rw [if_pos h0]
  · rw [if_neg h0]
    dsimp only
    have hr_pos : 0 < vec3Norm X := lt_of_le_of_ne (vec3Norm_nonneg X) (Ne.symm h0)
    have hrad : (2 / 3 : ℝ) ≤ haarJacPotSecondDeriv (vec3Norm X) :=
      haarJacPot_secondDeriv_ge_two_thirds hr_pos hX
    have htan : (2 / 3 : ℝ) ≤ haarJacPotDeriv (vec3Norm X) / vec3Norm X :=
      haarJacPot_deriv_div_r_ge_two_thirds hr_pos hX
    have hproj_le : (vec3Dot X v / vec3Norm X) ^ 2 ≤ vec3NormSq v := by
      have hcs : |vec3Dot X v| ≤ vec3Norm X * vec3Norm v := abs_vec3Dot_le X v
      have hdiv : |vec3Dot X v / vec3Norm X| ≤ vec3Norm v := by
        rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos, mul_comm]
        exact hcs
      have hsq : |vec3Dot X v / vec3Norm X| ^ 2 ≤ (vec3Norm v) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hdiv 2
      rwa [sq_abs, vec3Norm_sq v] at hsq
    have hperp_nn : 0 ≤ vec3NormSq v - (vec3Dot X v / vec3Norm X) ^ 2 :=
      sub_nonneg.mpr hproj_le
    have hterm1 : (2 / 3 : ℝ) * (vec3Dot X v / vec3Norm X) ^ 2 ≤
        haarJacPotSecondDeriv (vec3Norm X) * (vec3Dot X v / vec3Norm X) ^ 2 :=
      mul_le_mul_of_nonneg_right hrad (sq_nonneg _)
    have hterm2 : (2 / 3 : ℝ) * (vec3NormSq v - (vec3Dot X v / vec3Norm X) ^ 2) ≤
        (haarJacPotDeriv (vec3Norm X) / vec3Norm X) *
          (vec3NormSq v - (vec3Dot X v / vec3Norm X) ^ 2) :=
      mul_le_mul_of_nonneg_right htan hperp_nn
    linarith

/-- Multi-link sum of the 3D Euclidean `S³` Haar-Jacobian Hessian quadratic forms over all
    links `e : ι`: `∑ e, ⟨v e, ∇²(φ₀ ∘ ‖·‖)(X e) v e⟩`. -/
def multiLinkHaarJacHessian {ι : Type*} [Fintype ι] (X v : ι → Vec3) : ℝ :=
  ∑ e : ι, haarJacHessian3D (X e) (v e)

/-- **Volume-Uniform Multi-Link Haar-Jacobian Hessian Lower Bound (`≥ (2 / 3) * ∑_e ‖v_e‖²`):**
    Valid for ANY finite link set `ι` with ZERO volume factor. -/
theorem multiLinkHaarJacHessian_ge_two_thirds {ι : Type*} [Fintype ι]
    {X : ι → Vec3} (hX : ∀ e : ι, vec3Norm (X e) < Real.pi) (v : ι → Vec3) :
    (2 / 3 : ℝ) * ∑ e : ι, vec3NormSq (v e) ≤ multiLinkHaarJacHessian X v := by
  unfold multiLinkHaarJacHessian
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => haarJacHessian3D_ge_two_thirds (hX e) (v e)

/-- **Effective-Potential Hessian Quadratic Form `Hess(S_quad + ∑_e φ₀(‖X_e‖))(X; v, v)`**
    on the 3D spatial torus `spatialTorus3D L`, absorbing the `S³` Haar-Jacobian potential
    directly into the two-neighbor pinned Wilson Hessian. -/
def effectivePinnedHessian (L : ℕ) [NeZero L] (β : ℝ)
    (U_prev U_next U₀ : SpatialConfig (spatialTorus3D L))
    (X v : (spatialTorus3D L).Edge → Vec3) : ℝ :=
  twoNeighborPinnedHessian L β U_prev U_next U₀ v + multiLinkHaarJacHessian X v

/-- **Headline Volume-Uniform Effective-Potential Hessian Lower Bound (`(β + 2 / 3) I`):**
    On `pinnedSmallFieldCollar L δ ε U_prev U_next U₀` (`2 ≤ L`, `0 ≤ β`, `0 ≤ δ ≤ 1/8`,
    `0 ≤ ε ≤ 1/1152`), for ANY configuration `X` with `∀ e, ‖X e‖ < π` and ANY direction `v`:
    `(β + 2 / 3) * ∑_e ‖v_e‖² ≤ Hess(S_quad + ∑_e φ₀(‖·‖))(X; v, v)`. -/
theorem effectivePinnedHessian_ge_beta_add_two_thirds {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {β δ ε : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1152)
    {U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)}
    (hcol : pinnedSmallFieldCollar L δ ε U_prev U_next U₀)
    {X : (spatialTorus3D L).Edge → Vec3} (hX : ∀ e, vec3Norm (X e) < Real.pi)
    (v : (spatialTorus3D L).Edge → Vec3) :
    (β + 2 / 3 : ℝ) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) ≤
      effectivePinnedHessian L β U_prev U_next U₀ X v := by
  have h1 := twoNeighborPinnedHessian_ge_beta_normSq hL hβ hδ0 hδ hε0 hε hcol v
  have h2 := multiLinkHaarJacHessian_ge_two_thirds hX v
  unfold effectivePinnedHessian
  linarith

/-- Diagonal `(X, X)` specialization of `effectivePinnedHessian_ge_beta_add_two_thirds`. -/
theorem effectivePinnedHessian_diag_ge_beta_add_two_thirds {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {β δ ε : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1152)
    {U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)}
    (hcol : pinnedSmallFieldCollar L δ ε U_prev U_next U₀)
    {X : (spatialTorus3D L).Edge → Vec3} (hX : ∀ e, vec3Norm (X e) < Real.pi) :
    (β + 2 / 3 : ℝ) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (X e) ≤
      effectivePinnedHessian L β U_prev U_next U₀ X X :=
  effectivePinnedHessian_ge_beta_add_two_thirds hL hβ hδ0 hδ hε0 hε hcol hX X

/-- **Sharper Headline Volume-Uniform Effective-Potential Hessian Lower Bound
    (`((5 / 4) β + 2 / 3) I`):**
    On `pinnedSmallFieldCollar L δ ε U_prev U_next U₀` (`2 ≤ L`, `0 ≤ β`, `0 ≤ δ ≤ 1/8`,
    `0 ≤ ε ≤ 1/1152`), for ANY `X` with `∀ e, ‖X e‖ < π` and ANY direction `v`:
    `((5 / 4) * β + 2 / 3) * ∑_e ‖v_e‖² ≤ Hess(S_quad + ∑_e φ₀(‖·‖))(X; v, v)`. -/
theorem effectivePinnedHessian_ge_five_fourths_beta_add_two_thirds {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {β δ ε : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1152)
    {U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)}
    (hcol : pinnedSmallFieldCollar L δ ε U_prev U_next U₀)
    {X : (spatialTorus3D L).Edge → Vec3} (hX : ∀ e, vec3Norm (X e) < Real.pi)
    (v : (spatialTorus3D L).Edge → Vec3) :
    ((5 / 4 : ℝ) * β + 2 / 3) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) ≤
      effectivePinnedHessian L β U_prev U_next U₀ X v := by
  have h1 := twoNeighborPinnedHessian_ge_five_fourths_beta_normSq hL hβ hδ0 hδ hε0 hε hcol v
  have h2 := multiLinkHaarJacHessian_ge_two_thirds hX v
  unfold effectivePinnedHessian
  linarith

/-- Diagonal `(X, X)` specialization of `effectivePinnedHessian_ge_five_fourths_beta_add_two_thirds`. -/
theorem effectivePinnedHessian_diag_ge_five_fourths_beta_add_two_thirds {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {β δ ε : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1152)
    {U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)}
    (hcol : pinnedSmallFieldCollar L δ ε U_prev U_next U₀)
    {X : (spatialTorus3D L).Edge → Vec3} (hX : ∀ e, vec3Norm (X e) < Real.pi) :
    ((5 / 4 : ℝ) * β + 2 / 3) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (X e) ≤
      effectivePinnedHessian L β U_prev U_next U₀ X X :=
  effectivePinnedHessian_ge_five_fourths_beta_add_two_thirds hL hβ hδ0 hδ hε0 hε hcol hX X

/-- **Uniform Effective-Potential Hessian Lower Bound on the Product Small-Field Chart Ball
    `chartSmallFieldBall L r₀` (`0 ≤ r₀ < π`):**
    Combines `chartSmallFieldBall` from `SU2ChartConvexPinnedPoincareAndAnchorGap` directly
    with `effectivePinnedHessian_ge_beta_add_two_thirds`. -/
theorem effectivePinnedHessian_on_chartSmallFieldBall_beta {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {β δ ε r₀ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1152)
    (hr₀ : r₀ < Real.pi)
    {U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)}
    (hcol : pinnedSmallFieldCollar L δ ε U_prev U_next U₀)
    {X : (spatialTorus3D L).Edge → Vec3} (hX : X ∈ chartSmallFieldBall L r₀)
    (v : (spatialTorus3D L).Edge → Vec3) :
    (β + 2 / 3 : ℝ) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) ≤
      effectivePinnedHessian L β U_prev U_next U₀ X v :=
  effectivePinnedHessian_ge_beta_add_two_thirds hL hβ hδ0 hδ hε0 hε hcol
    (fun e => lt_of_le_of_lt (hX e) hr₀) v

/-- **Sharper Effective-Potential Hessian Lower Bound on `chartSmallFieldBall L r₀`
    (`((5 / 4) β + 2 / 3) I`):** -/
theorem effectivePinnedHessian_on_chartSmallFieldBall_five_fourths {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {β δ ε r₀ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1152)
    (hr₀ : r₀ < Real.pi)
    {U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)}
    (hcol : pinnedSmallFieldCollar L δ ε U_prev U_next U₀)
    {X : (spatialTorus3D L).Edge → Vec3} (hX : X ∈ chartSmallFieldBall L r₀)
    (v : (spatialTorus3D L).Edge → Vec3) :
    ((5 / 4 : ℝ) * β + 2 / 3) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) ≤
      effectivePinnedHessian L β U_prev U_next U₀ X v :=
  effectivePinnedHessian_ge_five_fourths_beta_add_two_thirds hL hβ hδ0 hδ hε0 hε hcol
    (fun e => lt_of_le_of_lt (hX e) hr₀) v

end MultiLinkEffectiveHessian

-- ============================================================================
-- Section 3: Volume-Uniform Log-Concave Poincaré Consequence & Elimination of
--            the `(r₀ / sin r₀)^(6 L³)` Holley–Stroock Volume Blowup
-- ============================================================================

section VolumeUniformLogConcavePoincare

/-- 1D radial effective potential `V_β(r) = (β / 2) * r² + haarJacPot r` on `(0, π)`. -/
def radialEffectivePot (β r : ℝ) : ℝ :=
  (β / 2) * r ^ 2 + haarJacPot r

/-- **Concrete 1D Effective-Potential Brascamp–Lieb Poincaré Theorem (`C = (β + 2 / 3)⁻¹`):**
    For ANY `0 < a < b < π` and ANY `β ≥ 0` (even `β = 0`), the normalized tilted measure
    `tiltedIccMeasure a b (radialEffectivePot β)` with density `∝ (sin r / r)² * exp(-(β/2) r²)`
    satisfies the exact Brascamp–Lieb Poincaré inequality with constant `(β + 2 / 3)⁻¹ < β⁻¹`
    independent of `[a, b]`. -/
theorem radialEffective_brascampLieb_poincare_Icc {a b β : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < Real.pi) (hβ : 0 ≤ β)
    {g g' : ℝ → ℝ}
    (hg' : ∀ r ∈ Set.Icc a b, HasDerivAt g (g' r) r)
    (hg'_cont : ContinuousOn g' (Set.Icc a b)) :
    letI : IsProbabilityMeasure (tiltedIccMeasure a b (radialEffectivePot β)) :=
      isProbabilityMeasure_tiltedIccMeasure hab (fun r hr => by
        have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
        have hrpi : r < Real.pi := lt_of_le_of_lt hr.2 hb
        have h1 : HasDerivAt (fun x : ℝ => (β / 2) * x ^ 2)
            ((β / 2) * ((2 : ℕ) * r ^ (2 - 1) * 1)) r :=
          ((hasDerivAt_id r).pow 2).const_mul (β / 2)
        exact (h1.add (hasDerivAt_haarJacPot hr0 hrpi)).continuousAt.continuousWithinAt)
    probVariance (tiltedIccMeasure a b (radialEffectivePot β)) g ≤
      (β + 2 / 3 : ℝ)⁻¹ * ∫ r, (g' r) ^ 2 ∂(tiltedIccMeasure a b (radialEffectivePot β)) := by
  have hα : (0 : ℝ) < β + 2 / 3 := by linarith
  have hV' : ∀ r ∈ Set.Icc a b,
      HasDerivAt (radialEffectivePot β) (β * r + haarJacPotDeriv r) r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
    have hrpi : r < Real.pi := lt_of_le_of_lt hr.2 hb
    have h1 : HasDerivAt (fun x : ℝ => (β / 2) * x ^ 2)
        ((β / 2) * ((2 : ℕ) * r ^ (2 - 1) * 1)) r :=
      ((hasDerivAt_id r).pow 2).const_mul (β / 2)
    have h2 := hasDerivAt_haarJacPot hr0 hrpi
    refine (h1.add h2).congr_deriv ?_
    unfold haarJacPotDeriv
    norm_num
    ring
  have hV'' : ∀ r ∈ Set.Icc a b,
      HasDerivAt (fun x => β * x + haarJacPotDeriv x) (β + haarJacPotSecondDeriv r) r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
    have hrpi : r < Real.pi := lt_of_le_of_lt hr.2 hb
    have h1 : HasDerivAt (fun x : ℝ => β * x) (β * 1) r := (hasDerivAt_id r).const_mul β
    have h2 := hasDerivAt_haarJacPot_deriv hr0 hrpi
    refine (h1.add h2).congr_deriv ?_
    unfold haarJacPotSecondDeriv
    ring
  have hV''_cont : ContinuousOn (fun r => β + haarJacPotSecondDeriv r) (Set.Icc a b) := by
    unfold haarJacPotSecondDeriv
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_const.div (Real.continuous_sin.continuousOn.pow 2) fun r hr => ?_
      have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
      have hrpi : r < Real.pi := lt_of_le_of_lt hr.2 hb
      exact pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi hr0 hrpi).ne'
    · refine continuousOn_const.div (continuousOn_id.pow 2) fun r hr => ?_
      exact pow_ne_zero 2 (lt_of_lt_of_le ha hr.1).ne'
  have hV''_ge : ∀ r ∈ Set.Icc a b, β + 2 / 3 ≤ β + haarJacPotSecondDeriv r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
    have hrpi : r < Real.pi := lt_of_le_of_lt hr.2 hb
    have h23 : (2 / 3 : ℝ) ≤ haarJacPotSecondDeriv r :=
      haarJacPot_secondDeriv_ge_two_thirds hr0 hrpi
    linarith
  have hbl := brascampLieb_poincare_Icc hab hα hV' hV'' hV''_cont hV''_ge hg' hg'_cont
  simpa [one_div] using hbl

/-- Sharper 1D effective-potential Brascamp–Lieb Poincaré theorem for `(5 / 4) * β`. -/
theorem radialEffective_brascampLieb_poincare_Icc_five_fourths {a b β : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < Real.pi) (hβ : 0 ≤ β)
    {g g' : ℝ → ℝ}
    (hg' : ∀ r ∈ Set.Icc a b, HasDerivAt g (g' r) r)
    (hg'_cont : ContinuousOn g' (Set.Icc a b)) :
    letI : IsProbabilityMeasure (tiltedIccMeasure a b (radialEffectivePot ((5 / 4 : ℝ) * β))) :=
      isProbabilityMeasure_tiltedIccMeasure hab (fun r hr => by
        have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
        have hrpi : r < Real.pi := lt_of_le_of_lt hr.2 hb
        have h1 : HasDerivAt (fun x : ℝ => (((5 / 4 : ℝ) * β) / 2) * x ^ 2)
            ((((5 / 4 : ℝ) * β) / 2) * ((2 : ℕ) * r ^ (2 - 1) * 1)) r :=
          ((hasDerivAt_id r).pow 2).const_mul (((5 / 4 : ℝ) * β) / 2)
        exact (h1.add (hasDerivAt_haarJacPot hr0 hrpi)).continuousAt.continuousWithinAt)
    probVariance (tiltedIccMeasure a b (radialEffectivePot ((5 / 4 : ℝ) * β))) g ≤
      ((5 / 4 : ℝ) * β + 2 / 3)⁻¹ *
        ∫ r, (g' r) ^ 2 ∂(tiltedIccMeasure a b (radialEffectivePot ((5 / 4 : ℝ) * β))) :=
  radialEffective_brascampLieb_poincare_Icc ha hab hb (by positivity) hg' hg'_cont

/-- Exact edge count on the 3D spatial torus: `Fintype.card (spatialTorus3D L).Edge = 3 * L ^ 3`. -/
lemma card_spatialTorus3D_edge (L : ℕ) [NeZero L] :
    Fintype.card (spatialTorus3D L).Edge = 3 * L ^ 3 :=
  MathIR.YM.SU2UnitaryTraceChessboardEscape.spatialTorus3D_edge_card L

/-- **Strict Poincaré Constant Improvement (`(β + 2 / 3)⁻¹ < β⁻¹`):** -/
theorem inv_beta_add_two_thirds_lt_inv_beta {β : ℝ} (hβ : 0 < β) :
    (β + 2 / 3 : ℝ)⁻¹ < β⁻¹ := by
  rw [inv_lt_inv₀ (by linarith) hβ]
  linarith

/-- **Sharper Strict Poincaré Constant Improvement (`((5 / 4) β + 2 / 3)⁻¹ < ((5 / 4) β)⁻¹`):** -/
theorem inv_five_fourths_beta_add_two_thirds_lt {β : ℝ} (hβ : 0 < β) :
    ((5 / 4 : ℝ) * β + 2 / 3)⁻¹ < ((5 / 4 : ℝ) * β)⁻¹ := by
  rw [inv_lt_inv₀ (by linarith) (by positivity)]
  linarith

/-- **Strict Volume Blowup of the Earlier Holley–Stroock Haar Factor (`1 < (r₀ / sin r₀)^(6 L³)`):**
    For any `0 < r₀ < π` and `1 ≤ L`, the Holley–Stroock Haar factor
    `(r₀ / sin r₀)^(2 * |E|) = (r₀ / sin r₀)^(6 L³)` is strictly greater than `1`, so
    `(β + 2 / 3)⁻¹ < β⁻¹ < (r₀ / sin r₀)^(6 L³) / β`. -/
theorem haar_holleyStroock_blowup_gt_one {L : ℕ} [NeZero L] (hL : 1 ≤ L)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀_pi : r₀ < Real.pi) :
    1 < (r₀ / Real.sin r₀) ^ (2 * Fintype.card (spatialTorus3D L).Edge) ∧
      2 * Fintype.card (spatialTorus3D L).Edge = 6 * L ^ 3 := by
  have hcard : 2 * Fintype.card (spatialTorus3D L).Edge = 6 * L ^ 3 := by
    rw [card_spatialTorus3D_edge L]; ring
  have hsin : 0 < Real.sin r₀ := Real.sin_pos_of_pos_of_lt_pi hr₀ hr₀_pi
  have hgt1 : 1 < r₀ / Real.sin r₀ := by
    rw [one_lt_div hsin]
    exact Real.sin_lt hr₀
  have hexp_pos : 0 < 2 * Fintype.card (spatialTorus3D L).Edge := by
    rw [hcard]
    have hL3 : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hL
    omega
  exact ⟨one_lt_pow₀ hgt1 hexp_pos.ne', hcard⟩

/-- **Exact Contrast Between Volume-Uniform Effective-Potential Constant and Earlier
    Holley–Stroock Constant:**
    For ALL `L ≥ 2`, `0 < β`, `0 < r₀ < π`, and `0 ≤ Δ_BCH`:
    1. `(β + 2 / 3)⁻¹ < β⁻¹ < (r₀ / sin r₀)^(6 L³) / β`,
    2. `exp(2 Δ_BCH) / (β + 2 / 3) < (r₀ / sin r₀)^(6 L³) * exp(2 Δ_BCH) / β`,
    and the same strict inequalities hold with `(5 / 4) * β`. -/
theorem effective_poincare_const_strictly_better_than_holleyStroock
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {β r₀ Δ_BCH : ℝ}
    (hβ : 0 < β) (hr₀ : 0 < r₀) (hr₀_pi : r₀ < Real.pi) :
    (β + 2 / 3 : ℝ)⁻¹ < β⁻¹ ∧
      β⁻¹ < (r₀ / Real.sin r₀) ^ (6 * L ^ 3) / β ∧
      Real.exp (2 * Δ_BCH) / (β + 2 / 3) <
        (r₀ / Real.sin r₀) ^ (6 * L ^ 3) * Real.exp (2 * Δ_BCH) / β ∧
      ((5 / 4 : ℝ) * β + 2 / 3)⁻¹ < ((5 / 4 : ℝ) * β)⁻¹ ∧
      Real.exp (2 * Δ_BCH) / ((5 / 4 : ℝ) * β + 2 / 3) <
        (r₀ / Real.sin r₀) ^ (6 * L ^ 3) * Real.exp (2 * Δ_BCH) / ((5 / 4 : ℝ) * β) := by
  obtain ⟨hgt1, hcard⟩ := haar_holleyStroock_blowup_gt_one (by omega : 1 ≤ L) hr₀ hr₀_pi
  rw [hcard] at hgt1
  have h1 : (β + 2 / 3 : ℝ)⁻¹ < β⁻¹ := inv_beta_add_two_thirds_lt_inv_beta hβ
  have h2 : β⁻¹ < (r₀ / Real.sin r₀) ^ (6 * L ^ 3) / β := by
    rw [div_eq_mul_inv]
    calc β⁻¹ = 1 * β⁻¹ := (one_mul _).symm
      _ < (r₀ / Real.sin r₀) ^ (6 * L ^ 3) * β⁻¹ :=
        mul_lt_mul_of_pos_right hgt1 (inv_pos.mpr hβ)
  have hexp_pos : 0 < Real.exp (2 * Δ_BCH) := Real.exp_pos _
  have h3 : Real.exp (2 * Δ_BCH) / (β + 2 / 3) <
      (r₀ / Real.sin r₀) ^ (6 * L ^ 3) * Real.exp (2 * Δ_BCH) / β := by
    have hlt : (β + 2 / 3 : ℝ)⁻¹ < (r₀ / Real.sin r₀) ^ (6 * L ^ 3) * β⁻¹ := by
      have := h1.trans h2
      rwa [div_eq_mul_inv] at this
    calc Real.exp (2 * Δ_BCH) / (β + 2 / 3)
        = Real.exp (2 * Δ_BCH) * (β + 2 / 3 : ℝ)⁻¹ := div_eq_mul_inv _ _
      _ < Real.exp (2 * Δ_BCH) * ((r₀ / Real.sin r₀) ^ (6 * L ^ 3) * β⁻¹) :=
          mul_lt_mul_of_pos_left hlt hexp_pos
      _ = (r₀ / Real.sin r₀) ^ (6 * L ^ 3) * Real.exp (2 * Δ_BCH) / β := by
          rw [div_eq_mul_inv]; ring
  have h4 : ((5 / 4 : ℝ) * β + 2 / 3)⁻¹ < ((5 / 4 : ℝ) * β)⁻¹ :=
    inv_five_fourths_beta_add_two_thirds_lt hβ
  have h5 : Real.exp (2 * Δ_BCH) / ((5 / 4 : ℝ) * β + 2 / 3) <
      (r₀ / Real.sin r₀) ^ (6 * L ^ 3) * Real.exp (2 * Δ_BCH) / ((5 / 4 : ℝ) * β) := by
    have hβ54 : 0 < (5 / 4 : ℝ) * β := by positivity
    have hlt : ((5 / 4 : ℝ) * β + 2 / 3)⁻¹ <
        (r₀ / Real.sin r₀) ^ (6 * L ^ 3) * ((5 / 4 : ℝ) * β)⁻¹ :=
      h4.trans (by
        calc ((5 / 4 : ℝ) * β)⁻¹ = 1 * ((5 / 4 : ℝ) * β)⁻¹ := (one_mul _).symm
          _ < (r₀ / Real.sin r₀) ^ (6 * L ^ 3) * ((5 / 4 : ℝ) * β)⁻¹ :=
            mul_lt_mul_of_pos_right hgt1 (inv_pos.mpr hβ54))
    calc Real.exp (2 * Δ_BCH) / ((5 / 4 : ℝ) * β + 2 / 3)
        = Real.exp (2 * Δ_BCH) * ((5 / 4 : ℝ) * β + 2 / 3)⁻¹ := div_eq_mul_inv _ _
      _ < Real.exp (2 * Δ_BCH) *
            ((r₀ / Real.sin r₀) ^ (6 * L ^ 3) * ((5 / 4 : ℝ) * β)⁻¹) :=
          mul_lt_mul_of_pos_left hlt hexp_pos
      _ = (r₀ / Real.sin r₀) ^ (6 * L ^ 3) * Real.exp (2 * Δ_BCH) / ((5 / 4 : ℝ) * β) := by
          rw [div_eq_mul_inv]; ring
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Local a.e.-clamping helper for `reweightedMeasure` (keeps module independent of
    unbuilt downstream `.olean`s while reusing `holleyStroock_poincare_stability`). -/
private lemma reweightedMeasure_congr_ae_local {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ₀ : Measure Ω} {w₁ w₂ : Ω → ℝ} (h_ae : w₁ =ᵐ[μ₀] w₂) :
    reweightedMeasure μ₀ w₁ = reweightedMeasure μ₀ w₂ := by
  have hZ : ∫ ω, w₁ ω ∂μ₀ = ∫ ω, w₂ ω ∂μ₀ := integral_congr_ae h_ae
  have hd : (fun ω => ENNReal.ofReal (w₁ ω)) =ᵐ[μ₀] (fun ω => ENNReal.ofReal (w₂ ω)) :=
    h_ae.mono fun _ h => by dsimp only; rw [h]
  unfold reweightedMeasure
  rw [hZ, withDensity_congr_ae hd]

private lemma holleyStroock_poincare_stability_ae_local {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀]
    {w f G : Ω → ℝ} (hw_meas : Measurable w)
    {m M C₀ : ℝ} (hm : 0 < m) (hC₀ : 0 ≤ C₀)
    (hw_lo : ∀ᵐ ω ∂μ₀, m ≤ w ω) (hw_hi : ∀ᵐ ω ∂μ₀, w ω ≤ M)
    (hf₀ : MemLp f 2 μ₀) (hG_nn : ∀ ω, 0 ≤ G ω) (hG_int : Integrable G μ₀)
    (hpoinc₀ : centeredVar μ₀ f ≤ C₀ * ∫ ω, G ω ∂μ₀) :
    centeredVar (reweightedMeasure μ₀ w) f ≤
      (M / m) * C₀ * ∫ ω, G ω ∂(reweightedMeasure μ₀ w) := by
  let wc : Ω → ℝ := fun ω => max m (min M (w ω))
  have hwc_ae : w =ᵐ[μ₀] wc := by
    filter_upwards [hw_lo, hw_hi] with ω hlo hhi
    simp only [wc, min_eq_right hhi, max_eq_right hlo]
  have hwc_meas : Measurable wc :=
    measurable_const.max (measurable_const.min hw_meas)
  have hmM : m ≤ M := by
    rcases (hw_lo.and hw_hi).exists with ⟨ω, h1, h2⟩
    exact h1.trans h2
  have hwc_lo : ∀ ω, m ≤ wc ω := fun ω => le_max_left _ _
  have hwc_hi : ∀ ω, wc ω ≤ M := fun ω => max_le hmM (min_le_left _ _)
  rw [reweightedMeasure_congr_ae_local hwc_ae]
  exact holleyStroock_poincare_stability μ₀ hwc_meas hm hC₀ hwc_lo hwc_hi hf₀ hG_nn hG_int hpoinc₀

/-- **Volume-Uniform Log-Concave Chart Poincaré Transfer (BCH-Only Perturbation, ZERO Haar Blowup):**
    Given ANY uniformly log-concave effective-potential probability measure `μ_eff` on
    `Fin (3 * Fintype.card (spatialTorus3D L).Edge) → ℝ` (absorbing `S_quad + ∑_e φ₀(‖X_e‖)`)
    satisfying the volume-uniform Brascamp–Lieb Poincaré inequality with constant `κ_eff⁻¹`
    (e.g., `κ_eff = β + 2 / 3` or `κ_eff = (5 / 4) * β + 2 / 3` from Section 2),
    reweighting `μ_eff` by ONLY the BCH remainder `w_BCH(x) = exp(-(S_pin x - S_quad x))`
    with `|S_pin x - S_quad x| ≤ Δ_BCH` `μ_eff`-almost everywhere satisfies:
    `centeredVar μ_chart f ≤ (exp (2 * Δ_BCH) / κ_eff) * ∫ x, euclidGradSq f x ∂μ_chart`
    — completely eliminating the `(r₀ / sin r₀)^(6 L³)` Haar volume blowup. -/
theorem effectiveChart_bch_poincare_no_haar_blowup {L : ℕ} [NeZero L]
    (μ_eff : Measure (Fin (3 * Fintype.card (spatialTorus3D L).Edge) → ℝ))
    [IsProbabilityMeasure μ_eff]
    {κ_eff Δ_BCH : ℝ} (hκ : 0 < κ_eff)
    {S_pin S_quad : (Fin (3 * Fintype.card (spatialTorus3D L).Edge) → ℝ) → ℝ}
    (hSpin_meas : Measurable S_pin) (hSquad_meas : Measurable S_quad)
    (hBCH : ∀ᵐ x ∂μ_eff, |S_pin x - S_quad x| ≤ Δ_BCH)
    {f : (Fin (3 * Fintype.card (spatialTorus3D L).Edge) → ℝ) → ℝ}
    (hf₀ : MemLp f 2 μ_eff) (hG_int : Integrable (euclidGradSq f) μ_eff)
    (hBL : centeredVar μ_eff f ≤ κ_eff⁻¹ * ∫ x, euclidGradSq f x ∂μ_eff) :
    let w_BCH : (Fin (3 * Fintype.card (spatialTorus3D L).Edge) → ℝ) → ℝ :=
      fun x => Real.exp (-(S_pin x - S_quad x))
    let μ_chart := reweightedMeasure μ_eff w_BCH
    centeredVar μ_chart f ≤
      (Real.exp (2 * Δ_BCH) / κ_eff) * ∫ x, euclidGradSq f x ∂μ_chart := by
  intro w_BCH μ_chart
  have hw_meas : Measurable w_BCH :=
    Real.continuous_exp.measurable.comp (hSpin_meas.sub hSquad_meas).neg
  have hm_pos : 0 < Real.exp (-Δ_BCH) := Real.exp_pos _
  have hw_lo : ∀ᵐ x ∂μ_eff, Real.exp (-Δ_BCH) ≤ w_BCH x := by
    filter_upwards [hBCH] with x hx
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp hx).2]
  have hw_hi : ∀ᵐ x ∂μ_eff, w_BCH x ≤ Real.exp Δ_BCH := by
    filter_upwards [hBCH] with x hx
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp hx).1]
  have hG_nn : ∀ x, 0 ≤ euclidGradSq f x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hhs := holleyStroock_poincare_stability_ae_local μ_eff hw_meas hm_pos (inv_nonneg.mpr hκ.le)
    hw_lo hw_hi hf₀ hG_nn hG_int hBL
  have hcoeff : (Real.exp Δ_BCH / Real.exp (-Δ_BCH)) * κ_eff⁻¹ =
      Real.exp (2 * Δ_BCH) / κ_eff := by
    rw [← Real.exp_sub, div_eq_mul_inv]
    congr 2; ring
  rwa [hcoeff] at hhs

/-- Specialization of `effectiveChart_bch_poincare_no_haar_blowup` to the volume-uniform
    effective Hessian floor `κ_eff = β + 2 / 3` (with `0 < β`), proving both the
    Haar-blowup-free Poincaré bound and its strict improvement over the Holley–Stroock
    `(r₀ / sin r₀)^(6 L³) * exp(2 Δ_BCH) / β` bound. -/
theorem effectiveChart_bch_poincare_beta_add_two_thirds {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (μ_eff : Measure (Fin (3 * Fintype.card (spatialTorus3D L).Edge) → ℝ))
    [IsProbabilityMeasure μ_eff]
    {β r₀ Δ_BCH : ℝ} (hβ : 0 < β) (hr₀ : 0 < r₀) (hr₀_pi : r₀ < Real.pi)
    {S_pin S_quad : (Fin (3 * Fintype.card (spatialTorus3D L).Edge) → ℝ) → ℝ}
    (hSpin_meas : Measurable S_pin) (hSquad_meas : Measurable S_quad)
    (hBCH : ∀ᵐ x ∂μ_eff, |S_pin x - S_quad x| ≤ Δ_BCH)
    {f : (Fin (3 * Fintype.card (spatialTorus3D L).Edge) → ℝ) → ℝ}
    (hf₀ : MemLp f 2 μ_eff) (hG_int : Integrable (euclidGradSq f) μ_eff)
    (hBL : centeredVar μ_eff f ≤ (β + 2 / 3 : ℝ)⁻¹ * ∫ x, euclidGradSq f x ∂μ_eff) :
    let w_BCH : (Fin (3 * Fintype.card (spatialTorus3D L).Edge) → ℝ) → ℝ :=
      fun x => Real.exp (-(S_pin x - S_quad x))
    let μ_chart := reweightedMeasure μ_eff w_BCH
    centeredVar μ_chart f ≤
        (Real.exp (2 * Δ_BCH) / (β + 2 / 3)) * ∫ x, euclidGradSq f x ∂μ_chart ∧
      Real.exp (2 * Δ_BCH) / (β + 2 / 3) <
        (r₀ / Real.sin r₀) ^ (6 * L ^ 3) * Real.exp (2 * Δ_BCH) / β :=
  ⟨effectiveChart_bch_poincare_no_haar_blowup μ_eff (by linarith)
      hSpin_meas hSquad_meas hBCH hf₀ hG_int hBL,
    (effective_poincare_const_strictly_better_than_holleyStroock hL hβ hr₀ hr₀_pi).2.2.1⟩

/-- Sharper specialization to `κ_eff = (5 / 4) * β + 2 / 3` on `pinnedSmallFieldCollar`. -/
theorem effectiveChart_bch_poincare_five_fourths_beta_add_two_thirds {L : ℕ} [NeZero L]
    (hL : 2 ≤ L)
    (μ_eff : Measure (Fin (3 * Fintype.card (spatialTorus3D L).Edge) → ℝ))
    [IsProbabilityMeasure μ_eff]
    {β r₀ Δ_BCH : ℝ} (hβ : 0 < β) (hr₀ : 0 < r₀) (hr₀_pi : r₀ < Real.pi)
    {S_pin S_quad : (Fin (3 * Fintype.card (spatialTorus3D L).Edge) → ℝ) → ℝ}
    (hSpin_meas : Measurable S_pin) (hSquad_meas : Measurable S_quad)
    (hBCH : ∀ᵐ x ∂μ_eff, |S_pin x - S_quad x| ≤ Δ_BCH)
    {f : (Fin (3 * Fintype.card (spatialTorus3D L).Edge) → ℝ) → ℝ}
    (hf₀ : MemLp f 2 μ_eff) (hG_int : Integrable (euclidGradSq f) μ_eff)
    (hBL : centeredVar μ_eff f ≤ ((5 / 4 : ℝ) * β + 2 / 3)⁻¹ * ∫ x, euclidGradSq f x ∂μ_eff) :
    let w_BCH : (Fin (3 * Fintype.card (spatialTorus3D L).Edge) → ℝ) → ℝ :=
      fun x => Real.exp (-(S_pin x - S_quad x))
    let μ_chart := reweightedMeasure μ_eff w_BCH
    centeredVar μ_chart f ≤
        (Real.exp (2 * Δ_BCH) / ((5 / 4 : ℝ) * β + 2 / 3)) * ∫ x, euclidGradSq f x ∂μ_chart ∧
      Real.exp (2 * Δ_BCH) / ((5 / 4 : ℝ) * β + 2 / 3) <
        (r₀ / Real.sin r₀) ^ (6 * L ^ 3) * Real.exp (2 * Δ_BCH) / ((5 / 4 : ℝ) * β) :=
  ⟨effectiveChart_bch_poincare_no_haar_blowup μ_eff (by linarith)
      hSpin_meas hSquad_meas hBCH hf₀ hG_int hBL,
    (effective_poincare_const_strictly_better_than_holleyStroock hL hβ hr₀ hr₀_pi).2.2.2.2⟩

end VolumeUniformLogConcavePoincare

end
end MathIR.YM.SU2VolumeUniformHaarJacobianConvexity
