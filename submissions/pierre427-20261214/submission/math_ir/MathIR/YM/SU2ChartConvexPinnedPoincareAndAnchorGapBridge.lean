/-
  MathIR/YM/SU2ChartConvexPinnedPoincareAndAnchorGapBridge.lean
  -------------------------------------------------------------
  Gap 2: Euclidean Lie-Algebra Chart Convexity, Exact `S³` Haar-Jacobian Holley–Stroock
  Poincaré Stability (Bypassing Geodesic Non-Convexity), and Two-Anchor Conditional-Mean
  Variance Reduction on Actual `threeSliceLaw E` (2026-12-03, Lean 4.32.0):

  Targets the Gap 2 cross-check obligations following the geodesic non-convexity obstruction
  on `S³` (`b0d0011c2`):

  1. **Section 1 — Euclidean Lie-Algebra Chart Convexity & Exact Holley–Stroock /
     Bounded-Density-Ratio Poincaré Stability:**
     - `convex_vec3ClosedBall` & `convex_chartSmallFieldBall`: the Euclidean Lie-algebra
       small-field ball `B(0, r₀) ⊂ ℝ³ ≅ su(2)` and its multi-link product on
       `(spatialTorus3D L).Edge → Vec3` ARE convex in Euclidean coordinates, bypassing the
       geodesic non-convexity of `pinnedSmallFieldCollar` on `S³`.
     - `su2Exp_defect_le_half_normSq`: connects the Euclidean chart ball `‖X‖ ≤ r₀` directly
       to the Wilson link defect `1 - halfReTr (su2Exp X 1) ≤ ‖X‖² / 2`.
     - `integral_sq_sub_eq_centeredVar_add_sq` & `centeredVar_le_integral_sq_sub`: exact
       variational characterization of variance `Var_μ(f) ≤ ∫ (f - c)² dμ` on any
       probability space.
     - `holleyStroock_poincare_stability` & `holleyStroock_poincare_of_integral_density`:
       exact Holley–Stroock / bounded-density-ratio Poincaré stability theorem: if `μ₀`
       satisfies `Var_{μ₀}(f) ≤ C₀ * E_{μ₀}[G]` and `dμ/dμ₀ = w / Z` with `0 < m ≤ w ≤ M`,
       then `Var_μ(f) ≤ (M / m) * C₀ * E_μ[G]` (exact factor `M / m`, zero convexity of
       `log w` required).
     - `s3HaarJac_ratio_le_exact` & `s3HaarJac_ratio_le_rational`: reusing `s3HaarJac` and
       `s3_haar_jacobian_bounds` from `SU24DBlockNonGaussianRemainder`, proves that on
       `0 ≤ r ≤ r₀ ≤ π / 2`, `0 < s3HaarJac r₀ ≤ s3HaarJac r ≤ 1` with exact density ratio
       `M / m = (r₀ / sin r₀)²`, and for `r₀ ≤ 1 / 2`, `M / m ≤ 12 / 11 ≤ 9 / 8`.
     - `su2_chart_holleyStroock_poincare`, `su2_chart_holleyStroock_poincare_half`, and
       `su2_chart_multiLink_holleyStroock_poincare`: exact chart-level inner pinned Poincaré
       stability under the `S³` Haar Jacobian on `B(0, r₀)` (single-link and finite-block
       multi-link).

  2. **Section 2 — Exact Two-Anchor Conditional-Mean Variance Reduction & `O(a)`
     Anchor-Covariance Criterion on Actual `threeSliceLaw E`:**
     - `inner_pinned_residual_split_smallField_largeField` &
       `inner_pinned_largeField_tail_le_sq_mul_measure`: exact small-field / large-field
       event split `G ⊔ Gᶜ` of the inner pinned residual `E[(f - E[f | U_-, U_+, B])²]`.
     - `anchor_refresh_projection_identity` & `anchor_refresh_var_le_of_cauchySchwarz`:
       exact `L²`-projection identity `E[g²] = E[(f - E[f | B]) * g]` for
       `g = E[f | U_-, U_+, B] - E[f | B]` and Cauchy–Schwarz / Young reduction converting
       an `O(a)` anchor-correlation bound into `E[g²] ≤ C_anc * E_dir + ε_anc * Var_π(f)`.
     - `wilson_threeSlice_chart_twoAnchor_block_coercivity`,
       `wilson_threeSlice_chart_twoAnchor_total_coercivity`, and
       `wilson_threeSlice_chart_twoAnchor_coarseCentered_coercivity`: using
       `SU2LowEnergyMultiscaleCoercivity.wilson_threeSlice_twoAnchor_total_variance`, proves
       that whenever the anchor-refresh variance satisfies
       `E[(E[f | U_-, U_+, B] - E[f | B])²] ≤ C_anc * E_dir + ε_anc * Var_π(f)` AND the
       inner pinned residual splits into a chart-level Poincaré bound `C_chart * E_dir` on
       `G` plus a large-field bound `C_LF * E_dir + η_LF * Var_π(f)` on `Gᶜ` with
       `ε_anc + η_LF < 1`, the actual three-slice Wilson law satisfies the explicit
       closed-form coercivity bound
       `Var_π(f) ≤ ((C_chart + C_LF + C_anc) / (1 - ε_anc - η_LF)) * E_dir + (1 / (1 - ε_anc - η_LF)) * Var(E[f(U₀) | B])`
       with zero geodesic-convexity hypothesis.

  Status: exploratory_research (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only,
  zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `native_decide`,
  zero `implemented_by`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

  classification: derived_lemma (Euclidean Lie-algebra chart convexity, exact Holley-Stroock
    bounded-density-ratio Poincare stability, exact S^3 Haar-Jacobian chart Poincare bounds,
    and two-anchor small-field/large-field conditional-mean variance reduction on actual
    three-slice 4D SU(2) Wilson laws).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT prove the Euclidean Bakry–Émery / Brascamp–Lieb Poincaré bound `C₀` for the full
    coupled multi-link chart potential on all of `spatialTorus3D L` (including the large-field
    tail outside `B(0, r₀)` and boundary-matching across chart domains); naive multi-link
    Holley–Stroock without quadratic-curvature absorption scales exponentially in the number
    of links, so volume-uniform control requires local block tensorization or log-concave
    absorption of the `-r²/3` Haar curvature term.
  - Does NOT prove the weak-coupling non-Abelian `O(a)` anchor-covariance bound `h_anc`
    (`C_anc`, `ε_anc`) on `threeSliceLaw E` at `β ≫ 1` (remains an explicit input hypothesis).
  - Does NOT prove the large-field complement probability/energy bound `h_LF` (`C_LF`, `η_LF`)
    uniformly in `(L, β)` on `threeSliceLaw E`.
  - Does NOT construct the continuum 4D `SU(2)` Yang–Mills theory or prove the mass gap
    (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU24DBlockNonGaussianRemainderBridge
import MathIR.YM.SU2TwoNeighborPinnedHessianConvexityBridge
import MathIR.YM.SU2LowEnergyMultiscaleCoercivityBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU24DBlockNonGaussianRemainder
open MathIR.YM.SU2TwoNeighborPinnedHessianConvexity
open MathIR.YM.SU2LowEnergyMultiscaleCoercivity

namespace MathIR.YM.SU2ChartConvexPinnedPoincareAndAnchorGap

noncomputable section

-- ============================================================================
-- Section 1: Euclidean Lie-Algebra Chart Convexity & Exact S³ Haar-Jacobian
--            Holley–Stroock Poincaré Stability
-- ============================================================================

section ChartConvexityAndHolleyStroock

/-- Euclidean small-field closed ball `B(0, r₀) ⊂ ℝ³ ≅ su(2)` in Lie-algebra chart coordinates. -/
def vec3ClosedBall (r₀ : ℝ) : Set Vec3 :=
  {X : Vec3 | vec3Norm X ≤ r₀}

/-- Product Euclidean small-field chart ball on all spatial links of `spatialTorus3D L`. -/
def chartSmallFieldBall (L : ℕ) [NeZero L] (r₀ : ℝ) : Set ((spatialTorus3D L).Edge → Vec3) :=
  {X | ∀ e : (spatialTorus3D L).Edge, vec3Norm (X e) ≤ r₀}

/-- Exact expansion of `vec3NormSq (a • X + b • Y)`. -/
lemma vec3NormSq_linear_comb (a b : ℝ) (X Y : Vec3) :
    vec3NormSq (a • X + b • Y) =
      a ^ 2 * vec3NormSq X + 2 * a * b * vec3Dot X Y + b ^ 2 * vec3NormSq Y := by
  unfold vec3NormSq vec3Dot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Triangle inequality for `vec3Norm` on nonnegative linear combinations. -/
lemma vec3Norm_linear_comb_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (X Y : Vec3) :
    vec3Norm (a • X + b • Y) ≤ a * vec3Norm X + b * vec3Norm Y := by
  have hdot : vec3Dot X Y ≤ vec3Norm X * vec3Norm Y := (le_abs_self _).trans (abs_vec3Dot_le X Y)
  have hsq : vec3NormSq (a • X + b • Y) ≤ (a * vec3Norm X + b * vec3Norm Y) ^ 2 := by
    rw [vec3NormSq_linear_comb]
    have hX : vec3Norm X ^ 2 = vec3NormSq X := vec3Norm_sq X
    have hY : vec3Norm Y ^ 2 = vec3NormSq Y := vec3Norm_sq Y
    have hcross : 2 * a * b * vec3Dot X Y ≤ 2 * a * b * (vec3Norm X * vec3Norm Y) :=
      mul_le_mul_of_nonneg_left hdot (by positivity)
    nlinarith
  have hnn : 0 ≤ a * vec3Norm X + b * vec3Norm Y :=
    add_nonneg (mul_nonneg ha (vec3Norm_nonneg X)) (mul_nonneg hb (vec3Norm_nonneg Y))
  calc vec3Norm (a • X + b • Y) = Real.sqrt (vec3NormSq (a • X + b • Y)) := rfl
    _ ≤ Real.sqrt ((a * vec3Norm X + b * vec3Norm Y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = a * vec3Norm X + b * vec3Norm Y := Real.sqrt_sq hnn

/-- **Euclidean Convexity of the Lie-Algebra Small-Field Ball `B(0, r₀) ⊂ su(2)`:**
    Unlike the geodesic small-field collar on `S³` (`b0d0011c2`), the Euclidean Lie-algebra
    chart ball `{X : Vec3 | ‖X‖ ≤ r₀}` is strictly convex in `ℝ³`. -/
theorem convex_vec3ClosedBall (r₀ : ℝ) : Convex ℝ (vec3ClosedBall r₀) := by
  intro X hX Y hY a b ha hb hab
  change vec3Norm (a • X + b • Y) ≤ r₀
  calc vec3Norm (a • X + b • Y)
      ≤ a * vec3Norm X + b * vec3Norm Y := vec3Norm_linear_comb_le ha hb X Y
    _ ≤ a * r₀ + b * r₀ := add_le_add (mul_le_mul_of_nonneg_left hX ha)
        (mul_le_mul_of_nonneg_left hY hb)
    _ = (a + b) * r₀ := by ring
    _ = r₀ := by rw [hab, one_mul]

/-- **Euclidean Convexity of the Multi-Link Product Small-Field Chart Ball on `spatialTorus3D L`:** -/
theorem convex_chartSmallFieldBall (L : ℕ) [NeZero L] (r₀ : ℝ) :
    Convex ℝ (chartSmallFieldBall L r₀) := by
  intro X hX Y hY a b ha hb hab e
  change vec3Norm (a • X e + b • Y e) ≤ r₀
  exact convex_vec3ClosedBall r₀ (hX e) (hY e) ha hb hab

/-- Exact link-defect control from Euclidean chart radius:
    `1 - halfReTr (su2Exp X 1) = 1 - cos ‖X‖ ≤ ‖X‖² / 2`. -/
theorem su2Exp_defect_le_half_normSq (X : Vec3) :
    1 - halfReTr (su2Exp X 1) ≤ vec3NormSq X / 2 := by
  have h0 : halfReTr (su2Exp X 1) = Real.cos (vec3Norm X) := by
    rw [halfReTr_eq_coord0]
    change (su2ToS3 (su2Exp X 1)).1 0 = Real.cos (vec3Norm X)
    rw [su2ToS3_su2Exp]
    simp [su2ExpS3]
  rw [h0]
  have hcos : 1 - (vec3Norm X) ^ 2 / 2 ≤ Real.cos (vec3Norm X) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := vec3Norm X)
    exact h
  rw [vec3Norm_sq X] at hcos
  linarith

-- ---- Variational Characterization of Variance & Holley–Stroock Stability ----

/-- **Exact Parallel-Axis / Variational Variance Identity:**
    For any probability measure `μ`, `f ∈ L²(μ)`, and any shift `c : ℝ`:
    `∫ ω, (f ω - c)² dμ = centeredVar μ f + (∫ ω, f ω dμ - c)²`. -/
theorem integral_sq_sub_eq_centeredVar_add_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    ∫ ω, (f ω - c) ^ 2 ∂μ = centeredVar μ f + ((∫ ω, f ω ∂μ) - c) ^ 2 := by
  set m := ∫ ω, f ω ∂μ
  have h1 : Integrable f μ := hf.integrable one_le_two
  have h2 : Integrable (fun ω => (f ω - m) ^ 2) μ := (hf.sub (memLp_const m)).integrable_sq
  have hcross : Integrable (fun ω => 2 * (m - c) * (f ω - m)) μ :=
    (h1.sub (integrable_const m)).const_mul (2 * (m - c))
  have hconst : Integrable (fun _ : Ω => (m - c) ^ 2) μ := integrable_const _
  have h2c : Integrable (fun ω => (f ω - m) ^ 2 + 2 * (m - c) * (f ω - m)) μ := h2.add hcross
  have hexpand : (fun ω => (f ω - c) ^ 2) =
      fun ω => ((f ω - m) ^ 2 + 2 * (m - c) * (f ω - m)) + (m - c) ^ 2 := by
    funext ω; ring
  rw [hexpand, integral_add h2c hconst, integral_add h2 hcross]
  have hzero : ∫ ω, 2 * (m - c) * (f ω - m) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub h1 (integrable_const m), integral_const]
    simp [m]
  have hc : ∫ _ : Ω, (m - c) ^ 2 ∂μ = (m - c) ^ 2 := by simp
  unfold centeredVar
  rw [hzero, hc, add_zero]

/-- **Variational Upper Bound on Variance:**
    `centeredVar μ f ≤ ∫ ω, (f ω - c)² dμ` for every `c : ℝ`. -/
theorem centeredVar_le_integral_sq_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    centeredVar μ f ≤ ∫ ω, (f ω - c) ^ 2 ∂μ := by
  rw [integral_sq_sub_eq_centeredVar_add_sq μ hf c]
  linarith [sq_nonneg ((∫ ω, f ω ∂μ) - c)]

/-- Normalized reweighted measure `dμ / dμ₀ = w / Z` where `Z = ∫ ω, w ω ∂μ₀`. -/
def reweightedMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ₀ : Measure Ω) (w : Ω → ℝ) : Measure Ω :=
  (ENNReal.ofReal (∫ ω, w ω ∂μ₀))⁻¹ • μ₀.withDensity (fun ω => ENNReal.ofReal (w ω))

/-- Normalization constant `Z = ∫ w dμ₀` is bounded in `[m, M]` when `0 < m ≤ w ≤ M`. -/
lemma integral_weight_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀]
    {w : Ω → ℝ} (hw_meas : Measurable w) {m M : ℝ}
    (hm : 0 < m) (hw_lo : ∀ ω, m ≤ w ω) (hw_hi : ∀ ω, w ω ≤ M) :
    Integrable w μ₀ ∧ m ≤ ∫ ω, w ω ∂μ₀ ∧ ∫ ω, w ω ∂μ₀ ≤ M := by
  have hw_int : Integrable w μ₀ := by
    refine Integrable.of_bound hw_meas.aestronglyMeasurable M (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hm.le.trans (hw_lo ω))]
    exact hw_hi ω
  have hlo : m ≤ ∫ ω, w ω ∂μ₀ := by
    have h := integral_mono (integrable_const m) hw_int hw_lo
    simpa using h
  have hhi : ∫ ω, w ω ∂μ₀ ≤ M := by
    have h := integral_mono hw_int (integrable_const M) hw_hi
    simpa using h
  exact ⟨hw_int, hlo, hhi⟩

/-- `reweightedMeasure μ₀ w` is a probability measure whenever `0 < m ≤ w ≤ M`. -/
lemma isProbabilityMeasure_reweightedMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀]
    {w : Ω → ℝ} (hw_meas : Measurable w) {m M : ℝ}
    (hm : 0 < m) (hw_lo : ∀ ω, m ≤ w ω) (hw_hi : ∀ ω, w ω ≤ M) :
    IsProbabilityMeasure (reweightedMeasure μ₀ w) := by
  obtain ⟨hw_int, hZ_lo, _⟩ := integral_weight_bounds μ₀ hw_meas hm hw_lo hw_hi
  have hZ_pos : 0 < ∫ ω, w ω ∂μ₀ := lt_of_lt_of_le hm hZ_lo
  constructor
  unfold reweightedMeasure
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hlint : ∫⁻ ω, ENNReal.ofReal (w ω) ∂μ₀ = ENNReal.ofReal (∫ ω, w ω ∂μ₀) :=
    (ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall fun ω =>
      hm.le.trans (hw_lo ω))).symm
  rw [hlint, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ_pos).ne' ENNReal.ofReal_ne_top]

/-- Exact expectation formula under `reweightedMeasure μ₀ w`:
    `∫ g dμ = Z⁻¹ * ∫ (w * g) dμ₀`. -/
lemma integral_reweightedMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀]
    {w : Ω → ℝ} (hw_meas : Measurable w) {m M : ℝ}
    (hm : 0 < m) (hw_lo : ∀ ω, m ≤ w ω) (hw_hi : ∀ ω, w ω ≤ M)
    (g : Ω → ℝ) :
    ∫ ω, g ω ∂(reweightedMeasure μ₀ w) =
      (∫ ω, w ω ∂μ₀)⁻¹ * ∫ ω, w ω * g ω ∂μ₀ := by
  obtain ⟨_, hZ_lo, _⟩ := integral_weight_bounds μ₀ hw_meas hm hw_lo hw_hi
  have hZ_pos : 0 < ∫ ω, w ω ∂μ₀ := lt_of_lt_of_le hm hZ_lo
  unfold reweightedMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ_pos.le, smul_eq_mul]
  congr 1
  rw [integral_withDensity_eq_integral_toReal_smul (hw_meas.ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hm.le.trans (hw_lo ω)), smul_eq_mul]

/-- `MemLp f 2 μ₀` transfers directly to `MemLp f 2 (reweightedMeasure μ₀ w)` when `0 < m ≤ w ≤ M`. -/
lemma memLp_reweightedMeasure_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀]
    {w : Ω → ℝ} (hw_meas : Measurable w) {m M : ℝ}
    (hm : 0 < m) (hw_lo : ∀ ω, m ≤ w ω) (hw_hi : ∀ ω, w ω ≤ M)
    {f : Ω → ℝ} (hf : MemLp f 2 μ₀) :
    MemLp f 2 (reweightedMeasure μ₀ w) := by
  obtain ⟨_, hZ_lo, hZ_hi⟩ := integral_weight_bounds μ₀ hw_meas hm hw_lo hw_hi
  have hZ_pos : 0 < ∫ ω, w ω ∂μ₀ := lt_of_lt_of_le hm hZ_lo
  have hM_pos : 0 < M := lt_of_lt_of_le hm (hZ_lo.trans hZ_hi)
  have hle_meas : reweightedMeasure μ₀ w ≤ ENNReal.ofReal (M / ∫ ω, w ω ∂μ₀) • μ₀ := by
    refine Measure.le_iff.mpr fun s hs => ?_
    unfold reweightedMeasure
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      withDensity_apply _ hs]
    have h1 : ∫⁻ ω in s, ENNReal.ofReal (w ω) ∂μ₀ ≤ ∫⁻ _ in s, ENNReal.ofReal M ∂μ₀ :=
      lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hw_hi ω)
    rw [setLIntegral_const] at h1
    calc (ENNReal.ofReal (∫ ω, w ω ∂μ₀))⁻¹ * ∫⁻ ω in s, ENNReal.ofReal (w ω) ∂μ₀
        ≤ (ENNReal.ofReal (∫ ω, w ω ∂μ₀))⁻¹ * (ENNReal.ofReal M * μ₀ s) :=
          mul_le_mul_right h1 _
      _ = (ENNReal.ofReal M * (ENNReal.ofReal (∫ ω, w ω ∂μ₀))⁻¹) * μ₀ s := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal (∫ ω, w ω ∂μ₀))⁻¹ (ENNReal.ofReal M)]
      _ = ENNReal.ofReal (M / ∫ ω, w ω ∂μ₀) * μ₀ s := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul hM_pos.le,
            ENNReal.ofReal_inv_of_pos hZ_pos]
  exact (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hle_meas

/-- **General Holley–Stroock / Bounded-Density-Ratio Poincaré Stability (Measure-Agnostic Form):**
    If `μ₀` and `μ` are probability measures related by `∫ g dμ = Z⁻¹ * ∫ (w * g) dμ₀` with
    `0 < m ≤ w ω ≤ M` (`0 < Z`), and `μ₀` satisfies the Poincaré inequality
    `centeredVar μ₀ f ≤ C₀ * ∫ G dμ₀` (`0 ≤ C₀`, `0 ≤ G`), then `μ` satisfies:
    `centeredVar μ f ≤ (M / m) * C₀ * ∫ G dμ`
    with the exact factor `M / m` and ZERO convexity assumption on `log w`. -/
theorem holleyStroock_poincare_of_integral_density {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ₀ μ : Measure Ω) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    {w f G : Ω → ℝ} {m M Z C₀ : ℝ}
    (hm : 0 < m) (hZ : 0 < Z) (hC₀ : 0 ≤ C₀)
    (hw_lo : ∀ ω, m ≤ w ω) (hw_hi : ∀ ω, w ω ≤ M)
    (hf₀ : MemLp f 2 μ₀) (hf : MemLp f 2 μ)
    (hG_nn : ∀ ω, 0 ≤ G ω) (hG_int : Integrable G μ₀)
    (hG_wint : Integrable (fun ω => w ω * G ω) μ₀)
    (hf_wint : Integrable (fun ω => w ω * (f ω - ∫ x, f x ∂μ₀) ^ 2) μ₀)
    (h_dens_sq : ∫ ω, (f ω - ∫ x, f x ∂μ₀) ^ 2 ∂μ =
      Z⁻¹ * ∫ ω, w ω * (f ω - ∫ x, f x ∂μ₀) ^ 2 ∂μ₀)
    (h_dens_G : ∫ ω, G ω ∂μ = Z⁻¹ * ∫ ω, w ω * G ω ∂μ₀)
    (hpoinc₀ : centeredVar μ₀ f ≤ C₀ * ∫ ω, G ω ∂μ₀) :
    centeredVar μ f ≤ (M / m) * C₀ * ∫ ω, G ω ∂μ := by
  set c₀ := ∫ x, f x ∂μ₀
  have hM_pos : 0 < M := lt_of_lt_of_le hm (by
    -- Wait: if `Ω` were empty, `IsProbabilityMeasure μ₀` is impossible!
    have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure μ₀
    exact (hw_lo (Classical.choice hne)).trans (hw_hi (Classical.choice hne)))
  have hsq_int₀ : Integrable (fun ω => (f ω - c₀) ^ 2) μ₀ :=
    (hf₀.sub (memLp_const c₀)).integrable_sq
  have hvar_step : centeredVar μ f ≤ (M / Z) * centeredVar μ₀ f := by
    have h1 : centeredVar μ f ≤ ∫ ω, (f ω - c₀) ^ 2 ∂μ :=
      centeredVar_le_integral_sq_sub μ hf c₀
    have h2 : ∫ ω, w ω * (f ω - c₀) ^ 2 ∂μ₀ ≤ ∫ ω, M * (f ω - c₀) ^ 2 ∂μ₀ :=
      integral_mono hf_wint (hsq_int₀.const_mul M) fun ω =>
        mul_le_mul_of_nonneg_right (hw_hi ω) (sq_nonneg _)
    rw [integral_const_mul] at h2
    have h3 : Z⁻¹ * ∫ ω, w ω * (f ω - c₀) ^ 2 ∂μ₀ ≤ Z⁻¹ * (M * ∫ ω, (f ω - c₀) ^ 2 ∂μ₀) :=
      mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hZ.le)
    have h4 : Z⁻¹ * (M * ∫ ω, (f ω - c₀) ^ 2 ∂μ₀) = (M / Z) * centeredVar μ₀ f := by
      unfold centeredVar; ring
    linarith
  have hG_step : ∫ ω, G ω ∂μ₀ ≤ (Z / m) * ∫ ω, G ω ∂μ := by
    have h1 : ∫ ω, m * G ω ∂μ₀ ≤ ∫ ω, w ω * G ω ∂μ₀ :=
      integral_mono (hG_int.const_mul m) hG_wint fun ω =>
        mul_le_mul_of_nonneg_right (hw_lo ω) (hG_nn ω)
    rw [integral_const_mul] at h1
    have h2 : ∫ ω, w ω * G ω ∂μ₀ = Z * ∫ ω, G ω ∂μ := by
      rw [h_dens_G, ← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]
    rw [h2] at h1
    have h3 : m * ∫ ω, G ω ∂μ₀ ≤ Z * ∫ ω, G ω ∂μ := h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith
  have hMZ_nn : 0 ≤ M / Z := div_nonneg hM_pos.le hZ.le
  calc centeredVar μ f
      ≤ (M / Z) * centeredVar μ₀ f := hvar_step
    _ ≤ (M / Z) * (C₀ * ∫ ω, G ω ∂μ₀) := mul_le_mul_of_nonneg_left hpoinc₀ hMZ_nn
    _ ≤ (M / Z) * (C₀ * ((Z / m) * ∫ ω, G ω ∂μ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG_step hC₀) hMZ_nn
    _ = (M / m) * C₀ * ∫ ω, G ω ∂μ := by field_simp [hZ.ne', hm.ne']

/-- **General Holley–Stroock / Bounded-Density-Ratio Poincaré Stability Theorem on
    `reweightedMeasure μ₀ w`:**
    Given any probability measure `μ₀`, measurable weight `w` with `0 < m ≤ w ω ≤ M`,
    `f ∈ L²(μ₀)`, and nonnegative integrable energy density `G` with
    `centeredVar μ₀ f ≤ C₀ * ∫ G dμ₀`, the reweighted probability measure
    `μ = reweightedMeasure μ₀ w` satisfies:
    `centeredVar μ f ≤ (M / m) * C₀ * ∫ G dμ`. -/
theorem holleyStroock_poincare_stability {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀]
    {w f G : Ω → ℝ} (hw_meas : Measurable w)
    {m M C₀ : ℝ} (hm : 0 < m) (hC₀ : 0 ≤ C₀)
    (hw_lo : ∀ ω, m ≤ w ω) (hw_hi : ∀ ω, w ω ≤ M)
    (hf₀ : MemLp f 2 μ₀) (hG_nn : ∀ ω, 0 ≤ G ω) (hG_int : Integrable G μ₀)
    (hpoinc₀ : centeredVar μ₀ f ≤ C₀ * ∫ ω, G ω ∂μ₀) :
    centeredVar (reweightedMeasure μ₀ w) f ≤
      (M / m) * C₀ * ∫ ω, G ω ∂(reweightedMeasure μ₀ w) := by
  haveI : IsProbabilityMeasure (reweightedMeasure μ₀ w) :=
    isProbabilityMeasure_reweightedMeasure μ₀ hw_meas hm hw_lo hw_hi
  obtain ⟨_, hZ_lo, hZ_hi⟩ := integral_weight_bounds μ₀ hw_meas hm hw_lo hw_hi
  have hZ_pos : 0 < ∫ ω, w ω ∂μ₀ := lt_of_lt_of_le hm hZ_lo
  have hM_nn : 0 ≤ M := hm.le.trans (hZ_lo.trans hZ_hi)
  have hf : MemLp f 2 (reweightedMeasure μ₀ w) :=
    memLp_reweightedMeasure_of_memLp μ₀ hw_meas hm hw_lo hw_hi hf₀
  have hG_wint : Integrable (fun ω => w ω * G ω) μ₀ := by
    refine (hG_int.const_mul M).mono' (hw_meas.aestronglyMeasurable.mul hG_int.aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm.le.trans (hw_lo ω)), abs_of_nonneg (hG_nn ω)]
    exact mul_le_mul_of_nonneg_right (hw_hi ω) (hG_nn ω)
  have hsq_int₀ : Integrable (fun ω => (f ω - ∫ x, f x ∂μ₀) ^ 2) μ₀ :=
    (hf₀.sub (memLp_const _)).integrable_sq
  have hf_wint : Integrable (fun ω => w ω * (f ω - ∫ x, f x ∂μ₀) ^ 2) μ₀ := by
    refine (hsq_int₀.const_mul M).mono'
      (hw_meas.aestronglyMeasurable.mul hsq_int₀.aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm.le.trans (hw_lo ω)),
      abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hw_hi ω) (sq_nonneg _)
  exact holleyStroock_poincare_of_integral_density μ₀ (reweightedMeasure μ₀ w)
    hm hZ_pos hC₀ hw_lo hw_hi hf₀ hf hG_nn hG_int hG_wint hf_wint
    (integral_reweightedMeasure μ₀ hw_meas hm hw_lo hw_hi _)
    (integral_reweightedMeasure μ₀ hw_meas hm hw_lo hw_hi _)
    hpoinc₀

-- ---- Exact `S³` Haar-Jacobian Density-Ratio Bounds & Chart Poincaré Stability ----

private lemma sin_sub_mul_cos_nonneg {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    0 ≤ Real.sin t - t * Real.cos t := by
  have hd : ∀ x : ℝ, HasDerivAt (fun s => Real.sin s - s * Real.cos s) (x * Real.sin x) x := by
    intro x
    have h1 := Real.hasDerivAt_sin x
    have h2 := (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    exact (h1.sub h2).congr_deriv (by simp [id_eq])
  have hmono : MonotoneOn (fun s => Real.sin s - s * Real.cos s) (Set.Icc 0 Real.pi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
      (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_nonneg hx.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le)
  have h0 := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht0, htpi⟩ ht0
  simpa using h0

/-- Exact antitone property of `r ↦ sin r / r` on `(0, π]`. -/
lemma antitoneOn_sin_div_Ioc_pi : AntitoneOn (fun r : ℝ => Real.sin r / r) (Set.Ioc 0 Real.pi) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 Real.pi) ?_ ?_ ?_
  · exact Real.continuous_sin.continuousOn.div continuousOn_id fun x hx => hx.1.ne'
  · intro x hx
    rw [interior_Ioc] at hx
    exact ((Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx.1.ne').differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hd : HasDerivAt (fun r : ℝ => Real.sin r / r)
        ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
      (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx.1.ne'
    rw [hd.deriv]
    have hnum : Real.cos x * x - Real.sin x * 1 ≤ 0 := by
      have h := sin_sub_mul_cos_nonneg hx.1.le hx.2.le
      linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg x)

/-- Upper bound `s3HaarJac r ≤ 1` for ALL `r : ℝ`. -/
lemma s3HaarJac_le_one (r : ℝ) : s3HaarJac r ≤ 1 := by
  unfold s3HaarJac
  split_ifs with h0
  · exact le_rfl
  · have h : |Real.sin r / r| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr h0)]
      exact Real.abs_sin_le_abs
    have hsq : (Real.sin r / r) ^ 2 ≤ 1 ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa using hsq

/-- **Exact `S³` Haar-Jacobian Two-Sided Enclosure & Density-Ratio Identity on `[0, r₀]` (`0 < r₀ ≤ π / 2`):**
    1. `0 < s3HaarJac r₀`,
    2. `s3HaarJac r₀ ≤ s3HaarJac r ∧ s3HaarJac r ≤ 1` for all `0 ≤ r ≤ r₀`,
    3. `1 / s3HaarJac r₀ = (r₀ / Real.sin r₀) ^ 2`. -/
theorem s3HaarJac_ratio_le_exact {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ Real.pi / 2) :
    0 < s3HaarJac r₀ ∧
      (∀ r : ℝ, 0 ≤ r → r ≤ r₀ → s3HaarJac r₀ ≤ s3HaarJac r ∧ s3HaarJac r ≤ 1) ∧
      1 / s3HaarJac r₀ = (r₀ / Real.sin r₀) ^ 2 := by
  have hr₀_lt_pi : r₀ < Real.pi := lt_of_le_of_lt hr₀_le (half_lt_self Real.pi_pos)
  have hsin_pos : 0 < Real.sin r₀ := Real.sin_pos_of_pos_of_lt_pi hr₀_pos hr₀_lt_pi
  have hjac_r₀ : s3HaarJac r₀ = (Real.sin r₀ / r₀) ^ 2 := by
    unfold s3HaarJac; rw [if_neg hr₀_pos.ne']
  have hjac_pos : 0 < s3HaarJac r₀ := by
    rw [hjac_r₀]; positivity
  refine ⟨hjac_pos, fun r hr0 hrr₀ => ⟨?_, s3HaarJac_le_one r⟩, ?_⟩
  · by_cases hr : r = 0
    · subst hr
      unfold s3HaarJac
      rw [if_pos rfl]
      exact s3HaarJac_le_one r₀
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
      have hr_le_pi : r ≤ Real.pi := hrr₀.trans hr₀_lt_pi.le
      have hanti : Real.sin r₀ / r₀ ≤ Real.sin r / r :=
        antitoneOn_sin_div_Ioc_pi ⟨hr_pos, hr_le_pi⟩ ⟨hr₀_pos, hr₀_lt_pi.le⟩ hrr₀
      have hnn : 0 ≤ Real.sin r₀ / r₀ := div_nonneg hsin_pos.le hr₀_pos.le
      rw [hjac_r₀]
      unfold s3HaarJac
      rw [if_neg hr]
      exact pow_le_pow_left₀ hnn hanti 2
  · rw [hjac_r₀, div_pow, one_div, inv_div, div_pow]

/-- **Explicit Rational `S³` Haar-Jacobian Bound on `r₀ ≤ 1 / 2` (Reusing `s3_haar_jacobian_bounds`):**
    For `0 ≤ r ≤ r₀ ≤ 1 / 2`: `11 / 12 ≤ s3HaarJac r ≤ 1`, and the Holley–Stroock density ratio
    satisfies `1 / s3HaarJac r₀ ≤ 12 / 11 ≤ 9 / 8`. -/
theorem s3HaarJac_ratio_le_rational {r₀ : ℝ} (hr₀_nn : 0 ≤ r₀) (hr₀_half : r₀ ≤ 1 / 2) :
    (11 / 12 : ℝ) ≤ s3HaarJac r₀ ∧
      (∀ r : ℝ, 0 ≤ r → r ≤ r₀ → (11 / 12 : ℝ) ≤ s3HaarJac r ∧ s3HaarJac r ≤ 1) ∧
      1 / s3HaarJac r₀ ≤ 12 / 11 ∧ 1 / s3HaarJac r₀ ≤ 9 / 8 := by
  have hlo : ∀ r : ℝ, 0 ≤ r → r ≤ r₀ → (11 / 12 : ℝ) ≤ s3HaarJac r := by
    intro r hr0 hrr₀
    have hb := (s3_haar_jacobian_bounds hr0).1
    have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  have hr₀_lo : (11 / 12 : ℝ) ≤ s3HaarJac r₀ := hlo r₀ hr₀_nn le_rfl
  have hr₀_pos : 0 < s3HaarJac r₀ := by linarith
  have h1211 : 1 / s3HaarJac r₀ ≤ 12 / 11 := by
    rw [div_le_iff₀ hr₀_pos]
    linarith
  exact ⟨hr₀_lo, fun r hr0 hrr₀ => ⟨hlo r hr0 hrr₀, s3HaarJac_le_one r⟩, h1211, by linarith⟩

/-- **Exact Single-Link `S³` Chart-Level Holley–Stroock Poincaré Stability:**
    On any Euclidean reference probability measure `μ₀` supported on `B(0, r₀) ⊂ ℝ³ ≅ su(2)`
    (`0 < r₀ ≤ π / 2`), reweighting by the exact `S³` Haar Jacobian `w(X) = s3HaarJac ‖X‖`
    preserves Poincaré with the exact factor `(r₀ / sin r₀)²` — zero geodesic convexity required. -/
theorem su2_chart_holleyStroock_poincare
    (μ₀ : Measure Vec3) [IsProbabilityMeasure μ₀]
    {r₀ C₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ Real.pi / 2) (hC₀ : 0 ≤ C₀)
    {f G : Vec3 → ℝ} (hf₀ : MemLp f 2 μ₀) (hG_nn : ∀ X, 0 ≤ G X) (hG_int : Integrable G μ₀)
    (hpoinc₀ : centeredVar μ₀ f ≤ C₀ * ∫ X, G X ∂μ₀)
    (h_supp : ∀ X : Vec3, vec3Norm X ≤ r₀) :
    let w : Vec3 → ℝ := fun X => s3HaarJac (vec3Norm X)
    centeredVar (reweightedMeasure μ₀ w) f ≤
      (r₀ / Real.sin r₀) ^ 2 * C₀ * ∫ X, G X ∂(reweightedMeasure μ₀ w) := by
  intro w
  obtain ⟨hjac_pos, hjac_bounds, hjac_ratio⟩ := s3HaarJac_ratio_le_exact hr₀_pos hr₀_le
  have hw_meas : Measurable w := by
    refine measurable_s3HaarJac.comp ?_
    unfold vec3Norm vec3NormSq
    exact (((measurable_pi_apply 0).pow_const 2).add ((measurable_pi_apply 1).pow_const 2) |>.add
      ((measurable_pi_apply 2).pow_const 2)).sqrt
  have hhs := holleyStroock_poincare_stability μ₀ hw_meas hjac_pos hC₀
    (fun X => (hjac_bounds (vec3Norm X) (vec3Norm_nonneg X) (h_supp X)).1)
    (fun X => (hjac_bounds (vec3Norm X) (vec3Norm_nonneg X) (h_supp X)).2)
    hf₀ hG_nn hG_int hpoinc₀
  rwa [hjac_ratio] at hhs

/-- **Explicit Numerical Corollary (`r₀ ≤ 1 / 2`):**
    On the small-field ball `‖X‖ ≤ r₀ ≤ 1 / 2`, the `S³` Haar-Jacobian Holley–Stroock
    perturbation factor is at most `12 / 11 ≤ 9 / 8`. -/
theorem su2_chart_holleyStroock_poincare_half
    (μ₀ : Measure Vec3) [IsProbabilityMeasure μ₀]
    {r₀ C₀ : ℝ} (hr₀_nn : 0 ≤ r₀) (hr₀_half : r₀ ≤ 1 / 2) (hC₀ : 0 ≤ C₀)
    {f G : Vec3 → ℝ} (hf₀ : MemLp f 2 μ₀) (hG_nn : ∀ X, 0 ≤ G X) (hG_int : Integrable G μ₀)
    (hpoinc₀ : centeredVar μ₀ f ≤ C₀ * ∫ X, G X ∂μ₀)
    (h_supp : ∀ X : Vec3, vec3Norm X ≤ r₀) :
    let w : Vec3 → ℝ := fun X => s3HaarJac (vec3Norm X)
    centeredVar (reweightedMeasure μ₀ w) f ≤
      (9 / 8 : ℝ) * C₀ * ∫ X, G X ∂(reweightedMeasure μ₀ w) := by
  intro w
  obtain ⟨_, hjac_bounds, _, _⟩ := s3HaarJac_ratio_le_rational hr₀_nn hr₀_half
  have hw_meas : Measurable w := by
    refine measurable_s3HaarJac.comp ?_
    unfold vec3Norm vec3NormSq
    exact (((measurable_pi_apply 0).pow_const 2).add ((measurable_pi_apply 1).pow_const 2) |>.add
      ((measurable_pi_apply 2).pow_const 2)).sqrt
  have hhs := holleyStroock_poincare_stability μ₀ hw_meas (by norm_num : (0 : ℝ) < 11 / 12) hC₀
    (fun X => (hjac_bounds (vec3Norm X) (vec3Norm_nonneg X) (h_supp X)).1)
    (fun X => (hjac_bounds (vec3Norm X) (vec3Norm_nonneg X) (h_supp X)).2)
    hf₀ hG_nn hG_int hpoinc₀
  have hG_mu_nn : 0 ≤ ∫ X, G X ∂(reweightedMeasure μ₀ w) := integral_nonneg hG_nn
  have hcoeff : (1 : ℝ) / (11 / 12) * C₀ ≤ (9 / 8 : ℝ) * C₀ := by nlinarith
  exact hhs.trans (mul_le_mul_of_nonneg_right hcoeff hG_mu_nn)

/-- **Multi-Link Finite-Block `S³` Haar-Jacobian Holley–Stroock Poincaré Stability:**
    For any finite link index set `ι` (e.g., a bounded local block), reweighting a product
    Euclidean reference law `μ₀` supported on `{X | ∀ e, ‖X e‖ ≤ r₀}` (`0 < r₀ ≤ π / 2`) by
    the exact product `S³` Haar Jacobian `w(X) = ∏ e : ι, s3HaarJac ‖X e‖` preserves Poincaré
    with factor `(r₀ / sin r₀)^(2 * card ι)`. -/
theorem su2_chart_multiLink_holleyStroock_poincare
    {ι : Type*} [Fintype ι]
    (μ₀ : Measure (ι → Vec3)) [IsProbabilityMeasure μ₀]
    {r₀ C₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ Real.pi / 2) (hC₀ : 0 ≤ C₀)
    {f G : (ι → Vec3) → ℝ} (hf₀ : MemLp f 2 μ₀) (hG_nn : ∀ X, 0 ≤ G X) (hG_int : Integrable G μ₀)
    (hpoinc₀ : centeredVar μ₀ f ≤ C₀ * ∫ X, G X ∂μ₀)
    (h_supp : ∀ (X : ι → Vec3) (e : ι), vec3Norm (X e) ≤ r₀) :
    let w : (ι → Vec3) → ℝ := fun X => ∏ e : ι, s3HaarJac (vec3Norm (X e))
    centeredVar (reweightedMeasure μ₀ w) f ≤
      (r₀ / Real.sin r₀) ^ (2 * Fintype.card ι) * C₀ * ∫ X, G X ∂(reweightedMeasure μ₀ w) := by
  intro w
  obtain ⟨hjac_pos, hjac_bounds, hjac_ratio⟩ := s3HaarJac_ratio_le_exact hr₀_pos hr₀_le
  have hw_meas : Measurable w := by
    refine Finset.measurable_prod Finset.univ fun e _ => measurable_s3HaarJac.comp ?_
    unfold vec3Norm vec3NormSq
    have he : Measurable (fun X : ι → Vec3 => X e) := measurable_pi_apply e
    exact ((((measurable_pi_apply 0).comp he).pow_const 2).add
      (((measurable_pi_apply 1).comp he).pow_const 2) |>.add
      (((measurable_pi_apply 2).comp he).pow_const 2)).sqrt
  have hlo : ∀ X : ι → Vec3, (s3HaarJac r₀) ^ (Fintype.card ι) ≤ w X := fun X => by
    have hprod : ∏ _e : ι, s3HaarJac r₀ ≤ ∏ e : ι, s3HaarJac (vec3Norm (X e)) :=
      Finset.prod_le_prod (fun _ _ => hjac_pos.le) fun e _ =>
        (hjac_bounds (vec3Norm (X e)) (vec3Norm_nonneg _) (h_supp X e)).1
    simpa [w, Finset.prod_const, Finset.card_univ] using hprod
  have hhi : ∀ X : ι → Vec3, w X ≤ 1 := fun X => by
    exact Finset.prod_le_one (fun e _ => s3HaarJac_nonneg _) fun e _ =>
      (hjac_bounds (vec3Norm (X e)) (vec3Norm_nonneg _) (h_supp X e)).2
  have hhs := holleyStroock_poincare_stability μ₀ hw_meas (pow_pos hjac_pos _) hC₀
    hlo hhi hf₀ hG_nn hG_int hpoinc₀
  have hratio : (1 : ℝ) / (s3HaarJac r₀) ^ Fintype.card ι =
      (r₀ / Real.sin r₀) ^ (2 * Fintype.card ι) := by
    rw [one_div, ← inv_pow, ← one_div, hjac_ratio, ← pow_mul]
  rwa [hratio] at hhs

end ChartConvexityAndHolleyStroock

-- ============================================================================
-- Section 2: Exact Two-Anchor Conditional-Mean Variance Reduction & `O(a)`
--            Anchor-Covariance Criterion on Actual `threeSliceLaw E`
-- ============================================================================

section TwoAnchorVarianceReduction

/-- **Exact Small-Field / Large-Field Split of the Inner Pinned Residual:**
    For any measurable small-field event `G : Set Ω`, the inner pinned residual splits
    additively into its `G`-chart part and its `Gᶜ`-large-field complement part. -/
theorem inner_pinned_residual_split_smallField_largeField {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m_anchorB : MeasurableSpace Ω} (_hanc_le : m_anchorB ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) {G : Set Ω} (hG : @MeasurableSet Ω mΩ G) :
    ∫ ω, (f ω - μ[f | m_anchorB] ω) ^ 2 ∂μ =
      (∫ ω in G, (f ω - μ[f | m_anchorB] ω) ^ 2 ∂μ) +
        (∫ ω in Gᶜ, (f ω - μ[f | m_anchorB] ω) ^ 2 ∂μ) := by
  have hcond_lp : MemLp (μ[f | m_anchorB]) 2 μ := hf.condExp one_le_two
  have hint : Integrable (fun ω => (f ω - μ[f | m_anchorB] ω) ^ 2) μ :=
    (hf.sub hcond_lp).integrable_sq
  exact (integral_add_compl hG hint).symm

/-- **Explicit `L∞` Large-Field Complement Tail Bound:**
    If `|f ω - μ[f | m_anchorB] ω| ≤ M_f` on `Gᶜ`, then the large-field contribution to the
    inner pinned residual is bounded by `M_f² * μ.real Gᶜ`. -/
theorem inner_pinned_largeField_tail_le_sq_mul_measure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m_anchorB : MeasurableSpace Ω} (_hanc_le : m_anchorB ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) {G : Set Ω} (hG : @MeasurableSet Ω mΩ G)
    {M_f : ℝ} (_hMf : 0 ≤ M_f)
    (hbd : ∀ ω ∈ Gᶜ, |f ω - μ[f | m_anchorB] ω| ≤ M_f) :
    ∫ ω in Gᶜ, (f ω - μ[f | m_anchorB] ω) ^ 2 ∂μ ≤ M_f ^ 2 * μ.real Gᶜ := by
  have hcond_lp : MemLp (μ[f | m_anchorB]) 2 μ := hf.condExp one_le_two
  have hint : IntegrableOn (fun ω => (f ω - μ[f | m_anchorB] ω) ^ 2) Gᶜ μ :=
    (hf.sub hcond_lp).integrable_sq.integrableOn
  have hmono : ∫ ω in Gᶜ, (f ω - μ[f | m_anchorB] ω) ^ 2 ∂μ ≤ ∫ _ in Gᶜ, M_f ^ 2 ∂μ := by
    refine setIntegral_mono_on hint (integrableOn_const (measure_ne_top μ Gᶜ)) hG.compl ?_
    intro ω hω
    have habs := hbd ω hω
    have hsq : |f ω - μ[f | m_anchorB] ω| ^ 2 ≤ M_f ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs] at hsq
  simpa [setIntegral_const, smul_eq_mul, mul_comm] using hmono

/-- **Exact `L²`-Projection Identity for the Anchor-Refresh Fluctuation:**
    With `g := μ[f | m_anchorB] - μ[f | m_B]` (`m_B ≤ m_anchorB ≤ mΩ`),
    `∫ g² dμ = ∫ (f - μ[f | m_B]) * g dμ`. -/
theorem anchor_refresh_projection_identity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m_B m_anchorB : MeasurableSpace Ω} (hB_le : m_B ≤ m_anchorB) (hanc_le : m_anchorB ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, (μ[f | m_anchorB] ω - μ[f | m_B] ω) ^ 2 ∂μ =
      ∫ ω, (f ω - μ[f | m_B] ω) * (μ[f | m_anchorB] ω - μ[f | m_B] ω) ∂μ := by
  have hpyth := two_anchor_block_variance_decomposition μ hB_le hanc_le hf
  have hB_lp : MemLp (μ[f | m_B]) 2 μ := hf.condExp one_le_two
  have hA_lp : MemLp (μ[f | m_anchorB]) 2 μ := hf.condExp one_le_two
  have hd1_lp : MemLp (fun ω => f ω - μ[f | m_anchorB] ω) 2 μ := hf.sub hA_lp
  have hd2_lp : MemLp (fun ω => μ[f | m_anchorB] ω - μ[f | m_B] ω) 2 μ := hA_lp.sub hB_lp
  have hd1_sq : Integrable (fun ω => (f ω - μ[f | m_anchorB] ω) ^ 2) μ := hd1_lp.integrable_sq
  have hd2_sq : Integrable (fun ω => (μ[f | m_anchorB] ω - μ[f | m_B] ω) ^ 2) μ := hd2_lp.integrable_sq
  have hcross_int : Integrable (fun ω =>
      (f ω - μ[f | m_anchorB] ω) * (μ[f | m_anchorB] ω - μ[f | m_B] ω)) μ :=
    hd1_lp.integrable_mul hd2_lp
  have h2cross : Integrable (fun ω =>
      2 * ((f ω - μ[f | m_anchorB] ω) * (μ[f | m_anchorB] ω - μ[f | m_B] ω))) μ :=
    hcross_int.const_mul 2
  have hd1_2c : Integrable (fun ω =>
      (f ω - μ[f | m_anchorB] ω) ^ 2 +
        2 * ((f ω - μ[f | m_anchorB] ω) * (μ[f | m_anchorB] ω - μ[f | m_B] ω))) μ :=
    hd1_sq.add h2cross
  have hexp : (fun ω => (f ω - μ[f | m_B] ω) ^ 2) =
      fun ω => ((f ω - μ[f | m_anchorB] ω) ^ 2 +
        2 * ((f ω - μ[f | m_anchorB] ω) * (μ[f | m_anchorB] ω - μ[f | m_B] ω))) +
        (μ[f | m_anchorB] ω - μ[f | m_B] ω) ^ 2 := by
    funext ω; ring
  rw [hexp, integral_add hd1_2c hd2_sq, integral_add hd1_sq h2cross, integral_const_mul] at hpyth
  have hcross_zero : ∫ ω, (f ω - μ[f | m_anchorB] ω) * (μ[f | m_anchorB] ω - μ[f | m_B] ω) ∂μ = 0 := by
    linarith
  have hprod : (fun ω => (f ω - μ[f | m_B] ω) * (μ[f | m_anchorB] ω - μ[f | m_B] ω)) =
      fun ω => (f ω - μ[f | m_anchorB] ω) * (μ[f | m_anchorB] ω - μ[f | m_B] ω) +
        (μ[f | m_anchorB] ω - μ[f | m_B] ω) ^ 2 := by
    funext ω; ring
  rw [hprod, integral_add hcross_int hd2_sq, hcross_zero, zero_add]

/-- **Exact Cauchy–Schwarz / Young Criterion for Anchor-Refresh Variance:**
    For any `V_anc ≥ 0`, `A ≥ 0`, `B ≥ 0`: if `V_anc ≤ (A + B) * √V_anc` (as obtained by
    applying Cauchy–Schwarz to `anchor_refresh_projection_identity` with a Dirichlet part `A`
    and an `O(a)` anchor-correlation part `B = ρ_anc * √(Var_π(f))`), then for every `δ > 0`:
    `V_anc ≤ (1 + δ⁻¹) * A² + (1 + δ) * B²` (and at `δ = 1`: `V_anc ≤ 2 * A² + 2 * B²`). -/
theorem anchor_refresh_var_le_of_cauchySchwarz {V_anc A B δ : ℝ}
    (hV : 0 ≤ V_anc) (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hcs : V_anc ≤ (A + B) * Real.sqrt V_anc) :
    V_anc ≤ (1 + δ⁻¹) * A ^ 2 + (1 + δ) * B ^ 2 := by
  have hsqrt_le : Real.sqrt V_anc ≤ A + B := by
    by_cases hV0 : V_anc = 0
    · rw [hV0, Real.sqrt_zero]; linarith
    · have hV_pos : 0 < V_anc := lt_of_le_of_ne hV (Ne.symm hV0)
      have hs_pos : 0 < Real.sqrt V_anc := Real.sqrt_pos.mpr hV_pos
      have hsq : Real.sqrt V_anc * Real.sqrt V_anc ≤ (A + B) * Real.sqrt V_anc := by
        rwa [Real.mul_self_sqrt hV]
      exact le_of_mul_le_mul_right hsq hs_pos
  have hV_le_sq : V_anc ≤ (A + B) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg V_anc) hsqrt_le 2
    rwa [Real.sq_sqrt hV] at h1
  have hyoung : 2 * A * B ≤ δ⁻¹ * A ^ 2 + δ * B ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt δ⁻¹ * A - Real.sqrt δ * B) ^ 2 := sq_nonneg _
    have h1 : (Real.sqrt δ⁻¹ * A - Real.sqrt δ * B) ^ 2 =
        δ⁻¹ * A ^ 2 - 2 * (Real.sqrt δ⁻¹ * Real.sqrt δ) * A * B + δ * B ^ 2 := by
      have hsq1 : Real.sqrt δ⁻¹ ^ 2 = δ⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hδ.le)
      have hsq2 : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
      nlinarith
    have hmul : Real.sqrt δ⁻¹ * Real.sqrt δ = 1 := by
      rw [← Real.sqrt_mul (inv_nonneg.mpr hδ.le), inv_mul_cancel₀ hδ.ne', Real.sqrt_one]
    rw [hmul] at h1
    linarith
  nlinarith

/-- **Single-Scale Block Coercivity on Actual `threeSliceLaw E` (Chart + Large-Field + Anchor):**
    Combining:
    1. Chart-level inner pinned Poincaré on the small-field event `G`,
    2. Large-field complement bound on `Gᶜ` with weight `η_LF`,
    3. Anchor-refresh variance bound with weight `ε_anc`,
    yields the single-scale block fluctuation bound with zero geodesic-convexity hypothesis. -/
theorem wilson_threeSlice_chart_twoAnchor_block_coercivity {S : SpatialSlice} {β : ℝ}
    {β_B : Type*} [MeasurableSpace β_B]
    (E : PrincipalEigenpair S β)
    (B : (SpatialConfig S × SpatialConfig S) × SpatialConfig S → β_B) (hB : Measurable B)
    (f : BoundedMeasurableObs (SpatialConfig S))
    {G : Set ((SpatialConfig S × SpatialConfig S) × SpatialConfig S)} (hG : MeasurableSet G)
    {E_dir C_chart C_LF C_anc ε_anc η_LF : ℝ}
    (h_chart : ∫ p in G, (liftMidSlice f p -
        (threeSliceLaw E)[liftMidSlice f | threeSliceAnchorBlockSigma B] p) ^ 2
        ∂(threeSliceLaw E) ≤ C_chart * E_dir)
    (h_LF : ∫ p in Gᶜ, (liftMidSlice f p -
        (threeSliceLaw E)[liftMidSlice f | threeSliceAnchorBlockSigma B] p) ^ 2
        ∂(threeSliceLaw E) ≤
        C_LF * E_dir + η_LF * centeredVar (groundStateMeasure E) (fun U => f U))
    (h_anc : ∫ p, ((threeSliceLaw E)[liftMidSlice f | threeSliceAnchorBlockSigma B] p -
        (threeSliceLaw E)[liftMidSlice f | MeasurableSpace.comap B inferInstance] p) ^ 2
        ∂(threeSliceLaw E) ≤
        C_anc * E_dir + ε_anc * centeredVar (groundStateMeasure E) (fun U => f U)) :
    ∫ p, (liftMidSlice f p -
        (threeSliceLaw E)[liftMidSlice f | MeasurableSpace.comap B inferInstance] p) ^ 2
        ∂(threeSliceLaw E) ≤
      (C_chart + C_LF + C_anc) * E_dir +
        (ε_anc + η_LF) * centeredVar (groundStateMeasure E) (fun U => f U) := by
  have hsplit := inner_pinned_residual_split_smallField_largeField (threeSliceLaw E)
    (threeSliceAnchorBlockSigma_le_ambient hB) (memLp_liftMidSlice E f) hG
  have hB_le_anc : MeasurableSpace.comap B inferInstance ≤ threeSliceAnchorBlockSigma B :=
    le_sup_right
  have hdecomp := two_anchor_block_variance_decomposition (threeSliceLaw E)
    hB_le_anc (threeSliceAnchorBlockSigma_le_ambient hB) (memLp_liftMidSlice E f)
  linarith

/-- **Headline Closed-Form Single-Scale Coercivity Bound on Actual `threeSliceLaw E`
    (Using `wilson_threeSlice_twoAnchor_total_variance`, Zero Geodesic Convexity):**
    Whenever:
    - Chart-level inner pinned Poincaré holds on the small-field event `G` (`C_chart * E_dir`),
    - Large-field complement contributes at most `C_LF * E_dir + η_LF * Var_π(f)` on `Gᶜ`,
    - Anchor-refresh variance satisfies `E[(E[f | U_-, U_+, B] - E[f | B])²] ≤ C_anc * E_dir + ε_anc * Var_π(f)`,
    - And `ε_anc + η_LF < 1`,
    then `Var_π(f)` satisfies the explicit closed-form coercivity bound:
    ```
    Var_π(f) ≤ ((C_chart + C_LF + C_anc) / (1 - ε_anc - η_LF)) * E_dir
               + (1 / (1 - ε_anc - η_LF)) * Var(E[f(U₀) | B])
    ```
    (and for coarse-centered observables with `Var(E[f(U₀) | B]) = 0`,
    `Var_π(f) ≤ ((C_chart + C_LF + C_anc) / (1 - ε_anc - η_LF)) * E_dir`). -/
theorem wilson_threeSlice_chart_twoAnchor_total_coercivity {S : SpatialSlice} {β : ℝ}
    {β_B : Type*} [MeasurableSpace β_B]
    (E : PrincipalEigenpair S β)
    (B : (SpatialConfig S × SpatialConfig S) × SpatialConfig S → β_B) (hB : Measurable B)
    (f : BoundedMeasurableObs (SpatialConfig S))
    {G : Set ((SpatialConfig S × SpatialConfig S) × SpatialConfig S)} (hG : MeasurableSet G)
    {E_dir C_chart C_LF C_anc ε_anc η_LF : ℝ}
    (h_contr : ε_anc + η_LF < 1)
    (h_chart : ∫ p in G, (liftMidSlice f p -
        (threeSliceLaw E)[liftMidSlice f | threeSliceAnchorBlockSigma B] p) ^ 2
        ∂(threeSliceLaw E) ≤ C_chart * E_dir)
    (h_LF : ∫ p in Gᶜ, (liftMidSlice f p -
        (threeSliceLaw E)[liftMidSlice f | threeSliceAnchorBlockSigma B] p) ^ 2
        ∂(threeSliceLaw E) ≤
        C_LF * E_dir + η_LF * centeredVar (groundStateMeasure E) (fun U => f U))
    (h_anc : ∫ p, ((threeSliceLaw E)[liftMidSlice f | threeSliceAnchorBlockSigma B] p -
        (threeSliceLaw E)[liftMidSlice f | MeasurableSpace.comap B inferInstance] p) ^ 2
        ∂(threeSliceLaw E) ≤
        C_anc * E_dir + ε_anc * centeredVar (groundStateMeasure E) (fun U => f U)) :
    centeredVar (groundStateMeasure E) (fun U => f U) ≤
      ((C_chart + C_LF + C_anc) / (1 - ε_anc - η_LF)) * E_dir +
        (1 / (1 - ε_anc - η_LF)) *
          centeredVar (threeSliceLaw E)
            ((threeSliceLaw E)[liftMidSlice f | MeasurableSpace.comap B inferInstance]) := by
  have htot := wilson_threeSlice_twoAnchor_total_variance E B hB f
  have hB_le_amb : MeasurableSpace.comap B inferInstance ≤
      (inferInstance : MeasurableSpace ((SpatialConfig S × SpatialConfig S) × SpatialConfig S)) :=
    hB.comap_le
  have hanc_tv := law_of_total_variance_condExp (threeSliceLaw E) hB_le_amb (memLp_liftMidSlice E f)
  rw [wilson_threeSlice_midSlice_centeredVar E f] at hanc_tv
  have hblk := wilson_threeSlice_chart_twoAnchor_block_coercivity E B hB f hG h_chart h_LF h_anc
  -- Also note `htot` gives the direct 3-term identity:
  -- `Var_π(f) = R_pin + Var(E[f | U_-, U_+, B]) = E[(f - E[f | B])²] + Var(E[f | B])`
  have h_pos : 0 < 1 - ε_anc - η_LF := by linarith
  have h_rearr : (1 - ε_anc - η_LF) * centeredVar (groundStateMeasure E) (fun U => f U) ≤
      (C_chart + C_LF + C_anc) * E_dir +
        centeredVar (threeSliceLaw E)
          ((threeSliceLaw E)[liftMidSlice f | MeasurableSpace.comap B inferInstance]) := by
    linarith [htot]
  have hrhs_eq : ((C_chart + C_LF + C_anc) / (1 - ε_anc - η_LF)) * E_dir +
      (1 / (1 - ε_anc - η_LF)) *
        centeredVar (threeSliceLaw E)
          ((threeSliceLaw E)[liftMidSlice f | MeasurableSpace.comap B inferInstance]) =
      ((C_chart + C_LF + C_anc) * E_dir +
        centeredVar (threeSliceLaw E)
          ((threeSliceLaw E)[liftMidSlice f | MeasurableSpace.comap B inferInstance])) /
        (1 - ε_anc - η_LF) := by
    field_simp [h_pos.ne']
  rw [hrhs_eq, le_div_iff₀ h_pos]
  linarith

/-- **Direct Coarse-Centered Corollary (`Var(E[f(U₀) | B]) = 0`):**
    When `f` is coarse-centered (`Var(E[f(U₀) | B]) = 0`), the single-scale variance satisfies
    `Var_π(f) ≤ ((C_chart + C_LF + C_anc) / (1 - ε_anc - η_LF)) * E_dir`. -/
theorem wilson_threeSlice_chart_twoAnchor_coarseCentered_coercivity {S : SpatialSlice} {β : ℝ}
    {β_B : Type*} [MeasurableSpace β_B]
    (E : PrincipalEigenpair S β)
    (B : (SpatialConfig S × SpatialConfig S) × SpatialConfig S → β_B) (hB : Measurable B)
    (f : BoundedMeasurableObs (SpatialConfig S))
    {G : Set ((SpatialConfig S × SpatialConfig S) × SpatialConfig S)} (hG : MeasurableSet G)
    {E_dir C_chart C_LF C_anc ε_anc η_LF : ℝ}
    (h_contr : ε_anc + η_LF < 1)
    (h_coarse0 : centeredVar (threeSliceLaw E)
      ((threeSliceLaw E)[liftMidSlice f | MeasurableSpace.comap B inferInstance]) = 0)
    (h_chart : ∫ p in G, (liftMidSlice f p -
        (threeSliceLaw E)[liftMidSlice f | threeSliceAnchorBlockSigma B] p) ^ 2
        ∂(threeSliceLaw E) ≤ C_chart * E_dir)
    (h_LF : ∫ p in Gᶜ, (liftMidSlice f p -
        (threeSliceLaw E)[liftMidSlice f | threeSliceAnchorBlockSigma B] p) ^ 2
        ∂(threeSliceLaw E) ≤
        C_LF * E_dir + η_LF * centeredVar (groundStateMeasure E) (fun U => f U))
    (h_anc : ∫ p, ((threeSliceLaw E)[liftMidSlice f | threeSliceAnchorBlockSigma B] p -
        (threeSliceLaw E)[liftMidSlice f | MeasurableSpace.comap B inferInstance] p) ^ 2
        ∂(threeSliceLaw E) ≤
        C_anc * E_dir + ε_anc * centeredVar (groundStateMeasure E) (fun U => f U)) :
    centeredVar (groundStateMeasure E) (fun U => f U) ≤
      ((C_chart + C_LF + C_anc) / (1 - ε_anc - η_LF)) * E_dir := by
  have h := wilson_threeSlice_chart_twoAnchor_total_coercivity E B hB f hG h_contr h_chart h_LF h_anc
  rw [h_coarse0, mul_zero, add_zero] at h
  exact h

end TwoAnchorVarianceReduction

end

end MathIR.YM.SU2ChartConvexPinnedPoincareAndAnchorGap
