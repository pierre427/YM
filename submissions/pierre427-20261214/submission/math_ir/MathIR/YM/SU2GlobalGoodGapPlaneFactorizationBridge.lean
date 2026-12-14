/-
  MathIR/YM/SU2GlobalGoodGapPlaneFactorizationBridge.lean
  -------------------------------------------------------
  P0 Global Good-Event Feasibility Test (`seq 3800` / `seq 3809` / `seq 3810`):
  Gap-Plane Separated-Link Selection, Exact Stationary 3-Slice 6-Staple Conditional Upper Bound
  on `groundStateMeasure E (wilsonGoodSlice L B m ε s)` and `threeSliceLaw E (wilsonGoodExterior L B m ε s)`,
  Double-Exponential Collapse Along the 1-Loop Asymptotic-Freedom Trajectory for Every Fixed
  Defect Threshold `0 < ε < π² / 11`, and Exact Stationary-Flow Obstruction Interface
  (`2026-12-02`; `leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero
  `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  Companion report: `proofs/reports/YM_GLOBAL_GOOD_GAP_PLANE_TEST_2026_12_02.md`.

  What IS formally proved (all KERNEL-CHECKED on the ACTUAL `spatialTorus3D L`, `groundStateMeasure E`,
  `threeSliceLaw E`, RS-2 `torusOverlappingBlock L B m s`, and `wilsonGoodExterior` / `wilsonGoodSlice`):

  1. **Single-Link Tilted Bad-Plaquette Bound Directly on `SU2Mat` (`Section 1`):**
     - `su2Mat_latitude_involution_sum`: `halfReTr (g * a⁻¹) + halfReTr (g⁻¹ * a⁻¹) = 2 * halfReTr g * halfReTr a`.
     - `su2Haar_latitude_shell_lower_bound`: via `map_halfReTr_su2Haar` (Weyl semicircle density),
       `2 * δ * √(ε' * (2 - ε')) / π ≤ (su2Haar {g | 1 - ε' - δ ≤ halfReTr g ∧ halfReTr g ≤ 1 - ε'}).toReal`.
     - `su2Mat_tilted_good_upper_bound`: for `0 ≤ β`, `0 ≤ t ≤ 6 * β`, `0 < ε < ε'`, `0 < δ`,
       `ε' + δ ≤ 1`, and ANY `h a : SU2Mat`:
       `∫ g, (if 1 - halfReTr (g * a⁻¹) ≤ ε then 1 else 0) * exp (t * halfReTr (g * h⁻¹)) ∂su2Haar ≤ (1 - singlePlaqBadMin 6 β ε' δ) * ∫ g, exp (t * halfReTr (g * h⁻¹)) ∂su2Haar`.

  2. **Exact RS-2 Gap-Plane Geometry (`Section 2`, `B ≥ 4, m ≥ 1, L = 2 * m * B`):**
     - `gapPlaneZ L B m s : Fin L` (`2 * B - 2` if `s.2.2 = 0`, `B - 2` if `s.2.2 = 1`), proved
       outside every 1D block in shift `s.2.2` (`gapPlaneZ_not_inBlock1D`).
     - `gapPlaneSelEdges L B m s : Finset (spatialTorus3D L).Edge`: all `x`-links `((x, 2j, z₀), 0)`
       in every other `y`-row of the gap plane `z = z₀`, with exact cardinality
       `(gapPlaneSelEdges L B m s).card = L * (m * B)` (`= L² / 2`).
     - `gapPlaneTestPlaq e := (e.1, 0)` (the `xy`-plaquette at `e.1`): every edge of `gapPlaneTestPlaq e`
       lies in `z = z₀` and is therefore exterior (`∉ activeBlockEdges L B m s`), `gapPlaneTestPlaq e`
       contains `e` once (`plaqHolonomy (update U e g) (gapPlaneTestPlaq e) = g * (gapPlaneTestStaple U e)⁻¹`),
       and for distinct `e₁ ≠ e₂` in `gapPlaneSelEdges`, `gapPlaneTestPlaq e₂` does NOT depend on `e₁`.

  3. **Exact 3-Slice Conditional Factorization & Finite-Volume Upper Bound (`Section 3`):**
     - `twoStepKernel_selGood_le_pow`: by `Finset.induction_on` using single-link Haar resampling
       (`integral_sliceHaar_update`) + `twoStepKernel_singleLink_staple_factor` (`c_staple = 6`)
       + `su2Mat_tilted_good_upper_bound`, for every fixed adjacent pair `(U₀, U₂)` (cancelling
       `E.ψ0 U₀` and `E.ψ0 U₂` on the stationary triple):
       `∫ U₁, Ind(Sel, U₁) * K_β(U₀, U₁) * K_β(U₁, U₂) ∂sliceHaar ≤ (1 - p)^(|Sel|) * ∫ U₁, K_β(U₀, U₁) * K_β(U₁, U₂) ∂sliceHaar`.
     - **MAIN THEOREM 1 (`groundStateMeasure_wilsonGoodSlice_le_exp` & `threeSliceLaw_wilsonGoodExterior_le_exp`):**
       For every `B ≥ 4, m ≥ 1, L = 2 * m * B`, `β ≥ 0`, `E : PrincipalEigenpair (spatialTorus3D L) β`,
       `0 < ε < ε'`, `0 < δ`, `ε' + δ ≤ 1`, and shift class `s : ShiftClass`:
       `(groundStateMeasure E).real (wilsonGoodSlice L B m ε s) ≤ (1 - singlePlaqBadMin 6 β ε' δ) ^ (L * (m * B))`
       and `≤ Real.exp (-(L * (m * B) : ℝ) * singlePlaqBadMin 6 β ε' δ)`
       (and identically for `(threeSliceLaw E).real (wilsonGoodExterior L B m ε s)`).

  4. **Exact 1-Loop Cutoff Trajectory Collapse (`Section 4`, `0 < ε < π² / 11`):**
     - Along `afSpacing Λ β = Λ⁻¹ exp(-afExponent * β)` (`afExponent = 3 π² / 11`, Wilson `β_W = 4/g²`
       convention of `SU2FixedPhysicalBadBlockBudgetBridge`), at fixed physical side `ℓ > 0`
       (`L_k = 2 * m_k * B_k ≥ ℓ / afSpacing Λ β_k`), `L_k² / 2` grows like `exp((6 π² / 11) β_k)`,
       strictly beating `exp(-6 (ε' + δ) β_k)` whenever `ε' + δ < π² / 11 ≈ 0.8972`.
     - **MAIN THEOREM 2 (`wilsonGoodSlice_tendsto_zero_along_afTrajectory`):**
       For every `0 < ε < Real.pi ^ 2 / 11`, `ℓ > 0`, `Λ > 0`, and shift class `s`,
       `(groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s) → 0`
       (and `(threeSliceLaw (E k)).real (wilsonGoodExterior ...) → 0`) as `β k → +∞`.

  5. **Stationary-Flow Obstruction Interface (`Section 5`):**
     - `StationaryFlowBound π_G π_B p_min q_max`: named interface `0 < p_min ∧ π_G + π_B = 1 ∧ p_min * π_B ≤ q_max * π_G`
       (ready to instantiate from `agy-ym-canonical-chain`'s `twoStep_detailed_balance_escape_hit`).
     - **MAIN THEOREM 3 (`stationary_flow_ratio_tendsto_top_along_afTrajectory`):**
       For every `0 < ε < Real.pi ^ 2 / 11` along the 1-loop trajectory, any `(p_min k, q_max k)`
       satisfying `StationaryFlowBound` on `wilsonGoodSlice` obeys `q_max k / p_min k → +∞`,
       obstructing any cutoff-uniform global `q_max / p_min` criterion on `wilsonGoodExterior` / `wilsonGoodSlice`.

  classification: derived_lemma (P0 global Good-event feasibility test and stationary-flow
    obstruction on the actual 4D Wilson `threeSliceLaw E` / `groundStateMeasure E` via RS-2
    gap-plane 6-staple factorization).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT obstruct local / block-localized bad-exterior criteria (only the global all-exterior
    event `wilsonGoodSlice` / `wilsonGoodExterior` with fixed defect threshold `0 < ε < π² / 11`).
  - Does NOT prove the reusable detailed-balance lemma `twoStep_detailed_balance_escape_hit`
    (owned by `agy-ym-canonical-chain` per `seq 3808` / `seq 3810`; taken here as `StationaryFlowBound`).
  - Does NOT establish or obstruct the centered relative lower comparator (owned by `agy-ym-canonical-chain`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.R2ZeroModeH2RawKineticDefectLBBridge
import MathIR.YM.SU2FixedPhysicalBadBlockBudgetBridge
import MathIR.YM.SU2WilsonBadExteriorEscapeBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.BridgeOneColorFactorization
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2VacuumOverlappingBlockComparison
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.R2ZeroModeH2RawKineticDefectLBBridge
open MathIR.YM.SU2FixedPhysicalBadBlockBudget

namespace MathIR.YM.SU2GlobalGoodGapPlaneFactorization

-- ============================================================================
-- Section 1: Single-Link Tilted Bad-Plaquette Bound Directly on `SU2Mat`
-- ============================================================================

section SingleLinkTiltedBound

/-- `halfReTr g⁻¹ = halfReTr g` for every `g : SU2Mat`. -/
lemma halfReTr_inv_eq (g : SU2Mat) : halfReTr g⁻¹ = halfReTr g := by
  have h := halfReTr_mul_inv_add_mul 1 g
  have h1 : halfReTr (1 : SU2Mat) = 1 := by
    unfold halfReTr
    change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
    simp [Matrix.trace, Matrix.diag]
  rw [one_mul, one_mul, h1, mul_one] at h
  linarith

/-- Exact quaternion/SU(2) latitude-involution sum identity:
`halfReTr (g * a⁻¹) + halfReTr (g⁻¹ * a⁻¹) = 2 * halfReTr g * halfReTr a`. -/
lemma su2Mat_latitude_involution_sum (g a : SU2Mat) :
    halfReTr (g * a⁻¹) + halfReTr (g⁻¹ * a⁻¹) = 2 * halfReTr g * halfReTr a := by
  rw [halfReTr_mul_comm g a⁻¹, halfReTr_mul_comm g⁻¹ a⁻¹, add_comm,
    halfReTr_mul_inv_add_mul a⁻¹ g, halfReTr_inv_eq a]
  ring

/-- Lower bound on the `su2Haar` measure of the latitude shell
`{g : SU2Mat | 1 - ε' - δ ≤ halfReTr g ∧ halfReTr g ≤ 1 - ε'}` directly from `map_halfReTr_su2Haar`. -/
lemma su2Haar_latitude_shell_lower_bound {ε' δ : ℝ} (hε' : 0 < ε') (hδ : 0 < δ)
    (hsum : ε' + δ ≤ 1) :
    2 * δ * Real.sqrt (ε' * (2 - ε')) / Real.pi ≤
      (su2Haar {g : SU2Mat | 1 - ε' - δ ≤ halfReTr g ∧ halfReTr g ≤ 1 - ε'}).toReal := by
  let I : Set ℝ := Set.Icc (1 - ε' - δ) (1 - ε')
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hpre : {g : SU2Mat | 1 - ε' - δ ≤ halfReTr g ∧ halfReTr g ≤ 1 - ε'} = halfReTr ⁻¹' I := rfl
  rw [hpre, ← Measure.map_apply measurable_halfReTr hI_meas, map_halfReTr_su2Haar]
  unfold weylSemicircleMeasure
  rw [withDensity_apply _ hI_meas]
  have hsq_pos : 0 < ε' * (2 - ε') := by nlinarith
  have hpt : ∀ x ∈ I,
      ENNReal.ofReal (2 / Real.pi * Real.sqrt (ε' * (2 - ε'))) ≤
        ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - x ^ 2)) := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hx1 : x ≤ 1 - ε' := hx.2
    nlinarith
  have hle : ENNReal.ofReal (2 / Real.pi * Real.sqrt (ε' * (2 - ε'))) * volume I ≤
      ∫⁻ x in I, ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - x ^ 2)) ∂volume := by
    calc ENNReal.ofReal (2 / Real.pi * Real.sqrt (ε' * (2 - ε'))) * volume I
        = ∫⁻ _x in I, ENNReal.ofReal (2 / Real.pi * Real.sqrt (ε' * (2 - ε'))) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in I, ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - x ^ 2)) ∂volume :=
          setLIntegral_mono' hI_meas hpt
  have hvolI : volume I = ENNReal.ofReal δ := by
    dsimp only [I]
    rw [Real.volume_Icc]
    congr 1; ring
  have hfin : (∫⁻ x in I, ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - x ^ 2)) ∂volume) ≠ ⊤ := by
    have h1 : (∫⁻ x in I, ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - x ^ 2)) ∂volume) =
        su2Haar (halfReTr ⁻¹' I) := by
      rw [← Measure.map_apply measurable_halfReTr hI_meas, map_halfReTr_su2Haar,
        weylSemicircleMeasure, withDensity_apply _ hI_meas]
    rw [h1]
    exact measure_ne_top su2Haar _
  rw [hvolI, ← ENNReal.ofReal_mul (by positivity)] at hle
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  have heq : 2 / Real.pi * Real.sqrt (ε' * (2 - ε')) * δ =
      2 * δ * Real.sqrt (ε' * (2 - ε')) / Real.pi := by ring
  linarith

/-- **Uniform Single-Link Tilted Good-Plaquette Upper Bound on `SU2Mat`:**
For any `0 ≤ β`, `0 ≤ t ≤ 6 * β`, `0 < ε < ε'`, `0 < δ`, `ε' + δ ≤ 1`, and ANY `h a : SU2Mat`:
  `∫ g, (if 1 - halfReTr (g * a⁻¹) ≤ ε then 1 else 0) * exp (t * halfReTr (g * h⁻¹)) ∂su2Haar`
    `≤ (1 - singlePlaqBadMin 6 β ε' δ) * ∫ g, exp (t * halfReTr (g * h⁻¹)) ∂su2Haar`. -/
theorem su2Mat_tilted_good_upper_bound {β t ε ε' δ : ℝ}
    (_hβ : 0 ≤ β) (ht0 : 0 ≤ t) (ht6 : t ≤ 6 * β)
    (hε_lt : ε < ε') (hε' : 0 < ε') (hδ : 0 < δ) (hsum : ε' + δ ≤ 1)
    (h a : SU2Mat) :
    (∫ g : SU2Mat,
        (if 1 - halfReTr (g * a⁻¹) ≤ ε then (1 : ℝ) else 0) *
          Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar) ≤
      (1 - singlePlaqBadMin 6 β ε' δ) *
        (∫ g : SU2Mat, Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar) := by
  -- Step 1: Change variables `g ↦ g * h` by right-invariance of `su2Haar` so the tilt is centered at `1`.
  let a' : SU2Mat := a * h⁻¹
  have hmp_rh : MeasurePreserving (fun g : SU2Mat => g * h) su2Haar su2Haar :=
    ⟨(continuous_mul_const h).measurable,
      Measure.IsMulRightInvariant.map_mul_right_eq_self (μ := su2Haar) h⟩
  have hmeas_w : Measurable (fun g : SU2Mat => Real.exp (t * halfReTr (g * h⁻¹))) :=
    (measurable_const.mul (measurable_halfReTr.comp (continuous_mul_const h⁻¹).measurable)).exp
  have hmeas_good : Measurable (fun g : SU2Mat => if 1 - halfReTr (g * a⁻¹) ≤ ε then (1 : ℝ) else 0) :=
    Measurable.ite
      (measurableSet_le (measurable_const.sub (measurable_halfReTr.comp (continuous_mul_const a⁻¹).measurable))
        measurable_const)
      measurable_const measurable_const
  have hL_shift : (∫ g : SU2Mat,
        (if 1 - halfReTr (g * a⁻¹) ≤ ε then (1 : ℝ) else 0) *
          Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar) =
      ∫ g : SU2Mat,
        (if 1 - halfReTr (g * a'⁻¹) ≤ ε then (1 : ℝ) else 0) *
          Real.exp (t * halfReTr g) ∂su2Haar := by
    have hmap := integral_map (μ := su2Haar) (φ := fun g => g * h)
      hmp_rh.measurable.aemeasurable (hmeas_good.mul hmeas_w).aestronglyMeasurable
    rw [hmp_rh.map_eq] at hmap
    calc (∫ g : SU2Mat,
            (if 1 - halfReTr (g * a⁻¹) ≤ ε then (1 : ℝ) else 0) *
              Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar)
        = ∫ x : SU2Mat,
            ((fun g => if 1 - halfReTr (g * a⁻¹) ≤ ε then (1 : ℝ) else 0) *
              fun g => Real.exp (t * halfReTr (g * h⁻¹))) (x * h) ∂su2Haar := hmap
      _ = ∫ g : SU2Mat,
            (if 1 - halfReTr (g * a'⁻¹) ≤ ε then (1 : ℝ) else 0) *
              Real.exp (t * halfReTr g) ∂su2Haar := by
          refine integral_congr_ae (Eventually.of_forall fun g => ?_)
          dsimp only [Pi.mul_apply]
          have h1 : g * h * h⁻¹ = g := by simp [mul_assoc]
          have h2 : g * h * a⁻¹ = g * a'⁻¹ := by simp [a', mul_assoc]
          rw [h1, h2]
  have hR_shift : (∫ g : SU2Mat, Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar) =
      ∫ g : SU2Mat, Real.exp (t * halfReTr g) ∂su2Haar := by
    have hmap := integral_map (μ := su2Haar) (φ := fun g => g * h)
      hmp_rh.measurable.aemeasurable hmeas_w.aestronglyMeasurable
    rw [hmp_rh.map_eq] at hmap
    rw [hmap]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only
    have h1 : g * h * h⁻¹ = g := by simp [mul_assoc]
    rw [h1]
  rw [hL_shift, hR_shift]
  -- Step 2: Equivalent bad-set lower bound:
  -- `∫_{Bad} exp(t * halfReTr g) ≥ singlePlaqBadMin 6 β ε' δ * ∫ exp(t * halfReTr g)`
  -- where `Bad := {g | ε' ≤ 1 - halfReTr (g * a'⁻¹)} ⊆ {g | ¬ (1 - halfReTr (g * a'⁻¹) ≤ ε)}`.
  let w : SU2Mat → ℝ := fun g => Real.exp (t * halfReTr g)
  have hw_meas : Measurable w := (measurable_const.mul measurable_halfReTr).exp
  have hw_le : ∀ g : SU2Mat, w g ≤ Real.exp t := fun g => by
    dsimp only [w]
    exact Real.exp_le_exp.mpr (by nlinarith [(halfReTr_mem_Icc g).2])
  have hw_int : Integrable w su2Haar :=
    Integrable.of_bound hw_meas.aestronglyMeasurable (Real.exp t) (Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hw_le g)
  let Bad : Set SU2Mat := {g : SU2Mat | ε' ≤ 1 - halfReTr (g * a'⁻¹)}
  let Shell : Set SU2Mat := {g : SU2Mat | 1 - ε' - δ ≤ halfReTr g ∧ halfReTr g ≤ 1 - ε'}
  have hBad_meas : MeasurableSet Bad :=
    measurableSet_le measurable_const
      (measurable_const.sub (measurable_halfReTr.comp (continuous_mul_const a'⁻¹).measurable))
  have hShell_meas : MeasurableSet Shell :=
    (measurableSet_le measurable_const measurable_halfReTr).inter
      (measurableSet_le measurable_halfReTr measurable_const)
  -- For every `g ∈ Shell`, at least one of `g` or `g⁻¹` lies in `Bad`!
  have hcover : ∀ g ∈ Shell, g ∈ Bad ∨ g⁻¹ ∈ Bad := by
    intro g hg
    have hsum_id := su2Mat_latitude_involution_sum g a'
    have hg0 : 0 ≤ halfReTr g := by linarith [hg.1]
    have hg1 : halfReTr g ≤ 1 - ε' := hg.2
    have ha_le : halfReTr a' ≤ 1 := (halfReTr_mem_Icc a').2
    have hprod_le : halfReTr g * halfReTr a' ≤ 1 - ε' := by nlinarith
    by_contra hneither
    simp only [not_or, Bad, Set.mem_setOf_eq, not_le] at hneither
    linarith
  -- Involution `g ↦ g⁻¹` preserves `su2Haar` (compact group unimodularity) and `w g`!
  have hmp_inv : MeasurePreserving (fun g : SU2Mat => g⁻¹) su2Haar su2Haar :=
    measurePreserving_inv_su2Haar
  have hBad_inv : (∫ g, Bad.indicator w g⁻¹ ∂su2Haar) = ∫ g, Bad.indicator w g ∂su2Haar := by
    have hmap := integral_map (μ := su2Haar) (φ := fun g : SU2Mat => g⁻¹)
      hmp_inv.measurable.aemeasurable (hw_meas.indicator hBad_meas).aestronglyMeasurable
    rw [hmp_inv.map_eq] at hmap
    exact hmap.symm
  -- Pointwise inequality: `Shell.indicator w g ≤ Bad.indicator w g + Bad.indicator w g⁻¹`
  have hpt_shell : ∀ g : SU2Mat, Shell.indicator w g ≤ Bad.indicator w g + Bad.indicator w g⁻¹ := by
    intro g
    by_cases hgs : g ∈ Shell
    · rw [Set.indicator_of_mem hgs]
      rcases hcover g hgs with h1 | h2
      · rw [Set.indicator_of_mem h1]
        have hnn : 0 ≤ Bad.indicator w g⁻¹ :=
          Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
        linarith
      · rw [Set.indicator_of_mem h2]
        have hweq : w g⁻¹ = w g := by dsimp only [w]; rw [halfReTr_inv_eq]
        have hnn : 0 ≤ Bad.indicator w g :=
          Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
        linarith
    · rw [Set.indicator_of_notMem hgs]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
        (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
  have hBad_int : Integrable (Bad.indicator w) su2Haar := hw_int.indicator hBad_meas
  have hBad_inv_int : Integrable (fun g => Bad.indicator w g⁻¹) su2Haar :=
    Integrable.of_bound ((hw_meas.indicator hBad_meas).comp continuous_inv.measurable).aestronglyMeasurable
      (Real.exp t) (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)]
        by_cases h : g⁻¹ ∈ Bad
        · rw [Set.indicator_of_mem h]; exact hw_le g⁻¹
        · rw [Set.indicator_of_notMem h]; exact (Real.exp_pos _).le)
  have hShell_int : Integrable (Shell.indicator w) su2Haar := hw_int.indicator hShell_meas
  have htwo_Bad : (∫ g, Shell.indicator w g ∂su2Haar) ≤ 2 * ∫ g, Bad.indicator w g ∂su2Haar := by
    calc (∫ g, Shell.indicator w g ∂su2Haar)
        ≤ ∫ g, (Bad.indicator w g + Bad.indicator w g⁻¹) ∂su2Haar :=
          integral_mono hShell_int (hBad_int.add hBad_inv_int) hpt_shell
      _ = (∫ g, Bad.indicator w g ∂su2Haar) + ∫ g, Bad.indicator w g⁻¹ ∂su2Haar :=
          integral_add hBad_int hBad_inv_int
      _ = 2 * ∫ g, Bad.indicator w g ∂su2Haar := by rw [hBad_inv]; ring
  -- Lower bound on `∫ Shell.indicator w`: on `Shell`, `w g ≥ exp (t * (1 - ε' - δ))`
  have hShell_lb : Real.exp (t * (1 - ε' - δ)) * (su2Haar Shell).toReal ≤
      ∫ g, Shell.indicator w g ∂su2Haar := by
    have hconst_int : Integrable (Shell.indicator (fun _ => Real.exp (t * (1 - ε' - δ)))) su2Haar :=
      (integrable_const _).indicator hShell_meas
    calc Real.exp (t * (1 - ε' - δ)) * (su2Haar Shell).toReal
        = ∫ g, Shell.indicator (fun _ => Real.exp (t * (1 - ε' - δ))) g ∂su2Haar := by
          rw [integral_indicator hShell_meas, setIntegral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ ∫ g, Shell.indicator w g ∂su2Haar := by
          refine integral_mono hconst_int hShell_int fun g => ?_
          by_cases hgs : g ∈ Shell
          · rw [Set.indicator_of_mem hgs, Set.indicator_of_mem hgs]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgs.1 ht0)
          · rw [Set.indicator_of_notMem hgs, Set.indicator_of_notMem hgs]
  -- Upper bound on `∫ w`: `∫ w ≤ exp t`
  have hZ_ub : (∫ g, w g ∂su2Haar) ≤ Real.exp t := by
    calc (∫ g, w g ∂su2Haar)
        ≤ ∫ _g, Real.exp t ∂su2Haar := integral_mono hw_int (integrable_const _) hw_le
      _ = Real.exp t := by rw [integral_const, probReal_univ, one_smul]
  have hZ_pos : 0 < ∫ g, w g ∂su2Haar := by
    have hlb : Real.exp (-t) ≤ ∫ g, w g ∂su2Haar := by
      calc Real.exp (-t) = ∫ _g, Real.exp (-t) ∂su2Haar := by
            rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ g, w g ∂su2Haar := integral_mono (integrable_const _) hw_int fun g => by
            dsimp only [w]
            exact Real.exp_le_exp.mpr (by nlinarith [(halfReTr_mem_Icc g).1])
    exact lt_of_lt_of_le (Real.exp_pos _) hlb
  -- Combine into `singlePlaqBadMin 6 β ε' δ * ∫ w ≤ ∫ Bad.indicator w`
  have hBad_lb : singlePlaqBadMin 6 β ε' δ * (∫ g, w g ∂su2Haar) ≤
      ∫ g, Bad.indicator w g ∂su2Haar := by
    have hsh := su2Haar_latitude_shell_lower_bound hε' hδ hsum
    have hexp_le : Real.exp (-6 * β * (ε' + δ)) ≤ Real.exp (-t * (ε' + δ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hmul_exp : Real.exp (-t * (ε' + δ)) * Real.exp t = Real.exp (t * (1 - ε' - δ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpref_nn : 0 ≤ δ * Real.sqrt (ε' * (2 - ε')) / Real.pi := by
      have : 0 ≤ ε' * (2 - ε') := by nlinarith
      positivity
    unfold singlePlaqBadMin
    calc (δ * Real.sqrt (ε' * (2 - ε')) / Real.pi) * Real.exp (-6 * β * (ε' + δ)) * (∫ g, w g ∂su2Haar)
        ≤ (δ * Real.sqrt (ε' * (2 - ε')) / Real.pi) * Real.exp (-t * (ε' + δ)) * Real.exp t := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hpref_nn) hZ_ub hZ_pos.le
            (mul_nonneg hpref_nn (Real.exp_pos _).le)
      _ = (1 / 2 : ℝ) * (Real.exp (t * (1 - ε' - δ)) * (2 * δ * Real.sqrt (ε' * (2 - ε')) / Real.pi)) := by
          rw [mul_assoc, hmul_exp]; ring
      _ ≤ (1 / 2 : ℝ) * (Real.exp (t * (1 - ε' - δ)) * (su2Haar Shell).toReal) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsh (Real.exp_pos _).le) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (∫ g, Shell.indicator w g ∂su2Haar) := by
          exact mul_le_mul_of_nonneg_left hShell_lb (by norm_num)
      _ ≤ ∫ g, Bad.indicator w g ∂su2Haar := by linarith [htwo_Bad]
  -- Finally, `(if 1 - halfReTr (g * a'⁻¹) ≤ ε then 1 else 0) * w g ≤ w g - Bad.indicator w g`!
  have hpt_good : ∀ g : SU2Mat,
      (if 1 - halfReTr (g * a'⁻¹) ≤ ε then (1 : ℝ) else 0) * w g ≤ w g - Bad.indicator w g := by
    intro g
    by_cases hgood : 1 - halfReTr (g * a'⁻¹) ≤ ε
    · have hnotbad : g ∉ Bad := by
        simp only [Bad, Set.mem_setOf_eq, not_le]; linarith
      rw [if_pos hgood, one_mul, Set.indicator_of_notMem hnotbad, sub_zero]
    · rw [if_neg hgood, zero_mul]
      by_cases hbad : g ∈ Bad
      · rw [Set.indicator_of_mem hbad, sub_self]
      · rw [Set.indicator_of_notMem hbad, sub_zero]; exact (Real.exp_pos _).le
  have hgood_int : Integrable (fun g : SU2Mat =>
      (if 1 - halfReTr (g * a'⁻¹) ≤ ε then (1 : ℝ) else 0) * w g) su2Haar := by
    have hm : Measurable (fun g : SU2Mat =>
        (if 1 - halfReTr (g * a'⁻¹) ≤ ε then (1 : ℝ) else 0) * w g) :=
      (Measurable.ite
        (measurableSet_le (measurable_const.sub (measurable_halfReTr.comp (continuous_mul_const a'⁻¹).measurable))
          measurable_const)
        measurable_const measurable_const).mul hw_meas
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp t) (Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    by_cases hgood : 1 - halfReTr (g * a'⁻¹) ≤ ε
    · rw [if_pos hgood, abs_one, one_mul]; exact hw_le g
    · rw [if_neg hgood, abs_zero, zero_mul]; exact (Real.exp_pos _).le
  calc (∫ g, (if 1 - halfReTr (g * a'⁻¹) ≤ ε then (1 : ℝ) else 0) * w g ∂su2Haar)
      ≤ ∫ g, (w g - Bad.indicator w g) ∂su2Haar :=
        integral_mono hgood_int (hw_int.sub hBad_int) hpt_good
    _ = (∫ g, w g ∂su2Haar) - ∫ g, Bad.indicator w g ∂su2Haar := integral_sub hw_int hBad_int
    _ ≤ (1 - singlePlaqBadMin 6 β ε' δ) * (∫ g, w g ∂su2Haar) := by linarith [hBad_lb]

end SingleLinkTiltedBound

-- ============================================================================
-- Section 2: Exact RS-2 Gap-Plane Geometry (`B ≥ 4, m ≥ 1, L = 2 * m * B`)
-- ============================================================================

section GapPlaneGeometry

/-- The `z`-coordinate of the chosen RS-2 gap plane for shift class `s : ShiftClass`:
`2 * B - 2` if `s.2.2 = 0`, and `B - 2` if `s.2.2 = 1`. -/
def gapPlaneZ (L B m : ℕ) [NeZero L] (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B)
    (s : ShiftClass) : Fin L :=
  have h2BL : 2 * B ≤ L := by
    rw [hL]; calc 2 * B = 2 * 1 * B := by ring
      _ ≤ 2 * m * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 hm)
  if s.2.2 = 0 then ⟨2 * B - 2, by omega⟩ else ⟨B - 2, by omega⟩

/-- The gap plane `z = gapPlaneZ L B m hB hm hL s` lies outside EVERY 1D block in shift `s.2.2`. -/
lemma gapPlaneZ_not_inBlock1D {L B m : ℕ} [NeZero L]
    (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B) (s : ShiftClass) (j : Fin m) :
    ¬ inBlock1D L B m s.2.2 j (gapPlaneZ L B m hB hm hL s) := by
  intro hmem
  have hlt := hmem.2
  unfold gapPlaneZ shiftedCoord at hlt
  have h2BL : 2 * B ≤ L := by
    rw [hL]; calc 2 * B = 2 * 1 * B := by ring
      _ ≤ 2 * m * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 hm)
  by_cases hs : s.2.2 = 0
  · rw [if_pos hs, hs] at hlt
    simp only [Fin.val_zero, zero_mul, add_zero] at hlt
    have hmodL : (2 * B - 2) % L = 2 * B - 2 := Nat.mod_eq_of_lt (by omega)
    rw [hmodL, Nat.mod_eq_of_lt (by omega : 2 * B - 2 < 2 * B)] at hlt
    omega
  · rw [if_neg hs] at hlt
    have hs1 : s.2.2.val = 1 := by
      have := s.2.2.isLt
      have hne : s.2.2.val ≠ 0 := fun h => hs (Fin.ext h)
      omega
    rw [hs1, one_mul] at hlt
    have hsum : B - 2 + B = 2 * B - 2 := by omega
    rw [hsum] at hlt
    have hmodL : (2 * B - 2) % L = 2 * B - 2 := Nat.mod_eq_of_lt (by omega)
    rw [hmodL, Nat.mod_eq_of_lt (by omega : 2 * B - 2 < 2 * B)] at hlt
    omega

/-- Every edge whose base site has `z = gapPlaneZ` is NOT in `activeBlockEdges L B m s`. -/
lemma edge_in_gapPlane_not_mem_activeBlockEdges {L B m : ℕ} [NeZero L]
    (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B) (s : ShiftClass)
    (e : (spatialTorus3D L).Edge) (hz : e.1.2.2 = gapPlaneZ L B m hB hm hL s) :
    e ∉ activeBlockEdges L B m s := by
  intro he
  simp only [activeBlockEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
    torusOverlappingBlock, Finset.mem_filter] at he
  rcases he with ⟨j, _, _, hjz⟩
  rw [hz] at hjz
  exact gapPlaneZ_not_inBlock1D hB hm hL s j.2.2 hjz

/-- Selected `x`-links in every other `y`-row of the gap plane `z = gapPlaneZ`:
`((x, ⟨2 * j.val, _⟩, gapPlaneZ), 0)` for `x : Fin L`, `j : Fin (m * B)`. -/
def gapPlaneSelEdges (L B m : ℕ) [NeZero L] (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B)
    (s : ShiftClass) : Finset (spatialTorus3D L).Edge :=
  Finset.univ.image fun p : Fin L × Fin (m * B) =>
    ((p.1, (⟨2 * p.2.val, by
        have hp := p.2.isLt
        have hL' : L = 2 * (m * B) := by rw [hL, mul_assoc]
        omega⟩ : Fin L),
        gapPlaneZ L B m hB hm hL s),
      (⟨0, by omega⟩ : Fin 3))

/-- Exact cardinality of `gapPlaneSelEdges`: `L * (m * B) = L² / 2`. -/
lemma gapPlaneSelEdges_card {L B m : ℕ} [NeZero L]
    (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B) (s : ShiftClass) :
    (gapPlaneSelEdges L B m hB hm hL s).card = L * (m * B) := by
  unfold gapPlaneSelEdges
  rw [Finset.card_image_of_injective]
  · simp [Fintype.card_prod]
  · intro p₁ p₂ heq
    have hx : p₁.1 = p₂.1 := by
      have := congrArg (fun e : (spatialTorus3D L).Edge => e.1.1) heq
      exact this
    have hy : 2 * p₁.2.val = 2 * p₂.2.val := by
      have := congrArg (fun e : (spatialTorus3D L).Edge => e.1.2.1.val) heq
      exact this
    exact Prod.ext hx (Fin.ext (by omega))

/-- Every selected edge has `dir = 0`, even `y`-coordinate, and `z = gapPlaneZ`. -/
lemma mem_gapPlaneSelEdges_props {L B m : ℕ} [NeZero L]
    (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B) (s : ShiftClass)
    {e : (spatialTorus3D L).Edge} (he : e ∈ gapPlaneSelEdges L B m hB hm hL s) :
    e.2 = ⟨0, by omega⟩ ∧ e.1.2.1.val % 2 = 0 ∧ e.1.2.2 = gapPlaneZ L B m hB hm hL s := by
  simp only [gapPlaneSelEdges, Finset.mem_image, Finset.mem_univ, true_and] at he
  rcases he with ⟨p, rfl⟩
  exact ⟨rfl, by simp, rfl⟩

/-- The `xy`-test plaquette attached to an edge `e`: `(e.1, 0)`. -/
def gapPlaneTestPlaq {L : ℕ} [NeZero L] (e : (spatialTorus3D L).Edge) :
    (spatialTorus3D L).Plaq :=
  (e.1, ⟨0, by omega⟩)

/-- Every edge of `gapPlaneTestPlaq e` for `e ∈ gapPlaneSelEdges` is exterior (`∉ activeBlockEdges`). -/
lemma gapPlaneTestPlaq_exterior {L B m : ℕ} [NeZero L]
    (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B) (s : ShiftClass)
    {e : (spatialTorus3D L).Edge} (he : e ∈ gapPlaneSelEdges L B m hB hm hL s) (k : Fin 4) :
    plaqEdge (spatialTorus3D L) (gapPlaneTestPlaq e) k ∉ activeBlockEdges L B m s := by
  have hz := (mem_gapPlaneSelEdges_props hB hm hL s he).2.2
  refine edge_in_gapPlane_not_mem_activeBlockEdges hB hm hL s _ ?_
  fin_cases k <;> simp [plaqEdge, gapPlaneTestPlaq, spatialTorus3D, hz]

/-- The 3-link spatial staple of `gapPlaneTestPlaq e` opposite to `e` (independent of `U e`). -/
def gapPlaneTestStaple {L : ℕ} [NeZero L] (U : SpatialConfig (spatialTorus3D L))
    (e : (spatialTorus3D L).Edge) : SU2Mat :=
  U ((spatialTorus3D L).p3 (gapPlaneTestPlaq e)) *
    U ((spatialTorus3D L).p2 (gapPlaneTestPlaq e)) *
    (U ((spatialTorus3D L).p1 (gapPlaneTestPlaq e)))⁻¹

/-- For `e ∈ gapPlaneSelEdges`, updating `U` at `e` by `g` gives
`plaqHolonomy (update U e g) (gapPlaneTestPlaq e) = g * (gapPlaneTestStaple U e)⁻¹`. -/
lemma gapPlaneTestPlaq_holonomy_update {L B m : ℕ} [NeZero L]
    (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B) (s : ShiftClass)
    {e : (spatialTorus3D L).Edge} (he : e ∈ gapPlaneSelEdges L B m hB hm hL s)
    (U : SpatialConfig (spatialTorus3D L)) (g : SU2Mat) :
    plaqHolonomy (spatialTorus3D L) (Function.update U e g) (gapPlaneTestPlaq e) =
      g * (gapPlaneTestStaple U e)⁻¹ := by
  have hdir := (mem_gapPlaneSelEdges_props hB hm hL s he).1
  have hp0 : (spatialTorus3D L).p0 (gapPlaneTestPlaq e) = e := by
    cases e with | mk site dir =>
      simp only at hdir; subst hdir; rfl
  have hp1_ne : (spatialTorus3D L).p1 (gapPlaneTestPlaq e) ≠ e := by
    intro h
    have := congrArg Prod.snd h
    simp [spatialTorus3D, gapPlaneTestPlaq, hdir] at this
  have hp3_ne : (spatialTorus3D L).p3 (gapPlaneTestPlaq e) ≠ e := by
    intro h
    have := congrArg Prod.snd h
    simp [spatialTorus3D, gapPlaneTestPlaq, hdir] at this
  have hp2_ne : (spatialTorus3D L).p2 (gapPlaneTestPlaq e) ≠ e := by
    intro h
    have hy := congrArg (fun x : (spatialTorus3D L).Edge => x.1.2.1) h
    simp only [spatialTorus3D, gapPlaneTestPlaq] at hy
    have h1val : (1 : Fin L).val = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by nlinarith)
    have h1ne0 : (1 : Fin L) ≠ 0 := by
      intro h0; have := congrArg Fin.val h0; rw [h1val, Fin.val_zero] at this; omega
    have hy' : e.1.2.1 + 1 = e.1.2.1 + 0 := by simpa using hy
    exact h1ne0 (add_left_cancel hy')
  unfold plaqHolonomy gapPlaneTestStaple
  rw [hp0, Function.update_self, Function.update_of_ne hp1_ne,
    Function.update_of_ne hp2_ne, Function.update_of_ne hp3_ne]
  simp [mul_assoc]

/-- For distinct `e₁ ≠ e₂` in `gapPlaneSelEdges`, `gapPlaneTestPlaq e₂` does NOT contain `e₁`,
so updating `U` at `e₁` leaves `plaqHolonomy U (gapPlaneTestPlaq e₂)` unchanged! -/
lemma gapPlaneTestPlaq_indep_of_other_sel {L B m : ℕ} [NeZero L]
    (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B) (s : ShiftClass)
    {e₁ e₂ : (spatialTorus3D L).Edge}
    (he₁ : e₁ ∈ gapPlaneSelEdges L B m hB hm hL s)
    (he₂ : e₂ ∈ gapPlaneSelEdges L B m hB hm hL s)
    (hne : e₁ ≠ e₂) (U : SpatialConfig (spatialTorus3D L)) (g : SU2Mat) :
    plaqHolonomy (spatialTorus3D L) (Function.update U e₁ g) (gapPlaneTestPlaq e₂) =
      plaqHolonomy (spatialTorus3D L) U (gapPlaneTestPlaq e₂) := by
  have h1 := mem_gapPlaneSelEdges_props hB hm hL s he₁
  have h2 := mem_gapPlaneSelEdges_props hB hm hL s he₂
  have hp0_ne : (spatialTorus3D L).p0 (gapPlaneTestPlaq e₂) ≠ e₁ := by
    have hp0 : (spatialTorus3D L).p0 (gapPlaneTestPlaq e₂) = e₂ := by
      cases e₂ with | mk site dir =>
        simp only at h2; rcases h2 with ⟨rfl, _, _⟩; rfl
    rw [hp0]; exact hne.symm
  have hp1_ne : (spatialTorus3D L).p1 (gapPlaneTestPlaq e₂) ≠ e₁ := by
    intro h; have := congrArg Prod.snd h; simp [spatialTorus3D, gapPlaneTestPlaq, h1.1] at this
  have hp3_ne : (spatialTorus3D L).p3 (gapPlaneTestPlaq e₂) ≠ e₁ := by
    intro h; have := congrArg Prod.snd h; simp [spatialTorus3D, gapPlaneTestPlaq, h1.1] at this
  have hp2_ne : (spatialTorus3D L).p2 (gapPlaneTestPlaq e₂) ≠ e₁ := by
    intro h
    have hy := congrArg (fun x : (spatialTorus3D L).Edge => x.1.2.1.val) h
    simp only [spatialTorus3D, gapPlaneTestPlaq] at hy
    have h1val : (1 : Fin L).val = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by nlinarith)
    have hadd : (e₂.1.2.1 + 1).val = (e₂.1.2.1.val + 1) % L := by
      rw [Fin.val_add, h1val]
    rw [hadd] at hy
    have hevenL : 2 ∣ L := ⟨m * B, by rw [hL]; ring⟩
    have hmod2 : ((e₂.1.2.1.val + 1) % L) % 2 = (e₂.1.2.1.val + 1) % 2 :=
      Nat.mod_mod_of_dvd _ hevenL
    have hpar : e₁.1.2.1.val % 2 = 1 := by
      rw [← hy, hmod2]; omega
    omega
  unfold plaqHolonomy
  rw [Function.update_of_ne hp0_ne, Function.update_of_ne hp1_ne,
    Function.update_of_ne hp2_ne, Function.update_of_ne hp3_ne]

end GapPlaneGeometry

-- ============================================================================
-- Section 3: Exact 3-Slice Conditional Upper Bound on `groundStateMeasure E`
--            and `threeSliceLaw E`
-- ============================================================================

section ThreeSliceUpperBound

/-- Product indicator that every edge `e ∈ S_sub` has good test plaquette `gapPlaneTestPlaq e`. -/
noncomputable def selGoodInd {L : ℕ} [NeZero L] (ε : ℝ) (S_sub : Finset (spatialTorus3D L).Edge)
    (U : SpatialConfig (spatialTorus3D L)) : ℝ :=
  ∏ e ∈ S_sub, if 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U (gapPlaneTestPlaq e)) ≤ ε
    then (1 : ℝ) else 0

lemma selGoodInd_nonneg {L : ℕ} [NeZero L] (ε : ℝ) (S_sub : Finset (spatialTorus3D L).Edge)
    (U : SpatialConfig (spatialTorus3D L)) : 0 ≤ selGoodInd ε S_sub U :=
  Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num

lemma selGoodInd_le_one {L : ℕ} [NeZero L] (ε : ℝ) (S_sub : Finset (spatialTorus3D L).Edge)
    (U : SpatialConfig (spatialTorus3D L)) : selGoodInd ε S_sub U ≤ 1 :=
  Finset.prod_le_one (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)

private lemma measurable_plaqHolonomy_local (S : SpatialSlice) (p : S.Plaq) :
    Measurable (fun U : SpatialConfig S => plaqHolonomy S U p) := by
  unfold plaqHolonomy
  exact (((measurable_pi_apply (S.p0 p)).mul (measurable_pi_apply (S.p1 p))).mul
    (continuous_inv.measurable.comp (measurable_pi_apply (S.p2 p)))).mul
    (continuous_inv.measurable.comp (measurable_pi_apply (S.p3 p)))

lemma measurable_selGoodInd {L : ℕ} [NeZero L] (ε : ℝ) (S_sub : Finset (spatialTorus3D L).Edge) :
    Measurable (selGoodInd (L := L) ε S_sub) := by
  unfold selGoodInd
  refine Finset.measurable_prod S_sub fun e _ => ?_
  exact Measurable.ite
    (measurableSet_le
      (measurable_const.sub (measurable_halfReTr.comp
        (measurable_plaqHolonomy_local (spatialTorus3D L) (gapPlaneTestPlaq e))))
      measurable_const)
    measurable_const measurable_const

private lemma measurable_update_local (S : SpatialSlice) (e₀ : S.Edge) :
    Measurable (fun p : SpatialConfig S × SU2Mat => Function.update p.1 e₀ p.2) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases he : e = e₀
  · subst he
    have : (fun p : SpatialConfig S × SU2Mat => Function.update p.1 e p.2 e) = Prod.snd := by
      ext p; simp
    rw [this]; exact measurable_snd
  · have : (fun p : SpatialConfig S × SU2Mat => Function.update p.1 e₀ p.2 e) =
        fun p => p.1 e := by
      ext p; simp [he]
    rw [this]; exact (measurable_pi_apply e).comp measurable_fst

/-- Helper: single-link coordinate replacement preserves `sliceHaar S`. -/
private lemma integral_sliceHaar_update_local (S : SpatialSlice) (e₀ : S.Edge)
    {G : SpatialConfig S → ℝ} (hG_meas : Measurable G) {M : ℝ} (hG_bd : ∀ U, |G U| ≤ M) :
    ∫ U, G U ∂(sliceHaar S) =
      ∫ U, (∫ g, G (Function.update U e₀ g) ∂su2Haar) ∂(sliceHaar S) := by
  let upd : SpatialConfig S × SU2Mat → SpatialConfig S := fun p => Function.update p.1 e₀ p.2
  have hupd_meas : Measurable upd := measurable_update_local S e₀
  have hmp : MeasurePreserving upd ((sliceHaar S).prod su2Haar) (sliceHaar S) := by
    refine ⟨hupd_meas, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hupd_meas (MeasurableSet.univ_pi hs)]
    have hpre : upd ⁻¹' Set.univ.pi s =
        (Set.univ.pi (Function.update s e₀ Set.univ)) ×ˢ (s e₀) := by
      ext ⟨U, g⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, upd]
      constructor
      · intro h
        refine ⟨fun e => ?_, ?_⟩
        · by_cases he : e = e₀
          · subst he; simp
          · rw [Function.update_of_ne he]; have h1 := h e; rwa [Function.update_of_ne he] at h1
        · have h0 := h e₀; rwa [Function.update_self] at h0
      · rintro ⟨h1, h2⟩ e
        by_cases he : e = e₀
        · subst he; rwa [Function.update_self]
        · rw [Function.update_of_ne he]; have h1e := h1 e; rwa [Function.update_of_ne he] at h1e
    rw [hpre, Measure.prod_prod]
    dsimp only [sliceHaar]
    rw [Measure.pi_pi]
    rw [← Finset.mul_prod_erase Finset.univ (fun e => su2Haar (Function.update s e₀ Set.univ e))
          (Finset.mem_univ e₀),
        Function.update_self, measure_univ, one_mul,
        ← Finset.mul_prod_erase Finset.univ (fun e => su2Haar (s e)) (Finset.mem_univ e₀),
        mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun e he => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  have hint_prod : Integrable (fun p : SpatialConfig S × SU2Mat => G (upd p))
      ((sliceHaar S).prod su2Haar) :=
    Integrable.of_bound (hG_meas.comp hupd_meas).aestronglyMeasurable M
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hG_bd _)
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hupd_meas.aemeasurable hG_meas.aestronglyMeasurable, integral_prod _ hint_prod]

private lemma measurable_twoStepWeight_local (S : SpatialSlice) (β : ℝ)
    (U₀ U₂ : SpatialConfig S) :
    Measurable (fun U₁ : SpatialConfig S =>
      wilsonTransferKernel S β U₀ U₁ * wilsonTransferKernel S β U₁ U₂) :=
  (measurable_wilsonTransferKernel_comp S β measurable_const measurable_id).mul
    (measurable_wilsonTransferKernel_comp S β measurable_id measurable_const)

/-- **Core Inductive Factorization Bound (fixed adjacent slices `(U₀, U₂)`, cancelling `ψ₀`):**
For every subset `S_sub ⊆ gapPlaneSelEdges L B m hB hm hL s`,
  `∫ U₁, selGoodInd ε S_sub U₁ * K_β(U₀, U₁) * K_β(U₁, U₂) ∂sliceHaar`
    `≤ (1 - singlePlaqBadMin 6 β ε' δ) ^ S_sub.card * ∫ U₁, K_β(U₀, U₁) * K_β(U₁, U₂) ∂sliceHaar`. -/
theorem twoStepKernel_selGood_le_pow {L B m : ℕ} [NeZero L]
    (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B) (s : ShiftClass)
    {β ε ε' δ : ℝ} (hβ : 0 ≤ β) (hε_lt : ε < ε') (hε' : 0 < ε') (hδ : 0 < δ) (hsum : ε' + δ ≤ 1)
    (U₀ U₂ : SpatialConfig (spatialTorus3D L)) :
    ∀ S_sub : Finset (spatialTorus3D L).Edge,
      S_sub ⊆ gapPlaneSelEdges L B m hB hm hL s →
      (∫ U₁, selGoodInd ε S_sub U₁ *
          (wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
            wilsonTransferKernel (spatialTorus3D L) β U₁ U₂) ∂(sliceHaar (spatialTorus3D L))) ≤
        (1 - singlePlaqBadMin 6 β ε' δ) ^ S_sub.card *
          (∫ U₁, wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
            wilsonTransferKernel (spatialTorus3D L) β U₁ U₂ ∂(sliceHaar (spatialTorus3D L))) := by
  have hL2 : 2 ≤ L := by nlinarith
  set p := singlePlaqBadMin 6 β ε' δ
  have hp_pos : 0 < p := singlePlaqBadMin_pos hε' (by linarith) hδ
  have h1mp_nn : 0 ≤ 1 - p := by
    have h1 := su2Mat_tilted_good_upper_bound hβ le_rfl (by linarith : (0 : ℝ) ≤ 6 * β)
      hε_lt hε' hδ hsum 1 1
    have hZ1 : (∫ _g : SU2Mat, Real.exp (0 * halfReTr (_g * 1⁻¹)) ∂su2Haar) = 1 := by
      simp [integral_const, probReal_univ]
    have hL0 : 0 ≤ ∫ g : SU2Mat,
        (if 1 - halfReTr (g * 1⁻¹) ≤ ε then (1 : ℝ) else 0) *
          Real.exp (0 * halfReTr (g * 1⁻¹)) ∂su2Haar :=
      integral_nonneg fun g => mul_nonneg (by split_ifs <;> norm_num) (Real.exp_pos _).le
    rw [hZ1, mul_one] at h1
    linarith
  set W : SpatialConfig (spatialTorus3D L) → ℝ := fun U₁ =>
    wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ *
      wilsonTransferKernel (spatialTorus3D L) β U₁ U₂
  have hW_meas : Measurable W :=
    measurable_twoStepWeight_local (spatialTorus3D L) β U₀ U₂
  have hW_pos : ∀ U₁, 0 < W U₁ := fun U₁ =>
    mul_pos (wilsonTransferKernel_pos _ _ _ _) (wilsonTransferKernel_pos _ _ _ _)
  set M_W := (kernelCMax (spatialTorus3D L) |β|) ^ 2
  have hW_bd : ∀ U₁, |W U₁| ≤ M_W := fun U₁ => by
    rw [abs_of_pos (hW_pos U₁)]
    dsimp only [W, M_W]
    rw [sq]
    exact mul_le_mul (wilsonTransferKernel_bounds_abs _ _ _ _).2
      (wilsonTransferKernel_bounds_abs _ _ _ _).2
      (wilsonTransferKernel_pos _ _ _ _).le (kernelCMax_pos _ _).le
  intro S_sub
  induction S_sub using Finset.induction_on with
  | empty =>
    intro _
    simp [selGoodInd, W]
  | @insert e₀ S' he₀ ih =>
    intro hsub
    have he₀_sel : e₀ ∈ gapPlaneSelEdges L B m hB hm hL s := hsub (Finset.mem_insert_self e₀ S')
    have hS'_sub : S' ⊆ gapPlaneSelEdges L B m hB hm hL s :=
      Finset.Subset.trans (Finset.subset_insert e₀ S') hsub
    have hind_indep : ∀ U₁ g, selGoodInd ε S' (Function.update U₁ e₀ g) = selGoodInd ε S' U₁ := by
      intro U₁ g
      unfold selGoodInd
      refine Finset.prod_congr rfl fun e he => ?_
      have hne : e₀ ≠ e := fun h => he₀ (h ▸ he)
      rw [gapPlaneTestPlaq_indep_of_other_sel hB hm hL s he₀_sel (hS'_sub he) hne U₁ g]
    have hmeas_ins : Measurable (fun U₁ => selGoodInd ε (insert e₀ S') U₁ * W U₁) :=
      (measurable_selGoodInd ε (insert e₀ S')).mul hW_meas
    have hbd_ins : ∀ U₁, |selGoodInd ε (insert e₀ S') U₁ * W U₁| ≤ M_W := fun U₁ => by
      rw [abs_mul, abs_of_nonneg (selGoodInd_nonneg _ _ _)]
      calc selGoodInd ε (insert e₀ S') U₁ * |W U₁| ≤ 1 * M_W :=
            mul_le_mul (selGoodInd_le_one _ _ _) (hW_bd U₁) (abs_nonneg _) zero_le_one
        _ = M_W := one_mul _
    have hmeas_S' : Measurable (fun U₁ => selGoodInd ε S' U₁ * W U₁) :=
      (measurable_selGoodInd ε S').mul hW_meas
    have hbd_S' : ∀ U₁, |selGoodInd ε S' U₁ * W U₁| ≤ M_W := fun U₁ => by
      rw [abs_mul, abs_of_nonneg (selGoodInd_nonneg _ _ _)]
      calc selGoodInd ε S' U₁ * |W U₁| ≤ 1 * M_W :=
            mul_le_mul (selGoodInd_le_one _ _ _) (hW_bd U₁) (abs_nonneg _) zero_le_one
        _ = M_W := one_mul _
    rw [integral_sliceHaar_update_local (spatialTorus3D L) e₀ hmeas_ins hbd_ins]
    -- Pointwise in `U₁`, bound the inner `g`-integral by `(1 - p) * ∫ g, selGoodInd ε S' (update U₁ e₀ g) * W (update U₁ e₀ g)`
    have hinner : ∀ U₁ : SpatialConfig (spatialTorus3D L),
        (∫ g : SU2Mat, selGoodInd ε (insert e₀ S') (Function.update U₁ e₀ g) *
            W (Function.update U₁ e₀ g) ∂su2Haar) ≤
        (1 - p) * (∫ g : SU2Mat, selGoodInd ε S' (Function.update U₁ e₀ g) *
            W (Function.update U₁ e₀ g) ∂su2Haar) := by
      intro U₁
      have hsplit : ∀ g : SU2Mat,
          selGoodInd ε (insert e₀ S') (Function.update U₁ e₀ g) * W (Function.update U₁ e₀ g) =
          selGoodInd ε S' U₁ *
            ((if 1 - halfReTr (g * (gapPlaneTestStaple U₁ e₀)⁻¹) ≤ ε then (1 : ℝ) else 0) *
              W (Function.update U₁ e₀ g)) := fun g => by
        have hS'eq : selGoodInd ε (insert e₀ S') (Function.update U₁ e₀ g) =
            (if 1 - halfReTr (g * (gapPlaneTestStaple U₁ e₀)⁻¹) ≤ ε then (1 : ℝ) else 0) *
              selGoodInd ε S' U₁ := by
          rw [selGoodInd, Finset.prod_insert he₀,
            gapPlaneTestPlaq_holonomy_update hB hm hL s he₀_sel U₁ g]
          exact congrArg ((if 1 - halfReTr (g * (gapPlaneTestStaple U₁ e₀)⁻¹) ≤ ε then (1 : ℝ) else 0) * ·)
            (hind_indep U₁ g)
        rw [hS'eq]; ring
      simp_rw [hsplit, integral_const_mul, hind_indep U₁]
      rw [integral_const_mul]
      rcases twoStepKernel_singleLink_staple_factor hL2 hβ U₀ U₁ U₂ e₀ with
        ⟨C_rest, t, h, hCpos, ht0, ht6, hfac⟩
      have hW_upd : ∀ g : SU2Mat, W (Function.update U₁ e₀ g) =
          C_rest * Real.exp (t * halfReTr (g * h⁻¹)) := hfac
      simp_rw [hW_upd, ← mul_assoc, mul_comm _ C_rest, mul_assoc, integral_const_mul]
      have h1link := su2Mat_tilted_good_upper_bound hβ ht0 ht6 hε_lt hε' hδ hsum h
        (gapPlaneTestStaple U₁ e₀)
      have hmul : C_rest * (∫ g, (if 1 - halfReTr (g * (gapPlaneTestStaple U₁ e₀)⁻¹) ≤ ε
            then (1 : ℝ) else 0) * Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar) ≤
          C_rest * ((1 - p) * ∫ g, Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar) :=
        mul_le_mul_of_nonneg_left h1link hCpos.le
      calc selGoodInd ε S' U₁ * (C_rest * (∫ g, (if 1 - halfReTr (g * (gapPlaneTestStaple U₁ e₀)⁻¹) ≤ ε
              then (1 : ℝ) else 0) * Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar))
          ≤ selGoodInd ε S' U₁ * (C_rest * ((1 - p) * ∫ g, Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar)) :=
            mul_le_mul_of_nonneg_left hmul (selGoodInd_nonneg _ _ _)
        _ = (1 - p) * (selGoodInd ε S' U₁ * (C_rest * ∫ g, Real.exp (t * halfReTr (g * h⁻¹)) ∂su2Haar)) := by
            ring
    have hint_L : Integrable (fun U₁ => ∫ g, selGoodInd ε (insert e₀ S') (Function.update U₁ e₀ g) *
        W (Function.update U₁ e₀ g) ∂su2Haar) (sliceHaar (spatialTorus3D L)) := by
      have hm_p : Measurable (fun q : SpatialConfig (spatialTorus3D L) × SU2Mat =>
          selGoodInd ε (insert e₀ S') (Function.update q.1 e₀ q.2) * W (Function.update q.1 e₀ q.2)) :=
        hmeas_ins.comp (measurable_update_local (spatialTorus3D L) e₀)
      exact (Integrable.of_bound hm_p.aestronglyMeasurable M_W (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs]; exact hbd_ins _)).integral_prod_left
    have hint_R : Integrable (fun U₁ => (1 - p) * ∫ g, selGoodInd ε S' (Function.update U₁ e₀ g) *
        W (Function.update U₁ e₀ g) ∂su2Haar) (sliceHaar (spatialTorus3D L)) := by
      have hm_p : Measurable (fun q : SpatialConfig (spatialTorus3D L) × SU2Mat =>
          selGoodInd ε S' (Function.update q.1 e₀ q.2) * W (Function.update q.1 e₀ q.2)) :=
        hmeas_S'.comp (measurable_update_local (spatialTorus3D L) e₀)
      exact ((Integrable.of_bound hm_p.aestronglyMeasurable M_W (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs]; exact hbd_S' _)).integral_prod_left).const_mul (1 - p)
    calc (∫ U₁, ∫ g, selGoodInd ε (insert e₀ S') (Function.update U₁ e₀ g) *
            W (Function.update U₁ e₀ g) ∂su2Haar ∂(sliceHaar (spatialTorus3D L)))
        ≤ ∫ U₁, (1 - p) * (∫ g, selGoodInd ε S' (Function.update U₁ e₀ g) *
            W (Function.update U₁ e₀ g) ∂su2Haar) ∂(sliceHaar (spatialTorus3D L)) :=
          integral_mono hint_L hint_R hinner
      _ = (1 - p) * ∫ U₁, (∫ g, selGoodInd ε S' (Function.update U₁ e₀ g) *
            W (Function.update U₁ e₀ g) ∂su2Haar) ∂(sliceHaar (spatialTorus3D L)) :=
          integral_const_mul _ _
      _ = (1 - p) * ∫ U₁, selGoodInd ε S' U₁ * W U₁ ∂(sliceHaar (spatialTorus3D L)) := by
          rw [← integral_sliceHaar_update_local (spatialTorus3D L) e₀ hmeas_S' hbd_S']
      _ ≤ (1 - p) * ((1 - p) ^ S'.card * ∫ U₁, W U₁ ∂(sliceHaar (spatialTorus3D L))) :=
          mul_le_mul_of_nonneg_left (ih hS'_sub) h1mp_nn
      _ = (1 - p) ^ (insert e₀ S').card * ∫ U₁, W U₁ ∂(sliceHaar (spatialTorus3D L)) := by
          rw [Finset.card_insert_of_notMem he₀, pow_succ', mul_assoc]

/-- Exact 3-slice integral representation of `∫ U₁, f U₁ ∂(groundStateMeasure E)` for any bounded
measurable `f : SpatialConfig S → ℝ`:
`∫ U₁, f U₁ ∂(groundStateMeasure E) =
  (E.r0 ^ 2)⁻¹ * ∫ U₀, E.ψ0 U₀ * (∫ U₂, E.ψ0 U₂ * (∫ U₁, f U₁ * K(U₀, U₁) * K(U₁, U₂)))`. -/
lemma groundStateMeasure_integral_eq_threeSlice {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) {f : SpatialConfig S → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ U, |f U| ≤ M) :
    ∫ U₁, f U₁ ∂(groundStateMeasure E) =
      (E.r0 ^ 2)⁻¹ *
        ∫ U₀, E.ψ0 U₀ *
          (∫ U₂, E.ψ0 U₂ *
            (∫ U₁, f U₁ * (wilsonTransferKernel S β U₀ U₁ * wilsonTransferKernel S β U₁ U₂)
              ∂(sliceHaar S)) ∂(sliceHaar S)) ∂(sliceHaar S) := by
  let fObs : BoundedMeasurableObs (SpatialConfig S) :=
    ⟨f, hf_meas, ⟨M, hf_bd⟩⟩
  change (∫ U₁, fObs U₁ ∂(groundStateMeasure E)) = _
  rw [integral_groundStateMeasure E fObs]
  have heig : ∀ U₁, E.ψ0 U₁ = E.r0⁻¹ * ∫ U, wilsonTransferKernel S β U₁ U * E.ψ0 U ∂(sliceHaar S) := by
    intro U₁
    have h1 : (transferOp S β E.ψ0) U₁ = E.r0 * E.ψ0 U₁ :=
      congrFun (congrArg BoundedMeasurableObs.toFun E.eigen) U₁
    have hr0 : E.r0 ≠ 0 := E.r0_pos.ne'
    change (∫ U, wilsonTransferKernel S β U₁ U * E.ψ0 U ∂(sliceHaar S)) = E.r0 * E.ψ0 U₁ at h1
    field_simp [hr0]
    linarith
  have hsym : ∀ U₀ U₁, wilsonTransferKernel S β U₀ U₁ = wilsonTransferKernel S β U₁ U₀ :=
    fun U₀ U₁ => wilsonTransferKernel_symm S β U₀ U₁
  have hrew : ∀ U₁, (E.ψ0 U₁) ^ 2 * f U₁ =
      (E.r0 ^ 2)⁻¹ *
        (∫ U₀, E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ ∂(sliceHaar S)) *
        (∫ U₂, E.ψ0 U₂ * wilsonTransferKernel S β U₁ U₂ ∂(sliceHaar S)) * f U₁ := by
    intro U₁
    have h1 := heig U₁
    have hL : (∫ U₀, E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ ∂(sliceHaar S)) =
        ∫ U₀, wilsonTransferKernel S β U₁ U₀ * E.ψ0 U₀ ∂(sliceHaar S) :=
      integral_congr_ae (Eventually.of_forall fun U₀ => by dsimp only; rw [hsym U₀ U₁, mul_comm])
    have hR : (∫ U₂, E.ψ0 U₂ * wilsonTransferKernel S β U₁ U₂ ∂(sliceHaar S)) =
        ∫ U₂, wilsonTransferKernel S β U₁ U₂ * E.ψ0 U₂ ∂(sliceHaar S) :=
      integral_congr_ae (Eventually.of_forall fun U₂ => by dsimp only; exact mul_comm _ _)
    rw [hL, hR, sq, h1]
    ring
  change (∫ U₁, (E.ψ0 U₁) ^ 2 * f U₁ ∂(sliceHaar S)) = _
  simp_rw [hrew]
  -- Swap `U₁` to the inside via 2 Fubini steps (`integral_integral_swap`)!
  obtain ⟨Mψ, hMψ⟩ := E.ψ0.bounded'
  have hMψ0 : 0 ≤ Mψ := (abs_nonneg _).trans (hMψ (fun _ => 1))
  set MK := kernelCMax S |β|
  have hMK0 : 0 ≤ MK := (kernelCMax_pos S |β|).le
  have hstep_inner : ∀ U₁,
      (E.r0 ^ 2)⁻¹ *
        (∫ U₀, E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ ∂(sliceHaar S)) *
        (∫ U₂, E.ψ0 U₂ * wilsonTransferKernel S β U₁ U₂ ∂(sliceHaar S)) * f U₁ =
      (E.r0 ^ 2)⁻¹ *
        ∫ U₀, ∫ U₂, E.ψ0 U₀ * E.ψ0 U₂ *
          (f U₁ * (wilsonTransferKernel S β U₀ U₁ * wilsonTransferKernel S β U₁ U₂))
          ∂(sliceHaar S) ∂(sliceHaar S) := by
    intro U₁
    have h1 : ∀ U₀, (∫ U₂, E.ψ0 U₀ * E.ψ0 U₂ *
          (f U₁ * (wilsonTransferKernel S β U₀ U₁ * wilsonTransferKernel S β U₁ U₂)) ∂(sliceHaar S)) =
        (E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * f U₁) *
          (∫ U₂, E.ψ0 U₂ * wilsonTransferKernel S β U₁ U₂ ∂(sliceHaar S)) := fun U₀ => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun U₂ => by ring)
    simp_rw [h1, integral_mul_const]
    ring
  simp_rw [hstep_inner]
  rw [integral_const_mul]
  congr 1
  -- Fubini: `∫ U₁, ∫ U₀, ∫ U₂, H U₀ U₁ U₂ = ∫ U₀, ∫ U₂, ∫ U₁, H U₀ U₁ U₂`
  let H : SpatialConfig S → SpatialConfig S → SpatialConfig S → ℝ := fun U₀ U₁ U₂ =>
    E.ψ0 U₀ * E.ψ0 U₂ * (f U₁ * (wilsonTransferKernel S β U₀ U₁ * wilsonTransferKernel S β U₁ U₂))
  have hH_meas : Measurable (fun z : SpatialConfig S × (SpatialConfig S × SpatialConfig S) =>
      H z.1 z.2.1 z.2.2) := by
    have m0 : Measurable (fun z : SpatialConfig S × (SpatialConfig S × SpatialConfig S) => z.1) := measurable_fst
    have m1 : Measurable (fun z : SpatialConfig S × (SpatialConfig S × SpatialConfig S) => z.2.1) :=
      measurable_fst.comp measurable_snd
    have m2 : Measurable (fun z : SpatialConfig S × (SpatialConfig S × SpatialConfig S) => z.2.2) :=
      measurable_snd.comp measurable_snd
    exact ((E.ψ0.measurable'.comp m0).mul (E.ψ0.measurable'.comp m2)).mul
      ((hf_meas.comp m1).mul
        (((measurable_wilsonTransferKernel S β).comp (m0.prodMk m1)).mul
          ((measurable_wilsonTransferKernel S β).comp (m1.prodMk m2))))
  have hH_bd : ∀ U₀ U₁ U₂, ‖H U₀ U₁ U₂‖ ≤ Mψ * Mψ * (M * (MK * MK)) := fun U₀ U₁ U₂ => by
    dsimp only [H]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (wilsonTransferKernel_pos _ _ _ _), abs_of_pos (wilsonTransferKernel_pos _ _ _ _)]
    exact mul_le_mul (mul_le_mul (hMψ U₀) (hMψ U₂) (abs_nonneg _) hMψ0)
      (mul_le_mul (hf_bd U₁)
        (mul_le_mul (wilsonTransferKernel_bounds_abs _ _ _ _).2
          (wilsonTransferKernel_bounds_abs _ _ _ _).2 (wilsonTransferKernel_pos _ _ _ _).le hMK0)
        (mul_nonneg (wilsonTransferKernel_pos _ _ _ _).le (wilsonTransferKernel_pos _ _ _ _).le) hM)
      (mul_nonneg (abs_nonneg _) (mul_nonneg (wilsonTransferKernel_pos _ _ _ _).le (wilsonTransferKernel_pos _ _ _ _).le))
      (mul_nonneg hMψ0 hMψ0)
  have hswap1 : (∫ U₁, ∫ U₀, ∫ U₂, H U₀ U₁ U₂ ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S)) =
      ∫ U₀, ∫ U₁, ∫ U₂, H U₀ U₁ U₂ ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) := by
    have hint10 : Integrable (Function.uncurry fun U₁ U₀ => ∫ U₂, H U₀ U₁ U₂ ∂(sliceHaar S))
        ((sliceHaar S).prod (sliceHaar S)) := by
      have hm : Measurable (fun q : (SpatialConfig S × SpatialConfig S) × SpatialConfig S =>
          H q.1.2 q.1.1 q.2) :=
        hH_meas.comp ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      exact (Integrable.of_bound hm.aestronglyMeasurable (Mψ * Mψ * (M * (MK * MK)))
        (Eventually.of_forall fun q => hH_bd _ _ _)).integral_prod_left
    exact integral_integral_swap hint10
  have hswap2 : (∫ U₀, ∫ U₁, ∫ U₂, H U₀ U₁ U₂ ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S)) =
      ∫ U₀, ∫ U₂, ∫ U₁, H U₀ U₁ U₂ ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) := by
    refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
    have hint12 : Integrable (Function.uncurry fun U₁ U₂ => H U₀ U₁ U₂)
        ((sliceHaar S).prod (sliceHaar S)) := by
      have hm : Measurable (Function.uncurry fun U₁ U₂ => H U₀ U₁ U₂) :=
        hH_meas.comp ((measurable_const (a := U₀)).prodMk measurable_id)
      exact Integrable.of_bound hm.aestronglyMeasurable (Mψ * Mψ * (M * (MK * MK)))
        (Eventually.of_forall fun p => hH_bd _ _ _)
    exact integral_integral_swap hint12
  change (∫ U₁, ∫ U₀, ∫ U₂, H U₀ U₁ U₂ ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S)) = _
  rw [hswap1, hswap2]
  refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U₂ => ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
  dsimp only [H]; ring

/-- Generic monotonicity from the 2-step fixed-adjacent-slices bound to `groundStateMeasure E`,
stated for an abstract `S : SpatialSlice` so typeclass resolution never unfolds `spatialTorus3D L`. -/
private lemma groundStateMeasure_le_const_of_twoStep {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) {f : SpatialConfig S → ℝ}
    (hf_meas : Measurable f) {M c : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ U, |f U| ≤ M)
    (hstep : ∀ U₀ U₂,
      (∫ U₁, f U₁ * (wilsonTransferKernel S β U₀ U₁ * wilsonTransferKernel S β U₁ U₂)
          ∂(sliceHaar S)) ≤
        c * (∫ U₁, wilsonTransferKernel S β U₀ U₁ * wilsonTransferKernel S β U₁ U₂
          ∂(sliceHaar S))) :
    ∫ U₁, f U₁ ∂(groundStateMeasure E) ≤ c := by
  have h1_eq : (1 : ℝ) = ∫ _U₁, (1 : ℝ) ∂(groundStateMeasure E) := by
    rw [integral_const, probReal_univ, one_smul]
  have h3_f := groundStateMeasure_integral_eq_threeSlice E hf_meas hM hf_bd
  have h3_one := groundStateMeasure_integral_eq_threeSlice E measurable_const zero_le_one
    (fun _ => by norm_num : ∀ _U, |(1 : ℝ)| ≤ 1)
  rw [h3_f]
  have hcR : c = (E.r0 ^ 2)⁻¹ *
      ∫ U₀, c * (E.ψ0 U₀ * (∫ U₂, E.ψ0 U₂ *
        (∫ U₁, (1 : ℝ) * (wilsonTransferKernel S β U₀ U₁ * wilsonTransferKernel S β U₁ U₂)
          ∂(sliceHaar S)) ∂(sliceHaar S))) ∂(sliceHaar S) := by
    rw [integral_const_mul, ← mul_left_comm, ← h3_one, ← h1_eq, mul_one]
  rw [hcR]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
  obtain ⟨Mψ, hMψ⟩ := E.ψ0.bounded'
  have hMψ0 : 0 ≤ Mψ := (abs_nonneg _).trans (hMψ (fun _ => 1))
  set MK := kernelCMax S |β|
  have hMK0 : 0 ≤ MK := (kernelCMax_pos S |β|).le
  have hψ_nn : ∀ U, 0 ≤ E.ψ0 U := fun U => (E.ψ0_pos U).le
  have houter_int : ∀ (g : SpatialConfig S → ℝ) (Mg : ℝ),
      Measurable g → 0 ≤ Mg → (∀ U, |g U| ≤ Mg) →
      Integrable (fun U₀ => E.ψ0 U₀ *
        (∫ U₂, E.ψ0 U₂ * (∫ U₁, g U₁ *
          (wilsonTransferKernel S β U₀ U₁ * wilsonTransferKernel S β U₁ U₂) ∂(sliceHaar S))
          ∂(sliceHaar S))) (sliceHaar S) := by
    intro g Mg hg_meas hMg hg_bd
    have hm3 : Measurable (fun q : (SpatialConfig S × SpatialConfig S) × SpatialConfig S =>
        E.ψ0 q.1.1 * (E.ψ0 q.1.2 * (g q.2 *
          (wilsonTransferKernel S β q.1.1 q.2 * wilsonTransferKernel S β q.2 q.1.2)))) := by
      have m0 : Measurable (fun q : (SpatialConfig S × SpatialConfig S) × SpatialConfig S => q.1.1) :=
        measurable_fst.comp measurable_fst
      have m2 : Measurable (fun q : (SpatialConfig S × SpatialConfig S) × SpatialConfig S => q.1.2) :=
        measurable_snd.comp measurable_fst
      have m1 : Measurable (fun q : (SpatialConfig S × SpatialConfig S) × SpatialConfig S => q.2) :=
        measurable_snd
      exact (E.ψ0.measurable'.comp m0).mul ((E.ψ0.measurable'.comp m2).mul
        ((hg_meas.comp m1).mul
          ((measurable_wilsonTransferKernel_comp S β m0 m1).mul
            (measurable_wilsonTransferKernel_comp S β m1 m2))))
    have hbd3 : ∀ q : (SpatialConfig S × SpatialConfig S) × SpatialConfig S,
        ‖E.ψ0 q.1.1 * (E.ψ0 q.1.2 * (g q.2 *
          (wilsonTransferKernel S β q.1.1 q.2 * wilsonTransferKernel S β q.2 q.1.2)))‖ ≤
          Mψ * (Mψ * (Mg * (MK * MK))) := fun q => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (wilsonTransferKernel_pos _ _ _ _), abs_of_pos (wilsonTransferKernel_pos _ _ _ _)]
      exact mul_le_mul (hMψ _)
        (mul_le_mul (hMψ _)
          (mul_le_mul (hg_bd _)
            (mul_le_mul (wilsonTransferKernel_bounds_abs _ _ _ _).2
              (wilsonTransferKernel_bounds_abs _ _ _ _).2 (wilsonTransferKernel_pos _ _ _ _).le hMK0)
            (mul_nonneg (wilsonTransferKernel_pos _ _ _ _).le (wilsonTransferKernel_pos _ _ _ _).le) hMg)
          (mul_nonneg (abs_nonneg _)
            (mul_nonneg (wilsonTransferKernel_pos _ _ _ _).le (wilsonTransferKernel_pos _ _ _ _).le)) hMψ0)
        (mul_nonneg (abs_nonneg _)
          (mul_nonneg (abs_nonneg _)
            (mul_nonneg (wilsonTransferKernel_pos _ _ _ _).le (wilsonTransferKernel_pos _ _ _ _).le)))
        hMψ0
    have hint2 : Integrable (fun U₀ => ∫ U₂, ∫ U₁,
        E.ψ0 U₀ * (E.ψ0 U₂ * (g U₁ *
          (wilsonTransferKernel S β U₀ U₁ * wilsonTransferKernel S β U₁ U₂)))
          ∂(sliceHaar S) ∂(sliceHaar S)) (sliceHaar S) :=
      (Integrable.of_bound (μ := ((sliceHaar S).prod (sliceHaar S)).prod (sliceHaar S))
        hm3.aestronglyMeasurable
        (Mψ * (Mψ * (Mg * (MK * MK)))) (Eventually.of_forall hbd3)).integral_prod_left.integral_prod_left
    refine hint2.congr (Eventually.of_forall fun U₀ => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U₂ => ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_const_mul]
  have hinner_int : ∀ (g : SpatialConfig S → ℝ) (Mg : ℝ),
      Measurable g → 0 ≤ Mg → (∀ U, |g U| ≤ Mg) → ∀ U₀,
      Integrable (fun U₂ => E.ψ0 U₂ * (∫ U₁, g U₁ *
          (wilsonTransferKernel S β U₀ U₁ * wilsonTransferKernel S β U₁ U₂) ∂(sliceHaar S)))
        (sliceHaar S) := by
    intro g Mg hg_meas hMg hg_bd U₀
    have hm2 : Measurable (fun q : SpatialConfig S × SpatialConfig S =>
        E.ψ0 q.1 * (g q.2 *
          (wilsonTransferKernel S β U₀ q.2 * wilsonTransferKernel S β q.2 q.1))) :=
      (E.ψ0.measurable'.comp measurable_fst).mul
        ((hg_meas.comp measurable_snd).mul
          ((measurable_wilsonTransferKernel_comp S β measurable_const measurable_snd).mul
            (measurable_wilsonTransferKernel_comp S β measurable_snd measurable_fst)))
    have hbd2 : ∀ q : SpatialConfig S × SpatialConfig S,
        ‖E.ψ0 q.1 * (g q.2 *
          (wilsonTransferKernel S β U₀ q.2 * wilsonTransferKernel S β q.2 q.1))‖ ≤
          Mψ * (Mg * (MK * MK)) := fun q => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (wilsonTransferKernel_pos _ _ _ _), abs_of_pos (wilsonTransferKernel_pos _ _ _ _)]
      exact mul_le_mul (hMψ _)
        (mul_le_mul (hg_bd _)
          (mul_le_mul (wilsonTransferKernel_bounds_abs _ _ _ _).2
            (wilsonTransferKernel_bounds_abs _ _ _ _).2 (wilsonTransferKernel_pos _ _ _ _).le hMK0)
          (mul_nonneg (wilsonTransferKernel_pos _ _ _ _).le (wilsonTransferKernel_pos _ _ _ _).le) hMg)
        (mul_nonneg (abs_nonneg _)
          (mul_nonneg (wilsonTransferKernel_pos _ _ _ _).le (wilsonTransferKernel_pos _ _ _ _).le)) hMψ0
    have hint1 : Integrable (fun U₂ => ∫ U₁,
        E.ψ0 U₂ * (g U₁ *
          (wilsonTransferKernel S β U₀ U₁ * wilsonTransferKernel S β U₁ U₂))
          ∂(sliceHaar S)) (sliceHaar S) :=
      (Integrable.of_bound (μ := (sliceHaar S).prod (sliceHaar S))
        hm2.aestronglyMeasurable
        (Mψ * (Mg * (MK * MK))) (Eventually.of_forall hbd2)).integral_prod_left
    refine hint1.congr (Eventually.of_forall fun U₂ => ?_)
    dsimp only
    rw [← integral_const_mul]
  refine integral_mono (houter_int f M hf_meas hM hf_bd)
    ((houter_int (fun _ => (1 : ℝ)) 1 measurable_const zero_le_one (fun _ => by norm_num)).const_mul c)
    fun U₀ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hψ_nn U₀)
  rw [← integral_const_mul]
  refine integral_mono (hinner_int f M hf_meas hM hf_bd U₀)
    ((hinner_int (fun _ => (1 : ℝ)) 1 measurable_const zero_le_one (fun _ => by norm_num) U₀).const_mul c)
    fun U₂ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hψ_nn U₂)
  simp_rw [one_mul]
  exact hstep U₀ U₂

/-- **MAIN THEOREM 1 (Exact Finite-Volume Wilson Global Good-Event Upper Bound):**
For every `B ≥ 4`, `m ≥ 1`, `L = 2 * m * B` (`[NeZero L]`), `0 ≤ β`, Wilson principal eigenpair
`E : PrincipalEigenpair (spatialTorus3D L) β`, `0 < ε < ε'`, `0 < δ`, `ε' + δ ≤ 1`, and ANY
shift class `s : ShiftClass`:
1. `(groundStateMeasure E).real (wilsonGoodSlice L B m ε s) ≤ (1 - singlePlaqBadMin 6 β ε' δ) ^ (L * (m * B))`,
2. `(groundStateMeasure E).real (wilsonGoodSlice L B m ε s) ≤ Real.exp (-((L * (m * B) : ℕ) : ℝ) * singlePlaqBadMin 6 β ε' δ)`,
3. Identical bounds for `(threeSliceLaw E).real (wilsonGoodExterior L B m ε s)`. -/
theorem groundStateMeasure_wilsonGoodSlice_le_exp {L B m : ℕ} [NeZero L]
    (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B) (s : ShiftClass)
    {β ε ε' δ : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (hε_lt : ε < ε') (hε' : 0 < ε') (hδ : 0 < δ) (hsum : ε' + δ ≤ 1) :
    (groundStateMeasure E).real (wilsonGoodSlice L B m ε s) ≤
      (1 - singlePlaqBadMin 6 β ε' δ) ^ (L * (m * B)) ∧
    (groundStateMeasure E).real (wilsonGoodSlice L B m ε s) ≤
      Real.exp (-((L * (m * B) : ℕ) : ℝ) * singlePlaqBadMin 6 β ε' δ) := by
  let Sel := gapPlaneSelEdges L B m hB hm hL s
  have hcard : Sel.card = L * (m * B) := gapPlaneSelEdges_card hB hm hL s
  -- Step 1: `1_{wilsonGoodSlice} ≤ selGoodInd ε Sel` pointwise
  have hpt : ∀ U₁, (wilsonGoodSlice L B m ε s).indicator (fun _ => (1 : ℝ)) U₁ ≤
      selGoodInd ε Sel U₁ := by
    intro U₁
    by_cases hU : U₁ ∈ wilsonGoodSlice L B m ε s
    · rw [Set.indicator_of_mem hU]
      have h1 : selGoodInd ε Sel U₁ = 1 := by
        unfold selGoodInd
        refine Finset.prod_eq_one fun e he => ?_
        have hq := hU (gapPlaneTestPlaq e) (gapPlaneTestPlaq_exterior hB hm hL s he)
        rw [if_pos hq]
      rw [h1]
    · rw [Set.indicator_of_notMem hU]
      exact selGoodInd_nonneg ε Sel U₁
  have hgood_real : (groundStateMeasure E).real (wilsonGoodSlice L B m ε s) ≤
      ∫ U₁, selGoodInd ε Sel U₁ ∂(groundStateMeasure E) := by
    have h1 : (groundStateMeasure E).real (wilsonGoodSlice L B m ε s) =
        ∫ U₁, (wilsonGoodSlice L B m ε s).indicator (fun _ => (1 : ℝ)) U₁ ∂(groundStateMeasure E) := by
      rw [integral_indicator (measurableSet_wilsonGoodSlice L B m ε s), setIntegral_const,
        smul_eq_mul, mul_one]
    rw [h1]
    refine integral_mono
      ((integrable_const _).indicator (measurableSet_wilsonGoodSlice L B m ε s))
      (Integrable.of_bound (measurable_selGoodInd ε Sel).aestronglyMeasurable 1
        (Eventually.of_forall fun U₁ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (selGoodInd_nonneg _ _ _)]
          exact selGoodInd_le_one _ _ _)) hpt
  -- Step 2: Apply generic `groundStateMeasure_le_const_of_twoStep` + `twoStepKernel_selGood_le_pow`
  have hbd_sel : ∀ U₁, |selGoodInd ε Sel U₁| ≤ 1 := fun U₁ => by
    rw [abs_of_nonneg (selGoodInd_nonneg _ _ _)]; exact selGoodInd_le_one _ _ _
  have hpow_le : (∫ U₁, selGoodInd ε Sel U₁ ∂(groundStateMeasure E)) ≤
      (1 - singlePlaqBadMin 6 β ε' δ) ^ (L * (m * B)) :=
    groundStateMeasure_le_const_of_twoStep E (measurable_selGoodInd ε Sel) zero_le_one hbd_sel
      fun U₀ U₂ => by
        rw [← hcard]
        exact twoStepKernel_selGood_le_pow hB hm hL s hβ hε_lt hε' hδ hsum U₀ U₂ Sel Finset.Subset.rfl
  have h1 : (groundStateMeasure E).real (wilsonGoodSlice L B m ε s) ≤
      (1 - singlePlaqBadMin 6 β ε' δ) ^ (L * (m * B)) := hgood_real.trans hpow_le
  -- Step 3: `1 - p ≤ exp(-p)` gives `(1 - p)^N ≤ exp(-N * p)`
  have h1mp_nn : 0 ≤ 1 - singlePlaqBadMin 6 β ε' δ := by
    have hle1 := su2Mat_tilted_good_upper_bound hβ le_rfl (by linarith : (0 : ℝ) ≤ 6 * β)
      hε_lt hε' hδ hsum 1 1
    have hZ1 : (∫ _g : SU2Mat, Real.exp (0 * halfReTr (_g * 1⁻¹)) ∂su2Haar) = 1 := by
      simp [integral_const, probReal_univ]
    have hL0 : 0 ≤ ∫ g : SU2Mat,
        (if 1 - halfReTr (g * 1⁻¹) ≤ ε then (1 : ℝ) else 0) *
          Real.exp (0 * halfReTr (g * 1⁻¹)) ∂su2Haar :=
      integral_nonneg fun g => mul_nonneg (by split_ifs <;> norm_num) (Real.exp_pos _).le
    rw [hZ1, mul_one] at hle1
    linarith
  have h2 : (1 - singlePlaqBadMin 6 β ε' δ) ^ (L * (m * B)) ≤
      Real.exp (-((L * (m * B) : ℕ) : ℝ) * singlePlaqBadMin 6 β ε' δ) := by
    calc (1 - singlePlaqBadMin 6 β ε' δ) ^ (L * (m * B))
        ≤ (Real.exp (-singlePlaqBadMin 6 β ε' δ)) ^ (L * (m * B)) :=
          pow_le_pow_left₀ h1mp_nn (by linarith [Real.add_one_le_exp (-singlePlaqBadMin 6 β ε' δ)]) _
      _ = Real.exp (-((L * (m * B) : ℕ) : ℝ) * singlePlaqBadMin 6 β ε' δ) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  exact ⟨h1, h1.trans h2⟩

/-- **Three-Slice Form of Main Theorem 1:**
Identical bound for `(threeSliceLaw E).real (wilsonGoodExterior L B m ε s)` via the exact
middle-slice marginal identity `(vacuumThreeSliceLaw_threeSliceLaw E).marg_0`. -/
theorem threeSliceLaw_wilsonGoodExterior_le_exp {L B m : ℕ} [NeZero L]
    (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B) (s : ShiftClass)
    {β ε ε' δ : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (hε_lt : ε < ε') (hε' : 0 < ε') (hδ : 0 < δ) (hsum : ε' + δ ≤ 1) :
    (threeSliceLaw E).real (wilsonGoodExterior L B m ε s) ≤
      (1 - singlePlaqBadMin 6 β ε' δ) ^ (L * (m * B)) ∧
    (threeSliceLaw E).real (wilsonGoodExterior L B m ε s) ≤
      Real.exp (-((L * (m * B) : ℕ) : ℝ) * singlePlaqBadMin 6 β ε' δ) := by
  have heq : (threeSliceLaw E).real (wilsonGoodExterior L B m ε s) =
      (groundStateMeasure E).real (wilsonGoodSlice L B m ε s) := by
    let gObs : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) :=
      ⟨(wilsonGoodSlice L B m ε s).indicator (fun _ => (1 : ℝ)),
        measurable_const.indicator (measurableSet_wilsonGoodSlice L B m ε s),
        ⟨1, fun U => by
          by_cases h : U ∈ wilsonGoodSlice L B m ε s
          · simp [Set.indicator_of_mem h]
          · simp [Set.indicator_of_notMem h]⟩⟩
    have hm0 := (vacuumThreeSliceLaw_threeSliceLaw E).marg_0 gObs
    have hL_eq : (threeSliceLaw E).real (wilsonGoodExterior L B m ε s) =
        ∫ ω, gObs (Y0 ω) ∂(threeSliceLaw E) := by
      have hset : wilsonGoodExterior L B m ε s = Y0 ⁻¹' (wilsonGoodSlice L B m ε s) :=
        wilsonGoodExterior_eq_preimage_wilsonGoodSlice L B m ε s
      rw [hset, ← mul_one ((threeSliceLaw E).real _), ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator ((vacuumThreeSliceLaw_threeSliceLaw E).meas_0
          (measurableSet_wilsonGoodSlice L B m ε s))]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      by_cases h : Y0 ω ∈ wilsonGoodSlice L B m ε s
      · change (Y0 ⁻¹' wilsonGoodSlice L B m ε s).indicator (fun _ => (1 : ℝ)) ω =
          (wilsonGoodSlice L B m ε s).indicator (fun _ => (1 : ℝ)) (Y0 ω)
        simp [h]
      · change (Y0 ⁻¹' wilsonGoodSlice L B m ε s).indicator (fun _ => (1 : ℝ)) ω =
          (wilsonGoodSlice L B m ε s).indicator (fun _ => (1 : ℝ)) (Y0 ω)
        simp [h]
    have hR_eq : (groundStateMeasure E).real (wilsonGoodSlice L B m ε s) =
        ∫ U, gObs U ∂(groundStateMeasure E) := by
      rw [← mul_one ((groundStateMeasure E).real _), ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator (measurableSet_wilsonGoodSlice L B m ε s)]
      rfl
    rw [hL_eq, hR_eq, hm0]
  rw [heq]
  exact groundStateMeasure_wilsonGoodSlice_le_exp hB hm hL s hβ E hε_lt hε' hδ hsum

end ThreeSliceUpperBound

-- ============================================================================
-- Section 4: Exact 1-Loop Cutoff Trajectory Collapse (`0 < ε < π² / 11`)
-- ============================================================================

section CutoffTrajectoryCollapse

/-- On a single 2D gap plane (`L² / 2` selected links), the 1-loop volume exponent is
`2 * afExponent = 6 * π² / 11`, which strictly exceeds `6 * (ε' + δ)` whenever `ε' + δ < π² / 11`. -/
lemma gapPlane_af_exponent_pos {ε' δ : ℝ} (hlt : ε' + δ < Real.pi ^ 2 / 11) :
    0 < 2 * afExponent - 6 * (ε' + δ) := by
  unfold afExponent
  linarith

/-- Note `π² / 11 < 1` (since `π < 3.15` ⇒ `π² < 9.93 < 11`), so `ε' + δ < π² / 11`
automatically guarantees `ε' + δ ≤ 1`! -/
lemma pi_sq_div_eleven_lt_one : Real.pi ^ 2 / 11 < 1 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- **MAIN THEOREM 2 (Double-Exponential Collapse of `wilsonGoodSlice` Along the 1-Loop Trajectory):**
For EVERY fixed physical side `ℓ > 0`, scale `Λ > 0`, fixed defect threshold `0 < ε < Real.pi ^ 2 / 11`,
shift class `s : ShiftClass`, and cutoff sequence `(B_k, m_k, β_k)` with:
- `β_k → +∞`, `0 ≤ β_k`,
- `B_k ≥ 4`, `m_k ≥ 1`, `L_k = 2 * m_k * B_k ≥ ℓ / afSpacing Λ β_k`,
- `E_k : PrincipalEigenpair (spatialTorus3D (L_k)) (β_k)`,
we have:
  `Tendsto (fun k => (groundStateMeasure (E_k)).real (wilsonGoodSlice (L_k) (B_k) (m_k) ε s)) atTop (𝓝 0)`. -/
theorem wilsonGoodSlice_tendsto_zero_along_afTrajectory
    {ℓ Λ ε : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hε0 : 0 < ε) (hε_lt : ε < Real.pi ^ 2 / 11)
    (s : ShiftClass)
    (L B m : ℕ → ℕ) [∀ k, NeZero (L k)] (β : ℕ → ℝ)
    (hB : ∀ k, 4 ≤ B k) (hm : ∀ k, 1 ≤ m k) (hL : ∀ k, L k = 2 * m k * B k)
    (hβ0 : ∀ k, 0 ≤ β k)
    (hL_phys : ∀ k, ℓ / afSpacing Λ (β k) ≤ (L k : ℝ))
    (hβ_top : Tendsto β atTop atTop)
    (E : ∀ k, PrincipalEigenpair (spatialTorus3D (L k)) (β k)) :
    Tendsto (fun k => (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s))
      atTop (𝓝 0) := by
  -- Choose `ε' := ε + (π²/11 - ε) / 3` and `δ := (π²/11 - ε) / 3`, so `ε < ε'`, `0 < δ`,
  -- `ε' + δ < π²/11 < 1`, and `γ := 2 * afExponent - 6 * (ε' + δ) > 0`!
  set gap : ℝ := Real.pi ^ 2 / 11 - ε
  have hgap : 0 < gap := sub_pos.mpr hε_lt
  set ε' : ℝ := ε + gap / 3
  set δ : ℝ := gap / 3
  have hε_lt' : ε < ε' := by dsimp only [ε']; linarith
  have hε'0 : 0 < ε' := by dsimp only [ε']; linarith
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hsum_lt : ε' + δ < Real.pi ^ 2 / 11 := by
    dsimp only [ε', δ, gap]; linarith
  have hsum1 : ε' + δ ≤ 1 := (hsum_lt.trans pi_sq_div_eleven_lt_one).le
  set γ : ℝ := 2 * afExponent - 6 * (ε' + δ)
  have hγ : 0 < γ := gapPlane_af_exponent_pos hsum_lt
  set c₀ : ℝ := (ℓ * Λ) ^ 2 / 2 * (δ * Real.sqrt (ε' * (2 - ε')) / Real.pi)
  have hc₀ : 0 < c₀ := by
    have hsq : 0 < ε' * (2 - ε') := by nlinarith
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  -- Upper bound: `π(G_k) ≤ exp(-c₀ * exp(γ * β k))`
  have hub : ∀ k, (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s) ≤
      Real.exp (-(c₀ * Real.exp (γ * β k))) := by
    intro k
    have hmain := (groundStateMeasure_wilsonGoodSlice_le_exp
      (hB k) (hm k) (hL k) s (hβ0 k) (E k) hε_lt' hε'0 hδ0 hsum1).2
    have hL2 : ((L k * (m k * B k) : ℕ) : ℝ) = ((L k : ℝ) ^ 2) / 2 := by
      have hnat : 2 * (L k * (m k * B k)) = L k * L k := by
        rw [hL k]; ring
      have hcast : (2 : ℝ) * ((L k * (m k * B k) : ℕ) : ℝ) = (L k : ℝ) ^ 2 := by
        have := congrArg (Nat.cast (R := ℝ)) hnat
        push_cast at this ⊢
        linarith
      linarith
    have hL_lb : ℓ * Λ * Real.exp (afExponent * β k) ≤ (L k : ℝ) := by
      have h1 := hL_phys k
      rw [afSpacing_eq, div_eq_mul_inv, mul_inv, inv_inv, neg_mul, Real.exp_neg, inv_inv] at h1
      linarith
    have hLsq_lb : (ℓ * Λ) ^ 2 / 2 * Real.exp (2 * afExponent * β k) ≤
        ((L k * (m k * B k) : ℕ) : ℝ) := by
      rw [hL2]
      have hsq := sq_le_sq' (by linarith [mul_nonneg (mul_nonneg hℓ.le hΛ.le) (Real.exp_pos (afExponent * β k)).le]) hL_lb
      have hexp2 : (ℓ * Λ * Real.exp (afExponent * β k)) ^ 2 =
          (ℓ * Λ) ^ 2 * Real.exp (2 * afExponent * β k) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 1
        congr 1
        push_cast; ring
      rw [hexp2] at hsq
      linarith
    have hprod_lb : c₀ * Real.exp (γ * β k) ≤
        ((L k * (m k * B k) : ℕ) : ℝ) * singlePlaqBadMin 6 (β k) ε' δ := by
      unfold singlePlaqBadMin
      have h1 := mul_le_mul_of_nonneg_right hLsq_lb
        (singlePlaqBadMin_pos (K := 6) (β := β k) hε'0 (by linarith) hδ0).le
      unfold singlePlaqBadMin at h1
      have hmerge : (ℓ * Λ) ^ 2 / 2 * Real.exp (2 * afExponent * β k) *
            (δ * Real.sqrt (ε' * (2 - ε')) / Real.pi * Real.exp (-6 * β k * (ε' + δ))) =
          c₀ * Real.exp (γ * β k) := by
        dsimp only [c₀, γ]
        have hexp : Real.exp (2 * afExponent * β k) * Real.exp (-6 * β k * (ε' + δ)) =
            Real.exp ((2 * afExponent - 6 * (ε' + δ)) * β k) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (ℓ * Λ) ^ 2 / 2 * Real.exp (2 * afExponent * β k) *
              (δ * Real.sqrt (ε' * (2 - ε')) / Real.pi * Real.exp (-6 * β k * (ε' + δ)))
            = ((ℓ * Λ) ^ 2 / 2 * (δ * Real.sqrt (ε' * (2 - ε')) / Real.pi)) *
              (Real.exp (2 * afExponent * β k) * Real.exp (-6 * β k * (ε' + δ))) := by ring
          _ = ((ℓ * Λ) ^ 2 / 2 * (δ * Real.sqrt (ε' * (2 - ε')) / Real.pi)) *
              Real.exp ((2 * afExponent - 6 * (ε' + δ)) * β k) := by rw [hexp]
      linarith
    calc (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s)
        ≤ Real.exp (-((L k * (m k * B k) : ℕ) : ℝ) * singlePlaqBadMin 6 (β k) ε' δ) := hmain
      _ ≤ Real.exp (-(c₀ * Real.exp (γ * β k))) := Real.exp_le_exp.mpr (by linarith)
  -- Squeeze between `0` and `exp(-c₀ * exp(γ * β k)) → 0`
  have htend_top : Tendsto (fun k => c₀ * Real.exp (γ * β k)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc₀
      (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hγ hβ_top))
  have htend_zero : Tendsto (fun k => Real.exp (-(c₀ * Real.exp (γ * β k)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp htend_top
  exact squeeze_zero (fun k => measureReal_nonneg) hub htend_zero

end CutoffTrajectoryCollapse

-- ============================================================================
-- Section 5: Stationary-Flow Obstruction Interface (`p_min · π(B) ≤ q_max · π(G)`)
-- ============================================================================

section StationaryFlowObstruction

/-- Named stationary-flow interface (`seq 3808` / `seq 3809` / `seq 3810`):
instantiated directly by `agy-ym-canonical-chain`'s `twoStep_detailed_balance_escape_hit`. -/
def StationaryFlowBound (π_G π_B p_min q_max : ℝ) : Prop :=
  0 < p_min ∧ π_G + π_B = 1 ∧ p_min * π_B ≤ q_max * π_G

/-- Algebraic ratio lower bound from stationary flow:
if `0 < π_G` and `StationaryFlowBound π_G π_B p_min q_max`, then `(1 - π_G) / π_G ≤ q_max / p_min`. -/
lemma stationary_flow_ratio_ge {π_G π_B p_min q_max : ℝ}
    (hG : 0 < π_G) (hflow : StationaryFlowBound π_G π_B p_min q_max) :
    (1 - π_G) / π_G ≤ q_max / p_min := by
  rcases hflow with ⟨hp, hsum, hineq⟩
  have hB : π_B = 1 - π_G := by linarith
  rw [hB] at hineq
  rw [div_le_div_iff₀ hG hp]
  linarith

/-- **MAIN THEOREM 3 (Stationary-Flow Obstruction Along the 1-Loop Trajectory):**
For every `0 < ε < Real.pi ^ 2 / 11` along the 1-loop trajectory, any sequence `(p_min k, q_max k)`
satisfying `StationaryFlowBound` on `wilsonGoodSlice` (with `0 < π_G k`) obeys
`q_max k / p_min k → +∞` — rigorously obstructing any cutoff-uniform global `q_max / p_min` bound
on `wilsonGoodSlice` / `wilsonGoodExterior`. -/
theorem stationary_flow_ratio_tendsto_top_along_afTrajectory
    {ℓ Λ ε : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hε0 : 0 < ε) (hε_lt : ε < Real.pi ^ 2 / 11)
    (s : ShiftClass)
    (L B m : ℕ → ℕ) [∀ k, NeZero (L k)] (β : ℕ → ℝ)
    (hB : ∀ k, 4 ≤ B k) (hm : ∀ k, 1 ≤ m k) (hL : ∀ k, L k = 2 * m k * B k)
    (hβ0 : ∀ k, 0 ≤ β k)
    (hL_phys : ∀ k, ℓ / afSpacing Λ (β k) ≤ (L k : ℝ))
    (hβ_top : Tendsto β atTop atTop)
    (E : ∀ k, PrincipalEigenpair (spatialTorus3D (L k)) (β k))
    (p_min q_max : ℕ → ℝ)
    (hG_pos : ∀ k, 0 < (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s))
    (hflow : ∀ k, StationaryFlowBound
      ((groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s))
      ((groundStateMeasure (E k)).real (wilsonBadSlice (L k) (B k) (m k) ε s))
      (p_min k) (q_max k)) :
    Tendsto (fun k => q_max k / p_min k) atTop atTop := by
  have hG_zero := wilsonGoodSlice_tendsto_zero_along_afTrajectory
    hℓ hΛ hε0 hε_lt s L B m β hB hm hL hβ0 hL_phys hβ_top E
  rw [tendsto_atTop]
  intro M
  -- Choose `δ := 1 / (max M 0 + 2) > 0`; eventually `π_G k < δ`, whence `(1 - π_G k) / π_G k ≥ M`!
  let δ : ℝ := 1 / (max M 0 + 2)
  have hδ : 0 < δ := by positivity
  have hev : ∀ᶠ k in atTop,
      (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s) < δ :=
    (tendsto_order.mp hG_zero).2 δ hδ
  filter_upwards [hev] with k hk
  have hrat := stationary_flow_ratio_ge (hG_pos k) (hflow k)
  have hGpos := hG_pos k
  have hM_le : M ≤ (1 - (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s)) /
      (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s) := by
    rw [le_div_iff₀ hGpos]
    have hmul : (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s) *
        (max M 0 + 2) < 1 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < max M 0 + 2)).mp hk
      linarith
    have hMle : M ≤ max M 0 := le_max_left M 0
    nlinarith
  exact hM_le.trans hrat

end StationaryFlowObstruction

-- ============================================================================
-- Strict Standard-Axiom Audit (`[propext, Classical.choice, Quot.sound]` only)
-- ============================================================================

#print axioms su2Mat_latitude_involution_sum
#print axioms su2Haar_latitude_shell_lower_bound
#print axioms su2Mat_tilted_good_upper_bound
#print axioms gapPlaneZ_not_inBlock1D
#print axioms gapPlaneSelEdges_card
#print axioms gapPlaneTestPlaq_exterior
#print axioms gapPlaneTestPlaq_holonomy_update
#print axioms gapPlaneTestPlaq_indep_of_other_sel
#print axioms twoStepKernel_selGood_le_pow
#print axioms groundStateMeasure_wilsonGoodSlice_le_exp
#print axioms threeSliceLaw_wilsonGoodExterior_le_exp
#print axioms wilsonGoodSlice_tendsto_zero_along_afTrajectory
#print axioms stationary_flow_ratio_tendsto_top_along_afTrajectory

end MathIR.YM.SU2GlobalGoodGapPlaneFactorization
