/-
  MathIR/YM/SU2ThreeSliceSingleLinkTiltBridge.lean
  ------------------------------------------------
  P0 (2026-12-02): Exact Single-Link Quaternion Staple / Tilt Vector,
  `ψ₀`-Free Single-Link Conditional Disintegration on `threeSliceLaw E`,
  Polar Normalization & `O(1 / (β * R))` Haar-Tilt Kinetic Moment Bound,
  Angular-Misalignment + Aligned/Complement Decomposition, and Plug-In to
  `oneStepSmallJumpMoment` / `twoStepSmallJumpMoment` / `weightedSmallJumpMoment`
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard
  axioms `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED on actual `SU2Mat`, `su2Haar`,
  `sliceHaar (spatialTorus3D L)`, `pinnedCentralSliceWeight`, `threeSliceLaw E`,
  `edgeKineticDefect`, `singleEdgeKineticMean`, `oneStepSmallJumpMoment`,
  `twoStepSmallJumpMoment`, and `weightedSmallJumpMoment`):

  1. **Section 1 — Exact Single-Link Quaternion Staple / Tilt Vector & Conditional Law
     on `threeSliceLaw E`:**
     - For `2 ≤ L` and any spatial edge `e : (spatialTorus3D L).Edge`, defines the
       4 spatial plaquette staples `plaqStaple e q U_mid : SU2Mat` (`q ∈ incidentPlaqs e`)
       and the exact 6-staple quaternion tilt vector `singleLinkTiltVec e U_prev U_next U_mid : Fin 4 → ℝ`
       combining the 2 temporal staples (`U_prev e`, `U_next e`) and the 4 spatial staples
       (carrying the full `β` spatial coupling since `K(U₋, U₀) * K(U₀, U₊)` sums the two
       `(β/2) * S_spatial(U₀)` factors to `β * S_spatial(U₀)`).
     - Proves `singleLinkTiltVec_updateEdge` (independence of `U_mid e` for `2 ≤ L`) and the
       exact linear-in-`g` action identity `singleLinkAction_updateEdge`:
       `singleLinkAction β U_prev U_next (updateEdge U_mid e g) = β * quatDot W (su2ToS3 g).1 + const`,
       where `const` is independent of `g`.
     - Constructs the normalized single-link conditional probability measure
       `singleLinkCondLaw β e U_prev U_next U_mid : Measure SU2Mat` (`IsProbabilityMeasure`),
       which has ZERO dependence on the nonlocal principal eigenfunction `E.ψ0`.
     - Proves the exact set-level and full disintegration identities on `threeSliceLaw E`
       (`threeSliceLaw_singleLink_disintegration_set`, `threeSliceLaw_singleLink_disintegration`)
       directly via `SU2ThreeSlicePinnedDisintegration.threeSliceLaw_disintegration_testing`
       with active set `A = {e}`.

  2. **Section 2 — Polar Normalization `W = R · h` & `ψ₀`-Free Haar-Tilt Kinetic Moment:**
     - Defines `tiltNorm W := √(sqNorm4 W)` and unit-quaternion direction `tiltDir W : SU2Mat`,
       proving `quatDot_eq_tiltNorm_mul_halfReTr`: for `0 < tiltNorm W`,
       `quatDot W (su2ToS3 g).1 = tiltNorm W * halfReTr ((tiltDir W)⁻¹ * g)`.
     - Makes the degenerate `R = 0` (`tiltNorm W = 0`) case completely explicit:
       `tiltNorm_eq_zero_iff` (`W = 0`), `singleLinkTiltMeasure_of_tiltNorm_eq_zero` /
       `singleLinkCondLaw_of_tiltNorm_eq_zero` (`singleLinkCondLaw` reduces identically to
       `su2Haar`), `singleLinkTiltMeasure_kineticDefect_le_two` (bounded by `2` for every `W`
       including `R = 0`), and `notMem_alignedRegion_of_tiltNorm_eq_zero` (for `R_min > 0`,
       `tiltNorm W = 0` lies inside the unaligned complement `alignedRegionᶜ`).
     - Proves by `su2Haar` invariance (`singleLinkTiltZ_eq_singleEdgeKineticDen`,
       `singleLinkCondLaw_aligned_defect_eq`):
       `∫ g, (1 - halfReTr ((tiltDir W)⁻¹ * g)) ∂(singleLinkCondLaw ...) = singleEdgeKineticMean (β * tiltNorm W)`.
     - Deduces from `SU2WilsonLocalPlaqJumpMoment.singleEdgeKineticMean_le` (for `β > 0`,
       `0 < R_min ≤ tiltNorm W`):
       `singleLinkCondLaw_aligned_defect_le`:
       `∫ g, (1 - halfReTr ((tiltDir W)⁻¹ * g)) ∂(singleLinkCondLaw ...) ≤ 51 / (β * tiltNorm W) ≤ 51 / (β * R_min)`
       with ZERO `exp(10 |β|)` eigenfunction oscillation loss.

  3. **Section 3 — Angular-Misalignment + Haar-Tilt Kinetic Moment Bound:**
     - Proves pointwise via `su2Chord_triangle` (`one_sub_halfReTr_inv_mul_le_two_add`):
       `1 - halfReTr (u⁻¹ * g) ≤ 2 * (1 - halfReTr (u⁻¹ * h)) + 2 * (1 - halfReTr (h⁻¹ * g))`.
     - Integrates against `singleLinkCondLaw` (`singleLinkCondLaw_kineticDefect_le`):
       `∫ g, (1 - halfReTr ((U_prev e)⁻¹ * g)) ∂(singleLinkCondLaw ...) ≤ 2 * (1 - halfReTr ((U_prev e)⁻¹ * tiltDir W)) + 102 / (β * tiltNorm W)`.
     - Defines the explicit `sliceExtSigma (spatialTorus3D L) {e}`-measurable aligned region
       `alignedRegion e R_min δ_align`, proves `alignedRegion_updateEdge`,
       `measurableSet_alignedRegion_sliceExtSigma`, `measurableSet_alignedRegion`, and
       `singleLinkCondLaw_kineticDefect_le_on_aligned`: on `alignedRegion e R_min δ_align`,
       `∫ g, (1 - halfReTr ((p.1.1 e)⁻¹ * g)) ∂(singleLinkCondLaw ...) ≤ 2 * δ_align + 102 / (β * R_min)`.

  4. **Section 4 — Integrable Endpoint Weights & Aligned / Complement Decomposition
     on `threeSliceLaw E`:**
     - Proves the general single-link-independent weight decomposition
       (`integral_threeSliceLaw_weight_mul_edgeKineticDefect_le`), and specializes to:
       - **Theorem A (1-step weight `f(U₋)²`):**
         `integral_threeSliceLaw_fst_sq_mul_edgeKineticDefect_le` (and `twoSliceLaw` equality
         `integral_twoSliceLaw_fst_sq_mul_edgeKineticDefect_eq_threeSliceLaw`).
       - **Theorem B (2-step weight `f(U₊)²` & reversibility):**
         `integral_threeSliceLaw_snd_sq_mul_edgeKineticDefect_le`, exact time-reversal identity
         `integral_threeSliceLaw_rev_twoStep_edgeKineticDefect_eq`, and
         `integral_threeSliceLaw_twoStep_edgeKineticDefect_le`.
       - **Theorem C (plug-in to `oneStepSmallJumpMoment`, `twoStepSmallJumpMoment`, and
         `weightedSmallJumpMoment`):**
         `oneStepSmallJumpMoment_le_singleLinkTilt`, `twoStepSmallJumpMoment_le_singleLinkTilt`,
         and `weightedSmallJumpMoment_le_singleLinkTilt`, keeping `alignedRegionᶜ` complement
         weights explicit and `weightedLargeCrossingMass` separate.
     - Both endpoint weights are measurable in the exterior conditioning. The first-leg
       estimate uses the two-slice marginal with weight `f(U₋)²`. For the second adjacent
       leg, reversing the stationary triple moves its initial weight to `f(U₊)²` and
       brings the kinetic defect to the first leg. A general middle-slice weight
       depends on the updated coordinate.


  classification: derived_lemma (exact single-link quaternion staple tilt vector,
    `ψ₀`-free conditional disintegration on `threeSliceLaw E`, polar normalization
    and `O(1/(β R))` Haar-tilt kinetic bound, angular-misalignment aligned/complement
    decomposition, and plug-in to `oneStepSmallJumpMoment` / `twoStepSmallJumpMoment` /
    `weightedSmallJumpMoment`).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT bound the misaligned / small-tilt complement weight
    `∫_{(alignedRegion e R_min δ_align)ᶜ} (f p.1.1)² ∂(threeSliceLaw E)` or
    `∫_{(alignedRegion e R_min δ_align)ᶜ} (f p.2)² ∂(threeSliceLaw E)`, nor does it
    select `(R_min, δ_align)` as a function of `β`; those remain explicit separate
    Wilson small-field / misalignment estimates.
  - Does NOT bound `weightedLargeCrossingMass` (kept completely separate).
  - Does NOT prove the continuum 4D Yang–Mills mass gap (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2ThreeSlicePinnedDisintegrationBridge
import MathIR.YM.SU2WilsonLocalPlaqJumpMomentBridge

set_option maxHeartbeats 1200000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.BridgeOneColorFactorization
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2PinnedSliceHGRRelay
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2ThreeSlicePinnedDisintegration
open MathIR.YM.SU2ThreeSlicePathShiftKilledBridge
open MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge
open MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge
open MathIR.YM.SU2ThreeSliceWeightedIMSGradient
open MathIR.YM.SU2VolumeUniformLocalDoobEscape
open MathIR.YM.SU2WilsonLocalPlaqJumpMoment

namespace MathIR.YM.SU2ThreeSliceSingleLinkTilt

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "Cfg3" => ThreeSliceConfig (spatialTorus3D L)

-- ============================================================================
-- Section 1: Exact Single-Link Quaternion Staple / Tilt Vector & Conditional Law
--            on `threeSliceLaw E`
-- ============================================================================

section SingleLinkTiltAndDisintegration

/-- Standard Euclidean inner product on `ℝ⁴` (matching `SU(2) ≅ S³` quaternion coordinates). -/
def quatDot (w v : Fin 4 → ℝ) : ℝ :=
  w 0 * v 0 + w 1 * v 1 + w 2 * v 2 + w 3 * v 3

lemma quatDot_add_left (w₁ w₂ v : Fin 4 → ℝ) :
    quatDot (fun i => w₁ i + w₂ i) v = quatDot w₁ v + quatDot w₂ v := by
  unfold quatDot; ring

lemma quatDot_sum_left {ι : Type*} (s : Finset ι) (w : ι → Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    quatDot (fun i => ∑ q ∈ s, w q i) v = ∑ q ∈ s, quatDot (w q) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [quatDot]
  | @insert a t ha ih =>
      have hrew : (fun i : Fin 4 => ∑ q ∈ insert a t, w q i) =
          fun i => w a i + ∑ q ∈ t, w q i := by
        funext i; rw [Finset.sum_insert ha]
      rw [hrew, quatDot_add_left, ih, Finset.sum_insert ha]

lemma halfReTr_mul_inv_eq_quatDot (u g : SU2Mat) :
    halfReTr (u * g⁻¹) = quatDot (su2ToS3 u).1 (su2ToS3 g).1 :=
  halfReTr_mul_inv_eq_dot u g

lemma halfReTr_inv_mul_eq_quatDot (u g : SU2Mat) :
    halfReTr (u⁻¹ * g) = quatDot (su2ToS3 u).1 (su2ToS3 g).1 := by
  have h : halfReTr (u⁻¹ * g) = halfReTr (u * g⁻¹) := by
    rw [← CanonicalTransferOperatorVacuum.halfReTr_inv (u⁻¹ * g)]
    have heq : (u⁻¹ * g)⁻¹ = g⁻¹ * u := by group
    rw [heq, halfReTr_mul_comm]
  rw [h, halfReTr_mul_inv_eq_quatDot]

lemma halfReTr_mul_inv_comm (u g : SU2Mat) :
    halfReTr (g * u⁻¹) = halfReTr (u * g⁻¹) := by
  rw [← CanonicalTransferOperatorVacuum.halfReTr_inv (g * u⁻¹)]
  have heq : (g * u⁻¹)⁻¹ = u * g⁻¹ := by group
  rw [heq]

lemma edgeKineticDefect_comm (U V : Cfg) (e : (spatialTorus3D L).Edge) :
    edgeKineticDefect U V e = edgeKineticDefect V U e := by
  unfold edgeKineticDefect
  rw [halfReTr_mul_inv_comm]

/-- Every plaquette `q ∈ incidentPlaqs e` contains `e` as one of its 4 boundary edges. -/
lemma exists_plaqEdge_eq_of_mem_incidentPlaqs
    {e : (spatialTorus3D L).Edge} {q : (spatialTorus3D L).Plaq}
    (hq : q ∈ incidentPlaqs e) :
    e = (spatialTorus3D L).p0 q ∨ e = (spatialTorus3D L).p1 q ∨
      e = (spatialTorus3D L).p2 q ∨ e = (spatialTorus3D L).p3 q := by
  rw [incidentPlaqs, List.mem_toFinset] at hq
  rcases e with ⟨⟨x, y, z⟩, d⟩
  fin_cases d
  · simp only [incidentPlaqsList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · left; rfl
    · right; right; left; simp [spatialTorus3D, sub_add_cancel]
    · right; right; right; rfl
    · right; left; simp [spatialTorus3D, sub_add_cancel]
  · simp only [incidentPlaqsList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · right; right; right; rfl
    · right; left; simp [spatialTorus3D, sub_add_cancel]
    · left; rfl
    · right; right; left; simp [spatialTorus3D, sub_add_cancel]
  · simp only [incidentPlaqsList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · right; right; right; rfl
    · right; left; simp [spatialTorus3D, sub_add_cancel]
    · left; rfl
    · right; right; left; simp [spatialTorus3D, sub_add_cancel]

/-- Exact spatial staple `s ∈ SU(2)` contributed by plaquette `q` to edge `e` in slice `U`,
    oriented so that `halfReTr (plaqHolonomy (updateEdge U e g) q) = halfReTr (s * g⁻¹)`
    whenever `2 ≤ L` and `q ∈ incidentPlaqs e`. -/
def plaqStaple (e : (spatialTorus3D L).Edge) (q : (spatialTorus3D L).Plaq) (U : Cfg) : SU2Mat :=
  let S := spatialTorus3D L
  if e = S.p0 q then U (S.p3 q) * U (S.p2 q) * (U (S.p1 q))⁻¹
  else if e = S.p1 q then (U (S.p0 q))⁻¹ * U (S.p3 q) * U (S.p2 q)
  else if e = S.p2 q then (U (S.p3 q))⁻¹ * U (S.p0 q) * U (S.p1 q)
  else if e = S.p3 q then U (S.p0 q) * U (S.p1 q) * (U (S.p2 q))⁻¹
  else 1

lemma continuous_plaqStaple (e : (spatialTorus3D L).Edge) (q : (spatialTorus3D L).Plaq) :
    Continuous (plaqStaple e q) := by
  have hc : ∀ e₁ : (spatialTorus3D L).Edge, Continuous (fun U : Cfg => U e₁) :=
    fun e₁ => continuous_apply e₁
  by_cases h0 : e = (spatialTorus3D L).p0 q
  · have heq : plaqStaple e q = fun U =>
        U ((spatialTorus3D L).p3 q) * U ((spatialTorus3D L).p2 q) * (U ((spatialTorus3D L).p1 q))⁻¹ := by
      funext U; unfold plaqStaple; dsimp only; rw [if_pos h0]
    rw [heq]
    exact ((hc ((spatialTorus3D L).p3 q)).mul (hc ((spatialTorus3D L).p2 q))).mul
      (continuous_inv.comp (hc ((spatialTorus3D L).p1 q)))
  · by_cases h1 : e = (spatialTorus3D L).p1 q
    · have heq : plaqStaple e q = fun U =>
          (U ((spatialTorus3D L).p0 q))⁻¹ * U ((spatialTorus3D L).p3 q) * U ((spatialTorus3D L).p2 q) := by
        funext U; unfold plaqStaple; dsimp only; rw [if_neg h0, if_pos h1]
      rw [heq]
      exact ((continuous_inv.comp (hc ((spatialTorus3D L).p0 q))).mul
        (hc ((spatialTorus3D L).p3 q))).mul (hc ((spatialTorus3D L).p2 q))
    · by_cases h2 : e = (spatialTorus3D L).p2 q
      · have heq : plaqStaple e q = fun U =>
            (U ((spatialTorus3D L).p3 q))⁻¹ * U ((spatialTorus3D L).p0 q) * U ((spatialTorus3D L).p1 q) := by
          funext U; unfold plaqStaple; dsimp only; rw [if_neg h0, if_neg h1, if_pos h2]
        rw [heq]
        exact ((continuous_inv.comp (hc ((spatialTorus3D L).p3 q))).mul
          (hc ((spatialTorus3D L).p0 q))).mul (hc ((spatialTorus3D L).p1 q))
      · by_cases h3 : e = (spatialTorus3D L).p3 q
        · have heq : plaqStaple e q = fun U =>
              U ((spatialTorus3D L).p0 q) * U ((spatialTorus3D L).p1 q) * (U ((spatialTorus3D L).p2 q))⁻¹ := by
            funext U; unfold plaqStaple; dsimp only; rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]
          rw [heq]
          exact ((hc ((spatialTorus3D L).p0 q)).mul (hc ((spatialTorus3D L).p1 q))).mul
            (continuous_inv.comp (hc ((spatialTorus3D L).p2 q)))
        · have heq : plaqStaple e q = fun _ => (1 : SU2Mat) := by
            funext U; unfold plaqStaple; dsimp only; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3]
          rw [heq]
          exact continuous_const

/-- For `2 ≤ L`, the 4 boundary edges of `q` are pairwise distinct, so `plaqStaple e q U`
    does NOT depend on `U e`. -/
lemma plaqStaple_updateEdge (hL : 2 ≤ L)
    (e : (spatialTorus3D L).Edge) (q : (spatialTorus3D L).Plaq) (U : Cfg) (g : SU2Mat) :
    plaqStaple e q (updateEdge U e g) = plaqStaple e q U := by
  have hinj := plaqEdge_injective_of_two_le hL q
  have hne : ∀ {i j : Fin 4}, i ≠ j →
      plaqEdge (spatialTorus3D L) q i ≠ plaqEdge (spatialTorus3D L) q j :=
    fun hij h => hij (hinj h)
  have h01 : (spatialTorus3D L).p0 q ≠ (spatialTorus3D L).p1 q := hne (by decide : (0 : Fin 4) ≠ 1)
  have h02 : (spatialTorus3D L).p0 q ≠ (spatialTorus3D L).p2 q := hne (by decide : (0 : Fin 4) ≠ 2)
  have h03 : (spatialTorus3D L).p0 q ≠ (spatialTorus3D L).p3 q := hne (by decide : (0 : Fin 4) ≠ 3)
  have h12 : (spatialTorus3D L).p1 q ≠ (spatialTorus3D L).p2 q := hne (by decide : (1 : Fin 4) ≠ 2)
  have h13 : (spatialTorus3D L).p1 q ≠ (spatialTorus3D L).p3 q := hne (by decide : (1 : Fin 4) ≠ 3)
  have h23 : (spatialTorus3D L).p2 q ≠ (spatialTorus3D L).p3 q := hne (by decide : (2 : Fin 4) ≠ 3)
  unfold plaqStaple
  dsimp only
  split_ifs with h0 h1 h2 h3
  · subst h0; simp [updateEdge, h01.symm, h02.symm, h03.symm]
  · subst h1; simp [updateEdge, h01, h12.symm, h13.symm]
  · subst h2; simp [updateEdge, h02, h12, h23.symm]
  · subst h3; simp [updateEdge, h03, h13, h23]
  · rfl

/-- Exact linear-in-`g` plaquette character identity for `2 ≤ L` and `q ∈ incidentPlaqs e`. -/
lemma halfReTr_plaqHolonomy_updateEdge_eq_staple (hL : 2 ≤ L)
    (e : (spatialTorus3D L).Edge) {q : (spatialTorus3D L).Plaq} (hq : q ∈ incidentPlaqs e)
    (U : Cfg) (g : SU2Mat) :
    halfReTr (plaqHolonomy (spatialTorus3D L) (updateEdge U e g) q) =
      halfReTr (plaqStaple e q U * g⁻¹) := by
  have hinj := plaqEdge_injective_of_two_le hL q
  have hne : ∀ {i j : Fin 4}, i ≠ j →
      plaqEdge (spatialTorus3D L) q i ≠ plaqEdge (spatialTorus3D L) q j :=
    fun hij h => hij (hinj h)
  have h01 : (spatialTorus3D L).p0 q ≠ (spatialTorus3D L).p1 q := hne (by decide : (0 : Fin 4) ≠ 1)
  have h02 : (spatialTorus3D L).p0 q ≠ (spatialTorus3D L).p2 q := hne (by decide : (0 : Fin 4) ≠ 2)
  have h03 : (spatialTorus3D L).p0 q ≠ (spatialTorus3D L).p3 q := hne (by decide : (0 : Fin 4) ≠ 3)
  have h12 : (spatialTorus3D L).p1 q ≠ (spatialTorus3D L).p2 q := hne (by decide : (1 : Fin 4) ≠ 2)
  have h13 : (spatialTorus3D L).p1 q ≠ (spatialTorus3D L).p3 q := hne (by decide : (1 : Fin 4) ≠ 3)
  have h23 : (spatialTorus3D L).p2 q ≠ (spatialTorus3D L).p3 q := hne (by decide : (2 : Fin 4) ≠ 3)
  rcases exists_plaqEdge_eq_of_mem_incidentPlaqs hq with h0 | h1 | h2 | h3
  · subst h0
    unfold plaqHolonomy plaqStaple
    simp only [↓reduceIte, updateEdge, Function.update_self,
      Function.update_of_ne h01.symm, Function.update_of_ne h02.symm,
      Function.update_of_ne h03.symm]
    rw [← CanonicalTransferOperatorVacuum.halfReTr_inv (U ((spatialTorus3D L).p3 q) *
      U ((spatialTorus3D L).p2 q) * (U ((spatialTorus3D L).p1 q))⁻¹ * g⁻¹)]
    congr 1; group
  · subst h1
    unfold plaqHolonomy plaqStaple
    simp only [h01.symm, ↓reduceIte, updateEdge, Function.update_self,
      Function.update_of_ne h01, Function.update_of_ne h12.symm,
      Function.update_of_ne h13.symm]
    rw [← CanonicalTransferOperatorVacuum.halfReTr_inv ((U ((spatialTorus3D L).p0 q))⁻¹ *
      U ((spatialTorus3D L).p3 q) * U ((spatialTorus3D L).p2 q) * g⁻¹)]
    have hL1 : U ((spatialTorus3D L).p0 q) * g * (U ((spatialTorus3D L).p2 q))⁻¹ *
        (U ((spatialTorus3D L).p3 q))⁻¹ =
        U ((spatialTorus3D L).p0 q) * (g * (U ((spatialTorus3D L).p2 q))⁻¹ *
          (U ((spatialTorus3D L).p3 q))⁻¹) := by group
    rw [hL1, halfReTr_mul_comm]
    congr 1; group
  · subst h2
    unfold plaqHolonomy plaqStaple
    simp only [h02.symm, h12.symm, ↓reduceIte, updateEdge, Function.update_self,
      Function.update_of_ne h02, Function.update_of_ne h12,
      Function.update_of_ne h23.symm]
    have heq : U ((spatialTorus3D L).p0 q) * U ((spatialTorus3D L).p1 q) * g⁻¹ *
        (U ((spatialTorus3D L).p3 q))⁻¹ =
        (U ((spatialTorus3D L).p0 q) * U ((spatialTorus3D L).p1 q) * g⁻¹) *
        (U ((spatialTorus3D L).p3 q))⁻¹ := rfl
    rw [heq, halfReTr_mul_comm]
    congr 1; group
  · subst h3
    unfold plaqHolonomy plaqStaple
    simp only [h03.symm, h13.symm, h23.symm, ↓reduceIte, updateEdge, Function.update_self,
      Function.update_of_ne h03, Function.update_of_ne h13,
      Function.update_of_ne h23]

/-- **Exact Single-Link 6-Staple Quaternion Tilt Vector** in `ℝ⁴ ≅ ℍ`:
    the sum of the 2 temporal staples (`U_prev e`, `U_next e`) and the 4 spatial staples
    (`plaqStaple e q U_mid`, `q ∈ incidentPlaqs e`), all carrying coupling `β` in
    `pinnedCentralSliceWeight` (where the two `(β/2) * S_spatial(U_mid)` factors from
    `K(U_prev, U_mid) * K(U_mid, U_next)` sum to `β * S_spatial(U_mid)`). -/
def singleLinkTiltVec (e : (spatialTorus3D L).Edge)
    (U_prev U_next U_mid : Cfg) : Fin 4 → ℝ :=
  fun i =>
    (su2ToS3 (U_prev e)).1 i + (su2ToS3 (U_next e)).1 i +
      ∑ q ∈ incidentPlaqs e, (su2ToS3 (plaqStaple e q U_mid)).1 i

lemma continuous_su2ToS3_coord (i : Fin 4) :
    Continuous (fun g : SU2Mat => (su2ToS3 g).1 i) :=
  (continuous_apply i).comp (continuous_subtype_val.comp su2ToS3Homeomorph.continuous)

lemma continuous_singleLinkTiltVec (e : (spatialTorus3D L).Edge) :
    Continuous (fun p : Cfg3 => singleLinkTiltVec e p.1.1 p.2 p.1.2) := by
  refine continuous_pi fun i => ?_
  have h1 : Continuous (fun p : Cfg3 => (su2ToS3 (p.1.1 e)).1 i) :=
    (continuous_su2ToS3_coord i).comp ((continuous_apply e).comp (continuous_fst.comp continuous_fst))
  have h2 : Continuous (fun p : Cfg3 => (su2ToS3 (p.2 e)).1 i) :=
    (continuous_su2ToS3_coord i).comp ((continuous_apply e).comp continuous_snd)
  have h3 : Continuous (fun p : Cfg3 =>
      ∑ q ∈ incidentPlaqs e, (su2ToS3 (plaqStaple e q p.1.2)).1 i) :=
    continuous_finsetSum _ fun q _ =>
      (continuous_su2ToS3_coord i).comp
        ((continuous_plaqStaple e q).comp (continuous_snd.comp continuous_fst))
  exact (h1.add h2).add h3

/-- For `2 ≤ L`, `singleLinkTiltVec e U_prev U_next U_mid` does NOT depend on `U_mid e`. -/
theorem singleLinkTiltVec_updateEdge (hL : 2 ≤ L)
    (e : (spatialTorus3D L).Edge) (U_prev U_next U_mid : Cfg) (g : SU2Mat) :
    singleLinkTiltVec e U_prev U_next (updateEdge U_mid e g) =
      singleLinkTiltVec e U_prev U_next U_mid := by
  funext i
  unfold singleLinkTiltVec
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [plaqStaple_updateEdge hL e q U_mid g]

/-- Total middle-slice Wilson action exponent appearing in `pinnedCentralSliceWeight`:
    `β * S_spatial(U_mid) + β * K_kin(U_prev, U_mid) + β * K_kin(U_mid, U_next)`. -/
def singleLinkAction (β : ℝ) (U_prev U_next U_mid : Cfg) : ℝ :=
  β * spatialWilsonAction (spatialTorus3D L) U_mid +
    β * interSliceKinetic (spatialTorus3D L) U_prev U_mid +
    β * interSliceKinetic (spatialTorus3D L) U_mid U_next

/-- The `U_mid e`-independent part of `singleLinkAction` (all plaquettes not incident to `e`
    and all temporal bonds `e' ≠ e`). -/
def singleLinkActionConst (β : ℝ) (e : (spatialTorus3D L).Edge)
    (U_prev U_next U_mid : Cfg) : ℝ :=
  β * ∑ q ∈ (Finset.univ : Finset (spatialTorus3D L).Plaq) \ incidentPlaqs e,
      halfReTr (plaqHolonomy (spatialTorus3D L) U_mid q) +
    β * ∑ e' ∈ Finset.univ.erase e, halfReTr (U_prev e' * (U_mid e')⁻¹) +
    β * ∑ e' ∈ Finset.univ.erase e, halfReTr (U_mid e' * (U_next e')⁻¹)

lemma singleLinkActionConst_updateEdge (β : ℝ)
    (e : (spatialTorus3D L).Edge) (U_prev U_next U_mid : Cfg) (g : SU2Mat) :
    singleLinkActionConst β e U_prev U_next (updateEdge U_mid e g) =
      singleLinkActionConst β e U_prev U_next U_mid := by
  classical
  unfold singleLinkActionConst
  have hagree : ∀ e' ∉ ({e} : Finset (spatialTorus3D L).Edge),
      updateEdge U_mid e g e' = U_mid e' := fun e' he' => by
    have hne : e' ≠ e := by simpa using he'
    simp [updateEdge, hne]
  have hsp :
      ∑ q ∈ (Finset.univ : Finset (spatialTorus3D L).Plaq) \ incidentPlaqs e,
          halfReTr (plaqHolonomy (spatialTorus3D L) (updateEdge U_mid e g) q) =
        ∑ q ∈ (Finset.univ : Finset (spatialTorus3D L).Plaq) \ incidentPlaqs e,
          halfReTr (plaqHolonomy (spatialTorus3D L) U_mid q) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hnot : q ∉ affectedPlaqs ({e} : Finset (spatialTorus3D L).Edge) := by
      simp only [affectedPlaqs, Finset.singleton_biUnion]
      exact (Finset.mem_sdiff.mp hq).2
    rw [plaqHolonomy_eq_of_agree_outside_affected hagree hnot]
  have hk1 :
      ∑ e' ∈ Finset.univ.erase e, halfReTr (U_prev e' * (updateEdge U_mid e g e')⁻¹) =
        ∑ e' ∈ Finset.univ.erase e, halfReTr (U_prev e' * (U_mid e')⁻¹) := by
    refine Finset.sum_congr rfl fun e' he' => ?_
    have hne : e' ≠ e := (Finset.mem_erase.mp he').1
    simp [updateEdge, hne]
  have hk2 :
      ∑ e' ∈ Finset.univ.erase e, halfReTr (updateEdge U_mid e g e' * (U_next e')⁻¹) =
        ∑ e' ∈ Finset.univ.erase e, halfReTr (U_mid e' * (U_next e')⁻¹) := by
    refine Finset.sum_congr rfl fun e' he' => ?_
    have hne : e' ≠ e := (Finset.mem_erase.mp he').1
    simp [updateEdge, hne]
  rw [hsp, hk1, hk2]

/-- **Exact Linear-in-`g` Single-Link Action Identity (for `2 ≤ L`):**
    `singleLinkAction β U_prev U_next (updateEdge U_mid e g)` equals
    `β * quatDot (singleLinkTiltVec e U_prev U_next U_mid) (su2ToS3 g).1 + singleLinkActionConst β e U_prev U_next U_mid`. -/
theorem singleLinkAction_updateEdge (hL : 2 ≤ L) (β : ℝ)
    (e : (spatialTorus3D L).Edge) (U_prev U_next U_mid : Cfg) (g : SU2Mat) :
    singleLinkAction β U_prev U_next (updateEdge U_mid e g) =
      β * quatDot (singleLinkTiltVec e U_prev U_next U_mid) (su2ToS3 g).1 +
        singleLinkActionConst β e U_prev U_next U_mid := by
  have hsp : spatialWilsonAction (spatialTorus3D L) (updateEdge U_mid e g) =
      (∑ q ∈ incidentPlaqs e, halfReTr (plaqStaple e q U_mid * g⁻¹)) +
        ∑ q ∈ (Finset.univ : Finset (spatialTorus3D L).Plaq) \ incidentPlaqs e,
          halfReTr (plaqHolonomy (spatialTorus3D L) U_mid q) := by
    unfold spatialWilsonAction
    rw [← Finset.sum_sdiff (Finset.subset_univ (incidentPlaqs e)), add_comm]
    have h1 : ∑ q ∈ incidentPlaqs e, halfReTr (plaqHolonomy (spatialTorus3D L) (updateEdge U_mid e g) q) =
        ∑ q ∈ incidentPlaqs e, halfReTr (plaqStaple e q U_mid * g⁻¹) :=
      Finset.sum_congr rfl fun q hq => halfReTr_plaqHolonomy_updateEdge_eq_staple hL e hq U_mid g
    have h2 : ∑ q ∈ (Finset.univ : Finset (spatialTorus3D L).Plaq) \ incidentPlaqs e,
          halfReTr (plaqHolonomy (spatialTorus3D L) (updateEdge U_mid e g) q) =
        ∑ q ∈ (Finset.univ : Finset (spatialTorus3D L).Plaq) \ incidentPlaqs e,
          halfReTr (plaqHolonomy (spatialTorus3D L) U_mid q) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hagree : ∀ e' ∉ ({e} : Finset (spatialTorus3D L).Edge),
          updateEdge U_mid e g e' = U_mid e' := fun e' he' => by
        have hne : e' ≠ e := by simpa using he'
        simp [updateEdge, hne]
      have hnot : q ∉ affectedPlaqs ({e} : Finset (spatialTorus3D L).Edge) := by
        simp only [affectedPlaqs, Finset.singleton_biUnion]
        exact (Finset.mem_sdiff.mp hq).2
      rw [plaqHolonomy_eq_of_agree_outside_affected hagree hnot]
    rw [h1, h2]
  have hk1 : interSliceKinetic (spatialTorus3D L) U_prev (updateEdge U_mid e g) =
      halfReTr (U_prev e * g⁻¹) +
        ∑ e' ∈ Finset.univ.erase e, halfReTr (U_prev e' * (U_mid e')⁻¹) := by
    unfold interSliceKinetic
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e)]
    have h1 : halfReTr (U_prev e * (updateEdge U_mid e g e)⁻¹) = halfReTr (U_prev e * g⁻¹) := by
      simp [updateEdge]
    have h2 : ∑ e' ∈ Finset.univ.erase e, halfReTr (U_prev e' * (updateEdge U_mid e g e')⁻¹) =
        ∑ e' ∈ Finset.univ.erase e, halfReTr (U_prev e' * (U_mid e')⁻¹) := by
      refine Finset.sum_congr rfl fun e' he' => ?_
      have hne : e' ≠ e := (Finset.mem_erase.mp he').1
      simp [updateEdge, hne]
    rw [h1, h2]
  have hk2 : interSliceKinetic (spatialTorus3D L) (updateEdge U_mid e g) U_next =
      halfReTr (U_next e * g⁻¹) +
        ∑ e' ∈ Finset.univ.erase e, halfReTr (U_mid e' * (U_next e')⁻¹) := by
    unfold interSliceKinetic
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e)]
    have h1 : halfReTr (updateEdge U_mid e g e * (U_next e)⁻¹) = halfReTr (U_next e * g⁻¹) := by
      simp [updateEdge, halfReTr_mul_inv_comm]
    have h2 : ∑ e' ∈ Finset.univ.erase e, halfReTr (updateEdge U_mid e g e' * (U_next e')⁻¹) =
        ∑ e' ∈ Finset.univ.erase e, halfReTr (U_mid e' * (U_next e')⁻¹) := by
      refine Finset.sum_congr rfl fun e' he' => ?_
      have hne : e' ≠ e := (Finset.mem_erase.mp he').1
      simp [updateEdge, hne]
    rw [h1, h2]
  have hdot : quatDot (singleLinkTiltVec e U_prev U_next U_mid) (su2ToS3 g).1 =
      halfReTr (U_prev e * g⁻¹) + halfReTr (U_next e * g⁻¹) +
        ∑ q ∈ incidentPlaqs e, halfReTr (plaqStaple e q U_mid * g⁻¹) := by
    unfold singleLinkTiltVec
    rw [quatDot_add_left, quatDot_add_left, quatDot_sum_left]
    simp only [halfReTr_mul_inv_eq_quatDot]
  unfold singleLinkAction singleLinkActionConst
  rw [hsp, hk1, hk2, hdot]
  ring

/-- Exact factorization of `pinnedCentralSliceWeight` along edge `e` (for `2 ≤ L`). -/
theorem pinnedCentralSliceWeight_updateEdge_eq (hL : 2 ≤ L) (β : ℝ)
    (e : (spatialTorus3D L).Edge) (U_prev U_next U_mid : Cfg) (g : SU2Mat) :
    pinnedCentralSliceWeight (spatialTorus3D L) β U_prev U_next (updateEdge U_mid e g) =
      Real.exp (singleLinkActionConst β e U_prev U_next U_mid) *
        Real.exp (β * quatDot (singleLinkTiltVec e U_prev U_next U_mid) (su2ToS3 g).1) := by
  unfold pinnedCentralSliceWeight
  change Real.exp (singleLinkAction β U_prev U_next (updateEdge U_mid e g)) = _
  rw [singleLinkAction_updateEdge hL β e U_prev U_next U_mid g, Real.exp_add, mul_comm]

/-- Partition function of the tilted Haar law `∝ exp(β * ⟨W, g⟩)` on `SU(2)`. -/
def singleLinkTiltZ (β : ℝ) (W : Fin 4 → ℝ) : ℝ :=
  ∫ g : SU2Mat, Real.exp (β * quatDot W (su2ToS3 g).1) ∂su2Haar

lemma continuous_exp_quatDot (β : ℝ) (W : Fin 4 → ℝ) :
    Continuous (fun g : SU2Mat => Real.exp (β * quatDot W (su2ToS3 g).1)) := by
  unfold quatDot
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  exact (((continuous_const.mul (continuous_su2ToS3_coord 0)).add
    (continuous_const.mul (continuous_su2ToS3_coord 1))).add
    (continuous_const.mul (continuous_su2ToS3_coord 2))).add
    (continuous_const.mul (continuous_su2ToS3_coord 3))

lemma singleLinkTiltZ_pos (β : ℝ) (W : Fin 4 → ℝ) : 0 < singleLinkTiltZ β W := by
  unfold singleLinkTiltZ
  have hcont := continuous_exp_quatDot β W
  haveI : Nonempty SU2Mat := ⟨1⟩
  obtain ⟨g0, _, hg0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hmin : Real.exp (β * quatDot W (su2ToS3 g0).1) ≤
      ∫ g : SU2Mat, Real.exp (β * quatDot W (su2ToS3 g).1) ∂su2Haar := by
    have hconst : ∫ _g : SU2Mat, Real.exp (β * quatDot W (su2ToS3 g0).1) ∂su2Haar =
        Real.exp (β * quatDot W (su2ToS3 g0).1) := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← hconst]
    exact integral_mono (integrable_const _)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun g => hg0 (Set.mem_univ g)
  exact (Real.exp_pos _).trans_le hmin

/-- Normalized Haar-tilted probability measure on `SU(2)` with tilt vector `W : Fin 4 → ℝ`:
    `dμ_{β, W}(g) = exp(β * ⟨W, g⟩) / Z(β, W) dμ_Haar(g)`. -/
def singleLinkTiltMeasure (β : ℝ) (W : Fin 4 → ℝ) : Measure SU2Mat :=
  su2Haar.withDensity fun g =>
    ENNReal.ofReal (Real.exp (β * quatDot W (su2ToS3 g).1) / singleLinkTiltZ β W)

instance isProbabilityMeasure_singleLinkTiltMeasure (β : ℝ) (W : Fin 4 → ℝ) :
    IsProbabilityMeasure (singleLinkTiltMeasure β W) := by
  unfold singleLinkTiltMeasure
  have hZ := singleLinkTiltZ_pos β W
  have hint : Integrable (fun g : SU2Mat => Real.exp (β * quatDot W (su2ToS3 g).1)) su2Haar :=
    (continuous_exp_quatDot β W).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hnn : 0 ≤ᵐ[su2Haar] fun g : SU2Mat =>
      Real.exp (β * quatDot W (su2ToS3 g).1) / singleLinkTiltZ β W :=
    Eventually.of_forall fun g => div_nonneg (Real.exp_pos _).le hZ.le
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const _) hnn, integral_div]
  change ENNReal.ofReal (singleLinkTiltZ β W / singleLinkTiltZ β W) = 1
  rw [div_self hZ.ne', ENNReal.ofReal_one]

/-- Exact Bochner integral formula under `singleLinkTiltMeasure β W`. -/
lemma integral_singleLinkTiltMeasure (β : ℝ) (W : Fin 4 → ℝ) (φ : SU2Mat → ℝ) :
    ∫ g, φ g ∂(singleLinkTiltMeasure β W) =
      (∫ g, Real.exp (β * quatDot W (su2ToS3 g).1) * φ g ∂su2Haar) / singleLinkTiltZ β W := by
  have hZ := singleLinkTiltZ_pos β W
  have hd_m : Measurable (fun g : SU2Mat =>
      Real.exp (β * quatDot W (su2ToS3 g).1) / singleLinkTiltZ β W) :=
    (continuous_exp_quatDot β W).measurable.div_const _
  have hEq : singleLinkTiltMeasure β W =
      su2Haar.withDensity (fun g =>
        ((Real.toNNReal (Real.exp (β * quatDot W (su2ToS3 g).1) / singleLinkTiltZ β W) : ℝ≥0) : ℝ≥0∞)) :=
    rfl
  rw [hEq, integral_withDensity_eq_integral_smul hd_m.real_toNNReal, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  have hnn : 0 ≤ Real.exp (β * quatDot W (su2ToS3 g).1) / singleLinkTiltZ β W :=
    div_nonneg (Real.exp_pos _).le hZ.le
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hnn]
  ring

/-- **Exact `ψ₀`-Free Single-Link Conditional Law** of `U_mid e` given `(U_prev, U_next, U_mid|_{eᶜ})`:
    depends ONLY on `β` and the 6 local staples (`singleLinkTiltVec e U_prev U_next U_mid`),
    with ZERO dependence on the nonlocal principal eigenfunction `E.ψ0`. -/
def singleLinkCondLaw (β : ℝ) (e : (spatialTorus3D L).Edge)
    (U_prev U_next U_mid : Cfg) : Measure SU2Mat :=
  singleLinkTiltMeasure β (singleLinkTiltVec e U_prev U_next U_mid)

instance isProbabilityMeasure_singleLinkCondLaw (β : ℝ)
    (e : (spatialTorus3D L).Edge) (U_prev U_next U_mid : Cfg) :
    IsProbabilityMeasure (singleLinkCondLaw β e U_prev U_next U_mid) := by
  unfold singleLinkCondLaw; infer_instance

lemma singleLinkCondLaw_updateEdge (hL : 2 ≤ L) (β : ℝ)
    (e : (spatialTorus3D L).Edge) (U_prev U_next U_mid : Cfg) (g : SU2Mat) :
    singleLinkCondLaw β e U_prev U_next (updateEdge U_mid e g) =
      singleLinkCondLaw β e U_prev U_next U_mid := by
  unfold singleLinkCondLaw
  rw [singleLinkTiltVec_updateEdge hL e U_prev U_next U_mid g]

/-- Measure-preserving identification of `su2Haar` with `pinnedBlockHaar S {e}`. -/
private lemma measurePreserving_constSingletonHaar (e : (spatialTorus3D L).Edge) :
    MeasurePreserving (fun g : SU2Mat => (fun _ : ({e} : Finset (spatialTorus3D L).Edge) => g))
      su2Haar (pinnedBlockHaar (spatialTorus3D L) {e}) := by
  have hm : Measurable (fun g : SU2Mat => (fun _ : ({e} : Finset (spatialTorus3D L).Edge) => g)) :=
    measurable_pi_lambda _ fun _ => measurable_id
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun g : SU2Mat => (fun _ : ({e} : Finset (spatialTorus3D L).Edge) => g)) ⁻¹'
      Set.univ.pi s = s ⟨e, Finset.mem_singleton_self e⟩ := by
    ext g
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h; exact h ⟨e, Finset.mem_singleton_self e⟩
    · intro h ⟨e', he'⟩
      have heq : e' = e := Finset.mem_singleton.mp he'
      subst heq; exact h
  rw [hpre]
  have hcard : (Finset.univ : Finset ({e} : Finset (spatialTorus3D L).Edge)) =
      {⟨e, Finset.mem_singleton_self e⟩} := by
    ext ⟨e', he'⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact Finset.mem_singleton.mp he'
  rw [hcard, Finset.prod_singleton]

/-- Pointwise identification of `pinnedThreeSliceMeasure` for `A = {e}` with `singleLinkCondLaw`. -/
lemma integral_pinnedThreeSliceMeasure_singleton_eq (hL : 2 ≤ L) (β : ℝ)
    (e : (spatialTorus3D L).Edge) (p : Cfg3) {H : Cfg3 → ℝ} (hH : Measurable H) :
    ∫ q, H q ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β {e}
        (sliceExtProj (spatialTorus3D L) {e} p)) =
      ∫ g : SU2Mat, H ((p.1.1, updateEdge p.1.2 e g), p.2)
        ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2) := by
  rw [integral_pinnedThreeSliceMeasure (spatialTorus3D L) β {e} _ hH]
  set θ := sliceExtProj (spatialTorus3D L) {e} p
  have hmp := measurePreserving_constSingletonHaar e
  have hpatch : ∀ g : SU2Mat,
      patchActiveExt (spatialTorus3D L) {e} (fun _ => g) θ.2.2 = updateEdge p.1.2 e g := by
    intro g
    funext e'
    rw [patchActiveExt_apply]
    by_cases h : e' ∈ ({e} : Finset (spatialTorus3D L).Edge)
    · have heq : e' = e := Finset.mem_singleton.mp h
      subst heq; simp [updateEdge]
    · have hne : e' ≠ e := by simpa using h
      simp [θ, sliceExtProj, Y0, updateEdge, h, hne]
  have hsymm : ∀ g : SU2Mat,
      (threeSliceSplitEquiv (spatialTorus3D L) {e}).symm (fun _ => g, θ) =
        ((p.1.1, updateEdge p.1.2 e g), p.2) := by
    intro g
    change ((θ.1, patchActiveExt (spatialTorus3D L) {e} (fun _ => g) θ.2.2), θ.2.1) = _
    rw [hpatch g]; rfl
  have hZ_eq : activeSliceZ (spatialTorus3D L) β {e} θ =
      Real.exp (singleLinkActionConst β e p.1.1 p.2 p.1.2) *
        singleLinkTiltZ β (singleLinkTiltVec e p.1.1 p.2 p.1.2) := by
    unfold activeSliceZ
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (continuous_activeSliceWeight_fiber (spatialTorus3D L) β {e} θ).aestronglyMeasurable]
    have hrew : (fun g : SU2Mat =>
        pinnedCentralSliceWeight (spatialTorus3D L) β θ.1 θ.2.1
          (patchActiveExt (spatialTorus3D L) {e} (fun _ => g) θ.2.2)) =
        fun g => Real.exp (singleLinkActionConst β e p.1.1 p.2 p.1.2) *
          Real.exp (β * quatDot (singleLinkTiltVec e p.1.1 p.2 p.1.2) (su2ToS3 g).1) := by
      funext g
      rw [hpatch g]
      exact pinnedCentralSliceWeight_updateEdge_eq hL β e p.1.1 p.2 p.1.2 g
    rw [hrew, integral_const_mul]
    rfl
  have hmeas_int : Measurable (fun u_act : ({e} : Finset (spatialTorus3D L).Edge) → SU2Mat =>
      (pinnedCentralSliceWeight (spatialTorus3D L) β θ.1 θ.2.1
        (patchActiveExt (spatialTorus3D L) {e} u_act θ.2.2) /
        activeSliceZ (spatialTorus3D L) β {e} θ) *
        H ((threeSliceSplitEquiv (spatialTorus3D L) {e}).symm (u_act, θ))) := by
    refine ((continuous_activeSliceWeight_fiber (spatialTorus3D L) β {e} θ).measurable.div_const _).mul ?_
    exact hH.comp ((threeSliceSplitEquiv (spatialTorus3D L) {e}).symm.measurable.comp
      (measurable_id.prodMk measurable_const))
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_int.aestronglyMeasurable]
  unfold singleLinkCondLaw
  rw [integral_singleLinkTiltMeasure, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  rw [hpatch g, hsymm g, hZ_eq]
  change (pinnedCentralSliceWeight (spatialTorus3D L) β p.1.1 p.2 (updateEdge p.1.2 e g) /
      (Real.exp (singleLinkActionConst β e p.1.1 p.2 p.1.2) *
        singleLinkTiltZ β (singleLinkTiltVec e p.1.1 p.2 p.1.2))) *
      H ((p.1.1, updateEdge p.1.2 e g), p.2) = _
  rw [pinnedCentralSliceWeight_updateEdge_eq hL β e p.1.1 p.2 p.1.2 g]
  have hexp_ne : Real.exp (singleLinkActionConst β e p.1.1 p.2 p.1.2) ≠ 0 := (Real.exp_pos _).ne'
  have hZ_ne : singleLinkTiltZ β (singleLinkTiltVec e p.1.1 p.2 p.1.2) ≠ 0 :=
    (singleLinkTiltZ_pos _ _).ne'
  field_simp [hexp_ne, hZ_ne]

/-- **Exact Set-Level Single-Link Disintegration Identity on `threeSliceLaw E` (for `2 ≤ L`):**
    For every `sliceExtSigma (spatialTorus3D L) {e}`-measurable set `s` and every integrable
    measurable `H : Cfg3 → ℝ`, conditioning on `(U₋, U₊, U₀|_{eᶜ})` yields the exact `ψ₀`-free
    `singleLinkCondLaw`:
    `∫ p in s, H p ∂(threeSliceLaw E) = ∫ p in s, (∫ g, H ((p.1.1, updateEdge p.1.2 e g), p.2) ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2)) ∂(threeSliceLaw E)`. -/
theorem threeSliceLaw_singleLink_disintegration_set (hL : 2 ≤ L)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (e : (spatialTorus3D L).Edge)
    {H : Cfg3 → ℝ} (hH_m : Measurable H) (hH_int : Integrable H (threeSliceLaw E))
    {s : Set Cfg3} (hs : MeasurableSet[sliceExtSigma (spatialTorus3D L) {e}] s) :
    ∫ p in s, H p ∂(threeSliceLaw E) =
      ∫ p in s, (∫ g : SU2Mat, H ((p.1.1, updateEdge p.1.2 e g), p.2)
        ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2)) ∂(threeSliceLaw E) := by
  have hdis := threeSliceLaw_disintegration_testing (spatialTorus3D L) β {e} E hH_m hH_int hs
  rw [← hdis]
  refine setIntegral_congr_fun (sliceExtSigma_le (spatialTorus3D L) {e} s hs) fun p _ => ?_
  exact integral_pinnedThreeSliceMeasure_singleton_eq hL β e p hH_m

/-- **Exact Full Single-Link Disintegration Identity on `threeSliceLaw E` (for `2 ≤ L`):**
    `E.ψ0` cancels identically; `singleLinkCondLaw` depends ONLY on `β` and the 6 local staples. -/
theorem threeSliceLaw_singleLink_disintegration (hL : 2 ≤ L)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (e : (spatialTorus3D L).Edge)
    {H : Cfg3 → ℝ} (hH_m : Measurable H) (hH_int : Integrable H (threeSliceLaw E)) :
    ∫ p, H p ∂(threeSliceLaw E) =
      ∫ p, (∫ g : SU2Mat, H ((p.1.1, updateEdge p.1.2 e g), p.2)
        ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2)) ∂(threeSliceLaw E) := by
  have h := threeSliceLaw_singleLink_disintegration_set hL E e hH_m hH_int
    (s := Set.univ) MeasurableSet.univ
  simpa using h

end SingleLinkTiltAndDisintegration

-- ============================================================================
-- Section 2: Polar Normalization `W = R · h` & `ψ₀`-Free Haar-Tilt Kinetic Moment
-- ============================================================================

section PolarNormalizationAndTiltMoment

/-- Euclidean norm `R = ‖W‖₂` of a quaternion tilt vector `W : Fin 4 → ℝ`. -/
def tiltNorm (W : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (sqNorm4 W)

lemma tiltNorm_nonneg (W : Fin 4 → ℝ) : 0 ≤ tiltNorm W :=
  Real.sqrt_nonneg _

lemma tiltNorm_sq (W : Fin 4 → ℝ) : tiltNorm W ^ 2 = sqNorm4 W :=
  Real.sq_sqrt (by unfold sqNorm4; positivity)

/-- **Explicit `R = 0` Characterization:** `tiltNorm W = 0 ↔ ∀ i, W i = 0`. -/
lemma tiltNorm_eq_zero_iff (W : Fin 4 → ℝ) : tiltNorm W = 0 ↔ ∀ i : Fin 4, W i = 0 := by
  constructor
  · intro h i
    have hsq : sqNorm4 W = 0 := by
      rw [← tiltNorm_sq W, h]; norm_num
    unfold sqNorm4 at hsq
    have h0 : W 0 = 0 := by nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
    have h1 : W 1 = 0 := by nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
    have h2 : W 2 = 0 := by nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
    have h3 : W 3 = 0 := by nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
    fin_cases i <;> assumption
  · intro h
    unfold tiltNorm sqNorm4
    simp [h 0, h 1, h 2, h 3]

/-- **Explicit `R = 0` Degenerate-Tilt Law:** when `tiltNorm W = 0`, `quatDot W g = 0`
    identically and `singleLinkTiltMeasure β W` reduces identically to `su2Haar`. -/
theorem singleLinkTiltMeasure_of_tiltNorm_eq_zero (β : ℝ) {W : Fin 4 → ℝ}
    (hW : tiltNorm W = 0) :
    singleLinkTiltMeasure β W = su2Haar := by
  have hzero : ∀ i : Fin 4, W i = 0 := (tiltNorm_eq_zero_iff W).mp hW
  have hdot : ∀ g : SU2Mat, quatDot W (su2ToS3 g).1 = 0 := fun g => by
    unfold quatDot; simp [hzero 0, hzero 1, hzero 2, hzero 3]
  have hZ : singleLinkTiltZ β W = 1 := by
    unfold singleLinkTiltZ
    simp_rw [hdot, mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul]
  unfold singleLinkTiltMeasure
  have hdens : (fun g : SU2Mat =>
      ENNReal.ofReal (Real.exp (β * quatDot W (su2ToS3 g).1) / singleLinkTiltZ β W)) =
      (1 : SU2Mat → ℝ≥0∞) := by
    funext g
    rw [hdot g, hZ, mul_zero, Real.exp_zero, div_one, ENNReal.ofReal_one]
    rfl
  rw [hdens, withDensity_one]

/-- When `tiltNorm (singleLinkTiltVec e U_prev U_next U_mid) = 0`, `singleLinkCondLaw`
    reduces identically to `su2Haar`. -/
theorem singleLinkCondLaw_of_tiltNorm_eq_zero (β : ℝ)
    (e : (spatialTorus3D L).Edge) (U_prev U_next U_mid : Cfg)
    (hW : tiltNorm (singleLinkTiltVec e U_prev U_next U_mid) = 0) :
    singleLinkCondLaw β e U_prev U_next U_mid = su2Haar :=
  singleLinkTiltMeasure_of_tiltNorm_eq_zero β hW

/-- For EVERY tilt vector `W : Fin 4 → ℝ` (including `R = 0`), the kinetic defect expectation
    under `singleLinkTiltMeasure β W` is bounded by `2`. -/
lemma singleLinkTiltMeasure_kineticDefect_le_two (β : ℝ) (W : Fin 4 → ℝ) (u : SU2Mat) :
    ∫ g : SU2Mat, (1 - halfReTr (u⁻¹ * g)) ∂(singleLinkTiltMeasure β W) ≤ 2 := by
  have h1 : ∫ _g : SU2Mat, (2 : ℝ) ∂(singleLinkTiltMeasure β W) = 2 := by
    rw [integral_const, probReal_univ, one_smul]
  rw [← h1]
  exact integral_mono
    ((continuous_const.sub (continuous_halfReTr.comp (continuous_const_mul _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (integrable_const _) fun g => by linarith [(halfReTr_mem_Icc (u⁻¹ * g)).1]

lemma continuous_tiltNorm : Continuous tiltNorm := by
  unfold tiltNorm sqNorm4
  refine Real.continuous_sqrt.comp ?_
  exact ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add
    ((continuous_apply 2).pow 2)).add ((continuous_apply 3).pow 2)

/-- Normalized unit-quaternion direction `h = W / ‖W‖₂ ∈ SU(2)` when `0 < tiltNorm W`
    (and `1` when `tiltNorm W = 0`). -/
def tiltDir (W : Fin 4 → ℝ) : SU2Mat :=
  if h : 0 < tiltNorm W then
    s3ToSU2 ⟨fun i => W i / tiltNorm W, by
      have hsq : tiltNorm W ^ 2 = sqNorm4 W := tiltNorm_sq W
      have hne : tiltNorm W ≠ 0 := h.ne'
      unfold sqNorm4 at hsq ⊢
      field_simp [hne]
      linarith⟩
  else 1

lemma measurable_tiltDir : Measurable tiltDir := by
  classical
  have hopen : MeasurableSet {W : Fin 4 → ℝ | 0 < tiltNorm W} :=
    isOpen_lt continuous_const continuous_tiltNorm |>.measurableSet
  have hbranch : Measurable (fun W : Fin 4 → ℝ =>
      if h : 0 < tiltNorm W then
        s3ToSU2 ⟨fun i => W i / tiltNorm W, by
          have hsq : tiltNorm W ^ 2 = sqNorm4 W := tiltNorm_sq W
          have hne : tiltNorm W ≠ 0 := h.ne'
          unfold sqNorm4 at hsq ⊢
          field_simp [hne]
          linarith⟩
      else 1) := by
    -- Express via `su2ToS3Homeomorph.symm` on the unit-sphere projection
    let pS3 : (Fin 4 → ℝ) → S3 := fun W =>
      if h : 0 < tiltNorm W then
        ⟨fun i => W i / tiltNorm W, by
          have hsq : tiltNorm W ^ 2 = sqNorm4 W := tiltNorm_sq W
          have hne : tiltNorm W ≠ 0 := h.ne'
          unfold sqNorm4 at hsq ⊢
          field_simp [hne]
          linarith⟩
      else su2ToS3 1
    have hpS3_m : Measurable pS3 := by
      refine Measurable.subtype_mk ?_
      change Measurable (fun W : Fin 4 → ℝ => (pS3 W).1)
      have hval : (fun W : Fin 4 → ℝ => (pS3 W).1) =
          Set.piecewise {W : Fin 4 → ℝ | 0 < tiltNorm W}
            (fun W i => W i / tiltNorm W) (fun _ => (su2ToS3 1).1) := by
        funext W
        by_cases h : 0 < tiltNorm W <;> simp [pS3, Set.piecewise, h]
      rw [hval]
      refine Measurable.piecewise hopen ?_ measurable_const
      exact measurable_pi_lambda _ fun i => (measurable_pi_apply i).div continuous_tiltNorm.measurable
    have heq : (fun W : Fin 4 → ℝ =>
        if h : 0 < tiltNorm W then
          s3ToSU2 ⟨fun i => W i / tiltNorm W, by
            have hsq : tiltNorm W ^ 2 = sqNorm4 W := tiltNorm_sq W
            have hne : tiltNorm W ≠ 0 := h.ne'
            unfold sqNorm4 at hsq ⊢
            field_simp [hne]
            linarith⟩
        else 1) = fun W => su2ToS3Homeomorph.symm (pS3 W) := by
      funext W
      by_cases h : 0 < tiltNorm W
      · simp [pS3, h, su2ToS3Homeomorph]
      · simp only [pS3, h, ↓reduceDIte]
        exact (su2ToS3Homeomorph.left_inv 1).symm
    rw [heq]
    exact su2ToS3Homeomorph.symm.continuous.measurable.comp hpS3_m
  exact hbranch

lemma su2ToS3_tiltDir_apply {W : Fin 4 → ℝ} (hR : 0 < tiltNorm W) (i : Fin 4) :
    (su2ToS3 (tiltDir W)).1 i = W i / tiltNorm W := by
  unfold tiltDir
  rw [dif_pos hR]
  have hinv := su2ToS3Homeomorph.right_inv ⟨fun i => W i / tiltNorm W, by
    have hsq : tiltNorm W ^ 2 = sqNorm4 W := tiltNorm_sq W
    have hne : tiltNorm W ≠ 0 := hR.ne'
    unfold sqNorm4 at hsq ⊢
    field_simp [hne]
    linarith⟩
  have hval := congrFun (congrArg Subtype.val hinv) i
  exact hval

/-- **Exact Polar Normalization Identity:**
    for `0 < tiltNorm W` and every `g : SU2Mat`,
    `quatDot W (su2ToS3 g).1 = tiltNorm W * halfReTr ((tiltDir W)⁻¹ * g)`. -/
theorem quatDot_eq_tiltNorm_mul_halfReTr {W : Fin 4 → ℝ} (hR : 0 < tiltNorm W) (g : SU2Mat) :
    quatDot W (su2ToS3 g).1 = tiltNorm W * halfReTr ((tiltDir W)⁻¹ * g) := by
  rw [halfReTr_inv_mul_eq_quatDot]
  unfold quatDot
  rw [su2ToS3_tiltDir_apply hR 0, su2ToS3_tiltDir_apply hR 1,
      su2ToS3_tiltDir_apply hR 2, su2ToS3_tiltDir_apply hR 3]
  have hne : tiltNorm W ≠ 0 := hR.ne'
  field_simp [hne]

/-- The norm of the actual one-link Wilson staple sum is at most six. -/
theorem singleLinkTiltNorm_le_six {L : ℕ} [NeZero L]
    (e : (spatialTorus3D L).Edge) (U V X : SpatialConfig (spatialTorus3D L)) :
    tiltNorm (singleLinkTiltVec e U V X) ≤ 6 := by
  let W := singleLinkTiltVec e U V X
  by_cases h : 0 < tiltNorm W
  · let g := tiltDir W
    have hg : quatDot W (su2ToS3 g).1 = tiltNorm W := by
      rw [quatDot_eq_tiltNorm_mul_halfReTr h, inv_mul_cancel, halfReTr_one, mul_one]
    have hsum : ∑ p ∈ incidentPlaqs e, halfReTr (plaqStaple e p X * g⁻¹) ≤
        ((incidentPlaqs e).card : ℝ) := by
      calc
        _ ≤ ∑ _p ∈ incidentPlaqs e, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => (halfReTr_mem_Icc (plaqStaple e p X * g⁻¹)).2
        _ = _ := by simp
    have hcard : ((incidentPlaqs e).card : ℝ) ≤ 4 := by
      exact_mod_cast incidentPlaqs_card_le e
    change quatDot (singleLinkTiltVec e U V X) (su2ToS3 g).1 = _ at hg
    unfold singleLinkTiltVec at hg
    rw [quatDot_add_left, quatDot_add_left, quatDot_sum_left] at hg
    simp only [← halfReTr_mul_inv_eq_quatDot] at hg
    linarith [(halfReTr_mem_Icc (U e * g⁻¹)).2, (halfReTr_mem_Icc (V e * g⁻¹)).2]
  · exact (le_of_not_gt h).trans (by norm_num)

/-- Exact partition-function reduction: for `0 < tiltNorm W`,
    `singleLinkTiltZ β W = singleEdgeKineticDen (β * tiltNorm W)`. -/
theorem singleLinkTiltZ_eq_singleEdgeKineticDen (β : ℝ) {W : Fin 4 → ℝ} (hR : 0 < tiltNorm W) :
    singleLinkTiltZ β W = singleEdgeKineticDen (β * tiltNorm W) := by
  unfold singleLinkTiltZ
  have hrew : (fun g : SU2Mat => Real.exp (β * quatDot W (su2ToS3 g).1)) =
      fun g => Real.exp ((β * tiltNorm W) * halfReTr (tiltDir W * g⁻¹)) := by
    funext g
    rw [quatDot_eq_tiltNorm_mul_halfReTr hR g, ← mul_assoc,
      halfReTr_inv_mul_eq_quatDot, ← halfReTr_mul_inv_eq_quatDot]
  rw [hrew, integral_su2Haar_exp_tilt]

/-- Exact aligned Haar-tilt kinetic moment identity on `singleLinkTiltMeasure β W`:
    for `0 < tiltNorm W`,
    `∫ g, (1 - halfReTr ((tiltDir W)⁻¹ * g)) ∂(singleLinkTiltMeasure β W) = singleEdgeKineticMean (β * tiltNorm W)`. -/
theorem singleLinkTiltMeasure_aligned_defect_eq (β : ℝ) {W : Fin 4 → ℝ} (hR : 0 < tiltNorm W) :
    ∫ g : SU2Mat, (1 - halfReTr ((tiltDir W)⁻¹ * g)) ∂(singleLinkTiltMeasure β W) =
      singleEdgeKineticMean (β * tiltNorm W) := by
  rw [integral_singleLinkTiltMeasure, singleLinkTiltZ_eq_singleEdgeKineticDen β hR]
  unfold singleEdgeKineticMean
  congr 1
  have hrew : (fun g : SU2Mat =>
      Real.exp (β * quatDot W (su2ToS3 g).1) * (1 - halfReTr ((tiltDir W)⁻¹ * g))) =
      fun g => (1 - halfReTr (tiltDir W * g⁻¹)) *
        Real.exp ((β * tiltNorm W) * halfReTr (tiltDir W * g⁻¹)) := by
    funext g
    have htr : halfReTr ((tiltDir W)⁻¹ * g) = halfReTr (tiltDir W * g⁻¹) := by
      rw [halfReTr_inv_mul_eq_quatDot, ← halfReTr_mul_inv_eq_quatDot]
    rw [quatDot_eq_tiltNorm_mul_halfReTr hR g, htr, ← mul_assoc, mul_comm]
  rw [hrew, integral_su2Haar_edgeKinetic_tilt]

/-- **Exact `ψ₀`-Free Aligned Kinetic Moment Identity on `singleLinkCondLaw`:**
    for `0 < tiltNorm (singleLinkTiltVec e U_prev U_next U_mid)`,
    `∫ g, (1 - halfReTr ((tiltDir W)⁻¹ * g)) ∂(singleLinkCondLaw β e U_prev U_next U_mid) = singleEdgeKineticMean (β * tiltNorm W)`. -/
theorem singleLinkCondLaw_aligned_defect_eq (β : ℝ)
    (e : (spatialTorus3D L).Edge) (U_prev U_next U_mid : Cfg)
    (hR : 0 < tiltNorm (singleLinkTiltVec e U_prev U_next U_mid)) :
    ∫ g : SU2Mat,
        (1 - halfReTr ((tiltDir (singleLinkTiltVec e U_prev U_next U_mid))⁻¹ * g))
        ∂(singleLinkCondLaw β e U_prev U_next U_mid) =
      singleEdgeKineticMean (β * tiltNorm (singleLinkTiltVec e U_prev U_next U_mid)) :=
  singleLinkTiltMeasure_aligned_defect_eq β hR

/-- **`ψ₀`-Free `O(1 / (β * R))` Aligned Kinetic Moment Bound on `singleLinkCondLaw`:**
    for `β > 0` and `0 < R_min ≤ tiltNorm W`,
    `∫ g, (1 - halfReTr ((tiltDir W)⁻¹ * g)) ∂(singleLinkCondLaw ...) ≤ 51 / (β * tiltNorm W) ≤ 51 / (β * R_min)`.
    Zero `exp(10 |β|)` eigenfunction oscillation loss. -/
theorem singleLinkCondLaw_aligned_defect_le {β : ℝ} (hβ : 0 < β)
    (e : (spatialTorus3D L).Edge) (U_prev U_next U_mid : Cfg)
    {R_min : ℝ} (hR_pos : 0 < R_min)
    (hR_le : R_min ≤ tiltNorm (singleLinkTiltVec e U_prev U_next U_mid)) :
    ∫ g : SU2Mat,
        (1 - halfReTr ((tiltDir (singleLinkTiltVec e U_prev U_next U_mid))⁻¹ * g))
        ∂(singleLinkCondLaw β e U_prev U_next U_mid) ≤
      51 / (β * tiltNorm (singleLinkTiltVec e U_prev U_next U_mid)) ∧
    ∫ g : SU2Mat,
        (1 - halfReTr ((tiltDir (singleLinkTiltVec e U_prev U_next U_mid))⁻¹ * g))
        ∂(singleLinkCondLaw β e U_prev U_next U_mid) ≤
      51 / (β * R_min) := by
  have hR : 0 < tiltNorm (singleLinkTiltVec e U_prev U_next U_mid) := lt_of_lt_of_le hR_pos hR_le
  rw [singleLinkCondLaw_aligned_defect_eq β e U_prev U_next U_mid hR]
  have h1 : singleEdgeKineticMean (β * tiltNorm (singleLinkTiltVec e U_prev U_next U_mid)) ≤
      51 / (β * tiltNorm (singleLinkTiltVec e U_prev U_next U_mid)) :=
    singleEdgeKineticMean_le (mul_pos hβ hR)
  refine ⟨h1, h1.trans ?_⟩
  exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 51) (mul_pos hβ hR_pos)
    (mul_le_mul_of_nonneg_left hR_le hβ.le)

end PolarNormalizationAndTiltMoment

-- ============================================================================
-- Section 3: Angular-Misalignment + Haar-Tilt Kinetic Moment Bound
-- ============================================================================

section AngularMisalignmentBound

/-- **Pointwise `SU(2)` Angular-Misalignment Triangle-Squared Inequality:**
    for all `u, h, g : SU2Mat`,
    `1 - halfReTr (u⁻¹ * g) ≤ 2 * (1 - halfReTr (u⁻¹ * h)) + 2 * (1 - halfReTr (h⁻¹ * g))`. -/
theorem one_sub_halfReTr_inv_mul_le_two_add (u h g : SU2Mat) :
    1 - halfReTr (u⁻¹ * g) ≤
      2 * (1 - halfReTr (u⁻¹ * h)) + 2 * (1 - halfReTr (h⁻¹ * g)) := by
  have htri : su2Chord u g ≤ su2Chord u h + su2Chord h g := su2Chord_triangle u h g
  have hsq : su2Chord u g ^ 2 ≤ (su2Chord u h + su2Chord h g) ^ 2 :=
    pow_le_pow_left₀ (su2Chord_nonneg u g) htri 2
  have h2 : (su2Chord u h + su2Chord h g) ^ 2 ≤ 2 * su2Chord u h ^ 2 + 2 * su2Chord h g ^ 2 := by
    nlinarith [sq_nonneg (su2Chord u h - su2Chord h g)]
  rw [su2Chord_sq, su2ChordSq_eq_two_mul_one_sub_halfReTr_inv_mul] at hsq
  rw [su2Chord_sq, su2Chord_sq,
      su2ChordSq_eq_two_mul_one_sub_halfReTr_inv_mul,
      su2ChordSq_eq_two_mul_one_sub_halfReTr_inv_mul] at h2
  linarith

/-- **Conditional Kinetic Defect Bound under `singleLinkCondLaw`:**
    for `β > 0` and `0 < tiltNorm W`,
    `∫ g, (1 - halfReTr ((U_prev e)⁻¹ * g)) ∂(singleLinkCondLaw β e U_prev U_next U_mid)`
    is bounded by `2 * (1 - halfReTr ((U_prev e)⁻¹ * tiltDir W)) + 2 * singleEdgeKineticMean (β * tiltNorm W)`
    and hence by `2 * (1 - halfReTr ((U_prev e)⁻¹ * tiltDir W)) + 102 / (β * tiltNorm W)`. -/
theorem singleLinkCondLaw_kineticDefect_le {β : ℝ} (hβ : 0 < β)
    (e : (spatialTorus3D L).Edge) (U_prev U_next U_mid : Cfg)
    (hR : 0 < tiltNorm (singleLinkTiltVec e U_prev U_next U_mid)) :
    ∫ g : SU2Mat, (1 - halfReTr ((U_prev e)⁻¹ * g))
        ∂(singleLinkCondLaw β e U_prev U_next U_mid) ≤
      2 * (1 - halfReTr ((U_prev e)⁻¹ * tiltDir (singleLinkTiltVec e U_prev U_next U_mid))) +
        2 * singleEdgeKineticMean (β * tiltNorm (singleLinkTiltVec e U_prev U_next U_mid)) ∧
    ∫ g : SU2Mat, (1 - halfReTr ((U_prev e)⁻¹ * g))
        ∂(singleLinkCondLaw β e U_prev U_next U_mid) ≤
      2 * (1 - halfReTr ((U_prev e)⁻¹ * tiltDir (singleLinkTiltVec e U_prev U_next U_mid))) +
        102 / (β * tiltNorm (singleLinkTiltVec e U_prev U_next U_mid)) := by
  set W := singleLinkTiltVec e U_prev U_next U_mid
  set h := tiltDir W
  set μ := singleLinkCondLaw β e U_prev U_next U_mid
  have hc_L : Continuous (fun g : SU2Mat => 1 - halfReTr ((U_prev e)⁻¹ * g)) :=
    continuous_const.sub (continuous_halfReTr.comp (continuous_const_mul _))
  have hc_R : Continuous (fun g : SU2Mat =>
      2 * (1 - halfReTr ((U_prev e)⁻¹ * h)) + 2 * (1 - halfReTr (h⁻¹ * g))) :=
    continuous_const.add (continuous_const.mul
      (continuous_const.sub (continuous_halfReTr.comp (continuous_const_mul _))))
  have hi_L : Integrable (fun g : SU2Mat => 1 - halfReTr ((U_prev e)⁻¹ * g)) μ :=
    hc_L.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_h : Integrable (fun g : SU2Mat => 1 - halfReTr (h⁻¹ * g)) μ :=
    (continuous_const.sub (continuous_halfReTr.comp (continuous_const_mul _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono : ∫ g, (1 - halfReTr ((U_prev e)⁻¹ * g)) ∂μ ≤
      ∫ g, (2 * (1 - halfReTr ((U_prev e)⁻¹ * h)) + 2 * (1 - halfReTr (h⁻¹ * g))) ∂μ :=
    integral_mono hi_L ((integrable_const _).add (hi_h.const_mul 2))
      fun g => one_sub_halfReTr_inv_mul_le_two_add (U_prev e) h g
  rw [integral_add (integrable_const _) (hi_h.const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      singleLinkCondLaw_aligned_defect_eq β e U_prev U_next U_mid hR] at hmono
  refine ⟨hmono, ?_⟩
  have h51 := singleEdgeKineticMean_le (mul_pos hβ hR)
  have h102 : 2 * (51 / (β * tiltNorm W)) = 102 / (β * tiltNorm W) := by ring
  linarith

/-- Explicit aligned region for edge `e`: tilt norm at least `R_min` and angular misalignment
    between `U_prev e` and `tiltDir W` at most `δ_align`. -/
def alignedRegion (e : (spatialTorus3D L).Edge) (R_min δ_align : ℝ) : Set Cfg3 :=
  { p | R_min ≤ tiltNorm (singleLinkTiltVec e p.1.1 p.2 p.1.2) ∧
    1 - halfReTr ((p.1.1 e)⁻¹ * tiltDir (singleLinkTiltVec e p.1.1 p.2 p.1.2)) ≤ δ_align }

/-- Whenever `0 < R_min`, every degenerate-tilt configuration (`tiltNorm W = 0`, where
    `singleLinkCondLaw` reduces to `su2Haar`) lies inside the unaligned complement `alignedRegionᶜ`. -/
lemma notMem_alignedRegion_of_tiltNorm_eq_zero
    (e : (spatialTorus3D L).Edge) {R_min δ_align : ℝ} (hR_pos : 0 < R_min)
    {p : Cfg3} (hW : tiltNorm (singleLinkTiltVec e p.1.1 p.2 p.1.2) = 0) :
    p ∈ (alignedRegion e R_min δ_align)ᶜ := by
  intro hp
  have hle : R_min ≤ 0 := by simpa [hW] using hp.1
  linarith

/-- For `2 ≤ L`, membership in `alignedRegion e R_min δ_align` does NOT depend on `p.1.2 e`. -/
lemma alignedRegion_updateEdge (hL : 2 ≤ L)
    (e : (spatialTorus3D L).Edge) (R_min δ_align : ℝ) (p : Cfg3) (g : SU2Mat) :
    ((p.1.1, updateEdge p.1.2 e g), p.2) ∈ alignedRegion e R_min δ_align ↔
      p ∈ alignedRegion e R_min δ_align := by
  simp only [alignedRegion, Set.mem_setOf_eq]
  rw [singleLinkTiltVec_updateEdge hL e p.1.1 p.2 p.1.2 g]

/-- For `2 ≤ L`, `alignedRegion e R_min δ_align` is measurable w.r.t. the exterior σ-algebra
    `sliceExtSigma (spatialTorus3D L) {e}`. -/
theorem measurableSet_alignedRegion_sliceExtSigma (hL : 2 ≤ L)
    (e : (spatialTorus3D L).Edge) (R_min δ_align : ℝ) :
    MeasurableSet[sliceExtSigma (spatialTorus3D L) {e}] (alignedRegion e R_min δ_align) := by
  let extTilt : ThreeSliceExtParam (spatialTorus3D L) {e} → (Fin 4 → ℝ) := fun θ =>
    singleLinkTiltVec e θ.1 θ.2.1 (patchActiveExt (spatialTorus3D L) {e} (fun _ => 1) θ.2.2)
  have hextTilt_m : Measurable extTilt := by
    have hpatch_m : Measurable (fun θ : ThreeSliceExtParam (spatialTorus3D L) {e} =>
        ((θ.1, patchActiveExt (spatialTorus3D L) {e} (fun _ => 1) θ.2.2), θ.2.1)) :=
      (threeSliceSplitEquiv (spatialTorus3D L) {e}).symm.measurable.comp
        (measurable_const.prodMk measurable_id)
    exact (continuous_singleLinkTiltVec e).measurable.comp hpatch_m
  let B : Set (ThreeSliceExtParam (spatialTorus3D L) {e}) :=
    { θ | R_min ≤ tiltNorm (extTilt θ) ∧
      1 - halfReTr ((θ.1 e)⁻¹ * tiltDir (extTilt θ)) ≤ δ_align }
  have hB_m : MeasurableSet B := by
    have hm1 : Measurable (fun θ : ThreeSliceExtParam (spatialTorus3D L) {e} =>
        tiltNorm (extTilt θ)) :=
      continuous_tiltNorm.measurable.comp hextTilt_m
    have hm2 : Measurable (fun θ : ThreeSliceExtParam (spatialTorus3D L) {e} =>
        1 - halfReTr ((θ.1 e)⁻¹ * tiltDir (extTilt θ))) := by
      have hfst : Measurable (fun θ : ThreeSliceExtParam (spatialTorus3D L) {e} => (θ.1 e)⁻¹) :=
        continuous_inv.measurable.comp ((measurable_pi_apply e).comp measurable_fst)
      exact measurable_const.sub (measurable_halfReTr.comp (hfst.mul (measurable_tiltDir.comp hextTilt_m)))
    exact (measurableSet_le measurable_const hm1).inter (measurableSet_le hm2 measurable_const)
  refine ⟨B, hB_m, ?_⟩
  ext p
  simp only [Set.mem_preimage, B, alignedRegion, Set.mem_setOf_eq, extTilt]
  have hpatch : patchActiveExt (spatialTorus3D L) {e} (fun _ => 1)
      (sliceExtProj (spatialTorus3D L) {e} p).2.2 = updateEdge p.1.2 e 1 := by
    funext e'
    rw [patchActiveExt_apply]
    by_cases h : e' ∈ ({e} : Finset (spatialTorus3D L).Edge)
    · have heq : e' = e := Finset.mem_singleton.mp h
      subst heq; simp [updateEdge]
    · have hne : e' ≠ e := by simpa using h
      simp [sliceExtProj, Y0, updateEdge, h, hne]
  have h1 : (sliceExtProj (spatialTorus3D L) {e} p).1 = p.1.1 := rfl
  have h2 : (sliceExtProj (spatialTorus3D L) {e} p).2.1 = p.2 := rfl
  rw [hpatch, h1, h2, singleLinkTiltVec_updateEdge hL e p.1.1 p.2 p.1.2 1]

lemma measurableSet_alignedRegion (hL : 2 ≤ L)
    (e : (spatialTorus3D L).Edge) (R_min δ_align : ℝ) :
    MeasurableSet (alignedRegion e R_min δ_align) :=
  sliceExtSigma_le (spatialTorus3D L) {e} _ (measurableSet_alignedRegion_sliceExtSigma hL e R_min δ_align)

/-- **Uniform Kinetic Defect Bound on `alignedRegion e R_min δ_align`:**
    for `β > 0`, `0 < R_min`, and `p ∈ alignedRegion e R_min δ_align`,
    `∫ g, (1 - halfReTr ((p.1.1 e)⁻¹ * g)) ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2) ≤ 2 * δ_align + 102 / (β * R_min)`. -/
theorem singleLinkCondLaw_kineticDefect_le_on_aligned {β : ℝ} (hβ : 0 < β)
    (e : (spatialTorus3D L).Edge) {R_min δ_align : ℝ} (hR_pos : 0 < R_min)
    {p : Cfg3} (hp : p ∈ alignedRegion e R_min δ_align) :
    ∫ g : SU2Mat, (1 - halfReTr ((p.1.1 e)⁻¹ * g))
        ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2) ≤
      2 * δ_align + 102 / (β * R_min) := by
  have hR : 0 < tiltNorm (singleLinkTiltVec e p.1.1 p.2 p.1.2) := lt_of_lt_of_le hR_pos hp.1
  have h1 := (singleLinkCondLaw_kineticDefect_le hβ e p.1.1 p.2 p.1.2 hR).2
  have hdiv : 102 / (β * tiltNorm (singleLinkTiltVec e p.1.1 p.2 p.1.2)) ≤ 102 / (β * R_min) :=
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 102) (mul_pos hβ hR_pos)
      (mul_le_mul_of_nonneg_left hp.1 hβ.le)
  have hδ : 2 * (1 - halfReTr ((p.1.1 e)⁻¹ * tiltDir (singleLinkTiltVec e p.1.1 p.2 p.1.2))) ≤
      2 * δ_align := by linarith [hp.2]
  linarith

end AngularMisalignmentBound

-- ============================================================================
-- Section 4: Integrable Endpoint Weights & Aligned / Complement Decomposition
--            on `threeSliceLaw E` + Plug-In to Weighted Small-Jump Moments
-- ============================================================================

section EndpointWeightsAndSmallJumpPlugin

/-- **General Single-Link-Independent Weight Decomposition on `threeSliceLaw E`:**
    Any bounded measurable nonnegative weight `w : Cfg3 → ℝ` that does NOT depend on `p.1.2 e`
    can be pulled outside `singleLinkCondLaw`, yielding an exact aligned / complement bound
    with zero `exp(10 |β|)` eigenfunction oscillation loss. -/
theorem integral_threeSliceLaw_weight_mul_edgeKineticDefect_le (hL : 2 ≤ L)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (hβ : 0 < β)
    (e : (spatialTorus3D L).Edge)
    {w : Cfg3 → ℝ} (hw_m : Measurable w) (hw_nn : ∀ p, 0 ≤ w p)
    {Mw : ℝ} (hw_bd : ∀ p, w p ≤ Mw)
    (hw_indep : ∀ p g, w ((p.1.1, updateEdge p.1.2 e g), p.2) = w p)
    {R_min δ_align : ℝ} (hR_pos : 0 < R_min) :
    ∫ p, w p * edgeKineticDefect p.1.1 p.1.2 e ∂(threeSliceLaw E) ≤
      (2 * δ_align + 102 / (β * R_min)) *
        ∫ p in alignedRegion e R_min δ_align, w p ∂(threeSliceLaw E) +
      2 * ∫ p in (alignedRegion e R_min δ_align)ᶜ, w p ∂(threeSliceLaw E) := by
  set A := alignedRegion e R_min δ_align
  have hA_ext : MeasurableSet[sliceExtSigma (spatialTorus3D L) {e}] A :=
    measurableSet_alignedRegion_sliceExtSigma hL e R_min δ_align
  have hA_m : MeasurableSet A := measurableSet_alignedRegion hL e R_min δ_align
  have hMw0 : 0 ≤ Mw := (hw_nn (((fun _ => 1), (fun _ => 1)), (fun _ => 1))).trans (hw_bd _)
  have hH_m : Measurable (fun p : Cfg3 => w p * edgeKineticDefect p.1.1 p.1.2 e) :=
    hw_m.mul ((measurable_edgeKineticDefect e).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)))
  have hH_int : Integrable (fun p : Cfg3 => w p * edgeKineticDefect p.1.1 p.1.2 e)
      (threeSliceLaw E) :=
    Integrable.of_bound hH_m.aestronglyMeasurable (Mw * 2) (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nn p) (edgeKineticDefect_nonneg _ _ _))]
      exact mul_le_mul (hw_bd p) (edgeKineticDefect_le_two _ _ _) (edgeKineticDefect_nonneg _ _ _) hMw0)
  have hw_int : Integrable w (threeSliceLaw E) :=
    Integrable.of_bound hw_m.aestronglyMeasurable Mw (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn p)]; exact hw_bd p)
  rw [← integral_add_compl hA_m hH_int]
  refine add_le_add ?_ ?_
  · -- Aligned region: apply `threeSliceLaw_singleLink_disintegration_set`
    rw [threeSliceLaw_singleLink_disintegration_set hL E e hH_m hH_int hA_ext]
    have hcond_eq : ∀ p : Cfg3,
        ∫ g : SU2Mat, w ((p.1.1, updateEdge p.1.2 e g), p.2) *
            edgeKineticDefect p.1.1 (updateEdge p.1.2 e g) e
            ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2) =
          w p * ∫ g : SU2Mat, (1 - halfReTr ((p.1.1 e)⁻¹ * g))
            ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2) := by
      intro p
      have hrew : (fun g : SU2Mat =>
          w ((p.1.1, updateEdge p.1.2 e g), p.2) *
            edgeKineticDefect p.1.1 (updateEdge p.1.2 e g) e) =
          fun g => w p * (1 - halfReTr ((p.1.1 e)⁻¹ * g)) := by
        funext g
        rw [hw_indep p g, edgeKineticDefect_eq_inv_mul]
        simp [updateEdge]
      rw [hrew, integral_const_mul]
    simp_rw [hcond_eq]
    rw [← integral_const_mul]
    have hcond_int : Integrable (fun p : Cfg3 =>
        w p * ∫ g : SU2Mat, (1 - halfReTr ((p.1.1 e)⁻¹ * g))
          ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2))
        ((threeSliceLaw E).restrict A) := by
      -- Measurability from `measurable_integral_pinnedThreeSliceMeasure`
      have hm_cond : Measurable (fun p : Cfg3 =>
          w p * ∫ g : SU2Mat, (1 - halfReTr ((p.1.1 e)⁻¹ * g))
            ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2)) := by
        have heq : (fun p : Cfg3 =>
            w p * ∫ g : SU2Mat, (1 - halfReTr ((p.1.1 e)⁻¹ * g))
              ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2)) =
            fun p => ∫ q, w q * edgeKineticDefect q.1.1 q.1.2 e
              ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β {e}
                (sliceExtProj (spatialTorus3D L) {e} p)) := by
          funext p
          rw [integral_pinnedThreeSliceMeasure_singleton_eq hL β e p hH_m, hcond_eq p]
        rw [heq]
        exact (measurable_integral_pinnedThreeSliceMeasure (spatialTorus3D L) β {e} hH_m).comp
          (measurable_sliceExtProj (spatialTorus3D L) {e})
      refine Integrable.of_bound hm_cond.aestronglyMeasurable (Mw * 2) (Eventually.of_forall fun p => ?_)
      have hnn_in : 0 ≤ ∫ g : SU2Mat, (1 - halfReTr ((p.1.1 e)⁻¹ * g))
          ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2) :=
        integral_nonneg fun g => sub_nonneg.mpr (halfReTr_mem_Icc ((p.1.1 e)⁻¹ * g)).2
      have hle_in : ∫ g : SU2Mat, (1 - halfReTr ((p.1.1 e)⁻¹ * g))
          ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2) ≤ 2 :=
        singleLinkTiltMeasure_kineticDefect_le_two β _ _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nn p) hnn_in)]
      exact mul_le_mul (hw_bd p) hle_in hnn_in hMw0
    refine setIntegral_mono_on hcond_int (hw_int.integrableOn.const_mul _) hA_m fun p hp => ?_
    have hpt := singleLinkCondLaw_kineticDefect_le_on_aligned hβ e hR_pos hp
    have hmul := mul_le_mul_of_nonneg_left hpt (hw_nn p)
    linarith
  · -- Complement region: use `edgeKineticDefect ≤ 2`
    rw [← integral_const_mul]
    refine setIntegral_mono_on hH_int.integrableOn (hw_int.integrableOn.const_mul 2) hA_m.compl
      fun p _ => ?_
    have hle := edgeKineticDefect_le_two p.1.1 p.1.2 e
    have hmul := mul_le_mul_of_nonneg_left hle (hw_nn p)
    linarith

/-- **Theorem A (1-Step Endpoint Weight `f(U₋)²`):**
    `w(p) = (f p.1.1)²` is independent of `p.1.2 e`, yielding the exact aligned / complement
    bound on `threeSliceLaw E`. -/
theorem integral_threeSliceLaw_fst_sq_mul_edgeKineticDefect_le (hL : 2 ≤ L)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (hβ : 0 < β)
    (e : (spatialTorus3D L).Edge) (f : BoundedMeasurableObs Cfg)
    {R_min δ_align : ℝ} (hR_pos : 0 < R_min) :
    ∫ p, (f p.1.1) ^ 2 * edgeKineticDefect p.1.1 p.1.2 e ∂(threeSliceLaw E) ≤
      (2 * δ_align + 102 / (β * R_min)) *
        ∫ p in alignedRegion e R_min δ_align, (f p.1.1) ^ 2 ∂(threeSliceLaw E) +
      2 * ∫ p in (alignedRegion e R_min δ_align)ᶜ, (f p.1.1) ^ 2 ∂(threeSliceLaw E) := by
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  exact integral_threeSliceLaw_weight_mul_edgeKineticDefect_le hL E hβ e
    (w := fun p => (f p.1.1) ^ 2)
    ((f.measurable'.comp (measurable_fst.comp measurable_fst)).pow_const 2)
    (fun p => sq_nonneg _)
    (Mw := Mf ^ 2)
    (fun p => by have h := hMf p.1.1; nlinarith [sq_abs (f p.1.1), abs_nonneg (f p.1.1)])
    (fun _ _ => rfl)
    hR_pos

/-- **Theorem B (2-Step Endpoint Weight `f(U₊)²`):**
    `w(p) = (f p.2)²` is also independent of `p.1.2 e`, yielding the exact aligned / complement
    bound on `threeSliceLaw E`. -/
theorem integral_threeSliceLaw_snd_sq_mul_edgeKineticDefect_le (hL : 2 ≤ L)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (hβ : 0 < β)
    (e : (spatialTorus3D L).Edge) (f : BoundedMeasurableObs Cfg)
    {R_min δ_align : ℝ} (hR_pos : 0 < R_min) :
    ∫ p, (f p.2) ^ 2 * edgeKineticDefect p.1.1 p.1.2 e ∂(threeSliceLaw E) ≤
      (2 * δ_align + 102 / (β * R_min)) *
        ∫ p in alignedRegion e R_min δ_align, (f p.2) ^ 2 ∂(threeSliceLaw E) +
      2 * ∫ p in (alignedRegion e R_min δ_align)ᶜ, (f p.2) ^ 2 ∂(threeSliceLaw E) := by
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  exact integral_threeSliceLaw_weight_mul_edgeKineticDefect_le hL E hβ e
    (w := fun p => (f p.2) ^ 2)
    ((f.measurable'.comp measurable_snd).pow_const 2)
    (fun p => sq_nonneg _)
    (Mw := Mf ^ 2)
    (fun p => by have h := hMf p.2; nlinarith [sq_abs (f p.2), abs_nonneg (f p.2)])
    (fun _ _ => rfl)
    hR_pos

/-- Exact `twoSliceLaw E` ↔ `threeSliceLaw E` marginal identity for the 1-step kinetic weight. -/
theorem integral_twoSliceLaw_fst_sq_mul_edgeKineticDefect_eq_threeSliceLaw
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (e : (spatialTorus3D L).Edge) (f : BoundedMeasurableObs Cfg) :
    ∫ q, (f q.1) ^ 2 * edgeKineticDefect q.1 q.2 e ∂(twoSliceLaw E) =
      ∫ p, (f p.1.1) ^ 2 * edgeKineticDefect p.1.1 p.1.2 e ∂(threeSliceLaw E) := by
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  have hi : Integrable (fun p : Cfg3 => (f p.1.1) ^ 2 * edgeKineticDefect p.1.1 p.1.2 e)
      (threeSliceLaw E) := by
    refine Integrable.of_bound
      (((f.measurable'.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
        ((measurable_edgeKineticDefect e).comp
          ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)))).aestronglyMeasurable
      (Mf ^ 2 * 2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (edgeKineticDefect_nonneg _ _ _))]
    have hf2 : (f p.1.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf p.1.1; nlinarith [sq_abs (f p.1.1), abs_nonneg (f p.1.1)]
    exact mul_le_mul hf2 (edgeKineticDefect_le_two _ _ _) (edgeKineticDefect_nonneg _ _ _) (sq_nonneg _)
  symm
  unfold threeSliceLaw
  rw [Measure.integral_compProd hi]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [doobKernelSnd_apply, integral_const, probReal_univ, one_smul]

/-- **Exact Time-Reversal Identity for the 2-Step Kinetic Weight:**
    `∫ p, (f p.1.1)² * edgeKineticDefect p.1.2 p.2 e ∂(threeSliceLaw E) = ∫ p, (f p.2)² * edgeKineticDefect p.1.1 p.1.2 e ∂(threeSliceLaw E)`. -/
theorem integral_threeSliceLaw_rev_twoStep_edgeKineticDefect_eq
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (e : (spatialTorus3D L).Edge) (f : BoundedMeasurableObs Cfg) :
    ∫ p, (f p.1.1) ^ 2 * edgeKineticDefect p.1.2 p.2 e ∂(threeSliceLaw E) =
      ∫ p, (f p.2) ^ 2 * edgeKineticDefect p.1.1 p.1.2 e ∂(threeSliceLaw E) := by
  let H : BoundedMeasurableObs Cfg3 :=
    { toFun := fun p => (f p.1.1) ^ 2 * edgeKineticDefect p.1.2 p.2 e
      measurable' :=
        ((f.measurable'.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
          ((measurable_edgeKineticDefect e).comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      bounded' := by
        rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
        refine ⟨Mf ^ 2 * 2, fun p => ?_⟩
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (edgeKineticDefect_nonneg _ _ _))]
        have hf2 : (f p.1.1) ^ 2 ≤ Mf ^ 2 := by
          have h := hMf p.1.1; nlinarith [sq_abs (f p.1.1), abs_nonneg (f p.1.1)]
        exact mul_le_mul hf2 (edgeKineticDefect_le_two _ _ _) (edgeKineticDefect_nonneg _ _ _) (sq_nonneg _) }
  have hrev := integral_revTriple E H
  change ∫ p, H p ∂(threeSliceLaw E) = _
  rw [← hrev]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change (f p.2) ^ 2 * edgeKineticDefect p.1.2 p.1.1 e =
    (f p.2) ^ 2 * edgeKineticDefect p.1.1 p.1.2 e
  rw [edgeKineticDefect_comm]

/-- **Theorem B' (2-Step Kinetic Weight Bound via Time-Reversal + Single-Link Conditioning):**
    `∫ p, (f p.1.1)² * edgeKineticDefect p.1.2 p.2 e ∂(threeSliceLaw E)` satisfies the exact
    `ψ₀`-free aligned / complement bound with weight `(f p.2)²`. -/
theorem integral_threeSliceLaw_twoStep_edgeKineticDefect_le (hL : 2 ≤ L)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (hβ : 0 < β)
    (e : (spatialTorus3D L).Edge) (f : BoundedMeasurableObs Cfg)
    {R_min δ_align : ℝ} (hR_pos : 0 < R_min) :
    ∫ p, (f p.1.1) ^ 2 * edgeKineticDefect p.1.2 p.2 e ∂(threeSliceLaw E) ≤
      (2 * δ_align + 102 / (β * R_min)) *
        ∫ p in alignedRegion e R_min δ_align, (f p.2) ^ 2 ∂(threeSliceLaw E) +
      2 * ∫ p in (alignedRegion e R_min δ_align)ᶜ, (f p.2) ^ 2 ∂(threeSliceLaw E) := by
  rw [integral_threeSliceLaw_rev_twoStep_edgeKineticDefect_eq E e f]
  exact integral_threeSliceLaw_snd_sq_mul_edgeKineticDefect_le hL E hβ e f hR_pos

private lemma oneStepTransitionEdgeKinetic_le_full
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ)
    (f : BoundedMeasurableObs Cfg) (e : (spatialTorus3D L).Edge) :
    oneStepTransitionEdgeKinetic E P_ext ε₁ ε₂ f e ≤
      ∫ q, (f q.1) ^ 2 * edgeKineticDefect q.1 q.2 e ∂(twoSliceLaw E) := by
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  unfold oneStepTransitionEdgeKinetic
  have hi1 : Integrable (fun q : Cfg × Cfg =>
      (f q.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
        (fun p => edgeKineticDefect p.1 p.2 e) q) (twoSliceLaw E) := by
    have hm : Measurable (fun q : Cfg × Cfg =>
        (f q.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
          (fun p => edgeKineticDefect p.1 p.2 e) q) :=
      ((f.measurable'.comp measurable_fst).pow_const 2).mul
        ((measurable_edgeKineticDefect e).indicator (measurableSet_collarTransitionPair P_ext ε₁ ε₂))
    refine Integrable.of_bound hm.aestronglyMeasurable (Mf ^ 2 * 2) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun p _ => edgeKineticDefect_nonneg p.1 p.2 e) _))]
    have hf2 : (f q.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf q.1; nlinarith [sq_abs (f q.1), abs_nonneg (f q.1)]
    have hd : (collarTransitionPair P_ext ε₁ ε₂).indicator (fun p => edgeKineticDefect p.1 p.2 e) q ≤ 2 := by
      by_cases hq : q ∈ collarTransitionPair P_ext ε₁ ε₂
      · rw [Set.indicator_of_mem hq]; exact edgeKineticDefect_le_two q.1 q.2 e
      · rw [Set.indicator_of_notMem hq]; norm_num
    exact mul_le_mul hf2 hd (Set.indicator_nonneg (fun p _ => edgeKineticDefect_nonneg p.1 p.2 e) _) (sq_nonneg _)
  have hi2 : Integrable (fun q : Cfg × Cfg => (f q.1) ^ 2 * edgeKineticDefect q.1 q.2 e)
      (twoSliceLaw E) := by
    refine Integrable.of_bound
      (((f.measurable'.comp measurable_fst).pow_const 2).mul (measurable_edgeKineticDefect e)).aestronglyMeasurable
      (Mf ^ 2 * 2) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (edgeKineticDefect_nonneg _ _ _))]
    have hf2 : (f q.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf q.1; nlinarith [sq_abs (f q.1), abs_nonneg (f q.1)]
    exact mul_le_mul hf2 (edgeKineticDefect_le_two _ _ _) (edgeKineticDefect_nonneg _ _ _) (sq_nonneg _)
  refine integral_mono hi1 hi2 fun q => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  by_cases hq : q ∈ collarTransitionPair P_ext ε₁ ε₂
  · rw [Set.indicator_of_mem hq]
  · rw [Set.indicator_of_notMem hq]; exact edgeKineticDefect_nonneg _ _ _

private lemma twoStepTransitionEdgeKinetic_le_full
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ)
    (f : BoundedMeasurableObs Cfg) (e : (spatialTorus3D L).Edge) :
    twoStepTransitionEdgeKinetic E P_ext ε₁ ε₂ f e ≤
      ∫ p, (f p.1.1) ^ 2 * edgeKineticDefect p.1.2 p.2 e ∂(threeSliceLaw E) := by
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  unfold twoStepTransitionEdgeKinetic
  have hproj : Measurable (fun p : Cfg3 => (p.1.2, p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hi1 : Integrable (fun p : Cfg3 =>
      (f p.1.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
        (fun q => edgeKineticDefect q.1 q.2 e) (p.1.2, p.2)) (threeSliceLaw E) := by
    have hm : Measurable (fun p : Cfg3 =>
        (f p.1.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
          (fun q => edgeKineticDefect q.1 q.2 e) (p.1.2, p.2)) :=
      ((f.measurable'.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
        (((measurable_edgeKineticDefect e).indicator
          (measurableSet_collarTransitionPair P_ext ε₁ ε₂)).comp hproj)
    refine Integrable.of_bound hm.aestronglyMeasurable (Mf ^ 2 * 2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun q _ => edgeKineticDefect_nonneg q.1 q.2 e) _))]
    have hf2 : (f p.1.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf p.1.1; nlinarith [sq_abs (f p.1.1), abs_nonneg (f p.1.1)]
    have hd : (collarTransitionPair P_ext ε₁ ε₂).indicator (fun q => edgeKineticDefect q.1 q.2 e)
        (p.1.2, p.2) ≤ 2 := by
      by_cases hq : (p.1.2, p.2) ∈ collarTransitionPair P_ext ε₁ ε₂
      · rw [Set.indicator_of_mem hq]; exact edgeKineticDefect_le_two p.1.2 p.2 e
      · rw [Set.indicator_of_notMem hq]; norm_num
    exact mul_le_mul hf2 hd (Set.indicator_nonneg (fun q _ => edgeKineticDefect_nonneg q.1 q.2 e) _) (sq_nonneg _)
  have hi2 : Integrable (fun p : Cfg3 => (f p.1.1) ^ 2 * edgeKineticDefect p.1.2 p.2 e)
      (threeSliceLaw E) := by
    refine Integrable.of_bound
      (((f.measurable'.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
        ((measurable_edgeKineticDefect e).comp hproj)).aestronglyMeasurable
      (Mf ^ 2 * 2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (edgeKineticDefect_nonneg _ _ _))]
    have hf2 : (f p.1.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf p.1.1; nlinarith [sq_abs (f p.1.1), abs_nonneg (f p.1.1)]
    exact mul_le_mul hf2 (edgeKineticDefect_le_two _ _ _) (edgeKineticDefect_nonneg _ _ _) (sq_nonneg _)
  refine integral_mono hi1 hi2 fun p => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  by_cases hq : (p.1.2, p.2) ∈ collarTransitionPair P_ext ε₁ ε₂
  · rw [Set.indicator_of_mem hq]
  · rw [Set.indicator_of_notMem hq]; exact edgeKineticDefect_nonneg _ _ _

/-- **Theorem C1 (1-Step Small-Jump Moment Plug-In):**
    Bounds `oneStepSmallJumpMoment` via `plaqDefect_sub_sq_le_eight_sum_edgeKineticDefect`
    and `ψ₀`-free single-link conditioning on `threeSliceLaw E`, keeping each edge's
    `alignedRegionᶜ` complement weight explicit and `weightedLargeCrossingMass` separate. -/
theorem oneStepSmallJumpMoment_le_singleLinkTilt (hL : 2 ≤ L)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (hβ : 0 < β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (f : BoundedMeasurableObs Cfg)
    {R_min δ_align : ℝ} (hR_pos : 0 < R_min) :
    oneStepSmallJumpMoment E P_ext ε₁ ε₂ δ f ≤
      8 * ∑ q ∈ P_ext, ∑ k : Fin 4,
        ((2 * δ_align + 102 / (β * R_min)) *
            ∫ p in alignedRegion (plaqEdge (spatialTorus3D L) q k) R_min δ_align,
              (f p.1.1) ^ 2 ∂(threeSliceLaw E) +
          2 * ∫ p in (alignedRegion (plaqEdge (spatialTorus3D L) q k) R_min δ_align)ᶜ,
              (f p.1.1) ^ 2 ∂(threeSliceLaw E)) := by
  refine (oneStepSmallJumpMoment_le_eight_sum_plaq_edges E P_ext ε₁ ε₂ δ f).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun k _ => ?_)
    (by norm_num)
  refine (oneStepTransitionEdgeKinetic_le_full E P_ext ε₁ ε₂ f _).trans ?_
  rw [integral_twoSliceLaw_fst_sq_mul_edgeKineticDefect_eq_threeSliceLaw]
  exact integral_threeSliceLaw_fst_sq_mul_edgeKineticDefect_le hL E hβ _ f hR_pos

/-- **Theorem C2 (2-Step Small-Jump Moment Plug-In):**
    Bounds `twoStepSmallJumpMoment` via `plaqDefect_sub_sq_le_eight_sum_edgeKineticDefect`,
    exact time reversal (`p.1.1 ↔ p.2`), and `ψ₀`-free single-link conditioning on `threeSliceLaw E`,
    keeping each edge's `alignedRegionᶜ` complement weight explicit. -/
theorem twoStepSmallJumpMoment_le_singleLinkTilt (hL : 2 ≤ L)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (hβ : 0 < β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (f : BoundedMeasurableObs Cfg)
    {R_min δ_align : ℝ} (hR_pos : 0 < R_min) :
    twoStepSmallJumpMoment E P_ext ε₁ ε₂ δ f ≤
      8 * ∑ q ∈ P_ext, ∑ k : Fin 4,
        ((2 * δ_align + 102 / (β * R_min)) *
            ∫ p in alignedRegion (plaqEdge (spatialTorus3D L) q k) R_min δ_align,
              (f p.2) ^ 2 ∂(threeSliceLaw E) +
          2 * ∫ p in (alignedRegion (plaqEdge (spatialTorus3D L) q k) R_min δ_align)ᶜ,
              (f p.2) ^ 2 ∂(threeSliceLaw E)) := by
  refine (twoStepSmallJumpMoment_le_eight_sum_plaq_edges E P_ext ε₁ ε₂ δ f).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun k _ => ?_)
    (by norm_num)
  refine (twoStepTransitionEdgeKinetic_le_full E P_ext ε₁ ε₂ f _).trans ?_
  exact integral_threeSliceLaw_twoStep_edgeKineticDefect_le hL E hβ _ f hR_pos

/-- **Theorem C3 (Combined `weightedSmallJumpMoment` Plug-In):**
    Combines Theorem C1 and Theorem C2 for `weightedSmallJumpMoment E P_ext ε₁ ε₂ δ f r`,
    keeping both `alignedRegionᶜ` complement weights explicit and `weightedLargeCrossingMass`
    completely separate.
    Note: a middle-slice weight `(f p.1.2)²` is NOT measurable w.r.t. `(U₋, U₊, U₀|_{eᶜ})`;
    time reversibility moves both 1-step and 2-step IMS gradient weights onto the endpoint
    slices `U₋ = p.1.1` and `U₊ = p.2`, unlocking `ψ₀`-free single-link conditioning for both. -/
theorem weightedSmallJumpMoment_le_singleLinkTilt (hL : 2 ≤ L)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (hβ : 0 < β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    {R_min δ_align : ℝ} (hR_pos : 0 < R_min) :
    weightedSmallJumpMoment E P_ext ε₁ ε₂ δ f r ≤
      let ℓ := liftedEigenval r
      ((1 + ℓ) / (2 * (1 + 2 * ℓ))) *
        (8 * ∑ q ∈ P_ext, ∑ k : Fin 4,
          ((2 * δ_align + 102 / (β * R_min)) *
              ∫ p in alignedRegion (plaqEdge (spatialTorus3D L) q k) R_min δ_align,
                (f p.1.1) ^ 2 ∂(threeSliceLaw E) +
            2 * ∫ p in (alignedRegion (plaqEdge (spatialTorus3D L) q k) R_min δ_align)ᶜ,
                (f p.1.1) ^ 2 ∂(threeSliceLaw E))) +
      (ℓ / (2 * (1 + 2 * ℓ))) *
        (8 * ∑ q ∈ P_ext, ∑ k : Fin 4,
          ((2 * δ_align + 102 / (β * R_min)) *
              ∫ p in alignedRegion (plaqEdge (spatialTorus3D L) q k) R_min δ_align,
                (f p.2) ^ 2 ∂(threeSliceLaw E) +
            2 * ∫ p in (alignedRegion (plaqEdge (spatialTorus3D L) q k) R_min δ_align)ᶜ,
                (f p.2) ^ 2 ∂(threeSliceLaw E))) := by
  unfold weightedSmallJumpMoment
  have hℓ : 0 < liftedEigenval r := liftedEigenval_pos r
  have hden : 0 < 2 * (1 + 2 * liftedEigenval r) := by linarith
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (oneStepSmallJumpMoment_le_singleLinkTilt hL E hβ P_ext ε₁ ε₂ δ f hR_pos)
      (div_nonneg (by linarith) hden.le))
    (mul_le_mul_of_nonneg_left
      (twoStepSmallJumpMoment_le_singleLinkTilt hL E hβ P_ext ε₁ ε₂ δ f hR_pos)
      (div_nonneg hℓ.le hden.le))

end EndpointWeightsAndSmallJumpPlugin

end

end MathIR.YM.SU2ThreeSliceSingleLinkTilt
