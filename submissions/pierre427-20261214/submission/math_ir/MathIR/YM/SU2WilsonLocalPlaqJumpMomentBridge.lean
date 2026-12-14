/-
  MathIR/YM/SU2WilsonLocalPlaqJumpMomentBridge.lean
  -------------------------------------------------
  P0 (2026-12-02): Exact SU(2) 4-Edge Plaquette-Defect Angular Jump Inequality,
  Single-Edge Wilson Kinetic Moment & Localized Destination-Coupling Comparison,
  Exact `f²` & `P(f²)` Weighted Small-Jump Moment Bounds & Plug-In to
  `SU2ThreeSliceWeightedIMSGradientBridge`, and Honest Cutoff-Scaling Audit Against
  `c_cmp * (1 - r²) * ‖f‖₂²` (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only,
  zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero warnings,
  standard axioms `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED on actual `SU2Mat`, `su2Haar`,
  `sliceHaar (spatialTorus3D L)`, `wilsonTransferKernel`, `doobKernelK E`,
  `groundStateMeasure E`, `twoSliceLaw E`, `threeSliceLaw E`, `collarRampObs`,
  `weightedSmallJumpMoment`, `weightedLargeCrossingMass`, and `afSpacing`):

  1. **Section 1 — Exact SU(2) 4-Edge Plaquette-Defect Angular Jump Inequality:**
     - `edgeKineticDefect U V e := 1 - halfReTr (U e * (V e)⁻¹)` (with exact equality
       `halfReTr (U e * (V e)⁻¹) = halfReTr ((U e)⁻¹ * V e)` and bounds `0 ≤ edgeKineticDefect ≤ 2`).
     - Exact unit-quaternion (`S³`) chord-distance identity:
       `su2ChordSq u v = 2 * (1 - halfReTr (u * v⁻¹)) = 2 * (1 - halfReTr (u⁻¹ * v))`,
       bi-invariance, inversion invariance, triangle inequality, coordinate-0 Lipschitz bound,
       and 4-factor product Lipschitz bound:
       `|halfReTr (a₁ * a₂ * a₃⁻¹ * a₄⁻¹) - halfReTr (b₁ * b₂ * b₃⁻¹ * b₄⁻¹)| ≤ ∑ i, su2Chord aᵢ bᵢ`.
     - Cauchy–Schwarz on the 4 boundary edges of any spatial plaquette `q`:
       `plaqDefect_sub_sq_le_eight_sum_edgeKineticDefect`:
       `(plaqDefect q V - plaqDefect q U)² ≤ 8 * ∑ k : Fin 4, edgeKineticDefect U V (plaqEdge q k)`.
     - Lift to any finite plaquette set `P_ext : Finset (spatialTorus3D L).Plaq`:
       `maxPlaqDefect_sub_sq_le_sum_plaq`, `maxPlaqDefect_sub_sq_le_eight_sum_plaq_edges`,
       and the edge-grouped form `maxPlaqDefect_sub_sq_le_thirtyTwo_sum_plaqSetEdges`
       (for `2 ≤ L`, using 4-plaquette edge incidence `incidentPlaqs_card_le` from
       `SU2VolumeUniformLocalDoobEscapeBridge`).

  2. **Section 2 — Single-Edge Wilson Kinetic Moment & Localized Destination-Coupling Comparison:**
     - Pure single-edge Haar-tilted kinetic moment `singleEdgeKineticMean β` on `SU2Mat`:
       `0 ≤ singleEdgeKineticMean β` and `singleEdgeKineticMean_le : singleEdgeKineticMean β ≤ 51 / β`
       for all `β > 0`, proved directly via the Weyl `sin² θ` integral formula
       (`su2Haar_integral_halfReTr_eq_su2WeylAvg`) and integration by parts of `-exp(β cos θ) sin³ θ`.
     - Single-edge fiber disintegration of `doobEdgeKineticMean E U e = ∫ V, edgeKineticDefect U V e ∂(doobKernelK E U)`
       conditioned on `e' ≠ e`, isolating the destination-coupling weight
       `destCouplingWeight E V e g := exp((β/2) * spatialWilsonAction (update V e g)) * E.ψ0 (update V e g)`.
     - Unconditional volume-uniform fiber oscillation bound (`destCouplingWeight_ratio_le_exp_ten`):
       `destCouplingWeight E V e g₁ ≤ exp(10 * |β|) * destCouplingWeight E V e g₂`
       (4 affected plaquettes ⇒ `4 |β|` from `S_spatial`, plus `6 |β|` from `E.ψ0`), yielding:
       (a) **Unconditional volume-uniform baseline** (`doobEdgeKineticMean_le_exp_twenty`):
           `doobEdgeKineticMean E U e ≤ exp(20 * |β|) * singleEdgeKineticMean β`
           (strictly independent of volume `L` and block count `m`, with the sharper `exp(10 * |β|)`
           form also proved); and
       (b) **Localized tilt-controlled bound** (`doobEdgeKineticMean_le_of_destCoupling_tilt`):
           under an explicit conditional destination-coupling oscillation bound `C_tilt ≥ 1`,
           `doobEdgeKineticMean E U e ≤ C_tilt² * singleEdgeKineticMean β ≤ (C_tilt² * 51) / β`.

  3. **Section 3 — Exact `f²` & `P(f²)` Weighted Small-Jump Moment Bounds & Plug-In to
     `SU2ThreeSliceWeightedIMSGradientBridge`:**
     - Exact 1-step and 2-step `f²`-weighted single-edge kinetic reductions on `collarTransitionPair`,
       carrying exact `f²` and `doobMarkovOp E (f * f)` weights and keeping
       `weightedLargeCrossingMass` completely separate.
     - **Global-weight bound** (`weightedSmallJumpMoment_le_of_edgeKinetic_bound`):
       `weightedSmallJumpMoment E P_ext ε₁ ε₂ δ f r ≤ 16 * |P_ext| * K_edge * ‖f‖₂²`.
     - `oneStepTransitionEdgeKinetic_le_support_plus_entry` bounds the one-edge term
       with weight `f²` by a support-weighted term and a landing term
       `∫ f(u)² P(v ∈ B_supp_slice | u) dπ`. The latter includes all starting slices.
     - Direct plug-ins into `integral_sq_mul_carreDuChampK_collarRampObs_le` and
       `rel_badExteriorCondVar_le_of_weighted_collarRamp` (retaining exact `1 - r²` everywhere
       and keeping `weightedLargeCrossingMass` / `avgWeightedLargeCrossingRatio` separate).

  4. **Section 4 — Honest Cutoff-Scaling Audit Against `c_cmp * (1 - r²) * ‖f‖₂²`:**
     - Retains exact `γ = 1 - r²` throughout (never substituting `a` for `1 - r²` in the main theorem).
     - Proves the exact algebraic comparison theorem showing that without support-mass suppression,
       the localized `O(1/β)` small-jump bound divided by `c_cmp * (1 - r²) * ‖f‖₂²` scales as
       `C / (β * (ε₂ - ε₁)² * c_cmp * (1 - r²))`.
     - Proves conditionally on `0 < γ_k ≤ C_γ * afSpacing Λ (β_k)` (covering `1 - r² ≪ a` and
       `1 - r² ~ a`), bounded `0 < c_cmp_k ≤ C_cmp`, and `0 < ε₂ - ε₁ ≤ 2` that
       `C_num / (β_k * (ε₂ - ε₁)² * c_cmp_k * γ_k) → +∞` as `β_k → +∞`.

  classification: derived_lemma (exact SU(2) 4-edge plaquette-defect angular jump inequality,
    single-edge Wilson kinetic moment and localized destination-coupling comparison, `f²`/`P(f²)`
    weighted small-jump moment bounds with IMS plug-in, and honest cutoff-scaling audit).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - A uniform destination tilt would improve the exponential baseline. The stated tilt
    hypothesis holds across all destination backgrounds. Restricting it to a good event would
    leave the contribution of the excluded fibres to estimate.
  - The eigenfunction-weighted support and landing masses and the effectiveness of a wider
    temporal buffer remain open.
  - Does NOT bound the separate rare-crossing tail `weightedLargeCrossingMass`.
  - Does NOT prove the continuum 4D Yang–Mills mass gap (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2ThreeSliceWeightedIMSGradientBridge
import MathIR.YM.SU2VolumeUniformLocalDoobEscapeBridge

set_option maxHeartbeats 800000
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
open MathIR.YM.SU2VacuumOverlappingBlockComparison
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2WilsonExteriorLowerComparator
open MathIR.YM.SU2FixedPhysicalBadBlockBudget
open MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction
open MathIR.YM.SU2ThreeSlicePathShiftKilledBridge
open MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge
open MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar
open MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge
open MathIR.YM.SU2ThreeSliceWeightedIMSGradient
open MathIR.YM.SU2VolumeUniformLocalDoobEscape

namespace MathIR.YM.SU2WilsonLocalPlaqJumpMoment

noncomputable section

variable {L B m : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "Cfg3" => ThreeSliceConfig (spatialTorus3D L)

-- ============================================================================
-- Section 1: Exact SU(2) 4-Edge Plaquette-Defect Angular Jump Inequality
-- ============================================================================

section PlaqJumpInequality

/-- `S³` coordinates of `g⁻¹` negate the three imaginary components `(1, 2, 3)`. -/
lemma su2ToS3_inv_apply (g : SU2Mat) :
    (su2ToS3 g⁻¹).1 0 = (su2ToS3 g).1 0 ∧
    (su2ToS3 g⁻¹).1 1 = -(su2ToS3 g).1 1 ∧
    (su2ToS3 g⁻¹).1 2 = -(su2ToS3 g).1 2 ∧
    (su2ToS3 g⁻¹).1 3 = -(su2ToS3 g).1 3 := by
  have hg10 := (su2Mat_entries g).2.1
  have hinv : g⁻¹.val = star g.val := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [su2ToS3, hinv, Matrix.star_apply]
  · simp [su2ToS3, hinv, Matrix.star_apply]
  · simp [su2ToS3, hinv, Matrix.star_apply, hg10]
  · simp [su2ToS3, hinv, Matrix.star_apply, hg10]

/-- `halfReTr` is invariant under group inversion: `halfReTr g⁻¹ = halfReTr g`. -/
theorem halfReTr_inv (g : SU2Mat) : halfReTr g⁻¹ = halfReTr g :=
  MathIR.YM.SU2GlobalGoodGapPlaneFactorization.halfReTr_inv_eq g

/-- `halfReTr` is cyclic: `halfReTr (a * b) = halfReTr (b * a)`. -/
theorem halfReTr_mul_comm (a b : SU2Mat) : halfReTr (a * b) = halfReTr (b * a) := by
  have h := halfReTr_conj (a * b) a⁻¹
  have heq : a⁻¹ * (a * b) * (a⁻¹)⁻¹ = b * a := by group
  rw [heq] at h
  exact h.symm

/-- Exact `S³` Euclidean inner product formula for `halfReTr (u * v⁻¹)`. -/
theorem halfReTr_mul_inv_eq_dot (u v : SU2Mat) :
    halfReTr (u * v⁻¹) =
      (su2ToS3 u).1 0 * (su2ToS3 v).1 0 +
      (su2ToS3 u).1 1 * (su2ToS3 v).1 1 +
      (su2ToS3 u).1 2 * (su2ToS3 v).1 2 +
      (su2ToS3 u).1 3 * (su2ToS3 v).1 3 := by
  rw [halfReTr_eq_coord0]
  change (su2ToS3 (u * v⁻¹)).1 0 = _
  rw [su2ToS3_mul_left]
  obtain ⟨h0, h1, h2, h3⟩ := su2ToS3_inv_apply v
  simp only [quatLeftMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val, h0, h1, h2, h3]
  ring

/-- Squared Euclidean chord distance on `S³ ≅ SU(2)`. -/
def su2ChordSq (u v : SU2Mat) : ℝ :=
  sqNorm4 (fun i => (su2ToS3 v).1 i - (su2ToS3 u).1 i)

/-- Euclidean chord distance on `S³ ≅ SU(2)`. -/
def su2Chord (u v : SU2Mat) : ℝ :=
  Real.sqrt (su2ChordSq u v)

lemma su2ChordSq_nonneg (u v : SU2Mat) : 0 ≤ su2ChordSq u v := by
  unfold su2ChordSq sqNorm4
  positivity

lemma su2Chord_nonneg (u v : SU2Mat) : 0 ≤ su2Chord u v :=
  Real.sqrt_nonneg _

lemma su2Chord_sq (u v : SU2Mat) : su2Chord u v ^ 2 = su2ChordSq u v :=
  Real.sq_sqrt (su2ChordSq_nonneg u v)

/-- **Exact Unit-Quaternion Chord-Distance Identity:**
    `su2ChordSq u v = 2 * (1 - halfReTr (u * v⁻¹))`. -/
theorem su2ChordSq_eq_two_mul_one_sub_halfReTr (u v : SU2Mat) :
    su2ChordSq u v = 2 * (1 - halfReTr (u * v⁻¹)) := by
  have hu : (su2ToS3 u).1 0 ^ 2 + (su2ToS3 u).1 1 ^ 2 +
      (su2ToS3 u).1 2 ^ 2 + (su2ToS3 u).1 3 ^ 2 = 1 := (su2ToS3 u).2
  have hv : (su2ToS3 v).1 0 ^ 2 + (su2ToS3 v).1 1 ^ 2 +
      (su2ToS3 v).1 2 ^ 2 + (su2ToS3 v).1 3 ^ 2 = 1 := (su2ToS3 v).2
  rw [halfReTr_mul_inv_eq_dot]
  unfold su2ChordSq sqNorm4
  linear_combination hv + hu

/-- Equivalent `u⁻¹ * v` form of the exact chord-distance identity. -/
theorem su2ChordSq_eq_two_mul_one_sub_halfReTr_inv_mul (u v : SU2Mat) :
    su2ChordSq u v = 2 * (1 - halfReTr (u⁻¹ * v)) := by
  rw [su2ChordSq_eq_two_mul_one_sub_halfReTr]
  have h : halfReTr (u⁻¹ * v) = halfReTr (u * v⁻¹) := by
    rw [← halfReTr_inv (u⁻¹ * v)]
    have heq : (u⁻¹ * v)⁻¹ = v⁻¹ * u := by group
    rw [heq, halfReTr_mul_comm]
  rw [h]

lemma su2ChordSq_mul_left (g u v : SU2Mat) : su2ChordSq (g * u) (g * v) = su2ChordSq u v := by
  rw [su2ChordSq_eq_two_mul_one_sub_halfReTr, su2ChordSq_eq_two_mul_one_sub_halfReTr]
  have heq : (g * u) * (g * v)⁻¹ = g * (u * v⁻¹) * g⁻¹ := by group
  rw [heq, halfReTr_conj]

lemma su2ChordSq_mul_right (u v g : SU2Mat) : su2ChordSq (u * g) (v * g) = su2ChordSq u v := by
  rw [su2ChordSq_eq_two_mul_one_sub_halfReTr, su2ChordSq_eq_two_mul_one_sub_halfReTr]
  have heq : (u * g) * (v * g)⁻¹ = u * v⁻¹ := by group
  rw [heq]

lemma su2ChordSq_inv (u v : SU2Mat) : su2ChordSq u⁻¹ v⁻¹ = su2ChordSq u v := by
  rw [su2ChordSq_eq_two_mul_one_sub_halfReTr, su2ChordSq_eq_two_mul_one_sub_halfReTr_inv_mul]
  simp

lemma su2Chord_mul_left (g u v : SU2Mat) : su2Chord (g * u) (g * v) = su2Chord u v := by
  simp [su2Chord, su2ChordSq_mul_left]

lemma su2Chord_mul_right (u v g : SU2Mat) : su2Chord (u * g) (v * g) = su2Chord u v := by
  simp [su2Chord, su2ChordSq_mul_right]

lemma su2Chord_inv (u v : SU2Mat) : su2Chord u⁻¹ v⁻¹ = su2Chord u v := by
  simp [su2Chord, su2ChordSq_inv]

/-- Triangle inequality for the `S³` Euclidean chord distance `su2Chord`. -/
theorem su2Chord_triangle (u v w : SU2Mat) :
    su2Chord u w ≤ su2Chord u v + su2Chord v w := by
  set a : Fin 4 → ℝ := fun i => (su2ToS3 v).1 i - (su2ToS3 u).1 i
  set b : Fin 4 → ℝ := fun i => (su2ToS3 w).1 i - (su2ToS3 v).1 i
  have hsum : (fun i => (su2ToS3 w).1 i - (su2ToS3 u).1 i) = fun i => a i + b i := by
    funext i; dsimp only [a, b]; ring
  have hcs : (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 ≤
      sqNorm4 a * sqNorm4 b := by
    unfold sqNorm4
    nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
      sq_nonneg (a 0 * b 3 - a 3 * b 0), sq_nonneg (a 1 * b 2 - a 2 * b 1),
      sq_nonneg (a 1 * b 3 - a 3 * b 1), sq_nonneg (a 2 * b 3 - a 3 * b 2)]
  have hdot_le : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 ≤
      Real.sqrt (sqNorm4 a) * Real.sqrt (sqNorm4 b) := by
    have hnn : 0 ≤ Real.sqrt (sqNorm4 a) * Real.sqrt (sqNorm4 b) := by positivity
    have hsq : (Real.sqrt (sqNorm4 a) * Real.sqrt (sqNorm4 b)) ^ 2 = sqNorm4 a * sqNorm4 b := by
      rw [mul_pow, Real.sq_sqrt (by unfold sqNorm4; positivity),
        Real.sq_sqrt (by unfold sqNorm4; positivity)]
    nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3)]
  have hexp : sqNorm4 (fun i => a i + b i) =
      sqNorm4 a + 2 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) + sqNorm4 b := by
    unfold sqNorm4; ring
  have hsq_le : su2ChordSq u w ≤ (su2Chord u v + su2Chord v w) ^ 2 := by
    change sqNorm4 (fun i => (su2ToS3 w).1 i - (su2ToS3 u).1 i) ≤
      (Real.sqrt (sqNorm4 a) + Real.sqrt (sqNorm4 b)) ^ 2
    rw [hsum, hexp, add_sq, Real.sq_sqrt (by unfold sqNorm4; positivity),
      Real.sq_sqrt (by unfold sqNorm4; positivity)]
    linarith
  have hnn : 0 ≤ su2Chord u v + su2Chord v w := add_nonneg (su2Chord_nonneg _ _) (su2Chord_nonneg _ _)
  unfold su2Chord
  exact Real.sqrt_le_iff.mpr ⟨hnn, hsq_le⟩

/-- Coordinate-0 Lipschitz bound: `|halfReTr v - halfReTr u| ≤ su2Chord u v`. -/
theorem abs_halfReTr_sub_le_su2Chord (u v : SU2Mat) :
    |halfReTr v - halfReTr u| ≤ su2Chord u v := by
  rw [halfReTr_eq_coord0, halfReTr_eq_coord0]
  have hsq : ((su2ToS3 v).1 0 - (su2ToS3 u).1 0) ^ 2 ≤ su2ChordSq u v := by
    unfold su2ChordSq sqNorm4
    nlinarith [sq_nonneg ((su2ToS3 v).1 1 - (su2ToS3 u).1 1),
      sq_nonneg ((su2ToS3 v).1 2 - (su2ToS3 u).1 2),
      sq_nonneg ((su2ToS3 v).1 3 - (su2ToS3 u).1 3)]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs] at h

/-- **4-Factor Product Lipschitz Bound on `SU(2)`:**
    `|halfReTr (a₁ * a₂ * a₃⁻¹ * a₄⁻¹) - halfReTr (b₁ * b₂ * b₃⁻¹ * b₄⁻¹)| ≤ ∑ᵢ su2Chord aᵢ bᵢ`. -/
theorem abs_halfReTr_fourProd_sub_le (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : SU2Mat) :
    |halfReTr (b₁ * b₂ * b₃⁻¹ * b₄⁻¹) - halfReTr (a₁ * a₂ * a₃⁻¹ * a₄⁻¹)| ≤
      su2Chord a₁ b₁ + su2Chord a₂ b₂ + su2Chord a₃ b₃ + su2Chord a₄ b₄ := by
  have h0 := abs_halfReTr_sub_le_su2Chord (a₁ * a₂ * a₃⁻¹ * a₄⁻¹) (b₁ * b₂ * b₃⁻¹ * b₄⁻¹)
  have h1 := su2Chord_triangle (a₁ * a₂ * a₃⁻¹ * a₄⁻¹) (b₁ * a₂ * a₃⁻¹ * a₄⁻¹) (b₁ * b₂ * b₃⁻¹ * b₄⁻¹)
  have h2 := su2Chord_triangle (b₁ * a₂ * a₃⁻¹ * a₄⁻¹) (b₁ * b₂ * a₃⁻¹ * a₄⁻¹) (b₁ * b₂ * b₃⁻¹ * b₄⁻¹)
  have h3 := su2Chord_triangle (b₁ * b₂ * a₃⁻¹ * a₄⁻¹) (b₁ * b₂ * b₃⁻¹ * a₄⁻¹) (b₁ * b₂ * b₃⁻¹ * b₄⁻¹)
  have he1 : su2Chord (a₁ * a₂ * a₃⁻¹ * a₄⁻¹) (b₁ * a₂ * a₃⁻¹ * a₄⁻¹) = su2Chord a₁ b₁ := by
    rw [mul_assoc a₁, mul_assoc a₁, mul_assoc b₁, mul_assoc b₁, su2Chord_mul_right]
  have he2 : su2Chord (b₁ * a₂ * a₃⁻¹ * a₄⁻¹) (b₁ * b₂ * a₃⁻¹ * a₄⁻¹) = su2Chord a₂ b₂ := by
    rw [mul_assoc (b₁ * a₂), mul_assoc (b₁ * b₂), su2Chord_mul_right, su2Chord_mul_left]
  have he3 : su2Chord (b₁ * b₂ * a₃⁻¹ * a₄⁻¹) (b₁ * b₂ * b₃⁻¹ * a₄⁻¹) = su2Chord a₃ b₃ := by
    rw [su2Chord_mul_right, su2Chord_mul_left, su2Chord_inv]
  have he4 : su2Chord (b₁ * b₂ * b₃⁻¹ * a₄⁻¹) (b₁ * b₂ * b₃⁻¹ * b₄⁻¹) = su2Chord a₄ b₄ := by
    rw [su2Chord_mul_left, su2Chord_inv]
  linarith

/-- Single-edge temporal kinetic defect matching `interSliceKinetic`:
    `edgeKineticDefect U V e = 1 - halfReTr (U e * (V e)⁻¹) = 1 - halfReTr ((U e)⁻¹ * V e)`. -/
def edgeKineticDefect (U V : Cfg) (e : (spatialTorus3D L).Edge) : ℝ :=
  1 - halfReTr (U e * (V e)⁻¹)

lemma edgeKineticDefect_eq_inv_mul (U V : Cfg) (e : (spatialTorus3D L).Edge) :
    edgeKineticDefect U V e = 1 - halfReTr ((U e)⁻¹ * V e) := by
  unfold edgeKineticDefect
  have h : halfReTr ((U e)⁻¹ * V e) = halfReTr (U e * (V e)⁻¹) := by
    rw [← halfReTr_inv ((U e)⁻¹ * V e)]
    have heq : ((U e)⁻¹ * V e)⁻¹ = (V e)⁻¹ * U e := by group
    rw [heq, halfReTr_mul_comm]
  rw [h]

lemma edgeKineticDefect_nonneg (U V : Cfg) (e : (spatialTorus3D L).Edge) :
    0 ≤ edgeKineticDefect U V e := by
  unfold edgeKineticDefect
  linarith [(halfReTr_mem_Icc (U e * (V e)⁻¹)).2]

lemma edgeKineticDefect_le_two (U V : Cfg) (e : (spatialTorus3D L).Edge) :
    edgeKineticDefect U V e ≤ 2 := by
  unfold edgeKineticDefect
  linarith [(halfReTr_mem_Icc (U e * (V e)⁻¹)).1]

lemma measurable_edgeKineticDefect (e : (spatialTorus3D L).Edge) :
    Measurable (fun p : Cfg × Cfg => edgeKineticDefect p.1 p.2 e) := by
  unfold edgeKineticDefect
  exact measurable_const.sub (measurable_halfReTr.comp
    (((measurable_pi_apply e).comp measurable_fst).mul
      (continuous_inv.measurable.comp ((measurable_pi_apply e).comp measurable_snd))))

/-- **Section 1 Main Plaquette Inequality:**
    `(plaqDefect q V - plaqDefect q U)² ≤ 8 * ∑ k : Fin 4, edgeKineticDefect U V (plaqEdge q k)`. -/
theorem plaqDefect_sub_sq_le_eight_sum_edgeKineticDefect
    (q : (spatialTorus3D L).Plaq) (U V : Cfg) :
    (plaqDefect q V - plaqDefect q U) ^ 2 ≤
      8 * ∑ k : Fin 4, edgeKineticDefect U V (plaqEdge (spatialTorus3D L) q k) := by
  set e0 := (spatialTorus3D L).p0 q
  set e1 := (spatialTorus3D L).p1 q
  set e2 := (spatialTorus3D L).p2 q
  set e3 := (spatialTorus3D L).p3 q
  have hdiff : plaqDefect q V - plaqDefect q U =
      -(halfReTr (V e0 * V e1 * (V e2)⁻¹ * (V e3)⁻¹) -
        halfReTr (U e0 * U e1 * (U e2)⁻¹ * (U e3)⁻¹)) := by
    unfold plaqDefect plaqHolonomy; ring
  have habs : |plaqDefect q V - plaqDefect q U| ≤
      su2Chord (U e0) (V e0) + su2Chord (U e1) (V e1) +
      su2Chord (U e2) (V e2) + su2Chord (U e3) (V e3) := by
    rw [hdiff, abs_neg]
    exact abs_halfReTr_fourProd_sub_le (U e0) (U e1) (U e2) (U e3) (V e0) (V e1) (V e2) (V e3)
  have hsum_nn : 0 ≤ su2Chord (U e0) (V e0) + su2Chord (U e1) (V e1) +
      su2Chord (U e2) (V e2) + su2Chord (U e3) (V e3) := by
    have := su2Chord_nonneg (U e0) (V e0)
    have := su2Chord_nonneg (U e1) (V e1)
    have := su2Chord_nonneg (U e2) (V e2)
    have := su2Chord_nonneg (U e3) (V e3)
    linarith
  have hsq1 : (plaqDefect q V - plaqDefect q U) ^ 2 ≤
      (su2Chord (U e0) (V e0) + su2Chord (U e1) (V e1) +
       su2Chord (U e2) (V e2) + su2Chord (U e3) (V e3)) ^ 2 := by
    have h := sq_le_sq' (by linarith [abs_nonneg (plaqDefect q V - plaqDefect q U)]) habs
    rwa [sq_abs] at h
  have hcs4 : (su2Chord (U e0) (V e0) + su2Chord (U e1) (V e1) +
      su2Chord (U e2) (V e2) + su2Chord (U e3) (V e3)) ^ 2 ≤
      4 * (su2Chord (U e0) (V e0) ^ 2 + su2Chord (U e1) (V e1) ^ 2 +
           su2Chord (U e2) (V e2) ^ 2 + su2Chord (U e3) (V e3) ^ 2) := by
    nlinarith [sq_nonneg (su2Chord (U e0) (V e0) - su2Chord (U e1) (V e1)),
      sq_nonneg (su2Chord (U e0) (V e0) - su2Chord (U e2) (V e2)),
      sq_nonneg (su2Chord (U e0) (V e0) - su2Chord (U e3) (V e3)),
      sq_nonneg (su2Chord (U e1) (V e1) - su2Chord (U e2) (V e2)),
      sq_nonneg (su2Chord (U e1) (V e1) - su2Chord (U e3) (V e3)),
      sq_nonneg (su2Chord (U e2) (V e2) - su2Chord (U e3) (V e3))]
  have hfin : ∑ k : Fin 4, edgeKineticDefect U V (plaqEdge (spatialTorus3D L) q k) =
      edgeKineticDefect U V e0 + edgeKineticDefect U V e1 +
      edgeKineticDefect U V e2 + edgeKineticDefect U V e3 := by
    rw [Fin.sum_univ_four]
    rfl
  rw [hfin]
  have h0 : su2Chord (U e0) (V e0) ^ 2 = 2 * edgeKineticDefect U V e0 := by
    rw [su2Chord_sq, su2ChordSq_eq_two_mul_one_sub_halfReTr]; rfl
  have h1 : su2Chord (U e1) (V e1) ^ 2 = 2 * edgeKineticDefect U V e1 := by
    rw [su2Chord_sq, su2ChordSq_eq_two_mul_one_sub_halfReTr]; rfl
  have h2 : su2Chord (U e2) (V e2) ^ 2 = 2 * edgeKineticDefect U V e2 := by
    rw [su2Chord_sq, su2ChordSq_eq_two_mul_one_sub_halfReTr]; rfl
  have h3 : su2Chord (U e3) (V e3) ^ 2 = 2 * edgeKineticDefect U V e3 := by
    rw [su2Chord_sq, su2ChordSq_eq_two_mul_one_sub_halfReTr]; rfl
  linarith

private lemma finset_fold_max_nonneg {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → ℝ) :
    0 ≤ s.fold max (0 : ℝ) g := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b u hb ihu =>
      rw [Finset.fold_insert hb]
      exact ihu.trans (le_max_right _ _)

/-- Elementary induction: for `g ≥ 0`, `(s.fold max 0 g)² ≤ ∑ q ∈ s, (g q)²`. -/
private lemma finset_fold_max_sq_le_sum_sq {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → ℝ) (hg : ∀ a ∈ s, 0 ≤ g a) :
    (s.fold max (0 : ℝ) g) ^ 2 ≤ ∑ a ∈ s, (g a) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.fold_insert ha, Finset.sum_insert ha]
      have ha0 : 0 ≤ g a := hg a (Finset.mem_insert_self a t)
      have ht_ih := ih fun x hx => hg x (Finset.mem_insert_of_mem hx)
      have hfold_nn : 0 ≤ t.fold max (0 : ℝ) g := finset_fold_max_nonneg t g
      rcases le_total (g a) (t.fold max (0 : ℝ) g) with hle | hle
      · rw [max_eq_right hle]
        linarith [sq_nonneg (g a)]
      · rw [max_eq_left hle]
        have hsum_nn : 0 ≤ ∑ x ∈ t, (g x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith

/-- **Section 1 Plaquette-Set Lift:**
    `(maxPlaqDefect P_ext V - maxPlaqDefect P_ext U)² ≤ ∑ q ∈ P_ext, (plaqDefect q V - plaqDefect q U)²`. -/
theorem maxPlaqDefect_sub_sq_le_sum_plaq
    (P_ext : Finset (spatialTorus3D L).Plaq) (U V : Cfg) :
    (maxPlaqDefect P_ext V - maxPlaqDefect P_ext U) ^ 2 ≤
      ∑ q ∈ P_ext, (plaqDefect q V - plaqDefect q U) ^ 2 := by
  classical
  have habs := abs_maxPlaqDefect_sub_le_max_plaqDefect_sub P_ext U V
  have hfold_nn : 0 ≤ P_ext.fold max (0 : ℝ) (fun q => |plaqDefect q V - plaqDefect q U|) :=
    (abs_nonneg _).trans habs
  have hsq1 : (maxPlaqDefect P_ext V - maxPlaqDefect P_ext U) ^ 2 ≤
      (P_ext.fold max (0 : ℝ) (fun q => |plaqDefect q V - plaqDefect q U|)) ^ 2 := by
    have h := sq_le_sq' (by linarith [abs_nonneg (maxPlaqDefect P_ext V - maxPlaqDefect P_ext U)]) habs
    rwa [sq_abs] at h
  have hsq2 := finset_fold_max_sq_le_sum_sq P_ext
    (fun q => |plaqDefect q V - plaqDefect q U|) (fun _ _ => abs_nonneg _)
  have heq : ∑ q ∈ P_ext, |plaqDefect q V - plaqDefect q U| ^ 2 =
      ∑ q ∈ P_ext, (plaqDefect q V - plaqDefect q U) ^ 2 :=
    Finset.sum_congr rfl fun q _ => sq_abs _
  linarith

/-- **Section 1 Plaquette-Set Edge-Sum Bound:**
    `(maxPlaqDefect P_ext V - maxPlaqDefect P_ext U)² ≤ 8 * ∑ q ∈ P_ext, ∑ k : Fin 4, edgeKineticDefect U V (plaqEdge q k)`. -/
theorem maxPlaqDefect_sub_sq_le_eight_sum_plaq_edges
    (P_ext : Finset (spatialTorus3D L).Plaq) (U V : Cfg) :
    (maxPlaqDefect P_ext V - maxPlaqDefect P_ext U) ^ 2 ≤
      8 * ∑ q ∈ P_ext, ∑ k : Fin 4, edgeKineticDefect U V (plaqEdge (spatialTorus3D L) q k) := by
  calc (maxPlaqDefect P_ext V - maxPlaqDefect P_ext U) ^ 2
      ≤ ∑ q ∈ P_ext, (plaqDefect q V - plaqDefect q U) ^ 2 :=
        maxPlaqDefect_sub_sq_le_sum_plaq P_ext U V
    _ ≤ ∑ q ∈ P_ext, (8 * ∑ k : Fin 4, edgeKineticDefect U V (plaqEdge (spatialTorus3D L) q k)) :=
        Finset.sum_le_sum fun q _ => plaqDefect_sub_sq_le_eight_sum_edgeKineticDefect q U V
    _ = 8 * ∑ q ∈ P_ext, ∑ k : Fin 4, edgeKineticDefect U V (plaqEdge (spatialTorus3D L) q k) := by
        rw [Finset.mul_sum]

private lemma fin_add_one_ne_self {L : ℕ} [NeZero L] (hL : 2 ≤ L) (x : Fin L) :
    x + 1 ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  have h1 : (1 : Fin L).val = 1 := by
    have hlt : 1 < L := by omega
    simpa [Fin.val_one'] using Nat.mod_eq_of_lt hlt
  have hadd : (x + 1).val = (x.val + 1) % L := by
    change (x.val + (1 : Fin L).val) % L = _
    rw [h1]
  rw [hadd] at hv
  have hx : x.val < L := x.isLt
  by_cases hlt : x.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have heq : x.val + 1 = L := by omega
    rw [heq, Nat.mod_self] at hv; omega

/-- When `2 ≤ L`, the 4 boundary edges of any spatial plaquette `q` on `spatialTorus3D L`
    are pairwise distinct. -/
lemma plaqEdge_injective_of_two_le (hL : 2 ≤ L) (q : (spatialTorus3D L).Plaq) :
    Function.Injective (plaqEdge (spatialTorus3D L) q) := by
  intro k₁ k₂ h
  rcases q with ⟨⟨x, y, z⟩, plane⟩
  fin_cases plane <;> fin_cases k₁ <;> fin_cases k₂ <;>
    simp only [plaqEdge, spatialTorus3D, Prod.mk.injEq, Fin.mk.injEq] at h <;>
    first
    | rfl
    | omega
    | exact absurd h.1.1 (fin_add_one_ne_self hL x)
    | exact absurd h.1.1.symm (fin_add_one_ne_self hL x)
    | exact absurd h.1.2.1 (fin_add_one_ne_self hL y)
    | exact absurd h.1.2.1.symm (fin_add_one_ne_self hL y)
    | exact absurd h.1.2.2 (fin_add_one_ne_self hL z)
    | exact absurd h.1.2.2.symm (fin_add_one_ne_self hL z)

/-- **Edge-Grouped Form (for `2 ≤ L`, using 4-plaquette edge incidence):**
    `(maxPlaqDefect P_ext V - maxPlaqDefect P_ext U)² ≤ 32 * ∑ e ∈ plaqSetEdges P_ext, edgeKineticDefect U V e`. -/
theorem maxPlaqDefect_sub_sq_le_thirtyTwo_sum_plaqSetEdges (hL : 2 ≤ L)
    (P_ext : Finset (spatialTorus3D L).Plaq) (U V : Cfg) :
    (maxPlaqDefect P_ext V - maxPlaqDefect P_ext U) ^ 2 ≤
      32 * ∑ e ∈ plaqSetEdges P_ext, edgeKineticDefect U V e := by
  classical
  have hbase := maxPlaqDefect_sub_sq_le_eight_sum_plaq_edges P_ext U V
  have hgroup :
      ∑ q ∈ P_ext, ∑ k : Fin 4, edgeKineticDefect U V (plaqEdge (spatialTorus3D L) q k) ≤
        4 * ∑ e ∈ plaqSetEdges P_ext, edgeKineticDefect U V e := by
    have hrew :
        ∑ q ∈ P_ext, ∑ k : Fin 4, edgeKineticDefect U V (plaqEdge (spatialTorus3D L) q k) =
          ∑ q ∈ P_ext, ∑ e ∈ plaqSetEdges P_ext,
            if e ∈ Finset.univ.image (plaqEdge (spatialTorus3D L) q) then
              edgeKineticDefect U V e else 0 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← Finset.sum_filter]
      have hfilt : (plaqSetEdges P_ext).filter (fun e => e ∈ Finset.univ.image (plaqEdge (spatialTorus3D L) q)) =
          Finset.univ.image (plaqEdge (spatialTorus3D L) q) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        rintro ⟨k, rfl⟩
        exact plaqEdge_mem_plaqSetEdges hq k
      rw [hfilt, Finset.sum_image (fun k₁ _ k₂ _ hk => plaqEdge_injective_of_two_le hL q hk)]
    rw [hrew, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have hcnt :
        ∑ q ∈ P_ext, (if e ∈ Finset.univ.image (plaqEdge (spatialTorus3D L) q) then
            edgeKineticDefect U V e else 0) =
          ((P_ext.filter fun q => e ∈ Finset.univ.image (plaqEdge (spatialTorus3D L) q)).card : ℝ) *
            edgeKineticDefect U V e := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hcnt]
    have hsub : P_ext.filter (fun q => e ∈ Finset.univ.image (plaqEdge (spatialTorus3D L) q)) ⊆
        incidentPlaqs e := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hq
      rcases hq.2 with ⟨k, rfl⟩
      exact mem_incidentPlaqs_of_plaqEdge q k
    have hcard : ((P_ext.filter fun q => e ∈ Finset.univ.image (plaqEdge (spatialTorus3D L) q)).card : ℝ) ≤ 4 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (incidentPlaqs_card_le e)
    exact mul_le_mul_of_nonneg_right hcard (edgeKineticDefect_nonneg U V e)
  linarith

end PlaqJumpInequality

-- ============================================================================
-- Section 2: Single-Edge Wilson Kinetic Moment & Localized Destination-Coupling
--            Comparison on `doobKernelK E`
-- ============================================================================

section SingleEdgeKineticMoment

/-- Numerator of the pure single-edge Haar-tilted Wilson kinetic moment on `SU(2)`. -/
def singleEdgeKineticNum (β : ℝ) : ℝ :=
  ∫ g : SU2Mat, (1 - halfReTr g) * Real.exp (β * halfReTr g) ∂su2Haar

/-- Denominator (single-link partition function) of the pure single-edge Wilson kinetic moment. -/
def singleEdgeKineticDen (β : ℝ) : ℝ :=
  ∫ g : SU2Mat, Real.exp (β * halfReTr g) ∂su2Haar

/-- Pure single-edge Haar-tilted Wilson kinetic mean on `SU(2)`:
    `E_{β}[1 - (1/2) Re Tr(g)] = (∫ (1 - halfReTr g) e^{β halfReTr g} dg) / (∫ e^{β halfReTr g} dg)`. -/
def singleEdgeKineticMean (β : ℝ) : ℝ :=
  singleEdgeKineticNum β / singleEdgeKineticDen β

lemma singleEdgeKineticNum_nonneg (β : ℝ) : 0 ≤ singleEdgeKineticNum β := by
  unfold singleEdgeKineticNum
  refine integral_nonneg fun g => mul_nonneg ?_ (Real.exp_pos _).le
  linarith [(halfReTr_mem_Icc g).2]

lemma singleEdgeKineticDen_pos (β : ℝ) : 0 < singleEdgeKineticDen β := by
  unfold singleEdgeKineticDen
  have hc : Continuous (fun g : SU2Mat => Real.exp (β * halfReTr g)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_halfReTr)
  have hlb : Real.exp (-|β|) ≤ ∫ g : SU2Mat, Real.exp (β * halfReTr g) ∂su2Haar := by
    have hconst : Real.exp (-|β|) = ∫ _g : SU2Mat, Real.exp (-|β|) ∂su2Haar := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hconst]
    refine integral_mono (integrable_const _) (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun g => Real.exp_le_exp.mpr ?_
    have hbd := halfReTr_mem_Icc g
    have habs : |β * halfReTr g| ≤ |β| := by
      rw [abs_mul]
      calc |β| * |halfReTr g| ≤ |β| * 1 :=
            mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hbd.1, hbd.2⟩) (abs_nonneg _)
        _ = |β| := mul_one _
    exact (abs_le.mp habs).1
  exact (Real.exp_pos _).trans_le hlb

lemma singleEdgeKineticMean_nonneg (β : ℝ) : 0 ≤ singleEdgeKineticMean β :=
  div_nonneg (singleEdgeKineticNum_nonneg β) (singleEdgeKineticDen_pos β).le

/-- Exact Weyl-integral identity for `singleEdgeKineticNum β`. -/
private lemma singleEdgeKineticNum_eq_weyl (β : ℝ) :
    singleEdgeKineticNum β =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        (1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 := by
  have hc : Continuous (fun x : ℝ => (1 - x) * Real.exp (β * x)) :=
    (continuous_const.sub continuous_id).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have h := su2Haar_integral_halfReTr_eq_su2WeylAvg hc
  simpa [singleEdgeKineticNum, SU2WeylCharacter.su2WeylAvg] using h

/-- Exact Weyl-integral identity for `singleEdgeKineticDen β`. -/
private lemma singleEdgeKineticDen_eq_weyl (β : ℝ) :
    singleEdgeKineticDen β =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 := by
  have hc : Continuous (fun x : ℝ => Real.exp (β * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have h := su2Haar_integral_halfReTr_eq_su2WeylAvg hc
  simpa [singleEdgeKineticDen, SU2WeylCharacter.su2WeylAvg] using h

/-- **Exact `O(1/β)` Upper Bound on the Pure Single-Edge Wilson Kinetic Moment:**
    For every `β > 0`, `singleEdgeKineticMean β ≤ 51 / β`.
    Proved directly from the Weyl `sin² θ` integral formula via integration by parts of
    `F(θ) = -exp(β cos θ) sin³ θ` on `[0, π]` (yielding the `3 / β` small-angle term)
    plus the elementary `[π/6, π/3]` denominator lower bound (yielding `48 / β` for `[π/2, π]`). -/
theorem singleEdgeKineticMean_le {β : ℝ} (hβ : 0 < β) :
    singleEdgeKineticMean β ≤ 51 / β := by
  set D : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 2
  set N : ℝ := ∫ θ in (0 : ℝ)..Real.pi,
    (1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2
  have h2pi_pos : 0 < 2 / Real.pi := by positivity
  have hD_pos : 0 < D := by
    have hden := singleEdgeKineticDen_pos β
    rw [singleEdgeKineticDen_eq_weyl] at hden
    exact pos_of_mul_pos_right hden h2pi_pos.le
  -- Step 1: Integration by parts for `F(θ) = -exp(β cos θ) sin³ θ` on `[0, π]`
  have hibp : β * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 4 ≤ 3 * D := by
    let F : ℝ → ℝ := fun θ => -(Real.exp (β * Real.cos θ) * Real.sin θ ^ 3)
    let f' : ℝ → ℝ := fun θ =>
      Real.exp (β * Real.cos θ) * (β * Real.sin θ ^ 4 - 3 * Real.cos θ * Real.sin θ ^ 2)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F (f' θ) θ := fun θ _ => by
      have h1 : HasDerivAt (fun t => Real.exp (β * Real.cos t))
          (Real.exp (β * Real.cos θ) * (β * -Real.sin θ)) θ :=
        ((Real.hasDerivAt_cos θ).const_mul β).exp
      have h2 : HasDerivAt (fun t => Real.sin t ^ 3) (3 * Real.sin θ ^ 2 * Real.cos θ) θ := by
        have hp := ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)).mul (Real.hasDerivAt_sin θ)
        refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
        · change Real.sin t ^ 3 = Real.sin t * Real.sin t * Real.sin t; ring
        · change (Real.cos θ * Real.sin θ + Real.sin θ * Real.cos θ) * Real.sin θ +
            (Real.sin θ * Real.sin θ) * Real.cos θ = 3 * Real.sin θ ^ 2 * Real.cos θ; ring
      have h3 := (h1.mul h2).neg
      exact h3.congr_deriv (by dsimp only [f']; ring)
    have hf'_cont : Continuous f' := by
      dsimp only [f']
      fun_prop
    have hftc : ∫ θ in (0 : ℝ)..Real.pi, f' θ = F Real.pi - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf'_cont.intervalIntegrable _ _)
    have hF0 : F 0 = 0 := by simp [F]
    have hFpi : F Real.pi = 0 := by simp [F]
    rw [hFpi, hF0, sub_self] at hftc
    have hsplit : ∫ θ in (0 : ℝ)..Real.pi, f' θ =
        β * (∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 4) -
        3 * (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) := by
      have hc1 : Continuous (fun θ => β * (Real.exp (β * Real.cos θ) * Real.sin θ ^ 4)) := by fun_prop
      have hc2 : Continuous (fun θ => 3 * (Real.cos θ * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2)) := by fun_prop
      have hcongr : ∫ θ in (0 : ℝ)..Real.pi, f' θ =
          ∫ θ in (0 : ℝ)..Real.pi,
            (β * (Real.exp (β * Real.cos θ) * Real.sin θ ^ 4) -
              3 * (Real.cos θ * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2)) :=
        intervalIntegral.integral_congr fun θ _ => by dsimp only [f']; ring
      rw [hcongr, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hcos_le : ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 ≤ D := by
      refine intervalIntegral.integral_mono_on Real.pi_pos.le
        ((by fun_prop : Continuous fun θ => Real.cos θ * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ => Real.exp (β * Real.cos θ) * Real.sin θ ^ 2).intervalIntegrable _ _)
        fun θ _ => ?_
      have h1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
      have hnn : 0 ≤ Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 := by positivity
      nlinarith
    linarith
  -- Step 2: Split `N` into `[0, π/2]` and `[π/2, π]`
  have hN_split : N =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) +
      (∫ θ in (Real.pi / 2)..Real.pi, (1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) := by
    have hc : Continuous (fun θ => (1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) := by fun_prop
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  -- Step 2a: `[0, π/2]` part ≤ `(3 / β) * D`
  have hN1 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 ≤ (3 / β) * D := by
    have hle1 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 ≤
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (β * Real.cos θ) * Real.sin θ ^ 4 := by
      refine intervalIntegral.integral_mono_on (by positivity)
        ((by fun_prop : Continuous fun θ => (1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ => Real.exp (β * Real.cos θ) * Real.sin θ ^ 4).intervalIntegrable _ _)
        fun θ hθ => ?_
      have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have h1mc_nn : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
      have hsin2 : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      have hle_sin2 : 1 - Real.cos θ ≤ Real.sin θ ^ 2 := by nlinarith
      have hnn : 0 ≤ Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 := by positivity
      calc (1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2
          = (1 - Real.cos θ) * (Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) := by ring
        _ ≤ Real.sin θ ^ 2 * (Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) :=
            mul_le_mul_of_nonneg_right hle_sin2 hnn
        _ = Real.exp (β * Real.cos θ) * Real.sin θ ^ 4 := by ring
    have hle2 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (β * Real.cos θ) * Real.sin θ ^ 4 ≤
        ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 4 := by
      have hc : Continuous (fun θ => Real.exp (β * Real.cos θ) * Real.sin θ ^ 4) := by fun_prop
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) (0 : ℝ) (Real.pi / 2))
        (hc.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
      have hnn2 : 0 ≤ ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 4 :=
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ => by positivity
      linarith
    have hdiv : ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 4 ≤ (3 / β) * D := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
      linarith
    linarith
  -- Step 2b: `[π/2, π]` part ≤ `π`
  have hN2 : ∫ θ in (Real.pi / 2)..Real.pi,
      (1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 ≤ Real.pi := by
    have hle : ∫ θ in (Real.pi / 2)..Real.pi,
          (1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 ≤
        ∫ _θ in (Real.pi / 2)..Real.pi, (2 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        ((by fun_prop : Continuous fun θ => (1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2).intervalIntegrable _ _)
        intervalIntegrable_const
        fun θ hθ => ?_
      have hcos_np : Real.cos θ ≤ 0 := by
        have h1 : Real.cos θ = -Real.cos (Real.pi - θ) := by rw [Real.cos_pi_sub]; ring
        have h2 : 0 ≤ Real.cos (Real.pi - θ) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
        linarith
      have hexp_le : Real.exp (β * Real.cos θ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le hcos_np)
      have h1mc : 1 - Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
      have h1mc_nn : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
      have hsin2 : Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
      calc (1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2
          ≤ (2 * 1) * 1 :=
            mul_le_mul (mul_le_mul h1mc hexp_le (Real.exp_pos _).le (by norm_num))
              hsin2 (sq_nonneg _) (by norm_num)
        _ = 2 := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  -- Step 3: Elementary lower bound `D ≥ (π / 24) * exp(β / 2) ≥ (π * β) / 48`
  have hD_lb : (Real.pi * β) / 48 ≤ D := by
    have hc : Continuous (fun θ => Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) := by fun_prop
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (0 : ℝ) (Real.pi / 6))
      (hc.intervalIntegrable (μ := volume) (Real.pi / 6) Real.pi)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (Real.pi / 6) (Real.pi / 3))
      (hc.intervalIntegrable (μ := volume) (Real.pi / 3) Real.pi)
    have hnn1 : 0 ≤ ∫ θ in (0 : ℝ)..(Real.pi / 6), Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity
    have hnn3 : 0 ≤ ∫ θ in (Real.pi / 3)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => by positivity
    have hmid : (Real.pi / 24) * Real.exp (β / 2) ≤
        ∫ θ in (Real.pi / 6)..(Real.pi / 3), Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 := by
      have hconst : (Real.pi / 24) * Real.exp (β / 2) =
          ∫ _θ in (Real.pi / 6)..(Real.pi / 3), Real.exp (β / 2) * (1 / 4 : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        intervalIntegrable_const (hc.intervalIntegrable _ _) fun θ hθ => ?_
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos θ := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ.2
      have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin θ := by
        rw [← Real.sin_pi_div_six]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩ hθ.1
      have hsin2_ge : (1 / 4 : ℝ) ≤ Real.sin θ ^ 2 := by nlinarith
      have hexp_ge : Real.exp (β / 2) ≤ Real.exp (β * Real.cos θ) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul hexp_ge hsin2_ge (by norm_num) (Real.exp_pos _).le
    have hexp_lin : β / 2 ≤ Real.exp (β / 2) := by linarith [Real.add_one_le_exp (β / 2)]
    have hpi_nn : 0 ≤ Real.pi / 24 := by positivity
    have h48 : (Real.pi * β) / 48 ≤ (Real.pi / 24) * Real.exp (β / 2) := by
      have h := mul_le_mul_of_nonneg_left hexp_lin hpi_nn
      linarith
    linarith
  have hN2_le : ∫ θ in (Real.pi / 2)..Real.pi,
      (1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 ≤ (48 / β) * D := by
    have hmul : Real.pi ≤ (48 / β) * ((Real.pi * β) / 48) := by
      have heq : (48 / β) * ((Real.pi * β) / 48) = Real.pi := by field_simp [hβ.ne']
      linarith
    have hmul2 : (48 / β) * ((Real.pi * β) / 48) ≤ (48 / β) * D :=
      mul_le_mul_of_nonneg_left hD_lb (by positivity)
    linarith
  -- Step 4: Combine
  unfold singleEdgeKineticMean
  rw [singleEdgeKineticNum_eq_weyl, singleEdgeKineticDen_eq_weyl,
    mul_div_mul_left _ _ h2pi_pos.ne', div_le_iff₀ hD_pos]
  change N ≤ (51 / β) * D
  have h51 : (3 / β) * D + (48 / β) * D = (51 / β) * D := by ring
  linarith

/-- Inversion invariance of `su2Haar`: `Measure.map Inv.inv su2Haar = su2Haar`. -/
lemma su2Haar_map_inv : Measure.map (fun g : SU2Mat => g⁻¹) su2Haar = su2Haar := by
  have hinv_meas : Measurable (fun g : SU2Mat => g⁻¹) := continuous_inv.measurable
  haveI : IsProbabilityMeasure (Measure.map (fun g : SU2Mat => g⁻¹) su2Haar) :=
    Measure.isProbabilityMeasure_map hinv_meas.aemeasurable
  haveI : (Measure.map (fun g : SU2Mat => g⁻¹) su2Haar).IsMulLeftInvariant := by
    constructor
    intro a
    have hL : Measurable (fun g : SU2Mat => a * g) := (continuous_const_mul a).measurable
    have hR : Measurable (fun g : SU2Mat => g * a⁻¹) := (continuous_mul_const a⁻¹).measurable
    rw [Measure.map_map hL hinv_meas]
    have hcomp : (fun g : SU2Mat => a * g) ∘ (fun g : SU2Mat => g⁻¹) =
        (fun g : SU2Mat => g⁻¹) ∘ (fun g : SU2Mat => g * a⁻¹) := by
      funext g; simp [mul_inv_rev]
    rw [hcomp, ← Measure.map_map hinv_meas hR, map_mul_right_eq_self su2Haar a⁻¹]
  exact su2Haar_unique (Measure.map (fun g : SU2Mat => g⁻¹) su2Haar)

/-- For any fixed `u : SU2Mat`, `g ↦ u * g⁻¹` preserves `su2Haar`. -/
lemma su2Haar_map_mul_inv (u : SU2Mat) :
    Measure.map (fun g : SU2Mat => u * g⁻¹) su2Haar = su2Haar := by
  have hcomp : (fun g : SU2Mat => u * g⁻¹) = (fun g : SU2Mat => u * g) ∘ (fun g : SU2Mat => g⁻¹) := rfl
  rw [hcomp, ← Measure.map_map (continuous_const_mul u).measurable continuous_inv.measurable,
    su2Haar_map_inv, map_mul_left_eq_self su2Haar u]

lemma integral_su2Haar_edgeKinetic_tilt (β : ℝ) (u : SU2Mat) :
    ∫ g : SU2Mat, (1 - halfReTr (u * g⁻¹)) * Real.exp (β * halfReTr (u * g⁻¹)) ∂su2Haar =
      singleEdgeKineticNum β := by
  have hmeas : Measurable (fun g : SU2Mat => u * g⁻¹) :=
    (continuous_const_mul u).measurable.comp continuous_inv.measurable
  have hf : Continuous (fun h : SU2Mat => (1 - halfReTr h) * Real.exp (β * halfReTr h)) :=
    (continuous_const.sub continuous_halfReTr).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_halfReTr))
  have h := integral_map hmeas.aemeasurable hf.aestronglyMeasurable (μ := su2Haar)
  rw [su2Haar_map_mul_inv u] at h
  exact h.symm

lemma integral_su2Haar_exp_tilt (β : ℝ) (u : SU2Mat) :
    ∫ g : SU2Mat, Real.exp (β * halfReTr (u * g⁻¹)) ∂su2Haar = singleEdgeKineticDen β := by
  have hmeas : Measurable (fun g : SU2Mat => u * g⁻¹) :=
    (continuous_const_mul u).measurable.comp continuous_inv.measurable
  have hf : Continuous (fun h : SU2Mat => Real.exp (β * halfReTr h)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_halfReTr)
  have h := integral_map hmeas.aemeasurable hf.aestronglyMeasurable (μ := su2Haar)
  rw [su2Haar_map_mul_inv u] at h
  exact h.symm

/-- Single-edge update of a spatial gauge configuration `V` at edge `e`. -/
def updateEdge (V : Cfg) (e : (spatialTorus3D L).Edge) (g : SU2Mat) : Cfg :=
  Function.update V e g

lemma measurable_updateEdge (e : (spatialTorus3D L).Edge) :
    Measurable (fun p : Cfg × SU2Mat => updateEdge p.1 e p.2) := by
  classical
  refine measurable_pi_lambda _ fun e' => ?_
  by_cases h : e' = e
  · subst h
    have : (fun p : Cfg × SU2Mat => updateEdge p.1 e' p.2 e') = fun p => p.2 := by
      ext p; simp [updateEdge]
    rw [this]; exact measurable_snd
  · have : (fun p : Cfg × SU2Mat => updateEdge p.1 e p.2 e') = fun p => p.1 e' := by
      ext p; simp [updateEdge, h]
    rw [this]; exact (measurable_pi_apply e').comp measurable_fst

/-- Exact single-edge fiber disintegration of `sliceHaar (spatialTorus3D L)`. -/
lemma integral_sliceHaar_updateEdge (e : (spatialTorus3D L).Edge)
    {F : Cfg → ℝ} (hF_meas : Measurable F) {M : ℝ} (hF_bd : ∀ V, |F V| ≤ M) :
    ∫ V, F V ∂(sliceHaar (spatialTorus3D L)) =
      ∫ V, (∫ g : SU2Mat, F (updateEdge V e g) ∂su2Haar) ∂(sliceHaar (spatialTorus3D L)) := by
  classical
  let φ : Cfg × SU2Mat → Cfg := fun p => updateEdge p.1 e p.2
  have hφ_meas : Measurable φ := measurable_updateEdge e
  have hmp : MeasurePreserving φ ((sliceHaar (spatialTorus3D L)).prod su2Haar)
      (sliceHaar (spatialTorus3D L)) := by
    refine ⟨hφ_meas, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hφ_meas (MeasurableSet.univ_pi hs)]
    let s1 : (spatialTorus3D L).Edge → Set SU2Mat := fun e' => if e' = e then Set.univ else s e'
    have hpre : φ ⁻¹' Set.univ.pi s = (Set.univ.pi s1) ×ˢ (s e) := by
      ext ⟨V, g⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, φ, updateEdge, s1]
      constructor
      · intro h
        refine ⟨fun e' => ?_, ?_⟩
        · by_cases he' : e' = e
          · simp [he']
          · simp only [he', ↓reduceIte]; have h1 := h e'; simpa [he'] using h1
        · have h1 := h e; simpa using h1
      · rintro ⟨h1, h2⟩ e'
        by_cases he' : e' = e
        · subst he'; simpa using h2
        · have h1e := h1 e'; simpa [he'] using h1e
    rw [hpre, Measure.prod_prod]
    dsimp only [sliceHaar]
    rw [Measure.pi_pi]
    have hprod_split :
        (∏ e' : (spatialTorus3D L).Edge, su2Haar (s1 e')) * su2Haar (s e) =
          ∏ e' : (spatialTorus3D L).Edge, su2Haar (s e') := by
      rw [← Finset.mul_prod_erase Finset.univ (fun e' => su2Haar (s1 e')) (Finset.mem_univ e),
        ← Finset.mul_prod_erase Finset.univ (fun e' => su2Haar (s e')) (Finset.mem_univ e)]
      have hs1e : su2Haar (s1 e) = 1 := by simp [s1, measure_univ]
      rw [hs1e, one_mul, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun e' he' => ?_
      have hne : e' ≠ e := (Finset.mem_erase.mp he').1
      simp [s1, hne]
    exact hprod_split
  have hint_prod : Integrable (fun p : Cfg × SU2Mat => F (φ p))
      ((sliceHaar (spatialTorus3D L)).prod su2Haar) :=
    Integrable.of_bound (hF_meas.comp hφ_meas).aestronglyMeasurable M
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hF_bd _)
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hφ_meas.aemeasurable hF_meas.aestronglyMeasurable, integral_prod _ hint_prod]

/-- Destination-coupling weight on edge `e` holding all `e' ≠ e` fixed at `V`:
    `destCouplingWeight E V e g = exp((β/2) * S_spatial(updateEdge V e g)) * E.ψ0 (updateEdge V e g)`. -/
def destCouplingWeight (E : PrincipalEigenpair (spatialTorus3D L) β)
    (V : Cfg) (e : (spatialTorus3D L).Edge) (g : SU2Mat) : ℝ :=
  Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D L) (updateEdge V e g)) *
    E.ψ0 (updateEdge V e g)

lemma destCouplingWeight_pos (E : PrincipalEigenpair (spatialTorus3D L) β)
    (V : Cfg) (e : (spatialTorus3D L).Edge) (g : SU2Mat) :
    0 < destCouplingWeight E V e g :=
  mul_pos (Real.exp_pos _) (E.ψ0_pos _)

/-- **Volume-Uniform Single-Edge Destination-Coupling Fiber Oscillation Bound:**
    Varying a single edge `e` changes at most `4` spatial plaquettes (`4 |β|` from `S_spatial`)
    and `E.ψ0` by at most `exp(6 |β|)` (`principalEigenpair_psi0_ratio_ge_of_agree_outside`),
    so `destCouplingWeight E V e g₁ ≤ exp(10 * |β|) * destCouplingWeight E V e g₂`
    uniformly in volume `L`, configuration `V`, and `g₁, g₂ ∈ SU(2)`. -/
theorem destCouplingWeight_ratio_le_exp_ten
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (V : Cfg) (e : (spatialTorus3D L).Edge) (g₁ g₂ : SU2Mat) :
    destCouplingWeight E V e g₁ ≤ Real.exp (10 * |β|) * destCouplingWeight E V e g₂ := by
  classical
  set V₁ := updateEdge V e g₁
  set V₂ := updateEdge V e g₂
  have hagree : ∀ e' ∉ ({e} : Finset (spatialTorus3D L).Edge), V₁ e' = V₂ e' := fun e' he' => by
    have hne : e' ≠ e := by simpa using he'
    simp [V₁, V₂, updateEdge, hne]
  have hagree_symm : ∀ e' ∉ ({e} : Finset (spatialTorus3D L).Edge), V₂ e' = V₁ e' := fun e' he' =>
    (hagree e' he').symm
  -- 1. Spatial action difference `≤ 8` ⇒ `(β / 2) * ΔS ≤ 4 * |β|`
  have hsp : |spatialWilsonAction (spatialTorus3D L) V₁ -
      spatialWilsonAction (spatialTorus3D L) V₂| ≤ 8 := by
    unfold spatialWilsonAction
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∑ p : (spatialTorus3D L).Plaq,
          (halfReTr (plaqHolonomy (spatialTorus3D L) V₁ p) -
            halfReTr (plaqHolonomy (spatialTorus3D L) V₂ p)) =
        ∑ p ∈ affectedPlaqs ({e} : Finset (spatialTorus3D L).Edge),
          (halfReTr (plaqHolonomy (spatialTorus3D L) V₁ p) -
            halfReTr (plaqHolonomy (spatialTorus3D L) V₂ p)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
      rw [plaqHolonomy_eq_of_agree_outside_affected hagree hp, sub_self]
    rw [hsplit]
    have hcard : ((affectedPlaqs ({e} : Finset (spatialTorus3D L).Edge)).card : ℝ) ≤ 4 := by
      have h := affectedPlaqs_card_le ({e} : Finset (spatialTorus3D L).Edge)
      simp only [Finset.card_singleton, mul_one] at h
      exact_mod_cast h
    calc |∑ p ∈ affectedPlaqs ({e} : Finset (spatialTorus3D L).Edge),
            (halfReTr (plaqHolonomy (spatialTorus3D L) V₁ p) -
              halfReTr (plaqHolonomy (spatialTorus3D L) V₂ p))|
        ≤ ∑ p ∈ affectedPlaqs ({e} : Finset (spatialTorus3D L).Edge),
            |halfReTr (plaqHolonomy (spatialTorus3D L) V₁ p) -
              halfReTr (plaqHolonomy (spatialTorus3D L) V₂ p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ affectedPlaqs ({e} : Finset (spatialTorus3D L).Edge), (2 : ℝ) :=
          Finset.sum_le_sum fun p _ => by
            have h1 := halfReTr_mem_Icc (plaqHolonomy (spatialTorus3D L) V₁ p)
            have h2 := halfReTr_mem_Icc (plaqHolonomy (spatialTorus3D L) V₂ p)
            rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      _ = 2 * ((affectedPlaqs ({e} : Finset (spatialTorus3D L).Edge)).card : ℝ) := by simp [mul_comm]
      _ ≤ 8 := by linarith
  have hsp_exp : Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D L) V₁) ≤
      Real.exp (4 * |β|) * Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D L) V₂) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have habs : |(β / 2) * (spatialWilsonAction (spatialTorus3D L) V₁ -
        spatialWilsonAction (spatialTorus3D L) V₂)| ≤ 4 * |β| := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |β| / 2 * |spatialWilsonAction (spatialTorus3D L) V₁ -
              spatialWilsonAction (spatialTorus3D L) V₂|
          ≤ |β| / 2 * 8 := mul_le_mul_of_nonneg_left hsp (by positivity)
        _ = 4 * |β| := by ring
    linarith [(abs_le.mp habs).2]
  -- 2. Eigenfunction fiber ratio `≤ exp(6 * |β|)`
  have hψ_ge := principalEigenpair_psi0_ratio_ge_of_agree_outside E ({e} : Finset _) V₁ V₂ hagree_symm
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hψ_ge
  have hψ_le : E.ψ0 V₁ ≤ Real.exp (6 * |β|) * E.ψ0 V₂ := by
    have hmul := mul_le_mul_of_nonneg_left hψ_ge (Real.exp_pos (6 * |β|)).le
    have hcancel : Real.exp (6 * |β|) * (Real.exp (-6 * |β|) * E.ψ0 V₁) = E.ψ0 V₁ := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    linarith
  -- 3. Combine `4 |β| + 6 |β| = 10 |β|`
  unfold destCouplingWeight
  have hexp10 : Real.exp (10 * |β|) = Real.exp (4 * |β|) * Real.exp (6 * |β|) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D L) V₁) * E.ψ0 V₁
      ≤ (Real.exp (4 * |β|) * Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D L) V₂)) *
        (Real.exp (6 * |β|) * E.ψ0 V₂) :=
        mul_le_mul hsp_exp hψ_le (E.ψ0_pos _).le (by positivity)
    _ = Real.exp (10 * |β|) *
        (Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D L) V₂) * E.ψ0 V₂) := by
        rw [hexp10]; ring

/-- 1-step Doob single-edge kinetic mean:
    `doobEdgeKineticMean E U e = ∫ V, edgeKineticDefect U V e ∂(doobKernelK E U)`. -/
def doobEdgeKineticMean (E : PrincipalEigenpair (spatialTorus3D L) β)
    (U : Cfg) (e : (spatialTorus3D L).Edge) : ℝ :=
  ∫ V, edgeKineticDefect U V e ∂(doobKernelK E U)

/-- `edgeKineticDefect U · e` packaged as a `BoundedMeasurableObs Cfg`. -/
def edgeKineticDefectObs (U : Cfg) (e : (spatialTorus3D L).Edge) : BoundedMeasurableObs Cfg where
  toFun V := edgeKineticDefect U V e
  measurable' := by
    unfold edgeKineticDefect
    exact measurable_const.sub (measurable_halfReTr.comp
      (measurable_const.mul (continuous_inv.measurable.comp (measurable_pi_apply e))))
  bounded' := ⟨2, fun V => by
    rw [abs_of_nonneg (edgeKineticDefect_nonneg U V e)]
    exact edgeKineticDefect_le_two U V e⟩

lemma doobEdgeKineticMean_eq_doobMarkovOp (E : PrincipalEigenpair (spatialTorus3D L) β)
    (U : Cfg) (e : (spatialTorus3D L).Edge) :
    doobEdgeKineticMean E U e = doobMarkovOp E (edgeKineticDefectObs U e) U :=
  integral_doobKernelK E (edgeKineticDefectObs U e) U

lemma doobEdgeKineticMean_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (U : Cfg) (e : (spatialTorus3D L).Edge) :
    0 ≤ doobEdgeKineticMean E U e :=
  integral_nonneg fun V => edgeKineticDefect_nonneg U V e

lemma doobEdgeKineticMean_le_two (E : PrincipalEigenpair (spatialTorus3D L) β)
    (U : Cfg) (e : (spatialTorus3D L).Edge) :
    doobEdgeKineticMean E U e ≤ 2 := by
  unfold doobEdgeKineticMean
  have h1 : ∫ _V : Cfg, (2 : ℝ) ∂(doobKernelK E U) = 2 := by
    rw [integral_const, probReal_univ, one_smul]
  rw [← h1]
  exact integral_mono ((edgeKineticDefectObs U e).integrable _) (integrable_const _)
    fun V => edgeKineticDefect_le_two U V e

/-- Exact factorization of `wilsonTransferKernel (spatialTorus3D L) β U (updateEdge V e g) * E.ψ0 (updateEdge V e g)`
    into a `g`-independent prefactor, the single-edge kinetic tilt `exp(β * halfReTr (U e * g⁻¹))`,
    and `destCouplingWeight E V e g`. -/
private lemma wilsonKernel_psi0_updateEdge_factor
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (U V : Cfg) (e : (spatialTorus3D L).Edge) (g : SU2Mat) :
    wilsonTransferKernel (spatialTorus3D L) β U (updateEdge V e g) * E.ψ0 (updateEdge V e g) =
      (Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D L) U) *
        Real.exp (β * ∑ e' ∈ Finset.univ.erase e, halfReTr (U e' * (V e')⁻¹))) *
      (Real.exp (β * halfReTr (U e * g⁻¹)) * destCouplingWeight E V e g) := by
  classical
  have hkin : interSliceKinetic (spatialTorus3D L) U (updateEdge V e g) =
      halfReTr (U e * g⁻¹) + ∑ e' ∈ Finset.univ.erase e, halfReTr (U e' * (V e')⁻¹) := by
    unfold interSliceKinetic
    rw [← Finset.add_sum_erase Finset.univ
      (fun e' => halfReTr (U e' * (updateEdge V e g e')⁻¹)) (Finset.mem_univ e)]
    congr 1
    · simp [updateEdge]
    · refine Finset.sum_congr rfl fun e' he' => ?_
      have hne : e' ≠ e := (Finset.mem_erase.mp he').1
      simp [updateEdge, hne]
  unfold wilsonTransferKernel destCouplingWeight
  rw [hkin, mul_add, Real.exp_add]
  ring

/-- **Sharp Conditional Single-Edge Fiber Comparison:**
    If the single-edge destination-coupling ratio conditional on `e' ≠ e` satisfies
    `∀ V g₁ g₂, destCouplingWeight E V e g₁ ≤ R * destCouplingWeight E V e g₂` (with `0 ≤ R`),
    then `doobEdgeKineticMean E U e ≤ R * singleEdgeKineticMean β`. -/
theorem doobEdgeKineticMean_le_of_destCoupling_ratio
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (U : Cfg) (e : (spatialTorus3D L).Edge) {R : ℝ}
    (hRatio : ∀ V : Cfg, ∀ g₁ g₂ : SU2Mat,
      destCouplingWeight E V e g₁ ≤ R * destCouplingWeight E V e g₂) :
    doobEdgeKineticMean E U e ≤ R * singleEdgeKineticMean β := by
  classical
  obtain ⟨Mψ, hMψ⟩ := E.ψ0.bounded'
  have hMψ0 : 0 ≤ Mψ := (abs_nonneg _).trans (hMψ (fun _ => 1))
  set MK := kernelCMax (spatialTorus3D L) |β|
  have hMK0 : 0 ≤ MK := (kernelCMax_pos _ _).le
  set F_num : Cfg → ℝ := fun V =>
    wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 V * edgeKineticDefect U V e)
  set F_den : Cfg → ℝ := fun V =>
    wilsonTransferKernel (spatialTorus3D L) β U V * E.ψ0 V
  have hF_num_meas : Measurable F_num :=
    (measurable_wilsonTransferKernel_comp (spatialTorus3D L) β measurable_const measurable_id).mul
      (E.ψ0.measurable'.mul (edgeKineticDefectObs U e).measurable')
  have hF_den_meas : Measurable F_den :=
    (measurable_wilsonTransferKernel_comp (spatialTorus3D L) β measurable_const measurable_id).mul
      E.ψ0.measurable'
  have hF_num_bd : ∀ V, |F_num V| ≤ MK * (Mψ * 2) := fun V => by
    dsimp only [F_num]
    rw [abs_mul, abs_mul, abs_of_pos (wilsonTransferKernel_pos _ _ _ _),
      abs_of_pos (E.ψ0_pos V), abs_of_nonneg (edgeKineticDefect_nonneg U V e)]
    exact mul_le_mul (wilsonTransferKernel_bounds_abs _ _ _ _).2
      (mul_le_mul ((le_abs_self _).trans (hMψ V)) (edgeKineticDefect_le_two U V e)
        (edgeKineticDefect_nonneg U V e) hMψ0)
      (mul_nonneg (E.ψ0_pos V).le (edgeKineticDefect_nonneg U V e)) hMK0
  have hF_den_bd : ∀ V, |F_den V| ≤ MK * Mψ := fun V => by
    dsimp only [F_den]
    rw [abs_mul, abs_of_pos (wilsonTransferKernel_pos _ _ _ _), abs_of_pos (E.ψ0_pos V)]
    exact mul_le_mul (wilsonTransferKernel_bounds_abs _ _ _ _).2
      ((le_abs_self _).trans (hMψ V)) (E.ψ0_pos V).le hMK0
  -- Express `doobEdgeKineticMean E U e = (∫ F_num) / (∫ F_den)`
  have heigU : ∫ V, F_den V ∂(sliceHaar (spatialTorus3D L)) = E.r0 * E.ψ0 U :=
    congrFun (congrArg BoundedMeasurableObs.toFun E.eigen) U
  have hdoob_eq : doobEdgeKineticMean E U e =
      (∫ V, F_num V ∂(sliceHaar (spatialTorus3D L))) / (E.r0 * E.ψ0 U) := by
    rw [doobEdgeKineticMean_eq_doobMarkovOp]
    change E.r0⁻¹ * (E.ψ0 U)⁻¹ * ∫ V, F_num V ∂(sliceHaar (spatialTorus3D L)) = _
    rw [div_eq_inv_mul, mul_inv]
  rw [hdoob_eq, div_le_iff₀ (mul_pos E.r0_pos (E.ψ0_pos U)), ← heigU]
  -- Disintegrate both numerator and denominator along edge `e`
  rw [integral_sliceHaar_updateEdge e hF_num_meas hF_num_bd,
      integral_sliceHaar_updateEdge e hF_den_meas hF_den_bd,
      ← integral_const_mul]
  have hint_L : Integrable (fun V => ∫ g : SU2Mat, F_num (updateEdge V e g) ∂su2Haar)
      (sliceHaar (spatialTorus3D L)) :=
    (Integrable.of_bound (hF_num_meas.comp (measurable_updateEdge e)).aestronglyMeasurable
      (MK * (Mψ * 2)) (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hF_num_bd _)).integral_prod_left
  have hint_R : Integrable (fun V => ∫ g : SU2Mat, F_den (updateEdge V e g) ∂su2Haar)
      (sliceHaar (spatialTorus3D L)) :=
    (Integrable.of_bound (hF_den_meas.comp (measurable_updateEdge e)).aestronglyMeasurable
      (MK * Mψ) (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hF_den_bd _)).integral_prod_left
  refine integral_mono hint_L (hint_R.const_mul _) fun V => ?_
  -- Fiber-wise inequality for fixed `V`
  set A_V : ℝ := Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D L) U) *
    Real.exp (β * ∑ e' ∈ Finset.univ.erase e, halfReTr (U e' * (V e')⁻¹))
  have hA_pos : 0 < A_V := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hnum_V : ∫ g : SU2Mat, F_num (updateEdge V e g) ∂su2Haar =
      A_V * ∫ g : SU2Mat, (1 - halfReTr (U e * g⁻¹)) * Real.exp (β * halfReTr (U e * g⁻¹)) *
        destCouplingWeight E V e g ∂su2Haar := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only [F_num]
    have hfac := wilsonKernel_psi0_updateEdge_factor E U V e g
    have hdef : edgeKineticDefect U (updateEdge V e g) e = 1 - halfReTr (U e * g⁻¹) := by
      simp [edgeKineticDefect, updateEdge]
    rw [hdef]
    calc wilsonTransferKernel (spatialTorus3D L) β U (updateEdge V e g) *
            (E.ψ0 (updateEdge V e g) * (1 - halfReTr (U e * g⁻¹)))
        = (wilsonTransferKernel (spatialTorus3D L) β U (updateEdge V e g) *
            E.ψ0 (updateEdge V e g)) * (1 - halfReTr (U e * g⁻¹)) := by ring
      _ = A_V * (Real.exp (β * halfReTr (U e * g⁻¹)) * destCouplingWeight E V e g) *
            (1 - halfReTr (U e * g⁻¹)) := by rw [hfac]
      _ = A_V * ((1 - halfReTr (U e * g⁻¹)) * Real.exp (β * halfReTr (U e * g⁻¹)) *
            destCouplingWeight E V e g) := by ring
  have hden_V : ∫ g : SU2Mat, F_den (updateEdge V e g) ∂su2Haar =
      A_V * ∫ g : SU2Mat, Real.exp (β * halfReTr (U e * g⁻¹)) *
        destCouplingWeight E V e g ∂su2Haar := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only [F_den]
    exact wilsonKernel_psi0_updateEdge_factor E U V e g
  rw [hnum_V, hden_V]
  have hfactor : R * singleEdgeKineticMean β *
        (A_V * ∫ g : SU2Mat, Real.exp (β * halfReTr (U e * g⁻¹)) *
          destCouplingWeight E V e g ∂su2Haar) =
      A_V * (R * singleEdgeKineticMean β *
        ∫ g : SU2Mat, Real.exp (β * halfReTr (U e * g⁻¹)) *
          destCouplingWeight E V e g ∂su2Haar) := by ring
  rw [hfactor]
  refine mul_le_mul_of_nonneg_left ?_ hA_pos.le
  -- Multiply by `singleEdgeKineticDen β > 0` and apply the 2-variable Fubini comparison
  have hden_pos : 0 < singleEdgeKineticDen β := singleEdgeKineticDen_pos β
  rw [singleEdgeKineticMean]
  have hdiv_rew :
      R * (singleEdgeKineticNum β / singleEdgeKineticDen β) *
          (∫ g : SU2Mat, Real.exp (β * halfReTr (U e * g⁻¹)) *
            destCouplingWeight E V e g ∂su2Haar) =
        (R * singleEdgeKineticNum β *
          ∫ g : SU2Mat, Real.exp (β * halfReTr (U e * g⁻¹)) *
            destCouplingWeight E V e g ∂su2Haar) / singleEdgeKineticDen β := by ring
  rw [hdiv_rew, le_div_iff₀ hden_pos]
  rw [← integral_su2Haar_exp_tilt β (U e), ← integral_su2Haar_edgeKinetic_tilt β (U e)]
  -- Compare `(∫ g₁, k₁(g₁) W(g₁)) * (∫ g₂, k₂(g₂)) ≤ R * (∫ g₂, k₂(g₂) W(g₂)) * (∫ g₁, k₁(g₁))`
  let k₁ : SU2Mat → ℝ := fun g => (1 - halfReTr (U e * g⁻¹)) * Real.exp (β * halfReTr (U e * g⁻¹))
  let k₂ : SU2Mat → ℝ := fun g => Real.exp (β * halfReTr (U e * g⁻¹))
  let W : SU2Mat → ℝ := fun g => destCouplingWeight E V e g
  have hk₁_nn : ∀ g, 0 ≤ k₁ g := fun g =>
    mul_nonneg (by linarith [(halfReTr_mem_Icc (U e * g⁻¹)).2]) (Real.exp_pos _).le
  have hk₂_nn : ∀ g, 0 ≤ k₂ g := fun g => (Real.exp_pos _).le
  have hW_meas : Measurable W := by
    unfold W destCouplingWeight
    have hupd : Measurable (fun g : SU2Mat => updateEdge V e g) :=
      (measurable_updateEdge e).comp (measurable_const.prodMk measurable_id)
    have hsp : Measurable (fun g : SU2Mat => spatialWilsonAction (spatialTorus3D L) (updateEdge V e g)) := by
      unfold spatialWilsonAction
      refine Finset.measurable_sum _ fun p _ => measurable_halfReTr.comp ?_
      unfold plaqHolonomy
      exact ((((measurable_pi_apply ((spatialTorus3D L).p0 p)).comp hupd).mul
        ((measurable_pi_apply ((spatialTorus3D L).p1 p)).comp hupd)).mul
        (continuous_inv.measurable.comp ((measurable_pi_apply ((spatialTorus3D L).p2 p)).comp hupd))).mul
        (continuous_inv.measurable.comp ((measurable_pi_apply ((spatialTorus3D L).p3 p)).comp hupd))
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul hsp)).mul (E.ψ0.measurable'.comp hupd)
  have hW_bd : ∃ MW, 0 ≤ MW ∧ ∀ g, |W g| ≤ MW := by
    refine ⟨Real.exp ((|β| / 2) * (Fintype.card (spatialTorus3D L).Plaq : ℝ)) * Mψ, by positivity, fun g => ?_⟩
    rw [abs_of_pos (destCouplingWeight_pos E V e g)]
    unfold destCouplingWeight
    have hsp_le : (β / 2) * spatialWilsonAction (spatialTorus3D L) (updateEdge V e g) ≤
        (|β| / 2) * (Fintype.card (spatialTorus3D L).Plaq : ℝ) := by
      have habs : |spatialWilsonAction (spatialTorus3D L) (updateEdge V e g)| ≤
          (Fintype.card (spatialTorus3D L).Plaq : ℝ) := by
        unfold spatialWilsonAction
        calc |∑ p : (spatialTorus3D L).Plaq, halfReTr (plaqHolonomy (spatialTorus3D L) (updateEdge V e g) p)|
            ≤ ∑ p : (spatialTorus3D L).Plaq, |halfReTr (plaqHolonomy (spatialTorus3D L) (updateEdge V e g) p)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p : (spatialTorus3D L).Plaq, (1 : ℝ) :=
              Finset.sum_le_sum fun p _ => abs_le.mpr (halfReTr_mem_Icc _)
          _ = (Fintype.card (spatialTorus3D L).Plaq : ℝ) := by simp
      have h1 : |(β / 2) * spatialWilsonAction (spatialTorus3D L) (updateEdge V e g)| ≤
          (|β| / 2) * (Fintype.card (spatialTorus3D L).Plaq : ℝ) := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left habs (by positivity)
      exact (abs_le.mp h1).2
    exact mul_le_mul (Real.exp_le_exp.mpr hsp_le) ((le_abs_self _).trans (hMψ _))
      (E.ψ0_pos _).le (Real.exp_pos _).le
  rcases hW_bd with ⟨MW, hMW0, hMW⟩
  have hk₁_cont : Continuous k₁ := by
    dsimp only [k₁]
    have hcomp : Continuous (fun g : SU2Mat => halfReTr (U e * g⁻¹)) :=
      continuous_halfReTr.comp ((continuous_const_mul (U e)).comp continuous_inv)
    exact (continuous_const.sub hcomp).mul (Real.continuous_exp.comp (continuous_const.mul hcomp))
  have hk₂_cont : Continuous k₂ := by
    dsimp only [k₂]
    have hcomp : Continuous (fun g : SU2Mat => halfReTr (U e * g⁻¹)) :=
      continuous_halfReTr.comp ((continuous_const_mul (U e)).comp continuous_inv)
    exact Real.continuous_exp.comp (continuous_const.mul hcomp)
  have hk₁_int : Integrable k₁ su2Haar :=
    hk₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk₂_int : Integrable k₂ su2Haar :=
    hk₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk₁W_int : Integrable (fun g => k₁ g * W g) su2Haar := by
    refine Integrable.of_bound (hk₁_cont.measurable.mul hW_meas).aestronglyMeasurable
      ((2 * Real.exp |β|) * MW) (Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk₁_nn g)]
    have hk1_le : k₁ g ≤ 2 * Real.exp |β| := by
      dsimp only [k₁]
      have h1 : 1 - halfReTr (U e * g⁻¹) ≤ 2 := by linarith [(halfReTr_mem_Icc (U e * g⁻¹)).1]
      have h2 : Real.exp (β * halfReTr (U e * g⁻¹)) ≤ Real.exp |β| := by
        refine Real.exp_le_exp.mpr ?_
        have hbd := halfReTr_mem_Icc (U e * g⁻¹)
        have ha : |β * halfReTr (U e * g⁻¹)| ≤ |β| := by
          rw [abs_mul]; calc |β| * |halfReTr (U e * g⁻¹)| ≤ |β| * 1 :=
            mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hbd.1, hbd.2⟩) (abs_nonneg _)
            _ = |β| := mul_one _
        exact (abs_le.mp ha).2
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
    exact mul_le_mul hk1_le (hMW g) (abs_nonneg _) (by positivity)
  have hk₂W_int : Integrable (fun g => k₂ g * W g) su2Haar := by
    refine Integrable.of_bound (hk₂_cont.measurable.mul hW_meas).aestronglyMeasurable
      (Real.exp |β| * MW) (Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk₂_nn g)]
    have hk2_le : k₂ g ≤ Real.exp |β| := by
      dsimp only [k₂]
      refine Real.exp_le_exp.mpr ?_
      have hbd := halfReTr_mem_Icc (U e * g⁻¹)
      have ha : |β * halfReTr (U e * g⁻¹)| ≤ |β| := by
        rw [abs_mul]; calc |β| * |halfReTr (U e * g⁻¹)| ≤ |β| * 1 :=
          mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hbd.1, hbd.2⟩) (abs_nonneg _)
          _ = |β| := mul_one _
      exact (abs_le.mp ha).2
    exact mul_le_mul hk2_le (hMW g) (abs_nonneg _) (by positivity)
  have hstep1 : (∫ g₁, k₁ g₁ * W g₁ ∂su2Haar) * (∫ g₂, k₂ g₂ ∂su2Haar) =
      ∫ g₁, (∫ g₂, k₁ g₁ * W g₁ * k₂ g₂ ∂su2Haar) ∂su2Haar := by
    have hin : ∀ g₁, ∫ g₂, k₁ g₁ * W g₁ * k₂ g₂ ∂su2Haar =
        (k₁ g₁ * W g₁) * ∫ g₂, k₂ g₂ ∂su2Haar := fun g₁ => by
      rw [integral_const_mul]
    simp_rw [hin, integral_mul_const]
  have hstep2 : R * (∫ g₁, k₁ g₁ ∂su2Haar) * (∫ g₂, k₂ g₂ * W g₂ ∂su2Haar) =
      ∫ g₁, (∫ g₂, R * k₁ g₁ * (k₂ g₂ * W g₂) ∂su2Haar) ∂su2Haar := by
    have hin : ∀ g₁, ∫ g₂, R * k₁ g₁ * (k₂ g₂ * W g₂) ∂su2Haar =
        (R * k₁ g₁) * ∫ g₂, k₂ g₂ * W g₂ ∂su2Haar := fun g₁ => by
      rw [integral_const_mul]
    simp_rw [hin, integral_mul_const, integral_const_mul]
  change (∫ g₁, k₁ g₁ * W g₁ ∂su2Haar) * (∫ g₂, k₂ g₂ ∂su2Haar) ≤
      R * (∫ g₁, k₁ g₁ ∂su2Haar) * (∫ g₂, k₂ g₂ * W g₂ ∂su2Haar)
  rw [hstep1, hstep2]
  have houter_L : Integrable (fun g₁ => ∫ g₂, k₁ g₁ * W g₁ * k₂ g₂ ∂su2Haar) su2Haar := by
    simp_rw [integral_const_mul]
    exact hk₁W_int.mul_const _
  have houter_R : Integrable (fun g₁ => ∫ g₂, R * k₁ g₁ * (k₂ g₂ * W g₂) ∂su2Haar) su2Haar := by
    simp_rw [integral_const_mul]
    exact (hk₁_int.const_mul R).mul_const _
  refine integral_mono houter_L houter_R fun g₁ => ?_
  refine integral_mono (hk₂_int.const_mul _) (hk₂W_int.const_mul _) fun g₂ => ?_
  have hrat := hRatio V g₁ g₂
  have hprod_nn : 0 ≤ k₁ g₁ * k₂ g₂ := mul_nonneg (hk₁_nn g₁) (hk₂_nn g₂)
  have hmul := mul_le_mul_of_nonneg_left hrat hprod_nn
  linarith

/-- **(a) Unconditional Volume-Uniform Baseline (Sharp `exp(10 * |β|)` Form):**
    Strictly independent of volume `L`, block count `m`, and configuration `U`. -/
theorem doobEdgeKineticMean_le_exp_ten
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (U : Cfg) (e : (spatialTorus3D L).Edge) :
    doobEdgeKineticMean E U e ≤ Real.exp (10 * |β|) * singleEdgeKineticMean β :=
  doobEdgeKineticMean_le_of_destCoupling_ratio E U e
    (fun V g₁ g₂ => destCouplingWeight_ratio_le_exp_ten E V e g₁ g₂)

/-- **(a') Unconditional Volume-Uniform Baseline (`exp(20 * |β|)` Form):**
    Immediate corollary of `doobEdgeKineticMean_le_exp_ten` since `10 * |β| ≤ 20 * |β|`. -/
theorem doobEdgeKineticMean_le_exp_twenty
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (U : Cfg) (e : (spatialTorus3D L).Edge) :
    doobEdgeKineticMean E U e ≤ Real.exp (20 * |β|) * singleEdgeKineticMean β := by
  have h := doobEdgeKineticMean_le_exp_ten E U e
  have hexp : Real.exp (10 * |β|) ≤ Real.exp (20 * |β|) :=
    Real.exp_le_exp.mpr (by linarith [abs_nonneg β])
  exact h.trans (mul_le_mul_of_nonneg_right hexp (singleEdgeKineticMean_nonneg β))

/-- **(b) Localized Tilt-Controlled Bound:**
    If the single-edge destination-coupling weight (conditional on `e' ≠ e`) has two-sided
    oscillation at most `C_tilt ≥ 1` around a reference value `W₀(V) > 0`
    (equivalently, ratio `≤ C_tilt²`), then for every `β > 0`:
      `doobEdgeKineticMean E U e ≤ C_tilt² * singleEdgeKineticMean β ≤ (C_tilt² * 51) / β`. -/
theorem doobEdgeKineticMean_le_of_destCoupling_tilt
    (E : PrincipalEigenpair (spatialTorus3D L) β) {β_pos : 0 < β}
    (U : Cfg) (e : (spatialTorus3D L).Edge) {C_tilt : ℝ}
    (hTilt : ∀ V : Cfg, ∀ g₁ g₂ : SU2Mat,
      destCouplingWeight E V e g₁ ≤ C_tilt ^ 2 * destCouplingWeight E V e g₂) :
    doobEdgeKineticMean E U e ≤ C_tilt ^ 2 * singleEdgeKineticMean β ∧
    doobEdgeKineticMean E U e ≤ (C_tilt ^ 2 * 51) / β := by
  have h1 := doobEdgeKineticMean_le_of_destCoupling_ratio E U e hTilt
  refine ⟨h1, ?_⟩
  have h2 := singleEdgeKineticMean_le β_pos
  have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg C_tilt)
  calc doobEdgeKineticMean E U e
      ≤ C_tilt ^ 2 * singleEdgeKineticMean β := h1
    _ ≤ C_tilt ^ 2 * (51 / β) := hmul
    _ = (C_tilt ^ 2 * 51) / β := by ring

end SingleEdgeKineticMoment

-- ============================================================================
-- Section 3: Exact `f²` & `P(f²)` Weighted Small-Jump Moment Bounds & Plug-In
--            to `SU2ThreeSliceWeightedIMSGradientBridge`
-- ============================================================================

section WeightedSmallJumpBounds

/-- 1-step `f²`-weighted single-edge kinetic defect restricted to `collarTransitionPair`.
    Note: `collarTransitionPair P_ext ε₁ ε₂ (U, V)` allows `U ∉ sliceBadSet P_ext ε₁`
    whenever `V ∈ sliceBadSet P_ext ε₁`. -/
def oneStepTransitionEdgeKinetic (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ)
    (f : BoundedMeasurableObs Cfg) (e : (spatialTorus3D L).Edge) : ℝ :=
  ∫ q, (f q.1) ^ 2 *
    (collarTransitionPair P_ext ε₁ ε₂).indicator (fun p => edgeKineticDefect p.1 p.2 e) q
    ∂(twoSliceLaw E)

/-- 2-step `f²`-weighted single-edge kinetic defect restricted to `collarTransitionPair`,
    with `f²` evaluated one slice earlier (`p.1.1`) and the jump on `(p.1.2, p.2)`. -/
def twoStepTransitionEdgeKinetic (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ)
    (f : BoundedMeasurableObs Cfg) (e : (spatialTorus3D L).Edge) : ℝ :=
  ∫ p, (f p.1.1) ^ 2 *
    (collarTransitionPair P_ext ε₁ ε₂).indicator (fun q => edgeKineticDefect q.1 q.2 e) (p.1.2, p.2)
    ∂(threeSliceLaw E)

/-- Helper: exact `groundStateMeasure E` representation of `∫ p, (f p.1.1)² * H (p.1.2, p.2) ∂μ₃`
    carrying `doobMarkovOp E (f * f)`. -/
private lemma integral_threeSliceLaw_f_sq_mul_snd_pair
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg)
    (H : BoundedMeasurableObs (Cfg × Cfg)) :
    ∫ p, (f p.1.1) ^ 2 * H (p.1.2, p.2) ∂(threeSliceLaw E) =
      ∫ U0, doobMarkovOp E (f * f) U0 * (∫ Up, H (U0, Up) ∂(doobKernelK E U0))
        ∂(groundStateMeasure E) := by
  let H3 : BoundedMeasurableObs Cfg3 :=
    { toFun := fun p => (f p.1.1) ^ 2 * H (p.1.2, p.2)
      measurable' :=
        ((f.measurable'.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
          (H.measurable'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      bounded' := by
        rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
        rcases H.nonneg_bound with ⟨MH, hMH0, hMH⟩
        refine ⟨Mf ^ 2 * MH, fun p => ?_⟩
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hf2 : (f p.1.1) ^ 2 ≤ Mf ^ 2 := by
          have h := hMf p.1.1; nlinarith [sq_abs (f p.1.1), abs_nonneg (f p.1.1)]
        exact mul_le_mul hf2 (hMH _) (abs_nonneg _) (sq_nonneg _) }
  change ∫ p, H3 p ∂(threeSliceLaw E) = _
  rw [integral_threeSliceLaw_eq_iterated E H3]
  let π := groundStateMeasure E
  let hmean : Cfg → ℝ := fun U0 => ∫ Up, H (U0, Up) ∂(doobKernelK E U0)
  have hinner : ∀ Um U0 : Cfg,
      ∫ Up, doobKernel E Um U0 * doobKernel E U0 Up * H3 ((Um, U0), Up) ∂π =
        doobKernel E Um U0 * (f Um) ^ 2 * hmean U0 := by
    intro Um U0
    have hrew : (fun Up : Cfg => doobKernel E Um U0 * doobKernel E U0 Up * H3 ((Um, U0), Up)) =
        fun Up => (doobKernel E Um U0 * (f Um) ^ 2) * (doobKernel E U0 Up * H (U0, Up)) := by
      funext Up
      change doobKernel E Um U0 * doobKernel E U0 Up * ((f Um) ^ 2 * H (U0, Up)) = _
      ring
    rw [hrew, integral_const_mul]
    congr 1
    let HU0 : BoundedMeasurableObs Cfg :=
      { toFun := fun Up => H (U0, Up)
        measurable' := H.measurable'.comp (measurable_const.prodMk measurable_id)
        bounded' := by
          rcases H.bounded' with ⟨MH, hMH⟩
          exact ⟨MH, fun Up => hMH (U0, Up)⟩ }
    have hK := integral_doobKernelK E HU0 U0
    rw [doobMarkovOp_eq_kernelOp] at hK
    exact hK.symm
  change ∫ Um, ∫ U0, ∫ Up, doobKernel E Um U0 * doobKernel E U0 Up * H3 ((Um, U0), Up) ∂π ∂π ∂π = _
  simp_rw [hinner]
  rcases (doobKernelBM E).nonneg_bound with ⟨MK, hMK0, hMK⟩
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  rcases H.nonneg_bound with ⟨MH, hMH0, hMH⟩
  have hmean_meas : Measurable hmean := by
    let Hk : BoundedMeasurableObs (Cfg × Cfg) :=
      { toFun := fun q => doobKernel E q.1 q.2 * H q
        measurable' := (doobKernelBM E).measurable'.mul H.measurable'
        bounded' := ⟨MK * MH, fun q => by
          rw [abs_mul]
          exact mul_le_mul (hMK q.1 q.2) (hMH q) (abs_nonneg _) hMK0⟩ }
    have heq : hmean = fun U0 => ∫ Up, Hk (U0, Up) ∂π := by
      funext U0
      let HU0 : BoundedMeasurableObs Cfg :=
        { toFun := fun Up => H (U0, Up)
          measurable' := H.measurable'.comp (measurable_const.prodMk measurable_id)
          bounded' := ⟨MH, fun Up => hMH (U0, Up)⟩ }
      have hK := integral_doobKernelK E HU0 U0
      rw [doobMarkovOp_eq_kernelOp] at hK
      exact hK
    rw [heq]
    exact StronglyMeasurable.measurable
      (StronglyMeasurable.integral_prod_right Hk.measurable'.stronglyMeasurable)
  have hmean_bd : ∀ U0, |hmean U0| ≤ MH := fun U0 => by
    dsimp only [hmean]
    calc |∫ Up, H (U0, Up) ∂(doobKernelK E U0)|
        ≤ ∫ Up, |H (U0, Up)| ∂(doobKernelK E U0) := abs_integral_le_integral_abs
      _ ≤ ∫ _Up, MH ∂(doobKernelK E U0) :=
          integral_mono (H.measurable'.comp (measurable_const.prodMk measurable_id) |>.abs |> fun hm =>
            Integrable.of_bound hm.aestronglyMeasurable MH
              (Eventually.of_forall fun Up => by rw [Real.norm_eq_abs, abs_abs]; exact hMH (U0, Up)))
            (integrable_const _) (fun Up => hMH (U0, Up))
      _ = MH := by rw [integral_const, probReal_univ, one_smul]
  have hswap :
      ∫ Um, (∫ U0, doobKernel E Um U0 * (f Um) ^ 2 * hmean U0 ∂π) ∂π =
        ∫ U0, (∫ Um, doobKernel E Um U0 * (f Um) ^ 2 * hmean U0 ∂π) ∂π := by
    refine integral_integral_swap ?_
    refine Integrable.of_bound
      ((((doobKernelBM E).measurable'.mul
        ((f.measurable'.comp measurable_fst).pow_const 2)).mul
          (hmean_meas.comp measurable_snd))).aestronglyMeasurable
      (MK * Mf ^ 2 * MH) (Eventually.of_forall fun q => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (f q.1))]
    have hf2 : (f q.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf q.1; nlinarith [sq_abs (f q.1), abs_nonneg (f q.1)]
    exact mul_le_mul (mul_le_mul (hMK q.1 q.2) hf2 (sq_nonneg _) hMK0)
      (hmean_bd q.2) (abs_nonneg _) (by positivity)
  rw [hswap]
  refine integral_congr_ae (Eventually.of_forall fun U0 => ?_)
  dsimp only
  have hrew : (fun Um : Cfg => doobKernel E Um U0 * (f Um) ^ 2 * hmean U0) =
      fun Um => (doobKernel E U0 Um * (f * f) Um) * hmean U0 := by
    funext Um
    rw [doobKernel_symm E Um U0]
    change _ = (doobKernel E U0 Um * (f Um * f Um)) * hmean U0
    ring
  rw [hrew, integral_mul_const, doobMarkovOp_eq_kernelOp]
  rfl

/-- **1-Step Small-Jump Reduction to `collarTransitionPair` Single-Edge Kinetic Defects:** -/
theorem oneStepSmallJumpMoment_le_eight_sum_plaq_edges
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (f : BoundedMeasurableObs Cfg) :
    oneStepSmallJumpMoment E P_ext ε₁ ε₂ δ f ≤
      8 * ∑ q ∈ P_ext, ∑ k : Fin 4,
        oneStepTransitionEdgeKinetic E P_ext ε₁ ε₂ f (plaqEdge (spatialTorus3D L) q k) := by
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  have hi_L : Integrable (fun q : Cfg × Cfg =>
      (f q.1) ^ 2 * (smallJumpPair P_ext ε₁ ε₂ δ).indicator
        (fun p => (maxPlaqDefect P_ext p.2 - maxPlaqDefect P_ext p.1) ^ 2) q) (twoSliceLaw E) := by
    have hm : Measurable (fun q : Cfg × Cfg =>
        (f q.1) ^ 2 * (smallJumpPair P_ext ε₁ ε₂ δ).indicator
          (fun p => (maxPlaqDefect P_ext p.2 - maxPlaqDefect P_ext p.1) ^ 2) q) :=
      ((f.measurable'.comp measurable_fst).pow_const 2).mul
        (((((measurable_maxPlaqDefect P_ext).comp measurable_snd).sub
          ((measurable_maxPlaqDefect P_ext).comp measurable_fst)).pow_const 2).indicator
          (measurableSet_smallJumpPair P_ext ε₁ ε₂ δ))
    refine Integrable.of_bound hm.aestronglyMeasurable (Mf ^ 2 * 4) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))]
    have hf2 : (f q.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf q.1; nlinarith [sq_abs (f q.1), abs_nonneg (f q.1)]
    have hΔ2 : (smallJumpPair P_ext ε₁ ε₂ δ).indicator
        (fun p => (maxPlaqDefect P_ext p.2 - maxPlaqDefect P_ext p.1) ^ 2) q ≤ 4 := by
      by_cases hq : q ∈ smallJumpPair P_ext ε₁ ε₂ δ
      · rw [Set.indicator_of_mem hq]
        have h1 := maxPlaqDefect_nonneg P_ext q.1
        have h2 := maxPlaqDefect_le_two P_ext q.1
        have h3 := maxPlaqDefect_nonneg P_ext q.2
        have h4 := maxPlaqDefect_le_two P_ext q.2
        nlinarith
      · rw [Set.indicator_of_notMem hq]; norm_num
    exact mul_le_mul hf2 hΔ2 (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) (sq_nonneg _)
  have hi_e : ∀ e : (spatialTorus3D L).Edge, Integrable (fun q : Cfg × Cfg =>
      (f q.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
        (fun p => edgeKineticDefect p.1 p.2 e) q) (twoSliceLaw E) := fun e => by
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
  unfold oneStepSmallJumpMoment oneStepTransitionEdgeKinetic
  have hR_eq :
      8 * ∑ q ∈ P_ext, ∑ k : Fin 4,
          ∫ p, (f p.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
            (fun r => edgeKineticDefect r.1 r.2 (plaqEdge (spatialTorus3D L) q k)) p ∂(twoSliceLaw E) =
        ∫ p, 8 * ∑ q ∈ P_ext, ∑ k : Fin 4,
          (f p.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
            (fun r => edgeKineticDefect r.1 r.2 (plaqEdge (spatialTorus3D L) q k)) p ∂(twoSliceLaw E) := by
    have h1 : ∀ q ∈ P_ext,
        ∑ k : Fin 4, ∫ p, (f p.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
            (fun r => edgeKineticDefect r.1 r.2 (plaqEdge (spatialTorus3D L) q k)) p ∂(twoSliceLaw E) =
          ∫ p, ∑ k : Fin 4, (f p.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
            (fun r => edgeKineticDefect r.1 r.2 (plaqEdge (spatialTorus3D L) q k)) p ∂(twoSliceLaw E) :=
      fun q _ => (integral_finsetSum Finset.univ fun k _ => hi_e _).symm
    rw [Finset.sum_congr rfl h1,
      ← integral_finsetSum P_ext fun q _ => integrable_finsetSum Finset.univ fun k _ => hi_e _,
      ← integral_const_mul]
  rw [hR_eq]
  refine integral_mono hi_L
    ((integrable_finsetSum P_ext fun q _ => integrable_finsetSum Finset.univ fun k _ => hi_e _).const_mul 8)
    fun p => ?_
  by_cases hp : p ∈ smallJumpPair P_ext ε₁ ε₂ δ
  · have htr : p ∈ collarTransitionPair P_ext ε₁ ε₂ := hp.1
    rw [Set.indicator_of_mem hp]
    have hpt := maxPlaqDefect_sub_sq_le_eight_sum_plaq_edges P_ext p.1 p.2
    have hmul := mul_le_mul_of_nonneg_left hpt (sq_nonneg (f p.1))
    have hrew :
        8 * ∑ q ∈ P_ext, ∑ k : Fin 4,
            (f p.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
              (fun r => edgeKineticDefect r.1 r.2 (plaqEdge (spatialTorus3D L) q k)) p =
          (f p.1) ^ 2 * (8 * ∑ q ∈ P_ext, ∑ k : Fin 4,
            edgeKineticDefect p.1 p.2 (plaqEdge (spatialTorus3D L) q k)) := by
      simp_rw [Set.indicator_of_mem htr, ← Finset.mul_sum]
      ring
    linarith
  · rw [Set.indicator_of_notMem hp, mul_zero]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun r _ => edgeKineticDefect_nonneg r.1 r.2 _) _))

/-- **2-Step Small-Jump Reduction to `collarTransitionPair` Single-Edge Kinetic Defects:** -/
theorem twoStepSmallJumpMoment_le_eight_sum_plaq_edges
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (f : BoundedMeasurableObs Cfg) :
    twoStepSmallJumpMoment E P_ext ε₁ ε₂ δ f ≤
      8 * ∑ q ∈ P_ext, ∑ k : Fin 4,
        twoStepTransitionEdgeKinetic E P_ext ε₁ ε₂ f (plaqEdge (spatialTorus3D L) q k) := by
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  have hproj : Measurable (fun p : Cfg3 => (p.1.2, p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hi_L : Integrable (fun p : Cfg3 =>
      (f p.1.1) ^ 2 * (smallJumpPair P_ext ε₁ ε₂ δ).indicator
        (fun q => (maxPlaqDefect P_ext q.2 - maxPlaqDefect P_ext q.1) ^ 2) (p.1.2, p.2))
      (threeSliceLaw E) := by
    have hm : Measurable (fun p : Cfg3 =>
        (f p.1.1) ^ 2 * (smallJumpPair P_ext ε₁ ε₂ δ).indicator
          (fun q => (maxPlaqDefect P_ext q.2 - maxPlaqDefect P_ext q.1) ^ 2) (p.1.2, p.2)) :=
      ((f.measurable'.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
        ((((((measurable_maxPlaqDefect P_ext).comp measurable_snd).sub
          ((measurable_maxPlaqDefect P_ext).comp measurable_fst)).pow_const 2).indicator
          (measurableSet_smallJumpPair P_ext ε₁ ε₂ δ)).comp hproj)
    refine Integrable.of_bound hm.aestronglyMeasurable (Mf ^ 2 * 4) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))]
    have hf2 : (f p.1.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf p.1.1; nlinarith [sq_abs (f p.1.1), abs_nonneg (f p.1.1)]
    have hΔ2 : (smallJumpPair P_ext ε₁ ε₂ δ).indicator
        (fun q => (maxPlaqDefect P_ext q.2 - maxPlaqDefect P_ext q.1) ^ 2) (p.1.2, p.2) ≤ 4 := by
      by_cases hq : (p.1.2, p.2) ∈ smallJumpPair P_ext ε₁ ε₂ δ
      · rw [Set.indicator_of_mem hq]
        have h1 := maxPlaqDefect_nonneg P_ext p.1.2
        have h2 := maxPlaqDefect_le_two P_ext p.1.2
        have h3 := maxPlaqDefect_nonneg P_ext p.2
        have h4 := maxPlaqDefect_le_two P_ext p.2
        nlinarith
      · rw [Set.indicator_of_notMem hq]; norm_num
    exact mul_le_mul hf2 hΔ2 (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) (sq_nonneg _)
  have hi_e : ∀ e : (spatialTorus3D L).Edge, Integrable (fun p : Cfg3 =>
      (f p.1.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
        (fun q => edgeKineticDefect q.1 q.2 e) (p.1.2, p.2)) (threeSliceLaw E) := fun e => by
    have hm : Measurable (fun p : Cfg3 =>
        (f p.1.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
          (fun q => edgeKineticDefect q.1 q.2 e) (p.1.2, p.2)) :=
      ((f.measurable'.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
        (((measurable_edgeKineticDefect e).indicator (measurableSet_collarTransitionPair P_ext ε₁ ε₂)).comp hproj)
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
  unfold twoStepSmallJumpMoment twoStepTransitionEdgeKinetic
  have hR_eq :
      8 * ∑ q ∈ P_ext, ∑ k : Fin 4,
          ∫ p, (f p.1.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
            (fun r => edgeKineticDefect r.1 r.2 (plaqEdge (spatialTorus3D L) q k)) (p.1.2, p.2)
            ∂(threeSliceLaw E) =
        ∫ p, 8 * ∑ q ∈ P_ext, ∑ k : Fin 4,
          (f p.1.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
            (fun r => edgeKineticDefect r.1 r.2 (plaqEdge (spatialTorus3D L) q k)) (p.1.2, p.2)
            ∂(threeSliceLaw E) := by
    have h1 : ∀ q ∈ P_ext,
        ∑ k : Fin 4, ∫ p, (f p.1.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
            (fun r => edgeKineticDefect r.1 r.2 (plaqEdge (spatialTorus3D L) q k)) (p.1.2, p.2)
            ∂(threeSliceLaw E) =
          ∫ p, ∑ k : Fin 4, (f p.1.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
            (fun r => edgeKineticDefect r.1 r.2 (plaqEdge (spatialTorus3D L) q k)) (p.1.2, p.2)
            ∂(threeSliceLaw E) :=
      fun q _ => (integral_finsetSum Finset.univ fun k _ => hi_e _).symm
    rw [Finset.sum_congr rfl h1,
      ← integral_finsetSum P_ext fun q _ => integrable_finsetSum Finset.univ fun k _ => hi_e _,
      ← integral_const_mul]
  rw [hR_eq]
  refine integral_mono hi_L
    ((integrable_finsetSum P_ext fun q _ => integrable_finsetSum Finset.univ fun k _ => hi_e _).const_mul 8)
    fun p => ?_
  by_cases hp : (p.1.2, p.2) ∈ smallJumpPair P_ext ε₁ ε₂ δ
  · have htr : (p.1.2, p.2) ∈ collarTransitionPair P_ext ε₁ ε₂ := hp.1
    rw [Set.indicator_of_mem hp]
    have hpt := maxPlaqDefect_sub_sq_le_eight_sum_plaq_edges P_ext p.1.2 p.2
    have hmul := mul_le_mul_of_nonneg_left hpt (sq_nonneg (f p.1.1))
    have hrew :
        8 * ∑ q ∈ P_ext, ∑ k : Fin 4,
            (f p.1.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
              (fun r => edgeKineticDefect r.1 r.2 (plaqEdge (spatialTorus3D L) q k)) (p.1.2, p.2) =
          (f p.1.1) ^ 2 * (8 * ∑ q ∈ P_ext, ∑ k : Fin 4,
            edgeKineticDefect p.1.2 p.2 (plaqEdge (spatialTorus3D L) q k)) := by
      simp_rw [Set.indicator_of_mem htr, ← Finset.mul_sum]
      ring
    linarith
  · rw [Set.indicator_of_notMem hp, mul_zero]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun r _ => edgeKineticDefect_nonneg r.1 r.2 _) _))

/-- Single-edge kinetic defect bounded-measurable pair observable. -/
private def edgeKineticPairObs (e : (spatialTorus3D L).Edge) : BoundedMeasurableObs (Cfg × Cfg) where
  toFun p := edgeKineticDefect p.1 p.2 e
  measurable' := measurable_edgeKineticDefect e
  bounded' := ⟨2, fun p => by
    rw [abs_of_nonneg (edgeKineticDefect_nonneg p.1 p.2 e)]
    exact edgeKineticDefect_le_two p.1 p.2 e⟩

/-- Global upper bound on `oneStepTransitionEdgeKinetic` from a uniform `doobEdgeKineticMean` bound. -/
lemma oneStepTransitionEdgeKinetic_le_global
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ)
    (f : BoundedMeasurableObs Cfg) (e : (spatialTorus3D L).Edge)
    {K_edge : ℝ} (hK : ∀ U : Cfg, doobEdgeKineticMean E U e ≤ K_edge) :
    oneStepTransitionEdgeKinetic E P_ext ε₁ ε₂ f e ≤
      K_edge * l2NormSq (groundStateMeasure E) f := by
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  have h1 : oneStepTransitionEdgeKinetic E P_ext ε₁ ε₂ f e ≤
      ∫ q, (f q.1) ^ 2 * edgeKineticDefect q.1 q.2 e ∂(twoSliceLaw E) := by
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
  have h2 : ∫ q, (f q.1) ^ 2 * edgeKineticDefect q.1 q.2 e ∂(twoSliceLaw E) =
      ∫ U, (f U) ^ 2 * doobEdgeKineticMean E U e ∂(groundStateMeasure E) := by
    have hi2 : Integrable (fun q : Cfg × Cfg => (f q.1) ^ 2 * edgeKineticDefect q.1 q.2 e)
        (twoSliceLaw E) := by
      refine Integrable.of_bound
        (((f.measurable'.comp measurable_fst).pow_const 2).mul (measurable_edgeKineticDefect e)).aestronglyMeasurable
        (Mf ^ 2 * 2) (Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (edgeKineticDefect_nonneg _ _ _))]
      have hf2 : (f q.1) ^ 2 ≤ Mf ^ 2 := by
        have h := hMf q.1; nlinarith [sq_abs (f q.1), abs_nonneg (f q.1)]
      exact mul_le_mul hf2 (edgeKineticDefect_le_two _ _ _) (edgeKineticDefect_nonneg _ _ _) (sq_nonneg _)
    unfold twoSliceLaw
    rw [Measure.integral_compProd hi2]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [integral_const_mul]
    rfl
  have h3 : ∫ U, (f U) ^ 2 * doobEdgeKineticMean E U e ∂(groundStateMeasure E) ≤
      K_edge * l2NormSq (groundStateMeasure E) f := by
    have hi_L : Integrable (fun U => (f U) ^ 2 * doobEdgeKineticMean E U e) (groundStateMeasure E) := by
      have hi2 : Integrable (fun q : Cfg × Cfg => (f q.1) ^ 2 * edgeKineticDefect q.1 q.2 e)
          (twoSliceLaw E) := by
        refine Integrable.of_bound
          (((f.measurable'.comp measurable_fst).pow_const 2).mul (measurable_edgeKineticDefect e)).aestronglyMeasurable
          (Mf ^ 2 * 2) (Eventually.of_forall fun q => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (edgeKineticDefect_nonneg _ _ _))]
        have hf2 : (f q.1) ^ 2 ≤ Mf ^ 2 := by
          have h := hMf q.1; nlinarith [sq_abs (f q.1), abs_nonneg (f q.1)]
        exact mul_le_mul hf2 (edgeKineticDefect_le_two _ _ _) (edgeKineticDefect_nonneg _ _ _) (sq_nonneg _)
      have hcomp := hi2.integral_compProd
      refine hcomp.congr (Eventually.of_forall fun U => ?_)
      change ∫ y, (f U) ^ 2 * edgeKineticDefect U y e ∂(doobKernelK E U) = _
      rw [integral_const_mul]; rfl
    have hi_f2 : Integrable (fun U => (f U) ^ 2) (groundStateMeasure E) :=
      ((f * f).integrable _).congr (Eventually.of_forall fun U => by change f U * f U = (f U) ^ 2; ring)
    have hR : K_edge * l2NormSq (groundStateMeasure E) f =
        ∫ U, (f U) ^ 2 * K_edge ∂(groundStateMeasure E) := by
      unfold l2NormSq
      rw [integral_mul_const, mul_comm]
    rw [hR]
    exact integral_mono hi_L (hi_f2.mul_const K_edge) fun U =>
      mul_le_mul_of_nonneg_left (hK U) (sq_nonneg _)
  linarith

/-- Global upper bound on `twoStepTransitionEdgeKinetic` using `integral_doobMarkovOp_sq_eq_l2NormSq`. -/
lemma twoStepTransitionEdgeKinetic_le_global
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ)
    (f : BoundedMeasurableObs Cfg) (e : (spatialTorus3D L).Edge)
    {K_edge : ℝ} (hK : ∀ U : Cfg, doobEdgeKineticMean E U e ≤ K_edge) :
    twoStepTransitionEdgeKinetic E P_ext ε₁ ε₂ f e ≤
      K_edge * l2NormSq (groundStateMeasure E) f := by
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  have hproj : Measurable (fun p : Cfg3 => (p.1.2, p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h1 : twoStepTransitionEdgeKinetic E P_ext ε₁ ε₂ f e ≤
      ∫ p, (f p.1.1) ^ 2 * edgeKineticPairObs e (p.1.2, p.2) ∂(threeSliceLaw E) := by
    unfold twoStepTransitionEdgeKinetic
    have hi1 : Integrable (fun p : Cfg3 =>
        (f p.1.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
          (fun q => edgeKineticDefect q.1 q.2 e) (p.1.2, p.2)) (threeSliceLaw E) := by
      have hm : Measurable (fun p : Cfg3 =>
          (f p.1.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
            (fun q => edgeKineticDefect q.1 q.2 e) (p.1.2, p.2)) :=
        ((f.measurable'.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
          (((measurable_edgeKineticDefect e).indicator (measurableSet_collarTransitionPair P_ext ε₁ ε₂)).comp hproj)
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
    have hi2 : Integrable (fun p : Cfg3 => (f p.1.1) ^ 2 * edgeKineticPairObs e (p.1.2, p.2))
        (threeSliceLaw E) := by
      refine Integrable.of_bound
        (((f.measurable'.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
          ((edgeKineticPairObs e).measurable'.comp hproj)).aestronglyMeasurable
        (Mf ^ 2 * 2) (Eventually.of_forall fun p => ?_)
      change ‖(f p.1.1) ^ 2 * edgeKineticDefect p.1.2 p.2 e‖ ≤ Mf ^ 2 * 2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (edgeKineticDefect_nonneg _ _ _))]
      have hf2 : (f p.1.1) ^ 2 ≤ Mf ^ 2 := by
        have h := hMf p.1.1; nlinarith [sq_abs (f p.1.1), abs_nonneg (f p.1.1)]
      exact mul_le_mul hf2 (edgeKineticDefect_le_two _ _ _) (edgeKineticDefect_nonneg _ _ _) (sq_nonneg _)
    refine integral_mono hi1 hi2 fun p => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    by_cases hq : (p.1.2, p.2) ∈ collarTransitionPair P_ext ε₁ ε₂
    · rw [Set.indicator_of_mem hq]; rfl
    · rw [Set.indicator_of_notMem hq]; exact edgeKineticDefect_nonneg _ _ _
  have h2 := integral_threeSliceLaw_f_sq_mul_snd_pair E f (edgeKineticPairObs e)
  have hPf_nn : ∀ U, 0 ≤ doobMarkovOp E (f * f) U := fun U => by
    rw [← integral_doobKernelK]
    exact integral_nonneg fun V => mul_self_nonneg (f V)
  have h3 : ∫ U0, doobMarkovOp E (f * f) U0 * doobEdgeKineticMean E U0 e ∂(groundStateMeasure E) ≤
      K_edge * l2NormSq (groundStateMeasure E) f := by
    have hR : K_edge * l2NormSq (groundStateMeasure E) f =
        ∫ U0, doobMarkovOp E (f * f) U0 * K_edge ∂(groundStateMeasure E) := by
      rw [← integral_doobMarkovOp_sq_eq_l2NormSq E f, integral_mul_const, mul_comm]
    rw [hR]
    have hi_L : Integrable (fun U0 => doobMarkovOp E (f * f) U0 * doobEdgeKineticMean E U0 e)
        (groundStateMeasure E) := by
      have hmeas_mean : Measurable (fun U0 => doobEdgeKineticMean E U0 e) := by
        have heq : (fun U0 => doobEdgeKineticMean E U0 e) =
            fun U0 => ∫ Up, doobKernel E U0 Up * edgeKineticDefect U0 Up e ∂(groundStateMeasure E) := by
          funext U0
          rw [doobEdgeKineticMean_eq_doobMarkovOp, doobMarkovOp_eq_kernelOp]; rfl
        rw [heq]
        exact StronglyMeasurable.measurable
          (StronglyMeasurable.integral_prod_right
            ((doobKernelBM E).measurable'.mul (measurable_edgeKineticDefect e)).stronglyMeasurable)
      rcases (doobMarkovOp E (f * f)).nonneg_bound with ⟨MP, _, hMP⟩
      refine Integrable.of_bound
        ((doobMarkovOp E (f * f)).measurable'.mul hmeas_mean).aestronglyMeasurable
        (MP * 2) (Eventually.of_forall fun U0 => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hPf_nn U0),
        abs_of_nonneg (doobEdgeKineticMean_nonneg E U0 e)]
      exact mul_le_mul ((le_abs_self _).trans (hMP U0)) (doobEdgeKineticMean_le_two E U0 e)
        (doobEdgeKineticMean_nonneg E U0 e) (by linarith [hMP U0, abs_nonneg (doobMarkovOp E (f * f) U0)])
    exact integral_mono hi_L (((doobMarkovOp E (f * f)).integrable _).mul_const K_edge) fun U0 =>
      mul_le_mul_of_nonneg_left (hK U0) (hPf_nn U0)
  have h2' : ∫ p, (f p.1.1) ^ 2 * edgeKineticPairObs e (p.1.2, p.2) ∂(threeSliceLaw E) =
      ∫ U0, doobMarkovOp E (f * f) U0 * doobEdgeKineticMean E U0 e ∂(groundStateMeasure E) := h2
  linarith

/-- **Section 3 Global-Weight Small-Jump Bound:**
    If `∀ U, ∀ e ∈ plaqSetEdges P_ext, doobEdgeKineticMean E U e ≤ K_edge`, then:
    - `oneStepSmallJumpMoment ≤ 32 * |P_ext| * K_edge * ‖f‖₂²`,
    - `twoStepSmallJumpMoment ≤ 32 * |P_ext| * K_edge * ‖f‖₂²`,
    - `weightedSmallJumpMoment ≤ 16 * |P_ext| * K_edge * ‖f‖₂²`. -/
theorem weightedSmallJumpMoment_le_of_edgeKinetic_bound
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ δ : ℝ)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    {K_edge : ℝ} (hK : ∀ U : Cfg, ∀ e ∈ plaqSetEdges P_ext, doobEdgeKineticMean E U e ≤ K_edge) :
    oneStepSmallJumpMoment E P_ext ε₁ ε₂ δ f ≤
      32 * (P_ext.card : ℝ) * K_edge * l2NormSq (groundStateMeasure E) f ∧
    twoStepSmallJumpMoment E P_ext ε₁ ε₂ δ f ≤
      32 * (P_ext.card : ℝ) * K_edge * l2NormSq (groundStateMeasure E) f ∧
    weightedSmallJumpMoment E P_ext ε₁ ε₂ δ f r ≤
      16 * (P_ext.card : ℝ) * K_edge * l2NormSq (groundStateMeasure E) f := by
  have h1 : oneStepSmallJumpMoment E P_ext ε₁ ε₂ δ f ≤
      32 * (P_ext.card : ℝ) * K_edge * l2NormSq (groundStateMeasure E) f := by
    calc oneStepSmallJumpMoment E P_ext ε₁ ε₂ δ f
        ≤ 8 * ∑ q ∈ P_ext, ∑ k : Fin 4,
            oneStepTransitionEdgeKinetic E P_ext ε₁ ε₂ f (plaqEdge (spatialTorus3D L) q k) :=
          oneStepSmallJumpMoment_le_eight_sum_plaq_edges E P_ext ε₁ ε₂ δ f
      _ ≤ 8 * ∑ q ∈ P_ext, ∑ _k : Fin 4, (K_edge * l2NormSq (groundStateMeasure E) f) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun k _ =>
              oneStepTransitionEdgeKinetic_le_global E P_ext ε₁ ε₂ f _
                (fun U => hK U _ (plaqEdge_mem_plaqSetEdges hq k))) (by norm_num)
      _ = 32 * (P_ext.card : ℝ) * K_edge * l2NormSq (groundStateMeasure E) f := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h2 : twoStepSmallJumpMoment E P_ext ε₁ ε₂ δ f ≤
      32 * (P_ext.card : ℝ) * K_edge * l2NormSq (groundStateMeasure E) f := by
    calc twoStepSmallJumpMoment E P_ext ε₁ ε₂ δ f
        ≤ 8 * ∑ q ∈ P_ext, ∑ k : Fin 4,
            twoStepTransitionEdgeKinetic E P_ext ε₁ ε₂ f (plaqEdge (spatialTorus3D L) q k) :=
          twoStepSmallJumpMoment_le_eight_sum_plaq_edges E P_ext ε₁ ε₂ δ f
      _ ≤ 8 * ∑ q ∈ P_ext, ∑ _k : Fin 4, (K_edge * l2NormSq (groundStateMeasure E) f) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun k _ =>
              twoStepTransitionEdgeKinetic_le_global E P_ext ε₁ ε₂ f _
                (fun U => hK U _ (plaqEdge_mem_plaqSetEdges hq k))) (by norm_num)
      _ = 32 * (P_ext.card : ℝ) * K_edge * l2NormSq (groundStateMeasure E) f := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  refine ⟨h1, h2, ?_⟩
  unfold weightedSmallJumpMoment
  set ℓ := liftedEigenval r
  have hℓ : 0 < ℓ := liftedEigenval_pos r
  have hden : 0 < 2 * (1 + 2 * ℓ) := by linarith
  have hc1 : 0 ≤ (1 + ℓ) / (2 * (1 + 2 * ℓ)) := div_nonneg (by linarith) hden.le
  have hc2 : 0 ≤ ℓ / (2 * (1 + 2 * ℓ)) := div_nonneg hℓ.le hden.le
  have hsum_coeff : (1 + ℓ) / (2 * (1 + 2 * ℓ)) + ℓ / (2 * (1 + 2 * ℓ)) = 1 / 2 := by
    field_simp [hden.ne']; ring
  calc ((1 + ℓ) / (2 * (1 + 2 * ℓ))) * oneStepSmallJumpMoment E P_ext ε₁ ε₂ δ f +
        (ℓ / (2 * (1 + 2 * ℓ))) * twoStepSmallJumpMoment E P_ext ε₁ ε₂ δ f
      ≤ ((1 + ℓ) / (2 * (1 + 2 * ℓ))) * (32 * (P_ext.card : ℝ) * K_edge * l2NormSq (groundStateMeasure E) f) +
        (ℓ / (2 * (1 + 2 * ℓ))) * (32 * (P_ext.card : ℝ) * K_edge * l2NormSq (groundStateMeasure E) f) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hc1) (mul_le_mul_of_nonneg_left h2 hc2)
    _ = ((1 + ℓ) / (2 * (1 + 2 * ℓ)) + ℓ / (2 * (1 + 2 * ℓ))) *
        (32 * (P_ext.card : ℝ) * K_edge * l2NormSq (groundStateMeasure E) f) := by ring
    _ = 16 * (P_ext.card : ℝ) * K_edge * l2NormSq (groundStateMeasure E) f := by
        rw [hsum_coeff]; ring

/-- **One-step support and landing bound.**
    The transition event implies `U ∈ B_supp_slice ∨ V ∈ B_supp_slice`.
    Bounding its indicator by the sum gives an `f²`-weighted support term multiplied
    by `K_edge` and an `f²`-weighted landing term over all starting slices. -/
theorem oneStepTransitionEdgeKinetic_le_support_plus_entry
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ)
    (f : BoundedMeasurableObs Cfg) (e : (spatialTorus3D L).Edge)
    {K_edge : ℝ} (hK : ∀ U ∈ sliceBadSet P_ext ε₁, doobEdgeKineticMean E U e ≤ K_edge) :
    oneStepTransitionEdgeKinetic E P_ext ε₁ ε₂ f e ≤
      K_edge * (∫ U, (sliceBadSet P_ext ε₁).indicator (fun x => (f x) ^ 2) U
          ∂(groundStateMeasure E)) +
      2 * (∫ U, (f U) ^ 2 * doobMarkovOp E (indObs (sliceBadSet P_ext ε₁)
            (measurableSet_sliceBadSet P_ext ε₁)) U ∂(groundStateMeasure E)) := by
  set B_s := sliceBadSet P_ext ε₁
  have hBs : MeasurableSet B_s := measurableSet_sliceBadSet P_ext ε₁
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  have hpt : ∀ q : Cfg × Cfg,
      (f q.1) ^ 2 * (collarTransitionPair P_ext ε₁ ε₂).indicator
          (fun p => edgeKineticDefect p.1 p.2 e) q ≤
        (f q.1) ^ 2 * B_s.indicator (fun _ => (1 : ℝ)) q.1 * edgeKineticDefect q.1 q.2 e +
        (f q.1) ^ 2 * (2 * indObs B_s hBs q.2) := by
    intro q
    by_cases htr : q ∈ collarTransitionPair P_ext ε₁ ε₂
    · rw [Set.indicator_of_mem htr]
      rcases htr.1 with h1 | h2
      · rw [Set.indicator_of_mem h1, mul_one]
        have hnn : 0 ≤ (f q.1) ^ 2 * (2 * indObs B_s hBs q.2) :=
          mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (indObs_nonneg B_s hBs q.2))
        linarith
      · have h2' : q.2 ∈ B_s := h2
        have hind2 : indObs B_s hBs q.2 = 1 := by simp [indObs_apply, h2']
        rw [hind2, mul_one]
        have hnn1 : 0 ≤ (f q.1) ^ 2 * B_s.indicator (fun _ => (1 : ℝ)) q.1 *
            edgeKineticDefect q.1 q.2 e :=
          mul_nonneg (mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => by norm_num) _))
            (edgeKineticDefect_nonneg _ _ _)
        have hle2 : (f q.1) ^ 2 * edgeKineticDefect q.1 q.2 e ≤ (f q.1) ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left (edgeKineticDefect_le_two _ _ _) (sq_nonneg _)
        linarith
    · rw [Set.indicator_of_notMem htr, mul_zero]
      exact add_nonneg
        (mul_nonneg (mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => by norm_num) _))
          (edgeKineticDefect_nonneg _ _ _))
        (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (indObs_nonneg B_s hBs q.2)))
  have hi_L : Integrable (fun q : Cfg × Cfg =>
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
  have hi_R1 : Integrable (fun q : Cfg × Cfg =>
      (f q.1) ^ 2 * B_s.indicator (fun _ => (1 : ℝ)) q.1 * edgeKineticDefect q.1 q.2 e) (twoSliceLaw E) := by
    have hm : Measurable (fun q : Cfg × Cfg =>
        (f q.1) ^ 2 * B_s.indicator (fun _ => (1 : ℝ)) q.1 * edgeKineticDefect q.1 q.2 e) :=
      (((f.measurable'.comp measurable_fst).pow_const 2).mul
        ((measurable_const.indicator hBs).comp measurable_fst)).mul (measurable_edgeKineticDefect e)
    refine Integrable.of_bound hm.aestronglyMeasurable (Mf ^ 2 * 2) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ => by norm_num) _)) (edgeKineticDefect_nonneg _ _ _))]
    have hf2 : (f q.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf q.1; nlinarith [sq_abs (f q.1), abs_nonneg (f q.1)]
    have h1 : B_s.indicator (fun _ => (1 : ℝ)) q.1 ≤ 1 := by
      by_cases h : q.1 ∈ B_s <;> simp [h]
    calc (f q.1) ^ 2 * B_s.indicator (fun _ => (1 : ℝ)) q.1 * edgeKineticDefect q.1 q.2 e
        ≤ (Mf ^ 2 * 1) * 2 :=
          mul_le_mul (mul_le_mul hf2 h1 (Set.indicator_nonneg (fun _ _ => by norm_num) _) (sq_nonneg _))
            (edgeKineticDefect_le_two _ _ _) (edgeKineticDefect_nonneg _ _ _) (by positivity)
      _ = Mf ^ 2 * 2 := by ring
  have hi_R2 : Integrable (fun q : Cfg × Cfg =>
      (f q.1) ^ 2 * (2 * indObs B_s hBs q.2)) (twoSliceLaw E) := by
    have hm : Measurable (fun q : Cfg × Cfg => (f q.1) ^ 2 * (2 * indObs B_s hBs q.2)) :=
      ((f.measurable'.comp measurable_fst).pow_const 2).mul
        (measurable_const.mul ((indObs B_s hBs).measurable'.comp measurable_snd))
    refine Integrable.of_bound hm.aestronglyMeasurable (Mf ^ 2 * 2) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg (by norm_num) (indObs_nonneg B_s hBs q.2)))]
    have hf2 : (f q.1) ^ 2 ≤ Mf ^ 2 := by
      have h := hMf q.1; nlinarith [sq_abs (f q.1), abs_nonneg (f q.1)]
    have h2 : 2 * indObs B_s hBs q.2 ≤ 2 := by
      have : indObs B_s hBs q.2 ≤ 1 := by by_cases h : q.2 ∈ B_s <;> simp [indObs_apply, h]
      linarith
    exact mul_le_mul hf2 h2 (mul_nonneg (by norm_num) (indObs_nonneg B_s hBs q.2)) (sq_nonneg _)
  have hmono : oneStepTransitionEdgeKinetic E P_ext ε₁ ε₂ f e ≤
      (∫ q, (f q.1) ^ 2 * B_s.indicator (fun _ => (1 : ℝ)) q.1 * edgeKineticDefect q.1 q.2 e ∂(twoSliceLaw E)) +
      (∫ q, (f q.1) ^ 2 * (2 * indObs B_s hBs q.2) ∂(twoSliceLaw E)) := by
    unfold oneStepTransitionEdgeKinetic
    rw [← integral_add hi_R1 hi_R2]
    exact integral_mono hi_L (hi_R1.add hi_R2) hpt
  -- Evaluate Term 1 via `Measure.integral_compProd`
  have hT1 : ∫ q, (f q.1) ^ 2 * B_s.indicator (fun _ => (1 : ℝ)) q.1 * edgeKineticDefect q.1 q.2 e
        ∂(twoSliceLaw E) ≤
      K_edge * ∫ U, B_s.indicator (fun x => (f x) ^ 2) U ∂(groundStateMeasure E) := by
    unfold twoSliceLaw
    rw [Measure.integral_compProd hi_R1]
    have hcomp_eq : ∀ U : Cfg,
        ∫ V, (f U) ^ 2 * B_s.indicator (fun _ => (1 : ℝ)) U * edgeKineticDefect U V e
          ∂(doobKernelK E U) =
        B_s.indicator (fun x => (f x) ^ 2) U * doobEdgeKineticMean E U e := fun U => by
      rw [integral_const_mul]
      by_cases hU : U ∈ B_s <;> simp [hU, doobEdgeKineticMean]
    simp_rw [hcomp_eq]
    have hi_T1 : Integrable (fun U => B_s.indicator (fun x => (f x) ^ 2) U * doobEdgeKineticMean E U e)
        (groundStateMeasure E) :=
      hi_R1.integral_compProd.congr (Eventually.of_forall hcomp_eq)
    have hi_ind : Integrable (fun U => B_s.indicator (fun x => (f x) ^ 2) U) (groundStateMeasure E) :=
      (((f * f).integrable _).congr
        (Eventually.of_forall fun U => by change f U * f U = (f U) ^ 2; ring)).indicator hBs
    rw [← integral_const_mul]
    refine integral_mono hi_T1 (hi_ind.const_mul K_edge) fun U => ?_
    by_cases hU : U ∈ B_s
    · simp only [Set.indicator_of_mem hU]
      have hmul := mul_le_mul_of_nonneg_left (hK U hU) (sq_nonneg (f U))
      linarith
    · simp [Set.indicator_of_notMem hU]
  -- Evaluate Term 2 via `Measure.integral_compProd`
  have hT2 : ∫ q, (f q.1) ^ 2 * (2 * indObs B_s hBs q.2) ∂(twoSliceLaw E) =
      2 * ∫ U, (f U) ^ 2 * doobMarkovOp E (indObs B_s hBs) U ∂(groundStateMeasure E) := by
    unfold twoSliceLaw
    rw [Measure.integral_compProd hi_R2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    have hrew : (fun V : Cfg => (f U) ^ 2 * (2 * indObs B_s hBs V)) =
        fun V => (2 * (f U) ^ 2) * indObs B_s hBs V := funext fun V => by ring
    rw [hrew, integral_const_mul, integral_doobKernelK]
    ring
  linarith

/-- **Direct Plug-In to `integral_sq_mul_carreDuChampK_collarRampObs_le`:**
    Combines `weightedSmallJumpMoment_le_of_edgeKinetic_bound` with Section 2 of
    `SU2ThreeSliceWeightedIMSGradientBridge`, keeping `weightedLargeCrossingMass` separate. -/
theorem integral_sq_mul_carreDuChampK_collarRampObs_le_of_edgeKinetic
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂)
    (δ : ℝ) (f : BoundedMeasurableObs Cfg) (r : ℝ)
    {K_edge : ℝ} (hK : ∀ U : Cfg, ∀ e ∈ plaqSetEdges P_ext, doobEdgeKineticMean E U e ≤ K_edge) :
    ∫ p, (liftedEigenObs f r p) ^ 2 * carreDuChampK E (collarRampObs P_ext ε₁ ε₂) p
        ∂(threeSliceLaw E) ≤
      (16 * (P_ext.card : ℝ) * K_edge / (ε₂ - ε₁) ^ 2) * l2NormSq (groundStateMeasure E) f +
        weightedLargeCrossingMass E P_ext ε₁ ε₂ δ f r := by
  have hbase := integral_sq_mul_carreDuChampK_collarRampObs_le E P_ext hε0 hε δ f r
  have hsm := (weightedSmallJumpMoment_le_of_edgeKinetic_bound E P_ext ε₁ ε₂ δ f r hK).2.2
  have hpos : 0 < (ε₂ - ε₁) ^ 2 := sq_pos_of_pos (by linarith)
  have hdiv := div_le_div_of_nonneg_right hsm hpos.le
  have hrew : 16 * (P_ext.card : ℝ) * K_edge * l2NormSq (groundStateMeasure E) f / (ε₂ - ε₁) ^ 2 =
      (16 * (P_ext.card : ℝ) * K_edge / (ε₂ - ε₁) ^ 2) * l2NormSq (groundStateMeasure E) f := by
    ring
  linarith

/-- **Direct Plug-In to `rel_badExteriorCondVar_le_of_weighted_collarRamp`:**
    Retains exact `1 - r²` everywhere and keeps `avgWeightedLargeCrossingRatio` completely separate. -/
theorem rel_badExteriorCondVar_le_of_edgeKinetic_bound
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : ShiftClass → Finset (spatialTorus3D L).Plaq)
    (hP_ext : ∀ s, ∀ q ∈ P_ext s, ∀ k : Fin 4,
      plaqEdge (spatialTorus3D L) q k ∉ activeBlockEdges L B m s)
    {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂) (δ : ℝ)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    (hf_pos : 0 < l2NormSq (groundStateMeasure E) f)
    {c_cmp K_edge : ℝ} (hc_pos : 0 < c_cmp)
    (hCmp : c_cmp * (l2NormSq (groundStateMeasure E) f -
        l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) ≤
      avgExteriorCondVar E B m f)
    (hK : ∀ s : ShiftClass, ∀ U : Cfg, ∀ e ∈ plaqSetEdges (P_ext s),
      doobEdgeKineticMean E U e ≤ K_edge) :
    let ℓ := liftedEigenval r
    let Good_inner : ShiftClass → Set Cfg3 :=
      fun s => wilsonPlaqSetGoodExterior L (P_ext s : Set (spatialTorus3D L).Plaq) ε₂
    let B_supp : ShiftClass → Set Cfg3 :=
      fun s => (wilsonPlaqSetGoodExterior L (P_ext s : Set (spatialTorus3D L).Plaq) ε₁)ᶜ
    let χ : ShiftClass → BoundedMeasurableObs Cfg3 :=
      fun s => collarRampObs (P_ext s) ε₁ ε₂
    let avgCard : ℝ := (1 / 8 : ℝ) * ∑ s : ShiftClass, ((P_ext s).card : ℝ)
    avgBadExteriorCondVar E B m Good_inner f / avgExteriorCondVar E B m f ≤
      (4 * (1 + 2 * ℓ) ^ 2 / c_cmp) *
        ((1 / ((1 + r) * (2 + 1 / ℓ))) * avgSoftMassRatioOnSupport E B_supp χ f r +
          (1 / (1 - r ^ 2)) *
            (16 * avgCard * K_edge / (ε₂ - ε₁) ^ 2 +
              avgWeightedLargeCrossingRatio E P_ext ε₁ ε₂ δ f r)) := by
  intro ℓ Good_inner B_supp χ avgCard
  have hbase := rel_badExteriorCondVar_le_of_weighted_collarRamp (B := B) (m := m) E P_ext hP_ext
    hε0 hε δ f r hr0 hr1 hf hf_pos hc_pos hCmp
  have hsm_ratio : avgWeightedSmallJumpRatio E P_ext ε₁ ε₂ δ f r ≤ 16 * avgCard * K_edge := by
    unfold avgWeightedSmallJumpRatio
    rw [div_le_iff₀ hf_pos]
    have hsum :
        ∑ s : ShiftClass, weightedSmallJumpMoment E (P_ext s) ε₁ ε₂ δ f r ≤
          ∑ s : ShiftClass, (16 * ((P_ext s).card : ℝ) * K_edge * l2NormSq (groundStateMeasure E) f) :=
      Finset.sum_le_sum fun s _ =>
        (weightedSmallJumpMoment_le_of_edgeKinetic_bound E (P_ext s) ε₁ ε₂ δ f r (hK s)).2.2
    have hfactor :
        ∑ s : ShiftClass, (16 * ((P_ext s).card : ℝ) * K_edge * l2NormSq (groundStateMeasure E) f) =
          16 * (∑ s : ShiftClass, ((P_ext s).card : ℝ)) * K_edge * l2NormSq (groundStateMeasure E) f := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [hfactor] at hmul
    have halg : (1 / 8 : ℝ) * (16 * (∑ s : ShiftClass, ((P_ext s).card : ℝ)) * K_edge *
        l2NormSq (groundStateMeasure E) f) = 16 * avgCard * K_edge * l2NormSq (groundStateMeasure E) f := by
      dsimp only [avgCard]; ring
    linarith
  have hpos_eps : 0 < (ε₂ - ε₁) ^ 2 := sq_pos_of_pos (by linarith)
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hpref_nn : 0 ≤ 4 * (1 + 2 * ℓ) ^ 2 / c_cmp := by positivity
  have hdiv : avgWeightedSmallJumpRatio E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 ≤
      16 * avgCard * K_edge / (ε₂ - ε₁) ^ 2 :=
    div_le_div_of_nonneg_right hsm_ratio hpos_eps.le
  have hstep1 :
      (1 / (1 - r ^ 2)) *
        (avgWeightedSmallJumpRatio E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2 +
          avgWeightedLargeCrossingRatio E P_ext ε₁ ε₂ δ f r) ≤
      (1 / (1 - r ^ 2)) *
        (16 * avgCard * K_edge / (ε₂ - ε₁) ^ 2 +
          avgWeightedLargeCrossingRatio E P_ext ε₁ ε₂ δ f r) :=
    mul_le_mul_of_nonneg_left (add_le_add hdiv le_rfl) (by positivity)
  have hstep2 := mul_le_mul_of_nonneg_left
    (add_le_add (le_refl ((1 / ((1 + r) * (2 + 1 / ℓ))) * avgSoftMassRatioOnSupport E B_supp χ f r)) hstep1)
    hpref_nn
  linarith

end WeightedSmallJumpBounds

-- ============================================================================
-- Section 4: Honest Cutoff-Scaling Audit Against `c_cmp * (1 - r²) * ‖f‖₂²`
-- ============================================================================

section CutoffScalingAudit

/-- **Exact Algebraic Small-Jump Scale Ratio (Retaining Exact `γ = 1 - r²`):**
    Under the localized tilt-controlled `O(1/β)` kinetic moment `K_edge = (C_tilt² * 51) / β`
    without support-mass suppression, the small-jump contribution to
    `(∫ F² Γ_K(χ)) / (c_cmp * (1 - r²) * ‖f‖₂²)` is bounded by
      `(16 * |P_ext| * (C_tilt² * 51)) / (β * (ε₂ - ε₁)² * c_cmp * (1 - r²))`.
    Exact `1 - r²` is retained throughout (never replaced by `a`). -/
theorem smallJump_normalized_ratio_le_of_tilt
    (E : PrincipalEigenpair (spatialTorus3D L) β) (hβ : 0 < β)
    (P_ext : Finset (spatialTorus3D L).Plaq) {ε₁ ε₂ : ℝ} (hε : ε₁ < ε₂) (δ : ℝ)
    (f : BoundedMeasurableObs Cfg) (r c_cmp : ℝ)
    (hr1 : r ^ 2 < 1) (hc_pos : 0 < c_cmp) (hf_pos : 0 < l2NormSq (groundStateMeasure E) f)
    {C_tilt : ℝ}
    (hTilt : ∀ e ∈ plaqSetEdges P_ext, ∀ V : Cfg, ∀ g₁ g₂ : SU2Mat,
      destCouplingWeight E V e g₁ ≤ C_tilt ^ 2 * destCouplingWeight E V e g₂) :
    (weightedSmallJumpMoment E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2) /
        (c_cmp * (1 - r ^ 2) * l2NormSq (groundStateMeasure E) f) ≤
      (16 * (P_ext.card : ℝ) * (C_tilt ^ 2 * 51)) /
        (β * (ε₂ - ε₁) ^ 2 * c_cmp * (1 - r ^ 2)) := by
  have hK : ∀ U : Cfg, ∀ e ∈ plaqSetEdges P_ext,
      doobEdgeKineticMean E U e ≤ (C_tilt ^ 2 * 51) / β := fun U e he =>
    (doobEdgeKineticMean_le_of_destCoupling_tilt E (β_pos := hβ) U e (hTilt e he)).2
  have hsm := (weightedSmallJumpMoment_le_of_edgeKinetic_bound E P_ext ε₁ ε₂ δ f r hK).2.2
  have h1mr2 : 0 < 1 - r ^ 2 := by linarith
  have heps : 0 < (ε₂ - ε₁) ^ 2 := sq_pos_of_pos (by linarith)
  have hden : 0 < c_cmp * (1 - r ^ 2) * l2NormSq (groundStateMeasure E) f := by positivity
  calc (weightedSmallJumpMoment E P_ext ε₁ ε₂ δ f r / (ε₂ - ε₁) ^ 2) /
          (c_cmp * (1 - r ^ 2) * l2NormSq (groundStateMeasure E) f)
      ≤ ((16 * (P_ext.card : ℝ) * ((C_tilt ^ 2 * 51) / β) *
            l2NormSq (groundStateMeasure E) f) / (ε₂ - ε₁) ^ 2) /
          (c_cmp * (1 - r ^ 2) * l2NormSq (groundStateMeasure E) f) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsm heps.le) hden.le
    _ = (16 * (P_ext.card : ℝ) * (C_tilt ^ 2 * 51)) /
          (β * (ε₂ - ε₁) ^ 2 * c_cmp * (1 - r ^ 2)) := by
        field_simp [hβ.ne', heps.ne', hc_pos.ne', h1mr2.ne', hf_pos.ne']

/-- **HONEST CUTOFF-SCALING AUDIT (`seq 3920`):**
    Suppose `β_k → +∞`, `0 < γ_k ≤ C_γ * afSpacing Λ (β_k)` (covering `1 - r² ≪ a` as well as
    `1 - r² ~ a`), `0 < c_cmp_k ≤ C_cmp`, and `0 < ε₂ - ε₁ ≤ 2`. Then for ANY fixed positive
    numerator `C_num > 0` (such as `16 * |P_ext| * C_tilt² * 51`),
      `C_num / (β_k * (ε₂ - ε₁)² * c_cmp_k * γ_k) → +∞` as `k → ∞`.

    This is divergence of the displayed normalized upper bound. A sharper weighted
    small-jump estimate and a separate estimate for `weightedLargeCrossingMass` would be
    needed to close the cutoff comparison by this route. -/
theorem smallJump_polynomial_scale_div_af_tendsto_atTop
    {Λ C_γ C_cmp C_num ε₁ ε₂ : ℝ}
    (hΛ : 0 < Λ) (hCγ : 0 < C_γ) (hCcmp : 0 < C_cmp) (hCnum : 0 < C_num)
    (hε_pos : 0 < ε₂ - ε₁) (hε_le : ε₂ - ε₁ ≤ 2)
    (β γ c_cmp : ℕ → ℝ)
    (hβ_top : Tendsto β atTop atTop)
    (hγ_ev : ∀ᶠ k in atTop, 0 < γ k ∧ γ k ≤ C_γ * afSpacing Λ (β k))
    (hc_ev : ∀ᶠ k in atTop, 0 < c_cmp k ∧ c_cmp k ≤ C_cmp) :
    Tendsto (fun k => C_num / (β k * (ε₂ - ε₁) ^ 2 * c_cmp k * γ k)) atTop atTop := by
  have haf_pos : 0 < afExponent := by
    unfold afExponent; positivity
  set K₀ : ℝ := (C_num * Λ * afExponent ^ 2) / (8 * C_cmp * C_γ)
  have hK₀_pos : 0 < K₀ := by positivity
  have hlb : ∀ᶠ k in atTop, K₀ * β k ≤ C_num / (β k * (ε₂ - ε₁) ^ 2 * c_cmp k * γ k) := by
    filter_upwards [hβ_top.eventually (eventually_gt_atTop (0 : ℝ)), hγ_ev, hc_ev]
      with k hβk ⟨hγ_pos, hγ_le⟩ ⟨hc_pos, hc_le⟩
    have ha_pos : 0 < afSpacing Λ (β k) := by
      rw [afSpacing_eq]; exact mul_pos (inv_pos.mpr hΛ) (Real.exp_pos _)
    have heps2_le : (ε₂ - ε₁) ^ 2 ≤ 4 := by nlinarith
    have hden_pos : 0 < β k * (ε₂ - ε₁) ^ 2 * c_cmp k * γ k := by positivity
    have hden_le : β k * (ε₂ - ε₁) ^ 2 * c_cmp k * γ k ≤
        β k * 4 * C_cmp * (C_γ * afSpacing Λ (β k)) := by
      have h1 : β k * (ε₂ - ε₁) ^ 2 ≤ β k * 4 := mul_le_mul_of_nonneg_left heps2_le hβk.le
      have h2 : β k * (ε₂ - ε₁) ^ 2 * c_cmp k ≤ β k * 4 * C_cmp :=
        mul_le_mul h1 hc_le hc_pos.le (by positivity)
      exact mul_le_mul h2 hγ_le hγ_pos.le (by positivity)
    have hstep1 : C_num / (β k * 4 * C_cmp * (C_γ * afSpacing Λ (β k))) ≤
        C_num / (β k * (ε₂ - ε₁) ^ 2 * c_cmp k * γ k) :=
      div_le_div_of_nonneg_left hCnum.le hden_pos hden_le
    -- Quadratic lower bound on `exp(afExponent * β k)`: `(afExponent * β k)² / 2 ≤ exp(afExponent * β k)`
    have hexp_quad : (afExponent * β k) ^ 2 / 2 ≤ Real.exp (afExponent * β k) := by
      have hy : 0 ≤ afExponent * β k := mul_nonneg haf_pos.le hβk.le
      have hsum := Real.sum_le_exp_of_nonneg hy 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at hsum
      have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      linarith
    have ha_inv : (afSpacing Λ (β k))⁻¹ = Λ * Real.exp (afExponent * β k) := by
      rw [afSpacing_eq, mul_inv, inv_inv, neg_mul, Real.exp_neg, inv_inv]
    have hrew : C_num / (β k * 4 * C_cmp * (C_γ * afSpacing Λ (β k))) =
        (C_num * Λ / (4 * C_cmp * C_γ)) * (Real.exp (afExponent * β k) / β k) := by
      rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv, mul_inv, ha_inv]
      field_simp [hβk.ne', hCcmp.ne', hCγ.ne']
    have hquad_div : (afExponent ^ 2 / 2) * β k ≤ Real.exp (afExponent * β k) / β k := by
      rw [le_div_iff₀ hβk]
      nlinarith
    have hstep2 : K₀ * β k ≤ (C_num * Λ / (4 * C_cmp * C_γ)) * (Real.exp (afExponent * β k) / β k) := by
      have hmul := mul_le_mul_of_nonneg_left hquad_div (by positivity : 0 ≤ C_num * Λ / (4 * C_cmp * C_γ))
      have hK_eq : K₀ * β k = (C_num * Λ / (4 * C_cmp * C_γ)) * ((afExponent ^ 2 / 2) * β k) := by
        dsimp only [K₀]; ring
      linarith
    linarith
  exact tendsto_atTop_mono' atTop hlb (Filter.Tendsto.const_mul_atTop hK₀_pos hβ_top)

end CutoffScalingAudit

end

end MathIR.YM.SU2WilsonLocalPlaqJumpMoment

#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.su2ChordSq_eq_two_mul_one_sub_halfReTr
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.abs_halfReTr_fourProd_sub_le
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.plaqDefect_sub_sq_le_eight_sum_edgeKineticDefect
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.maxPlaqDefect_sub_sq_le_sum_plaq
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.maxPlaqDefect_sub_sq_le_eight_sum_plaq_edges
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.maxPlaqDefect_sub_sq_le_thirtyTwo_sum_plaqSetEdges
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.singleEdgeKineticMean_le
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.destCouplingWeight_ratio_le_exp_ten
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.doobEdgeKineticMean_le_exp_ten
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.doobEdgeKineticMean_le_exp_twenty
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.doobEdgeKineticMean_le_of_destCoupling_tilt
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.oneStepSmallJumpMoment_le_eight_sum_plaq_edges
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.twoStepSmallJumpMoment_le_eight_sum_plaq_edges
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.weightedSmallJumpMoment_le_of_edgeKinetic_bound
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.oneStepTransitionEdgeKinetic_le_support_plus_entry
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.integral_sq_mul_carreDuChampK_collarRampObs_le_of_edgeKinetic
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.rel_badExteriorCondVar_le_of_edgeKinetic_bound
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.smallJump_normalized_ratio_le_of_tilt
#print axioms MathIR.YM.SU2WilsonLocalPlaqJumpMoment.smallJump_polynomial_scale_div_af_tendsto_atTop
