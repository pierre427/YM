/-
  MathIR/YM/SU2TwoNeighborPinnedHessianConvexityBridge.lean
  ---------------------------------------------------------
  Exact Nonlinear Riemannian Hessian Lower Bound on the Actual 4D SU(2) Two-Neighbor
  Pinned Wilson Action (`L ≥ 2`, `β ≥ 0`), Uniform Spectral-Gap / Covariance Scaling &
  Eight-Shift Tensorization Wiring, and Honest Scope Boundary
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero `admit`,
  zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED on actual `SU2Mat`, `halfReTr`,
  `spatialTorus3D L`, `plaqHolonomy`, `plaqDefect`, `edgeKineticDefect`,
  `pinnedCentralSliceWeight`, `twoNeighborPinnedMeasure`, and `pinnedEightShiftCondVar`):

  1. **Section 1 — Exact `SU(2)` Lie-Algebra Exponential Curve & Second Variation of `halfReTr`:**
     - `Vec3 := Fin 3 → ℝ` with Euclidean inner product `vec3Dot`, squared norm `vec3NormSq`,
       norm `vec3Norm`, cross product `vec3Cross`, Lagrange identity, and Cauchy–Schwarz /
       cross-product norm bounds.
     - Closed-form geodesic exponential curve `su2Exp (X : Vec3) (t : ℝ) : SU2Mat` built from
       `cos(t * ‖X‖)` and `sincScaled ‖X‖ t • X` (smooth for ALL `X : Vec3`, including `X = 0`),
       with `su2Exp_zero : su2Exp X 0 = 1`, `su2Exp_inv : (su2Exp X t)⁻¹ = su2Exp (-X) t`,
       adjoint parallel transport `adAct g X` preserving `vec3NormSq`, and exact conjugation
       `conj_su2Exp : g * su2Exp X t * g⁻¹ = su2Exp (adAct g X) t`.
     - Exact single-link second derivatives:
       `hasDerivAt_second_neg_halfReTr_mul_exp` and
       `hasDerivAt_second_neg_halfReTr_exp_neg_mul`:
       `deriv (deriv (fun t => -halfReTr (A * su2Exp X t))) 0 = halfReTr A * vec3NormSq X` and
       `deriv (deriv (fun t => -halfReTr (su2Exp (-X) t * A))) 0 = halfReTr A * vec3NormSq X`.
     - Exact 4-link plaquette second derivative (`hasDerivAt_second_neg_halfReTr_fourProd`):
       for `U_p(t) = (a₁ * su2Exp X₁ t) * (a₂ * su2Exp X₂ t) * (a₃ * su2Exp X₃ t)⁻¹ * (a₄ * su2Exp X₄ t)⁻¹`,
       parallel-transporting `X₁, X₂, -X₃, -X₄` to `Y₁, Y₂, Y₃, Y₄` gives
       `deriv (deriv (fun t => -halfReTr (U_p t))) 0 = halfReTr (U_p 0) * vec3NormSq (Y₁ + Y₂ + Y₃ + Y₄) + vec3Dot (su2Im (U_p 0)) (2 • ∑_{1 ≤ i < j ≤ 4} vec3Cross Y_i Y_j)`.
     - Exact Cauchy–Schwarz / commutator lower bound (`second_neg_halfReTr_fourProd_ge`):
       `deriv (deriv (fun t => -halfReTr (U_p t))) 0 ≥ (1 - (1 - halfReTr (U_p 0))) * vec3NormSq (Y₁ + Y₂ + Y₃ + Y₄) - 3 * Real.sqrt (2 * (1 - halfReTr (U_p 0))) * (vec3NormSq X₁ + vec3NormSq X₂ + vec3NormSq X₃ + vec3NormSq X₄)`.

  2. **Section 2 — Exact Nonlinear Riemannian Hessian Lower Bound on the Actual 4D `SU(2)`
     Two-Neighbor Pinned Wilson Action (`L ≥ 2`, `β ≥ 0`):**
     - `twoNeighborPinnedAction L β U_prev U_next U₀` matching `pinnedCentralSliceWeight`
       identically (`pinnedCentralSliceWeight = exp (-twoNeighborPinnedAction)`), with zero
       `ψ₀` and zero gauge fixing.
     - `sliceExpCurve U₀ X t := fun e => U₀ e * su2Exp (X e) t` and exact Riemannian Hessian
       quadratic form `twoNeighborPinnedHessian L β U_prev U_next U₀ X`.
     - Exact second-variation sum formula (`twoNeighborPinnedHessian_eq`) over all edges and
       spatial plaquettes.
     - Explicit small-field pinned collar `pinnedSmallFieldCollar L δ ε U_prev U_next U₀`.
     - Headline volume-uniform nonlinear Hessian convexity theorem
       (`twoNeighborPinnedHessian_ge_on_collar`): for `2 ≤ L`, `0 ≤ β`, `0 ≤ δ`, `0 ≤ ε`,
       on `pinnedSmallFieldCollar L δ ε U_prev U_next U₀`,
       `β * (2 - 2 * δ - 12 * Real.sqrt (2 * ε)) * (∑ e, vec3NormSq (X e)) + β * (1 - ε) * (∑ q, vec3NormSq (covPlaqCurl U₀ X q)) ≤ twoNeighborPinnedHessian L β U_prev U_next U₀ X`.
     - Explicit numerical corollaries (`twoNeighborPinnedHessian_ge_five_fourths_beta_normSq` and
       `twoNeighborPinnedHessian_ge_beta_normSq`): for `2 ≤ L`,
       `0 ≤ β`, `δ ≤ 1 / 8`, `ε ≤ 1 / 1152`,
       `(5 / 4) * β * (∑ e, vec3NormSq (X e)) ≤ twoNeighborPinnedHessian L β U_prev U_next U₀ X`
       and `β * (∑ e, vec3NormSq (X e)) ≤ twoNeighborPinnedHessian L β U_prev U_next U₀ X`.

  3. **Section 3 — Uniform Spectral-Gap / Covariance Consequence on Convex Pinned Laws &
     Scale Independence:**
     - Uniform inverse-operator / linearized covariance bound `1 / (c₀ * β)` for any
       finite-dimensional operator `H` with `c₀ * β * ‖x‖² ≤ ⟨x, H x⟩` (independent of
       dimension / volume `L`).
     - Exact `β`-cancellation in the relative stiffness ratio of `β * (c₀ I + (1 - ε) d_U^* d_U)`.
     - Bakry–Émery / Poincaré variance bound at curvature `κ = c₀ * β` and `β`-rescaled
       coordinate form `Var_μ(f) ≤ (1 / c₀) * E_μ[‖∇_ξ f‖²]`.  These Section 3 lemmas are
       real-number / finite-dimensional rearrangements: the coercivity or Poincaré inequality is
       a HYPOTHESIS (`hcoerc`, `hpoinc`); nothing in this module derives a Poincaré inequality for
       `twoNeighborPinnedMeasure` from the Section 2 Hessian bound.
     - Eight-shift tensorization / `c_space` wiring lemma lifting any pinned-law Poincaré /
       spectral-gap bound dominated by `pinnedEightShiftCondVar` via
       `SU2PinnedSpatialLowerComparator.avgExteriorCondVar_ge_of_pinned_eightShift_tensorization`
       to `avgExteriorCondVar E B m f ≥ c_space * twoSidedLoss E f` with `L`-independent `c_space`.

  4. **Section 4 — Honest Scope & Remaining Analytical Wall:**
     - Explicitly records the proved small-field nonlinear Hessian convexity bound and the open
       global analytical wall (extending Bakry–Émery / Brascamp–Lieb across the non-convex
       large-field complement of `SU(2)^{3 L³}` under `twoNeighborPinnedMeasure`, controlling
       collar probabilities and boundary terms, and deriving a global cutoff-uniform `c_space > 0`
       and physical-time mass gap `M > 0`).

  classification: derived_lemma (exact SU(2) Lie-algebra second variation, volume-uniform
    nonlinear Riemannian Hessian lower bound on the actual two-neighbor pinned Wilson action
    on the small-field collar, uniform linearized covariance / Bakry-Emery scaling, and
    eight-shift `c_space` wiring).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT extend Bakry–Émery / Brascamp–Lieb convexity from `pinnedSmallFieldCollar` across
    the non-convex large-field complement of `SU(2)^{3 L³}` under `twoNeighborPinnedMeasure`.
  - Does NOT bound the collar complement probability or boundary terms under
    `twoNeighborPinnedMeasure`.
  - Does NOT unconditionally prove a global cutoff-uniform `c_space > 0` or `c_time > 0`.
  - Does NOT prove the continuum 4D Yang–Mills mass gap (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PinnedSpatialLowerComparatorBridge
import MathIR.YM.SU2VolumeUniformLocalDoobEscapeBridge
import MathIR.YM.SU2WilsonLocalPlaqJumpMomentBridge

set_option maxHeartbeats 1200000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.BridgeOneColorFactorization
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2VacuumOverlappingBlockComparison
open MathIR.YM.SU2PinnedSliceHGRRelay
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2ThreeSliceTemporalComparator
open MathIR.YM.SU2ThreeSliceWeightedIMSGradient
open MathIR.YM.SU2VolumeUniformLocalDoobEscape
open MathIR.YM.SU2WilsonLocalPlaqJumpMoment
open MathIR.YM.SU2PinnedSpatialLowerComparator

namespace MathIR.YM.SU2TwoNeighborPinnedHessianConvexity

noncomputable section

-- ============================================================================
-- Section 1: Exact SU(2) Lie-Algebra Exponential Curve & Second Variation
-- ============================================================================

section SU2LieAlgebraSecondVariation

/-- Tangent vector in `su(2) ≅ ℝ³` (pure imaginary quaternion coordinates). -/
abbrev Vec3 := Fin 3 → ℝ

/-- Euclidean inner product on `Vec3`. -/
def vec3Dot (X Y : Vec3) : ℝ :=
  X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2

/-- Euclidean squared norm on `Vec3`. -/
def vec3NormSq (X : Vec3) : ℝ :=
  X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2

/-- Euclidean norm on `Vec3`. -/
def vec3Norm (X : Vec3) : ℝ :=
  Real.sqrt (vec3NormSq X)

/-- Standard cross product on `Vec3` (half the quaternion commutator: `[Y, Z] = 2 • vec3Cross Y Z`). -/
def vec3Cross (X Y : Vec3) : Vec3 :=
  ![X 1 * Y 2 - X 2 * Y 1, X 2 * Y 0 - X 0 * Y 2, X 0 * Y 1 - X 1 * Y 0]

/-- Pure-imaginary part `(q₁, q₂, q₃) : Vec3` of `U : SU2Mat` in `S³` coordinates. -/
def su2Im (U : SU2Mat) : Vec3 :=
  ![(su2ToS3 U).1 1, (su2ToS3 U).1 2, (su2ToS3 U).1 3]

lemma vec3NormSq_nonneg (X : Vec3) : 0 ≤ vec3NormSq X := by
  unfold vec3NormSq; positivity

lemma vec3Norm_nonneg (X : Vec3) : 0 ≤ vec3Norm X :=
  Real.sqrt_nonneg _

lemma vec3Norm_sq (X : Vec3) : vec3Norm X ^ 2 = vec3NormSq X :=
  Real.sq_sqrt (vec3NormSq_nonneg X)

lemma vec3NormSq_neg (X : Vec3) : vec3NormSq (-X) = vec3NormSq X := by
  unfold vec3NormSq; simp only [Pi.neg_apply]; ring

lemma vec3Norm_neg (X : Vec3) : vec3Norm (-X) = vec3Norm X := by
  unfold vec3Norm; rw [vec3NormSq_neg]

lemma vec3Dot_add_right (X Y Z : Vec3) :
    vec3Dot X (Y + Z) = vec3Dot X Y + vec3Dot X Z := by
  unfold vec3Dot; simp only [Pi.add_apply]; ring

lemma vec3Dot_smul_right (c : ℝ) (X Y : Vec3) :
    vec3Dot X (c • Y) = c * vec3Dot X Y := by
  unfold vec3Dot; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Lagrange's identity: `(X · Y)² + ‖X × Y‖² = ‖X‖² ‖Y‖²`. -/
lemma vec3_lagrange (X Y : Vec3) :
    vec3Dot X Y ^ 2 + vec3NormSq (vec3Cross X Y) = vec3NormSq X * vec3NormSq Y := by
  unfold vec3Dot vec3NormSq vec3Cross
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Cauchy–Schwarz on `Vec3`: `|X · Y| ≤ ‖X‖ * ‖Y‖`. -/
lemma abs_vec3Dot_le (X Y : Vec3) : |vec3Dot X Y| ≤ vec3Norm X * vec3Norm Y := by
  have hlag := vec3_lagrange X Y
  have hcs : vec3Dot X Y ^ 2 ≤ (vec3Norm X * vec3Norm Y) ^ 2 := by
    rw [mul_pow, vec3Norm_sq, vec3Norm_sq]
    linarith [vec3NormSq_nonneg (vec3Cross X Y)]
  have hnn : 0 ≤ vec3Norm X * vec3Norm Y := mul_nonneg (vec3Norm_nonneg X) (vec3Norm_nonneg Y)
  have h := abs_le_of_sq_le_sq hcs hnn
  exact h

/-- Cross-product norm bound: `‖X × Y‖ ≤ ‖X‖ * ‖Y‖`. -/
lemma vec3Norm_cross_le (X Y : Vec3) : vec3Norm (vec3Cross X Y) ≤ vec3Norm X * vec3Norm Y := by
  have hlag := vec3_lagrange X Y
  have hsq : vec3NormSq (vec3Cross X Y) ≤ (vec3Norm X * vec3Norm Y) ^ 2 := by
    rw [mul_pow, vec3Norm_sq, vec3Norm_sq]
    linarith [sq_nonneg (vec3Dot X Y)]
  have hnn : 0 ≤ vec3Norm X * vec3Norm Y := mul_nonneg (vec3Norm_nonneg X) (vec3Norm_nonneg Y)
  calc vec3Norm (vec3Cross X Y) = Real.sqrt (vec3NormSq (vec3Cross X Y)) := rfl
    _ ≤ Real.sqrt ((vec3Norm X * vec3Norm Y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = vec3Norm X * vec3Norm Y := Real.sqrt_sq hnn

/-- AM–GM commutator bound: `2 * ‖X × Y‖ ≤ ‖X‖² + ‖Y‖²`. -/
lemma two_mul_vec3Norm_cross_le (X Y : Vec3) :
    2 * vec3Norm (vec3Cross X Y) ≤ vec3NormSq X + vec3NormSq Y := by
  have h1 := vec3Norm_cross_le X Y
  have h2 : 2 * (vec3Norm X * vec3Norm Y) ≤ vec3Norm X ^ 2 + vec3Norm Y ^ 2 := by
    nlinarith [sq_nonneg (vec3Norm X - vec3Norm Y)]
  rw [vec3Norm_sq, vec3Norm_sq] at h2
  linarith

/-- Pure-imaginary squared norm identity on `SU2Mat`:
    `‖su2Im U‖² = 1 - (halfReTr U)² = (1 - halfReTr U) * (1 + halfReTr U) ≤ 2 * (1 - halfReTr U)`. -/
lemma vec3NormSq_su2Im_eq (U : SU2Mat) :
    vec3NormSq (su2Im U) = 1 - halfReTr U ^ 2 := by
  have hu : (su2ToS3 U).1 0 ^ 2 + (su2ToS3 U).1 1 ^ 2 +
      (su2ToS3 U).1 2 ^ 2 + (su2ToS3 U).1 3 ^ 2 = 1 := (su2ToS3 U).2
  have h0 : halfReTr U = (su2ToS3 U).1 0 := halfReTr_eq_coord0 U
  unfold vec3NormSq su2Im
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [h0]
  linarith

lemma vec3NormSq_su2Im_le (U : SU2Mat) :
    vec3NormSq (su2Im U) ≤ 2 * (1 - halfReTr U) := by
  rw [vec3NormSq_su2Im_eq]
  have hIcc := halfReTr_mem_Icc U
  have hfac : 1 - halfReTr U ^ 2 = (1 - halfReTr U) * (1 + halfReTr U) := by ring
  rw [hfac]
  nlinarith [hIcc.1, hIcc.2]

lemma vec3Norm_su2Im_le (U : SU2Mat) :
    vec3Norm (su2Im U) ≤ Real.sqrt (2 * (1 - halfReTr U)) :=
  Real.sqrt_le_sqrt (vec3NormSq_su2Im_le U)

/-- Smooth `sinc`-scaled function `t ↦ sin(t r) / r` with removable singularity at `r = 0`
    (`sincScaled 0 t = t`). -/
def sincScaled (r t : ℝ) : ℝ :=
  if r = 0 then t else Real.sin (t * r) / r

lemma sincScaled_zero (r : ℝ) : sincScaled r 0 = 0 := by
  unfold sincScaled; split_ifs <;> simp

lemma hasDerivAt_sincScaled (r t : ℝ) :
    HasDerivAt (sincScaled r) (Real.cos (t * r)) t := by
  unfold sincScaled
  by_cases hr : r = 0
  · subst hr
    simp only [↓reduceIte, mul_zero, Real.cos_zero]
    exact hasDerivAt_id t
  · simp only [hr, ↓reduceIte]
    have hmul : HasDerivAt (fun s : ℝ => s * r) r t := by
      simpa using (hasDerivAt_id t).mul_const r
    have hsin : HasDerivAt (fun s : ℝ => Real.sin (s * r)) (Real.cos (t * r) * r) t :=
      hmul.sin
    have hdiv := hsin.div_const r
    have heq : Real.cos (t * r) * r / r = Real.cos (t * r) := mul_div_cancel_right₀ _ hr
    rwa [heq] at hdiv

lemma hasDerivAt_cos_mul (r t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (s * r)) (-Real.sin (t * r) * r) t := by
  have hmul : HasDerivAt (fun s : ℝ => s * r) r t := by
    simpa using (hasDerivAt_id t).mul_const r
  exact hmul.cos

lemma hasDerivAt_neg_sin_mul_const (r t : ℝ) :
    HasDerivAt (fun s : ℝ => -Real.sin (s * r) * r) (-Real.cos (t * r) * r ^ 2) t := by
  have hmul : HasDerivAt (fun s : ℝ => s * r) r t := by
    simpa using (hasDerivAt_id t).mul_const r
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (s * r)) (Real.cos (t * r) * r) t :=
    hmul.sin
  have h := (hsin.neg).mul_const r
  have heq : -(Real.cos (t * r) * r) * r = -Real.cos (t * r) * r ^ 2 := by ring
  rwa [heq] at h

/-- Closed-form `S³` representation of the geodesic exponential `exp(t X)` in `SU(2)`. -/
def su2ExpS3 (X : Vec3) (t : ℝ) : S3 :=
  ⟨![Real.cos (t * vec3Norm X),
     sincScaled (vec3Norm X) t * X 0,
     sincScaled (vec3Norm X) t * X 1,
     sincScaled (vec3Norm X) t * X 2], by
    unfold sqNorm4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    set r := vec3Norm X
    have hfac : (sincScaled r t * X 0) ^ 2 + (sincScaled r t * X 1) ^ 2 +
        (sincScaled r t * X 2) ^ 2 = sincScaled r t ^ 2 * vec3NormSq X := by
      unfold vec3NormSq; ring
    rw [show Real.cos (t * r) ^ 2 + (sincScaled r t * X 0) ^ 2 + (sincScaled r t * X 1) ^ 2 +
        (sincScaled r t * X 2) ^ 2 = Real.cos (t * r) ^ 2 +
        ((sincScaled r t * X 0) ^ 2 + (sincScaled r t * X 1) ^ 2 +
          (sincScaled r t * X 2) ^ 2) by ring, hfac]
    by_cases hr : r = 0
    · have hnsq : vec3NormSq X = 0 := by
        have h := vec3Norm_sq X
        change r ^ 2 = vec3NormSq X at h
        rw [hr] at h; linarith
      rw [hr, hnsq]; simp
    · unfold sincScaled
      simp only [hr, ↓reduceIte]
      have hnsq : vec3NormSq X = r ^ 2 := (vec3Norm_sq X).symm
      rw [hnsq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hr)]
      exact Real.cos_sq_add_sin_sq (t * r)⟩

/-- Exact closed-form geodesic exponential curve `t ↦ exp(t X)` in `SU2Mat`. -/
def su2Exp (X : Vec3) (t : ℝ) : SU2Mat :=
  s3ToSU2 (su2ExpS3 X t)

lemma su2ToS3_su2Exp (X : Vec3) (t : ℝ) :
    su2ToS3 (su2Exp X t) = su2ExpS3 X t :=
  su2ToS3Homeomorph.right_inv (su2ExpS3 X t)

lemma su2Exp_zero (X : Vec3) : su2Exp X 0 = 1 := by
  apply su2ToS3Homeomorph.injective
  apply Subtype.ext
  funext i
  change (su2ToS3 (su2Exp X 0)).1 i = (su2ToS3 1).1 i
  rw [su2ToS3_su2Exp]
  have h1val : (1 : SU2Mat).val = 1 := rfl
  fin_cases i <;> simp [su2ExpS3, sincScaled_zero, su2ToS3, h1val]

lemma su2Exp_inv (X : Vec3) (t : ℝ) : (su2Exp X t)⁻¹ = su2Exp (-X) t := by
  apply su2ToS3Homeomorph.injective
  apply Subtype.ext
  funext i
  change (su2ToS3 (su2Exp X t)⁻¹).1 i = (su2ToS3 (su2Exp (-X) t)).1 i
  rw [su2ToS3_su2Exp]
  obtain ⟨h0, h1, h2, h3⟩ := su2ToS3_inv_apply (su2Exp X t)
  rw [su2ToS3_su2Exp] at h0 h1 h2 h3
  fin_cases i
  · change (su2ToS3 (su2Exp X t)⁻¹).1 0 = (su2ExpS3 (-X) t).1 0
    rw [h0]; simp [su2ExpS3, vec3Norm_neg]
  · change (su2ToS3 (su2Exp X t)⁻¹).1 1 = (su2ExpS3 (-X) t).1 1
    rw [h1]; simp [su2ExpS3, vec3Norm_neg]
  · change (su2ToS3 (su2Exp X t)⁻¹).1 2 = (su2ExpS3 (-X) t).1 2
    rw [h2]; simp [su2ExpS3, vec3Norm_neg]
  · change (su2ToS3 (su2Exp X t)⁻¹).1 3 = (su2ExpS3 (-X) t).1 3
    rw [h3]; simp [su2ExpS3, vec3Norm_neg]

/-- Quaternion product on `ℝ⁴` matching `SU2Mat` multiplication in `su2ToS3` coordinates. -/
def qMul (p q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 1 * q 0 + p 0 * q 1 - p 3 * q 2 + p 2 * q 3,
    p 2 * q 0 + p 3 * q 1 + p 0 * q 2 - p 1 * q 3,
    p 3 * q 0 - p 2 * q 1 + p 1 * q 2 + p 0 * q 3]

lemma su2ToS3_mul (U V : SU2Mat) :
    (su2ToS3 (U * V)).1 = qMul (su2ToS3 U).1 (su2ToS3 V).1 := by
  rw [su2ToS3_mul_left]
  funext i
  fin_cases i <;>
    simp [quatLeftMat, qMul, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

/-- Embed `X : Vec3` as a pure-imaginary quaternion `(0, X₀, X₁, X₂) : Fin 4 → ℝ`. -/
def embedIm (X : Vec3) : Fin 4 → ℝ :=
  ![0, X 0, X 1, X 2]

/-- Adjoint parallel transport `Ad_g(X)` on `su(2) ≅ Vec3`, corresponding to `g * (0, X) * g⁻¹`. -/
def adAct (g : SU2Mat) (X : Vec3) : Vec3 :=
  let v := qMul (qMul (su2ToS3 g).1 (embedIm X)) (su2ToS3 g⁻¹).1
  ![v 1, v 2, v 3]

lemma qMul_conj_embedIm_zero (g : SU2Mat) (X : Vec3) :
    qMul (qMul (su2ToS3 g).1 (embedIm X)) (su2ToS3 g⁻¹).1 0 = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := su2ToS3_inv_apply g
  simp only [qMul, embedIm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, h0, h1, h2, h3]
  ring

lemma vec3NormSq_adAct (g : SU2Mat) (X : Vec3) :
    vec3NormSq (adAct g X) = vec3NormSq X := by
  have hg : (su2ToS3 g).1 0 ^ 2 + (su2ToS3 g).1 1 ^ 2 +
      (su2ToS3 g).1 2 ^ 2 + (su2ToS3 g).1 3 ^ 2 = 1 := (su2ToS3 g).2
  obtain ⟨h0, h1, h2, h3⟩ := su2ToS3_inv_apply g
  unfold vec3NormSq adAct
  simp only [qMul, embedIm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, h0, h1, h2, h3]
  linear_combination (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) *
    ((su2ToS3 g).1 0 ^ 2 + (su2ToS3 g).1 1 ^ 2 + (su2ToS3 g).1 2 ^ 2 + (su2ToS3 g).1 3 ^ 2 + 1) * hg

lemma vec3Norm_adAct (g : SU2Mat) (X : Vec3) :
    vec3Norm (adAct g X) = vec3Norm X := by
  unfold vec3Norm; rw [vec3NormSq_adAct]

/-- Exact Lie-group conjugation of the exponential curve:
    `g * su2Exp X t * g⁻¹ = su2Exp (adAct g X) t`. -/
theorem conj_su2Exp (g : SU2Mat) (X : Vec3) (t : ℝ) :
    g * su2Exp X t * g⁻¹ = su2Exp (adAct g X) t := by
  apply su2ToS3Homeomorph.injective
  apply Subtype.ext
  funext i
  change (su2ToS3 (g * su2Exp X t * g⁻¹)).1 i = (su2ToS3 (su2Exp (adAct g X) t)).1 i
  rw [su2ToS3_mul, su2ToS3_mul, su2ToS3_su2Exp, su2ToS3_su2Exp]
  have hg : (su2ToS3 g).1 0 ^ 2 + (su2ToS3 g).1 1 ^ 2 +
      (su2ToS3 g).1 2 ^ 2 + (su2ToS3 g).1 3 ^ 2 = 1 := (su2ToS3 g).2
  have hnorm : vec3Norm (adAct g X) = vec3Norm X := vec3Norm_adAct g X
  obtain ⟨h0, h1, h2, h3⟩ := su2ToS3_inv_apply g
  fin_cases i
  · change qMul (qMul (su2ToS3 g).1 (su2ExpS3 X t).1) (su2ToS3 g⁻¹).1 0 = (su2ExpS3 (adAct g X) t).1 0
    simp only [su2ExpS3, hnorm]
    simp only [qMul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      h0, h1, h2, h3]
    linear_combination Real.cos (t * vec3Norm X) * hg
  · change qMul (qMul (su2ToS3 g).1 (su2ExpS3 X t).1) (su2ToS3 g⁻¹).1 1 = (su2ExpS3 (adAct g X) t).1 1
    simp only [su2ExpS3, hnorm]
    simp only [qMul, adAct, embedIm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      h0, h1, h2, h3]
    ring
  · change qMul (qMul (su2ToS3 g).1 (su2ExpS3 X t).1) (su2ToS3 g⁻¹).1 2 = (su2ExpS3 (adAct g X) t).1 2
    simp only [su2ExpS3, hnorm]
    simp only [qMul, adAct, embedIm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      h0, h1, h2, h3]
    ring
  · change qMul (qMul (su2ToS3 g).1 (su2ExpS3 X t).1) (su2ToS3 g⁻¹).1 3 = (su2ExpS3 (adAct g X) t).1 3
    simp only [su2ExpS3, hnorm]
    simp only [qMul, adAct, embedIm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      h0, h1, h2, h3]
    ring

/-- Helper structure packaging a smooth scalar curve's value, 1st derivative (everywhere), and
    2nd derivative at `t = 0`. -/
structure Has2JetScalar (f : ℝ → ℝ) (v₀ v₁ v₂ : ℝ) : Prop where
  val_zero : f 0 = v₀
  exists_deriv : ∃ f' : ℝ → ℝ, (∀ t, HasDerivAt f (f' t) t) ∧ f' 0 = v₁ ∧ HasDerivAt f' v₂ 0

lemma Has2JetScalar.deriv_deriv_zero {f : ℝ → ℝ} {v₀ v₁ v₂ : ℝ} (h : Has2JetScalar f v₀ v₁ v₂) :
    deriv (deriv f) 0 = v₂ := by
  obtain ⟨f', hf', _, hf''⟩ := h.exists_deriv
  have hfun : deriv f = f' := funext fun t => (hf' t).deriv
  rw [hfun]
  exact hf''.deriv

lemma Has2JetScalar.const (c : ℝ) : Has2JetScalar (fun _ => c) c 0 0 :=
  ⟨rfl, ⟨fun _ => 0, fun t => hasDerivAt_const t c, rfl, hasDerivAt_const 0 0⟩⟩

lemma Has2JetScalar.add {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : Has2JetScalar f a₀ a₁ a₂) (hg : Has2JetScalar g b₀ b₁ b₂) :
    Has2JetScalar (fun t => f t + g t) (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) := by
  obtain ⟨f', hf', hf'0, hf''⟩ := hf.exists_deriv
  obtain ⟨g', hg', hg'0, hg''⟩ := hg.exists_deriv
  refine ⟨by simp [hf.val_zero, hg.val_zero],
    ⟨fun t => f' t + g' t, fun t => (hf' t).add (hg' t),
      by simp [hf'0, hg'0], hf''.add hg''⟩⟩

lemma Has2JetScalar.sub {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : Has2JetScalar f a₀ a₁ a₂) (hg : Has2JetScalar g b₀ b₁ b₂) :
    Has2JetScalar (fun t => f t - g t) (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) := by
  obtain ⟨f', hf', hf'0, hf''⟩ := hf.exists_deriv
  obtain ⟨g', hg', hg'0, hg''⟩ := hg.exists_deriv
  refine ⟨by simp [hf.val_zero, hg.val_zero],
    ⟨fun t => f' t - g' t, fun t => (hf' t).sub (hg' t),
      by simp [hf'0, hg'0], hf''.sub hg''⟩⟩

lemma Has2JetScalar.neg {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : Has2JetScalar f a₀ a₁ a₂) :
    Has2JetScalar (fun t => -f t) (-a₀) (-a₁) (-a₂) := by
  obtain ⟨f', hf', hf'0, hf''⟩ := hf.exists_deriv
  refine ⟨by simp [hf.val_zero], ⟨fun t => -f' t, fun t => (hf' t).neg, by simp [hf'0], hf''.neg⟩⟩

lemma Has2JetScalar.const_mul (c : ℝ) {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : Has2JetScalar f a₀ a₁ a₂) :
    Has2JetScalar (fun t => c * f t) (c * a₀) (c * a₁) (c * a₂) := by
  obtain ⟨f', hf', hf'0, hf''⟩ := hf.exists_deriv
  refine ⟨by simp [hf.val_zero],
    ⟨fun t => c * f' t, fun t => (hf' t).const_mul c, by simp [hf'0], hf''.const_mul c⟩⟩

lemma Has2JetScalar.mul {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : Has2JetScalar f a₀ a₁ a₂) (hg : Has2JetScalar g b₀ b₁ b₂) :
    Has2JetScalar (fun t => f t * g t) (a₀ * b₀) (a₁ * b₀ + a₀ * b₁)
      (a₂ * b₀ + 2 * (a₁ * b₁) + a₀ * b₂) := by
  obtain ⟨f', hf', hf'0, hf''⟩ := hf.exists_deriv
  obtain ⟨g', hg', hg'0, hg''⟩ := hg.exists_deriv
  refine ⟨by simp [hf.val_zero, hg.val_zero],
    ⟨fun t => f' t * g t + f t * g' t, fun t => (hf' t).mul (hg' t),
      by simp [hf'0, hg.val_zero, hf.val_zero, hg'0], ?_⟩⟩
  have h1 : HasDerivAt (fun t => f' t * g t) (a₂ * b₀ + a₁ * b₁) 0 := by
    have h := hf''.mul (hg' 0)
    rwa [hg.val_zero, hf'0, hg'0] at h
  have h2 : HasDerivAt (fun t => f t * g' t) (a₁ * b₁ + a₀ * b₂) 0 := by
    have h := (hf' 0).mul hg''
    rwa [hg'0, hf.val_zero, hf'0] at h
  have hsum := h1.add h2
  have heq : a₂ * b₀ + a₁ * b₁ + (a₁ * b₁ + a₀ * b₂) = a₂ * b₀ + 2 * (a₁ * b₁) + a₀ * b₂ := by ring
  rwa [heq] at hsum

lemma Has2JetScalar.finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (v₀ v₁ v₂ : ι → ℝ)
    (h : ∀ i ∈ s, Has2JetScalar (f i) (v₀ i) (v₁ i) (v₂ i)) :
    Has2JetScalar (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, v₀ i) (∑ i ∈ s, v₁ i) (∑ i ∈ s, v₂ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Has2JetScalar.const 0
  | @insert a u ha ih =>
    have ha' := h a (Finset.mem_insert_self a u)
    have hu' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hsum := ha'.add hu'
    simpa [Finset.sum_insert ha] using hsum

/-- Coordinatewise 2-jet for curves `c : ℝ → (Fin 4 → ℝ)`. -/
def Has2Jet4 (c : ℝ → (Fin 4 → ℝ)) (v₀ v₁ v₂ : Fin 4 → ℝ) : Prop :=
  ∀ i : Fin 4, Has2JetScalar (fun t => c t i) (v₀ i) (v₁ i) (v₂ i)

lemma Has2Jet4.const (v : Fin 4 → ℝ) : Has2Jet4 (fun _ => v) v 0 0 :=
  fun i => Has2JetScalar.const (v i)

lemma Has2Jet4.mulQ {c d : ℝ → (Fin 4 → ℝ)} {a₀ a₁ a₂ b₀ b₁ b₂ : Fin 4 → ℝ}
    (hc : Has2Jet4 c a₀ a₁ a₂) (hd : Has2Jet4 d b₀ b₁ b₂) :
    Has2Jet4 (fun t => qMul (c t) (d t))
      (qMul a₀ b₀)
      (qMul a₁ b₀ + qMul a₀ b₁)
      (qMul a₂ b₀ + (2 : ℝ) • qMul a₁ b₁ + qMul a₀ b₂) := by
  intro i
  fin_cases i
  · change Has2JetScalar (fun t => qMul (c t) (d t) 0) (qMul a₀ b₀ 0)
      ((qMul a₁ b₀ + qMul a₀ b₁) 0) ((qMul a₂ b₀ + (2 : ℝ) • qMul a₁ b₁ + qMul a₀ b₂) 0)
    simp only [qMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    have h := (((hc 0).mul (hd 0)).sub ((hc 1).mul (hd 1))).sub ((hc 2).mul (hd 2)) |>.sub
      ((hc 3).mul (hd 3))
    convert h using 1 <;> ring
  · change Has2JetScalar (fun t => qMul (c t) (d t) 1) (qMul a₀ b₀ 1)
      ((qMul a₁ b₀ + qMul a₀ b₁) 1) ((qMul a₂ b₀ + (2 : ℝ) • qMul a₁ b₁ + qMul a₀ b₂) 1)
    simp only [qMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    have h := (((hc 1).mul (hd 0)).add ((hc 0).mul (hd 1))).sub ((hc 3).mul (hd 2)) |>.add
      ((hc 2).mul (hd 3))
    convert h using 1 <;> ring
  · change Has2JetScalar (fun t => qMul (c t) (d t) 2) (qMul a₀ b₀ 2)
      ((qMul a₁ b₀ + qMul a₀ b₁) 2) ((qMul a₂ b₀ + (2 : ℝ) • qMul a₁ b₁ + qMul a₀ b₂) 2)
    simp only [qMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h := (((hc 2).mul (hd 0)).add ((hc 3).mul (hd 1))).add ((hc 0).mul (hd 2)) |>.sub
      ((hc 1).mul (hd 3))
    convert h using 1 <;> ring
  · change Has2JetScalar (fun t => qMul (c t) (d t) 3) (qMul a₀ b₀ 3)
      ((qMul a₁ b₀ + qMul a₀ b₁) 3) ((qMul a₂ b₀ + (2 : ℝ) • qMul a₁ b₁ + qMul a₀ b₂) 3)
    simp only [qMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have h := (((hc 3).mul (hd 0)).sub ((hc 2).mul (hd 1))).add ((hc 1).mul (hd 2)) |>.add
      ((hc 0).mul (hd 3))
    convert h using 1 <;> ring

/-- Exact 2-jet of the geodesic exponential `t ↦ su2ToS3 (su2Exp X t)` at `t = 0`. -/
lemma has2Jet4_su2Exp (X : Vec3) :
    Has2Jet4 (fun t => (su2ToS3 (su2Exp X t)).1)
      ![1, 0, 0, 0] (embedIm X) ![-vec3NormSq X, 0, 0, 0] := by
  intro i
  have hrew : (fun t => (su2ToS3 (su2Exp X t)).1 i) = fun t => (su2ExpS3 X t).1 i := by
    funext t; rw [su2ToS3_su2Exp]
  rw [hrew]
  fin_cases i
  · refine ⟨by simp [su2ExpS3], ⟨fun t => -Real.sin (t * vec3Norm X) * vec3Norm X,
      fun t => hasDerivAt_cos_mul (vec3Norm X) t, by simp [embedIm], ?_⟩⟩
    have h := hasDerivAt_neg_sin_mul_const (vec3Norm X) 0
    simpa [vec3Norm_sq] using h
  · refine ⟨by simp [su2ExpS3, sincScaled_zero],
      ⟨fun t => Real.cos (t * vec3Norm X) * X 0,
        fun t => (hasDerivAt_sincScaled (vec3Norm X) t).mul_const (X 0),
        by simp [embedIm], ?_⟩⟩
    simpa using (hasDerivAt_cos_mul (vec3Norm X) 0).mul_const (X 0)
  · refine ⟨by simp [su2ExpS3, sincScaled_zero],
      ⟨fun t => Real.cos (t * vec3Norm X) * X 1,
        fun t => (hasDerivAt_sincScaled (vec3Norm X) t).mul_const (X 1),
        by simp [embedIm], ?_⟩⟩
    simpa using (hasDerivAt_cos_mul (vec3Norm X) 0).mul_const (X 1)
  · refine ⟨by simp [su2ExpS3, sincScaled_zero],
      ⟨fun t => Real.cos (t * vec3Norm X) * X 2,
        fun t => (hasDerivAt_sincScaled (vec3Norm X) t).mul_const (X 2),
        by simp [embedIm], ?_⟩⟩
    simpa using (hasDerivAt_cos_mul (vec3Norm X) 0).mul_const (X 2)

/-- Exact 2-jet of `t ↦ -halfReTr (A * su2Exp X t)` at `t = 0`. -/
lemma has2JetScalar_neg_halfReTr_mul_exp (A : SU2Mat) (X : Vec3) :
    Has2JetScalar (fun t => -halfReTr (A * su2Exp X t))
      (-halfReTr A)
      (vec3Dot (su2Im A) X)
      (halfReTr A * vec3NormSq X) := by
  have h4 := (Has2Jet4.const (su2ToS3 A).1).mulQ (has2Jet4_su2Exp X)
  have h0 := (h4 0).neg
  have hfun : (fun t => -halfReTr (A * su2Exp X t)) =
      fun t => -qMul (su2ToS3 A).1 (su2ToS3 (su2Exp X t)).1 0 := by
    funext t
    rw [halfReTr_eq_coord0]
    change -(su2ToS3 (A * su2Exp X t)).1 0 = _
    rw [su2ToS3_mul]
  rw [hfun]
  convert h0 using 1
  · rw [halfReTr_eq_coord0]
    change -(su2ToS3 A).1 0 = _
    simp [qMul]
  · simp [qMul, vec3Dot, su2Im, embedIm]
    ring
  · rw [halfReTr_eq_coord0]
    change (su2ToS3 A).1 0 * vec3NormSq X = _
    simp [qMul]

/-- **Exact single-link second derivative (`A * exp(t X)`):**
    `deriv (deriv (fun t => -halfReTr (A * su2Exp X t))) 0 = halfReTr A * vec3NormSq X`. -/
theorem hasDerivAt_second_neg_halfReTr_mul_exp (A : SU2Mat) (X : Vec3) :
    deriv (deriv (fun t => -halfReTr (A * su2Exp X t))) 0 = halfReTr A * vec3NormSq X :=
  (has2JetScalar_neg_halfReTr_mul_exp A X).deriv_deriv_zero

/-- Exact 2-jet of `t ↦ -halfReTr (su2Exp (-X) t * A)` at `t = 0`. -/
lemma has2JetScalar_neg_halfReTr_exp_neg_mul (A : SU2Mat) (X : Vec3) :
    Has2JetScalar (fun t => -halfReTr (su2Exp (-X) t * A))
      (-halfReTr A)
      (vec3Dot (su2Im A) (-X))
      (halfReTr A * vec3NormSq X) := by
  have hfun : (fun t => -halfReTr (su2Exp (-X) t * A)) =
      fun t => -halfReTr (A * su2Exp (-X) t) := by
    funext t; rw [halfReTr_mul_comm]
  rw [hfun, ← vec3NormSq_neg X]
  exact has2JetScalar_neg_halfReTr_mul_exp A (-X)

/-- **Exact single-link second derivative (`exp(-t X) * A`):**
    `deriv (deriv (fun t => -halfReTr (su2Exp (-X) t * A))) 0 = halfReTr A * vec3NormSq X`. -/
theorem hasDerivAt_second_neg_halfReTr_exp_neg_mul (A : SU2Mat) (X : Vec3) :
    deriv (deriv (fun t => -halfReTr (su2Exp (-X) t * A))) 0 = halfReTr A * vec3NormSq X :=
  (has2JetScalar_neg_halfReTr_exp_neg_mul A X).deriv_deriv_zero

/-- Pairwise commutator sum `2 • ∑_{1 ≤ i < j ≤ 4} (Y_i × Y_j)` for a 4-tuple of `su(2)` vectors. -/
def fourPairComm (Y₁ Y₂ Y₃ Y₄ : Vec3) : Vec3 :=
  (2 : ℝ) • (vec3Cross Y₁ Y₂ + vec3Cross Y₁ Y₃ + vec3Cross Y₁ Y₄ +
    vec3Cross Y₂ Y₃ + vec3Cross Y₂ Y₄ + vec3Cross Y₃ Y₄)

/-- Exact 2-jet of `t ↦ su2Exp Y₁ t * su2Exp Y₂ t` at `t = 0`. -/
lemma has2Jet4_twoExp (Y₁ Y₂ : Vec3) :
    Has2Jet4 (fun t => (su2ToS3 (su2Exp Y₁ t * su2Exp Y₂ t)).1)
      ![1, 0, 0, 0]
      (embedIm (Y₁ + Y₂))
      ![-vec3NormSq (Y₁ + Y₂),
        2 * vec3Cross Y₁ Y₂ 0, 2 * vec3Cross Y₁ Y₂ 1, 2 * vec3Cross Y₁ Y₂ 2] := by
  have h := (has2Jet4_su2Exp Y₁).mulQ (has2Jet4_su2Exp Y₂)
  have hfun : (fun t => (su2ToS3 (su2Exp Y₁ t * su2Exp Y₂ t)).1) =
      fun t => qMul (su2ToS3 (su2Exp Y₁ t)).1 (su2ToS3 (su2Exp Y₂ t)).1 := by
    funext t; exact su2ToS3_mul _ _
  rw [hfun]
  convert h using 1
  · funext i; fin_cases i <;> simp [qMul]
  · funext i; fin_cases i <;> simp [qMul, embedIm]
  · funext i; fin_cases i <;>
      simp [qMul, embedIm, vec3NormSq, vec3Cross] <;> ring

/-- Exact 2-jet of `t ↦ -halfReTr (A * su2Exp Y₁ t * su2Exp Y₂ t * su2Exp Y₃ t * su2Exp Y₄ t)`. -/
lemma has2JetScalar_neg_halfReTr_fourExp (A : SU2Mat) (Y₁ Y₂ Y₃ Y₄ : Vec3) :
    Has2JetScalar
      (fun t => -halfReTr (A * su2Exp Y₁ t * su2Exp Y₂ t * su2Exp Y₃ t * su2Exp Y₄ t))
      (-halfReTr A)
      (vec3Dot (su2Im A) (Y₁ + Y₂ + Y₃ + Y₄))
      (halfReTr A * vec3NormSq (Y₁ + Y₂ + Y₃ + Y₄) +
        vec3Dot (su2Im A) (fourPairComm Y₁ Y₂ Y₃ Y₄)) := by
  have h12 := has2Jet4_twoExp Y₁ Y₂
  have h34 := has2Jet4_twoExp Y₃ Y₄
  have h1234 := h12.mulQ h34
  have hall := (Has2Jet4.const (su2ToS3 A).1).mulQ h1234
  have h0 := (hall 0).neg
  have hfun : (fun t => -halfReTr (A * su2Exp Y₁ t * su2Exp Y₂ t * su2Exp Y₃ t * su2Exp Y₄ t)) =
      fun t => -qMul (su2ToS3 A).1
        (qMul (su2ToS3 (su2Exp Y₁ t * su2Exp Y₂ t)).1
              (su2ToS3 (su2Exp Y₃ t * su2Exp Y₄ t)).1) 0 := by
    funext t
    rw [halfReTr_eq_coord0]
    have hassoc : A * su2Exp Y₁ t * su2Exp Y₂ t * su2Exp Y₃ t * su2Exp Y₄ t =
        A * ((su2Exp Y₁ t * su2Exp Y₂ t) * (su2Exp Y₃ t * su2Exp Y₄ t)) := by group
    rw [hassoc]
    change -(su2ToS3 (A * ((su2Exp Y₁ t * su2Exp Y₂ t) * (su2Exp Y₃ t * su2Exp Y₄ t)))).1 0 = _
    rw [su2ToS3_mul, su2ToS3_mul]
  rw [hfun]
  convert h0 using 1
  · rw [halfReTr_eq_coord0]
    change -(su2ToS3 A).1 0 = _
    simp [qMul]
  · simp [qMul, embedIm, vec3Dot, su2Im]
    ring
  · rw [halfReTr_eq_coord0]
    change (su2ToS3 A).1 0 * vec3NormSq (Y₁ + Y₂ + Y₃ + Y₄) +
      vec3Dot (su2Im A) (fourPairComm Y₁ Y₂ Y₃ Y₄) = _
    simp only [qMul, embedIm, vec3NormSq, vec3Dot, su2Im, fourPairComm, vec3Cross,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring

/-- Parallel-transported 4-link tangent tuple `(Y₁, Y₂, Y₃, Y₄)` for the plaquette curve
    `U_p(t) = (a₁ * exp(X₁ t)) * (a₂ * exp(X₂ t)) * (a₃ * exp(X₃ t))⁻¹ * (a₄ * exp(X₄ t))⁻¹`. -/
def fourLinkY1 (a₂ a₃ a₄ : SU2Mat) (X₁ : Vec3) : Vec3 := adAct (a₄ * a₃ * a₂⁻¹) X₁
def fourLinkY2 (a₃ a₄ : SU2Mat) (X₂ : Vec3) : Vec3 := adAct (a₄ * a₃) X₂
def fourLinkY3 (a₃ a₄ : SU2Mat) (X₃ : Vec3) : Vec3 := adAct (a₄ * a₃) (-X₃)
def fourLinkY4 (a₄ : SU2Mat) (X₄ : Vec3) : Vec3 := adAct a₄ (-X₄)

/-- Exact parallel-transport factorization of the 4-link plaquette curve. -/
lemma fourProd_exp_eq (a₁ a₂ a₃ a₄ : SU2Mat) (X₁ X₂ X₃ X₄ : Vec3) (t : ℝ) :
    (a₁ * su2Exp X₁ t) * (a₂ * su2Exp X₂ t) * (a₃ * su2Exp X₃ t)⁻¹ * (a₄ * su2Exp X₄ t)⁻¹ =
      (a₁ * a₂ * a₃⁻¹ * a₄⁻¹) *
        su2Exp (fourLinkY1 a₂ a₃ a₄ X₁) t *
        su2Exp (fourLinkY2 a₃ a₄ X₂) t *
        su2Exp (fourLinkY3 a₃ a₄ X₃) t *
        su2Exp (fourLinkY4 a₄ X₄) t := by
  unfold fourLinkY1 fourLinkY2 fourLinkY3 fourLinkY4
  rw [← conj_su2Exp, ← conj_su2Exp, ← conj_su2Exp, ← conj_su2Exp,
    mul_inv_rev, mul_inv_rev, su2Exp_inv, su2Exp_inv]
  group

/-- Exact 2-jet of the 4-link plaquette curve `t ↦ -halfReTr (U_p t)` at `t = 0`. -/
lemma has2JetScalar_neg_halfReTr_fourProd (a₁ a₂ a₃ a₄ : SU2Mat) (X₁ X₂ X₃ X₄ : Vec3) :
    let U₀ := a₁ * a₂ * a₃⁻¹ * a₄⁻¹
    let Y₁ := fourLinkY1 a₂ a₃ a₄ X₁
    let Y₂ := fourLinkY2 a₃ a₄ X₂
    let Y₃ := fourLinkY3 a₃ a₄ X₃
    let Y₄ := fourLinkY4 a₄ X₄
    Has2JetScalar
      (fun t => -halfReTr ((a₁ * su2Exp X₁ t) * (a₂ * su2Exp X₂ t) *
        (a₃ * su2Exp X₃ t)⁻¹ * (a₄ * su2Exp X₄ t)⁻¹))
      (-halfReTr U₀)
      (vec3Dot (su2Im U₀) (Y₁ + Y₂ + Y₃ + Y₄))
      (halfReTr U₀ * vec3NormSq (Y₁ + Y₂ + Y₃ + Y₄) +
        vec3Dot (su2Im U₀) (fourPairComm Y₁ Y₂ Y₃ Y₄)) := by
  dsimp only
  have hfun : (fun t => -halfReTr ((a₁ * su2Exp X₁ t) * (a₂ * su2Exp X₂ t) *
        (a₃ * su2Exp X₃ t)⁻¹ * (a₄ * su2Exp X₄ t)⁻¹)) =
      fun t => -halfReTr ((a₁ * a₂ * a₃⁻¹ * a₄⁻¹) *
        su2Exp (fourLinkY1 a₂ a₃ a₄ X₁) t * su2Exp (fourLinkY2 a₃ a₄ X₂) t *
        su2Exp (fourLinkY3 a₃ a₄ X₃) t * su2Exp (fourLinkY4 a₄ X₄) t) := by
    funext t; rw [fourProd_exp_eq]
  rw [hfun]
  exact has2JetScalar_neg_halfReTr_fourExp _ _ _ _ _

/-- **Exact 4-link plaquette second derivative:**
    `deriv (deriv (fun t => -halfReTr (U_p t))) 0 = halfReTr (U_p 0) * ‖Y₁ + Y₂ + Y₃ + Y₄‖² + su2Im (U_p 0) · (2 ∑_{i<j} Y_i × Y_j)`. -/
theorem hasDerivAt_second_neg_halfReTr_fourProd (a₁ a₂ a₃ a₄ : SU2Mat) (X₁ X₂ X₃ X₄ : Vec3) :
    let U₀ := a₁ * a₂ * a₃⁻¹ * a₄⁻¹
    let Y₁ := fourLinkY1 a₂ a₃ a₄ X₁
    let Y₂ := fourLinkY2 a₃ a₄ X₂
    let Y₃ := fourLinkY3 a₃ a₄ X₃
    let Y₄ := fourLinkY4 a₄ X₄
    deriv (deriv (fun t => -halfReTr ((a₁ * su2Exp X₁ t) * (a₂ * su2Exp X₂ t) *
        (a₃ * su2Exp X₃ t)⁻¹ * (a₄ * su2Exp X₄ t)⁻¹))) 0 =
      halfReTr U₀ * vec3NormSq (Y₁ + Y₂ + Y₃ + Y₄) +
        vec3Dot (su2Im U₀) (fourPairComm Y₁ Y₂ Y₃ Y₄) :=
  (has2JetScalar_neg_halfReTr_fourProd a₁ a₂ a₃ a₄ X₁ X₂ X₃ X₄).deriv_deriv_zero

/-- Commutator inner-product bound for a 4-tuple of tangent vectors:
    `|vec3Dot (su2Im U₀) (fourPairComm Y₁ Y₂ Y₃ Y₄)| ≤ 3 * Real.sqrt (2 * (1 - halfReTr U₀)) * (‖Y₁‖² + ‖Y₂‖² + ‖Y₃‖² + ‖Y₄‖²)`. -/
lemma abs_vec3Dot_su2Im_fourPairComm_le (U₀ : SU2Mat) (Y₁ Y₂ Y₃ Y₄ : Vec3) :
    |vec3Dot (su2Im U₀) (fourPairComm Y₁ Y₂ Y₃ Y₄)| ≤
      3 * Real.sqrt (2 * (1 - halfReTr U₀)) *
        (vec3NormSq Y₁ + vec3NormSq Y₂ + vec3NormSq Y₃ + vec3NormSq Y₄) := by
  unfold fourPairComm
  rw [vec3Dot_smul_right, vec3Dot_add_right, vec3Dot_add_right, vec3Dot_add_right,
    vec3Dot_add_right, vec3Dot_add_right]
  have htri : |2 * (vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₂) +
      vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₃) +
      vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₄) +
      vec3Dot (su2Im U₀) (vec3Cross Y₂ Y₃) +
      vec3Dot (su2Im U₀) (vec3Cross Y₂ Y₄) +
      vec3Dot (su2Im U₀) (vec3Cross Y₃ Y₄))| ≤
      2 * (|vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₂)| +
        |vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₃)| +
        |vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₄)| +
        |vec3Dot (su2Im U₀) (vec3Cross Y₂ Y₃)| +
        |vec3Dot (su2Im U₀) (vec3Cross Y₂ Y₄)| +
        |vec3Dot (su2Im U₀) (vec3Cross Y₃ Y₄)|) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 := abs_add_le (vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₂) +
      vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₃) +
      vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₄) +
      vec3Dot (su2Im U₀) (vec3Cross Y₂ Y₃) +
      vec3Dot (su2Im U₀) (vec3Cross Y₂ Y₄)) (vec3Dot (su2Im U₀) (vec3Cross Y₃ Y₄))
    have h2 := abs_add_le (vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₂) +
      vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₃) +
      vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₄) +
      vec3Dot (su2Im U₀) (vec3Cross Y₂ Y₃)) (vec3Dot (su2Im U₀) (vec3Cross Y₂ Y₄))
    have h3 := abs_add_le (vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₂) +
      vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₃) +
      vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₄)) (vec3Dot (su2Im U₀) (vec3Cross Y₂ Y₃))
    have h4 := abs_add_le (vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₂) +
      vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₃)) (vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₄))
    have h5 := abs_add_le (vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₂))
      (vec3Dot (su2Im U₀) (vec3Cross Y₁ Y₃))
    linarith
  have h12 := abs_vec3Dot_le (su2Im U₀) (vec3Cross Y₁ Y₂)
  have h13 := abs_vec3Dot_le (su2Im U₀) (vec3Cross Y₁ Y₃)
  have h14 := abs_vec3Dot_le (su2Im U₀) (vec3Cross Y₁ Y₄)
  have h23 := abs_vec3Dot_le (su2Im U₀) (vec3Cross Y₂ Y₃)
  have h24 := abs_vec3Dot_le (su2Im U₀) (vec3Cross Y₂ Y₄)
  have h34 := abs_vec3Dot_le (su2Im U₀) (vec3Cross Y₃ Y₄)
  have hc12 := two_mul_vec3Norm_cross_le Y₁ Y₂
  have hc13 := two_mul_vec3Norm_cross_le Y₁ Y₃
  have hc14 := two_mul_vec3Norm_cross_le Y₁ Y₄
  have hc23 := two_mul_vec3Norm_cross_le Y₂ Y₃
  have hc24 := two_mul_vec3Norm_cross_le Y₂ Y₄
  have hc34 := two_mul_vec3Norm_cross_le Y₃ Y₄
  have him := vec3Norm_su2Im_le U₀
  have him_nn := vec3Norm_nonneg (su2Im U₀)
  have hsum_nn : 0 ≤ vec3NormSq Y₁ + vec3NormSq Y₂ + vec3NormSq Y₃ + vec3NormSq Y₄ := by
    linarith [vec3NormSq_nonneg Y₁, vec3NormSq_nonneg Y₂, vec3NormSq_nonneg Y₃, vec3NormSq_nonneg Y₄]
  have hstep1 : 2 * (vec3Norm (vec3Cross Y₁ Y₂) + vec3Norm (vec3Cross Y₁ Y₃) +
      vec3Norm (vec3Cross Y₁ Y₄) + vec3Norm (vec3Cross Y₂ Y₃) +
      vec3Norm (vec3Cross Y₂ Y₄) + vec3Norm (vec3Cross Y₃ Y₄)) ≤
      3 * (vec3NormSq Y₁ + vec3NormSq Y₂ + vec3NormSq Y₃ + vec3NormSq Y₄) := by
    linarith
  have hstep2 : vec3Norm (su2Im U₀) * (2 * (vec3Norm (vec3Cross Y₁ Y₂) +
      vec3Norm (vec3Cross Y₁ Y₃) + vec3Norm (vec3Cross Y₁ Y₄) +
      vec3Norm (vec3Cross Y₂ Y₃) + vec3Norm (vec3Cross Y₂ Y₄) +
      vec3Norm (vec3Cross Y₃ Y₄))) ≤
      Real.sqrt (2 * (1 - halfReTr U₀)) *
        (3 * (vec3NormSq Y₁ + vec3NormSq Y₂ + vec3NormSq Y₃ + vec3NormSq Y₄)) := by
    calc vec3Norm (su2Im U₀) * _
        ≤ vec3Norm (su2Im U₀) * (3 * (vec3NormSq Y₁ + vec3NormSq Y₂ + vec3NormSq Y₃ + vec3NormSq Y₄)) :=
          mul_le_mul_of_nonneg_left hstep1 him_nn
      _ ≤ Real.sqrt (2 * (1 - halfReTr U₀)) *
            (3 * (vec3NormSq Y₁ + vec3NormSq Y₂ + vec3NormSq Y₃ + vec3NormSq Y₄)) :=
          mul_le_mul_of_nonneg_right him (by linarith)
  linarith

/-- **Section 1 Main Plaquette Second-Variation Lower Bound:**
    `deriv (deriv (fun t => -halfReTr (U_p t))) 0 ≥ (1 - d_p) * ‖Y₁ + Y₂ + Y₃ + Y₄‖² - 3 √(2 d_p) * (‖X₁‖² + ‖X₂‖² + ‖X₃‖² + ‖X₄‖²)`,
    where `d_p = 1 - halfReTr (U_p 0)`. -/
theorem second_neg_halfReTr_fourProd_ge (a₁ a₂ a₃ a₄ : SU2Mat) (X₁ X₂ X₃ X₄ : Vec3) :
    let U₀ := a₁ * a₂ * a₃⁻¹ * a₄⁻¹
    let Y₁ := fourLinkY1 a₂ a₃ a₄ X₁
    let Y₂ := fourLinkY2 a₃ a₄ X₂
    let Y₃ := fourLinkY3 a₃ a₄ X₃
    let Y₄ := fourLinkY4 a₄ X₄
    (1 - (1 - halfReTr U₀)) * vec3NormSq (Y₁ + Y₂ + Y₃ + Y₄) -
      3 * Real.sqrt (2 * (1 - halfReTr U₀)) *
        (vec3NormSq X₁ + vec3NormSq X₂ + vec3NormSq X₃ + vec3NormSq X₄) ≤
      deriv (deriv (fun t => -halfReTr ((a₁ * su2Exp X₁ t) * (a₂ * su2Exp X₂ t) *
        (a₃ * su2Exp X₃ t)⁻¹ * (a₄ * su2Exp X₄ t)⁻¹))) 0 := by
  dsimp only
  rw [hasDerivAt_second_neg_halfReTr_fourProd]
  have hY1 : vec3NormSq (fourLinkY1 a₂ a₃ a₄ X₁) = vec3NormSq X₁ := vec3NormSq_adAct _ _
  have hY2 : vec3NormSq (fourLinkY2 a₃ a₄ X₂) = vec3NormSq X₂ := vec3NormSq_adAct _ _
  have hY3 : vec3NormSq (fourLinkY3 a₃ a₄ X₃) = vec3NormSq X₃ := by
    unfold fourLinkY3; rw [vec3NormSq_adAct, vec3NormSq_neg]
  have hY4 : vec3NormSq (fourLinkY4 a₄ X₄) = vec3NormSq X₄ := by
    unfold fourLinkY4; rw [vec3NormSq_adAct, vec3NormSq_neg]
  have habs := abs_vec3Dot_su2Im_fourPairComm_le (a₁ * a₂ * a₃⁻¹ * a₄⁻¹)
    (fourLinkY1 a₂ a₃ a₄ X₁) (fourLinkY2 a₃ a₄ X₂)
    (fourLinkY3 a₃ a₄ X₃) (fourLinkY4 a₄ X₄)
  rw [hY1, hY2, hY3, hY4] at habs
  have hneg := neg_abs_le (vec3Dot (su2Im (a₁ * a₂ * a₃⁻¹ * a₄⁻¹))
    (fourPairComm (fourLinkY1 a₂ a₃ a₄ X₁) (fourLinkY2 a₃ a₄ X₂)
      (fourLinkY3 a₃ a₄ X₃) (fourLinkY4 a₄ X₄)))
  linarith

end SU2LieAlgebraSecondVariation

-- ============================================================================
-- Section 2: Exact Nonlinear Riemannian Hessian Lower Bound on the Actual 4D
--            SU(2) Two-Neighbor Pinned Wilson Action (`L ≥ 2`, `β ≥ 0`)
-- ============================================================================

section TwoNeighborPinnedHessian

variable {L : ℕ} [NeZero L]

/-- Exact `ψ₀`-free two-neighbor pinned negative log-density (action) on `spatialTorus3D L`. -/
def twoNeighborPinnedAction (L : ℕ) [NeZero L] (β : ℝ)
    (U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)) : ℝ :=
  -β * (∑ e : (spatialTorus3D L).Edge,
      (halfReTr ((U_prev e)⁻¹ * U₀ e) + halfReTr ((U₀ e)⁻¹ * U_next e)) +
    ∑ q : (spatialTorus3D L).Plaq, halfReTr (plaqHolonomy (spatialTorus3D L) U₀ q))

/-- Exact match with `pinnedCentralSliceWeight` from `SU2PinnedSliceHGRRelayBridge`:
    `pinnedCentralSliceWeight = exp (-twoNeighborPinnedAction)`. -/
theorem pinnedCentralSliceWeight_eq_exp_neg_action (β : ℝ)
    (U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)) :
    pinnedCentralSliceWeight (spatialTorus3D L) β U_prev U_next U₀ =
      Real.exp (-twoNeighborPinnedAction L β U_prev U_next U₀) := by
  unfold pinnedCentralSliceWeight twoNeighborPinnedAction spatialWilsonAction interSliceKinetic
  congr 1
  have hkin1 : ∑ e : (spatialTorus3D L).Edge, halfReTr (U_prev e * (U₀ e)⁻¹) =
      ∑ e : (spatialTorus3D L).Edge, halfReTr ((U_prev e)⁻¹ * U₀ e) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← SU2WilsonLocalPlaqJumpMoment.halfReTr_inv ((U_prev e)⁻¹ * U₀ e)]
    have heq : ((U_prev e)⁻¹ * U₀ e)⁻¹ = (U₀ e)⁻¹ * U_prev e := by group
    rw [heq, halfReTr_mul_comm]
  have hkin2 : ∑ e : (spatialTorus3D L).Edge, halfReTr (U₀ e * (U_next e)⁻¹) =
      ∑ e : (spatialTorus3D L).Edge, halfReTr ((U₀ e)⁻¹ * U_next e) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← SU2WilsonLocalPlaqJumpMoment.halfReTr_inv ((U₀ e)⁻¹ * U_next e)]
    have heq : ((U₀ e)⁻¹ * U_next e)⁻¹ = (U_next e)⁻¹ * U₀ e := by group
    rw [heq, halfReTr_mul_comm]
  rw [hkin1, hkin2, Finset.sum_add_distrib]
  ring

/-- Geodesic curve on `SpatialConfig (spatialTorus3D L)` in tangent direction `X`. -/
def sliceExpCurve (U₀ : SpatialConfig (spatialTorus3D L))
    (X : (spatialTorus3D L).Edge → Vec3) (t : ℝ) : SpatialConfig (spatialTorus3D L) :=
  fun e => U₀ e * su2Exp (X e) t

/-- Exact Riemannian Hessian quadratic form of `twoNeighborPinnedAction` along `sliceExpCurve`. -/
def twoNeighborPinnedHessian (L : ℕ) [NeZero L] (β : ℝ)
    (U_prev U_next U₀ : SpatialConfig (spatialTorus3D L))
    (X : (spatialTorus3D L).Edge → Vec3) : ℝ :=
  deriv (deriv (fun t => twoNeighborPinnedAction L β U_prev U_next (sliceExpCurve U₀ X t))) 0

/-- Covariant plaquette curl `d_U X (q) = Y₁ + Y₂ + Y₃ + Y₄ : Vec3` on spatial plaquette `q`. -/
def covPlaqCurl (U₀ : SpatialConfig (spatialTorus3D L))
    (X : (spatialTorus3D L).Edge → Vec3) (q : (spatialTorus3D L).Plaq) : Vec3 :=
  let e0 := (spatialTorus3D L).p0 q
  let e1 := (spatialTorus3D L).p1 q
  let e2 := (spatialTorus3D L).p2 q
  let e3 := (spatialTorus3D L).p3 q
  fourLinkY1 (U₀ e1) (U₀ e2) (U₀ e3) (X e0) +
    fourLinkY2 (U₀ e2) (U₀ e3) (X e1) +
    fourLinkY3 (U₀ e2) (U₀ e3) (X e2) +
    fourLinkY4 (U₀ e3) (X e3)

/-- Covariant plaquette commutator `2 ∑_{i<j} (Y_i × Y_j) : Vec3` on spatial plaquette `q`. -/
def covPlaqComm (U₀ : SpatialConfig (spatialTorus3D L))
    (X : (spatialTorus3D L).Edge → Vec3) (q : (spatialTorus3D L).Plaq) : Vec3 :=
  let e0 := (spatialTorus3D L).p0 q
  let e1 := (spatialTorus3D L).p1 q
  let e2 := (spatialTorus3D L).p2 q
  let e3 := (spatialTorus3D L).p3 q
  fourPairComm
    (fourLinkY1 (U₀ e1) (U₀ e2) (U₀ e3) (X e0))
    (fourLinkY2 (U₀ e2) (U₀ e3) (X e1))
    (fourLinkY3 (U₀ e2) (U₀ e3) (X e2))
    (fourLinkY4 (U₀ e3) (X e3))

/-- **Exact Second-Variation Formula for the Two-Neighbor Pinned Wilson Action:** -/
theorem twoNeighborPinnedHessian_eq (β : ℝ)
    (U_prev U_next U₀ : SpatialConfig (spatialTorus3D L))
    (X : (spatialTorus3D L).Edge → Vec3) :
    twoNeighborPinnedHessian L β U_prev U_next U₀ X =
      β * (∑ e : (spatialTorus3D L).Edge,
          (halfReTr ((U_prev e)⁻¹ * U₀ e) + halfReTr ((U₀ e)⁻¹ * U_next e)) * vec3NormSq (X e) +
        ∑ q : (spatialTorus3D L).Plaq,
          (halfReTr (plaqHolonomy (spatialTorus3D L) U₀ q) * vec3NormSq (covPlaqCurl U₀ X q) +
            vec3Dot (su2Im (plaqHolonomy (spatialTorus3D L) U₀ q)) (covPlaqComm U₀ X q))) := by
  unfold twoNeighborPinnedHessian
  have hfun : (fun t => twoNeighborPinnedAction L β U_prev U_next (sliceExpCurve U₀ X t)) =
      fun t => β * (∑ e : (spatialTorus3D L).Edge,
          (-halfReTr (((U_prev e)⁻¹ * U₀ e) * su2Exp (X e) t) +
            -halfReTr (su2Exp (-(X e)) t * ((U₀ e)⁻¹ * U_next e))) +
        ∑ q : (spatialTorus3D L).Plaq,
          -halfReTr ((U₀ ((spatialTorus3D L).p0 q) * su2Exp (X ((spatialTorus3D L).p0 q)) t) *
            (U₀ ((spatialTorus3D L).p1 q) * su2Exp (X ((spatialTorus3D L).p1 q)) t) *
            (U₀ ((spatialTorus3D L).p2 q) * su2Exp (X ((spatialTorus3D L).p2 q)) t)⁻¹ *
            (U₀ ((spatialTorus3D L).p3 q) * su2Exp (X ((spatialTorus3D L).p3 q)) t)⁻¹)) := by
    funext t
    unfold twoNeighborPinnedAction sliceExpCurve plaqHolonomy
    have h1 : ∀ e : (spatialTorus3D L).Edge,
        (U_prev e)⁻¹ * (U₀ e * su2Exp (X e) t) = ((U_prev e)⁻¹ * U₀ e) * su2Exp (X e) t := by
      intro e; group
    have h2 : ∀ e : (spatialTorus3D L).Edge,
        (U₀ e * su2Exp (X e) t)⁻¹ * U_next e = su2Exp (-(X e)) t * ((U₀ e)⁻¹ * U_next e) := by
      intro e; rw [mul_inv_rev, su2Exp_inv]; group
    simp only [h1, h2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    ring
  rw [hfun]
  have hkin : ∀ e ∈ (Finset.univ : Finset (spatialTorus3D L).Edge),
      Has2JetScalar
        (fun t => -halfReTr (((U_prev e)⁻¹ * U₀ e) * su2Exp (X e) t) +
          -halfReTr (su2Exp (-(X e)) t * ((U₀ e)⁻¹ * U_next e)))
        (-halfReTr ((U_prev e)⁻¹ * U₀ e) + -halfReTr ((U₀ e)⁻¹ * U_next e))
        (vec3Dot (su2Im ((U_prev e)⁻¹ * U₀ e)) (X e) +
          vec3Dot (su2Im ((U₀ e)⁻¹ * U_next e)) (-(X e)))
        (halfReTr ((U_prev e)⁻¹ * U₀ e) * vec3NormSq (X e) +
          halfReTr ((U₀ e)⁻¹ * U_next e) * vec3NormSq (X e)) := by
    intro e _
    exact (has2JetScalar_neg_halfReTr_mul_exp ((U_prev e)⁻¹ * U₀ e) (X e)).add
      (has2JetScalar_neg_halfReTr_exp_neg_mul ((U₀ e)⁻¹ * U_next e) (X e))
  have hplaq : ∀ q ∈ (Finset.univ : Finset (spatialTorus3D L).Plaq),
      Has2JetScalar
        (fun t => -halfReTr ((U₀ ((spatialTorus3D L).p0 q) * su2Exp (X ((spatialTorus3D L).p0 q)) t) *
          (U₀ ((spatialTorus3D L).p1 q) * su2Exp (X ((spatialTorus3D L).p1 q)) t) *
          (U₀ ((spatialTorus3D L).p2 q) * su2Exp (X ((spatialTorus3D L).p2 q)) t)⁻¹ *
          (U₀ ((spatialTorus3D L).p3 q) * su2Exp (X ((spatialTorus3D L).p3 q)) t)⁻¹))
        (-halfReTr (plaqHolonomy (spatialTorus3D L) U₀ q))
        (vec3Dot (su2Im (plaqHolonomy (spatialTorus3D L) U₀ q)) (covPlaqCurl U₀ X q))
        (halfReTr (plaqHolonomy (spatialTorus3D L) U₀ q) * vec3NormSq (covPlaqCurl U₀ X q) +
          vec3Dot (su2Im (plaqHolonomy (spatialTorus3D L) U₀ q)) (covPlaqComm U₀ X q)) := by
    intro q _
    exact has2JetScalar_neg_halfReTr_fourProd
      (U₀ ((spatialTorus3D L).p0 q)) (U₀ ((spatialTorus3D L).p1 q))
      (U₀ ((spatialTorus3D L).p2 q)) (U₀ ((spatialTorus3D L).p3 q))
      (X ((spatialTorus3D L).p0 q)) (X ((spatialTorus3D L).p1 q))
      (X ((spatialTorus3D L).p2 q)) (X ((spatialTorus3D L).p3 q))
  have hall := ((Has2JetScalar.finset_sum Finset.univ _ _ _ _ hkin).add
    (Has2JetScalar.finset_sum Finset.univ _ _ _ _ hplaq)).const_mul β
  rw [hall.deriv_deriv_zero]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun e _ => by ring

/-- Explicit small-field pinned collar on `(U_prev, U_next, U₀)`:
    every inter-slice temporal kinetic defect is `≤ δ` and every spatial plaquette defect is `≤ ε`. -/
def pinnedSmallFieldCollar (L : ℕ) [NeZero L] (δ ε : ℝ)
    (U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)) : Prop :=
  (∀ e : (spatialTorus3D L).Edge,
      edgeKineticDefect U_prev U₀ e ≤ δ ∧ edgeKineticDefect U₀ U_next e ≤ δ) ∧
    (∀ q : (spatialTorus3D L).Plaq, plaqDefect q U₀ ≤ ε)

/-- Incidence bound on `spatialTorus3D L` (`2 ≤ L`): summing any nonnegative edge function over
    the 4 boundary edges of every spatial plaquette is at most `4` times the sum over all edges. -/
lemma sum_plaq_four_edges_le_four_sum (hL : 2 ≤ L)
    (w : (spatialTorus3D L).Edge → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∑ q : (spatialTorus3D L).Plaq,
      (w ((spatialTorus3D L).p0 q) + w ((spatialTorus3D L).p1 q) +
       w ((spatialTorus3D L).p2 q) + w ((spatialTorus3D L).p3 q)) ≤
      4 * ∑ e : (spatialTorus3D L).Edge, w e := by
  classical
  have hrew :
      ∑ q : (spatialTorus3D L).Plaq,
        (w ((spatialTorus3D L).p0 q) + w ((spatialTorus3D L).p1 q) +
         w ((spatialTorus3D L).p2 q) + w ((spatialTorus3D L).p3 q)) =
      ∑ q : (spatialTorus3D L).Plaq, ∑ e : (spatialTorus3D L).Edge,
        if e ∈ Finset.univ.image (plaqEdge (spatialTorus3D L) q) then w e else 0 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    have h4 : w ((spatialTorus3D L).p0 q) + w ((spatialTorus3D L).p1 q) +
        w ((spatialTorus3D L).p2 q) + w ((spatialTorus3D L).p3 q) =
        ∑ k : Fin 4, w (plaqEdge (spatialTorus3D L) q k) := by
      rw [Fin.sum_univ_four]; rfl
    rw [h4, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun e => e ∈ Finset.univ.image (plaqEdge (spatialTorus3D L) q)) =
        Finset.univ.image (plaqEdge (spatialTorus3D L) q) := by
      ext e; simp
    rw [hfilt, Finset.sum_image (fun k₁ _ k₂ _ h => plaqEdge_injective_of_two_le hL q h)]
  rw [hrew, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← Finset.sum_filter]
  have hsub : Finset.univ.filter (fun q : (spatialTorus3D L).Plaq =>
      e ∈ Finset.univ.image (plaqEdge (spatialTorus3D L) q)) ⊆ incidentPlaqs e := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hq
    obtain ⟨k, rfl⟩ := hq
    exact mem_incidentPlaqs_of_plaqEdge q k
  calc ∑ _q ∈ Finset.univ.filter (fun q : (spatialTorus3D L).Plaq =>
          e ∈ Finset.univ.image (plaqEdge (spatialTorus3D L) q)), w e
      = ((Finset.univ.filter (fun q : (spatialTorus3D L).Plaq =>
          e ∈ Finset.univ.image (plaqEdge (spatialTorus3D L) q))).card : ℝ) * w e := by
        simp [nsmul_eq_mul]
    _ ≤ ((incidentPlaqs e).card : ℝ) * w e := by
        refine mul_le_mul_of_nonneg_right ?_ (hw e)
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ 4 * w e := by
        refine mul_le_mul_of_nonneg_right ?_ (hw e)
        exact_mod_cast incidentPlaqs_card_le e

/-- **Headline Volume-Uniform Nonlinear Hessian Convexity Theorem on `pinnedSmallFieldCollar`:**
    For ALL `2 ≤ L`, `0 ≤ β`, `0 ≤ δ`, `0 ≤ ε`, and `(U_prev, U_next, U₀)` in
    `pinnedSmallFieldCollar L δ ε`, the exact Riemannian Hessian of the `ψ₀`-free two-neighbor
    pinned 4D `SU(2)` Wilson action satisfies (with zero gauge fixing):
    `β * (2 - 2 * δ - 12 * √(2 ε)) * ∑ e, ‖X e‖² + β * (1 - ε) * ∑ q, ‖d_U X q‖² ≤ Hess_pin(X)`. -/
theorem twoNeighborPinnedHessian_ge_on_collar
    (hL : 2 ≤ L) {β δ ε : ℝ} (hβ : 0 ≤ β) (_hδ : 0 ≤ δ) (_hε : 0 ≤ ε)
    {U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)}
    (hcol : pinnedSmallFieldCollar L δ ε U_prev U_next U₀)
    (X : (spatialTorus3D L).Edge → Vec3) :
    β * (2 - 2 * δ - 12 * Real.sqrt (2 * ε)) *
        (∑ e : (spatialTorus3D L).Edge, vec3NormSq (X e)) +
      β * (1 - ε) *
        (∑ q : (spatialTorus3D L).Plaq, vec3NormSq (covPlaqCurl U₀ X q)) ≤
      twoNeighborPinnedHessian L β U_prev U_next U₀ X := by
  rw [twoNeighborPinnedHessian_eq]
  rcases hcol with ⟨hkin_col, hplaq_col⟩
  -- 1. Lower bound the temporal kinetic sum using `edgeKineticDefect ≤ δ`.
  have hkin_ge : (2 - 2 * δ) * (∑ e : (spatialTorus3D L).Edge, vec3NormSq (X e)) ≤
      ∑ e : (spatialTorus3D L).Edge,
        (halfReTr ((U_prev e)⁻¹ * U₀ e) + halfReTr ((U₀ e)⁻¹ * U_next e)) * vec3NormSq (X e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    obtain ⟨h1, h2⟩ := hkin_col e
    rw [edgeKineticDefect_eq_inv_mul] at h1 h2
    exact mul_le_mul_of_nonneg_right (by linarith) (vec3NormSq_nonneg (X e))
  -- 2. Lower bound each plaquette term using Section 1 + `plaqDefect ≤ ε`.
  have hplaq_ge :
      (1 - ε) * (∑ q : (spatialTorus3D L).Plaq, vec3NormSq (covPlaqCurl U₀ X q)) -
        3 * Real.sqrt (2 * ε) *
          (∑ q : (spatialTorus3D L).Plaq,
            (vec3NormSq (X ((spatialTorus3D L).p0 q)) + vec3NormSq (X ((spatialTorus3D L).p1 q)) +
             vec3NormSq (X ((spatialTorus3D L).p2 q)) + vec3NormSq (X ((spatialTorus3D L).p3 q)))) ≤
      ∑ q : (spatialTorus3D L).Plaq,
        (halfReTr (plaqHolonomy (spatialTorus3D L) U₀ q) * vec3NormSq (covPlaqCurl U₀ X q) +
          vec3Dot (su2Im (plaqHolonomy (spatialTorus3D L) U₀ q)) (covPlaqComm U₀ X q)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hq := hplaq_col q
    unfold plaqDefect at hq
    have hcurl_ge : (1 - ε) * vec3NormSq (covPlaqCurl U₀ X q) ≤
        halfReTr (plaqHolonomy (spatialTorus3D L) U₀ q) * vec3NormSq (covPlaqCurl U₀ X q) :=
      mul_le_mul_of_nonneg_right (by linarith) (vec3NormSq_nonneg _)
    have hcomm := abs_vec3Dot_su2Im_fourPairComm_le (plaqHolonomy (spatialTorus3D L) U₀ q)
      (fourLinkY1 (U₀ ((spatialTorus3D L).p1 q)) (U₀ ((spatialTorus3D L).p2 q))
        (U₀ ((spatialTorus3D L).p3 q)) (X ((spatialTorus3D L).p0 q)))
      (fourLinkY2 (U₀ ((spatialTorus3D L).p2 q)) (U₀ ((spatialTorus3D L).p3 q))
        (X ((spatialTorus3D L).p1 q)))
      (fourLinkY3 (U₀ ((spatialTorus3D L).p2 q)) (U₀ ((spatialTorus3D L).p3 q))
        (X ((spatialTorus3D L).p2 q)))
      (fourLinkY4 (U₀ ((spatialTorus3D L).p3 q)) (X ((spatialTorus3D L).p3 q)))
    have hY1 : vec3NormSq (fourLinkY1 (U₀ ((spatialTorus3D L).p1 q)) (U₀ ((spatialTorus3D L).p2 q))
        (U₀ ((spatialTorus3D L).p3 q)) (X ((spatialTorus3D L).p0 q))) =
        vec3NormSq (X ((spatialTorus3D L).p0 q)) := vec3NormSq_adAct _ _
    have hY2 : vec3NormSq (fourLinkY2 (U₀ ((spatialTorus3D L).p2 q)) (U₀ ((spatialTorus3D L).p3 q))
        (X ((spatialTorus3D L).p1 q))) =
        vec3NormSq (X ((spatialTorus3D L).p1 q)) := vec3NormSq_adAct _ _
    have hY3 : vec3NormSq (fourLinkY3 (U₀ ((spatialTorus3D L).p2 q)) (U₀ ((spatialTorus3D L).p3 q))
        (X ((spatialTorus3D L).p2 q))) =
        vec3NormSq (X ((spatialTorus3D L).p2 q)) := by
      unfold fourLinkY3; rw [vec3NormSq_adAct, vec3NormSq_neg]
    have hY4 : vec3NormSq (fourLinkY4 (U₀ ((spatialTorus3D L).p3 q)) (X ((spatialTorus3D L).p3 q))) =
        vec3NormSq (X ((spatialTorus3D L).p3 q)) := by
      unfold fourLinkY4; rw [vec3NormSq_adAct, vec3NormSq_neg]
    rw [hY1, hY2, hY3, hY4] at hcomm
    have hsqrt : Real.sqrt (2 * (1 - halfReTr (plaqHolonomy (spatialTorus3D L) U₀ q))) ≤
        Real.sqrt (2 * ε) := Real.sqrt_le_sqrt (by linarith)
    have hsum_nn : 0 ≤ vec3NormSq (X ((spatialTorus3D L).p0 q)) +
        vec3NormSq (X ((spatialTorus3D L).p1 q)) +
        vec3NormSq (X ((spatialTorus3D L).p2 q)) +
        vec3NormSq (X ((spatialTorus3D L).p3 q)) := by
      linarith [vec3NormSq_nonneg (X ((spatialTorus3D L).p0 q)),
        vec3NormSq_nonneg (X ((spatialTorus3D L).p1 q)),
        vec3NormSq_nonneg (X ((spatialTorus3D L).p2 q)),
        vec3NormSq_nonneg (X ((spatialTorus3D L).p3 q))]
    have hcomm' : |vec3Dot (su2Im (plaqHolonomy (spatialTorus3D L) U₀ q)) (covPlaqComm U₀ X q)| ≤
        3 * Real.sqrt (2 * ε) *
          (vec3NormSq (X ((spatialTorus3D L).p0 q)) + vec3NormSq (X ((spatialTorus3D L).p1 q)) +
           vec3NormSq (X ((spatialTorus3D L).p2 q)) + vec3NormSq (X ((spatialTorus3D L).p3 q))) := by
      calc _ ≤ 3 * Real.sqrt (2 * (1 - halfReTr (plaqHolonomy (spatialTorus3D L) U₀ q))) * _ := hcomm
        _ ≤ 3 * Real.sqrt (2 * ε) * _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hsum_nn
    have hneg := neg_abs_le (vec3Dot (su2Im (plaqHolonomy (spatialTorus3D L) U₀ q)) (covPlaqComm U₀ X q))
    linarith
  -- 3. Apply the 4-plaquette edge-incidence bound (`2 ≤ L`).
  have hinc := sum_plaq_four_edges_le_four_sum hL (fun e => vec3NormSq (X e))
    (fun e => vec3NormSq_nonneg (X e))
  have hsqrt_nn : 0 ≤ 3 * Real.sqrt (2 * ε) := by positivity
  have herr : 3 * Real.sqrt (2 * ε) *
      (∑ q : (spatialTorus3D L).Plaq,
        (vec3NormSq (X ((spatialTorus3D L).p0 q)) + vec3NormSq (X ((spatialTorus3D L).p1 q)) +
         vec3NormSq (X ((spatialTorus3D L).p2 q)) + vec3NormSq (X ((spatialTorus3D L).p3 q)))) ≤
      12 * Real.sqrt (2 * ε) * (∑ e : (spatialTorus3D L).Edge, vec3NormSq (X e)) := by
    calc _ ≤ 3 * Real.sqrt (2 * ε) * (4 * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (X e)) :=
          mul_le_mul_of_nonneg_left hinc hsqrt_nn
      _ = 12 * Real.sqrt (2 * ε) * (∑ e : (spatialTorus3D L).Edge, vec3NormSq (X e)) := by ring
  have hinner :
      (2 - 2 * δ - 12 * Real.sqrt (2 * ε)) * (∑ e : (spatialTorus3D L).Edge, vec3NormSq (X e)) +
        (1 - ε) * (∑ q : (spatialTorus3D L).Plaq, vec3NormSq (covPlaqCurl U₀ X q)) ≤
      ∑ e : (spatialTorus3D L).Edge,
          (halfReTr ((U_prev e)⁻¹ * U₀ e) + halfReTr ((U₀ e)⁻¹ * U_next e)) * vec3NormSq (X e) +
        ∑ q : (spatialTorus3D L).Plaq,
          (halfReTr (plaqHolonomy (spatialTorus3D L) U₀ q) * vec3NormSq (covPlaqCurl U₀ X q) +
            vec3Dot (su2Im (plaqHolonomy (spatialTorus3D L) U₀ q)) (covPlaqComm U₀ X q)) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinner hβ
  linarith

/-- **Explicit Numerical Corollary (`≥ (5/4) β ‖X‖²` and `≥ β ‖X‖²`, Volume-Uniform in `L ≥ 2`):**
    On `pinnedSmallFieldCollar L δ ε` with `0 ≤ δ ≤ 1 / 8` and `0 ≤ ε ≤ 1 / 1152`,
    `(5 / 4) * β * (∑ e, ‖X e‖²) ≤ twoNeighborPinnedHessian L β U_prev U_next U₀ X`. -/
theorem twoNeighborPinnedHessian_ge_five_fourths_beta_normSq
    (hL : 2 ≤ L) {β δ ε : ℝ} (hβ : 0 ≤ β)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1152)
    {U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)}
    (hcol : pinnedSmallFieldCollar L δ ε U_prev U_next U₀)
    (X : (spatialTorus3D L).Edge → Vec3) :
    (5 / 4 : ℝ) * β * (∑ e : (spatialTorus3D L).Edge, vec3NormSq (X e)) ≤
      twoNeighborPinnedHessian L β U_prev U_next U₀ X := by
  have hbase := twoNeighborPinnedHessian_ge_on_collar hL hβ hδ0 hε0 hcol X
  have hsqrt : Real.sqrt (2 * ε) ≤ 1 / 24 := by
    calc Real.sqrt (2 * ε) ≤ Real.sqrt ((1 / 24 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 24 := Real.sqrt_sq (by norm_num)
  have hcoeff : (5 / 4 : ℝ) ≤ 2 - 2 * δ - 12 * Real.sqrt (2 * ε) := by linarith
  have hsumX_nn : 0 ≤ ∑ e : (spatialTorus3D L).Edge, vec3NormSq (X e) :=
    Finset.sum_nonneg fun e _ => vec3NormSq_nonneg (X e)
  have hcurl_nn : 0 ≤ β * (1 - ε) *
      (∑ q : (spatialTorus3D L).Plaq, vec3NormSq (covPlaqCurl U₀ X q)) := by
    have h1 : 0 ≤ 1 - ε := by linarith
    have h2 : 0 ≤ ∑ q : (spatialTorus3D L).Plaq, vec3NormSq (covPlaqCurl U₀ X q) :=
      Finset.sum_nonneg fun q _ => vec3NormSq_nonneg _
    exact mul_nonneg (mul_nonneg hβ h1) h2
  have h1 : (5 / 4 : ℝ) * β * (∑ e : (spatialTorus3D L).Edge, vec3NormSq (X e)) ≤
      β * (2 - 2 * δ - 12 * Real.sqrt (2 * ε)) *
        (∑ e : (spatialTorus3D L).Edge, vec3NormSq (X e)) := by
    have hmul : (5 / 4 : ℝ) * β ≤ β * (2 - 2 * δ - 12 * Real.sqrt (2 * ε)) := by nlinarith
    exact mul_le_mul_of_nonneg_right hmul hsumX_nn
  linarith

/-- **Explicit Numerical Corollary (`≥ β ‖X‖²`, Volume-Uniform in `L ≥ 2`):** -/
theorem twoNeighborPinnedHessian_ge_beta_normSq
    (hL : 2 ≤ L) {β δ ε : ℝ} (hβ : 0 ≤ β)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1152)
    {U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)}
    (hcol : pinnedSmallFieldCollar L δ ε U_prev U_next U₀)
    (X : (spatialTorus3D L).Edge → Vec3) :
    β * (∑ e : (spatialTorus3D L).Edge, vec3NormSq (X e)) ≤
      twoNeighborPinnedHessian L β U_prev U_next U₀ X := by
  have h54 := twoNeighborPinnedHessian_ge_five_fourths_beta_normSq hL hβ hδ0 hδ hε0 hε hcol X
  have hsumX_nn : 0 ≤ ∑ e : (spatialTorus3D L).Edge, vec3NormSq (X e) :=
    Finset.sum_nonneg fun e _ => vec3NormSq_nonneg (X e)
  nlinarith

end TwoNeighborPinnedHessian

-- ============================================================================
-- Section 3: Uniform Spectral-Gap / Covariance Consequence & c_space Wiring
-- ============================================================================

section UniformCovarianceAndCSpaceWiring

/-- **Uniform Linearized Covariance / Inverse-Operator Norm Bound (Volume-Independent):**
    For any finite index type `ι` and any operator `H : (ι → ℝ) → (ι → ℝ)` satisfying the
    coercivity bound `c₀ * β * ∑ i, (x i)² ≤ ∑ i, x i * (H x i)` with `0 < c₀`, `0 < β`:
    if `H x = y`, then:
    1. `∑ i, (x i)² ≤ (1 / (c₀ * β)²) * ∑ i, (y i)²`, and
    2. `∑ i, y i * x i ≤ (1 / (c₀ * β)) * ∑ i, (y i)²`
    with zero dependence on `Fintype.card ι`. -/
theorem linearized_covariance_bound_of_coercive
    {ι : Type*} [Fintype ι] (H : (ι → ℝ) → (ι → ℝ)) {c₀ β : ℝ} (hc₀ : 0 < c₀) (hβ : 0 < β)
    (hcoerc : ∀ x : ι → ℝ, c₀ * β * (∑ i : ι, x i ^ 2) ≤ ∑ i : ι, x i * H x i)
    {x y : ι → ℝ} (hxy : H x = y) :
    (∑ i : ι, x i ^ 2) ≤ (1 / (c₀ * β) ^ 2) * (∑ i : ι, y i ^ 2) ∧
      (∑ i : ι, y i * x i) ≤ (1 / (c₀ * β)) * (∑ i : ι, y i ^ 2) := by
  have hκ : 0 < c₀ * β := mul_pos hc₀ hβ
  have hx_nn : 0 ≤ ∑ i : ι, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hy_nn : 0 ≤ ∑ i : ι, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hco := hcoerc x
  rw [hxy] at hco
  have hcs : (∑ i : ι, x i * y i) ^ 2 ≤ (∑ i : ι, x i ^ 2) * (∑ i : ι, y i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hxy_comm : ∑ i : ι, y i * x i = ∑ i : ι, x i * y i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hco_nn : 0 ≤ ∑ i : ι, x i * y i := le_trans (mul_nonneg hκ.le hx_nn) hco
  have hsq1 : (c₀ * β) ^ 2 * (∑ i : ι, x i ^ 2) ^ 2 ≤
      (∑ i : ι, x i ^ 2) * (∑ i : ι, y i ^ 2) := by
    have h1 : (c₀ * β * ∑ i : ι, x i ^ 2) ^ 2 ≤ (∑ i : ι, x i * y i) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hκ.le hx_nn) hco 2
    nlinarith
  have hnorm_x : ∑ i : ι, x i ^ 2 ≤ (1 / (c₀ * β) ^ 2) * ∑ i : ι, y i ^ 2 := by
    by_cases hx0 : ∑ i : ι, x i ^ 2 = 0
    · rw [hx0]; positivity
    · have hx_pos : 0 < ∑ i : ι, x i ^ 2 := lt_of_le_of_ne hx_nn (Ne.symm hx0)
      have hdiv : (c₀ * β) ^ 2 * (∑ i : ι, x i ^ 2) ≤ ∑ i : ι, y i ^ 2 := by
        nlinarith
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hκ 2)]
      linarith
  have hquad : ∑ i : ι, y i * x i ≤ (1 / (c₀ * β)) * ∑ i : ι, y i ^ 2 := by
    rw [hxy_comm]
    have hsq2 : (∑ i : ι, x i * y i) ^ 2 ≤ ((1 / (c₀ * β)) * ∑ i : ι, y i ^ 2) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hnorm_x hy_nn
      calc (∑ i : ι, x i * y i) ^ 2
          ≤ (∑ i : ι, x i ^ 2) * (∑ i : ι, y i ^ 2) := hcs
        _ ≤ (1 / (c₀ * β) ^ 2 * ∑ i : ι, y i ^ 2) * ∑ i : ι, y i ^ 2 := hmul
        _ = ((1 / (c₀ * β)) * ∑ i : ι, y i ^ 2) ^ 2 := by field_simp [hκ.ne']
    have hrhs_nn : 0 ≤ (1 / (c₀ * β)) * ∑ i : ι, y i ^ 2 := by positivity
    nlinarith
  exact ⟨hnorm_x, hquad⟩

/-- **Exact `β`-Cancellation in the Relative Stiffness Ratio:**
    In the rescaled Hessian lower bound `β * (c₀ * normXSq + (1 - ε) * normCurlSq)`,
    the coupling `β > 0` cancels identically from the ratio to `c₀ * β * normXSq`. -/
theorem relative_stiffness_ratio_beta_independent
    {β c₀ ε normXSq normCurlSq : ℝ} (hβ : β ≠ 0) (hc₀ : c₀ ≠ 0) (hX : normXSq ≠ 0) :
    (β * (c₀ * normXSq + (1 - ε) * normCurlSq)) / (c₀ * β * normXSq) =
      1 + ((1 - ε) / c₀) * (normCurlSq / normXSq) := by
  field_simp [hβ, hc₀, hX]

/-- **Bakry–Émery / Poincaré Variance Bound at Curvature `κ = c₀ * β`:**
    Algebraic rearrangement over reals `Var`, `E_grad` (no measure appears; the Poincaré
    inequality is the hypothesis `hpoinc`):
    any `Var`, `E_grad` with `(c₀ * β) * Var ≤ E_grad` (`0 < c₀`, `0 < β`) satisfy:
    1. `Var ≤ (1 / (c₀ * β)) * E_grad`, and
    2. in `β`-rescaled coordinates (`E_grad_rescaled = E_grad / β`), `Var ≤ (1 / c₀) * E_grad_rescaled`,
       independent of BOTH volume `L` and coupling `β`. -/
theorem bakryEmery_variance_bound_of_curvature
    {c₀ β Var E_grad : ℝ} (hc₀ : 0 < c₀) (hβ : 0 < β)
    (hpoinc : (c₀ * β) * Var ≤ E_grad) :
    Var ≤ (1 / (c₀ * β)) * E_grad ∧ Var ≤ (1 / c₀) * (E_grad / β) := by
  have hκ : 0 < c₀ * β := mul_pos hc₀ hβ
  have h1 : Var ≤ (1 / (c₀ * β)) * E_grad := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hκ]
    linarith
  have h2 : Var ≤ (1 / c₀) * (E_grad / β) := by
    have heq : (1 / c₀) * (E_grad / β) = (1 / (c₀ * β)) * E_grad := by
      field_simp [hc₀.ne', hβ.ne']
    rwa [heq]
  exact ⟨h1, h2⟩

/-- **Eight-Shift Tensorization / `c_space` Wiring Lemma:**
    If for every pair of pinned neighbors `(U_prev, U_next)` on `spatialTorus3D L`, the two-neighbor
    pinned law satisfies a uniform Poincaré / spectral-gap inequality
    `κ_pin * l2Var μ_pin f ≤ D_pin U_prev U_next f` against any local Dirichlet form `D_pin`
    dominated by the eight-shift block-update conditional variance
    `D_pin U_prev U_next f ≤ C_blk * pinnedEightShiftCondVar L β B m U_prev U_next f` (`0 < C_blk`),
    then `SU2PinnedSpatialLowerComparator.avgExteriorCondVar_ge_of_pinned_eightShift_tensorization`
    lifts this directly to the stationary three-slice lower comparator:
    `(κ_pin / C_blk) * twoSidedLoss E f ≤ avgExteriorCondVar E B m f`
    with an `L`-independent constant `c_space = κ_pin / C_blk`. -/
theorem avgExteriorCondVar_ge_of_pinned_poincare_and_dirichlet_domination
    {L B m : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    (D_pin : SpatialConfig (spatialTorus3D L) → SpatialConfig (spatialTorus3D L) →
      BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) → ℝ)
    {κ_pin C_blk : ℝ} (hC_blk : 0 < C_blk)
    (hpoinc : ∀ U_prev U_next : SpatialConfig (spatialTorus3D L),
      κ_pin * l2Var (twoNeighborPinnedMeasure (spatialTorus3D L) β U_prev U_next) f ≤
        D_pin U_prev U_next f)
    (hdom : ∀ U_prev U_next : SpatialConfig (spatialTorus3D L),
      D_pin U_prev U_next f ≤ C_blk * pinnedEightShiftCondVar L β B m U_prev U_next f) :
    (κ_pin / C_blk) * twoSidedLoss E f ≤ avgExteriorCondVar E B m f := by
  refine avgExteriorCondVar_ge_of_pinned_eightShift_tensorization β E f fun U_prev U_next => ?_
  have h1 := hpoinc U_prev U_next
  have h2 := hdom U_prev U_next
  have h3 : κ_pin * l2Var (twoNeighborPinnedMeasure (spatialTorus3D L) β U_prev U_next) f ≤
      C_blk * pinnedEightShiftCondVar L β B m U_prev U_next f := h1.trans h2
  have h4 : (κ_pin / C_blk) * l2Var (twoNeighborPinnedMeasure (spatialTorus3D L) β U_prev U_next) f =
      (κ_pin * l2Var (twoNeighborPinnedMeasure (spatialTorus3D L) β U_prev U_next) f) / C_blk := by
    ring
  rw [h4, div_le_iff₀ hC_blk]
  linarith

end UniformCovarianceAndCSpaceWiring

-- ============================================================================
-- Section 4: Honest Scope & Remaining Analytical Wall
-- ============================================================================
/-
  Section 4 — Honest Scope Summary & Remaining Analytical Wall:

  Proved (kernel-checked, zero `sorry`, standard axioms only):
  - Exact `SU(2)` Lie-algebra exponential curve `su2Exp`, adjoint parallel transport `adAct`,
    and exact 1-link and 4-link second variations of `-halfReTr`.
  - Exact nonlinear Riemannian Hessian lower bound on the actual `ψ₀`-free 4D `SU(2)`
    two-neighbor pinned Wilson action on `pinnedSmallFieldCollar L δ ε` for ALL `L ≥ 2`, `β ≥ 0`:
      `β * (2 - 2 * δ - 12 * √(2 ε)) * ∑ e, ‖X e‖² + β * (1 - ε) * ∑ q, ‖d_U X q‖² ≤ Hess_pin(X)`,
    with explicit numerical corollary `(5/4) * β * ‖X‖² ≤ Hess_pin(X)` (and `β * ‖X‖² ≤ Hess_pin(X)`)
    for `δ ≤ 1/8`, `ε ≤ 1/1152` — strictly uniform in volume `L`, growing linearly in `β`,
    with zero `ψ₀` and zero gauge fixing.
  - Uniform linearized covariance bound `1 / (c₀ * β)`, exact `β`-cancellation in the relative
    stiffness ratio, Bakry–Émery / Poincaré variance scaling, and direct wiring to
    `avgExteriorCondVar E B m f ≥ (κ_pin / C_blk) * twoSidedLoss E f`.

  Explicitly Open (NOT established here):
  - Extending Bakry–Émery / Brascamp–Lieb convexity from `pinnedSmallFieldCollar` across the
    non-convex large-field complement of `SU(2)^{3 L³}` under `twoNeighborPinnedMeasure`.
  - Controlling the large-field collar complement probability and boundary terms under
    `twoNeighborPinnedMeasure` uniformly in `(L, β)`.
  - Deriving an unconditional cutoff-uniform `c_space > 0`, `c_time > 0`, and physical-time
    mass gap `M > 0` for continuum 4D `SU(2)` Yang–Mills.
-/

end
end MathIR.YM.SU2TwoNeighborPinnedHessianConvexity
