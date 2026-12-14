/-
  MathIR/YM/SU2FourLinkBCHHessianPerturbationBridge.lean
  ------------------------------------------------------
  Pointwise 4-Link `SU(2)` Baker–Campbell–Hausdorff (BCH) Plaquette Hessian Remainder
  Bound `κ_BCH = O(δ β)` in Exponential Coordinates and Unconditional Small-Field
  Discharge of the Coupled Otto–Reznikoff Threshold `12 κ_BCH < β + 2 / 3` on
  `spatialTorus3D L` (`Lean 4.32.0`, targeted Mathlib imports only).

  Closes the second-derivative BCH remainder gap left open in
  `SU2CoupledLinkOttoReznikoffTensorBridge.lean`: derives the exact first and second
  directional derivatives of the `su(2) ≅ ℝ³ → SU(2) ≅ S³` quaternion exponential map
  `su2ExpVec` (uniformly smooth everywhere, including at `x = 0`), proves the exact
  quadratic Hessian identity at the origin and the pointwise `O(δ)` non-quadratic
  Hessian remainder bound for the actual 4-link `SU(2)` Wilson plaquette action
  `1 - (exp(x₁) exp(x₂) exp(-x₃) exp(-x₄)).re` on the small-field ball `‖xᵢ‖ ≤ δ`,
  sums over all spatial plaquettes of `spatialTorus3D L` via exact plaquette-edge
  bijection accounting (`4` plaquettes per link, zero `L³` blowup), and wires the
  resulting `κ_BCH(δ, β) = (49 / 3) * δ * β` directly into
  `SU2CoupledLinkOttoReznikoffTensorBridge` to discharge `12 κ_BCH < β + 2 / 3`
  unconditionally for all `0 ≤ δ ≤ 1 / 392`, `β ≥ 0`, and `L ≥ 2`.

  What IS formally proved (kernel-checked, zero `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`,
  standard axioms `[propext, Classical.choice, Quot.sound]` only):

  1. **Section 1 — Exact `su(2) ≅ ℝ³` Exponential Map (`su2ExpVec`) & Exact First/Second
     Directional Derivatives:**
     - `imagQuat`, `qNormSq`, `qNorm`, exact multiplicativity `qNorm_mul`, triangle
       inequality `qNorm_add_le`, and 4-factor telescoping `qNorm_telescoping_four`.
     - Elementary all-angle/small-field scalar kernel bounds on `0 ≤ r ≤ 1` for
       `cos r`, `su2Sinc r`, `su2C1 r`, `su2S1 r`, `su2C2 r`, `su2S2 r` via MVT.
     - `su2ExpVec : Vec3 → Quaternion ℝ` with `su2ExpVec_unit : qNorm (su2ExpVec x) = 1`,
       `su2ExpVec_zero : su2ExpVec 0 = 1`, `qNorm_su2ExpVec_sub_one_le`, and
       `qNorm_su2ExpVec_sub_one_sub_imag_le` (`O(δ²)`).
     - Exact componentwise `QHasDerivAt` calculus for `t ↦ su2ExpVec (x + t • v)` and
       its derivative `t ↦ su2ExpVecDeriv1 (x + t • v) v` valid for ALL `x, v : Vec3`
       (including `x = 0`), with explicit norm deviation bounds:
       * `qNorm_su2ExpVecDeriv1_sub_imag_le : qNorm (D_v exp(x) - imagQuat v) ≤ (3 / 2) * δ * ‖v‖`
       * `qNorm_su2ExpVecDeriv2_add_normSq_le : qNorm (D²_{v,v} exp(x) + ‖v‖² · 1) ≤ 2 * δ * ‖v‖²`.

  2. **Section 2 — Exact 4-Link `SU(2)` Wilson Plaquette Action Hessian & Pointwise
     `O(δ)` Non-Quadratic Remainder Bound:**
     - `wilsonPlaqAction4 x₁ x₂ x₃ x₄ := 1 - (su2ExpVec x₁ * su2ExpVec x₂ * su2ExpVec (-x₃) * su2ExpVec (-x₄)).re`.
     - `quadPlaqAction4 x₁ x₂ x₃ x₄ := (1 / 2) * ‖x₁ + x₂ - x₃ - x₄‖²`.
     - Exact Mathlib second-derivative identities (`deriv (deriv ...) 0`):
       * `quadPlaqHessian4_eq : quadPlaqHessian4 x₁ x₂ x₃ x₄ v₁ v₂ v₃ v₄ = ‖v₁ + v₂ - v₃ - v₄‖²`
       * `wilsonPlaqHessian4_at_zero : wilsonPlaqHessian4 0 0 0 0 v₁ v₂ v₃ v₄ = ‖v₁ + v₂ - v₃ - v₄‖²`.
     - `wilsonPlaqHessian4_sub_quad_decomposed_bound` &
       `wilsonPlaqHessian4_sub_quad_bound`: for `0 ≤ δ ≤ 1 / 4` and `∀ i, ‖xᵢ‖ ≤ δ`,
       `|wilsonPlaqHessian4 - quadPlaqHessian4| ≤ 49 * δ * (‖v₁‖² + ‖v₂‖² + ‖v₃‖² + ‖v₄‖²)`.

  3. **Section 3 — Exact 3D Spatial Torus Summation, Unconditional Discharge of
     `12 κ_BCH < β + 2 / 3`, and Volume-Uniform Coupled `SU(2)` Hessian & Poincaré Floor:**
     - `spatialTorus3D_plaq_sum_eq_four_mul`: exact bijection identity
       `∑ p, (g (p0 p) + g (p1 p) + g (p2 p) + g (p3 p)) = 4 * ∑ e, g e` on `spatialTorus3D L`.
     - `abs_spatialPlaqBCHHessianRemainder_le`: for `β ≥ 0`, `0 ≤ δ ≤ 1 / 4`, `∀ e, ‖X e‖ ≤ δ`,
       `|spatialPlaqBCHHessianRemainder L β X v| ≤ 196 * δ * β * ∑ e, ‖v e‖²`.
     - `kappaBCH δ β := (49 / 3) * δ * β` and `deltaBCH := 1 / 392`:
       proves `12 * kappaBCH δ β ≤ β / 2 < β + 2 / 3` unconditionally for all `β ≥ 0`
       and `0 ≤ δ ≤ deltaBCH`.
     - `effectivePinnedHessian_add_spatialPlaqBCH_ge_half_beta_add_two_thirds` &
       `effectivePinnedHessian_add_spatialPlaqBCH_ge_three_fourths_beta_add_two_thirds`:
       volume-uniform Hessian floors `(β / 2 + 2 / 3) * ∑ e, ‖v e‖²` and
       `((3 / 4) * β + 2 / 3) * ∑ e, ‖v e‖²` on `pinnedSmallFieldCollar` +
       `chartSmallFieldBall L δ` for ALL `L ≥ 2`, `β ≥ 0`, `0 ≤ δ ≤ deltaBCH`.
     - Direct wiring into `SU2CoupledLinkOttoReznikoffTensor`:
       `effectivePinnedHessian_bch_perturbed_discharged_beta`,
       `effectivePinnedHessian_bch_perturbed_discharged_five_fourths`,
       `spatialTorus3D_coupled_bch_poincare_discharged_beta`,
       `spatialTorus3D_coupled_bch_poincare_discharged_five_fourths`, and
       `coupledPoincareConstBeta_kappaBCH_le_two_div_beta` (`≤ (β / 2 + 2 / 3)⁻¹ ≤ 2 / β`,
       strictly volume-independent for all `L ≥ 2`).

  what_it_does_not_establish:
  - Does NOT lift the small-field ball `‖X_e‖ ≤ deltaBCH` Hessian floor to the full
    curved compact manifold `SU(2)^{3 L³}` including large-field configurations outside
    the small-field collar.
  - Does NOT prove the Otto–Reznikoff covariance-of-conditional-expectations inequality
    directly for `threeSliceLaw` on `SU(2)^{3 L³}` (that decomposition remains an explicit
    hypothesis of the coupled Poincaré theorems inherited from
    `SU2CoupledLinkOttoReznikoffTensorBridge`).
  - Does NOT prove a curved-manifold Brascamp–Lieb theorem directly from the Hessian floor.
  - Does NOT construct the continuum 4D `SU(2)` Yang–Mills theory or prove the mass gap
    (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.

  classification: derived_lemma (exact first/second directional derivatives of su2ExpVec,
    pointwise O(delta) 4-link SU(2) Wilson plaquette BCH Hessian remainder bound, and
    unconditional small-field discharge of 12 * kappa_BCH < beta + 2/3 on spatialTorus3D L).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").
-/

import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2CoupledLinkOttoReznikoffTensorBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2TwoNeighborPinnedHessianConvexity
open MathIR.YM.SU2ChartConvexPinnedPoincareAndAnchorGap
open MathIR.YM.SU2VolumeUniformHaarJacobianConvexity
open MathIR.YM.SU2CoupledLinkOttoReznikoffTensor

namespace MathIR.YM.SU2FourLinkBCHHessianPerturbation

noncomputable section

-- ============================================================================
-- Section 1: Exact `su(2) ≅ ℝ³` Exponential Map (`su2ExpVec`) & Exact
--            First / Second Directional Derivatives
-- ============================================================================

section SU2ExpVecAndDerivatives

/-- Pure imaginary quaternion `0 + v₀ i + v₁ j + v₂ k` representing `v ∈ su(2) ≅ ℝ³`. -/
def imagQuat (v : Vec3) : Quaternion ℝ :=
  ⟨0, v 0, v 1, v 2⟩

/-- Squared Euclidean norm on `Quaternion ℝ`. -/
def qNormSq (q : Quaternion ℝ) : ℝ :=
  q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2

/-- Euclidean norm on `Quaternion ℝ`. -/
def qNorm (q : Quaternion ℝ) : ℝ :=
  Real.sqrt (qNormSq q)

lemma qNormSq_nonneg (q : Quaternion ℝ) : 0 ≤ qNormSq q := by
  unfold qNormSq; positivity

lemma qNorm_nonneg (q : Quaternion ℝ) : 0 ≤ qNorm q :=
  Real.sqrt_nonneg _

lemma qNorm_sq (q : Quaternion ℝ) : qNorm q ^ 2 = qNormSq q :=
  Real.sq_sqrt (qNormSq_nonneg q)

private lemma q_add_re (p q : Quaternion ℝ) : (p + q).re = p.re + q.re := rfl
private lemma q_sub_re (p q : Quaternion ℝ) : (p - q).re = p.re - q.re := rfl

private lemma q_mul_re (p q : Quaternion ℝ) :
    (p * q).re = p.re * q.re - p.imI * q.imI - p.imJ * q.imJ - p.imK * q.imK := by
  simp

private lemma q_mul_imI (p q : Quaternion ℝ) :
    (p * q).imI = p.re * q.imI + p.imI * q.re + p.imJ * q.imK - p.imK * q.imJ := by
  simp

private lemma q_mul_imJ (p q : Quaternion ℝ) :
    (p * q).imJ = p.re * q.imJ - p.imI * q.imK + p.imJ * q.re + p.imK * q.imI := by
  simp

private lemma q_mul_imK (p q : Quaternion ℝ) :
    (p * q).imK = p.re * q.imK + p.imI * q.imJ - p.imJ * q.imI + p.imK * q.re := by
  simp

lemma qNormSq_mul (p q : Quaternion ℝ) : qNormSq (p * q) = qNormSq p * qNormSq q := by
  unfold qNormSq
  rw [q_mul_re, q_mul_imI, q_mul_imJ, q_mul_imK]
  ring

lemma qNorm_mul (p q : Quaternion ℝ) : qNorm (p * q) = qNorm p * qNorm q := by
  unfold qNorm
  rw [qNormSq_mul, Real.sqrt_mul (qNormSq_nonneg p)]

lemma qNorm_one : qNorm (1 : Quaternion ℝ) = 1 := by
  unfold qNorm qNormSq
  have hre : (1 : Quaternion ℝ).re = 1 := rfl
  have hi : (1 : Quaternion ℝ).imI = 0 := rfl
  have hj : (1 : Quaternion ℝ).imJ = 0 := rfl
  have hk : (1 : Quaternion ℝ).imK = 0 := rfl
  rw [hre, hi, hj, hk]; norm_num

lemma qNorm_neg (q : Quaternion ℝ) : qNorm (-q) = qNorm q := by
  unfold qNorm qNormSq
  change Real.sqrt ((-q.re) ^ 2 + (-q.imI) ^ 2 + (-q.imJ) ^ 2 + (-q.imK) ^ 2) = _
  congr 1; ring

lemma qNorm_imagQuat (v : Vec3) : qNorm (imagQuat v) = vec3Norm v := by
  unfold qNorm qNormSq imagQuat vec3Norm vec3NormSq
  congr 1; ring

lemma qNorm_scalar (c : ℝ) : qNorm (⟨c, 0, 0, 0⟩ : Quaternion ℝ) = |c| := by
  unfold qNorm qNormSq
  have h : c ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = c ^ 2 := by ring
  rw [h, Real.sqrt_sq_eq_abs]

lemma abs_re_le_qNorm (q : Quaternion ℝ) : |q.re| ≤ qNorm q := by
  have hsq : |q.re| ^ 2 ≤ qNorm q ^ 2 := by
    rw [sq_abs, qNorm_sq]
    unfold qNormSq
    nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  nlinarith [abs_nonneg q.re, qNorm_nonneg q]

lemma qNorm_add_le (p q : Quaternion ℝ) : qNorm (p + q) ≤ qNorm p + qNorm q := by
  have hdot : (p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK) ^ 2 ≤
      qNormSq p * qNormSq q := by
    unfold qNormSq
    have hdiff :
        (p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2) *
          (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) -
        (p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK) ^ 2 =
        (p.re * q.imI - p.imI * q.re) ^ 2 + (p.re * q.imJ - p.imJ * q.re) ^ 2 +
        (p.re * q.imK - p.imK * q.re) ^ 2 + (p.imI * q.imJ - p.imJ * q.imI) ^ 2 +
        (p.imI * q.imK - p.imK * q.imI) ^ 2 + (p.imJ * q.imK - p.imK * q.imJ) ^ 2 := by ring
    nlinarith [sq_nonneg (p.re * q.imI - p.imI * q.re),
      sq_nonneg (p.re * q.imJ - p.imJ * q.re),
      sq_nonneg (p.re * q.imK - p.imK * q.re),
      sq_nonneg (p.imI * q.imJ - p.imJ * q.imI),
      sq_nonneg (p.imI * q.imK - p.imK * q.imI),
      sq_nonneg (p.imJ * q.imK - p.imK * q.imJ)]
  have hcs : p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK ≤
      qNorm p * qNorm q := by
    have hsq : (p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK) ^ 2 ≤
        (qNorm p * qNorm q) ^ 2 := by
      rw [mul_pow, qNorm_sq, qNorm_sq]; exact hdot
    nlinarith [mul_nonneg (qNorm_nonneg p) (qNorm_nonneg q)]
  have hsq : qNorm (p + q) ^ 2 ≤ (qNorm p + qNorm q) ^ 2 := by
    rw [qNorm_sq]
    have hp := qNorm_sq p
    have hq := qNorm_sq q
    unfold qNormSq at *
    change (p.re + q.re) ^ 2 + (p.imI + q.imI) ^ 2 + (p.imJ + q.imJ) ^ 2 + (p.imK + q.imK) ^ 2 ≤ _
    nlinarith
  nlinarith [qNorm_nonneg (p + q), qNorm_nonneg p, qNorm_nonneg q]

lemma qNorm_sub_le (p q : Quaternion ℝ) : qNorm (p - q) ≤ qNorm p + qNorm q := by
  rw [sub_eq_add_neg]
  calc qNorm (p + -q) ≤ qNorm p + qNorm (-q) := qNorm_add_le p (-q)
    _ = qNorm p + qNorm q := by rw [qNorm_neg]

lemma qNorm_le_abs_re_add_vec3Norm (a : ℝ) (v : Vec3) :
    qNorm (⟨a, v 0, v 1, v 2⟩ : Quaternion ℝ) ≤ |a| + vec3Norm v := by
  have hsq : qNorm (⟨a, v 0, v 1, v 2⟩ : Quaternion ℝ) ^ 2 ≤ (|a| + vec3Norm v) ^ 2 := by
    rw [qNorm_sq]
    unfold qNormSq
    have hv := vec3Norm_sq v
    unfold vec3NormSq at hv
    have ha : |a| ^ 2 = a ^ 2 := sq_abs a
    nlinarith [abs_nonneg a, vec3Norm_nonneg v]
  nlinarith [qNorm_nonneg (⟨a, v 0, v 1, v 2⟩ : Quaternion ℝ), abs_nonneg a, vec3Norm_nonneg v]

/-- Exact 4-factor quaternion telescoping norm bound. -/
lemma qNorm_telescoping_four (a b c d a₀ b₀ c₀ d₀ : Quaternion ℝ) :
    qNorm (a * b * c * d - a₀ * b₀ * c₀ * d₀) ≤
      qNorm (a - a₀) * qNorm b * qNorm c * qNorm d +
      qNorm a₀ * qNorm (b - b₀) * qNorm c * qNorm d +
      qNorm a₀ * qNorm b₀ * qNorm (c - c₀) * qNorm d +
      qNorm a₀ * qNorm b₀ * qNorm c₀ * qNorm (d - d₀) := by
  have htele : a * b * c * d - a₀ * b₀ * c₀ * d₀ =
      ((a - a₀) * b * c * d + a₀ * (b - b₀) * c * d) +
      (a₀ * b₀ * (c - c₀) * d + a₀ * b₀ * c₀ * (d - d₀)) := by
    noncomm_ring
  rw [htele]
  have h1 := qNorm_add_le
    ((a - a₀) * b * c * d + a₀ * (b - b₀) * c * d)
    (a₀ * b₀ * (c - c₀) * d + a₀ * b₀ * c₀ * (d - d₀))
  have h2 := qNorm_add_le ((a - a₀) * b * c * d) (a₀ * (b - b₀) * c * d)
  have h3 := qNorm_add_le (a₀ * b₀ * (c - c₀) * d) (a₀ * b₀ * c₀ * (d - d₀))
  simp only [qNorm_mul] at h2 h3
  linarith

lemma abs_vec3Dot_le_local (u v : Vec3) : |vec3Dot u v| ≤ vec3Norm u * vec3Norm v := by
  have hcs : vec3Dot u v ^ 2 ≤ vec3NormSq u * vec3NormSq v := by
    unfold vec3Dot vec3NormSq
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
      sq_nonneg (u 0 * v 2 - u 2 * v 0),
      sq_nonneg (u 1 * v 2 - u 2 * v 1)]
  have hsq : |vec3Dot u v| ^ 2 ≤ (vec3Norm u * vec3Norm v) ^ 2 := by
    rw [sq_abs, mul_pow, vec3Norm_sq, vec3Norm_sq]; exact hcs
  nlinarith [abs_nonneg (vec3Dot u v), mul_nonneg (vec3Norm_nonneg u) (vec3Norm_nonneg v)]

lemma vec3Norm_smul_local (c : ℝ) (v : Vec3) : vec3Norm (c • v) = |c| * vec3Norm v := by
  unfold vec3Norm vec3NormSq
  simp only [Pi.smul_apply, smul_eq_mul]
  have h : (c * v 0) ^ 2 + (c * v 1) ^ 2 + (c * v 2) ^ 2 =
      c ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma vec3Norm_add_le_local (u v : Vec3) : vec3Norm (u + v) ≤ vec3Norm u + vec3Norm v := by
  have hdot : vec3Dot u v ≤ vec3Norm u * vec3Norm v :=
    le_trans (le_abs_self _) (abs_vec3Dot_le_local u v)
  have hsq : vec3Norm (u + v) ^ 2 ≤ (vec3Norm u + vec3Norm v) ^ 2 := by
    rw [vec3Norm_sq]
    have hu := vec3Norm_sq u
    have hv := vec3Norm_sq v
    unfold vec3NormSq vec3Dot at *
    simp only [Pi.add_apply]
    nlinarith
  nlinarith [vec3Norm_nonneg (u + v), vec3Norm_nonneg u, vec3Norm_nonneg v]

-- ----------------------------------------------------------------------------
-- Scalar trigonometric kernels `su2Sinc`, `su2C1`, `su2S1`, `su2C2`, `su2S2`
-- and elementary MVT bounds on `0 ≤ r ≤ 1`
-- ----------------------------------------------------------------------------

/-- Sinc kernel `sin r / r` (with value `1` at `r = 0`). -/
def su2Sinc (r : ℝ) : ℝ :=
  if r = 0 then 1 else Real.sin r / r

/-- First derivative kernel of `u ↦ cos(√u)` with respect to `u = r²`: `-½ sinc(r)`. -/
def su2C1 (r : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * su2Sinc r

/-- First derivative kernel of `u ↦ sinc(√u)` with respect to `u = r²`:
    `(r cos r - sin r) / (2 r³)` (with value `-1/6` at `r = 0`). -/
def su2S1 (r : ℝ) : ℝ :=
  if r = 0 then -(1 / 6 : ℝ) else (r * Real.cos r - Real.sin r) / (2 * r ^ 3)

/-- Second derivative kernel of `u ↦ cos(√u)` with respect to `u = r²`: `-½ su2S1 r`. -/
def su2C2 (r : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * su2S1 r

/-- Second derivative kernel of `u ↦ sinc(√u)` with respect to `u = r²`:
    `(3 sin r - 3 r cos r - r² sin r) / (4 r⁵)` (with value `1/60` at `r = 0`). -/
def su2S2 (r : ℝ) : ℝ :=
  if r = 0 then (1 / 60 : ℝ)
  else (3 * Real.sin r - 3 * r * Real.cos r - r ^ 2 * Real.sin r) / (4 * r ^ 5)

lemma sin_nonneg_of_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 ≤ Real.sin r :=
  Real.sin_nonneg_of_nonneg_of_le_pi hr0 (le_trans hr1 (by linarith [Real.pi_gt_three]))

lemma sin_le_self_of_nonneg {r : ℝ} (hr0 : 0 ≤ r) : Real.sin r ≤ r :=
  Real.sin_le hr0

lemma one_sub_cos_bounds {r : ℝ} (hr0 : 0 ≤ r) :
    0 ≤ 1 - Real.cos r ∧ 1 - Real.cos r ≤ r ^ 2 / 2 := by
  constructor
  · linarith [Real.cos_le_one r]
  · let f : ℝ → ℝ := fun t => t ^ 2 / 2 - (1 - Real.cos t)
    have hf0 : f 0 = 0 := by simp [f]
    have hderiv : ∀ t ∈ Set.Icc 0 r, HasDerivAt f (t - Real.sin t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)
      have h2 : HasDerivAt (fun s : ℝ => 1 - Real.cos s) (Real.sin t) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
      exact h1.sub h2
    have hmono : MonotoneOn f (Set.Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) ?_ ?_ ?_
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := (interior_subset ht).1
        rw [(hderiv t (interior_subset ht)).deriv]
        linarith [Real.sin_le ht0]
    have hle := hmono ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩ hr0
    simp only [f, hf0] at hle
    linarith

lemma sin_ge_sub_cube_div_six {r : ℝ} (hr0 : 0 ≤ r) :
    r - r ^ 3 / 6 ≤ Real.sin r :=
  Real.sin_ge_sub_cube hr0

lemma one_sub_su2Sinc_bounds {r : ℝ} (hr0 : 0 ≤ r) :
    0 ≤ 1 - su2Sinc r ∧ 1 - su2Sinc r ≤ r ^ 2 / 6 := by
  by_cases hr : r = 0
  · subst hr; simp [su2Sinc]
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    unfold su2Sinc
    rw [if_neg hr]
    constructor
    · have h1 : Real.sin r / r ≤ 1 := (div_le_one hrpos).mpr (Real.sin_le hr0)
      linarith
    · have h2 : r - r ^ 3 / 6 ≤ Real.sin r := sin_ge_sub_cube_div_six hr0
      have hdiv : 1 - r ^ 2 / 6 ≤ Real.sin r / r := by
        rw [le_div_iff₀ hrpos]
        linarith
      linarith

lemma abs_su2Sinc_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : |su2Sinc r| ≤ 1 := by
  have hb := one_sub_su2Sinc_bounds hr0
  have hnn : 0 ≤ su2Sinc r := by
    by_cases hr : r = 0
    · subst hr; simp [su2Sinc]
    · unfold su2Sinc; rw [if_neg hr]
      exact div_nonneg (sin_nonneg_of_Icc hr0 hr1) hr0
  rw [abs_of_nonneg hnn]
  linarith

lemma abs_su2C1_add_half_le {r : ℝ} (hr0 : 0 ≤ r) : |su2C1 r + 1 / 2| ≤ r ^ 2 / 12 := by
  have hb := one_sub_su2Sinc_bounds hr0
  unfold su2C1
  have heq : -(1 / 2 : ℝ) * su2Sinc r + 1 / 2 = (1 / 2) * (1 - su2Sinc r) := by ring
  rw [heq, abs_of_nonneg (by linarith)]
  linarith

lemma abs_su2C1_le_half {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : |su2C1 r| ≤ 1 / 2 := by
  unfold su2C1
  rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have := abs_su2Sinc_le_one hr0 hr1
  linarith

lemma sin_sub_mul_cos_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ Real.sin r - r * Real.cos r ∧ Real.sin r - r * Real.cos r ≤ r ^ 3 / 3 := by
  have hderiv_g : ∀ t : ℝ, HasDerivAt (fun s => Real.sin s - s * Real.cos s) (t * Real.sin t) t := by
    intro t
    have h1 := Real.hasDerivAt_sin t
    have h2 := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    exact (h1.sub h2).congr_deriv (by simp only [id_eq]; ring)
  constructor
  · have hmono : MonotoneOn (fun s => Real.sin s - s * Real.cos s) (Set.Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) ?_ ?_ ?_
      · exact fun t _ => (hderiv_g t).continuousAt.continuousWithinAt
      · exact fun t _ => (hderiv_g t).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have ht1 : t ≤ 1 := le_trans (interior_subset ht).2 hr1
        rw [(hderiv_g t).deriv]
        exact mul_nonneg ht0 (sin_nonneg_of_Icc ht0 ht1)
    have hle := hmono ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩ hr0
    simp only [Real.sin_zero, zero_mul, sub_zero] at hle
    exact hle
  · let f : ℝ → ℝ := fun s => s ^ 3 / 3 - (Real.sin s - s * Real.cos s)
    have hderiv_f : ∀ t : ℝ, HasDerivAt f (t ^ 2 - t * Real.sin t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t :=
        ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by norm_num)
      exact h1.sub (hderiv_g t)
    have hmono : MonotoneOn f (Set.Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) ?_ ?_ ?_
      · exact fun t _ => (hderiv_f t).continuousAt.continuousWithinAt
      · exact fun t _ => (hderiv_f t).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := (interior_subset ht).1
        rw [(hderiv_f t).deriv]
        have := Real.sin_le ht0
        nlinarith
    have hle := hmono ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩ hr0
    simp only [f, zero_pow (by norm_num : 3 ≠ 0), zero_div, Real.sin_zero, zero_mul, sub_zero] at hle
    linarith

lemma abs_su2S1_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : |su2S1 r| ≤ 1 / 6 := by
  by_cases hr : r = 0
  · subst hr; unfold su2S1; norm_num
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hb := sin_sub_mul_cos_bounds hr0 hr1
    unfold su2S1
    rw [if_neg hr]
    have hden : 0 < 2 * r ^ 3 := by positivity
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hden]; linarith
    · rw [div_le_iff₀ hden]; linarith

lemma abs_su2C2_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : |su2C2 r| ≤ 1 / 12 := by
  unfold su2C2
  rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have := abs_su2S1_le hr0 hr1
  linarith

lemma su2S2_num_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ 3 * Real.sin r - 3 * r * Real.cos r - r ^ 2 * Real.sin r ∧
      3 * Real.sin r - 3 * r * Real.cos r - r ^ 2 * Real.sin r ≤ r ^ 5 / 15 := by
  let h : ℝ → ℝ := fun s => 3 * Real.sin s - 3 * s * Real.cos s - s ^ 2 * Real.sin s
  have hderiv_h : ∀ t : ℝ, HasDerivAt h (t * (Real.sin t - t * Real.cos t)) t := by
    intro t
    have h1 := (Real.hasDerivAt_sin t).const_mul 3
    have h2 := ((hasDerivAt_id t).const_mul 3).mul (Real.hasDerivAt_cos t)
    have h3 := (hasDerivAt_pow 2 t).mul (Real.hasDerivAt_sin t)
    exact ((h1.sub h2).sub h3).congr_deriv (by norm_num; ring)
  constructor
  · have hmono : MonotoneOn h (Set.Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) ?_ ?_ ?_
      · exact fun t _ => (hderiv_h t).continuousAt.continuousWithinAt
      · exact fun t _ => (hderiv_h t).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have ht1 : t ≤ 1 := le_trans (interior_subset ht).2 hr1
        rw [(hderiv_h t).deriv]
        exact mul_nonneg ht0 (sin_sub_mul_cos_bounds ht0 ht1).1
    have hle := hmono ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩ hr0
    simp only [h, Real.sin_zero, mul_zero, zero_mul, sub_zero, zero_pow (by norm_num : 2 ≠ 0)] at hle
    exact hle
  · let f : ℝ → ℝ := fun s => s ^ 5 / 15 - h s
    have hderiv_f : ∀ t : ℝ, HasDerivAt f (t ^ 4 / 3 - t * (Real.sin t - t * Real.cos t)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s ^ 5 / 15) (t ^ 4 / 3) t :=
        ((hasDerivAt_pow 5 t).div_const 15).congr_deriv (by norm_num; ring)
      exact h1.sub (hderiv_h t)
    have hmono : MonotoneOn f (Set.Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) ?_ ?_ ?_
      · exact fun t _ => (hderiv_f t).continuousAt.continuousWithinAt
      · exact fun t _ => (hderiv_f t).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have ht1 : t ≤ 1 := le_trans (interior_subset ht).2 hr1
        rw [(hderiv_f t).deriv]
        have hb := (sin_sub_mul_cos_bounds ht0 ht1).2
        have hmul := mul_le_mul_of_nonneg_left hb ht0
        linarith
    have hle := hmono ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩ hr0
    simp only [f, h, zero_pow (by norm_num : 5 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
      zero_div, Real.sin_zero, mul_zero, zero_mul, sub_zero] at hle
    linarith

lemma abs_su2S2_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : |su2S2 r| ≤ 1 / 60 := by
  by_cases hr : r = 0
  · subst hr; unfold su2S2; norm_num
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hb := su2S2_num_bounds hr0 hr1
    unfold su2S2
    rw [if_neg hr]
    have hden : 0 < 4 * r ^ 5 := by positivity
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hden]; linarith
    · rw [div_le_iff₀ hden]; linarith

-- ----------------------------------------------------------------------------
-- Exact `su2ExpVec : Vec3 → Quaternion ℝ` & Componentwise Derivative Calculus
-- ----------------------------------------------------------------------------

/-- Exact `su(2) ≅ ℝ³ → SU(2) ≅ S³` exponential map in `Quaternion ℝ`:
    `exp(x) = cos ‖x‖ + (sin ‖x‖ / ‖x‖) * imagQuat x`. -/
def su2ExpVec (x : Vec3) : Quaternion ℝ :=
  ⟨Real.cos (vec3Norm x),
   su2Sinc (vec3Norm x) * x 0,
   su2Sinc (vec3Norm x) * x 1,
   su2Sinc (vec3Norm x) * x 2⟩

theorem su2ExpVec_unit (x : Vec3) : qNorm (su2ExpVec x) = 1 := by
  unfold qNorm qNormSq su2ExpVec
  set r := vec3Norm x
  have hfac : (su2Sinc r * x 0) ^ 2 + (su2Sinc r * x 1) ^ 2 + (su2Sinc r * x 2) ^ 2 =
      su2Sinc r ^ 2 * vec3NormSq x := by
    unfold vec3NormSq; ring
  rw [show Real.cos r ^ 2 + (su2Sinc r * x 0) ^ 2 + (su2Sinc r * x 1) ^ 2 +
      (su2Sinc r * x 2) ^ 2 = Real.cos r ^ 2 +
      ((su2Sinc r * x 0) ^ 2 + (su2Sinc r * x 1) ^ 2 + (su2Sinc r * x 2) ^ 2) by ring, hfac]
  by_cases hr : r = 0
  · have hnsq : vec3NormSq x = 0 := by
      have h := vec3Norm_sq x; change r ^ 2 = vec3NormSq x at h; rw [hr] at h; linarith
    rw [hr, hnsq]; simp
  · unfold su2Sinc
    rw [if_neg hr]
    have hnsq : vec3NormSq x = r ^ 2 := (vec3Norm_sq x).symm
    rw [hnsq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hr), Real.cos_sq_add_sin_sq, Real.sqrt_one]

theorem su2ExpVec_zero : su2ExpVec 0 = 1 := by
  have hnorm : vec3Norm (0 : Vec3) = 0 := by
    unfold vec3Norm vec3NormSq; simp
  apply QuaternionAlgebra.ext
  · change Real.cos (vec3Norm (0 : Vec3)) = 1; rw [hnorm, Real.cos_zero]
  · change su2Sinc (vec3Norm (0 : Vec3)) * (0 : Vec3) 0 = 0; simp
  · change su2Sinc (vec3Norm (0 : Vec3)) * (0 : Vec3) 1 = 0; simp
  · change su2Sinc (vec3Norm (0 : Vec3)) * (0 : Vec3) 2 = 0; simp

theorem qNorm_su2ExpVec_sub_one_le (x : Vec3) : qNorm (su2ExpVec x - 1) ≤ vec3Norm x := by
  have hsq : qNorm (su2ExpVec x - 1) ^ 2 ≤ vec3Norm x ^ 2 := by
    rw [qNorm_sq, vec3Norm_sq]
    have hunit : qNormSq (su2ExpVec x) = 1 := by
      have := su2ExpVec_unit x
      have hsq1 := qNorm_sq (su2ExpVec x)
      rw [this] at hsq1; linarith
    have hexp : qNormSq (su2ExpVec x - 1) = 2 * (1 - Real.cos (vec3Norm x)) := by
      unfold qNormSq at hunit ⊢
      change ((su2ExpVec x).re - 1) ^ 2 + ((su2ExpVec x).imI - 0) ^ 2 +
        ((su2ExpVec x).imJ - 0) ^ 2 + ((su2ExpVec x).imK - 0) ^ 2 = _
      have hre : (su2ExpVec x).re = Real.cos (vec3Norm x) := rfl
      linarith
    rw [hexp]
    have hb := (one_sub_cos_bounds (vec3Norm_nonneg x)).2
    have hnsq := vec3Norm_sq x
    linarith
  nlinarith [qNorm_nonneg (su2ExpVec x - 1), vec3Norm_nonneg x]

theorem qNorm_su2ExpVec_sub_one_sub_imag_le {x : Vec3} {δ : ℝ}
    (hx : vec3Norm x ≤ δ) (hδ1 : δ ≤ 1) :
    qNorm (su2ExpVec x - 1 - imagQuat x) ≤ (2 / 3 : ℝ) * δ ^ 2 := by
  set r := vec3Norm x
  have hr0 : 0 ≤ r := vec3Norm_nonneg x
  have hδ0 : 0 ≤ δ := le_trans hr0 hx
  have hrew : su2ExpVec x - 1 - imagQuat x =
      ⟨Real.cos r - 1,
       (su2Sinc r - 1) * x 0,
       (su2Sinc r - 1) * x 1,
       (su2Sinc r - 1) * x 2⟩ := by
    apply QuaternionAlgebra.ext
    · change Real.cos r - 1 - 0 = Real.cos r - 1; ring
    · change su2Sinc r * x 0 - 0 - x 0 = (su2Sinc r - 1) * x 0; ring
    · change su2Sinc r * x 1 - 0 - x 1 = (su2Sinc r - 1) * x 1; ring
    · change su2Sinc r * x 2 - 0 - x 2 = (su2Sinc r - 1) * x 2; ring
  rw [hrew]
  have hle := qNorm_le_abs_re_add_vec3Norm (Real.cos r - 1) ((su2Sinc r - 1) • x)
  have heq : (⟨Real.cos r - 1, ((su2Sinc r - 1) • x) 0, ((su2Sinc r - 1) • x) 1,
      ((su2Sinc r - 1) • x) 2⟩ : Quaternion ℝ) =
      ⟨Real.cos r - 1, (su2Sinc r - 1) * x 0, (su2Sinc r - 1) * x 1, (su2Sinc r - 1) * x 2⟩ := rfl
  rw [heq] at hle
  rw [vec3Norm_smul_local] at hle
  have hcos := one_sub_cos_bounds hr0
  have hsinc := one_sub_su2Sinc_bounds hr0
  have habs_cos : |Real.cos r - 1| ≤ r ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg hcos.1]; exact hcos.2
  have habs_sinc : |su2Sinc r - 1| ≤ r ^ 2 / 6 := by
    rw [abs_sub_comm, abs_of_nonneg hsinc.1]; exact hsinc.2
  have hprod : |su2Sinc r - 1| * r ≤ r ^ 3 / 6 := by
    have := mul_le_mul_of_nonneg_right habs_sinc hr0; linarith
  have hr2 : r ^ 2 ≤ δ ^ 2 := by nlinarith
  have hr3 : r ^ 3 ≤ δ ^ 2 := by nlinarith
  linarith

/-- Componentwise real differentiability of a quaternion-valued curve `f : ℝ → Quaternion ℝ`. -/
def QHasDerivAt (f : ℝ → Quaternion ℝ) (f' : Quaternion ℝ) (t : ℝ) : Prop :=
  HasDerivAt (fun s => (f s).re) f'.re t ∧
  HasDerivAt (fun s => (f s).imI) f'.imI t ∧
  HasDerivAt (fun s => (f s).imJ) f'.imJ t ∧
  HasDerivAt (fun s => (f s).imK) f'.imK t

lemma QHasDerivAt.add {f g : ℝ → Quaternion ℝ} {f' g' : Quaternion ℝ} {t : ℝ}
    (hf : QHasDerivAt f f' t) (hg : QHasDerivAt g g' t) :
    QHasDerivAt (fun s => f s + g s) (f' + g') t := by
  exact ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, hf.2.2.2.add hg.2.2.2⟩

lemma QHasDerivAt.mul {f g : ℝ → Quaternion ℝ} {f' g' : Quaternion ℝ} {t : ℝ}
    (hf : QHasDerivAt f f' t) (hg : QHasDerivAt g g' t) :
    QHasDerivAt (fun s => f s * g s) (f' * g t + f t * g') t := by
  rcases hf with ⟨hfr, hfi, hfj, hfk⟩
  rcases hg with ⟨hgr, hgi, hgj, hgk⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (((hfr.mul hgr).sub (hfi.mul hgi)).sub (hfj.mul hgj)).sub (hfk.mul hgk)
    have hfun : (fun s => (f s * g s).re) =
        fun s => (f s).re * (g s).re - (f s).imI * (g s).imI -
          (f s).imJ * (g s).imJ - (f s).imK * (g s).imK := by
      funext s; exact q_mul_re (f s) (g s)
    rw [hfun]
    exact h.congr_deriv (by
      change _ = (f' * g t).re + (f t * g').re
      rw [q_mul_re, q_mul_re]; ring)
  · have h := (((hfr.mul hgi).add (hfi.mul hgr)).add (hfj.mul hgk)).sub (hfk.mul hgj)
    have hfun : (fun s => (f s * g s).imI) =
        fun s => (f s).re * (g s).imI + (f s).imI * (g s).re +
          (f s).imJ * (g s).imK - (f s).imK * (g s).imJ := by
      funext s; exact q_mul_imI (f s) (g s)
    rw [hfun]
    exact h.congr_deriv (by
      change _ = (f' * g t).imI + (f t * g').imI
      rw [q_mul_imI, q_mul_imI]; ring)
  · have h := (((hfr.mul hgj).sub (hfi.mul hgk)).add (hfj.mul hgr)).add (hfk.mul hgi)
    have hfun : (fun s => (f s * g s).imJ) =
        fun s => (f s).re * (g s).imJ - (f s).imI * (g s).imK +
          (f s).imJ * (g s).re + (f s).imK * (g s).imI := by
      funext s; exact q_mul_imJ (f s) (g s)
    rw [hfun]
    exact h.congr_deriv (by
      change _ = (f' * g t).imJ + (f t * g').imJ
      rw [q_mul_imJ, q_mul_imJ]; ring)
  · have h := (((hfr.mul hgk).add (hfi.mul hgj)).sub (hfj.mul hgi)).add (hfk.mul hgr)
    have hfun : (fun s => (f s * g s).imK) =
        fun s => (f s).re * (g s).imK + (f s).imI * (g s).imJ -
          (f s).imJ * (g s).imI + (f s).imK * (g s).re := by
      funext s; exact q_mul_imK (f s) (g s)
    rw [hfun]
    exact h.congr_deriv (by
      change _ = (f' * g t).imK + (f t * g').imK
      rw [q_mul_imK, q_mul_imK]; ring)

/-- Closed-form first directional derivative `D_v (su2ExpVec)(x)` valid for ALL `x, v : Vec3`. -/
def su2ExpVecDeriv1 (x v : Vec3) : Quaternion ℝ :=
  let r := vec3Norm x
  let d := vec3Dot x v
  ⟨2 * d * su2C1 r,
   2 * d * su2S1 r * x 0 + su2Sinc r * v 0,
   2 * d * su2S1 r * x 1 + su2Sinc r * v 1,
   2 * d * su2S1 r * x 2 + su2Sinc r * v 2⟩

/-- Closed-form second directional derivative `D²_{v,v} (su2ExpVec)(x)` valid for ALL `x, v : Vec3`. -/
def su2ExpVecDeriv2 (x v : Vec3) : Quaternion ℝ :=
  let r := vec3Norm x
  let d := vec3Dot x v
  let n := vec3NormSq v
  ⟨4 * d ^ 2 * su2C2 r + 2 * n * su2C1 r,
   (4 * d ^ 2 * su2S2 r + 2 * n * su2S1 r) * x 0 + 4 * d * su2S1 r * v 0,
   (4 * d ^ 2 * su2S2 r + 2 * n * su2S1 r) * x 1 + 4 * d * su2S1 r * v 1,
   (4 * d ^ 2 * su2S2 r + 2 * n * su2S1 r) * x 2 + 4 * d * su2S1 r * v 2⟩

lemma su2ExpVecDeriv1_zero (v : Vec3) : su2ExpVecDeriv1 0 v = imagQuat v := by
  have hn : vec3Norm (0 : Vec3) = 0 := by unfold vec3Norm vec3NormSq; simp
  have hd : vec3Dot 0 v = 0 := by unfold vec3Dot; simp
  ext <;> simp [su2ExpVecDeriv1, imagQuat, hn, hd, su2Sinc]

lemma su2ExpVecDeriv2_zero (v : Vec3) :
    su2ExpVecDeriv2 0 v = ⟨-vec3NormSq v, 0, 0, 0⟩ := by
  have hn : vec3Norm (0 : Vec3) = 0 := by unfold vec3Norm vec3NormSq; simp
  have hd : vec3Dot 0 v = 0 := by unfold vec3Dot; simp
  apply QuaternionAlgebra.ext
  · simp [su2ExpVecDeriv2, hn, hd, su2C1, su2Sinc]; ring
  · simp [su2ExpVecDeriv2, hn, hd]
  · simp [su2ExpVecDeriv2, hn, hd]
  · simp [su2ExpVecDeriv2, hn, hd]

private lemma hasDerivAt_vec3NormSq_line (x v : Vec3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => vec3NormSq (x + s • v)) (2 * vec3Dot (x + t • v) v) t := by
  have hfun : (fun s : ℝ => vec3NormSq (x + s • v)) =
      fun s => vec3NormSq x + 2 * vec3Dot x v * s + vec3NormSq v * s ^ 2 := by
    funext s; unfold vec3NormSq vec3Dot; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => vec3NormSq x + 2 * vec3Dot x v * s)
      (2 * vec3Dot x v) t :=
    ((hasDerivAt_const t (vec3NormSq x)).add
      ((hasDerivAt_id t).const_mul (2 * vec3Dot x v))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ => vec3NormSq v * s ^ 2) (2 * vec3NormSq v * t) t :=
    ((hasDerivAt_pow 2 t).const_mul (vec3NormSq v)).congr_deriv (by norm_num; ring)
  exact (h1.add h2).congr_deriv (by
    unfold vec3Dot vec3NormSq; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)

private lemma hasDerivAt_vec3Norm_line {x v : Vec3} {t : ℝ} (hne : vec3Norm (x + t • v) ≠ 0) :
    HasDerivAt (fun s : ℝ => vec3Norm (x + s • v))
      (vec3Dot (x + t • v) v / vec3Norm (x + t • v)) t := by
  have hnsq_ne : vec3NormSq (x + t • v) ≠ 0 := by
    intro h0; apply hne; unfold vec3Norm; rw [h0, Real.sqrt_zero]
  have hu := hasDerivAt_vec3NormSq_line x v t
  have hsqrt := (Real.hasDerivAt_sqrt hnsq_ne).comp t hu
  exact hsqrt.congr_deriv (by unfold vec3Norm; field_simp [hne])

private lemma hasDerivAt_cos_vec3Norm_line {x v : Vec3} {t : ℝ} (hne : vec3Norm (x + t • v) ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.cos (vec3Norm (x + s • v)))
      (2 * vec3Dot (x + t • v) v * su2C1 (vec3Norm (x + t • v))) t := by
  have hr := hasDerivAt_vec3Norm_line hne
  have hc := (Real.hasDerivAt_cos (vec3Norm (x + t • v))).comp t hr
  exact hc.congr_deriv (by unfold su2C1 su2Sinc; rw [if_neg hne]; field_simp [hne])

private lemma hasDerivAt_sinc_vec3Norm_line {x v : Vec3} {t : ℝ} (hne : vec3Norm (x + t • v) ≠ 0) :
    HasDerivAt (fun s : ℝ => su2Sinc (vec3Norm (x + s • v)))
      (2 * vec3Dot (x + t • v) v * su2S1 (vec3Norm (x + t • v))) t := by
  have hr := hasDerivAt_vec3Norm_line hne
  have hcont : ContinuousAt (fun s : ℝ => vec3Norm (x + s • v)) t := hr.continuousAt
  have hev : ∀ᶠ s in nhds t, su2Sinc (vec3Norm (x + s • v)) =
      Real.sin (vec3Norm (x + s • v)) / vec3Norm (x + s • v) := by
    filter_upwards [hcont.eventually_ne hne] with s hs
    unfold su2Sinc; rw [if_neg hs]
  have hdiv : HasDerivAt (fun s : ℝ => Real.sin (vec3Norm (x + s • v)) / vec3Norm (x + s • v))
      (2 * vec3Dot (x + t • v) v * su2S1 (vec3Norm (x + t • v))) t := by
    have hsin := (Real.hasDerivAt_sin (vec3Norm (x + t • v))).comp t hr
    have hq := hsin.div hr hne
    exact hq.congr_deriv (by
      simp only [Function.comp_apply]; unfold su2S1; rw [if_neg hne]; field_simp [hne])
  exact hdiv.congr_of_eventuallyEq hev

private lemma hasDerivAt_su2S1_vec3Norm_line {x v : Vec3} {t : ℝ}
    (hne : vec3Norm (x + t • v) ≠ 0) :
    HasDerivAt (fun s : ℝ => su2S1 (vec3Norm (x + s • v)))
      (2 * vec3Dot (x + t • v) v * su2S2 (vec3Norm (x + t • v))) t := by
  have hr := hasDerivAt_vec3Norm_line hne
  have hcont : ContinuousAt (fun s : ℝ => vec3Norm (x + s • v)) t := hr.continuousAt
  have hev : ∀ᶠ s in nhds t, su2S1 (vec3Norm (x + s • v)) =
      (vec3Norm (x + s • v) * Real.cos (vec3Norm (x + s • v)) -
        Real.sin (vec3Norm (x + s • v))) / (2 * vec3Norm (x + s • v) ^ 3) := by
    filter_upwards [hcont.eventually_ne hne] with s hs
    unfold su2S1; rw [if_neg hs]
  have hnum : HasDerivAt
      (fun s : ℝ => vec3Norm (x + s • v) * Real.cos (vec3Norm (x + s • v)) -
        Real.sin (vec3Norm (x + s • v)))
      (-(vec3Norm (x + t • v) * Real.sin (vec3Norm (x + t • v))) *
        (vec3Dot (x + t • v) v / vec3Norm (x + t • v))) t := by
    have hcos := (Real.hasDerivAt_cos (vec3Norm (x + t • v))).comp t hr
    have hsin := (Real.hasDerivAt_sin (vec3Norm (x + t • v))).comp t hr
    exact ((hr.mul hcos).sub hsin).congr_deriv (by simp only [Function.comp_apply]; ring)
  have hden : HasDerivAt (fun s : ℝ => 2 * vec3Norm (x + s • v) ^ 3)
      (6 * vec3Norm (x + t • v) ^ 2 * (vec3Dot (x + t • v) v / vec3Norm (x + t • v))) t := by
    have hp := (hasDerivAt_pow 3 (vec3Norm (x + t • v))).comp t hr
    exact (hp.const_mul 2).congr_deriv (by norm_num; ring)
  have hden_ne : 2 * vec3Norm (x + t • v) ^ 3 ≠ 0 := by positivity
  have hq := hnum.div hden hden_ne
  have hdiv : HasDerivAt
      (fun s : ℝ => (vec3Norm (x + s • v) * Real.cos (vec3Norm (x + s • v)) -
        Real.sin (vec3Norm (x + s • v))) / (2 * vec3Norm (x + s • v) ^ 3))
      (2 * vec3Dot (x + t • v) v * su2S2 (vec3Norm (x + t • v))) t :=
    hq.congr_deriv (by unfold su2S2; rw [if_neg hne]; field_simp [hne]; ring)
  exact hdiv.congr_of_eventuallyEq hev

private lemma vec3_eq_zero_of_vec3Norm_eq_zero {u : Vec3} (h : vec3Norm u = 0) : u = 0 := by
  have hsq : vec3NormSq u = 0 := by
    have := vec3Norm_sq u; rw [h] at this; linarith
  unfold vec3NormSq at hsq
  have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Exact closed-form simplification of `su2ExpVec (s • v)` along a ray through the origin. -/
private lemma su2ExpVec_smul_re (v : Vec3) (s : ℝ) :
    (su2ExpVec (s • v)).re = Real.cos (s * vec3Norm v) := by
  simp only [su2ExpVec, vec3Norm_smul_local]
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_neg hs, neg_mul, Real.cos_neg]

private lemma su2ExpVec_smul_im (v : Vec3) (i : Fin 3) (s : ℝ) :
    su2Sinc (vec3Norm (s • v)) * (s • v) i =
      if vec3Norm v = 0 then 0 else (Real.sin (s * vec3Norm v) / vec3Norm v) * v i := by
  by_cases hv : vec3Norm v = 0
  · rw [if_pos hv]
    have hv0 : v = 0 := vec3_eq_zero_of_vec3Norm_eq_zero hv
    subst hv0; simp
  · rw [if_neg hv]
    rw [vec3Norm_smul_local]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hs : s = 0
    · subst hs; simp
    · have hne : |s| * vec3Norm v ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hs) hv
      unfold su2Sinc
      rw [if_neg hne]
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · rw [abs_of_neg hlt, neg_mul, Real.sin_neg]
        field_simp [hs, hv]
      · rw [abs_of_pos hgt]
        field_simp [hs, hv]

private lemma su2ExpVecDeriv1_smul_re (v : Vec3) (s : ℝ) :
    (su2ExpVecDeriv1 (s • v) v).re = -(vec3Norm v * Real.sin (s * vec3Norm v)) := by
  simp only [su2ExpVecDeriv1]
  have hd : vec3Dot (s • v) v = s * vec3NormSq v := by
    unfold vec3Dot vec3NormSq; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hd, vec3Norm_smul_local, ← vec3Norm_sq v]
  by_cases hv : vec3Norm v = 0
  · rw [hv]; simp
  · by_cases hs : s = 0
    · subst hs; simp
    · have hne : |s| * vec3Norm v ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hs) hv
      unfold su2C1 su2Sinc
      rw [if_neg hne]
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · rw [abs_of_neg hlt, show -s * vec3Norm v = -(s * vec3Norm v) by ring, Real.sin_neg]
        field_simp [hs, hv]
      · rw [abs_of_pos hgt]
        field_simp [hs, hv]

private lemma su2ExpVecDeriv1_smul_im (v : Vec3) (i : Fin 3) (s : ℝ) :
    2 * vec3Dot (s • v) v * su2S1 (vec3Norm (s • v)) * (s • v) i +
      su2Sinc (vec3Norm (s • v)) * v i =
      Real.cos (s * vec3Norm v) * v i := by
  have hd : vec3Dot (s • v) v = s * vec3NormSq v := by
    unfold vec3Dot vec3NormSq; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hd, vec3Norm_smul_local, ← vec3Norm_sq v]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hv : vec3Norm v = 0
  · have hv0 : v = 0 := vec3_eq_zero_of_vec3Norm_eq_zero hv
    subst hv0; simp
  · by_cases hs : s = 0
    · subst hs; simp [su2Sinc]
    · have hne : |s| * vec3Norm v ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hs) hv
      unfold su2S1 su2Sinc
      rw [if_neg hne, if_neg hne]
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · rw [abs_of_neg hlt, neg_mul, Real.cos_neg, Real.sin_neg]
        field_simp [hs, hv]; ring
      · rw [abs_of_pos hgt]
        field_simp [hs, hv]; ring

/-- **Exact Global First Directional Derivative of `su2ExpVec` (All `x, v : Vec3`, All `t : ℝ`):**
    Valid everywhere, including when `x + t • v = 0`. -/
theorem qHasDerivAt_su2ExpVec (x v : Vec3) (t : ℝ) :
    QHasDerivAt (fun s : ℝ => su2ExpVec (x + s • v)) (su2ExpVecDeriv1 (x + t • v) v) t := by
  by_cases hne : vec3Norm (x + t • v) ≠ 0
  · have hcos := hasDerivAt_cos_vec3Norm_line hne
    have hsinc := hasDerivAt_sinc_vec3Norm_line hne
    have him : ∀ i : Fin 3,
        HasDerivAt (fun s : ℝ => su2Sinc (vec3Norm (x + s • v)) * (x + s • v) i)
          (2 * vec3Dot (x + t • v) v * su2S1 (vec3Norm (x + t • v)) * (x + t • v) i +
            su2Sinc (vec3Norm (x + t • v)) * v i) t := by
      intro i
      have hlin : HasDerivAt (fun s : ℝ => (x + s • v) i) (v i) t := by
        have : (fun s : ℝ => (x + s • v) i) = fun s => x i + s * v i := by
          funext s; simp
        rw [this]
        exact ((hasDerivAt_const t (x i)).add ((hasDerivAt_id t).mul_const (v i))).congr_deriv
          (by ring)
      exact hsinc.mul hlin
    exact ⟨hcos, him 0, him 1, him 2⟩
  · push Not at hne
    have hx0 : x + t • v = 0 := vec3_eq_zero_of_vec3Norm_eq_zero hne
    have hshift : ∀ s : ℝ, x + s • v = (s - t) • v := by
      intro s
      funext i
      have hi : x i + t * v i = 0 := by
        have := congrFun hx0 i; simpa using this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [hx0, su2ExpVecDeriv1_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hfun : (fun s : ℝ => (su2ExpVec (x + s • v)).re) =
          fun s => Real.cos ((s - t) * vec3Norm v) := by
        funext s; rw [hshift s, su2ExpVec_smul_re]
      rw [hfun]
      have hlin : HasDerivAt (fun s : ℝ => (s - t) * vec3Norm v) (vec3Norm v) t :=
        (((hasDerivAt_id t).sub_const t).mul_const (vec3Norm v)).congr_deriv (by ring)
      have hc := (Real.hasDerivAt_cos ((t - t) * vec3Norm v)).comp t hlin
      exact hc.congr_deriv (by simp [imagQuat])
    · have hfun : (fun s : ℝ => (su2ExpVec (x + s • v)).imI) =
          fun s => if vec3Norm v = 0 then 0 else (Real.sin ((s - t) * vec3Norm v) / vec3Norm v) * v 0 := by
        funext s; change su2Sinc (vec3Norm (x + s • v)) * (x + s • v) 0 = _
        rw [hshift s, su2ExpVec_smul_im]
      rw [hfun]
      by_cases hv : vec3Norm v = 0
      · have hv0 : v = 0 := vec3_eq_zero_of_vec3Norm_eq_zero hv
        subst hv0; simp [imagQuat, hasDerivAt_const]
      · simp only [hv, ↓reduceIte]
        have hlin : HasDerivAt (fun s : ℝ => (s - t) * vec3Norm v) (vec3Norm v) t :=
          (((hasDerivAt_id t).sub_const t).mul_const (vec3Norm v)).congr_deriv (by ring)
        have hs := (((Real.hasDerivAt_sin ((t - t) * vec3Norm v)).comp t hlin).div_const (vec3Norm v)).mul_const (v 0)
        exact hs.congr_deriv (by simp [imagQuat, hv])
    · have hfun : (fun s : ℝ => (su2ExpVec (x + s • v)).imJ) =
          fun s => if vec3Norm v = 0 then 0 else (Real.sin ((s - t) * vec3Norm v) / vec3Norm v) * v 1 := by
        funext s; change su2Sinc (vec3Norm (x + s • v)) * (x + s • v) 1 = _
        rw [hshift s, su2ExpVec_smul_im]
      rw [hfun]
      by_cases hv : vec3Norm v = 0
      · have hv0 : v = 0 := vec3_eq_zero_of_vec3Norm_eq_zero hv
        subst hv0; simp [imagQuat, hasDerivAt_const]
      · simp only [hv, ↓reduceIte]
        have hlin : HasDerivAt (fun s : ℝ => (s - t) * vec3Norm v) (vec3Norm v) t :=
          (((hasDerivAt_id t).sub_const t).mul_const (vec3Norm v)).congr_deriv (by ring)
        have hs := (((Real.hasDerivAt_sin ((t - t) * vec3Norm v)).comp t hlin).div_const (vec3Norm v)).mul_const (v 1)
        exact hs.congr_deriv (by simp [imagQuat, hv])
    · have hfun : (fun s : ℝ => (su2ExpVec (x + s • v)).imK) =
          fun s => if vec3Norm v = 0 then 0 else (Real.sin ((s - t) * vec3Norm v) / vec3Norm v) * v 2 := by
        funext s; change su2Sinc (vec3Norm (x + s • v)) * (x + s • v) 2 = _
        rw [hshift s, su2ExpVec_smul_im]
      rw [hfun]
      by_cases hv : vec3Norm v = 0
      · have hv0 : v = 0 := vec3_eq_zero_of_vec3Norm_eq_zero hv
        subst hv0; simp [imagQuat, hasDerivAt_const]
      · simp only [hv, ↓reduceIte]
        have hlin : HasDerivAt (fun s : ℝ => (s - t) * vec3Norm v) (vec3Norm v) t :=
          (((hasDerivAt_id t).sub_const t).mul_const (vec3Norm v)).congr_deriv (by ring)
        have hs := (((Real.hasDerivAt_sin ((t - t) * vec3Norm v)).comp t hlin).div_const (vec3Norm v)).mul_const (v 2)
        exact hs.congr_deriv (by simp [imagQuat, hv])

/-- **Exact Second Directional Derivative of `su2ExpVec` at `t = 0` (All `x, v : Vec3`):**
    Valid everywhere, including at `x = 0`. -/
theorem qHasDeriv2At_su2ExpVec (x v : Vec3) :
    QHasDerivAt (fun t : ℝ => su2ExpVecDeriv1 (x + t • v) v) (su2ExpVecDeriv2 x v) 0 := by
  by_cases hne : vec3Norm x ≠ 0
  · have hne0 : vec3Norm (x + (0 : ℝ) • v) ≠ 0 := by simpa using hne
    have hsinc := hasDerivAt_sinc_vec3Norm_line hne0
    have hs1 := hasDerivAt_su2S1_vec3Norm_line hne0
    have hc1 : HasDerivAt (fun s : ℝ => su2C1 (vec3Norm (x + s • v)))
        (2 * vec3Dot x v * su2C2 (vec3Norm x)) 0 := by
      have h := hsinc.const_mul (-(1 / 2 : ℝ))
      exact h.congr_deriv (by simp [su2C2]; ring)
    have hd : HasDerivAt (fun s : ℝ => 2 * vec3Dot (x + s • v) v) (2 * vec3NormSq v) 0 := by
      have hfun : (fun s : ℝ => 2 * vec3Dot (x + s • v) v) =
          fun s => 2 * vec3Dot x v + 2 * vec3NormSq v * s := by
        funext s; unfold vec3Dot vec3NormSq; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfun]
      exact ((hasDerivAt_const 0 (2 * vec3Dot x v)).add
        ((hasDerivAt_id 0).const_mul (2 * vec3NormSq v))).congr_deriv (by ring)
    have hre : HasDerivAt (fun s : ℝ => (su2ExpVecDeriv1 (x + s • v) v).re)
        (su2ExpVecDeriv2 x v).re 0 :=
      (hd.mul hc1).congr_deriv (by simp only [su2ExpVecDeriv2, zero_smul, add_zero]; ring)
    have him : ∀ i : Fin 3,
        HasDerivAt (fun s : ℝ => 2 * vec3Dot (x + s • v) v * su2S1 (vec3Norm (x + s • v)) *
            (x + s • v) i + su2Sinc (vec3Norm (x + s • v)) * v i)
          ((4 * vec3Dot x v ^ 2 * su2S2 (vec3Norm x) + 2 * vec3NormSq v * su2S1 (vec3Norm x)) *
            x i + 4 * vec3Dot x v * su2S1 (vec3Norm x) * v i) 0 := by
      intro i
      have hlin : HasDerivAt (fun s : ℝ => (x + s • v) i) (v i) 0 := by
        have : (fun s : ℝ => (x + s • v) i) = fun s => x i + s * v i := by
          funext s; simp
        rw [this]
        exact ((hasDerivAt_const 0 (x i)).add ((hasDerivAt_id 0).mul_const (v i))).congr_deriv
          (by ring)
      have h1 := (hd.mul hs1).mul hlin
      have h2 := hsinc.mul_const (v i)
      exact (h1.add h2).congr_deriv (by
        simp only [Pi.mul_apply, zero_smul, add_zero]
        ring)
    exact ⟨hre, him 0, him 1, him 2⟩
  · push Not at hne
    have hx0 : x = 0 := vec3_eq_zero_of_vec3Norm_eq_zero hne
    subst hx0
    rw [su2ExpVecDeriv2_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hfun : (fun t : ℝ => (su2ExpVecDeriv1 (0 + t • v) v).re) =
          fun t => -(vec3Norm v * Real.sin (t * vec3Norm v)) := by
        funext t; rw [zero_add, su2ExpVecDeriv1_smul_re]
      rw [hfun]
      have hlin : HasDerivAt (fun t : ℝ => t * vec3Norm v) (vec3Norm v) 0 :=
        ((hasDerivAt_id 0).mul_const (vec3Norm v)).congr_deriv (by ring)
      have hs := (((Real.hasDerivAt_sin ((0 : ℝ) * vec3Norm v)).comp 0 hlin).const_mul (vec3Norm v)).neg
      exact hs.congr_deriv (by
        have hsq := vec3Norm_sq v
        simp only [zero_mul, Real.cos_zero]
        nlinarith)
    · have hfun : (fun t : ℝ => (su2ExpVecDeriv1 (0 + t • v) v).imI) =
          fun t => Real.cos (t * vec3Norm v) * v 0 := by
        funext t
        change 2 * vec3Dot (0 + t • v) v * su2S1 (vec3Norm (0 + t • v)) * (0 + t • v) 0 +
          su2Sinc (vec3Norm (0 + t • v)) * v 0 = _
        rw [zero_add, su2ExpVecDeriv1_smul_im]
      rw [hfun]
      have hlin : HasDerivAt (fun t : ℝ => t * vec3Norm v) (vec3Norm v) 0 :=
        ((hasDerivAt_id 0).mul_const (vec3Norm v)).congr_deriv (by ring)
      have hc := ((Real.hasDerivAt_cos ((0 : ℝ) * vec3Norm v)).comp 0 hlin).mul_const (v 0)
      exact hc.congr_deriv (by simp)
    · have hfun : (fun t : ℝ => (su2ExpVecDeriv1 (0 + t • v) v).imJ) =
          fun t => Real.cos (t * vec3Norm v) * v 1 := by
        funext t
        change 2 * vec3Dot (0 + t • v) v * su2S1 (vec3Norm (0 + t • v)) * (0 + t • v) 1 +
          su2Sinc (vec3Norm (0 + t • v)) * v 1 = _
        rw [zero_add, su2ExpVecDeriv1_smul_im]
      rw [hfun]
      have hlin : HasDerivAt (fun t : ℝ => t * vec3Norm v) (vec3Norm v) 0 :=
        ((hasDerivAt_id 0).mul_const (vec3Norm v)).congr_deriv (by ring)
      have hc := ((Real.hasDerivAt_cos ((0 : ℝ) * vec3Norm v)).comp 0 hlin).mul_const (v 1)
      exact hc.congr_deriv (by simp)
    · have hfun : (fun t : ℝ => (su2ExpVecDeriv1 (0 + t • v) v).imK) =
          fun t => Real.cos (t * vec3Norm v) * v 2 := by
        funext t
        change 2 * vec3Dot (0 + t • v) v * su2S1 (vec3Norm (0 + t • v)) * (0 + t • v) 2 +
          su2Sinc (vec3Norm (0 + t • v)) * v 2 = _
        rw [zero_add, su2ExpVecDeriv1_smul_im]
      rw [hfun]
      have hlin : HasDerivAt (fun t : ℝ => t * vec3Norm v) (vec3Norm v) 0 :=
        ((hasDerivAt_id 0).mul_const (vec3Norm v)).congr_deriv (by ring)
      have hc := ((Real.hasDerivAt_cos ((0 : ℝ) * vec3Norm v)).comp 0 hlin).mul_const (v 2)
      exact hc.congr_deriv (by simp)

-- ----------------------------------------------------------------------------
-- Explicit Small-Field Norm Deviation Bounds for `su2ExpVecDeriv1` & `Deriv2`
-- ----------------------------------------------------------------------------

theorem qNorm_su2ExpVecDeriv1_sub_imag_le {x : Vec3} {δ : ℝ}
    (hx : vec3Norm x ≤ δ) (hδ1 : δ ≤ 1) (v : Vec3) :
    qNorm (su2ExpVecDeriv1 x v - imagQuat v) ≤ (3 / 2 : ℝ) * δ * vec3Norm v := by
  set r := vec3Norm x
  have hr0 : 0 ≤ r := vec3Norm_nonneg x
  have hr1 : r ≤ 1 := le_trans hx hδ1
  have hδ0 : 0 ≤ δ := le_trans hr0 hx
  have hv0 : 0 ≤ vec3Norm v := vec3Norm_nonneg v
  let a : ℝ := 2 * vec3Dot x v * su2C1 r
  let w : Vec3 := (2 * vec3Dot x v * su2S1 r) • x + (su2Sinc r - 1) • v
  have hrew : su2ExpVecDeriv1 x v - imagQuat v = ⟨a, w 0, w 1, w 2⟩ := by
    ext <;> simp [su2ExpVecDeriv1, imagQuat, a, w, r] <;> ring
  rw [hrew]
  have hle := qNorm_le_abs_re_add_vec3Norm a w
  have ha : |a| ≤ r * vec3Norm v := by
    change |2 * vec3Dot x v * su2C1 r| ≤ r * vec3Norm v
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hdot := abs_vec3Dot_le_local x v
    have hc1 := abs_su2C1_le_half hr0 hr1
    nlinarith [abs_nonneg (vec3Dot x v), abs_nonneg (su2C1 r)]
  have hw : vec3Norm w ≤ (1 / 2 : ℝ) * r ^ 2 * vec3Norm v := by
    calc vec3Norm w
        ≤ vec3Norm ((2 * vec3Dot x v * su2S1 r) • x) + vec3Norm ((su2Sinc r - 1) • v) :=
          vec3Norm_add_le_local _ _
      _ = |2 * vec3Dot x v * su2S1 r| * r + |su2Sinc r - 1| * vec3Norm v := by
          rw [vec3Norm_smul_local, vec3Norm_smul_local]
      _ ≤ (1 / 3 : ℝ) * r ^ 2 * vec3Norm v + (1 / 6 : ℝ) * r ^ 2 * vec3Norm v := by
          have hdot := abs_vec3Dot_le_local x v
          have hs1 := abs_su2S1_le hr0 hr1
          have hsinc := one_sub_su2Sinc_bounds hr0
          have habs_s : |su2Sinc r - 1| ≤ r ^ 2 / 6 := by
            rw [abs_sub_comm, abs_of_nonneg hsinc.1]; exact hsinc.2
          have hterm1 : |2 * vec3Dot x v * su2S1 r| * r ≤ (1 / 3 : ℝ) * r ^ 2 * vec3Norm v := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            have h1 : 2 * |vec3Dot x v| * |su2S1 r| ≤ 2 * (r * vec3Norm v) * (1 / 6) := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdot (by norm_num : (0 : ℝ) ≤ 2))
                (abs_nonneg (su2S1 r))
              have := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ 2 * (r * vec3Norm v))
              linarith
            have h2 := mul_le_mul_of_nonneg_right h1 hr0
            linarith
          have hterm2 : |su2Sinc r - 1| * vec3Norm v ≤ (1 / 6 : ℝ) * r ^ 2 * vec3Norm v := by
            have := mul_le_mul_of_nonneg_right habs_s hv0; linarith
          linarith
      _ = (1 / 2 : ℝ) * r ^ 2 * vec3Norm v := by ring
  have hr2 : r ^ 2 ≤ δ := by nlinarith
  nlinarith

theorem qNorm_su2ExpVecDeriv1_le {x : Vec3} {δ : ℝ}
    (hx : vec3Norm x ≤ δ) (hδ : δ ≤ 1 / 4) (v : Vec3) :
    qNorm (su2ExpVecDeriv1 x v) ≤ 2 * vec3Norm v := by
  have hdiff := qNorm_su2ExpVecDeriv1_sub_imag_le hx (by linarith) v
  have htri : qNorm (su2ExpVecDeriv1 x v) ≤
      qNorm (su2ExpVecDeriv1 x v - imagQuat v) + qNorm (imagQuat v) := by
    have := qNorm_add_le (su2ExpVecDeriv1 x v - imagQuat v) (imagQuat v)
    simpa [sub_add_cancel] using this
  rw [qNorm_imagQuat] at htri
  have hv0 : 0 ≤ vec3Norm v := vec3Norm_nonneg v
  nlinarith

theorem qNorm_su2ExpVecDeriv2_add_normSq_le {x : Vec3} {δ : ℝ}
    (hx : vec3Norm x ≤ δ) (hδ1 : δ ≤ 1) (v : Vec3) :
    qNorm (su2ExpVecDeriv2 x v + ⟨vec3NormSq v, 0, 0, 0⟩) ≤ 2 * δ * vec3NormSq v := by
  set r := vec3Norm x
  have hr0 : 0 ≤ r := vec3Norm_nonneg x
  have hr1 : r ≤ 1 := le_trans hx hδ1
  have hδ0 : 0 ≤ δ := le_trans hr0 hx
  have hv0 : 0 ≤ vec3Norm v := vec3Norm_nonneg v
  have hn0 : 0 ≤ vec3NormSq v := vec3NormSq_nonneg v
  have hnsq : vec3Norm v ^ 2 = vec3NormSq v := vec3Norm_sq v
  let a : ℝ := 4 * vec3Dot x v ^ 2 * su2C2 r + 2 * vec3NormSq v * (su2C1 r + 1 / 2)
  let w : Vec3 := (4 * vec3Dot x v ^ 2 * su2S2 r + 2 * vec3NormSq v * su2S1 r) • x +
    (4 * vec3Dot x v * su2S1 r) • v
  have hrew : su2ExpVecDeriv2 x v + ⟨vec3NormSq v, 0, 0, 0⟩ = ⟨a, w 0, w 1, w 2⟩ := by
    apply QuaternionAlgebra.ext
    · simp [su2ExpVecDeriv2, a, r]; ring
    · simp [su2ExpVecDeriv2, w, r]
    · simp [su2ExpVecDeriv2, w, r]
    · simp [su2ExpVecDeriv2, w, r]
  rw [hrew]
  have hle := qNorm_le_abs_re_add_vec3Norm a w
  have hdot_sq : vec3Dot x v ^ 2 ≤ r ^ 2 * vec3NormSq v := by
    have h1 := abs_vec3Dot_le_local x v
    have h2 : |vec3Dot x v| ^ 2 ≤ (r * vec3Norm v) ^ 2 := by
      nlinarith [abs_nonneg (vec3Dot x v), mul_nonneg hr0 hv0]
    rw [sq_abs, mul_pow, hnsq] at h2
    exact h2
  have ha : |a| ≤ (1 / 2 : ℝ) * r ^ 2 * vec3NormSq v := by
    change |4 * vec3Dot x v ^ 2 * su2C2 r + 2 * vec3NormSq v * (su2C1 r + 1 / 2)| ≤ _
    refine (abs_add_le _ _).trans ?_
    have hc2 := abs_su2C2_le hr0 hr1
    have hc1 := abs_su2C1_add_half_le hr0
    have ht1 : |4 * vec3Dot x v ^ 2 * su2C2 r| ≤ (1 / 3 : ℝ) * r ^ 2 * vec3NormSq v := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * vec3Dot x v ^ 2)]
      have h1 := mul_le_mul_of_nonneg_left hc2 (by positivity : (0 : ℝ) ≤ 4 * vec3Dot x v ^ 2)
      nlinarith
    have ht2 : |2 * vec3NormSq v * (su2C1 r + 1 / 2)| ≤ (1 / 6 : ℝ) * r ^ 2 * vec3NormSq v := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * vec3NormSq v)]
      have h1 := mul_le_mul_of_nonneg_left hc1 (by positivity : (0 : ℝ) ≤ 2 * vec3NormSq v)
      linarith
    linarith
  have hw : vec3Norm w ≤ (16 / 15 : ℝ) * r * vec3NormSq v := by
    calc vec3Norm w
        ≤ vec3Norm ((4 * vec3Dot x v ^ 2 * su2S2 r + 2 * vec3NormSq v * su2S1 r) • x) +
          vec3Norm ((4 * vec3Dot x v * su2S1 r) • v) := vec3Norm_add_le_local _ _
      _ = |4 * vec3Dot x v ^ 2 * su2S2 r + 2 * vec3NormSq v * su2S1 r| * r +
          |4 * vec3Dot x v * su2S1 r| * vec3Norm v := by
          rw [vec3Norm_smul_local, vec3Norm_smul_local]
      _ ≤ ((1 / 15 : ℝ) * r ^ 2 * vec3NormSq v + (1 / 3 : ℝ) * vec3NormSq v) * r +
          (2 / 3 : ℝ) * r * vec3NormSq v := by
          have hs2 := abs_su2S2_le hr0 hr1
          have hs1 := abs_su2S1_le hr0 hr1
          have hdot := abs_vec3Dot_le_local x v
          have ht1a : |4 * vec3Dot x v ^ 2 * su2S2 r| ≤ (1 / 15 : ℝ) * r ^ 2 * vec3NormSq v := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * vec3Dot x v ^ 2)]
            have := mul_le_mul_of_nonneg_left hs2 (by positivity : (0 : ℝ) ≤ 4 * vec3Dot x v ^ 2)
            nlinarith
          have ht1b : |2 * vec3NormSq v * su2S1 r| ≤ (1 / 3 : ℝ) * vec3NormSq v := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * vec3NormSq v)]
            have := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ 2 * vec3NormSq v)
            linarith
          have ht1 : |4 * vec3Dot x v ^ 2 * su2S2 r + 2 * vec3NormSq v * su2S1 r| * r ≤
              ((1 / 15 : ℝ) * r ^ 2 * vec3NormSq v + (1 / 3 : ℝ) * vec3NormSq v) * r := by
            exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ht1a ht1b)) hr0
          have ht2 : |4 * vec3Dot x v * su2S1 r| * vec3Norm v ≤ (2 / 3 : ℝ) * r * vec3NormSq v := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
            have h1 : 4 * |vec3Dot x v| * |su2S1 r| ≤ (2 / 3 : ℝ) * r * vec3Norm v := by
              have ha1 := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdot (by norm_num : (0 : ℝ) ≤ 4)) (abs_nonneg (su2S1 r))
              have ha2 := mul_le_mul_of_nonneg_left hs1
                (by positivity : (0 : ℝ) ≤ 4 * (r * vec3Norm v))
              linarith
            have h2 := mul_le_mul_of_nonneg_right h1 hv0
            nlinarith
          linarith
      _ ≤ (16 / 15 : ℝ) * r * vec3NormSq v := by
          have hr3 : r ^ 2 * r ≤ r := by nlinarith
          nlinarith
  have hr2 : r ^ 2 ≤ δ := by nlinarith
  nlinarith

theorem qNorm_su2ExpVecDeriv2_le {x : Vec3} {δ : ℝ}
    (hx : vec3Norm x ≤ δ) (hδ : δ ≤ 1 / 4) (v : Vec3) :
    qNorm (su2ExpVecDeriv2 x v) ≤ (3 / 2 : ℝ) * vec3NormSq v := by
  have hdiff := qNorm_su2ExpVecDeriv2_add_normSq_le hx (by linarith) v
  have htri : qNorm (su2ExpVecDeriv2 x v) ≤
      qNorm (su2ExpVecDeriv2 x v + ⟨vec3NormSq v, 0, 0, 0⟩) +
        qNorm (⟨vec3NormSq v, 0, 0, 0⟩ : Quaternion ℝ) := by
    have := qNorm_sub_le (su2ExpVecDeriv2 x v + ⟨vec3NormSq v, 0, 0, 0⟩) ⟨vec3NormSq v, 0, 0, 0⟩
    simpa [add_sub_cancel_right] using this
  rw [qNorm_scalar, abs_of_nonneg (vec3NormSq_nonneg v)] at htri
  have hn0 : 0 ≤ vec3NormSq v := vec3NormSq_nonneg v
  nlinarith

end SU2ExpVecAndDerivatives

-- ============================================================================
-- Section 2: Exact 4-Link `SU(2)` Wilson Plaquette Action Hessian & Pointwise
--            `O(δ)` Non-Quadratic Remainder Bound
-- ============================================================================

section FourLinkPlaquetteHessian

/-- Actual 4-link `SU(2)` Wilson plaquette action in exponential coordinates:
    `1 - ½ Re Tr(exp(x₁) exp(x₂) exp(-x₃) exp(-x₄))`. -/
def wilsonPlaqAction4 (x₁ x₂ x₃ x₄ : Vec3) : ℝ :=
  1 - (su2ExpVec x₁ * su2ExpVec x₂ * su2ExpVec (-x₃) * su2ExpVec (-x₄)).re

/-- Exact quadratic (Abelianized) 4-link plaquette action:
    `(1 / 2) * ‖x₁ + x₂ - x₃ - x₄‖²`. -/
def quadPlaqAction4 (x₁ x₂ x₃ x₄ : Vec3) : ℝ :=
  (1 / 2 : ℝ) * vec3NormSq (x₁ + x₂ - x₃ - x₄)

/-- Exact second directional derivative `d²/dt²|_{t=0} wilsonPlaqAction4 (x + t • v)`. -/
def wilsonPlaqHessian4 (x₁ x₂ x₃ x₄ v₁ v₂ v₃ v₄ : Vec3) : ℝ :=
  deriv (deriv (fun t : ℝ =>
    wilsonPlaqAction4 (x₁ + t • v₁) (x₂ + t • v₂) (x₃ + t • v₃) (x₄ + t • v₄))) 0

/-- Exact second directional derivative `d²/dt²|_{t=0} quadPlaqAction4 (x + t • v)`. -/
def quadPlaqHessian4 (x₁ x₂ x₃ x₄ v₁ v₂ v₃ v₄ : Vec3) : ℝ :=
  deriv (deriv (fun t : ℝ =>
    quadPlaqAction4 (x₁ + t • v₁) (x₂ + t • v₂) (x₃ + t • v₃) (x₄ + t • v₄))) 0

/-- Exact closed-form second directional derivative of the 4-link quaternion holonomy
    `P(t) = q₁(t) q₂(t) q₃(t) q₄(t)` at `t = 0`. -/
def plaqHolonomyDeriv2 (y₁ y₂ y₃ y₄ w₁ w₂ w₃ w₄ : Vec3) : Quaternion ℝ :=
  let q₁ := su2ExpVec y₁; let q₂ := su2ExpVec y₂; let q₃ := su2ExpVec y₃; let q₄ := su2ExpVec y₄
  let d₁ := su2ExpVecDeriv1 y₁ w₁; let d₂ := su2ExpVecDeriv1 y₂ w₂
  let d₃ := su2ExpVecDeriv1 y₃ w₃; let d₄ := su2ExpVecDeriv1 y₄ w₄
  let s₁ := su2ExpVecDeriv2 y₁ w₁; let s₂ := su2ExpVecDeriv2 y₂ w₂
  let s₃ := su2ExpVecDeriv2 y₃ w₃; let s₄ := su2ExpVecDeriv2 y₄ w₄
  (s₁ * q₂ * q₃ * q₄ + q₁ * s₂ * q₃ * q₄ + q₁ * q₂ * s₃ * q₄ + q₁ * q₂ * q₃ * s₄) +
  (d₁ * d₂ * q₃ * q₄ + d₁ * d₂ * q₃ * q₄ +
   d₁ * q₂ * d₃ * q₄ + d₁ * q₂ * d₃ * q₄ +
   d₁ * q₂ * q₃ * d₄ + d₁ * q₂ * q₃ * d₄ +
   q₁ * d₂ * d₃ * q₄ + q₁ * d₂ * d₃ * q₄ +
   q₁ * d₂ * q₃ * d₄ + q₁ * d₂ * q₃ * d₄ +
   q₁ * q₂ * d₃ * d₄ + q₁ * q₂ * d₃ * d₄)

private lemma plaqHolonomy_hasDeriv2 (y₁ y₂ y₃ y₄ w₁ w₂ w₃ w₄ : Vec3) :
    deriv (deriv (fun t : ℝ =>
      (su2ExpVec (y₁ + t • w₁) * su2ExpVec (y₂ + t • w₂) *
       su2ExpVec (y₃ + t • w₃) * su2ExpVec (y₄ + t • w₄)).re)) 0 =
      (plaqHolonomyDeriv2 y₁ y₂ y₃ y₄ w₁ w₂ w₃ w₄).re := by
  let q₁ : ℝ → Quaternion ℝ := fun t => su2ExpVec (y₁ + t • w₁)
  let q₂ : ℝ → Quaternion ℝ := fun t => su2ExpVec (y₂ + t • w₂)
  let q₃ : ℝ → Quaternion ℝ := fun t => su2ExpVec (y₃ + t • w₃)
  let q₄ : ℝ → Quaternion ℝ := fun t => su2ExpVec (y₄ + t • w₄)
  let d₁ : ℝ → Quaternion ℝ := fun t => su2ExpVecDeriv1 (y₁ + t • w₁) w₁
  let d₂ : ℝ → Quaternion ℝ := fun t => su2ExpVecDeriv1 (y₂ + t • w₂) w₂
  let d₃ : ℝ → Quaternion ℝ := fun t => su2ExpVecDeriv1 (y₃ + t • w₃) w₃
  let d₄ : ℝ → Quaternion ℝ := fun t => su2ExpVecDeriv1 (y₄ + t • w₄) w₄
  have h1 : ∀ t : ℝ, QHasDerivAt (fun s => q₁ s * q₂ s * q₃ s * q₄ s)
      (((d₁ t * q₂ t + q₁ t * d₂ t) * q₃ t + q₁ t * q₂ t * d₃ t) * q₄ t +
        q₁ t * q₂ t * q₃ t * d₄ t) t := by
    intro t
    have hq₁ := qHasDerivAt_su2ExpVec y₁ w₁ t
    have hq₂ := qHasDerivAt_su2ExpVec y₂ w₂ t
    have hq₃ := qHasDerivAt_su2ExpVec y₃ w₃ t
    have hq₄ := qHasDerivAt_su2ExpVec y₄ w₄ t
    exact ((hq₁.mul hq₂).mul hq₃).mul hq₄
  have hderiv1 : deriv (fun t : ℝ => (q₁ t * q₂ t * q₃ t * q₄ t).re) =
      fun t => ((((d₁ t * q₂ t + q₁ t * d₂ t) * q₃ t + q₁ t * q₂ t * d₃ t) * q₄ t +
        q₁ t * q₂ t * q₃ t * d₄ t)).re := by
    funext t
    exact (h1 t).1.deriv
  change deriv (deriv (fun t : ℝ => (q₁ t * q₂ t * q₃ t * q₄ t).re)) 0 = _
  rw [hderiv1]
  have hq₁0 := qHasDerivAt_su2ExpVec y₁ w₁ 0
  have hq₂0 := qHasDerivAt_su2ExpVec y₂ w₂ 0
  have hq₃0 := qHasDerivAt_su2ExpVec y₃ w₃ 0
  have hq₄0 := qHasDerivAt_su2ExpVec y₄ w₄ 0
  have hd₁0 := qHasDeriv2At_su2ExpVec y₁ w₁
  have hd₂0 := qHasDeriv2At_su2ExpVec y₂ w₂
  have hd₃0 := qHasDeriv2At_su2ExpVec y₃ w₃
  have hd₄0 := qHasDeriv2At_su2ExpVec y₄ w₄
  have h2 := (((((hd₁0.mul hq₂0).add (hq₁0.mul hd₂0)).mul hq₃0).add
    ((hq₁0.mul hq₂0).mul hd₃0)).mul hq₄0).add (((hq₁0.mul hq₂0).mul hq₃0).mul hd₄0)
  rw [h2.1.deriv]
  have heq :
      ((((su2ExpVecDeriv2 y₁ w₁ * q₂ 0 + d₁ 0 * d₂ 0 + (d₁ 0 * d₂ 0 + q₁ 0 * su2ExpVecDeriv2 y₂ w₂)) *
            q₃ 0 +
          (d₁ 0 * q₂ 0 + q₁ 0 * d₂ 0) * d₃ 0 +
          ((d₁ 0 * q₂ 0 + q₁ 0 * d₂ 0) * d₃ 0 + q₁ 0 * q₂ 0 * su2ExpVecDeriv2 y₃ w₃)) *
          q₄ 0 +
        ((d₁ 0 * q₂ 0 + q₁ 0 * d₂ 0) * q₃ 0 + q₁ 0 * q₂ 0 * d₃ 0) * d₄ 0) +
      (((d₁ 0 * q₂ 0 + q₁ 0 * d₂ 0) * q₃ 0 + q₁ 0 * q₂ 0 * d₃ 0) * d₄ 0 +
        q₁ 0 * q₂ 0 * q₃ 0 * su2ExpVecDeriv2 y₄ w₄)) =
      plaqHolonomyDeriv2 y₁ y₂ y₃ y₄ w₁ w₂ w₃ w₄ := by
    simp only [q₁, q₂, q₃, q₄, d₁, d₂, d₃, d₄, zero_smul, add_zero, plaqHolonomyDeriv2]
    noncomm_ring
  rw [heq]

/-- Exact formula for `wilsonPlaqHessian4` in terms of `plaqHolonomyDeriv2`. -/
theorem wilsonPlaqHessian4_eq (x₁ x₂ x₃ x₄ v₁ v₂ v₃ v₄ : Vec3) :
    wilsonPlaqHessian4 x₁ x₂ x₃ x₄ v₁ v₂ v₃ v₄ =
      -(plaqHolonomyDeriv2 x₁ x₂ (-x₃) (-x₄) v₁ v₂ (-v₃) (-v₄)).re := by
  unfold wilsonPlaqHessian4 wilsonPlaqAction4
  have hneg : ∀ (x v : Vec3) (t : ℝ), -(x + t • v) = (-x) + t • (-v) := by
    intro x v t; funext i; simp; ring
  have hfun : (fun t : ℝ => 1 - (su2ExpVec (x₁ + t • v₁) * su2ExpVec (x₂ + t • v₂) *
      su2ExpVec (-(x₃ + t • v₃)) * su2ExpVec (-(x₄ + t • v₄))).re) =
      fun t => 1 - (su2ExpVec (x₁ + t • v₁) * su2ExpVec (x₂ + t • v₂) *
        su2ExpVec ((-x₃) + t • (-v₃)) * su2ExpVec ((-x₄) + t • (-v₄))).re := by
    funext t; rw [hneg x₃ v₃ t, hneg x₄ v₄ t]
  rw [hfun]
  let g : ℝ → ℝ := fun t => (su2ExpVec (x₁ + t • v₁) * su2ExpVec (x₂ + t • v₂) *
    su2ExpVec ((-x₃) + t • (-v₃)) * su2ExpVec ((-x₄) + t • (-v₄))).re
  have hd1 : deriv (fun t : ℝ => 1 - g t) = fun t => -deriv g t := by
    funext t
    rw [deriv_const_sub]
  change deriv (deriv (fun t : ℝ => 1 - g t)) 0 = _
  rw [hd1]
  have hneg_deriv : deriv (fun t : ℝ => -deriv g t) 0 = -deriv (deriv g) 0 := deriv.neg
  rw [hneg_deriv]
  exact congrArg Neg.neg (plaqHolonomy_hasDeriv2 x₁ x₂ (-x₃) (-x₄) v₁ v₂ (-v₃) (-v₄))

/-- **Exact Quadratic Plaquette Hessian Identity (All `x, v : Vec3`):**
    `quadPlaqHessian4 x₁ x₂ x₃ x₄ v₁ v₂ v₃ v₄ = ‖v₁ + v₂ - v₃ - v₄‖²`. -/
theorem quadPlaqHessian4_eq (x₁ x₂ x₃ x₄ v₁ v₂ v₃ v₄ : Vec3) :
    quadPlaqHessian4 x₁ x₂ x₃ x₄ v₁ v₂ v₃ v₄ = vec3NormSq (v₁ + v₂ - v₃ - v₄) := by
  unfold quadPlaqHessian4 quadPlaqAction4
  let X : Vec3 := x₁ + x₂ - x₃ - x₄
  let V : Vec3 := v₁ + v₂ - v₃ - v₄
  have hfun : (fun t : ℝ => (1 / 2 : ℝ) *
      vec3NormSq ((x₁ + t • v₁) + (x₂ + t • v₂) - (x₃ + t • v₃) - (x₄ + t • v₄))) =
      fun t => (1 / 2 : ℝ) * vec3NormSq X + vec3Dot X V * t + (1 / 2 : ℝ) * vec3NormSq V * t ^ 2 := by
    funext t
    unfold vec3NormSq vec3Dot X V
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  have hd1 : deriv (fun t : ℝ => (1 / 2 : ℝ) * vec3NormSq X + vec3Dot X V * t +
      (1 / 2 : ℝ) * vec3NormSq V * t ^ 2) =
      fun t => vec3Dot X V + vec3NormSq V * t := by
    funext t
    have h1 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * vec3NormSq X + vec3Dot X V * s)
        (vec3Dot X V) t :=
      ((hasDerivAt_const t ((1 / 2 : ℝ) * vec3NormSq X)).add
        ((hasDerivAt_id t).const_mul (vec3Dot X V))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * vec3NormSq V * s ^ 2)
        (vec3NormSq V * t) t :=
      ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * vec3NormSq V)).congr_deriv (by norm_num; ring)
    exact (h1.add h2).deriv
  rw [hd1]
  have hd2 : HasDerivAt (fun t : ℝ => vec3Dot X V + vec3NormSq V * t) (vec3NormSq V) 0 :=
    ((hasDerivAt_const 0 (vec3Dot X V)).add
      ((hasDerivAt_id 0).const_mul (vec3NormSq V))).congr_deriv (by ring)
  exact hd2.deriv

/-- Exact value of `-(plaqHolonomyDeriv2 0 0 0 0 w₁ w₂ w₃ w₄).re`:
    equals `‖w₁ + w₂ + w₃ + w₄‖²`. -/
lemma neg_plaqHolonomyDeriv2_zero_re (w₁ w₂ w₃ w₄ : Vec3) :
    -(plaqHolonomyDeriv2 0 0 0 0 w₁ w₂ w₃ w₄).re = vec3NormSq (w₁ + w₂ + w₃ + w₄) := by
  unfold plaqHolonomyDeriv2
  simp only [su2ExpVec_zero, su2ExpVecDeriv1_zero, su2ExpVecDeriv2_zero, one_mul, mul_one]
  simp only [q_add_re, q_mul_re, imagQuat, vec3NormSq, Pi.add_apply]
  ring

/-- **Headline Section 2 Theorem 1 — Exact 4-Link `SU(2)` Wilson Plaquette Hessian at the Origin:**
    At `x₁ = x₂ = x₃ = x₄ = 0`, the exact second directional derivative of the 4-link
    `SU(2)` Wilson plaquette action equals `‖v₁ + v₂ - v₃ - v₄‖²`. -/
theorem wilsonPlaqHessian4_at_zero (v₁ v₂ v₃ v₄ : Vec3) :
    wilsonPlaqHessian4 0 0 0 0 v₁ v₂ v₃ v₄ = vec3NormSq (v₁ + v₂ - v₃ - v₄) := by
  rw [wilsonPlaqHessian4_eq]
  have hneg0 : -(0 : Vec3) = 0 := neg_zero
  rw [hneg0, neg_plaqHolonomyDeriv2_zero_re]
  unfold vec3NormSq
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

-- Helper telescoping bounds for individual diagonal and off-diagonal terms of `plaqHolonomyDeriv2`

private lemma diag_term_diff_bound_1 {y₁ y₂ y₃ y₄ : Vec3} {δ : ℝ}
    (hy₁ : vec3Norm y₁ ≤ δ) (hy₂ : vec3Norm y₂ ≤ δ)
    (hy₃ : vec3Norm y₃ ≤ δ) (hy₄ : vec3Norm y₄ ≤ δ) (hδ : δ ≤ 1 / 4) (w₁ : Vec3) :
    qNorm (su2ExpVecDeriv2 y₁ w₁ * su2ExpVec y₂ * su2ExpVec y₃ * su2ExpVec y₄ -
      ⟨-vec3NormSq w₁, 0, 0, 0⟩ * 1 * 1 * 1) ≤ (13 / 2 : ℝ) * δ * vec3NormSq w₁ := by
  have htele := qNorm_telescoping_four
    (su2ExpVecDeriv2 y₁ w₁) (su2ExpVec y₂) (su2ExpVec y₃) (su2ExpVec y₄)
    ⟨-vec3NormSq w₁, 0, 0, 0⟩ 1 1 1
  have hu₂ := su2ExpVec_unit y₂; have hu₃ := su2ExpVec_unit y₃; have hu₄ := su2ExpVec_unit y₄
  have h1 : qNorm (su2ExpVecDeriv2 y₁ w₁ - ⟨-vec3NormSq w₁, 0, 0, 0⟩) ≤ 2 * δ * vec3NormSq w₁ := by
    have heq : su2ExpVecDeriv2 y₁ w₁ - ⟨-vec3NormSq w₁, 0, 0, 0⟩ =
        su2ExpVecDeriv2 y₁ w₁ + ⟨vec3NormSq w₁, 0, 0, 0⟩ := by
      apply QuaternionAlgebra.ext <;> simp
    rw [heq]
    exact qNorm_su2ExpVecDeriv2_add_normSq_le hy₁ (by linarith) w₁
  have h0 : qNorm (⟨-vec3NormSq w₁, 0, 0, 0⟩ : Quaternion ℝ) = vec3NormSq w₁ := by
    rw [qNorm_scalar, abs_neg, abs_of_nonneg (vec3NormSq_nonneg w₁)]
  have hd₂ : qNorm (su2ExpVec y₂ - 1) ≤ δ := le_trans (qNorm_su2ExpVec_sub_one_le y₂) hy₂
  have hd₃ : qNorm (su2ExpVec y₃ - 1) ≤ δ := le_trans (qNorm_su2ExpVec_sub_one_le y₃) hy₃
  have hd₄ : qNorm (su2ExpVec y₄ - 1) ≤ δ := le_trans (qNorm_su2ExpVec_sub_one_le y₄) hy₄
  rw [hu₂, hu₃, hu₄, h0, qNorm_one] at htele
  have hn0 : 0 ≤ vec3NormSq w₁ := vec3NormSq_nonneg w₁
  have hδ0 : 0 ≤ δ := le_trans (vec3Norm_nonneg y₁) hy₁
  nlinarith

private lemma diag_term_diff_bound_2 {y₁ y₂ y₃ y₄ : Vec3} {δ : ℝ}
    (hy₁ : vec3Norm y₁ ≤ δ) (hy₂ : vec3Norm y₂ ≤ δ)
    (hy₃ : vec3Norm y₃ ≤ δ) (hy₄ : vec3Norm y₄ ≤ δ) (hδ : δ ≤ 1 / 4) (w₂ : Vec3) :
    qNorm (su2ExpVec y₁ * su2ExpVecDeriv2 y₂ w₂ * su2ExpVec y₃ * su2ExpVec y₄ -
      1 * ⟨-vec3NormSq w₂, 0, 0, 0⟩ * 1 * 1) ≤ (13 / 2 : ℝ) * δ * vec3NormSq w₂ := by
  have htele := qNorm_telescoping_four
    (su2ExpVec y₁) (su2ExpVecDeriv2 y₂ w₂) (su2ExpVec y₃) (su2ExpVec y₄)
    1 ⟨-vec3NormSq w₂, 0, 0, 0⟩ 1 1
  have hu₃ := su2ExpVec_unit y₃; have hu₄ := su2ExpVec_unit y₄
  have hs₂ := qNorm_su2ExpVecDeriv2_le hy₂ hδ w₂
  have h2 : qNorm (su2ExpVecDeriv2 y₂ w₂ - ⟨-vec3NormSq w₂, 0, 0, 0⟩) ≤ 2 * δ * vec3NormSq w₂ := by
    have heq : su2ExpVecDeriv2 y₂ w₂ - ⟨-vec3NormSq w₂, 0, 0, 0⟩ =
        su2ExpVecDeriv2 y₂ w₂ + ⟨vec3NormSq w₂, 0, 0, 0⟩ := by
      apply QuaternionAlgebra.ext <;> simp
    rw [heq]
    exact qNorm_su2ExpVecDeriv2_add_normSq_le hy₂ (by linarith) w₂
  have h0 : qNorm (⟨-vec3NormSq w₂, 0, 0, 0⟩ : Quaternion ℝ) = vec3NormSq w₂ := by
    rw [qNorm_scalar, abs_neg, abs_of_nonneg (vec3NormSq_nonneg w₂)]
  have hd₁ : qNorm (su2ExpVec y₁ - 1) ≤ δ := le_trans (qNorm_su2ExpVec_sub_one_le y₁) hy₁
  have hd₃ : qNorm (su2ExpVec y₃ - 1) ≤ δ := le_trans (qNorm_su2ExpVec_sub_one_le y₃) hy₃
  have hd₄ : qNorm (su2ExpVec y₄ - 1) ≤ δ := le_trans (qNorm_su2ExpVec_sub_one_le y₄) hy₄
  rw [hu₃, hu₄, h0, qNorm_one] at htele
  have hn0 : 0 ≤ vec3NormSq w₂ := vec3NormSq_nonneg w₂
  have hδ0 : 0 ≤ δ := le_trans (vec3Norm_nonneg y₁) hy₁
  nlinarith [qNorm_nonneg (su2ExpVec y₁ - 1), qNorm_nonneg (su2ExpVecDeriv2 y₂ w₂)]

private lemma diag_term_diff_bound_3 {y₁ y₂ y₃ y₄ : Vec3} {δ : ℝ}
    (hy₁ : vec3Norm y₁ ≤ δ) (hy₂ : vec3Norm y₂ ≤ δ)
    (hy₃ : vec3Norm y₃ ≤ δ) (hy₄ : vec3Norm y₄ ≤ δ) (hδ : δ ≤ 1 / 4) (w₃ : Vec3) :
    qNorm (su2ExpVec y₁ * su2ExpVec y₂ * su2ExpVecDeriv2 y₃ w₃ * su2ExpVec y₄ -
      1 * 1 * ⟨-vec3NormSq w₃, 0, 0, 0⟩ * 1) ≤ (13 / 2 : ℝ) * δ * vec3NormSq w₃ := by
  have htele := qNorm_telescoping_four
    (su2ExpVec y₁) (su2ExpVec y₂) (su2ExpVecDeriv2 y₃ w₃) (su2ExpVec y₄)
    1 1 ⟨-vec3NormSq w₃, 0, 0, 0⟩ 1
  have hu₂ := su2ExpVec_unit y₂; have hu₄ := su2ExpVec_unit y₄
  have hs₃ := qNorm_su2ExpVecDeriv2_le hy₃ hδ w₃
  have h3 : qNorm (su2ExpVecDeriv2 y₃ w₃ - ⟨-vec3NormSq w₃, 0, 0, 0⟩) ≤ 2 * δ * vec3NormSq w₃ := by
    have heq : su2ExpVecDeriv2 y₃ w₃ - ⟨-vec3NormSq w₃, 0, 0, 0⟩ =
        su2ExpVecDeriv2 y₃ w₃ + ⟨vec3NormSq w₃, 0, 0, 0⟩ := by
      apply QuaternionAlgebra.ext <;> simp
    rw [heq]
    exact qNorm_su2ExpVecDeriv2_add_normSq_le hy₃ (by linarith) w₃
  have h0 : qNorm (⟨-vec3NormSq w₃, 0, 0, 0⟩ : Quaternion ℝ) = vec3NormSq w₃ := by
    rw [qNorm_scalar, abs_neg, abs_of_nonneg (vec3NormSq_nonneg w₃)]
  have hd₁ : qNorm (su2ExpVec y₁ - 1) ≤ δ := le_trans (qNorm_su2ExpVec_sub_one_le y₁) hy₁
  have hd₂ : qNorm (su2ExpVec y₂ - 1) ≤ δ := le_trans (qNorm_su2ExpVec_sub_one_le y₂) hy₂
  have hd₄ : qNorm (su2ExpVec y₄ - 1) ≤ δ := le_trans (qNorm_su2ExpVec_sub_one_le y₄) hy₄
  rw [hu₂, hu₄, h0, qNorm_one] at htele
  have hn0 : 0 ≤ vec3NormSq w₃ := vec3NormSq_nonneg w₃
  have hδ0 : 0 ≤ δ := le_trans (vec3Norm_nonneg y₁) hy₁
  have hm1 : qNorm (su2ExpVec y₁ - 1) * qNorm (su2ExpVecDeriv2 y₃ w₃) ≤
      δ * ((3 / 2 : ℝ) * vec3NormSq w₃) := mul_le_mul hd₁ hs₃ (qNorm_nonneg _) hδ0
  have hm2 : qNorm (su2ExpVec y₂ - 1) * qNorm (su2ExpVecDeriv2 y₃ w₃) ≤
      δ * ((3 / 2 : ℝ) * vec3NormSq w₃) := mul_le_mul hd₂ hs₃ (qNorm_nonneg _) hδ0
  refine htele.trans ?_
  simp only [one_mul, mul_one]
  nlinarith

private lemma diag_term_diff_bound_4 {y₁ y₂ y₃ y₄ : Vec3} {δ : ℝ}
    (hy₁ : vec3Norm y₁ ≤ δ) (hy₂ : vec3Norm y₂ ≤ δ)
    (hy₃ : vec3Norm y₃ ≤ δ) (hy₄ : vec3Norm y₄ ≤ δ) (hδ : δ ≤ 1 / 4) (w₄ : Vec3) :
    qNorm (su2ExpVec y₁ * su2ExpVec y₂ * su2ExpVec y₃ * su2ExpVecDeriv2 y₄ w₄ -
      1 * 1 * 1 * ⟨-vec3NormSq w₄, 0, 0, 0⟩) ≤ (13 / 2 : ℝ) * δ * vec3NormSq w₄ := by
  have htele := qNorm_telescoping_four
    (su2ExpVec y₁) (su2ExpVec y₂) (su2ExpVec y₃) (su2ExpVecDeriv2 y₄ w₄)
    1 1 1 ⟨-vec3NormSq w₄, 0, 0, 0⟩
  have hu₂ := su2ExpVec_unit y₂; have hu₃ := su2ExpVec_unit y₃
  have hs₄ := qNorm_su2ExpVecDeriv2_le hy₄ hδ w₄
  have h4 : qNorm (su2ExpVecDeriv2 y₄ w₄ - ⟨-vec3NormSq w₄, 0, 0, 0⟩) ≤ 2 * δ * vec3NormSq w₄ := by
    have heq : su2ExpVecDeriv2 y₄ w₄ - ⟨-vec3NormSq w₄, 0, 0, 0⟩ =
        su2ExpVecDeriv2 y₄ w₄ + ⟨vec3NormSq w₄, 0, 0, 0⟩ := by
      apply QuaternionAlgebra.ext <;> simp
    rw [heq]
    exact qNorm_su2ExpVecDeriv2_add_normSq_le hy₄ (by linarith) w₄
  have hd₁ : qNorm (su2ExpVec y₁ - 1) ≤ δ := le_trans (qNorm_su2ExpVec_sub_one_le y₁) hy₁
  have hd₂ : qNorm (su2ExpVec y₂ - 1) ≤ δ := le_trans (qNorm_su2ExpVec_sub_one_le y₂) hy₂
  have hd₃ : qNorm (su2ExpVec y₃ - 1) ≤ δ := le_trans (qNorm_su2ExpVec_sub_one_le y₃) hy₃
  rw [hu₂, hu₃, qNorm_one] at htele
  have hn0 : 0 ≤ vec3NormSq w₄ := vec3NormSq_nonneg w₄
  have hδ0 : 0 ≤ δ := le_trans (vec3Norm_nonneg y₁) hy₁
  have hm1 : qNorm (su2ExpVec y₁ - 1) * qNorm (su2ExpVecDeriv2 y₄ w₄) ≤
      δ * ((3 / 2 : ℝ) * vec3NormSq w₄) := mul_le_mul hd₁ hs₄ (qNorm_nonneg _) hδ0
  have hm2 : qNorm (su2ExpVec y₂ - 1) * qNorm (su2ExpVecDeriv2 y₄ w₄) ≤
      δ * ((3 / 2 : ℝ) * vec3NormSq w₄) := mul_le_mul hd₂ hs₄ (qNorm_nonneg _) hδ0
  have hm3 : qNorm (su2ExpVec y₃ - 1) * qNorm (su2ExpVecDeriv2 y₄ w₄) ≤
      δ * ((3 / 2 : ℝ) * vec3NormSq w₄) := mul_le_mul hd₃ hs₄ (qNorm_nonneg _) hδ0
  refine htele.trans ?_
  simp only [one_mul, mul_one]
  nlinarith

private lemma offDiag_bound_12 {y₁ y₂ y₃ y₄ : Vec3} {δ : ℝ}
    (hy₁ : vec3Norm y₁ ≤ δ) (hy₂ : vec3Norm y₂ ≤ δ)
    (hy₃ : vec3Norm y₃ ≤ δ) (hy₄ : vec3Norm y₄ ≤ δ) (hδ : δ ≤ 1 / 4) (w₁ w₂ : Vec3) :
    qNorm (su2ExpVecDeriv1 y₁ w₁ * su2ExpVecDeriv1 y₂ w₂ * su2ExpVec y₃ * su2ExpVec y₄ -
      imagQuat w₁ * imagQuat w₂ * 1 * 1) ≤ 14 * δ * vec3Norm w₁ * vec3Norm w₂ := by
  have htele := qNorm_telescoping_four
    (su2ExpVecDeriv1 y₁ w₁) (su2ExpVecDeriv1 y₂ w₂) (su2ExpVec y₃) (su2ExpVec y₄)
    (imagQuat w₁) (imagQuat w₂) 1 1
  have hd₁ := qNorm_su2ExpVecDeriv1_sub_imag_le hy₁ (by linarith) w₁
  have hd₂ := qNorm_su2ExpVecDeriv1_sub_imag_le hy₂ (by linarith) w₂
  have hb₂ := qNorm_su2ExpVecDeriv1_le hy₂ hδ w₂
  have hq₃ := le_trans (qNorm_su2ExpVec_sub_one_le y₃) hy₃
  have hq₄ := le_trans (qNorm_su2ExpVec_sub_one_le y₄) hy₄
  rw [su2ExpVec_unit y₃, su2ExpVec_unit y₄, qNorm_imagQuat, qNorm_imagQuat, qNorm_one] at htele
  have hδ0 : 0 ≤ δ := le_trans (vec3Norm_nonneg y₁) hy₁
  have hw₁ : 0 ≤ vec3Norm w₁ := vec3Norm_nonneg w₁
  have hw₂ : 0 ≤ vec3Norm w₂ := vec3Norm_nonneg w₂
  have ht1 : qNorm (su2ExpVecDeriv1 y₁ w₁ - imagQuat w₁) * qNorm (su2ExpVecDeriv1 y₂ w₂) ≤
      ((3 / 2 : ℝ) * δ * vec3Norm w₁) * (2 * vec3Norm w₂) :=
    mul_le_mul hd₁ hb₂ (qNorm_nonneg _) (by positivity)
  nlinarith [mul_nonneg hw₁ hw₂]

private lemma offDiag_bound_13 {y₁ y₂ y₃ y₄ : Vec3} {δ : ℝ}
    (hy₁ : vec3Norm y₁ ≤ δ) (hy₂ : vec3Norm y₂ ≤ δ)
    (hy₃ : vec3Norm y₃ ≤ δ) (hy₄ : vec3Norm y₄ ≤ δ) (hδ : δ ≤ 1 / 4) (w₁ w₃ : Vec3) :
    qNorm (su2ExpVecDeriv1 y₁ w₁ * su2ExpVec y₂ * su2ExpVecDeriv1 y₃ w₃ * su2ExpVec y₄ -
      imagQuat w₁ * 1 * imagQuat w₃ * 1) ≤ 14 * δ * vec3Norm w₁ * vec3Norm w₃ := by
  have htele := qNorm_telescoping_four
    (su2ExpVecDeriv1 y₁ w₁) (su2ExpVec y₂) (su2ExpVecDeriv1 y₃ w₃) (su2ExpVec y₄)
    (imagQuat w₁) 1 (imagQuat w₃) 1
  have hd₁ := qNorm_su2ExpVecDeriv1_sub_imag_le hy₁ (by linarith) w₁
  have hd₃ := qNorm_su2ExpVecDeriv1_sub_imag_le hy₃ (by linarith) w₃
  have hb₃ := qNorm_su2ExpVecDeriv1_le hy₃ hδ w₃
  have hq₂ := le_trans (qNorm_su2ExpVec_sub_one_le y₂) hy₂
  have hq₄ := le_trans (qNorm_su2ExpVec_sub_one_le y₄) hy₄
  rw [su2ExpVec_unit y₂, su2ExpVec_unit y₄, qNorm_imagQuat, qNorm_imagQuat, qNorm_one] at htele
  have hδ0 : 0 ≤ δ := le_trans (vec3Norm_nonneg y₁) hy₁
  have hw₁ : 0 ≤ vec3Norm w₁ := vec3Norm_nonneg w₁
  have hw₃ : 0 ≤ vec3Norm w₃ := vec3Norm_nonneg w₃
  have ht1 : qNorm (su2ExpVecDeriv1 y₁ w₁ - imagQuat w₁) * qNorm (su2ExpVecDeriv1 y₃ w₃) ≤
      ((3 / 2 : ℝ) * δ * vec3Norm w₁) * (2 * vec3Norm w₃) :=
    mul_le_mul hd₁ hb₃ (qNorm_nonneg _) (by positivity)
  have ht2 : qNorm (su2ExpVec y₂ - 1) * qNorm (su2ExpVecDeriv1 y₃ w₃) ≤
      δ * (2 * vec3Norm w₃) :=
    mul_le_mul hq₂ hb₃ (qNorm_nonneg _) hδ0
  nlinarith [mul_nonneg hw₁ hw₃]

private lemma offDiag_bound_14 {y₁ y₂ y₃ y₄ : Vec3} {δ : ℝ}
    (hy₁ : vec3Norm y₁ ≤ δ) (hy₂ : vec3Norm y₂ ≤ δ)
    (hy₃ : vec3Norm y₃ ≤ δ) (hy₄ : vec3Norm y₄ ≤ δ) (hδ : δ ≤ 1 / 4) (w₁ w₄ : Vec3) :
    qNorm (su2ExpVecDeriv1 y₁ w₁ * su2ExpVec y₂ * su2ExpVec y₃ * su2ExpVecDeriv1 y₄ w₄ -
      imagQuat w₁ * 1 * 1 * imagQuat w₄) ≤ 14 * δ * vec3Norm w₁ * vec3Norm w₄ := by
  have htele := qNorm_telescoping_four
    (su2ExpVecDeriv1 y₁ w₁) (su2ExpVec y₂) (su2ExpVec y₃) (su2ExpVecDeriv1 y₄ w₄)
    (imagQuat w₁) 1 1 (imagQuat w₄)
  have hd₁ := qNorm_su2ExpVecDeriv1_sub_imag_le hy₁ (by linarith) w₁
  have hd₄ := qNorm_su2ExpVecDeriv1_sub_imag_le hy₄ (by linarith) w₄
  have hb₄ := qNorm_su2ExpVecDeriv1_le hy₄ hδ w₄
  have hq₂ := le_trans (qNorm_su2ExpVec_sub_one_le y₂) hy₂
  have hq₃ := le_trans (qNorm_su2ExpVec_sub_one_le y₃) hy₃
  rw [su2ExpVec_unit y₂, su2ExpVec_unit y₃, qNorm_imagQuat, qNorm_one] at htele
  have hδ0 : 0 ≤ δ := le_trans (vec3Norm_nonneg y₁) hy₁
  have hw₁ : 0 ≤ vec3Norm w₁ := vec3Norm_nonneg w₁
  have hw₄ : 0 ≤ vec3Norm w₄ := vec3Norm_nonneg w₄
  have ht1 : qNorm (su2ExpVecDeriv1 y₁ w₁ - imagQuat w₁) * qNorm (su2ExpVecDeriv1 y₄ w₄) ≤
      ((3 / 2 : ℝ) * δ * vec3Norm w₁) * (2 * vec3Norm w₄) :=
    mul_le_mul hd₁ hb₄ (qNorm_nonneg _) (by positivity)
  have ht2 : qNorm (su2ExpVec y₂ - 1) * qNorm (su2ExpVecDeriv1 y₄ w₄) ≤
      δ * (2 * vec3Norm w₄) :=
    mul_le_mul hq₂ hb₄ (qNorm_nonneg _) hδ0
  have ht3 : qNorm (su2ExpVec y₃ - 1) * qNorm (su2ExpVecDeriv1 y₄ w₄) ≤
      δ * (2 * vec3Norm w₄) :=
    mul_le_mul hq₃ hb₄ (qNorm_nonneg _) hδ0
  nlinarith [mul_nonneg hw₁ hw₄]

private lemma offDiag_bound_23 {y₁ y₂ y₃ y₄ : Vec3} {δ : ℝ}
    (hy₁ : vec3Norm y₁ ≤ δ) (hy₂ : vec3Norm y₂ ≤ δ)
    (hy₃ : vec3Norm y₃ ≤ δ) (hy₄ : vec3Norm y₄ ≤ δ) (hδ : δ ≤ 1 / 4) (w₂ w₃ : Vec3) :
    qNorm (su2ExpVec y₁ * su2ExpVecDeriv1 y₂ w₂ * su2ExpVecDeriv1 y₃ w₃ * su2ExpVec y₄ -
      1 * imagQuat w₂ * imagQuat w₃ * 1) ≤ 14 * δ * vec3Norm w₂ * vec3Norm w₃ := by
  have htele := qNorm_telescoping_four
    (su2ExpVec y₁) (su2ExpVecDeriv1 y₂ w₂) (su2ExpVecDeriv1 y₃ w₃) (su2ExpVec y₄)
    1 (imagQuat w₂) (imagQuat w₃) 1
  have hd₂ := qNorm_su2ExpVecDeriv1_sub_imag_le hy₂ (by linarith) w₂
  have hd₃ := qNorm_su2ExpVecDeriv1_sub_imag_le hy₃ (by linarith) w₃
  have hb₂ := qNorm_su2ExpVecDeriv1_le hy₂ hδ w₂
  have hb₃ := qNorm_su2ExpVecDeriv1_le hy₃ hδ w₃
  have hq₁ := le_trans (qNorm_su2ExpVec_sub_one_le y₁) hy₁
  have hq₄ := le_trans (qNorm_su2ExpVec_sub_one_le y₄) hy₄
  rw [su2ExpVec_unit y₄, qNorm_imagQuat, qNorm_imagQuat, qNorm_one] at htele
  have hδ0 : 0 ≤ δ := le_trans (vec3Norm_nonneg y₁) hy₁
  have hw₂ : 0 ≤ vec3Norm w₂ := vec3Norm_nonneg w₂
  have hw₃ : 0 ≤ vec3Norm w₃ := vec3Norm_nonneg w₃
  have ht1 : qNorm (su2ExpVec y₁ - 1) * qNorm (su2ExpVecDeriv1 y₂ w₂) *
      qNorm (su2ExpVecDeriv1 y₃ w₃) ≤ δ * (2 * vec3Norm w₂) * (2 * vec3Norm w₃) :=
    mul_le_mul (mul_le_mul hq₁ hb₂ (qNorm_nonneg _) hδ0) hb₃ (qNorm_nonneg _) (by positivity)
  have ht2 : qNorm (su2ExpVecDeriv1 y₂ w₂ - imagQuat w₂) * qNorm (su2ExpVecDeriv1 y₃ w₃) ≤
      ((3 / 2 : ℝ) * δ * vec3Norm w₂) * (2 * vec3Norm w₃) :=
    mul_le_mul hd₂ hb₃ (qNorm_nonneg _) (by positivity)
  nlinarith [mul_nonneg hw₂ hw₃]

private lemma offDiag_bound_24 {y₁ y₂ y₃ y₄ : Vec3} {δ : ℝ}
    (hy₁ : vec3Norm y₁ ≤ δ) (hy₂ : vec3Norm y₂ ≤ δ)
    (hy₃ : vec3Norm y₃ ≤ δ) (hy₄ : vec3Norm y₄ ≤ δ) (hδ : δ ≤ 1 / 4) (w₂ w₄ : Vec3) :
    qNorm (su2ExpVec y₁ * su2ExpVecDeriv1 y₂ w₂ * su2ExpVec y₃ * su2ExpVecDeriv1 y₄ w₄ -
      1 * imagQuat w₂ * 1 * imagQuat w₄) ≤ 14 * δ * vec3Norm w₂ * vec3Norm w₄ := by
  have htele := qNorm_telescoping_four
    (su2ExpVec y₁) (su2ExpVecDeriv1 y₂ w₂) (su2ExpVec y₃) (su2ExpVecDeriv1 y₄ w₄)
    1 (imagQuat w₂) 1 (imagQuat w₄)
  have hd₂ := qNorm_su2ExpVecDeriv1_sub_imag_le hy₂ (by linarith) w₂
  have hd₄ := qNorm_su2ExpVecDeriv1_sub_imag_le hy₄ (by linarith) w₄
  have hb₂ := qNorm_su2ExpVecDeriv1_le hy₂ hδ w₂
  have hb₄ := qNorm_su2ExpVecDeriv1_le hy₄ hδ w₄
  have hq₁ := le_trans (qNorm_su2ExpVec_sub_one_le y₁) hy₁
  have hq₃ := le_trans (qNorm_su2ExpVec_sub_one_le y₃) hy₃
  rw [su2ExpVec_unit y₃, qNorm_imagQuat, qNorm_one] at htele
  have hδ0 : 0 ≤ δ := le_trans (vec3Norm_nonneg y₁) hy₁
  have hw₂ : 0 ≤ vec3Norm w₂ := vec3Norm_nonneg w₂
  have hw₄ : 0 ≤ vec3Norm w₄ := vec3Norm_nonneg w₄
  have ht1 : qNorm (su2ExpVec y₁ - 1) * qNorm (su2ExpVecDeriv1 y₂ w₂) *
      qNorm (su2ExpVecDeriv1 y₄ w₄) ≤ δ * (2 * vec3Norm w₂) * (2 * vec3Norm w₄) :=
    mul_le_mul (mul_le_mul hq₁ hb₂ (qNorm_nonneg _) hδ0) hb₄ (qNorm_nonneg _) (by positivity)
  have ht2 : qNorm (su2ExpVecDeriv1 y₂ w₂ - imagQuat w₂) * qNorm (su2ExpVecDeriv1 y₄ w₄) ≤
      ((3 / 2 : ℝ) * δ * vec3Norm w₂) * (2 * vec3Norm w₄) :=
    mul_le_mul hd₂ hb₄ (qNorm_nonneg _) (by positivity)
  have ht3 : qNorm (su2ExpVec y₃ - 1) * qNorm (su2ExpVecDeriv1 y₄ w₄) ≤
      δ * (2 * vec3Norm w₄) :=
    mul_le_mul hq₃ hb₄ (qNorm_nonneg _) hδ0
  nlinarith [mul_nonneg hw₂ hw₄]

private lemma offDiag_bound_34 {y₁ y₂ y₃ y₄ : Vec3} {δ : ℝ}
    (hy₁ : vec3Norm y₁ ≤ δ) (hy₂ : vec3Norm y₂ ≤ δ)
    (hy₃ : vec3Norm y₃ ≤ δ) (hy₄ : vec3Norm y₄ ≤ δ) (hδ : δ ≤ 1 / 4) (w₃ w₄ : Vec3) :
    qNorm (su2ExpVec y₁ * su2ExpVec y₂ * su2ExpVecDeriv1 y₃ w₃ * su2ExpVecDeriv1 y₄ w₄ -
      1 * 1 * imagQuat w₃ * imagQuat w₄) ≤ 14 * δ * vec3Norm w₃ * vec3Norm w₄ := by
  have htele := qNorm_telescoping_four
    (su2ExpVec y₁) (su2ExpVec y₂) (su2ExpVecDeriv1 y₃ w₃) (su2ExpVecDeriv1 y₄ w₄)
    1 1 (imagQuat w₃) (imagQuat w₄)
  have hd₃ := qNorm_su2ExpVecDeriv1_sub_imag_le hy₃ (by linarith) w₃
  have hd₄ := qNorm_su2ExpVecDeriv1_sub_imag_le hy₄ (by linarith) w₄
  have hb₃ := qNorm_su2ExpVecDeriv1_le hy₃ hδ w₃
  have hb₄ := qNorm_su2ExpVecDeriv1_le hy₄ hδ w₄
  have hq₁ := le_trans (qNorm_su2ExpVec_sub_one_le y₁) hy₁
  have hq₂ := le_trans (qNorm_su2ExpVec_sub_one_le y₂) hy₂
  rw [su2ExpVec_unit y₂, qNorm_imagQuat, qNorm_one] at htele
  have hδ0 : 0 ≤ δ := le_trans (vec3Norm_nonneg y₁) hy₁
  have hw₃ : 0 ≤ vec3Norm w₃ := vec3Norm_nonneg w₃
  have hw₄ : 0 ≤ vec3Norm w₄ := vec3Norm_nonneg w₄
  have ht1 : qNorm (su2ExpVec y₁ - 1) * qNorm (su2ExpVecDeriv1 y₃ w₃) *
      qNorm (su2ExpVecDeriv1 y₄ w₄) ≤ δ * (2 * vec3Norm w₃) * (2 * vec3Norm w₄) :=
    mul_le_mul (mul_le_mul hq₁ hb₃ (qNorm_nonneg _) hδ0) hb₄ (qNorm_nonneg _) (by positivity)
  have ht2 : qNorm (su2ExpVec y₂ - 1) * qNorm (su2ExpVecDeriv1 y₃ w₃) *
      qNorm (su2ExpVecDeriv1 y₄ w₄) ≤ δ * (2 * vec3Norm w₃) * (2 * vec3Norm w₄) :=
    mul_le_mul (mul_le_mul hq₂ hb₃ (qNorm_nonneg _) hδ0) hb₄ (qNorm_nonneg _) (by positivity)
  have ht3 : qNorm (su2ExpVecDeriv1 y₃ w₃ - imagQuat w₃) * qNorm (su2ExpVecDeriv1 y₄ w₄) ≤
      ((3 / 2 : ℝ) * δ * vec3Norm w₃) * (2 * vec3Norm w₄) :=
    mul_le_mul hd₃ hb₄ (qNorm_nonneg _) (by positivity)
  nlinarith [mul_nonneg hw₃ hw₄]

/-- **Headline Section 2 Theorem 2 — Decomposed Diagonal + Off-Diagonal 4-Link `SU(2)`
    Plaquette BCH Hessian Remainder Bound on `‖xᵢ‖ ≤ δ ≤ 1/4`:** -/
theorem wilsonPlaqHessian4_sub_quad_decomposed_bound
    {x₁ x₂ x₃ x₄ : Vec3} {δ : ℝ}
    (hx₁ : vec3Norm x₁ ≤ δ) (hx₂ : vec3Norm x₂ ≤ δ)
    (hx₃ : vec3Norm x₃ ≤ δ) (hx₄ : vec3Norm x₄ ≤ δ)
    (hδ : δ ≤ 1 / 4) (v₁ v₂ v₃ v₄ : Vec3) :
    |wilsonPlaqHessian4 x₁ x₂ x₃ x₄ v₁ v₂ v₃ v₄ -
      quadPlaqHessian4 x₁ x₂ x₃ x₄ v₁ v₂ v₃ v₄| ≤
      (13 / 2 : ℝ) * δ * (vec3NormSq v₁ + vec3NormSq v₂ + vec3NormSq v₃ + vec3NormSq v₄) +
      28 * δ * (vec3Norm v₁ * vec3Norm v₂ + vec3Norm v₁ * vec3Norm v₃ +
        vec3Norm v₁ * vec3Norm v₄ + vec3Norm v₂ * vec3Norm v₃ +
        vec3Norm v₂ * vec3Norm v₄ + vec3Norm v₃ * vec3Norm v₄) := by
  rw [wilsonPlaqHessian4_eq, quadPlaqHessian4_eq]
  have hquad_rew : vec3NormSq (v₁ + v₂ - v₃ - v₄) =
      -(plaqHolonomyDeriv2 0 0 0 0 v₁ v₂ (-v₃) (-v₄)).re := by
    rw [neg_plaqHolonomyDeriv2_zero_re]
    unfold vec3NormSq; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  rw [hquad_rew]
  have hre : |-(plaqHolonomyDeriv2 x₁ x₂ (-x₃) (-x₄) v₁ v₂ (-v₃) (-v₄)).re -
      -(plaqHolonomyDeriv2 0 0 0 0 v₁ v₂ (-v₃) (-v₄)).re| =
      |(plaqHolonomyDeriv2 x₁ x₂ (-x₃) (-x₄) v₁ v₂ (-v₃) (-v₄) -
        plaqHolonomyDeriv2 0 0 0 0 v₁ v₂ (-v₃) (-v₄)).re| := by
    rw [q_sub_re, ← abs_neg]
    congr 1; ring
  rw [hre]
  refine (abs_re_le_qNorm _).trans ?_
  set y₁ := x₁; set y₂ := x₂; set y₃ := -x₃; set y₄ := -x₄
  set w₁ := v₁; set w₂ := v₂; set w₃ := -v₃; set w₄ := -v₄
  have hy₁ : vec3Norm y₁ ≤ δ := hx₁
  have hy₂ : vec3Norm y₂ ≤ δ := hx₂
  have hy₃ : vec3Norm y₃ ≤ δ := by rw [vec3Norm_neg]; exact hx₃
  have hy₄ : vec3Norm y₄ ≤ δ := by rw [vec3Norm_neg]; exact hx₄
  -- Rewrite the difference as sum of 4 diagonal + 6 doubled off-diagonal terms
  let D₁ := su2ExpVecDeriv2 y₁ w₁ * su2ExpVec y₂ * su2ExpVec y₃ * su2ExpVec y₄ -
    ⟨-vec3NormSq w₁, 0, 0, 0⟩ * 1 * 1 * 1
  let D₂ := su2ExpVec y₁ * su2ExpVecDeriv2 y₂ w₂ * su2ExpVec y₃ * su2ExpVec y₄ -
    1 * ⟨-vec3NormSq w₂, 0, 0, 0⟩ * 1 * 1
  let D₃ := su2ExpVec y₁ * su2ExpVec y₂ * su2ExpVecDeriv2 y₃ w₃ * su2ExpVec y₄ -
    1 * 1 * ⟨-vec3NormSq w₃, 0, 0, 0⟩ * 1
  let D₄ := su2ExpVec y₁ * su2ExpVec y₂ * su2ExpVec y₃ * su2ExpVecDeriv2 y₄ w₄ -
    1 * 1 * 1 * ⟨-vec3NormSq w₄, 0, 0, 0⟩
  let O₁₂ := su2ExpVecDeriv1 y₁ w₁ * su2ExpVecDeriv1 y₂ w₂ * su2ExpVec y₃ * su2ExpVec y₄ -
    imagQuat w₁ * imagQuat w₂ * 1 * 1
  let O₁₃ := su2ExpVecDeriv1 y₁ w₁ * su2ExpVec y₂ * su2ExpVecDeriv1 y₃ w₃ * su2ExpVec y₄ -
    imagQuat w₁ * 1 * imagQuat w₃ * 1
  let O₁₄ := su2ExpVecDeriv1 y₁ w₁ * su2ExpVec y₂ * su2ExpVec y₃ * su2ExpVecDeriv1 y₄ w₄ -
    imagQuat w₁ * 1 * 1 * imagQuat w₄
  let O₂₃ := su2ExpVec y₁ * su2ExpVecDeriv1 y₂ w₂ * su2ExpVecDeriv1 y₃ w₃ * su2ExpVec y₄ -
    1 * imagQuat w₂ * imagQuat w₃ * 1
  let O₂₄ := su2ExpVec y₁ * su2ExpVecDeriv1 y₂ w₂ * su2ExpVec y₃ * su2ExpVecDeriv1 y₄ w₄ -
    1 * imagQuat w₂ * 1 * imagQuat w₄
  let O₃₄ := su2ExpVec y₁ * su2ExpVec y₂ * su2ExpVecDeriv1 y₃ w₃ * su2ExpVecDeriv1 y₄ w₄ -
    1 * 1 * imagQuat w₃ * imagQuat w₄
  have hsplit : plaqHolonomyDeriv2 y₁ y₂ y₃ y₄ w₁ w₂ w₃ w₄ -
      plaqHolonomyDeriv2 0 0 0 0 w₁ w₂ w₃ w₄ =
      ((D₁ + D₂) + (D₃ + D₄)) +
      (((O₁₂ + O₁₂) + (O₁₃ + O₁₃) + (O₁₄ + O₁₄)) +
       ((O₂₃ + O₂₃) + (O₂₄ + O₂₄) + (O₃₄ + O₃₄))) := by
    simp only [plaqHolonomyDeriv2, su2ExpVec_zero, su2ExpVecDeriv1_zero, su2ExpVecDeriv2_zero,
      D₁, D₂, D₃, D₄, O₁₂, O₁₃, O₁₄, O₂₃, O₂₄, O₃₄]
    noncomm_ring
  rw [hsplit]
  have hD₁ : qNorm D₁ ≤ (13 / 2 : ℝ) * δ * vec3NormSq v₁ :=
    diag_term_diff_bound_1 hy₁ hy₂ hy₃ hy₄ hδ w₁
  have hD₂ : qNorm D₂ ≤ (13 / 2 : ℝ) * δ * vec3NormSq v₂ :=
    diag_term_diff_bound_2 hy₁ hy₂ hy₃ hy₄ hδ w₂
  have hD₃ : qNorm D₃ ≤ (13 / 2 : ℝ) * δ * vec3NormSq v₃ := by
    have h : qNorm D₃ ≤ (13 / 2 : ℝ) * δ * vec3NormSq w₃ :=
      diag_term_diff_bound_3 hy₁ hy₂ hy₃ hy₄ hδ w₃
    rwa [vec3NormSq_neg] at h
  have hD₄ : qNorm D₄ ≤ (13 / 2 : ℝ) * δ * vec3NormSq v₄ := by
    have h : qNorm D₄ ≤ (13 / 2 : ℝ) * δ * vec3NormSq w₄ :=
      diag_term_diff_bound_4 hy₁ hy₂ hy₃ hy₄ hδ w₄
    rwa [vec3NormSq_neg] at h
  have hO₁₂ : qNorm O₁₂ ≤ 14 * δ * vec3Norm v₁ * vec3Norm v₂ :=
    offDiag_bound_12 hy₁ hy₂ hy₃ hy₄ hδ w₁ w₂
  have hO₁₃ : qNorm O₁₃ ≤ 14 * δ * vec3Norm v₁ * vec3Norm v₃ := by
    have h := offDiag_bound_13 hy₁ hy₂ hy₃ hy₄ hδ w₁ w₃
    rwa [vec3Norm_neg] at h
  have hO₁₄ : qNorm O₁₄ ≤ 14 * δ * vec3Norm v₁ * vec3Norm v₄ := by
    have h := offDiag_bound_14 hy₁ hy₂ hy₃ hy₄ hδ w₁ w₄
    rwa [vec3Norm_neg] at h
  have hO₂₃ : qNorm O₂₃ ≤ 14 * δ * vec3Norm v₂ * vec3Norm v₃ := by
    have h := offDiag_bound_23 hy₁ hy₂ hy₃ hy₄ hδ w₂ w₃
    rwa [vec3Norm_neg] at h
  have hO₂₄ : qNorm O₂₄ ≤ 14 * δ * vec3Norm v₂ * vec3Norm v₄ := by
    have h := offDiag_bound_24 hy₁ hy₂ hy₃ hy₄ hδ w₂ w₄
    rwa [vec3Norm_neg] at h
  have hO₃₄ : qNorm O₃₄ ≤ 14 * δ * vec3Norm v₃ * vec3Norm v₄ := by
    have h := offDiag_bound_34 hy₁ hy₂ hy₃ hy₄ hδ w₃ w₄
    rwa [vec3Norm_neg, vec3Norm_neg] at h
  have htri1 := qNorm_add_le ((D₁ + D₂) + (D₃ + D₄))
    (((O₁₂ + O₁₂) + (O₁₃ + O₁₃) + (O₁₄ + O₁₄)) +
     ((O₂₃ + O₂₃) + (O₂₄ + O₂₄) + (O₃₄ + O₃₄)))
  have htriD := le_trans (qNorm_add_le (D₁ + D₂) (D₃ + D₄))
    (add_le_add (qNorm_add_le D₁ D₂) (qNorm_add_le D₃ D₄))
  have htriO1 := le_trans (qNorm_add_le ((O₁₂ + O₁₂) + (O₁₃ + O₁₃)) (O₁₄ + O₁₄))
    (add_le_add (le_trans (qNorm_add_le (O₁₂ + O₁₂) (O₁₃ + O₁₃))
      (add_le_add (qNorm_add_le O₁₂ O₁₂) (qNorm_add_le O₁₃ O₁₃))) (qNorm_add_le O₁₄ O₁₄))
  have htriO2 := le_trans (qNorm_add_le ((O₂₃ + O₂₃) + (O₂₄ + O₂₄)) (O₃₄ + O₃₄))
    (add_le_add (le_trans (qNorm_add_le (O₂₃ + O₂₃) (O₂₄ + O₂₄))
      (add_le_add (qNorm_add_le O₂₃ O₂₃) (qNorm_add_le O₂₄ O₂₄))) (qNorm_add_le O₃₄ O₃₄))
  have htriO := le_trans (qNorm_add_le _ _) (add_le_add htriO1 htriO2)
  linarith

/-- **Headline Section 2 Theorem 3 — Pointwise `O(δ)` 4-Link `SU(2)` Plaquette BCH
    Hessian Remainder Bound (`C_plaq = 49`):**
    For ALL `0 ≤ δ ≤ 1 / 4`, ALL `‖x₁‖, ‖x₂‖, ‖x₃‖, ‖x₄‖ ≤ δ`, and ALL `v₁, v₂, v₃, v₄`:
      `|wilsonPlaqHessian4 x v - quadPlaqHessian4 x v| ≤ 49 * δ * (‖v₁‖² + ‖v₂‖² + ‖v₃‖² + ‖v₄‖²)`. -/
theorem wilsonPlaqHessian4_sub_quad_bound
    {x₁ x₂ x₃ x₄ : Vec3} {δ : ℝ}
    (hx₁ : vec3Norm x₁ ≤ δ) (hx₂ : vec3Norm x₂ ≤ δ)
    (hx₃ : vec3Norm x₃ ≤ δ) (hx₄ : vec3Norm x₄ ≤ δ)
    (hδ : δ ≤ 1 / 4) (v₁ v₂ v₃ v₄ : Vec3) :
    |wilsonPlaqHessian4 x₁ x₂ x₃ x₄ v₁ v₂ v₃ v₄ -
      quadPlaqHessian4 x₁ x₂ x₃ x₄ v₁ v₂ v₃ v₄| ≤
      49 * δ * (vec3NormSq v₁ + vec3NormSq v₂ + vec3NormSq v₃ + vec3NormSq v₄) := by
  have hdec := wilsonPlaqHessian4_sub_quad_decomposed_bound hx₁ hx₂ hx₃ hx₄ hδ v₁ v₂ v₃ v₄
  have hδ0 : 0 ≤ δ := le_trans (vec3Norm_nonneg x₁) hx₁
  have ham : ∀ u w : Vec3, vec3Norm u * vec3Norm w ≤ (1 / 2 : ℝ) * (vec3NormSq u + vec3NormSq w) := by
    intro u w
    have h1 : 0 ≤ (vec3Norm u - vec3Norm w) ^ 2 := sq_nonneg _
    have hu := vec3Norm_sq u; have hw := vec3Norm_sq w
    nlinarith
  have h12 := ham v₁ v₂; have h13 := ham v₁ v₃; have h14 := ham v₁ v₄
  have h23 := ham v₂ v₃; have h24 := ham v₂ v₄; have h34 := ham v₃ v₄
  have hsum_nn : 0 ≤ vec3NormSq v₁ + vec3NormSq v₂ + vec3NormSq v₃ + vec3NormSq v₄ := by
    linarith [vec3NormSq_nonneg v₁, vec3NormSq_nonneg v₂, vec3NormSq_nonneg v₃, vec3NormSq_nonneg v₄]
  nlinarith

end FourLinkPlaquetteHessian

-- ============================================================================
-- Section 3: Exact 3D Spatial Torus Summation, Unconditional Discharge of
--            `12 κ_BCH < β + 2 / 3`, and Volume-Uniform Coupled Hessian Floor
-- ============================================================================

section SpatialTorus3DBCHDischarge

variable {L : ℕ} [NeZero L]

/-- Exact 4-link `SU(2)` Wilson plaquette BCH Hessian remainder summed over all spatial
    plaquettes of `spatialTorus3D L`, weighted by `β`. -/
def spatialPlaqBCHHessianRemainder (L : ℕ) [NeZero L] (β : ℝ)
    (X v : (spatialTorus3D L).Edge → Vec3) : ℝ :=
  β * ∑ p : (spatialTorus3D L).Plaq,
    (wilsonPlaqHessian4
        (X ((spatialTorus3D L).p0 p)) (X ((spatialTorus3D L).p1 p))
        (X ((spatialTorus3D L).p2 p)) (X ((spatialTorus3D L).p3 p))
        (v ((spatialTorus3D L).p0 p)) (v ((spatialTorus3D L).p1 p))
        (v ((spatialTorus3D L).p2 p)) (v ((spatialTorus3D L).p3 p)) -
     quadPlaqHessian4
        (X ((spatialTorus3D L).p0 p)) (X ((spatialTorus3D L).p1 p))
        (X ((spatialTorus3D L).p2 p)) (X ((spatialTorus3D L).p3 p))
        (v ((spatialTorus3D L).p0 p)) (v ((spatialTorus3D L).p1 p))
        (v ((spatialTorus3D L).p2 p)) (v ((spatialTorus3D L).p3 p)))

private def p0Equiv (L : ℕ) [NeZero L] : (spatialTorus3D L).Plaq ≃ (spatialTorus3D L).Edge where
  toFun := (spatialTorus3D L).p0
  invFun e := e
  left_inv p := by rcases p with ⟨⟨x, y, z⟩, d⟩; fin_cases d <;> rfl
  right_inv e := by rcases e with ⟨⟨x, y, z⟩, d⟩; fin_cases d <;> rfl

private def p1Equiv (L : ℕ) [NeZero L] : (spatialTorus3D L).Plaq ≃ (spatialTorus3D L).Edge where
  toFun := (spatialTorus3D L).p1
  invFun e :=
    match e.2 with
    | ⟨0, _⟩ => ((e.1.1, e.1.2.1, e.1.2.2 - 1), ⟨2, by omega⟩)
    | ⟨1, _⟩ => ((e.1.1 - 1, e.1.2.1, e.1.2.2), ⟨0, by omega⟩)
    | ⟨2, _⟩ => ((e.1.1, e.1.2.1 - 1, e.1.2.2), ⟨1, by omega⟩)
  left_inv p := by
    rcases p with ⟨⟨x, y, z⟩, d⟩
    fin_cases d <;> simp [spatialTorus3D, add_sub_cancel_right]
  right_inv e := by
    rcases e with ⟨⟨x, y, z⟩, d⟩
    fin_cases d <;> simp [spatialTorus3D, sub_add_cancel]

private def p2Equiv (L : ℕ) [NeZero L] : (spatialTorus3D L).Plaq ≃ (spatialTorus3D L).Edge where
  toFun := (spatialTorus3D L).p2
  invFun e :=
    match e.2 with
    | ⟨0, _⟩ => ((e.1.1, e.1.2.1 - 1, e.1.2.2), ⟨0, by omega⟩)
    | ⟨1, _⟩ => ((e.1.1, e.1.2.1, e.1.2.2 - 1), ⟨1, by omega⟩)
    | ⟨2, _⟩ => ((e.1.1 - 1, e.1.2.1, e.1.2.2), ⟨2, by omega⟩)
  left_inv p := by
    rcases p with ⟨⟨x, y, z⟩, d⟩
    fin_cases d <;> simp [spatialTorus3D, add_sub_cancel_right]
  right_inv e := by
    rcases e with ⟨⟨x, y, z⟩, d⟩
    fin_cases d <;> simp [spatialTorus3D, sub_add_cancel]

private def p3Equiv (L : ℕ) [NeZero L] : (spatialTorus3D L).Plaq ≃ (spatialTorus3D L).Edge where
  toFun := (spatialTorus3D L).p3
  invFun e :=
    match e.2 with
    | ⟨0, _⟩ => (e.1, ⟨2, by omega⟩)
    | ⟨1, _⟩ => (e.1, ⟨0, by omega⟩)
    | ⟨2, _⟩ => (e.1, ⟨1, by omega⟩)
  left_inv p := by rcases p with ⟨⟨x, y, z⟩, d⟩; fin_cases d <;> rfl
  right_inv e := by rcases e with ⟨⟨x, y, z⟩, d⟩; fin_cases d <;> rfl

/-- **Exact Plaquette-Edge Incidence Sum Identity on `spatialTorus3D L` (All `L ≥ 1`):**
    Each of `p0, p1, p2, p3` is a bijection `Plaq ≃ Edge`, so summing over all spatial
    plaquettes counts every spatial link exactly `4` times (zero `L³` blowup). -/
theorem spatialTorus3D_plaq_sum_eq_four_mul (g : (spatialTorus3D L).Edge → ℝ) :
    ∑ p : (spatialTorus3D L).Plaq,
      (g ((spatialTorus3D L).p0 p) + g ((spatialTorus3D L).p1 p) +
       g ((spatialTorus3D L).p2 p) + g ((spatialTorus3D L).p3 p)) =
      4 * ∑ e : (spatialTorus3D L).Edge, g e := by
  simp only [Finset.sum_add_distrib]
  have h0 : ∑ p : (spatialTorus3D L).Plaq, g ((spatialTorus3D L).p0 p) =
      ∑ e : (spatialTorus3D L).Edge, g e := Equiv.sum_comp (p0Equiv L) g
  have h1 : ∑ p : (spatialTorus3D L).Plaq, g ((spatialTorus3D L).p1 p) =
      ∑ e : (spatialTorus3D L).Edge, g e := Equiv.sum_comp (p1Equiv L) g
  have h2 : ∑ p : (spatialTorus3D L).Plaq, g ((spatialTorus3D L).p2 p) =
      ∑ e : (spatialTorus3D L).Edge, g e := Equiv.sum_comp (p2Equiv L) g
  have h3 : ∑ p : (spatialTorus3D L).Plaq, g ((spatialTorus3D L).p3 p) =
      ∑ e : (spatialTorus3D L).Edge, g e := Equiv.sum_comp (p3Equiv L) g
  rw [h0, h1, h2, h3]; ring

/-- **Volume-Uniform 3D Torus 4-Link BCH Hessian Remainder Bound (`196 * δ * β`):**
    For ALL `L ≥ 1`, ALL `β ≥ 0`, ALL `0 ≤ δ ≤ 1 / 4`, and ALL `X` with `∀ e, ‖X e‖ ≤ δ`:
      `|spatialPlaqBCHHessianRemainder L β X v| ≤ 196 * δ * β * ∑ e, ‖v e‖²`
    (completely independent of `L`). -/
theorem abs_spatialPlaqBCHHessianRemainder_le
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : δ ≤ 1 / 4)
    {X : (spatialTorus3D L).Edge → Vec3} (hX : ∀ e, vec3Norm (X e) ≤ δ)
    (v : (spatialTorus3D L).Edge → Vec3) :
    |spatialPlaqBCHHessianRemainder L β X v| ≤
      196 * δ * β * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) := by
  unfold spatialPlaqBCHHessianRemainder
  rw [abs_mul, abs_of_nonneg hβ]
  have hsum :
      |∑ p : (spatialTorus3D L).Plaq,
        (wilsonPlaqHessian4
            (X ((spatialTorus3D L).p0 p)) (X ((spatialTorus3D L).p1 p))
            (X ((spatialTorus3D L).p2 p)) (X ((spatialTorus3D L).p3 p))
            (v ((spatialTorus3D L).p0 p)) (v ((spatialTorus3D L).p1 p))
            (v ((spatialTorus3D L).p2 p)) (v ((spatialTorus3D L).p3 p)) -
         quadPlaqHessian4
            (X ((spatialTorus3D L).p0 p)) (X ((spatialTorus3D L).p1 p))
            (X ((spatialTorus3D L).p2 p)) (X ((spatialTorus3D L).p3 p))
            (v ((spatialTorus3D L).p0 p)) (v ((spatialTorus3D L).p1 p))
            (v ((spatialTorus3D L).p2 p)) (v ((spatialTorus3D L).p3 p)))| ≤
      196 * δ * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) := by
    calc |∑ p : (spatialTorus3D L).Plaq, _|
        ≤ ∑ p : (spatialTorus3D L).Plaq,
            |wilsonPlaqHessian4
                (X ((spatialTorus3D L).p0 p)) (X ((spatialTorus3D L).p1 p))
                (X ((spatialTorus3D L).p2 p)) (X ((spatialTorus3D L).p3 p))
                (v ((spatialTorus3D L).p0 p)) (v ((spatialTorus3D L).p1 p))
                (v ((spatialTorus3D L).p2 p)) (v ((spatialTorus3D L).p3 p)) -
             quadPlaqHessian4
                (X ((spatialTorus3D L).p0 p)) (X ((spatialTorus3D L).p1 p))
                (X ((spatialTorus3D L).p2 p)) (X ((spatialTorus3D L).p3 p))
                (v ((spatialTorus3D L).p0 p)) (v ((spatialTorus3D L).p1 p))
                (v ((spatialTorus3D L).p2 p)) (v ((spatialTorus3D L).p3 p))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : (spatialTorus3D L).Plaq,
            49 * δ * (vec3NormSq (v ((spatialTorus3D L).p0 p)) +
              vec3NormSq (v ((spatialTorus3D L).p1 p)) +
              vec3NormSq (v ((spatialTorus3D L).p2 p)) +
              vec3NormSq (v ((spatialTorus3D L).p3 p))) :=
          Finset.sum_le_sum fun p _ =>
            wilsonPlaqHessian4_sub_quad_bound
              (hX _) (hX _) (hX _) (hX _) hδ _ _ _ _
      _ = 49 * δ * ∑ p : (spatialTorus3D L).Plaq,
            (vec3NormSq (v ((spatialTorus3D L).p0 p)) +
              vec3NormSq (v ((spatialTorus3D L).p1 p)) +
              vec3NormSq (v ((spatialTorus3D L).p2 p)) +
              vec3NormSq (v ((spatialTorus3D L).p3 p))) :=
          (Finset.mul_sum _ _ _).symm
      _ = 49 * δ * (4 * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e)) := by
          rw [spatialTorus3D_plaq_sum_eq_four_mul (fun e => vec3NormSq (v e))]
      _ = 196 * δ * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) := by ring
  have hmul := mul_le_mul_of_nonneg_left hsum hβ
  linarith

/-- Effective per-neighbor BCH coupling coefficient `c_eff = 49 / 3` (matching `12 * c_eff = 196`). -/
def cEffBCH : ℝ := 49 / 3

/-- Explicit `O(δ β)` per-neighbor BCH Hessian perturbation bound `κ_BCH(δ, β) = (49 / 3) * δ * β`. -/
def kappaBCH (δ β : ℝ) : ℝ := cEffBCH * δ * β

/-- Explicit small-field ball radius threshold `δ_BCH = 1 / 392 > 0`, ensuring
    `12 * κ_BCH(δ, β) = 196 * δ * β ≤ β / 2` unconditionally for all `β ≥ 0`. -/
def deltaBCH : ℝ := 1 / 392

lemma deltaBCH_pos : 0 < deltaBCH := by unfold deltaBCH; norm_num

lemma deltaBCH_le_one_eighth : deltaBCH ≤ 1 / 8 := by unfold deltaBCH; norm_num

lemma deltaBCH_lt_pi : deltaBCH < Real.pi := by
  unfold deltaBCH; linarith [Real.pi_gt_three]

lemma kappaBCH_nonneg {δ β : ℝ} (hδ0 : 0 ≤ δ) (hβ : 0 ≤ β) : 0 ≤ kappaBCH δ β := by
  unfold kappaBCH cEffBCH; positivity

lemma twelve_mul_kappaBCH (δ β : ℝ) : 12 * kappaBCH δ β = 196 * δ * β := by
  unfold kappaBCH cEffBCH; ring

/-- **Headline Section 3 Theorem 1 — Unconditional Discharge of `12 κ_BCH < β + 2 / 3`:**
    For ALL `β ≥ 0` and ALL `0 ≤ δ ≤ deltaBCH = 1 / 392`:
      `12 * kappaBCH δ β ≤ β / 2`,
      `12 * kappaBCH δ β < β + 2 / 3`, and
      `12 * kappaBCH δ β < (5 / 4) * β + 2 / 3`. -/
theorem twelve_kappaBCH_le_half_beta {δ β : ℝ} (hβ : 0 ≤ β) (hδ : δ ≤ deltaBCH) :
    12 * kappaBCH δ β ≤ β / 2 := by
  rw [twelve_mul_kappaBCH]
  unfold deltaBCH at hδ
  nlinarith

theorem twelve_kappaBCH_lt_beta_add_two_thirds {δ β : ℝ} (hβ : 0 ≤ β) (hδ : δ ≤ deltaBCH) :
    12 * kappaBCH δ β < β + 2 / 3 := by
  have := twelve_kappaBCH_le_half_beta hβ hδ
  linarith

theorem twelve_kappaBCH_lt_five_fourths_beta_add_two_thirds
    {δ β : ℝ} (hβ : 0 ≤ β) (hδ : δ ≤ deltaBCH) :
    12 * kappaBCH δ β < (5 / 4 : ℝ) * β + 2 / 3 := by
  have := twelve_kappaBCH_le_half_beta hβ hδ
  linarith

/-- **Headline Section 3 Theorem 2 — Volume-Uniform Coupled `SU(2)` Plaquette + Haar
    Effective Pinned Hessian Floor with Actual 4-Link BCH Remainder (`(β / 2 + 2 / 3) I`):**
    For ALL `L ≥ 2`, ALL `β ≥ 0`, ALL `0 ≤ δ ≤ deltaBCH`, `0 ≤ ε ≤ 1 / 1152`,
    `pinnedSmallFieldCollar L δ ε U_prev U_next U₀`, and `X ∈ chartSmallFieldBall L δ`:
      `(β / 2 + 2 / 3) * ∑ e, ‖v e‖² ≤ effectivePinnedHessian L β U_prev U_next U₀ X v + spatialPlaqBCHHessianRemainder L β X v`
    with **ZERO `L³` blowup**. -/
theorem effectivePinnedHessian_add_spatialPlaqBCH_ge_half_beta_add_two_thirds
    (hL : 2 ≤ L) {β δ ε : ℝ}
    (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ deltaBCH) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1152)
    {U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)}
    (hcol : pinnedSmallFieldCollar L δ ε U_prev U_next U₀)
    {X : (spatialTorus3D L).Edge → Vec3} (hX : X ∈ chartSmallFieldBall L δ)
    (v : (spatialTorus3D L).Edge → Vec3) :
    (β / 2 + 2 / 3 : ℝ) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) ≤
      effectivePinnedHessian L β U_prev U_next U₀ X v +
        spatialPlaqBCHHessianRemainder L β X v := by
  have hδ8 : δ ≤ 1 / 8 := le_trans hδ deltaBCH_le_one_eighth
  have hδ4 : δ ≤ 1 / 4 := by linarith
  have hXpi : ∀ e, vec3Norm (X e) < Real.pi :=
    fun e => lt_of_le_of_lt (le_trans (hX e) hδ) deltaBCH_lt_pi
  have heff := effectivePinnedHessian_ge_beta_add_two_thirds hL hβ hδ0 hδ8 hε0 hε hcol hXpi v
  have hbch := abs_spatialPlaqBCHHessianRemainder_le (L := L) hβ hδ4 hX v
  have hlo : -(196 * δ * β * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e)) ≤
      spatialPlaqBCHHessianRemainder L β X v := (abs_le.mp hbch).1
  have hdom := twelve_kappaBCH_le_half_beta hβ hδ
  rw [twelve_mul_kappaBCH] at hdom
  have hsum_nn : 0 ≤ ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) :=
    Finset.sum_nonneg fun e _ => vec3NormSq_nonneg (v e)
  have hstep : 196 * δ * β * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) ≤
      (β / 2) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) :=
    mul_le_mul_of_nonneg_right hdom hsum_nn
  linarith

/-- **Sharper Volume-Uniform Coupled `SU(2)` Plaquette + Haar Effective Pinned Hessian Floor
    with Actual 4-Link BCH Remainder (`((3 / 4) * β + 2 / 3) I`):** -/
theorem effectivePinnedHessian_add_spatialPlaqBCH_ge_three_fourths_beta_add_two_thirds
    (hL : 2 ≤ L) {β δ ε : ℝ}
    (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ deltaBCH) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1152)
    {U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)}
    (hcol : pinnedSmallFieldCollar L δ ε U_prev U_next U₀)
    {X : (spatialTorus3D L).Edge → Vec3} (hX : X ∈ chartSmallFieldBall L δ)
    (v : (spatialTorus3D L).Edge → Vec3) :
    ((3 / 4 : ℝ) * β + 2 / 3) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) ≤
      effectivePinnedHessian L β U_prev U_next U₀ X v +
        spatialPlaqBCHHessianRemainder L β X v := by
  have hδ8 : δ ≤ 1 / 8 := le_trans hδ deltaBCH_le_one_eighth
  have hδ4 : δ ≤ 1 / 4 := by linarith
  have hXpi : ∀ e, vec3Norm (X e) < Real.pi :=
    fun e => lt_of_le_of_lt (le_trans (hX e) hδ) deltaBCH_lt_pi
  have heff := effectivePinnedHessian_ge_five_fourths_beta_add_two_thirds
    hL hβ hδ0 hδ8 hε0 hε hcol hXpi v
  have hbch := abs_spatialPlaqBCHHessianRemainder_le (L := L) hβ hδ4 hX v
  have hlo : -(196 * δ * β * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e)) ≤
      spatialPlaqBCHHessianRemainder L β X v := (abs_le.mp hbch).1
  have hdom := twelve_kappaBCH_le_half_beta hβ hδ
  rw [twelve_mul_kappaBCH] at hdom
  have hsum_nn : 0 ≤ ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) :=
    Finset.sum_nonneg fun e _ => vec3NormSq_nonneg (v e)
  have hstep : 196 * δ * β * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) ≤
      (β / 2) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) :=
    mul_le_mul_of_nonneg_right hdom hsum_nn
  linarith

/-- **Direct Wiring into `SU2CoupledLinkOttoReznikoffTensor` — Discharged Perturbed
    Effective Hessian Floor (`(β / 2 + 2 / 3) I`):** -/
theorem effectivePinnedHessian_bch_perturbed_discharged_beta
    (hL : 2 ≤ L) {β δ ε : ℝ}
    (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ deltaBCH) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1152)
    {U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)}
    (hcol : pinnedSmallFieldCollar L δ ε U_prev U_next U₀)
    {X : (spatialTorus3D L).Edge → Vec3} (hX : X ∈ chartSmallFieldBall L δ)
    {δH : ((spatialTorus3D L).Edge → Vec3) → ℝ}
    (v : (spatialTorus3D L).Edge → Vec3)
    (hδH : |δH v| ≤ ∑ e : (spatialTorus3D L).Edge,
      ∑ f ∈ plaqNeighbors e, kappaBCH δ β * vec3Norm (v e) * vec3Norm (v f)) :
    (β / 2 + 2 / 3 : ℝ) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) ≤
      effectivePinnedHessian L β U_prev U_next U₀ X v + δH v := by
  have hbase := effectivePinnedHessian_bch_perturbed_on_chartSmallFieldBall_beta
    hL hβ hδ0 (le_trans hδ deltaBCH_le_one_eighth) hε0 hε
    (lt_of_le_of_lt hδ deltaBCH_lt_pi) (kappaBCH_nonneg hδ0 hβ) hcol hX v hδH
  have hdom := twelve_kappaBCH_le_half_beta hβ hδ
  have hsum_nn : 0 ≤ ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) :=
    Finset.sum_nonneg fun e _ => vec3NormSq_nonneg (v e)
  have hcmp : (β / 2 + 2 / 3 : ℝ) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) ≤
      ((β + 2 / 3 : ℝ) - 12 * kappaBCH δ β) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) :=
    mul_le_mul_of_nonneg_right (by linarith) hsum_nn
  exact hcmp.trans hbase

/-- **Direct Wiring into `SU2CoupledLinkOttoReznikoffTensor` — Sharper Discharged Perturbed
    Effective Hessian Floor (`((3 / 4) * β + 2 / 3) I`):** -/
theorem effectivePinnedHessian_bch_perturbed_discharged_five_fourths
    (hL : 2 ≤ L) {β δ ε : ℝ}
    (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ deltaBCH) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1152)
    {U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)}
    (hcol : pinnedSmallFieldCollar L δ ε U_prev U_next U₀)
    {X : (spatialTorus3D L).Edge → Vec3} (hX : X ∈ chartSmallFieldBall L δ)
    {δH : ((spatialTorus3D L).Edge → Vec3) → ℝ}
    (v : (spatialTorus3D L).Edge → Vec3)
    (hδH : |δH v| ≤ ∑ e : (spatialTorus3D L).Edge,
      ∑ f ∈ plaqNeighbors e, kappaBCH δ β * vec3Norm (v e) * vec3Norm (v f)) :
    ((3 / 4 : ℝ) * β + 2 / 3) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) ≤
      effectivePinnedHessian L β U_prev U_next U₀ X v + δH v := by
  have hbase := effectivePinnedHessian_bch_perturbed_on_chartSmallFieldBall_five_fourths
    hL hβ hδ0 (le_trans hδ deltaBCH_le_one_eighth) hε0 hε
    (lt_of_le_of_lt hδ deltaBCH_lt_pi) (kappaBCH_nonneg hδ0 hβ) hcol hX v hδH
  have hdom := twelve_kappaBCH_le_half_beta hβ hδ
  have hsum_nn : 0 ≤ ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) :=
    Finset.sum_nonneg fun e _ => vec3NormSq_nonneg (v e)
  have hcmp : ((3 / 4 : ℝ) * β + 2 / 3) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) ≤
      (((5 / 4 : ℝ) * β + 2 / 3) - 12 * kappaBCH δ β) *
        ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) :=
    mul_le_mul_of_nonneg_right (by linarith) hsum_nn
  exact hcmp.trans hbase

/-- **Explicit Volume-Uniform `O(β⁻¹)` Coupled Poincaré Constant Bound:**
    For ALL `β ≥ 0` and `0 ≤ δ ≤ deltaBCH`:
      `coupledPoincareConstBeta β (kappaBCH δ β) ≤ (β / 2 + 2 / 3)⁻¹`,
    and for `0 < β`:
      `coupledPoincareConstBeta β (kappaBCH δ β) ≤ 2 / β`. -/
theorem coupledPoincareConstBeta_kappaBCH_le {δ β : ℝ}
    (hβ : 0 ≤ β) (hδ : δ ≤ deltaBCH) :
    coupledPoincareConstBeta β (kappaBCH δ β) ≤ (β / 2 + 2 / 3)⁻¹ := by
  unfold coupledPoincareConstBeta
  have hdom := twelve_kappaBCH_le_half_beta hβ hδ
  exact inv_anti₀ (by linarith) (by linarith)

theorem coupledPoincareConstBeta_kappaBCH_le_two_div_beta {δ β : ℝ}
    (hβ : 0 < β) (hδ : δ ≤ deltaBCH) :
    coupledPoincareConstBeta β (kappaBCH δ β) ≤ 2 / β := by
  have h1 := coupledPoincareConstBeta_kappaBCH_le hβ.le hδ
  have h2 : (β / 2 + 2 / 3)⁻¹ ≤ (β / 2)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have h3 : (β / 2)⁻¹ = 2 / β := by field_simp [hβ.ne']
  linarith

theorem coupledPoincareConstFiveFourths_kappaBCH_le {δ β : ℝ}
    (hβ : 0 ≤ β) (hδ : δ ≤ deltaBCH) :
    coupledPoincareConstFiveFourths β (kappaBCH δ β) ≤ ((3 / 4 : ℝ) * β + 2 / 3)⁻¹ := by
  unfold coupledPoincareConstFiveFourths
  have hdom := twelve_kappaBCH_le_half_beta hβ hδ
  exact inv_anti₀ (by linarith) (by linarith)

/-- **Headline Section 3 Theorem 3 — Unconditionally Discharged Volume-Uniform Coupled
    Otto–Reznikoff Poincaré Inequality on `spatialTorus3D L` (`≤ (β / 2 + 2 / 3)⁻¹`):**
    Wires `kappaBCH δ β` directly into
    `SU2CoupledLinkOttoReznikoffTensor.spatialTorus3D_coupled_bch_poincare_beta_add_two_thirds`
    with ZERO `L` dependence and NO unproved coupling-threshold assumption. -/
theorem spatialTorus3D_coupled_bch_poincare_discharged_beta
    {β δ V_tot : ℝ}
    (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ deltaBCH)
    {ρ v E : (spatialTorus3D L).Edge → ℝ}
    {κ : (spatialTorus3D L).Edge → (spatialTorus3D L).Edge → ℝ}
    (hρ : ∀ e, β + 2 / 3 ≤ ρ e)
    (hκ_symm : ∀ e f, κ e f = κ f e) (hκ_nn : ∀ e f, 0 ≤ κ e f)
    (hsupp : ∀ e f, f ∉ plaqNeighbors e → κ e f = 0)
    (hle : ∀ e f, f ∈ plaqNeighbors e → κ e f ≤ kappaBCH δ β)
    (hv_nn : ∀ e, 0 ≤ v e)
    (hE_nn : ∀ e, 0 ≤ E e)
    (hvar : V_tot ≤ ∑ e : (spatialTorus3D L).Edge, (v e) ^ 2)
    (hcouple : ∑ e : (spatialTorus3D L).Edge, ρ e * (v e) ^ 2 ≤
      ∑ e : (spatialTorus3D L).Edge, E e +
        ∑ e : (spatialTorus3D L).Edge, ∑ f ∈ Finset.univ.erase e, κ e f * v e * v f) :
    V_tot ≤ (β / 2 + 2 / 3 : ℝ)⁻¹ * ∑ e : (spatialTorus3D L).Edge, E e := by
  have hbase := spatialTorus3D_coupled_bch_poincare_beta_add_two_thirds
    (kappaBCH_nonneg hδ0 hβ) (twelve_kappaBCH_lt_beta_add_two_thirds hβ hδ)
    hρ hκ_symm hκ_nn hsupp hle hv_nn hvar hcouple
  have hC := coupledPoincareConstBeta_kappaBCH_le hβ hδ
  have hEnn : 0 ≤ ∑ e : (spatialTorus3D L).Edge, E e := Finset.sum_nonneg fun e _ => hE_nn e
  exact hbase.trans (mul_le_mul_of_nonneg_right hC hEnn)

/-- **Sharper Unconditionally Discharged Volume-Uniform Coupled Otto–Reznikoff Poincaré
    Inequality on `spatialTorus3D L` (`≤ ((3 / 4) * β + 2 / 3)⁻¹`):** -/
theorem spatialTorus3D_coupled_bch_poincare_discharged_five_fourths
    {β δ V_tot : ℝ}
    (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ deltaBCH)
    {ρ v E : (spatialTorus3D L).Edge → ℝ}
    {κ : (spatialTorus3D L).Edge → (spatialTorus3D L).Edge → ℝ}
    (hρ : ∀ e, (5 / 4 : ℝ) * β + 2 / 3 ≤ ρ e)
    (hκ_symm : ∀ e f, κ e f = κ f e) (hκ_nn : ∀ e f, 0 ≤ κ e f)
    (hsupp : ∀ e f, f ∉ plaqNeighbors e → κ e f = 0)
    (hle : ∀ e f, f ∈ plaqNeighbors e → κ e f ≤ kappaBCH δ β)
    (hv_nn : ∀ e, 0 ≤ v e)
    (hE_nn : ∀ e, 0 ≤ E e)
    (hvar : V_tot ≤ ∑ e : (spatialTorus3D L).Edge, (v e) ^ 2)
    (hcouple : ∑ e : (spatialTorus3D L).Edge, ρ e * (v e) ^ 2 ≤
      ∑ e : (spatialTorus3D L).Edge, E e +
        ∑ e : (spatialTorus3D L).Edge, ∑ f ∈ Finset.univ.erase e, κ e f * v e * v f) :
    V_tot ≤ ((3 / 4 : ℝ) * β + 2 / 3)⁻¹ * ∑ e : (spatialTorus3D L).Edge, E e := by
  have hbase := spatialTorus3D_coupled_bch_poincare_five_fourths_beta_add_two_thirds
    (kappaBCH_nonneg hδ0 hβ) (twelve_kappaBCH_lt_five_fourths_beta_add_two_thirds hβ hδ)
    hρ hκ_symm hκ_nn hsupp hle hv_nn hvar hcouple
  have hC := coupledPoincareConstFiveFourths_kappaBCH_le hβ hδ
  have hEnn : 0 ≤ ∑ e : (spatialTorus3D L).Edge, E e := Finset.sum_nonneg fun e _ => hE_nn e
  exact hbase.trans (mul_le_mul_of_nonneg_right hC hEnn)

end SpatialTorus3DBCHDischarge

end

end MathIR.YM.SU2FourLinkBCHHessianPerturbation
