/-
  MathIR/YM/SU2FourLinkBCHCurvatureBridge.lean
  --------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Progress (Categories C & D — Gap 1 Discharge):
  Exact 2-Link and 4-Link Non-Abelian `SU(2) ≅ S³` Baker–Campbell–Hausdorff (BCH)
  Plaquette Curvature Expansion and Non-Perturbative Cubic/Quartic Wilson Action
  Remainder Bounds, Directly Discharging the 4-Link BCH Hypothesis of
  `WilsonSmallFieldTwoLoopRGBridge.lean`.

  What IS formally proved in this module (standard axioms `propext`, `Classical.choice`,
  `Quot.sound` only):
    1. **Exact `su(2) ≅ ℝ³` Lie Algebra & `S³ ≅ SU(2)` Quaternion Identities:**
       - `vec3Dot`, `vec3Cross`, `su2Bracket u v := 2 • (u × v)`, and `pureIm v := ⟨0, v₀, v₁, v₂⟩`
         with `pureIm_commutator : pureIm u * pureIm v - pureIm v * pureIm u = pureIm (su2Bracket u v)`.
       - Exact Lagrange identity `lagrange_identity : ‖u × v‖² + ⟨u, v⟩² = ‖u‖² ‖v‖²`,
         yielding Cauchy–Schwarz `|⟨u, v⟩| ≤ ‖u‖ ‖v‖`, `‖u × v‖ ≤ ‖u‖ ‖v‖`, and
         `‖su2Bracket u v‖ ≤ 2 ‖u‖ ‖v‖`.
       - Exact `S³` half-trace distance identity (`one_sub_halfTr_mul_inv`):
         for ALL `p r : S3`,
           `1 - halfTr (p * r⁻¹) = (1 / 2) * (p.val.re - r.val.re) ^ 2 + (1 / 2) * vec3NormSq (qVec p.val - qVec r.val)`.
    2. **All-Angle Non-Perturbative `su2Exp` & `su2Sinc` Bounds:**
       - `su2Exp_qVec` and `su2Exp_neg : su2Exp (-v) = (su2Exp v)⁻¹`.
       - All-angle (`∀ θ ≥ 0`, no small-angle cutoff) bounds:
         `0 ≤ 1 - Real.cos θ ≤ θ ^ 2 / 2`, `|su2Sinc θ| ≤ 1`,
         `0 ≤ 1 - su2Sinc θ ≤ θ ^ 2 / 6`,
         `|Real.cos α * su2Sinc β - 1| ≤ α ^ 2 / 2 + β ^ 2 / 6`,
         `|su2Sinc α * su2Sinc β - 1| ≤ (α ^ 2 + β ^ 2) / 6`, and
         `|1 - Real.cos α * Real.cos β| ≤ (α ^ 2 + β ^ 2) / 2`.
    3. **Exact 2-Link Non-Abelian `SU(2)` BCH Expansion:**
       - `twoLinkBCHVec u v := u + v + (1 / 2) • su2Bracket u v = u + v + u × v`.
       - `twoLink_bch_vec_remainder_bound`: for ALL `ε ≥ 0` and `‖u‖, ‖v‖ ≤ ε`,
           `vec3Norm (qVec (su2Exp u * su2Exp v).val - twoLinkBCHVec u v) ≤ (4 / 3) * ε ^ 3 + (1 / 3) * ε ^ 4`.
    4. **Exact 4-Link `SU(2)` Plaquette Holonomy & Non-Abelian BCH Curvature Expansion:**
       - `plaqHolonomy A₁ A₂ A₃ A₄ := su2Exp A₁ * su2Exp A₂ * (su2Exp A₃)⁻¹ * (su2Exp A₄)⁻¹`.
       - Exact linear curvature `plaqLinearCurv A₁ A₂ A₃ A₄ := A₁ + A₂ - A₃ - A₄` and
         exact non-Abelian commutator curvature
         `plaqCommCurv A₁ A₂ A₃ A₄ := (1 / 2) • ([A₁, A₂] + [A₃, A₄] - [A₁ + A₂, A₃ + A₄])`
         with `‖plaqCommCurv‖ ≤ 6 * ε ^ 2` (matching the naive operator-norm triangle bound `6.0`).
       - `fourLink_bch_vec_remainder_bound`: for `0 ≤ ε ≤ 1` and `‖Aᵢ‖ ≤ ε`,
           `vec3Norm (qVec (plaqHolonomy A₁ A₂ A₃ A₄).val - (plaqLinearCurv + plaqCommCurv)) ≤ (86 / 3) * ε ^ 3`.
       - Exact 3-gluon cubic coupling identity (`vec3Dot_plaqLinearCurv_plaqCommCurv`):
           `⟨F_lin, F_comm⟩ = ⟨A₁ + A₂, A₃ × A₄⟩ - ⟨A₃ + A₄, A₁ × A₂⟩`,
         with `|⟨F_lin, F_comm⟩| ≤ 4 * ε ^ 3`.
       - **Exact Non-Perturbative 4-Link Scalar-Part (`halfTr`) Remainder Bounds (ALL `ε ≥ 0`):**
         * `fourLink_plaq_quartic_remainder_bound`:
             `|1 - halfTr U_p - ((1 / 2) * ‖F_lin‖² + ⟨F_lin, F_comm⟩)| ≤ (266 / 9) * ε ^ 4`.
         * `fourLink_plaq_bch_remainder_bound`:
             `|1 - halfTr U_p - (1 / 2) * ‖F_lin‖²| ≤ 4 * ε ^ 3 + (266 / 9) * ε ^ 4`.
    5. **Exact Small-Field Scaling (`A_i = g B_i`) & All-Scale RG Summability Closure:**
       - `wilsonFourLinkPlaqActionScaled g B₁ B₂ B₃ B₄ := (4 / g ^ 2) * (1 - halfTr (plaqHolonomy (g B₁) ...))`.
       - `wilsonFourLinkPlaqActionScaled_bch_bound`: for ALL `g > 0`, `M ≥ 0`, `‖Bᵢ‖ ≤ M`:
           `|wilsonFourLinkPlaqActionScaled g B₁ B₂ B₃ B₄ - 2 * ‖d B_p‖²| ≤ 16 * g * M ^ 3 + (1064 / 9) * g ^ 2 * M ^ 4`.
       - `wilsonFourLinkPlaqActionScaled_cubic_quartic_bound`: isolating the exact 3-gluon cubic
         vertex `4 * g * ⟨d B_p, F_comm(B)⟩`,
           `|wilsonFourLinkPlaqActionScaled g B₁ B₂ B₃ B₄ - (2 * ‖d B_p‖² + 4 * g * ⟨d B_p, F_comm(B)⟩)| ≤ (1064 / 9) * g ^ 2 * M ^ 4`.
       - `summable_fourLink_quartic_remainder_small_field` and
         `summable_fourLink_bch_remainder_small_field`: all-scale `Summable` closure along the
         4D `SU(2)` 1-loop asymptotic-freedom running coupling `gSq (ymBeta0 2) g₀Sq k`.

  `what_it_does_not_establish`:
    - Does NOT compute the Gaussian expectation or second-order perturbative cumulant of the
      3-gluon cubic vertex `4 * g * ⟨d B_p, F_comm(B)⟩` (which vanishes in expectation under
      `B ↦ -B` symmetry and contributes at second order to the 1-loop running coupling
      `ymBeta0 2`).
    - Does NOT derive the Balaban small-field link-field fluctuation bound `‖Bᵢ‖ ≤ M_k` from
      the interacting 4D `SU(2)` Wilson measure, nor the multi-plaquette gauge-fixing /
      Faddeev–Popov determinant or the per-scale mass-gap recursion `(1 - ε k) m_k ≤ m_{k+1}`.
    - Does NOT prove the sharp numerical extremal constant `2 * (1 + √2) ≈ 4.8284` for
      `‖plaqCommCurv‖ / ε²` (we prove the clean analytical triangle bound `6`).
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.WilsonSmallFieldTwoLoopRGBridge

open MathIR.YM.SU2GaugeCovariantBlockingRG
open MathIR.YM.BalabanSmallLargeFieldRG
open MathIR.YM.WilsonSmallFieldTwoLoopRGBridge

namespace MathIR.YM.SU2FourLinkBCHCurvatureBridge

-- ============================================================================
-- Section 1: su(2) ≅ ℝ³ Vector Algebra, Lie Bracket & Exact S³ Identities
-- ============================================================================

section Vec3AndS3Algebra

/-- Euclidean inner product on `su(2) ≅ ℝ³`. -/
def vec3Dot (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Cross product `u × v` on `ℝ³`. -/
def vec3Cross (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- Exact `su(2)` Lie bracket `[u, v] = 2 (u × v)` in the quaternion basis `{i, j, k}`. -/
def su2Bracket (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => 2 * vec3Cross u v i

/-- Embedding of `v ∈ ℝ³` as a pure imaginary quaternion `v₀ i + v₁ j + v₂ k ∈ ℍ[ℝ]`. -/
def pureIm (v : Fin 3 → ℝ) : Quaternion ℝ :=
  ⟨0, v 0, v 1, v 2⟩

/-- Exact verification that `su2Bracket u v = 2 (u × v)` IS the quaternion commutator
    `[pureIm u, pureIm v] = pureIm u * pureIm v - pureIm v * pureIm u`. -/
theorem pureIm_commutator (u v : Fin 3 → ℝ) :
    pureIm u * pureIm v - pureIm v * pureIm u = pureIm (su2Bracket u v) := by
  ext <;> simp [pureIm, su2Bracket, vec3Cross] <;> ring

/-- Imaginary (vector) part `qVec q = (q.imI, q.imJ, q.imK)` of a real quaternion. -/
def qVec (q : Quaternion ℝ) : Fin 3 → ℝ
  | 0 => q.imI
  | 1 => q.imJ
  | 2 => q.imK

/-- Half-trace `½ Re Tr(U)` on `SU(2) ≅ S³`, equal to the quaternion real part `u.val.re`. -/
def halfTr (u : S3) : ℝ :=
  u.val.re

lemma vec3Dot_self (u : Fin 3 → ℝ) : vec3Dot u u = vec3NormSq u := by
  unfold vec3Dot vec3NormSq
  ring

lemma vec3Dot_comm (u v : Fin 3 → ℝ) : vec3Dot u v = vec3Dot v u := by
  unfold vec3Dot
  ring

lemma vec3NormSq_add (u v : Fin 3 → ℝ) :
    vec3NormSq (u + v) = vec3NormSq u + 2 * vec3Dot u v + vec3NormSq v := by
  unfold vec3NormSq vec3Dot
  simp only [Pi.add_apply]
  ring

lemma vec3NormSq_sub (u v : Fin 3 → ℝ) :
    vec3NormSq (u - v) = vec3NormSq u - 2 * vec3Dot u v + vec3NormSq v := by
  unfold vec3NormSq vec3Dot
  simp only [Pi.sub_apply]
  ring

lemma vec3NormSq_neg (u : Fin 3 → ℝ) : vec3NormSq (-u) = vec3NormSq u := by
  unfold vec3NormSq
  simp only [Pi.neg_apply]
  ring

lemma vec3Norm_neg (u : Fin 3 → ℝ) : vec3Norm (-u) = vec3Norm u := by
  unfold vec3Norm
  rw [vec3NormSq_neg]

lemma vec3Norm_smul (c : ℝ) (v : Fin 3 → ℝ) :
    vec3Norm (fun i => c * v i) = |c| * vec3Norm v := by
  unfold vec3Norm
  rw [vec3NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Exact Lagrange identity in `ℝ³`: `‖u × v‖² + ⟨u, v⟩² = ‖u‖² ‖v‖²`. -/
theorem lagrange_identity (u v : Fin 3 → ℝ) :
    vec3NormSq (vec3Cross u v) + (vec3Dot u v) ^ 2 = vec3NormSq u * vec3NormSq v := by
  unfold vec3NormSq vec3Cross vec3Dot
  ring

lemma vec3Dot_sq_le (u v : Fin 3 → ℝ) :
    (vec3Dot u v) ^ 2 ≤ vec3NormSq u * vec3NormSq v := by
  have h := lagrange_identity u v
  have hnn := vec3NormSq_nonneg (vec3Cross u v)
  linarith

lemma abs_vec3Dot_le (u v : Fin 3 → ℝ) :
    |vec3Dot u v| ≤ vec3Norm u * vec3Norm v := by
  have hsq : |vec3Dot u v| ^ 2 ≤ (vec3Norm u * vec3Norm v) ^ 2 := by
    rw [sq_abs, mul_pow, vec3Norm_sq, vec3Norm_sq]
    exact vec3Dot_sq_le u v
  have hrhs : 0 ≤ vec3Norm u * vec3Norm v := mul_nonneg (vec3Norm_nonneg u) (vec3Norm_nonneg v)
  nlinarith [sq_nonneg (|vec3Dot u v| - vec3Norm u * vec3Norm v), abs_nonneg (vec3Dot u v)]

lemma vec3NormSq_cross_le (u v : Fin 3 → ℝ) :
    vec3NormSq (vec3Cross u v) ≤ vec3NormSq u * vec3NormSq v := by
  have h := lagrange_identity u v
  have hnn : 0 ≤ (vec3Dot u v) ^ 2 := sq_nonneg _
  linarith

lemma vec3Norm_cross_le (u v : Fin 3 → ℝ) :
    vec3Norm (vec3Cross u v) ≤ vec3Norm u * vec3Norm v := by
  have hsq : (vec3Norm (vec3Cross u v)) ^ 2 ≤ (vec3Norm u * vec3Norm v) ^ 2 := by
    rw [vec3Norm_sq, mul_pow, vec3Norm_sq, vec3Norm_sq]
    exact vec3NormSq_cross_le u v
  have h1 := vec3Norm_nonneg (vec3Cross u v)
  have h2 := mul_nonneg (vec3Norm_nonneg u) (vec3Norm_nonneg v)
  nlinarith

lemma vec3Norm_su2Bracket_le (u v : Fin 3 → ℝ) :
    vec3Norm (su2Bracket u v) ≤ 2 * vec3Norm u * vec3Norm v := by
  unfold su2Bracket
  rw [vec3Norm_smul]
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  rw [h2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (vec3Norm_cross_le u v) (by norm_num)

lemma vec3Norm_add_le (u v : Fin 3 → ℝ) :
    vec3Norm (u + v) ≤ vec3Norm u + vec3Norm v := by
  have hdot : vec3Dot u v ≤ vec3Norm u * vec3Norm v :=
    le_trans (le_abs_self _) (abs_vec3Dot_le u v)
  have hsq : (vec3Norm (u + v)) ^ 2 ≤ (vec3Norm u + vec3Norm v) ^ 2 := by
    rw [vec3Norm_sq, vec3NormSq_add]
    have hu := vec3Norm_sq u
    have hv := vec3Norm_sq v
    nlinarith
  have h1 := vec3Norm_nonneg (u + v)
  have h2 : 0 ≤ vec3Norm u + vec3Norm v := add_nonneg (vec3Norm_nonneg u) (vec3Norm_nonneg v)
  nlinarith

lemma vec3Norm_sub_le (u v : Fin 3 → ℝ) :
    vec3Norm (u - v) ≤ vec3Norm u + vec3Norm v := by
  have hsub : u - v = u + (-v) := sub_eq_add_neg u v
  rw [hsub]
  simpa [vec3Norm_neg] using vec3Norm_add_le u (-v)

lemma vec3Cross_antisymm (u v : Fin 3 → ℝ) :
    vec3Cross v u = -vec3Cross u v := by
  funext i
  fin_cases i <;> simp [vec3Cross] <;> ring

lemma vec3Dot_cross_left (u v : Fin 3 → ℝ) :
    vec3Dot u (vec3Cross u v) = 0 := by
  unfold vec3Dot vec3Cross
  ring

lemma vec3Dot_cross_right (u v : Fin 3 → ℝ) :
    vec3Dot v (vec3Cross u v) = 0 := by
  unfold vec3Dot vec3Cross
  ring

lemma q_mul_re (p q : Quaternion ℝ) :
    (p * q).re = p.re * q.re - vec3Dot (qVec p) (qVec q) := by
  simp [vec3Dot, qVec]
  ring

lemma q_mul_vec (p q : Quaternion ℝ) :
    qVec (p * q) =
      fun i => p.re * qVec q i + q.re * qVec p i + vec3Cross (qVec p) (qVec q) i := by
  funext i
  fin_cases i <;> simp [qVec, vec3Cross] <;> ring

lemma q_star_re (q : Quaternion ℝ) : (star q).re = q.re := by simp

lemma q_star_vec (q : Quaternion ℝ) : qVec (star q) = -qVec q := by
  funext i
  fin_cases i <;> rfl

lemma s3_normSq_eq (u : S3) :
    u.val.re ^ 2 + vec3NormSq (qVec u.val) = 1 := by
  have h := u.normSq_eq_one
  simp only [Quaternion.normSq_def'] at h
  unfold vec3NormSq qVec
  linarith

lemma s3_re_le_one (u : S3) : u.val.re ≤ 1 := by
  have h := s3_normSq_eq u
  have hnn := vec3NormSq_nonneg (qVec u.val)
  nlinarith

lemma s3_neg_one_le_re (u : S3) : -1 ≤ u.val.re := by
  have h := s3_normSq_eq u
  have hnn := vec3NormSq_nonneg (qVec u.val)
  nlinarith

lemma one_sub_halfTr_nonneg (u : S3) : 0 ≤ 1 - halfTr u := by
  unfold halfTr
  linarith [s3_re_le_one u]

lemma one_sub_halfTr_le_two (u : S3) : 1 - halfTr u ≤ 2 := by
  unfold halfTr
  linarith [s3_neg_one_le_re u]

/-- **Exact `S³` Half-Trace Distance Identity:**
    For ALL unit quaternions `p, r : S3`,
      `1 - halfTr (p * r⁻¹) = (1 / 2) * (p.val.re - r.val.re) ^ 2 + (1 / 2) * vec3NormSq (qVec p.val - qVec r.val)`.
    This exact identity is the geometric engine of the 4-link plaquette curvature expansion. -/
theorem one_sub_halfTr_mul_inv (p r : S3) :
    1 - halfTr (p * r⁻¹) =
      (1 / 2 : ℝ) * (p.val.re - r.val.re) ^ 2 +
      (1 / 2 : ℝ) * vec3NormSq (qVec p.val - qVec r.val) := by
  unfold halfTr
  rw [S3.val_mul, S3.val_inv, q_mul_re, q_star_re, q_star_vec]
  have hdot : vec3Dot (qVec p.val) (-qVec r.val) = -vec3Dot (qVec p.val) (qVec r.val) := by
    unfold vec3Dot
    simp only [Pi.neg_apply]
    ring
  rw [hdot, vec3NormSq_sub]
  have hp := s3_normSq_eq p
  have hr := s3_normSq_eq r
  linarith

end Vec3AndS3Algebra

-- ============================================================================
-- Section 2: All-Angle Non-Perturbative su2Sinc Bounds & su2Exp Identities
-- ============================================================================

section SincAndExpBounds

/-- Unnormalized cardinal sine `su2Sinc θ = sin θ / θ` (with `su2Sinc 0 = 1`). -/
noncomputable def su2Sinc (θ : ℝ) : ℝ :=
  if θ = 0 then 1 else Real.sin θ / θ

lemma su2Exp_qVec (v : Fin 3 → ℝ) :
    qVec (su2Exp v).val = fun i => su2Sinc (vec3Norm v) * v i := by
  unfold su2Exp su2Sinc
  dsimp only
  split_ifs with hθ
  · have hsq : vec3NormSq v = 0 := by
      have := vec3Norm_sq v
      rw [hθ] at this
      linarith
    have hv0 : v 0 = 0 := by
      unfold vec3NormSq at hsq
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have hv1 : v 1 = 0 := by
      unfold vec3NormSq at hsq
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have hv2 : v 2 = 0 := by
      unfold vec3NormSq at hsq
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    funext i
    fin_cases i
    · change (1 : Quaternion ℝ).imI = 1 * v 0; simp [hv0]; rfl
    · change (1 : Quaternion ℝ).imJ = 1 * v 1; simp [hv1]; rfl
    · change (1 : Quaternion ℝ).imK = 1 * v 2; simp [hv2]; rfl
  · funext i
    fin_cases i <;> rfl

/-- Exact inverse property of `su2Exp`: `su2Exp (-v) = (su2Exp v)⁻¹` for ALL `v : Fin 3 → ℝ`. -/
theorem su2Exp_neg (v : Fin 3 → ℝ) : su2Exp (-v) = (su2Exp v)⁻¹ := by
  ext : 1
  have hre : (su2Exp (-v)).val.re = ((su2Exp v)⁻¹).val.re := by
    rw [S3.val_inv, q_star_re, su2Exp_re, su2Exp_re, vec3Norm_neg]
  have hvec : qVec (su2Exp (-v)).val = qVec ((su2Exp v)⁻¹).val := by
    rw [S3.val_inv, q_star_vec, su2Exp_qVec, su2Exp_qVec, vec3Norm_neg]
    funext i
    simp only [Pi.neg_apply]
    ring
  have h0 := congrFun hvec 0
  have h1 := congrFun hvec 1
  have h2 := congrFun hvec 2
  simp only [qVec] at h0 h1 h2
  ext
  · exact hre
  · exact h0
  · exact h1
  · exact h2

private lemma nonneg_on_Ici_of_deriv_nonneg' {f f' : ℝ → ℝ}
    (hf0 : 0 ≤ f 0)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hderiv x).deriv]
        have hxpos : 0 < x := by simpa [interior_Ici] using hx
        exact hnn x hxpos.le)
  intro x hx
  exact le_trans hf0 (hmono Set.self_mem_Ici hx hx)

lemma one_sub_cos_nonneg (θ : ℝ) : 0 ≤ 1 - Real.cos θ :=
  sub_nonneg.mpr (Real.cos_le_one θ)

lemma one_sub_cos_le (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  linarith [(cos_quartic_remainder_bounds θ).1]

lemma sin_le_self_nonneg {θ : ℝ} (hθ : 0 ≤ θ) : Real.sin θ ≤ θ := by
  have h : 0 ≤ θ - Real.sin θ :=
    nonneg_on_Ici_of_deriv_nonneg'
      (f := fun t => t - Real.sin t)
      (f' := fun t => 1 - Real.cos t)
      (by simp)
      (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
      (fun t _ => one_sub_cos_nonneg t)
      θ hθ
  linarith

lemma neg_self_le_sin_nonneg {θ : ℝ} (hθ : 0 ≤ θ) : -θ ≤ Real.sin θ := by
  have h : 0 ≤ Real.sin θ + θ :=
    nonneg_on_Ici_of_deriv_nonneg'
      (f := fun t => Real.sin t + t)
      (f' := fun t => Real.cos t + 1)
      (by simp)
      (fun t => (Real.hasDerivAt_sin t).add (hasDerivAt_id t))
      (fun t _ => by linarith [Real.neg_one_le_cos t])
      θ hθ
  linarith

lemma abs_sin_le_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) : |Real.sin θ| ≤ θ :=
  abs_le.mpr ⟨neg_self_le_sin_nonneg hθ, sin_le_self_nonneg hθ⟩

lemma sin_cubic_lower_nonneg {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ Real.sin θ - θ + θ ^ 3 / 6 :=
  nonneg_on_Ici_of_deriv_nonneg'
    (f := fun t => Real.sin t - t + t ^ 3 / 6)
    (f' := fun t => Real.cos t - 1 + t ^ 2 / 2)
    (by simp)
    (fun t => by
      have h1 : HasDerivAt (fun s => Real.sin s - s) (Real.cos t - 1) t :=
        (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)
      have h2 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t :=
        ((hasDerivAt_pow 3 t).div_const (6 : ℝ)).congr_deriv (by norm_num; ring)
      exact h1.add h2)
    (fun t _ => by linarith [(cos_quartic_remainder_bounds t).1])
    θ hθ

lemma abs_su2Sinc_le_one {θ : ℝ} (hθ : 0 ≤ θ) : |su2Sinc θ| ≤ 1 := by
  unfold su2Sinc
  split_ifs with h0
  · norm_num
  · have hpos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_sin_le_of_nonneg hθ

lemma one_sub_su2Sinc_nonneg {θ : ℝ} (hθ : 0 ≤ θ) : 0 ≤ 1 - su2Sinc θ := by
  unfold su2Sinc
  split_ifs with h0
  · norm_num
  · have hpos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm h0)
    have hle : Real.sin θ / θ ≤ 1 := (div_le_one hpos).mpr (sin_le_self_nonneg hθ)
    linarith

lemma one_sub_su2Sinc_le {θ : ℝ} (hθ : 0 ≤ θ) : 1 - su2Sinc θ ≤ θ ^ 2 / 6 := by
  unfold su2Sinc
  split_ifs with h0
  · subst h0; norm_num
  · have hpos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm h0)
    have hcub := sin_cubic_lower_nonneg hθ
    have hmul : θ - Real.sin θ ≤ θ ^ 3 / 6 := by linarith
    have hdiv : (θ - Real.sin θ) / θ ≤ (θ ^ 3 / 6) / θ :=
      div_le_div_of_nonneg_right hmul hpos.le
    have hlhs : (θ - Real.sin θ) / θ = 1 - Real.sin θ / θ := by
      field_simp [h0]
    have hrhs : (θ ^ 3 / 6) / θ = θ ^ 2 / 6 := by
      field_simp [h0]
    linarith

lemma abs_cos_mul_sinc_sub_one_le (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    |Real.cos α * su2Sinc β - 1| ≤ α ^ 2 / 2 + β ^ 2 / 6 := by
  have hsplit :
      Real.cos α * su2Sinc β - 1 =
        Real.cos α * (su2Sinc β - 1) + (Real.cos α - 1) := by ring
  rw [hsplit]
  calc
    |Real.cos α * (su2Sinc β - 1) + (Real.cos α - 1)|
        ≤ |Real.cos α * (su2Sinc β - 1)| + |Real.cos α - 1| := abs_add_le _ _
    _ = |Real.cos α| * |su2Sinc β - 1| + |Real.cos α - 1| := by rw [abs_mul]
    _ ≤ 1 * (β ^ 2 / 6) + α ^ 2 / 2 := by
      have hc1 : |Real.cos α| ≤ 1 := Real.abs_cos_le_one α
      have hs : |su2Sinc β - 1| ≤ β ^ 2 / 6 := by
        rw [abs_sub_comm, abs_of_nonneg (one_sub_su2Sinc_nonneg hβ)]
        exact one_sub_su2Sinc_le hβ
      have hc2 : |Real.cos α - 1| ≤ α ^ 2 / 2 := by
        rw [abs_sub_comm, abs_of_nonneg (one_sub_cos_nonneg α)]
        exact one_sub_cos_le α
      have hmul : |Real.cos α| * |su2Sinc β - 1| ≤ 1 * (β ^ 2 / 6) :=
        mul_le_mul hc1 hs (abs_nonneg _) zero_le_one
      linarith
    _ = α ^ 2 / 2 + β ^ 2 / 6 := by ring

lemma abs_sinc_mul_sinc_sub_one_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |su2Sinc α * su2Sinc β - 1| ≤ (α ^ 2 + β ^ 2) / 6 := by
  have hsplit :
      su2Sinc α * su2Sinc β - 1 =
        su2Sinc α * (su2Sinc β - 1) + (su2Sinc α - 1) := by ring
  rw [hsplit]
  calc
    |su2Sinc α * (su2Sinc β - 1) + (su2Sinc α - 1)|
        ≤ |su2Sinc α * (su2Sinc β - 1)| + |su2Sinc α - 1| := abs_add_le _ _
    _ = |su2Sinc α| * |su2Sinc β - 1| + |su2Sinc α - 1| := by rw [abs_mul]
    _ ≤ 1 * (β ^ 2 / 6) + α ^ 2 / 6 := by
      have hs1 : |su2Sinc α| ≤ 1 := abs_su2Sinc_le_one hα
      have hs2 : |su2Sinc β - 1| ≤ β ^ 2 / 6 := by
        rw [abs_sub_comm, abs_of_nonneg (one_sub_su2Sinc_nonneg hβ)]
        exact one_sub_su2Sinc_le hβ
      have hs3 : |su2Sinc α - 1| ≤ α ^ 2 / 6 := by
        rw [abs_sub_comm, abs_of_nonneg (one_sub_su2Sinc_nonneg hα)]
        exact one_sub_su2Sinc_le hα
      have hmul : |su2Sinc α| * |su2Sinc β - 1| ≤ 1 * (β ^ 2 / 6) :=
        mul_le_mul hs1 hs2 (abs_nonneg _) zero_le_one
      linarith
    _ = (α ^ 2 + β ^ 2) / 6 := by ring

lemma abs_one_sub_cos_mul_cos_le (α β : ℝ) :
    |1 - Real.cos α * Real.cos β| ≤ (α ^ 2 + β ^ 2) / 2 := by
  have hsplit :
      1 - Real.cos α * Real.cos β =
        (1 - Real.cos α) + Real.cos α * (1 - Real.cos β) := by ring
  rw [hsplit]
  calc
    |(1 - Real.cos α) + Real.cos α * (1 - Real.cos β)|
        ≤ |1 - Real.cos α| + |Real.cos α * (1 - Real.cos β)| := abs_add_le _ _
    _ = |1 - Real.cos α| + |Real.cos α| * |1 - Real.cos β| := by rw [abs_mul]
    _ ≤ α ^ 2 / 2 + 1 * (β ^ 2 / 2) := by
      have h1 : |1 - Real.cos α| ≤ α ^ 2 / 2 := by
        rw [abs_of_nonneg (one_sub_cos_nonneg α)]
        exact one_sub_cos_le α
      have h2 : |1 - Real.cos β| ≤ β ^ 2 / 2 := by
        rw [abs_of_nonneg (one_sub_cos_nonneg β)]
        exact one_sub_cos_le β
      have hmul : |Real.cos α| * |1 - Real.cos β| ≤ 1 * (β ^ 2 / 2) :=
        mul_le_mul (Real.abs_cos_le_one α) h2 (abs_nonneg _) zero_le_one
      linarith
    _ = (α ^ 2 + β ^ 2) / 2 := by ring

end SincAndExpBounds

-- ============================================================================
-- Section 3: Exact 2-Link Non-Abelian SU(2) BCH Expansion
-- ============================================================================

section TwoLinkBCH

/-- 2-link BCH Lie-algebra approximation `u + v + (1 / 2) [u, v] = u + v + u × v`. -/
noncomputable def twoLinkBCHVec (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => u i + v i + (1 / 2 : ℝ) * su2Bracket u v i

lemma twoLinkBCHVec_eq (u v : Fin 3 → ℝ) :
    twoLinkBCHVec u v = fun i => u i + v i + vec3Cross u v i := by
  funext i
  unfold twoLinkBCHVec su2Bracket
  ring

/-- Exact scalar part (`halfTr`) of a 2-link `SU(2)` product `su2Exp u * su2Exp v`. -/
theorem twoLink_re (u v : Fin 3 → ℝ) :
    (su2Exp u * su2Exp v).val.re =
      Real.cos (vec3Norm u) * Real.cos (vec3Norm v) -
        su2Sinc (vec3Norm u) * su2Sinc (vec3Norm v) * vec3Dot u v := by
  rw [S3.val_mul, q_mul_re, su2Exp_re, su2Exp_re, su2Exp_qVec, su2Exp_qVec]
  unfold vec3Dot
  ring

/-- Exact vector part (`qVec`) of a 2-link `SU(2)` product `su2Exp u * su2Exp v`. -/
theorem twoLink_qVec (u v : Fin 3 → ℝ) :
    qVec (su2Exp u * su2Exp v).val =
      fun i =>
        Real.cos (vec3Norm u) * su2Sinc (vec3Norm v) * v i +
        Real.cos (vec3Norm v) * su2Sinc (vec3Norm u) * u i +
        su2Sinc (vec3Norm u) * su2Sinc (vec3Norm v) * vec3Cross u v i := by
  rw [S3.val_mul, q_mul_vec, su2Exp_re, su2Exp_re, su2Exp_qVec, su2Exp_qVec]
  funext i
  fin_cases i <;> simp [vec3Cross] <;> ring

lemma twoLink_qVec_norm_le {u v : Fin 3 → ℝ} {ε : ℝ}
    (hu : vec3Norm u ≤ ε) (hv : vec3Norm v ≤ ε) :
    vec3Norm (qVec (su2Exp u * su2Exp v).val) ≤ 2 * ε + ε ^ 2 := by
  have hε : 0 ≤ ε := le_trans (vec3Norm_nonneg u) hu
  rw [twoLink_qVec]
  set c₁ := Real.cos (vec3Norm u) * su2Sinc (vec3Norm v)
  set c₂ := Real.cos (vec3Norm v) * su2Sinc (vec3Norm u)
  set c₃ := su2Sinc (vec3Norm u) * su2Sinc (vec3Norm v)
  have h1 : |c₁| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (abs_su2Sinc_le_one (vec3Norm_nonneg v))
  have h2 : |c₂| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (abs_su2Sinc_le_one (vec3Norm_nonneg u))
  have h3 : |c₃| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_su2Sinc_le_one (vec3Norm_nonneg u)) (abs_nonneg _)
      (abs_su2Sinc_le_one (vec3Norm_nonneg v))
  have hdecomp :
      (fun i => c₁ * v i + c₂ * u i + c₃ * vec3Cross u v i) =
        ((fun i => c₁ * v i) + (fun i => c₂ * u i)) + (fun i => c₃ * vec3Cross u v i) := rfl
  rw [hdecomp]
  have htri1 := vec3Norm_add_le ((fun i => c₁ * v i) + (fun i => c₂ * u i)) (fun i => c₃ * vec3Cross u v i)
  have htri2 := vec3Norm_add_le (fun i => c₁ * v i) (fun i => c₂ * u i)
  have hn1 : vec3Norm (fun i => c₁ * v i) ≤ ε := by
    rw [vec3Norm_smul]
    calc
      |c₁| * vec3Norm v ≤ 1 * ε := mul_le_mul h1 hv (vec3Norm_nonneg v) zero_le_one
      _ = ε := one_mul ε
  have hn2 : vec3Norm (fun i => c₂ * u i) ≤ ε := by
    rw [vec3Norm_smul]
    calc
      |c₂| * vec3Norm u ≤ 1 * ε := mul_le_mul h2 hu (vec3Norm_nonneg u) zero_le_one
      _ = ε := one_mul ε
  have hn3 : vec3Norm (fun i => c₃ * vec3Cross u v i) ≤ ε ^ 2 := by
    rw [vec3Norm_smul]
    have hcr : vec3Norm (vec3Cross u v) ≤ ε ^ 2 := by
      calc
        vec3Norm (vec3Cross u v) ≤ vec3Norm u * vec3Norm v := vec3Norm_cross_le u v
        _ ≤ ε * ε := mul_le_mul hu hv (vec3Norm_nonneg v) hε
        _ = ε ^ 2 := by ring
    calc
      |c₃| * vec3Norm (vec3Cross u v) ≤ 1 * ε ^ 2 :=
        mul_le_mul h3 hcr (vec3Norm_nonneg _) zero_le_one
      _ = ε ^ 2 := one_mul _
  linarith

lemma twoLink_one_sub_re_bounds {u v : Fin 3 → ℝ} {ε : ℝ}
    (hu : vec3Norm u ≤ ε) (hv : vec3Norm v ≤ ε) :
    0 ≤ 1 - (su2Exp u * su2Exp v).val.re ∧
    1 - (su2Exp u * su2Exp v).val.re ≤ 2 * ε ^ 2 := by
  have hε : 0 ≤ ε := le_trans (vec3Norm_nonneg u) hu
  refine ⟨one_sub_halfTr_nonneg (su2Exp u * su2Exp v), ?_⟩
  rw [twoLink_re]
  have hsplit :
      1 - (Real.cos (vec3Norm u) * Real.cos (vec3Norm v) -
          su2Sinc (vec3Norm u) * su2Sinc (vec3Norm v) * vec3Dot u v) =
        (1 - Real.cos (vec3Norm u) * Real.cos (vec3Norm v)) +
          su2Sinc (vec3Norm u) * su2Sinc (vec3Norm v) * vec3Dot u v := by ring
  rw [hsplit]
  have h1 : 1 - Real.cos (vec3Norm u) * Real.cos (vec3Norm v) ≤ ε ^ 2 := by
    have habs := abs_one_sub_cos_mul_cos_le (vec3Norm u) (vec3Norm v)
    have hle := le_trans (le_abs_self _) habs
    have hu2 : (vec3Norm u) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (vec3Norm_nonneg u) hu 2
    have hv2 : (vec3Norm v) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (vec3Norm_nonneg v) hv 2
    linarith
  have h2 : su2Sinc (vec3Norm u) * su2Sinc (vec3Norm v) * vec3Dot u v ≤ ε ^ 2 := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul, abs_mul]
    have hs1 : |su2Sinc (vec3Norm u)| ≤ 1 := abs_su2Sinc_le_one (vec3Norm_nonneg u)
    have hs2 : |su2Sinc (vec3Norm v)| ≤ 1 := abs_su2Sinc_le_one (vec3Norm_nonneg v)
    have hs12 : |su2Sinc (vec3Norm u)| * |su2Sinc (vec3Norm v)| ≤ 1 :=
      mul_le_one₀ hs1 (abs_nonneg _) hs2
    have hdot : |vec3Dot u v| ≤ ε ^ 2 := by
      calc
        |vec3Dot u v| ≤ vec3Norm u * vec3Norm v := abs_vec3Dot_le u v
        _ ≤ ε * ε := mul_le_mul hu hv (vec3Norm_nonneg v) hε
        _ = ε ^ 2 := by ring
    calc
      |su2Sinc (vec3Norm u)| * |su2Sinc (vec3Norm v)| * |vec3Dot u v|
          ≤ 1 * ε ^ 2 := mul_le_mul hs12 hdot (abs_nonneg _) zero_le_one
      _ = ε ^ 2 := one_mul _
  linarith

/-- **Exact Non-Perturbative 2-Link `SU(2)` BCH Vector Remainder Bound:**
    For ALL `u, v : Fin 3 → ℝ` and ALL `ε ≥ 0` with `‖u‖ ≤ ε` and `‖v‖ ≤ ε`:
      `vec3Norm (qVec (su2Exp u * su2Exp v).val - (u + v + (1 / 2) • su2Bracket u v)) ≤ (4 / 3) * ε ^ 3 + (1 / 3) * ε ^ 4`. -/
theorem twoLink_bch_vec_remainder_bound {u v : Fin 3 → ℝ} {ε : ℝ}
    (hu : vec3Norm u ≤ ε) (hv : vec3Norm v ≤ ε) :
    vec3Norm (qVec (su2Exp u * su2Exp v).val - twoLinkBCHVec u v) ≤
      (4 / 3 : ℝ) * ε ^ 3 + (1 / 3 : ℝ) * ε ^ 4 := by
  have hε : 0 ≤ ε := le_trans (vec3Norm_nonneg u) hu
  have hu2 : (vec3Norm u) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (vec3Norm_nonneg u) hu 2
  have hv2 : (vec3Norm v) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (vec3Norm_nonneg v) hv 2
  rw [twoLink_qVec, twoLinkBCHVec_eq]
  set d₁ := Real.cos (vec3Norm u) * su2Sinc (vec3Norm v) - 1
  set d₂ := Real.cos (vec3Norm v) * su2Sinc (vec3Norm u) - 1
  set d₃ := su2Sinc (vec3Norm u) * su2Sinc (vec3Norm v) - 1
  have hdecomp :
      (fun i =>
          Real.cos (vec3Norm u) * su2Sinc (vec3Norm v) * v i +
          Real.cos (vec3Norm v) * su2Sinc (vec3Norm u) * u i +
          su2Sinc (vec3Norm u) * su2Sinc (vec3Norm v) * vec3Cross u v i) -
        (fun i => u i + v i + vec3Cross u v i) =
      ((fun i => d₁ * v i) + (fun i => d₂ * u i)) + (fun i => d₃ * vec3Cross u v i) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, d₁, d₂, d₃]
    ring
  rw [hdecomp]
  have htri1 := vec3Norm_add_le ((fun i => d₁ * v i) + (fun i => d₂ * u i)) (fun i => d₃ * vec3Cross u v i)
  have htri2 := vec3Norm_add_le (fun i => d₁ * v i) (fun i => d₂ * u i)
  have hd1 : |d₁| ≤ (2 / 3 : ℝ) * ε ^ 2 := by
    have := abs_cos_mul_sinc_sub_one_le (vec3Norm u) (vec3Norm_nonneg v)
    linarith
  have hd2 : |d₂| ≤ (2 / 3 : ℝ) * ε ^ 2 := by
    have := abs_cos_mul_sinc_sub_one_le (vec3Norm v) (vec3Norm_nonneg u)
    linarith
  have hd3 : |d₃| ≤ (1 / 3 : ℝ) * ε ^ 2 := by
    have := abs_sinc_mul_sinc_sub_one_le (vec3Norm_nonneg u) (vec3Norm_nonneg v)
    linarith
  have hn1 : vec3Norm (fun i => d₁ * v i) ≤ (2 / 3 : ℝ) * ε ^ 3 := by
    rw [vec3Norm_smul]
    calc
      |d₁| * vec3Norm v ≤ ((2 / 3 : ℝ) * ε ^ 2) * ε :=
        mul_le_mul hd1 hv (vec3Norm_nonneg v) (by positivity)
      _ = (2 / 3 : ℝ) * ε ^ 3 := by ring
  have hn2 : vec3Norm (fun i => d₂ * u i) ≤ (2 / 3 : ℝ) * ε ^ 3 := by
    rw [vec3Norm_smul]
    calc
      |d₂| * vec3Norm u ≤ ((2 / 3 : ℝ) * ε ^ 2) * ε :=
        mul_le_mul hd2 hu (vec3Norm_nonneg u) (by positivity)
      _ = (2 / 3 : ℝ) * ε ^ 3 := by ring
  have hn3 : vec3Norm (fun i => d₃ * vec3Cross u v i) ≤ (1 / 3 : ℝ) * ε ^ 4 := by
    rw [vec3Norm_smul]
    have hcr : vec3Norm (vec3Cross u v) ≤ ε ^ 2 := by
      calc
        vec3Norm (vec3Cross u v) ≤ vec3Norm u * vec3Norm v := vec3Norm_cross_le u v
        _ ≤ ε * ε := mul_le_mul hu hv (vec3Norm_nonneg v) hε
        _ = ε ^ 2 := by ring
    calc
      |d₃| * vec3Norm (vec3Cross u v) ≤ ((1 / 3 : ℝ) * ε ^ 2) * ε ^ 2 :=
        mul_le_mul hd3 hcr (vec3Norm_nonneg _) (by positivity)
      _ = (1 / 3 : ℝ) * ε ^ 4 := by ring
  linarith

end TwoLinkBCH

-- ============================================================================
-- Section 4: Exact 4-Link SU(2) Plaquette Holonomy & Non-Abelian BCH
--            Curvature Expansion (Vector Part & Scalar halfTr Part)
-- ============================================================================

section FourLinkPlaquetteBCH

/-- Exact 4-link `SU(2) ≅ S³` plaquette holonomy:
    `U_p = su2Exp A₁ * su2Exp A₂ * (su2Exp A₃)⁻¹ * (su2Exp A₄)⁻¹`. -/
noncomputable def plaqHolonomy (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) : S3 :=
  su2Exp A₁ * su2Exp A₂ * (su2Exp A₃)⁻¹ * (su2Exp A₄)⁻¹

/-- Exact linear plaquette curvature (discrete exterior derivative `d A_p`):
    `F_lin = A₁ + A₂ - A₃ - A₄`. -/
def plaqLinearCurv (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => A₁ i + A₂ i - A₃ i - A₄ i

/-- Exact leading non-Abelian commutator curvature `F_comm` of the 4-link plaquette BCH expansion:
    `F_comm = (1 / 2) ([A₁, A₂] + [A₃, A₄] - [A₁ + A₂, A₃ + A₄])`
    using the exact `su(2)` Lie bracket `su2Bracket u v = 2 (u × v)`. -/
noncomputable def plaqCommCurv (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i =>
    (1 / 2 : ℝ) *
      (su2Bracket A₁ A₂ i + su2Bracket A₃ A₄ i - su2Bracket (A₁ + A₂) (A₃ + A₄) i)

lemma plaqCommCurv_eq_cross (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) :
    plaqCommCurv A₁ A₂ A₃ A₄ =
      vec3Cross A₁ A₂ + vec3Cross A₃ A₄ - vec3Cross (A₁ + A₂) (A₃ + A₄) := by
  funext i
  unfold plaqCommCurv su2Bracket
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

lemma plaqHolonomy_eq_mul_inv (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) :
    plaqHolonomy A₁ A₂ A₃ A₄ =
      (su2Exp A₁ * su2Exp A₂) * (su2Exp A₄ * su2Exp A₃)⁻¹ := by
  unfold plaqHolonomy
  rw [mul_inv_rev, mul_assoc]

lemma plaqLinearCurv_norm_le {A₁ A₂ A₃ A₄ : Fin 3 → ℝ} {ε : ℝ}
    (h₁ : vec3Norm A₁ ≤ ε) (h₂ : vec3Norm A₂ ≤ ε)
    (h₃ : vec3Norm A₃ ≤ ε) (h₄ : vec3Norm A₄ ≤ ε) :
    vec3Norm (plaqLinearCurv A₁ A₂ A₃ A₄) ≤ 4 * ε := by
  have hde : plaqLinearCurv A₁ A₂ A₃ A₄ = (A₁ + A₂) - (A₃ + A₄) := by
    funext i
    unfold plaqLinearCurv
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [hde]
  have h1 := vec3Norm_sub_le (A₁ + A₂) (A₃ + A₄)
  have h2 := vec3Norm_add_le A₁ A₂
  have h3 := vec3Norm_add_le A₃ A₄
  linarith

/-- Analytical norm bound `‖plaqCommCurv‖ ≤ 6 ε²` (matching the operator-norm triangle bound). -/
theorem plaqCommCurv_norm_le {A₁ A₂ A₃ A₄ : Fin 3 → ℝ} {ε : ℝ}
    (h₁ : vec3Norm A₁ ≤ ε) (h₂ : vec3Norm A₂ ≤ ε)
    (h₃ : vec3Norm A₃ ≤ ε) (h₄ : vec3Norm A₄ ≤ ε) :
    vec3Norm (plaqCommCurv A₁ A₂ A₃ A₄) ≤ 6 * ε ^ 2 := by
  have hε : 0 ≤ ε := le_trans (vec3Norm_nonneg A₁) h₁
  rw [plaqCommCurv_eq_cross]
  have htri1 := vec3Norm_sub_le (vec3Cross A₁ A₂ + vec3Cross A₃ A₄) (vec3Cross (A₁ + A₂) (A₃ + A₄))
  have htri2 := vec3Norm_add_le (vec3Cross A₁ A₂) (vec3Cross A₃ A₄)
  have hc12 : vec3Norm (vec3Cross A₁ A₂) ≤ ε ^ 2 := by
    calc
      vec3Norm (vec3Cross A₁ A₂) ≤ vec3Norm A₁ * vec3Norm A₂ := vec3Norm_cross_le A₁ A₂
      _ ≤ ε * ε := mul_le_mul h₁ h₂ (vec3Norm_nonneg A₂) hε
      _ = ε ^ 2 := by ring
  have hc34 : vec3Norm (vec3Cross A₃ A₄) ≤ ε ^ 2 := by
    calc
      vec3Norm (vec3Cross A₃ A₄) ≤ vec3Norm A₃ * vec3Norm A₄ := vec3Norm_cross_le A₃ A₄
      _ ≤ ε * ε := mul_le_mul h₃ h₄ (vec3Norm_nonneg A₄) hε
      _ = ε ^ 2 := by ring
  have hx : vec3Norm (A₁ + A₂) ≤ 2 * ε := by linarith [vec3Norm_add_le A₁ A₂]
  have hy : vec3Norm (A₃ + A₄) ≤ 2 * ε := by linarith [vec3Norm_add_le A₃ A₄]
  have hcxy : vec3Norm (vec3Cross (A₁ + A₂) (A₃ + A₄)) ≤ 4 * ε ^ 2 := by
    calc
      vec3Norm (vec3Cross (A₁ + A₂) (A₃ + A₄))
          ≤ vec3Norm (A₁ + A₂) * vec3Norm (A₃ + A₄) := vec3Norm_cross_le _ _
      _ ≤ (2 * ε) * (2 * ε) := mul_le_mul hx hy (vec3Norm_nonneg _) (by positivity)
      _ = 4 * ε ^ 2 := by ring
  linarith

/-- **Exact 3-Gluon Cubic Coupling Identity:**
    Because `(A₁ + A₂) × (A₃ + A₄)` is orthogonal to `F_lin = (A₁ + A₂) - (A₃ + A₄)`,
    and `A₁ × A₂` is orthogonal to `A₁ + A₂`, and `A₃ × A₄` is orthogonal to `A₃ + A₄`:
      `⟨F_lin, F_comm⟩ = ⟨A₁ + A₂, A₃ × A₄⟩ - ⟨A₃ + A₄, A₁ × A₂⟩`. -/
theorem vec3Dot_plaqLinearCurv_plaqCommCurv (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) :
    vec3Dot (plaqLinearCurv A₁ A₂ A₃ A₄) (plaqCommCurv A₁ A₂ A₃ A₄) =
      vec3Dot (A₁ + A₂) (vec3Cross A₃ A₄) - vec3Dot (A₃ + A₄) (vec3Cross A₁ A₂) := by
  unfold vec3Dot plaqLinearCurv plaqCommCurv su2Bracket vec3Cross
  simp only [Pi.add_apply]
  ring

lemma vec3Dot_plaqLinearCurv_crossSum (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) :
    vec3Dot (plaqLinearCurv A₁ A₂ A₃ A₄) (vec3Cross A₁ A₂ + vec3Cross A₃ A₄) =
      vec3Dot (plaqLinearCurv A₁ A₂ A₃ A₄) (plaqCommCurv A₁ A₂ A₃ A₄) := by
  unfold vec3Dot plaqLinearCurv plaqCommCurv su2Bracket vec3Cross
  simp only [Pi.add_apply]
  ring

/-- Sharp analytical cubic bound `|⟨F_lin, F_comm⟩| ≤ 4 ε³` (for ALL `ε ≥ 0`). -/
theorem abs_vec3Dot_plaqLinearCurv_plaqCommCurv_le {A₁ A₂ A₃ A₄ : Fin 3 → ℝ} {ε : ℝ}
    (h₁ : vec3Norm A₁ ≤ ε) (h₂ : vec3Norm A₂ ≤ ε)
    (h₃ : vec3Norm A₃ ≤ ε) (h₄ : vec3Norm A₄ ≤ ε) :
    |vec3Dot (plaqLinearCurv A₁ A₂ A₃ A₄) (plaqCommCurv A₁ A₂ A₃ A₄)| ≤ 4 * ε ^ 3 := by
  have hε : 0 ≤ ε := le_trans (vec3Norm_nonneg A₁) h₁
  rw [vec3Dot_plaqLinearCurv_plaqCommCurv]
  have hx : vec3Norm (A₁ + A₂) ≤ 2 * ε := by linarith [vec3Norm_add_le A₁ A₂]
  have hy : vec3Norm (A₃ + A₄) ≤ 2 * ε := by linarith [vec3Norm_add_le A₃ A₄]
  have hc12 : vec3Norm (vec3Cross A₁ A₂) ≤ ε ^ 2 := by
    calc
      vec3Norm (vec3Cross A₁ A₂) ≤ vec3Norm A₁ * vec3Norm A₂ := vec3Norm_cross_le A₁ A₂
      _ ≤ ε * ε := mul_le_mul h₁ h₂ (vec3Norm_nonneg A₂) hε
      _ = ε ^ 2 := by ring
  have hc34 : vec3Norm (vec3Cross A₃ A₄) ≤ ε ^ 2 := by
    calc
      vec3Norm (vec3Cross A₃ A₄) ≤ vec3Norm A₃ * vec3Norm A₄ := vec3Norm_cross_le A₃ A₄
      _ ≤ ε * ε := mul_le_mul h₃ h₄ (vec3Norm_nonneg A₄) hε
      _ = ε ^ 2 := by ring
  have ht1 : |vec3Dot (A₁ + A₂) (vec3Cross A₃ A₄)| ≤ 2 * ε ^ 3 := by
    calc
      |vec3Dot (A₁ + A₂) (vec3Cross A₃ A₄)|
          ≤ vec3Norm (A₁ + A₂) * vec3Norm (vec3Cross A₃ A₄) := abs_vec3Dot_le _ _
      _ ≤ (2 * ε) * ε ^ 2 := mul_le_mul hx hc34 (vec3Norm_nonneg _) (by positivity)
      _ = 2 * ε ^ 3 := by ring
  have ht2 : |vec3Dot (A₃ + A₄) (vec3Cross A₁ A₂)| ≤ 2 * ε ^ 3 := by
    calc
      |vec3Dot (A₃ + A₄) (vec3Cross A₁ A₂)|
          ≤ vec3Norm (A₃ + A₄) * vec3Norm (vec3Cross A₁ A₂) := abs_vec3Dot_le _ _
      _ ≤ (2 * ε) * ε ^ 2 := mul_le_mul hy hc12 (vec3Norm_nonneg _) (by positivity)
      _ = 2 * ε ^ 3 := by ring
  have hsub := abs_sub (vec3Dot (A₁ + A₂) (vec3Cross A₃ A₄)) (vec3Dot (A₃ + A₄) (vec3Cross A₁ A₂))
  linarith

/-- **Exact 4-Link Non-Abelian `SU(2)` BCH Vector-Part Expansion:**
    For `0 ≤ ε ≤ 1` and `‖Aᵢ‖ ≤ ε`:
      `vec3Norm (qVec (plaqHolonomy A₁ A₂ A₃ A₄).val - (plaqLinearCurv + plaqCommCurv)) ≤ (86 / 3) * ε ^ 3`. -/
theorem fourLink_bch_vec_remainder_bound {A₁ A₂ A₃ A₄ : Fin 3 → ℝ} {ε : ℝ}
    (h₁ : vec3Norm A₁ ≤ ε) (h₂ : vec3Norm A₂ ≤ ε)
    (h₃ : vec3Norm A₃ ≤ ε) (h₄ : vec3Norm A₄ ≤ ε)
    (hε1 : ε ≤ 1) :
    vec3Norm (qVec (plaqHolonomy A₁ A₂ A₃ A₄).val -
      (plaqLinearCurv A₁ A₂ A₃ A₄ + plaqCommCurv A₁ A₂ A₃ A₄)) ≤ (86 / 3 : ℝ) * ε ^ 3 := by
  have hε : 0 ≤ ε := le_trans (vec3Norm_nonneg A₁) h₁
  set p := su2Exp A₁ * su2Exp A₂
  set r := su2Exp A₄ * su2Exp A₃
  set a := 1 - p.val.re
  set b := 1 - r.val.re
  set x := A₁ + A₂
  set y := A₃ + A₄
  set c₁ := vec3Cross A₁ A₂
  set c₂ := vec3Cross A₃ A₄
  set δ_p := qVec p.val - twoLinkBCHVec A₁ A₂
  set δ_r := qVec r.val - twoLinkBCHVec A₄ A₃
  have hU : plaqHolonomy A₁ A₂ A₃ A₄ = p * r⁻¹ := plaqHolonomy_eq_mul_inv A₁ A₂ A₃ A₄
  rw [hU, S3.val_mul, S3.val_inv, q_mul_vec, q_star_re, q_star_vec]
  -- Algebraic identity decomposing the vector remainder into 5 controlled pieces
  have hp_eq : qVec p.val = x + c₁ + δ_p := by
    funext i
    simp only [δ_p, twoLinkBCHVec_eq, x, c₁, Pi.sub_apply, Pi.add_apply]
    ring
  have hr_eq : qVec r.val = y - c₂ + δ_r := by
    funext i
    have hanti := congrFun (vec3Cross_antisymm A₃ A₄) i
    simp only [Pi.neg_apply] at hanti
    simp only [δ_r, twoLinkBCHVec_eq, y, c₂, Pi.sub_apply, Pi.add_apply]
    rw [hanti]
    ring
  have hdecomp :
      (fun i => p.val.re * (-qVec r.val) i + r.val.re * qVec p.val i +
          vec3Cross (qVec p.val) (-qVec r.val) i) -
        (plaqLinearCurv A₁ A₂ A₃ A₄ + plaqCommCurv A₁ A₂ A₃ A₄) =
      ((((fun i => (-b) * qVec p.val i) + (fun i => a * qVec r.val i)) +
        (δ_p - δ_r)) +
        (-vec3Cross x (-c₂ + δ_r))) +
        (-vec3Cross (c₁ + δ_p) (qVec r.val)) := by
    rw [hp_eq, hr_eq]
    funext i
    fin_cases i <;>
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, plaqLinearCurv, plaqCommCurv,
        su2Bracket, vec3Cross, a, b, x, y, c₁, c₂]
      ring
  rw [hdecomp]
  -- Bounds on each ingredient
  have ha := twoLink_one_sub_re_bounds h₁ h₂
  have hb := twoLink_one_sub_re_bounds h₄ h₃
  have hqp : vec3Norm (qVec p.val) ≤ 3 * ε := by
    have h := twoLink_qVec_norm_le h₁ h₂
    nlinarith
  have hqr : vec3Norm (qVec r.val) ≤ 3 * ε := by
    have h := twoLink_qVec_norm_le h₄ h₃
    nlinarith
  have hδp : vec3Norm δ_p ≤ (5 / 3 : ℝ) * ε ^ 3 := by
    have h := twoLink_bch_vec_remainder_bound h₁ h₂
    have hε4 : ε ^ 4 ≤ ε ^ 3 := by
      have h3 : 0 ≤ ε ^ 3 := pow_nonneg hε 3
      nlinarith
    linarith
  have hδr : vec3Norm δ_r ≤ (5 / 3 : ℝ) * ε ^ 3 := by
    have h := twoLink_bch_vec_remainder_bound h₄ h₃
    have hε4 : ε ^ 4 ≤ ε ^ 3 := by
      have h3 : 0 ≤ ε ^ 3 := pow_nonneg hε 3
      nlinarith
    linarith
  have hx : vec3Norm x ≤ 2 * ε := by linarith [vec3Norm_add_le A₁ A₂]
  have hc1 : vec3Norm c₁ ≤ ε ^ 2 := by
    calc
      vec3Norm c₁ ≤ vec3Norm A₁ * vec3Norm A₂ := vec3Norm_cross_le A₁ A₂
      _ ≤ ε * ε := mul_le_mul h₁ h₂ (vec3Norm_nonneg A₂) hε
      _ = ε ^ 2 := by ring
  have hc2 : vec3Norm c₂ ≤ ε ^ 2 := by
    calc
      vec3Norm c₂ ≤ vec3Norm A₃ * vec3Norm A₄ := vec3Norm_cross_le A₃ A₄
      _ ≤ ε * ε := mul_le_mul h₃ h₄ (vec3Norm_nonneg A₄) hε
      _ = ε ^ 2 := by ring
  -- Term-by-term norm bounds
  have ht1 : vec3Norm (fun i => (-b) * qVec p.val i) ≤ 6 * ε ^ 3 := by
    rw [vec3Norm_smul, abs_neg, abs_of_nonneg hb.1]
    calc
      b * vec3Norm (qVec p.val) ≤ (2 * ε ^ 2) * (3 * ε) :=
        mul_le_mul hb.2 hqp (vec3Norm_nonneg _) (by positivity)
      _ = 6 * ε ^ 3 := by ring
  have ht2 : vec3Norm (fun i => a * qVec r.val i) ≤ 6 * ε ^ 3 := by
    rw [vec3Norm_smul, abs_of_nonneg ha.1]
    calc
      a * vec3Norm (qVec r.val) ≤ (2 * ε ^ 2) * (3 * ε) :=
        mul_le_mul ha.2 hqr (vec3Norm_nonneg _) (by positivity)
      _ = 6 * ε ^ 3 := by ring
  have ht3 : vec3Norm (δ_p - δ_r) ≤ (10 / 3 : ℝ) * ε ^ 3 := by
    linarith [vec3Norm_sub_le δ_p δ_r]
  have ht4 : vec3Norm (-vec3Cross x (-c₂ + δ_r)) ≤ (16 / 3 : ℝ) * ε ^ 3 := by
    rw [vec3Norm_neg]
    have hsub_n : vec3Norm (-c₂ + δ_r) ≤ (8 / 3 : ℝ) * ε ^ 2 := by
      have h := vec3Norm_add_le (-c₂) δ_r
      rw [vec3Norm_neg] at h
      have hε3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith
      linarith
    calc
      vec3Norm (vec3Cross x (-c₂ + δ_r)) ≤ vec3Norm x * vec3Norm (-c₂ + δ_r) :=
        vec3Norm_cross_le _ _
      _ ≤ (2 * ε) * ((8 / 3 : ℝ) * ε ^ 2) :=
        mul_le_mul hx hsub_n (vec3Norm_nonneg _) (by positivity)
      _ = (16 / 3 : ℝ) * ε ^ 3 := by ring
  have ht5 : vec3Norm (-vec3Cross (c₁ + δ_p) (qVec r.val)) ≤ 8 * ε ^ 3 := by
    rw [vec3Norm_neg]
    have hsum_n : vec3Norm (c₁ + δ_p) ≤ (8 / 3 : ℝ) * ε ^ 2 := by
      have h := vec3Norm_add_le c₁ δ_p
      have hε3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith
      linarith
    calc
      vec3Norm (vec3Cross (c₁ + δ_p) (qVec r.val))
          ≤ vec3Norm (c₁ + δ_p) * vec3Norm (qVec r.val) := vec3Norm_cross_le _ _
      _ ≤ ((8 / 3 : ℝ) * ε ^ 2) * (3 * ε) :=
        mul_le_mul hsum_n hqr (vec3Norm_nonneg _) (by positivity)
      _ = 8 * ε ^ 3 := by ring
  have htriA := vec3Norm_add_le
    ((((fun i => (-b) * qVec p.val i) + (fun i => a * qVec r.val i)) + (δ_p - δ_r)) +
      (-vec3Cross x (-c₂ + δ_r)))
    (-vec3Cross (c₁ + δ_p) (qVec r.val))
  have htriB := vec3Norm_add_le
    (((fun i => (-b) * qVec p.val i) + (fun i => a * qVec r.val i)) + (δ_p - δ_r))
    (-vec3Cross x (-c₂ + δ_r))
  have htriC := vec3Norm_add_le
    ((fun i => (-b) * qVec p.val i) + (fun i => a * qVec r.val i))
    (δ_p - δ_r)
  have htriD := vec3Norm_add_le
    (fun i => (-b) * qVec p.val i)
    (fun i => a * qVec r.val i)
  linarith

/-- Exact 4-link BCH remainder of `1 - halfTr U_p` around `(1 / 2) ‖F_lin‖²`. -/
noncomputable def plaqBCHRemainder (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) : ℝ :=
  (1 - halfTr (plaqHolonomy A₁ A₂ A₃ A₄)) -
    (1 / 2 : ℝ) * vec3NormSq (plaqLinearCurv A₁ A₂ A₃ A₄)

/-- Exact 4-link quartic remainder of `1 - halfTr U_p` after separating BOTH the quadratic
    term `(1 / 2) ‖F_lin‖²` and the exact 3-gluon cubic term `⟨F_lin, F_comm⟩`. -/
noncomputable def plaqQuarticRemainder (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) : ℝ :=
  (1 - halfTr (plaqHolonomy A₁ A₂ A₃ A₄)) -
    ((1 / 2 : ℝ) * vec3NormSq (plaqLinearCurv A₁ A₂ A₃ A₄) +
      vec3Dot (plaqLinearCurv A₁ A₂ A₃ A₄) (plaqCommCurv A₁ A₂ A₃ A₄))

lemma plaqBCHRemainder_eq (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) :
    plaqBCHRemainder A₁ A₂ A₃ A₄ =
      vec3Dot (plaqLinearCurv A₁ A₂ A₃ A₄) (plaqCommCurv A₁ A₂ A₃ A₄) +
        plaqQuarticRemainder A₁ A₂ A₃ A₄ := by
  unfold plaqBCHRemainder plaqQuarticRemainder
  ring

/-- **Exact Non-Perturbative 4-Link Quartic Remainder Bound (ALL `ε ≥ 0`):**
    For ALL `A₁, A₂, A₃, A₄ : Fin 3 → ℝ` and ALL `ε ≥ 0` (NO small-angle restriction!)
    with `vec3Norm Aᵢ ≤ ε`:
      `|1 - halfTr U_p - ((1 / 2) ‖F_lin‖² + ⟨F_lin, F_comm⟩)| ≤ (266 / 9) * ε ^ 4`. -/
theorem fourLink_plaq_quartic_remainder_bound {A₁ A₂ A₃ A₄ : Fin 3 → ℝ} {ε : ℝ}
    (h₁ : vec3Norm A₁ ≤ ε) (h₂ : vec3Norm A₂ ≤ ε)
    (h₃ : vec3Norm A₃ ≤ ε) (h₄ : vec3Norm A₄ ≤ ε) :
    |plaqQuarticRemainder A₁ A₂ A₃ A₄| ≤ (266 / 9 : ℝ) * ε ^ 4 := by
  have hε : 0 ≤ ε := le_trans (vec3Norm_nonneg A₁) h₁
  rcases le_total ε 1 with hε1 | h1ε
  · -- Small/moderate field regime `0 ≤ ε ≤ 1`: exact S³ distance decomposition
    set p := su2Exp A₁ * su2Exp A₂
    set r := su2Exp A₄ * su2Exp A₃
    set F := plaqLinearCurv A₁ A₂ A₃ A₄
    set C := vec3Cross A₁ A₂ + vec3Cross A₃ A₄
    set δ_p := qVec p.val - twoLinkBCHVec A₁ A₂
    set δ_r := qVec r.val - twoLinkBCHVec A₄ A₃
    set D := δ_p - δ_r
    have hU : plaqHolonomy A₁ A₂ A₃ A₄ = p * r⁻¹ := plaqHolonomy_eq_mul_inv A₁ A₂ A₃ A₄
    have hdiff : qVec p.val - qVec r.val = F + (C + D) := by
      funext i
      have hanti := congrFun (vec3Cross_antisymm A₃ A₄) i
      simp only [Pi.neg_apply] at hanti
      simp only [F, C, D, δ_p, δ_r, plaqLinearCurv, twoLinkBCHVec_eq, Pi.sub_apply, Pi.add_apply]
      rw [hanti]
      ring
    have hrem :
        plaqQuarticRemainder A₁ A₂ A₃ A₄ =
          (1 / 2 : ℝ) * (p.val.re - r.val.re) ^ 2 +
            vec3Dot F D + (1 / 2 : ℝ) * vec3NormSq (C + D) := by
      unfold plaqQuarticRemainder
      rw [hU, one_sub_halfTr_mul_inv, hdiff, vec3NormSq_add]
      have hdot_add : vec3Dot F (C + D) = vec3Dot F C + vec3Dot F D := by
        unfold vec3Dot
        simp only [Pi.add_apply]
        ring
      have hdot_C : vec3Dot F C = vec3Dot F (plaqCommCurv A₁ A₂ A₃ A₄) :=
        vec3Dot_plaqLinearCurv_crossSum A₁ A₂ A₃ A₄
      linarith
    rw [hrem]
    -- Bound (1/2) (p.re - r.re)^2 ≤ 2 ε^4
    have hp_re := twoLink_one_sub_re_bounds h₁ h₂
    have hr_re := twoLink_one_sub_re_bounds h₄ h₃
    have hre_abs : |p.val.re - r.val.re| ≤ 2 * ε ^ 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hterm1 : (1 / 2 : ℝ) * (p.val.re - r.val.re) ^ 2 ≤ 2 * ε ^ 4 := by
      have hsq : (p.val.re - r.val.re) ^ 2 ≤ (2 * ε ^ 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hre_abs 2
      linarith
    -- Bound |⟨F, D⟩| ≤ (40 / 3) ε^4
    have hF : vec3Norm F ≤ 4 * ε := plaqLinearCurv_norm_le h₁ h₂ h₃ h₄
    have hδp : vec3Norm δ_p ≤ (5 / 3 : ℝ) * ε ^ 3 := by
      have h := twoLink_bch_vec_remainder_bound h₁ h₂
      have hε4 : ε ^ 4 ≤ ε ^ 3 := by
        have h3 : 0 ≤ ε ^ 3 := pow_nonneg hε 3
        nlinarith
      linarith
    have hδr : vec3Norm δ_r ≤ (5 / 3 : ℝ) * ε ^ 3 := by
      have h := twoLink_bch_vec_remainder_bound h₄ h₃
      have hε4 : ε ^ 4 ≤ ε ^ 3 := by
        have h3 : 0 ≤ ε ^ 3 := pow_nonneg hε 3
        nlinarith
      linarith
    have hD : vec3Norm D ≤ (10 / 3 : ℝ) * ε ^ 3 := by
      linarith [vec3Norm_sub_le δ_p δ_r]
    have hterm2 : |vec3Dot F D| ≤ (40 / 3 : ℝ) * ε ^ 4 := by
      calc
        |vec3Dot F D| ≤ vec3Norm F * vec3Norm D := abs_vec3Dot_le F D
        _ ≤ (4 * ε) * ((10 / 3 : ℝ) * ε ^ 3) :=
          mul_le_mul hF hD (vec3Norm_nonneg D) (by positivity)
        _ = (40 / 3 : ℝ) * ε ^ 4 := by ring
    -- Bound (1/2) ‖C + D‖^2 ≤ (128 / 9) ε^4
    have hC : vec3Norm C ≤ 2 * ε ^ 2 := by
      have hc12 : vec3Norm (vec3Cross A₁ A₂) ≤ ε ^ 2 := by
        calc
          vec3Norm (vec3Cross A₁ A₂) ≤ vec3Norm A₁ * vec3Norm A₂ := vec3Norm_cross_le A₁ A₂
          _ ≤ ε * ε := mul_le_mul h₁ h₂ (vec3Norm_nonneg A₂) hε
          _ = ε ^ 2 := by ring
      have hc34 : vec3Norm (vec3Cross A₃ A₄) ≤ ε ^ 2 := by
        calc
          vec3Norm (vec3Cross A₃ A₄) ≤ vec3Norm A₃ * vec3Norm A₄ := vec3Norm_cross_le A₃ A₄
          _ ≤ ε * ε := mul_le_mul h₃ h₄ (vec3Norm_nonneg A₄) hε
          _ = ε ^ 2 := by ring
      linarith [vec3Norm_add_le (vec3Cross A₁ A₂) (vec3Cross A₃ A₄)]
    have hCD : vec3Norm (C + D) ≤ (16 / 3 : ℝ) * ε ^ 2 := by
      have hε3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith
      linarith [vec3Norm_add_le C D]
    have hterm3 : (1 / 2 : ℝ) * vec3NormSq (C + D) ≤ (128 / 9 : ℝ) * ε ^ 4 := by
      rw [← vec3Norm_sq]
      have hsq : (vec3Norm (C + D)) ^ 2 ≤ ((16 / 3 : ℝ) * ε ^ 2) ^ 2 :=
        pow_le_pow_left₀ (vec3Norm_nonneg _) hCD 2
      linarith
    have hnn1 : 0 ≤ (1 / 2 : ℝ) * (p.val.re - r.val.re) ^ 2 := by positivity
    have hnn3 : 0 ≤ (1 / 2 : ℝ) * vec3NormSq (C + D) :=
      mul_nonneg (by norm_num) (vec3NormSq_nonneg _)
    have habs1 : |(1 / 2 : ℝ) * (p.val.re - r.val.re) ^ 2 + vec3Dot F D +
        (1 / 2 : ℝ) * vec3NormSq (C + D)| ≤
        |(1 / 2 : ℝ) * (p.val.re - r.val.re) ^ 2 + vec3Dot F D| +
        |(1 / 2 : ℝ) * vec3NormSq (C + D)| := abs_add_le _ _
    have habs2 : |(1 / 2 : ℝ) * (p.val.re - r.val.re) ^ 2 + vec3Dot F D| ≤
        |(1 / 2 : ℝ) * (p.val.re - r.val.re) ^ 2| + |vec3Dot F D| := abs_add_le _ _
    rw [abs_of_nonneg hnn1] at habs2
    rw [abs_of_nonneg hnn3] at habs1
    linarith
  · -- Large field regime `1 ≤ ε`: direct S³ compactness bound `0 ≤ 1 - halfTr U_p ≤ 2`
    unfold plaqQuarticRemainder
    have hU0 := one_sub_halfTr_nonneg (plaqHolonomy A₁ A₂ A₃ A₄)
    have hU2 := one_sub_halfTr_le_two (plaqHolonomy A₁ A₂ A₃ A₄)
    have hF : vec3Norm (plaqLinearCurv A₁ A₂ A₃ A₄) ≤ 4 * ε :=
      plaqLinearCurv_norm_le h₁ h₂ h₃ h₄
    have hFsq : (1 / 2 : ℝ) * vec3NormSq (plaqLinearCurv A₁ A₂ A₃ A₄) ≤ 8 * ε ^ 2 := by
      rw [← vec3Norm_sq]
      have hsq : (vec3Norm (plaqLinearCurv A₁ A₂ A₃ A₄)) ^ 2 ≤ (4 * ε) ^ 2 :=
        pow_le_pow_left₀ (vec3Norm_nonneg _) hF 2
      linarith
    have hFnn : 0 ≤ (1 / 2 : ℝ) * vec3NormSq (plaqLinearCurv A₁ A₂ A₃ A₄) :=
      mul_nonneg (by norm_num) (vec3NormSq_nonneg _)
    have hcub := abs_vec3Dot_plaqLinearCurv_plaqCommCurv_le h₁ h₂ h₃ h₄
    have h1_le_e2 : 1 ≤ ε ^ 2 := by nlinarith
    have h1_le_e4 : 1 ≤ ε ^ 4 := by nlinarith
    have he2_le_e4 : ε ^ 2 ≤ ε ^ 4 := by nlinarith
    have he3_le_e4 : ε ^ 3 ≤ ε ^ 4 := by
      have h3 : 0 ≤ ε ^ 3 := pow_nonneg hε 3
      nlinarith
    rw [abs_le]
    have hcub_bounds := abs_le.mp hcub
    constructor <;> linarith

/-- **Exact Non-Perturbative 4-Link `SU(2)` BCH Plaquette Scalar-Part Remainder Bound (ALL `ε ≥ 0`):**
    For ALL `A₁, A₂, A₃, A₄ : Fin 3 → ℝ` and ALL `ε ≥ 0` with `vec3Norm Aᵢ ≤ ε`:
      `|1 - halfTr (plaqHolonomy A₁ A₂ A₃ A₄) - (1 / 2) * vec3NormSq (plaqLinearCurv A₁ A₂ A₃ A₄)|`
        `≤ 4 * ε ^ 3 + (266 / 9) * ε ^ 4`. -/
theorem fourLink_plaq_bch_remainder_bound {A₁ A₂ A₃ A₄ : Fin 3 → ℝ} {ε : ℝ}
    (h₁ : vec3Norm A₁ ≤ ε) (h₂ : vec3Norm A₂ ≤ ε)
    (h₃ : vec3Norm A₃ ≤ ε) (h₄ : vec3Norm A₄ ≤ ε) :
    |plaqBCHRemainder A₁ A₂ A₃ A₄| ≤ 4 * ε ^ 3 + (266 / 9 : ℝ) * ε ^ 4 := by
  rw [plaqBCHRemainder_eq]
  have habs := abs_add_le
    (vec3Dot (plaqLinearCurv A₁ A₂ A₃ A₄) (plaqCommCurv A₁ A₂ A₃ A₄))
    (plaqQuarticRemainder A₁ A₂ A₃ A₄)
  have h3 := abs_vec3Dot_plaqLinearCurv_plaqCommCurv_le h₁ h₂ h₃ h₄
  have h4 := fourLink_plaq_quartic_remainder_bound h₁ h₂ h₃ h₄
  linarith

end FourLinkPlaquetteBCH

-- ============================================================================
-- Section 5: Exact Small-Field Scaling A_i = g B_i & All-Scale RG Summability
--            Closure for WilsonSmallFieldTwoLoopRGBridge
-- ============================================================================

section SmallFieldScalingAndRGClosure

/-- Exact scaled 4-link non-Abelian `SU(2)` Wilson plaquette action at coupling `g` (`β = 4 / g²`)
    for link Lie-algebra fields `Aᵢ = g Bᵢ`:
      `S_W^{(4)}(g; B₁, B₂, B₃, B₄) = (4 / g²) · (1 - halfTr (plaqHolonomy (g B₁) (g B₂) (g B₃) (g B₄)))`. -/
noncomputable def wilsonFourLinkPlaqActionScaled (g : ℝ)
    (B₁ B₂ B₃ B₄ : Fin 3 → ℝ) : ℝ :=
  (4 / g ^ 2) *
    (1 - halfTr (plaqHolonomy (fun i => g * B₁ i) (fun i => g * B₂ i)
      (fun i => g * B₃ i) (fun i => g * B₄ i)))

private lemma plaqLinearCurv_smul (g : ℝ) (B₁ B₂ B₃ B₄ : Fin 3 → ℝ) :
    plaqLinearCurv (fun i => g * B₁ i) (fun i => g * B₂ i)
      (fun i => g * B₃ i) (fun i => g * B₄ i) =
      fun i => g * plaqLinearCurv B₁ B₂ B₃ B₄ i := by
  funext i
  unfold plaqLinearCurv
  ring

private lemma plaqCommCurv_smul (g : ℝ) (B₁ B₂ B₃ B₄ : Fin 3 → ℝ) :
    plaqCommCurv (fun i => g * B₁ i) (fun i => g * B₂ i)
      (fun i => g * B₃ i) (fun i => g * B₄ i) =
      fun i => g ^ 2 * plaqCommCurv B₁ B₂ B₃ B₄ i := by
  funext i
  fin_cases i <;> simp [plaqCommCurv, su2Bracket, vec3Cross] <;> ring

/-- **Exact Small-Field Scaling of the 4-Link `SU(2)` Wilson Plaquette Action (Cubic + Quartic):**
    For ALL `g > 0` and ALL `B₁, B₂, B₃, B₄ : Fin 3 → ℝ` with `vec3Norm Bᵢ ≤ M`:
      `|wilsonFourLinkPlaqActionScaled g B₁ B₂ B₃ B₄ - gaussianPlaqAction (plaqLinearCurv B₁ B₂ B₃ B₄)|`
        `≤ 16 * g * M ^ 3 + (1064 / 9) * g ^ 2 * M ^ 4`.
    Directly discharges the 4-link BCH curvature expansion gap left open in
    `WilsonSmallFieldTwoLoopRGBridge.lean`. -/
theorem wilsonFourLinkPlaqActionScaled_bch_bound {g M : ℝ} (hg : 0 < g)
    {B₁ B₂ B₃ B₄ : Fin 3 → ℝ}
    (h₁ : vec3Norm B₁ ≤ M) (h₂ : vec3Norm B₂ ≤ M)
    (h₃ : vec3Norm B₃ ≤ M) (h₄ : vec3Norm B₄ ≤ M) :
    |wilsonFourLinkPlaqActionScaled g B₁ B₂ B₃ B₄ -
      gaussianPlaqAction (plaqLinearCurv B₁ B₂ B₃ B₄)| ≤
      16 * g * M ^ 3 + (1064 / 9 : ℝ) * g ^ 2 * M ^ 4 := by
  have h1' : vec3Norm (fun i => g * B₁ i) ≤ g * M := by
    rw [vec3Norm_smul_of_nonneg hg.le]
    exact mul_le_mul_of_nonneg_left h₁ hg.le
  have h2' : vec3Norm (fun i => g * B₂ i) ≤ g * M := by
    rw [vec3Norm_smul_of_nonneg hg.le]
    exact mul_le_mul_of_nonneg_left h₂ hg.le
  have h3' : vec3Norm (fun i => g * B₃ i) ≤ g * M := by
    rw [vec3Norm_smul_of_nonneg hg.le]
    exact mul_le_mul_of_nonneg_left h₃ hg.le
  have h4' : vec3Norm (fun i => g * B₄ i) ≤ g * M := by
    rw [vec3Norm_smul_of_nonneg hg.le]
    exact mul_le_mul_of_nonneg_left h₄ hg.le
  have hbase := fourLink_plaq_bch_remainder_bound h1' h2' h3' h4'
  have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  have hid :
      wilsonFourLinkPlaqActionScaled g B₁ B₂ B₃ B₄ -
        gaussianPlaqAction (plaqLinearCurv B₁ B₂ B₃ B₄) =
      (4 / g ^ 2) * plaqBCHRemainder (fun i => g * B₁ i) (fun i => g * B₂ i)
        (fun i => g * B₃ i) (fun i => g * B₄ i) := by
    unfold wilsonFourLinkPlaqActionScaled gaussianPlaqAction plaqBCHRemainder
    rw [plaqLinearCurv_smul, vec3NormSq_smul]
    field_simp [hg2]
    ring
  rw [hid, abs_mul, abs_of_pos (by positivity : 0 < 4 / g ^ 2)]
  calc
    (4 / g ^ 2) * |plaqBCHRemainder (fun i => g * B₁ i) (fun i => g * B₂ i)
        (fun i => g * B₃ i) (fun i => g * B₄ i)|
        ≤ (4 / g ^ 2) * (4 * (g * M) ^ 3 + (266 / 9 : ℝ) * (g * M) ^ 4) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = 16 * g * M ^ 3 + (1064 / 9 : ℝ) * g ^ 2 * M ^ 4 := by
      field_simp [hg2]
      ring

/-- **Exact Small-Field Scaling Separating the 3-Gluon Cubic Vertex (Pure `O(g² M⁴)` Quartic Remainder):**
    For ALL `g > 0` and ALL `B₁, B₂, B₃, B₄ : Fin 3 → ℝ` with `vec3Norm Bᵢ ≤ M`:
      `|wilsonFourLinkPlaqActionScaled g B₁ B₂ B₃ B₄ - (2 ‖d B_p‖² + 4 g ⟨d B_p, F_comm(B)⟩)|`
        `≤ (1064 / 9) * g ^ 2 * M ^ 4`. -/
theorem wilsonFourLinkPlaqActionScaled_cubic_quartic_bound {g M : ℝ} (hg : 0 < g)
    {B₁ B₂ B₃ B₄ : Fin 3 → ℝ}
    (h₁ : vec3Norm B₁ ≤ M) (h₂ : vec3Norm B₂ ≤ M)
    (h₃ : vec3Norm B₃ ≤ M) (h₄ : vec3Norm B₄ ≤ M) :
    |wilsonFourLinkPlaqActionScaled g B₁ B₂ B₃ B₄ -
      (gaussianPlaqAction (plaqLinearCurv B₁ B₂ B₃ B₄) +
        4 * g * vec3Dot (plaqLinearCurv B₁ B₂ B₃ B₄) (plaqCommCurv B₁ B₂ B₃ B₄))| ≤
      (1064 / 9 : ℝ) * g ^ 2 * M ^ 4 := by
  have h1' : vec3Norm (fun i => g * B₁ i) ≤ g * M := by
    rw [vec3Norm_smul_of_nonneg hg.le]
    exact mul_le_mul_of_nonneg_left h₁ hg.le
  have h2' : vec3Norm (fun i => g * B₂ i) ≤ g * M := by
    rw [vec3Norm_smul_of_nonneg hg.le]
    exact mul_le_mul_of_nonneg_left h₂ hg.le
  have h3' : vec3Norm (fun i => g * B₃ i) ≤ g * M := by
    rw [vec3Norm_smul_of_nonneg hg.le]
    exact mul_le_mul_of_nonneg_left h₃ hg.le
  have h4' : vec3Norm (fun i => g * B₄ i) ≤ g * M := by
    rw [vec3Norm_smul_of_nonneg hg.le]
    exact mul_le_mul_of_nonneg_left h₄ hg.le
  have hbase := fourLink_plaq_quartic_remainder_bound h1' h2' h3' h4'
  have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  have hdot_smul :
      vec3Dot (fun i => g * plaqLinearCurv B₁ B₂ B₃ B₄ i)
        (fun i => g ^ 2 * plaqCommCurv B₁ B₂ B₃ B₄ i) =
      g ^ 3 * vec3Dot (plaqLinearCurv B₁ B₂ B₃ B₄) (plaqCommCurv B₁ B₂ B₃ B₄) := by
    unfold vec3Dot
    ring
  have hid :
      wilsonFourLinkPlaqActionScaled g B₁ B₂ B₃ B₄ -
        (gaussianPlaqAction (plaqLinearCurv B₁ B₂ B₃ B₄) +
          4 * g * vec3Dot (plaqLinearCurv B₁ B₂ B₃ B₄) (plaqCommCurv B₁ B₂ B₃ B₄)) =
      (4 / g ^ 2) * plaqQuarticRemainder (fun i => g * B₁ i) (fun i => g * B₂ i)
        (fun i => g * B₃ i) (fun i => g * B₄ i) := by
    unfold wilsonFourLinkPlaqActionScaled gaussianPlaqAction plaqQuarticRemainder
    rw [plaqLinearCurv_smul, plaqCommCurv_smul, vec3NormSq_smul, hdot_smul]
    field_simp [hg2]
    ring
  rw [hid, abs_mul, abs_of_pos (by positivity : 0 < 4 / g ^ 2)]
  calc
    (4 / g ^ 2) * |plaqQuarticRemainder (fun i => g * B₁ i) (fun i => g * B₂ i)
        (fun i => g * B₃ i) (fun i => g * B₄ i)|
        ≤ (4 / g ^ 2) * ((266 / 9 : ℝ) * (g * M) ^ 4) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = (1064 / 9 : ℝ) * g ^ 2 * M ^ 4 := by
      field_simp [hg2]
      ring

private lemma gSq_le_g0Sq {b₀ g₀Sq : ℝ} (hb : 0 < b₀) (hg : 0 < g₀Sq) (k : ℕ) :
    gSq b₀ g₀Sq k ≤ g₀Sq := by
  unfold gSq
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hden : 1 ≤ 1 + 2 * b₀ * Real.log 2 * g₀Sq * (k : ℝ) := by
    have : 0 ≤ 2 * b₀ * Real.log 2 * g₀Sq * (k : ℝ) := by positivity
    linarith
  exact div_le_self hg.le hden

/-- **All-Scale RG Summability of the 4-Link Quartic Remainder (Balaban Small-Field Cutoff):**
    Under the exact Balaban small-field fluctuation bound `M k ^ 2 ≤ C_sf * √(gSq (ymBeta0 2) g₀Sq k)`
    (matching `WilsonSmallFieldTwoLoopRGBridge.summable_wilson_small_field_two_loop`),
    the 4-link quartic remainder (after separating the 3-gluon cubic vertex) is bounded by
    `((1064 / 9) * C_sf ^ 2) * (gSq (ymBeta0 2) g₀Sq k) ^ 2` and is `Summable` across ALL
    RG scales `k : ℕ`. -/
theorem summable_fourLink_quartic_remainder_small_field
    {g₀Sq C_sf : ℝ} (hg : 0 < g₀Sq)
    (B₁ B₂ B₃ B₄ : ℕ → Fin 3 → ℝ) (M : ℕ → ℝ)
    (h₁ : ∀ k, vec3Norm (B₁ k) ≤ M k) (h₂ : ∀ k, vec3Norm (B₂ k) ≤ M k)
    (h₃ : ∀ k, vec3Norm (B₃ k) ≤ M k) (h₄ : ∀ k, vec3Norm (B₄ k) ≤ M k)
    (hsf : ∀ k : ℕ, (M k) ^ 2 ≤ C_sf * Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) :
    Summable (fun k : ℕ =>
      |wilsonFourLinkPlaqActionScaled (Real.sqrt (gSq (ymBeta0 2) g₀Sq k))
          (B₁ k) (B₂ k) (B₃ k) (B₄ k) -
        (gaussianPlaqAction (plaqLinearCurv (B₁ k) (B₂ k) (B₃ k) (B₄ k)) +
          4 * Real.sqrt (gSq (ymBeta0 2) g₀Sq k) *
            vec3Dot (plaqLinearCurv (B₁ k) (B₂ k) (B₃ k) (B₄ k))
              (plaqCommCurv (B₁ k) (B₂ k) (B₃ k) (B₄ k)))|) := by
  have hdom : Summable (fun k : ℕ =>
      ((1064 / 9 : ℝ) * C_sf ^ 2) * (gSq (ymBeta0 2) g₀Sq k) ^ 2) :=
    (summable_gSq_sq ymBeta0_two_pos hg).mul_left ((1064 / 9 : ℝ) * C_sf ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hdom
  have hgk_pos : 0 < gSq (ymBeta0 2) g₀Sq k := gSq_pos ymBeta0_two_pos hg k
  have hsqrt_pos : 0 < Real.sqrt (gSq (ymBeta0 2) g₀Sq k) := Real.sqrt_pos.mpr hgk_pos
  have hbase := wilsonFourLinkPlaqActionScaled_cubic_quartic_bound hsqrt_pos
    (h₁ k) (h₂ k) (h₃ k) (h₄ k)
  have hsq_sqrt : (Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) ^ 2 = gSq (ymBeta0 2) g₀Sq k :=
    Real.sq_sqrt hgk_pos.le
  have hM4 : (M k) ^ 4 ≤ C_sf ^ 2 * gSq (ymBeta0 2) g₀Sq k := by
    have hpow := pow_le_pow_left₀ (sq_nonneg (M k)) (hsf k) 2
    rw [mul_pow, hsq_sqrt] at hpow
    calc
      (M k) ^ 4 = ((M k) ^ 2) ^ 2 := by ring
      _ ≤ C_sf ^ 2 * gSq (ymBeta0 2) g₀Sq k := hpow
  have hcoef_nn : 0 ≤ (1064 / 9 : ℝ) * gSq (ymBeta0 2) g₀Sq k := by positivity
  calc
    |wilsonFourLinkPlaqActionScaled (Real.sqrt (gSq (ymBeta0 2) g₀Sq k))
        (B₁ k) (B₂ k) (B₃ k) (B₄ k) -
      (gaussianPlaqAction (plaqLinearCurv (B₁ k) (B₂ k) (B₃ k) (B₄ k)) +
        4 * Real.sqrt (gSq (ymBeta0 2) g₀Sq k) *
          vec3Dot (plaqLinearCurv (B₁ k) (B₂ k) (B₃ k) (B₄ k))
            (plaqCommCurv (B₁ k) (B₂ k) (B₃ k) (B₄ k)))|
        ≤ (1064 / 9 : ℝ) * (Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) ^ 2 * (M k) ^ 4 := hbase
    _ = ((1064 / 9 : ℝ) * gSq (ymBeta0 2) g₀Sq k) * (M k) ^ 4 := by rw [hsq_sqrt]
    _ ≤ ((1064 / 9 : ℝ) * gSq (ymBeta0 2) g₀Sq k) * (C_sf ^ 2 * gSq (ymBeta0 2) g₀Sq k) :=
      mul_le_mul_of_nonneg_left hM4 hcoef_nn
    _ = ((1064 / 9 : ℝ) * C_sf ^ 2) * (gSq (ymBeta0 2) g₀Sq k) ^ 2 := by ring

/-- **All-Scale RG Summability of the Full 4-Link BCH Remainder (Strong Small-Field Cutoff):**
    Under the link-field bound `M k ≤ C_B * √(gSq (ymBeta0 2) g₀Sq k)` (i.e. `‖Aᵢ‖ ≤ C_B g_k²`),
    the FULL 4-link BCH remainder `|wilsonFourLinkPlaqActionScaled g_k B - 2 ‖d B_p‖²|`
    (including both cubic and quartic terms) is bounded by
    `(16 * C_B ^ 3 + (1064 / 9) * C_B ^ 4 * g₀Sq) * (gSq (ymBeta0 2) g₀Sq k) ^ 2`
    and is `Summable` across ALL RG scales `k : ℕ`. -/
theorem summable_fourLink_bch_remainder_small_field
    {g₀Sq C_B : ℝ} (hg : 0 < g₀Sq)
    (B₁ B₂ B₃ B₄ : ℕ → Fin 3 → ℝ) (M : ℕ → ℝ)
    (h₁ : ∀ k, vec3Norm (B₁ k) ≤ M k) (h₂ : ∀ k, vec3Norm (B₂ k) ≤ M k)
    (h₃ : ∀ k, vec3Norm (B₃ k) ≤ M k) (h₄ : ∀ k, vec3Norm (B₄ k) ≤ M k)
    (hsf : ∀ k : ℕ, M k ≤ C_B * Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) :
    Summable (fun k : ℕ =>
      |wilsonFourLinkPlaqActionScaled (Real.sqrt (gSq (ymBeta0 2) g₀Sq k))
          (B₁ k) (B₂ k) (B₃ k) (B₄ k) -
        gaussianPlaqAction (plaqLinearCurv (B₁ k) (B₂ k) (B₃ k) (B₄ k))|) := by
  set C_tot := 16 * C_B ^ 3 + (1064 / 9 : ℝ) * C_B ^ 4 * g₀Sq
  have hdom : Summable (fun k : ℕ => C_tot * (gSq (ymBeta0 2) g₀Sq k) ^ 2) :=
    (summable_gSq_sq ymBeta0_two_pos hg).mul_left C_tot
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hdom
  have hgk_pos : 0 < gSq (ymBeta0 2) g₀Sq k := gSq_pos ymBeta0_two_pos hg k
  have hsqrt_pos : 0 < Real.sqrt (gSq (ymBeta0 2) g₀Sq k) := Real.sqrt_pos.mpr hgk_pos
  have hM_nn : 0 ≤ M k := le_trans (vec3Norm_nonneg (B₁ k)) (h₁ k)
  have hbase := wilsonFourLinkPlaqActionScaled_bch_bound hsqrt_pos
    (h₁ k) (h₂ k) (h₃ k) (h₄ k)
  have hsq_sqrt : (Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) ^ 2 = gSq (ymBeta0 2) g₀Sq k :=
    Real.sq_sqrt hgk_pos.le
  have hM3 : (M k) ^ 3 ≤ C_B ^ 3 * (Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) ^ 3 := by
    have hpow := pow_le_pow_left₀ hM_nn (hsf k) 3
    rw [mul_pow] at hpow
    exact hpow
  have hM4 : (M k) ^ 4 ≤ C_B ^ 4 * (gSq (ymBeta0 2) g₀Sq k) ^ 2 := by
    have hpow := pow_le_pow_left₀ hM_nn (hsf k) 4
    rw [mul_pow] at hpow
    have h4 : (Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) ^ 4 = (gSq (ymBeta0 2) g₀Sq k) ^ 2 := by
      calc
        (Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) ^ 4 =
            ((Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) ^ 2) ^ 2 := by ring
        _ = (gSq (ymBeta0 2) g₀Sq k) ^ 2 := by rw [hsq_sqrt]
    rw [h4] at hpow
    exact hpow
  have ht3 :
      16 * Real.sqrt (gSq (ymBeta0 2) g₀Sq k) * (M k) ^ 3 ≤
        16 * C_B ^ 3 * (gSq (ymBeta0 2) g₀Sq k) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hM3 (by positivity : 0 ≤ 16 * Real.sqrt (gSq (ymBeta0 2) g₀Sq k))
    have h4 : Real.sqrt (gSq (ymBeta0 2) g₀Sq k) * (Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) ^ 3 =
        (gSq (ymBeta0 2) g₀Sq k) ^ 2 := by
      calc
        Real.sqrt (gSq (ymBeta0 2) g₀Sq k) * (Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) ^ 3 =
            ((Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) ^ 2) ^ 2 := by ring
        _ = (gSq (ymBeta0 2) g₀Sq k) ^ 2 := by rw [hsq_sqrt]
    calc
      16 * Real.sqrt (gSq (ymBeta0 2) g₀Sq k) * (M k) ^ 3
          ≤ 16 * Real.sqrt (gSq (ymBeta0 2) g₀Sq k) *
              (C_B ^ 3 * (Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) ^ 3) := hmul
      _ = 16 * C_B ^ 3 * (Real.sqrt (gSq (ymBeta0 2) g₀Sq k) *
            (Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) ^ 3) := by ring
      _ = 16 * C_B ^ 3 * (gSq (ymBeta0 2) g₀Sq k) ^ 2 := by rw [h4]
  have ht4 :
      (1064 / 9 : ℝ) * (Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) ^ 2 * (M k) ^ 4 ≤
        (1064 / 9 : ℝ) * C_B ^ 4 * g₀Sq * (gSq (ymBeta0 2) g₀Sq k) ^ 2 := by
    rw [hsq_sqrt]
    have hgk_le : gSq (ymBeta0 2) g₀Sq k ≤ g₀Sq := gSq_le_g0Sq ymBeta0_two_pos hg k
    calc
      (1064 / 9 : ℝ) * gSq (ymBeta0 2) g₀Sq k * (M k) ^ 4
          ≤ (1064 / 9 : ℝ) * gSq (ymBeta0 2) g₀Sq k * (C_B ^ 4 * (gSq (ymBeta0 2) g₀Sq k) ^ 2) :=
        mul_le_mul_of_nonneg_left hM4 (by positivity)
      _ = (1064 / 9 : ℝ) * C_B ^ 4 * gSq (ymBeta0 2) g₀Sq k * (gSq (ymBeta0 2) g₀Sq k) ^ 2 := by ring
      _ ≤ (1064 / 9 : ℝ) * C_B ^ 4 * g₀Sq * (gSq (ymBeta0 2) g₀Sq k) ^ 2 := by
        have hnn : 0 ≤ (1064 / 9 : ℝ) * C_B ^ 4 * (gSq (ymBeta0 2) g₀Sq k) ^ 2 := by positivity
        nlinarith
  have hsum :
      16 * C_B ^ 3 * (gSq (ymBeta0 2) g₀Sq k) ^ 2 +
        (1064 / 9 : ℝ) * C_B ^ 4 * g₀Sq * (gSq (ymBeta0 2) g₀Sq k) ^ 2 =
      C_tot * (gSq (ymBeta0 2) g₀Sq k) ^ 2 := by
    simp only [C_tot]
    ring
  linarith

end SmallFieldScalingAndRGClosure

-- ============================================================================
-- Axiom Audit
-- ============================================================================

#print axioms pureIm_commutator
#print axioms one_sub_halfTr_mul_inv
#print axioms su2Exp_neg
#print axioms twoLink_bch_vec_remainder_bound
#print axioms plaqCommCurv_norm_le
#print axioms vec3Dot_plaqLinearCurv_plaqCommCurv
#print axioms abs_vec3Dot_plaqLinearCurv_plaqCommCurv_le
#print axioms fourLink_bch_vec_remainder_bound
#print axioms fourLink_plaq_quartic_remainder_bound
#print axioms fourLink_plaq_bch_remainder_bound
#print axioms wilsonFourLinkPlaqActionScaled_bch_bound
#print axioms wilsonFourLinkPlaqActionScaled_cubic_quartic_bound
#print axioms summable_fourLink_quartic_remainder_small_field
#print axioms summable_fourLink_bch_remainder_small_field

end MathIR.YM.SU2FourLinkBCHCurvatureBridge
