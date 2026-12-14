/-
  MathIR/YM/SU2TiltedS3CovarianceMatrixBridge.lean
  ------------------------------------------------
  Exact `4 × 4` Tilted `S³` Covariance-Matrix Diagonalization, Spectral Ceiling `≤ 1/4`,
  Weak-Coupling Self-Shielding `≤ 3 / (2 ‖W‖)`, and `S³`-Geometry Fluctuation-Response
  Mean-Value Bound on `canonicalHaarSU2`
  (`leanprover/lean4:v4.32.0`, targeted Mathlib submodules, zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Directive (Categories C & D — Priorities A, B & C):
  Reuses `SU2PhysicalWilsonMeasure` (`SU2`, `canonicalHaarSU2`,
  `isMulRightInvariant_canonicalHaarSU2`, `halfTr`, `polarUnit`, `su2_staple_polar`,
  `coord`, `iSU2`, `jSU2`), `SU2CanonicalHaarWeylUnificationBridge`
  (`hasWeylSemicircleLaw_canonicalHaarSU2`, `canonicalHaarSU2_tilted_eq_s3Weight`), and
  `SU2FluctuationDobrushinImprovementBridge` (`s3Mean`, `s3Var`, `s3Var_le_one_fourth`,
  `s3Var_le_three_halves_div`, `s3Mean_lt_one`, `s3Mean_nonneg`, `s3Var_sd_identity`,
  `s3Var_neg`, `hasDerivAt_gibbsExpect_linear_cross`).

  What IS formally proved in this module:
    1. **Tilted Canonical Haar Measure on `SU(2) ≅ S³` & Conjugation Symmetry (Section 1):**
       - Defines `tiltedZ W`, `tiltedExpect W f`, and `tiltedVar W f` on `canonicalHaarSU2`
         for any quaternion staple tilt `W : Quaternion ℝ`, and bridges them directly to
         `PhysicalSixStapleMarginal.gibbsZ` / `gibbsExpect` / `gibbsVariance`.
       - Proves bi-invariant conjugation invariance `integral_conj_canonicalHaarSU2` and
         `tiltedExpect_axis_conj` for axis-aligned tilts `W = (z : Quaternion ℝ)`.
       - Uses the three explicit unit quaternions `iSU2`, `jSU2`, and
         `cycSU2 = (1 + i + j + k) / 2` to prove (without 3D spherical coordinates):
         * vanishing imaginary means `tiltedExpect_axis_imI/J/K_zero`;
         * vanishing of all 6 off-diagonal second moments (`tiltedExpect_axis_cross_zero`);
         * exact transverse isotropy `tiltedExpect_axis_im_sq_eq`:
           `E_z[imI²] = E_z[imJ²] = E_z[imK²] = (1 / 3) * (1 - E_z[re²])`.
    2. **Exact Longitudinal & Transverse Eigenvalues + Chebyshev Association (Section 2):**
       - Proves `tiltedVar_axis_re_eq_s3Var : tiltedVar (z : Quaternion ℝ) halfTr = s3Var z`.
       - Proves `s3SecondMoment_ge_one_fourth : 1 / 4 ≤ s3Moment z 2 / s3Moment z 0` for ALL
         `z : ℝ` via the pointwise nonnegative Chebyshev association identity
         `(x² - 1/4) * (cosh(z x) - cosh(z/2)) ≥ 0` on `[-1, 1]`.
       - Deduces the exact transverse eigenvalue ceiling
         `tiltedVar_axis_transverse_le_one_fourth` (`≤ 1 / 4` for ALL `z : ℝ`) and
         weak-coupling self-shielding `tiltedVar_axis_transverse_le_inv_abs`
         (`= s3Mean z / z ≤ 1 / |z| ≤ (3 / 2) / |z|` for all `z ≠ 0`).
       - Proves the exact diagonal `4 × 4` covariance expansion `tiltedVar_axis_linear_eq`:
         `tiltedVar (z : Quaternion ℝ) (fun u => (u.val * v).re) =
            v.re² * s3Var z + (v.imI² + v.imJ² + v.imK²) * ((1/3) * (1 - M₂(z)/M₀(z)))`.
    3. **General Tilt `W : Quaternion ℝ` Spectral Ceiling & Self-Shielding (Section 3):**
       - Rotates any nonzero tilt `W` to the real axis via `polarUnit W hW` and
         `isMulRightInvariant_canonicalHaarSU2`, proving:
         * `su2_tilted_linear_var_le_quarter`:
           `tiltedVar W (fun u => (u.val * v).re) ≤ (1 / 4) * v.normSq` for ALL `W, v`;
         * `su2_tilted_linear_var_self_shielding`:
           `tiltedVar W (fun u => (u.val * v).re) ≤ (3 / (2 * √W.normSq)) * v.normSq`
           for ALL `W ≠ 0`, `v`.
    4. **Sharp `S³`-Geometry Fluctuation-Response Mean-Value TV Bound (Section 4):**
       - `su2_tiltedExpect_linear_shift_le_quarter_norm`:
         For ALL `W₁ W₂ : Quaternion ℝ` and ANY continuous `g : SU2 → ℝ` with
         `∀ u v, |g u - g v| ≤ osc`:
         `|tiltedExpect W₁ g - tiltedExpect W₂ g| ≤ (1 / 4) * √(W₁ - W₂).normSq * osc`.
       - `su2_tiltedExpect_single_staple_shift_le_half_abs_beta`:
         For a single-plaquette staple shift `W₁ - W₂ = β • (S₁.val - S₂.val)` (`S₁, S₂ : SU2`),
         `|tiltedExpect W₁ g - tiltedExpect W₂ g| ≤ (|β| / 2) * osc` — strictly `2×` sharper
         than the abstract Popoviciu `|β| * osc` bound (pushing the 4D `SU(2)` Dobrushin
         barrier past `1 / 18` to `1 / 9`).

  `what_it_does_not_establish`:
    - This module proves the single-link `4 × 4` tilted `S³` covariance-matrix bounds and
      fluctuation-response shift inequality on `canonicalHaarSU2`; it does NOT yet wire the
      `2×`-sharper Dobrushin bound into the full 4D lattice uniqueness/mixing/mass-gap chain
      (Stage 2), nor does it establish uniform-in-volume mixing at intermediate/weak coupling
      (`β → ∞`) or the 4D continuum limit (`a → 0`).
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2CanonicalHaarWeylUnificationBridge
import MathIR.YM.SU2FluctuationDobrushinImprovementBridge

set_option maxHeartbeats 400000

open scoped BigOperators
open MeasureTheory Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.PhysicalSixStapleMarginal
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2CanonicalHaarWeylUnification
open MathIR.YM.SU2FluctuationDobrushinImprovement

namespace MathIR.YM.SU2TiltedS3CovarianceMatrix

noncomputable section

-- ============================================================================
-- Section 1: Tilted Canonical Haar Measure & Conjugation Symmetry on `SU(2)`
-- ============================================================================

/-- Partition function `Z(W) = ∫_{SU(2)} exp(Re(u W)) dH(u)` for a quaternion tilt `W`. -/
def tiltedZ (W : Quaternion ℝ) : ℝ :=
  ∫ u, Real.exp ((u.val * W).re) ∂canonicalHaarSU2

/-- Tilted expectation `E_W[f] = Z(W)⁻¹ ∫_{SU(2)} f(u) exp(Re(u W)) dH(u)`. -/
def tiltedExpect (W : Quaternion ℝ) (f : SU2 → ℝ) : ℝ :=
  (∫ u, f u * Real.exp ((u.val * W).re) ∂canonicalHaarSU2) / tiltedZ W

/-- Tilted variance `Var_W(f) = E_W[(f - E_W[f])²]`. -/
def tiltedVar (W : Quaternion ℝ) (f : SU2 → ℝ) : ℝ :=
  tiltedExpect W (fun u => (f u - tiltedExpect W f) ^ 2)

lemma continuous_mul_re (W : Quaternion ℝ) :
    Continuous (fun u : SU2 => (u.val * W).re) :=
  Quaternion.continuous_re.comp (SU2.continuous_val.mul continuous_const)

lemma continuous_tiltedWeight (W : Quaternion ℝ) :
    Continuous (fun u : SU2 => Real.exp ((u.val * W).re)) :=
  Real.continuous_exp.comp (continuous_mul_re W)

lemma abs_mul_re_le_sqrt_normSq (u : SU2) (W : Quaternion ℝ) :
    |(u.val * W).re| ≤ Real.sqrt W.normSq := by
  by_cases hW : W = 0
  · subst hW
    rw [mul_zero]
    change |(0 : ℝ)| ≤ Real.sqrt (0 : Quaternion ℝ).normSq
    simp
  · rw [su2_staple_polar u W hW, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have htr : |halfTr (u * polarUnit W hW)| ≤ 1 := by
      rcases halfTr_mem_Icc (u * polarUnit W hW) with ⟨hlo, hhi⟩
      exact abs_le.mpr ⟨hlo, hhi⟩
    calc
      Real.sqrt W.normSq * |halfTr (u * polarUnit W hW)|
          ≤ Real.sqrt W.normSq * 1 :=
            mul_le_mul_of_nonneg_left htr (Real.sqrt_nonneg _)
      _ = Real.sqrt W.normSq := mul_one _

lemma tiltedZ_eq_gibbsZ (W : Quaternion ℝ) :
    tiltedZ W = gibbsZ canonicalHaarSU2 (fun u => -((u.val * W).re)) := by
  unfold tiltedZ gibbsZ
  simp only [neg_neg]

lemma tiltedExpect_eq_gibbsExpect (W : Quaternion ℝ) (f : SU2 → ℝ) :
    tiltedExpect W f = gibbsExpect canonicalHaarSU2 (fun u => -((u.val * W).re)) f := by
  unfold tiltedExpect gibbsExpect
  rw [tiltedZ_eq_gibbsZ]
  simp only [neg_neg]

lemma tiltedVar_eq_gibbsVariance (W : Quaternion ℝ) (f : SU2 → ℝ) :
    tiltedVar W f = gibbsVariance canonicalHaarSU2 (fun u => -((u.val * W).re)) f := by
  unfold tiltedVar gibbsVariance
  rw [tiltedExpect_eq_gibbsExpect, tiltedExpect_eq_gibbsExpect]

lemma tiltedZ_pos (W : Quaternion ℝ) : 0 < tiltedZ W := by
  rw [tiltedZ_eq_gibbsZ]
  exact gibbsZ_pos canonicalHaarSU2
    (m := -Real.sqrt W.normSq) (M := Real.sqrt W.normSq)
    (continuous_mul_re W).neg.aestronglyMeasurable
    (fun u => by linarith [(abs_le.mp (abs_mul_re_le_sqrt_normSq u W)).2])
    (fun u => by linarith [(abs_le.mp (abs_mul_re_le_sqrt_normSq u W)).1])

lemma integrable_continuous_mul_tiltedWeight (W : Quaternion ℝ) {f : SU2 → ℝ}
    (hf : Continuous f) :
    Integrable (fun u : SU2 => f u * Real.exp ((u.val * W).re)) canonicalHaarSU2 :=
  (hf.mul (continuous_tiltedWeight W)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma tiltedExpect_const (W : Quaternion ℝ) (c : ℝ) :
    tiltedExpect W (fun _ => c) = c := by
  unfold tiltedExpect
  rw [integral_const_mul]
  change (c * tiltedZ W) / tiltedZ W = c
  exact mul_div_cancel_right₀ c (ne_of_gt (tiltedZ_pos W))

lemma tiltedExpect_add (W : Quaternion ℝ) {f g : SU2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    tiltedExpect W (fun u => f u + g u) = tiltedExpect W f + tiltedExpect W g := by
  unfold tiltedExpect
  have hpt : (fun u : SU2 => (f u + g u) * Real.exp ((u.val * W).re)) =
      fun u => f u * Real.exp ((u.val * W).re) + g u * Real.exp ((u.val * W).re) := by
    funext u; ring
  rw [hpt, integral_add (integrable_continuous_mul_tiltedWeight W hf)
    (integrable_continuous_mul_tiltedWeight W hg), add_div]

lemma tiltedExpect_sub (W : Quaternion ℝ) {f g : SU2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    tiltedExpect W (fun u => f u - g u) = tiltedExpect W f - tiltedExpect W g := by
  unfold tiltedExpect
  have hpt : (fun u : SU2 => (f u - g u) * Real.exp ((u.val * W).re)) =
      fun u => f u * Real.exp ((u.val * W).re) - g u * Real.exp ((u.val * W).re) := by
    funext u; ring
  rw [hpt, integral_sub (integrable_continuous_mul_tiltedWeight W hf)
    (integrable_continuous_mul_tiltedWeight W hg), sub_div]

lemma tiltedExpect_const_mul (W : Quaternion ℝ) (c : ℝ) (f : SU2 → ℝ) :
    tiltedExpect W (fun u => c * f u) = c * tiltedExpect W f := by
  unfold tiltedExpect
  have hpt : (fun u : SU2 => (c * f u) * Real.exp ((u.val * W).re)) =
      fun u => c * (f u * Real.exp ((u.val * W).re)) := by
    funext u; ring
  rw [hpt, integral_const_mul, mul_div_assoc]

lemma tiltedExpect_neg (W : Quaternion ℝ) (f : SU2 → ℝ) :
    tiltedExpect W (fun u => -f u) = -tiltedExpect W f := by
  have h := tiltedExpect_const_mul W (-1) f
  simpa using h

/-- Conjugation invariance of `canonicalHaarSU2` (composition of left- and right-invariance). -/
theorem integral_conj_canonicalHaarSU2 (g : SU2) (F : SU2 → ℝ) :
    ∫ u, F (g * u * g⁻¹) ∂canonicalHaarSU2 = ∫ u, F u ∂canonicalHaarSU2 := by
  have h1 := integral_mul_left_eq_self (μ := canonicalHaarSU2) (fun v => F (v * g⁻¹)) g
  have h2 := integral_mul_right_eq_self (μ := canonicalHaarSU2) F g⁻¹
  exact h1.trans h2

lemma mul_coe_real_re (u : SU2) (z : ℝ) :
    (u.val * (z : Quaternion ℝ)).re = z * halfTr u := by
  simp only [Quaternion.re_mul, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
    Quaternion.imK_coe, halfTr]
  ring

/-- Conjugation invariance of the axis-aligned tilted expectation `tiltedExpect (z : Quaternion ℝ)`. -/
theorem tiltedExpect_axis_conj (z : ℝ) (g : SU2) (f : SU2 → ℝ) :
    tiltedExpect (z : Quaternion ℝ) (fun u => f (g * u * g⁻¹)) =
      tiltedExpect (z : Quaternion ℝ) f := by
  unfold tiltedExpect
  congr 1
  have hpt : (fun u : SU2 => f (g * u * g⁻¹) * Real.exp ((u.val * (z : Quaternion ℝ)).re)) =
      fun u => (fun v : SU2 => f v * Real.exp ((v.val * (z : Quaternion ℝ)).re)) (g * u * g⁻¹) := by
    funext u
    dsimp only
    rw [mul_coe_real_re, mul_coe_real_re, halfTr_conj]
  rw [hpt]
  exact integral_conj_canonicalHaarSU2 g
    (fun v => f v * Real.exp ((v.val * (z : Quaternion ℝ)).re))

/-- Explicit unit quaternion `cycSU2 = (1 + i + j + k) / 2 ∈ SU(2)` whose conjugation
    cyclically permutes the imaginary axes `(imI, imJ, imK) ↦ (imK, imI, imJ)`. -/
def cycSU2 : SU2 :=
  ⟨⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩, by norm_num [Quaternion.normSq_def']⟩

lemma conj_iSU2_coords (u : SU2) :
    (SU2.iSU2 * u * SU2.iSU2⁻¹).val.re = u.val.re ∧
    (SU2.iSU2 * u * SU2.iSU2⁻¹).val.imI = u.val.imI ∧
    (SU2.iSU2 * u * SU2.iSU2⁻¹).val.imJ = -u.val.imJ ∧
    (SU2.iSU2 * u * SU2.iSU2⁻¹).val.imK = -u.val.imK := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [SU2.iSU2, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]; try ring)

lemma conj_jSU2_coords (u : SU2) :
    (SU2.jSU2 * u * SU2.jSU2⁻¹).val.re = u.val.re ∧
    (SU2.jSU2 * u * SU2.jSU2⁻¹).val.imI = -u.val.imI ∧
    (SU2.jSU2 * u * SU2.jSU2⁻¹).val.imJ = u.val.imJ ∧
    (SU2.jSU2 * u * SU2.jSU2⁻¹).val.imK = -u.val.imK := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [SU2.jSU2, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]; try ring)

lemma conj_cycSU2_coords (u : SU2) :
    (cycSU2 * u * cycSU2⁻¹).val.re = u.val.re ∧
    (cycSU2 * u * cycSU2⁻¹).val.imI = u.val.imK ∧
    (cycSU2 * u * cycSU2⁻¹).val.imJ = u.val.imI ∧
    (cycSU2 * u * cycSU2⁻¹).val.imK = u.val.imJ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [cycSU2, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]; ring)

private lemma tiltedExpect_axis_eq_zero_of_conj_neg (z : ℝ) (g : SU2) (f : SU2 → ℝ)
    (hneg : ∀ u : SU2, f (g * u * g⁻¹) = -f u) :
    tiltedExpect (z : Quaternion ℝ) f = 0 := by
  have h1 := tiltedExpect_axis_conj z g f
  have hfun : (fun u : SU2 => f (g * u * g⁻¹)) = fun u => -f u := funext hneg
  rw [hfun, tiltedExpect_neg] at h1
  linarith

theorem tiltedExpect_axis_imI_zero (z : ℝ) :
    tiltedExpect (z : Quaternion ℝ) (fun u => u.val.imI) = 0 :=
  tiltedExpect_axis_eq_zero_of_conj_neg z SU2.jSU2 _ fun u => (conj_jSU2_coords u).2.1

theorem tiltedExpect_axis_imJ_zero (z : ℝ) :
    tiltedExpect (z : Quaternion ℝ) (fun u => u.val.imJ) = 0 :=
  tiltedExpect_axis_eq_zero_of_conj_neg z SU2.iSU2 _ fun u => (conj_iSU2_coords u).2.2.1

theorem tiltedExpect_axis_imK_zero (z : ℝ) :
    tiltedExpect (z : Quaternion ℝ) (fun u => u.val.imK) = 0 :=
  tiltedExpect_axis_eq_zero_of_conj_neg z SU2.iSU2 _ fun u => (conj_iSU2_coords u).2.2.2

/-- All 6 off-diagonal second moments vanish under axis-aligned tilts `W = (z : Quaternion ℝ)`. -/
theorem tiltedExpect_axis_cross_zero (z : ℝ) :
    tiltedExpect (z : Quaternion ℝ) (fun u => u.val.re * u.val.imI) = 0 ∧
    tiltedExpect (z : Quaternion ℝ) (fun u => u.val.re * u.val.imJ) = 0 ∧
    tiltedExpect (z : Quaternion ℝ) (fun u => u.val.re * u.val.imK) = 0 ∧
    tiltedExpect (z : Quaternion ℝ) (fun u => u.val.imI * u.val.imJ) = 0 ∧
    tiltedExpect (z : Quaternion ℝ) (fun u => u.val.imI * u.val.imK) = 0 ∧
    tiltedExpect (z : Quaternion ℝ) (fun u => u.val.imJ * u.val.imK) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tiltedExpect_axis_eq_zero_of_conj_neg z SU2.jSU2 _ fun u => by
      rcases conj_jSU2_coords u with ⟨hre, hi, _, _⟩; rw [hre, hi]; ring
  · exact tiltedExpect_axis_eq_zero_of_conj_neg z SU2.iSU2 _ fun u => by
      rcases conj_iSU2_coords u with ⟨hre, _, hj, _⟩; rw [hre, hj]; ring
  · exact tiltedExpect_axis_eq_zero_of_conj_neg z SU2.iSU2 _ fun u => by
      rcases conj_iSU2_coords u with ⟨hre, _, _, hk⟩; rw [hre, hk]; ring
  · exact tiltedExpect_axis_eq_zero_of_conj_neg z SU2.iSU2 _ fun u => by
      rcases conj_iSU2_coords u with ⟨_, hi, hj, _⟩; rw [hi, hj]; ring
  · exact tiltedExpect_axis_eq_zero_of_conj_neg z SU2.iSU2 _ fun u => by
      rcases conj_iSU2_coords u with ⟨_, hi, _, hk⟩; rw [hi, hk]; ring
  · exact tiltedExpect_axis_eq_zero_of_conj_neg z SU2.jSU2 _ fun u => by
      rcases conj_jSU2_coords u with ⟨_, _, hj, hk⟩; rw [hj, hk]; ring

/-- Exact transverse isotropy under axis-aligned tilts:
    `E_z[imI²] = E_z[imJ²] = E_z[imK²] = (1 / 3) * (1 - E_z[(halfTr u)²])`. -/
theorem tiltedExpect_axis_im_sq_eq (z : ℝ) :
    tiltedExpect (z : Quaternion ℝ) (fun u => u.val.imI ^ 2) =
        (1 / 3 : ℝ) * (1 - tiltedExpect (z : Quaternion ℝ) (fun u => (halfTr u) ^ 2)) ∧
    tiltedExpect (z : Quaternion ℝ) (fun u => u.val.imJ ^ 2) =
        (1 / 3 : ℝ) * (1 - tiltedExpect (z : Quaternion ℝ) (fun u => (halfTr u) ^ 2)) ∧
    tiltedExpect (z : Quaternion ℝ) (fun u => u.val.imK ^ 2) =
        (1 / 3 : ℝ) * (1 - tiltedExpect (z : Quaternion ℝ) (fun u => (halfTr u) ^ 2)) := by
  have hIK : tiltedExpect (z : Quaternion ℝ) (fun u => u.val.imK ^ 2) =
      tiltedExpect (z : Quaternion ℝ) (fun u => u.val.imI ^ 2) := by
    have h := tiltedExpect_axis_conj z cycSU2 (fun u => u.val.imI ^ 2)
    have hfun : (fun u : SU2 => (cycSU2 * u * cycSU2⁻¹).val.imI ^ 2) =
        fun u => u.val.imK ^ 2 := funext fun u => by rw [(conj_cycSU2_coords u).2.1]
    rwa [hfun] at h
  have hJI : tiltedExpect (z : Quaternion ℝ) (fun u => u.val.imI ^ 2) =
      tiltedExpect (z : Quaternion ℝ) (fun u => u.val.imJ ^ 2) := by
    have h := tiltedExpect_axis_conj z cycSU2 (fun u => u.val.imJ ^ 2)
    have hfun : (fun u : SU2 => (cycSU2 * u * cycSU2⁻¹).val.imJ ^ 2) =
        fun u => u.val.imI ^ 2 := funext fun u => by rw [(conj_cycSU2_coords u).2.2.1]
    rwa [hfun] at h
  have hc_re : Continuous (fun u : SU2 => (halfTr u) ^ 2) := continuous_halfTr.pow 2
  have hc_i : Continuous (fun u : SU2 => u.val.imI ^ 2) :=
    (Quaternion.continuous_imI.comp SU2.continuous_val).pow 2
  have hc_j : Continuous (fun u : SU2 => u.val.imJ ^ 2) :=
    (Quaternion.continuous_imJ.comp SU2.continuous_val).pow 2
  have hc_k : Continuous (fun u : SU2 => u.val.imK ^ 2) :=
    (Quaternion.continuous_imK.comp SU2.continuous_val).pow 2
  have hsum_pt : (fun u : SU2 => ((halfTr u) ^ 2 + u.val.imI ^ 2) +
      (u.val.imJ ^ 2 + u.val.imK ^ 2)) = fun _ => (1 : ℝ) := by
    funext u
    have h := u.normSq_eq_one
    rw [Quaternion.normSq_def'] at h
    unfold halfTr
    linarith
  have hsum : tiltedExpect (z : Quaternion ℝ) (fun u => (halfTr u) ^ 2) +
      tiltedExpect (z : Quaternion ℝ) (fun u => u.val.imI ^ 2) +
      tiltedExpect (z : Quaternion ℝ) (fun u => u.val.imJ ^ 2) +
      tiltedExpect (z : Quaternion ℝ) (fun u => u.val.imK ^ 2) = 1 := by
    have h1 : tiltedExpect (z : Quaternion ℝ) (fun u => ((halfTr u) ^ 2 + u.val.imI ^ 2) +
        (u.val.imJ ^ 2 + u.val.imK ^ 2)) =
      tiltedExpect (z : Quaternion ℝ) (fun u => (halfTr u) ^ 2 + u.val.imI ^ 2) +
        tiltedExpect (z : Quaternion ℝ) (fun u => u.val.imJ ^ 2 + u.val.imK ^ 2) :=
      tiltedExpect_add (z : Quaternion ℝ) (hc_re.add hc_i) (hc_j.add hc_k)
    rw [tiltedExpect_add (z : Quaternion ℝ) hc_re hc_i,
        tiltedExpect_add (z : Quaternion ℝ) hc_j hc_k, hsum_pt,
        tiltedExpect_const] at h1
    linarith
  exact ⟨by linarith, by linarith, by linarith⟩

-- ============================================================================
-- Section 2: Exact Longitudinal & Transverse Eigenvalues + Chebyshev Bound
-- ============================================================================

lemma tiltedZ_axis_eq_s3Moment_zero (z : ℝ) :
    tiltedZ (z : Quaternion ℝ) = (2 / Real.pi) * s3Moment z 0 := by
  unfold tiltedZ
  have hpt : (fun u : SU2 => Real.exp ((u.val * (z : Quaternion ℝ)).re)) =
      fun u => (fun _ => (1 : ℝ)) (halfTr u) * Real.exp (z * halfTr u) := by
    funext u; rw [mul_coe_real_re, one_mul]
  rw [hpt, canonicalHaarSU2_tilted_eq_s3Weight z (fun _ => 1) continuous_const]
  simp [s3Moment]

lemma tiltedExpect_axis_halfTr_comp (z : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    tiltedExpect (z : Quaternion ℝ) (fun u => g (halfTr u)) =
      (∫ x in (-1 : ℝ)..1, g x * s3Weight z x) / s3Moment z 0 := by
  unfold tiltedExpect
  have hpt : (fun u : SU2 => g (halfTr u) * Real.exp ((u.val * (z : Quaternion ℝ)).re)) =
      fun u => g (halfTr u) * Real.exp (z * halfTr u) := by
    funext u; rw [mul_coe_real_re]
  rw [hpt, canonicalHaarSU2_tilted_eq_s3Weight z g hg, tiltedZ_axis_eq_s3Moment_zero]
  have hpi : (2 / Real.pi : ℝ) ≠ 0 := div_ne_zero (by norm_num) Real.pi_ne_zero
  exact mul_div_mul_left _ _ hpi

theorem tiltedExpect_axis_halfTr (z : ℝ) :
    tiltedExpect (z : Quaternion ℝ) halfTr = s3Mean z := by
  have h := tiltedExpect_axis_halfTr_comp z continuous_id
  simpa [s3Mean, s3Moment] using h

theorem tiltedExpect_axis_halfTr_sq (z : ℝ) :
    tiltedExpect (z : Quaternion ℝ) (fun u => (halfTr u) ^ 2) =
      s3Moment z 2 / s3Moment z 0 := by
  have h := tiltedExpect_axis_halfTr_comp z (continuous_pow 2)
  simpa [s3Moment] using h

/-- Exact longitudinal eigenvalue of the `4 × 4` tilted `S³` covariance matrix:
    `tiltedVar (z : Quaternion ℝ) halfTr = s3Var z`. -/
theorem tiltedVar_axis_re_eq_s3Var (z : ℝ) :
    tiltedVar (z : Quaternion ℝ) halfTr = s3Var z := by
  unfold tiltedVar
  rw [tiltedExpect_axis_halfTr]
  have h := tiltedExpect_axis_halfTr_comp z (g := fun x : ℝ => (x - s3Mean z) ^ 2)
    ((continuous_id.sub continuous_const).pow 2)
  rw [s3Var_eq_integral]
  exact h

private lemma cosh_le_cosh_of_abs_le {a b : ℝ} (h : |a| ≤ |b|) :
    Real.cosh a ≤ Real.cosh b := by
  have hca : Real.cosh a = Real.cosh |a| := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha, Real.cosh_neg]
  have hcb : Real.cosh b = Real.cosh |b| := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb]
    · rw [abs_of_nonpos hb, Real.cosh_neg]
  rw [hca, hcb, Real.cosh_eq, Real.cosh_eq]
  have hsum_nn : 0 ≤ |a| + |b| := add_nonneg (abs_nonneg a) (abs_nonneg b)
  have h1 : 0 ≤ Real.exp |b| - Real.exp |a| := sub_nonneg.mpr (Real.exp_le_exp.mpr h)
  have h2 : 0 ≤ 1 - Real.exp (-(|a| + |b|)) :=
    sub_nonneg.mpr (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith))
  have hprod : 0 ≤ (Real.exp |b| - Real.exp |a|) * (1 - Real.exp (-(|a| + |b|))) :=
    mul_nonneg h1 h2
  have hexp_a : Real.exp |b| * Real.exp (-(|a| + |b|)) = Real.exp (-|a|) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_b : Real.exp |a| * Real.exp (-(|a| + |b|)) = Real.exp (-|b|) := by
    rw [← Real.exp_add]; congr 1; ring
  have hident : (Real.exp |b| - Real.exp |a|) * (1 - Real.exp (-(|a| + |b|))) =
      (Real.exp |b| + Real.exp (-|b|)) - (Real.exp |a| + Real.exp (-|a|)) := by
    linear_combination -hexp_a + hexp_b
  linarith

private lemma s3Moment_even_eq_cosh (z : ℝ) {k : ℕ} (hk : Even k) :
    s3Moment z k = ∫ x in (-1 : ℝ)..1, x ^ k * Real.cosh (z * x) * Real.sqrt (1 - x ^ 2) := by
  have heven : ∀ x : ℝ, (-x) ^ k = x ^ k := fun x => hk.neg_pow x
  have hneg : ∫ x in (-1 : ℝ)..1, x ^ k * Real.exp (-(z * x)) * Real.sqrt (1 - x ^ 2) =
      s3Moment z k := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun x : ℝ => x ^ k * Real.exp (-(z * x)) * Real.sqrt (1 - x ^ 2))
      (a := (-1 : ℝ)) (b := 1)
    norm_num at hcomp
    rw [← hcomp]
    unfold s3Moment s3Weight
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [heven x]
    ring
  have hi1 : IntervalIntegrable
      (fun x : ℝ => x ^ k * Real.exp (z * x) * Real.sqrt (1 - x ^ 2)) volume (-1) 1 := by
    simpa [s3Weight, mul_assoc] using s3Moment_integrable z k (-1) 1
  have hi2 : IntervalIntegrable
      (fun x : ℝ => x ^ k * Real.exp (-(z * x)) * Real.sqrt (1 - x ^ 2)) volume (-1) 1 := by
    have h : Continuous (fun x : ℝ => x ^ k * Real.exp (-(z * x)) * Real.sqrt (1 - x ^ 2)) :=
      ((continuous_pow k).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
    exact h.intervalIntegrable (-1) 1
  have hadd :
      (∫ x in (-1 : ℝ)..1, x ^ k * Real.exp (z * x) * Real.sqrt (1 - x ^ 2)) +
        (∫ x in (-1 : ℝ)..1, x ^ k * Real.exp (-(z * x)) * Real.sqrt (1 - x ^ 2)) =
      2 * ∫ x in (-1 : ℝ)..1, x ^ k * Real.cosh (z * x) * Real.sqrt (1 - x ^ 2) := by
    rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [Real.cosh_eq]
    ring
  have h1 : (∫ x in (-1 : ℝ)..1, x ^ k * Real.exp (z * x) * Real.sqrt (1 - x ^ 2)) =
      s3Moment z k := by
    unfold s3Moment s3Weight
    refine intervalIntegral.integral_congr fun x _ => by ring
  linarith

/-- **Exact `S³` Second-Moment Lower Bound (`1 / 4 ≤ M₂(z) / M₀(z)` for ALL `z : ℝ`):**
    Proved by the pointwise nonnegative Chebyshev association identity
    `(x² - 1 / 4) * (cosh(z x) - cosh(z / 2)) ≥ 0` on `[-1, 1]`. -/
theorem s3SecondMoment_ge_one_fourth (z : ℝ) :
    (1 / 4 : ℝ) ≤ s3Moment z 2 / s3Moment z 0 := by
  have hm0_pos : 0 < s3Moment z 0 := s3Moment_zero_pos z
  rw [le_div_iff₀ hm0_pos]
  have hz0_eq : s3Moment 0 2 - (1 / 4 : ℝ) * s3Moment 0 0 = 0 := by
    have hsd := s3Moment_sd_succ 0 0
    norm_num at hsd
    linarith
  have hi2 : IntervalIntegrable
      (fun x : ℝ => x ^ 2 * Real.cosh (z * x) * Real.sqrt (1 - x ^ 2)) volume (-1) 1 :=
    (((continuous_pow 2).mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).intervalIntegrable _ _
  have hi0 : IntervalIntegrable
      (fun x : ℝ => (1 / 4 : ℝ) * (x ^ 0 * Real.cosh (z * x) * Real.sqrt (1 - x ^ 2)))
      volume (-1) 1 :=
    (continuous_const.mul (((continuous_pow 0).mul
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))))).intervalIntegrable _ _
  have hi_zero : IntervalIntegrable
      (fun x : ℝ => (x ^ 2 - 1 / 4) * Real.cosh (z / 2) * Real.sqrt (1 - x ^ 2)) volume (-1) 1 :=
    ((((continuous_pow 2).sub continuous_const).mul continuous_const).mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).intervalIntegrable _ _
  have hzero_int :
      ∫ x in (-1 : ℝ)..1, (x ^ 2 - 1 / 4) * Real.cosh (z / 2) * Real.sqrt (1 - x ^ 2) = 0 := by
    have h1 : ∫ x in (-1 : ℝ)..1, (x ^ 2 - 1 / 4) * Real.cosh (z / 2) * Real.sqrt (1 - x ^ 2) =
        Real.cosh (z / 2) * (s3Moment 0 2 - (1 / 4 : ℝ) * s3Moment 0 0) := by
      unfold s3Moment
      rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (s3Moment_integrable 0 2 (-1) 1)
            ((s3Moment_integrable 0 0 (-1) 1).const_mul (1 / 4 : ℝ)),
          ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp [s3Weight]
      ring
    rw [h1, hz0_eq, mul_zero]
  have hdiff :
      s3Moment z 2 - (1 / 4 : ℝ) * s3Moment z 0 =
        ∫ x in (-1 : ℝ)..1,
          (x ^ 2 - 1 / 4) * (Real.cosh (z * x) - Real.cosh (z / 2)) * Real.sqrt (1 - x ^ 2) := by
    rw [s3Moment_even_eq_cosh z even_two, s3Moment_even_eq_cosh z Even.zero,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi2 hi0]
    have hsub0 :
        (∫ x in (-1 : ℝ)..1,
            x ^ 2 * Real.cosh (z * x) * Real.sqrt (1 - x ^ 2) -
              (1 / 4 : ℝ) * (x ^ 0 * Real.cosh (z * x) * Real.sqrt (1 - x ^ 2))) =
          (∫ x in (-1 : ℝ)..1,
            x ^ 2 * Real.cosh (z * x) * Real.sqrt (1 - x ^ 2) -
              (1 / 4 : ℝ) * (x ^ 0 * Real.cosh (z * x) * Real.sqrt (1 - x ^ 2))) -
          (∫ x in (-1 : ℝ)..1, (x ^ 2 - 1 / 4) * Real.cosh (z / 2) * Real.sqrt (1 - x ^ 2)) := by
      rw [hzero_int, sub_zero]
    rw [hsub0, ← intervalIntegral.integral_sub (hi2.sub hi0) hi_zero]
    refine intervalIntegral.integral_congr fun x _ => by ring
  have hnn : 0 ≤ s3Moment z 2 - (1 / 4 : ℝ) * s3Moment z 0 := by
    rw [hdiff]
    refine intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun x _ => ?_
    refine mul_nonneg ?_ (Real.sqrt_nonneg _)
    rcases le_total (1 / 4 : ℝ) (x ^ 2) with hx | hx
    · have habs : (1 / 2 : ℝ) ≤ |x| := by
        have hsq : (1 / 2 : ℝ) ^ 2 ≤ |x| ^ 2 := by rw [sq_abs]; linarith
        nlinarith [abs_nonneg x]
      have hzx : |z / 2| ≤ |z * x| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg z)
      exact mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (cosh_le_cosh_of_abs_le hzx))
    · have habs : |x| ≤ (1 / 2 : ℝ) := by
        have hsq : |x| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [sq_abs]; linarith
        nlinarith [abs_nonneg x]
      have hzx : |z * x| ≤ |z / 2| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg z)
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx)
        (sub_nonpos.mpr (cosh_le_cosh_of_abs_le hzx))
  linarith

/-- **Transverse Eigenvalue Spectral Ceiling (`≤ 1 / 4` for ALL `z : ℝ`):** -/
theorem tiltedVar_axis_transverse_le_one_fourth (z : ℝ) :
    (1 / 3 : ℝ) * (1 - s3Moment z 2 / s3Moment z 0) ≤ 1 / 4 := by
  have h := s3SecondMoment_ge_one_fourth z
  linarith

/-- **Transverse Eigenvalue Weak-Coupling Self-Shielding (`≤ 1 / |z|` for ALL `z ≠ 0`):** -/
theorem tiltedVar_axis_transverse_le_inv_abs {z : ℝ} (hz : z ≠ 0) :
    (1 / 3 : ℝ) * (1 - s3Moment z 2 / s3Moment z 0) ≤ 1 / |z| := by
  have hm0 : s3Moment z 0 ≠ 0 := ne_of_gt (s3Moment_zero_pos z)
  have hsd := s3Moment_sd_base z
  have hEq : (1 / 3 : ℝ) * (1 - s3Moment z 2 / s3Moment z 0) = s3Mean z / z := by
    unfold s3Mean
    field_simp [hz, hm0]
    linarith
  rw [hEq]
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hpos' : 0 < -z := neg_pos.mpr hneg
    rw [abs_of_neg hneg]
    have hrew : s3Mean z / z = s3Mean (-z) / (-z) := by
      rw [s3Mean_neg]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (s3Mean_le_one (-z)) hpos'.le
  · rw [abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (s3Mean_le_one z) hpos.le

/-- **Exact Diagonal `4 × 4` Covariance Expansion for Axis-Aligned Tilt `W = (z : Quaternion ℝ)`:**
    For every `z : ℝ` and `v : Quaternion ℝ`,
    `Var_z(Re(u v)) = v.re² * s3Var z + (v.imI² + v.imJ² + v.imK²) * ((1/3) * (1 - M₂(z)/M₀(z)))`. -/
theorem tiltedVar_axis_linear_eq (z : ℝ) (v : Quaternion ℝ) :
    tiltedVar (z : Quaternion ℝ) (fun u => (u.val * v).re) =
      v.re ^ 2 * s3Var z +
        (v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2) *
          ((1 / 3 : ℝ) * (1 - s3Moment z 2 / s3Moment z 0)) := by
  have hc_re : Continuous (fun u : SU2 => u.val.re) :=
    Quaternion.continuous_re.comp SU2.continuous_val
  have hc_i : Continuous (fun u : SU2 => u.val.imI) :=
    Quaternion.continuous_imI.comp SU2.continuous_val
  have hc_j : Continuous (fun u : SU2 => u.val.imJ) :=
    Quaternion.continuous_imJ.comp SU2.continuous_val
  have hc_k : Continuous (fun u : SU2 => u.val.imK) :=
    Quaternion.continuous_imK.comp SU2.continuous_val
  have hmean_lin :
      tiltedExpect (z : Quaternion ℝ) (fun u => (u.val * v).re) = v.re * s3Mean z := by
    have hpt : (fun u : SU2 => (u.val * v).re) =
        fun u => ((v.re * halfTr u - v.imI * u.val.imI) - v.imJ * u.val.imJ) -
          v.imK * u.val.imK := by
      funext u
      simp only [Quaternion.re_mul, halfTr]
      ring
    rw [hpt,
        tiltedExpect_sub (z : Quaternion ℝ)
          (f := fun u => (v.re * halfTr u - v.imI * u.val.imI) - v.imJ * u.val.imJ)
          (g := fun u => v.imK * u.val.imK)
          (((continuous_const.mul continuous_halfTr).sub
            (continuous_const.mul hc_i)).sub (continuous_const.mul hc_j))
          (continuous_const.mul hc_k),
        tiltedExpect_sub (z : Quaternion ℝ)
          (f := fun u => v.re * halfTr u - v.imI * u.val.imI)
          (g := fun u => v.imJ * u.val.imJ)
          ((continuous_const.mul continuous_halfTr).sub (continuous_const.mul hc_i))
          (continuous_const.mul hc_j),
        tiltedExpect_sub (z : Quaternion ℝ)
          (f := fun u => v.re * halfTr u)
          (g := fun u => v.imI * u.val.imI)
          (continuous_const.mul continuous_halfTr) (continuous_const.mul hc_i),
        tiltedExpect_const_mul, tiltedExpect_const_mul,
        tiltedExpect_const_mul, tiltedExpect_const_mul,
        tiltedExpect_axis_halfTr, tiltedExpect_axis_imI_zero,
        tiltedExpect_axis_imJ_zero, tiltedExpect_axis_imK_zero]
    ring
  unfold tiltedVar
  rw [hmean_lin]
  set μ : ℝ := s3Mean z
  have hsq_pt :
      (fun u : SU2 => ((u.val * v).re - v.re * μ) ^ 2) =
        fun u =>
          ((((((v.re ^ 2 * (u.val.re - μ) ^ 2 + v.imI ^ 2 * u.val.imI ^ 2) +
                v.imJ ^ 2 * u.val.imJ ^ 2) + v.imK ^ 2 * u.val.imK ^ 2) +
              ((-2 * v.re * v.imI) * (u.val.re * u.val.imI) +
                (2 * v.re * v.imI * μ) * u.val.imI)) +
              ((-2 * v.re * v.imJ) * (u.val.re * u.val.imJ) +
                (2 * v.re * v.imJ * μ) * u.val.imJ)) +
              ((-2 * v.re * v.imK) * (u.val.re * u.val.imK) +
                (2 * v.re * v.imK * μ) * u.val.imK)) +
            (((2 * v.imI * v.imJ) * (u.val.imI * u.val.imJ) +
              (2 * v.imI * v.imK) * (u.val.imI * u.val.imK)) +
              (2 * v.imJ * v.imK) * (u.val.imJ * u.val.imK)) := by
    funext u
    simp only [Quaternion.re_mul]
    ring
  rw [hsq_pt]
  have hcr := tiltedExpect_axis_cross_zero z
  have him := tiltedExpect_axis_im_sq_eq z
  have hadd_rw : ∀ {f g : SU2 → ℝ}, Continuous f → Continuous g →
      tiltedExpect (z : Quaternion ℝ) (fun u => f u + g u) =
        tiltedExpect (z : Quaternion ℝ) f + tiltedExpect (z : Quaternion ℝ) g :=
    fun hf hg => tiltedExpect_add (z : Quaternion ℝ) hf hg
  rw [hadd_rw (by fun_prop) (by fun_prop),
      hadd_rw (by fun_prop) (by fun_prop),
      hadd_rw (by fun_prop) (by fun_prop),
      hadd_rw (by fun_prop) (by fun_prop),
      hadd_rw (by fun_prop) (by fun_prop),
      hadd_rw (by fun_prop) (by fun_prop),
      hadd_rw (by fun_prop) (by fun_prop),
      hadd_rw (by fun_prop) (by fun_prop),
      hadd_rw (by fun_prop) (by fun_prop),
      hadd_rw (by fun_prop) (by fun_prop),
      hadd_rw (by fun_prop) (by fun_prop),
      hadd_rw (by fun_prop) (by fun_prop)]
  simp only [tiltedExpect_const_mul, hcr.1, hcr.2.1, hcr.2.2.1, hcr.2.2.2.1,
    hcr.2.2.2.2.1, hcr.2.2.2.2.2, tiltedExpect_axis_imI_zero, tiltedExpect_axis_imJ_zero,
    tiltedExpect_axis_imK_zero, him.1, him.2.1, him.2.2, tiltedExpect_axis_halfTr_sq]
  have hvar_re : tiltedExpect (z : Quaternion ℝ) (fun u => (u.val.re - μ) ^ 2) = s3Var z := by
    have h := tiltedVar_axis_re_eq_s3Var z
    unfold tiltedVar at h
    rwa [tiltedExpect_axis_halfTr] at h
  rw [hvar_re]
  ring

theorem tiltedVar_axis_linear_le_quarter (z : ℝ) (v : Quaternion ℝ) :
    tiltedVar (z : Quaternion ℝ) (fun u => (u.val * v).re) ≤ (1 / 4 : ℝ) * v.normSq := by
  rw [tiltedVar_axis_linear_eq, Quaternion.normSq_def']
  have h1 := s3Var_le_one_fourth z
  have h2 := tiltedVar_axis_transverse_le_one_fourth z
  nlinarith [sq_nonneg v.re, sq_nonneg v.imI, sq_nonneg v.imJ, sq_nonneg v.imK]

theorem tiltedVar_axis_linear_le_three_halves_div_abs {z : ℝ} (hz : z ≠ 0) (v : Quaternion ℝ) :
    tiltedVar (z : Quaternion ℝ) (fun u => (u.val * v).re) ≤
      ((3 / 2 : ℝ) / |z|) * v.normSq := by
  rw [tiltedVar_axis_linear_eq, Quaternion.normSq_def']
  have habs_pos : 0 < |z| := abs_pos.mpr hz
  have h1 : s3Var z ≤ (3 / 2 : ℝ) / |z| := by
    have hrew : s3Var z = s3Var |z| := by
      rcases le_total 0 z with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, s3Var_neg]
    rw [hrew]
    exact s3Var_le_three_halves_div habs_pos
  have h2 : (1 / 3 : ℝ) * (1 - s3Moment z 2 / s3Moment z 0) ≤ (3 / 2 : ℝ) / |z| :=
    le_trans (tiltedVar_axis_transverse_le_inv_abs hz)
      (div_le_div_of_nonneg_right (by norm_num) habs_pos.le)
  nlinarith [sq_nonneg v.re, sq_nonneg v.imI, sq_nonneg v.imJ, sq_nonneg v.imK]

-- ============================================================================
-- Section 3: General Tilt `W : Quaternion ℝ` via Polar Rotation
-- ============================================================================

private lemma tiltedZ_polar_eq {W : Quaternion ℝ} (hW : W ≠ 0) :
    tiltedZ W = tiltedZ ((Real.sqrt W.normSq : ℝ) : Quaternion ℝ) := by
  unfold tiltedZ
  set q : SU2 := polarUnit W hW
  set r : ℝ := Real.sqrt W.normSq
  have hpt : (fun u : SU2 => Real.exp ((u.val * W).re)) =
      fun u => (fun v : SU2 => Real.exp ((v.val * (r : Quaternion ℝ)).re)) (u * q) := by
    funext u
    dsimp only
    rw [su2_staple_polar u W hW, mul_coe_real_re]
  rw [hpt]
  exact integral_mul_right_eq_self
    (fun v : SU2 => Real.exp ((v.val * (r : Quaternion ℝ)).re)) q

private lemma tiltedExpect_polar_eq {W : Quaternion ℝ} (hW : W ≠ 0) (f : SU2 → ℝ) :
    tiltedExpect W f =
      tiltedExpect ((Real.sqrt W.normSq : ℝ) : Quaternion ℝ)
        (fun u => f (u * (polarUnit W hW)⁻¹)) := by
  unfold tiltedExpect
  rw [tiltedZ_polar_eq hW]
  congr 1
  set q : SU2 := polarUnit W hW
  set r : ℝ := Real.sqrt W.normSq
  have hpt : (fun u : SU2 => f u * Real.exp ((u.val * W).re)) =
      fun u => (fun v : SU2 =>
        f (v * q⁻¹) * Real.exp ((v.val * (r : Quaternion ℝ)).re)) (u * q) := by
    funext u
    dsimp only
    simp only [mul_inv_cancel_right]
    rw [su2_staple_polar u W hW, mul_coe_real_re]
  rw [hpt]
  exact integral_mul_right_eq_self
    (fun v : SU2 => f (v * q⁻¹) * Real.exp ((v.val * (r : Quaternion ℝ)).re)) q

private lemma tiltedVar_polar_eq {W : Quaternion ℝ} (hW : W ≠ 0) (f : SU2 → ℝ) :
    tiltedVar W f =
      tiltedVar ((Real.sqrt W.normSq : ℝ) : Quaternion ℝ)
        (fun u => f (u * (polarUnit W hW)⁻¹)) := by
  unfold tiltedVar
  rw [tiltedExpect_polar_eq hW, tiltedExpect_polar_eq hW]

/-- **HEADLINE THEOREM 1 — Universal `S³` Spectral Variance Ceiling (`≤ 1 / 4`):**
    For EVERY quaternion staple tilt `W : Quaternion ℝ` and EVERY direction `v : Quaternion ℝ`,
    `tiltedVar W (fun u => (u.val * v).re) ≤ (1 / 4) * v.normSq`. -/
theorem su2_tilted_linear_var_le_quarter (W v : Quaternion ℝ) :
    tiltedVar W (fun u => (u.val * v).re) ≤ (1 / 4 : ℝ) * v.normSq := by
  by_cases hW : W = 0
  · subst hW
    simpa using tiltedVar_axis_linear_le_quarter 0 v
  · rw [tiltedVar_polar_eq hW]
    set q : SU2 := polarUnit W hW
    have hfun : (fun u : SU2 => ((u * q⁻¹).val * v).re) =
        fun u => (u.val * (q⁻¹.val * v)).re := by
      funext u
      simp only [SU2.val_mul, mul_assoc]
    rw [hfun]
    have hnorm : (q⁻¹.val * v).normSq = v.normSq := by
      rw [map_mul, q⁻¹.normSq_eq_one, one_mul]
    rw [← hnorm]
    exact tiltedVar_axis_linear_le_quarter (Real.sqrt W.normSq) (q⁻¹.val * v)

/-- **HEADLINE THEOREM 2 — Weak-Coupling Self-Shielding (`≤ 3 / (2 ‖W‖)`):**
    For EVERY nonzero quaternion staple tilt `W : Quaternion ℝ` and EVERY direction
    `v : Quaternion ℝ`,
    `tiltedVar W (fun u => (u.val * v).re) ≤ (3 / (2 * Real.sqrt W.normSq)) * v.normSq`. -/
theorem su2_tilted_linear_var_self_shielding {W : Quaternion ℝ} (hW : W ≠ 0)
    (v : Quaternion ℝ) :
    tiltedVar W (fun u => (u.val * v).re) ≤
      (3 / (2 * Real.sqrt W.normSq)) * v.normSq := by
  rw [tiltedVar_polar_eq hW]
  set q : SU2 := polarUnit W hW
  set r : ℝ := Real.sqrt W.normSq
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (quaternion_normSq_pos_of_ne_zero hW)
  have hfun : (fun u : SU2 => ((u * q⁻¹).val * v).re) =
      fun u => (u.val * (q⁻¹.val * v)).re := by
    funext u
    simp only [SU2.val_mul, mul_assoc]
  rw [hfun]
  have hnorm : (q⁻¹.val * v).normSq = v.normSq := by
    rw [map_mul, q⁻¹.normSq_eq_one, one_mul]
  have hbound := tiltedVar_axis_linear_le_three_halves_div_abs (ne_of_gt hr_pos) (q⁻¹.val * v)
  rw [hnorm, abs_of_pos hr_pos] at hbound
  have hrew : (3 / 2 : ℝ) / r = 3 / (2 * r) := by ring
  rwa [hrew] at hbound

-- ============================================================================
-- Section 4: Sharp `S³`-Geometry Fluctuation-Response Mean-Value TV Bound
-- ============================================================================

/-- **HEADLINE THEOREM 3 — Sharp `S³` Fluctuation-Response Mean-Value Bound:**
    For ALL quaternion tilts `W₁, W₂ : Quaternion ℝ`, `osc : ℝ`, and ANY continuous
    observable `g : SU2 → ℝ` with `∀ u v, |g u - g v| ≤ osc`:
    `|tiltedExpect W₁ g - tiltedExpect W₂ g| ≤ (1 / 4) * Real.sqrt (W₁ - W₂).normSq * osc`.

    Combines `hasDerivAt_gibbsExpect_linear_cross`, Cauchy–Schwarz (`gibbsCov_sq_le`),
    Popoviciu on `g` (`√Var(g) ≤ osc / 2`), and the `S³` spectral ceiling
    `su2_tilted_linear_var_le_quarter` (`√Var(Δ) ≤ (1 / 2) * √(W₁ - W₂).normSq`). -/
theorem su2_tiltedExpect_linear_shift_le_quarter_norm
    (W₁ W₂ : Quaternion ℝ) {osc : ℝ} {g : SU2 → ℝ} (hg : Continuous g)
    (hosc : ∀ u v : SU2, |g u - g v| ≤ osc) :
    |tiltedExpect W₁ g - tiltedExpect W₂ g| ≤
      (1 / 4 : ℝ) * Real.sqrt (W₁ - W₂).normSq * osc := by
  obtain ⟨u_min, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn ⟨(1 : SU2), trivial⟩ hg.continuousOn
  obtain ⟨u_max, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn ⟨(1 : SU2), trivial⟩ hg.continuousOn
  set a : ℝ := g u_min
  set b : ℝ := g u_max
  have hga : ∀ u : SU2, a ≤ g u := fun u => hmin trivial
  have hgb : ∀ u : SU2, g u ≤ b := fun u => hmax trivial
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr (hga u_max)
  have hba_le : b - a ≤ osc := le_trans (le_abs_self (b - a)) (hosc u_max u_min)
  have hosc_nn : 0 ≤ osc := le_trans hba_nn hba_le
  set Δ : Quaternion ℝ := W₁ - W₂
  let A : SU2 → ℝ := fun u => (u.val * Δ).re
  let S : SU2 → ℝ := fun u => -((u.val * W₂).re)
  let φ : ℝ → ℝ := fun t => gibbsExpect canonicalHaarSU2 (fun u => -(t * A u) + S u) g
  have hA_meas : AEStronglyMeasurable A canonicalHaarSU2 :=
    (continuous_mul_re Δ).aestronglyMeasurable
  have hS_meas : AEStronglyMeasurable S canonicalHaarSU2 :=
    (continuous_mul_re W₂).neg.aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g canonicalHaarSU2 := hg.aestronglyMeasurable
  have hA_bdd : ∀ u : SU2, |A u| ≤ Real.sqrt Δ.normSq :=
    fun u => abs_mul_re_le_sqrt_normSq u Δ
  have hS_lo : ∀ u : SU2, -Real.sqrt W₂.normSq ≤ S u := fun u => by
    linarith [(abs_le.mp (abs_mul_re_le_sqrt_normSq u W₂)).2]
  have hS_hi : ∀ u : SU2, S u ≤ Real.sqrt W₂.normSq := fun u => by
    linarith [(abs_le.mp (abs_mul_re_le_sqrt_normSq u W₂)).1]
  have hMg_nn : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  have hg_bdd : ∀ u : SU2, |g u| ≤ max |a| |b| := fun u =>
    abs_le.mpr ⟨by linarith [hga u, neg_abs_le a, le_max_left |a| |b|],
      by linarith [hgb u, le_abs_self b, le_max_right |a| |b|]⟩
  have hderiv : ∀ t : ℝ,
      HasDerivAt φ (gibbsCov canonicalHaarSU2 (fun u => -(t * A u) + S u) g A) t :=
    fun t => hasDerivAt_gibbsExpect_linear_cross canonicalHaarSU2
      hg_meas hg_bdd hA_meas hA_bdd hS_meas hS_lo hS_hi hMg_nn (Real.sqrt_nonneg _) t
  have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
  obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun t => gibbsCov canonicalHaarSU2 (fun u => -(t * A u) + S u) g A)
    (by norm_num : (0 : ℝ) < 1) hcont (fun t _ => hderiv t)
  have hV_eq : ∀ t : ℝ, (fun u : SU2 => -(t * A u) + S u) =
      fun u => -((u.val * (W₂ + t • Δ)).re) := by
    intro t
    funext u
    simp only [A, S, mul_add, mul_smul_comm, Quaternion.re_add, Quaternion.re_smul, smul_eq_mul]
    ring
  have hφ1 : φ 1 = tiltedExpect W₁ g := by
    dsimp only [φ]
    rw [hV_eq 1, one_smul, show W₂ + Δ = W₁ by simp [Δ], tiltedExpect_eq_gibbsExpect]
  have hφ0 : φ 0 = tiltedExpect W₂ g := by
    dsimp only [φ]
    rw [hV_eq 0, zero_smul, add_zero, tiltedExpect_eq_gibbsExpect]
  rw [hφ1, hφ0, sub_zero, div_one] at hslope
  rw [← hslope, hV_eq ξ]
  set Wξ : Quaternion ℝ := W₂ + ξ • Δ
  have hVξ_meas : AEStronglyMeasurable (fun u : SU2 => -((u.val * Wξ).re)) canonicalHaarSU2 :=
    (continuous_mul_re Wξ).neg.aestronglyMeasurable
  have hVξ_lo : ∀ u : SU2, -Real.sqrt Wξ.normSq ≤ -((u.val * Wξ).re) := fun u => by
    linarith [(abs_le.mp (abs_mul_re_le_sqrt_normSq u Wξ)).2]
  have hVξ_hi : ∀ u : SU2, -((u.val * Wξ).re) ≤ Real.sqrt Wξ.normSq := fun u => by
    linarith [(abs_le.mp (abs_mul_re_le_sqrt_normSq u Wξ)).1]
  have hcs := gibbsCov_sq_le canonicalHaarSU2 hVξ_meas hVξ_lo hVξ_hi
    hg_meas hg_bdd hA_meas hA_bdd
  have hvarg := gibbsVariance_popoviciu canonicalHaarSU2 hVξ_meas hVξ_lo hVξ_hi hg_meas hga hgb
  have hvarA : gibbsVariance canonicalHaarSU2 (fun u => -((u.val * Wξ).re)) A ≤
      (1 / 4 : ℝ) * Δ.normSq := by
    rw [← tiltedVar_eq_gibbsVariance]
    exact su2_tilted_linear_var_le_quarter Wξ Δ
  have hvarA_nn : 0 ≤ gibbsVariance canonicalHaarSU2 (fun u => -((u.val * Wξ).re)) A :=
    gibbsExpect_nonneg canonicalHaarSU2 hVξ_meas hVξ_lo hVξ_hi (fun _ => sq_nonneg _)
  have hvarg_le : gibbsVariance canonicalHaarSU2 (fun u => -((u.val * Wξ).re)) g ≤
      (osc / 2) ^ 2 := by
    refine le_trans hvarg ?_
    nlinarith
  have hsq :
      (gibbsCov canonicalHaarSU2 (fun u => -((u.val * Wξ).re)) g A) ^ 2 ≤
        ((1 / 4 : ℝ) * Real.sqrt Δ.normSq * osc) ^ 2 := by
    calc
      (gibbsCov canonicalHaarSU2 (fun u => -((u.val * Wξ).re)) g A) ^ 2
          ≤ gibbsVariance canonicalHaarSU2 (fun u => -((u.val * Wξ).re)) g *
              gibbsVariance canonicalHaarSU2 (fun u => -((u.val * Wξ).re)) A := hcs
      _ ≤ (osc / 2) ^ 2 * ((1 / 4 : ℝ) * Δ.normSq) :=
            mul_le_mul hvarg_le hvarA hvarA_nn (sq_nonneg _)
      _ = ((1 / 4 : ℝ) * Real.sqrt Δ.normSq * osc) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt Quaternion.normSq_nonneg]
            ring
  have hrhs_nn : 0 ≤ (1 / 4 : ℝ) * Real.sqrt Δ.normSq * osc :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hosc_nn
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hrhs_nn)

/-- **Single-Plaquette Staple Shift Corollary (`2×` Sharper than Abstract Popoviciu):**
    When `W₁ - W₂ = β • (S₁.val - S₂.val)` for unit quaternions `S₁, S₂ : SU2`,
    `√(W₁ - W₂).normSq ≤ 2 * |β|`, yielding
    `|tiltedExpect W₁ g - tiltedExpect W₂ g| ≤ (|β| / 2) * osc`! -/
theorem su2_tiltedExpect_single_staple_shift_le_half_abs_beta
    (W₁ W₂ : Quaternion ℝ) (β : ℝ) (S₁ S₂ : SU2)
    (hdiff : W₁ - W₂ = β • (S₁.val - S₂.val))
    {osc : ℝ} {g : SU2 → ℝ} (hg : Continuous g)
    (hosc : ∀ u v : SU2, |g u - g v| ≤ osc) :
    |tiltedExpect W₁ g - tiltedExpect W₂ g| ≤ (|β| / 2) * osc := by
  have hosc_nn : 0 ≤ osc := by
    have h := hosc 1 1
    simp only [sub_self, abs_zero] at h
    exact h
  have hmain := su2_tiltedExpect_linear_shift_le_quarter_norm W₁ W₂ hg hosc
  have hnorm_le : Real.sqrt (W₁ - W₂).normSq ≤ 2 * |β| := by
    rw [hdiff, Quaternion.normSq_smul]
    have hdiff_sq : (S₁.val - S₂.val).normSq ≤ 4 := by
      have h1 : ‖S₁.val - S₂.val‖ ≤ 2 := by
        calc
          ‖S₁.val - S₂.val‖ ≤ ‖S₁.val‖ + ‖S₂.val‖ := norm_sub_le S₁.val S₂.val
          _ = 1 + 1 := by rw [SU2.norm_val, SU2.norm_val]
          _ = 2 := by norm_num
      rw [Quaternion.normSq_eq_norm_mul_self]
      nlinarith [norm_nonneg (S₁.val - S₂.val)]
    have hprod : β ^ 2 * (S₁.val - S₂.val).normSq ≤ (2 * |β|) ^ 2 := by
      have hsq : (2 * |β|) ^ 2 = 4 * β ^ 2 := by rw [mul_pow, sq_abs]; ring
      rw [hsq]
      nlinarith [sq_nonneg β]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hprod⟩
  calc
    |tiltedExpect W₁ g - tiltedExpect W₂ g|
        ≤ (1 / 4 : ℝ) * Real.sqrt (W₁ - W₂).normSq * osc := hmain
    _ ≤ (1 / 4 : ℝ) * (2 * |β|) * osc := by
          gcongr
    _ = (|β| / 2) * osc := by ring

end

end MathIR.YM.SU2TiltedS3CovarianceMatrix

-- ============================================================================
-- Kernel Axiom Audits (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms MathIR.YM.SU2TiltedS3CovarianceMatrix.tiltedExpect_axis_cross_zero
#print axioms MathIR.YM.SU2TiltedS3CovarianceMatrix.tiltedExpect_axis_im_sq_eq
#print axioms MathIR.YM.SU2TiltedS3CovarianceMatrix.tiltedVar_axis_re_eq_s3Var
#print axioms MathIR.YM.SU2TiltedS3CovarianceMatrix.s3SecondMoment_ge_one_fourth
#print axioms MathIR.YM.SU2TiltedS3CovarianceMatrix.tiltedVar_axis_transverse_le_one_fourth
#print axioms MathIR.YM.SU2TiltedS3CovarianceMatrix.tiltedVar_axis_transverse_le_inv_abs
#print axioms MathIR.YM.SU2TiltedS3CovarianceMatrix.tiltedVar_axis_linear_eq
#print axioms MathIR.YM.SU2TiltedS3CovarianceMatrix.su2_tilted_linear_var_le_quarter
#print axioms MathIR.YM.SU2TiltedS3CovarianceMatrix.su2_tilted_linear_var_self_shielding
#print axioms MathIR.YM.SU2TiltedS3CovarianceMatrix.su2_tiltedExpect_linear_shift_le_quarter_norm
#print axioms MathIR.YM.SU2TiltedS3CovarianceMatrix.su2_tiltedExpect_single_staple_shift_le_half_abs_beta
