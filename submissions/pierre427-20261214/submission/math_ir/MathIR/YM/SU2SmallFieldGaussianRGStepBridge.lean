/-
  MathIR/YM/SU2SmallFieldGaussianRGStepBridge.lean
  ------------------------------------------------
  Actual 4D Small-Field Lie-Algebra Chart, Exact SU(2) Haar Jacobian,
  Small-Field BCH Plaquette Expansion, Exact Gaussian Fluctuation Integral
  (Schur Complement), Derived O(g⁴) Quartic Cumulant Remainder, and Direct
  Plug-In to `BalabanSmallLargeFieldRGBridge`
  (`leanprover/lean4:v4.32.0`, targeted `Mathlib.<Submodule>` imports only,
  `scope: "exploratory_research"`, zero `sorry`, zero custom axioms).

  Addresses Gap 2 (Small-Field Lie-Algebra Chart, Haar Jacobian & Gaussian
  RG Fluctuation Step on `SU(2)`) at the single-link / single-plaquette level with a
  one-variable Gaussian Schur complement; the multi-link 4D block step is not done here
  (see `what_it_does_not_establish`), and the `..._mass_gap_survival` plug-in only
  supplies the constant `C_sf` to an abstract summability statement:
    1. **Explicit `SU(2)` Exponential Chart & Exact Haar Jacobian:**
       - Defines `expSU2 : (Fin 3 → ℝ) → SU2Mat` via the unit-quaternion
         parametrization `A ↦ (cos r, sinc(r) • A)` where `r = euclidNorm3 A`
         and `sinc r := if r = 0 then 1 else Real.sin r / r`.
       - Proves `expSU2_zero`, `expSU2_neg : expSU2 (-A) = (expSU2 A)⁻¹`,
         `expSU2_halfReTr : halfReTr (expSU2 A) = Real.cos (euclidNorm3 A)`,
         and the exact small-field quadratic defect bound
         `|1 - halfReTr (expSU2 A) - sqNorm3 A / 2| ≤ sqNorm3 A ^ 2 / 24`.
       - Defines the exact `SU(2)` geodesic polar Haar Jacobian
         `su2HaarJacobian r := (sinc r) ^ 2` and proves the sharp global bound
         `|su2HaarJacobian r - (1 - r ^ 2 / 3)| ≤ r ^ 4 / 15` (with exact
         sharp upper constant `2 / 45`) and the logarithmic expansion
         `|Real.log (su2HaarJacobian r) + r ^ 2 / 3| ≤ r ^ 4 / 6` for `|r| ≤ 1`.
    2. **Small-Field Baker–Campbell–Hausdorff (BCH) Plaquette Expansion on `SU(2)`:**
       - Proves exact Hamilton quaternion multiplication correspondence
         `s3ToSU2_mul : s3ToSU2 p * s3ToSU2 q = s3ToSU2 (quatMul p q)`.
       - Defines the discrete lattice curvature `latticeCurvature A₁ A₂ A₃ A₄ := A₁ + A₂ - A₃ - A₄`
         and proves directly from `expSU2` quaternion multiplication that for
         `U_k = expSU2 (g • A_k)` with `euclidNorm3 A_k ≤ M`, `g > 0`, `g * M ≤ 1 / 4`:
         `|(1 - halfReTr (U₁ * U₂ * U₃⁻¹ * U₄⁻¹)) - (g ^ 2 / 2) * sqNorm3 (latticeCurvature A₁ A₂ A₃ A₄)|
           ≤ 8 * (g ^ 3 * M ^ 3 + g ^ 4 * M ^ 4)`.
    3. **Actual Gaussian Fluctuation Integral (Schur Complement) & Derived `O(g⁴)`
       Quartic Cumulant Remainder:**
       - For the coupled quadratic block action `quadAction a b c x y = (1/2)(a x² + 2 b x y + c y²)`
         (`c > 0`, `a c - b² > 0`), computes the exact Gaussian fluctuation integral over `y ∈ ℝ`:
         `quadFluctZ a b c x = exp (-(1/2) * schurEffCoupling a b c * x²) * √(2π / c)`
         where `schurEffCoupling a b c = a - b² / c > 0`, and
         `-log (quadFluctZ a b c x) = (1/2) * (a - b² / c) * x² - (1/2) * log (2π / c)`.
       - For a perturbed fluctuation action `quadAction a b c x y + R_int x y`:
         (a) Under a bounded small-field perturbation `|R_int x y| ≤ K * g⁴`, proves
             `|deltaEffAction a b c R_int x| ≤ K * g⁴`.
         (b) Under an unbounded quartic-growth perturbation `0 ≤ R_int x y ≤ K * g⁴ * (x⁴ + y⁴)`
             integrated over all `y ∈ ℝ`, derives the explicit Gaussian 4th-moment cumulant bound
             `0 ≤ deltaEffAction a b c R_int x ≤ quarticEffConst K M b c * g⁴`
             for `|x| ≤ M` whenever `quarticEffConst K M b c * g⁴ ≤ 1`.
       - Plugs `C_sf := quarticEffConst K M b c` directly into
         `BalabanSmallLargeFieldRG.summable_balabanErr` and
         `BalabanSmallLargeFieldRG.suN_balaban_continuum_mass_gap_survival` (`N = 2`).

  `what_it_does_not_establish`:
  - Establishes the single-link `SU(2)` exponential chart, exact Haar Jacobian expansion,
    single-plaquette small-field BCH defect expansion, 1D-fluctuation Gaussian Schur-complement
    integral with quartic cumulant remainder, and summability/mass-gap survival plug-in.
  - Does NOT construct the full 4D hypercubic multi-link gauge-fixed Balaban block-spin
    kernel, multi-variable matrix Schur complement with nonlocal Green-function decay,
    large-field polymer expansion, or the 4D continuum `SU(2)` Yang–Mills mass gap.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.Bridge.CompactGroupOSInstantiationBridge
import MathIR.YM.SU2HaarWeylPushforwardBridge
import MathIR.YM.BalabanSmallLargeFieldRGBridge

set_option maxHeartbeats 600000

open scoped BigOperators
open MeasureTheory Set Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.BalabanSmallLargeFieldRG

namespace MathIR.YM.SU2SmallFieldGaussianRGStep

-- ============================================================================
-- Section 1: Elementary Trigonometric & Haar Jacobian Small-Field Bounds
-- ============================================================================

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x)
    (h0 : 0 ≤ f 0) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ f r := by
  have hmono : MonotoneOn f (Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).continuousOn
    · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf x).deriv]
      exact hf' x (le_of_lt (by simpa [interior_Ici] using hx))
  exact le_trans h0 (hmono Set.self_mem_Ici hr hr)

/-- For `r ≥ 0`, `sin r ≤ r`. -/
theorem sin_le_self_of_nonneg {r : ℝ} (hr : 0 ≤ r) : Real.sin r ≤ r :=
  Real.sin_le hr

/-- For all `r : ℝ`, `1 - cos r ≤ r² / 2`. -/
theorem one_sub_cos_le_half_sq (r : ℝ) : 1 - Real.cos r ≤ r ^ 2 / 2 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 1 - Real.cos t ≤ t ^ 2 / 2 by
    rcases le_total 0 r with hr | hr
    · exact h r hr
    · have hneg := h (-r) (by linarith)
      rw [Real.cos_neg] at hneg
      linarith [show (-r) ^ 2 = r ^ 2 by ring]
  intro t ht
  have h0 := nonneg_of_deriv_nonneg
    (f := fun x => x ^ 2 / 2 - (1 - Real.cos x))
    (f' := fun x => x - Real.sin x)
    (fun x => by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        simpa [mul_comm] using ((hasDerivAt_pow 2 x).div_const 2)
      have h2 : HasDerivAt (fun x : ℝ => 1 - Real.cos x) (Real.sin x) x := by
        simpa using (Real.hasDerivAt_cos x).const_sub (1 : ℝ)
      exact h1.sub h2)
    (fun x hx => by linarith [sin_le_self_of_nonneg hx])
    (by simp) ht
  linarith

/-- For `r ≥ 0`, `r - r³ / 6 ≤ sin r`. -/
theorem sub_cube_div_six_le_sin {r : ℝ} (hr : 0 ≤ r) : r - r ^ 3 / 6 ≤ Real.sin r :=
  Real.sin_ge_sub_cube hr

/-- For all `r : ℝ`, `r² / 2 - r⁴ / 24 ≤ 1 - cos r`. -/
theorem half_sq_sub_quartic_le_one_sub_cos (r : ℝ) :
    r ^ 2 / 2 - r ^ 4 / 24 ≤ 1 - Real.cos r := by
  suffices h : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 - t ^ 4 / 24 ≤ 1 - Real.cos t by
    rcases le_total 0 r with hr | hr
    · exact h r hr
    · have hneg := h (-r) (by linarith)
      rw [Real.cos_neg] at hneg
      linarith [show (-r) ^ 2 = r ^ 2 by ring, show (-r) ^ 4 = r ^ 4 by ring]
  intro t ht
  have h0 := nonneg_of_deriv_nonneg
    (f := fun x => (1 - Real.cos x) - x ^ 2 / 2 + x ^ 4 / 24)
    (f' := fun x => Real.sin x - x + x ^ 3 / 6)
    (fun x => by
      have h1 : HasDerivAt (fun x : ℝ => 1 - Real.cos x) (Real.sin x) x := by
        simpa using (Real.hasDerivAt_cos x).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        simpa [mul_comm] using ((hasDerivAt_pow 2 x).div_const 2)
      have h3 : HasDerivAt (fun x : ℝ => x ^ 4 / 24) (x ^ 3 / 6) x := by
        have hp := (hasDerivAt_pow 4 x).div_const (24 : ℝ)
        rw [show ((4 : ℕ) : ℝ) * x ^ (4 - 1) / 24 = x ^ 3 / 6 by norm_num; ring] at hp
        exact hp
      exact (h1.sub h2).add h3)
    (fun x hx => by linarith [sub_cube_div_six_le_sin hx])
    (by simp) ht
  linarith

/-- **Exact Small-Field Cosine Defect Bound:**
    For every `r : ℝ`, `|1 - cos r - r² / 2| ≤ r⁴ / 24`. -/
theorem abs_one_sub_cos_sub_half_sq (r : ℝ) :
    |1 - Real.cos r - r ^ 2 / 2| ≤ r ^ 4 / 24 := by
  rw [abs_le]
  have h1 := one_sub_cos_le_half_sq r
  have h2 := half_sq_sub_quartic_le_one_sub_cos r
  have hr4 : 0 ≤ r ^ 4 / 24 := by positivity
  constructor <;> linarith

private lemma sin_le_poly5 {r : ℝ} (hr : 0 ≤ r) :
    Real.sin r ≤ r - r ^ 3 / 6 + r ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
    (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
    (fun x => by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (x ^ 2 / 2) x := by
        have hp := (hasDerivAt_pow 3 x).div_const (6 : ℝ)
        rw [show ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6 = x ^ 2 / 2 by norm_num; ring] at hp
        exact hp
      have h2 : HasDerivAt (fun x : ℝ => x ^ 5 / 120) (x ^ 4 / 24) x := by
        have hp := (hasDerivAt_pow 5 x).div_const (120 : ℝ)
        rw [show ((5 : ℕ) : ℝ) * x ^ (5 - 1) / 120 = x ^ 4 / 24 by norm_num; ring] at hp
        exact hp
      exact (((hasDerivAt_id x).sub h1).add h2).sub (Real.hasDerivAt_sin x))
    (fun x _ => by linarith [half_sq_sub_quartic_le_one_sub_cos x])
    (by simp) hr
  linarith

/-- For all `r : ℝ`, `1 - cos r ≤ r² / 2 - r⁴ / 24 + r⁶ / 720`. -/
theorem one_sub_cos_le_poly6 (r : ℝ) :
    1 - Real.cos r ≤ r ^ 2 / 2 - r ^ 4 / 24 + r ^ 6 / 720 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 1 - Real.cos t ≤ t ^ 2 / 2 - t ^ 4 / 24 + t ^ 6 / 720 by
    rcases le_total 0 r with hr | hr
    · exact h r hr
    · have hneg := h (-r) (by linarith)
      rw [Real.cos_neg] at hneg
      linarith [show (-r) ^ 2 = r ^ 2 by ring,
                show (-r) ^ 4 = r ^ 4 by ring,
                show (-r) ^ 6 = r ^ 6 by ring]
  intro t ht
  have h0 := nonneg_of_deriv_nonneg
    (f := fun x => x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 - (1 - Real.cos x))
    (f' := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
    (fun x => by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        simpa [mul_comm] using ((hasDerivAt_pow 2 x).div_const 2)
      have h2 : HasDerivAt (fun x : ℝ => x ^ 4 / 24) (x ^ 3 / 6) x := by
        have hp := (hasDerivAt_pow 4 x).div_const (24 : ℝ)
        rw [show ((4 : ℕ) : ℝ) * x ^ (4 - 1) / 24 = x ^ 3 / 6 by norm_num; ring] at hp
        exact hp
      have h3 : HasDerivAt (fun x : ℝ => x ^ 6 / 720) (x ^ 5 / 120) x := by
        have hp := (hasDerivAt_pow 6 x).div_const (720 : ℝ)
        rw [show ((6 : ℕ) : ℝ) * x ^ (6 - 1) / 720 = x ^ 5 / 120 by norm_num; ring] at hp
        exact hp
      have h4 : HasDerivAt (fun x : ℝ => 1 - Real.cos x) (Real.sin x) x := by
        simpa using (Real.hasDerivAt_cos x).const_sub (1 : ℝ)
      exact ((h1.sub h2).add h3).sub h4)
    (fun x hx => by linarith [sin_le_poly5 hx])
    (by simp) ht
  linarith

/-- Analytic `sinc` function `sinc r = sin r / r` with removable singularity `sinc 0 = 1`. -/
noncomputable def sinc (r : ℝ) : ℝ :=
  if r = 0 then 1 else Real.sin r / r

@[simp] theorem sinc_zero : sinc 0 = 1 := by simp [sinc]

theorem sinc_neg (r : ℝ) : sinc (-r) = sinc r := by
  unfold sinc
  by_cases hr : r = 0
  · simp [hr]
  · have hneg : -r ≠ 0 := neg_ne_zero.mpr hr
    simp [hr, hneg, Real.sin_neg, neg_div_neg_eq]

theorem sinc_mul_self (r : ℝ) : sinc r * r = Real.sin r := by
  unfold sinc
  by_cases hr : r = 0
  · simp [hr]
  · simp [hr, div_mul_cancel₀ _ hr]

theorem abs_sinc_sub_one_le (r : ℝ) : |sinc r - 1| ≤ r ^ 2 / 6 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → |sinc t - 1| ≤ t ^ 2 / 6 by
    rcases le_total 0 r with hr | hr
    · exact h r hr
    · have hneg := h (-r) (by linarith)
      simpa [sinc_neg] using hneg
  intro t ht
  by_cases ht0 : t = 0
  · simp [ht0]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    unfold sinc
    simp only [ht0, ↓reduceIte]
    have h1 : Real.sin t ≤ t := sin_le_self_of_nonneg ht
    have h2 : t - t ^ 3 / 6 ≤ Real.sin t := sub_cube_div_six_le_sin ht
    rw [abs_le]
    constructor
    · have : -(t ^ 2 / 6) * t ≤ (Real.sin t / t - 1) * t := by
        have hrew : (Real.sin t / t - 1) * t = Real.sin t - t := by
          field_simp [ht0]
        rw [hrew]
        nlinarith
      nlinarith
    · have : (Real.sin t / t - 1) * t ≤ (t ^ 2 / 6) * t := by
        have hrew : (Real.sin t / t - 1) * t = Real.sin t - t := by
          field_simp [ht0]
        rw [hrew]
        have : 0 ≤ t ^ 3 / 6 := by positivity
        linarith
      nlinarith

/-- Exact `SU(2)` geodesic polar Haar Jacobian in exponential coordinates `su(2) ≅ ℝ³`:
    `J(r) = (sin r / r)² = (sinc r)²`. -/
noncomputable def su2HaarJacobian (r : ℝ) : ℝ :=
  (sinc r) ^ 2

@[simp] theorem su2HaarJacobian_zero : su2HaarJacobian 0 = 1 := by
  simp [su2HaarJacobian]

theorem su2HaarJacobian_nonneg (r : ℝ) : 0 ≤ su2HaarJacobian r :=
  sq_nonneg _

theorem su2HaarJacobian_eq_one_sub_cos_two {r : ℝ} (hr : r ≠ 0) :
    su2HaarJacobian r = (1 - Real.cos (2 * r)) / (2 * r ^ 2) := by
  unfold su2HaarJacobian sinc
  simp only [hr, ↓reduceIte]
  have hcos2 : 1 - Real.cos (2 * r) = 2 * Real.sin r ^ 2 := by
    have h1 := Real.cos_two_mul r
    have h2 := Real.cos_sq_add_sin_sq r
    linarith
  rw [hcos2]
  field_simp [hr]

/-- **Exact Global Two-Sided Expansion of the `SU(2)` Haar Jacobian:**
    For every `r : ℝ`, `1 - r² / 3 ≤ su2HaarJacobian r ≤ 1 - r² / 3 + (2 / 45) * r⁴`. -/
theorem su2HaarJacobian_bounds (r : ℝ) :
    1 - r ^ 2 / 3 ≤ su2HaarJacobian r ∧
    su2HaarJacobian r ≤ 1 - r ^ 2 / 3 + (2 / 45) * r ^ 4 := by
  by_cases hr : r = 0
  · subst hr
    norm_num [su2HaarJacobian]
  · rw [su2HaarJacobian_eq_one_sub_cos_two hr]
    have hden_pos : 0 < 2 * r ^ 2 := by positivity
    have hlo := half_sq_sub_quartic_le_one_sub_cos (2 * r)
    have hhi := one_sub_cos_le_poly6 (2 * r)
    constructor
    · rw [le_div_iff₀ hden_pos]
      linarith
    · rw [div_le_iff₀ hden_pos]
      linarith

/-- **Small-Field `SU(2)` Haar Jacobian Error Bound:**
    For every `r : ℝ`, `|su2HaarJacobian r - (1 - r² / 3)| ≤ r⁴ / 15`. -/
theorem abs_su2HaarJacobian_sub_quad (r : ℝ) :
    |su2HaarJacobian r - (1 - r ^ 2 / 3)| ≤ r ^ 4 / 15 := by
  rcases su2HaarJacobian_bounds r with ⟨hlo, hhi⟩
  have hr4 : 0 ≤ r ^ 4 := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- **Small-Field Logarithmic `SU(2)` Haar Jacobian Expansion:**
    For `|r| ≤ 1`, `su2HaarJacobian r ≥ 2 / 3 > 0` and
    `|Real.log (su2HaarJacobian r) + r² / 3| ≤ r⁴ / 6`. -/
theorem abs_log_su2HaarJacobian_add_third_sq {r : ℝ} (hr : |r| ≤ 1) :
    |Real.log (su2HaarJacobian r) + r ^ 2 / 3| ≤ r ^ 4 / 6 := by
  have hr2_le : r ^ 2 ≤ 1 := by
    have h1 := sq_le_sq.mpr (show |r| ≤ |1| by simpa using hr)
    simpa using h1
  have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
  rcases su2HaarJacobian_bounds r with ⟨hlo, hhi⟩
  set J := su2HaarJacobian r with hJ_def
  set u := 1 - J with hu_def
  have hJ_ge : (2 : ℝ) / 3 ≤ J := by linarith
  have hJ_pos : 0 < J := by linarith
  have hu_le : u ≤ r ^ 2 / 3 := by linarith
  have hu_nn : 0 ≤ u := by
    have hr4_le : r ^ 4 ≤ r ^ 2 := by nlinarith
    linarith
  have hlog_upper : Real.log J ≤ -u := by
    have h := Real.log_le_sub_one_of_pos hJ_pos
    linarith
  have hlog_lower : -u / J ≤ Real.log J := by
    have hinv_pos : 0 < J⁻¹ := inv_pos.mpr hJ_pos
    have h := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at h
    have hrew : J⁻¹ - 1 = u / J := by
      have hJ_ne : J ≠ 0 := ne_of_gt hJ_pos
      field_simp [hJ_ne]
      linarith
    rw [hrew] at h
    rw [neg_div]
    linarith
  have hu_sq_le : u ^ 2 / J ≤ r ^ 4 / 6 := by
    have hu2 : u ^ 2 ≤ (r ^ 2 / 3) ^ 2 := by nlinarith
    have hdiv : u ^ 2 / J ≤ (r ^ 2 / 3) ^ 2 / (2 / 3) := by
      calc u ^ 2 / J ≤ (r ^ 2 / 3) ^ 2 / J :=
            div_le_div_of_nonneg_right hu2 (le_of_lt hJ_pos)
        _ ≤ (r ^ 2 / 3) ^ 2 / (2 / 3) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hJ_ge
    linarith
  have hdiff : -u / J = -u - u ^ 2 / J := by
    have hJ_ne : J ≠ 0 := ne_of_gt hJ_pos
    field_simp [hJ_ne]
    ring
  rw [abs_le]
  constructor
  · linarith
  · have hr4_nn : 0 ≤ r ^ 4 := by positivity
    linarith

-- ============================================================================
-- Section 2: 3D Euclidean Algebra & Explicit SU(2) Exponential Chart `expSU2`
-- ============================================================================

/-- Squared Euclidean norm on `su(2) ≅ ℝ³` (`Fin 3 → ℝ`). -/
def sqNorm3 (A : Fin 3 → ℝ) : ℝ :=
  A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2

/-- Euclidean norm on `su(2) ≅ ℝ³`. -/
noncomputable def euclidNorm3 (A : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (sqNorm3 A)

/-- Standard Euclidean inner product on `ℝ³`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard 3D cross product (twice the `su(2)` Lie bracket) on `ℝ³`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma sqNorm3_nonneg (A : Fin 3 → ℝ) : 0 ≤ sqNorm3 A := by
  unfold sqNorm3; positivity

lemma euclidNorm3_nonneg (A : Fin 3 → ℝ) : 0 ≤ euclidNorm3 A :=
  Real.sqrt_nonneg _

lemma euclidNorm3_sq (A : Fin 3 → ℝ) : euclidNorm3 A ^ 2 = sqNorm3 A :=
  Real.sq_sqrt (sqNorm3_nonneg A)

lemma sqNorm3_zero : sqNorm3 0 = 0 := by simp [sqNorm3]

lemma euclidNorm3_zero : euclidNorm3 0 = 0 := by simp [euclidNorm3, sqNorm3]

lemma sqNorm3_neg (A : Fin 3 → ℝ) : sqNorm3 (-A) = sqNorm3 A := by
  simp [sqNorm3]

lemma euclidNorm3_neg (A : Fin 3 → ℝ) : euclidNorm3 (-A) = euclidNorm3 A := by
  simp [euclidNorm3, sqNorm3_neg]

lemma sqNorm3_smul (c : ℝ) (A : Fin 3 → ℝ) : sqNorm3 (c • A) = c ^ 2 * sqNorm3 A := by
  simp only [sqNorm3, Pi.smul_apply, smul_eq_mul]
  ring

lemma euclidNorm3_smul (c : ℝ) (A : Fin 3 → ℝ) :
    euclidNorm3 (c • A) = |c| * euclidNorm3 A := by
  unfold euclidNorm3
  rw [sqNorm3_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Lagrange's 3D identity: `‖u‖² ‖v‖² - ⟨u, v⟩² = ‖u × v‖²`. -/
lemma lagrange_identity3 (u v : Fin 3 → ℝ) :
    sqNorm3 u * sqNorm3 v - dot3 u v ^ 2 = sqNorm3 (cross3 u v) := by
  simp only [sqNorm3, dot3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma abs_dot3_le (u v : Fin 3 → ℝ) :
    |dot3 u v| ≤ euclidNorm3 u * euclidNorm3 v := by
  have hlag := lagrange_identity3 u v
  have hsq : dot3 u v ^ 2 ≤ (euclidNorm3 u * euclidNorm3 v) ^ 2 := by
    rw [mul_pow, euclidNorm3_sq, euclidNorm3_sq]
    linarith [sqNorm3_nonneg (cross3 u v)]
  have hprod_nn : 0 ≤ euclidNorm3 u * euclidNorm3 v :=
    mul_nonneg (euclidNorm3_nonneg u) (euclidNorm3_nonneg v)
  nlinarith [sq_abs (dot3 u v), abs_nonneg (dot3 u v)]

lemma euclidNorm3_cross3_le (u v : Fin 3 → ℝ) :
    euclidNorm3 (cross3 u v) ≤ euclidNorm3 u * euclidNorm3 v := by
  have hlag := lagrange_identity3 u v
  have hsq : sqNorm3 (cross3 u v) ≤ (euclidNorm3 u * euclidNorm3 v) ^ 2 := by
    rw [mul_pow, euclidNorm3_sq, euclidNorm3_sq]
    linarith [sq_nonneg (dot3 u v)]
  have hprod_nn : 0 ≤ euclidNorm3 u * euclidNorm3 v :=
    mul_nonneg (euclidNorm3_nonneg u) (euclidNorm3_nonneg v)
  calc euclidNorm3 (cross3 u v)
      = Real.sqrt (sqNorm3 (cross3 u v)) := rfl
    _ ≤ Real.sqrt ((euclidNorm3 u * euclidNorm3 v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = euclidNorm3 u * euclidNorm3 v := Real.sqrt_sq hprod_nn

lemma sqNorm3_add (u v : Fin 3 → ℝ) :
    sqNorm3 (u + v) = sqNorm3 u + 2 * dot3 u v + sqNorm3 v := by
  simp only [sqNorm3, dot3, Pi.add_apply]
  ring

lemma euclidNorm3_add_le (u v : Fin 3 → ℝ) :
    euclidNorm3 (u + v) ≤ euclidNorm3 u + euclidNorm3 v := by
  have hcs := abs_dot3_le u v
  have hle : dot3 u v ≤ euclidNorm3 u * euclidNorm3 v := (abs_le.mp hcs).2
  have hsq : sqNorm3 (u + v) ≤ (euclidNorm3 u + euclidNorm3 v) ^ 2 := by
    rw [sqNorm3_add]
    nlinarith [euclidNorm3_sq u, euclidNorm3_sq v]
  have hsum_nn : 0 ≤ euclidNorm3 u + euclidNorm3 v :=
    add_nonneg (euclidNorm3_nonneg u) (euclidNorm3_nonneg v)
  calc euclidNorm3 (u + v)
      = Real.sqrt (sqNorm3 (u + v)) := rfl
    _ ≤ Real.sqrt ((euclidNorm3 u + euclidNorm3 v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = euclidNorm3 u + euclidNorm3 v := Real.sqrt_sq hsum_nn

lemma dot3_add_left (u v w : Fin 3 → ℝ) : dot3 (u + v) w = dot3 u w + dot3 v w := by
  simp only [dot3, Pi.add_apply]; ring

lemma dot3_add_right (u v w : Fin 3 → ℝ) : dot3 u (v + w) = dot3 u v + dot3 u w := by
  simp only [dot3, Pi.add_apply]; ring

lemma dot3_sub_left (u v w : Fin 3 → ℝ) : dot3 (u - v) w = dot3 u w - dot3 v w := by
  simp only [dot3, Pi.sub_apply]; ring

lemma dot3_sub_right (u v w : Fin 3 → ℝ) : dot3 u (v - w) = dot3 u v - dot3 u w := by
  simp only [dot3, Pi.sub_apply]; ring

/-- Unit quaternion `expQuat A = (cos r, sinc(r) • A) ∈ S³` for `A ∈ su(2) ≅ ℝ³`. -/
noncomputable def expQuat (A : Fin 3 → ℝ) : S3 :=
  let r := euclidNorm3 A
  ⟨![Real.cos r, sinc r * A 0, sinc r * A 1, sinc r * A 2], by
    unfold sqNorm4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hnorm : (sinc r * A 0) ^ 2 + (sinc r * A 1) ^ 2 + (sinc r * A 2) ^ 2 =
        (sinc r * r) ^ 2 := by
      have hsq : A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 = r ^ 2 := (euclidNorm3_sq A).symm
      calc (sinc r * A 0) ^ 2 + (sinc r * A 1) ^ 2 + (sinc r * A 2) ^ 2
          = sinc r ^ 2 * (A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2) := by ring
        _ = sinc r ^ 2 * r ^ 2 := by rw [hsq]
        _ = (sinc r * r) ^ 2 := by ring
    rw [show Real.cos r ^ 2 + (sinc r * A 0) ^ 2 + (sinc r * A 1) ^ 2 + (sinc r * A 2) ^ 2 =
        Real.cos r ^ 2 + ((sinc r * A 0) ^ 2 + (sinc r * A 1) ^ 2 + (sinc r * A 2) ^ 2) by ring]
    rw [hnorm, sinc_mul_self]
    exact Real.cos_sq_add_sin_sq r⟩

/-- **Explicit `SU(2)` Exponential Chart `expSU2 : (Fin 3 → ℝ) → SU2Mat`:**
    Maps `A ∈ ℝ³` to the `SU(2)` matrix corresponding to the unit quaternion
    `(cos ‖A‖, (sin ‖A‖ / ‖A‖) • A)`. -/
noncomputable def expSU2 (A : Fin 3 → ℝ) : SU2Mat :=
  s3ToSU2 (expQuat A)

lemma halfReTr_s3ToSU2 (q : S3) : halfReTr (s3ToSU2 q) = q.1 0 := by
  rw [halfReTr_eq_coord0]
  exact congrArg (fun x : S3 => x.1 0) (su2ToS3Homeomorph.right_inv q)

theorem expSU2_zero : expSU2 0 = 1 := by
  apply SU2Mat.ext
  change (expSU2 0).val = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  ext r c
  fin_cases r <;> fin_cases c <;>
    apply Complex.ext <;>
    simp [expSU2, expQuat, s3ToSU2, euclidNorm3_zero, sinc_zero]

theorem expSU2_neg (A : Fin 3 → ℝ) : expSU2 (-A) = (expSU2 A)⁻¹ := by
  apply SU2Mat.ext
  change (expSU2 (-A)).val = star (expSU2 A).val
  ext r c
  fin_cases r <;> fin_cases c <;>
    apply Complex.ext <;>
    simp [expSU2, expQuat, s3ToSU2, euclidNorm3_neg, Matrix.star_apply]

/-- Exact half real trace of `expSU2 A`: `halfReTr (expSU2 A) = cos ‖A‖`. -/
theorem expSU2_halfReTr (A : Fin 3 → ℝ) :
    halfReTr (expSU2 A) = Real.cos (euclidNorm3 A) := by
  unfold expSU2
  rw [halfReTr_s3ToSU2]
  rfl

/-- **Exact Small-Field Quadratic Defect Expansion for `expSU2`:**
    For every `A : Fin 3 → ℝ`, `|1 - halfReTr (expSU2 A) - ‖A‖² / 2| ≤ ‖A‖⁴ / 24`. -/
theorem expSU2_small_field_defect (A : Fin 3 → ℝ) :
    |1 - halfReTr (expSU2 A) - sqNorm3 A / 2| ≤ sqNorm3 A ^ 2 / 24 := by
  rw [expSU2_halfReTr]
  have h := abs_one_sub_cos_sub_half_sq (euclidNorm3 A)
  have h2 : euclidNorm3 A ^ 2 = sqNorm3 A := euclidNorm3_sq A
  have h4 : euclidNorm3 A ^ 4 = sqNorm3 A ^ 2 := by
    calc euclidNorm3 A ^ 4 = (euclidNorm3 A ^ 2) ^ 2 := by ring
      _ = sqNorm3 A ^ 2 := by rw [h2]
  rwa [h2, h4] at h

-- ============================================================================
-- Section 3: Small-Field BCH Plaquette Expansion on SU(2)
-- ============================================================================

/-- Imaginary 3-vector part of a unit quaternion `q ∈ S³`. -/
def quatImag (q : S3) : Fin 3 → ℝ :=
  ![q.1 1, q.1 2, q.1 3]

/-- Hamilton quaternion product on `S³`. -/
def quatMul (p q : S3) : S3 :=
  ⟨![p.1 0 * q.1 0 - (p.1 1 * q.1 1 + p.1 2 * q.1 2 + p.1 3 * q.1 3),
     p.1 0 * q.1 1 + p.1 1 * q.1 0 + (p.1 2 * q.1 3 - p.1 3 * q.1 2),
     p.1 0 * q.1 2 + p.1 2 * q.1 0 + (p.1 3 * q.1 1 - p.1 1 * q.1 3),
     p.1 0 * q.1 3 + p.1 3 * q.1 0 + (p.1 1 * q.1 2 - p.1 2 * q.1 1)], by
    unfold sqNorm4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hp : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 = 1 := p.2
    have hq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 = 1 := q.2
    nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1), sq_nonneg (p.1 2), sq_nonneg (p.1 3),
               sq_nonneg (q.1 0), sq_nonneg (q.1 1), sq_nonneg (q.1 2), sq_nonneg (q.1 3),
               mul_one (1 : ℝ)]⟩

/-- Exact homomorphism `s3ToSU2 p * s3ToSU2 q = s3ToSU2 (quatMul p q)`. -/
theorem s3ToSU2_mul (p q : S3) :
    s3ToSU2 p * s3ToSU2 q = s3ToSU2 (quatMul p q) := by
  apply SU2Mat.ext
  change (s3ToSU2 p).val * (s3ToSU2 q).val = (s3ToSU2 (quatMul p q)).val
  ext r c
  fin_cases r <;> fin_cases c <;>
    apply Complex.ext <;>
    simp [s3ToSU2, quatMul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

lemma quatMul_coord0 (p q : S3) :
    (quatMul p q).1 0 = p.1 0 * q.1 0 - dot3 (quatImag p) (quatImag q) := by
  simp [quatMul, dot3, quatImag]

lemma quatMul_imag (p q : S3) :
    quatImag (quatMul p q) =
      p.1 0 • quatImag q + q.1 0 • quatImag p + cross3 (quatImag p) (quatImag q) := by
  funext i
  fin_cases i <;>
    simp [quatMul, quatImag, cross3] <;>
    ring

lemma abs_coord0_le_one (q : S3) : |q.1 0| ≤ 1 := by
  have hq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 = 1 := q.2
  have hsq : q.1 0 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2), sq_nonneg (q.1 3)]
  rw [abs_le]
  exact ⟨by nlinarith, by nlinarith⟩

lemma expQuat_coord0 (X : Fin 3 → ℝ) :
    (expQuat X).1 0 = Real.cos (euclidNorm3 X) := rfl

lemma expQuat_imag (X : Fin 3 → ℝ) :
    quatImag (expQuat X) = sinc (euclidNorm3 X) • X := by
  funext i
  fin_cases i <;> simp [expQuat, quatImag]

/-- Two-factor small-field quaternion product approximation for `expQuat X * expQuat Y`. -/
lemma expQuat_mul_small_field {X Y : Fin 3 → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hX : euclidNorm3 X ≤ δ) (hY : euclidNorm3 Y ≤ δ) :
    |(quatMul (expQuat X) (expQuat Y)).1 0 - (1 - sqNorm3 (X + Y) / 2)| ≤ (2 / 3) * δ ^ 4 ∧
    euclidNorm3 (quatImag (quatMul (expQuat X) (expQuat Y)) - (X + Y)) ≤ (4 / 3) * δ ^ 2 := by
  set p := expQuat X
  set q := expQuat Y
  set cX := p.1 0
  set cY := q.1 0
  set vX := quatImag p
  set vY := quatImag q
  have hrX_nn : 0 ≤ euclidNorm3 X := euclidNorm3_nonneg X
  have hrY_nn : 0 ≤ euclidNorm3 Y := euclidNorm3_nonneg Y
  have hsqX_le : sqNorm3 X ≤ δ ^ 2 := by
    rw [← euclidNorm3_sq]; nlinarith
  have hsqY_le : sqNorm3 Y ≤ δ ^ 2 := by
    rw [← euclidNorm3_sq]; nlinarith
  have hcX_err : |cX - (1 - sqNorm3 X / 2)| ≤ δ ^ 4 / 24 := by
    have h := abs_one_sub_cos_sub_half_sq (euclidNorm3 X)
    have h2 := euclidNorm3_sq X
    have h4 : euclidNorm3 X ^ 4 = sqNorm3 X ^ 2 := by
      calc euclidNorm3 X ^ 4 = (euclidNorm3 X ^ 2) ^ 2 := by ring
        _ = sqNorm3 X ^ 2 := by rw [h2]
    rw [h2, h4] at h
    have heq : |cX - (1 - sqNorm3 X / 2)| = |1 - Real.cos (euclidNorm3 X) - sqNorm3 X / 2| := by
      rw [← abs_neg]; congr 1; simp [cX, p, expQuat_coord0]; ring
    rw [heq]
    have hsq4 : sqNorm3 X ^ 2 ≤ δ ^ 4 := by nlinarith [sqNorm3_nonneg X]
    linarith
  have hcY_err : |cY - (1 - sqNorm3 Y / 2)| ≤ δ ^ 4 / 24 := by
    have h := abs_one_sub_cos_sub_half_sq (euclidNorm3 Y)
    have h2 := euclidNorm3_sq Y
    have h4 : euclidNorm3 Y ^ 4 = sqNorm3 Y ^ 2 := by
      calc euclidNorm3 Y ^ 4 = (euclidNorm3 Y ^ 2) ^ 2 := by ring
        _ = sqNorm3 Y ^ 2 := by rw [h2]
    rw [h2, h4] at h
    have heq : |cY - (1 - sqNorm3 Y / 2)| = |1 - Real.cos (euclidNorm3 Y) - sqNorm3 Y / 2| := by
      rw [← abs_neg]; congr 1; simp [cY, q, expQuat_coord0]; ring
    rw [heq]
    have hsq4 : sqNorm3 Y ^ 2 ≤ δ ^ 4 := by nlinarith [sqNorm3_nonneg Y]
    linarith
  have hcX_sub1 : |cX - 1| ≤ δ ^ 2 / 2 := by
    have h1 := one_sub_cos_le_half_sq (euclidNorm3 X)
    have h2 : 0 ≤ 1 - Real.cos (euclidNorm3 X) := by linarith [Real.cos_le_one (euclidNorm3 X)]
    rw [euclidNorm3_sq] at h1
    have heq : |cX - 1| = 1 - Real.cos (euclidNorm3 X) := by
      rw [← abs_neg, show -(cX - 1) = 1 - Real.cos (euclidNorm3 X) by simp [cX, p, expQuat_coord0]]
      exact abs_of_nonneg h2
    rw [heq]; linarith
  have hcY_sub1 : |cY - 1| ≤ δ ^ 2 / 2 := by
    have h1 := one_sub_cos_le_half_sq (euclidNorm3 Y)
    have h2 : 0 ≤ 1 - Real.cos (euclidNorm3 Y) := by linarith [Real.cos_le_one (euclidNorm3 Y)]
    rw [euclidNorm3_sq] at h1
    have heq : |cY - 1| = 1 - Real.cos (euclidNorm3 Y) := by
      rw [← abs_neg, show -(cY - 1) = 1 - Real.cos (euclidNorm3 Y) by simp [cY, q, expQuat_coord0]]
      exact abs_of_nonneg h2
    rw [heq]; linarith
  have hvX_norm : euclidNorm3 vX ≤ δ := by
    have h1 : euclidNorm3 vX = |Real.sin (euclidNorm3 X)| := by
      change euclidNorm3 (quatImag (expQuat X)) = _
      rw [expQuat_imag, euclidNorm3_smul]
      calc |sinc (euclidNorm3 X)| * euclidNorm3 X
          = |sinc (euclidNorm3 X)| * |euclidNorm3 X| := by rw [abs_of_nonneg hrX_nn]
        _ = |sinc (euclidNorm3 X) * euclidNorm3 X| := (abs_mul _ _).symm
        _ = |Real.sin (euclidNorm3 X)| := by rw [sinc_mul_self]
    rw [h1]
    have hsin : |Real.sin (euclidNorm3 X)| ≤ euclidNorm3 X := by
      have := Real.abs_sin_le_abs (x := euclidNorm3 X)
      rwa [abs_of_nonneg hrX_nn] at this
    linarith
  have hvY_norm : euclidNorm3 vY ≤ δ := by
    have h1 : euclidNorm3 vY = |Real.sin (euclidNorm3 Y)| := by
      change euclidNorm3 (quatImag (expQuat Y)) = _
      rw [expQuat_imag, euclidNorm3_smul]
      calc |sinc (euclidNorm3 Y)| * euclidNorm3 Y
          = |sinc (euclidNorm3 Y)| * |euclidNorm3 Y| := by rw [abs_of_nonneg hrY_nn]
        _ = |sinc (euclidNorm3 Y) * euclidNorm3 Y| := (abs_mul _ _).symm
        _ = |Real.sin (euclidNorm3 Y)| := by rw [sinc_mul_self]
    rw [h1]
    have hsin : |Real.sin (euclidNorm3 Y)| ≤ euclidNorm3 Y := by
      have := Real.abs_sin_le_abs (x := euclidNorm3 Y)
      rwa [abs_of_nonneg hrY_nn] at this
    linarith
  have hvX_diff : euclidNorm3 (vX - X) ≤ δ ^ 3 / 6 := by
    have hrew : vX - X = (sinc (euclidNorm3 X) - 1) • X := by
      funext i; simp [vX, p, expQuat_imag]; ring
    rw [hrew, euclidNorm3_smul]
    have hs := abs_sinc_sub_one_le (euclidNorm3 X)
    rw [euclidNorm3_sq] at hs
    calc |sinc (euclidNorm3 X) - 1| * euclidNorm3 X
        ≤ (sqNorm3 X / 6) * δ :=
          mul_le_mul hs hX hrX_nn (div_nonneg (sqNorm3_nonneg X) (by norm_num))
      _ ≤ (δ ^ 2 / 6) * δ := by nlinarith
      _ = δ ^ 3 / 6 := by ring
  have hvY_diff : euclidNorm3 (vY - Y) ≤ δ ^ 3 / 6 := by
    have hrew : vY - Y = (sinc (euclidNorm3 Y) - 1) • Y := by
      funext i; simp [vY, q, expQuat_imag]; ring
    rw [hrew, euclidNorm3_smul]
    have hs := abs_sinc_sub_one_le (euclidNorm3 Y)
    rw [euclidNorm3_sq] at hs
    calc |sinc (euclidNorm3 Y) - 1| * euclidNorm3 Y
        ≤ (sqNorm3 Y / 6) * δ :=
          mul_le_mul hs hY hrY_nn (div_nonneg (sqNorm3_nonneg Y) (by norm_num))
      _ ≤ (δ ^ 2 / 6) * δ := by nlinarith
      _ = δ ^ 3 / 6 := by ring
  constructor
  · -- Coordinate 0 bound
    rw [quatMul_coord0, sqNorm3_add]
    have hprod_id :
        cX * cY - (1 - (sqNorm3 X + sqNorm3 Y) / 2) =
          (cX - (1 - sqNorm3 X / 2)) * cY +
          (1 - sqNorm3 X / 2) * (cY - (1 - sqNorm3 Y / 2)) +
          (sqNorm3 X / 2) * (sqNorm3 Y / 2) := by ring
    have hcY_abs : |cY| ≤ 1 := abs_coord0_le_one q
    have h1mX_abs : |1 - sqNorm3 X / 2| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sqNorm3_nonneg X]
    have hprod_err : |cX * cY - (1 - (sqNorm3 X + sqNorm3 Y) / 2)| ≤ δ ^ 4 / 3 := by
      rw [hprod_id]
      have ht1 : |(cX - (1 - sqNorm3 X / 2)) * cY| ≤ δ ^ 4 / 24 := by
        rw [abs_mul]
        calc |cX - (1 - sqNorm3 X / 2)| * |cY|
            ≤ (δ ^ 4 / 24) * 1 := mul_le_mul hcX_err hcY_abs (abs_nonneg _) (by positivity)
          _ = δ ^ 4 / 24 := mul_one _
      have ht2 : |(1 - sqNorm3 X / 2) * (cY - (1 - sqNorm3 Y / 2))| ≤ δ ^ 4 / 24 := by
        rw [abs_mul]
        calc |1 - sqNorm3 X / 2| * |cY - (1 - sqNorm3 Y / 2)|
            ≤ 1 * (δ ^ 4 / 24) := mul_le_mul h1mX_abs hcY_err (abs_nonneg _) zero_le_one
          _ = δ ^ 4 / 24 := one_mul _
      have ht3 : |(sqNorm3 X / 2) * (sqNorm3 Y / 2)| ≤ δ ^ 4 / 4 := by
        rw [abs_of_nonneg (by positivity [sqNorm3_nonneg X, sqNorm3_nonneg Y])]
        nlinarith [sqNorm3_nonneg X, sqNorm3_nonneg Y]
      have htri := abs_add_le ((cX - (1 - sqNorm3 X / 2)) * cY +
          (1 - sqNorm3 X / 2) * (cY - (1 - sqNorm3 Y / 2))) ((sqNorm3 X / 2) * (sqNorm3 Y / 2))
      have htri2 := abs_add_le ((cX - (1 - sqNorm3 X / 2)) * cY)
          ((1 - sqNorm3 X / 2) * (cY - (1 - sqNorm3 Y / 2)))
      linarith
    have hdot_id : dot3 vX vY - dot3 X Y = dot3 (vX - X) vY + dot3 X (vY - Y) := by
      rw [dot3_sub_left, dot3_sub_right]; ring
    have hdot_err : |dot3 vX vY - dot3 X Y| ≤ δ ^ 4 / 3 := by
      rw [hdot_id]
      have hd1 : |dot3 (vX - X) vY| ≤ δ ^ 4 / 6 := by
        calc |dot3 (vX - X) vY|
            ≤ euclidNorm3 (vX - X) * euclidNorm3 vY := abs_dot3_le _ _
          _ ≤ (δ ^ 3 / 6) * δ :=
              mul_le_mul hvX_diff hvY_norm (euclidNorm3_nonneg _) (by positivity)
          _ = δ ^ 4 / 6 := by ring
      have hd2 : |dot3 X (vY - Y)| ≤ δ ^ 4 / 6 := by
        calc |dot3 X (vY - Y)|
            ≤ euclidNorm3 X * euclidNorm3 (vY - Y) := abs_dot3_le _ _
          _ ≤ δ * (δ ^ 3 / 6) :=
              mul_le_mul hX hvY_diff (euclidNorm3_nonneg _) hδ0
          _ = δ ^ 4 / 6 := by ring
      linarith [abs_add_le (dot3 (vX - X) vY) (dot3 X (vY - Y))]
    have hcomb :
        cX * cY - dot3 vX vY - (1 - (sqNorm3 X + 2 * dot3 X Y + sqNorm3 Y) / 2) =
          (cX * cY - (1 - (sqNorm3 X + sqNorm3 Y) / 2)) - (dot3 vX vY - dot3 X Y) := by ring
    rw [hcomb]
    linarith [abs_sub (cX * cY - (1 - (sqNorm3 X + sqNorm3 Y) / 2)) (dot3 vX vY - dot3 X Y)]
  · -- Imaginary 3-vector bound
    rw [quatMul_imag]
    have hdecomp :
        cX • vY + cY • vX + cross3 vX vY - (X + Y) =
          ((cX - 1) • vY + (vY - Y)) + (((cY - 1) • vX + (vX - X)) + cross3 vX vY) := by
      funext i; simp; ring
    rw [hdecomp]
    have hn1 : euclidNorm3 ((cX - 1) • vY) ≤ δ ^ 3 / 2 := by
      rw [euclidNorm3_smul]
      calc |cX - 1| * euclidNorm3 vY
          ≤ (δ ^ 2 / 2) * δ := mul_le_mul hcX_sub1 hvY_norm (euclidNorm3_nonneg _) (by positivity)
        _ = δ ^ 3 / 2 := by ring
    have hn2 : euclidNorm3 ((cY - 1) • vX) ≤ δ ^ 3 / 2 := by
      rw [euclidNorm3_smul]
      calc |cY - 1| * euclidNorm3 vX
          ≤ (δ ^ 2 / 2) * δ := mul_le_mul hcY_sub1 hvX_norm (euclidNorm3_nonneg _) (by positivity)
        _ = δ ^ 3 / 2 := by ring
    have hn3 : euclidNorm3 (cross3 vX vY) ≤ δ ^ 2 := by
      calc euclidNorm3 (cross3 vX vY)
          ≤ euclidNorm3 vX * euclidNorm3 vY := euclidNorm3_cross3_le vX vY
        _ ≤ δ * δ := mul_le_mul hvX_norm hvY_norm (euclidNorm3_nonneg _) hδ0
        _ = δ ^ 2 := by ring
    have htri1 := euclidNorm3_add_le ((cX - 1) • vY + (vY - Y))
        (((cY - 1) • vX + (vX - X)) + cross3 vX vY)
    have htri2 := euclidNorm3_add_le ((cX - 1) • vY) (vY - Y)
    have htri3 := euclidNorm3_add_le ((cY - 1) • vX + (vX - X)) (cross3 vX vY)
    have htri4 := euclidNorm3_add_le ((cY - 1) • vX) (vX - X)
    have hδ3 : δ ^ 3 ≤ δ ^ 2 / 4 := by nlinarith [sq_nonneg δ]
    linarith

/-- **Four-Factor Small-Field BCH Expansion on `SU(2)`:**
    For any four Lie-algebra elements `X₁, X₂, X₃, X₄ ∈ ℝ³` with `euclidNorm3 X_k ≤ δ`
    and `0 ≤ δ ≤ 1 / 4`:
    `|(1 - halfReTr (expSU2 X₁ * expSU2 X₂ * expSU2 X₃ * expSU2 X₄)) - ‖X₁ + X₂ + X₃ + X₄‖² / 2|
      ≤ 8 * (δ³ + δ⁴)`. -/
theorem expSU2_four_mul_bch_defect
    (X₁ X₂ X₃ X₄ : Fin 3 → ℝ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (h1 : euclidNorm3 X₁ ≤ δ) (h2 : euclidNorm3 X₂ ≤ δ)
    (h3 : euclidNorm3 X₃ ≤ δ) (h4 : euclidNorm3 X₄ ≤ δ) :
    |(1 - halfReTr (expSU2 X₁ * expSU2 X₂ * expSU2 X₃ * expSU2 X₄)) -
        sqNorm3 (X₁ + X₂ + X₃ + X₄) / 2| ≤ 8 * (δ ^ 3 + δ ^ 4) := by
  set p12 := quatMul (expQuat X₁) (expQuat X₂)
  set p34 := quatMul (expQuat X₃) (expQuat X₄)
  set A := X₁ + X₂
  set B := X₃ + X₄
  have hmul : expSU2 X₁ * expSU2 X₂ * expSU2 X₃ * expSU2 X₄ = s3ToSU2 (quatMul p12 p34) := by
    unfold expSU2
    rw [mul_assoc (s3ToSU2 (expQuat X₁) * s3ToSU2 (expQuat X₂)),
      s3ToSU2_mul, s3ToSU2_mul, s3ToSU2_mul]
  rw [hmul, halfReTr_s3ToSU2, quatMul_coord0]
  rcases expQuat_mul_small_field hδ0 hδ h1 h2 with ⟨hc12, hv12⟩
  rcases expQuat_mul_small_field hδ0 hδ h3 h4 with ⟨hc34, hv34⟩
  have hA_norm : euclidNorm3 A ≤ 2 * δ := by
    linarith [euclidNorm3_add_le X₁ X₂]
  have hB_norm : euclidNorm3 B ≤ 2 * δ := by
    linarith [euclidNorm3_add_le X₃ X₄]
  have hsqA_le : sqNorm3 A ≤ 4 * δ ^ 2 := by
    rw [← euclidNorm3_sq]; nlinarith [euclidNorm3_nonneg A]
  have hsqB_le : sqNorm3 B ≤ 4 * δ ^ 2 := by
    rw [← euclidNorm3_sq]; nlinarith [euclidNorm3_nonneg B]
  have hprod_id :
      p12.1 0 * p34.1 0 - (1 - (sqNorm3 A + sqNorm3 B) / 2) =
        (p12.1 0 - (1 - sqNorm3 A / 2)) * p34.1 0 +
        (1 - sqNorm3 A / 2) * (p34.1 0 - (1 - sqNorm3 B / 2)) +
        (sqNorm3 A / 2) * (sqNorm3 B / 2) := by ring
  have hp34_abs : |p34.1 0| ≤ 1 := abs_coord0_le_one p34
  have h1mA_abs : |1 - sqNorm3 A / 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sqNorm3_nonneg A]
  have hprod_err : |p12.1 0 * p34.1 0 - (1 - (sqNorm3 A + sqNorm3 B) / 2)| ≤ (16 / 3) * δ ^ 4 := by
    rw [hprod_id]
    have ht1 : |(p12.1 0 - (1 - sqNorm3 A / 2)) * p34.1 0| ≤ (2 / 3) * δ ^ 4 := by
      rw [abs_mul]
      calc |p12.1 0 - (1 - sqNorm3 A / 2)| * |p34.1 0|
          ≤ ((2 / 3) * δ ^ 4) * 1 := mul_le_mul hc12 hp34_abs (abs_nonneg _) (by positivity)
        _ = (2 / 3) * δ ^ 4 := mul_one _
    have ht2 : |(1 - sqNorm3 A / 2) * (p34.1 0 - (1 - sqNorm3 B / 2))| ≤ (2 / 3) * δ ^ 4 := by
      rw [abs_mul]
      calc |1 - sqNorm3 A / 2| * |p34.1 0 - (1 - sqNorm3 B / 2)|
          ≤ 1 * ((2 / 3) * δ ^ 4) := mul_le_mul h1mA_abs hc34 (abs_nonneg _) zero_le_one
        _ = (2 / 3) * δ ^ 4 := one_mul _
    have ht3 : |(sqNorm3 A / 2) * (sqNorm3 B / 2)| ≤ 4 * δ ^ 4 := by
      rw [abs_of_nonneg (by positivity [sqNorm3_nonneg A, sqNorm3_nonneg B])]
      nlinarith [sqNorm3_nonneg A, sqNorm3_nonneg B]
    have htri1 := abs_add_le ((p12.1 0 - (1 - sqNorm3 A / 2)) * p34.1 0 +
        (1 - sqNorm3 A / 2) * (p34.1 0 - (1 - sqNorm3 B / 2))) ((sqNorm3 A / 2) * (sqNorm3 B / 2))
    have htri2 := abs_add_le ((p12.1 0 - (1 - sqNorm3 A / 2)) * p34.1 0)
        ((1 - sqNorm3 A / 2) * (p34.1 0 - (1 - sqNorm3 B / 2)))
    linarith
  set w12 := quatImag p12 - A
  set w34 := quatImag p34 - B
  have hdot_id : dot3 (quatImag p12) (quatImag p34) - dot3 A B =
      dot3 A w34 + dot3 w12 B + dot3 w12 w34 := by
    have h12 : quatImag p12 = A + w12 := by simp [w12]
    have h34 : quatImag p34 = B + w34 := by simp [w34]
    rw [h12, h34]
    simp only [dot3_add_left, dot3_add_right]
    ring
  have hdot_err : |dot3 (quatImag p12) (quatImag p34) - dot3 A B| ≤
      (16 / 3) * δ ^ 3 + (16 / 9) * δ ^ 4 := by
    rw [hdot_id]
    have hd1 : |dot3 A w34| ≤ (8 / 3) * δ ^ 3 := by
      calc |dot3 A w34| ≤ euclidNorm3 A * euclidNorm3 w34 := abs_dot3_le _ _
        _ ≤ (2 * δ) * ((4 / 3) * δ ^ 2) :=
            mul_le_mul hA_norm hv34 (euclidNorm3_nonneg _) (by positivity)
        _ = (8 / 3) * δ ^ 3 := by ring
    have hd2 : |dot3 w12 B| ≤ (8 / 3) * δ ^ 3 := by
      calc |dot3 w12 B| ≤ euclidNorm3 w12 * euclidNorm3 B := abs_dot3_le _ _
        _ ≤ ((4 / 3) * δ ^ 2) * (2 * δ) :=
            mul_le_mul hv12 hB_norm (euclidNorm3_nonneg _) (by positivity)
        _ = (8 / 3) * δ ^ 3 := by ring
    have hd3 : |dot3 w12 w34| ≤ (16 / 9) * δ ^ 4 := by
      calc |dot3 w12 w34| ≤ euclidNorm3 w12 * euclidNorm3 w34 := abs_dot3_le _ _
        _ ≤ ((4 / 3) * δ ^ 2) * ((4 / 3) * δ ^ 2) :=
            mul_le_mul hv12 hv34 (euclidNorm3_nonneg _) (by positivity)
        _ = (16 / 9) * δ ^ 4 := by ring
    have htri1 := abs_add_le (dot3 A w34 + dot3 w12 B) (dot3 w12 w34)
    have htri2 := abs_add_le (dot3 A w34) (dot3 w12 B)
    linarith
  have hsum_sq : sqNorm3 (X₁ + X₂ + X₃ + X₄) = sqNorm3 A + 2 * dot3 A B + sqNorm3 B := by
    have hrew : X₁ + X₂ + X₃ + X₄ = A + B := by simp [A, B, add_assoc]
    rw [hrew, sqNorm3_add]
  rw [hsum_sq]
  have hcomb :
      1 - (p12.1 0 * p34.1 0 - dot3 (quatImag p12) (quatImag p34)) -
          (sqNorm3 A + 2 * dot3 A B + sqNorm3 B) / 2 =
        (dot3 (quatImag p12) (quatImag p34) - dot3 A B) -
          (p12.1 0 * p34.1 0 - (1 - (sqNorm3 A + sqNorm3 B) / 2)) := by ring
  rw [hcomb]
  have htri := abs_sub (dot3 (quatImag p12) (quatImag p34) - dot3 A B)
      (p12.1 0 * p34.1 0 - (1 - (sqNorm3 A + sqNorm3 B) / 2))
  have hδ3_nn : 0 ≤ δ ^ 3 := by positivity
  have hδ4_nn : 0 ≤ δ ^ 4 := by positivity
  linarith

/-- Discrete lattice curvature `F_p(A) = A₁ + A₂ - A₃ - A₄ ∈ su(2) ≅ ℝ³` around a plaquette. -/
def latticeCurvature (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  A₁ + A₂ - A₃ - A₄

/-- **Small-Field `SU(2)` Plaquette BCH Defect Estimate:**
    For 4 links `U_k = expSU2 (g • A_k)` around a plaquette with coupling `g > 0`,
    `euclidNorm3 A_k ≤ M`, and `g * M ≤ 1 / 4`:
    `|(1 - halfReTr (U₁ * U₂ * U₃⁻¹ * U₄⁻¹)) - (g² / 2) * ‖F_p(A)‖²|
      ≤ 8 * (g³ M³ + g⁴ M⁴)`. -/
theorem su2_plaquette_bch_small_field_defect
    (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) {g M : ℝ}
    (hg : 0 < g) (hM : 0 ≤ M) (hgM : g * M ≤ 1 / 4)
    (h1 : euclidNorm3 A₁ ≤ M) (h2 : euclidNorm3 A₂ ≤ M)
    (h3 : euclidNorm3 A₃ ≤ M) (h4 : euclidNorm3 A₄ ≤ M) :
    |(1 - halfReTr (expSU2 (g • A₁) * expSU2 (g • A₂) *
          (expSU2 (g • A₃))⁻¹ * (expSU2 (g • A₄))⁻¹)) -
        (g ^ 2 / 2) * sqNorm3 (latticeCurvature A₁ A₂ A₃ A₄)|
      ≤ 8 * (g ^ 3 * M ^ 3 + g ^ 4 * M ^ 4) := by
  rw [← expSU2_neg (g • A₃), ← expSU2_neg (g • A₄)]
  have hg_abs : |g| = g := abs_of_pos hg
  have hX1 : euclidNorm3 (g • A₁) ≤ g * M := by
    rw [euclidNorm3_smul, hg_abs]; exact mul_le_mul_of_nonneg_left h1 (le_of_lt hg)
  have hX2 : euclidNorm3 (g • A₂) ≤ g * M := by
    rw [euclidNorm3_smul, hg_abs]; exact mul_le_mul_of_nonneg_left h2 (le_of_lt hg)
  have hX3 : euclidNorm3 (-(g • A₃)) ≤ g * M := by
    rw [euclidNorm3_neg, euclidNorm3_smul, hg_abs]; exact mul_le_mul_of_nonneg_left h3 (le_of_lt hg)
  have hX4 : euclidNorm3 (-(g • A₄)) ≤ g * M := by
    rw [euclidNorm3_neg, euclidNorm3_smul, hg_abs]; exact mul_le_mul_of_nonneg_left h4 (le_of_lt hg)
  have hbase := expSU2_four_mul_bch_defect
    (g • A₁) (g • A₂) (-(g • A₃)) (-(g • A₄))
    (mul_nonneg (le_of_lt hg) hM) hgM hX1 hX2 hX3 hX4
  have hsum : g • A₁ + g • A₂ + -(g • A₃) + -(g • A₄) =
      g • latticeCurvature A₁ A₂ A₃ A₄ := by
    funext i
    simp [latticeCurvature]
    ring
  rw [hsum, sqNorm3_smul] at hbase
  have hrew1 : g ^ 2 * sqNorm3 (latticeCurvature A₁ A₂ A₃ A₄) / 2 =
      g ^ 2 / 2 * sqNorm3 (latticeCurvature A₁ A₂ A₃ A₄) := by ring
  have hrew2 : 8 * ((g * M) ^ 3 + (g * M) ^ 4) = 8 * (g ^ 3 * M ^ 3 + g ^ 4 * M ^ 4) := by ring
  rwa [hrew1, hrew2] at hbase

-- ============================================================================
-- Section 4: Actual Gaussian Fluctuation Integral (Schur Complement) &
--            Derived O(g⁴) Quartic Cumulant Remainder
-- ============================================================================

/-- Coupled quadratic small-field block action `S_quad(x, y) = (1/2)(a x² + 2 b x y + c y²)`. -/
noncomputable def quadAction (a b c x y : ℝ) : ℝ :=
  (1 / 2) * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2)

/-- Exact Schur-complement effective coarse coupling `a_eff = a - b² / c`. -/
noncomputable def schurEffCoupling (a b c : ℝ) : ℝ :=
  a - b ^ 2 / c

/-- Strict positivity of the Schur-complement effective coupling when `c > 0` and `a c - b² > 0`. -/
theorem schurEffCoupling_pos {a b c : ℝ} (hc : 0 < c) (hdet : 0 < a * c - b ^ 2) :
    0 < schurEffCoupling a b c := by
  unfold schurEffCoupling
  rw [sub_pos, div_lt_iff₀ hc]
  linarith

/-- Completing the square identity for `quadAction`. -/
lemma quadAction_complete_square {a b c : ℝ} (hc : c ≠ 0) (x y : ℝ) :
    quadAction a b c x y =
      (1 / 2) * schurEffCoupling a b c * x ^ 2 + (c / 2) * (y + (b / c) * x) ^ 2 := by
  unfold quadAction schurEffCoupling
  field_simp [hc]
  ring

/-- Unperturbed Gaussian fluctuation partition function `Z_quad(x) = ∫ y, exp(-S_quad(x, y)) dy`. -/
noncomputable def quadFluctZ (a b c x : ℝ) : ℝ :=
  ∫ y : ℝ, Real.exp (-quadAction a b c x y)

/-- **Exact Gaussian Fluctuation Integral (Schur Complement):**
    For `c > 0`, integrating out the fine fluctuation field `y ∈ ℝ` yields the exact
    Schur-complement coarse weight `exp(-(1/2) a_eff x²) * √(2π / c)`. -/
theorem quadFluctZ_eq {a b c : ℝ} (hc : 0 < c) (x : ℝ) :
    quadFluctZ a b c x =
      Real.exp (-(1 / 2) * schurEffCoupling a b c * x ^ 2) * Real.sqrt (2 * Real.pi / c) := by
  unfold quadFluctZ
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hfun : (fun y : ℝ => Real.exp (-quadAction a b c x y)) =
      fun y : ℝ => Real.exp (-(1 / 2) * schurEffCoupling a b c * x ^ 2) *
        Real.exp (-(c / 2) * (y + (b / c) * x) ^ 2) := by
    funext y
    rw [quadAction_complete_square hc_ne x y, ← Real.exp_add]
    congr 1; ring
  rw [hfun, integral_const_mul, integral_add_right_eq_self (fun y : ℝ => Real.exp (-(c / 2) * y ^ 2)),
    integral_gaussian (c / 2)]
  congr 2
  field_simp [hc_ne]

theorem quadFluctZ_pos {a b c : ℝ} (hc : 0 < c) (x : ℝ) : 0 < quadFluctZ a b c x := by
  rw [quadFluctZ_eq hc x]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- **Exact Schur-Complement Effective Action & Log-Determinant Shift:**
    `-log Z_quad(x) = (1/2) (a - b² / c) x² - (1/2) log (2π / c)`. -/
theorem quadFluctEffAction_eq {a b c : ℝ} (hc : 0 < c) (x : ℝ) :
    -Real.log (quadFluctZ a b c x) =
      (1 / 2) * schurEffCoupling a b c * x ^ 2 - (1 / 2) * Real.log (2 * Real.pi / c) := by
  rw [quadFluctZ_eq hc x]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi / c) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hsqrt_pos),
    Real.log_exp, Real.log_sqrt (by positivity [Real.pi_pos])]
  ring

/-- Perturbed fluctuation partition function with small-field interaction `R_int(x, y)`. -/
noncomputable def pertFluctZ (a b c : ℝ) (R_int : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, Real.exp (-(quadAction a b c x y + R_int x y))

/-- Effective action shift `ΔS_eff(x) = (-log Z_pert(x)) - (-log Z_quad(x))`. -/
noncomputable def deltaEffAction (a b c : ℝ) (R_int : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (-Real.log (pertFluctZ a b c R_int x)) - (-Real.log (quadFluctZ a b c x))

private lemma integrable_quadFluct {a b c : ℝ} (hc : 0 < c) (x : ℝ) :
    Integrable (fun y : ℝ => Real.exp (-quadAction a b c x y)) := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hfun : (fun y : ℝ => Real.exp (-quadAction a b c x y)) =
      fun y : ℝ => Real.exp (-(1 / 2) * schurEffCoupling a b c * x ^ 2) *
        Real.exp (-(c / 2) * (y + (b / c) * x) ^ 2) := by
    funext y
    rw [quadAction_complete_square hc_ne x y, ← Real.exp_add]
    congr 1; ring
  rw [hfun]
  have hbase : Integrable (fun y : ℝ => Real.exp (-(c / 2) * y ^ 2)) :=
    integrable_exp_neg_mul_sq (by linarith)
  exact (hbase.comp_add_right ((b / c) * x)).const_mul _

/-- **Small-Field Effective Action Error Bound (Bounded Perturbation):**
    If `|R_int(x, y)| ≤ B` (`B ≥ 0`) for all `y ∈ ℝ`, then `|ΔS_eff(x)| ≤ B`. -/
theorem abs_deltaEffAction_le_of_bounded
    {a b c B : ℝ} (hc : 0 < c)
    (R_int : ℝ → ℝ → ℝ) (x : ℝ)
    (hmeas : AEStronglyMeasurable (fun y : ℝ => Real.exp (-(quadAction a b c x y + R_int x y))) volume)
    (hbound : ∀ y : ℝ, |R_int x y| ≤ B) :
    |deltaEffAction a b c R_int x| ≤ B := by
  have hint_q : Integrable (fun y : ℝ => Real.exp (-quadAction a b c x y)) :=
    integrable_quadFluct hc x
  have hpw_hi : ∀ y : ℝ, Real.exp (-(quadAction a b c x y + R_int x y)) ≤
      Real.exp B * Real.exp (-quadAction a b c x y) := by
    intro y
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := (abs_le.mp (hbound y)).1
    linarith
  have hpw_lo : ∀ y : ℝ, Real.exp (-B) * Real.exp (-quadAction a b c x y) ≤
      Real.exp (-(quadAction a b c x y + R_int x y)) := by
    intro y
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := (abs_le.mp (hbound y)).2
    linarith
  have hint_p : Integrable (fun y : ℝ => Real.exp (-(quadAction a b c x y + R_int x y))) := by
    refine Integrable.mono' (hint_q.const_mul (Real.exp B)) hmeas (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    exact hpw_hi y
  have hZ_hi : pertFluctZ a b c R_int x ≤ Real.exp B * quadFluctZ a b c x := by
    unfold pertFluctZ quadFluctZ
    rw [← integral_const_mul]
    exact integral_mono hint_p (hint_q.const_mul (Real.exp B)) hpw_hi
  have hZ_lo : Real.exp (-B) * quadFluctZ a b c x ≤ pertFluctZ a b c R_int x := by
    unfold pertFluctZ quadFluctZ
    rw [← integral_const_mul]
    exact integral_mono (hint_q.const_mul (Real.exp (-B))) hint_p hpw_lo
  have hZq_pos : 0 < quadFluctZ a b c x := quadFluctZ_pos hc x
  have hZp_pos : 0 < pertFluctZ a b c R_int x :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZq_pos) hZ_lo
  have hlog_hi : Real.log (pertFluctZ a b c R_int x) ≤ B + Real.log (quadFluctZ a b c x) := by
    calc Real.log (pertFluctZ a b c R_int x)
        ≤ Real.log (Real.exp B * quadFluctZ a b c x) := Real.log_le_log hZp_pos hZ_hi
      _ = B + Real.log (quadFluctZ a b c x) := by
          rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZq_pos), Real.log_exp]
  have hlog_lo : -B + Real.log (quadFluctZ a b c x) ≤ Real.log (pertFluctZ a b c R_int x) := by
    calc -B + Real.log (quadFluctZ a b c x)
        = Real.log (Real.exp (-B) * quadFluctZ a b c x) := by
          rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZq_pos), Real.log_exp]
      _ ≤ Real.log (pertFluctZ a b c R_int x) :=
          Real.log_le_log (mul_pos (Real.exp_pos _) hZq_pos) hZ_lo
  unfold deltaEffAction
  rw [abs_le]
  constructor <;> linarith

/-- Explicit small-field quartic cumulant constant derived from the Gaussian 4th moment:
    `C_sf(K, M, b, c) = 2 * K * (M⁴ + 8 * ((b / c)⁴ * M⁴ + 46 / c²))`. -/
noncomputable def quarticEffConst (K M b c : ℝ) : ℝ :=
  2 * K * (M ^ 4 + 8 * ((b / c) ^ 4 * M ^ 4 + 46 / c ^ 2))

theorem quarticEffConst_nonneg {K M b c : ℝ} (hK : 0 ≤ K) :
    0 ≤ quarticEffConst K M b c := by
  unfold quarticEffConst
  positivity

private lemma pow4_le_exp_quad {c : ℝ} (hc : 0 < c) (z : ℝ) :
    z ^ 4 ≤ (32 / c ^ 2) * Real.exp ((c / 4) * z ^ 2) := by
  have ht_nn : 0 ≤ (c / 4) * z ^ 2 := by positivity
  have hexp : ((c / 4) * z ^ 2) ^ 2 / 2 ≤ Real.exp ((c / 4) * z ^ 2) := by
    have h := Real.sum_le_exp_of_nonneg ht_nn 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hkey : z ^ 4 = (32 / c ^ 2) * (((c / 4) * z ^ 2) ^ 2 / 2) := by
    have hc_ne : c ≠ 0 := ne_of_gt hc
    field_simp [hc_ne]
    ring
  rw [hkey]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma gaussian_fourth_moment_le {c : ℝ} (hc : 0 < c) :
    ∫ z : ℝ, z ^ 4 * Real.exp (-(c / 2) * z ^ 2) ≤ (46 / c ^ 2) * Real.sqrt (2 * Real.pi / c) := by
  have hpw : ∀ z : ℝ, z ^ 4 * Real.exp (-(c / 2) * z ^ 2) ≤
      (32 / c ^ 2) * Real.exp (-(c / 4) * z ^ 2) := by
    intro z
    have h1 := pow4_le_exp_quad hc z
    have h2 : Real.exp ((c / 4) * z ^ 2) * Real.exp (-(c / 2) * z ^ 2) =
        Real.exp (-(c / 4) * z ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc z ^ 4 * Real.exp (-(c / 2) * z ^ 2)
        ≤ ((32 / c ^ 2) * Real.exp ((c / 4) * z ^ 2)) * Real.exp (-(c / 2) * z ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = (32 / c ^ 2) * Real.exp (-(c / 4) * z ^ 2) := by rw [mul_assoc, h2]
  have hint_dom : Integrable (fun z : ℝ => (32 / c ^ 2) * Real.exp (-(c / 4) * z ^ 2)) :=
    (integrable_exp_neg_mul_sq (by linarith)).const_mul _
  have hint_lhs : Integrable (fun z : ℝ => z ^ 4 * Real.exp (-(c / 2) * z ^ 2)) := by
    refine Integrable.mono' hint_dom
      ((continuous_pow 4).mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_pow 2))))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (le_of_lt (Real.exp_pos _)))]
    exact hpw z
  have hmono : ∫ z : ℝ, z ^ 4 * Real.exp (-(c / 2) * z ^ 2) ≤
      (32 / c ^ 2) * Real.sqrt (Real.pi / (c / 4)) := by
    calc ∫ z : ℝ, z ^ 4 * Real.exp (-(c / 2) * z ^ 2)
        ≤ ∫ z : ℝ, (32 / c ^ 2) * Real.exp (-(c / 4) * z ^ 2) :=
          integral_mono hint_lhs hint_dom hpw
      _ = (32 / c ^ 2) * ∫ z : ℝ, Real.exp (-(c / 4) * z ^ 2) := integral_const_mul _ _
      _ = (32 / c ^ 2) * Real.sqrt (Real.pi / (c / 4)) := by rw [integral_gaussian (c / 4)]
  have hsqrt_rel : Real.sqrt (Real.pi / (c / 4)) = Real.sqrt 2 * Real.sqrt (2 * Real.pi / c) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    have hc_ne : c ≠ 0 := ne_of_gt hc
    field_simp [hc_ne]
    ring
  have h32sqrt2 : 32 * Real.sqrt 2 ≤ (46 : ℝ) := by
    have hsq : (32 * Real.sqrt 2) ^ 2 ≤ (46 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * Real.pi / c) := Real.sqrt_nonneg _
  rw [hsqrt_rel] at hmono
  calc ∫ z : ℝ, z ^ 4 * Real.exp (-(c / 2) * z ^ 2)
      ≤ (32 / c ^ 2) * (Real.sqrt 2 * Real.sqrt (2 * Real.pi / c)) := hmono
    _ = ((32 * Real.sqrt 2) / c ^ 2) * Real.sqrt (2 * Real.pi / c) := by ring
    _ ≤ (46 / c ^ 2) * Real.sqrt (2 * Real.pi / c) := by
        apply mul_le_mul_of_nonneg_right _ hsqrt_nn
        exact div_le_div_of_nonneg_right h32sqrt2 (sq_nonneg c)

private lemma add_pow_four_le (u v : ℝ) : (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
  have h1 : 0 ≤ (u - v) ^ 2 * (7 * u ^ 2 + 10 * u * v + 7 * v ^ 2) := by
    apply mul_nonneg (sq_nonneg _)
    nlinarith [sq_nonneg (u + v), sq_nonneg u, sq_nonneg v]
  linarith

private lemma neg_log_one_sub_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ 2 * u := by
  have hpos : 0 < 1 - u := by linarith
  have hinv_pos : 0 < (1 - u)⁻¹ := inv_pos.mpr hpos
  have h := Real.log_le_sub_one_of_pos hinv_pos
  rw [Real.log_inv] at h
  have hfrac : (1 - u)⁻¹ - 1 ≤ 2 * u := by
    have hrew : (1 - u)⁻¹ - 1 = u / (1 - u) := by
      have hne : 1 - u ≠ 0 := ne_of_gt hpos
      field_simp [hne]; ring
    rw [hrew, div_le_iff₀ hpos]
    nlinarith
  linarith

/-- **Derived `O(g⁴)` Quartic Cumulant Effective Action Bound (Unbounded `y ∈ ℝ`):**
    For a small-field quartic-plus-Jacobian interaction `0 ≤ R_int(x, y) ≤ K * g⁴ * (x⁴ + y⁴)`
    integrated over the entire fluctuation line `y ∈ ℝ`, on the coarse small-field domain
    `|x| ≤ M` with `quarticEffConst K M b c * g⁴ ≤ 1`, the effective action shift satisfies:
    `0 ≤ deltaEffAction a b c R_int x ≤ quarticEffConst K M b c * g⁴`. -/
theorem deltaEffAction_quartic_cumulant_bound
    {a b c K M g : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (R_int : ℝ → ℝ → ℝ) (x : ℝ) (hx : |x| ≤ M)
    (hmeas : AEStronglyMeasurable (fun y : ℝ => Real.exp (-(quadAction a b c x y + R_int x y))) volume)
    (hR_nn : ∀ y : ℝ, 0 ≤ R_int x y)
    (hR_le : ∀ y : ℝ, R_int x y ≤ K * g ^ 4 * (x ^ 4 + y ^ 4))
    (hsmall : quarticEffConst K M b c * g ^ 4 ≤ 1) :
    0 ≤ deltaEffAction a b c R_int x ∧
    deltaEffAction a b c R_int x ≤ quarticEffConst K M b c * g ^ 4 := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hint_q : Integrable (fun y : ℝ => Real.exp (-quadAction a b c x y)) :=
    integrable_quadFluct hc x
  have hpw_upper : ∀ y : ℝ, Real.exp (-(quadAction a b c x y + R_int x y)) ≤
      Real.exp (-quadAction a b c x y) := by
    intro y
    apply Real.exp_le_exp.mpr
    linarith [hR_nn y]
  have hint_p : Integrable (fun y : ℝ => Real.exp (-(quadAction a b c x y + R_int x y))) := by
    refine Integrable.mono' hint_q hmeas (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    exact hpw_upper y
  -- Step 1: Upper bound Z_pert ≤ Z_quad (gives ΔS_eff ≥ 0)
  have hZ_upper : pertFluctZ a b c R_int x ≤ quadFluctZ a b c x :=
    integral_mono hint_p hint_q hpw_upper
  -- Step 2: Lower bound Z_pert via exp(-R) ≥ 1 - R and Gaussian 4th moment
  set E_x : ℝ := Real.exp (-(1 / 2) * schurEffCoupling a b c * x ^ 2) with hEx_def
  have hEx_pos : 0 < E_x := Real.exp_pos _
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi / c) := by
    have hpi : 0 < Real.pi := Real.pi_pos; positivity
  set μ : ℝ := -(b / c) * x with hμ_def
  have hy4_bound : ∀ y : ℝ,
      (x ^ 4 + y ^ 4) * Real.exp (-quadAction a b c x y) ≤
        E_x * ((x ^ 4 + 8 * μ ^ 4) * Real.exp (-(c / 2) * (y - μ) ^ 2) +
          8 * ((y - μ) ^ 4 * Real.exp (-(c / 2) * (y - μ) ^ 2))) := by
    intro y
    have hq : Real.exp (-quadAction a b c x y) = E_x * Real.exp (-(c / 2) * (y - μ) ^ 2) := by
      rw [quadAction_complete_square hc_ne x y, hEx_def, hμ_def, ← Real.exp_add]
      congr 1; ring
    have hp4 : y ^ 4 ≤ 8 * ((y - μ) ^ 4 + μ ^ 4) := by
      simpa [sub_add_cancel] using add_pow_four_le (y - μ) μ
    rw [hq]
    have hexp_nn : 0 ≤ E_x * Real.exp (-(c / 2) * (y - μ) ^ 2) :=
      mul_nonneg (le_of_lt hEx_pos) (le_of_lt (Real.exp_pos _))
    nlinarith [Real.exp_pos (-(c / 2) * (y - μ) ^ 2)]
  have hint_g1 : Integrable (fun y : ℝ => Real.exp (-(c / 2) * (y - μ) ^ 2)) := by
    simpa [sub_eq_add_neg] using
      (integrable_exp_neg_mul_sq (by linarith : 0 < c / 2)).comp_add_right (-μ)
  have hint_g4 : Integrable (fun y : ℝ => (y - μ) ^ 4 * Real.exp (-(c / 2) * (y - μ) ^ 2)) := by
    have hbase : Integrable (fun z : ℝ => z ^ 4 * Real.exp (-(c / 2) * z ^ 2)) := by
      refine Integrable.mono' ((integrable_exp_neg_mul_sq (by linarith : 0 < c / 4)).const_mul (32 / c ^ 2))
        ((continuous_pow 4).mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (le_of_lt (Real.exp_pos _)))]
      have h1 := pow4_le_exp_quad hc z
      have h2 : Real.exp ((c / 4) * z ^ 2) * Real.exp (-(c / 2) * z ^ 2) =
          Real.exp (-(c / 4) * z ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc z ^ 4 * Real.exp (-(c / 2) * z ^ 2)
          ≤ ((32 / c ^ 2) * Real.exp ((c / 4) * z ^ 2)) * Real.exp (-(c / 2) * z ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
        _ = (32 / c ^ 2) * Real.exp (-(c / 4) * z ^ 2) := by rw [mul_assoc, h2]
    simpa [sub_eq_add_neg] using hbase.comp_add_right (-μ)
  set D : ℝ → ℝ := fun y =>
    E_x * ((x ^ 4 + 8 * μ ^ 4) * Real.exp (-(c / 2) * (y - μ) ^ 2) +
      8 * ((y - μ) ^ 4 * Real.exp (-(c / 2) * (y - μ) ^ 2)))
  have hint_D : Integrable D := by
    have hsum : Integrable (fun y : ℝ =>
        (x ^ 4 + 8 * μ ^ 4) * Real.exp (-(c / 2) * (y - μ) ^ 2) +
        8 * ((y - μ) ^ 4 * Real.exp (-(c / 2) * (y - μ) ^ 2))) :=
      (hint_g1.const_mul (x ^ 4 + 8 * μ ^ 4)).add (hint_g4.const_mul 8)
    exact hsum.const_mul E_x
  have hlow_pw : ∀ y : ℝ,
      Real.exp (-quadAction a b c x y) - K * g ^ 4 * D y ≤
        Real.exp (-(quadAction a b c x y + R_int x y)) := by
    intro y
    have hexp_ge : 1 - R_int x y ≤ Real.exp (-R_int x y) := by
      linarith [Real.add_one_le_exp (-R_int x y)]
    have hmul : (1 - R_int x y) * Real.exp (-quadAction a b c x y) ≤
        Real.exp (-(quadAction a b c x y + R_int x y)) := by
      have hrew : Real.exp (-(quadAction a b c x y + R_int x y)) =
          Real.exp (-R_int x y) * Real.exp (-quadAction a b c x y) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hexp_ge (le_of_lt (Real.exp_pos _))
    have hR_bound : R_int x y * Real.exp (-quadAction a b c x y) ≤ K * g ^ 4 * D y := by
      calc R_int x y * Real.exp (-quadAction a b c x y)
          ≤ (K * g ^ 4 * (x ^ 4 + y ^ 4)) * Real.exp (-quadAction a b c x y) :=
            mul_le_mul_of_nonneg_right (hR_le y) (le_of_lt (Real.exp_pos _))
        _ = K * g ^ 4 * ((x ^ 4 + y ^ 4) * Real.exp (-quadAction a b c x y)) := by ring
        _ ≤ K * g ^ 4 * D y := mul_le_mul_of_nonneg_left (hy4_bound y) (by positivity)
    linarith
  have hInt_D : ∫ y : ℝ, D y ≤
      (M ^ 4 + 8 * ((b / c) ^ 4 * M ^ 4 + 46 / c ^ 2)) * quadFluctZ a b c x := by
    have hI1 : ∫ y : ℝ, Real.exp (-(c / 2) * (y - μ) ^ 2) = Real.sqrt (2 * Real.pi / c) := by
      have hsh : ∫ y : ℝ, Real.exp (-(c / 2) * (y - μ) ^ 2) =
          ∫ z : ℝ, Real.exp (-(c / 2) * z ^ 2) := by
        simp_rw [sub_eq_add_neg]
        exact integral_add_right_eq_self (fun z : ℝ => Real.exp (-(c / 2) * z ^ 2)) (-μ)
      rw [hsh, integral_gaussian (c / 2)]
      congr 1; field_simp [hc_ne]
    have hI4 : ∫ y : ℝ, (y - μ) ^ 4 * Real.exp (-(c / 2) * (y - μ) ^ 2) ≤
        (46 / c ^ 2) * Real.sqrt (2 * Real.pi / c) := by
      have hsh : ∫ y : ℝ, (y - μ) ^ 4 * Real.exp (-(c / 2) * (y - μ) ^ 2) =
          ∫ z : ℝ, z ^ 4 * Real.exp (-(c / 2) * z ^ 2) := by
        simp_rw [sub_eq_add_neg]
        exact integral_add_right_eq_self (fun z : ℝ => z ^ 4 * Real.exp (-(c / 2) * z ^ 2)) (-μ)
      rw [hsh]
      exact gaussian_fourth_moment_le hc
    have hD_eval : ∫ y : ℝ, D y =
        E_x * ((x ^ 4 + 8 * μ ^ 4) * Real.sqrt (2 * Real.pi / c) +
          8 * ∫ y : ℝ, (y - μ) ^ 4 * Real.exp (-(c / 2) * (y - μ) ^ 2)) := by
      dsimp only [D]
      rw [integral_const_mul,
        integral_add (hint_g1.const_mul (x ^ 4 + 8 * μ ^ 4)) (hint_g4.const_mul 8),
        integral_const_mul, integral_const_mul, hI1]
    have hx4_le : x ^ 4 ≤ M ^ 4 := by
      have hx' : |x| ≤ |M| := by rwa [abs_of_nonneg hM]
      have h1 : x ^ 2 ≤ M ^ 2 := sq_le_sq.mpr hx'
      nlinarith [sq_nonneg x]
    have hμ4_le : μ ^ 4 ≤ (b / c) ^ 4 * M ^ 4 := by
      have hμ_eq : μ ^ 4 = (b / c) ^ 4 * x ^ 4 := by rw [hμ_def]; ring
      rw [hμ_eq]
      exact mul_le_mul_of_nonneg_left hx4_le (by positivity)
    rw [hD_eval, quadFluctZ_eq hc x, ← hEx_def]
    have hstep : (x ^ 4 + 8 * μ ^ 4) * Real.sqrt (2 * Real.pi / c) +
        8 * ∫ y : ℝ, (y - μ) ^ 4 * Real.exp (-(c / 2) * (y - μ) ^ 2) ≤
        (M ^ 4 + 8 * ((b / c) ^ 4 * M ^ 4 + 46 / c ^ 2)) * Real.sqrt (2 * Real.pi / c) := by
      nlinarith
    have hstep2 := mul_le_mul_of_nonneg_left hstep (le_of_lt hEx_pos)
    linarith
  set u : ℝ := (quarticEffConst K M b c * g ^ 4) / 2 with hu_def
  have hu_nn : 0 ≤ u := by
    rw [hu_def]
    exact div_nonneg (mul_nonneg (quarticEffConst_nonneg (M := M) (b := b) (c := c) hK) (by positivity)) (by norm_num)
  have hu_le : u ≤ 1 / 2 := by rw [hu_def]; linarith
  have hZ_lower : (1 - u) * quadFluctZ a b c x ≤ pertFluctZ a b c R_int x := by
    have hint_sub : Integrable (fun y : ℝ => Real.exp (-quadAction a b c x y) - K * g ^ 4 * D y) :=
      hint_q.sub (hint_D.const_mul (K * g ^ 4))
    have hmono := integral_mono hint_sub hint_p hlow_pw
    rw [integral_sub hint_q (hint_D.const_mul (K * g ^ 4)), integral_const_mul] at hmono
    have hcoef : K * g ^ 4 * (M ^ 4 + 8 * ((b / c) ^ 4 * M ^ 4 + 46 / c ^ 2)) = u := by
      rw [hu_def, quarticEffConst]; ring
    have hD_scaled : K * g ^ 4 * ∫ y : ℝ, D y ≤ u * quadFluctZ a b c x := by
      calc K * g ^ 4 * ∫ y : ℝ, D y
          ≤ K * g ^ 4 * ((M ^ 4 + 8 * ((b / c) ^ 4 * M ^ 4 + 46 / c ^ 2)) * quadFluctZ a b c x) :=
            mul_le_mul_of_nonneg_left hInt_D (by positivity)
        _ = u * quadFluctZ a b c x := by rw [← mul_assoc, hcoef]
    unfold pertFluctZ quadFluctZ at *
    linarith
  have hZq_pos : 0 < quadFluctZ a b c x := quadFluctZ_pos hc x
  have h1mu_pos : 0 < 1 - u := by linarith
  have hZp_pos : 0 < pertFluctZ a b c R_int x :=
    lt_of_lt_of_le (mul_pos h1mu_pos hZq_pos) hZ_lower
  constructor
  · unfold deltaEffAction
    have hlog := Real.log_le_log hZp_pos hZ_upper
    linarith
  · unfold deltaEffAction
    have hlog : Real.log (1 - u) + Real.log (quadFluctZ a b c x) ≤
        Real.log (pertFluctZ a b c R_int x) := by
      rw [← Real.log_mul (ne_of_gt h1mu_pos) (ne_of_gt hZq_pos)]
      exact Real.log_le_log (mul_pos h1mu_pos hZq_pos) hZ_lower
    have hneglog := neg_log_one_sub_le_two_mul hu_nn hu_le
    have h2u : 2 * u = quarticEffConst K M b c * g ^ 4 := by rw [hu_def]; ring
    linarith

-- ============================================================================
-- Section 5: Direct Plug-In to BalabanSmallLargeFieldRGBridge (SU(2) RG Step)
-- ============================================================================

/-- **Summability of the Derived `SU(2)` Small-Field Gaussian RG Error:**
    Plugs the derived quartic cumulant constant `C_sf = quarticEffConst K M b c_fluct`
    directly into `BalabanSmallLargeFieldRG.summable_balabanErr` for 4D `SU(2)`
    (`b₀ = ymBeta0 2 = 11 / (24 π²)`). -/
theorem summable_su2_small_field_rg_err
    {K M b c_fluct C_lf c_lf g₀Sq : ℝ}
    (hc_lf : 0 < c_lf) (hg : 0 < g₀Sq) :
    Summable (balabanErr (quarticEffConst K M b c_fluct) C_lf c_lf (ymBeta0 2) g₀Sq) :=
  summable_balabanErr hc_lf ymBeta0_two_pos hg

/-- **4D `SU(2)` Small-Field Gaussian RG Step → Continuum Mass-Gap Survival:**
    Combines the derived `O(g_k⁴)` quartic cumulant error constant `quarticEffConst K M b c_fluct`
    from the actual Gaussian fluctuation integral on `SU(2)` with
    `BalabanSmallLargeFieldRG.suN_balaban_continuum_mass_gap_survival (N := 2)`. -/
theorem su2_small_field_gaussian_rg_mass_gap_survival
    {K M b c_fluct C_lf c_lf g₀Sq : ℝ}
    (hc_lf : 0 < c_lf) (hg : 0 < g₀Sq) :
    ∃ k₀ : ℕ,
      (∀ k ≥ k₀,
        balabanErr (quarticEffConst K M b c_fluct) C_lf c_lf (ymBeta0 2) g₀Sq k ≤ 1 / 2) ∧
      ∀ (m ε : ℕ → ℝ),
        0 < m k₀ →
        (∀ k : ℕ, 0 ≤ ε k) →
        (∀ k : ℕ,
          ε k ≤ balabanErr (quarticEffConst K M b c_fluct) C_lf c_lf (ymBeta0 2) g₀Sq k) →
        (∀ k : ℕ, (1 - ε k) * m k ≤ m (k + 1)) →
        0 < m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ∧
        ∀ k ≥ k₀, m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ≤ m k :=
  suN_balaban_continuum_mass_gap_survival (by decide : 1 ≤ 2) hc_lf hg

-- ============================================================================
-- Section 6: Axiom Audit
-- ============================================================================

#print axioms expSU2_halfReTr
#print axioms expSU2_small_field_defect
#print axioms abs_su2HaarJacobian_sub_quad
#print axioms abs_log_su2HaarJacobian_add_third_sq
#print axioms su2_plaquette_bch_small_field_defect
#print axioms quadFluctZ_eq
#print axioms quadFluctEffAction_eq
#print axioms abs_deltaEffAction_le_of_bounded
#print axioms deltaEffAction_quartic_cumulant_bound
#print axioms summable_su2_small_field_rg_err
#print axioms su2_small_field_gaussian_rg_mass_gap_survival

end MathIR.YM.SU2SmallFieldGaussianRGStep
