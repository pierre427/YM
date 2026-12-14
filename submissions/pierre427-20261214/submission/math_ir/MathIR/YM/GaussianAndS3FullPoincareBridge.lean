/-
  MathIR/YM/GaussianAndS3FullPoincareBridge.lean
  ----------------------------------------------
  1D & 4D Standard Gaussian Poincaré Inequality (`C = 1`), Exact Left-Invariant
  `SU(2)` Lie-Algebra Gradient on `S³ ≅ SU(2)`, and Full Non-Radial Sharp
  `S³ ≅ SU(2)` Poincaré Inequality (`C_PI = 1 / 3`) for Arbitrary `C²` Functions
  (`leanprover/lean4:v4.32.0`, targeted Mathlib, zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Directive Classification: **Category C / D** (Priority A/B).
  Completely discharges the non-radial / arbitrary-smooth-function qualification of
  `MathIR.YM.SU2S3ExactPoincareSpectralGap`:

    1. **1D Standard Gaussian Stein IBP & Sharp Poincaré (`C = 1`):**
       - `gaussian1D_stein_ibp`: for `γ₁ := ProbabilityTheory.gaussianReal 0 1` and
         differentiable `φ : ℝ → ℝ` with `φ`, `x * φ x`, `φ'` all `γ₁`-integrable,
         `∫ x, x * φ x ∂γ₁ = ∫ x, φ' x ∂γ₁`.
       - `gaussian1D_poincare`: for every `C²` function `h : ℝ → ℝ` with linear growth
         and uniformly bounded first and second derivatives,
         `probVariance γ₁ h ≤ ∫ x, (h' x) ^ 2 ∂γ₁`, proved via the singularity-free
         trigonometric Mehler interpolation `θ ↦ E[h(X) h(cos θ X + sin θ Y)]` on
         `[0, π/2]`.
    2. **4D Standard Gaussian Poincaré (`C = 1`):**
       - `gaussian4D_poincare`: tensorizing `gaussian1D_poincare` across `Fin 4` via
         `S3PoincareTensorization.product_poincare_tensorization_same` yields
         `probVariance γ₄ G ≤ ∑ α : Fin 4, ∫ x, (deriv (fun t => G (Function.update x α t)) (x α)) ^ 2 ∂γ₄`
         for `γ₄ := Measure.pi (fun _ : Fin 4 => γ₁)`.
    3. **Exact Left-Invariant `SU(2)` Lie-Algebra Gradient & Orthogonal Decomposition:**
       - `su2TangentVec a u` (`a : Fin 3`): the three orthonormal left-invariant tangent
         vectors `u * e₁, u * e₂, u * e₃` at `u ∈ S³` (matching `quatRightMat` from
         `SU2HaarWeylPushforwardBridge`).
       - `su2LieDeriv a f u`: directional derivative along the geodesic
         `t ↦ cos t • u + sin t • su2TangentVec a u` on `S³`.
       - `su2GradSq f u := ∑ a : Fin 3, (su2LieDeriv a f u) ^ 2`.
       - `su2GradSq_eq_euclid_sub_radial`: exact Riemannian tangential gradient identity
         `su2GradSq f u = (∑ α, (∂_α f u)²) - (∑ α, u α * ∂_α f u)²` for `u ∈ S³`.
    4. **Full Non-Radial Sharp `S³ ≅ SU(2)` Poincaré Inequality (`C_PI = 1 / 3`):**
       - `gamma4_radial_angular_factorization`: exact radial-angular independence of `γ₄`
         derived via `O(4)`-invariance under `quatLeftMat` and right-invariance of `su2Haar`.
       - `su2_full_nonradial_poincare_sharp`: for ANY `ContDiff ℝ 2 f` (`f : (Fin 4 → ℝ) → ℝ`,
         arbitrary non-radial observable on `S³ ≅ SU(2)`),
         `probVariance su2Haar (fun U => f (su2ToS3 U).1) ≤ (1 / 3) * ∫ U, su2GradSq f (su2ToS3 U).1 ∂su2Haar`,
         proved via the singularity-free `ε`-smoothed 1-homogeneous extension
         `G_ε(x) = √(‖x‖² + ε²) * (f(x / √(‖x‖² + ε²)) - m)` and Dominated Convergence as `ε → 0⁺`.
       - `su2_full_poincare_sharp_all_coords`: exact equality witness on ALL 4 coordinates
         `k : Fin 4` (including the 3 non-radial coordinates `q₁, q₂, q₃`), with
         `Var_{su2Haar}(q_k) = 1 / 4` and `E_{su2Haar}[su2GradSq q_k] = 3 / 4`.

  `what_it_does_not_establish`:
    - Proves the sharp non-radial Poincaré inequality `C_PI = 1 / 3` on `S³ ≅ SU(2)` for
      all `C²` functions `f : (Fin 4 → ℝ) → ℝ` restricted to `S³`; Sobolev `H¹(S³)` density
      closure for non-smooth `L²` functions and multi-link `SU(2)^n` product tensorization
      are handled in companion modules.
    - Does not prove the Log-Sobolev constant `C_LSI` on `S³`, multi-link Dobrushin
      contraction at intermediate coupling, or the 4D continuum Yang–Mills mass gap
      (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2HaarWeylPushforwardBridge
import MathIR.YM.S3PoincareTensorizationBridge
import MathIR.YM.CoarseBlockHolleyStroockBridge

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.S3PoincareTensorization
open MathIR.YM.CoarseBlockHolleyStroock

namespace MathIR.YM.GaussianAndS3FullPoincare

-- ============================================================================
-- Section 1: 1D Standard Gaussian Stein Integration by Parts & Poincaré (C = 1)
-- ============================================================================

/-- 1D standard Gaussian probability measure `N(0, 1)` on `ℝ`. -/
noncomputable abbrev γ₁ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1

/-- Density of `γ₁`: `(√(2π))⁻¹ * exp (-x² / 2)`. -/
noncomputable abbrev γ₁PDF (x : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 1 x

lemma γ₁PDF_eq (x : ℝ) :
    γ₁PDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  unfold γ₁PDF ProbabilityTheory.gaussianPDFReal
  simp [neg_div]

lemma hasDerivAt_γ₁PDF (x : ℝ) :
    HasDerivAt γ₁PDF (-x * γ₁PDF x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have hneg : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-(2 * x)) x := hp.neg
    have hdiv : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-(2 * x) / 2) x := hneg.div_const 2
    convert hdiv using 1
    ring
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 2))
      (Real.exp (-(x ^ 2) / 2) * (-x)) x := h1.exp
  have hmul : HasDerivAt (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2))
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(x ^ 2) / 2) * (-x))) x :=
    hexp.const_mul _
  have hfun : γ₁PDF = fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) :=
    funext γ₁PDF_eq
  rw [hfun]
  convert hmul using 1
  dsimp
  ring

lemma integrable_γ₁_iff {f : ℝ → ℝ} :
    Integrable f γ₁ ↔ Integrable (fun x => γ₁PDF x * f x) volume := by
  unfold γ₁ γ₁PDF
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have heq : (fun x => f x * (gaussianPDF 0 1 x).toReal) =
      fun x => gaussianPDFReal 0 1 x * f x := by
    funext x
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), mul_comm]
  rw [heq]

lemma integral_γ₁_eq (f : ℝ → ℝ) :
    ∫ x, f x ∂γ₁ = ∫ x, γ₁PDF x * f x := by
  unfold γ₁ γ₁PDF
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp [smul_eq_mul]

/-- **1D Standard Gaussian Stein Integration by Parts:**
    For any differentiable `φ : ℝ → ℝ` with derivative `φ'` such that `φ`, `x * φ x`,
    and `φ'` are `γ₁`-integrable, `∫ x, x * φ x ∂γ₁ = ∫ x, φ' x ∂γ₁`. -/
theorem gaussian1D_stein_ibp {φ φ' : ℝ → ℝ}
    (hderiv : ∀ x, HasDerivAt φ (φ' x) x)
    (hφ : Integrable φ γ₁)
    (hxφ : Integrable (fun x => x * φ x) γ₁)
    (hφ' : Integrable φ' γ₁) :
    ∫ x, x * φ x ∂γ₁ = ∫ x, φ' x ∂γ₁ := by
  have hφ_vol : Integrable (fun x => γ₁PDF x * φ x) volume := integrable_γ₁_iff.mp hφ
  have hxφ_vol : Integrable (fun x => γ₁PDF x * (x * φ x)) volume := integrable_γ₁_iff.mp hxφ
  have hφ'_vol : Integrable (fun x => γ₁PDF x * φ' x) volume := integrable_γ₁_iff.mp hφ'
  have hprod_deriv : ∀ x,
      HasDerivAt (fun t => γ₁PDF t * φ t) (γ₁PDF x * φ' x - γ₁PDF x * (x * φ x)) x := by
    intro x
    refine ((hasDerivAt_γ₁PDF x).fun_mul (hderiv x)).congr_deriv ?_
    ring
  have hzero : ∫ x, (γ₁PDF x * φ' x - γ₁PDF x * (x * φ x)) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hprod_deriv (hφ'_vol.sub hxφ_vol) hφ_vol
  rw [integral_sub hφ'_vol hxφ_vol] at hzero
  rw [integral_γ₁_eq, integral_γ₁_eq]
  linarith

/-- Moment integrability under `γ₁`: `x ↦ |x| ^ k` is `γ₁`-integrable for all `k : ℕ`. -/
lemma integrable_abs_pow_γ₁ (k : ℕ) : Integrable (fun x : ℝ => |x| ^ k) γ₁ := by
  have hmem : MemLp (id : ℝ → ℝ) (k : ℝ≥0) γ₁ := memLp_id_gaussianReal (k : ℝ≥0)
  by_cases hk : k = 0
  · subst hk; simp
  · have h := hmem.integrable_norm_pow hk
    simpa [Real.norm_eq_abs] using h

lemma integrable_abs_γ₁ : Integrable (fun x : ℝ => |x|) γ₁ := by
  simpa using integrable_abs_pow_γ₁ 1

lemma integrable_sq_γ₁ : Integrable (fun x : ℝ => x ^ 2) γ₁ := by
  have h := integrable_abs_pow_γ₁ 2
  simpa [sq_abs] using h

lemma integral_sq_γ₁ : ∫ x : ℝ, x ^ 2 ∂γ₁ = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  simpa using hv

/-- Rotational invariance of `γ₁ × γ₁`: for every `θ : ℝ`,
    `cos θ * X + sin θ * Y` has law `γ₁` when `(X, Y) ∼ γ₁ × γ₁`. -/
lemma gaussian2D_rot_map_fst (θ : ℝ) :
    Measure.map (fun p : ℝ × ℝ => Real.cos θ * p.1 + Real.sin θ * p.2) (γ₁.prod γ₁) = γ₁ := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]
  have hdet : R.det = 1 := by
    simp [R, Matrix.det_fin_two]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hdet_ne : R.det ≠ 0 := by rw [hdet]; exact one_ne_zero
  let e2 : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow).symm
  have he2_vol : MeasurePreserving e2 volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  let rot : ℝ × ℝ → ℝ × ℝ := fun p =>
    (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2)
  have hrot_eq : rot = fun p => e2.symm (R.mulVec (e2 p)) := by
    funext ⟨x, y⟩
    simp [rot, e2, R]
    exact ⟨by ring, by ring⟩
  have hrot_vol : Measure.map rot (volume : Measure (ℝ × ℝ)) = volume := by
    have hMvol : Measure.map R.mulVec (volume : Measure (Fin 2 → ℝ)) = volume := by
      have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := R) hdet_ne
      rw [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at h
      exact h
    have hmR : Measurable R.mulVec := (Matrix.toLin' R).continuous_of_finiteDimensional.measurable
    rw [hrot_eq]
    have hcomp : (fun p : ℝ × ℝ => e2.symm (R.mulVec (e2 p))) = e2.symm ∘ (R.mulVec ∘ e2) := rfl
    rw [hcomp, ← Measure.map_map e2.symm.measurable (hmR.comp e2.measurable),
      ← Measure.map_map hmR e2.measurable, he2_vol.map_eq, hMvol, he2_vol.symm.map_eq]
  have hrot_meas : Measurable rot := by
    unfold rot; fun_prop
  have hrot_sq : ∀ p : ℝ × ℝ, (rot p).1 ^ 2 + (rot p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    intro ⟨x, y⟩
    simp only [rot]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hm_dens : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (γ₁PDF p.1 * γ₁PDF p.2)) := by
    unfold γ₁PDF
    exact ENNReal.measurable_ofReal.comp
      (((measurable_gaussianPDFReal 0 1).comp measurable_fst).mul
        ((measurable_gaussianPDFReal 0 1).comp measurable_snd))
  have hprod_dens : γ₁.prod γ₁ =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun p => ENNReal.ofReal (γ₁PDF p.1 * γ₁PDF p.2)) := by
    refine Measure.prod_eq (fun s t hs ht => ?_)
    rw [withDensity_apply _ (hs.prod ht), Measure.volume_eq_prod,
      setLIntegral_prod _ hm_dens.aemeasurable]
    have hmul_pdf : ∀ x y : ℝ,
        ENNReal.ofReal (γ₁PDF x * γ₁PDF y) = gaussianPDF 0 1 x * gaussianPDF 0 1 y := fun x y => by
      unfold γ₁PDF
      rw [gaussianPDF_def, ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
    simp_rw [hmul_pdf, lintegral_const_mul _ (measurable_gaussianPDF 0 1)]
    rw [lintegral_mul_const _ (measurable_gaussianPDF 0 1)]
    unfold γ₁
    rw [gaussianReal_apply 0 one_ne_zero s, gaussianReal_apply 0 one_ne_zero t]
  have hrot_inv : Measure.map rot (γ₁.prod γ₁) = γ₁.prod γ₁ := by
    rw [hprod_dens]
    ext s hs
    rw [Measure.map_apply hrot_meas hs, withDensity_apply _ (hrot_meas hs), withDensity_apply _ hs]
    have hdens_eq : ∀ p : ℝ × ℝ,
        ENNReal.ofReal (γ₁PDF p.1 * γ₁PDF p.2) =
          ENNReal.ofReal (γ₁PDF (rot p).1 * γ₁PDF (rot p).2) := by
      intro p
      congr 1
      simp only [γ₁PDF_eq]
      have hl : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.1 ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.2 ^ 2 / 2)) =
          ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]
        congr 2; ring
      have hr : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(rot p).1 ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(rot p).2 ^ 2 / 2)) =
          ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            Real.exp (-((rot p).1 ^ 2 + (rot p).2 ^ 2) / 2) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]
        congr 2; ring
      rw [hl, hr, hrot_sq p]
    calc
      ∫⁻ p in rot ⁻¹' s, ENNReal.ofReal (γ₁PDF p.1 * γ₁PDF p.2)
          = ∫⁻ p in rot ⁻¹' s, ENNReal.ofReal (γ₁PDF (rot p).1 * γ₁PDF (rot p).2) :=
            setLIntegral_congr_fun (hrot_meas hs) (fun p _ => hdens_eq p)
      _ = ∫⁻ q in s, ENNReal.ofReal (γ₁PDF q.1 * γ₁PDF q.2) ∂(Measure.map rot volume) :=
            (setLIntegral_map hs hm_dens hrot_meas).symm
      _ = ∫⁻ q in s, ENNReal.ofReal (γ₁PDF q.1 * γ₁PDF q.2) := by rw [hrot_vol]
  have hfst : (fun p : ℝ × ℝ => Real.cos θ * p.1 + Real.sin θ * p.2) = Prod.fst ∘ rot := rfl
  rw [hfst, ← Measure.map_map measurable_fst hrot_meas, hrot_inv, Measure.map_fst_prod]
  simp

/-- **1D Standard Gaussian Sharp Poincaré Inequality (`C = 1`):**
    For any `C²` function `h : ℝ → ℝ` with linear growth `|h x| ≤ C₀ * (1 + |x|)` and
    uniformly bounded first and second derivatives `|h' x| ≤ C₁`, `|h'' x| ≤ C₂`,
    `probVariance γ₁ h ≤ ∫ x, (h' x) ^ 2 ∂γ₁`. -/
theorem gaussian1D_poincare {h h' h'' : ℝ → ℝ} {C₀ C₁ C₂ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hh_deriv : ∀ x, HasDerivAt h (h' x) x)
    (hh'_deriv : ∀ x, HasDerivAt h' (h'' x) x)
    (hh''_meas : Measurable h'')
    (hh_bound : ∀ x, |h x| ≤ C₀ * (1 + |x|))
    (hh'_bound : ∀ x, |h' x| ≤ C₁)
    (hh''_bound : ∀ x, |h'' x| ≤ C₂) :
    probVariance γ₁ h ≤ ∫ x, (h' x) ^ 2 ∂γ₁ := by
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun x => (hh_deriv x).continuousAt
  have hh'_cont : Continuous h' := continuous_iff_continuousAt.mpr fun x => (hh'_deriv x).continuousAt
  have hh_int : Integrable h γ₁ := by
    refine ((integrable_const (1 : ℝ)).add integrable_abs_γ₁).const_mul C₀ |>.mono'
      hh_cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; exact hh_bound x
  have hh2_int : Integrable (fun x => (h x) ^ 2) γ₁ := by
    have hdom : Integrable (fun x : ℝ => (2 * C₀ ^ 2) * (1 + x ^ 2)) γ₁ :=
      ((integrable_const (1 : ℝ)).add integrable_sq_γ₁).const_mul (2 * C₀ ^ 2)
    refine hdom.mono' (hh_cont.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb := hh_bound x
    have hsq1 : (h x) ^ 2 ≤ (C₀ * (1 + |x|)) ^ 2 := by nlinarith [abs_nonneg (h x), sq_abs (h x)]
    have hsq2 : (1 + |x|) ^ 2 ≤ 2 * (1 + x ^ 2) := by
      have : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith [sq_nonneg (1 - |x|)]
    nlinarith [sq_nonneg C₀]
  have hh'2_int : Integrable (fun x => (h' x) ^ 2) γ₁ := by
    refine (integrable_const (C₁ ^ 2)).mono' (hh'_cont.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hh'_bound x, abs_nonneg (h' x), sq_abs (h' x)]
  -- Define the singularity-free Mehler interpolation H(θ) = E[h(X) h(cos θ X + sin θ Y)]
  let F : ℝ → ℝ × ℝ → ℝ := fun θ p => h p.1 * h (Real.cos θ * p.1 + Real.sin θ * p.2)
  let F' : ℝ → ℝ × ℝ → ℝ := fun θ p =>
    h p.1 * h' (Real.cos θ * p.1 + Real.sin θ * p.2) * (-Real.sin θ * p.1 + Real.cos θ * p.2)
  let H : ℝ → ℝ := fun θ => ∫ p, F θ p ∂(γ₁.prod γ₁)
  let E_grad : ℝ := ∫ x, (h' x) ^ 2 ∂γ₁
  -- Integrability of the dominating bound for F'
  let dom : ℝ × ℝ → ℝ := fun p => (C₀ * C₁) * ((1 + |p.1|) * (|p.1| + |p.2|))
  have hdom_int : Integrable dom (γ₁.prod γ₁) := by
    have h1 : Integrable (fun p : ℝ × ℝ => |p.1|) (γ₁.prod γ₁) := integrable_abs_γ₁.comp_fst γ₁
    have h2 : Integrable (fun p : ℝ × ℝ => |p.2|) (γ₁.prod γ₁) := integrable_abs_γ₁.comp_snd γ₁
    have h3 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) (γ₁.prod γ₁) := integrable_sq_γ₁.comp_fst γ₁
    have h4 : Integrable (fun p : ℝ × ℝ => |p.1| * |p.2|) (γ₁.prod γ₁) :=
      integrable_abs_γ₁.mul_prod integrable_abs_γ₁
    have hexp : (fun p : ℝ × ℝ => (1 + |p.1|) * (|p.1| + |p.2|)) =
        fun p => |p.1| + |p.2| + p.1 ^ 2 + |p.1| * |p.2| := by
      funext p
      have : |p.1| * |p.1| = p.1 ^ 2 := by rw [← sq, sq_abs]
      linarith
    have hsum : Integrable (fun p : ℝ × ℝ => (1 + |p.1|) * (|p.1| + |p.2|)) (γ₁.prod γ₁) := by
      rw [hexp]; exact ((h1.add h2).add h3).add h4
    exact hsum.const_mul (C₀ * C₁)
  -- Integrability of F θ for every θ
  have hF_int : ∀ θ : ℝ, Integrable (F θ) (γ₁.prod γ₁) := by
    intro θ
    have hcont : Continuous (F θ) := by
      unfold F
      exact (hh_cont.comp continuous_fst).mul
        (hh_cont.comp ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))
    have hbound : ∀ p : ℝ × ℝ, ‖F θ p‖ ≤
        (C₀ ^ 2) * ((1 + |p.1|) * (1 + |p.1| + |p.2|)) := by
      intro p
      rw [Real.norm_eq_abs, abs_mul]
      have harg : |Real.cos θ * p.1 + Real.sin θ * p.2| ≤ |p.1| + |p.2| := by
        calc
          |Real.cos θ * p.1 + Real.sin θ * p.2|
              ≤ |Real.cos θ * p.1| + |Real.sin θ * p.2| := abs_add_le _ _
          _ = |Real.cos θ| * |p.1| + |Real.sin θ| * |p.2| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * |p.1| + 1 * |p.2| := by
                gcongr
                · exact Real.abs_cos_le_one θ
                · exact Real.abs_sin_le_one θ
          _ = |p.1| + |p.2| := by ring
      have hb1 := hh_bound p.1
      have hb2 : |h (Real.cos θ * p.1 + Real.sin θ * p.2)| ≤ C₀ * (1 + |p.1| + |p.2|) := by
        have := hh_bound (Real.cos θ * p.1 + Real.sin θ * p.2)
        nlinarith
      calc
        |h p.1| * |h (Real.cos θ * p.1 + Real.sin θ * p.2)|
            ≤ (C₀ * (1 + |p.1|)) * (C₀ * (1 + |p.1| + |p.2|)) :=
              mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
        _ = C₀ ^ 2 * ((1 + |p.1|) * (1 + |p.1| + |p.2|)) := by ring
    have hdomF : Integrable (fun p : ℝ × ℝ => (C₀ ^ 2) * ((1 + |p.1|) * (1 + |p.1| + |p.2|))) (γ₁.prod γ₁) := by
      have h1 : Integrable (fun p : ℝ × ℝ => |p.1|) (γ₁.prod γ₁) := integrable_abs_γ₁.comp_fst γ₁
      have h2 : Integrable (fun p : ℝ × ℝ => |p.2|) (γ₁.prod γ₁) := integrable_abs_γ₁.comp_snd γ₁
      have h3 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) (γ₁.prod γ₁) := integrable_sq_γ₁.comp_fst γ₁
      have h4 : Integrable (fun p : ℝ × ℝ => |p.1| * |p.2|) (γ₁.prod γ₁) :=
        integrable_abs_γ₁.mul_prod integrable_abs_γ₁
      have hexp : ∀ p : ℝ × ℝ, (1 + |p.1|) * (1 + |p.1| + |p.2|) =
          1 + 2 * |p.1| + |p.2| + p.1 ^ 2 + |p.1| * |p.2| := by
        intro p
        have : |p.1| * |p.1| = p.1 ^ 2 := by rw [← sq, sq_abs]
        linarith
      simp_rw [hexp]
      exact ((((integrable_const (1 : ℝ)).add (h1.const_mul 2)).add h2).add h3).add h4 |>.const_mul (C₀ ^ 2)
    exact hdomF.mono' hcont.aestronglyMeasurable (ae_of_all _ hbound)
  -- Derivative of H(θ) under the integral sign
  have hH_deriv : ∀ θ : ℝ, HasDerivAt H (∫ p, F' θ p ∂(γ₁.prod γ₁)) θ := by
    intro θ
    have hdiff : ∀ p : ℝ × ℝ, ∀ t : ℝ, HasDerivAt (fun s => F s p) (F' t p) t := by
      intro p t
      have harg : HasDerivAt (fun s => Real.cos s * p.1 + Real.sin s * p.2)
          (-Real.sin t * p.1 + Real.cos t * p.2) t := by
        have hc := (Real.hasDerivAt_cos t).mul_const p.1
        have hs := (Real.hasDerivAt_sin t).mul_const p.2
        exact hc.add hs
      have hcomp := (hh_deriv (Real.cos t * p.1 + Real.sin t * p.2)).comp t harg
      simpa [F, F', mul_assoc] using hcomp.const_mul (h p.1)
    have hbound : ∀ t : ℝ, ∀ p : ℝ × ℝ, ‖F' t p‖ ≤ dom p := by
      intro t p
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hlin : |-Real.sin t * p.1 + Real.cos t * p.2| ≤ |p.1| + |p.2| := by
        calc
          |-Real.sin t * p.1 + Real.cos t * p.2|
              ≤ |-Real.sin t * p.1| + |Real.cos t * p.2| := abs_add_le _ _
          _ = |Real.sin t| * |p.1| + |Real.cos t| * |p.2| := by rw [abs_mul, abs_neg, abs_mul]
          _ ≤ 1 * |p.1| + 1 * |p.2| := by
                gcongr
                · exact Real.abs_sin_le_one t
                · exact Real.abs_cos_le_one t
          _ = |p.1| + |p.2| := by ring
      calc
        |h p.1| * |h' (Real.cos t * p.1 + Real.sin t * p.2)| *
            |-Real.sin t * p.1 + Real.cos t * p.2|
            ≤ (C₀ * (1 + |p.1|)) * C₁ * (|p.1| + |p.2|) := by
              gcongr
              · exact hh_bound p.1
              · exact hh'_bound _
        _ = dom p := by simp [dom]; ring
    have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) (γ₁.prod γ₁) := fun t =>
      (hF_int t).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' θ) (γ₁.prod γ₁) := by
      unfold F'
      exact (((hh_cont.comp continuous_fst).mul
        (hh'_cont.comp ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))).mul
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))).aestronglyMeasurable
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds θ zero_lt_one)
      (Eventually.of_forall hF_meas) (hF_int θ) hF'_meas
      (ae_of_all _ fun p t _ => hbound t p) hdom_int
      (ae_of_all _ fun p t _ => hdiff p t)).2
  -- Stein IBP identity: H'(θ) = -sin θ * ∫ h'(X) h'(cos θ X + sin θ Y)
  have hH'_eq : ∀ θ : ℝ,
      ∫ p, F' θ p ∂(γ₁.prod γ₁) =
        -Real.sin θ * ∫ p, h' p.1 * h' (Real.cos θ * p.1 + Real.sin θ * p.2) ∂(γ₁.prod γ₁) := by
    intro θ
    let A : ℝ × ℝ → ℝ := fun p => p.1 * (h p.1 * h' (Real.cos θ * p.1 + Real.sin θ * p.2))
    let B : ℝ × ℝ → ℝ := fun p => p.2 * (h p.1 * h' (Real.cos θ * p.1 + Real.sin θ * p.2))
    let P1 : ℝ × ℝ → ℝ := fun p => h' p.1 * h' (Real.cos θ * p.1 + Real.sin θ * p.2)
    let P2 : ℝ × ℝ → ℝ := fun p => h p.1 * h'' (Real.cos θ * p.1 + Real.sin θ * p.2)
    have hA_int : Integrable A (γ₁.prod γ₁) := by
      have hcont : Continuous A := by
        unfold A
        exact continuous_fst.mul ((hh_cont.comp continuous_fst).mul
          (hh'_cont.comp ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))))
      refine hdom_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |p.1| * (|h p.1| * |h' (Real.cos θ * p.1 + Real.sin θ * p.2)|) ≤
          |p.1| * (C₀ * (1 + |p.1|) * C₁) := by
        gcongr
        · exact hh_bound p.1
        · exact hh'_bound _
      have h2 : |p.1| * (C₀ * (1 + |p.1|) * C₁) ≤ dom p := by
        have hnn : 0 ≤ C₀ * (1 + |p.1|) * C₁ := by positivity
        simp only [dom]; nlinarith [abs_nonneg p.1, abs_nonneg p.2]
      linarith
    have hB_int : Integrable B (γ₁.prod γ₁) := by
      have hcont : Continuous B := by
        unfold B
        exact continuous_snd.mul ((hh_cont.comp continuous_fst).mul
          (hh'_cont.comp ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))))
      refine hdom_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |p.2| * (|h p.1| * |h' (Real.cos θ * p.1 + Real.sin θ * p.2)|) ≤
          |p.2| * (C₀ * (1 + |p.1|) * C₁) := by
        gcongr
        · exact hh_bound p.1
        · exact hh'_bound _
      have h2 : |p.2| * (C₀ * (1 + |p.1|) * C₁) ≤ dom p := by
        have hnn : 0 ≤ C₀ * (1 + |p.1|) * C₁ := by positivity
        simp only [dom]; nlinarith [abs_nonneg p.1, abs_nonneg p.2]
      linarith
    have hP1_int : Integrable P1 (γ₁.prod γ₁) := by
      have hcont : Continuous P1 := by
        unfold P1
        exact (hh'_cont.comp continuous_fst).mul
          (hh'_cont.comp ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))
      refine (integrable_const (C₁ ^ 2)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have := mul_le_mul (hh'_bound p.1) (hh'_bound (Real.cos θ * p.1 + Real.sin θ * p.2))
        (abs_nonneg _) hC₁
      nlinarith
    have hP2_int : Integrable P2 (γ₁.prod γ₁) := by
      have hmeas : Measurable P2 :=
        (hh_cont.measurable.comp measurable_fst).mul
          (hh''_meas.comp ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))
      have hdom2 : Integrable (fun p : ℝ × ℝ => (C₀ * C₂) * (1 + |p.1|)) (γ₁.prod γ₁) :=
        ((integrable_const (1 : ℝ)).add (integrable_abs_γ₁.comp_fst γ₁)).const_mul (C₀ * C₂)
      refine hdom2.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have := mul_le_mul (hh_bound p.1) (hh''_bound (Real.cos θ * p.1 + Real.sin θ * p.2))
        (abs_nonneg _) (by positivity)
      linarith
    -- Split F' θ = (-sin θ) * A + cos θ * B
    have hsplit : F' θ = fun p => (-Real.sin θ) * A p + Real.cos θ * B p := by
      funext p; simp only [F', A, B]; ring
    rw [hsplit, integral_add (hA_int.const_mul _) (hB_int.const_mul _),
      integral_const_mul, integral_const_mul]
    -- Evaluate ∫ A via Stein IBP in x
    have hIA : ∫ p, A p ∂(γ₁.prod γ₁) =
        (∫ p, P1 p ∂(γ₁.prod γ₁)) + Real.cos θ * ∫ p, P2 p ∂(γ₁.prod γ₁) := by
      rw [integral_prod_symm A hA_int]
      have hinner : ∀ y : ℝ,
          ∫ x, A (x, y) ∂γ₁ = (∫ x, P1 (x, y) ∂γ₁) + Real.cos θ * ∫ x, P2 (x, y) ∂γ₁ := by
        intro y
        let φ : ℝ → ℝ := fun x => h x * h' (Real.cos θ * x + Real.sin θ * y)
        let φ' : ℝ → ℝ := fun x => P1 (x, y) + Real.cos θ * P2 (x, y)
        have hφ_deriv : ∀ x, HasDerivAt φ (φ' x) x := by
          intro x
          have harg : HasDerivAt (fun t => Real.cos θ * t + Real.sin θ * y) (Real.cos θ) x := by
            refine (((hasDerivAt_id x).const_mul (Real.cos θ)).add_const (Real.sin θ * y)).congr_deriv ?_
            ring
          have hcomp := (hh'_deriv (Real.cos θ * x + Real.sin θ * y)).comp x harg
          refine ((hh_deriv x).fun_mul hcomp).congr_deriv ?_
          simp only [φ', P1, P2, Function.comp_apply]; ring
        have hφ_int : Integrable φ γ₁ := by
          have hcont : Continuous φ :=
            hh_cont.mul (hh'_cont.comp ((continuous_const.mul continuous_id).add continuous_const))
          refine (((integrable_const (1 : ℝ)).add integrable_abs_γ₁).const_mul (C₀ * C₁)).mono'
            hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          have h1 := mul_le_mul (hh_bound x) (hh'_bound (Real.cos θ * x + Real.sin θ * y))
            (abs_nonneg _) (by positivity)
          calc
            |h x| * |h' (Real.cos θ * x + Real.sin θ * y)|
                ≤ (C₀ * (1 + |x|)) * C₁ := h1
            _ = (C₀ * C₁) * (1 + |x|) := by ring
        have hxφ_int : Integrable (fun x => x * φ x) γ₁ := by
          have hcont : Continuous (fun x => x * φ x) :=
            continuous_id.mul (hh_cont.mul
              (hh'_cont.comp ((continuous_const.mul continuous_id).add continuous_const)))
          have hdomx : Integrable (fun x : ℝ => (C₀ * C₁) * (|x| + x ^ 2)) γ₁ :=
            (integrable_abs_γ₁.add integrable_sq_γ₁).const_mul (C₀ * C₁)
          refine hdomx.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have h1 := mul_le_mul (hh_bound x) (hh'_bound (Real.cos θ * x + Real.sin θ * y))
            (abs_nonneg _) (by positivity)
          have h2 : |x| * (|h x| * |h' (Real.cos θ * x + Real.sin θ * y)|) ≤
              |x| * (C₀ * (1 + |x|) * C₁) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
          have hsq : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
          have h3 : |x| * (C₀ * (1 + |x|) * C₁) = (C₀ * C₁) * (|x| + x ^ 2) := by
            calc |x| * (C₀ * (1 + |x|) * C₁) = (C₀ * C₁) * (|x| + |x| * |x|) := by ring
            _ = (C₀ * C₁) * (|x| + x ^ 2) := by rw [hsq]
          linarith
        have hP1y : Integrable (fun x => P1 (x, y)) γ₁ := by
          have hcont : Continuous (fun x => P1 (x, y)) := by
            dsimp [P1]
            exact hh'_cont.mul (hh'_cont.comp ((continuous_const.mul continuous_id).add continuous_const))
          refine (integrable_const (C₁ ^ 2)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [hh'_bound x, hh'_bound (Real.cos θ * x + Real.sin θ * y),
            abs_nonneg (h' x), abs_nonneg (h' (Real.cos θ * x + Real.sin θ * y))]
        have hP2y : Integrable (fun x => P2 (x, y)) γ₁ := by
          have hmeas : Measurable (fun x => P2 (x, y)) := by
            dsimp [P2]
            exact hh_cont.measurable.mul
              (hh''_meas.comp ((measurable_const.mul measurable_id).add measurable_const))
          refine (((integrable_const (1 : ℝ)).add integrable_abs_γ₁).const_mul (C₀ * C₂)).mono'
            hmeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          have h1 := mul_le_mul (hh_bound x) (hh''_bound (Real.cos θ * x + Real.sin θ * y))
            (abs_nonneg _) (by positivity)
          calc
            |h x| * |h'' (Real.cos θ * x + Real.sin θ * y)|
                ≤ (C₀ * (1 + |x|)) * C₂ := h1
            _ = (C₀ * C₂) * (1 + |x|) := by ring
        have hφ'_int : Integrable φ' γ₁ := hP1y.add (hP2y.const_mul _)
        have hstein := gaussian1D_stein_ibp hφ_deriv hφ_int hxφ_int hφ'_int
        change ∫ x, x * φ x ∂γ₁ = _
        rw [hstein]
        simp only [φ']
        rw [integral_add hP1y (hP2y.const_mul _), integral_const_mul]
      simp_rw [hinner]
      rw [integral_add hP1_int.integral_prod_right (hP2_int.integral_prod_right.const_mul _),
        integral_const_mul, integral_prod_symm P1 hP1_int, integral_prod_symm P2 hP2_int]
    -- Evaluate ∫ B via Stein IBP in y
    have hIB : ∫ p, B p ∂(γ₁.prod γ₁) = Real.sin θ * ∫ p, P2 p ∂(γ₁.prod γ₁) := by
      rw [integral_prod B hB_int]
      have hinner : ∀ x : ℝ, ∫ y, B (x, y) ∂γ₁ = Real.sin θ * ∫ y, P2 (x, y) ∂γ₁ := by
        intro x
        let φ : ℝ → ℝ := fun y => h x * h' (Real.cos θ * x + Real.sin θ * y)
        let φ' : ℝ → ℝ := fun y => Real.sin θ * P2 (x, y)
        have hφ_deriv : ∀ y, HasDerivAt φ (φ' y) y := by
          intro y
          have harg : HasDerivAt (fun t => Real.cos θ * x + Real.sin θ * t) (Real.sin θ) y := by
            refine (((hasDerivAt_id y).const_mul (Real.sin θ)).const_add (Real.cos θ * x)).congr_deriv ?_
            ring
          have hcomp := (hh'_deriv (Real.cos θ * x + Real.sin θ * y)).comp y harg
          refine (hcomp.const_mul (h x)).congr_deriv ?_
          simp only [φ', P2]; ring
        have hφ_int : Integrable φ γ₁ := by
          have hcont : Continuous φ :=
            continuous_const.mul (hh'_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))
          refine (integrable_const (|h x| * C₁)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hh'_bound _) (abs_nonneg _)
        have hyφ_int : Integrable (fun y => y * φ y) γ₁ := by
          have hcont : Continuous (fun y => y * φ y) :=
            continuous_id.mul (continuous_const.mul
              (hh'_cont.comp (continuous_const.add (continuous_const.mul continuous_id))))
          refine (integrable_abs_γ₁.const_mul (|h x| * C₁)).mono'
            hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have h1 := mul_le_mul_of_nonneg_left (hh'_bound (Real.cos θ * x + Real.sin θ * y)) (abs_nonneg (h x))
          have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg y)
          linarith
        have hP2x : Integrable (fun y => P2 (x, y)) γ₁ := by
          have hmeas : Measurable (fun y => P2 (x, y)) := by
            dsimp [P2]
            exact measurable_const.mul
              (hh''_meas.comp (measurable_const.add (measurable_const.mul measurable_id)))
          refine (integrable_const (|h x| * C₂)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hh''_bound _) (abs_nonneg _)
        have hφ'_int : Integrable φ' γ₁ := hP2x.const_mul _
        have hstein := gaussian1D_stein_ibp hφ_deriv hφ_int hyφ_int hφ'_int
        change ∫ y, y * φ y ∂γ₁ = _
        rw [hstein]
        simp only [φ']
        rw [integral_const_mul]
      simp_rw [hinner]
      rw [integral_const_mul, integral_prod P2 hP2_int]
    rw [hIA, hIB]
    ring
  -- Bound on H'(θ) for θ ∈ [0, π/2]: H'(θ) + sin θ * E_grad ≥ 0
  have hPhi_deriv_nonneg : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      0 ≤ (∫ p, F' θ p ∂(γ₁.prod γ₁)) + Real.sin θ * E_grad := by
    intro θ hθ
    rw [hH'_eq θ]
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
    -- AM-GM: h'(x) * h'(cos θ x + sin θ y) ≤ ((h' x)² + (h'(cos θ x + sin θ y))²) / 2
    have h1_int : Integrable (fun p : ℝ × ℝ => (h' p.1) ^ 2) (γ₁.prod γ₁) :=
      hh'2_int.comp_fst γ₁
    have hrot_eq : ∫ p, (h' (Real.cos θ * p.1 + Real.sin θ * p.2)) ^ 2 ∂(γ₁.prod γ₁) = E_grad := by
      have hm : Measurable (fun p : ℝ × ℝ => Real.cos θ * p.1 + Real.sin θ * p.2) := by fun_prop
      have h2 := integral_map (μ := γ₁.prod γ₁) hm.aemeasurable (hh'_cont.pow 2).aestronglyMeasurable
      rw [gaussian2D_rot_map_fst θ] at h2
      exact h2.symm
    have h2_int : Integrable (fun p : ℝ × ℝ => (h' (Real.cos θ * p.1 + Real.sin θ * p.2)) ^ 2) (γ₁.prod γ₁) := by
      have hcont : Continuous (fun p : ℝ × ℝ => (h' (Real.cos θ * p.1 + Real.sin θ * p.2)) ^ 2) :=
        (hh'_cont.comp ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))).pow 2
      refine (integrable_const (C₁ ^ 2)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [hh'_bound (Real.cos θ * p.1 + Real.sin θ * p.2),
        abs_nonneg (h' (Real.cos θ * p.1 + Real.sin θ * p.2)),
        sq_abs (h' (Real.cos θ * p.1 + Real.sin θ * p.2))]
    have hprod_int : Integrable (fun p : ℝ × ℝ => h' p.1 * h' (Real.cos θ * p.1 + Real.sin θ * p.2)) (γ₁.prod γ₁) := by
      have hcont : Continuous (fun p : ℝ × ℝ => h' p.1 * h' (Real.cos θ * p.1 + Real.sin θ * p.2)) :=
        (hh'_cont.comp continuous_fst).mul
          (hh'_cont.comp ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))
      refine (integrable_const (C₁ ^ 2)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [hh'_bound p.1, hh'_bound (Real.cos θ * p.1 + Real.sin θ * p.2),
        abs_nonneg (h' p.1), abs_nonneg (h' (Real.cos θ * p.1 + Real.sin θ * p.2))]
    have hamgm : ∫ p, h' p.1 * h' (Real.cos θ * p.1 + Real.sin θ * p.2) ∂(γ₁.prod γ₁) ≤ E_grad := by
      have hsum_int : Integrable (fun p : ℝ × ℝ => ((h' p.1) ^ 2 + (h' (Real.cos θ * p.1 + Real.sin θ * p.2)) ^ 2) / 2) (γ₁.prod γ₁) :=
        (h1_int.add h2_int).div_const 2
      have hmono := integral_mono hprod_int hsum_int fun p => by
        nlinarith [sq_nonneg (h' p.1 - h' (Real.cos θ * p.1 + Real.sin θ * p.2))]
      rw [integral_div, integral_add h1_int h2_int, hrot_eq] at hmono
      have h1_val : ∫ p : ℝ × ℝ, (h' p.1) ^ 2 ∂(γ₁.prod γ₁) = E_grad := by
        rw [integral_prod _ h1_int]
        simp [E_grad]
      rw [h1_val] at hmono
      linarith
    nlinarith
  -- Monotonicity of Φ(θ) = H(θ) - cos θ * E_grad on [0, π/2]
  let Φ : ℝ → ℝ := fun θ => H θ - Real.cos θ * E_grad
  have hΦ_deriv : ∀ θ : ℝ, HasDerivAt Φ ((∫ p, F' θ p ∂(γ₁.prod γ₁)) + Real.sin θ * E_grad) θ := by
    intro θ
    have hcos := (Real.hasDerivAt_cos θ).mul_const E_grad
    refine ((hH_deriv θ).fun_sub hcos).congr_deriv ?_
    ring
  have hΦ_mono : MonotoneOn Φ (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun θ => (hΦ_deriv θ).continuousAt).continuousOn
    · exact fun θ _ => (hΦ_deriv θ).differentiableAt.differentiableWithinAt
    · intro θ hθ
      rw [(hΦ_deriv θ).deriv]
      exact hPhi_deriv_nonneg θ (interior_subset hθ)
  have hle : Φ 0 ≤ Φ (Real.pi / 2) :=
    hΦ_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
      (by linarith [Real.pi_pos])
  -- Evaluate H(0) = ∫ h² and H(π/2) = (∫ h)²
  have hH0 : H 0 = ∫ x, (h x) ^ 2 ∂γ₁ := by
    unfold H F
    simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [F] using hF_int 0)]
    simp [sq]
  have hHpi2 : H (Real.pi / 2) = (∫ x, h x ∂γ₁) ^ 2 := by
    unfold H F
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod _ (by simpa [F] using hF_int (Real.pi / 2))]
    simp_rw [integral_const_mul]
    rw [integral_mul_const, sq]
  simp only [Φ, hH0, hHpi2, Real.cos_zero, one_mul, Real.cos_pi_div_two, zero_mul, sub_zero] at hle
  rw [probVariance_eq_integral_sq_sub_sq_integral γ₁ hh_int hh2_int]
  linarith

-- ============================================================================
-- Section 2: 4D Standard Gaussian Poincaré Inequality (C = 1)
-- ============================================================================

/-- 4D standard Gaussian probability measure `N(0, I₄)` on `ℝ⁴` (`Fin 4 → ℝ`). -/
noncomputable def γ₄ : Measure (Fin 4 → ℝ) :=
  Measure.pi (fun _ : Fin 4 => γ₁)

instance isProbabilityMeasure_γ₄ : IsProbabilityMeasure γ₄ := by
  unfold γ₄; infer_instance

/-- `fin4ToProd22` is measure-preserving from `γ₄` to `(γ₁ × γ₁) × (γ₁ × γ₁)`. -/
lemma measurePreserving_fin4ToProd22_γ₄ :
    MeasurePreserving fin4ToProd22 γ₄ ((γ₁.prod γ₁).prod (γ₁.prod γ₁)) := by
  have hsymm : Measure.map fin4ToProd22.symm ((γ₁.prod γ₁).prod (γ₁.prod γ₁)) = γ₄ := by
    unfold γ₄
    symm
    refine Measure.pi_eq (fun s hs => ?_)
    rw [Measure.map_apply fin4ToProd22.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : fin4ToProd22.symm ⁻¹' Set.univ.pi s =
        (s 0 ×ˢ s 3) ×ˢ (s 1 ×ˢ s 2) := by
      ext ⟨⟨a, d⟩, ⟨b, c⟩⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, fin4ToProd22]
      constructor
      · intro h
        exact ⟨⟨h 0, h 3⟩, ⟨h 1, h 2⟩⟩
      · rintro ⟨⟨h0, h3⟩, ⟨h1, h2⟩⟩ i
        fin_cases i <;> assumption
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four]
    ring
  refine ⟨fin4ToProd22.measurable, ?_⟩
  calc
    Measure.map fin4ToProd22 γ₄
        = Measure.map fin4ToProd22 (Measure.map fin4ToProd22.symm ((γ₁.prod γ₁).prod (γ₁.prod γ₁))) := by
          rw [hsymm]
    _ = Measure.map (fin4ToProd22 ∘ fin4ToProd22.symm) ((γ₁.prod γ₁).prod (γ₁.prod γ₁)) :=
          Measure.map_map fin4ToProd22.measurable fin4ToProd22.symm.measurable
    _ = (γ₁.prod γ₁).prod (γ₁.prod γ₁) := by
          simp

/-- Coordinate `α` under `γ₄` has marginal law `γ₁`. -/
lemma γ₄_map_eval (α : Fin 4) : Measure.map (fun x : Fin 4 → ℝ => x α) γ₄ = γ₁ := by
  unfold γ₄
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin 4 => γ₁) α).map_eq

lemma integrable_abs_coord_γ₄ (α : Fin 4) : Integrable (fun x : Fin 4 → ℝ => |x α|) γ₄ := by
  have hm : MeasurePreserving (fun x : Fin 4 → ℝ => x α) γ₄ γ₁ :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 4 => γ₁) α
  exact hm.integrable_comp_of_integrable integrable_abs_γ₁

lemma integrable_sq_coord_γ₄ (α : Fin 4) : Integrable (fun x : Fin 4 → ℝ => (x α) ^ 2) γ₄ := by
  have hm : MeasurePreserving (fun x : Fin 4 → ℝ => x α) γ₄ γ₁ :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 4 => γ₁) α
  exact hm.integrable_comp_of_integrable integrable_sq_γ₁

lemma integral_sq_coord_γ₄ (α : Fin 4) : ∫ x : Fin 4 → ℝ, (x α) ^ 2 ∂γ₄ = 1 := by
  have hmap := integral_map (μ := γ₄) (measurable_pi_apply α).aemeasurable
    (continuous_pow 2).aestronglyMeasurable
  rw [γ₄_map_eval α, integral_sq_γ₁] at hmap
  exact hmap.symm

lemma integral_sqNorm4_γ₄ : ∫ x : Fin 4 → ℝ, sqNorm4 x ∂γ₄ = 4 := by
  unfold sqNorm4
  have h01 : Integrable (fun x : Fin 4 → ℝ => x 0 ^ 2 + x 1 ^ 2) γ₄ :=
    (integrable_sq_coord_γ₄ 0).add (integrable_sq_coord_γ₄ 1)
  have h012 : Integrable (fun x : Fin 4 → ℝ => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) γ₄ :=
    h01.add (integrable_sq_coord_γ₄ 2)
  rw [integral_add h012 (integrable_sq_coord_γ₄ 3),
      integral_add h01 (integrable_sq_coord_γ₄ 2),
      integral_add (integrable_sq_coord_γ₄ 0) (integrable_sq_coord_γ₄ 1),
      integral_sq_coord_γ₄ 0, integral_sq_coord_γ₄ 1, integral_sq_coord_γ₄ 2, integral_sq_coord_γ₄ 3]
  norm_num

lemma integrable_sqNorm4_γ₄ : Integrable sqNorm4 γ₄ := by
  unfold sqNorm4
  exact (((integrable_sq_coord_γ₄ 0).add (integrable_sq_coord_γ₄ 1)).add
    (integrable_sq_coord_γ₄ 2)).add (integrable_sq_coord_γ₄ 3)

lemma integrable_sqrt_sqNorm4_γ₄ : Integrable (fun x : Fin 4 → ℝ => Real.sqrt (sqNorm4 x)) γ₄ := by
  have hdom : Integrable (fun x : Fin 4 → ℝ => 1 + sqNorm4 x) γ₄ :=
    (integrable_const (1 : ℝ)).add integrable_sqNorm4_γ₄
  refine hdom.mono' (Real.continuous_sqrt.comp continuous_sqNorm4).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : Real.sqrt (sqNorm4 x) ^ 2 = sqNorm4 x := Real.sq_sqrt (sqNorm4_nonneg x)
  nlinarith [sq_nonneg (Real.sqrt (sqNorm4 x) - 1), Real.sqrt_nonneg (sqNorm4 x)]

/-- Variance is preserved under a measure-preserving measurable equivalence. -/
lemma probVariance_comp_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (f : β → ℝ) :
    probVariance μ (f ∘ e) = probVariance ν f := by
  unfold probVariance
  have hm : ∫ a, f (e a) ∂μ = ∫ b, f b ∂ν := he.integral_comp e.measurableEmbedding f
  change ∫ a, (f (e a) - ∫ a', f (e a') ∂μ) ^ 2 ∂μ = _
  rw [hm]
  exact he.integral_comp e.measurableEmbedding (fun b => (f b - ∫ b', f b' ∂ν) ^ 2)

/-- **4D Standard Gaussian Sharp Poincaré Inequality (`C = 1`):**
    Tensorizing `gaussian1D_poincare` across `Fin 4` via `product_poincare_tensorization_same`
    gives `probVariance γ₄ G ≤ ∑ α : Fin 4, ∫ x, (deriv (fun t => G (Function.update x α t)) (x α)) ^ 2 ∂γ₄`. -/
theorem gaussian4D_poincare {G : (Fin 4 → ℝ) → ℝ} {dG d2G : Fin 4 → (Fin 4 → ℝ) → ℝ}
    {C₀ C₁ C₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hG_cont : Continuous G)
    (hdG_cont : ∀ α, Continuous (dG α))
    (hd2G_meas : ∀ α, Measurable (d2G α))
    (hG_deriv : ∀ x α, HasDerivAt (fun t => G (Function.update x α t)) (dG α x) (x α))
    (hdG_deriv : ∀ x α, HasDerivAt (fun t => dG α (Function.update x α t)) (d2G α x) (x α))
    (hG_bound : ∀ x, |G x| ≤ C₀ * (1 + ∑ α : Fin 4, |x α|))
    (hdG_bound : ∀ α x, |dG α x| ≤ C₁)
    (hd2G_bound : ∀ α x, |d2G α x| ≤ C₂) :
    probVariance γ₄ G ≤
      ∑ α : Fin 4, ∫ x, (deriv (fun t => G (Function.update x α t)) (x α)) ^ 2 ∂γ₄ := by
  have he := measurePreserving_fin4ToProd22_γ₄
  have hG_int : Integrable G γ₄ := by
    have hsum_int : Integrable (fun x : Fin 4 → ℝ => ∑ α : Fin 4, |x α|) γ₄ :=
      integrable_finsetSum Finset.univ fun α _ => integrable_abs_coord_γ₄ α
    refine ((integrable_const (1 : ℝ)).add hsum_int).const_mul C₀ |>.mono'
      hG_cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; exact hG_bound x
  have hG2_int : Integrable (fun x => (G x) ^ 2) γ₄ := by
    have hdom : Integrable (fun x : Fin 4 → ℝ => (5 * C₀ ^ 2) * (1 + sqNorm4 x)) γ₄ :=
      ((integrable_const (1 : ℝ)).add integrable_sqNorm4_γ₄).const_mul (5 * C₀ ^ 2)
    refine hdom.mono' (hG_cont.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb := hG_bound x
    rw [Fin.sum_univ_four] at hb
    have hcs : (1 + (|x 0| + |x 1| + |x 2| + |x 3|)) ^ 2 ≤ 5 * (1 + sqNorm4 x) := by
      unfold sqNorm4
      have h0 : |x 0| ^ 2 = x 0 ^ 2 := sq_abs _
      have h1 : |x 1| ^ 2 = x 1 ^ 2 := sq_abs _
      have h2 : |x 2| ^ 2 = x 2 ^ 2 := sq_abs _
      have h3 : |x 3| ^ 2 = x 3 ^ 2 := sq_abs _
      nlinarith [sq_nonneg (1 - |x 0|), sq_nonneg (1 - |x 1|), sq_nonneg (1 - |x 2|), sq_nonneg (1 - |x 3|),
        sq_nonneg (|x 0| - |x 1|), sq_nonneg (|x 0| - |x 2|), sq_nonneg (|x 0| - |x 3|),
        sq_nonneg (|x 1| - |x 2|), sq_nonneg (|x 1| - |x 3|), sq_nonneg (|x 2| - |x 3|)]
    have hsq : (G x) ^ 2 ≤ (C₀ * (1 + (|x 0| + |x 1| + |x 2| + |x 3|))) ^ 2 := by
      nlinarith [abs_nonneg (G x), sq_abs (G x)]
    nlinarith [sq_nonneg C₀]
  have hdG2_int : ∀ α, Integrable (fun x => (dG α x) ^ 2) γ₄ := fun α => by
    refine (integrable_const (C₁ ^ 2)).mono' ((hdG_cont α).pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hdG_bound α x, abs_nonneg (dG α x), sq_abs (dG α x)]
  -- Helper: 1D slice along coordinate α satisfies gaussian1D_poincare
  have h1D_slice : ∀ (x : Fin 4 → ℝ) (α : Fin 4),
      probVariance γ₁ (fun t => G (Function.update x α t)) ≤
        ∫ t, (dG α (Function.update x α t)) ^ 2 ∂γ₁ := by
    intro x α
    let S : ℝ := 1 + ∑ β : Fin 4, |x β|
    have hS : 0 ≤ S := by
      dsimp [S]
      have : 0 ≤ ∑ β : Fin 4, |x β| := Finset.sum_nonneg fun β _ => abs_nonneg _
      linarith
    refine gaussian1D_poincare (h'' := fun t => d2G α (Function.update x α t))
      (C₀ := C₀ * S) (C₁ := C₁) (C₂ := C₂)
      (mul_nonneg hC₀ hS) hC₁ hC₂ ?_ ?_ ?_ ?_ ?_ ?_
    · intro t
      have hu : (fun s => G (Function.update (Function.update x α t) α s)) =
          (fun s => G (Function.update x α s)) := by
        funext s; simp [Function.update_idem]
      have hd := hG_deriv (Function.update x α t) α
      rw [hu, Function.update_self] at hd
      exact hd
    · intro t
      have hu : (fun s => dG α (Function.update (Function.update x α t) α s)) =
          (fun s => dG α (Function.update x α s)) := by
        funext s; simp [Function.update_idem]
      have hd := hdG_deriv (Function.update x α t) α
      rw [hu, Function.update_self] at hd
      exact hd
    · have hm_upd : Measurable (fun t : ℝ => Function.update x α t) := by
        rw [measurable_pi_iff]
        intro β
        by_cases hβα : β = α
        · subst hβα
          simp only [Function.update_self]
          exact measurable_id
        · simp only [Function.update_of_ne hβα]
          exact measurable_const
      exact (hd2G_meas α).comp hm_upd
    · intro t
      have hb := hG_bound (Function.update x α t)
      have hsum_le : 1 + ∑ β : Fin 4, |(Function.update x α t) β| ≤ S * (1 + |t|) := by
        have h1 : ∑ β : Fin 4, |(Function.update x α t) β| ≤ (∑ β : Fin 4, |x β|) + |t| := by
          have hsplit : ∑ β : Fin 4, |(Function.update x α t) β| =
              |t| + ∑ β ∈ Finset.univ.erase α, |x β| := by
            rw [← Finset.add_sum_erase Finset.univ (fun β => |(Function.update x α t) β|)
              (Finset.mem_univ α), Function.update_self]
            congr 1
            refine Finset.sum_congr rfl fun β hβ => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hβ)]
          have herase : ∑ β ∈ Finset.univ.erase α, |x β| ≤ ∑ β : Fin 4, |x β| :=
            Finset.sum_le_univ_sum_of_nonneg fun β => abs_nonneg _
          linarith
        have hS1 : 1 ≤ S := by
          dsimp [S]
          have : 0 ≤ ∑ β : Fin 4, |x β| := Finset.sum_nonneg fun β _ => abs_nonneg _
          linarith
        dsimp [S] at hS1 ⊢
        nlinarith [abs_nonneg t]
      calc
        |G (Function.update x α t)| ≤ C₀ * (1 + ∑ β : Fin 4, |(Function.update x α t) β|) := hb
        _ ≤ C₀ * (S * (1 + |t|)) := mul_le_mul_of_nonneg_left hsum_le hC₀
        _ = (C₀ * S) * (1 + |t|) := by ring
    · intro t; exact hdG_bound α _
    · intro t; exact hd2G_bound α _
  -- Transport to (γ₁ × γ₁) × (γ₁ × γ₁) via fin4ToProd22
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := G ∘ fin4ToProd22.symm
  let Γ : Fin 4 → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun α p => (dG α (fin4ToProd22.symm p)) ^ 2
  have hF_int : Integrable F ((γ₁.prod γ₁).prod (γ₁.prod γ₁)) :=
    he.symm.integrable_comp_of_integrable hG_int
  have hF2_int : Integrable (fun p => (F p) ^ 2) ((γ₁.prod γ₁).prod (γ₁.prod γ₁)) :=
    he.symm.integrable_comp_of_integrable hG2_int
  have hΓ_int : ∀ α, Integrable (Γ α) ((γ₁.prod γ₁).prod (γ₁.prod γ₁)) := fun α =>
    he.symm.integrable_comp_of_integrable (hdG2_int α)
  -- First pair (q 0, q 3) for fixed (q 1, q 2)
  have hPI_left : ∀ᵐ bc ∂(γ₁.prod γ₁),
      probVariance (γ₁.prod γ₁) (fun ad => F (ad, bc)) ≤
        1 * ∫ ad, (Γ 0 (ad, bc) + Γ 3 (ad, bc)) ∂(γ₁.prod γ₁) := by
    filter_upwards [hF_int.prod_left_ae, hF2_int.prod_left_ae,
      (hΓ_int 0).prod_left_ae, (hΓ_int 3).prod_left_ae] with bc hFbc hF2bc hΓ0bc hΓ3bc
    refine product_poincare_tensorization_same γ₁ γ₁ zero_le_one hFbc hF2bc hΓ0bc hΓ3bc
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) ?_ ?_
    · refine ae_of_all _ fun d => ?_
      rw [one_mul]
      have hupd : (fun a => F ((a, d), bc)) =
          (fun t => G (Function.update (fin4ToProd22.symm ((0, d), bc)) 0 t)) := by
        funext a; dsimp [F]; congr 1; funext i; fin_cases i <;> rfl
      have hupdΓ : (fun a => Γ 0 ((a, d), bc)) =
          (fun t => (dG 0 (Function.update (fin4ToProd22.symm ((0, d), bc)) 0 t)) ^ 2) := by
        funext a; dsimp [Γ]; congr 2; funext i; fin_cases i <;> rfl
      rw [hupd, hupdΓ]
      exact h1D_slice (fin4ToProd22.symm ((0, d), bc)) 0
    · refine ae_of_all _ fun a => ?_
      rw [one_mul]
      have hupd : (fun d => F ((a, d), bc)) =
          (fun t => G (Function.update (fin4ToProd22.symm ((a, 0), bc)) 3 t)) := by
        funext d; dsimp [F]; congr 1; funext i; fin_cases i <;> rfl
      have hupdΓ : (fun d => Γ 3 ((a, d), bc)) =
          (fun t => (dG 3 (Function.update (fin4ToProd22.symm ((a, 0), bc)) 3 t)) ^ 2) := by
        funext d; dsimp [Γ]; congr 2; funext i; fin_cases i <;> rfl
      rw [hupd, hupdΓ]
      exact h1D_slice (fin4ToProd22.symm ((a, 0), bc)) 3
  -- Second pair (q 1, q 2) for fixed (q 0, q 3)
  have hPI_right : ∀ᵐ ad ∂(γ₁.prod γ₁),
      probVariance (γ₁.prod γ₁) (fun bc => F (ad, bc)) ≤
        1 * ∫ bc, (Γ 1 (ad, bc) + Γ 2 (ad, bc)) ∂(γ₁.prod γ₁) := by
    filter_upwards [hF_int.prod_right_ae, hF2_int.prod_right_ae,
      (hΓ_int 1).prod_right_ae, (hΓ_int 2).prod_right_ae] with ad hFad hF2ad hΓ1ad hΓ2ad
    refine product_poincare_tensorization_same γ₁ γ₁ zero_le_one hFad hF2ad hΓ1ad hΓ2ad
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) ?_ ?_
    · refine ae_of_all _ fun c => ?_
      rw [one_mul]
      have hupd : (fun b => F (ad, (b, c))) =
          (fun t => G (Function.update (fin4ToProd22.symm (ad, (0, c))) 1 t)) := by
        funext b; dsimp [F]; congr 1; funext i; fin_cases i <;> rfl
      have hupdΓ : (fun b => Γ 1 (ad, (b, c))) =
          (fun t => (dG 1 (Function.update (fin4ToProd22.symm (ad, (0, c))) 1 t)) ^ 2) := by
        funext b; dsimp [Γ]; congr 2; funext i; fin_cases i <;> rfl
      rw [hupd, hupdΓ]
      exact h1D_slice (fin4ToProd22.symm (ad, (0, c))) 1
    · refine ae_of_all _ fun b => ?_
      rw [one_mul]
      have hupd : (fun c => F (ad, (b, c))) =
          (fun t => G (Function.update (fin4ToProd22.symm (ad, (b, 0))) 2 t)) := by
        funext c; dsimp [F]; congr 1; funext i; fin_cases i <;> rfl
      have hupdΓ : (fun c => Γ 2 (ad, (b, c))) =
          (fun t => (dG 2 (Function.update (fin4ToProd22.symm (ad, (b, 0))) 2 t)) ^ 2) := by
        funext c; dsimp [Γ]; congr 2; funext i; fin_cases i <;> rfl
      rw [hupd, hupdΓ]
      exact h1D_slice (fin4ToProd22.symm (ad, (b, 0))) 2
  -- Combine both pairs via product_poincare_tensorization_same
  have hPI4 := product_poincare_tensorization_same (γ₁.prod γ₁) (γ₁.prod γ₁) zero_le_one
    hF_int hF2_int ((hΓ_int 0).add (hΓ_int 3)) ((hΓ_int 1).add (hΓ_int 2))
    (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    hPI_left hPI_right
  rw [one_mul, integral_add ((hΓ_int 0).add (hΓ_int 3)) ((hΓ_int 1).add (hΓ_int 2))] at hPI4
  dsimp only [Pi.add_apply] at hPI4
  rw [integral_add (hΓ_int 0) (hΓ_int 3), integral_add (hΓ_int 1) (hΓ_int 2)] at hPI4
  have hvar_eq : probVariance γ₄ G = probVariance ((γ₁.prod γ₁).prod (γ₁.prod γ₁)) F := by
    have hcomp : G = F ∘ fin4ToProd22 := by
      funext x; simp [F]
    rw [hcomp]
    exact probVariance_comp_measurableEquiv fin4ToProd22 he F
  have hΓ_eq : ∀ α : Fin 4, ∫ p, Γ α p ∂((γ₁.prod γ₁).prod (γ₁.prod γ₁)) =
      ∫ x, (dG α x) ^ 2 ∂γ₄ := fun α => by
    simpa [Γ] using (he.symm.integral_comp fin4ToProd22.symm.measurableEmbedding
      (fun x => (dG α x) ^ 2))
  rw [hΓ_eq 0, hΓ_eq 1, hΓ_eq 2, hΓ_eq 3, ← hvar_eq] at hPI4
  have hderiv_eq : ∀ α : Fin 4,
      ∫ x, (deriv (fun t => G (Function.update x α t)) (x α)) ^ 2 ∂γ₄ =
        ∫ x, (dG α x) ^ 2 ∂γ₄ := fun α => by
    congr 1; funext x; rw [(hG_deriv x α).deriv]
  simp_rw [hderiv_eq]
  rw [Fin.sum_univ_four]
  linarith

-- ============================================================================
-- Section 3: Exact Left-Invariant SU(2) Lie-Algebra Gradient & Orthogonal Basis
-- ============================================================================

/-- The 3 orthonormal left-invariant tangent vectors `u * e₁, u * e₂, u * e₃` on `S³ ⊂ ℝ⁴`,
    matching right quaternion multiplication `quatRightMat` from `SU2HaarWeylPushforwardBridge`. -/
def su2TangentVec (a : Fin 3) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  match a with
  | 0 => ![-u 1,  u 0,  u 3, -u 2]
  | 1 => ![-u 2, -u 3,  u 0,  u 1]
  | 2 => ![-u 3,  u 2, -u 1,  u 0]

/-- **Exact Orthonormal Parseval Identity on `ℝ⁴`:**
    The radial vector `u` and the 3 left-invariant tangent vectors `su2TangentVec a u`
    form an exact orthogonal frame of norm `‖u‖`, so for any `g : Fin 4 → ℝ`:
    `⟨u, g⟩² + ∑ a : Fin 3, ⟨u * e_{a+1}, g⟩² = ‖u‖² ‖g‖²`. -/
theorem su2TangentVec_parseval (u g : Fin 4 → ℝ) :
    (∑ α : Fin 4, u α * g α) ^ 2 +
      ∑ a : Fin 3, (∑ α : Fin 4, su2TangentVec a u α * g α) ^ 2 =
      sqNorm4 u * sqNorm4 g := by
  unfold sqNorm4
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, su2TangentVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Geodesic curve on `S³` starting at `u` in left-invariant direction `a : Fin 3`. -/
noncomputable def su2Geodesic (a : Fin 3) (u : Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  fun α => Real.cos t * u α + Real.sin t * su2TangentVec a u α

/-- Every geodesic `su2Geodesic a u t` stays on `S³` for all `t : ℝ` whenever `u ∈ S³`. -/
lemma sqNorm4_su2Geodesic {u : Fin 4 → ℝ} (hu : sqNorm4 u = 1) (a : Fin 3) (t : ℝ) :
    sqNorm4 (su2Geodesic a u t) = 1 := by
  have hsc := Real.sin_sq_add_cos_sq t
  unfold sqNorm4 at hu ⊢
  unfold su2Geodesic
  fin_cases a <;>
    (simp only [su2TangentVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
     nlinarith)

/-- Left-invariant `SU(2)` Lie-algebra directional derivative along `X_{a+1}` (`a : Fin 3`). -/
noncomputable def su2LieDeriv (a : Fin 3) (f : (Fin 4 → ℝ) → ℝ) (u : Fin 4 → ℝ) : ℝ :=
  deriv (fun t => f (su2Geodesic a u t)) 0

/-- Squared Riemannian / left-invariant `SU(2)` gradient:
    `|∇_{SU(2)} f(u)|² = (X₁ f u)² + (X₂ f u)² + (X₃ f u)²`. -/
noncomputable def su2GradSq (f : (Fin 4 → ℝ) → ℝ) (u : Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 3, (su2LieDeriv a f u) ^ 2

/-- Coordinate partial derivative `∂_α f(u) := fderiv ℝ f u (Pi.single α 1)`. -/
noncomputable def partialDeriv (α : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (u : Fin 4 → ℝ) : ℝ :=
  fderiv ℝ f u (Pi.single α 1)

lemma hasDerivAt_su2Geodesic (a : Fin 3) (u : Fin 4 → ℝ) :
    HasDerivAt (su2Geodesic a u) (su2TangentVec a u) 0 := by
  rw [hasDerivAt_pi]
  intro α
  have hc := (Real.hasDerivAt_cos 0).mul_const (u α)
  have hs := (Real.hasDerivAt_sin 0).mul_const (su2TangentVec a u α)
  refine (hc.fun_add hs).congr_deriv ?_
  simp

lemma su2Geodesic_zero (a : Fin 3) (u : Fin 4 → ℝ) : su2Geodesic a u 0 = u := by
  funext α; simp [su2Geodesic]

/-- Chain-rule evaluation of `su2LieDeriv a f u` in terms of Euclidean partial derivatives. -/
theorem su2LieDeriv_eq_sum (a : Fin 3) {f : (Fin 4 → ℝ) → ℝ} {u : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f u) :
    su2LieDeriv a f u = ∑ α : Fin 4, partialDeriv α f u * su2TangentVec a u α := by
  unfold su2LieDeriv
  have hcomp : HasDerivAt (fun t => f (su2Geodesic a u t))
      (fderiv ℝ f u (su2TangentVec a u)) 0 := by
    have h0 : HasFDerivAt f (fderiv ℝ f u) (su2Geodesic a u 0) := by
      rw [su2Geodesic_zero]; exact hf.hasFDerivAt
    exact h0.comp_hasDerivAt 0 (hasDerivAt_su2Geodesic a u)
  rw [hcomp.deriv]
  have hdecomp : su2TangentVec a u = ∑ α : Fin 4, su2TangentVec a u α • Pi.single α (1 : ℝ) := by
    funext β
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- **Exact Riemannian Tangential Gradient Identity on `S³`:**
    For every `u ∈ S³` (`sqNorm4 u = 1`) and `f` differentiable at `u`:
    `su2GradSq f u = (∑ α : Fin 4, (∂_α f u)²) - (∑ α : Fin 4, u α * ∂_α f u)²`. -/
theorem su2GradSq_eq_euclid_sub_radial {f : (Fin 4 → ℝ) → ℝ} {u : Fin 4 → ℝ}
    (hu : sqNorm4 u = 1) (hf : DifferentiableAt ℝ f u) :
    su2GradSq f u =
      (∑ α : Fin 4, (partialDeriv α f u) ^ 2) - (∑ α : Fin 4, u α * partialDeriv α f u) ^ 2 := by
  unfold su2GradSq
  have hp := su2TangentVec_parseval u (fun α => partialDeriv α f u)
  rw [hu, one_mul] at hp
  have hsum_eq : ∑ a : Fin 3, (su2LieDeriv a f u) ^ 2 =
      ∑ a : Fin 3, (∑ α : Fin 4, su2TangentVec a u α * partialDeriv α f u) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [su2LieDeriv_eq_sum a hf]
    congr 1
    refine Finset.sum_congr rfl fun α _ => mul_comm _ _
  rw [hsum_eq]
  have hsq : sqNorm4 (fun α => partialDeriv α f u) = ∑ α : Fin 4, (partialDeriv α f u) ^ 2 := by
    unfold sqNorm4; rw [Fin.sum_univ_four]
  rw [hsq] at hp
  linarith

-- ============================================================================
-- Section 4: Radial-Angular Independence & Full Non-Radial S³ Poincaré (C = 1/3)
-- ============================================================================

/-- Explicit Lebesgue density of `γ₄` on `ℝ⁴`. -/
noncomputable def γ₄Density (x : Fin 4 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ 4 * Real.exp (-sqNorm4 x / 2))

lemma measurable_γ₄Density : Measurable γ₄Density := by
  unfold γ₄Density
  exact ENNReal.measurable_ofReal.comp
    (measurable_const.mul
      (Real.continuous_exp.measurable.comp ((continuous_sqNorm4.neg.div_const 2).measurable)))

lemma γ₄_eq_withDensity : γ₄ = (volume : Measure (Fin 4 → ℝ)).withDensity γ₄Density := by
  have he_vol : MeasurePreserving fin4ToProd22 volume volume := volume_preserving_fin4ToProd22
  unfold γ₄
  refine Measure.pi_eq (μ := fun _ : Fin 4 => γ₁) (fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hpre : fin4ToProd22.symm ⁻¹' Set.univ.pi s = (s 0 ×ˢ s 3) ×ˢ (s 1 ×ˢ s 2) := by
    ext ⟨⟨a, d⟩, ⟨b, c⟩⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, fin4ToProd22]
    constructor
    · intro h; exact ⟨⟨h 0, h 3⟩, ⟨h 1, h 2⟩⟩
    · rintro ⟨⟨h0, h3⟩, ⟨h1, h2⟩⟩ i; fin_cases i <;> assumption
  rw [← he_vol.symm.setLIntegral_comp_preimage_emb fin4ToProd22.symm.measurableEmbedding
    γ₄Density (Set.univ.pi s), hpre]
  have hdens_fact : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      γ₄Density (fin4ToProd22.symm p) =
        (gaussianPDF 0 1 p.1.1 * gaussianPDF 0 1 p.1.2) *
        (gaussianPDF 0 1 p.2.1 * gaussianPDF 0 1 p.2.2) := by
    rintro ⟨⟨a, d⟩, ⟨b, c⟩⟩
    change ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ 4 * Real.exp (-(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2)) =
      (gaussianPDF 0 1 a * gaussianPDF 0 1 d) * (gaussianPDF 0 1 b * gaussianPDF 0 1 c)
    rw [gaussianPDF_def,
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 a),
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 b),
      ← ENNReal.ofReal_mul (mul_nonneg (gaussianPDFReal_nonneg 0 1 a) (gaussianPDFReal_nonneg 0 1 d))]
    congr 1
    have hpdf : ∀ t : ℝ, gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) :=
      fun t => γ₁PDF_eq t
    rw [hpdf a, hpdf d, hpdf b, hpdf c]
    have hmul :
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-d ^ 2 / 2))) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / 2))) =
        (Real.sqrt (2 * Real.pi))⁻¹ ^ 4 *
          (Real.exp (-a ^ 2 / 2) * Real.exp (-d ^ 2 / 2) *
           Real.exp (-b ^ 2 / 2) * Real.exp (-c ^ 2 / 2)) := by ring
    rw [hmul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  simp_rw [hdens_fact]
  have hm2 : Measurable (fun q : ℝ × ℝ => gaussianPDF 0 1 q.1 * gaussianPDF 0 1 q.2) :=
    ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  have hm4 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      (gaussianPDF 0 1 p.1.1 * gaussianPDF 0 1 p.1.2) *
      (gaussianPDF 0 1 p.2.1 * gaussianPDF 0 1 p.2.2)) :=
    (hm2.comp measurable_fst).mul (hm2.comp measurable_snd)
  have hprod_vol : (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) =
      (volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ)) := Measure.volume_eq_prod _ _
  rw [hprod_vol, setLIntegral_prod _ hm4.aemeasurable]
  simp_rw [lintegral_const_mul _ hm2]
  rw [lintegral_mul_const _ hm2]
  have hpair : ∀ u v : Set ℝ,
      ∫⁻ q in u ×ˢ v, gaussianPDF 0 1 q.1 * gaussianPDF 0 1 q.2 = γ₁ u * γ₁ v := fun u v => by
    rw [Measure.volume_eq_prod, setLIntegral_prod _ hm2.aemeasurable]
    simp_rw [lintegral_const_mul _ (measurable_gaussianPDF 0 1)]
    rw [lintegral_mul_const _ (measurable_gaussianPDF 0 1)]
    unfold γ₁
    rw [gaussianReal_apply 0 one_ne_zero u, gaussianReal_apply 0 one_ne_zero v]
  rw [hpair (s 0) (s 3), hpair (s 1) (s 2), Fin.prod_univ_four]
  ring

/-- Orthogonal invariance of `γ₄` under any `4 × 4` orthogonal matrix. -/
theorem γ₄_map_orthog (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hdet : |M.det| = 1) (hnorm : ∀ q : Fin 4 → ℝ, sqNorm4 (M.mulVec q) = sqNorm4 q) :
    Measure.map M.mulVec γ₄ = γ₄ := by
  have hdet_ne : M.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet; exact zero_ne_one hdet
  have hvol : Measure.map M.mulVec (volume : Measure (Fin 4 → ℝ)) = volume := by
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := M) hdet_ne
    rw [abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_smul] at h
    exact h
  rw [γ₄_eq_withDensity]
  ext s hs
  have hmM : Measurable M.mulVec := (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
  rw [Measure.map_apply hmM hs, withDensity_apply _ (hmM hs), withDensity_apply _ hs]
  have hdens : ∀ q, γ₄Density q = γ₄Density (M.mulVec q) := fun q => by
    unfold γ₄Density; rw [hnorm q]
  calc
    ∫⁻ q in M.mulVec ⁻¹' s, γ₄Density q
        = ∫⁻ q in M.mulVec ⁻¹' s, γ₄Density (M.mulVec q) :=
          setLIntegral_congr_fun (hmM hs) (fun q _ => hdens q)
    _ = ∫⁻ y in s, γ₄Density y ∂(Measure.map M.mulVec volume) :=
          (setLIntegral_map hs measurable_γ₄Density hmM).symm
    _ = ∫⁻ y in s, γ₄Density y := by rw [hvol]

lemma γ₄_singleton_zero : γ₄ ({0} : Set (Fin 4 → ℝ)) = 0 := by
  rw [γ₄_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0)]
  have hvol0 : (volume : Measure (Fin 4 → ℝ)) ({0} : Set (Fin 4 → ℝ)) = 0 := measure_singleton 0
  rw [setLIntegral_measure_zero _ _ hvol0]

/-- Radial projection of `γ₄` onto `SU2Mat` coincides with the normalized Haar measure `su2Haar`. -/
theorem γ₄_map_projToSU2 : Measure.map projToSU2 γ₄ = su2Haar := by
  haveI : IsProbabilityMeasure (Measure.map projToSU2 γ₄) :=
    Measure.isProbabilityMeasure_map measurable_projToSU2.aemeasurable
  haveI : (Measure.map projToSU2 γ₄).IsMulLeftInvariant := by
    constructor
    intro g
    have hmul : Measurable (fun U : SU2Mat => g * U) := (continuous_const_mul g).measurable
    have hM : Measurable (quatLeftMat g).mulVec :=
      (Matrix.toLin' (quatLeftMat g)).continuous_of_finiteDimensional.measurable
    have hae : (fun q => g * projToSU2 q) =ᵐ[γ₄] (fun q => projToSU2 ((quatLeftMat g).mulVec q)) := by
      filter_upwards [compl_mem_ae_iff.mpr γ₄_singleton_zero] with q hq
      exact (projToSU2_quatLeftMat g hq).symm
    calc
      Measure.map (g * ·) (Measure.map projToSU2 γ₄)
          = Measure.map (fun q => g * projToSU2 q) γ₄ := by
            rw [Measure.map_map hmul measurable_projToSU2]; rfl
      _ = Measure.map (fun q => projToSU2 ((quatLeftMat g).mulVec q)) γ₄ :=
            Measure.map_congr hae
      _ = Measure.map projToSU2 (Measure.map (quatLeftMat g).mulVec γ₄) := by
            rw [Measure.map_map measurable_projToSU2 hM]; rfl
      _ = Measure.map projToSU2 γ₄ := by
            rw [γ₄_map_orthog (quatLeftMat g) (quatLeftMat_abs_det g) (quatLeftMat_sqNorm4 g)]
  exact su2Haar_unique (Measure.map projToSU2 γ₄)

/-- **Exact Radial–Angular Independence under `γ₄`:**
    For any measurable radial function `ψ : ℝ → ℝ` with `ψ ∘ sqNorm4` `γ₄`-integrable
    and any continuous `h : SU2Mat → ℝ`:
    `∫ x, ψ (sqNorm4 x) * h (projToSU2 x) ∂γ₄ = (∫ x, ψ (sqNorm4 x) ∂γ₄) * (∫ U, h U ∂su2Haar)`. -/
theorem gamma4_radial_angular_factorization {ψ : ℝ → ℝ} {h : SU2Mat → ℝ}
    (hψ_int : Integrable (fun x : Fin 4 → ℝ => ψ (sqNorm4 x)) γ₄)
    (hh_cont : Continuous h) :
    ∫ x, ψ (sqNorm4 x) * h (projToSU2 x) ∂γ₄ =
      (∫ x, ψ (sqNorm4 x) ∂γ₄) * (∫ U, h U ∂su2Haar) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hh_cont.continuousOn
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg (h 1)) (hM 1 (mem_univ _))
  -- Joint integrability of (U, x) ↦ ψ (sqNorm4 x) * h (U * projToSU2 x) on su2Haar × γ₄
  have hjoint_meas : AEStronglyMeasurable
      (fun p : SU2Mat × (Fin 4 → ℝ) => ψ (sqNorm4 p.2) * h (p.1 * projToSU2 p.2))
      (su2Haar.prod γ₄) := by
    have h1 : AEStronglyMeasurable (fun p : SU2Mat × (Fin 4 → ℝ) => ψ (sqNorm4 p.2))
        (su2Haar.prod γ₄) := hψ_int.aestronglyMeasurable.comp_snd
    have h2 : Measurable (fun p : SU2Mat × (Fin 4 → ℝ) => h (p.1 * projToSU2 p.2)) :=
      hh_cont.measurable.comp (continuous_mul.measurable.comp
        (measurable_fst.prodMk (measurable_projToSU2.comp measurable_snd)))
    exact h1.mul h2.aestronglyMeasurable
  have hjoint_int : Integrable
      (fun p : SU2Mat × (Fin 4 → ℝ) => ψ (sqNorm4 p.2) * h (p.1 * projToSU2 p.2))
      (su2Haar.prod γ₄) := by
    have hdom : Integrable (fun p : SU2Mat × (Fin 4 → ℝ) => M * ‖ψ (sqNorm4 p.2)‖)
        (su2Haar.prod γ₄) := (hψ_int.norm.const_mul M).comp_snd su2Haar
    refine hdom.mono' hjoint_meas (ae_of_all _ fun p => ?_)
    rw [norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM (p.1 * projToSU2 p.2) (mem_univ _)) (norm_nonneg _)
  -- For every U ∈ SU2Mat, O(4)-invariance under quatLeftMat U preserves the inner x-integral
  have hinv : ∀ U : SU2Mat,
      ∫ x, ψ (sqNorm4 x) * h (U * projToSU2 x) ∂γ₄ =
        ∫ x, ψ (sqNorm4 x) * h (projToSU2 x) ∂γ₄ := by
    intro U
    have hM_meas : Measurable (quatLeftMat U).mulVec :=
      (Matrix.toLin' (quatLeftMat U)).continuous_of_finiteDimensional.measurable
    have hae : (fun x => ψ (sqNorm4 x) * h (U * projToSU2 x)) =ᵐ[γ₄]
        (fun x => ψ (sqNorm4 ((quatLeftMat U).mulVec x)) * h (projToSU2 ((quatLeftMat U).mulVec x))) := by
      filter_upwards [compl_mem_ae_iff.mpr γ₄_singleton_zero] with x hx
      rw [quatLeftMat_sqNorm4 U x, projToSU2_quatLeftMat U hx]
    rw [integral_congr_ae hae]
    have hmeas_g : AEStronglyMeasurable (fun y => ψ (sqNorm4 y) * h (projToSU2 y))
        (Measure.map (quatLeftMat U).mulVec γ₄) := by
      rw [γ₄_map_orthog (quatLeftMat U) (quatLeftMat_abs_det U) (quatLeftMat_sqNorm4 U)]
      exact hψ_int.aestronglyMeasurable.mul (hh_cont.measurable.comp measurable_projToSU2).aestronglyMeasurable
    have hmap := integral_map hM_meas.aemeasurable hmeas_g
    rw [γ₄_map_orthog (quatLeftMat U) (quatLeftMat_abs_det U) (quatLeftMat_sqNorm4 U)] at hmap
    exact hmap.symm
  calc
    ∫ x, ψ (sqNorm4 x) * h (projToSU2 x) ∂γ₄
        = ∫ U, (∫ x, ψ (sqNorm4 x) * h (projToSU2 x) ∂γ₄) ∂su2Haar := by simp
    _ = ∫ U, (∫ x, ψ (sqNorm4 x) * h (U * projToSU2 x) ∂γ₄) ∂su2Haar := by
          simp_rw [hinv]
    _ = ∫ p, ψ (sqNorm4 p.2) * h (p.1 * projToSU2 p.2) ∂(su2Haar.prod γ₄) :=
          (integral_prod _ hjoint_int).symm
    _ = ∫ x, (∫ U, ψ (sqNorm4 x) * h (U * projToSU2 x) ∂su2Haar) ∂γ₄ :=
          integral_prod_symm _ hjoint_int
    _ = ∫ x, ψ (sqNorm4 x) * (∫ U, h (U * projToSU2 x) ∂su2Haar) ∂γ₄ := by
          simp_rw [integral_const_mul]
    _ = ∫ x, ψ (sqNorm4 x) * (∫ U, h U ∂su2Haar) ∂γ₄ := by
          simp_rw [integral_mul_right_eq_self h]
    _ = (∫ x, ψ (sqNorm4 x) ∂γ₄) * (∫ U, h U ∂su2Haar) :=
          integral_mul_const _ _

/-- Closed unit ball `{ u : Fin 4 → ℝ | sqNorm4 u ≤ 1 }` is compact. -/
lemma isCompact_closedUnitBall4 : IsCompact { u : Fin 4 → ℝ | sqNorm4 u ≤ 1 } := by
  have hclosed : IsClosed { u : Fin 4 → ℝ | sqNorm4 u ≤ 1 } :=
    isClosed_le continuous_sqNorm4 continuous_const
  have hsub : { u : Fin 4 → ℝ | sqNorm4 u ≤ 1 } ⊆ Set.univ.pi (fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1) := by
    intro q hq i _
    have hq' : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 ≤ 1 := hq
    have hsq : q i ^ 2 ≤ 1 := by
      fin_cases i <;>
        (dsimp; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)])
    exact ⟨by nlinarith, by nlinarith⟩
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- **THE HEADLINE THEOREM — Full Non-Radial Sharp `S³ ≅ SU(2)` Poincaré Inequality (`C_PI = 1 / 3`):**
    For ANY `C²` function `f : (Fin 4 → ℝ) → ℝ` (arbitrary non-radial observable on `S³ ≅ SU(2)`),
    `probVariance su2Haar (fun U => f (su2ToS3 U).1) ≤ (1 / 3) * ∫ U, su2GradSq f (su2ToS3 U).1 ∂su2Haar`. -/
theorem su2_full_nonradial_poincare_sharp {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    probVariance su2Haar (fun U => f (su2ToS3 U).1) ≤
      (1 / 3 : ℝ) * ∫ U, su2GradSq f (su2ToS3 U).1 ∂su2Haar := by
  set m : ℝ := ∫ U, f (su2ToS3 U).1 ∂su2Haar
  let g : (Fin 4 → ℝ) → ℝ := fun u => f u - m
  have hg : ContDiff ℝ 2 g := hf.sub contDiff_const
  have hg_cont : Continuous g := hg.continuous
  have hg_diff : ∀ u, DifferentiableAt ℝ g u := fun u => (hg.differentiable (by norm_num)).differentiableAt
  have hf_diff : ∀ u, DifferentiableAt ℝ f u := fun u => (hf.differentiable (by norm_num)).differentiableAt
  have hdg_eq_df : ∀ α u, partialDeriv α g u = partialDeriv α f u := fun α u => by
    unfold partialDeriv g
    have h1 : fderiv ℝ (fun v => f v - m) u = fderiv ℝ f u := by
      have h := (hf_diff u).hasFDerivAt.sub_const m
      exact h.fderiv
    rw [h1]
  have hdg_c1 : ∀ α : Fin 4, ContDiff ℝ 1 (fun u => partialDeriv α g u) := fun α => by
    unfold partialDeriv
    exact (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hdg_cont : ∀ α : Fin 4, Continuous (fun u => partialDeriv α g u) := fun α =>
    (hdg_c1 α).continuous
  -- Define the smooth gradient coefficient Φ α u so that ∂_α G_ε(x) = Φ α (u_ε(x))
  let Φ : Fin 4 → (Fin 4 → ℝ) → ℝ := fun α u =>
    u α * (g u - ∑ β : Fin 4, u β * partialDeriv β g u) + partialDeriv α g u
  have hΦ_c1 : ∀ α : Fin 4, ContDiff ℝ 1 (Φ α) := fun α => by
    unfold Φ
    have hcoord : ∀ β : Fin 4, ContDiff ℝ 1 (fun u : Fin 4 → ℝ => u β) := fun β =>
      contDiff_apply ℝ ℝ β
    have hsum : ContDiff ℝ 1 (fun u : Fin 4 → ℝ => ∑ β : Fin 4, u β * partialDeriv β g u) :=
      ContDiff.sum fun β _ => (hcoord β).mul (hdg_c1 β)
    exact ((hcoord α).mul ((hg.of_le (by norm_num)).sub hsum)).add (hdg_c1 α)
  -- Uniform bounds on the compact closed unit ball B = { u | sqNorm4 u ≤ 1 }
  let B : Set (Fin 4 → ℝ) := { u : Fin 4 → ℝ | sqNorm4 u ≤ 1 }
  have hB_comp : IsCompact B := isCompact_closedUnitBall4
  obtain ⟨M₀, hM₀⟩ := hB_comp.exists_bound_of_continuousOn hg_cont.continuousOn
  have hM₀_nn : 0 ≤ M₀ := le_trans (norm_nonneg (g 0)) (hM₀ 0 (by simp [B, sqNorm4]))
  have hΦ_bdd : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ α : Fin 4, ∀ u ∈ B, |Φ α u| ≤ K₀ := by
    have h_each : ∀ α : Fin 4, ∃ C : ℝ, ∀ u ∈ B, |Φ α u| ≤ C := fun α => by
      obtain ⟨C, hC⟩ := hB_comp.exists_bound_of_continuousOn (hΦ_c1 α).continuous.continuousOn
      exact ⟨C, fun u hu => by simpa [Real.norm_eq_abs] using hC u hu⟩
    choose C hC using h_each
    refine ⟨max 0 (max (C 0) (max (C 1) (max (C 2) (C 3)))), le_max_left _ _, fun α u hu => ?_⟩
    fin_cases α
    · exact le_trans (hC 0 u hu) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (hC 1 u hu) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    · exact le_trans (hC 2 u hu) (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
    · exact le_trans (hC 3 u hu) (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
  obtain ⟨K₀, hK₀_nn, hK₀⟩ := hΦ_bdd
  have hDΦ_bdd : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ α : Fin 4, ∀ u ∈ B, ‖fderiv ℝ (Φ α) u‖ ≤ K₁ := by
    have h_each : ∀ α : Fin 4, ∃ C : ℝ, ∀ u ∈ B, ‖fderiv ℝ (Φ α) u‖ ≤ C := fun α =>
      hB_comp.exists_bound_of_continuousOn
        ((hΦ_c1 α).continuous_fderiv (by norm_num)).continuousOn
    choose C hC using h_each
    refine ⟨max 0 (max (C 0) (max (C 1) (max (C 2) (C 3)))), le_max_left _ _, fun α u hu => ?_⟩
    fin_cases α
    · exact le_trans (hC 0 u hu) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (hC 1 u hu) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    · exact le_trans (hC 2 u hu) (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
    · exact le_trans (hC 3 u hu) (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := hDΦ_bdd
  -- For every ε > 0, apply gaussian4D_poincare to G_ε(x) = r_ε(x) * g(x / r_ε(x))
  let rε : ℝ → (Fin 4 → ℝ) → ℝ := fun ε x => Real.sqrt (sqNorm4 x + ε ^ 2)
  let uε : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun ε x i => x i / rε ε x
  let Gε : ℝ → (Fin 4 → ℝ) → ℝ := fun ε x => rε ε x * g (uε ε x)
  have huε_mem_B : ∀ {ε : ℝ}, 0 < ε → ∀ x : Fin 4 → ℝ, uε ε x ∈ B := by
    intro ε hε x
    change sqNorm4 (uε ε x) ≤ 1
    have hpos : 0 < sqNorm4 x + ε ^ 2 := add_pos_of_nonneg_of_pos (sqNorm4_nonneg x) (sq_pos_of_pos hε)
    have hr_pos : 0 < rε ε x := Real.sqrt_pos.mpr hpos
    have hr2 : (rε ε x) ^ 2 = sqNorm4 x + ε ^ 2 := Real.sq_sqrt hpos.le
    unfold sqNorm4 at hpos hr2 ⊢
    unfold uε
    have hne : rε ε x ≠ 0 := hr_pos.ne'
    have hnum : (x 0 / rε ε x) ^ 2 + (x 1 / rε ε x) ^ 2 + (x 2 / rε ε x) ^ 2 + (x 3 / rε ε x) ^ 2 =
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / (rε ε x) ^ 2 := by
      field_simp [hne]
    rw [hnum, hr2, div_le_one hpos]
    linarith [sq_nonneg ε]
  have hPI_eps : ∀ {ε : ℝ}, 0 < ε →
      probVariance γ₄ (Gε ε) ≤ ∑ α : Fin 4, ∫ x, (Φ α (uε ε x)) ^ 2 ∂γ₄ := by
    intro ε hε
    have hr_pos : ∀ x : Fin 4 → ℝ, 0 < rε ε x := fun x =>
      Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sqNorm4_nonneg x) (sq_pos_of_pos hε))
    have hr_ge : ∀ x : Fin 4 → ℝ, ε ≤ rε ε x := fun x => by
      have : ε ^ 2 ≤ sqNorm4 x + ε ^ 2 := by linarith [sqNorm4_nonneg x]
      simpa [rε, Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt this
    have hr_cont : Continuous (rε ε) :=
      Real.continuous_sqrt.comp (continuous_sqNorm4.add continuous_const)
    have hu_cont : Continuous (uε ε) := by
      rw [continuous_pi_iff]
      intro i
      exact (continuous_apply i).div hr_cont (fun x => (hr_pos x).ne')
    -- Derivative of t ↦ rε ε (update x α t) and t ↦ uε ε (update x α t)
    have hr_deriv : ∀ x α,
        HasDerivAt (fun t => rε ε (Function.update x α t)) (uε ε x α) (x α) := by
      intro x α
      have hsq_deriv : HasDerivAt (fun t => sqNorm4 (Function.update x α t) + ε ^ 2) (2 * x α) (x α) := by
        have hfn : (fun t => sqNorm4 (Function.update x α t) + ε ^ 2) =
            fun t => t ^ 2 + (sqNorm4 x - (x α) ^ 2 + ε ^ 2) := by
          funext t
          unfold sqNorm4
          fin_cases α <;> simp [Function.update] <;> ring
        rw [hfn]
        refine ((hasDerivAt_pow 2 (x α)).add_const _).congr_deriv ?_
        ring
      have hpos : sqNorm4 x + ε ^ 2 ≠ 0 :=
        (add_pos_of_nonneg_of_pos (sqNorm4_nonneg x) (sq_pos_of_pos hε)).ne'
      have hupd : sqNorm4 (Function.update x α (x α)) + ε ^ 2 = sqNorm4 x + ε ^ 2 := by
        rw [Function.update_eq_self]
      have hsqrt := hsq_deriv.sqrt (by rwa [hupd])
      refine hsqrt.congr_deriv ?_
      rw [hupd]
      unfold uε rε
      have hne : Real.sqrt (sqNorm4 x + ε ^ 2) ≠ 0 := (hr_pos x).ne'
      field_simp [hne]
    let duε : Fin 4 → (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun α x β =>
      ((if β = α then (1 : ℝ) else 0) - uε ε x α * uε ε x β) / rε ε x
    have hu_deriv : ∀ x α,
        HasDerivAt (fun t => uε ε (Function.update x α t)) (duε α x) (x α) := by
      intro x α
      rw [hasDerivAt_pi]
      intro β
      have hnum : HasDerivAt (fun t => (Function.update x α t) β)
          (if β = α then (1 : ℝ) else 0) (x α) := by
        by_cases hβα : β = α
        · subst hβα
          simp only [Function.update_self, ↓reduceIte]
          exact hasDerivAt_id (x β)
        · simp only [Function.update_of_ne hβα, hβα, ↓reduceIte]
          exact hasDerivAt_const (x α) (x β)
      have hdiv := hnum.div (hr_deriv x α) (by rw [Function.update_eq_self]; exact (hr_pos x).ne')
      refine hdiv.congr_deriv ?_
      rw [Function.update_eq_self]
      unfold duε uε
      have hne : rε ε x ≠ 0 := (hr_pos x).ne'
      field_simp [hne]
    -- Derivative of t ↦ Gε ε (update x α t) equals Φ α (uε ε x)
    have hG_deriv : ∀ x α,
        HasDerivAt (fun t => Gε ε (Function.update x α t)) (Φ α (uε ε x)) (x α) := by
      intro x α
      have hg_comp : HasDerivAt (fun t => g (uε ε (Function.update x α t)))
          (fderiv ℝ g (uε ε x) (duε α x)) (x α) := by
        have h0 : HasFDerivAt g (fderiv ℝ g (uε ε x)) (uε ε (Function.update x α (x α))) := by
          rw [Function.update_eq_self]; exact (hg_diff (uε ε x)).hasFDerivAt
        exact h0.comp_hasDerivAt (x α) (hu_deriv x α)
      have hmul := (hr_deriv x α).fun_mul hg_comp
      refine hmul.congr_deriv ?_
      rw [Function.update_eq_self]
      have hdecomp : duε α x = ∑ β : Fin 4, duε α x β • Pi.single β (1 : ℝ) := by
        funext γ; simp [Finset.sum_apply, Pi.single_apply]
      have hfderiv_sum : fderiv ℝ g (uε ε x) (duε α x) =
          ∑ β : Fin 4, duε α x β * partialDeriv β g (uε ε x) := by
        conv_lhs => rw [hdecomp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun β _ => by
          rw [map_smul, smul_eq_mul]; rfl
      rw [hfderiv_sum, Finset.mul_sum]
      have hne : rε ε x ≠ 0 := (hr_pos x).ne'
      have hterm : ∀ β : Fin 4,
          rε ε x * (duε α x β * partialDeriv β g (uε ε x)) =
            (if β = α then partialDeriv β g (uε ε x) else 0) -
              uε ε x α * (uε ε x β * partialDeriv β g (uε ε x)) := by
        intro β
        unfold duε
        split_ifs
        · field_simp [hne]
        · field_simp [hne]; ring
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum]
      unfold Φ; ring
    -- Second derivative along coordinate α via fderiv (Φ α)
    let d2Gε : Fin 4 → (Fin 4 → ℝ) → ℝ := fun α x =>
      fderiv ℝ (Φ α) (uε ε x) (duε α x)
    have hdG_deriv : ∀ x α,
        HasDerivAt (fun t => Φ α (uε ε (Function.update x α t))) (d2Gε α x) (x α) := by
      intro x α
      have h0 : HasFDerivAt (Φ α) (fderiv ℝ (Φ α) (uε ε x)) (uε ε (Function.update x α (x α))) := by
        rw [Function.update_eq_self]
        exact ((hΦ_c1 α).differentiable (by norm_num)).differentiableAt.hasFDerivAt
      exact h0.comp_hasDerivAt (x α) (hu_deriv x α)
    have hd2G_cont : ∀ α, Continuous (d2Gε α) := fun α => by
      have hdu_cont : Continuous (duε α) := by
        rw [continuous_pi_iff]
        intro β
        unfold duε
        exact (continuous_const.sub
          (((continuous_apply α).comp hu_cont).mul ((continuous_apply β).comp hu_cont))).div
          hr_cont (fun x => (hr_pos x).ne')
      exact (((hΦ_c1 α).continuous_fderiv (by norm_num)).comp hu_cont).clm_apply hdu_cont
    have hdu_norm : ∀ α x, ‖duε α x‖ ≤ 2 / ε := by
      intro α x
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro β
      rw [Real.norm_eq_abs]
      unfold duε
      rw [abs_div, abs_of_pos (hr_pos x)]
      have huB := huε_mem_B hε x
      have hu_le : ∀ γ : Fin 4, |uε ε x γ| ≤ 1 := fun γ => by
        have hq : uε ε x 0 ^ 2 + uε ε x 1 ^ 2 + uε ε x 2 ^ 2 + uε ε x 3 ^ 2 ≤ 1 := huB
        have hsq : uε ε x γ ^ 2 ≤ 1 := by
          fin_cases γ <;>
            (dsimp; nlinarith [sq_nonneg (uε ε x 0), sq_nonneg (uε ε x 1),
              sq_nonneg (uε ε x 2), sq_nonneg (uε ε x 3)])
        rw [abs_le]; constructor <;> nlinarith
      have hnum : |(if β = α then (1 : ℝ) else 0) - uε ε x α * uε ε x β| ≤ 2 := by
        have hmul : |uε ε x α * uε ε x β| ≤ 1 := by
          rw [abs_mul]
          nlinarith [hu_le α, hu_le β, abs_nonneg (uε ε x α), abs_nonneg (uε ε x β)]
        split_ifs
        · calc |1 - uε ε x α * uε ε x β| ≤ |(1 : ℝ)| + |uε ε x α * uε ε x β| := abs_sub _ _
            _ ≤ 1 + 1 := by rw [abs_one]; linarith
            _ = 2 := by norm_num
        · simpa using le_trans hmul (by norm_num)
      calc
        |(if β = α then (1 : ℝ) else 0) - uε ε x α * uε ε x β| / rε ε x
            ≤ 2 / rε ε x := div_le_div_of_nonneg_right hnum (hr_pos x).le
        _ ≤ 2 / ε := div_le_div_of_nonneg_left (by norm_num) hε (hr_ge x)
    -- Apply gaussian4D_poincare!
    have h4D := gaussian4D_poincare
      (G := Gε ε) (dG := fun α x => Φ α (uε ε x)) (d2G := d2Gε)
      (C₀ := M₀ * max 1 ε) (C₁ := K₀) (C₂ := K₁ * (2 / ε))
      (mul_nonneg hM₀_nn (le_trans zero_le_one (le_max_left _ _)))
      hK₀_nn (mul_nonneg hK₁_nn (by positivity))
      (hr_cont.mul (hg_cont.comp hu_cont))
      (fun α => (hΦ_c1 α).continuous.comp hu_cont)
      (fun α => (hd2G_cont α).measurable)
      hG_deriv hdG_deriv
      (fun x => by
        unfold Gε
        rw [abs_mul, abs_of_pos (hr_pos x)]
        have hg_b : |g (uε ε x)| ≤ M₀ := by
          simpa [Real.norm_eq_abs] using hM₀ (uε ε x) (huε_mem_B hε x)
        have hr_le : rε ε x ≤ max 1 ε * (1 + ∑ α : Fin 4, |x α|) := by
          have h1 : rε ε x ≤ ε + ∑ α : Fin 4, |x α| := by
            unfold rε sqNorm4
            rw [Fin.sum_univ_four]
            have hnn : 0 ≤ ε + (|x 0| + |x 1| + |x 2| + |x 3|) := by positivity
            rw [Real.sqrt_le_left hnn]
            have h0 : |x 0| ^ 2 = x 0 ^ 2 := sq_abs _
            have h1' : |x 1| ^ 2 = x 1 ^ 2 := sq_abs _
            have h2' : |x 2| ^ 2 = x 2 ^ 2 := sq_abs _
            have h3' : |x 3| ^ 2 = x 3 ^ 2 := sq_abs _
            nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
          have hS : 0 ≤ ∑ α : Fin 4, |x α| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          have hm1 : 1 ≤ max 1 ε := le_max_left _ _
          have hme : ε ≤ max 1 ε := le_max_right _ _
          nlinarith
        calc
          rε ε x * |g (uε ε x)| ≤ rε ε x * M₀ := mul_le_mul_of_nonneg_left hg_b (hr_pos x).le
          _ ≤ (max 1 ε * (1 + ∑ α : Fin 4, |x α|)) * M₀ :=
                mul_le_mul_of_nonneg_right hr_le hM₀_nn
          _ = M₀ * max 1 ε * (1 + ∑ α : Fin 4, |x α|) := by ring)
      (fun α x => hK₀ α (uε ε x) (huε_mem_B hε x))
      (fun α x => by
        dsimp [d2Gε]
        calc
          |fderiv ℝ (Φ α) (uε ε x) (duε α x)|
              = ‖fderiv ℝ (Φ α) (uε ε x) (duε α x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (Φ α) (uε ε x)‖ * ‖duε α x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ K₁ * (2 / ε) := mul_le_mul (hK₁ α (uε ε x) (huε_mem_B hε x))
                (hdu_norm α x) (norm_nonneg _) hK₁_nn)
    have hderiv_eq : ∀ α : Fin 4,
        ∫ x, (deriv (fun t => Gε ε (Function.update x α t)) (x α)) ^ 2 ∂γ₄ =
          ∫ x, (Φ α (uε ε x)) ^ 2 ∂γ₄ := fun α => by
      congr 1; funext x; rw [(hG_deriv x α).deriv]
    simpa only [hderiv_eq] using h4D
  -- Take the limit ε_n = 1 / (n + 1) → 0⁺ via Dominated Convergence!
  let εSeq : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < εSeq n := fun n => by dsimp [εSeq]; positivity
  have hε_le_one : ∀ n : ℕ, εSeq n ≤ 1 := fun n => by
    dsimp [εSeq]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_tendsto : Tendsto εSeq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- Pointwise convergence for x ≠ 0
  have hr_tendsto : ∀ x : Fin 4 → ℝ,
      Tendsto (fun n => rε (εSeq n) x) atTop (𝓝 (Real.sqrt (sqNorm4 x))) := fun x => by
    have hsq : Tendsto (fun n => sqNorm4 x + (εSeq n) ^ 2) atTop (𝓝 (sqNorm4 x)) := by
      simpa using (tendsto_const_nhds (x := sqNorm4 x)).add (hε_tendsto.pow 2)
    exact (Real.continuous_sqrt.tendsto (sqNorm4 x)).comp hsq
  have hu_tendsto : ∀ {x : Fin 4 → ℝ}, x ≠ 0 →
      Tendsto (fun n => uε (εSeq n) x) atTop (𝓝 (projToS3 x).1) := by
    intro x hx
    have hqn : sqNorm4 x ≠ 0 := by rwa [ne_eq, sqNorm4_eq_zero_iff]
    have hpos : 0 < sqNorm4 x := lt_of_le_of_ne (sqNorm4_nonneg x) (Ne.symm hqn)
    have hsqrt_ne : Real.sqrt (sqNorm4 x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [tendsto_pi_nhds]
    intro i
    have hproj : (projToS3 x).1 i = x i / Real.sqrt (sqNorm4 x) := by
      simp [projToS3, hqn]
    rw [hproj]
    exact tendsto_const_nhds.div (hr_tendsto x) hsqrt_ne
  -- Limit 1: ∫ Gε (εSeq n) ∂γ₄ → ∫ √(sqNorm4 x) * g (projToS3 x).1 ∂γ₄ = 0
  have hmean_lim : Tendsto (fun n => ∫ x, Gε (εSeq n) x ∂γ₄) atTop (𝓝 0) := by
    have htarget : ∫ x, Real.sqrt (sqNorm4 x) * g (projToS3 x).1 ∂γ₄ = 0 := by
      have hcomp : (fun x => Real.sqrt (sqNorm4 x) * g (projToS3 x).1) =
          fun x => Real.sqrt (sqNorm4 x) * (fun U : SU2Mat => g (su2ToS3 U).1) (projToSU2 x) := by
        funext x
        have hps : su2ToS3 (projToSU2 x) = projToS3 x :=
          su2ToS3Homeomorph.apply_symm_apply (projToS3 x)
        dsimp only
        rw [hps]
      have hcont_h : Continuous (fun U : SU2Mat => g (su2ToS3 U).1) :=
        hg_cont.comp (continuous_subtype_val.comp su2ToS3Homeomorph.continuous)
      rw [hcomp, gamma4_radial_angular_factorization (ψ := Real.sqrt) (h := fun U : SU2Mat => g (su2ToS3 U).1)
        integrable_sqrt_sqNorm4_γ₄ hcont_h]
      have hg_mean : ∫ U, g (su2ToS3 U).1 ∂su2Haar = 0 := by
        have hf_int : Integrable (fun U => f (su2ToS3 U).1) su2Haar :=
          (hf.continuous.comp (continuous_subtype_val.comp su2ToS3Homeomorph.continuous)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        unfold g
        rw [integral_sub hf_int (integrable_const m)]
        simp [m]
      rw [hg_mean, mul_zero]
    rw [← htarget]
    refine tendsto_integral_of_dominated_convergence (fun x => M₀ * (Real.sqrt (sqNorm4 x) + 1))
      (fun n => by
        have hr_c : Continuous (rε (εSeq n)) :=
          Real.continuous_sqrt.comp (continuous_sqNorm4.add continuous_const)
        have hu_c : Continuous (uε (εSeq n)) := continuous_pi fun i =>
          (continuous_apply i).div hr_c fun x =>
            (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sqNorm4_nonneg x) (sq_pos_of_pos (hε_pos n)))).ne'
        exact (hr_c.mul (hg_cont.comp hu_c)).aestronglyMeasurable)
      ((integrable_sqrt_sqNorm4_γ₄.add (integrable_const 1)).const_mul M₀)
      (fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        unfold Gε
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hg_b : |g (uε (εSeq n) x)| ≤ M₀ := by
          simpa [Real.norm_eq_abs] using hM₀ _ (huε_mem_B (hε_pos n) x)
        have hr_b : rε (εSeq n) x ≤ Real.sqrt (sqNorm4 x) + 1 := by
          unfold rε
          rw [Real.sqrt_le_left (by positivity)]
          have hsq : Real.sqrt (sqNorm4 x) ^ 2 = sqNorm4 x := Real.sq_sqrt (sqNorm4_nonneg x)
          have hε2 : (εSeq n) ^ 2 ≤ 1 := by nlinarith [hε_pos n, hε_le_one n]
          nlinarith [Real.sqrt_nonneg (sqNorm4 x)]
        calc
          rε (εSeq n) x * |g (uε (εSeq n) x)| ≤ rε (εSeq n) x * M₀ :=
            mul_le_mul_of_nonneg_left hg_b (Real.sqrt_nonneg _)
          _ ≤ (Real.sqrt (sqNorm4 x) + 1) * M₀ := mul_le_mul_of_nonneg_right hr_b hM₀_nn
          _ = M₀ * (Real.sqrt (sqNorm4 x) + 1) := by ring)
      (by
        filter_upwards [compl_mem_ae_iff.mpr γ₄_singleton_zero] with x hx
        exact (hr_tendsto x).mul ((hg_cont.tendsto _).comp (hu_tendsto hx)))
  -- Limit 2: ∫ (Gε (εSeq n))² ∂γ₄ → 4 * probVariance su2Haar (f ∘ su2ToS3)
  have hsq_lim : Tendsto (fun n => ∫ x, (Gε (εSeq n) x) ^ 2 ∂γ₄) atTop
      (𝓝 (4 * probVariance su2Haar (fun U => f (su2ToS3 U).1))) := by
    have htarget : ∫ x, sqNorm4 x * (g (projToS3 x).1) ^ 2 ∂γ₄ =
        4 * probVariance su2Haar (fun U => f (su2ToS3 U).1) := by
      have hcomp : (fun x => sqNorm4 x * (g (projToS3 x).1) ^ 2) =
          fun x => id (sqNorm4 x) * (fun U : SU2Mat => (g (su2ToS3 U).1) ^ 2) (projToSU2 x) := by
        funext x
        have hps : su2ToS3 (projToSU2 x) = projToS3 x :=
          su2ToS3Homeomorph.apply_symm_apply (projToS3 x)
        simp [hps]
      have hcont_h : Continuous (fun U : SU2Mat => (g (su2ToS3 U).1) ^ 2) :=
        (hg_cont.comp (continuous_subtype_val.comp su2ToS3Homeomorph.continuous)).pow 2
      rw [hcomp, gamma4_radial_angular_factorization (ψ := id) (h := fun U : SU2Mat => (g (su2ToS3 U).1) ^ 2)
        integrable_sqNorm4_γ₄ hcont_h]
      simp only [id_eq, integral_sqNorm4_γ₄]
      rfl
    rw [← htarget]
    refine tendsto_integral_of_dominated_convergence (fun x => M₀ ^ 2 * (sqNorm4 x + 1))
      (fun n => by
        have hr_c : Continuous (rε (εSeq n)) :=
          Real.continuous_sqrt.comp (continuous_sqNorm4.add continuous_const)
        have hu_c : Continuous (uε (εSeq n)) := continuous_pi fun i =>
          (continuous_apply i).div hr_c fun x =>
            (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sqNorm4_nonneg x) (sq_pos_of_pos (hε_pos n)))).ne'
        exact ((hr_c.mul (hg_cont.comp hu_c)).pow 2).aestronglyMeasurable)
      ((integrable_sqNorm4_γ₄.add (integrable_const 1)).const_mul (M₀ ^ 2))
      (fun n => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        unfold Gε
        rw [mul_pow, Real.sq_sqrt (add_nonneg (sqNorm4_nonneg x) (sq_nonneg _))]
        have hg_b : |g (uε (εSeq n) x)| ≤ M₀ := by
          simpa [Real.norm_eq_abs] using hM₀ _ (huε_mem_B (hε_pos n) x)
        have hg2 : g (uε (εSeq n) x) ^ 2 ≤ M₀ ^ 2 := by
          nlinarith [abs_nonneg (g (uε (εSeq n) x)), sq_abs (g (uε (εSeq n) x))]
        have hε2 : (εSeq n) ^ 2 ≤ 1 := by nlinarith [hε_pos n, hε_le_one n]
        nlinarith [sqNorm4_nonneg x, sq_nonneg M₀])
      (by
        filter_upwards [compl_mem_ae_iff.mpr γ₄_singleton_zero] with x hx
        have h1 := ((hr_tendsto x).mul ((hg_cont.tendsto _).comp (hu_tendsto hx))).pow 2
        rw [mul_pow, Real.sq_sqrt (sqNorm4_nonneg x)] at h1
        exact h1)
  -- Therefore probVariance γ₄ (Gε (εSeq n)) → 4 * probVariance su2Haar (f ∘ su2ToS3)
  have hvar_lim : Tendsto (fun n => probVariance γ₄ (Gε (εSeq n))) atTop
      (𝓝 (4 * probVariance su2Haar (fun U => f (su2ToS3 U).1))) := by
    have heq : ∀ n : ℕ, probVariance γ₄ (Gε (εSeq n)) =
        (∫ x, (Gε (εSeq n) x) ^ 2 ∂γ₄) - (∫ x, Gε (εSeq n) x ∂γ₄) ^ 2 := fun n => by
      have hr_c : Continuous (rε (εSeq n)) :=
        Real.continuous_sqrt.comp (continuous_sqNorm4.add continuous_const)
      have hu_c : Continuous (uε (εSeq n)) := continuous_pi fun i =>
        (continuous_apply i).div hr_c fun x =>
          (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sqNorm4_nonneg x) (sq_pos_of_pos (hε_pos n)))).ne'
      have hG_i : Integrable (Gε (εSeq n)) γ₄ := by
        refine ((integrable_sqrt_sqNorm4_γ₄.add (integrable_const 1)).const_mul M₀).mono'
          (hr_c.mul (hg_cont.comp hu_c)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs]; unfold Gε; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hg_b : |g (uε (εSeq n) x)| ≤ M₀ := by
          simpa [Real.norm_eq_abs] using hM₀ _ (huε_mem_B (hε_pos n) x)
        have hr_b : rε (εSeq n) x ≤ Real.sqrt (sqNorm4 x) + 1 := by
          unfold rε; rw [Real.sqrt_le_left (by positivity)]
          have hsq : Real.sqrt (sqNorm4 x) ^ 2 = sqNorm4 x := Real.sq_sqrt (sqNorm4_nonneg x)
          have hε2 : (εSeq n) ^ 2 ≤ 1 := by nlinarith [hε_pos n, hε_le_one n]
          nlinarith [Real.sqrt_nonneg (sqNorm4 x)]
        have hr_nn : 0 ≤ rε (εSeq n) x := Real.sqrt_nonneg _
        dsimp only [Pi.add_apply]
        nlinarith
      have hG2_i : Integrable (fun x => (Gε (εSeq n) x) ^ 2) γ₄ := by
        refine ((integrable_sqNorm4_γ₄.add (integrable_const 1)).const_mul (M₀ ^ 2)).mono'
          ((hr_c.mul (hg_cont.comp hu_c)).pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]; unfold Gε
        rw [mul_pow, Real.sq_sqrt (add_nonneg (sqNorm4_nonneg x) (sq_nonneg _))]
        have hg_b : |g (uε (εSeq n) x)| ≤ M₀ := by
          simpa [Real.norm_eq_abs] using hM₀ _ (huε_mem_B (hε_pos n) x)
        have hg2 : g (uε (εSeq n) x) ^ 2 ≤ M₀ ^ 2 := by
          nlinarith [abs_nonneg (g (uε (εSeq n) x)), sq_abs (g (uε (εSeq n) x))]
        have hε2 : (εSeq n) ^ 2 ≤ 1 := by nlinarith [hε_pos n, hε_le_one n]
        have hr2_nn : 0 ≤ sqNorm4 x + (εSeq n) ^ 2 := add_nonneg (sqNorm4_nonneg x) (sq_nonneg _)
        dsimp only [Pi.add_apply]
        nlinarith [sqNorm4_nonneg x, sq_nonneg M₀]
      exact probVariance_eq_integral_sq_sub_sq_integral γ₄ hG_i hG2_i
    simp_rw [heq]
    simpa using hsq_lim.sub (hmean_lim.pow 2)
  -- Limit 3: ∑ α, ∫ (Φ α (uε (εSeq n) x))² ∂γ₄ → Var_{su2Haar}(f) + ∫ su2GradSq f ∂su2Haar
  have hgrad_lim : Tendsto (fun n => ∑ α : Fin 4, ∫ x, (Φ α (uε (εSeq n) x)) ^ 2 ∂γ₄) atTop
      (𝓝 (probVariance su2Haar (fun U => f (su2ToS3 U).1) +
        ∫ U, su2GradSq f (su2ToS3 U).1 ∂su2Haar)) := by
    have hα_lim : ∀ α : Fin 4,
        Tendsto (fun n => ∫ x, (Φ α (uε (εSeq n) x)) ^ 2 ∂γ₄) atTop
          (𝓝 (∫ U, (Φ α (su2ToS3 U).1) ^ 2 ∂su2Haar)) := by
      intro α
      have hmap_eq : ∫ x, (Φ α (projToS3 x).1) ^ 2 ∂γ₄ = ∫ U, (Φ α (su2ToS3 U).1) ^ 2 ∂su2Haar := by
        have hcomp : (fun x => (Φ α (projToS3 x).1) ^ 2) =
            fun x => (fun U : SU2Mat => (Φ α (su2ToS3 U).1) ^ 2) (projToSU2 x) := by
          funext x
          have hps : su2ToS3 (projToSU2 x) = projToS3 x :=
            su2ToS3Homeomorph.apply_symm_apply (projToS3 x)
          dsimp only
          rw [hps]
        have hcont_h : Continuous (fun U : SU2Mat => (Φ α (su2ToS3 U).1) ^ 2) :=
          ((hΦ_c1 α).continuous.comp (continuous_subtype_val.comp su2ToS3Homeomorph.continuous)).pow 2
        have hmap := integral_map (μ := γ₄) (f := fun U : SU2Mat => (Φ α (su2ToS3 U).1) ^ 2)
          measurable_projToSU2.aemeasurable hcont_h.aestronglyMeasurable
        rw [γ₄_map_projToSU2] at hmap
        rw [hcomp]
        exact hmap.symm
      rw [← hmap_eq]
      refine tendsto_integral_of_dominated_convergence (fun _ => K₀ ^ 2)
        (fun n => by
          have hr_c : Continuous (rε (εSeq n)) :=
            Real.continuous_sqrt.comp (continuous_sqNorm4.add continuous_const)
          have hu_c : Continuous (uε (εSeq n)) := continuous_pi fun i =>
            (continuous_apply i).div hr_c fun x =>
              (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sqNorm4_nonneg x) (sq_pos_of_pos (hε_pos n)))).ne'
          exact (((hΦ_c1 α).continuous.comp hu_c).pow 2).aestronglyMeasurable)
        (integrable_const (K₀ ^ 2))
        (fun n => ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hb := hK₀ α (uε (εSeq n) x) (huε_mem_B (hε_pos n) x)
          nlinarith [abs_nonneg (Φ α (uε (εSeq n) x)), sq_abs (Φ α (uε (εSeq n) x))])
        (by
          filter_upwards [compl_mem_ae_iff.mpr γ₄_singleton_zero] with x hx
          exact (((hΦ_c1 α).continuous.tendsto _).comp (hu_tendsto hx)).pow 2)
    have hsum_lim := tendsto_finsetSum Finset.univ fun α _ => hα_lim α
    -- Pointwise identity on S³: ∑ α, (Φ α u)² = (g u)² + su2GradSq f u
    have hΦ_sum_eq : ∀ U : SU2Mat,
        ∑ α : Fin 4, (Φ α (su2ToS3 U).1) ^ 2 =
          (g (su2ToS3 U).1) ^ 2 + su2GradSq f (su2ToS3 U).1 := by
      intro U
      set u : Fin 4 → ℝ := (su2ToS3 U).1
      have hu1 : sqNorm4 u = 1 := (su2ToS3 U).2
      rw [su2GradSq_eq_euclid_sub_radial hu1 (hf_diff u)]
      have hrad : ∑ α : Fin 4, (u α) ^ 2 = 1 := by
        rw [Fin.sum_univ_four]; exact hu1
      set c : ℝ := g u - ∑ β : Fin 4, u β * partialDeriv β g u
      have hexp : ∀ α : Fin 4, (Φ α u) ^ 2 =
          c ^ 2 * (u α) ^ 2 + (2 * c) * (u α * partialDeriv α g u) + (partialDeriv α g u) ^ 2 := by
        intro α; dsimp [Φ, c]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hrad, mul_one]
      have hdg : ∀ α : Fin 4, partialDeriv α g u = partialDeriv α f u := fun α => hdg_eq_df α u
      simp_rw [hdg]
      dsimp [c]
      simp_rw [hdg]
      ring
    have hΦ_int : ∀ α : Fin 4, Integrable (fun U => (Φ α (su2ToS3 U).1) ^ 2) su2Haar := fun α =>
      (((hΦ_c1 α).continuous.comp (continuous_subtype_val.comp su2ToS3Homeomorph.continuous)).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hg2_int : Integrable (fun U => (g (su2ToS3 U).1) ^ 2) su2Haar :=
      ((hg_cont.comp (continuous_subtype_val.comp su2ToS3Homeomorph.continuous)).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hgrad_int : Integrable (fun U => su2GradSq f (su2ToS3 U).1) su2Haar := by
      have hcont : Continuous (fun U => su2GradSq f (su2ToS3 U).1) := by
        have heq : (fun U => su2GradSq f (su2ToS3 U).1) =
            fun U => (∑ α : Fin 4, (partialDeriv α f (su2ToS3 U).1) ^ 2) -
              (∑ α : Fin 4, (su2ToS3 U).1 α * partialDeriv α f (su2ToS3 U).1) ^ 2 := by
          funext U; exact su2GradSq_eq_euclid_sub_radial (su2ToS3 U).2 (hf_diff _)
        rw [heq]
        have hu_c : Continuous (fun U => (su2ToS3 U).1) :=
          continuous_subtype_val.comp su2ToS3Homeomorph.continuous
        have hdf_c : ∀ α, Continuous (fun U => partialDeriv α f (su2ToS3 U).1) := fun α => by
          have : (fun U => partialDeriv α f (su2ToS3 U).1) =
              fun U => partialDeriv α g (su2ToS3 U).1 := by funext U; exact (hdg_eq_df α _).symm
          rw [this]; exact (hdg_cont α).comp hu_c
        exact (continuous_finsetSum _ fun α _ => (hdf_c α).pow 2).sub
          ((continuous_finsetSum _ fun α _ => ((continuous_apply α).comp hu_c).mul (hdf_c α)).pow 2)
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsum_eq : (∑ α : Fin 4, ∫ U, (Φ α (su2ToS3 U).1) ^ 2 ∂su2Haar) =
        probVariance su2Haar (fun U => f (su2ToS3 U).1) +
          ∫ U, su2GradSq f (su2ToS3 U).1 ∂su2Haar := by
      rw [← integral_finsetSum Finset.univ (fun α _ => hΦ_int α)]
      simp_rw [hΦ_sum_eq]
      rw [integral_add hg2_int hgrad_int]
      rfl
    rwa [hsum_eq] at hsum_lim
  -- Pass to the limit: 4 * Var ≤ Var + E[su2GradSq] ⟹ Var ≤ (1/3) * E[su2GradSq]
  have hineq : 4 * probVariance su2Haar (fun U => f (su2ToS3 U).1) ≤
      probVariance su2Haar (fun U => f (su2ToS3 U).1) +
        ∫ U, su2GradSq f (su2ToS3 U).1 ∂su2Haar :=
    le_of_tendsto_of_tendsto hvar_lim hgrad_lim
      (Eventually.of_forall fun n => hPI_eps (hε_pos n))
  linarith

-- ============================================================================
-- Section 5: Exact Sharpness on ALL 4 Coordinates (Including Non-Radial q₁, q₂, q₃)
-- ============================================================================

/-- Unit quaternion basis element `e_k ∈ SU2Mat` (`k : Fin 4`). -/
private def su2Basis (k : Fin 4) : SU2Mat :=
  s3ToSU2 ⟨Pi.single k 1, by
    unfold sqNorm4; fin_cases k <;> simp⟩

/-- Every coordinate `k : Fin 4` on `S³ ≅ SU(2)` has mean `0` under `su2Haar`. -/
lemma integral_su2ToS3_coord (k : Fin 4) :
    ∫ U, (su2ToS3 U).1 k ∂su2Haar = 0 := by
  have hneg1_norm : sqNorm4 ![-1, 0, 0, 0] = 1 := by
    unfold sqNorm4
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  let g : SU2Mat := s3ToSU2 ⟨![-1, 0, 0, 0], hneg1_norm⟩
  have hneg : ∀ U : SU2Mat, (su2ToS3 (g * U)).1 k = -(su2ToS3 U).1 k := by
    intro U
    rw [su2ToS3_mul_left]
    have hg : (su2ToS3 g).1 = ![-1, 0, 0, 0] := by
      have := su2ToS3Homeomorph.right_inv ⟨![-1, 0, 0, 0], hneg1_norm⟩
      exact congrArg Subtype.val this
    unfold quatLeftMat
    rw [hg]
    fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hinv := integral_mul_left_eq_self (μ := su2Haar) (fun U => (su2ToS3 U).1 k) g
  simp_rw [hneg] at hinv
  rw [integral_neg] at hinv
  linarith

/-- Every coordinate `k : Fin 4` on `S³ ≅ SU(2)` has second moment `1 / 4` under `su2Haar`. -/
lemma integral_su2ToS3_coord_sq (k : Fin 4) :
    ∫ U, ((su2ToS3 U).1 k) ^ 2 ∂su2Haar = 1 / 4 := by
  have heq0 : ∀ j : Fin 4,
      ∫ U, ((su2ToS3 U).1 j) ^ 2 ∂su2Haar = ∫ U, ((su2ToS3 U).1 0) ^ 2 ∂su2Haar := by
    intro j
    have hperm : ∀ U : SU2Mat, ((su2ToS3 (su2Basis j * U)).1 0) ^ 2 = ((su2ToS3 U).1 j) ^ 2 := by
      intro U
      rw [su2ToS3_mul_left]
      have hg : (su2ToS3 (su2Basis j)).1 = Pi.single j 1 := by
        have := su2ToS3Homeomorph.right_inv ⟨Pi.single j 1, by
          unfold sqNorm4; fin_cases j <;> simp⟩
        exact congrArg Subtype.val this
      unfold quatLeftMat
      rw [hg]
      fin_cases j <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hinv := integral_mul_left_eq_self (μ := su2Haar)
      (fun U => ((su2ToS3 U).1 0) ^ 2) (su2Basis j)
    simp_rw [hperm] at hinv
    exact hinv
  have hsum : ∑ j : Fin 4, ∫ U, ((su2ToS3 U).1 j) ^ 2 ∂su2Haar = 1 := by
    have hint : ∀ j : Fin 4, Integrable (fun U => ((su2ToS3 U).1 j) ^ 2) su2Haar := fun j =>
      (((continuous_apply j).comp (continuous_subtype_val.comp su2ToS3Homeomorph.continuous)).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_finsetSum Finset.univ (fun j _ => hint j)]
    have h1 : ∀ U : SU2Mat, ∑ j : Fin 4, ((su2ToS3 U).1 j) ^ 2 = 1 := fun U => by
      rw [Fin.sum_univ_four]; exact (su2ToS3 U).2
    simp_rw [h1]
    rw [integral_const, probReal_univ, one_smul]
  rw [Fin.sum_univ_four, heq0 1, heq0 2, heq0 3] at hsum
  rw [heq0 k]
  linarith

/-- **Exact Sharpness on ALL 4 Coordinates (Including Non-Radial `q₁, q₂, q₃`):**
    For every `k : Fin 4`, the coordinate function `u ↦ u k` saturates
    `su2_full_nonradial_poincare_sharp` with exact equality:
    `Var_{su2Haar}(q_k) = 1 / 4`, `E_{su2Haar}[su2GradSq q_k] = 3 / 4`,
    and `Var_{su2Haar}(q_k) = (1 / 3) * E_{su2Haar}[su2GradSq q_k]`. -/
theorem su2_full_poincare_sharp_all_coords (k : Fin 4) :
    probVariance su2Haar (fun U => (su2ToS3 U).1 k) = 1 / 4 ∧
    ∫ U, su2GradSq (fun u : Fin 4 → ℝ => u k) (su2ToS3 U).1 ∂su2Haar = 3 / 4 ∧
    probVariance su2Haar (fun U => (su2ToS3 U).1 k) =
      (1 / 3 : ℝ) * ∫ U, su2GradSq (fun u : Fin 4 → ℝ => u k) (su2ToS3 U).1 ∂su2Haar := by
  have hvar : probVariance su2Haar (fun U => (su2ToS3 U).1 k) = 1 / 4 := by
    unfold probVariance
    rw [integral_su2ToS3_coord k]
    simp_rw [sub_zero]
    exact integral_su2ToS3_coord_sq k
  have hgrad_pt : ∀ U : SU2Mat,
      su2GradSq (fun u : Fin 4 → ℝ => u k) (su2ToS3 U).1 = 1 - ((su2ToS3 U).1 k) ^ 2 := by
    intro U
    have hdiff : DifferentiableAt ℝ (fun u : Fin 4 → ℝ => u k) (su2ToS3 U).1 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).differentiableAt
    rw [su2GradSq_eq_euclid_sub_radial (su2ToS3 U).2 hdiff]
    have hpd : ∀ α : Fin 4,
        partialDeriv α (fun u : Fin 4 → ℝ => u k) (su2ToS3 U).1 =
          if α = k then (1 : ℝ) else 0 := fun α => by
      unfold partialDeriv
      have hfd : fderiv ℝ (fun u : Fin 4 → ℝ => u k) (su2ToS3 U).1 =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).fderiv
      rw [hfd]
      simp [Pi.single_apply, eq_comm]
    simp_rw [hpd]
    have h1 : ∑ α : Fin 4, (if α = k then (1 : ℝ) else 0) ^ 2 = 1 := by
      simp [Finset.sum_ite_eq']
    have h2 : ∑ α : Fin 4, (su2ToS3 U).1 α * (if α = k then (1 : ℝ) else 0) = (su2ToS3 U).1 k := by
      simp [mul_ite, Finset.sum_ite_eq']
    rw [h1, h2]
  have hgrad : ∫ U, su2GradSq (fun u : Fin 4 → ℝ => u k) (su2ToS3 U).1 ∂su2Haar = 3 / 4 := by
    simp_rw [hgrad_pt]
    have hsq_int : Integrable (fun U => ((su2ToS3 U).1 k) ^ 2) su2Haar :=
      (((continuous_apply k).comp (continuous_subtype_val.comp su2ToS3Homeomorph.continuous)).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const (1 : ℝ)) hsq_int, integral_su2ToS3_coord_sq k,
      integral_const, probReal_univ, one_smul]
    norm_num
  exact ⟨hvar, hgrad, by rw [hvar, hgrad]; norm_num⟩

#print axioms gaussian1D_stein_ibp
#print axioms gaussian1D_poincare
#print axioms gaussian4D_poincare
#print axioms su2GradSq_eq_euclid_sub_radial
#print axioms gamma4_radial_angular_factorization
#print axioms su2_full_nonradial_poincare_sharp
#print axioms su2_full_poincare_sharp_all_coords

end MathIR.YM.GaussianAndS3FullPoincare
