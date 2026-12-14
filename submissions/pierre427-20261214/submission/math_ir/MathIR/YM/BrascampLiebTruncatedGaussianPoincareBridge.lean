/-
  MathIR/YM/BrascampLiebTruncatedGaussianPoincareBridge.lean
  ----------------------------------------------------------
  Exact 1D Brascamp–Lieb / Bakry–Émery Log-Concave Poincaré Inequality on
  Arbitrary Finite Intervals `[a, b]`, Coupling-Uniform 1D and `N`-Dimensional
  Product Truncated Gaussian Poincaré Inequalities, Orthogonal-Basis General
  SPD Truncated Gaussian Poincaré Inequality, and Holley–Stroock Nonlinear
  Perturbation (`Lean 4.32.0`, targeted Mathlib, zero `sorry`, zero custom axioms).

  Mathematical scope (`exploratory_research` — weak-coupling multi-link 4D `SU(2)`
  Wilson block Gaussian Poincaré engine):
    1. **Exact 1D Brascamp–Lieb / Bakry–Émery Poincaré on ANY Finite Interval `[a, b]`:**
       - `tiltedIccZ`, `tiltedIccMeasure`: normalized log-concave probability measure
         `dμ_V(t) = Z⁻¹ exp(-V(t)) 1_{[a,b]}(t) dt` on `[a, b]` (`a < b`).
       - `brascampLieb_poincare_Icc`: for any `C²` potential `V` on `[a, b]` with
         uniformly convex second derivative `α ≤ V''(t)` (`α > 0`) and any `C¹`
         observable `g` on `[a, b]`:
           `Var_{μ_V}(g) ≤ (1 / α) * E_{μ_V}[(g')^2]`,
         proved purely via elementary 1D FTC / integration by parts on the explicit
         zero-boundary antiderivative `v(t) = -e^{V(t)} ∫_a^t (g(s) - E[g]) e^{-V(s)} ds`
         and the quadratic positivity `0 ≤ ∫_a^b (g'(t) - α v(t))^2 e^{-V(t)} dt`.
    2. **Exact 1D Truncated Gaussian Poincaré (`truncatedGaussian_1d_poincare`):**
       - `truncatedGaussian1DMeasure α r`: specialization of `tiltedIccMeasure` to
         `V(t) = (α / 2) * t^2` on `[-r, r]` (`α > 0`, `r > 0`).
       - `truncatedGaussian_1d_poincare`: exact `r`-independent bound
           `Var_{γ_{α,r}}(g) ≤ (1 / α) * E_{γ_{α,r}}[(g')^2]`.
    3. **Exact `N`-Dimensional Product Truncated Gaussian Poincaré (`truncatedGaussian_nd_poincare`):**
       - `truncatedGaussianProdMeasure N lam r`: product probability measure
         `Measure.pi (fun i => truncatedGaussian1DMeasure (lam i) (r i))` on `Fin N → ℝ`.
       - `euclidGradSq f x := ∑ i : Fin N, (fderiv ℝ f x (Pi.single i 1))^2`.
       - `truncatedGaussian_nd_poincare`: proved by induction on `N` using
         `MeasureTheory.measurePreserving_piFinSuccAbove` and
         `S3PoincareTensorization.product_poincare_tensorization_same`, giving
           `Var_{γ_{lam,r}}(f) ≤ (1 / lam_min) * E_{γ_{lam,r}}[euclidGradSq f]`
         for any `ContDiff ℝ 1 f` whenever `0 < lam_min ≤ lam i` and `0 < r i`.
    4. **Orthogonal-Basis General SPD Truncated Gaussian & Nonlinear Perturbation:**
       - `truncatedGaussianSPDMeasure N O lam r`: pushforward of
         `truncatedGaussianProdMeasure N lam r` by `y ↦ O.mulVec y`, supported on
         the rotated eigenbasis box `eigenBox O r`.
       - `euclidGradSq_comp_orthogonal`: exact orthogonal invariance of `euclidGradSq`
         under any `O : Matrix (Fin N) (Fin N) ℝ` with `O * Oᵀ = 1`.
       - `truncatedGaussian_spd_poincare` (and `truncatedGaussian_spd_poincare_of_mem_orthogonalGroup`):
           `Var_{γ_E}(f) ≤ (1 / lam_min) * E_{γ_E}[euclidGradSq f]`.
       - `perturbedMeasure`, `perturbed_spd_gaussian_poincare`: Holley–Stroock
         nonlinear perturbation on `E = eigenBox O r` for any measurable `W` with
         `w_min ≤ W x ≤ w_max` on `E` (oscillation `M = w_max - w_min`), reusing
         `CoarseBlockHolleyStroock.holley_stroock_poincare`:
           `Var_μ(f) ≤ (Real.exp (w_max - w_min) / lam_min) * E_μ[euclidGradSq f]`.

  `what_it_does_not_establish`:
    - Does not prove the Log-Sobolev inequality (LSI) for truncated Gaussians or
      the non-convex perturbation of full Lie-group `SU(2)^n` Haar-weighted Wilson
      measures; it provides the exact Euclidean / eigenbasis truncated-Gaussian
      Poincaré and Holley–Stroock perturbation engine.
    - Does not construct the 4D Wilson lattice Hessian lower bound `lam_min` or
      bound the cubic/quartic Baker–Campbell–Hausdorff remainder oscillation `M`
      on a specific lattice gauge block.
    - Does not establish the continuum limit, OS reflection positivity, or the
      4D Yang–Mills mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CoarseBlockHolleyStroockBridge
import MathIR.YM.S3PoincareTensorizationBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal Matrix
open MeasureTheory Set Filter Topology
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.S3PoincareTensorization

namespace MathIR.YM.BrascampLiebTruncatedGaussianPoincare

-- ============================================================================
-- Part 1: Exact 1D Brascamp–Lieb / Bakry–Émery Poincaré on ANY Finite [a, b]
-- ============================================================================

section BrascampLieb1D

/-- Partition function `Z_V(a, b) = ∫ t in a..b, exp (-V t)` on `[a, b]`. -/
noncomputable def tiltedIccZ (a b : ℝ) (V : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, Real.exp (-V t)

/-- Normalized tilted probability measure on `[a, b]` with density
    `Z_V(a, b)⁻¹ * exp (-V t)` with respect to Lebesgue measure on `[a, b]`. -/
noncomputable def tiltedIccMeasure (a b : ℝ) (V : ℝ → ℝ) : Measure ℝ :=
  (ENNReal.ofReal (tiltedIccZ a b V))⁻¹ •
    (volume.restrict (Set.Icc a b)).withDensity
      (fun t => ENNReal.ofReal (Real.exp (-V t)))

/-- Strict positivity of `tiltedIccZ a b V` for any `a < b` and continuous `V` on `[a, b]`. -/
theorem tiltedIccZ_pos {a b : ℝ} (hab : a < b) {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Icc a b)) :
    0 < tiltedIccZ a b V := by
  have hp_cont : ContinuousOn (fun t => Real.exp (-V t)) (Set.Icc a b) :=
    Real.continuous_exp.comp_continuousOn hV_cont.neg
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab.le⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hp_cont
  have hmin_pos : 0 < Real.exp (-V t₀) := Real.exp_pos _
  have hint_p : IntervalIntegrable (fun t => Real.exp (-V t)) volume a b := by
    rw [← Set.uIcc_of_le hab.le] at hp_cont
    exact hp_cont.intervalIntegrable
  have hle : ∫ _ in a..b, Real.exp (-V t₀) ≤ ∫ t in a..b, Real.exp (-V t) :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hint_p
      fun t ht => hmin ht
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hprod_pos : 0 < (b - a) * Real.exp (-V t₀) :=
    mul_pos (sub_pos.mpr hab) hmin_pos
  exact lt_of_lt_of_le hprod_pos hle

/-- `tiltedIccMeasure a b V` is a genuine probability measure on `ℝ` whenever
    `a < b` and `V` is continuous on `[a, b]`. -/
lemma isProbabilityMeasure_tiltedIccMeasure {a b : ℝ} (hab : a < b) {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Icc a b)) :
    IsProbabilityMeasure (tiltedIccMeasure a b V) := by
  constructor
  have hZ_pos : 0 < tiltedIccZ a b V := tiltedIccZ_pos hab hV_cont
  have hp_cont : ContinuousOn (fun t => Real.exp (-V t)) (Set.Icc a b) :=
    Real.continuous_exp.comp_continuousOn hV_cont.neg
  have hp_int : IntegrableOn (fun t => Real.exp (-V t)) (Set.Icc a b) volume :=
    hp_cont.integrableOn_Icc
  have hp_aem : AEMeasurable (fun t => ENNReal.ofReal (Real.exp (-V t)))
      (volume.restrict (Set.Icc a b)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hp_cont).aemeasurable measurableSet_Icc
  unfold tiltedIccMeasure
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc a b)] (fun t => Real.exp (-V t)) :=
    Eventually.of_forall fun t => (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hp_int hnonneg,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le]
  change (ENNReal.ofReal (tiltedIccZ a b V))⁻¹ * ENNReal.ofReal (tiltedIccZ a b V) = 1
  have hne0 : ENNReal.ofReal (tiltedIccZ a b V) ≠ 0 := by
    simp [hZ_pos]
  exact ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top

/-- `tiltedIccMeasure a b V` is supported on `[a, b]`. -/
lemma tiltedIccMeasure_ae_mem_Icc (a b : ℝ) (V : ℝ → ℝ) :
    ∀ᵐ t ∂(tiltedIccMeasure a b V), t ∈ Set.Icc a b := by
  unfold tiltedIccMeasure
  rw [ae_iff, Measure.smul_apply, smul_eq_mul]
  have h0 : ((volume.restrict (Set.Icc a b)).withDensity
      (fun t => ENNReal.ofReal (Real.exp (-V t)))) {t | t ∉ Set.Icc a b} = 0 := by
    refine withDensity_absolutelyContinuous _ _ ?_
    exact ae_iff.mp (ae_restrict_mem measurableSet_Icc)
  rw [h0, mul_zero]

/-- Exact integration formula for `tiltedIccMeasure a b V`:
    `∫ t, g t ∂(tiltedIccMeasure a b V) = (tiltedIccZ a b V)⁻¹ * ∫ t in a..b, g t * exp (-V t)`. -/
theorem integral_tiltedIccMeasure {a b : ℝ} (hab : a < b) {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Icc a b)) (g : ℝ → ℝ) :
    ∫ t, g t ∂(tiltedIccMeasure a b V) =
      (tiltedIccZ a b V)⁻¹ * ∫ t in a..b, g t * Real.exp (-V t) := by
  have hZ_pos : 0 < tiltedIccZ a b V := tiltedIccZ_pos hab hV_cont
  have hp_cont : ContinuousOn (fun t => Real.exp (-V t)) (Set.Icc a b) :=
    Real.continuous_exp.comp_continuousOn hV_cont.neg
  have hp_aem : AEMeasurable (fun t => ENNReal.ofReal (Real.exp (-V t)))
      (volume.restrict (Set.Icc a b)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hp_cont).aemeasurable measurableSet_Icc
  unfold tiltedIccMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ_pos.le, smul_eq_mul]
  congr 1
  rw [integral_withDensity_eq_integral_toReal_smul₀ hp_aem
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hsimp : (fun t => (ENNReal.ofReal (Real.exp (-V t))).toReal • g t) =
      fun t => g t * Real.exp (-V t) := by
    funext t
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  rw [hsimp, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le]

/-- Any function continuous on `[a, b]` is integrable with respect to `tiltedIccMeasure a b V`. -/
lemma integrable_tiltedIccMeasure_of_continuousOn {a b : ℝ} (hab : a < b) {V g : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Icc a b)) (hg_cont : ContinuousOn g (Set.Icc a b)) :
    Integrable g (tiltedIccMeasure a b V) := by
  have hZ_pos : 0 < tiltedIccZ a b V := tiltedIccZ_pos hab hV_cont
  have hne_top : (ENNReal.ofReal (tiltedIccZ a b V))⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]
    simp [hZ_pos]
  have hp_cont : ContinuousOn (fun t => Real.exp (-V t)) (Set.Icc a b) :=
    Real.continuous_exp.comp_continuousOn hV_cont.neg
  have hp_aem : AEMeasurable (fun t => ENNReal.ofReal (Real.exp (-V t)))
      (volume.restrict (Set.Icc a b)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hp_cont).aemeasurable measurableSet_Icc
  unfold tiltedIccMeasure
  refine Integrable.smul_measure ?_ hne_top
  rw [integrable_withDensity_iff_integrable_smul₀' hp_aem
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hsimp : (fun t => (ENNReal.ofReal (Real.exp (-V t))).toReal • g t) =
      fun t => Real.exp (-V t) * g t := by
    funext t
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  rw [hsimp]
  exact (hp_cont.mul hg_cont).integrableOn_Icc

/-- **Exact 1D Brascamp–Lieb / Bakry–Émery Poincaré Inequality on ANY Finite Interval `[a, b]`:**
    If `a < b`, `V` is `C²` on `[a, b]` with `α ≤ V'' t` (`α > 0`), and `g` is `C¹` on `[a, b]`,
    then the tilted probability measure `tiltedIccMeasure a b V` satisfies
    `Var_{μ_V}(g) ≤ (1 / α) * E_{μ_V}[(g')^2]`, with constant `1 / α` completely independent
    of the interval endpoints `a, b`. -/
theorem brascampLieb_poincare_Icc {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    {V V' V'' g g' : ℝ → ℝ}
    (hV' : ∀ t ∈ Set.Icc a b, HasDerivAt V (V' t) t)
    (hV'' : ∀ t ∈ Set.Icc a b, HasDerivAt V' (V'' t) t)
    (hV''_cont : ContinuousOn V'' (Set.Icc a b))
    (hV''_ge : ∀ t ∈ Set.Icc a b, α ≤ V'' t)
    (hg' : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc a b)) :
    letI : IsProbabilityMeasure (tiltedIccMeasure a b V) :=
      isProbabilityMeasure_tiltedIccMeasure hab
        (fun t ht => (hV' t ht).continuousAt.continuousWithinAt)
    probVariance (tiltedIccMeasure a b V) g ≤
      (1 / α) * ∫ t, (g' t) ^ 2 ∂(tiltedIccMeasure a b V) := by
  have hV_cont : ContinuousOn V (Set.Icc a b) :=
    fun t ht => (hV' t ht).continuousAt.continuousWithinAt
  have hV'_cont : ContinuousOn V' (Set.Icc a b) :=
    fun t ht => (hV'' t ht).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun t ht => (hg' t ht).continuousAt.continuousWithinAt
  letI : IsProbabilityMeasure (tiltedIccMeasure a b V) :=
    isProbabilityMeasure_tiltedIccMeasure hab hV_cont
  have hZ_pos : 0 < tiltedIccZ a b V := tiltedIccZ_pos hab hV_cont
  have hZ_ne : tiltedIccZ a b V ≠ 0 := ne_of_gt hZ_pos
  -- Step 1: Center `g` at its expectation `m = E_{μ_V}[g]`
  let p : ℝ → ℝ := fun t => Real.exp (-V t)
  let m : ℝ := ∫ t, g t ∂(tiltedIccMeasure a b V)
  let h : ℝ → ℝ := fun t => g t - m
  have hp_pos : ∀ t, 0 < p t := fun t => Real.exp_pos _
  have hp_ne : ∀ t, p t ≠ 0 := fun t => ne_of_gt (hp_pos t)
  have hp_cont : ContinuousOn p (Set.Icc a b) :=
    Real.continuous_exp.comp_continuousOn hV_cont.neg
  have hh_cont : ContinuousOn h (Set.Icc a b) := hg_cont.sub continuousOn_const
  have hhp_cont : ContinuousOn (fun t => h t * p t) (Set.Icc a b) := hh_cont.mul hp_cont
  have hint_gp : IntervalIntegrable (fun t => g t * p t) volume a b := by
    have hc : ContinuousOn (fun t => g t * p t) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]; exact hg_cont.mul hp_cont
    exact hc.intervalIntegrable
  have hint_p : IntervalIntegrable p volume a b := by
    have hc : ContinuousOn p (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]; exact hp_cont
    exact hc.intervalIntegrable
  have hzero_mean : ∫ t in a..b, h t * p t = 0 := by
    have hexp : (fun t => h t * p t) = fun t => g t * p t - m * p t := by
      funext t; simp [h]; ring
    rw [hexp, intervalIntegral.integral_sub hint_gp (hint_p.const_mul m),
      intervalIntegral.integral_const_mul]
    have hm_eq : m = (tiltedIccZ a b V)⁻¹ * ∫ t in a..b, g t * p t :=
      integral_tiltedIccMeasure hab hV_cont g
    rw [hm_eq]
    change (∫ t in a..b, g t * p t) - (tiltedIccZ a b V)⁻¹ * (∫ t in a..b, g t * p t) *
      tiltedIccZ a b V = 0
    field_simp [hZ_ne]
    ring
  -- Step 2: Define the zero-boundary antiderivative `F t = ∫ s in a..t, h s * p s`
  --         and `v t = -(p t)⁻¹ * F t`, `v' t = V' t * v t - h t`.
  let F : ℝ → ℝ := fun t => ∫ s in a..t, h s * p s
  let v : ℝ → ℝ := fun t => -(p t)⁻¹ * F t
  let v' : ℝ → ℝ := fun t => V' t * v t - h t
  have hFa : F a = 0 := intervalIntegral.integral_same
  have hFb : F b = 0 := hzero_mean
  have hva : v a = 0 := by simp [v, hFa]
  have hvb : v b = 0 := by simp [v, hFb]
  have hpv : ∀ t, p t * v t = -F t := fun t => by
    simp only [v]
    field_simp [hp_ne t]
  have hpv' : ∀ t, p t * v' t = V' t * (-F t) - h t * p t := fun t => by
    have h1 := hpv t
    simp only [v']
    calc
      p t * (V' t * v t - h t) = V' t * (p t * v t) - h t * p t := by ring
      _ = V' t * (-F t) - h t * p t := by rw [h1]
  -- Continuity of `F`, `v`, `v'` on `[a, b]`
  have hF_cont : ContinuousOn F (Set.Icc a b) := by
    have hint_hp : IntegrableOn (fun s => h s * p s) (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab.le]
      exact hhp_cont.integrableOn_Icc
    have hc := intervalIntegral.continuousOn_primitive_interval hint_hp
    rw [Set.uIcc_of_le hab.le] at hc
    exact hc
  have hv_cont : ContinuousOn v (Set.Icc a b) :=
    (hp_cont.inv₀ (fun t _ => hp_ne t)).neg.mul hF_cont
  have hv'_cont : ContinuousOn v' (Set.Icc a b) := (hV'_cont.mul hv_cont).sub hh_cont
  -- Derivatives on the open interval `(a, b)`
  have hF_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt F (h t * p t) t := by
    intro t ht
    have hint_at : IntervalIntegrable (fun s => h s * p s) volume a t := by
      have hsub : Set.uIcc a t ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le ht.1.le]
        exact fun s hs => ⟨hs.1, le_trans hs.2 ht.2.le⟩
      exact (hhp_cont.mono hsub).intervalIntegrable
    have hcont_at : ContinuousAt (fun s => h s * p s) t :=
      hhp_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hsm : StronglyMeasurableAtFilter (fun s => h s * p s) (nhds t) volume :=
      (hhp_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    exact intervalIntegral.integral_hasDerivAt_right hint_at hsm hcont_at
  have hp_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt p (-V' t * p t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => -V s) (-V' t) t := (hV' t ⟨ht.1.le, ht.2.le⟩).neg
    exact h1.exp.congr_deriv (by simp [p]; ring)
  have hh_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt h (g' t) t := by
    intro t ht
    simpa [h] using (hg' t ⟨ht.1.le, ht.2.le⟩).sub_const m
  have hv_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt v (v' t) t := by
    intro t ht
    have hp_inv_deriv : HasDerivAt (fun s => -(p s)⁻¹) (-(V' t * (p t)⁻¹)) t := by
      have h1 : HasDerivAt (fun s => (p s)⁻¹) (V' t * (p t)⁻¹) t :=
        ((hp_deriv t ht).inv (hp_ne t)).congr_deriv (by field_simp [hp_ne t])
      exact h1.neg
    have hmul : HasDerivAt (fun s => -(p s)⁻¹ * F s)
        (-(V' t * (p t)⁻¹) * F t + -(p t)⁻¹ * (h t * p t)) t :=
      hp_inv_deriv.mul (hF_deriv t ht)
    exact hmul.congr_deriv (by
      simp only [v, v']
      field_simp [hp_ne t]
      ring)
  have hpv'_deriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s => p s * v' s) ((V'' t * v t - g' t) * p t) t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le⟩
    have hterm1 : HasDerivAt (fun s => V' s * (-F s))
        (V'' t * (-F t) + V' t * (-(h t * p t))) t :=
      (hV'' t ht_icc).mul (hF_deriv t ht).neg
    have hterm2 : HasDerivAt (fun s => h s * p s)
        (g' t * p t + h t * (-V' t * p t)) t :=
      (hh_deriv t ht).mul (hp_deriv t ht)
    have hsub : HasDerivAt (fun s => V' s * (-F s) - h s * p s)
        ((V'' t * (-F t) + V' t * (-(h t * p t))) - (g' t * p t + h t * (-V' t * p t))) t :=
      hterm1.sub hterm2
    have heq : (fun s => p s * v' s) = fun s => V' s * (-F s) - h s * p s := funext hpv'
    rw [heq]
    exact hsub.congr_deriv (by
      have hF_eq : -F t = p t * v t := (hpv t).symm
      rw [hF_eq]
      ring)
  -- Step 3: Integration by parts for `(p * v') * v` on `[a, b]`
  have hIBP1 : ∫ t in a..b, ((V'' t * v t - g' t) * p t * v t + p t * (v' t) ^ 2) = 0 := by
    have hcont_uv : ContinuousOn (fun t => (p t * v' t) * v t) (Set.Icc a b) :=
      (hp_cont.mul hv'_cont).mul hv_cont
    have hderiv_uv : ∀ t ∈ Set.Ioo a b,
        HasDerivAt (fun s => (p s * v' s) * v s)
          ((V'' t * v t - g' t) * p t * v t + p t * (v' t) ^ 2) t := by
      intro t ht
      exact ((hpv'_deriv t ht).mul (hv_deriv t ht)).congr_deriv (by ring)
    have hint_uv : IntervalIntegrable
        (fun t => (V'' t * v t - g' t) * p t * v t + p t * (v' t) ^ 2) volume a b := by
      have hc : ContinuousOn
          (fun t => (V'' t * v t - g' t) * p t * v t + p t * (v' t) ^ 2) (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab.le]
        exact (((hV''_cont.mul hv_cont).sub hg'_cont).mul hp_cont |>.mul hv_cont).add
          (hp_cont.mul (hv'_cont.pow 2))
      exact hc.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      hcont_uv hderiv_uv hint_uv
    rw [hvb, hva] at hftc
    simpa using hftc
  -- Step 4: Integration by parts for `h * (-F) = h * (p * v)` on `[a, b]`
  have hIBP2 : ∫ t in a..b, (g' t * v t * p t - (h t) ^ 2 * p t) = 0 := by
    have hcont_hF : ContinuousOn (fun t => h t * (-F t)) (Set.Icc a b) :=
      hh_cont.mul hF_cont.neg
    have hderiv_hF : ∀ t ∈ Set.Ioo a b,
        HasDerivAt (fun s => h s * (-F s)) (g' t * v t * p t - (h t) ^ 2 * p t) t := by
      intro t ht
      exact ((hh_deriv t ht).mul (hF_deriv t ht).neg).congr_deriv (by
        have hF_eq : -F t = p t * v t := (hpv t).symm
        change g' t * (-F t) + h t * -(h t * p t) = g' t * v t * p t - (h t) ^ 2 * p t
        rw [hF_eq]
        ring)
    have hint_hF : IntervalIntegrable
        (fun t => g' t * v t * p t - (h t) ^ 2 * p t) volume a b := by
      have hc : ContinuousOn (fun t => g' t * v t * p t - (h t) ^ 2 * p t) (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab.le]
        exact ((hg'_cont.mul hv_cont).mul hp_cont).sub ((hh_cont.pow 2).mul hp_cont)
      exact hc.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      hcont_hF hderiv_hF hint_hF
    rw [hFb, hFa] at hftc
    simpa using hftc
  -- Helper integrability facts on `a..b`
  have hint_V''v2p : IntervalIntegrable (fun t => V'' t * (v t) ^ 2 * p t) volume a b := by
    have hc : ContinuousOn (fun t => V'' t * (v t) ^ 2 * p t) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      exact ((hV''_cont.mul (hv_cont.pow 2)).mul hp_cont)
    exact hc.intervalIntegrable
  have hint_g'vp : IntervalIntegrable (fun t => g' t * v t * p t) volume a b := by
    have hc : ContinuousOn (fun t => g' t * v t * p t) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      exact (hg'_cont.mul hv_cont).mul hp_cont
    exact hc.intervalIntegrable
  have hint_pv'2 : IntervalIntegrable (fun t => p t * (v' t) ^ 2) volume a b := by
    have hc : ContinuousOn (fun t => p t * (v' t) ^ 2) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      exact hp_cont.mul (hv'_cont.pow 2)
    exact hc.intervalIntegrable
  have hint_v2p : IntervalIntegrable (fun t => (v t) ^ 2 * p t) volume a b := by
    have hc : ContinuousOn (fun t => (v t) ^ 2 * p t) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      exact (hv_cont.pow 2).mul hp_cont
    exact hc.intervalIntegrable
  have hint_h2p : IntervalIntegrable (fun t => (h t) ^ 2 * p t) volume a b := by
    have hc : ContinuousOn (fun t => (h t) ^ 2 * p t) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      exact (hh_cont.pow 2).mul hp_cont
    exact hc.intervalIntegrable
  have hint_g'2p : IntervalIntegrable (fun t => (g' t) ^ 2 * p t) volume a b := by
    have hc : ContinuousOn (fun t => (g' t) ^ 2 * p t) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      exact (hg'_cont.pow 2).mul hp_cont
    exact hc.intervalIntegrable
  -- Extract `∫ h^2 * p = ∫ g' * v * p` from hIBP2
  have hvar_eq_cross : ∫ t in a..b, (h t) ^ 2 * p t = ∫ t in a..b, g' t * v t * p t := by
    rw [intervalIntegral.integral_sub hint_g'vp hint_h2p] at hIBP2
    linarith
  -- Extract `α * ∫ v^2 * p ≤ ∫ g' * v * p` from hIBP1
  have hcross_ge : α * ∫ t in a..b, (v t) ^ 2 * p t ≤ ∫ t in a..b, g' t * v t * p t := by
    have hsplit : (fun t => (V'' t * v t - g' t) * p t * v t + p t * (v' t) ^ 2) =
        fun t => (V'' t * (v t) ^ 2 * p t - g' t * v t * p t) + p t * (v' t) ^ 2 := by
      funext t; ring
    rw [hsplit, intervalIntegral.integral_add (hint_V''v2p.sub hint_g'vp) hint_pv'2,
      intervalIntegral.integral_sub hint_V''v2p hint_g'vp] at hIBP1
    have hpv'2_nonneg : 0 ≤ ∫ t in a..b, p t * (v' t) ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun t _ => mul_nonneg (hp_pos t).le (sq_nonneg _)
    have hV''_mono : ∫ t in a..b, α * ((v t) ^ 2 * p t) ≤
        ∫ t in a..b, V'' t * (v t) ^ 2 * p t :=
      intervalIntegral.integral_mono_on hab.le (hint_v2p.const_mul α) hint_V''v2p fun t ht => by
        have hnonneg : 0 ≤ (v t) ^ 2 * p t := mul_nonneg (sq_nonneg _) (hp_pos t).le
        have := mul_le_mul_of_nonneg_right (hV''_ge t ht) hnonneg
        simpa [mul_assoc] using this
    rw [intervalIntegral.integral_const_mul] at hV''_mono
    linarith
  -- Step 5: Elementary quadratic positivity `0 ≤ ∫ (g' - α * v)^2 * p`
  have hquad_nonneg : 0 ≤ ∫ t in a..b, (g' t - α * v t) ^ 2 * p t :=
    intervalIntegral.integral_nonneg hab.le fun t _ => mul_nonneg (sq_nonneg _) (hp_pos t).le
  have hquad_exp : (fun t => (g' t - α * v t) ^ 2 * p t) =
      fun t => ((g' t) ^ 2 * p t - (2 * α) * (g' t * v t * p t)) +
        (α ^ 2) * ((v t) ^ 2 * p t) := by
    funext t; ring
  rw [hquad_exp,
    intervalIntegral.integral_add (hint_g'2p.sub (hint_g'vp.const_mul (2 * α)))
      (hint_v2p.const_mul (α ^ 2)),
    intervalIntegral.integral_sub hint_g'2p (hint_g'vp.const_mul (2 * α)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hquad_nonneg
  have hα2 : α ^ 2 * ∫ t in a..b, (v t) ^ 2 * p t ≤ α * ∫ t in a..b, g' t * v t * p t := by
    have := mul_le_mul_of_nonneg_left hcross_ge hα.le
    simpa [sq, mul_assoc] using this
  have hmain_int : α * ∫ t in a..b, (h t) ^ 2 * p t ≤ ∫ t in a..b, (g' t) ^ 2 * p t := by
    rw [hvar_eq_cross]
    linarith
  -- Step 6: Divide by `α * Z > 0` and match `probVariance` / `integral_tiltedIccMeasure`
  have hvar_repr : probVariance (tiltedIccMeasure a b V) g =
      (tiltedIccZ a b V)⁻¹ * ∫ t in a..b, (h t) ^ 2 * p t := by
    unfold probVariance
    exact integral_tiltedIccMeasure hab hV_cont (fun t => (h t) ^ 2)
  have henergy_repr : ∫ t, (g' t) ^ 2 ∂(tiltedIccMeasure a b V) =
      (tiltedIccZ a b V)⁻¹ * ∫ t in a..b, (g' t) ^ 2 * p t :=
    integral_tiltedIccMeasure hab hV_cont (fun t => (g' t) ^ 2)
  rw [hvar_repr, henergy_repr]
  have hinv_pos : 0 ≤ (α * tiltedIccZ a b V)⁻¹ := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hmain_int hinv_pos
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have hlhs : (α * tiltedIccZ a b V)⁻¹ * (α * ∫ t in a..b, (h t) ^ 2 * p t) =
      (tiltedIccZ a b V)⁻¹ * ∫ t in a..b, (h t) ^ 2 * p t := by
    field_simp [hα_ne, hZ_ne]
  have hrhs : (α * tiltedIccZ a b V)⁻¹ * ∫ t in a..b, (g' t) ^ 2 * p t =
      (1 / α) * ((tiltedIccZ a b V)⁻¹ * ∫ t in a..b, (g' t) ^ 2 * p t) := by
    field_simp [hα_ne, hZ_ne]
  linarith

end BrascampLieb1D

-- ============================================================================
-- Part 2: Exact 1D Truncated Gaussian Poincaré (`truncatedGaussian_1d_poincare`)
-- ============================================================================

section TruncatedGaussian1D

/-- 1D truncated Gaussian probability measure `γ_{α, r}` on `[-r, r]` with density
    proportional to `exp (-(α / 2) * t^2)`. -/
noncomputable def truncatedGaussian1DMeasure (α r : ℝ) : Measure ℝ :=
  tiltedIccMeasure (-r) r (fun t => (α / 2) * t ^ 2)

/-- `truncatedGaussian1DMeasure α r` is a probability measure whenever `0 < r`. -/
lemma isProbabilityMeasure_truncatedGaussian1D {α r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (truncatedGaussian1DMeasure α r) := by
  have hcont : ContinuousOn (fun t : ℝ => (α / 2) * t ^ 2) (Set.Icc (-r) r) :=
    (continuous_const.mul (continuous_pow 2)).continuousOn
  exact isProbabilityMeasure_tiltedIccMeasure (by linarith) hcont

/-- `truncatedGaussian1DMeasure α r` is supported on `[-r, r]`. -/
lemma truncatedGaussian1DMeasure_ae_mem_Icc (α r : ℝ) :
    ∀ᵐ t ∂(truncatedGaussian1DMeasure α r), t ∈ Set.Icc (-r) r :=
  tiltedIccMeasure_ae_mem_Icc (-r) r (fun t => (α / 2) * t ^ 2)

/-- **Exact 1D Truncated Gaussian Poincaré Inequality (Cutoff-Independent):**
    For any `α > 0` and any truncation radius `r > 0`, `γ_{α,r}` satisfies
    `Var_{γ_{α,r}}(g) ≤ (1 / α) * E_{γ_{α,r}}[(g')^2]` for every `C¹` function `g`
    on `[-r, r]`. -/
theorem truncatedGaussian_1d_poincare {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {g g' : ℝ → ℝ}
    (hg' : ∀ t ∈ Set.Icc (-r) r, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc (-r) r)) :
    letI : IsProbabilityMeasure (truncatedGaussian1DMeasure α r) :=
      isProbabilityMeasure_truncatedGaussian1D hr
    probVariance (truncatedGaussian1DMeasure α r) g ≤
      (1 / α) * ∫ t, (g' t) ^ 2 ∂(truncatedGaussian1DMeasure α r) := by
  have hV' : ∀ t ∈ Set.Icc (-r) r, HasDerivAt (fun s : ℝ => (α / 2) * s ^ 2) (α * t) t := by
    intro t _
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact (hsq.const_mul (α / 2)).congr_deriv (by ring)
  have hV'' : ∀ t ∈ Set.Icc (-r) r, HasDerivAt (fun s : ℝ => α * s) α t := by
    intro t _
    simpa using (hasDerivAt_id t).const_mul α
  exact brascampLieb_poincare_Icc (by linarith : -r < r) hα
    hV' hV'' continuousOn_const (fun _ _ => le_rfl) hg' hg'_cont

end TruncatedGaussian1D

-- ============================================================================
-- Part 3: Exact `N`-Dimensional Product Truncated Gaussian Poincaré
-- ============================================================================

section TruncatedGaussianND

/-- Euclidean squared gradient `∑ i : Fin N, (∂_i f(x))^2` via `fderiv`. -/
noncomputable def euclidGradSq {N : ℕ} (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (fderiv ℝ f x (Pi.single i 1)) ^ 2

/-- Compact coordinate box `∏ i, [-r i, r i] ⊆ (Fin N → ℝ)`. -/
def coordBox {N : ℕ} (r : Fin N → ℝ) : Set (Fin N → ℝ) :=
  Set.univ.pi (fun i => Set.Icc (-(r i)) (r i))

/-- `N`-dimensional product truncated Gaussian probability measure on `Fin N → ℝ`. -/
noncomputable def truncatedGaussianProdMeasure (N : ℕ) (lam r : Fin N → ℝ) :
    Measure (Fin N → ℝ) :=
  Measure.pi (fun i => truncatedGaussian1DMeasure (lam i) (r i))

/-- `truncatedGaussianProdMeasure N lam r` is a probability measure whenever `∀ i, 0 < r i`. -/
lemma isProbabilityMeasure_truncatedGaussianProd {N : ℕ} {lam r : Fin N → ℝ}
    (hr : ∀ i, 0 < r i) :
    IsProbabilityMeasure (truncatedGaussianProdMeasure N lam r) := by
  haveI : ∀ i, IsProbabilityMeasure (truncatedGaussian1DMeasure (lam i) (r i)) :=
    fun i => isProbabilityMeasure_truncatedGaussian1D (hr i)
  unfold truncatedGaussianProdMeasure
  infer_instance

/-- `truncatedGaussianProdMeasure N lam r` is supported on `coordBox r`. -/
lemma truncatedGaussianProdMeasure_ae_mem_box {N : ℕ} {lam r : Fin N → ℝ}
    (hr : ∀ i, 0 < r i) :
    ∀ᵐ y ∂(truncatedGaussianProdMeasure N lam r), y ∈ coordBox r := by
  haveI : ∀ i, IsProbabilityMeasure (truncatedGaussian1DMeasure (lam i) (r i)) :=
    fun i => isProbabilityMeasure_truncatedGaussian1D (hr i)
  unfold truncatedGaussianProdMeasure coordBox
  have hmeas_box : MeasurableSet (Set.univ.pi (fun i => Set.Icc (-(r i)) (r i))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [ae_iff]
  have hcompl : {y : Fin N → ℝ | y ∉ Set.univ.pi (fun i => Set.Icc (-(r i)) (r i))} =
      (Set.univ.pi (fun i => Set.Icc (-(r i)) (r i)))ᶜ := rfl
  rw [hcompl, measure_compl hmeas_box (measure_ne_top _ _), measure_univ, Measure.pi_pi]
  have hprod : ∏ i : Fin N, truncatedGaussian1DMeasure (lam i) (r i) (Set.Icc (-(r i)) (r i)) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    have h_ae := truncatedGaussian1DMeasure_ae_mem_Icc (lam i) (r i)
    have h0 : truncatedGaussian1DMeasure (lam i) (r i) (Set.Icc (-(r i)) (r i))ᶜ = 0 :=
      ae_iff.mp h_ae
    have h1 := measure_compl (measurableSet_Icc (a := -(r i)) (b := r i))
      (measure_ne_top (truncatedGaussian1DMeasure (lam i) (r i)) _)
    rw [h0, measure_univ] at h1
    have hle : truncatedGaussian1DMeasure (lam i) (r i) (Set.Icc (-(r i)) (r i)) ≤ 1 :=
      prob_le_one
    exact le_antisymm hle (tsub_eq_zero_iff_le.mp h1.symm)
  rw [hprod, tsub_self]

/-- Any continuous function `h : (Fin N → ℝ) → ℝ` is integrable under
    `truncatedGaussianProdMeasure N lam r` (bounded on the compact box `coordBox r`). -/
lemma integrable_truncatedGaussianProd_of_continuous {N : ℕ} {lam r : Fin N → ℝ}
    (hr : ∀ i, 0 < r i) {h : (Fin N → ℝ) → ℝ} (hh : Continuous h) :
    Integrable h (truncatedGaussianProdMeasure N lam r) := by
  letI : IsProbabilityMeasure (truncatedGaussianProdMeasure N lam r) :=
    isProbabilityMeasure_truncatedGaussianProd hr
  have hcomp : IsCompact (coordBox r) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hh.continuousOn
  refine Integrable.of_bound hh.aestronglyMeasurable C ?_
  filter_upwards [truncatedGaussianProdMeasure_ae_mem_box hr] with y hy
  exact hC y hy

/-- `euclidGradSq f` is continuous whenever `f` is `C¹`. -/
lemma continuous_euclidGradSq {N : ℕ} {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (euclidGradSq f) := by
  unfold euclidGradSq
  refine continuous_finsetSum _ fun i _ => ?_
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp hfd).pow 2

private lemma probVariance_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {φ : α → β} (hφ : AEMeasurable φ μ)
    {f : β → ℝ} (hf : AEStronglyMeasurable f (μ.map φ)) :
    probVariance (μ.map φ) f = probVariance μ (fun x => f (φ x)) := by
  unfold probVariance
  have hmean : ∫ y, f y ∂(μ.map φ) = ∫ x, f (φ x) ∂μ := integral_map hφ hf
  rw [hmean]
  exact integral_map hφ ((hf.sub aestronglyMeasurable_const).pow 2)

private lemma hasDerivAt_finCons_left {N : ℕ} (t : ℝ) (y : Fin N → ℝ) :
    HasDerivAt (fun s : ℝ => (Fin.cons s y : Fin (N + 1) → ℝ))
      (Pi.single (0 : Fin (N + 1)) (1 : ℝ) : Fin (N + 1) → ℝ) t := by
  have hshift : (fun s : ℝ => (Fin.cons s y : Fin (N + 1) → ℝ)) =
      fun s => (Fin.cons (0 : ℝ) y : Fin (N + 1) → ℝ) +
        s • (Pi.single (0 : Fin (N + 1)) (1 : ℝ) : Fin (N + 1) → ℝ) := by
    funext s; ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp
  rw [hshift]
  simpa using ((hasDerivAt_id t).smul_const
    (Pi.single (0 : Fin (N + 1)) (1 : ℝ) : Fin (N + 1) → ℝ)).const_add
    (Fin.cons (0 : ℝ) y : Fin (N + 1) → ℝ)

private noncomputable def finConsRightCLM (N : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (Fin.cons (0 : ℝ) v : Fin (N + 1) → ℝ)
      map_add' := fun u v => by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      map_smul' := fun c u => by
        ext i; refine Fin.cases ?_ ?_ i <;> simp }

private lemma hasFDerivAt_finCons_right {N : ℕ} (t : ℝ) (y : Fin N → ℝ) :
    HasFDerivAt (fun z : Fin N → ℝ => (Fin.cons t z : Fin (N + 1) → ℝ))
      (finConsRightCLM N) y := by
  have hshift : (fun z : Fin N → ℝ => (Fin.cons t z : Fin (N + 1) → ℝ)) =
      fun z => (Fin.cons t (0 : Fin N → ℝ) : Fin (N + 1) → ℝ) + finConsRightCLM N z := by
    funext z; ext i
    refine Fin.cases ?_ ?_ i <;> simp [finConsRightCLM]
  rw [hshift]
  simpa using (hasFDerivAt_const (Fin.cons t (0 : Fin N → ℝ) : Fin (N + 1) → ℝ) y).add
    (finConsRightCLM N).hasFDerivAt

private lemma contDiff_finCons_right {N : ℕ} (t : ℝ) :
    ContDiff ℝ 1 (fun z : Fin N → ℝ => (Fin.cons t z : Fin (N + 1) → ℝ)) := by
  have hshift : (fun z : Fin N → ℝ => (Fin.cons t z : Fin (N + 1) → ℝ)) =
      fun z => (Fin.cons t (0 : Fin N → ℝ) : Fin (N + 1) → ℝ) + finConsRightCLM N z := by
    funext z; ext i
    refine Fin.cases ?_ ?_ i <;> simp [finConsRightCLM]
  rw [hshift]
  exact contDiff_const.add (finConsRightCLM N).contDiff

private lemma fderiv_comp_finCons_right {N : ℕ} {f : (Fin (N + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (t : ℝ) (y : Fin N → ℝ) (i : Fin N) :
    fderiv ℝ (fun z => f (Fin.cons t z)) y (Pi.single i 1) =
      fderiv ℝ f (Fin.cons t y) (Pi.single i.succ 1) := by
  have hf_diff : DifferentiableAt ℝ f (Fin.cons t y) :=
    (hf.differentiable one_ne_zero).differentiableAt
  have hcomp := hf_diff.hasFDerivAt.comp y (hasFDerivAt_finCons_right t y)
  change fderiv ℝ (f ∘ fun z : Fin N → ℝ => (Fin.cons t z : Fin (N + 1) → ℝ)) y (Pi.single i 1) = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, finConsRightCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  ext k
  refine Fin.cases ?_ ?_ k
  · simp
  · intro j
    by_cases hji : j = i
    · subst hji; simp
    · have hne : j.succ ≠ i.succ := fun h => hji (Fin.succ_injective _ h)
      simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]

/-- **Exact `N`-Dimensional Product Truncated Gaussian Poincaré Inequality:**
    For any `N : ℕ`, positive eigenvalues `lam : Fin N → ℝ` with `0 < lam_min ≤ lam i`,
    positive half-widths `r : Fin N → ℝ`, and any `ContDiff ℝ 1 f`:
    `Var_{γ_{lam,r}}(f) ≤ (1 / lam_min) * E_{γ_{lam,r}}[euclidGradSq f]`. -/
theorem truncatedGaussian_nd_poincare :
    ∀ (N : ℕ) (lam r : Fin N → ℝ) (lam_min : ℝ)
      (_hlam_min : 0 < lam_min) (_hlam : ∀ i, lam_min ≤ lam i) (_hr : ∀ i, 0 < r i)
      (f : (Fin N → ℝ) → ℝ) (_hf : ContDiff ℝ 1 f),
      letI : IsProbabilityMeasure (truncatedGaussianProdMeasure N lam r) :=
        isProbabilityMeasure_truncatedGaussianProd _hr
      probVariance (truncatedGaussianProdMeasure N lam r) f ≤
        (1 / lam_min) * ∫ y, euclidGradSq f y ∂(truncatedGaussianProdMeasure N lam r)
  | 0, lam, r, lam_min, hlam_min, _hlam, hr, f, _hf => by
      letI : IsProbabilityMeasure (truncatedGaussianProdMeasure 0 lam r) :=
        isProbabilityMeasure_truncatedGaussianProd hr
      have hconst : f = fun _ => f 0 := by
        funext y; congr 1; exact Subsingleton.elim y 0
      have hvar0 : probVariance (truncatedGaussianProdMeasure 0 lam r) f = 0 := by
        unfold probVariance
        rw [hconst]
        simp [integral_const, probReal_univ]
      rw [hvar0]
      simp [euclidGradSq]
  | N + 1, lam, r, lam_min, hlam_min, hlam, hr, f, hf => by
      letI : IsProbabilityMeasure (truncatedGaussianProdMeasure (N + 1) lam r) :=
        isProbabilityMeasure_truncatedGaussianProd hr
      let μ₀ : Measure ℝ := truncatedGaussian1DMeasure (lam 0) (r 0)
      let μ_tail : Measure (Fin N → ℝ) :=
        truncatedGaussianProdMeasure N (fun i => lam i.succ) (fun i => r i.succ)
      letI : IsProbabilityMeasure μ₀ := isProbabilityMeasure_truncatedGaussian1D (hr 0)
      letI : IsProbabilityMeasure μ_tail :=
        isProbabilityMeasure_truncatedGaussianProd (fun i => hr i.succ)
      haveI : ∀ i : Fin (N + 1), IsProbabilityMeasure (truncatedGaussian1DMeasure (lam i) (r i)) :=
        fun i => isProbabilityMeasure_truncatedGaussian1D (hr i)
      -- Split `Fin (N + 1) → ℝ ≃ᵐ ℝ × (Fin N → ℝ)` via `piFinSuccAbove 0`
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
      have hmp : MeasurePreserving e.symm (μ₀.prod μ_tail)
          (truncatedGaussianProdMeasure (N + 1) lam r) := by
        have h := MeasureTheory.measurePreserving_piFinSuccAbove
          (fun i : Fin (N + 1) => truncatedGaussian1DMeasure (lam i) (r i)) (0 : Fin (N + 1))
        exact h.symm e
      have he_symm_eq : ∀ p : ℝ × (Fin N → ℝ), e.symm p = Fin.cons p.1 p.2 := by
        intro p
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        · intro j
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hmap_eq : (μ₀.prod μ_tail).map e.symm =
          truncatedGaussianProdMeasure (N + 1) lam r := hmp.map_eq
      -- Define coordinatewise Dirichlet energies `Γ₁` and `Γ₂`
      let Γ₁ : ℝ × (Fin N → ℝ) → ℝ :=
        fun p => (fderiv ℝ f (Fin.cons p.1 p.2) (Pi.single 0 1)) ^ 2
      let Γ₂ : ℝ × (Fin N → ℝ) → ℝ :=
        fun p => ∑ i : Fin N, (fderiv ℝ f (Fin.cons p.1 p.2) (Pi.single i.succ 1)) ^ 2
      have hcons_cont : Continuous (fun p : ℝ × (Fin N → ℝ) =>
          (Fin.cons p.1 p.2 : Fin (N + 1) → ℝ)) := by
        refine continuous_pi fun i => ?_
        refine Fin.cases ?_ ?_ i
        · simpa using continuous_fst
        · intro j
          simpa [Function.comp_def] using (continuous_apply j).comp continuous_snd
      -- Integrability via pull-back from `truncatedGaussianProdMeasure (N + 1)`
      have hint_of_cont : ∀ {φ : (Fin (N + 1) → ℝ) → ℝ}, Continuous φ →
          Integrable (fun p : ℝ × (Fin N → ℝ) => φ (Fin.cons p.1 p.2)) (μ₀.prod μ_tail) := by
        intro φ hφ
        have hint_full := integrable_truncatedGaussianProd_of_continuous (lam := lam) hr hφ
        have hpull := hmp.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hint_full
        simpa [Function.comp_def, he_symm_eq] using hpull
      have hf_int : Integrable (fun p : ℝ × (Fin N → ℝ) => f (Fin.cons p.1 p.2)) (μ₀.prod μ_tail) :=
        hint_of_cont hf.continuous
      have hf2_int : Integrable (fun p : ℝ × (Fin N → ℝ) => (f (Fin.cons p.1 p.2)) ^ 2)
          (μ₀.prod μ_tail) :=
        hint_of_cont (hf.continuous.pow 2)
      have hΓ₁_int : Integrable Γ₁ (μ₀.prod μ_tail) := by
        have hcont : Continuous (fun x : Fin (N + 1) → ℝ =>
            (fderiv ℝ f x (Pi.single 0 1)) ^ 2) := by
          have h1 : Continuous (fun x : Fin (N + 1) → ℝ => fderiv ℝ f x (Pi.single 0 1)) := by
            simpa [Function.comp_def] using
              (ContinuousLinearMap.apply ℝ ℝ
                (Pi.single (0 : Fin (N + 1)) (1 : ℝ) : Fin (N + 1) → ℝ)).continuous.comp
                (hf.continuous_fderiv one_ne_zero)
          exact h1.pow 2
        exact hint_of_cont hcont
      have hΓ₂_int : Integrable Γ₂ (μ₀.prod μ_tail) := by
        have hcont : Continuous (fun x : Fin (N + 1) → ℝ =>
            ∑ i : Fin N, (fderiv ℝ f x (Pi.single i.succ 1)) ^ 2) := by
          refine continuous_finsetSum _ fun i _ => ?_
          have h1 : Continuous (fun x : Fin (N + 1) → ℝ => fderiv ℝ f x (Pi.single i.succ 1)) := by
            simpa [Function.comp_def] using
              (ContinuousLinearMap.apply ℝ ℝ
                (Pi.single i.succ (1 : ℝ) : Fin (N + 1) → ℝ)).continuous.comp
                (hf.continuous_fderiv one_ne_zero)
          exact h1.pow 2
        exact hint_of_cont hcont
      -- 1D Poincaré along coordinate 0
      have hPI₁ : ∀ᵐ y ∂μ_tail,
          probVariance μ₀ (fun t => f (Fin.cons t y)) ≤
            (1 / lam_min) * ∫ t, Γ₁ (t, y) ∂μ₀ := by
        refine Eventually.of_forall fun y => ?_
        have hlam0_pos : 0 < lam 0 := lt_of_lt_of_le hlam_min (hlam 0)
        have hg_deriv : ∀ t ∈ Set.Icc (-(r 0)) (r 0),
            HasDerivAt (fun s => f (Fin.cons s y))
              (fderiv ℝ f (Fin.cons t y) (Pi.single 0 1)) t := by
          intro t _
          have hf_diff : DifferentiableAt ℝ f (Fin.cons t y) :=
            (hf.differentiable one_ne_zero).differentiableAt
          exact hf_diff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_finCons_left t y)
        have hg'_cont : ContinuousOn
            (fun t => fderiv ℝ f (Fin.cons t y) (Pi.single 0 1)) (Set.Icc (-(r 0)) (r 0)) := by
          have hc : Continuous (fun t => fderiv ℝ f (Fin.cons t y) (Pi.single 0 1)) := by
            have h1 : Continuous (fun t : ℝ => (Fin.cons t y : Fin (N + 1) → ℝ)) :=
              hcons_cont.comp (continuous_id.prodMk continuous_const)
            exact (ContinuousLinearMap.apply ℝ ℝ
              (Pi.single (0 : Fin (N + 1)) (1 : ℝ))).continuous.comp
              ((hf.continuous_fderiv one_ne_zero).comp h1)
          exact hc.continuousOn
        have h1d := truncatedGaussian_1d_poincare hlam0_pos (hr 0) hg_deriv hg'_cont
        have hinv_le : (1 / lam 0) ≤ (1 / lam_min) :=
          one_div_le_one_div_of_le hlam_min (hlam 0)
        have hint_nonneg : 0 ≤ ∫ t, Γ₁ (t, y) ∂μ₀ :=
          integral_nonneg fun _ => sq_nonneg _
        exact le_trans h1d (mul_le_mul_of_nonneg_right hinv_le hint_nonneg)
      -- N-D Poincaré along tail coordinates by induction
      have hPI₂ : ∀ᵐ t ∂μ₀,
          probVariance μ_tail (fun y => f (Fin.cons t y)) ≤
            (1 / lam_min) * ∫ y, Γ₂ (t, y) ∂μ_tail := by
        refine Eventually.of_forall fun t => ?_
        have hft_cd : ContDiff ℝ 1 (fun y : Fin N → ℝ => f (Fin.cons t y)) :=
          hf.comp (contDiff_finCons_right t)
        have hih := truncatedGaussian_nd_poincare N (fun i => lam i.succ) (fun i => r i.succ)
          lam_min hlam_min (fun i => hlam i.succ) (fun i => hr i.succ)
          (fun y => f (Fin.cons t y)) hft_cd
        have hgrad_eq : ∀ y : Fin N → ℝ,
            euclidGradSq (fun z => f (Fin.cons t z)) y = Γ₂ (t, y) := by
          intro y
          unfold euclidGradSq
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [fderiv_comp_finCons_right hf t y i]
        simpa [hgrad_eq] using hih
      -- Apply two-factor product Poincaré tensorization
      have hten := product_poincare_tensorization_same μ₀ μ_tail
        (by positivity : (0 : ℝ) ≤ 1 / lam_min)
        hf_int hf2_int hΓ₁_int hΓ₂_int
        (fun _ => sq_nonneg _)
        (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        hPI₁ hPI₂
      -- Pull back variance and Dirichlet energy along `e.symm`
      have hvar_eq : probVariance (truncatedGaussianProdMeasure (N + 1) lam r) f =
          probVariance (μ₀.prod μ_tail) (fun p => f (Fin.cons p.1 p.2)) := by
        rw [← hmap_eq, probVariance_map_eq e.symm.measurable.aemeasurable
          hf.continuous.aestronglyMeasurable]
        simp [he_symm_eq]
      have henergy_eq : ∫ x, euclidGradSq f x ∂(truncatedGaussianProdMeasure (N + 1) lam r) =
          ∫ p, (Γ₁ p + Γ₂ p) ∂(μ₀.prod μ_tail) := by
        rw [← hmap_eq, integral_map e.symm.measurable.aemeasurable
          (continuous_euclidGradSq hf).aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp only
        rw [he_symm_eq p]
        unfold euclidGradSq Γ₁ Γ₂
        exact Fin.sum_univ_succ (fun i : Fin (N + 1) =>
          (fderiv ℝ f (Fin.cons p.1 p.2) (Pi.single i 1)) ^ 2)
      rw [hvar_eq, henergy_eq]
      exact hten

end TruncatedGaussianND

-- ============================================================================
-- Part 4: Orthogonal-Basis General SPD Truncated Gaussian & Holley–Stroock
-- ============================================================================

section TruncatedGaussianSPD

/-- Eigenbasis rotated box `E = O '' ∏ i, [-r i, r i]`. -/
def eigenBox {N : ℕ} (O : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ) : Set (Fin N → ℝ) :=
  (fun y => O.mulVec y) '' coordBox r

/-- Orthogonal-basis general SPD truncated Gaussian probability measure `γ_E`:
    pushforward of `truncatedGaussianProdMeasure N lam r` by `y ↦ O.mulVec y`. -/
noncomputable def truncatedGaussianSPDMeasure (N : ℕ) (O : Matrix (Fin N) (Fin N) ℝ)
    (lam r : Fin N → ℝ) : Measure (Fin N → ℝ) :=
  (truncatedGaussianProdMeasure N lam r).map (fun y => O.mulVec y)

private lemma continuous_mulVec {N : ℕ} (O : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (fun y : Fin N → ℝ => O.mulVec y) :=
  (Matrix.toLin' O).toContinuousLinearMap.continuous

/-- `truncatedGaussianSPDMeasure N O lam r` is a probability measure whenever `∀ i, 0 < r i`. -/
lemma isProbabilityMeasure_truncatedGaussianSPD {N : ℕ} (O : Matrix (Fin N) (Fin N) ℝ)
    {lam r : Fin N → ℝ} (hr : ∀ i, 0 < r i) :
    IsProbabilityMeasure (truncatedGaussianSPDMeasure N O lam r) := by
  letI : IsProbabilityMeasure (truncatedGaussianProdMeasure N lam r) :=
    isProbabilityMeasure_truncatedGaussianProd hr
  unfold truncatedGaussianSPDMeasure
  exact Measure.isProbabilityMeasure_map (continuous_mulVec O).measurable.aemeasurable

/-- `truncatedGaussianSPDMeasure N O lam r` is supported on `eigenBox O r`. -/
lemma truncatedGaussianSPDMeasure_ae_mem_eigenBox {N : ℕ} (O : Matrix (Fin N) (Fin N) ℝ)
    {lam r : Fin N → ℝ} (hr : ∀ i, 0 < r i) :
    ∀ᵐ x ∂(truncatedGaussianSPDMeasure N O lam r), x ∈ eigenBox O r := by
  have hcomp : IsCompact (eigenBox O r) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (continuous_mulVec O)
  have hmeas_E : MeasurableSet (eigenBox O r) := hcomp.isClosed.measurableSet
  unfold truncatedGaussianSPDMeasure
  refine (ae_map_iff (continuous_mulVec O).measurable.aemeasurable hmeas_E).mpr ?_
  filter_upwards [truncatedGaussianProdMeasure_ae_mem_box hr] with y hy
  exact ⟨y, hy, rfl⟩

/-- Any continuous function `h : (Fin N → ℝ) → ℝ` is integrable under
    `truncatedGaussianSPDMeasure N O lam r`. -/
lemma integrable_truncatedGaussianSPD_of_continuous {N : ℕ} (O : Matrix (Fin N) (Fin N) ℝ)
    {lam r : Fin N → ℝ} (hr : ∀ i, 0 < r i) {h : (Fin N → ℝ) → ℝ} (hh : Continuous h) :
    Integrable h (truncatedGaussianSPDMeasure N O lam r) := by
  letI : IsProbabilityMeasure (truncatedGaussianSPDMeasure N O lam r) :=
    isProbabilityMeasure_truncatedGaussianSPD O hr
  have hcomp : IsCompact (eigenBox O r) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (continuous_mulVec O)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hh.continuousOn
  refine Integrable.of_bound hh.aestronglyMeasurable C ?_
  filter_upwards [truncatedGaussianSPDMeasure_ae_mem_eigenBox O hr] with x hx
  exact hC x hx

/-- **Exact Orthogonal Invariance of the Euclidean Gradient Squared:**
    For any `O : Matrix (Fin N) (Fin N) ℝ` satisfying `O * Oᵀ = 1` and any `ContDiff ℝ 1 f`,
    `euclidGradSq (fun y => f (O.mulVec y)) y = euclidGradSq f (O.mulVec y)`. -/
theorem euclidGradSq_comp_orthogonal {N : ℕ} {O : Matrix (Fin N) (Fin N) ℝ}
    (hO : O * Oᵀ = 1) {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (y : Fin N → ℝ) :
    euclidGradSq (fun z => f (O.mulVec z)) y = euclidGradSq f (O.mulVec y) := by
  let L_O : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := (Matrix.toLin' O).toContinuousLinearMap
  have hL_O : ∀ z, L_O z = O.mulVec z := fun _ => rfl
  have hf_diff : DifferentiableAt ℝ f (O.mulVec y) :=
    (hf.differentiable one_ne_zero).differentiableAt
  have hcomp := hf_diff.hasFDerivAt.comp y L_O.hasFDerivAt
  let Df : (Fin N → ℝ) →L[ℝ] ℝ := fderiv ℝ f (O.mulVec y)
  have hdir : ∀ i : Fin N,
      fderiv ℝ (fun z => f (O.mulVec z)) y (Pi.single i 1) =
        ∑ j : Fin N, O j i * Df (Pi.single j 1) := by
    intro i
    change fderiv ℝ (f ∘ O.mulVec) y (Pi.single i 1) = _
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    have hvec : L_O (Pi.single i (1 : ℝ)) = ∑ j : Fin N, O j i • Pi.single j (1 : ℝ) := by
      ext k
      simp [L_O, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
    rw [hvec, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
  unfold euclidGradSq
  simp_rw [hdir]
  calc
    ∑ i : Fin N, (∑ j : Fin N, O j i * Df (Pi.single j 1)) ^ 2
        = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (O j i * O k i) * (Df (Pi.single j 1) * Df (Pi.single k 1)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
    _ = ∑ j : Fin N, ∑ k : Fin N,
          (∑ i : Fin N, O j i * O k i) * (Df (Pi.single j 1) * Df (Pi.single k 1)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ j : Fin N, ∑ k : Fin N,
          (1 : Matrix (Fin N) (Fin N) ℝ) j k * (Df (Pi.single j 1) * Df (Pi.single k 1)) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have hjk : (∑ i : Fin N, O j i * O k i) = (O * Oᵀ) j k := by
            simp [Matrix.mul_apply, Matrix.transpose_apply]
          rw [hjk, hO]
    _ = ∑ j : Fin N, (Df (Pi.single j 1)) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Matrix.one_apply, sq]

/-- **Exact Orthogonal-Basis General SPD Truncated Gaussian Poincaré Inequality:**
    For any orthogonal matrix `O : Matrix (Fin N) (Fin N) ℝ` (`O * Oᵀ = 1`),
    eigenvalues `0 < lam_min ≤ lam i`, half-widths `0 < r i`, and any `ContDiff ℝ 1 f`:
    `Var_{γ_E}(f) ≤ (1 / lam_min) * E_{γ_E}[euclidGradSq f]`. -/
theorem truncatedGaussian_spd_poincare {N : ℕ} {O : Matrix (Fin N) (Fin N) ℝ}
    (hO : O * Oᵀ = 1) {lam r : Fin N → ℝ} {lam_min : ℝ}
    (hlam_min : 0 < lam_min) (hlam : ∀ i, lam_min ≤ lam i) (hr : ∀ i, 0 < r i)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    letI : IsProbabilityMeasure (truncatedGaussianSPDMeasure N O lam r) :=
      isProbabilityMeasure_truncatedGaussianSPD O hr
    probVariance (truncatedGaussianSPDMeasure N O lam r) f ≤
      (1 / lam_min) * ∫ x, euclidGradSq f x ∂(truncatedGaussianSPDMeasure N O lam r) := by
  letI : IsProbabilityMeasure (truncatedGaussianProdMeasure N lam r) :=
    isProbabilityMeasure_truncatedGaussianProd hr
  letI : IsProbabilityMeasure (truncatedGaussianSPDMeasure N O lam r) :=
    isProbabilityMeasure_truncatedGaussianSPD O hr
  have hcomp_cd : ContDiff ℝ 1 (fun y : Fin N → ℝ => f (O.mulVec y)) :=
    hf.comp (Matrix.toLin' O).toContinuousLinearMap.contDiff
  have hnd := truncatedGaussian_nd_poincare N lam r lam_min hlam_min hlam hr
    (fun y => f (O.mulVec y)) hcomp_cd
  have hvar_eq : probVariance (truncatedGaussianSPDMeasure N O lam r) f =
      probVariance (truncatedGaussianProdMeasure N lam r) (fun y => f (O.mulVec y)) :=
    probVariance_map_eq (continuous_mulVec O).measurable.aemeasurable
      hf.continuous.aestronglyMeasurable
  have henergy_eq : ∫ x, euclidGradSq f x ∂(truncatedGaussianSPDMeasure N O lam r) =
      ∫ y, euclidGradSq (fun z => f (O.mulVec z)) y ∂(truncatedGaussianProdMeasure N lam r) := by
    unfold truncatedGaussianSPDMeasure
    rw [integral_map (continuous_mulVec O).measurable.aemeasurable
      (continuous_euclidGradSq hf).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact (euclidGradSq_comp_orthogonal hO hf y).symm
  rw [hvar_eq, henergy_eq]
  exact hnd

/-- Convenience corollary for `O ∈ Matrix.orthogonalGroup (Fin N) ℝ`. -/
theorem truncatedGaussian_spd_poincare_of_mem_orthogonalGroup {N : ℕ}
    (O : Matrix.orthogonalGroup (Fin N) ℝ) {lam r : Fin N → ℝ} {lam_min : ℝ}
    (hlam_min : 0 < lam_min) (hlam : ∀ i, lam_min ≤ lam i) (hr : ∀ i, 0 < r i)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    letI : IsProbabilityMeasure (truncatedGaussianSPDMeasure N O.1 lam r) :=
      isProbabilityMeasure_truncatedGaussianSPD O.1 hr
    probVariance (truncatedGaussianSPDMeasure N O.1 lam r) f ≤
      (1 / lam_min) * ∫ x, euclidGradSq f x ∂(truncatedGaussianSPDMeasure N O.1 lam r) := by
  have hO : O.1 * O.1ᵀ = 1 := by
    have h : O.1 * star O.1 = 1 := O.2.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  exact truncatedGaussian_spd_poincare hO hlam_min hlam hr hf

-- ----------------------------------------------------------------------------
-- Holley–Stroock Nonlinear Perturbation of the SPD Truncated Gaussian Measure
-- ----------------------------------------------------------------------------

/-- Normalized Gibbs-perturbed measure `dμ_W = Z_W⁻¹ exp(-W) dγ` on any measurable space. -/
noncomputable def perturbedMeasure {Ω : Type*} [MeasurableSpace Ω]
    (γ : Measure Ω) (W : Ω → ℝ) : Measure Ω :=
  (ENNReal.ofReal (gibbsZ γ W))⁻¹ •
    γ.withDensity (fun x => ENNReal.ofReal (Real.exp (-W x)))

/-- `perturbedMeasure γ W` is invariant under replacing `W` by an `γ`-a.e. equal potential. -/
private lemma perturbedMeasure_congr_ae {Ω : Type*} [MeasurableSpace Ω]
    {γ : Measure Ω} {W₁ W₂ : Ω → ℝ} (h_ae : W₁ =ᵐ[γ] W₂) :
    perturbedMeasure γ W₁ = perturbedMeasure γ W₂ := by
  have hZ : gibbsZ γ W₁ = gibbsZ γ W₂ := by
    unfold gibbsZ
    refine integral_congr_ae ?_
    filter_upwards [h_ae] with x hx
    rw [hx]
  have hd : (fun x => ENNReal.ofReal (Real.exp (-W₁ x))) =ᵐ[γ]
      (fun x => ENNReal.ofReal (Real.exp (-W₂ x))) := by
    filter_upwards [h_ae] with x hx
    rw [hx]
  unfold perturbedMeasure
  rw [hZ, withDensity_congr_ae hd]

/-- `perturbedMeasure γ W` is a probability measure whenever `W` is measurable and
    bounded `γ`-a.e. (`w_min ≤ W x ≤ w_max`). -/
lemma isProbabilityMeasure_perturbedMeasure {Ω : Type*} [MeasurableSpace Ω]
    (γ : Measure Ω) [IsProbabilityMeasure γ] {W : Ω → ℝ} {w_min w_max : ℝ}
    (hW_meas : AEStronglyMeasurable W γ)
    (hW_lo : ∀ᵐ x ∂γ, w_min ≤ W x) (hW_hi : ∀ᵐ x ∂γ, W x ≤ w_max) :
    IsProbabilityMeasure (perturbedMeasure γ W) := by
  -- Clamp `W` to `[w_min, w_max]` so `CoarseBlockHolleyStroock` global bounds apply
  let Wc : Ω → ℝ := fun x => max w_min (min w_max (W x))
  have hWc_ae : W =ᵐ[γ] Wc := by
    filter_upwards [hW_lo, hW_hi] with x hlo hhi
    simp only [Wc, min_eq_right hhi, max_eq_right hlo]
  have hWc_meas : AEStronglyMeasurable Wc γ := hW_meas.congr hWc_ae
  have hW_le : w_min ≤ w_max := by
    have hne : ∃ x, w_min ≤ W x ∧ W x ≤ w_max := (hW_lo.and hW_hi).exists
    rcases hne with ⟨x, h1, h2⟩
    exact le_trans h1 h2
  have hWc_lo : ∀ x, w_min ≤ Wc x := fun x => le_max_left _ _
  have hWc_hi : ∀ x, Wc x ≤ w_max := fun x => max_le hW_le (min_le_left _ _)
  rw [perturbedMeasure_congr_ae hWc_ae]
  constructor
  have hZ_pos : 0 < gibbsZ γ Wc := gibbsZ_pos γ hWc_meas hWc_lo hWc_hi
  have hw_int : Integrable (fun x => Real.exp (-Wc x)) γ :=
    integrable_gibbsWeight γ hWc_meas hWc_lo hWc_hi
  unfold perturbedMeasure
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  change (ENNReal.ofReal (gibbsZ γ Wc))⁻¹ * ENNReal.ofReal (gibbsZ γ Wc) = 1
  exact ENNReal.inv_mul_cancel (by simp [hZ_pos]) ENNReal.ofReal_ne_top

/-- Exact identification `∫ x, h x ∂(perturbedMeasure γ W) = gibbsExpect γ W h`. -/
lemma integral_perturbedMeasure {Ω : Type*} [MeasurableSpace Ω]
    (γ : Measure Ω) [IsProbabilityMeasure γ] {W : Ω → ℝ} {w_min w_max : ℝ}
    (hW_meas : AEStronglyMeasurable W γ)
    (hW_lo : ∀ᵐ x ∂γ, w_min ≤ W x) (hW_hi : ∀ᵐ x ∂γ, W x ≤ w_max) (h : Ω → ℝ) :
    ∫ x, h x ∂(perturbedMeasure γ W) = gibbsExpect γ W h := by
  let Wc : Ω → ℝ := fun x => max w_min (min w_max (W x))
  have hWc_ae : W =ᵐ[γ] Wc := by
    filter_upwards [hW_lo, hW_hi] with x hlo hhi
    simp only [Wc, min_eq_right hhi, max_eq_right hlo]
  have hWc_meas : AEStronglyMeasurable Wc γ := hW_meas.congr hWc_ae
  have hW_le : w_min ≤ w_max := by
    rcases (hW_lo.and hW_hi).exists with ⟨x, h1, h2⟩
    exact le_trans h1 h2
  have hWc_lo : ∀ x, w_min ≤ Wc x := fun x => le_max_left _ _
  have hWc_hi : ∀ x, Wc x ≤ w_max := fun x => max_le hW_le (min_le_left _ _)
  have hZ_pos : 0 < gibbsZ γ Wc := gibbsZ_pos γ hWc_meas hWc_lo hWc_hi
  have hZ_eq : gibbsZ γ W = gibbsZ γ Wc := by
    unfold gibbsZ
    exact integral_congr_ae (hWc_ae.mono fun x hx => by dsimp only; rw [hx])
  have hge_eq : gibbsExpect γ W h = gibbsExpect γ Wc h := by
    unfold gibbsExpect
    rw [hZ_eq]
    congr 1
    exact integral_congr_ae (hWc_ae.mono fun x hx => by dsimp only; rw [hx])
  rw [perturbedMeasure_congr_ae hWc_ae, hge_eq]
  unfold perturbedMeasure gibbsExpect
  have hd_aem : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (-Wc x))) γ :=
    (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_exp.comp_aestronglyMeasurable hWc_meas.neg)).aemeasurable
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ_pos.le, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul₀ hd_aem
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hsimp : (fun x => (ENNReal.ofReal (Real.exp (-Wc x))).toReal • h x) =
      fun x => h x * Real.exp (-Wc x) := by
    funext x
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  rw [hsimp, div_eq_inv_mul]

/-- Exact identification `probVariance (perturbedMeasure γ W) f = gibbsVariance γ W f`. -/
lemma probVariance_perturbedMeasure {Ω : Type*} [MeasurableSpace Ω]
    (γ : Measure Ω) [IsProbabilityMeasure γ] {W : Ω → ℝ} {w_min w_max : ℝ}
    (hW_meas : AEStronglyMeasurable W γ)
    (hW_lo : ∀ᵐ x ∂γ, w_min ≤ W x) (hW_hi : ∀ᵐ x ∂γ, W x ≤ w_max) (f : Ω → ℝ) :
    probVariance (perturbedMeasure γ W) f = gibbsVariance γ W f := by
  unfold probVariance gibbsVariance
  rw [integral_perturbedMeasure γ hW_meas hW_lo hW_hi f,
    integral_perturbedMeasure γ hW_meas hW_lo hW_hi]

/-- **Holley–Stroock Perturbed SPD Truncated Gaussian Poincaré Inequality:**
    Let `γ_E = truncatedGaussianSPDMeasure N O lam r` be the truncated Gaussian on
    the eigenbasis box `E = eigenBox O r` (`O * Oᵀ = 1`, `0 < lam_min ≤ lam i`,
    `0 < r i`), and let `μ = perturbedMeasure γ_E W` have density proportional to
    `exp (-W x)` w.r.t. `γ_E`, where `w_min ≤ W x ≤ w_max` on `E`
    (oscillation `M = w_max - w_min`). Then for every `ContDiff ℝ 1 f`:
    `Var_μ(f) ≤ (Real.exp (w_max - w_min) / lam_min) * E_μ[euclidGradSq f]`. -/
theorem perturbed_spd_gaussian_poincare {N : ℕ} {O : Matrix (Fin N) (Fin N) ℝ}
    (hO : O * Oᵀ = 1) {lam r : Fin N → ℝ} {lam_min w_min w_max : ℝ}
    (hlam_min : 0 < lam_min) (hlam : ∀ i, lam_min ≤ lam i) (hr : ∀ i, 0 < r i)
    {W : (Fin N → ℝ) → ℝ}
    (hW_meas : AEStronglyMeasurable W (truncatedGaussianSPDMeasure N O lam r))
    (hW_bounds : ∀ x ∈ eigenBox O r, w_min ≤ W x ∧ W x ≤ w_max)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    let γ_E := truncatedGaussianSPDMeasure N O lam r
    let μ := perturbedMeasure γ_E W
    letI : IsProbabilityMeasure γ_E := isProbabilityMeasure_truncatedGaussianSPD O hr
    letI : IsProbabilityMeasure μ :=
      isProbabilityMeasure_perturbedMeasure γ_E hW_meas
        ((truncatedGaussianSPDMeasure_ae_mem_eigenBox O hr).mono fun x hx => (hW_bounds x hx).1)
        ((truncatedGaussianSPDMeasure_ae_mem_eigenBox O hr).mono fun x hx => (hW_bounds x hx).2)
    probVariance μ f ≤
      (Real.exp (w_max - w_min) / lam_min) * ∫ x, euclidGradSq f x ∂μ := by
  let γ_E := truncatedGaussianSPDMeasure N O lam r
  letI : IsProbabilityMeasure γ_E := isProbabilityMeasure_truncatedGaussianSPD O hr
  have hW_lo : ∀ᵐ x ∂γ_E, w_min ≤ W x :=
    (truncatedGaussianSPDMeasure_ae_mem_eigenBox O hr).mono fun x hx => (hW_bounds x hx).1
  have hW_hi : ∀ᵐ x ∂γ_E, W x ≤ w_max :=
    (truncatedGaussianSPDMeasure_ae_mem_eigenBox O hr).mono fun x hx => (hW_bounds x hx).2
  let Wc : (Fin N → ℝ) → ℝ := fun x => max w_min (min w_max (W x))
  have hWc_ae : W =ᵐ[γ_E] Wc := by
    filter_upwards [hW_lo, hW_hi] with x hlo hhi
    simp only [Wc, min_eq_right hhi, max_eq_right hlo]
  have hWc_meas : AEStronglyMeasurable Wc γ_E := hW_meas.congr hWc_ae
  have hW_le : w_min ≤ w_max := by
    rcases (hW_lo.and hW_hi).exists with ⟨x, h1, h2⟩
    exact le_trans h1 h2
  have hWc_lo : ∀ x, w_min ≤ Wc x := fun x => le_max_left _ _
  have hWc_hi : ∀ x, Wc x ≤ w_max := fun x => max_le hW_le (min_le_left _ _)
  have hf_int : Integrable f γ_E :=
    integrable_truncatedGaussianSPD_of_continuous O hr hf.continuous
  have hf2_int : Integrable (fun x => (f x) ^ 2) γ_E :=
    integrable_truncatedGaussianSPD_of_continuous O hr (hf.continuous.pow 2)
  have hΓ_int : Integrable (euclidGradSq f) γ_E :=
    integrable_truncatedGaussianSPD_of_continuous O hr (continuous_euclidGradSq hf)
  have hΓ_nonneg : ∀ x, 0 ≤ euclidGradSq f x :=
    fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hspd := truncatedGaussian_spd_poincare hO hlam_min hlam hr hf
  have hhs := holley_stroock_poincare γ_E hWc_meas hWc_lo hWc_hi
    (by positivity : (0 : ℝ) ≤ 1 / lam_min)
    hf_int hf2_int hΓ_int hΓ_nonneg hspd
  have hvar_eq : probVariance (perturbedMeasure γ_E W) f = gibbsVariance γ_E Wc f := by
    rw [perturbedMeasure_congr_ae hWc_ae]
    exact probVariance_perturbedMeasure γ_E hWc_meas
      (Eventually.of_forall hWc_lo) (Eventually.of_forall hWc_hi) f
  have henergy_eq : ∫ x, euclidGradSq f x ∂(perturbedMeasure γ_E W) =
      gibbsExpect γ_E Wc (euclidGradSq f) := by
    rw [perturbedMeasure_congr_ae hWc_ae]
    exact integral_perturbedMeasure γ_E hWc_meas
      (Eventually.of_forall hWc_lo) (Eventually.of_forall hWc_hi) (euclidGradSq f)
  dsimp only
  rw [hvar_eq, henergy_eq]
  have hcoeff : (1 / lam_min) * Real.exp (w_max - w_min) = Real.exp (w_max - w_min) / lam_min := by
    ring
  rw [← hcoeff]
  exact hhs

#print axioms truncatedGaussian_spd_poincare_of_mem_orthogonalGroup
#print axioms perturbed_spd_gaussian_poincare

end TruncatedGaussianSPD

end MathIR.YM.BrascampLiebTruncatedGaussianPoincare
