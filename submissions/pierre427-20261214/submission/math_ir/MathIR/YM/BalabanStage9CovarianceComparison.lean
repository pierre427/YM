/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanStage9ExteriorBridge
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Moments.Covariance

/-!
# Bounded covariance comparison on the exact Stage 9 Wilson chart

The Stage 9 likelihood-ratio and tail comparison controls the covariance
of any two bounded observables on the same exterior-conditioned chart.
The reference is the existing shifted Gaussian on the pinned free
coordinates. The error constant is independent of total torus size at
fixed block parameters and for the admitted exteriors. The covariance error
tends uniformly to zero for fixed bounded-observable norms. For centered
coordinates cut off to the common small-field box, a Gaussian-moment bound
also gives convergence when the box grows with the coupling. A uniform
Gaussian fourth-moment bound removes the cutoff from the reference side.

This does not identify the Stage 9 Gaussian with the soft-block native
Balaban precision, control unbounded observables, or estimate the mass
of the excluded exteriors uniformly in volume.
-/

set_option autoImplicit false

open scoped ENNReal
open Filter Topology MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage9CovarianceComparison

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.SU2WilsonMeasureAndGauge

/-- Two-sided measure comparison controls the error for integrable signed
tests by the reference first absolute moment. -/
theorem abs_integral_sub_le_of_two_sided_measure_le
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {A : ℝ} (hA : 1 ≤ A)
    (hμ : μ ≤ ENNReal.ofReal A • ν) (hν : ν ≤ ENNReal.ofReal A • μ)
    {f : X → ℝ} (hf : Integrable f ν) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ (A - 1) * ∫ x, |f x| ∂ν := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hfμ : Integrable f μ := (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hμ
  have hNonneg (g : X → ℝ) (hg : Integrable g ν) (hg₀ : ∀ x, 0 ≤ g x) :
      |(∫ x, g x ∂μ) - ∫ x, g x ∂ν| ≤ (A - 1) * ∫ x, g x ∂ν := by
    have hgμ : Integrable g μ := (hg.smul_measure ENNReal.ofReal_ne_top).mono_measure hμ
    let m := ∫ x, g x ∂μ
    let n := ∫ x, g x ∂ν
    have hm : m ≤ A * n := by
      have h := integral_mono_measure hμ (Filter.Eventually.of_forall hg₀)
        (hg.smul_measure ENNReal.ofReal_ne_top)
      simpa only [m, n, integral_smul_measure, ENNReal.toReal_ofReal hA0, smul_eq_mul] using h
    have hn : n ≤ A * m := by
      have h := integral_mono_measure hν (Filter.Eventually.of_forall hg₀)
        (hgμ.smul_measure ENNReal.ofReal_ne_top)
      simpa only [m, n, integral_smul_measure, ENNReal.toReal_ofReal hA0, smul_eq_mul] using h
    have hn₀ : 0 ≤ n := integral_nonneg hg₀
    apply abs_le.mpr
    constructor
    · by_cases hmn : m ≤ n
      · have h := mul_le_mul_of_nonneg_left hmn (sub_nonneg.mpr hA)
        linarith only [hn, h]
      · have h := mul_nonneg (sub_nonneg.mpr hA) hn₀
        linarith only [lt_of_not_ge hmn, h]
    · linarith only [hm]
  let F (x : X) := max (f x) 0
  let G (x : X) := max (-f x) 0
  have hF : Integrable F ν := hf.pos_part
  have hG : Integrable G ν := hf.neg_part
  have hFμ : Integrable F μ := (hF.smul_measure ENNReal.ofReal_ne_top).mono_measure hμ
  have hGμ : Integrable G μ := (hG.smul_measure ENNReal.ofReal_ne_top).mono_measure hμ
  have hFG : f = fun x => F x - G x := by
    funext x
    by_cases hx : 0 ≤ f x
    · simp [F, G, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · have hx' := (lt_of_not_ge hx).le
      simp [F, G, max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]
  have hAbs : (fun x => |f x|) = fun x => F x + G x := by
    funext x
    by_cases hx : 0 ≤ f x
    · simp [F, G, abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · have hx' := (lt_of_not_ge hx).le
      simp [F, G, abs_of_nonpos hx', max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]
  rw [hAbs, integral_add hF hG]
  conv_lhs => rw [hFG, integral_sub hFμ hGμ, integral_sub hF hG]
  rw [show ((∫ x, F x ∂μ) - ∫ x, G x ∂μ) - ((∫ x, F x ∂ν) - ∫ x, G x ∂ν) =
    ((∫ x, F x ∂μ) - ∫ x, F x ∂ν) - ((∫ x, G x ∂μ) - ∫ x, G x ∂ν) by ring]
  exact (abs_sub _ _).trans ((add_le_add
    (hNonneg F hF (fun _ => le_max_right _ _)) (hNonneg G hG (fun _ => le_max_right _ _))).trans_eq
      (mul_add _ _ _).symm)

/-- The covariance comparison only uses the common reference moments,
which permits centering the observable and score before estimating them. -/
theorem abs_covariance_sub_le_of_two_sided_measure_le
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : ℝ} (hA : 1 ≤ A)
    (hμ : μ ≤ ENNReal.ofReal A • ν) (hν : ν ≤ ENNReal.ofReal A • μ)
    {f g : X → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    |covariance f g μ - covariance f g ν| ≤ (A - 1) *
      ((∫ x, |f x * g x| ∂ν) + (A + 1) * (∫ x, |f x| ∂ν) * (∫ x, |g x| ∂ν)) := by
  have hfμ : MemLp f 2 μ := (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hμ
  have hgμ : MemLp g 2 μ := (hg.smul_measure ENNReal.ofReal_ne_top).mono_measure hμ
  have hfν : Integrable f ν := hf.integrable (by norm_num)
  have hgν : Integrable g ν := hg.integrable (by norm_num)
  have hfg : Integrable (fun x => f x * g x) ν := hf.integrable_mul hg
  have hF := abs_integral_sub_le_of_two_sided_measure_le hA hμ hν hfν
  have hG := abs_integral_sub_le_of_two_sided_measure_le hA hμ hν hgν
  have hM := abs_integral_sub_le_of_two_sided_measure_le hA hμ hν hfg
  let F := ∫ x, |f x| ∂ν
  let G := ∫ x, |g x| ∂ν
  let fμ := ∫ x, f x ∂μ
  let fν := ∫ x, f x ∂ν
  let gμ := ∫ x, g x ∂μ
  let gν := ∫ x, g x ∂ν
  have hF0 : 0 ≤ F := integral_nonneg fun _ => abs_nonneg _
  have hG0 : 0 ≤ G := integral_nonneg fun _ => abs_nonneg _
  have hf₀ : |fν| ≤ F := abs_integral_le_integral_abs
  have hg₀ : |gμ| ≤ A * G := by
    refine abs_integral_le_integral_abs.trans ?_
    have h := integral_mono_measure hμ (Filter.Eventually.of_forall fun x => abs_nonneg (g x))
      (hgν.abs.smul_measure ENNReal.ofReal_ne_top)
    simpa only [G, integral_smul_measure, ENNReal.toReal_ofReal (zero_le_one.trans hA), smul_eq_mul] using h
  have hProd : |fμ * gμ - fν * gν| ≤ (A - 1) * ((A + 1) * F * G) := by
    rw [show fμ * gμ - fν * gν = (fμ - fν) * gμ + fν * (gμ - gν) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hF hg₀ (abs_nonneg _) (mul_nonneg (sub_nonneg.mpr hA) hF0)
    have h2 := mul_le_mul hf₀ hG (abs_nonneg _) hF0
    change |fμ - fν| * |gμ| + |fν| * |gμ - gν| ≤ _
    exact (add_le_add h1 h2).trans_eq (by ring)
  rw [covariance_eq_sub hfμ hgμ, covariance_eq_sub hf hg]
  change |((∫ x, f x * g x ∂μ) - fμ * gμ) - ((∫ x, f x * g x ∂ν) - fν * gν)| ≤ _
  rw [show ((∫ x, f x * g x ∂μ) - fμ * gμ) - ((∫ x, f x * g x ∂ν) - fν * gν) =
    ((∫ x, f x * g x ∂μ) - ∫ x, f x * g x ∂ν) - (fμ * gμ - fν * gν) by ring]
  exact (abs_sub _ _).trans ((add_le_add hM hProd).trans_eq (by ring))

#print axioms abs_integral_sub_le_of_two_sided_measure_le
#print axioms abs_covariance_sub_le_of_two_sided_measure_le

/-- Exponential tilt and restriction to the same chart give one normalized
density. This uses positive finite baseline mass and integrable weight on
the chart only. -/
theorem tilted_cond_eq_cond_withDensity_exp
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    (hS : MeasurableSet S) (hμ : μ S ≠ 0) (hμfin : μ S ≠ ⊤)
    {ell : X → ℝ} (hell : Measurable ell)
    (hExp : Integrable (fun x => Real.exp (ell x)) (cond μ S)) :
    (cond μ S).tilted ell =
      cond (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (ell x)))) S := by
  let w (x : X) := ENNReal.ofReal (Real.exp (ell x))
  let ν := μ.withDensity w
  let c := (ENNReal.ofReal (∫ x, Real.exp (ell x) ∂(cond μ S)))⁻¹
  letI : IsProbabilityMeasure (cond μ S) := cond_isProbabilityMeasure_of_finite hμ hμfin
  letI : IsProbabilityMeasure ((cond μ S).tilted ell) := isProbabilityMeasure_tilted hExp
  have hw : Measurable w := (Real.measurable_exp.comp hell).ennreal_ofReal
  have hZ := integral_exp_pos hExp
  have hDensity : (fun x => ENNReal.ofReal (Real.exp (ell x) /
      ∫ y, Real.exp (ell y) ∂(cond μ S))) = c • w := by
    funext x
    rw [ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv]
    exact mul_comm _ _
  have hTilt : (cond μ S).tilted ell = (c * (μ S)⁻¹) • ν.restrict S := by
    rw [Measure.tilted, hDensity, withDensity_smul c hw]
    unfold ProbabilityTheory.cond
    rw [withDensity_smul_measure, ← restrict_withDensity hS, smul_smul]
  have hOne : (c * (μ S)⁻¹) * ν S = 1 := by
    have h := measure_univ (μ := (cond μ S).tilted ell)
    rw [hTilt, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at h
    exact h
  change (cond μ S).tilted ell = (ν S)⁻¹ • ν.restrict S
  rw [hTilt, ENNReal.eq_inv_of_mul_eq_one_left hOne]

theorem withDensity_exp_add_eq
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (f x)))).withDensity
        (fun x => ENNReal.ofReal (Real.exp (g x))) =
      μ.withDensity (fun x => ENNReal.ofReal (Real.exp (f x + g x))) := by
  rw [← withDensity_mul (f := fun x => ENNReal.ofReal (Real.exp (f x)))
    (g := fun x => ENNReal.ofReal (Real.exp (g x))) μ
    (Real.measurable_exp.comp hf).ennreal_ofReal (Real.measurable_exp.comp hg).ennreal_ofReal]
  congr 1
  funext x
  change ENNReal.ofReal (Real.exp (f x)) * ENNReal.ofReal (Real.exp (g x)) =
    ENNReal.ofReal (Real.exp (f x + g x))
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

#print axioms tilted_cond_eq_cond_withDensity_exp
#print axioms withDensity_exp_add_eq

/-- Comparing normalized responses to a common centered score introduces
only moments of that centered score. A uniform half lower bound prevents
the normalizing masses from amplifying the response. -/
theorem abs_centeredScoreResponse_sub_le_of_two_sided_measure_le
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : ℝ} (hA : 1 ≤ A)
    (hμ : μ ≤ ENNReal.ofReal A • ν) (hν : ν ≤ ENNReal.ofReal A • μ)
    {f g : X → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hm : (1 / 2 : ℝ) ≤ 1 + ∫ x, g x ∂μ)
    (hn : (1 / 2 : ℝ) ≤ 1 + ∫ x, g x ∂ν) :
    let F := ∫ x, |f x| ∂ν
    let G := ∫ x, |g x| ∂ν
    let M := ∫ x, |f x * g x| ∂ν
    |covariance f g μ / (1 + ∫ x, g x ∂μ) -
      covariance f g ν / (1 + ∫ x, g x ∂ν)| ≤
      (A - 1) * (2 * (M + (A + 1) * F * G) + 4 * (M + F * G) * G) := by
  let F := ∫ x, |f x| ∂ν
  let G := ∫ x, |g x| ∂ν
  let M := ∫ x, |f x * g x| ∂ν
  let a := 1 + ∫ x, g x ∂μ
  let b := 1 + ∫ x, g x ∂ν
  let c := covariance f g μ
  let d := covariance f g ν
  change |c / a - d / b| ≤ _
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) hm
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) hn
  have hab : (1 / 4 : ℝ) ≤ a * b := by
    calc
      (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ a * b := mul_le_mul hm hn (by norm_num) ha.le
  have hCov : |c - d| ≤ (A - 1) * (M + (A + 1) * F * G) :=
    abs_covariance_sub_le_of_two_sided_measure_le hA hμ hν hf hg
  have hDen : |b - a| ≤ (A - 1) * G := by
    change |(1 + ∫ x, g x ∂ν) - (1 + ∫ x, g x ∂μ)| ≤ _
    rw [show (1 + ∫ x, g x ∂ν) - (1 + ∫ x, g x ∂μ) =
      (∫ x, g x ∂ν) - ∫ x, g x ∂μ by ring, abs_sub_comm]
    exact abs_integral_sub_le_of_two_sided_measure_le hA hμ hν
      (hg.integrable (by norm_num))
  have hd : |d| ≤ M + F * G := by
    change |covariance f g ν| ≤ _
    rw [covariance_eq_sub hf hg]
    refine (abs_sub _ _).trans (add_le_add abs_integral_le_integral_abs ?_)
    rw [abs_mul]
    exact mul_le_mul abs_integral_le_integral_abs abs_integral_le_integral_abs
      (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)
  have hFirst : |c - d| / a ≤ 2 * ((A - 1) * (M + (A + 1) * F * G)) := by
    calc
      |c - d| / a ≤ |c - d| / (1 / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hm
      _ = 2 * |c - d| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCov (by norm_num)
  have hSecond : |d| * |b - a| / (a * b) ≤ 4 * ((M + F * G) * ((A - 1) * G)) := by
    calc
      _ ≤ |d| * |b - a| / (1 / 4) :=
        div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (by norm_num) hab
      _ = 4 * (|d| * |b - a|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hd hDen (abs_nonneg _) ((abs_nonneg d).trans hd)) (by norm_num)
  rw [show c / a - d / b = (c - d) / a + d * (b - a) / (a * b) by
    (field_simp [ha.ne', hb.ne']; ring)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_mul, abs_of_pos ha, abs_of_pos (mul_pos ha hb)]
  exact (add_le_add hFirst hSecond).trans_eq (by ring)

theorem integral_tilted_sub_eq_centeredScoreResponse
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f ell : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp (fun x => Real.exp (ell x) - 1) 2 μ)
    (hZ : (1 + ∫ x, (Real.exp (ell x) - 1) ∂μ) ≠ 0) :
    (∫ x, f x ∂(μ.tilted ell)) - (∫ x, f x ∂μ) =
      covariance f (fun x => Real.exp (ell x) - 1) μ /
        (1 + ∫ x, (Real.exp (ell x) - 1) ∂μ) := by
  let g (x : X) := Real.exp (ell x) - 1
  have hE (x : X) : Real.exp (ell x) = 1 + g x := by dsimp [g]; ring
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hf' := hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hg' := hg.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hNorm : (∫ x, Real.exp (ell x) ∂μ) = 1 + ∫ x, g x ∂μ := by
    simp_rw [hE]
    rw [integral_add (integrable_const _) hg']
    simp [g]
  rw [integral_tilted, hNorm, covariance_eq_sub hf hg]
  simp only [smul_eq_mul, div_mul_eq_mul_div]
  rw [integral_div]
  have hProd : (∫ x, Real.exp (ell x) * f x ∂μ) =
      (∫ x, f x ∂μ) + ∫ x, f x * g x ∂μ := by
    simp_rw [show ∀ x, Real.exp (ell x) * f x = f x + f x * g x by
      intro x
      rw [hE]
      ring]
    exact integral_add hf' hfg
  rw [hProd]
  let F := ∫ x, f x ∂μ
  let G := ∫ x, g x ∂μ
  let M := ∫ x, f x * g x ∂μ
  change (F + M) / (1 + G) - F = (M - F * G) / (1 + G)
  have hZ' : 1 + G ≠ 0 := hZ
  (field_simp [hZ']; ring)

/-- A common normalized tilt preserves the small response discrepancy between
two comparable laws. Its centered likelihood, rather than its full weight,
is the score in the reference moments. -/
theorem abs_tilted_integral_increment_sub_le_of_two_sided_measure_le
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : ℝ} (hA : 1 ≤ A)
    (hμ : μ ≤ ENNReal.ofReal A • ν) (hν : ν ≤ ENNReal.ofReal A • μ)
    {f ell : X → ℝ} (hf : MemLp f 2 ν)
    (hg : MemLp (fun x => Real.exp (ell x) - 1) 2 ν)
    (hm : (1 / 2 : ℝ) ≤ 1 + ∫ x, (Real.exp (ell x) - 1) ∂μ)
    (hn : (1 / 2 : ℝ) ≤ 1 + ∫ x, (Real.exp (ell x) - 1) ∂ν) :
    let g (x : X) := Real.exp (ell x) - 1
    let F := ∫ x, |f x| ∂ν
    let G := ∫ x, |g x| ∂ν
    let M := ∫ x, |f x * g x| ∂ν
    |((∫ x, f x ∂(μ.tilted ell)) - ∫ x, f x ∂μ) -
      ((∫ x, f x ∂(ν.tilted ell)) - ∫ x, f x ∂ν)| ≤
      (A - 1) * (2 * (M + (A + 1) * F * G) + 4 * (M + F * G) * G) := by
  have hfμ : MemLp f 2 μ := (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hμ
  have hgμ : MemLp (fun x => Real.exp (ell x) - 1) 2 μ :=
    (hg.smul_measure ENNReal.ofReal_ne_top).mono_measure hμ
  dsimp only
  rw [integral_tilted_sub_eq_centeredScoreResponse hfμ hgμ (ne_of_gt (lt_of_lt_of_le (by norm_num) hm)),
    integral_tilted_sub_eq_centeredScoreResponse hf hg (ne_of_gt (lt_of_lt_of_le (by norm_num) hn))]
  exact abs_centeredScoreResponse_sub_le_of_two_sided_measure_le hA hμ hν hf hg hm hn

#print axioms integral_tilted_sub_eq_centeredScoreResponse
#print axioms abs_tilted_integral_increment_sub_le_of_two_sided_measure_le
#print axioms abs_centeredScoreResponse_sub_le_of_two_sided_measure_le

/-- A bounded centered log score controls the normalized tilted density
by the exponential of its full oscillation. -/
theorem tilted_le_smul_of_abs_logScore_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ell : X → ℝ} (hell : AEMeasurable ell μ) {τ : ℝ}
    (hcap : ∀ᵐ x ∂μ, |ell x| ≤ τ) :
    μ.tilted ell ≤ ENNReal.ofReal (Real.exp (2 * τ)) • μ := by
  have hExp : Integrable (fun x => Real.exp (ell x)) μ := by
    refine Integrable.of_bound (Real.measurable_exp.comp_aemeasurable hell).aestronglyMeasurable
      (Real.exp τ) (hcap.mono fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (abs_le.mp hx).2
  have hLower : Real.exp (-τ) ≤ ∫ x, Real.exp (ell x) ∂μ := by
    have h := integral_mono_ae (integrable_const (Real.exp (-τ))) hExp
      (hcap.mono fun x hx => Real.exp_le_exp.mpr (abs_le.mp hx).1)
    simpa only [integral_const, probReal_univ, one_smul] using h
  rw [Measure.tilted, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [hcap] with x hx
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ ((Real.exp_pos _).trans_le hLower)).mpr
  calc
    Real.exp (ell x) ≤ Real.exp τ := Real.exp_le_exp.mpr (abs_le.mp hx).2
    _ = Real.exp (2 * τ) * Real.exp (-τ) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLower (Real.exp_nonneg _)

#print axioms tilted_le_smul_of_abs_logScore_le

theorem tilted_add_constant_of_probability
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (ell : X → ℝ) (C : ℝ) : μ.tilted (fun x => ell x + C) = μ.tilted ell := by
  have hc : Integrable (fun _ : X => Real.exp C) μ := integrable_const _
  have h := tilted_tilted (f := fun _ : X => C) hc ell
  rw [tilted_const] at h
  have heq : ((fun _ : X => C) + ell) = fun x => ell x + C := by
    funext x
    exact add_comm C (ell x)
  rw [heq] at h
  exact h.symm

/-- Small centered log weights give a normalized increment estimate linear
in the log weight cap. Only the reference law needs a score cap. -/
theorem abs_tilted_integral_increment_sub_le_of_logScore_cap
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : ℝ} (hA : 1 ≤ A)
    (hμ : μ ≤ ENNReal.ofReal A • ν) (hν : ν ≤ ENNReal.ofReal A • μ)
    {f ell : X → ℝ} (hf : MemLp f 2 ν) (hell : AEMeasurable ell ν)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ 1 / 4)
    (hcap : ∀ᵐ x ∂ν, |ell x| ≤ τ) :
    |((∫ x, f x ∂(μ.tilted ell)) - ∫ x, f x ∂μ) -
      ((∫ x, f x ∂(ν.tilted ell)) - ∫ x, f x ∂ν)| ≤
      (A - 1) * (4 * (A + 4) * τ) * ∫ x, |f x| ∂ν := by
  let g (x : X) := Real.exp (ell x) - 1
  let F := ∫ x, |f x| ∂ν
  let G := ∫ x, |g x| ∂ν
  let M := ∫ x, |f x * g x| ∂ν
  let ε := 2 * τ
  have hε₀ : 0 ≤ ε := by dsimp [ε]; positivity
  have hε : ε ≤ 1 / 2 := by dsimp [ε]; linarith
  have hgcap : ∀ᵐ x ∂ν, |g x| ≤ ε := by
    filter_upwards [hcap] with x hx
    exact (Real.abs_exp_sub_one_le (hx.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left hx (by norm_num))
  have hg : MemLp g 2 ν := MemLp.of_bound
    ((Real.measurable_exp.comp_aemeasurable hell).sub aemeasurable_const).aestronglyMeasurable
    ε (by simpa only [Real.norm_eq_abs] using hgcap)
  have hgμ : MemLp g 2 μ := (hg.smul_measure ENNReal.ofReal_ne_top).mono_measure hμ
  have hLower {ρ : Measure X} [IsProbabilityMeasure ρ] (hgρ : MemLp g 2 ρ)
      (hcapρ : ∀ᵐ x ∂ρ, |g x| ≤ ε) : (1 / 2 : ℝ) ≤ 1 + ∫ x, g x ∂ρ := by
    have h : -ε ≤ ∫ x, g x ∂ρ := by
      have h := integral_mono_ae (integrable_const (-ε)) (hgρ.integrable (by norm_num))
        (hcapρ.mono fun _ hx => (abs_le.mp hx).1)
      simpa only [integral_const, probReal_univ, one_smul] using h
    linarith only [h, hε]
  have hAB := abs_tilted_integral_increment_sub_le_of_two_sided_measure_le hA hμ hν hf hg
    (hLower hgμ (Measure.absolutelyContinuous_of_le_smul hμ hgcap)) (hLower hg hgcap)
  have hF : 0 ≤ F := integral_nonneg fun _ => abs_nonneg _
  have hG : G ≤ ε := by
    have h := integral_mono_ae (hg.integrable (by norm_num)).abs (integrable_const ε) hgcap
    simpa only [G, integral_const, probReal_univ, one_smul] using h
  have hM : M ≤ ε * F := by
    have h := integral_mono_ae (hf.integrable_mul hg).abs
      ((hf.integrable (by norm_num)).abs.const_mul ε) (hgcap.mono fun x hx => by
        change |f x * g x| ≤ ε * |f x|
        rw [abs_mul, mul_comm ε]
        exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    simpa only [M, F, Pi.mul_apply, integral_const_mul] using h
  have hG₀ : 0 ≤ G := integral_nonneg fun _ => abs_nonneg _
  have hMG : M + F * G ≤ 2 * ε * F := by
    have h := mul_le_mul_of_nonneg_left hG hF
    linarith only [hM, h, show ε * F = F * ε by ring]
  have hMC : M + (A + 1) * F * G ≤ (A + 2) * ε * F := by
    have h := mul_le_mul_of_nonneg_left hG (mul_nonneg (by linarith) hF : 0 ≤ (A + 1) * F)
    calc
      _ ≤ ε * F + (A + 1) * F * ε := add_le_add hM h
      _ = _ := by ring
  have hProd : (M + F * G) * G ≤ ε * F := by
    calc
      _ ≤ (2 * ε * F) * G := mul_le_mul_of_nonneg_right hMG hG₀
      _ ≤ (2 * ε * F) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (hG.trans hε) (by positivity)
      _ = _ := by ring
  have hWeighted : 2 * (M + (A + 1) * F * G) + 4 * ((M + F * G) * G) ≤
      (4 * (A + 4) * τ) * F := by
    calc
      _ ≤ 2 * ((A + 2) * ε * F) + 4 * (ε * F) :=
        add_le_add (mul_le_mul_of_nonneg_left hMC (by norm_num))
          (mul_le_mul_of_nonneg_left hProd (by norm_num))
      2 * ((A + 2) * ε * F) + 4 * (ε * F) = 4 * (A + 4) * τ * F := by
        change 2 * ((A + 2) * (2 * τ) * F) + 4 * ((2 * τ) * F) = _
        ring
  have hWeighted' : 2 * (M + (A + 1) * F * G) + 4 * (M + F * G) * G ≤
      (4 * (A + 4) * τ) * F := by simpa only [mul_assoc] using hWeighted
  exact hAB.trans ((mul_le_mul_of_nonneg_left hWeighted' (sub_nonneg.mpr hA)).trans_eq
    (mul_assoc (A - 1) (4 * (A + 4) * τ) F).symm)

#print axioms abs_tilted_integral_increment_sub_le_of_logScore_cap

/-- Under a normalized density shift, the difference between full and capped
responses is governed by the centered change in weight on the omitted set. -/
theorem mass_mul_cond_increment_eq_increment_sub_tail
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : Set X}
    (hS : MeasurableSet S) (hμS : μ.real S ≠ 0) (hνS : ν.real S ≠ 0)
    {f w : X → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    (hν : ν = μ.withDensity (fun x => ENNReal.ofReal (w x)))
    (hf : Integrable f μ) (hwI : Integrable w μ)
    (hfw : Integrable (fun x => w x * f x) μ) :
    ν.real S * ((∫ x, f x ∂(cond ν S)) - ∫ x, f x ∂(cond μ S)) =
      ((∫ x, f x ∂ν) - ∫ x, f x ∂μ) -
        ∫ x in Sᶜ, (f x - ∫ y, f y ∂(cond μ S)) * (w x - 1) ∂μ := by
  let m := ∫ x, f x ∂(cond μ S)
  let g (x : X) := (f x - m) * (w x - 1)
  have hDensity (T : Set X) (hT : MeasurableSet T) (a : X → ℝ) :
      (∫ x in T, a x ∂ν) = ∫ x in T, w x * a x ∂μ := by
    rw [hν, setIntegral_withDensity_eq_setIntegral_toReal_smul hw.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) a hT]
    simp only [ENNReal.toReal_ofReal (hw₀ _), smul_eq_mul]
  have hwS : (∫ x in S, w x ∂μ) = ν.real S := by
    simpa only [setIntegral_const, mul_one, smul_eq_mul] using (hDensity S hS (fun _ => 1)).symm
  have hwU : (∫ x, w x ∂μ) = 1 := by
    have h := hDensity Set.univ MeasurableSet.univ (fun _ => 1)
    rw [setIntegral_univ, setIntegral_univ] at h
    simpa only [integral_const, probReal_univ, one_smul, mul_one] using h.symm
  have hMass {ρ : Measure X} (h : ρ.real S ≠ 0) :
      ρ.real S * (∫ x, f x ∂(cond ρ S)) = ∫ x in S, f x ∂ρ := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    change ρ.real S * ((ρ.real S)⁻¹ * ∫ x in S, f x ∂ρ) = _
    rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]
  have hgForm : g = ((fun x => w x * f x) - f) -
      ((fun x => m * w x) - (fun _ => m)) := by
    funext x
    simp only [g, Pi.sub_apply]
    ring
  have hmw : Integrable (fun x => m * w x) μ := hwI.const_mul m
  have hm : Integrable (fun _ : X => m) μ := integrable_const _
  have hg : Integrable g μ := by
    rw [hgForm]
    exact (hfw.sub hf).sub (hmw.sub hm)
  have hExpand {ρ : Measure X} (hfρ : Integrable f ρ) (hwρ : Integrable w ρ)
      (hfwρ : Integrable (fun x => w x * f x) ρ) (hmρ : Integrable (fun _ : X => m) ρ) :
      (∫ x, g x ∂ρ) = ((∫ x, w x * f x ∂ρ) - ∫ x, f x ∂ρ) -
        (m * (∫ x, w x ∂ρ) - ∫ _ : X, m ∂ρ) := by
    let a (x : X) := w x * f x - f x
    let b (x : X) := m * w x - m
    have hA : (∫ x, a x ∂ρ) = (∫ x, w x * f x ∂ρ) - ∫ x, f x ∂ρ :=
      integral_sub hfwρ hfρ
    have hB : (∫ x, b x ∂ρ) = m * (∫ x, w x ∂ρ) - ∫ _ : X, m ∂ρ :=
      (integral_sub (hwρ.const_mul m) hmρ).trans (by rw [integral_const_mul])
    have hG : (∫ x, g x ∂ρ) = (∫ x, a x ∂ρ) - ∫ x, b x ∂ρ := by
      rw [hgForm]
      exact integral_sub (hfwρ.sub hfρ) ((hwρ.const_mul m).sub hmρ)
    rw [hG, hA, hB]
  have hgFull : (∫ x, g x ∂μ) = (∫ x, f x ∂ν) - ∫ x, f x ∂μ := by
    rw [hExpand hf hwI hfw hm, hwU, integral_const, probReal_univ, one_smul,
      mul_one, sub_self, sub_zero]
    have h := hDensity Set.univ MeasurableSet.univ f
    rw [setIntegral_univ, setIntegral_univ] at h
    rw [← h]
  have hgCap : (∫ x in S, g x ∂μ) = ν.real S *
      ((∫ x, f x ∂(cond ν S)) - ∫ x, f x ∂(cond μ S)) := by
    rw [hExpand hf.integrableOn hwI.integrableOn hfw.integrableOn hm.integrableOn,
      hwS, setIntegral_const, smul_eq_mul, ← hDensity S hS f, ← hMass hνS, ← hMass hμS]
    change _ * _ - _ * m - (m * _ - _ * m) = _ * (_ - m)
    ring
  rw [← hgCap, ← hgFull, ← integral_add_compl hS hg]
  change _ = _ + _ - _
  ring

#print axioms mass_mul_cond_increment_eq_increment_sub_tail

/-- The cutoff error of a normalized response depends on the change in
density on the omitted set. For bounded tests, the full response is
multiplied by the discarded mass of the displaced law. -/
theorem abs_cond_increment_sub_increment_le_of_density
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : Set X}
    (hS : MeasurableSet S) (hμS : μ.real S ≠ 0) (hνS : ν.real S ≠ 0)
    {f w : X → ℝ} (hf : Measurable f) {B : ℝ}
    (hcap : ∀ x, |f x| ≤ B)
    (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    (hν : ν = μ.withDensity (fun x => ENNReal.ofReal (w x)))
    (hwI : Integrable w μ) :
    let D := (∫ x, f x ∂ν) - ∫ x, f x ∂μ
    let C := (∫ x, f x ∂(cond ν S)) - ∫ x, f x ∂(cond μ S)
    |C - D| ≤ ((1 - ν.real S) * |D| + 2 * B * ∫ x in Sᶜ, |w x - 1| ∂μ) / ν.real S := by
  let D := (∫ x, f x ∂ν) - ∫ x, f x ∂μ
  let C := (∫ x, f x ∂(cond ν S)) - ∫ x, f x ∂(cond μ S)
  let m := ∫ x, f x ∂(cond μ S)
  let g (x : X) := (f x - m) * (w x - 1)
  let a := ν.real S
  have ha : 0 < a := lt_of_le_of_ne measureReal_nonneg hνS.symm
  have ha1 : a ≤ 1 := by
    simpa only [probReal_univ] using
      (measureReal_mono (μ := ν) (Set.subset_univ S))
  have hμ₀ : μ S ≠ 0 := fun h => hμS (by simp [measureReal_def, h])
  letI : IsProbabilityMeasure (cond μ S) := cond_isProbabilityMeasure hμ₀
  have hfI {ρ : Measure X} [IsFiniteMeasure ρ] : Integrable f ρ :=
    Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hcap x)
  have hfw : Integrable (fun x => w x * f x) μ := by
    have hH : Integrable (fun x => B * w x) μ := hwI.const_mul B
    refine hH.mono' (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw₀ x), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hcap x) (hw₀ x)
  have hm : |m| ≤ B := by
    refine abs_integral_le_integral_abs.trans ?_
    have h := integral_mono (hfI (ρ := cond μ S)).abs (integrable_const B) hcap
    simpa only [integral_const, probReal_univ, one_smul] using h
  have hgCap : ∀ x, |g x| ≤ 2 * B * |w x - 1| := by
    intro x
    dsimp only [g]
    rw [abs_mul]
    have h := (abs_sub (f x) m).trans (add_le_add (hcap x) hm)
    exact mul_le_mul_of_nonneg_right (h.trans_eq (by ring)) (abs_nonneg _)
  have hTail : |∫ x in Sᶜ, g x ∂μ| ≤ 2 * B * ∫ x in Sᶜ, |w x - 1| ∂μ := by
    have hgw : Integrable (fun x => w x - 1) μ := hwI.sub (integrable_const 1)
    have hH := hgw.abs.const_mul (2 * B)
    have hg : Integrable g μ := hH.mono'
      ((hf.sub_const m).aestronglyMeasurable.mul
        (hw.sub_const 1).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => by
          simpa only [Real.norm_eq_abs] using hgCap x)
    refine abs_integral_le_integral_abs.trans ?_
    have h := integral_mono (μ := μ.restrict Sᶜ) hg.abs.integrableOn hH.integrableOn hgCap
    simpa only [integral_const_mul] using h
  have hId : a * C = D - ∫ x in Sᶜ, g x ∂μ :=
    mass_mul_cond_increment_eq_increment_sub_tail hS hμS hνS hw hw₀ hν hfI hwI hfw
  change |C - D| ≤ _
  apply (le_div_iff₀ ha).mpr
  rw [mul_comm |C - D|, ← abs_of_pos ha, ← abs_mul]
  rw [mul_sub, hId, show D - (∫ x in Sᶜ, g x ∂μ) - a * D =
    (1 - a) * D - ∫ x in Sᶜ, g x ∂μ by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ha1)]
  exact add_le_add_right hTail _

#print axioms abs_cond_increment_sub_increment_le_of_density


/-- A weighted tail is bounded by the square root of its mass and the
global second moment of the weight. -/
theorem setIntegral_abs_le_sqrt_sq_integral_mul_sqrt_mass
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (S : Set X) {f : X → ℝ} (hf : Measurable f)
    (hf₂ : Integrable (fun x => f x ^ 2) μ) :
    (∫ x in S, |f x| ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (μ.real S) := by
  let ρ := μ.restrict S
  have hSq : Integrable (fun x => |f x| ^ 2) ρ := by
    simpa only [sq_abs, ρ, IntegrableOn] using hf₂.integrableOn (s := S)
  have hg : MemLp (fun x => |f x|) 2 ρ :=
    (memLp_two_iff_integrable_sq hf.abs.aestronglyMeasurable).mpr hSq
  have hOne : MemLp (fun _ : X => (1 : ℝ)) 2 ρ := memLp_const _
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two (ae_of_all ρ fun x => abs_nonneg (f x))
    (ae_of_all ρ fun _ => zero_le_one) (by simpa only [ENNReal.ofReal_ofNat] using hg)
    (by simpa only [ENNReal.ofReal_ofNat] using hOne)
  have hcs' : (∫ x in S, |f x| ∂μ) ≤
      Real.sqrt (∫ x in S, f x ^ 2 ∂μ) * Real.sqrt (μ.real S) := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_two, sq_abs, mul_one, one_pow, ρ, setIntegral_const,
      smul_eq_mul] using hcs
  have hI := setIntegral_le_integral (μ := μ) (s := S) hf₂
    (ae_of_all μ fun x => sq_nonneg (f x))
  exact hcs'.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hI) (Real.sqrt_nonneg _))

#print axioms setIntegral_abs_le_sqrt_sq_integral_mul_sqrt_mass

/-- Both common-chart error contributions have linear bounds on the
small-exponent range used in the collar comparison. -/
private theorem wilsonChartComparisonCoefficient_le_of_small
    {D E τ : ℝ} (hD : 0 ≤ D) (hD₁ : D ≤ 1) (hE : 0 ≤ E) (hE₁ : E ≤ 1)
    (hτ : 0 ≤ τ) (hτ₁ : 2 * τ ≤ 1) :
    (Real.exp D - 1) * (Real.exp (2 * τ) * Real.exp E) +
        (Real.exp E - 1) * (4 * (Real.exp E + 4) * τ) ≤
      Real.exp 1 ^ 3 * D + 4 * Real.exp 1 * (Real.exp 1 + 4) * E * τ := by
  have hExp (x : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
      Real.exp x - 1 ≤ x * Real.exp 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    exact (show Real.exp x - 1 ≤ x * Real.exp x by linarith only [h]).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx₁) hx)
  have he : Real.exp E ≤ Real.exp 1 := Real.exp_le_exp.mpr hE₁
  have ht : Real.exp (2 * τ) ≤ Real.exp 1 := Real.exp_le_exp.mpr hτ₁
  have hfirst := mul_le_mul (hExp D hD hD₁)
    (mul_le_mul ht he (Real.exp_nonneg _) (Real.exp_nonneg _))
    (by positivity) (by positivity : 0 ≤ D * Real.exp 1)
  have hsecond := mul_le_mul (hExp E hE hE₁)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right he 4)
      (by norm_num : (0 : ℝ) ≤ 4)) hτ)
    (by positivity) (by positivity : 0 ≤ E * Real.exp 1)
  calc
    _ ≤ D * Real.exp 1 * (Real.exp 1 * Real.exp 1) +
        E * Real.exp 1 * (4 * (4 + Real.exp 1) * τ) :=
      add_le_add hfirst (by simpa only [add_comm (Real.exp E) 4] using hsecond)
    _ = _ := by ring

#print axioms wilsonChartComparisonCoefficient_le_of_small


/-- The exact Wilson common-chart comparison coefficient is bounded by a
multiple of p^4 times the exterior displacement divided by sqrt β, with the
active-coordinate count retained in the constant. -/
theorem wilsonChartComparisonCoefficient_le_displacement
    {β p d s n δ : ℝ} (hβ : 1 ≤ β) (hp : 1 ≤ p)
    (hd : 0 ≤ d) (hs : 0 ≤ s) (hn : 0 ≤ n) (hδ : 0 ≤ δ) :
    let E := 84 * (s^3 * p^3 / Real.sqrt β) * (4 * d * n) +
      6 * n * (s * p / Real.sqrt β)^2
    let D := 96 * d * s^3 * p^2 / Real.sqrt β * δ
    let τ := 16 * d * s^2 * p * δ
    D ≤ 1 → E ≤ 1 → 2 * τ ≤ 1 →
      (Real.exp D - 1) * (Real.exp (2 * τ) * Real.exp E) +
        (Real.exp E - 1) * (4 * (Real.exp E + 4) * τ) ≤
      (96 * Real.exp 1^3 * d * s^3 +
        64 * Real.exp 1 * (Real.exp 1 + 4) * d * s^2 * n * (336 * d * s^3 + 6 * s^2)) *
          (p^4 / Real.sqrt β * δ) := by
  dsimp only
  intro hDs hEs hτs
  let z := Real.sqrt β
  let E := 84 * (s^3 * p^3 / z) * (4 * d * n) + 6 * n * (s * p / z)^2
  let D := 96 * d * s^3 * p^2 / z * δ
  let τ := 16 * d * s^2 * p * δ
  let R := p^4 / z * δ
  let K := n * (336 * d * s^3 + 6 * s^2)
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hz : 1 ≤ z := by
    dsimp [z]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hβ
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hp23 : p^2 ≤ p^3 := by
    simpa only [pow_succ, mul_one] using
      mul_le_mul_of_nonneg_left hp (sq_nonneg p)
  have hp24 : p^2 ≤ p^4 := hp23.trans (by
    simpa only [pow_succ, mul_one] using
      mul_le_mul_of_nonneg_left hp (pow_nonneg hp₀ 3))
  have hRecip : z⁻¹ ≤ 1 := by
    rw [inv_eq_one_div, div_le_iff₀ hz₀, one_mul]
    exact hz
  have hSquare : (s * p / z)^2 ≤ s^2 * (p^3 / z) := by
    have hweak : (s * p / z)^2 ≤ s^2 * (p^2 / z) := by
      calc
        _ = s^2 * (p^2 / z) * z⁻¹ := by ring
        _ ≤ s^2 * (p^2 / z) * 1 := mul_le_mul_of_nonneg_left hRecip (by positivity)
        _ = _ := mul_one _
    exact hweak.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hp23 hz₀.le) (sq_nonneg s))
  have hE : E ≤ K * (p^3 / z) := by
    calc
      _ ≤ 84 * (s^3 * p^3 / z) * (4 * d * n) + 6 * n * (s^2 * (p^3 / z)) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hSquare (show 0 ≤ 6 * n by positivity))
      _ = _ := by dsimp [K]; ring
  have hD : D ≤ (96 * d * s^3) * R := by
    have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp24 hz₀.le)
      (show 0 ≤ 96 * d * s^3 by positivity)
    dsimp [D, R]
    calc
      _ = ((96 * d * s^3) * (p^2 / z)) * δ := by ring
      _ ≤ ((96 * d * s^3) * (p^4 / z)) * δ := mul_le_mul_of_nonneg_right h hδ
      _ = _ := by ring
  have hEt : E * τ ≤ (16 * d * s^2 * K) * R := by
    calc
      _ ≤ (K * (p^3 / z)) * τ := mul_le_mul_of_nonneg_right hE (by dsimp [τ]; positivity)
      _ = _ := by dsimp [τ, R]; ring
  have hSmall := wilsonChartComparisonCoefficient_le_of_small
    (show 0 ≤ D by dsimp [D]; positivity) hDs
    (show 0 ≤ E by dsimp [E]; positivity) hEs
    (show 0 ≤ τ by dsimp [τ]; positivity) hτs
  change _ ≤ _ * R
  apply hSmall.trans
  calc
    _ = Real.exp 1^3 * D + (4 * Real.exp 1 * (Real.exp 1 + 4)) * (E * τ) := by ring
    _ ≤ Real.exp 1^3 * ((96 * d * s^3) * R) +
        (4 * Real.exp 1 * (Real.exp 1 + 4)) * ((16 * d * s^2 * K) * R) :=
      add_le_add (mul_le_mul_of_nonneg_left hD (by positivity))
        (mul_le_mul_of_nonneg_left hEt (by positivity))
    _ = _ := by dsimp [K]; ring

#print axioms wilsonChartComparisonCoefficient_le_displacement

/-- A uniform small-displacement response on an interval extends to the full
interval by equal subdivisions, with the same slope. -/
theorem abs_sub_le_of_uniform_small_interval_steps
    {a b η C : ℝ} (hab : a ≤ b) (hη : 0 < η) (f : ℝ → ℝ)
    (hstep : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |x - y| ≤ η → |f x - f y| ≤ C * |x - y|) :
    |f b - f a| ≤ C * (b - a) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / η)
  have hnPos : 0 < (n : ℝ) := (div_nonneg (sub_nonneg.mpr hab) hη.le).trans_lt hn
  let δ := (b - a) / (n : ℝ)
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hab) hnPos.le
  have hδη : δ ≤ η := by
    apply (div_le_iff₀ hnPos).mpr
    rw [mul_comm]
    exact ((div_lt_iff₀ hη).mp hn).le
  let z (k : ℕ) := a + (k : ℝ) * δ
  have hz₀ : z 0 = a := by simp [z]
  have hzₙ : z n = b := by
    dsimp [z, δ]
    rw [mul_div_cancel₀ _ hnPos.ne']
    ring
  have hz (k : ℕ) (hk : k ≤ n) : z k ∈ Set.Icc a b := by
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ)
    · rw [← hzₙ]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hδ)
  have hInc (k : ℕ) : |z (k + 1) - z k| = δ := by
    rw [show z (k + 1) - z k = δ from by simp only [z, Nat.cast_add, Nat.cast_one]; ring,
      abs_of_nonneg hδ]
  have hAll (k : ℕ) (hk : k ≤ n) : |f (z k) - f a| ≤ C * ((k : ℝ) * δ) := by
    induction k with
    | zero => simp [hz₀]
    | succ k ih =>
      have hk' : k ≤ n := (Nat.le_succ k).trans hk
      have hh := hstep (z (k + 1)) (hz _ hk) (z k) (hz _ hk') ((hInc k).trans_le hδη)
      rw [hInc] at hh
      rw [show f (z (k + 1)) - f a = (f (z (k + 1)) - f (z k)) + (f (z k) - f a) by ring]
      exact (abs_add_le _ _).trans ((add_le_add hh (ih hk')).trans_eq (by
        rw [Nat.cast_succ]
        ring))
  have h := hAll n le_rfl
  rw [hzₙ, show (n : ℝ) * δ = b - a from by dsimp [δ]; rw [mul_div_cancel₀ _ hnPos.ne']] at h
  exact h

#print axioms abs_sub_le_of_uniform_small_interval_steps
/-- The small-step polynomial chart coefficient controls the uniform
slope used to extend the response along an admissible exterior interval. -/
theorem wilsonChartIntervalCoefficient_le_displacement
    {β p d s n η : ℝ} (hβ : 1 ≤ β) (hp : 1 ≤ p)
    (hd : 0 ≤ d) (hs : 0 ≤ s) (hn : 0 ≤ n) (hη : 0 < η) :
    let E := 84 * (s^3 * p^3 / Real.sqrt β) * (4 * d * n) +
      6 * n * (s * p / Real.sqrt β)^2
    let α := 96 * d * s^3 * p^2 / Real.sqrt β
    let T := 16 * d * s^2 * p
    α * η ≤ 1 → E ≤ 1 → 2 * (T * η) ≤ 1 →
    α * Real.exp (α * η) * (Real.exp (2 * (T * η)) * Real.exp E) +
        (Real.exp E - 1) * (4 * (Real.exp E + 4) * T) ≤
      Real.exp 1 *
        (96 * Real.exp 1^3 * d * s^3 +
          64 * Real.exp 1 * (Real.exp 1 + 4) * d * s^2 * n * (336 * d * s^3 + 6 * s^2)) *
        (p^4 / Real.sqrt β) := by
  dsimp only
  intro hD hE hT
  let E := 84 * (s^3 * p^3 / Real.sqrt β) * (4 * d * n) +
    6 * n * (s * p / Real.sqrt β)^2
  let α := 96 * d * s^3 * p^2 / Real.sqrt β
  let T := 16 * d * s^2 * p
  let D := α * η
  let A := Real.exp E
  let P := Real.exp (2 * (T * η)) * A
  let k := 96 * Real.exp 1^3 * d * s^3 +
    64 * Real.exp 1 * (Real.exp 1 + 4) * d * s^2 * n * (336 * d * s^3 + 6 * s^2)
  let R := (A - 1) * (4 * (A + 4) * (T * η))
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hD₀ : 0 ≤ D := by dsimp [D, α]; positivity
  have hE₀ : 0 ≤ E := by dsimp [E]; positivity
  have hR : 0 ≤ R := by
    have hA : 0 ≤ A - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hE₀)
    dsimp only [R]
    exact mul_nonneg hA (by dsimp [A, T]; positivity)
  have hRel : D * Real.exp D ≤ Real.exp 1 * (Real.exp D - 1) := by
    have hAdd := Real.add_one_le_exp D
    have h := mul_le_mul (Real.exp_le_exp.mpr hD)
      (show D ≤ Real.exp D - 1 by linarith only [hAdd]) hD₀ (Real.exp_nonneg 1)
    exact (by rw [mul_comm D]; exact h)
  have hP : 0 ≤ P := by dsimp [P, A]; positivity
  have hSmall := wilsonChartComparisonCoefficient_le_displacement
    hβ hp hd hs hn hη.le hD hE hT
  change (Real.exp D - 1) * P + R ≤ k * (p^4 / Real.sqrt β * η) at hSmall
  change α * Real.exp D * P + (A - 1) * (4 * (A + 4) * T) ≤
    Real.exp 1 * k * (p^4 / Real.sqrt β)
  apply (mul_le_mul_iff_right₀ hη).mp
  calc
    _ = D * Real.exp D * P + R := by dsimp [D, R]; ring
    _ ≤ (Real.exp 1 * (Real.exp D - 1)) * P + Real.exp 1 * R :=
      add_le_add (mul_le_mul_of_nonneg_right hRel hP)
        (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)) hR)
    _ = Real.exp 1 * ((Real.exp D - 1) * P + R) := by ring
    _ ≤ Real.exp 1 * (k * (p^4 / Real.sqrt β * η)) :=
      mul_le_mul_of_nonneg_left hSmall (Real.exp_nonneg _)
    _ = _ := by ring

#print axioms wilsonChartIntervalCoefficient_le_displacement

/-- Coordinate response bounds on hybrid exteriors add over the updated
coordinates. Every intermediate exterior uses a value from an endpoint. -/
theorem abs_sub_le_sum_coordinate_replacements
    {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → ℝ) → ℝ) (e e' w : I → ℝ)
    (h : ∀ i (z : I → ℝ), (∀ k, z k = e k ∨ z k = e' k) → z i = e i →
      |f (Function.update z i (e' i)) - f z| ≤ w i * |e' i - e i|) :
    |f e' - f e| ≤ ∑ i, w i * |e' i - e i| := by
  let z (s : Finset I) (i : I) := if i ∈ s then e' i else e i
  have hz (s : Finset I) (i : I) : z s i = e i ∨ z s i = e' i := by
    by_cases hi : i ∈ s
    · exact Or.inr (if_pos hi)
    · exact Or.inl (if_neg hi)
  have hz₀ : z ∅ = e := by funext k; simp [z]
  have hzAll : z Finset.univ = e' := by funext k; simp [z]
  have hUpdate {s : Finset I} {i : I} : Function.update (z s) i (e' i) = z (insert i s) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [z]
    · simp [z, hk]
  have hBound (s : Finset I) : |f (z s) - f e| ≤ ∑ i ∈ s, w i * |e' i - e i| := by
    induction s using Finset.induction_on with
    | empty => simp only [hz₀, sub_self, abs_zero, Finset.sum_empty, le_rfl]
    | @insert i s hi ih =>
      have hstep := h i (z s) (hz s) (if_neg hi)
      rw [hUpdate] at hstep
      rw [Finset.sum_insert hi, show f (z (insert i s)) - f e =
        (f (z (insert i s)) - f (z s)) + (f (z s) - f e) by ring]
      exact (abs_add_le _ _).trans (add_le_add hstep ih)
  simpa only [hzAll] using hBound Finset.univ

#print axioms abs_sub_le_sum_coordinate_replacements

/-- For two comparable probability laws, the uncapped response is bounded
by the capped response multiplied by the displaced cap mass, plus a tail
term proportional to the measure comparison error. -/
theorem abs_integral_increment_le_cond_increment_add_tail_of_two_sided_measure_le
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : ℝ} (hA : 1 ≤ A)
    (hν : ν ≤ ENNReal.ofReal A • μ) (hμ : μ ≤ ENNReal.ofReal A • ν)
    {S : Set X} (hS : MeasurableSet S) (hμS : μ.real S ≠ 0) (hνS : ν.real S ≠ 0)
    {F : X → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ x, |F x| ≤ B) :
    let D := (∫ x, F x ∂ν) - ∫ x, F x ∂μ
    let C := (∫ x, F x ∂(cond ν S)) - ∫ x, F x ∂(cond μ S)
    |D| ≤ ν.real S * |C| + (A - 1) * (2 * B * μ.real Sᶜ) := by
  let D := (∫ x, F x ∂ν) - ∫ x, F x ∂μ
  let C := (∫ x, F x ∂(cond ν S)) - ∫ x, F x ∂(cond μ S)
  let m := ∫ x, F x ∂(cond μ S)
  let g (x : X) := F x - m
  have hμ₀ : μ S ≠ 0 := fun h => hμS (by simp [measureReal_def, h])
  letI : IsProbabilityMeasure (cond μ S) := cond_isProbabilityMeasure hμ₀
  have hFI {ρ : Measure X} [IsFiniteMeasure ρ] : Integrable F ρ :=
    Integrable.of_bound hF.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hB x)
  have hg {ρ : Measure X} [IsFiniteMeasure ρ] : Integrable g ρ := hFI.sub (integrable_const m)
  have hm : |m| ≤ B := by
    refine abs_integral_le_integral_abs.trans ?_
    have h := integral_mono (hFI (ρ := cond μ S)).abs (integrable_const B) hB
    simpa only [integral_const, probReal_univ, one_smul] using h
  have hMass {ρ : Measure X} (h : ρ.real S ≠ 0) :
      ρ.real S * (∫ x, F x ∂(cond ρ S)) = ∫ x in S, F x ∂ρ := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    change ρ.real S * ((ρ.real S)⁻¹ * ∫ x in S, F x ∂ρ) = _
    rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]
  have hCapped : ν.real S * C = (∫ x in S, g x ∂ν) - ∫ x in S, g x ∂μ := by
    have hSet (ρ : Measure X) [IsFiniteMeasure ρ] :
        (∫ x in S, g x ∂ρ) = (∫ x in S, F x ∂ρ) - ρ.real S * m := by
      calc
        _ = (∫ x in S, F x ∂ρ) - ∫ _ : X in S, m ∂ρ :=
          integral_sub hFI.integrableOn (integrable_const m)
        _ = _ := by rw [setIntegral_const, smul_eq_mul]
    rw [hSet ν, hSet μ, ← hMass hνS, ← hMass hμS]
    change ν.real S * (_ - m) = ν.real S * _ - ν.real S * m - (μ.real S * m - μ.real S * m)
    ring
  have hFull : (∫ x, g x ∂ν) - ∫ x, g x ∂μ = D := by
    have hInt (ρ : Measure X) [IsProbabilityMeasure ρ] :
        (∫ x, g x ∂ρ) = (∫ x, F x ∂ρ) - m := by
      calc
        _ = (∫ x, F x ∂ρ) - ∫ _ : X, m ∂ρ := integral_sub hFI (integrable_const m)
        _ = _ := by rw [integral_const, probReal_univ, one_smul]
    rw [hInt ν, hInt μ]
    dsimp only [D]
    ring
  have hνr : ν.restrict Sᶜ ≤ ENNReal.ofReal A • μ.restrict Sᶜ := by
    rw [← Measure.restrict_smul]
    exact Measure.restrict_mono_measure hν _
  have hμr : μ.restrict Sᶜ ≤ ENNReal.ofReal A • ν.restrict Sᶜ := by
    rw [← Measure.restrict_smul]
    exact Measure.restrict_mono_measure hμ _
  have hTail : |(∫ x in Sᶜ, g x ∂ν) - ∫ x in Sᶜ, g x ∂μ| ≤
      (A - 1) * (2 * B * μ.real Sᶜ) := by
    refine (abs_integral_sub_le_of_two_sided_measure_le hA hνr hμr hg).trans
      (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hA))
    have hBound : ∀ x, |g x| ≤ 2 * B := by
      intro x
      exact ((abs_sub (F x) m).trans (add_le_add (hB x) hm)).trans_eq (by ring)
    have h := integral_mono (μ := μ.restrict Sᶜ) hg.abs (integrable_const (2 * B)) hBound
    simpa only [setIntegral_const, smul_eq_mul, mul_comm (μ.real Sᶜ)] using h
  have hIdentity : D = ν.real S * C + ((∫ x in Sᶜ, g x ∂ν) - ∫ x in Sᶜ, g x ∂μ) := by
    rw [hCapped, ← hFull, ← integral_add_compl hS (hg (ρ := ν)), ← integral_add_compl hS (hg (ρ := μ))]
    ring
  change |D| ≤ _
  rw [hIdentity]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg measureReal_nonneg]
  exact add_le_add le_rfl hTail

#print axioms abs_integral_increment_le_cond_increment_add_tail_of_two_sided_measure_le

/-- Uniform covariance comparison for bounded observables of two laws linked
by a Gaussian comparison bridge. -/
theorem gaussianComparison_covariance_difference_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Ω : Set X} {δ ε : ℝ} (B : GaussianComparisonBridge μ ν Ω δ ε) (hε : ε < 1)
    (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (F G : ℝ) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (bf : ∀ x, |f x| ≤ F) (bg : ∀ x, |g x| ≤ G) :
    |covariance f g μ - covariance f g ν| ≤ 3 * F * G * (bridgeTheta δ ε + 2 * ε) := by
  have hLp (ρ : Measure X) [IsProbabilityMeasure ρ]
      (h : X → ℝ) (hm : Measurable h) (R : ℝ) (hb : ∀ x, |h x| ≤ R) :
      MemLp h 2 ρ := MemLp.of_bound hm.aestronglyMeasurable R
        (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  rw [covariance_eq_sub (hLp μ f hf F bf) (hLp μ g hg G bg),
      covariance_eq_sub (hLp ν f hf F bf) (hLp ν g hg G bg)]
  let κ := bridgeTheta δ ε + 2 * ε
  let mμ := ∫ x, f x ∂μ
  let mν := ∫ x, f x ∂ν
  let nμ := ∫ x, g x ∂μ
  let nν := ∫ x, g x ∂ν
  have hm : |mμ - mν| ≤ F * κ := B.expect_le hε f hf hF bf
  have hn : |nμ - nν| ≤ G * κ := B.expect_le hε g hg hG bg
  have hmν : |mν| ≤ F := by
    change ‖∫ x, f x ∂ν‖ ≤ F
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := f) (C := F)
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using bf x)
  have hnμ : |nμ| ≤ G := by
    change ‖∫ x, g x ∂μ‖ ≤ G
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := G)
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using bg x)
  have hProduct : |mμ * nμ - mν * nν| ≤ 2 * F * G * κ := by
    rw [show mμ * nμ - mν * nν = (mμ - mν) * nμ + mν * (nμ - nν) by ring]
    calc
      _ ≤ |(mμ - mν) * nμ| + |mν * (nμ - nν)| := abs_add_le _ _
      _ = |mμ - mν| * |nμ| + |mν| * |nμ - nν| := by simp only [abs_mul]
      _ ≤ (F * κ) * G + F * (G * κ) :=
        add_le_add (mul_le_mul hm hnμ (abs_nonneg _) (le_trans (abs_nonneg _) hm))
          (mul_le_mul hmν hn (abs_nonneg _) hF)
      _ = _ := by ring
  have hMixed : |(∫ x, f x * g x ∂μ) - ∫ x, f x * g x ∂ν| ≤ F * G * κ :=
    B.expect_le hε (fun x => f x * g x) (hf.mul hg) (mul_nonneg hF hG)
      (fun x => by rw [abs_mul]; exact mul_le_mul (bf x) (bg x) (abs_nonneg _) hF)
  have hSplit :
      ((∫ x, f x * g x ∂μ) - mμ * nμ) - ((∫ x, f x * g x ∂ν) - mν * nν) =
        ((∫ x, f x * g x ∂μ) - ∫ x, f x * g x ∂ν) - (mμ * nμ - mν * nν) := by ring
  change |((∫ x, f x * g x ∂μ) - mμ * nμ) -
    ((∫ x, f x * g x ∂ν) - mν * nν)| ≤ 3 * F * G * κ
  rw [hSplit]
  calc
    _ ≤ |(∫ x, f x * g x ∂μ) - ∫ x, f x * g x ∂ν| + |mμ * nμ - mν * nν| :=
      by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le ((∫ x, f x * g x ∂μ) - ∫ x, f x * g x ∂ν) 0 (mμ * nμ - mν * nν))
    _ ≤ F * G * κ + 2 * F * G * κ := add_le_add hMixed hProduct
    _ = _ := by ring

/-- For tests that vanish off the small-field set, compare expectations using
the reference first absolute moment. -/
theorem integral_difference_le_of_zero_off_small_field {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Ω : Set X} {δ ε : ℝ} (B : GaussianComparisonBridge μ ν Ω δ ε) (hε : ε < 1)
    (F : X → ℝ) (hF : Measurable F) (hFi : Integrable F ν)
    (hOutside : ∀ x ∉ Ω, F x = 0) :
    |(∫ x, F x ∂μ) - ∫ x, F x ∂ν| ≤
      bridgeTheta δ ε * ∫ x, |F x| ∂ν := by
  obtain ⟨_, _, hRatio⟩ := B.ratio_le hε
  let θ := bridgeTheta δ ε
  let D := fun x => (B.w x - 1) * F x
  have hbound (x : X) : |D x| ≤ θ * |F x| := by
    by_cases hx : x ∈ Ω
    · exact (abs_mul (B.w x - 1) (F x)).le.trans
        (mul_le_mul_of_nonneg_right (hRatio x hx) (abs_nonneg _))
    · simp only [D, hOutside x hx, mul_zero, abs_zero, le_refl]
  have hD : Integrable D ν :=
    (hFi.abs.const_mul θ).mono' ((B.w_meas.sub_const 1).mul hF).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hbound x)
  have hwF : Integrable (fun x => B.w x * F x) ν := by
    refine (hD.add hFi).congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp [D]
    ring
  rw [B.density, integral_density ν B.w B.w_meas B.w_nonneg, ← integral_sub hwF hFi]
  have hIntegral : (∫ x, B.w x * F x - F x ∂ν) = ∫ x, D x ∂ν := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by dsimp [D]; ring
  rw [hIntegral]
  calc
    _ ≤ ∫ x, |D x| ∂ν := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν) D
    _ ≤ ∫ x, θ * |F x| ∂ν := integral_mono hD.abs (hFi.abs.const_mul θ) hbound
    _ = _ := integral_const_mul θ _

/-- Covariance comparison for tests supported in the small-field region. The
error is controlled by absolute moments under the reference law. -/
theorem covariance_difference_le_of_zero_off_small_field {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Ω : Set X} {δ ε : ℝ} (B : GaussianComparisonBridge μ ν Ω δ ε) (hε : ε < 1)
    (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfμ : MemLp f 2 μ) (hgμ : MemLp g 2 μ) (hfν : MemLp f 2 ν) (hgν : MemLp g 2 ν)
    (hfOutside : ∀ x ∉ Ω, f x = 0) (hgOutside : ∀ x ∉ Ω, g x = 0) :
    |covariance f g μ - covariance f g ν| ≤ bridgeTheta δ ε *
      ((∫ x, |f x * g x| ∂ν) +
        (2 + bridgeTheta δ ε) * (∫ x, |f x| ∂ν) * (∫ x, |g x| ∂ν)) := by
  let θ := bridgeTheta δ ε
  let A := ∫ x, |f x| ∂ν
  let C := ∫ x, |g x| ∂ν
  let J := ∫ x, |f x * g x| ∂ν
  let mμ := ∫ x, f x ∂μ
  let mν := ∫ x, f x ∂ν
  let nμ := ∫ x, g x ∂μ
  let nν := ∫ x, g x ∂ν
  have hm : |mμ - mν| ≤ θ * A :=
    integral_difference_le_of_zero_off_small_field B hε f hf
      (hfν.integrable (by norm_num)) hfOutside
  have hn : |nμ - nν| ≤ θ * C :=
    integral_difference_le_of_zero_off_small_field B hε g hg
      (hgν.integrable (by norm_num)) hgOutside
  have hmν : |mν| ≤ A := by
    simpa only [mν, A, Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν) f
  have hnν : |nν| ≤ C := by
    simpa only [nν, C, Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν) g
  have hnμ : |nμ| ≤ (1 + θ) * C := calc
    _ = |(nμ - nν) + nν| := by rw [sub_add_cancel]
    _ ≤ |nμ - nν| + |nν| := abs_add_le _ _
    _ ≤ θ * C + C := add_le_add hn hnν
    _ = _ := by ring
  have hProduct : |mμ * nμ - mν * nν| ≤ θ * ((2 + θ) * A * C) := by
    rw [show mμ * nμ - mν * nν = (mμ - mν) * nμ + mν * (nμ - nν) by ring]
    calc
      _ ≤ |(mμ - mν) * nμ| + |mν * (nμ - nν)| := abs_add_le _ _
      _ = |mμ - mν| * |nμ| + |mν| * |nμ - nν| := by simp only [abs_mul]
      _ ≤ (θ * A) * ((1 + θ) * C) + A * (θ * C) :=
        add_le_add (mul_le_mul hm hnμ (abs_nonneg _) ((abs_nonneg _).trans hm))
          (mul_le_mul hmν hn (abs_nonneg _) ((abs_nonneg _).trans hmν))
      _ = _ := by ring
  have hMixed : |(∫ x, f x * g x ∂μ) - ∫ x, f x * g x ∂ν| ≤ θ * J :=
    integral_difference_le_of_zero_off_small_field B hε (fun x => f x * g x)
      (hf.mul hg) (hfν.integrable_mul hgν) (fun x hx => by simp [hfOutside x hx])
  rw [covariance_eq_sub hfμ hgμ, covariance_eq_sub hfν hgν]
  change |((∫ x, f x * g x ∂μ) - mμ * nμ) -
    ((∫ x, f x * g x ∂ν) - mν * nν)| ≤ θ * (J + (2 + θ) * A * C)
  rw [show ∀ a b : ℝ, (a - mμ * nμ) - (b - mν * nν) = (a - b) - (mμ * nμ - mν * nν)
      from fun a b => by ring]
  calc
    _ ≤ |(∫ x, f x * g x ∂μ) - ∫ x, f x * g x ∂ν| + |mμ * nμ - mν * nν| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le ((∫ x, f x * g x ∂μ) - ∫ x, f x * g x ∂ν) (-(mμ * nμ - mν * nν))
    _ ≤ θ * J + θ * ((2 + θ) * A * C) := add_le_add hMixed hProduct
    _ = _ := by ring

/-- Covariance of bounded observables on the exact pinned one-block chart
compared to the same Stage 9 shifted Gaussian. -/
theorem localBridgeE_covariance_difference_le {d s N : ℕ} [NeZero s] [NeZero N]
    (q : Block d N) (β : ℝ) (e : EL d s N q → SU2) {P δ ε : ℝ}
    (H : LocalBridgeE d s N q β e P δ ε) (hε : ε < 1)
    (f g : EuclideanSpace ℝ (FreeIdxB d s N q) → ℝ) (hf : Measurable f) (hg : Measurable g)
    (F G : ℝ) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (bf : ∀ x, |f x| ≤ F) (bg : ∀ x, |g x| ≤ G) :
    |covariance f g (locLawE β q e) - covariance f g (gaussE β q e)| ≤
      3 * F * G * (bridgeTheta δ ε + 2 * ε) := by
  obtain ⟨Hcmp⟩ := H.cmp
  exact gaussianComparison_covariance_difference_le Hcmp hε f g hf hg F G hF hG bf bg

/-- The explicit covariance comparison is available uniformly over all torus
sizes and admitted Stage 9 exteriors at sufficiently large coupling. -/
theorem eventually_wilson_local_covariance_difference_le {d s : ℕ} [NeZero s]
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∀ᶠ β : ℝ in Filter.atTop, ∀ (N : ℕ) [NeZero N] (q : Block d N)
      (e : EL d s N q → SU2), e ∈ ExtSmall β (β ^ (1 / 8 : ℝ)) q →
      ∀ (f g : EuclideanSpace ℝ (FreeIdxB d s N q) → ℝ),
        Measurable f → Measurable g →
        ∀ (F G : ℝ), 0 ≤ F → 0 ≤ G →
          (∀ x, |f x| ≤ F) → (∀ x, |g x| ≤ G) →
          let δ := deltaE d s β (boxScale d s * β ^ (1 / 8 : ℝ))
          let ε := epsE d s β (β ^ (1 / 8 : ℝ))
          |covariance f g (locLawE β q e) - covariance f g (gaussE β q e)| ≤
            3 * F * G * (bridgeTheta δ ε + 2 * ε) := by
  have H := localBridge_uniform hs hd
  filter_upwards [H.1, H.2.2.1.eventually_lt_const zero_lt_one] with β hβ hε
  intro N _ q e he f g hf hg F G hF hG bf bg
  exact localBridgeE_covariance_difference_le q β e (hβ N q e he).1 hε f g hf hg F G hF hG bf bg

/-- The bounded-test comparison coefficient tends to zero with the bridge errors. -/
theorem bridge_comparison_error_tendsto_zero (δ ε : ℝ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun β => bridgeTheta (δ β) (ε β) + 2 * ε β) atTop (𝓝 0) := by
  have hu : Tendsto (fun β => 2 * δ β) atTop (𝓝 ((2 : ℝ) * 0)) := tendsto_const_nhds.mul hδ
  have he : Tendsto (fun β => Real.exp (2 * δ β)) atTop (𝓝 (Real.exp (2 * 0))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hu
  have hl : Tendsto (fun β => 1 - ε β) atTop (𝓝 ((1 : ℝ) - 0)) := tendsto_const_nhds.sub hε
  have hq := he.div hl (by norm_num)
  have ht := hq.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have ht2 := (tendsto_const_nhds (x := (2 : ℝ))).mul hε
  simpa only [bridgeTheta, Pi.div_apply, mul_zero, Real.exp_zero, sub_zero, div_one, sub_self, add_zero] using ht.add ht2

/-- Fixed bounded-observable covariance errors tend to zero uniformly over
ambient torus sizes and the admitted exterior set. -/
theorem eventually_wilson_local_covariance_difference_lt {d s : ℕ} [NeZero s]
    (hs : 2 ≤ s) (hd : 2 ≤ d) (F G tol : ℝ) (hF : 0 ≤ F) (hG : 0 ≤ G) (htol : 0 < tol) :
    ∀ᶠ β : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (q : Block d N)
      (e : EL d s N q → SU2), e ∈ ExtSmall β (β ^ (1 / 8 : ℝ)) q →
      ∀ (f g : EuclideanSpace ℝ (FreeIdxB d s N q) → ℝ),
        Measurable f → Measurable g → (∀ x, |f x| ≤ F) → (∀ x, |g x| ≤ G) →
        |covariance f g (locLawE β q e) - covariance f g (gaussE β q e)| < tol := by
  let δ := fun β : ℝ => deltaE d s β (boxScale d s * β ^ (1 / 8 : ℝ))
  let ε := fun β : ℝ => epsE d s β (β ^ (1 / 8 : ℝ))
  have hCompare := eventually_wilson_local_covariance_difference_le hs hd
  have hErr := bridge_comparison_error_tendsto_zero δ ε (tendsto_deltaE hs hd) (tendsto_epsE hs hd)
  have hScaled : Tendsto (fun β => 3 * F * G * (bridgeTheta (δ β) (ε β) + 2 * ε β))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 3 * F * G)).mul hErr
  filter_upwards [hCompare, hScaled.eventually_lt_const htol] with β hβ hSmall
  intro N _ q e he f g hf hg bf bg
  exact (hβ N q e he f g hf hg F G hF hG bf bg).trans_lt hSmall

/-- The reference chart covariance is the corresponding entry of the exact
Stage 9 reference precision inverse, independently of the exterior mean. -/
theorem gaussian_reference_coordinate_covariance {d s N : ℕ} [NeZero s] [NeZero N]
    (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) (i j : FreeIdxB d s N q) :
    covariance (fun y : EuclideanSpace ℝ (FreeIdxB d s N q) => y.ofLp i)
      (fun y => y.ofLp j) (gaussE β q e) = ((Kq d s N q)⁻¹) i j := by
  classical
  exact covariance_eval_multivariateGaussian (Kq_inv_posDef q).posSemidef i j

/-- The centered chart coordinate, set to zero outside the Stage 9 small-field box. -/
noncomputable def cutoffCenteredCoord {d s N : ℕ} [NeZero s] [NeZero N]
    (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) (P : ℝ) (i : FreeIdxB d s N q) :
    EuclideanSpace ℝ (FreeIdxB d s N q) → ℝ :=
  (boxB q P).indicator fun y => y.ofLp i - mE β q e i

private theorem gaussian_centered_square_integral {d s N : ℕ} [NeZero s] [NeZero N]
    (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) (i : FreeIdxB d s N q) :
    (∫ y, (y.ofLp i - mE β q e i) ^ 2 ∂gaussE β q e) = ((Kq d s N q)⁻¹) i i := by
  classical
  let L : EuclideanSpace ℝ (FreeIdxB d s N q) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hMean : (∫ y, y.ofLp i ∂gaussE β q e) = mE β q e i := by
    change (∫ y, L y ∂gaussE β q e) = _
    letI : IsGaussian (gaussE β q e) := by unfold gaussE; infer_instance
    rw [L.integral_comp_comm IsGaussian.integrable_fun_id, gaussE, integral_id_multivariateGaussian]
    rfl
  have hvar := variance_eval_multivariateGaussian
    (μ := WithLp.toLp 2 (mE β q e)) (Kq_inv_posDef q).posSemidef i
  change variance (fun y : EuclideanSpace ℝ (FreeIdxB d s N q) => y.ofLp i) (gaussE β q e) =
    ((Kq d s N q)⁻¹) i i at hvar
  have hEval : Measurable (fun y : EuclideanSpace ℝ (FreeIdxB d s N q) => y.ofLp i) :=
    L.continuous.measurable
  rwa [variance_eq_integral hEval.aemeasurable, hMean] at hvar

set_option maxHeartbeats 800000 in
/-- The covariance error for the same box-truncated centered coordinates under
the exact chart law and its Gaussian reference. Its coefficient is independent
of the cutoff radius, exterior mean and torus size. -/
theorem local_cutoff_centered_covariance_difference_le {d s N : ℕ} [NeZero s] [NeZero N]
    (hs : 2 ≤ s) (hd : 2 ≤ d) (β : ℝ) (q : Block d N) (e : EL d s N q → SU2)
    {P δ ε : ℝ} (H : LocalBridgeE d s N q β e P δ ε) (hε : ε < 1)
    (i j : FreeIdxB d s N q) :
    let f := cutoffCenteredCoord β q e P i
    let g := cutoffCenteredCoord β q e P j
    let θ := bridgeTheta δ ε
    let M := 1 / coercLoc d s
    |covariance f g (locLawE β q e) - covariance f g (gaussE β q e)| ≤
      θ * (M + (2 + θ) * ((1 + M) / 2) ^ 2) := by
  dsimp only
  obtain ⟨B⟩ := H.cmp
  let θ := bridgeTheta δ ε
  let M := 1 / coercLoc d s
  let μ := locLawE β q e
  let ν := gaussE β q e
  let F := cutoffCenteredCoord β q e P
  have hθ : 0 ≤ θ := by
    obtain ⟨hδ, hε0, _⟩ := B.ratio_le hε
    dsimp [θ, bridgeTheta]
    have hExp : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by positivity)
    rw [sub_nonneg, le_div_iff₀ (sub_pos.mpr hε), one_mul]
    linarith
  have hF (k : FreeIdxB d s N q) : Measurable (F k) :=
    ((EuclideanSpace.proj k).continuous.measurable.sub_const _).indicator
      (measurableSet_boxB q P)
  have hOutside (k : FreeIdxB d s N q) (y : EuclideanSpace ℝ (FreeIdxB d s N q))
      (hy : y ∉ boxB q P) : F k y = 0 := Set.indicator_of_notMem hy _
  have hLp (ρ : Measure (EuclideanSpace ℝ (FreeIdxB d s N q))) [IsProbabilityMeasure ρ]
      (k : FreeIdxB d s N q) : MemLp (F k) 2 ρ := by
    refine MemLp.of_bound (hF k).aestronglyMeasurable (max P 0 + |mE β q e k|) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs]
    by_cases hy : y ∈ boxB q P
    · have heq : F k y = y.ofLp k - mE β q e k := Set.indicator_of_mem hy _
      rw [heq]
      exact (abs_sub _ _).trans (add_le_add ((hy k).trans (le_max_left _ _)) le_rfl)
    · rw [hOutside k y hy, abs_zero]
      positivity
  have hsq (k : FreeIdxB d s N q) : Integrable (fun y => (F k y) ^ 2) ν := by
    change Integrable (F k ^ 2) ν
    rw [pow_two]
    exact (hLp ν k).integrable_mul (hLp ν k)
  have hFull (k : FreeIdxB d s N q) :
      Integrable (fun y : EuclideanSpace ℝ (FreeIdxB d s N q) => (y.ofLp k - mE β q e k) ^ 2) ν := by
    letI : IsGaussian ν := by dsimp [ν, gaussE]; infer_instance
    have h : MemLp (fun y : EuclideanSpace ℝ (FreeIdxB d s N q) => y.ofLp k) 2 ν :=
      IsGaussian.memLp_dual ν (EuclideanSpace.proj k) 2 (by norm_num)
    let Z := (fun y : EuclideanSpace ℝ (FreeIdxB d s N q) => y.ofLp k) - fun _ => mE β q e k
    have hc : MemLp Z 2 ν := h.sub (memLp_const (mE β q e k))
    change Integrable (Z ^ 2) ν
    rw [pow_two]
    exact hc.integrable_mul hc
  have hSecond (k : FreeIdxB d s N q) : (∫ y, (F k y) ^ 2 ∂ν) ≤ M := calc
    _ ≤ ∫ y, (y.ofLp k - mE β q e k) ^ 2 ∂ν := by
      refine integral_mono (hsq k) (hFull k) fun y => ?_
      by_cases hy : y ∈ boxB q P
      · have heq : F k y = y.ofLp k - mE β q e k := Set.indicator_of_mem hy _
        rw [heq]
      · rw [hOutside k y hy, zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
    _ = ((Kq d s N q)⁻¹) k k := gaussian_centered_square_integral β q e k
    _ ≤ M := Kq_inv_diag_le hs hd q k
  have hFirst (k : FreeIdxB d s N q) : (∫ y, |F k y| ∂ν) ≤ (1 + M) / 2 := calc
    _ ≤ ∫ y, (1 + (F k y) ^ 2) / 2 ∂ν := by
      refine integral_mono ((hLp ν k).integrable (by norm_num)).abs
        (((integrable_const 1).add (hsq k)).div_const 2) fun y => ?_
      nlinarith [sq_nonneg (|F k y| - 1), sq_abs (F k y)]
    _ = (1 + ∫ y, (F k y) ^ 2 ∂ν) / 2 := by
      rw [integral_div, integral_add (integrable_const _) (hsq k), integral_const]
      simp
    _ ≤ _ := by linarith [hSecond k]
  have hMixed : (∫ y, |F i y * F j y| ∂ν) ≤ M := calc
    _ ≤ ∫ y, ((F i y) ^ 2 + (F j y) ^ 2) / 2 ∂ν := by
      refine integral_mono ((hLp ν i).integrable_mul (hLp ν j)).abs
        (((hsq i).add (hsq j)).div_const 2) fun y => ?_
      rw [abs_mul]
      nlinarith [sq_nonneg (|F i y| - |F j y|), sq_abs (F i y), sq_abs (F j y)]
    _ = ((∫ y, (F i y) ^ 2 ∂ν) + ∫ y, (F j y) ^ 2 ∂ν) / 2 := by
      rw [integral_div, integral_add (hsq i) (hsq j)]
    _ ≤ _ := by linarith [hSecond i, hSecond j]
  refine (covariance_difference_le_of_zero_off_small_field B hε (F i) (F j) (hF i) (hF j)
    (hLp μ i) (hLp μ j) (hLp ν i) (hLp ν j) (hOutside i) (hOutside j)).trans ?_
  have hAbs (k : FreeIdxB d s N q) : 0 ≤ ∫ y, |F k y| ∂ν :=
    integral_nonneg fun _ => abs_nonneg _
  apply mul_le_mul_of_nonneg_left _ hθ
  apply add_le_add hMixed
  rw [pow_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hFirst i) (hFirst j) (hAbs j) ((hAbs i).trans (hFirst i))) (by linarith)

/-- The covariance error for the same centered cutoff tests tends to zero
uniformly over admitted exteriors, lattice volumes and coordinate indices. -/
theorem eventually_local_cutoff_centered_covariance_difference_lt {d s : ℕ} [NeZero s]
    (hs : 2 ≤ s) (hd : 2 ≤ d) {tol : ℝ} (htol : 0 < tol) :
    ∀ᶠ β : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (q : Block d N)
      (e : EL d s N q → SU2), e ∈ ExtSmall β (β ^ (1 / 8 : ℝ)) q →
      ∀ (i j : FreeIdxB d s N q),
        let P := boxScale d s * β ^ (1 / 8 : ℝ)
        let f := cutoffCenteredCoord β q e P i
        let g := cutoffCenteredCoord β q e P j
        |covariance f g (locLawE β q e) - covariance f g (gaussE β q e)| < tol := by
  let P := fun β : ℝ => boxScale d s * β ^ (1 / 8 : ℝ)
  let δ := fun β : ℝ => deltaE d s β (P β)
  let ε := fun β : ℝ => epsE d s β (β ^ (1 / 8 : ℝ))
  let θ := fun β : ℝ => bridgeTheta (δ β) (ε β)
  let M := 1 / coercLoc d s
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_epsE hs hd
  have hErr := bridge_comparison_error_tendsto_zero δ ε (tendsto_deltaE hs hd) hε
  have hθ : Tendsto θ atTop (𝓝 0) := by
    have htail : Tendsto (fun β => 2 * ε β) atTop (𝓝 0) := by
      simpa only [mul_zero] using hε.const_mul (2 : ℝ)
    simpa only [add_sub_cancel_right, sub_self, θ] using hErr.sub htail
  have hPoly : Continuous (fun x : ℝ => x * (M + (2 + x) * ((1 + M) / 2) ^ 2)) := by
    fun_prop
  have hSmall : ∀ᶠ β : ℝ in atTop, θ β * (M + (2 + θ β) * ((1 + M) / 2) ^ 2) < tol := by
    have h := hPoly.continuousAt.tendsto.comp hθ
    simp only [zero_mul] at h
    exact h.eventually_lt_const htol
  filter_upwards [(localBridge_uniform hs hd).1, hε.eventually_lt_const zero_lt_one, hSmall]
    with β hβ hεβ htolβ
  intro N _ q e he i j
  exact (local_cutoff_centered_covariance_difference_le hs hd β q e (hβ N q e he).1 hεβ i j).trans_lt htolβ

private theorem gaussian_centered_coordinate_map {d s N : ℕ} [NeZero s] [NeZero N]
    (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) (i : FreeIdxB d s N q) :
    (gaussE β q e).map
      (fun y : EuclideanSpace ℝ (FreeIdxB d s N q) => y.ofLp i - mE β q e i) =
      gaussianReal 0 (((Kq d s N q)⁻¹) i i).toNNReal := by
  classical
  have h := measurePreserving_eval_multivariateGaussian
    (μ := WithLp.toLp 2 (mE β q e)) (Kq_inv_posDef q).posSemidef (i := i)
  have hMap := h.map_eq
  change (gaussE β q e).map
    (fun y : EuclideanSpace ℝ (FreeIdxB d s N q) => y.ofLp i) =
    gaussianReal (mE β q e i) (((Kq d s N q)⁻¹) i i).toNNReal at hMap
  have hEval : Measurable (fun y : EuclideanSpace ℝ (FreeIdxB d s N q) => y.ofLp i) :=
    (EuclideanSpace.proj i).continuous.measurable
  have hSub : Measurable (fun x : ℝ => x - mE β q e i) := measurable_id.sub_const _
  rw [show (fun y : EuclideanSpace ℝ (FreeIdxB d s N q) => y.ofLp i - mE β q e i) =
      (· - mE β q e i) ∘ (fun y => y.ofLp i) from rfl,
    ← Measure.map_map hSub hEval, hMap, gaussianReal_map_sub_const, sub_self]

/-- The centered Gaussian fourth moment is controlled uniformly by the Stage 9
coercivity constant and the fourth moment of a fixed standard normal. -/
theorem gaussian_centered_coordinate_fourth_le {d s N : ℕ} [NeZero s] [NeZero N]
    (hs : 2 ≤ s) (hd : 2 ≤ d) (β : ℝ) (q : Block d N) (e : EL d s N q → SU2)
    (i : FreeIdxB d s N q) :
    (∫ y, (y.ofLp i - mE β q e i) ^ 4 ∂gaussE β q e) ≤
      (1 / coercLoc d s) ^ 2 * ∫ x, x ^ 4 ∂gaussianReal 0 1 := by
  let a := ((Kq d s N q)⁻¹) i i
  let r := Real.sqrt a
  have ha0 : 0 ≤ a := (Kq_inv_posDef q).posSemidef.diag_nonneg (i := i)
  have har : r ^ 2 = a := Real.sq_sqrt ha0
  have hScale : (gaussianReal 0 1).map (r * ·) = gaussianReal 0 a.toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact har.trans (Real.coe_toNNReal a ha0).symm
  have hF : Measurable
      (fun y : EuclideanSpace ℝ (FreeIdxB d s N q) => y.ofLp i - mE β q e i) :=
    (EuclideanSpace.proj i).continuous.measurable.sub_const _
  have hPow : Measurable (fun x : ℝ => x ^ 4) := measurable_id.pow_const 4
  rw [← integral_map hF.aemeasurable hPow.aestronglyMeasurable,
    gaussian_centered_coordinate_map, ← hScale]
  have hm : Measurable (fun x : ℝ => r * x) := measurable_const.mul measurable_id
  rw [integral_map hm.aemeasurable hPow.aestronglyMeasurable]
  simp only [mul_pow, integral_const_mul, show r ^ 4 = a ^ 2 by rw [← har]; ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 (Kq_inv_diag_le hs hd q i) 2)
    (integral_nonneg fun x => by positivity)

private theorem centered_cutoff_covariance_tail {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {Ω : Set X} (hΩ : MeasurableSet Ω)
    (f g : X → ℝ) (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hfm : (∫ x, f x ∂ν) = 0) (hgm : (∫ x, g x ∂ν) = 0) :
    |covariance (Ω.indicator f) (Ω.indicator g) ν - covariance f g ν| ≤
      (∫ x in Ωᶜ, |f x * g x| ∂ν) + (∫ x in Ωᶜ, |f x| ∂ν) * (∫ x in Ωᶜ, |g x| ∂ν) := by
  have hfi := hf.integrable (by norm_num)
  have hgi := hg.integrable (by norm_num)
  have hfg : Integrable (fun x => f x * g x) ν := hf.integrable_mul hg
  have hprod : Ω.indicator f * Ω.indicator g =
      Ω.indicator (fun x => f x * g x) := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [Set.indicator, hx]
  rw [covariance_eq_sub (hf.indicator hΩ) (hg.indicator hΩ), covariance_eq_sub hf hg,
    hfm, hgm, mul_zero, sub_zero, hprod, integral_indicator hΩ, integral_indicator hΩ,
    integral_indicator hΩ]
  simp only [Pi.mul_apply]
  have hff := integral_add_compl hΩ hfi
  have hgg := integral_add_compl hΩ hgi
  have hmix := integral_add_compl hΩ hfg
  rw [hfm] at hff
  rw [hgm] at hgg
  rw [← hmix]
  have hfl : (∫ x in Ω, f x ∂ν) = -(∫ x in Ωᶜ, f x ∂ν) := by linarith
  have hgl : (∫ x in Ω, g x ∂ν) = -(∫ x in Ωᶜ, g x ∂ν) := by linarith
  rw [hfl, hgl, neg_mul_neg]
  have hTriangle (a b c d : ℝ) : |(a - b * c) - (a + d)| ≤ |d| + |b| * |c| := by
    rw [show (a - b * c) - (a + d) = -(d + b * c) by ring, abs_neg, ← abs_mul]
    exact abs_add_le d (b * c)
  refine (hTriangle _ _ _ _).trans (add_le_add ?_ ?_)
  · simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := ν.restrict Ωᶜ) (fun x => f x * g x)
  · have hF : |∫ x in Ωᶜ, f x ∂ν| ≤ ∫ x in Ωᶜ, |f x| ∂ν := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν.restrict Ωᶜ) f
    have hG : |∫ x in Ωᶜ, g x ∂ν| ≤ ∫ x in Ωᶜ, |g x| ∂ν := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν.restrict Ωᶜ) g
    exact mul_le_mul hF hG (abs_nonneg _) ((abs_nonneg _).trans hF)

private theorem square_tail_le {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {S : Set X} (hS : MeasurableSet S)
    (f : X → ℝ) (h2 : Integrable (fun x => f x ^ 2) ν) (h4 : Integrable (fun x => f x ^ 4) ν)
    {η : ℝ} (hη : 0 < η) :
    (∫ x in S, f x ^ 2 ∂ν) ≤ η * (∫ x, f x ^ 4 ∂ν) + (ν S).toReal / (4 * η) := by
  have hBound (x : X) : f x ^ 2 ≤ η * f x ^ 4 + 1 / (4 * η) := by
    have hden : 0 < 4 * η := by positivity
    have hY : (f x ^ 2 - η * f x ^ 4) * (4 * η) ≤ 1 := by
      nlinarith only [sq_nonneg (2 * η * f x ^ 2 - 1)]
    linarith [(le_div_iff₀ hden).mpr hY]
  calc
    _ ≤ ∫ x in S, η * f x ^ 4 + 1 / (4 * η) ∂ν :=
      setIntegral_mono_on h2.integrableOn ((h4.const_mul η).add (integrable_const _)).integrableOn
        hS fun x _ => hBound x
    _ = η * (∫ x in S, f x ^ 4 ∂ν) + (ν S).toReal / (4 * η) := by
      rw [integral_add (h4.const_mul η).integrableOn (integrable_const _), integral_const_mul,
        setIntegral_const, smul_eq_mul, Measure.real]
      ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (setIntegral_le_integral h4 (Filter.Eventually.of_forall fun x =>
        by positivity)) hη.le) le_rfl

set_option maxHeartbeats 800000 in
/-- Quantifies the cost of the common cutoff on the Gaussian side in terms of
the excluded reference mass and a uniform fourth-moment bound. -/
theorem gaussian_cutoff_centered_covariance_difference_le {d s N : ℕ} [NeZero s] [NeZero N]
    (hs : 2 ≤ s) (hd : 2 ≤ d) (β : ℝ) (q : Block d N) (e : EL d s N q → SU2)
    (P : ℝ) (i j : FreeIdxB d s N q) {η : ℝ} (hη : 0 < η) :
    let ν := gaussE β q e
    let p := (ν (boxB q P)ᶜ).toReal
    let Q := (1 / coercLoc d s) ^ 2 * ∫ x, x ^ 4 ∂gaussianReal 0 1
    let U := η * Q + p / (4 * η)
    |covariance (cutoffCenteredCoord β q e P i) (cutoffCenteredCoord β q e P j) ν -
      ((Kq d s N q)⁻¹) i j| ≤ U + ((p + U) / 2) ^ 2 := by
  dsimp only
  let ν := gaussE β q e
  let Ω := boxB (s := s) q P
  let p := (ν Ωᶜ).toReal
  let Q := (1 / coercLoc d s) ^ 2 * ∫ x, x ^ 4 ∂gaussianReal 0 1
  let U := η * Q + p / (4 * η)
  let E := EuclideanSpace ℝ (FreeIdxB d s N q)
  let Z (k : FreeIdxB d s N q) : E → ℝ := fun y => y.ofLp k - mE β q e k
  letI : IsGaussian ν := by dsimp [ν, gaussE]; infer_instance
  have hΩ : MeasurableSet Ω := measurableSet_boxB (s := s) q P
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  have hLp (k : FreeIdxB d s N q) (r : ℝ≥0∞) (hr : r ≠ ⊤) : MemLp (Z k) r ν := by
    have h := IsGaussian.memLp_dual ν (EuclideanSpace.proj k) r hr
    exact h.sub (memLp_const (mE β q e k))
  have hL2 (k : FreeIdxB d s N q) : MemLp (Z k) 2 ν := hLp k 2 (by norm_num)
  have hZ (k : FreeIdxB d s N q) : Integrable (Z k) ν := (hL2 k).integrable (by norm_num)
  have hF2 (k : FreeIdxB d s N q) : Integrable (fun y => Z k y ^ 2) ν := by
    change Integrable (Z k ^ 2) ν
    rw [pow_two]
    exact (hL2 k).integrable_mul (hL2 k)
  have hF4 (k : FreeIdxB d s N q) : Integrable (fun y => Z k y ^ 4) ν := by
    refine ((hLp k 4 (by norm_num)).integrable_norm_pow' (p := 4)).congr ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ Z k y ^ 4)]
  have hMean (k : FreeIdxB d s N q) : (∫ y, Z k y ∂ν) = 0 := by
    have hMeas : Measurable (Z k) := (EuclideanSpace.proj k).continuous.measurable.sub_const _
    calc
      _ = ∫ x : ℝ, x ∂ν.map (Z k) := (integral_map hMeas.aemeasurable
        measurable_id.aestronglyMeasurable).symm
      _ = _ := by rw [gaussian_centered_coordinate_map, integral_id_gaussianReal]
  have hSq (k : FreeIdxB d s N q) : (∫ y in Ωᶜ, (Z k y) ^ 2 ∂ν) ≤ U :=
    (square_tail_le ν hΩ.compl (Z k) (hF2 k) (hF4 k) hη).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (gaussian_centered_coordinate_fourth_le hs hd β q e k) hη.le) le_rfl)
  have hFirst (k : FreeIdxB d s N q) : (∫ y in Ωᶜ, |Z k y| ∂ν) ≤ (p + U) / 2 := calc
    _ ≤ ∫ y in Ωᶜ, (1 + (Z k y) ^ 2) / 2 ∂ν := by
      refine setIntegral_mono_on (hZ k).abs.integrableOn
        (((integrable_const 1).add (hF2 k)).div_const 2).integrableOn hΩ.compl fun y _ => ?_
      nlinarith [sq_nonneg (|Z k y| - 1), sq_abs (Z k y)]
    _ = (p + (∫ y in Ωᶜ, (Z k y) ^ 2 ∂ν)) / 2 := by
      rw [integral_div, integral_add (integrable_const _) (hF2 k).integrableOn,
        setIntegral_const, smul_eq_mul, Measure.real, mul_one]
    _ ≤ _ := by linarith [hSq k]
  have hMixed : (∫ y in Ωᶜ, |Z i y * Z j y| ∂ν) ≤ U := calc
    _ ≤ ∫ y in Ωᶜ, ((Z i y) ^ 2 + (Z j y) ^ 2) / 2 ∂ν := by
      refine setIntegral_mono_on ((hL2 i).integrable_mul (hL2 j)).abs.integrableOn
        (((hF2 i).add (hF2 j)).div_const 2).integrableOn hΩ.compl fun y _ => ?_
      rw [abs_mul]
      nlinarith [sq_nonneg (|Z i y| - |Z j y|), sq_abs (Z i y), sq_abs (Z j y)]
    _ = ((∫ y in Ωᶜ, (Z i y) ^ 2 ∂ν) + ∫ y in Ωᶜ, (Z j y) ^ 2 ∂ν) / 2 := by
      rw [integral_div, integral_add (hF2 i).integrableOn (hF2 j).integrableOn]
    _ ≤ _ := by linarith [hSq i, hSq j]
  have hRef : covariance (Z i) (Z j) ν = ((Kq d s N q)⁻¹) i j := by
    have hRaw (k : FreeIdxB d s N q) :
        Integrable (fun y : E => y.ofLp k) ν := by
      have h : MemLp (fun y : E => y.ofLp k) 2 ν :=
        IsGaussian.memLp_dual ν (EuclideanSpace.proj k) 2 (by norm_num)
      exact h.integrable (by norm_num)
    change covariance (fun y : E => y.ofLp i - mE β q e i)
      (fun y : E => y.ofLp j - mE β q e j) ν = _
    rw [covariance_sub_const_left (hRaw i), covariance_sub_const_right (hRaw j)]
    exact gaussian_reference_coordinate_covariance β q e i j
  rw [← hRef]
  refine (centered_cutoff_covariance_tail ν hΩ (Z i) (Z j) (hL2 i) (hL2 j)
    (hMean i) (hMean j)).trans (add_le_add hMixed ?_)
  rw [pow_two]
  have hNonneg (k : FreeIdxB d s N q) : 0 ≤ ∫ y in Ωᶜ, |Z k y| ∂ν :=
    integral_nonneg fun _ => abs_nonneg _
  exact mul_le_mul (hFirst i) (hFirst j) (hNonneg j) ((hNonneg i).trans (hFirst i))

/-- The centered, box-truncated exact Wilson chart covariance converges to
the untruncated Gaussian inverse-precision entry uniformly on the Stage 9
small-field exterior set, over torus sizes and coordinate indices. -/
theorem eventually_wilson_cutoff_covariance_inv_precision_lt {d s : ℕ} [NeZero s]
    (hs : 2 ≤ s) (hd : 2 ≤ d) {tol : ℝ} (htol : 0 < tol) :
    ∀ᶠ β : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (q : Block d N)
      (e : EL d s N q → SU2), e ∈ ExtSmall β (β ^ (1 / 8 : ℝ)) q →
      ∀ (i j : FreeIdxB d s N q),
        let P := boxScale d s * β ^ (1 / 8 : ℝ)
        let f := cutoffCenteredCoord β q e P i
        let g := cutoffCenteredCoord β q e P j
        |covariance f g (locLawE β q e) - ((Kq d s N q)⁻¹) i j| < tol := by
  let Q := (1 / coercLoc d s) ^ 2 * ∫ x, x ^ 4 ∂gaussianReal 0 1
  let r := min 1 (tol / 4)
  let η := r / (4 * (1 + Q))
  have hQ : 0 ≤ Q := mul_nonneg (sq_nonneg _) (integral_nonneg fun x => by positivity)
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrtol : r ≤ tol / 4 := min_le_right _ _
  have hη : 0 < η := div_pos hr (by positivity)
  have hηQ : η * Q ≤ r / 4 := by
    dsimp only [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 * (1 + Q))]
    linarith
  let ε := fun β : ℝ => epsE d s β (β ^ (1 / 8 : ℝ))
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_epsE hs hd
  filter_upwards [eventually_local_cutoff_centered_covariance_difference_lt hs hd
      (show 0 < tol / 2 by positivity), (localBridge_uniform hs hd).1,
      hε.eventually_lt_const (lt_min (show 0 < r / 4 by positivity) (mul_pos hr hη))]
    with β hCmp hBridge hSmall
  intro N _ q e he i j
  let P := boxScale d s * β ^ (1 / 8 : ℝ)
  let f := cutoffCenteredCoord β q e P i
  let g := cutoffCenteredCoord β q e P j
  let ν := gaussE β q e
  let p := (ν (boxB q P)ᶜ).toReal
  let U := η * Q + p / (4 * η)
  obtain ⟨B⟩ := (hBridge N q e he).1.cmp
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ r / 4 := B.large_field_ν.trans (hSmall.le.trans (min_le_left _ _))
  have hp2 : p ≤ r * η := B.large_field_ν.trans (hSmall.le.trans (min_le_right _ _))
  have hpdiv : p / (4 * η) ≤ r / 4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hU0 : 0 ≤ U := by dsimp only [U]; positivity
  have hU : U ≤ r / 2 := by dsimp only [U]; linarith
  have hsum : (p + U) / 2 ≤ r / 2 := by linarith
  have hsq : ((p + U) / 2) ^ 2 ≤ r / 4 := by
    calc
      _ ≤ (r / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
      _ ≤ _ := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hTail := gaussian_cutoff_centered_covariance_difference_le hs hd β q e P i j hη
  change |covariance f g ν - ((Kq d s N q)⁻¹) i j| ≤ U + ((p + U) / 2) ^ 2 at hTail
  change |covariance f g (locLawE β q e) - ((Kq d s N q)⁻¹) i j| < tol
  have hSplit := abs_sub_le (covariance f g (locLawE β q e)) (covariance f g ν)
    (((Kq d s N q)⁻¹) i j)
  have hc := hCmp N q e he i j
  change |covariance f g (locLawE β q e) - covariance f g ν| < tol / 2 at hc
  linarith

set_option maxHeartbeats 700000 in
/-- The exact expectation of the centered cutoff coordinate is controlled by
the small-field density error and the Gaussian first-moment tail. -/
theorem local_cutoff_centered_mean_le {d s N : ℕ} [NeZero s] [NeZero N]
    (hs : 2 ≤ s) (hd : 2 ≤ d) (β : ℝ) (q : Block d N) (e : EL d s N q → SU2)
    {P δ ε : ℝ} (H : LocalBridgeE d s N q β e P δ ε) (hε : ε < 1)
    (i : FreeIdxB d s N q) {η : ℝ} (hη : 0 < η) :
    let M := 1 / coercLoc d s
    |∫ y, cutoffCenteredCoord β q e P i y ∂locLawE β q e| ≤
      bridgeTheta δ ε * ((1 + M) / 2) + η * M + ε / (4 * η) := by
  dsimp only
  obtain ⟨B⟩ := H.cmp
  let ν := gaussE β q e
  let μ := locLawE β q e
  let M := 1 / coercLoc d s
  let θ := bridgeTheta δ ε
  let Ω := boxB (s := s) q P
  let Z : EuclideanSpace ℝ (FreeIdxB d s N q) → ℝ := fun y => y.ofLp i - mE β q e i
  let F := cutoffCenteredCoord β q e P i
  letI : IsGaussian ν := by dsimp [ν, gaussE]; infer_instance
  have hZmeas : Measurable Z := (EuclideanSpace.proj i).continuous.measurable.sub_const _
  have hΩ : MeasurableSet Ω := measurableSet_boxB (s := s) q P
  have hLp : MemLp Z 2 ν := by
    have h := IsGaussian.memLp_dual ν (EuclideanSpace.proj i) 2 (by norm_num)
    exact h.sub (memLp_const (mE β q e i))
  have hZ : Integrable Z ν := hLp.integrable (by norm_num)
  have hZ2 : Integrable (fun y => Z y ^ 2) ν := by
    change Integrable (Z ^ 2) ν
    rw [pow_two]
    exact hLp.integrable_mul hLp
  have hM : (∫ y, Z y ^ 2 ∂ν) ≤ M := by
    rw [show (∫ y, Z y ^ 2 ∂ν) = _ from gaussian_centered_square_integral β q e i]
    exact Kq_inv_diag_le hs hd q i
  have hMean : (∫ y, Z y ∂ν) = 0 := calc
    _ = ∫ x : ℝ, x ∂ν.map Z :=
      (integral_map hZmeas.aemeasurable measurable_id.aestronglyMeasurable).symm
    _ = _ := by rw [gaussian_centered_coordinate_map, integral_id_gaussianReal]
  have hF : F = Ω.indicator Z := rfl
  have hAbsFirst : (∫ y, |F y| ∂ν) ≤ (1 + M) / 2 := calc
    _ ≤ ∫ y, (1 + Z y ^ 2) / 2 ∂ν := by
      refine integral_mono ((hZ.indicator hΩ).abs)
        (((integrable_const 1).add hZ2).div_const 2) fun y => ?_
      rw [hF]
      by_cases hy : y ∈ Ω
      · rw [Set.indicator_of_mem hy]
        nlinarith [sq_nonneg (|Z y| - 1), sq_abs (Z y)]
      · rw [Set.indicator_of_notMem hy, abs_zero]
        positivity
    _ = (1 + ∫ y, Z y ^ 2 ∂ν) / 2 := by
      rw [integral_div, integral_add (integrable_const _) hZ2, integral_const]
      simp
    _ ≤ _ := by linarith
  have hθ : 0 ≤ θ := by
    obtain ⟨hδ, hε0, _⟩ := B.ratio_le hε
    dsimp [θ, bridgeTheta]
    have hExp : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by positivity)
    rw [sub_nonneg, le_div_iff₀ (sub_pos.mpr hε), one_mul]
    linarith
  have hCompare : |(∫ y, F y ∂μ) - ∫ y, F y ∂ν| ≤ θ * ((1 + M) / 2) :=
    (integral_difference_le_of_zero_off_small_field B hε F (hZmeas.indicator hΩ)
      (hZ.indicator hΩ) (fun _ hy => Set.indicator_of_notMem hy _)).trans
      (mul_le_mul_of_nonneg_left hAbsFirst hθ)
  have hTail : (∫ y in Ωᶜ, |Z y| ∂ν) ≤ η * M + ε / (4 * η) := calc
    _ ≤ ∫ y in Ωᶜ, η * Z y ^ 2 + 1 / (4 * η) ∂ν := by
      refine setIntegral_mono_on hZ.abs.integrableOn
        ((hZ2.const_mul η).add (integrable_const _)).integrableOn hΩ.compl fun y _ => ?_
      have hy : (|Z y| - η * Z y ^ 2) * (4 * η) ≤ 1 := by
        rw [← sq_abs (Z y)]
        nlinarith only [sq_nonneg (2 * η * |Z y| - 1)]
      linarith [(le_div_iff₀ (show 0 < 4 * η by positivity)).mpr hy]
    _ = η * (∫ y in Ωᶜ, Z y ^ 2 ∂ν) + (ν Ωᶜ).toReal / (4 * η) := by
      rw [integral_add (hZ2.const_mul η).integrableOn (integrable_const _), integral_const_mul,
        setIntegral_const, smul_eq_mul, Measure.real]
      ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left ((setIntegral_le_integral hZ2
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans hM) hη.le)
      (div_le_div_of_nonneg_right B.large_field_ν (by positivity))
  have hGaussian : |∫ y, F y ∂ν| ≤ η * M + ε / (4 * η) := by
    have hSplit := integral_add_compl hΩ hZ
    rw [hMean] at hSplit
    have hBox : (∫ y in Ω, Z y ∂ν) = -(∫ y in Ωᶜ, Z y ∂ν) := by linarith
    rw [hF, integral_indicator hΩ, hBox, abs_neg]
    refine le_trans ?_ hTail
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν.restrict Ωᶜ) Z
  have hTri : |∫ y, F y ∂μ| ≤ |(∫ y, F y ∂μ) - ∫ y, F y ∂ν| + |∫ y, F y ∂ν| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (∫ y, F y ∂μ) (∫ y, F y ∂ν) 0
  linarith

/-- The two coupling-dependent errors in the cutoff mean bound tend to zero
with a fixed tail inequality parameter. -/
theorem cutoff_mean_comparison_error_tendsto_zero {d s : ℕ}
    (hs : 2 ≤ s) (hd : 2 ≤ d) (η : ℝ) :
    let δ := fun β : ℝ => deltaE d s β (boxScale d s * β ^ (1 / 8 : ℝ))
    let ε := fun β : ℝ => epsE d s β (β ^ (1 / 8 : ℝ))
    Tendsto (fun β => bridgeTheta (δ β) (ε β) * ((1 + 1 / coercLoc d s) / 2) +
      ε β / (4 * η)) atTop (𝓝 0) := by
  dsimp only
  let δ := fun β : ℝ => deltaE d s β (boxScale d s * β ^ (1 / 8 : ℝ))
  let ε := fun β : ℝ => epsE d s β (β ^ (1 / 8 : ℝ))
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_epsE hs hd
  have hErr := bridge_comparison_error_tendsto_zero δ ε (tendsto_deltaE hs hd) hε
  have hTail : Tendsto (fun β => 2 * ε β) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε.const_mul (2 : ℝ)
  have hθ : Tendsto (fun β => bridgeTheta (δ β) (ε β)) atTop (𝓝 0) := by
    simpa only [add_sub_cancel_right, sub_self] using hErr.sub hTail
  have hA := hθ.mul (tendsto_const_nhds (x := (1 + 1 / coercLoc d s) / 2))
  have hB := hε.mul (tendsto_const_nhds (x := (4 * η)⁻¹))
  simpa only [δ, ε, zero_mul, add_zero, div_eq_mul_inv] using hA.add hB

#print axioms local_cutoff_centered_mean_le

#print axioms eventually_wilson_cutoff_covariance_inv_precision_lt

#print axioms gaussian_cutoff_centered_covariance_difference_le

#print axioms gaussian_centered_coordinate_fourth_le
#print axioms eventually_local_cutoff_centered_covariance_difference_lt

#print axioms local_cutoff_centered_covariance_difference_le
#print axioms covariance_difference_le_of_zero_off_small_field
#print axioms integral_difference_le_of_zero_off_small_field
#print axioms gaussian_reference_coordinate_covariance

#print axioms eventually_wilson_local_covariance_difference_lt

#print axioms eventually_wilson_local_covariance_difference_le
#print axioms localBridgeE_covariance_difference_le

end MathIR.YM.BalabanStage9CovarianceComparison
