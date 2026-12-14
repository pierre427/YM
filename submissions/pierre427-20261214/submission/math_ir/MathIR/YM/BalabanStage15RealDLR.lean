/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanStage15Extension
import Mathlib.Probability.Moments.Covariance

/-! # Bounded real expectations in the exact regional Wilson specification -/

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage15RealDLR

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanStage15
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2WilsonMeasureAndGauge

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-- A real observable of a single block has a measurable one-block
conditional mean as a function of the exact exterior. -/
theorem measurable_integral_specKV (β : ℝ) (v : Block d N × Fin d → SU2)
    (q : Block d N) (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) :
    Measurable fun e => ∫ a, f a ∂specKV β v q e := by
  let w := fun z : (BL d s N q → SU2) × (EL d s N q → SU2) =>
    boltz β (mergeV v q z.1 z.2)
  have hw : Measurable w := (measurable_boltz β).comp (measurable_mergeV v q)
  have hZ : Measurable fun e => specZV β v q e :=
    Measurable.lintegral_prod_left' (μ := prodHaar (BL d s N q)) hw
  have hWF : Measurable fun z => (w z).toReal * f z.1 :=
    hw.ennreal_toReal.mul (hf.comp measurable_fst)
  have hEq (e : EL d s N q → SU2) : (∫ a, f a ∂specKV β v q e) =
      ((specZV β v q e)⁻¹).toReal * ∫ a, (w (a, e)).toReal * f a ∂prodHaar (BL d s N q) := by
    rw [specKV, integral_smul_measure,
      integral_withDensity_eq_integral_toReal_smul (measurable_boltz_mergeV β v q e)
        (Filter.Eventually.of_forall fun a => (boltz_bounds β (mergeV v q a e)).2.trans_lt
          ENNReal.ofReal_lt_top)]
    rfl
  simp_rw [hEq]
  exact hZ.inv.ennreal_toReal.mul
    (hWF.stronglyMeasurable.integral_prod_left' (μ := prodHaar (BL d s N q))).measurable

#print axioms measurable_integral_specKV

/-- The exact regional Boltzmann kernel integrates jointly measurable tests
to measurable functions of the exterior. -/
theorem measurable_lintegral_specKR (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (F : (RL d s N R → SU2) × (XL d s N R → SU2) → ℝ≥0∞)
    (hF : Measurable F) :
    Measurable fun e => ∫⁻ a, F (a, e) ∂specKR β v R e := by
  have hb : Measurable fun z : (RL d s N R → SU2) × (XL d s N R → SU2) =>
      boltz β (mergeR v R z.1 z.2) :=
    (measurable_boltz β).comp (measurable_mergeR v R)
  have hZ : Measurable fun e => specZR β v R e :=
    Measurable.lintegral_prod_left' (μ := prodHaar (RL d s N R)) hb
  have hEq : (fun e => ∫⁻ a, F (a, e) ∂specKR β v R e) =
      (fun e => (specZR β v R e)⁻¹ *
        ∫⁻ a, boltz β (mergeR v R a e) * F (a, e) ∂prodHaar (RL d s N R)) := by
    funext e
    exact lintegral_specKR β v R e _ (hF.comp (measurable_id.prodMk measurable_const))
  rw [hEq]
  exact hZ.inv.mul (Measurable.lintegral_prod_left' (μ := prodHaar (RL d s N R)) (hb.mul hF))

/-- Real DLR under the exact coarse-conditioned law for bounded nonnegative
observables on the full configuration. -/
theorem condLaw5_integral_DLR_region_nonneg (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (F : (Link d s N → SU2) → ℝ)
    (hF : Measurable F) (hF0 : ∀ W, 0 ≤ F W) (C : ℝ) (hC : ∀ W, F W ≤ C) :
    (∫ W, F W ∂condLaw5 β v) =
      ∫ W, (∫ a, F (mergeR v R a (extR R W)) ∂specKR β v R (extR R W)) ∂condLaw5 β v := by
  let μ := condLaw5 (s := s) β v
  let G := fun W => ENNReal.ofReal (F W)
  let J := fun e => ∫⁻ a, G (mergeR v R a e) ∂specKR β v R e
  have hG : Measurable G := ENNReal.measurable_ofReal.comp hF
  have hJ : Measurable J := measurable_lintegral_specKR β v R _ (hG.comp (measurable_mergeR v R))
  have hJfinite (e : XL d s N R → SU2) : J e < ⊤ := calc
    _ ≤ ∫⁻ _a, ENNReal.ofReal C ∂specKR β v R e :=
      lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hC (mergeR v R a e))
    _ = ENNReal.ofReal C := by rw [lintegral_const, specKR_univ, mul_one]
    _ < _ := ENNReal.ofReal_lt_top
  have hReal (e : XL d s N R → SU2) :
      (∫ a, F (mergeR v R a e) ∂specKR β v R e) = (J e).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun a => hF0 (mergeR v R a e))
      (hF.comp (measurable_mergeR_left v R e)).aestronglyMeasurable
  change (∫ W, F W ∂μ) = ∫ W, (∫ a, F (mergeR v R a (extR R W)) ∂specKR β v R (extR R W)) ∂μ
  simp_rw [hReal]
  rw [integral_toReal (f := fun W => J (extR R W)) (μ := μ)
      (hJ.comp (measurable_extR R)).aemeasurable (Filter.Eventually.of_forall fun W => hJfinite (extR R W)),
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF0) hF.aestronglyMeasurable]
  exact congrArg ENNReal.toReal (condLaw5_DLR_region β v R G hG)

/-- A bounded signed observable has a measurable conditional mean as a
function of the exact regional exterior. -/
theorem measurable_integral_specKR (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (F : (Link d s N → SU2) → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ W, |F W| ≤ C) :
    Measurable fun e => ∫ a, F (mergeR v R a e) ∂specKR β v R e := by
  letI (e : XL d s N R → SU2) : IsProbabilityMeasure (specKR β v R e) :=
    ⟨specKR_univ β v R e⟩
  let G := fun W => F W + C
  let H := fun e => ∫ a, F (mergeR v R a e) ∂specKR β v R e
  let J := fun e => ∫⁻ a, ENNReal.ofReal (G (mergeR v R a e)) ∂specKR β v R e
  have hG : Measurable G := hF.add_const _
  have hG0 (W : Link d s N → SU2) : 0 ≤ G W := by
    dsimp [G]; linarith [(abs_le.mp (hC W)).1]
  have hJ : Measurable J := measurable_lintegral_specKR β v R _
    ((ENNReal.measurable_ofReal.comp hG).comp (measurable_mergeR v R))
  have hFint (e : XL d s N R → SU2) :
      Integrable (fun a => F (mergeR v R a e)) (specKR β v R e) :=
    Integrable.of_bound (hF.comp (measurable_mergeR_left v R e)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hC (mergeR v R a e))
  have hInner (e : XL d s N R → SU2) : (∫ a, G (mergeR v R a e) ∂specKR β v R e) = H e + C := by
    change (∫ a, F (mergeR v R a e) + C ∂specKR β v R e) = _
    rw [integral_add (hFint e) (integrable_const C), integral_const]
    simp [H]
  have hReal (e : XL d s N R → SU2) : H e + C = (J e).toReal :=
    (hInner e).symm.trans
      (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun a => hG0 (mergeR v R a e))
        (hG.comp (measurable_mergeR_left v R e)).aestronglyMeasurable)
  have hEq : H = fun e => (J e).toReal - C := funext fun e => by rw [← hReal, add_sub_cancel_right]
  change Measurable H
  rw [hEq]
  exact hJ.ennreal_toReal.sub_const _

/-- Bounded signed observables satisfy the real DLR identity under the exact
coarse-conditioned regional Wilson law. -/
theorem condLaw5_integral_DLR_region (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N))
    (F : (Link d s N → SU2) → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ W, |F W| ≤ C) :
    (∫ W, F W ∂condLaw5 β v) =
      ∫ W, (∫ a, F (mergeR v R a (extR R W)) ∂specKR β v R (extR R W))
        ∂condLaw5 β v := by
  let μ := condLaw5 (s := s) β v
  letI (e : XL d s N R → SU2) : IsProbabilityMeasure (specKR β v R e) :=
    ⟨specKR_univ β v R e⟩
  let G := fun W => F W + C
  let H := fun e => ∫ a, F (mergeR v R a e) ∂specKR β v R e
  have hG : Measurable G := hF.add_const _
  have hG0 (W : Link d s N → SU2) : 0 ≤ G W := by
    dsimp [G]; linarith [(abs_le.mp (hC W)).1]
  have hG1 (W : Link d s N → SU2) : G W ≤ 2 * C := by
    dsimp [G]; linarith [(abs_le.mp (hC W)).2]
  have hFint (e : XL d s N R → SU2) :
      Integrable (fun a => F (mergeR v R a e)) (specKR β v R e) :=
    Integrable.of_bound (hF.comp (measurable_mergeR_left v R e)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hC (mergeR v R a e))
  have hInner (e : XL d s N R → SU2) : (∫ a, G (mergeR v R a e) ∂specKR β v R e) = H e + C := by
    change (∫ a, F (mergeR v R a e) + C ∂specKR β v R e) = _
    rw [integral_add (hFint e) (integrable_const C), integral_const]
    simp [H]
  have hH : Measurable H := measurable_integral_specKR β v R F hF C hC
  have hHbound (e : XL d s N R → SU2) : ‖H e‖ ≤ C := by
    simpa [H, Measure.real] using
      norm_integral_le_of_norm_le_const (μ := specKR β v R e) (f := fun a => F (mergeR v R a e))
        (C := C) (Filter.Eventually.of_forall fun a => by
          simpa only [Real.norm_eq_abs] using hC (mergeR v R a e))
  have hOut : Integrable (fun W => H (extR R W)) μ :=
    Integrable.of_bound (hH.comp (measurable_extR R)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun W => hHbound (extR R W))
  have hIn : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun W => by simpa only [Real.norm_eq_abs] using hC W)
  have h := condLaw5_integral_DLR_region_nonneg β v R G hG hG0 (2 * C) hG1
  change (∫ W, F W ∂μ) = ∫ W, H (extR R W) ∂μ
  simp_rw [hInner] at h
  change (∫ W, F W + C ∂μ) = ∫ W, H (extR R W) + C ∂μ at h
  rw [integral_add hIn (integrable_const C), integral_add hOut (integrable_const C)] at h
  exact add_right_cancel h


/-- A regional conditional covariance that vanishes leaves exactly the
covariance of the two conditional means under the original Wilson law. -/
theorem condLaw5_covariance_eq_regionalMeans_of_zero (β : ℝ)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (F G : (Link d s N → SU2) → ℝ) (hF : Measurable F) (hG : Measurable G) (C D : ℝ)
    (hC : ∀ W, |F W| ≤ C) (hD : ∀ W, |G W| ≤ D)
    (hZero : ∀ e : XL d s N R → SU2,
      covariance (fun a => F (mergeR v R a e)) (fun a => G (mergeR v R a e))
        (specKR β v R e) = 0) :
    covariance F G (condLaw5 β v) =
      covariance (fun W => ∫ a, F (mergeR v R a (extR R W)) ∂specKR β v R (extR R W))
        (fun W => ∫ a, G (mergeR v R a (extR R W)) ∂specKR β v R (extR R W))
        (condLaw5 β v) := by
  let μ := condLaw5 (s := s) β v
  let U := fun W : Link d s N → SU2 => ∫ a, F (mergeR v R a (extR R W)) ∂specKR β v R (extR R W)
  let V := fun W : Link d s N → SU2 => ∫ a, G (mergeR v R a (extR R W)) ∂specKR β v R (extR R W)
  letI (e : XL d s N R → SU2) : IsProbabilityMeasure (specKR β v R e) :=
    ⟨specKR_univ β v R e⟩
  have boundedMem (H : (Link d s N → SU2) → ℝ) (hH : Measurable H) (B : ℝ)
      (hB : ∀ W, |H W| ≤ B) : MemLp H 2 μ :=
    MemLp.of_bound hH.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun W => by simpa only [Real.norm_eq_abs] using hB W)
  have meanBound (H : (Link d s N → SU2) → ℝ) (B : ℝ) (hB : ∀ W, |H W| ≤ B)
      (W : Link d s N → SU2) :
      |∫ a, H (mergeR v R a (extR R W)) ∂specKR β v R (extR R W)| ≤ B := by
    simpa [Real.norm_eq_abs, Measure.real] using
      norm_integral_le_of_norm_le_const (μ := specKR β v R (extR R W))
        (f := fun a => H (mergeR v R a (extR R W))) (C := B)
        (Filter.Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hB _)
  have hU : MemLp U 2 μ := boundedMem U
    ((measurable_integral_specKR β v R F hF C hC).comp (measurable_extR R)) C
    (meanBound F C hC)
  have hV : MemLp V 2 μ := boundedMem V
    ((measurable_integral_specKR β v R G hG D hD).comp (measurable_extR R)) D
    (meanBound G D hD)
  have hMulBound (W : Link d s N → SU2) : |F W * G W| ≤ C * D := by
    rw [abs_mul]
    exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC W))
  have hProd : (∫ W, F W * G W ∂μ) = ∫ W, U W * V W ∂μ := by
    rw [condLaw5_integral_DLR_region β v R (fun W => F W * G W) (hF.mul hG) (C * D) hMulBound]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    let e := extR R W
    have hK (H : (Link d s N → SU2) → ℝ) (hH : Measurable H) (B : ℝ)
        (hB : ∀ W, |H W| ≤ B) : MemLp (fun a => H (mergeR v R a e)) 2 (specKR β v R e) :=
      MemLp.of_bound (hH.comp (measurable_mergeR_left v R e)).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hB _)
    have hh := hZero e
    rw [covariance_eq_sub (hK F hF C hC) (hK G hG D hD)] at hh
    exact sub_eq_zero.mp hh
  rw [covariance_eq_sub (boundedMem F hF C hC) (boundedMem G hG D hD),
    covariance_eq_sub hU hV]
  simp only [Pi.mul_apply]
  rw [hProd, condLaw5_integral_DLR_region β v R F hF C hC,
    condLaw5_integral_DLR_region β v R G hG D hD]

#print axioms condLaw5_covariance_eq_regionalMeans_of_zero
#print axioms condLaw5_integral_DLR_region
#print axioms condLaw5_integral_DLR_region_nonneg

end MathIR.YM.BalabanStage15RealDLR
