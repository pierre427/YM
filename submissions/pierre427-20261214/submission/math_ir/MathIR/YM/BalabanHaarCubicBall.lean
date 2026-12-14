/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanStage6AxialBridge
import MathIR.YM.SU2ProductHaarThermodynamicAndLoopEqBridge
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! # Cubic volumes of native SU(2) chordal balls -/

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace MathIR.YM.BalabanHaarCubicBall

open MathIR.YM.BalabanSmallFieldHaarBallVolume
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage6
open MathIR.YM.SU2HaarWeylPushforward (weylSemicircleMeasure)
open MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2WilsonMeasureAndGauge

private theorem su2Haar_su2Ball_eq_semicircle (r : ℝ) :
    su2Haar (su2Ball r) = weylSemicircleMeasure (Icc (1 - r ^ 2 / 2) 1) := by
  have hSet : SU2.halfTr ⁻¹' Icc (1 - r ^ 2 / 2) 1 = su2Ball r := by
    ext u
    rw [Set.mem_preimage, Set.mem_Icc, mem_su2Ball_iff, su2DistSq_one_eq, qd_one_sq]
    have hu := (abs_le.mp (SU2.abs_halfTr_le_one u)).2
    change (1 - r ^ 2 / 2 ≤ SU2.halfTr u ∧ SU2.halfTr u ≤ 1) ↔ 2 * (1 - SU2.halfTr u) ≤ r ^ 2
    constructor
    · intro h
      linarith [h.1]
    · intro h
      exact ⟨by linarith, hu⟩
  have hM : Measurable SU2.halfTr := SU2.measurable_a0
  rw [← map_halfTr_su2Haar_eq_weylSemicircle, Measure.map_apply hM measurableSet_Icc, hSet]

/-- The Haar mass of a native chordal ball has matching cubic powers
above and below, uniformly for radii between zero and one. -/
theorem su2Haar_su2Ball_cubic_bounds {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    r ^ 3 / (4 * Real.pi) ≤ (su2Haar (su2Ball r)).toReal ∧
      (su2Haar (su2Ball r)).toReal ≤ r ^ 3 / Real.pi := by
  let l := 1 - r ^ 2 / 2
  let m := 1 - r ^ 2 / 4
  let F := fun x : ℝ => ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2))
  have hπ : 0 < Real.pi := Real.pi_pos
  have hWidth : Icc l m ⊆ Icc l 1 := Icc_subset_Icc le_rfl (by dsimp [m]; nlinarith)
  have hL : ∀ x ∈ Icc l m, ENNReal.ofReal (r / Real.pi) ≤ F x := by
    intro x hx
    have hlu : l ≤ x := hx.1
    have hxu : x ≤ m := hx.2
    have hx₀ : 0 ≤ x := by dsimp [l] at hlu; nlinarith
    have hmin : r ^ 2 / 4 ≤ 1 - x := by dsimp [m] at hxu; linarith
    have hNonneg : 0 ≤ 1 - x := (by positivity : 0 ≤ r ^ 2 / 4).trans hmin
    have hs : (r / 2) ^ 2 ≤ 1 - x ^ 2 := by
      nlinarith [mul_le_mul hmin (show 1 ≤ 1 + x by linarith) (by norm_num) hNonneg]
    have hroot := Real.le_sqrt_of_sq_le hs
    refine ENNReal.ofReal_le_ofReal ?_
    have h := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 2 / Real.pi by positivity)
    rwa [show (2 / Real.pi) * (r / 2) = r / Real.pi by ring] at h
  have hU : ∀ x ∈ Icc l 1, F x ≤ ENNReal.ofReal ((2 / Real.pi) * r) := by
    intro x hx
    have hlu : l ≤ x := hx.1
    have hx₁ : x ≤ 1 := hx.2
    have hx₀ : 0 ≤ x := by dsimp [l] at hlu; nlinarith
    have hmax : 1 - x ≤ r ^ 2 / 2 := by dsimp [l] at hlu; linarith
    have hs : 1 - x ^ 2 ≤ r ^ 2 := by
      nlinarith [mul_le_mul hmax (show 1 + x ≤ 2 by linarith) (by linarith : 0 ≤ 1 + x) (by positivity : 0 ≤ r ^ 2 / 2)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa only [Real.sqrt_sq hr] using Real.sqrt_le_sqrt hs
  have hLow : ENNReal.ofReal (r ^ 3 / (4 * Real.pi)) ≤ weylSemicircleMeasure (Icc l 1) := by
    calc
      _ = ∫⁻ _x in Icc l m, ENNReal.ofReal (r / Real.pi) ∂volume := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [l, m]
        ring
      _ ≤ ∫⁻ x in Icc l m, F x ∂volume := lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono hL)
      _ = weylSemicircleMeasure (Icc l m) := (withDensity_apply _ measurableSet_Icc).symm
      _ ≤ _ := measure_mono hWidth
  have hHigh : weylSemicircleMeasure (Icc l 1) ≤ ENNReal.ofReal (r ^ 3 / Real.pi) := by
    calc
      _ = ∫⁻ x in Icc l 1, F x ∂volume := withDensity_apply _ measurableSet_Icc
      _ ≤ ∫⁻ _x in Icc l 1, ENNReal.ofReal ((2 / Real.pi) * r) ∂volume :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono hU)
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [l]
        ring
  rw [su2Haar_su2Ball_eq_semicircle]
  have hFin : weylSemicircleMeasure (Icc l 1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hHigh
  exact ⟨by simpa [ENNReal.toReal_ofReal (show 0 ≤ r ^ 3 / (4 * Real.pi) by positivity)]
    using ENNReal.toReal_mono hFin hLow,
    by simpa [ENNReal.toReal_ofReal (show 0 ≤ r ^ 3 / Real.pi by positivity)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top hHigh⟩

/-- Since the links in the reference measure are independent, a product
chordal ball has matching powers of degree three per link. -/
theorem prodHaar_configBall_cubic_bounds (L : Type*) [Fintype L] {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    (r ^ 3 / (4 * Real.pi)) ^ Fintype.card L ≤ (prodHaar L (configBall L r)).toReal ∧
      (prodHaar L (configBall L r)).toReal ≤ (r ^ 3 / Real.pi) ^ Fintype.card L := by
  rw [prodHaar_configBall_toReal]
  obtain ⟨hL, hU⟩ := su2Haar_su2Ball_cubic_bounds hr hr₁
  exact ⟨pow_le_pow_left₀ (by positivity) hL _, pow_le_pow_left₀ ENNReal.toReal_nonneg hU _⟩

/-- The Gaussian weight in native chordal distance has a Haar integral
of order `λ^(-3/2)`, with an explicit Gamma-function constant. -/
theorem integral_su2Haar_chord_gaussian_le {rate : ℝ} (hrate : 0 < rate) :
    (∫ u, Real.exp (-(rate * qd u SU2.one ^ 2)) ∂su2Haar) ≤
      (2 / Real.pi) * Real.sqrt 2 * ((1 / (2 * rate)) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2)) := by
  let f := fun x : ℝ => Real.exp (-(rate * (2 * (1 - x))))
  let g := fun t : ℝ => Real.exp (-(2 * rate * t)) * Real.sqrt (2 * t - t ^ 2)
  let G := fun t : ℝ => Real.sqrt 2 * (Real.sqrt t * Real.exp (-(2 * rate * t)))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hq (u : SU2) : Real.exp (-(rate * qd u SU2.one ^ 2)) = f (SU2.halfTr u) := by
    rw [qd_one_sq]
    rfl
  have htrans :
      (∫ x in (-1 : ℝ)..1, f x * Real.sqrt (1 - x ^ 2)) = ∫ t in (0 : ℝ)..2, g t := by
    have hEq (x : ℝ) : f x * Real.sqrt (1 - x ^ 2) = g (1 - x) := by
      dsimp [f, g]
      rw [show rate * (2 * (1 - x)) = 2 * rate * (1 - x) by ring,
        show 1 - x ^ 2 = 2 * (1 - x) - (1 - x) ^ 2 by ring]
    simp_rw [hEq]
    convert intervalIntegral.integral_comp_sub_left (a := (-1 : ℝ)) (b := 1) g 1 using 1
    norm_num
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hDom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : g t ≤ G t := by
    have h := Real.sqrt_le_sqrt (show 2 * t - t ^ 2 ≤ 2 * t by nlinarith)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
    dsimp [g, G]
    rw [mul_comm (Real.exp _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
  have hInt : IntegrableOn G (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 / 2 : ℝ)) (p := (1 : ℝ))
      (by norm_num) (le_refl 1) (show 0 < 2 * rate by positivity)
    simpa only [IntegrableOn, G, Real.sqrt_eq_rpow, Real.rpow_one, neg_mul] using h.const_mul (Real.sqrt 2)
  have hGint : (∫ t in Ioi (0 : ℝ), G t) =
      Real.sqrt 2 * ((1 / (2 * rate)) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2)) := by
    unfold G
    rw [integral_const_mul]
    congr 1
    simp_rw [Real.sqrt_eq_rpow]
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := (3 / 2 : ℝ)) (by norm_num) (show 0 < 2 * rate by positivity)
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at h
    exact h
  simp_rw [hq]
  rw [integral_halfTr_su2Haar_eq_semicircle hf, htrans, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∫ t in (0 : ℝ)..2, G t :=
      intervalIntegral.integral_mono_on (by norm_num) (hg.intervalIntegrable _ _)
        (hG.intervalIntegrable _ _) hDom
    _ = ∫ t in Ioc (0 : ℝ) 2, G t := intervalIntegral.integral_of_le (by norm_num)
    _ ≤ ∫ t in Ioi (0 : ℝ), G t := setIntegral_mono_set hInt
      (Filter.Eventually.of_forall fun x => by dsimp [G]; positivity)
      (Filter.Eventually.of_forall fun _ hx => hx.1)
    _ = _ := hGint

/-- The true product-Haar Gaussian weight has the matching power
`rate^(-3*card L/2)` from independent links. -/
theorem integral_prodHaar_chord_gaussian_le (L : Type*) [Fintype L] {rate : ℝ} (hrate : 0 < rate) :
    (∫ a, Real.exp (-(rate * ∑ c : L, qd (a c) SU2.one ^ 2)) ∂prodHaar L) ≤
      ((2 / Real.pi) * Real.sqrt 2 * ((1 / (2 * rate)) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2))) ^
        Fintype.card L := by
  have hExp (a : L → SU2) : Real.exp (-(rate * ∑ c : L, qd (a c) SU2.one ^ 2)) =
      ∏ c : L, Real.exp (-(rate * qd (a c) SU2.one ^ 2)) := by
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  simp_rw [hExp]
  unfold prodHaar
  rw [integral_fintype_prod_eq_pow (μ := su2Haar) (fun u : SU2 => Real.exp (-(rate * qd u SU2.one ^ 2)))]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => Real.exp_nonneg _) (integral_su2Haar_chord_gaussian_le hrate) _

#print axioms integral_prodHaar_chord_gaussian_le

#print axioms integral_su2Haar_chord_gaussian_le

#print axioms su2Haar_su2Ball_cubic_bounds
#print axioms prodHaar_configBall_cubic_bounds

end MathIR.YM.BalabanHaarCubicBall
