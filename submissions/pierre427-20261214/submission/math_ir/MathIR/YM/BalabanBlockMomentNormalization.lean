/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanBlockRestrictedExteriorSensitivity
import MathIR.YM.BalabanHaarCubicBall
import MathIR.YM.BalabanBlockWeightedSensitivity

/-! # Matching-scale normalization of an exact Wilson block moment -/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace MathIR.YM.BalabanBlockMomentNormalization

open MathIR.YM.BalabanBackgroundFieldFluctuationRG
open MathIR.YM.AnisotropicUniformGapAndBlockMixing
open MathIR.YM.BalabanBlockExteriorSensitivity
open MathIR.YM.BalabanBlockRestrictedExteriorSensitivity
open MathIR.YM.BalabanBlockWeightedSensitivity
open MathIR.YM.BalabanHaarCubicBall
open MathIR.YM.BalabanSmallFieldHaarBallVolume
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage6
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage12
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap

variable {d s N : ℕ} [NeZero s] [NeZero N]

set_option maxHeartbeats 600000 in
/-- The exact local Wilson tilt normalizer retains a cubic Haar power
per free link at weak coupling. The exterior bound is needed only on
links of plaquettes touching the block. -/
theorem tiltedZ_identity_block_ge_cubic {β ε κ : ℝ} (hβ : 1 ≤ β) (hε : 0 ≤ ε)
    (hscale : β * ε ^ 2 ≤ κ ^ 2)
    (q : Block d N) (e : EL d s N q → SU2)
    (hSmall : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε) :
    let n := Fintype.card (BL d s N q)
    let r := 1 / Real.sqrt β
    Real.exp (-(64 * (d : ℝ) * n * (n + κ ^ 2))) *
        (r ^ 3 / (4 * Real.pi)) ^ n ≤
      tiltedZ (prodHaar (BL d s N q)) (fun a => -(β * Tloc q (mergeV (fun _ => 1) q a e))) := by
  let n := Fintype.card (BL d s N q)
  let r := 1 / Real.sqrt β
  let S := configBall (BL d s N q) r
  let μ := prodHaar (BL d s N q)
  let H := fun a => -(β * Tloc q (mergeV (fun _ => 1) q a e))
  let C := 64 * (d : ℝ) * n * (n + κ ^ 2)
  have hβ₀ : 0 < β := by linarith
  have hβs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ₀
  have hr : 0 ≤ r := by positivity
  have hr₁ : r ≤ 1 := by
    apply (div_le_iff₀ hβs).mpr
    simpa using Real.sqrt_le_sqrt hβ
  have hrScale : β * r ^ 2 = 1 := by
    rw [show r ^ 2 = 1 / β by
      unfold r
      rw [div_pow, one_pow, Real.sq_sqrt hβ₀.le]]
    exact mul_div_cancel₀ _ hβ₀.ne'
  have hS : MeasurableSet S := measurableSet_configBall _ _
  have hMass : (r ^ 3 / (4 * Real.pi)) ^ n ≤ μ.real S :=
    (prodHaar_configBall_cubic_bounds (BL d s N q) hr hr₁).1
  have hH : Measurable H :=
    (((continuous_Tloc q).measurable.comp (measurable_mergeV_left (fun _ => 1) q e)).const_mul β).neg
  have hHhi (a : BL d s N q → SU2) : H a ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg hβ₀.le (Tloc_nonneg q _))
  have hInt := integrable_exp_of_bounded μ hH hHhi
  have hOn (a : BL d s N q → SU2) (ha : a ∈ S) : Real.exp (-C) ≤ Real.exp (H a) := by
    have hTerm (c : BL d s N q) : qd (a c) SU2.one ^ 2 ≤ r ^ 2 := by
      have hc : su2DistSq (a c) 1 ≤ r ^ 2 := (mem_configBall_iff r a).mp ha c
      rwa [su2DistSq_one_eq] at hc
    have hs : (∑ c, qd (a c) SU2.one ^ 2) ≤ (n : ℝ) * r ^ 2 := by
      calc
        _ ≤ ∑ _c : BL d s N q, r ^ 2 := Finset.sum_le_sum fun c _ => hTerm c
        _ = _ := by simp [n]
    have hAct : Tloc q (mergeV (fun _ => 1) q a e) ≤
        64 * (d : ℝ) * n * ((∑ c, qd (a c) SU2.one ^ 2) + ε ^ 2) :=
      Tloc_le_sum_sq_qd_block_of_touching q a e hε hSmall
    have hCoeff : 0 ≤ 64 * (d : ℝ) * n := by positivity
    have hscaled : β * Tloc q (mergeV (fun _ => 1) q a e) ≤ C := by
      calc
        _ ≤ β * (64 * (d : ℝ) * n * ((n : ℝ) * r ^ 2 + ε ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (hAct.trans (mul_le_mul_of_nonneg_left (add_le_add hs (le_refl (ε ^ 2))) hCoeff)) hβ₀.le
        _ = 64 * (d : ℝ) * n * ((n : ℝ) * (β * r ^ 2) + β * ε ^ 2) := by ring
        _ ≤ C := by
          rw [hrScale, mul_one]
          exact mul_le_mul_of_nonneg_left (add_le_add (le_refl (n : ℝ)) hscale) hCoeff
    exact Real.exp_le_exp.mpr (neg_le_neg hscaled)
  change Real.exp (-C) * (r ^ 3 / (4 * Real.pi)) ^ n ≤ ∫ a, Real.exp (H a) ∂μ
  calc
    _ ≤ Real.exp (-C) * μ.real S := mul_le_mul_of_nonneg_left hMass (Real.exp_nonneg _)
    _ = ∫ _a in S, Real.exp (-C) ∂μ := by
      rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
    _ ≤ ∫ a in S, Real.exp (H a) ∂μ :=
      setIntegral_mono_on (integrable_const _) hInt.restrict hS hOn
    _ ≤ _ := setIntegral_le_integral hInt (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)

private theorem sqrt_mul_gaussian_le {Q A : ℝ} (hQ : 0 ≤ Q) (hA : 0 < A) :
    Real.sqrt Q * Real.exp (-(A * Q)) ≤
      (Real.sqrt A)⁻¹ * Real.exp (-(A * Q / 2)) := by
  let x := Real.sqrt A * Real.sqrt Q
  have hx : x ^ 2 = A * Q := by dsimp [x]; rw [mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hQ]
  have hcmp : x ≤ Real.exp (x ^ 2 / 2) := by
    have h := Real.add_one_le_exp (x ^ 2 / 2)
    nlinarith [sq_nonneg (x - 1)]
  have hprod := mul_le_mul_of_nonneg_right hcmp (Real.exp_nonneg (-(A * Q)))
  rw [hx, ← Real.exp_add, show A * Q / 2 + -(A * Q) = -(A * Q / 2) by ring] at hprod
  have hS : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  rw [inv_mul_eq_div]
  refine (le_div_iff₀ hS).mpr ?_
  convert hprod using 1
  dsimp [x]
  ring

set_option maxHeartbeats 600000 in
/-- At identity coarse field the Wilson first-moment numerator is bounded
by a Gaussian weight with a factor at the inverse square-root coupling
scale, using only the native quadratic local-action control. -/
theorem identity_block_moment_integrand_le_gaussian {β ε κ : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε)
    (hscale : β * ε ^ 2 ≤ κ ^ 2)
    (q : Block d N) (e : EL d s N q → SU2) (a : BL d s N q → SU2)
    (hSmall : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε) :
    let n := Fintype.card (BL d s N q)
    let M : ℝ := ((n : ℝ) + 1) * ((regConst d s : ℝ) + 1) ^ 2
    let A := β / (4 * M)
    let Q := ∑ c, qd (a c) SU2.one ^ 2
    blockChordDisplacement q (fun _ => 1) a * Real.exp (-(β * Tloc q (mergeV (fun _ => 1) q a e))) ≤
      n * Real.exp (8 * κ ^ 2) * (Real.sqrt A)⁻¹ * Real.exp (-(A * Q / 2)) := by
  let n := Fintype.card (BL d s N q)
  let M : ℝ := ((n : ℝ) + 1) * ((regConst d s : ℝ) + 1) ^ 2
  let A := β / (4 * M)
  let Q := ∑ c, qd (a c) SU2.one ^ 2
  let T := Tloc q (mergeV (fun _ => 1) q a e)
  have hM : 0 < M := by unfold M; positivity
  have hA : 0 < A := by unfold A; positivity
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT : 0 ≤ T := Tloc_nonneg q _
  have hQle : Q ≤ M * (4 * T + 32 * ε ^ 2) := by
    have hm : (n : ℝ) * (regConst d s : ℝ) ^ 2 ≤ M := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      have hreg : 0 ≤ (regConst d s : ℝ) := Nat.cast_nonneg _
      have hOne : (0 : ℝ) ≤ 1 := by norm_num
      exact mul_le_mul (le_add_of_nonneg_right hOne)
        (pow_le_pow_left₀ hreg (le_add_of_nonneg_right hOne) 2)
        (sq_nonneg _) (add_nonneg hn hOne)
    exact (sum_sq_qd_block_le_Tloc_of_touching q a e hε hSmall).trans
      (mul_le_mul_of_nonneg_right hm (by positivity))
  have hLin : A * Q ≤ β * T + 8 * κ ^ 2 := by
    calc
      _ ≤ A * (M * (4 * T + 32 * ε ^ 2)) := mul_le_mul_of_nonneg_left hQle hA.le
      _ = β * T + 8 * (β * ε ^ 2) := by
        dsimp [A]
        field_simp [hM.ne']
        ring
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hscale (by norm_num))
  have hD : blockChordDisplacement q (fun _ => 1) a ≤ (n : ℝ) * Real.sqrt Q := by
    have hc (c : BL d s N q) : qd (a c) SU2.one ≤ Real.sqrt Q :=
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ => sq_nonneg (qd (a j) SU2.one)) (Finset.mem_univ c))
    calc
      _ ≤ ∑ _c : BL d s N q, Real.sqrt Q := Finset.sum_le_sum fun c _ => hc c
      _ = _ := by simp [n]
  have hExp : Real.exp (-(β * T)) ≤ Real.exp (8 * κ ^ 2) * Real.exp (-(A * Q)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  change blockChordDisplacement q (fun _ => 1) a * Real.exp (-(β * T)) ≤ _
  calc
    _ ≤ ((n : ℝ) * Real.sqrt Q) * (Real.exp (8 * κ ^ 2) * Real.exp (-(A * Q))) :=
      mul_le_mul hD hExp (Real.exp_nonneg _) (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg Q))
    _ = ((n : ℝ) * Real.exp (8 * κ ^ 2)) * (Real.sqrt Q * Real.exp (-(A * Q))) := by ring
    _ ≤ ((n : ℝ) * Real.exp (8 * κ ^ 2)) * ((Real.sqrt A)⁻¹ * Real.exp (-(A * Q / 2))) :=
      mul_le_mul_of_nonneg_left (sqrt_mul_gaussian_le hQ hA)
        (mul_nonneg (Nat.cast_nonneg n) (Real.exp_nonneg _))
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- The normalized first filling moment is bounded by an explicit ratio
with matching cubic Haar powers in the numerator and denominator. -/
theorem integral_specKV_identity_displacement_le_gaussian_ratio {β ε κ : ℝ}
    (hβ : 1 ≤ β) (hε : 0 ≤ ε) (hscale : β * ε ^ 2 ≤ κ ^ 2)
    (q : Block d N) (e : EL d s N q → SU2)
    (hSmall : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε) :
    let n := Fintype.card (BL d s N q)
    let M : ℝ := ((n : ℝ) + 1) * ((regConst d s : ℝ) + 1) ^ 2
    let A := β / (4 * M)
    let r := 1 / Real.sqrt β
    (∫ a, blockChordDisplacement q (fun _ => 1) a ∂specKV β (fun _ => 1) q e) ≤
      (n * Real.exp (8 * κ ^ 2) * (Real.sqrt A)⁻¹ *
        ((2 / Real.pi) * Real.sqrt 2 * ((1 / A) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2))) ^ n) /
        (Real.exp (-(64 * (d : ℝ) * n * (n + κ ^ 2))) * (r ^ 3 / (4 * Real.pi)) ^ n) := by
  let n := Fintype.card (BL d s N q)
  let M : ℝ := ((n : ℝ) + 1) * ((regConst d s : ℝ) + 1) ^ 2
  let A := β / (4 * M)
  let r := 1 / Real.sqrt β
  let Q := fun a : BL d s N q → SU2 => ∑ c, qd (a c) SU2.one ^ 2
  let T := fun a => Tloc q (mergeV (fun _ => 1) q a e)
  let R : (BL d s N q → SU2) → ℝ := blockChordDisplacement q (fun _ => 1)
  let μ := prodHaar (BL d s N q)
  let H := fun a => -(β * T a)
  let K := (n : ℝ) * Real.exp (8 * κ ^ 2) * (Real.sqrt A)⁻¹
  let G := (2 / Real.pi) * Real.sqrt 2 * ((1 / A) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2))
  let Z₀ := Real.exp (-(64 * (d : ℝ) * n * (n + κ ^ 2))) * (r ^ 3 / (4 * Real.pi)) ^ n
  have hβ₀ : 0 < β := by linarith
  have hA : 0 < A := by unfold A M; positivity
  have hQ (a : BL d s N q → SU2) : 0 ≤ Q a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQM : Measurable Q := by
    unfold Q
    simp_rw [qd_one_sq, chord]
    exact Finset.measurable_sum _ fun c _ =>
      measurable_const.mul (measurable_const.sub (SU2.measurable_a0.comp (measurable_pi_apply c)))
  have hGauss : Integrable (fun a => Real.exp (-(A / 2 * Q a))) μ :=
    integrable_exp_of_bounded μ ((hQM.const_mul (A / 2)).neg)
      (fun a => neg_nonpos.mpr (mul_nonneg (by positivity) (hQ a)))
  have hH : Measurable H :=
    (((continuous_Tloc q).measurable.comp (measurable_mergeV_left (fun _ => 1) q e)).const_mul β).neg
  have hHlo (a : BL d s N q → SU2) : -(β * wdMax d s N) ≤ H a :=
    neg_le_neg (mul_le_mul_of_nonneg_left (Tloc_le_wdMax q _) hβ₀.le)
  have hHhi (a : BL d s N q → SU2) : H a ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg hβ₀.le (Tloc_nonneg q _))
  have hK : 0 ≤ K := by unfold K; positivity
  have hZp : 0 < tiltedZ μ H := tiltedZ_pos μ hH hHlo hHhi
  have hZ₀p : 0 < Z₀ := by
    unfold Z₀ r
    have := Real.sqrt_pos.mpr hβ₀
    positivity
  have hZ := tiltedZ_identity_block_ge_cubic hβ hε hscale q e hSmall
  change Z₀ ≤ tiltedZ μ H at hZ
  have hNum : (∫ a, R a * Real.exp (H a) ∂μ) ≤ K * G ^ n := by
    have hPt (a : BL d s N q → SU2) : R a * Real.exp (H a) ≤ K * Real.exp (-(A / 2 * Q a)) := by
      have h := identity_block_moment_integrand_le_gaussian hβ₀ hε hscale q e a hSmall
      change R a * Real.exp (H a) ≤ K * Real.exp (-(A * Q a / 2)) at h
      simpa only [show A * Q a / 2 = A / 2 * Q a by ring] using h
    have hProduct := integral_prodHaar_chord_gaussian_le (BL d s N q) (show 0 < A / 2 by positivity)
    have hGaussBound : (∫ a, Real.exp (-(A / 2 * Q a)) ∂μ) ≤ G ^ n := by
      rw [show 2 * (A / 2) = A by ring] at hProduct
      exact hProduct
    calc
      _ ≤ ∫ a, K * Real.exp (-(A / 2 * Q a)) ∂μ :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun a => mul_nonneg (Finset.sum_nonneg fun c _ => qd_nonneg _ _) (Real.exp_nonneg _))
          (hGauss.const_mul K) (Filter.Eventually.of_forall hPt)
      _ ≤ K * G ^ n := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hGaussBound hK
  change (∫ a, R a ∂specKV β (fun _ => 1) q e) ≤ K * G ^ n / Z₀
  rw [specKV_eq_tiltedMeasure β hβ₀.le (fun _ => 1) q e]
  rw [integral_tiltedMeasure_eq μ hH hHlo hHhi, tiltedExpect]
  exact (div_le_div_of_nonneg_right hNum hZp.le).trans (div_le_div_of_nonneg_left (by unfold K G; positivity) hZ₀p hZ)

/-- Coupling-independent constant for the one-block chordal first moment.
Here `n` is the number of free links in the block. -/
noncomputable def identityBlockChordMomentConstant (d s n : ℕ) (κ : ℝ) : ℝ :=
  let M : ℝ := ((n : ℝ) + 1) * ((regConst d s : ℝ) + 1) ^ 2
  let P := Real.sqrt (4 * M)
  let G := (2 / Real.pi) * Real.sqrt 2 * (P ^ 3 * Real.Gamma (3 / 2))
  (n * Real.exp (8 * κ ^ 2) * P * G ^ n) /
    (Real.exp (-(64 * (d : ℝ) * n * (n + κ ^ 2))) * (1 / (4 * Real.pi)) ^ n)

set_option maxHeartbeats 800000 in
/-- The exact identity-coarse Wilson block kernel has a first chordal
moment of order `β^(-1/2)` when its touching exterior is of that scale. -/
theorem integral_specKV_identity_displacement_le_inv_sqrt_beta {β ε κ : ℝ}
    (hβ : 1 ≤ β) (hε : 0 ≤ ε) (hscale : β * ε ^ 2 ≤ κ ^ 2)
    (q : Block d N) (e : EL d s N q → SU2)
    (hSmall : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε) :
    (∫ a, blockChordDisplacement q (fun _ => 1) a ∂specKV β (fun _ => 1) q e) ≤
      identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ / Real.sqrt β := by
  let n := Fintype.card (BL d s N q)
  let M : ℝ := ((n : ℝ) + 1) * ((regConst d s : ℝ) + 1) ^ 2
  let A := β / (4 * M)
  let r := 1 / Real.sqrt β
  let P := Real.sqrt (4 * M)
  let G := (2 / Real.pi) * Real.sqrt 2 * ((1 / A) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2))
  let G₀ := (2 / Real.pi) * Real.sqrt 2 * (P ^ 3 * Real.Gamma (3 / 2))
  let J := Real.exp (-(64 * (d : ℝ) * n * (n + κ ^ 2)))
  let V := 1 / (4 * Real.pi)
  have hβ₀ : 0 < β := by linarith
  have hr : 0 < r := one_div_pos.mpr (Real.sqrt_pos.mpr hβ₀)
  have hM : 0 < M := by unfold M; positivity
  have hInv : 1 / A = 4 * M / β := by unfold A; rw [one_div_div]
  have hSqrt : (Real.sqrt A)⁻¹ = P * r := by
    rw [← Real.sqrt_inv, ← one_div, hInv, Real.sqrt_div (show 0 ≤ 4 * M by positivity)]
    simp only [P, r, div_eq_mul_inv, one_mul]
  have hPow (x : ℝ) (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = (Real.sqrt x) ^ 3 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num,
      Real.rpow_mul_natCast hx, ← Real.sqrt_eq_rpow]
  have hG : G = G₀ * r ^ 3 := by
    unfold G G₀
    rw [hPow _ (by positivity), one_div, Real.sqrt_inv, hSqrt, mul_pow]
    ring
  have hMass : r ^ 3 / (4 * Real.pi) = r ^ 3 * V := by simp [V, div_eq_mul_inv]
  have hJ : 0 < J := Real.exp_pos _
  have hV : 0 < V := by unfold V; positivity
  have h := integral_specKV_identity_displacement_le_gaussian_ratio hβ hε hscale q e hSmall
  change _ ≤ ((n : ℝ) * Real.exp (8 * κ ^ 2) * (Real.sqrt A)⁻¹ * G ^ n) / (J * (r ^ 3 / (4 * Real.pi)) ^ n) at h
  refine h.trans_eq ?_
  rw [hSqrt, hG, hMass, mul_pow G₀ (r ^ 3) n, mul_pow (r ^ 3) V n]
  change ((n : ℝ) * Real.exp (8 * κ ^ 2) * (P * r) * (G₀ ^ n * (r ^ 3) ^ n)) /
      (J * ((r ^ 3) ^ n * V ^ n)) =
      (((n : ℝ) * Real.exp (8 * κ ^ 2) * P * G₀ ^ n) / (J * V ^ n)) / Real.sqrt β
  rw [div_eq_mul_inv _ (Real.sqrt β), show (Real.sqrt β)⁻¹ = r from (one_div _).symm]
  field_simp [hJ.ne', hV.ne', hr.ne']

set_option maxHeartbeats 600000 in
/-- The local Wilson response at identity coarse field is Lipschitz at the
scale `sqrt β` times the exterior displacement. The constant is independent
of the torus volume. -/
theorem abs_integral_specKV_sub_le_sqrt_beta_mul_exterior_displacement {β ε κ B : ℝ}
    (hβ : 1 ≤ β) (hε : 0 ≤ ε) (hscale : β * ε ^ 2 ≤ κ ^ 2)
    (q : Block d N) (e e' : EL d s N q → SU2)
    (hSmall : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε)
    (hSmall' : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e' c) SU2.one ≤ ε)
    (E : Finset (Link d s N)) (hB : 0 ≤ B) (hOutside : ∀ c, qd (e c) (e' c) ≤ B)
    (hUnchanged : ∀ c : EL d s N q, c.1.1.1 ∉ E → e c = e' c)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a| ≤ C) :
    |(∫ a, f a ∂specKV β (fun _ => 1) q e) - (∫ a, f a ∂specKV β (fun _ => 1) q e')| ≤
      256 * C * Real.sqrt β * B * d * E.card *
        identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ := by
  let R : (BL d s N q → SU2) → ℝ := blockChordDisplacement q (fun _ => 1)
  let K := identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ
  let W := 128 * C * β * B * d * E.card
  have hβ₀ : 0 < β := by linarith
  have hC₀ : 0 ≤ C := (abs_nonneg (f (fun _ => 1))).trans (hC (fun _ => 1))
  have hW : 0 ≤ W := by unfold W; positivity
  have h₁ := integral_specKV_identity_displacement_le_inv_sqrt_beta hβ hε hscale q e hSmall
  have h₂ := integral_specKV_identity_displacement_le_inv_sqrt_beta hβ hε hscale q e' hSmall'
  have h :=
    abs_integral_specKV_sub_le_block_displacement_moments β hβ₀.le (fun _ => 1) q e e' (fun _ => 1)
      E hB hOutside hUnchanged f hf C hC
  change _ ≤ W * ((∫ a, R a ∂specKV β (fun _ => 1) q e) + ∫ a, R a ∂specKV β (fun _ => 1) q e') at h
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hW).trans_eq ?_)
  change W * (K / Real.sqrt β + K / Real.sqrt β) = 256 * C * Real.sqrt β * B * d * E.card * K
  unfold W
  have hDiv : β / Real.sqrt β = Real.sqrt β := by
    apply (div_eq_iff (Real.sqrt_pos.mpr hβ₀).ne').mpr
    rw [← sq, Real.sq_sqrt hβ₀.le]
  calc
    _ = (256 * C * B * d * E.card * K) * (β / Real.sqrt β) := by ring
    _ = _ := by rw [hDiv]; ring

/-- The exterior free links on plaquettes touching a block. -/
noncomputable def touchingExteriorLinks (q : Block d N) : Finset (EL d s N q) := by
  classical
  exact Finset.univ.filter (fun c => TouchLink q c.1.1.1)

set_option maxHeartbeats 800000 in
/-- Only the exterior free links on touching plaquettes contribute to
the local response. The bound sums their individual chordal displacements,
allowing arbitrary changes farther from the block. -/
theorem abs_integral_specKV_sub_le_sqrt_beta_mul_touching_displacement {β ε κ : ℝ}
    (hβ : 1 ≤ β) (hε : 0 ≤ ε) (hscale : β * ε ^ 2 ≤ κ ^ 2)
    (q : Block d N) (e e' : EL d s N q → SU2)
    (hSmall : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε)
    (hSmall' : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e' c) SU2.one ≤ ε)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a| ≤ C) :
    |(∫ a, f a ∂specKV β (fun _ => 1) q e) - (∫ a, f a ∂specKV β (fun _ => 1) q e')| ≤
      256 * C * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ *
        ∑ c ∈ touchingExteriorLinks (s := s) q, qd (e' c) (e c) := by
  classical
  let E := fun S : Finset (EL d s N q) => fun c => if c ∈ S then e' c else e c
  let U := fun S : Finset (EL d s N q) => ∫ a, f a ∂specKV β (fun _ => 1) q (E S)
  let K := 256 * C * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ
  let F := touchingExteriorLinks (s := s) q
  have hSmallE (S : Finset (EL d s N q)) (c : EL d s N q) (hc : TouchLink q c.1.1.1) :
      qd (E S c) SU2.one ≤ ε := by
    by_cases h : c ∈ S
    · simpa only [E, if_pos h] using hSmall' c hc
    · simpa only [E, if_neg h] using hSmall c hc
  have hStep (S : Finset (EL d s N q)) (c : EL d s N q) (hc : c ∉ S) :
      |U (insert c S) - U S| ≤ K * qd (e' c) (e c) := by
    have hSame (b : EL d s N q) (hb : b ≠ c) : E (insert c S) b = E S b := by
      simp only [E, Finset.mem_insert, hb, false_or]
    have hqd (b : EL d s N q) : qd (E (insert c S) b) (E S b) ≤ qd (e' c) (e c) := by
      by_cases h : b = c
      · subst b
        simp only [E, Finset.mem_insert_self, if_true, if_neg hc, le_refl]
      · rw [hSame b h, qd_self]
        exact qd_nonneg _ _
    have hOff (b : EL d s N q) (hb : b.1.1.1 ∉ ({c.1.1.1} : Finset (Link d s N))) :
        E (insert c S) b = E S b :=
      hSame b fun h => hb (Finset.mem_singleton.mpr (congrArg (fun j : EL d s N q => j.1.1.1) h))
    have h := abs_integral_specKV_sub_le_sqrt_beta_mul_exterior_displacement
      hβ hε hscale q (E (insert c S)) (E S) (hSmallE _) (hSmallE _) {c.1.1.1}
      (qd_nonneg (e' c) (e c)) hqd hOff f hf C hC
    rw [Finset.card_singleton, Nat.cast_one, mul_one] at h
    refine h.trans_eq ?_
    unfold K
    ring
  have hTel (S : Finset (EL d s N q)) :
      |U S - U ∅| ≤ K * ∑ c ∈ S, qd (e' c) (e c) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert c S hc ih =>
      rw [show U (insert c S) - U ∅ = (U (insert c S) - U S) + (U S - U ∅) by ring]
      exact (abs_add_le _ _).trans ((add_le_add (hStep S c hc) ih).trans_eq
        (by rw [Finset.sum_insert hc, mul_add]))
  have hKernel : specKV β (fun _ => 1) q (E F) = specKV β (fun _ => 1) q e' :=
    specKV_local β q _ _ _ _ (fun _ _ => rfl) fun c hc => by
      exact if_pos (by simp [F, touchingExteriorLinks, hc])
  have h0 : E ∅ = e := by funext c; simp [E]
  have h := hTel F
  dsimp only [U] at h
  rw [hKernel, h0, abs_sub_comm] at h
  exact h

#print axioms abs_integral_specKV_sub_le_sqrt_beta_mul_touching_displacement

#print axioms abs_integral_specKV_sub_le_sqrt_beta_mul_exterior_displacement

#print axioms integral_specKV_identity_displacement_le_inv_sqrt_beta

#print axioms integral_specKV_identity_displacement_le_gaussian_ratio

#print axioms identity_block_moment_integrand_le_gaussian

#print axioms tiltedZ_identity_block_ge_cubic

end MathIR.YM.BalabanBlockMomentNormalization
