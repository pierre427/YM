/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanBlockExteriorSensitivity

/-! # Endpoint moment bounds for two normalized exponential tilts -/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace MathIR.YM.BalabanBlockWeightedSensitivity

open MathIR.YM.AnisotropicUniformGapAndBlockMixing
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap

private theorem abs_exp_sub_le_weighted (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ (Real.exp a + Real.exp b) * |a - b| := by
  have hOne (x y : ℝ) (hyx : y ≤ x) :
      Real.exp x - Real.exp y ≤ (Real.exp x + Real.exp y) * (x - y) := by
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (x - y)) (Real.exp_nonneg x)
    have he : Real.exp x * Real.exp (-(x - y)) = Real.exp y := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he] at h
    nlinarith [mul_nonneg (Real.exp_nonneg y) (sub_nonneg.mpr hyx)]
  rcases le_total b a with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)), abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hOne a b hab
  · rw [abs_sub_comm (Real.exp a), abs_sub_comm a,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)), abs_of_nonneg (sub_nonneg.mpr hba),
      add_comm (Real.exp a)]
    exact hOne b a hba

private theorem abs_tiltedMeasure_integral_sub_le_endpoint_moments_of_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {h k f : X → ℝ} (hh : Measurable h) (hk : Measurable k) (hf : Measurable f)
    (a b a' b' C : ℝ) (hhlo : ∀ x, a ≤ h x) (hhhi : ∀ x, h x ≤ b)
    (hklo : ∀ x, a' ≤ k x) (hkhi : ∀ x, k x ≤ b')
    (hC : 0 ≤ C) (hfB : ∀ x, |f x| ≤ C)
    (hZ : tiltedZ μ k ≤ tiltedZ μ h) :
    |(∫ x, f x ∂tiltedMeasure μ h) - (∫ x, f x ∂tiltedMeasure μ k)| ≤
      2 * C * ((∫ x, |h x - k x| ∂tiltedMeasure μ h) +
        ∫ x, |h x - k x| ∂tiltedMeasure μ k) := by
  let Z := tiltedZ μ h
  let Z' := tiltedZ μ k
  let m := ∫ x, f x ∂tiltedMeasure μ k
  let D := fun x => |h x - k x|
  have hZ₀ : 0 < Z := tiltedZ_pos μ hh hhlo hhhi
  have hZ'₀ : 0 < Z' := tiltedZ_pos μ hk hklo hkhi
  letI : IsProbabilityMeasure (tiltedMeasure μ h) := isProbabilityMeasure_tiltedMeasure μ hh hhlo hhhi
  letI : IsProbabilityMeasure (tiltedMeasure μ k) := isProbabilityMeasure_tiltedMeasure μ hk hklo hkhi
  have hm : |m| ≤ C := by
    simpa only [m, Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := tiltedMeasure μ k) (f := f) (C := C)
        (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hfB x)
  have hFM (x : X) : |f x - m| ≤ 2 * C := by
    exact (abs_sub _ _).trans (by linarith [hfB x])
  have hD : Measurable D := continuous_abs.measurable.comp (hh.sub hk)
  have hDb (x : X) : |D x| ≤ |b| + |a| + |b'| + |a'| := by
    have hb' := le_abs_self b
    have ha' := neg_abs_le a
    have hb'' := le_abs_self b'
    have ha'' := neg_abs_le a'
    have hhx : |h x| ≤ |b| + |a| := abs_le.mpr ⟨by linarith [hhlo x, abs_nonneg b],
      by linarith [hhhi x, abs_nonneg a]⟩
    have hkx : |k x| ≤ |b'| + |a'| := abs_le.mpr ⟨by linarith [hklo x, abs_nonneg b'],
      by linarith [hkhi x, abs_nonneg a']⟩
    change |(|h x - k x|)| ≤ _
    rw [abs_abs]
    exact (abs_sub _ _).trans (by linarith)
  have hFn (p : X → ℝ) (hp : Measurable p) (lo hi : ℝ) (hplo : ∀ x, lo ≤ p x) (hphi : ∀ x, p x ≤ hi) :
      ∫ x, (f x - m) * Real.exp (p x) ∂μ =
        tiltedZ μ p * ((∫ x, f x ∂tiltedMeasure μ p) - m) := by
    have hfi := integrable_mul_exp_of_bounded μ hp hf hphi hC hfB
    have he := (integrable_exp_of_bounded μ hp hphi).const_mul m
    simp_rw [sub_mul]
    rw [integral_sub hfi he, integral_const_mul, integral_tiltedMeasure_eq μ hp hplo hphi]
    rw [tiltedExpect, mul_sub, mul_div_cancel₀ _ (tiltedZ_pos μ hp hplo hphi).ne', mul_comm (tiltedZ μ p) m]
    rfl
  have hInt₁ := integrable_mul_exp_of_bounded μ hh (hf.sub_const m) hhhi (by positivity : 0 ≤ 2 * C) hFM
  have hInt₂ := integrable_mul_exp_of_bounded μ hk (hf.sub_const m) hkhi (by positivity : 0 ≤ 2 * C) hFM
  have hIntD₁ := integrable_mul_exp_of_bounded μ hh hD hhhi
    (by positivity : 0 ≤ |b| + |a| + |b'| + |a'|) hDb
  have hIntD₂ := integrable_mul_exp_of_bounded μ hk hD hkhi
    (by positivity : 0 ≤ |b| + |a| + |b'| + |a'|) hDb
  have hRep : (∫ x, (f x - m) * (Real.exp (h x) - Real.exp (k x)) ∂μ) =
      Z * ((∫ x, f x ∂tiltedMeasure μ h) - m) := by
    simp_rw [mul_sub]
    rw [integral_sub hInt₁ hInt₂, hFn h hh a b hhlo hhhi, hFn k hk a' b' hklo hkhi]
    change _ - Z' * (m - m) = _
    rw [sub_self, mul_zero, sub_zero, mul_sub]
  have hDom : |(∫ x, (f x - m) * (Real.exp (h x) - Real.exp (k x)) ∂μ)| ≤
      ∫ x, 2 * C * (D x * Real.exp (h x) + D x * Real.exp (k x)) ∂μ := by
    refine abs_integral_le_integral_abs.trans ?_
    have hInt : Integrable (fun x => |(f x - m) * (Real.exp (h x) - Real.exp (k x))|) μ := by
      simpa only [Pi.sub_apply, ← mul_sub] using (hInt₁.sub hInt₂).abs
    have hInt' := (hIntD₁.add hIntD₂).const_mul (2 * C)
    refine integral_mono hInt hInt' fun x => ?_
    rw [abs_mul]
    refine (mul_le_mul (hFM x) (abs_exp_sub_le_weighted (h x) (k x)) (abs_nonneg _) (by positivity)).trans_eq ?_
    dsimp [D]
    ring
  rw [hRep, abs_mul, abs_of_pos hZ₀] at hDom
  rw [integral_const_mul, integral_add hIntD₁ hIntD₂] at hDom
  have hDrep (p : X → ℝ) (hp : Measurable p) (lo hi : ℝ) (hplo : ∀ x, lo ≤ p x) (hphi : ∀ x, p x ≤ hi) :
      (∫ x, D x * Real.exp (p x) ∂μ) = tiltedZ μ p * ∫ x, D x ∂tiltedMeasure μ p := by
    rw [integral_tiltedMeasure_eq μ hp hplo hphi, tiltedExpect, mul_div_cancel₀ _ (tiltedZ_pos μ hp hplo hphi).ne']
  rw [hDrep h hh a b hhlo hhhi, hDrep k hk a' b' hklo hkhi] at hDom
  have hDN : 0 ≤ ∫ x, D x ∂tiltedMeasure μ k := integral_nonneg fun x => abs_nonneg _
  have hZcmp : Z' * (∫ x, D x ∂tiltedMeasure μ k) ≤ Z * ∫ x, D x ∂tiltedMeasure μ k :=
    mul_le_mul_of_nonneg_right hZ hDN
  apply le_of_mul_le_mul_left ?_ hZ₀
  refine hDom.trans ?_
  calc
    _ ≤ 2 * C * (Z * (∫ x, D x ∂tiltedMeasure μ h) + Z * ∫ x, D x ∂tiltedMeasure μ k) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hZcmp) (by positivity)
    _ = _ := by ring

/-- Bounded test means under two normalized tilts are controlled by the
sum of the two endpoint moments of their absolute log-weight difference. -/
theorem abs_tiltedMeasure_integral_sub_le_endpoint_moments
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {h k f : X → ℝ} (hh : Measurable h) (hk : Measurable k) (hf : Measurable f)
    (a b a' b' C : ℝ) (hhlo : ∀ x, a ≤ h x) (hhhi : ∀ x, h x ≤ b)
    (hklo : ∀ x, a' ≤ k x) (hkhi : ∀ x, k x ≤ b')
    (hC : 0 ≤ C) (hfB : ∀ x, |f x| ≤ C) :
    |(∫ x, f x ∂tiltedMeasure μ h) - (∫ x, f x ∂tiltedMeasure μ k)| ≤
      2 * C * ((∫ x, |h x - k x| ∂tiltedMeasure μ h) +
        ∫ x, |h x - k x| ∂tiltedMeasure μ k) := by
  rcases le_total (tiltedZ μ k) (tiltedZ μ h) with hZ | hZ
  · exact abs_tiltedMeasure_integral_sub_le_endpoint_moments_of_le μ hh hk hf a b a' b' C
      hhlo hhhi hklo hkhi hC hfB hZ
  · have h := abs_tiltedMeasure_integral_sub_le_endpoint_moments_of_le μ hk hh hf a' b' a b C
      hklo hkhi hhlo hhhi hC hfB hZ
    rw [abs_sub_comm] at h
    simp_rw [abs_sub_comm (k _)] at h
    rwa [add_comm] at h

private theorem integral_tiltedMeasure_sub_const_eq
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {h : X → ℝ} (hh : Measurable h) (a b c : ℝ) (hlo : ∀ x, a ≤ h x) (hhi : ∀ x, h x ≤ b)
    (f : X → ℝ) :
    (∫ x, f x ∂tiltedMeasure μ (fun x => h x - c)) = ∫ x, f x ∂tiltedMeasure μ h := by
  rw [integral_tiltedMeasure_eq μ (hh.sub_const c)
      (fun x => sub_le_sub_right (hlo x) c) (fun x => sub_le_sub_right (hhi x) c),
    integral_tiltedMeasure_eq μ hh hlo hhi]
  unfold tiltedExpect tiltedZ
  simp_rw [Real.exp_sub, ← mul_div_assoc, integral_div]
  exact div_div_div_cancel_right₀ (Real.exp_pos c).ne' _ _

/-- The endpoint moment bound allows any constant in the log-weight
difference, since normalizing an exponential tilt cancels constant shifts. -/
theorem abs_tiltedMeasure_integral_sub_le_centered_endpoint_moments
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {h k f : X → ℝ} (hh : Measurable h) (hk : Measurable k) (hf : Measurable f)
    (a b a' b' C c : ℝ) (hhlo : ∀ x, a ≤ h x) (hhhi : ∀ x, h x ≤ b)
    (hklo : ∀ x, a' ≤ k x) (hkhi : ∀ x, k x ≤ b')
    (hC : 0 ≤ C) (hfB : ∀ x, |f x| ≤ C) :
    |(∫ x, f x ∂tiltedMeasure μ h) - (∫ x, f x ∂tiltedMeasure μ k)| ≤
      2 * C * ((∫ x, |h x - k x - c| ∂tiltedMeasure μ h) +
        ∫ x, |h x - k x - c| ∂tiltedMeasure μ k) := by
  have hB := abs_tiltedMeasure_integral_sub_le_endpoint_moments μ (hh.sub_const c) hk hf
    (a - c) (b - c) a' b' C (fun x => sub_le_sub_right (hhlo x) c)
    (fun x => sub_le_sub_right (hhhi x) c) hklo hkhi hC hfB
  rw [integral_tiltedMeasure_sub_const_eq μ hh a b c hhlo hhhi f,
    integral_tiltedMeasure_sub_const_eq μ hh a b c hhlo hhhi (fun x => |h x - c - k x|)] at hB
  have hg : (fun x => |h x - c - k x|) = fun x => |h x - k x - c| := by
    funext x
    congr 1
    ring
  simpa only [hg] using hB

open MathIR.YM.BalabanBlockExteriorSensitivity
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage12
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2WilsonMeasureAndGauge

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-- The exact Wilson response is bounded by the two endpoint expectations
of the centred local-action difference, with any reference filling. -/
theorem abs_integral_specKV_sub_le_centered_action_moments (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e e' : EL d s N q → SU2)
    (a₀ : BL d s N q → SU2) (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ a, |f a| ≤ C) :
    let T := fun a => Tloc q (mergeV v q a e) - Tloc q (mergeV v q a e')
    let D := fun a => |T a - T a₀|
    |(∫ a, f a ∂specKV β v q e) - (∫ a, f a ∂specKV β v q e')| ≤
      2 * C * β * ((∫ a, D a ∂specKV β v q e) + ∫ a, D a ∂specKV β v q e') := by
  let T := fun a => Tloc q (mergeV v q a e) - Tloc q (mergeV v q a e')
  let H := fun w : EL d s N q → SU2 => fun a => -(β * Tloc q (mergeV v q a w))
  have hM (w : EL d s N q → SU2) : Measurable (H w) :=
    (((continuous_Tloc q).measurable.comp (measurable_mergeV_left v q w)).const_mul β).neg
  have hLow (w : EL d s N q → SU2) (a : BL d s N q → SU2) : -(β * wdMax d s N) ≤ H w a :=
    neg_le_neg (mul_le_mul_of_nonneg_left (Tloc_le_wdMax q _) hβ)
  have hHigh (w : EL d s N q → SU2) (a : BL d s N q → SU2) : H w a ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg hβ (Tloc_nonneg q _))
  have hGap (a : BL d s N q → SU2) : |H e a - H e' a - (-β * T a₀)| = β * |T a - T a₀| := by
    rw [show H e a - H e' a - (-β * T a₀) = -β * (T a - T a₀) by dsimp [H, T]; ring,
      abs_mul, abs_neg, abs_of_nonneg hβ]
  have h := abs_tiltedMeasure_integral_sub_le_centered_endpoint_moments
    (prodHaar (BL d s N q)) (hM e) (hM e') hf _ _ _ _ C (-β * T a₀)
    (hLow e) (hHigh e) (hLow e') (hHigh e') ((abs_nonneg (f a₀)).trans (hC a₀)) hC
  rw [← specKV_eq_tiltedMeasure β hβ v q e, ← specKV_eq_tiltedMeasure β hβ v q e'] at h
  simp_rw [hGap, integral_const_mul] at h
  convert h using 1
  ring

/-- Sum of the chordal displacements of the block's free links. -/
noncomputable def blockChordDisplacement (q : Block d N) (a₀ a : BL d s N q → SU2) : ℝ :=
  ∑ c, qd (a c) (a₀ c)

private theorem integrable_blockChordDisplacement (q : Block d N) (a₀ : BL d s N q → SU2)
    (μ : Measure (BL d s N q → SU2)) [IsFiniteMeasure μ] :
    Integrable (blockChordDisplacement q a₀) μ := by
  have hM (c : BL d s N q) : Measurable fun a : BL d s N q → SU2 => qd (a c) (a₀ c) := by
    have hSq (p r : SU2) :
        qd p r = Real.sqrt ((p.a0 - r.a0) ^ 2 + (p.a1 - r.a1) ^ 2 +
          (p.a2 - r.a2) ^ 2 + (p.a3 - r.a3) ^ 2) := by
      rw [← qd_sq, Real.sqrt_sq (qd_nonneg _ _)]
    simp_rw [hSq]
    have hEval : Measurable fun a : BL d s N q → SU2 => a c := measurable_pi_apply c
    exact Real.continuous_sqrt.measurable.comp
      (((((SU2.measurable_a0.comp hEval).sub_const _).pow_const 2).add
          (((SU2.measurable_a1.comp hEval).sub_const _).pow_const 2)).add
        (((SU2.measurable_a2.comp hEval).sub_const _).pow_const 2) |>.add
        (((SU2.measurable_a3.comp hEval).sub_const _).pow_const 2))
  have hB (p q : SU2) : qd p q ≤ 2 := by
    rw [← norm_gaugeToPhys_sub]
    exact (norm_sub_le _ _).trans_eq (by norm_num [MathIR.YM.SU2PhysicalWilson.SU2.norm_val])
  refine Integrable.of_bound (Finset.measurable_sum _ fun c _ => hM c).aestronglyMeasurable
    (2 * Fintype.card (BL d s N q)) (Filter.Eventually.of_forall fun a => ?_)
  rw [blockChordDisplacement, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun c _ => qd_nonneg _ _)]
  calc
    _ ≤ ∑ _c : BL d s N q, (2 : ℝ) := Finset.sum_le_sum fun c _ => hB (a c) (a₀ c)
    _ = _ := by simp [mul_comm]

/-- Local Wilson response is controlled by the mean filling displacement
under the two exact endpoint kernels and by the changed exterior support. -/
theorem abs_integral_specKV_sub_le_block_displacement_moments (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e e' : EL d s N q → SU2)
    (a₀ : BL d s N q → SU2) (E : Finset (Link d s N)) {B : ℝ} (hB : 0 ≤ B)
    (hOutside : ∀ c, qd (e c) (e' c) ≤ B)
    (hUnchanged : ∀ c : EL d s N q, c.1.1.1 ∉ E → e c = e' c)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a| ≤ C) :
    let R := blockChordDisplacement q a₀
    |(∫ a, f a ∂specKV β v q e) - (∫ a, f a ∂specKV β v q e')| ≤
      128 * C * β * B * d * E.card *
        ((∫ a, R a ∂specKV β v q e) + ∫ a, R a ∂specKV β v q e') := by
  let R := blockChordDisplacement q a₀
  let T := fun a => Tloc q (mergeV v q a e) - Tloc q (mergeV v q a e')
  let D := fun a => |T a - T a₀|
  let K : ℝ := 64 * B * d * E.card
  have hR (a : BL d s N q → SU2) : 0 ≤ R a := Finset.sum_nonneg fun c _ => qd_nonneg _ _
  have hD (a : BL d s N q → SU2) : D a ≤ K * R a := by
    let aPair := fun i : Bool => if i then a else a₀
    let ePair := fun j : Bool => if j then e else e'
    have h := abs_Tloc_mixed_le_of_block_and_exterior_changes v q aPair ePair E (hR a) hB
      (fun c => by
        simp only [aPair, Bool.false_eq_true, if_true, if_false]
        exact Finset.single_le_sum (fun j _ => qd_nonneg (a j) (a₀ j)) (Finset.mem_univ c))
      (fun c => by simpa [ePair] using hOutside c)
      (fun c hc => by simpa [ePair] using hUnchanged c hc)
    simpa [D, T, aPair, ePair, K, mul_left_comm, mul_comm, mul_assoc] using h
  have hMean (w : EL d s N q → SU2) :
      (∫ a, D a ∂specKV β v q w) ≤ K * ∫ a, R a ∂specKV β v q w := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      ((integrable_blockChordDisplacement q a₀ _).const_mul K) (Filter.Eventually.of_forall hD)
  have hC₀ : 0 ≤ C := (abs_nonneg (f a₀)).trans (hC a₀)
  calc
    _ ≤ 2 * C * β * ((∫ a, D a ∂specKV β v q e) + ∫ a, D a ∂specKV β v q e') :=
      abs_integral_specKV_sub_le_centered_action_moments β hβ v q e e' a₀ f hf C hC
    _ ≤ 2 * C * β * (K * (∫ a, R a ∂specKV β v q e) + K * ∫ a, R a ∂specKV β v q e') :=
      mul_le_mul_of_nonneg_left (add_le_add (hMean e) (hMean e')) (by positivity)
    _ = _ := by dsimp [K]; ring

#print axioms abs_integral_specKV_sub_le_block_displacement_moments

#print axioms abs_integral_specKV_sub_le_centered_action_moments

#print axioms abs_tiltedMeasure_integral_sub_le_centered_endpoint_moments

#print axioms abs_tiltedMeasure_integral_sub_le_endpoint_moments

end MathIR.YM.BalabanBlockWeightedSensitivity
