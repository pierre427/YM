/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanBlockExteriorSensitivity
import MathIR.YM.BalabanStage14PrescribedLocal
import Mathlib.Probability.ConditionalProbability

/-! # Exact one-block Wilson kernels on a common filling set -/

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanBlockRestrictedExteriorSensitivity

open MathIR.YM.AnisotropicUniformGapAndBlockMixing
open MathIR.YM.BalabanBlockExteriorSensitivity
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanStage14
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap

private theorem probability_smul_unique {X : Type*} [MeasurableSpace X]
    (m : Measure X) (c c' : ℝ≥0∞) (hc : IsProbabilityMeasure (c • m))
    (hc' : IsProbabilityMeasure (c' • m)) : c • m = c' • m := by
  have h : c * m Set.univ = 1 := hc.measure_univ
  have h' : c' * m Set.univ = 1 := hc'.measure_univ
  have hm₀ : m Set.univ ≠ 0 := by
    intro hz
    simp [hz] at h
  have hm_top : m Set.univ ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.mul_top'] at h
    split at h <;> simp_all
  have heq : c = c' := (ENNReal.mul_left_inj hm₀ hm_top).mp (h.trans h'.symm)
  rw [heq]

private theorem cond_tiltedMeasure_eq_tiltedMeasure_cond {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (S : Set X) (hS : MeasurableSet S)
    (h₀ : μ S ≠ 0) (h k : X → ℝ) (hk : Measurable k) (lo hi : ℝ)
    (hlo : ∀ x, lo ≤ k x) (hhi : ∀ x, k x ≤ hi)
    (hAgree : ∀ x ∈ S, k x = h x) (hPos : tiltedMeasure μ h S ≠ 0)
    (hFin : IsFiniteMeasure (tiltedMeasure μ h)) :
    ProbabilityTheory.cond (tiltedMeasure μ h) S = tiltedMeasure (ProbabilityTheory.cond μ S) k := by
  letI := hFin
  letI : IsProbabilityMeasure (ProbabilityTheory.cond μ S) := cond_isProbabilityMeasure h₀
  let m := (μ.restrict S).withDensity (fun x => ENNReal.ofReal (Real.exp (h x)))
  have hDensity :
      (μ.restrict S).withDensity (fun x => ENNReal.ofReal (Real.exp (k x))) = m := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [hAgree x hx]
  let c := (tiltedMeasure μ h S)⁻¹ * (ENNReal.ofReal (tiltedZ μ h))⁻¹
  let c' := (ENNReal.ofReal (tiltedZ (ProbabilityTheory.cond μ S) k))⁻¹ * (μ S)⁻¹
  have hLeft : ProbabilityTheory.cond (tiltedMeasure μ h) S = c • m := by
    unfold ProbabilityTheory.cond
    conv_lhs => arg 2; rw [tiltedMeasure, Measure.restrict_smul, restrict_withDensity hS]
    rw [smul_smul]
  have hRight : tiltedMeasure (ProbabilityTheory.cond μ S) k = c' • m := by
    unfold tiltedMeasure
    rw [show (ProbabilityTheory.cond μ S).withDensity (fun x => ENNReal.ofReal (Real.exp (k x))) =
      (μ S)⁻¹ • (μ.restrict S).withDensity (fun x => ENNReal.ofReal (Real.exp (k x))) by
        rw [ProbabilityTheory.cond, withDensity_smul_measure]]
    rw [hDensity, smul_smul]
  rw [hLeft, hRight]
  exact probability_smul_unique m c c'
    (hLeft ▸ cond_isProbabilityMeasure hPos)
    (hRight ▸ isProbabilityMeasure_tiltedMeasure _ hk hlo hhi)

/-- The expectation error from conditioning a bounded signed observable
on a positive-probability set is controlled by its complement mass. -/
theorem abs_integral_sub_cond_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (S : Set X) (hS : MeasurableSet S)
    (h₀ : μ S ≠ 0) (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    |(∫ x, f x ∂μ) - (∫ x, f x ∂ProbabilityTheory.cond μ S)| ≤ 2 * C * μ.real Sᶜ := by
  letI : IsProbabilityMeasure (ProbabilityTheory.cond μ S) := cond_isProbabilityMeasure h₀
  have hfb : ∀ x, ‖f x‖ ≤ C := fun x => by simpa only [Real.norm_eq_abs] using hC x
  have hfInt : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall hfb)
  have hMass : μ.real Sᶜ = 1 - μ.real S := by rw [measureReal_compl hS, probReal_univ]
  have hPos : μ.real S ≠ 0 := (ENNReal.toReal_pos h₀ (measure_ne_top μ S)).ne'
  have hIn : μ.real S * (∫ x, f x ∂ProbabilityTheory.cond μ S) = ∫ x in S, f x ∂μ := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    change μ.real S * ((μ.real S)⁻¹ * (∫ x in S, f x ∂μ)) = _
    rw [← mul_assoc, mul_inv_cancel₀ hPos, one_mul]
  have hCond : |∫ x, f x ∂ProbabilityTheory.cond μ S| ≤ C := by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := ProbabilityTheory.cond μ S) (f := f) (C := C)
        (Filter.Eventually.of_forall hfb)
  have hTail : |∫ x in Sᶜ, f x ∂μ| ≤ C * μ.real Sᶜ := by
    simpa only [Real.norm_eq_abs, Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using
      norm_integral_le_of_norm_le_const (μ := μ.restrict Sᶜ) (f := f) (C := C)
        (Filter.Eventually.of_forall hfb)
  have hEq : (∫ x, f x ∂μ) - (∫ x, f x ∂ProbabilityTheory.cond μ S) =
      (∫ x in Sᶜ, f x ∂μ) - μ.real Sᶜ * (∫ x, f x ∂ProbabilityTheory.cond μ S) := by
    rw [← integral_add_compl hS hfInt, ← hIn, hMass]
    ring
  rw [hEq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (measureReal_nonneg (μ := μ))]
  calc
    _ ≤ C * μ.real Sᶜ + μ.real Sᶜ * C :=
      add_le_add hTail (mul_le_mul_of_nonneg_left hCond (measureReal_nonneg (μ := μ)))
    _ = _ := by ring

#print axioms abs_integral_sub_cond_le

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-- Conditioning an exact one-block Wilson kernel on a common filling set
gives a normalized tilt of product Haar conditioned on that same set.
Outside the set the measurable log weight can be continued arbitrarily. -/
theorem cond_specKV_eq_tiltedMeasure_cond (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e : EL d s N q → SU2)
    (S : Set (BL d s N q → SU2)) (hS : MeasurableSet S)
    (h₀ : prodHaar (BL d s N q) S ≠ 0) (hPos : specKV β v q e S ≠ 0)
    (k : (BL d s N q → SU2) → ℝ) (hk : Measurable k) (lo hi : ℝ)
    (hlo : ∀ x, lo ≤ k x) (hhi : ∀ x, k x ≤ hi)
    (hAgree : ∀ x ∈ S, k x = -(β * Tloc q (mergeV v q x e))) :
    ProbabilityTheory.cond (specKV β v q e) S = tiltedMeasure (ProbabilityTheory.cond (prodHaar (BL d s N q)) S) k := by
  have hEq := specKV_eq_tiltedMeasure β hβ v q e
  rw [hEq] at hPos ⊢
  exact cond_tiltedMeasure_eq_tiltedMeasure_cond _ S hS h₀ _ k hk lo hi hlo hhi hAgree hPos
    (hEq ▸ (inferInstance : IsFiniteMeasure (specKV β v q e)))

/-- An action-oscillation bound on a shared filling set controls the
full one-block expectations up to the two exact complement probabilities. -/
theorem abs_integral_specKV_sub_le_of_local_action_osc_on (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e e' : EL d s N q → SU2)
    (S : Set (BL d s N q → SU2)) (hS : MeasurableSet S)
    (h₀ : prodHaar (BL d s N q) S ≠ 0)
    (hPos : specKV β v q e S ≠ 0) (hPos' : specKV β v q e' S ≠ 0)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (C D : ℝ)
    (hC : ∀ a, |f a| ≤ C)
    (hOsc : ∀ a ∈ S, ∀ b ∈ S,
      |(Tloc q (mergeV v q a e) - Tloc q (mergeV v q a e')) -
        (Tloc q (mergeV v q b e) - Tloc q (mergeV v q b e'))| ≤ D) :
    |(∫ a, f a ∂specKV β v q e) - (∫ a, f a ∂specKV β v q e')| ≤
      (1 / 4 : ℝ) * (β * D) * (2 * C) +
        2 * C * ((specKV β v q e).real Sᶜ + (specKV β v q e').real Sᶜ) := by
  classical
  have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => by simp [h] at h₀
  obtain ⟨a₀, ha₀⟩ := hne
  let clip := fun a : BL d s N q → SU2 => if a ∈ S then a else a₀
  have hclip : Measurable clip := measurable_id.piecewise hS measurable_const
  have hclipMem (a : BL d s N q → SU2) : clip a ∈ S := by
    by_cases h : a ∈ S <;> simp [clip, h, ha₀]
  let k := fun w : EL d s N q → SU2 => fun a => -(β * Tloc q (mergeV v q (clip a) w))
  have hk (w : EL d s N q → SU2) : Measurable (k w) :=
    ((((continuous_Tloc q).measurable.comp (measurable_mergeV_left v q w)).comp hclip).const_mul β).neg
  have hlo (w : EL d s N q → SU2) (a : BL d s N q → SU2) : -(β * wdMax d s N) ≤ k w a :=
    neg_le_neg (mul_le_mul_of_nonneg_left (Tloc_le_wdMax q _) hβ)
  have hhi (w : EL d s N q → SU2) (a : BL d s N q → SU2) : k w a ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg hβ (Tloc_nonneg q _))
  have hAgree (w : EL d s N q → SU2) (a : BL d s N q → SU2) (ha : a ∈ S) :
      k w a = -(β * Tloc q (mergeV v q a w)) := by simp [k, clip, ha]
  have hp (a b : BL d s N q → SU2) : |(k e a - k e' a) - (k e b - k e' b)| ≤ β * D := by
    have hEq : (k e a - k e' a) - (k e b - k e' b) =
        -β * ((Tloc q (mergeV v q (clip a) e) - Tloc q (mergeV v q (clip a) e')) -
          (Tloc q (mergeV v q (clip b) e) - Tloc q (mergeV v q (clip b) e'))) := by
      dsimp only [k]
      ring
    rw [hEq, abs_mul, abs_neg, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left (hOsc _ (hclipMem a) _ (hclipMem b)) hβ
  let ρ := ProbabilityTheory.cond (prodHaar (BL d s N q)) S
  letI : IsProbabilityMeasure ρ := cond_isProbabilityMeasure h₀
  let μ := specKV β v q e
  let ν := specKV β v q e'
  have hMean (w : EL d s N q → SU2) (hw : specKV β v q w S ≠ 0) :
      (∫ a, f a ∂ProbabilityTheory.cond (specKV β v q w) S) = tiltedExpect ρ (k w) f := by
    rw [cond_specKV_eq_tiltedMeasure_cond β hβ v q w S hS h₀ hw (k w)
      (hk w) _ _ (hlo w) (hhi w) (hAgree w)]
    exact integral_tiltedMeasure_eq ρ (hk w) (hlo w) (hhi w) f
  have hCtr : |(∫ a, f a ∂ProbabilityTheory.cond μ S) - (∫ a, f a ∂ProbabilityTheory.cond ν S)| ≤
      (1 / 4 : ℝ) * (β * D) * (2 * C) := by
    rw [show (∫ a, f a ∂ProbabilityTheory.cond μ S) = _ from hMean e hPos,
      show (∫ a, f a ∂ProbabilityTheory.cond ν S) = _ from hMean e' hPos']
    simpa only [sub_neg_eq_add, two_mul] using tiltedExpect_diff_le_quarter_osc_of_pair_bound ρ
      (hk e) (hk e') (hlo e') (hhi e') hp hf
      (fun a => (abs_le.mp (hC a)).1) (fun a => (abs_le.mp (hC a)).2)
  let F (law : Measure (BL d s N q → SU2)) := ∫ a, f a ∂law
  change |F μ - F ν| ≤ _
  have hEq : F μ - F ν = (F μ - F (ProbabilityTheory.cond μ S)) +
      (F (ProbabilityTheory.cond μ S) - F (ProbabilityTheory.cond ν S)) -
      (F ν - F (ProbabilityTheory.cond ν S)) := by ring
  rw [hEq]
  have hμ := abs_integral_sub_cond_le μ S hS hPos f hf C hC
  have hν := abs_integral_sub_cond_le ν S hS hPos' f hf C hC
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  linarith [hCtr, hμ, hν]

private theorem specKV_apply_ne_zero_of_prodHaar (β : ℝ)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e : EL d s N q → SU2)
    (S : Set (BL d s N q → SU2)) (hS : MeasurableSet S)
    (h₀ : prodHaar (BL d s N q) S ≠ 0) :
    specKV β v q e S ≠ 0 := by
  rw [specKV, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hS]
  refine mul_ne_zero (ENNReal.inv_ne_zero.mpr (specZV_ne β v q e).2) (ne_of_gt ?_)
  have hLower : ENNReal.ofReal (Real.exp (-(|β| * wdMax d s N))) * prodHaar (BL d s N q) S ≤
      ∫⁻ a in S, boltz β (mergeV v q a e) ∂prodHaar (BL d s N q) := by
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    exact lintegral_mono fun a => (boltz_bounds β (mergeV v q a e)).1
  exact (pos_iff_ne_zero.mpr (mul_ne_zero ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') h₀)).trans_le hLower

/-- A positive-Haar filling set of chordal diameter A gives full-kernel
response at order β A B times changed exterior support, plus both exact tails. -/
theorem abs_integral_specKV_sub_le_of_changes_on (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e e' : EL d s N q → SU2)
    (S : Set (BL d s N q → SU2)) (hS : MeasurableSet S)
    (h₀ : prodHaar (BL d s N q) S ≠ 0)
    (E : Finset (Link d s N)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hDiameter : ∀ a ∈ S, ∀ b ∈ S, ∀ c, qd (a c) (b c) ≤ A)
    (hOutside : ∀ c, qd (e c) (e' c) ≤ B)
    (hUnchanged : ∀ c : EL d s N q, c.1.1.1 ∉ E → e c = e' c)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ a, |f a| ≤ C) :
    |(∫ a, f a ∂specKV β v q e) - (∫ a, f a ∂specKV β v q e')| ≤
      32 * β * A * B * d * E.card * C +
        2 * C * ((specKV β v q e).real Sᶜ + (specKV β v q e').real Sᶜ) := by
  have hOsc (a : BL d s N q → SU2) (ha : a ∈ S) (b : BL d s N q → SU2) (hb : b ∈ S) :
      |(Tloc q (mergeV v q a e) - Tloc q (mergeV v q a e')) -
        (Tloc q (mergeV v q b e) - Tloc q (mergeV v q b e'))| ≤ 64 * A * B * d * E.card := by
    let aPair := fun i : Bool => if i then a else b
    let ePair := fun j : Bool => if j then e else e'
    have h := abs_Tloc_mixed_le_of_block_and_exterior_changes v q aPair ePair E hA hB
      (fun c => by simpa [aPair] using hDiameter a ha b hb c)
      (fun c => by simpa [ePair] using hOutside c)
      (fun c hc => by simpa [ePair] using hUnchanged c hc)
    simpa [aPair, ePair] using h
  convert abs_integral_specKV_sub_le_of_local_action_osc_on β hβ v q e e' S hS h₀
    (specKV_apply_ne_zero_of_prodHaar β v q e S hS h₀)
    (specKV_apply_ne_zero_of_prodHaar β v q e' S hS h₀)
    f hf C (64 * A * B * d * E.card) hC hOsc using 1
  ring

/-- A common chordal ball gives the mixed displacement bound with its
diameter and the two exact probabilities of leaving that ball. -/
theorem abs_integral_specKV_sub_le_of_changes_on_nearBall (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e e' : EL d s N q → SU2)
    (a₀ : BL d s N q → SU2) {δ : ℝ} (hδ : 0 < δ)
    (E : Finset (Link d s N)) {B : ℝ} (hB : 0 ≤ B)
    (hOutside : ∀ c, qd (e c) (e' c) ≤ B)
    (hUnchanged : ∀ c : EL d s N q, c.1.1.1 ∉ E → e c = e' c)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ a, |f a| ≤ C) :
    let S := nearBall a₀ δ
    |(∫ a, f a ∂specKV β v q e) - (∫ a, f a ∂specKV β v q e')| ≤
      64 * β * δ * B * d * E.card * C +
        2 * C * ((specKV β v q e).real Sᶜ + (specKV β v q e').real Sᶜ) := by
  let S := nearBall a₀ δ
  have h₀ : prodHaar (BL d s N q) S ≠ 0 := by
    intro h
    have hp := prodHaar_nearBall_ge a₀ hδ
    change _ ≤ (prodHaar (BL d s N q) S).toReal at hp
    rw [h, ENNReal.toReal_zero] at hp
    have hpos : 0 < (1 / ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)) ^ Fintype.card (BL d s N q) := by positivity
    exact (not_lt_of_ge hp) hpos
  have hDiameter (a : BL d s N q → SU2) (ha : a ∈ S) (b : BL d s N q → SU2) (hb : b ∈ S)
      (c : BL d s N q) : qd (a c) (b c) ≤ 2 * δ := by
    have h₁ := (mem_nearBall a₀ hδ.le a).mp ha c
    have h₂ := (mem_nearBall a₀ hδ.le b).mp hb c
    linarith [qd_triangle (a c) (a₀ c) (b c), qd_comm (a₀ c) (b c)]
  convert abs_integral_specKV_sub_le_of_changes_on β hβ v q e e' S
    (measurableSet_nearBall _ _) h₀ E (show 0 ≤ 2 * δ by positivity) hB
    hDiameter hOutside hUnchanged f hf C hC using 1
  ring

/-- A local action sublevel set contained in the filling ball transfers
the explicit Wilson large-field bound to the ball's actual complement. -/
theorem specKV_real_compl_nearBall_le_lf {β θ θ₀ : ℝ} (hβ : 1 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e : EL d s N q → SU2)
    (a₀ : BL d s N q → SU2) (δ : ℝ) (hCert : Tloc q (mergeV v q a₀ e) ≤ θ₀)
    (hContain : ∀ a, Tloc q (mergeV v q a e) ≤ θ → a ∈ nearBall a₀ δ) :
    (specKV β v q e).real (nearBall a₀ δ)ᶜ ≤ lfBound d s β θ θ₀ := by
  have hsub : (nearBall a₀ δ)ᶜ ⊆ {a | θ < Tloc q (mergeV v q a e)} := by
    intro a ha
    change a ∉ nearBall a₀ δ at ha
    exact lt_of_not_ge fun ht => ha (hContain a ht)
  have hm : specKV β v q e (nearBall a₀ δ)ᶜ ≤ ENNReal.ofReal (lfBound d s β θ θ₀) :=
    (measure_mono hsub).trans (specKV_tail_le_lf hβ v q e a₀ hCert)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_ofReal (show 0 ≤ lfBound d s β θ θ₀ by unfold lfBound; positivity)] at hr
  exact hr

/-- Chordal size of a block link is controlled by the exact local action
and the size of the exterior on the touching plaquettes. -/
theorem qd_block_link_le_Tloc_of_touching
    (q : Block d N) (a : BL d s N q → SU2) (e : EL d s N q → SU2) {ε : ℝ} (hε : 0 ≤ ε)
    (hSmall : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε)
    (c : BL d s N q) :
    qd (a c) SU2.one ≤ (regConst d s : ℝ) *
      (Real.sqrt (2 * Tloc q (mergeV (fun _ => 1) q a e)) + 4 * ε) := by
  classical
  let e₀ := fun c : EL d s N q => if TouchLink q c.1.1.1 then e c else SU2.one
  have hSmall₀ (c : EL d s N q) : qd (e₀ c) SU2.one ≤ ε := by
    by_cases hc : TouchLink q c.1.1.1
    · simpa only [e₀, if_pos hc] using hSmall c hc
    · simpa only [e₀, if_neg hc, qd_self] using hε
  have hLoc := Tloc_mergeV_congr q (fun _ => 1) (fun _ => 1) e₀ e
    (fun _ _ => rfl) (fun c hc => if_pos hc) a
  have hLink := qd_link_le_Tloc q a e₀ hε hSmall₀ c.1.1.1
  rwa [← mergeV_one, mergeV_block, hLoc] at hLink

/-- Quadratic control of the native filling at identity coarse field,
with a constant depending on the block size and independent of torus volume. -/
theorem sum_sq_qd_block_le_Tloc_of_touching
    (q : Block d N) (a : BL d s N q → SU2) (e : EL d s N q → SU2) {ε : ℝ} (hε : 0 ≤ ε)
    (hSmall : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε) :
    (∑ c, qd (a c) SU2.one ^ 2) ≤
      (Fintype.card (BL d s N q) : ℝ) * (regConst d s : ℝ) ^ 2 *
        (4 * Tloc q (mergeV (fun _ => 1) q a e) + 32 * ε ^ 2) := by
  let T := Tloc q (mergeV (fun _ => 1) q a e)
  have hT : 0 ≤ T := Tloc_nonneg q _
  have hSq : (Real.sqrt (2 * T) + 4 * ε) ^ 2 ≤ 4 * T + 32 * ε ^ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 2 * T by positivity), sq_nonneg (Real.sqrt (2 * T) - 4 * ε)]
  have hTerm (c : BL d s N q) :
      qd (a c) SU2.one ^ 2 ≤ (regConst d s : ℝ) ^ 2 * (4 * T + 32 * ε ^ 2) := by
    have h := pow_le_pow_left₀ (qd_nonneg _ _) (qd_block_link_le_Tloc_of_touching q a e hε hSmall c) 2
    change _ ≤ ((regConst d s : ℝ) * (Real.sqrt (2 * T) + 4 * ε)) ^ 2 at h
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left hSq (by positivity))
  calc
    _ ≤ ∑ _c : BL d s N q, (regConst d s : ℝ) ^ 2 * (4 * T + 32 * ε ^ 2) :=
      Finset.sum_le_sum fun c _ => hTerm c
    _ = _ := by simp [T, mul_assoc]

#print axioms sum_sq_qd_block_le_Tloc_of_touching

/-- At identity coarse field, a small touching exterior and a local
action threshold give an actual one-block tail for the identity-centred
filling ball. Exterior links off the touching plaquettes are unrestricted. -/
theorem specKV_real_compl_identityBall_le_lf_of_touching {β θ θ₀ ε δ : ℝ}
    (hβ : 1 ≤ β) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (q : Block d N) (e : EL d s N q → SU2)
    (hSmall : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε)
    (hRadius : (regConst d s : ℝ) * (Real.sqrt (2 * θ) + 4 * ε) ≤ δ)
    (hCert : Tloc q (mergeV (fun _ => 1) q (fun _ => 1) e) ≤ θ₀) :
    (specKV β (fun _ => 1) q e).real (nearBall (fun _ => 1) δ)ᶜ ≤ lfBound d s β θ θ₀ := by
  refine specKV_real_compl_nearBall_le_lf hβ (fun _ => 1) q e (fun _ => 1) δ hCert fun a ha => ?_
  refine (mem_nearBall (fun _ => 1) hδ a).mpr fun c => ?_
  have hLink := qd_block_link_le_Tloc_of_touching q a e hε hSmall c
  have hSqrt : Real.sqrt (2 * Tloc q (mergeV (fun _ => 1) q a e)) ≤ Real.sqrt (2 * θ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hreg : 0 ≤ (regConst d s : ℝ) := Nat.cast_nonneg _
  exact hLink.trans ((mul_le_mul_of_nonneg_left (add_le_add hSqrt (le_refl (4 * ε))) hreg).trans hRadius)

/-- For two small touching exteriors at identity coarse field, the
full Wilson response has the mixed displacement bound and explicit tails. -/
theorem abs_integral_specKV_sub_le_of_small_touching {β θ θ₀ ε δ : ℝ}
    (hβ : 1 ≤ β) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (q : Block d N) (e e' : EL d s N q → SU2)
    (hSmall : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε)
    (hSmall' : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e' c) SU2.one ≤ ε)
    (hRadius : (regConst d s : ℝ) * (Real.sqrt (2 * θ) + 4 * ε) ≤ δ)
    (hCert : Tloc q (mergeV (fun _ => 1) q (fun _ => 1) e) ≤ θ₀)
    (hCert' : Tloc q (mergeV (fun _ => 1) q (fun _ => 1) e') ≤ θ₀)
    (E : Finset (Link d s N)) {B : ℝ} (hB : 0 ≤ B)
    (hOutside : ∀ c, qd (e c) (e' c) ≤ B)
    (hUnchanged : ∀ c : EL d s N q, c.1.1.1 ∉ E → e c = e' c)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a| ≤ C) :
    |(∫ a, f a ∂specKV β (fun _ => 1) q e) - (∫ a, f a ∂specKV β (fun _ => 1) q e')| ≤
      64 * β * δ * B * d * E.card * C + 4 * C * lfBound d s β θ θ₀ := by
  have hβ₀ : 0 ≤ β := by linarith
  have hC₀ : 0 ≤ C := (abs_nonneg (f (fun _ => 1))).trans (hC (fun _ => 1))
  have hp := specKV_real_compl_identityBall_le_lf_of_touching hβ hε hδ.le q e hSmall hRadius hCert
  have hp' := specKV_real_compl_identityBall_le_lf_of_touching hβ hε hδ.le q e' hSmall' hRadius hCert'
  refine (abs_integral_specKV_sub_le_of_changes_on_nearBall β hβ₀ (fun _ => 1) q e e' (fun _ => 1)
    hδ E hB hOutside hUnchanged f hf C hC).trans ?_
  have hTail := mul_le_mul_of_nonneg_left (add_le_add hp hp') (show 0 ≤ 2 * C by positivity)
  linarith

private theorem qd_mergeV_off_le_of_touching (q : Block d N) (a : BL d s N q → SU2)
    (e : EL d s N q → SU2) {ε : ℝ} (hε : 0 ≤ ε)
    (hSmall : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε)
    (ℓ : Link d s N) (hT : TouchLink q ℓ) (hOff : ℓ ∉ Bset d s N q) :
    qd (mergeV (fun _ => 1) q a e ℓ) SU2.one ≤ ε := by
  by_cases hx : IsAx ℓ
  · obtain ⟨qμ, rfl⟩ := hx
    rw [mergeV_axLink, BalabanStage4Regularity.one_def, qd_self]
    exact hε
  by_cases ht : IsTree ℓ
  · rw [mergeV_tree _ _ _ _ ht, BalabanStage4Regularity.one_def, qd_self]
    exact hε
  have hb : blk ℓ.1 ≠ q := fun h => hOff (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨ht, hx⟩, h⟩⟩)
  let c : EL d s N q := ⟨⟨⟨ℓ, ht⟩, hx⟩, hb⟩
  change qd (mergeV (fun _ => 1) q a e c.1.1.1) SU2.one ≤ ε
  rw [mergeV_ext]
  exact hSmall c hT

set_option maxHeartbeats 600000 in
/-- The local Wilson action has a quadratic upper bound in the interior
chordal displacement and the touching exterior size. -/
theorem Tloc_le_sum_sq_qd_block_of_touching
    (q : Block d N) (a : BL d s N q → SU2) (e : EL d s N q → SU2)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hSmall : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε) :
    Tloc q (mergeV (fun _ => 1) q a e) ≤
      64 * (d : ℝ) * Fintype.card (BL d s N q) * ((∑ c, qd (a c) SU2.one ^ 2) + ε ^ 2) := by
  let R := ∑ c : BL d s N q, qd (a c) SU2.one ^ 2
  have hR₀ : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hBlock (c : BL d s N q) : qd (a c) SU2.one ≤ Real.sqrt R := by
    have hc : qd (a c) SU2.one ^ 2 ≤ R :=
      Finset.single_le_sum (fun j _ => sq_nonneg (qd (a j) SU2.one)) (Finset.mem_univ c)
    exact Real.le_sqrt_of_sq_le hc
  have hNot := Tloc_le_ball (Real.sqrt_nonneg R) hε (fun _ => 1) q e a hBlock
    (qd_mergeV_off_le_of_touching q a e hε hSmall)
  have hSq : (Real.sqrt R + ε) ^ 2 ≤ 2 * (R + ε ^ 2) := by
    nlinarith [Real.sq_sqrt hR₀, sq_nonneg (Real.sqrt R - ε)]
  calc
    _ ≤ 8 * (Real.sqrt R + ε) ^ 2 * (4 * d * Fintype.card (BL d s N q)) := hNot
    _ ≤ 8 * (2 * (R + ε ^ 2)) * (4 * d * Fintype.card (BL d s N q)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (by norm_num)) (by positivity)
    _ = _ := by ring

#print axioms Tloc_le_sum_sq_qd_block_of_touching

/-- At identity coarse field, the identity filling gives a local-action
certificate from the size of the exterior links touching the block. -/
theorem Tloc_identity_filling_le_of_touching
    (q : Block d N) (e : EL d s N q → SU2) {ε : ℝ} (hε : 0 ≤ ε)
    (hSmall : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε) :
    Tloc q (mergeV (fun _ => 1) q (fun _ => 1) e) ≤ 32 * ε ^ 2 * (d : ℝ) ^ 2 * (s : ℝ) ^ d := by
  have h := Tloc_le_ball (δ := 0) (ρ := ε) le_rfl hε (fun _ => 1) q e (fun _ => 1)
    (fun _ => by rw [BalabanStage4Regularity.one_def, qd_self])
    (qd_mergeV_off_le_of_touching q (fun _ => 1) e hε hSmall)
  rw [zero_add] at h
  refine h.trans ?_
  have hc := mul_le_mul_of_nonneg_left (card_BL_le (s := s) q)
    (show 0 ≤ 32 * ε ^ 2 * (d : ℝ) by positivity)
  nlinarith

/-- Local action threshold corresponding to a tail budget `exp (-t)`
in the explicit Stage 14 Wilson bound. -/
noncomputable def localActionTailThreshold (d s : ℕ) (β θ₀ t : ℝ) : ℝ :=
  2 * θ₀ + (64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d +
    (4 * d * s ^ d : ℕ) * Real.log (6 * Real.sqrt β) + t) / β

theorem lfBound_localActionTailThreshold (d s : ℕ) (β θ₀ t : ℝ) (hβ : 0 < β) :
    lfBound d s β (localActionTailThreshold d s β θ₀ t) θ₀ = Real.exp (-t) := by
  let x := 6 * Real.sqrt β
  let n : ℕ := 4 * d * s ^ d
  let K : ℝ := 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d
  have hx : 0 < x := mul_pos (by norm_num) (Real.sqrt_pos.mpr hβ)
  have hExp : -(β * (localActionTailThreshold d s β θ₀ t - 2 * θ₀)) + K =
      -(n : ℝ) * Real.log x - t := by
    change -(β * (2 * θ₀ + (K + (n : ℝ) * Real.log x + t) / β - 2 * θ₀)) + K = _
    field_simp [hβ.ne']
    ring
  have hPow : x ^ n = Real.exp (n * Real.log x) := by
    rw [Real.exp_nat_mul, Real.exp_log hx]
  change Real.exp (-(β * (localActionTailThreshold d s β θ₀ t - 2 * θ₀)) + K) * x ^ n = _
  rw [hExp, hPow, ← Real.exp_add]
  congr 1
  ring

/-- A positive filling radius for the identity certificate and the
prescribed local large-field tail budget. -/
noncomputable def identityFillingResponseRadius (d s : ℕ) (β ε t : ℝ) : ℝ :=
  (regConst d s : ℝ) *
    (Real.sqrt (2 * localActionTailThreshold d s β (32 * ε ^ 2 * (d : ℝ) ^ 2 * (s : ℝ) ^ d) t) +
      4 * ε) + β⁻¹

/-- With a prescribed tail budget, small touching exteriors give an explicit
same-law Wilson response bound without a separate local-action certificate. -/
theorem abs_integral_specKV_sub_le_of_touching_with_tail_budget {β ε : ℝ} (hβ : 1 ≤ β) (hε : 0 ≤ ε)
    (q : Block d N) (e e' : EL d s N q → SU2)
    (hSmall : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε)
    (hSmall' : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e' c) SU2.one ≤ ε)
    (E : Finset (Link d s N)) {B : ℝ} (hB : 0 ≤ B)
    (hOutside : ∀ c, qd (e c) (e' c) ≤ B)
    (hUnchanged : ∀ c : EL d s N q, c.1.1.1 ∉ E → e c = e' c)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (C t : ℝ) (hC : ∀ a, |f a| ≤ C) :
    |(∫ a, f a ∂specKV β (fun _ => 1) q e) - (∫ a, f a ∂specKV β (fun _ => 1) q e')| ≤
      64 * β * identityFillingResponseRadius d s β ε t * B * d * E.card * C +
        4 * C * Real.exp (-t) := by
  let θ₀ := 32 * ε ^ 2 * (d : ℝ) ^ 2 * (s : ℝ) ^ d
  let θ := localActionTailThreshold d s β θ₀ t
  let δ := identityFillingResponseRadius d s β ε t
  have hβ₀ : 0 < β := by linarith
  have hδ : 0 < δ := by
    change 0 < (regConst d s : ℝ) * (Real.sqrt (2 * θ) + 4 * ε) + β⁻¹
    exact add_pos_of_nonneg_of_pos (by positivity) (inv_pos.mpr hβ₀)
  have hRadius : (regConst d s : ℝ) * (Real.sqrt (2 * θ) + 4 * ε) ≤ δ := by
    change _ ≤ _ + β⁻¹
    exact le_add_of_nonneg_right (inv_nonneg.mpr hβ₀.le)
  have h := abs_integral_specKV_sub_le_of_small_touching hβ hε hδ q e e' hSmall hSmall'
    hRadius (Tloc_identity_filling_le_of_touching q e hε hSmall)
    (Tloc_identity_filling_le_of_touching q e' hε hSmall')
    E hB hOutside hUnchanged f hf C hC
  change _ ≤ 64 * β * δ * B * d * E.card * C + 4 * C * lfBound d s β θ θ₀ at h
  rwa [lfBound_localActionTailThreshold d s β θ₀ t hβ₀] at h

/-- The explicit filling radius has a square-root logarithmic lower bound after
rescaling by `sqrt β`. This is a lower bound on the radius used by the
estimate, so the estimate alone supplies no small response at displacement
of order `1 / sqrt β`. -/
theorem identityFillingResponseRadius_sqrt_beta_lower (d s : ℕ) {β ε t : ℝ}
    (hβ : 1 ≤ β) (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    (regConst d s : ℝ) * Real.sqrt ((4 * d * s ^ d : ℕ) * Real.log β) ≤
      Real.sqrt β * identityFillingResponseRadius d s β ε t := by
  let n : ℕ := 4 * d * s ^ d
  let K : ℝ := 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d
  let θ₀ : ℝ := 32 * ε ^ 2 * (d : ℝ) ^ 2 * (s : ℝ) ^ d
  let θ := localActionTailThreshold d s β θ₀ t
  let x := 6 * Real.sqrt β
  have hβ₀ : 0 < β := by linarith
  have hreg : (0 : ℝ) ≤ regConst d s := Nat.cast_nonneg _
  have h6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hlog : Real.log x = Real.log 6 + Real.log β / 2 := by
    dsimp [x]
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hβ₀).ne', Real.log_sqrt hβ₀.le]
  have hLogScaled : (n : ℝ) * Real.log β ≤ 2 * ((n : ℝ) * Real.log x) := by
    rw [hlog]
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h6
    linarith
  have hθ : β * (2 * θ) = 4 * β * θ₀ + 2 * K + 2 * ((n : ℝ) * Real.log x) + 2 * t := by
    change β * (2 * (2 * θ₀ + (K + (n : ℝ) * Real.log x + t) / β)) = _
    field_simp [hβ₀.ne']
    ring
  have hθ₀ : 0 ≤ θ₀ := by positivity
  have hK : 0 ≤ K := by positivity
  have hScale : (n : ℝ) * Real.log β ≤ β * (2 * θ) := by
    rw [hθ]
    linarith [mul_nonneg hβ₀.le hθ₀]
  have hRadius : (regConst d s : ℝ) * Real.sqrt (2 * θ) ≤ identityFillingResponseRadius d s β ε t := by
    change (regConst d s : ℝ) * Real.sqrt (2 * θ) ≤
      (regConst d s : ℝ) * (Real.sqrt (2 * θ) + 4 * ε) + β⁻¹
    rw [mul_add]
    linarith [mul_nonneg hreg (show 0 ≤ 4 * ε by positivity), inv_nonneg.mpr hβ₀.le]
  calc
    _ ≤ (regConst d s : ℝ) * Real.sqrt (β * (2 * θ)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hScale) hreg
    _ = Real.sqrt β * ((regConst d s : ℝ) * Real.sqrt (2 * θ)) := by
      rw [Real.sqrt_mul hβ₀.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hRadius (Real.sqrt_nonneg _)

#print axioms identityFillingResponseRadius_sqrt_beta_lower

#print axioms abs_integral_specKV_sub_le_of_touching_with_tail_budget

#print axioms Tloc_identity_filling_le_of_touching
#print axioms lfBound_localActionTailThreshold

#print axioms abs_integral_specKV_sub_le_of_small_touching

#print axioms specKV_real_compl_identityBall_le_lf_of_touching

#print axioms specKV_real_compl_nearBall_le_lf

#print axioms abs_integral_specKV_sub_le_of_changes_on
#print axioms abs_integral_specKV_sub_le_of_changes_on_nearBall

#print axioms abs_integral_specKV_sub_le_of_local_action_osc_on

#print axioms cond_specKV_eq_tiltedMeasure_cond

end MathIR.YM.BalabanBlockRestrictedExteriorSensitivity
