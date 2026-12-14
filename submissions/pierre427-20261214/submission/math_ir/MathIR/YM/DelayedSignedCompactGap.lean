import MathIR.YM.ContinuumBernsteinWidderSpectralBridge
import MathIR.YM.BridgeBackwardGeneratorGap
import Mathlib.MeasureTheory.Measure.Regular

/-! One-sided, delayed signed stencils can detect a strict upper support
edge, even when the observed excess has a positive allowance at the
proposed edge rate. The atom at ratio one has zero decrement. -/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.DelayedSignedCompactGap

open MeasureTheory Set Filter
open ContinuumBernsteinWidderSpectralBridge
open scoped Topology

/-- The signed four-moment kernel delayed by an arbitrary power. -/
def delayedSignedKernel (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  x ^ n * (x ^ 2 - q ^ 2) * (1 - x)

theorem continuous_delayedSignedKernel (q : ℝ) (n : ℕ) : Continuous (delayedSignedKernel q n) := by
  unfold delayedSignedKernel
  fun_prop

/-- The delayed sign test reads exactly four moments of the same measure. -/
theorem integral_delayedSignedKernel_eq_fourMoments
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hSupp : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    (q : ℝ) (n : ℕ) :
    (∫ x, delayedSignedKernel q n x ∂μ) =
      (∫ x, x ^ (n + 2) ∂μ) - (∫ x, x ^ (n + 3) ∂μ) -
        q ^ 2 * ((∫ x, x ^ n ∂μ) - ∫ x, x ^ (n + 1) ∂μ) := by
  have hInt (k : ℕ) : Integrable (fun x : ℝ => x ^ k) μ :=
    integrable_of_continuousOn_Icc hSupp (continuous_pow k).aestronglyMeasurable
      (continuous_pow k).continuousOn
  have hEq : delayedSignedKernel q n =
      fun x => (x ^ (n + 2) - x ^ (n + 3)) - q ^ 2 * (x ^ n - x ^ (n + 1)) := by
    funext x
    simp only [delayedSignedKernel, pow_add]
    ring
  have hLeft : Integrable (fun x : ℝ => x ^ (n + 2) - x ^ (n + 3)) μ :=
    (hInt _).sub (hInt _)
  have hRight : Integrable (fun x : ℝ => q ^ 2 * (x ^ n - x ^ (n + 1))) μ :=
    ((hInt _).sub (hInt _)).const_mul _
  rw [hEq, integral_sub hLeft hRight, integral_const_mul,
    integral_sub (hInt _) (hInt _), integral_sub (hInt _) (hInt _)]

private theorem delayedSignedKernel_ge_neg {q x : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    -(q ^ n) ≤ delayedSignedKernel q n x := by
  have hqpow : 0 ≤ q ^ n := pow_nonneg hq n
  have hxp : 0 ≤ x ^ n := pow_nonneg hx.1 _
  have hone : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  by_cases hxq : q ≤ x
  · exact (neg_nonpos.mpr hqpow).trans <| mul_nonneg
      (mul_nonneg hxp (sub_nonneg.mpr (pow_le_pow_left₀ hq hxq _))) hone
  · have hqx : x ≤ q := le_of_not_ge hxq
    have hdiff : 0 ≤ q ^ 2 - x ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hx.1 hqx _)
    have hgap : q ^ 2 - x ^ 2 ≤ 1 :=
      (sub_le_self _ (sq_nonneg x)).trans (pow_le_one₀ hq hq1)
    have hp := mul_le_mul (pow_le_pow_left₀ hx.1 hqx n) hgap hdiff hqpow
    have h := (mul_le_mul_of_nonneg_right hp hone).trans <|
      mul_le_mul_of_nonneg_left (show 1 - x ≤ 1 by linarith [hx.1]) (mul_nonneg hqpow zero_le_one)
    unfold delayedSignedKernel
    linarith only [show -(x ^ n * (q ^ 2 - x ^ 2) * (1 - x)) =
      x ^ n * (x ^ 2 - q ^ 2) * (1 - x) by ring, h]

/-- A compact shell strictly above the proposed edge has a geometric
positive contribution. The entire negative sector costs at most one
power of the proposed edge times the total measure. -/
theorem closedShell_mul_pow_le_integral_delayedSignedKernel_add
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hSupp : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    {q a b : ℝ} (hq : 0 ≤ q) (hqa : q < a) (hab : a ≤ b) (hb : b < 1) (n : ℕ) :
    a ^ n * (a ^ 2 - q ^ 2) * (1 - b) * μ.real (Icc a b) ≤
      (∫ x, delayedSignedKernel q n x ∂μ) + q ^ n * μ.real univ := by
  let f (x : ℝ) := delayedSignedKernel q n x + q ^ n
  let E := Icc a b
  let c := a ^ n * (a ^ 2 - q ^ 2) * (1 - b)
  have hq1 : q ≤ 1 := hqa.le.trans (hab.trans hb.le)
  have hE : MeasurableSet E := measurableSet_Icc
  have hfInt : Integrable (delayedSignedKernel q n) μ :=
    integrable_of_continuousOn_Icc hSupp (continuous_delayedSignedKernel q n).aestronglyMeasurable
      (continuous_delayedSignedKernel q n).continuousOn
  have hi : Integrable f μ := hfInt.add (integrable_const _)
  have hf : 0 ≤ᵐ[μ] f := by
    filter_upwards [ae_mem_Icc_of_support_Icc hSupp] with x hx
    exact neg_le_iff_add_nonneg.mp (delayedSignedKernel_ge_neg hq hq1 hx n)
  calc
    c * μ.real E = ∫ _ in E, c ∂μ := by simp [mul_comm]
    _ ≤ ∫ x in E, f x ∂μ := by
      apply integral_mono_ae (integrable_const c) hi.integrableOn
      filter_upwards [ae_restrict_mem (μ := μ) hE] with x hx
      have ha : 0 ≤ a := hq.trans hqa.le
      have hx0 : 0 ≤ x := ha.trans hx.1
      have hgap : 0 ≤ a ^ 2 - q ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hq hqa.le _)
      have hgapx : a ^ 2 - q ^ 2 ≤ x ^ 2 - q ^ 2 :=
        sub_le_sub_right (pow_le_pow_left₀ ha hx.1 _) _
      have hp := mul_le_mul (pow_le_pow_left₀ ha hx.1 n) hgapx hgap (pow_nonneg hx0 _)
      have hk : c ≤ delayedSignedKernel q n x :=
        mul_le_mul hp (sub_le_sub_left hx.2 1) (sub_nonneg.mpr hb.le)
          (mul_nonneg (pow_nonneg hx0 _) (hgap.trans hgapx))
      exact hk.trans (le_add_of_nonneg_right (pow_nonneg hq _))
    _ ≤ ∫ x, f x ∂μ := setIntegral_le_integral hi hf
    _ = _ := by
      change (∫ x, delayedSignedKernel q n x + q ^ n ∂μ) = _
      rw [integral_add hfInt (integrable_const _)]
      simp [mul_comm]

theorem measure_Icc_zero_of_frequently_delayedSigned_le
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hSupp : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    {q C a b : ℝ} (hq : 0 ≤ q) (hqa : q < a) (hab : a ≤ b) (hb : b < 1)
    (hFreq : ∃ᶠ n : ℕ in atTop, (∫ x, delayedSignedKernel q n x ∂μ) ≤ C * q ^ n) :
    μ (Icc a b) = 0 := by
  by_contra hne
  have hm : 0 < μ.real (Icc a b) := ENNReal.toReal_pos hne (measure_ne_top μ _)
  have hgap : 0 < a ^ 2 - q ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hqa hq (by norm_num))
  let A := (a ^ 2 - q ^ 2) * (1 - b) * μ.real (Icc a b)
  have hA : 0 < A := mul_pos (mul_pos hgap (sub_pos.mpr hb)) hm
  have hpow : ∃ᶠ n : ℕ in atTop, a ^ n ≤ ((C + μ.real univ) / A) * q ^ n := by
    refine hFreq.mono fun n hn => ?_
    have hs := closedShell_mul_pow_le_integral_delayedSignedKernel_add hSupp hq hqa hab hb n
    calc
      a ^ n ≤ ((C + μ.real univ) * q ^ n) / A := by
        apply (le_div_iff₀ hA).mpr
        dsimp [A]
        nlinarith only [hs, hn]
      _ = _ := by ring
  exact (not_le_of_gt hqa) (BridgeBackwardGeneratorGap.le_of_frequently_pow_le hq hpow)

/-- A one-sided upper bound at the proposed edge rate on arbitrarily
large delays rules out mass strictly between that edge and ratio one.
It need not hold at every delay, and the prefactor is unrestricted. -/
theorem measure_Ioo_zero_of_frequently_delayedSigned_le
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hSupp : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    {q C : ℝ} (hq : 0 ≤ q) (_hq1 : q ≤ 1)
    (hFreq : ∃ᶠ n : ℕ in atTop, (∫ x, delayedSignedKernel q n x ∂μ) ≤ C * q ^ n) :
    μ (Ioo q 1) = 0 := by
  rw [isOpen_Ioo.measure_eq_iSup_isCompact]
  simp only [ENNReal.iSup_eq_zero]
  intro K hSub hK
  rcases K.eq_empty_or_nonempty with h | hne
  · rw [h, measure_empty]
  obtain ⟨a, ha⟩ := hK.exists_isLeast hne
  obtain ⟨b, hb⟩ := hK.exists_isGreatest hne
  have hKa : q < a := (hSub ha.1).1
  have hKb : b < 1 := (hSub hb.1).2
  have hShell := measure_Icc_zero_of_frequently_delayedSigned_le hSupp hq hKa (ha.2 hb.1) hKb hFreq
  have hBetween : K ⊆ Icc a b := fun _ hx => ⟨ha.2 hx, hb.2 hx⟩
  exact measure_mono_null hBetween hShell

/-- The positive decrement then obeys the proposed edge rate at every
delay. In particular (k=2) gives the undelayed signed gap test. -/
theorem integral_delayedDecrement_le_of_frequently_delayedSigned_le
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hSupp : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    {q C : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hFreq : ∃ᶠ n : ℕ in atTop, (∫ x, delayedSignedKernel q n x ∂μ) ≤ C * q ^ n)
    (k : ℕ) :
    (∫ x, x ^ k * (1 - x) ∂μ) ≤ q ^ k * ∫ x, (1 - x) ∂μ := by
  have hzero := measure_Ioo_zero_of_frequently_delayedSigned_le hSupp hq hq1 hFreq
  have hOutside : ∀ᵐ x ∂μ, x ∉ Ioo q 1 := by
    rw [ae_iff]
    rw [show {x : ℝ | ¬x ∉ Ioo q 1} = Ioo q 1 by ext x; simp]
    exact hzero
  have hInt (f : ℝ → ℝ) (hf : Continuous f) : Integrable f μ :=
    integrable_of_continuousOn_Icc hSupp hf.aestronglyMeasurable hf.continuousOn
  rw [← integral_const_mul]
  refine integral_mono_ae (hInt _ (by fun_prop)) (hInt _ (by fun_prop)) ?_
  filter_upwards [ae_mem_Icc_of_support_Icc hSupp, hOutside] with x hx hOutside
  by_cases hxq : x ≤ q
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hxq _) (sub_nonneg.mpr hx.2)
  · have hx1 : x = 1 := le_antisymm hx.2 (le_of_not_gt fun h => hOutside ⟨lt_of_not_ge hxq, h⟩)
    simp [hx1]

/-- The original four-offset bound is recovered with no remaining
prefactor and with the same proposed threshold as the delayed test. -/
theorem integral_fourMoments_le_of_frequently_delayedSigned_le
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hSupp : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    {q C : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hFreq : ∃ᶠ n : ℕ in atTop, (∫ x, delayedSignedKernel q n x ∂μ) ≤ C * q ^ n) :
    (∫ x, x ^ (2 : ℕ) ∂μ) - (∫ x, x ^ (3 : ℕ) ∂μ) ≤
      q ^ 2 * ((∫ _ : ℝ, (1 : ℝ) ∂μ) - ∫ x, x ∂μ) := by
  have hInt (k : ℕ) : Integrable (fun x : ℝ => x ^ k) μ :=
    integrable_of_continuousOn_Icc hSupp (continuous_pow k).aestronglyMeasurable
      (continuous_pow k).continuousOn
  have hOne : Integrable (fun x : ℝ => x) μ := by simpa using hInt 1
  have h := integral_delayedDecrement_le_of_frequently_delayedSigned_le hSupp hq hq1 hFreq 2
  rw [show (fun x : ℝ => x ^ 2 * (1 - x)) = fun x => x ^ 2 - x ^ 3 by funext x; ring,
    integral_sub (hInt 2) (hInt 3), integral_sub (integrable_const _) hOne] at h
  exact h

#print axioms measure_Ioo_zero_of_frequently_delayedSigned_le
#print axioms integral_delayedDecrement_le_of_frequently_delayedSigned_le

end MathIR.YM.DelayedSignedCompactGap
