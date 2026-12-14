import NovemberBridge.WilsonReflectedClippingBounds

/-! A soft budget on the earlier reflected Wilson mark controls the
soft clipping correction, while the hard reflected component is damped
by the complementary separation. -/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonReflectedSoftClippingBudget

open MeasureTheory Set ReflectedSlabTransferTrace NativeWardPhysicalEnergyBand
open WilsonClippedWindowMeasure WilsonReflectedClippingBounds
open MathIR.YM.ContinuumBernsteinWidderSpectralBridge MathIR.YM.OsterwalderSeiler

private theorem one_sub_pow_le_times_decrement {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (p : ℕ) : 1 - x ^ p ≤ (p : ℝ) * (1 - x) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_of_le_one_left (sub_nonneg.mpr hx.2)
      (pow_le_one₀ hx.1 hx.2 (n := p))
    nlinarith only [ih, h]

private theorem softKernel_le_firstDecrement {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) (m p : ℕ) (q : ℝ) :
    (∫ x in Ioi q, x ^ m * (1 - x ^ p) ∂μ) ≤
      (p : ℝ) * ∫ x in Ioi q, (1 - x) ∂μ := by
  have hk : Continuous (fun x : ℝ => x ^ m * (1 - x ^ p)) :=
    (continuous_id.pow m).mul (continuous_const.sub (continuous_id.pow p))
  have hlin : Continuous (fun x : ℝ => 1 - x) := continuous_const.sub continuous_id
  have hki := integrable_of_continuousOn_Icc hμ hk.aestronglyMeasurable hk.continuousOn
  have hli := integrable_of_continuousOn_Icc hμ hlin.aestronglyMeasurable hlin.continuousOn
  rw [← integral_const_mul]
  apply integral_mono_ae hki.integrableOn (hli.const_mul _).integrableOn
  filter_upwards [ae_restrict_of_ae (ae_iff.mpr hμ) (s := Ioi q)] with x hx
  change x ^ m * (1 - x ^ p) ≤ _
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2))
    (pow_le_one₀ hx.1 hx.2)).trans (one_sub_pow_le_times_decrement hx p)

/-- A weighted soft first-decrement budget on the earlier reflected
one-step measure pays for the higher-offset soft correction with a
factor equal to the number of lattice steps. The hard component still
decays exponentially over the remaining complementary leg. -/
theorem nativeComplexSlabRay_clippingCorrection_le_reflected_softDecrement
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w d s n a : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hd : 2 ≤ d)
    (hfit : 2 * w + d + n * s + 2 ≤ l.val)
    (ha : a ≤ l.val - 2 * w - (d + n * s)) (mesh M budget : ℝ)
    (hbudget : (∫ x in Ioi (Real.exp (-mesh * M)), (1 - x)
      ∂nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F) a 1) ≤ budget) :
    let p := n * s
    let m := l.val - 2 * w - (d + p) - a
    let q := Real.exp (-mesh * M)
    let μ := nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F) a 1
    nativeComplexSlabRay l β F d s n - (∫ x, x ^ n ∂nativeClippedRatioMeasure l hβ F d s) ≤
      Real.exp (-((m : ℝ) * mesh) * M) * (∫ x in Iic q, (1 - x ^ p) ∂μ) + (p : ℝ) * budget := by
  let T := reflectComplexSlabMark _ F
  let μ := nativeClippedRatioMeasure l hβ T a 1
  letI : IsFiniteMeasure μ := nativeClippedRatioMeasure_isFinite l hβ T (by omega) 1
  have hSoft := softKernel_le_firstDecrement
    (μ := μ) (nativeClippedRatioMeasure_support l hβ T a 1)
    (l.val - 2 * w - (d + n * s) - a) (n * s) (Real.exp (-mesh * M))
  exact (nativeComplexSlabRay_clippingCorrection_le_earlier_reflected_split
    l hβ hl F hd hfit ha mesh M).trans
    (add_le_add le_rfl (hSoft.trans (mul_le_mul_of_nonneg_left hbudget (by positivity))))

private theorem softKernel_eq_physicalEnergy {μ : Measure ℝ}
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) (m p : ℕ) {mesh M : ℝ}
    (hmesh : 0 < mesh) (hM : 0 < M) :
    let E (x : ℝ) := -Real.log x / mesh
    (∫ x in Ioi (Real.exp (-mesh * M)), x ^ m * (1 - x ^ p) ∂μ) =
      ∫ e in Ioo 0 M,
        Real.exp (-(((m : ℝ) * mesh) * e)) * (1 - Real.exp (-(((p : ℝ) * mesh) * e)))
        ∂((μ.restrict (Ioo 0 1)).map E) := by
  let E (x : ℝ) := -Real.log x / mesh
  let q := Real.exp (-mesh * M)
  let f (x : ℝ) := x ^ m * (1 - x ^ p)
  let g (e : ℝ) := Real.exp (-(((m : ℝ) * mesh) * e)) * (1 - Real.exp (-(((p : ℝ) * mesh) * e)))
  have hE : Measurable E := Real.measurable_log.neg.div_const _
  have hg : Continuous g := by unfold g; fun_prop
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hmesh) hM)
  have hset : E ⁻¹' (Ioo 0 M) ∩ Ioo 0 1 = Ioo q 1 := by
    ext x
    change (0 < E x ∧ E x < M) ∧ (0 < x ∧ x < 1) ↔ q < x ∧ x < 1
    constructor
    · rintro ⟨⟨_, hlt⟩, hx0, hx1⟩
      refine ⟨(Real.lt_log_iff_exp_lt hx0).mp ?_, hx1⟩
      have hlt' := (div_lt_iff₀ hmesh).mp hlt
      linarith only [hlt', mul_comm M mesh]
    · rintro ⟨hqx, hx1⟩
      have hx0 := hq0.trans hqx
      refine ⟨⟨div_pos (neg_pos.mpr (Real.log_neg hx0 hx1)) hmesh, ?_⟩, hx0, hx1⟩
      apply (div_lt_iff₀ hmesh).mpr
      have hlt := (Real.lt_log_iff_exp_lt hx0).mpr hqx
      linarith only [hlt, mul_comm M mesh]
  have hfun : EqOn f (fun x => g (E x)) (Ioo q 1) := by
    intro x hx
    have hx0 : 0 < x := hq0.trans hx.1
    have hexp (r : ℕ) : Real.exp (-(((r : ℝ) * mesh) * E x)) = x ^ r := by
      calc
        _ = Real.exp ((r : ℝ) * Real.log x) := by
          congr 1
          dsimp [E]
          field_simp
        _ = (Real.exp (Real.log x)) ^ r := Real.exp_nat_mul _ _
        _ = x ^ r := by rw [Real.exp_log hx0]
    simp only [g, f, hexp]
  have hdrop : (∫ x in Ioi q, f x ∂μ) = ∫ x in Ioo q 1, f x ∂μ := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_iff.mpr hμ] with x hx
    change x ∈ Icc (0 : ℝ) 1 at hx
    by_cases hxq : q < x
    · rw [indicator_of_mem (show x ∈ Ioi q from hxq)]
      rcases lt_or_eq_of_le hx.2 with hx1 | hx1
      · rw [indicator_of_mem (show x ∈ Ioo q 1 from ⟨hxq, hx1⟩)]
      · rw [indicator_of_notMem (show x ∉ Ioo q 1 from fun h => hx1.not_lt h.2), hx1]
        simp [f]
    · rw [indicator_of_notMem (show x ∉ Ioi q from hxq),
        indicator_of_notMem (show x ∉ Ioo q 1 from fun h => hxq h.1)]
  change (∫ x in Ioi q, f x ∂μ) = ∫ e in Ioo 0 M, g e ∂((μ.restrict (Ioo 0 1)).map E)
  rw [hdrop, setIntegral_map measurableSet_Ioo hg.aestronglyMeasurable hE.aemeasurable,
    Measure.restrict_restrict (hE measurableSet_Ioo), hset]
  exact setIntegral_congr_fun measurableSet_Ioo hfun

private theorem physicalSoftKernel_le_quadratic {ν : Measure ℝ} [IsFiniteMeasure ν]
    {B M M₀ lag step : ℝ} (hB : 0 ≤ B) (hM : 0 < M) (hM₀ : M ≤ M₀)
    (hlag : 0 < lag) (hstep : 0 ≤ step)
    (hmass : ∀ u : ℝ, 0 ≤ u → u ≤ M₀ → ν.real (Ioc 0 u) ≤ B * u ^ 2) :
    (∫ e in Ioo 0 M, Real.exp (-(lag * e)) * (1 - Real.exp (-(step * e))) ∂ν) ≤
      min (B * step * M ^ 3) (step * (6 * B / lag ^ 3)) := by
  let f (e : ℝ) := Real.exp (-(lag * e)) * (1 - Real.exp (-(step * e)))
  let g (e : ℝ) := e * Real.exp (-(lag * e))
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hfi := (hf.continuousOn.integrableOn_compact (μ := ν)
    (isCompact_Icc (a := (0 : ℝ)) (b := M))).mono_set Ioo_subset_Icc_self
  have hgi := (hg.continuousOn.integrableOn_compact (μ := ν)
    (isCompact_Icc (a := (0 : ℝ)) (b := M))).mono_set Ioc_subset_Icc_self
  have hg0 : 0 ≤ᵐ[ν.restrict (Ioc 0 M)] g := by
    filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioc] with e he
    exact mul_nonneg he.1.le (Real.exp_pos _).le
  have hfg : (∫ e in Ioo 0 M, f e ∂ν) ≤ step * ∫ e in Ioc 0 M, g e ∂ν := by
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ e in Ioo 0 M, step * g e ∂ν := by
        apply integral_mono_ae hfi ((hgi.mono_set Ioo_subset_Ioc_self).const_mul _)
        filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioo] with e he
        have h := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-(step * e)) ≤ step * e by
          linarith only [Real.add_one_le_exp (-(step * e))]) (Real.exp_pos (-(lag * e))).le
        simpa only [f, g, mul_left_comm, mul_comm e _] using h
      _ ≤ _ := setIntegral_mono_set (hgi.const_mul _) (by
        filter_upwards [hg0] with e he
        exact mul_nonneg hstep he) (Filter.Eventually.of_forall Ioo_subset_Ioc_self)
  have hsmall : (∫ e in Ioc 0 M, g e ∂ν) ≤ M * ν.real (Ioc 0 M) := by
    calc
      _ ≤ ∫ _ in Ioc 0 M, M ∂ν := by
        apply integral_mono_ae hgi (integrable_const _)
        filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioc] with e he
        exact (mul_le_of_le_one_right he.1.le
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlag.le he.1.le)))).trans he.2
      _ = _ := by simp [mul_comm]
  exact le_min
    (hfg.trans ((mul_le_mul_of_nonneg_left
      (hsmall.trans (mul_le_mul_of_nonneg_left (hmass M hM.le hM₀) hM.le)) hstep).trans_eq (by ring)))
    (hfg.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mul_exp_neg_le_of_quadratic_lower_mass hB hM.le hM₀ hlag hmass) hstep))

/-- Quadratic cumulative mass on the earlier physical energy measure of
the same reflected mark gives cubic inverse-lag decay of the soft
correction. The hard correction keeps its exponential damping. -/
theorem nativeComplexSlabRay_clippingCorrection_le_reflected_quadratic
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w d s n a : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hd : 2 ≤ d)
    (hfit : 2 * w + d + n * s + 2 ≤ l.val)
    (ha : a < l.val - 2 * w - (d + n * s))
    {mesh M M₀ B : ℝ} (hmesh : 0 < mesh) (hM : 0 < M) (hM₀ : M ≤ M₀) (hB : 0 ≤ B)
    (hmass : ∀ u : ℝ, 0 ≤ u → u ≤ M₀ →
      (nativeForwardEnergyMeasure l hβ (reflectComplexSlabMark _ F) a mesh).real (Ioc 0 u) ≤
        B * u ^ 2) :
    let p := n * s
    let m := l.val - 2 * w - (d + p) - a
    let lag := (m : ℝ) * mesh
    let step := (p : ℝ) * mesh
    let q := Real.exp (-mesh * M)
    let μ := nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F) a 1
    nativeComplexSlabRay l β F d s n - (∫ x, x ^ n ∂nativeClippedRatioMeasure l hβ F d s) ≤
      Real.exp (-lag * M) * (∫ x in Iic q, (1 - x ^ p) ∂μ) +
        min (B * step * M ^ 3) (step * (6 * B / lag ^ 3)) := by
  let T := reflectComplexSlabMark _ F
  let μ := nativeClippedRatioMeasure l hβ T a 1
  let ν := nativeForwardEnergyMeasure l hβ T a mesh
  let p := n * s
  let m := l.val - 2 * w - (d + p) - a
  have hm : 0 < m := by dsimp [m, p]; omega
  letI : IsFiniteMeasure μ := nativeClippedRatioMeasure_isFinite l hβ T (by omega) 1
  letI : IsFiniteMeasure ν := (μ.restrict (Ioo 0 1)).isFiniteMeasure_map _
  have hEq := softKernel_eq_physicalEnergy
    (nativeClippedRatioMeasure_support l hβ T a 1) m p hmesh hM
  have hSoft := physicalSoftKernel_le_quadratic (ν := ν) hB hM hM₀
    (mul_pos (Nat.cast_pos.mpr hm) hmesh) (by positivity : 0 ≤ (p : ℝ) * mesh) hmass
  change _ = (∫ e in Ioo 0 M,
    Real.exp (-(((m : ℝ) * mesh) * e)) * (1 - Real.exp (-(((p : ℝ) * mesh) * e))) ∂ν) at hEq
  rw [← hEq] at hSoft
  exact (nativeComplexSlabRay_clippingCorrection_le_earlier_reflected_split
    l hβ hl F hd hfit ha.le mesh M).trans (add_le_add le_rfl hSoft)


/-- In stride units the delayed decrement is controlled by the measured
soft first decrement and only the hard part of the original mass. -/
theorem strideKernel_le_softDecrement_add_hardMass {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) (q : ℝ) (K n : ℕ) :
    (∫ y, y ^ K * (1 - y ^ n) ∂μ) ≤
      (n : ℝ) * (∫ y in Icc q 1, (1 - y) ∂μ) + q ^ K * μ.real (Iio q) := by
  let E := Icc q (1 : ℝ)
  let H := Iio q
  let f (x : ℝ) := 1 - x
  let g (x : ℝ) := x ^ K * (1 - x ^ n)
  let major (x : ℝ) := (n : ℝ) * E.indicator f x + H.indicator (fun _ => q ^ K) x
  have hE : MeasurableSet E := measurableSet_Icc
  have hH : MeasurableSet H := measurableSet_Iio
  have hf : Continuous f := continuous_const.sub continuous_id
  have hg : Continuous g := (continuous_id.pow K).mul (continuous_const.sub (continuous_id.pow n))
  have hfi := integrable_of_continuousOn_Icc hμ hf.aestronglyMeasurable hf.continuousOn
  have hgi := integrable_of_continuousOn_Icc hμ hg.aestronglyMeasurable hg.continuousOn
  have hi : Integrable (E.indicator f) μ := hfi.indicator hE
  have hc : Integrable (H.indicator (fun _ => q ^ K)) μ := (integrable_const _).indicator hH
  have hI : Integrable major μ := (hi.const_mul _).add hc
  have hCompare : (∫ x, g x ∂μ) ≤ ∫ x, major x ∂μ := by
    apply integral_mono_ae hgi hI
    filter_upwards [ae_iff.mpr hμ] with x hx
    by_cases h : x ∈ E
    · have hNot : x ∉ H := not_lt_of_ge h.1
      rw [show major x = (n : ℝ) * f x by unfold major; rw [indicator_of_mem h, indicator_of_notMem hNot]; simp]
      exact (mul_le_of_le_one_left (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2))
        (pow_le_one₀ hx.1 hx.2)).trans (one_sub_pow_le_times_decrement hx n)
    · have hh : x ∈ H := lt_of_not_ge fun hxq => h ⟨hxq, hx.2⟩
      rw [show major x = q ^ K by unfold major; rw [indicator_of_notMem h, indicator_of_mem hh]; simp]
      exact (mul_le_of_le_one_right (pow_nonneg hx.1 _)
        (sub_le_self _ (pow_nonneg hx.1 _))).trans (pow_le_pow_left₀ hx.1 hh.le _)
  change (∫ x, g x ∂μ) ≤ (n : ℝ) * (∫ y in E, f y ∂μ) + q ^ K * μ.real H
  unfold major at hCompare
  rw [integral_add (hi.const_mul _) hc, integral_const_mul, integral_indicator hE,
    integral_indicator hH, setIntegral_const, smul_eq_mul, mul_comm (μ.real H)] at hCompare
  exact hCompare

/-- The total reference mass also bounds the hard part when its
individual value has not been measured. -/
theorem strideKernel_le_softDecrement_add_mass {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) {q : ℝ} (hq : 0 ≤ q) (K n : ℕ) :
    (∫ y, y ^ K * (1 - y ^ n) ∂μ) ≤
      (n : ℝ) * (∫ y in Icc q 1, (1 - y) ∂μ) + q ^ K * μ.real univ := by
  have hMass : μ.real (Iio q) ≤ μ.real univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  exact (strideKernel_le_softDecrement_add_hardMass hμ q K n).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hMass (pow_nonneg hq _)))

/-- If the remaining complementary leg fits the prescribed stride offset,
the clipping correction is bounded by that damped test on the very same
earlier reflected stride measure. This avoids any additional
single-step or absolute-energy comparison in the paired fit. -/
theorem nativeComplexSlabRay_clippingCorrection_le_reflected_strideKernel
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w d s n a K : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hd : 2 ≤ d)
    (hfit : 2 * w + d + n * s + 2 ≤ l.val)
    (ha : a + K * s ≤ l.val - 2 * w - (d + n * s)) :
    nativeComplexSlabRay l β F d s n - (∫ x, x ^ n ∂nativeClippedRatioMeasure l hβ F d s) ≤
      ∫ y, y ^ K * (1 - y ^ n) ∂nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F) a s := by
  let T := reflectComplexSlabMark _ F
  let μ := nativeClippedRatioMeasure l hβ T a 1
  let p := n * s
  let m := l.val - 2 * w - (d + p) - a
  have ha' : a ≤ l.val - 2 * w - (d + n * s) := by omega
  have hK : K * s ≤ m := by dsimp [m, p]; omega
  letI : IsFiniteMeasure μ := nativeClippedRatioMeasure_isFinite l hβ T (by omega) 1
  have hμ := nativeClippedRatioMeasure_support l hβ T a 1
  let f (x : ℝ) := x ^ m * (1 - x ^ p)
  let g (x : ℝ) := x ^ (K * s) * (1 - x ^ p)
  let h (y : ℝ) := y ^ K * (1 - y ^ n)
  have hf : Continuous f := (continuous_id.pow m).mul (continuous_const.sub (continuous_id.pow p))
  have hg : Continuous g :=
    (continuous_id.pow (K * s)).mul (continuous_const.sub (continuous_id.pow p))
  have hh : Continuous h := (continuous_id.pow K).mul (continuous_const.sub (continuous_id.pow n))
  have hfi := integrable_of_continuousOn_Icc hμ hf.aestronglyMeasurable hf.continuousOn
  have hgi := integrable_of_continuousOn_Icc hμ hg.aestronglyMeasurable hg.continuousOn
  have hMono : (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ := by
    apply integral_mono_ae hfi hgi
    filter_upwards [ae_iff.mpr hμ] with x hx
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hx.1 hx.2 hK)
      (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2))
  have hpow : Continuous (fun x : ℝ => x ^ s) := continuous_id.pow s
  rw [nativeComplexSlabRay_clippingCorrection_eq_earlier_reflected_kernel l hβ hl F hd hfit ha',
    ← nativeClippedRatioMeasure_map_pow l hβ T a s]
  change (∫ x, f x ∂μ) ≤ ∫ y, h y ∂Measure.map (fun x => x ^ s) μ
  rw [integral_map hpow.aemeasurable hh.aestronglyMeasurable]
  exact hMono.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => by
    change g x = h (x ^ s)
    dsimp [g, h, p]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm s K, Nat.mul_comm s n]))

#print axioms nativeComplexSlabRay_clippingCorrection_le_reflected_strideKernel

#print axioms nativeComplexSlabRay_clippingCorrection_le_reflected_softDecrement
#print axioms nativeComplexSlabRay_clippingCorrection_le_reflected_quadratic

end NovemberBridge.WilsonReflectedSoftClippingBudget
