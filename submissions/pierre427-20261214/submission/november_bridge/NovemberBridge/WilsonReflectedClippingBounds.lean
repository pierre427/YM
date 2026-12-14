import NovemberBridge.NativeWardPhysicalEnergyBand
import NovemberBridge.WilsonClippedForwardShift
import NovemberBridge.WilsonClippedOppositeDecrement
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The backward correction of a periodic Wilson moment has an exact
kernel on an earlier one-step spectrum of the same reflected mark. -/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonReflectedClippingBounds

open MeasureTheory Set ReflectedSlabTransferTrace WilsonClippedWindowMeasure
  WilsonClippedForwardShift WilsonClippedOppositeDecrement NativeWardPhysicalEnergyBand
open MathIR.YM.OsterwalderSeiler MathIR.YM.ContinuumBernsteinWidderSpectralBridge
open scoped ENNReal NNReal

private theorem ae_unitInterval {ν : Measure ℝ} (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1 := ae_iff.mpr hν

/-- Shifting a forward-decrement integral by a fixed number of strides
   multiplies the original kernel by the corresponding ratio power. -/
theorem nativeClippedRatioMeasure_shift_integral_one_sub_pow
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w a m p s : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hfit : 2 * w + a + m * s + 2 ≤ l.val) :
    (∫ x, 1 - x ^ p ∂nativeClippedRatioMeasure l hβ F (a + m * s) s) =
      ∫ x, x ^ m * (1 - x ^ p) ∂nativeClippedRatioMeasure l hβ F a s := by
  let μ := nativeClippedRatioMeasure l hβ F a s
  let ν := nativeClippedRatioMeasure l hβ F (a + m * s) s
  let f (x : ℝ) := 1 - x ^ p
  have hν := ae_unitInterval (nativeClippedRatioMeasure_support l hβ F (a + m * s) s)
  have hμ := ae_unitInterval (nativeClippedRatioMeasure_support l hβ F a s)
  have hRestricted : (∫ x, f x ∂ν) = ∫ x in Iio (1 : ℝ), f x ∂ν := by
    rw [← integral_indicator measurableSet_Iio]
    apply integral_congr_ae
    filter_upwards [hν] with x hx
    by_cases h : x < 1
    · rw [indicator_of_mem (show x ∈ Iio (1 : ℝ) from h)]
    · have hx1 : x = 1 := le_antisymm hx.2 (le_of_not_gt h)
      rw [indicator_of_notMem (show x ∉ Iio (1 : ℝ) from h), hx1]
      simp [f]
  have hTilt : ν.restrict (Iio 1) = μ.withDensity (forwardShiftDensity m) := by
    exact nativeClippedRatioMeasure_shift_eq_withDensity l hβ (n := m) (s := s) F hfit
  have hMeas : Measurable (forwardShiftDensity m) :=
    ((continuous_id.pow m).measurable.ennreal_ofReal).indicator measurableSet_Iio
  have hFinite : ∀ᵐ x ∂μ, forwardShiftDensity m x < ∞ :=
    ae_of_all _ fun x => by
      by_cases h : x ∈ Iio (1 : ℝ)
      · rw [forwardShiftDensity, indicator_of_mem h]
        exact ENNReal.ofReal_lt_top
      · rw [forwardShiftDensity, indicator_of_notMem h]
        exact ENNReal.zero_lt_top
  change (∫ x, f x ∂ν) = ∫ x, x ^ m * f x ∂μ
  rw [hRestricted, hTilt, integral_withDensity_eq_integral_toReal_smul hMeas hFinite]
  apply integral_congr_ae
  filter_upwards [hμ] with x hx
  by_cases h : x < 1
  · rw [forwardShiftDensity, indicator_of_mem (show x ∈ Iio (1 : ℝ) from h),
      ENNReal.toReal_ofReal (pow_nonneg hx.1 _), smul_eq_mul]
  · have hx1 : x = 1 := le_antisymm hx.2 (le_of_not_gt h)
    simp [hx1, f]

/-- Pay for any chosen earlier complementary anchor with the exact
one-step kernel, including all positive forward increments of the reflected
mark. The infinite-energy ratio zero is retained and the ratio-one atom
contributes zero. -/
theorem nativeComplexSlabRay_clippingCorrection_eq_earlier_reflected_kernel
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w d s n a : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hd : 2 ≤ d)
    (hfit : 2 * w + d + n * s + 2 ≤ l.val)
    (ha : a ≤ l.val - 2 * w - (d + n * s)) :
    let p := n * s
    let m := l.val - 2 * w - (d + p) - a
    nativeComplexSlabRay l β F d s n - (∫ x, x ^ n ∂nativeClippedRatioMeasure l hβ F d s) =
      ∫ x, x ^ m * (1 - x ^ p) ∂nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F) a 1 := by
  let p := n * s
  let k := l.val - 2 * w - (d + p)
  let T := reflectComplexSlabMark _ F
  have h := nativeComplexSlabRay_eq_clippedMoment_add_opposite l hβ hl F hd hfit
  change nativeComplexSlabRay l β F d s n = _ + (∫ x, 1 - x ∂nativeClippedRatioMeasure l hβ T k p) at h
  have hPower : Measurable (fun x : ℝ => x ^ p) := (continuous_id.pow p).measurable
  have hLinear : StronglyMeasurable (fun x : ℝ => 1 - x) :=
    (continuous_const.sub continuous_id).stronglyMeasurable
  rw [← nativeClippedRatioMeasure_map_pow l hβ T k p,
    integral_map hPower.aemeasurable hLinear.aestronglyMeasurable] at h
  have ha' : a + (k - a) = k := Nat.add_sub_of_le ha
  have hfit' : 2 * w + a + (k - a) + 2 ≤ l.val := by
    rw [show 2 * w + a + (k - a) = 2 * w + k by omega]
    dsimp [k, p]
    omega
  have hShift := nativeClippedRatioMeasure_shift_integral_one_sub_pow l hβ (p := p)
    (s := 1) T (by simpa only [mul_one] using hfit')
  simp only [mul_one] at hShift
  rw [ha'] at hShift
  rw [h, add_sub_cancel_left]
  exact hShift

private theorem earlierKernel_le_split {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) (q : ℝ) (m p : ℕ) :
    (∫ x, x ^ m * (1 - x ^ p) ∂μ) ≤
      q ^ m * (∫ x in Iic q, 1 - x ^ p ∂μ) +
        ∫ x in Ioi q, x ^ m * (1 - x ^ p) ∂μ := by
  let f (x : ℝ) := 1 - x ^ p
  let g (x : ℝ) := x ^ m * f x
  have hf : Continuous f := continuous_const.sub (continuous_id.pow p)
  have hg : Continuous g := (continuous_id.pow m).mul hf
  have hfi : Integrable f μ := integrable_of_continuousOn_Icc hμ
    hf.aestronglyMeasurable hf.continuousOn
  have hgi : Integrable g μ := integrable_of_continuousOn_Icc hμ
    hg.aestronglyMeasurable hg.continuousOn
  have hHard : (∫ x in Iic q, g x ∂μ) ≤ q ^ m * (∫ x in Iic q, f x ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hgi.integrableOn (hfi.integrableOn.const_mul _)
    filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Iic (a := q)),
      ae_restrict_of_ae (ae_unitInterval hμ) (s := Iic q)] with x hxq hx
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hxq m)
      (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2))
  change (∫ x, g x ∂μ) ≤ _ + ∫ x in Ioi q, g x ∂μ
  rw [← integral_add_compl (measurableSet_Iic (a := q)) hgi, compl_Iic]
  exact add_le_add hHard le_rfl

/-- Fast reflected transitions carry an exponential factor in the
earlier-anchor distance. The slower term keeps its exact weighted kernel. -/
theorem nativeComplexSlabRay_clippingCorrection_le_earlier_reflected_split
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w d s n a : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hd : 2 ≤ d)
    (hfit : 2 * w + d + n * s + 2 ≤ l.val)
    (ha : a ≤ l.val - 2 * w - (d + n * s)) (mesh M : ℝ) :
    let p := n * s
    let m := l.val - 2 * w - (d + p) - a
    let q := Real.exp (-mesh * M)
    let μ := nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F) a 1
    nativeComplexSlabRay l β F d s n - (∫ x, x ^ n ∂nativeClippedRatioMeasure l hβ F d s) ≤
      Real.exp (-((m : ℝ) * mesh) * M) * (∫ x in Iic q, 1 - x ^ p ∂μ) +
        ∫ x in Ioi q, x ^ m * (1 - x ^ p) ∂μ := by
  let p := n * s
  let m := l.val - 2 * w - (d + p) - a
  let q := Real.exp (-mesh * M)
  let T := reflectComplexSlabMark _ F
  let μ := nativeClippedRatioMeasure l hβ T a 1
  letI : IsFiniteMeasure μ := nativeClippedRatioMeasure_isFinite l hβ T (by omega) 1
  have hExp : q ^ m = Real.exp (-((m : ℝ) * mesh) * M) := by
    unfold q
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [nativeComplexSlabRay_clippingCorrection_eq_earlier_reflected_kernel l hβ hl F hd hfit ha]
  change (∫ x, x ^ m * (1 - x ^ p) ∂μ) ≤
    Real.exp (-((m : ℝ) * mesh) * M) * (∫ x in Iic q, 1 - x ^ p ∂μ) +
      ∫ x in Ioi q, x ^ m * (1 - x ^ p) ∂μ
  rw [← hExp]
  exact earlierKernel_le_split (nativeClippedRatioMeasure_support l hβ T a 1) q m p

/-- Only reflected ratios strictly between the energy threshold and one
need an undamped mass estimate. The clipped atom at one enters neither
part of the correction. -/
theorem nativeComplexSlabRay_clippingCorrection_le_earlier_reflected_mass
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w d s n a : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hd : 2 ≤ d)
    (hfit : 2 * w + d + n * s + 2 ≤ l.val)
    (ha : a ≤ l.val - 2 * w - (d + n * s)) {mesh M : ℝ}
    (hmesh : 0 < mesh) (hM : 0 ≤ M) :
    let p := n * s
    let m := l.val - 2 * w - (d + p) - a
    let q := Real.exp (-mesh * M)
    let μ := nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F) a 1
    nativeComplexSlabRay l β F d s n - (∫ x, x ^ n ∂nativeClippedRatioMeasure l hβ F d s) ≤
      Real.exp (-((m : ℝ) * mesh) * M) * (∫ x in Iic q, 1 - x ^ p ∂μ) +
        (1 - q ^ p) * μ.real (Ioo q 1) := by
  let p := n * s
  let m := l.val - 2 * w - (d + p) - a
  let q := Real.exp (-mesh * M)
  let T := reflectComplexSlabMark _ F
  let μ := nativeClippedRatioMeasure l hβ T a 1
  let f (x : ℝ) := x ^ m * (1 - x ^ p)
  let c := 1 - q ^ p
  letI : IsFiniteMeasure μ := nativeClippedRatioMeasure_isFinite l hβ T (by omega) 1
  have hμ := nativeClippedRatioMeasure_support l hβ T a 1
  have hf : Continuous f := (continuous_id.pow m).mul (continuous_const.sub (continuous_id.pow p))
  have hfi : Integrable f μ := integrable_of_continuousOn_Icc hμ
    hf.aestronglyMeasurable hf.continuousOn
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hmesh.le) hM)
  have hc : 0 ≤ c := sub_nonneg.mpr (pow_le_one₀ hq hq1)
  have hSoft : (∫ x in Ioi q, f x ∂μ) ≤ c * μ.real (Ioo q 1) := by
    calc
      _ ≤ ∫ x in Ioi q, (Iio (1 : ℝ)).indicator (fun _ => c) x ∂μ := by
        apply integral_mono_ae hfi.integrableOn ((integrable_const c).indicator measurableSet_Iio).integrableOn
        filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Ioi (a := q)),
          ae_restrict_of_ae (ae_unitInterval hμ) (s := Ioi q)] with x hxq hx
        by_cases h : x < 1
        · rw [indicator_of_mem (show x ∈ Iio (1 : ℝ) from h)]
          have hd : 1 - x ^ p ≤ c := sub_le_sub_left (pow_le_pow_left₀ hq hxq.le p) _
          exact (mul_le_mul_of_nonneg_left hd (pow_nonneg hx.1 _)).trans
            (mul_le_of_le_one_left hc (pow_le_one₀ hx.1 hx.2))
        · have hx1 : x = 1 := le_antisymm hx.2 (le_of_not_gt h)
          rw [indicator_of_notMem (show x ∉ Iio (1 : ℝ) from h), hx1]
          simp [f]
      _ = _ := by
        rw [setIntegral_indicator measurableSet_Iio, show Ioi q ∩ Iio 1 = Ioo q 1 by rfl]
        simp [mul_comm]
  exact (nativeComplexSlabRay_clippingCorrection_le_earlier_reflected_split
    l hβ hl F hd hfit ha mesh M).trans (add_le_add le_rfl hSoft)

#print axioms nativeComplexSlabRay_clippingCorrection_eq_earlier_reflected_kernel
#print axioms nativeComplexSlabRay_clippingCorrection_le_earlier_reflected_split
#print axioms nativeComplexSlabRay_clippingCorrection_le_earlier_reflected_mass

end NovemberBridge.WilsonReflectedClippingBounds
