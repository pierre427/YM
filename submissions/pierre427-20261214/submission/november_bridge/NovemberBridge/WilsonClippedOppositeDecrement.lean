import NovemberBridge.WilsonClippedWindowMeasure

/-! The signed finite-period return decrement splits into the positive
forward decrement and the positive complementary reflected decrement. -/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonClippedOppositeDecrement

open MeasureTheory Set ReflectedSlabTransferTrace
open WilsonThermalTransitionWindow WilsonComplexSlabThermalDecrement WilsonClippedWindowMeasure
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.ContinuumBernsteinWidderSpectralBridge

/-- An exact two-measure formula for the original normalized Wilson ray.
The reflected term uses the complementary lag and the total stride. -/
theorem nativeComplexSlabRay_eq_clippedMoment_add_opposite
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w d s n : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hd : 2 ≤ d)
    (hfit : 2 * w + d + n * s + 2 ≤ l.val) :
    nativeComplexSlabRay l β F d s n =
      (∫ x, x ^ n ∂nativeClippedRatioMeasure l hβ F d s) +
        ∫ x, 1 - x ∂nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F)
          (l.val - 2 * w - (d + n * s)) (n * s) := by
  have h := nativeComplexSlabRay_sub_clippedRatioEval_eq_opposite_decrement l hβ hl F hd hfit
  have hPower : Continuous (fun x : ℝ => x ^ n) := continuous_id.pow n
  have hLinear : Continuous (fun x : ℝ => 1 - x) := continuous_const.sub continuous_id
  rw [integral_nativeClippedRatioMeasure l hβ F (d := d) (by omega) s hPower,
    integral_nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F)
      (d := l.val - 2 * w - (d + n * s)) (by omega) (n * s) hLinear]
  linarith only [h]

/-- The signed return difference has two exact nonnegative directed
components on the same periodic cylinder, with unchanged normalization. -/
theorem nativeComplexSlabRay_sub_eq_two_forward_decrements
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w d s n : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hd : 2 ≤ d)
    (hfit : 2 * w + d + n * s + 2 ≤ l.val) :
    nativeComplexSlabRay l β F d s 0 - nativeComplexSlabRay l β F d s n =
      (∫ x, 1 - x ^ n ∂nativeClippedRatioMeasure l hβ F d s) -
        ∫ x, 1 - x ∂nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F)
          (l.val - 2 * w - (d + n * s)) (n * s) := by
  let μ := nativeClippedRatioMeasure l hβ F d s
  letI : IsFiniteMeasure μ := nativeClippedRatioMeasure_isFinite l hβ F (by omega) s
  have hsup := nativeClippedRatioMeasure_support l hβ F d s
  have hi : Integrable (fun x : ℝ => x ^ n) μ :=
    integrable_of_continuousOn_Icc hsup (continuous_id.pow n).aestronglyMeasurable
      (continuous_id.pow n).continuousOn
  rw [nativeComplexSlabRay_eq_clippedMoment_add_opposite l hβ hl F hd hfit,
    nativeComplexSlabRay_eq_clippedMoment_add_opposite l hβ hl F (n := 0) hd (by omega)]
  have hZero : (∫ x, 1 - x ∂nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F)
      (l.val - 2 * w - (d + 0 * s)) (0 * s)) = 0 := by
    have hLinear : Continuous (fun x : ℝ => 1 - x) := continuous_const.sub continuous_id
    rw [integral_nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F)
      (d := l.val - 2 * w - (d + 0 * s)) (by omega) (0 * s) hLinear]
    simp [complexClippedRatioEval, clippedRatioEval, clippedRatioPoint]
  rw [hZero, add_zero]
  simp only [pow_zero]
  change (∫ _, (1 : ℝ) ∂μ) - _ = (∫ x, 1 - x ^ n ∂μ) - _
  rw [integral_sub (integrable_const _) hi]
  ring

#print axioms nativeComplexSlabRay_eq_clippedMoment_add_opposite
#print axioms nativeComplexSlabRay_sub_eq_two_forward_decrements

end NovemberBridge.WilsonClippedOppositeDecrement
