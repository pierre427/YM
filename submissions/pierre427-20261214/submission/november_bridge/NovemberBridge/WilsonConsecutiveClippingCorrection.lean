import NovemberBridge.WilsonReflectedSoftClippingBudget

/-! Adjacent clipped errors cancel all but one reflected stride. -/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonConsecutiveClippingCorrection

open MeasureTheory Set ReflectedSlabTransferTrace NativeWardPhysicalEnergyBand
open WilsonClippedWindowMeasure WilsonReflectedClippingBounds
open MathIR.YM.ContinuumBernsteinWidderSpectralBridge MathIR.YM.OsterwalderSeiler

/-- The difference between the raw native return and its clipped power moment. -/
def nativeClippingCorrection
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (d s n : ℕ) : ℝ :=
  nativeComplexSlabRay l β F d s n - ∫ x, x ^ n ∂nativeClippedRatioMeasure l hβ F d s

/-- Subtracting consecutive clipping corrections leaves exactly one
reflected decrement at the later complementary offset. -/
theorem nativeClippingCorrection_succ_sub_eq_earlier_reflected_kernel
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w d s n a : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hd : 2 ≤ d)
    (hfit : 2 * w + d + (n + 1) * s + 2 ≤ l.val)
    (ha : a ≤ l.val - 2 * w - (d + (n + 1) * s)) :
    let m := l.val - 2 * w - (d + (n + 1) * s) - a
    nativeClippingCorrection l hβ F d s (n + 1) - nativeClippingCorrection l hβ F d s n =
      ∫ x, x ^ m * (1 - x ^ s) ∂nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F) a 1 := by
  let m := l.val - 2 * w - (d + (n + 1) * s) - a
  let p := l.val - 2 * w - (d + n * s) - a
  let μ := nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F) a 1
  let f (x : ℝ) := x ^ m * (1 - x ^ ((n + 1) * s))
  let g (x : ℝ) := x ^ p * (1 - x ^ (n * s))
  have hfit₀ : 2 * w + d + n * s + 2 ≤ l.val := by
    rw [Nat.add_mul, one_mul] at hfit
    omega
  have ha₀ : a ≤ l.val - 2 * w - (d + n * s) := by
    rw [Nat.add_mul, one_mul] at ha
    omega
  have hp : p = m + s := by
    dsimp [p, m]
    rw [Nat.add_mul, one_mul] at hfit ha ⊢
    omega
  letI : IsFiniteMeasure μ := nativeClippedRatioMeasure_isFinite l hβ _ (by omega) 1
  have hμ := nativeClippedRatioMeasure_support l hβ (reflectComplexSlabMark _ F) a 1
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hfi := integrable_of_continuousOn_Icc hμ hf.aestronglyMeasurable hf.continuousOn
  have hgi := integrable_of_continuousOn_Icc hμ hg.aestronglyMeasurable hg.continuousOn
  unfold nativeClippingCorrection
  rw [nativeComplexSlabRay_clippingCorrection_eq_earlier_reflected_kernel l hβ hl F hd hfit ha,
    nativeComplexSlabRay_clippingCorrection_eq_earlier_reflected_kernel l hβ hl F hd hfit₀ ha₀]
  change (∫ x, f x ∂μ) - (∫ x, g x ∂μ) = ∫ x, x ^ m * (1 - x ^ s) ∂μ
  rw [← integral_sub hfi hgi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change f x - g x = _
    dsimp only [f, g]
    rw [hp, Nat.add_mul, one_mul, pow_add x (n * s) s, pow_add x m s]
    ring

/-- Every adjacent error increment is nonnegative and bounded above by
one delayed decrement on the earlier reflected stride measure. -/
theorem nativeClippingCorrection_succ_sub_bounds_earlier_reflected_stride
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w d s n a K : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hd : 2 ≤ d)
    (hfit : 2 * w + d + (n + 1) * s + 2 ≤ l.val)
    (ha : a + K * s ≤ l.val - 2 * w - (d + (n + 1) * s)) :
    let Δ := ∫ y, y ^ K * (1 - y) ∂nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F) a s
    0 ≤ nativeClippingCorrection l hβ F d s (n + 1) - nativeClippingCorrection l hβ F d s n ∧
    nativeClippingCorrection l hβ F d s (n + 1) - nativeClippingCorrection l hβ F d s n ≤ Δ := by
  let m := l.val - 2 * w - (d + (n + 1) * s) - a
  let T := reflectComplexSlabMark _ F
  let μ := nativeClippedRatioMeasure l hβ T a 1
  let f (x : ℝ) := x ^ m * (1 - x ^ s)
  let g (x : ℝ) := x ^ (K * s) * (1 - x ^ s)
  let h (y : ℝ) := y ^ K * (1 - y)
  have hK : K * s ≤ m := by dsimp [m]; omega
  letI : IsFiniteMeasure μ := nativeClippedRatioMeasure_isFinite l hβ T (by omega) 1
  have hμ := nativeClippedRatioMeasure_support l hβ T a 1
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hh : Continuous h := by unfold h; fun_prop
  have hfi := integrable_of_continuousOn_Icc hμ hf.aestronglyMeasurable hf.continuousOn
  have hgi := integrable_of_continuousOn_Icc hμ hg.aestronglyMeasurable hg.continuousOn
  rw [nativeClippingCorrection_succ_sub_eq_earlier_reflected_kernel l hβ hl F hd hfit (a := a) (by omega)]
  change 0 ≤ (∫ x, f x ∂μ) ∧ (∫ x, f x ∂μ) ≤ ∫ y, h y ∂nativeClippedRatioMeasure l hβ T a s
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_iff.mpr hμ] with x hx
    exact mul_nonneg (pow_nonneg hx.1 _) (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2))
  · have hPow : Continuous (fun x : ℝ => x ^ s) := continuous_id.pow s
    rw [← nativeClippedRatioMeasure_map_pow l hβ T a s]
    change (∫ x, f x ∂μ) ≤ ∫ y, h y ∂Measure.map (fun x => x ^ s) μ
    rw [integral_map hPow.aemeasurable hh.aestronglyMeasurable]
    calc
      (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ := by
        apply integral_mono_ae hfi hgi
        filter_upwards [ae_iff.mpr hμ] with x hx
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx.1 hx.2 hK)
          (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2))
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          change g x = h (x ^ s)
          dsimp [g, h]
          rw [← pow_mul, Nat.mul_comm s K]

/-- The zero-offset correction vanishes exactly. -/
theorem nativeClippingCorrection_zero
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w d s : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hd : 2 ≤ d)
    (hfit : 2 * w + d + 2 ≤ l.val) :
    nativeClippingCorrection l hβ F d s 0 = 0 := by
  unfold nativeClippingCorrection
  rw [nativeComplexSlabRay_clippingCorrection_eq_earlier_reflected_kernel l hβ hl F hd
    (by simpa using hfit) (a := 0) (Nat.zero_le _)]
  simp

/-- At every fitted starting offset, the first and third adjacent
correction increments share the same earlier reflected one-stride bound. -/
theorem nativeClippingCorrection_shiftedFourOffset_bounds_earlier_reflected_stride
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w d s a K r : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hd : 2 ≤ d)
    (hfit : 2 * w + d + (r + 3) * s + 2 ≤ l.val)
    (ha : a + K * s ≤ l.val - 2 * w - (d + (r + 3) * s)) :
    let e := nativeClippingCorrection l hβ F d s
    let Δ := ∫ y, y ^ K * (1 - y) ∂nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F) a s
    (0 ≤ e (r + 1) - e r ∧ e (r + 1) - e r ≤ Δ) ∧
      (0 ≤ e (r + 3) - e (r + 2) ∧ e (r + 3) - e (r + 2) ≤ Δ) := by
  have hle : (r + 1) * s ≤ (r + 3) * s := Nat.mul_le_mul_right s (by omega)
  exact ⟨nativeClippingCorrection_succ_sub_bounds_earlier_reflected_stride l hβ hl F
    (n := r) hd (by omega) (by omega : a + K * s ≤ _),
    nativeClippingCorrection_succ_sub_bounds_earlier_reflected_stride l hβ hl F
    (n := r + 2) hd hfit ha⟩

/-- The first correction and the increment from offsets two to three
are bounded by the same one-stride test on the same reflected measure. -/
theorem nativeClippingCorrection_fourOffset_bounds_earlier_reflected_stride
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w d s a K : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hd : 2 ≤ d)
    (hfit : 2 * w + d + 3 * s + 2 ≤ l.val)
    (ha : a + K * s ≤ l.val - 2 * w - (d + 3 * s)) :
    let Δ := ∫ y, y ^ K * (1 - y) ∂nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F) a s
    (0 ≤ nativeClippingCorrection l hβ F d s 1 ∧ nativeClippingCorrection l hβ F d s 1 ≤ Δ) ∧
      (0 ≤ nativeClippingCorrection l hβ F d s 3 - nativeClippingCorrection l hβ F d s 2 ∧
        nativeClippingCorrection l hβ F d s 3 - nativeClippingCorrection l hβ F d s 2 ≤ Δ) := by
  have hZero := nativeClippingCorrection_zero l hβ hl F (s := s) hd (by omega)
  simpa only [Nat.zero_add, hZero, sub_zero] using
    nativeClippingCorrection_shiftedFourOffset_bounds_earlier_reflected_stride
      l hβ hl F (r := 0) hd hfit ha

/-- At offsets starting at r, the signed four-offset return differs from
the same powers of the original clipped measure by an error between
minus the earlier reflected bound and its multiplier times that bound. -/
theorem nativeShiftedFourOffsetResidual_mem_reflected_stride_bounds
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w d s a K r : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hd : 2 ≤ d)
    (hfit : 2 * w + d + (r + 3) * s + 2 ≤ l.val)
    (ha : a + K * s ≤ l.val - 2 * w - (d + (r + 3) * s)) {γ : ℝ} (hγ : 0 ≤ γ) :
    let R (n : ℕ) := nativeComplexSlabRay l β F d s n
    let C (n : ℕ) := ∫ x, x ^ n ∂nativeClippedRatioMeasure l hβ F d s
    let Δ := ∫ y, y ^ K * (1 - y) ∂nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F) a s
    (R (r + 2) - R (r + 3) - γ * (R r - R (r + 1))) -
      (C (r + 2) - C (r + 3) - γ * (C r - C (r + 1))) ∈ Icc (-Δ) (γ * Δ) := by
  let R (n : ℕ) := nativeComplexSlabRay l β F d s n
  let C (n : ℕ) := ∫ x, x ^ n ∂nativeClippedRatioMeasure l hβ F d s
  let e := nativeClippingCorrection l hβ F d s
  let Δ := ∫ y, y ^ K * (1 - y) ∂nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F) a s
  have hEq : (R (r + 2) - R (r + 3) - γ * (R r - R (r + 1))) -
      (C (r + 2) - C (r + 3) - γ * (C r - C (r + 1))) =
      γ * (e (r + 1) - e r) - (e (r + 3) - e (r + 2)) := by
    change _ = γ * ((R (r + 1) - C (r + 1)) - (R r - C r)) -
      ((R (r + 3) - C (r + 3)) - (R (r + 2) - C (r + 2)))
    ring
  obtain ⟨⟨hFirst₀, hFirst⟩, ⟨hThird₀, hThird⟩⟩ :=
    nativeClippingCorrection_shiftedFourOffset_bounds_earlier_reflected_stride
      l hβ hl F hd hfit ha
  change 0 ≤ e (r + 1) - e r at hFirst₀
  change e (r + 1) - e r ≤ Δ at hFirst
  change 0 ≤ e (r + 3) - e (r + 2) at hThird₀
  change e (r + 3) - e (r + 2) ≤ Δ at hThird
  have hPos := mul_nonneg hγ hFirst₀
  have hTop := mul_le_mul_of_nonneg_left hFirst hγ
  change _ ∈ Icc (-Δ) (γ * Δ)
  rw [hEq]
  exact ⟨by linarith only [hPos, hThird], by linarith only [hTop, hThird₀]⟩

/-- The unshifted four-offset residual is the zero-start specialization. -/
theorem nativeFourOffsetResidual_mem_reflected_stride_bounds
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w d s a K : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hd : 2 ≤ d)
    (hfit : 2 * w + d + 3 * s + 2 ≤ l.val)
    (ha : a + K * s ≤ l.val - 2 * w - (d + 3 * s)) {γ : ℝ} (hγ : 0 ≤ γ) :
    let R (n : ℕ) := nativeComplexSlabRay l β F d s n
    let C (n : ℕ) := ∫ x, x ^ n ∂nativeClippedRatioMeasure l hβ F d s
    let Δ := ∫ y, y ^ K * (1 - y) ∂nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F) a s
    (R 2 - R 3 - γ * (R 0 - R 1)) - (C 2 - C 3 - γ * (C 0 - C 1)) ∈ Icc (-Δ) (γ * Δ) := by
  simpa only [Nat.zero_add] using
    nativeShiftedFourOffsetResidual_mem_reflected_stride_bounds
      l hβ hl F (r := 0) hd hfit ha hγ

#print axioms nativeClippingCorrection_succ_sub_eq_earlier_reflected_kernel
#print axioms nativeClippingCorrection_fourOffset_bounds_earlier_reflected_stride
#print axioms nativeShiftedFourOffsetResidual_mem_reflected_stride_bounds
#print axioms nativeFourOffsetResidual_mem_reflected_stride_bounds

end NovemberBridge.WilsonConsecutiveClippingCorrection
