import NovemberBridge.WilsonClippedWindowMeasure
import Mathlib.MeasureTheory.Measure.WithDensity

/-! On the forward part of the marked periodic spectrum, increasing the
separation tilts the weights by a power of the same stride ratio. -/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonClippedForwardShift

open MeasureTheory Set ReflectedSlabTransferTrace WilsonThermalTransitionWindow
  WilsonComplexSlabThermalDecrement WilsonClippedWindowMeasure
open MathIR.YM.OsterwalderSeiler
open scoped ENNReal NNReal

/-- The tilt suppresses ratios strictly below one. The atom at one also
contains clipped backward pairs and carries no forward-shift identity. -/
def forwardShiftDensity (n : ℕ) : ℝ → ℝ≥0∞ :=
  (Iio (1 : ℝ)).indicator fun x => ENNReal.ofReal (x ^ n)

private theorem pairWeight_shift_eq_clippedRatioPoint_pow
    {ι : Type*} (D : SpectralPairData ι) {L d s n : ℕ}
    (hfit : d + n * s + 2 ≤ L) (i j : ι)
    (hx : clippedRatioPoint D s i j < 1) :
    pairWeight D L (d + n * s) i j =
      pairWeight D L d i j * clippedRatioPoint D s i j ^ n := by
  by_cases hi : D.ρ i = 0
  · have hzero (k : ℕ) (hk : L - k ≠ 0) : pairWeight D L k i j = 0 := by
      simp [pairWeight, hi, zero_pow hk]
    rw [hzero d (by omega), hzero (d + n * s) (by omega), zero_mul]
  have hRatio : (D.ρ j / D.ρ i) ^ s < 1 := by
    unfold clippedRatioPoint at hx
    exact (min_lt_iff.mp hx).resolve_left (lt_irrefl _)
  rw [pairWeight_shift D (a := d) (k := d + n * s) (by omega) (by omega) hi]
  rw [Nat.add_sub_cancel_left, Nat.mul_comm n s, pow_mul, clippedRatioPoint,
    min_eq_right hRatio.le]

/-- Shifting by an integer number of strides is an exact density tilt on
the forward ratios of one cylinder, with one normalization. -/
theorem restrict_clippedRatioMeasure_shift_eq_withDensity
    {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)
    {L d s n : ℕ} (hfit : d + n * s + 2 ≤ L) {Z : ℝ} (hZ : 0 ≤ Z) :
    (clippedRatioMeasure D L (d + n * s) s Z).restrict (Iio 1) =
      (clippedRatioMeasure D L d s Z).withDensity (forwardShiftDensity n) := by
  ext A hA
  rw [Measure.restrict_apply hA, withDensity_apply _ hA, ← lintegral_indicator hA]
  change clippedRatioMeasure D L (d + n * s) s Z (A ∩ Iio 1) =
    ∫⁻ x, A.indicator (forwardShiftDensity n) x ∂clippedRatioMeasure D L d s Z
  simp only [clippedRatioMeasure, Measure.sum_apply _ (hA.inter measurableSet_Iio),
    lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, Measure.smul_apply,
    Measure.dirac_apply' _ (hA.inter measurableSet_Iio), smul_eq_mul]
  congr 1
  ext i
  congr 1
  ext j
  let x := clippedRatioPoint D s i j
  by_cases hmem : x ∈ A ∩ Iio (1 : ℝ)
  · have hw : 0 ≤ pairWeight D L d i j / Z := div_nonneg (pairWeight_nonneg D L d i j) hZ
    rw [indicator_of_mem hmem, indicator_of_mem hmem.1, forwardShiftDensity,
      indicator_of_mem hmem.2, Pi.one_apply, mul_one,
      pairWeight_shift_eq_clippedRatioPoint_pow D hfit i j hmem.2, mul_comm _ (x ^ n),
      mul_div_assoc, ENNReal.ofReal_mul (pow_nonneg (clippedRatioPoint_mem_Icc D s i j).1 _),
      mul_comm]
  · rw [indicator_of_notMem hmem, mul_zero]
    by_cases hmemA : x ∈ A
    · have hmemI : x ∉ Iio (1 : ℝ) := fun h => hmem ⟨hmemA, h⟩
      rw [indicator_of_mem hmemA, forwardShiftDensity, indicator_of_notMem hmemI, mul_zero]
    · rw [indicator_of_notMem hmemA, mul_zero]

/-- The real and imaginary marks undergo the same tilt. The shift preserves
the complex mark, spatial slice, coupling, cylinder and partition. -/
theorem nativeClippedRatioMeasure_shift_eq_withDensity
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w d s n : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hfit : 2 * w + d + n * s + 2 ≤ l.val) :
    (nativeClippedRatioMeasure l hβ F (d + n * s) s).restrict (Iio 1) =
      (nativeClippedRatioMeasure l hβ F d s).withDensity (forwardShiftDensity n) := by
  have hZ : 0 ≤ normPartition l hβ l.val := by
    exact tsum_nonneg (fun i => (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).pow_nonneg' i _)
  have hfit' : d + n * s + 2 ≤ l.val - 2 * w := by omega
  unfold nativeClippedRatioMeasure
  rw [Measure.restrict_add, withDensity_add_measure,
    restrict_clippedRatioMeasure_shift_eq_withDensity _ hfit' hZ,
    restrict_clippedRatioMeasure_shift_eq_withDensity _ hfit' hZ]

/-- On one closed forward band the original and shifted normalized mass
are comparable, with the exact endpoint powers as constants. -/
theorem nativeClippedRatioMeasure_shift_band_bounds
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w d s n : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hfit : 2 * w + d + n * s + 2 ≤ l.val)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) :
    let E := Icc a b
    ENNReal.ofReal (a ^ n) * nativeClippedRatioMeasure l hβ F d s E ≤
      nativeClippedRatioMeasure l hβ F (d + n * s) s E ∧
    nativeClippedRatioMeasure l hβ F (d + n * s) s E ≤
      ENNReal.ofReal (b ^ n) * nativeClippedRatioMeasure l hβ F d s E := by
  let E := Icc a b
  let μ := nativeClippedRatioMeasure l hβ F d s
  let ν := nativeClippedRatioMeasure l hβ F (d + n * s) s
  have hE : MeasurableSet E := measurableSet_Icc
  have hsub : E ⊆ Iio 1 := fun _ hx => hx.2.trans_lt hb
  have hShift : ν E = ∫⁻ x in E, forwardShiftDensity n x ∂μ := by
    rw [← withDensity_apply _ hE, ← nativeClippedRatioMeasure_shift_eq_withDensity l hβ F hfit,
      Measure.restrict_apply hE, inter_eq_left.mpr hsub]
  change ENNReal.ofReal (a ^ n) * μ E ≤ ν E ∧ ν E ≤ ENNReal.ofReal (b ^ n) * μ E
  rw [hShift]
  constructor
  · rw [← Measure.restrict_apply_univ E, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := μ) hE] with x hx
    rw [forwardShiftDensity, indicator_of_mem (hsub hx)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha hx.1 n)
  · rw [← Measure.restrict_apply_univ E, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := μ) hE] with x hx
    rw [forwardShiftDensity, indicator_of_mem (hsub hx)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (ha.trans hx.1) hx.2 n)

/-- For positive finite physical energies, the translated mark has
exponential band-mass bounds at the two endpoints. The physical stride
σ can be instantiated with the lattice spacing times s. -/
theorem nativeClippedRatioMeasure_shift_energyBand_bounds
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w d s n : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hfit : 2 * w + d + n * s + 2 ≤ l.val)
    {σ L U : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    let E := Icc (Real.exp (-σ * U)) (Real.exp (-σ * L))
    ENNReal.ofReal (Real.exp (-((n : ℝ) * σ) * U)) * nativeClippedRatioMeasure l hβ F d s E ≤
      nativeClippedRatioMeasure l hβ F (d + n * s) s E ∧
    nativeClippedRatioMeasure l hβ F (d + n * s) s E ≤
      ENNReal.ofReal (Real.exp (-((n : ℝ) * σ) * L)) * nativeClippedRatioMeasure l hβ F d s E := by
  have hb : Real.exp (-σ * L) < 1 := by
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hσ) hL)
  have exp_pow (r : ℝ) : (Real.exp (-σ * r)) ^ n = Real.exp (-((n : ℝ) * σ) * r) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simpa only [exp_pow] using
    nativeClippedRatioMeasure_shift_band_bounds l hβ F hfit (Real.exp_pos (-σ * U)).le hb

/-- The forward upper comparison in real mass units on the same
normalized cylinder. -/
theorem nativeClippedRatioMeasure_shift_energyBand_real_le
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w d s n : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hfit : 2 * w + d + n * s + 2 ≤ l.val)
    {σ L U : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    let E := Icc (Real.exp (-σ * U)) (Real.exp (-σ * L))
    (nativeClippedRatioMeasure l hβ F (d + n * s) s).real E ≤
      Real.exp (-((n : ℝ) * σ) * L) * (nativeClippedRatioMeasure l hβ F d s).real E := by
  let E := Icc (Real.exp (-σ * U)) (Real.exp (-σ * L))
  let ξ := nativeClippedRatioMeasure l hβ F d s
  letI : IsFiniteMeasure ξ := nativeClippedRatioMeasure_isFinite l hβ F (by omega) s
  have h := (nativeClippedRatioMeasure_shift_energyBand_bounds l hβ F hfit hσ hL (U := U)).2
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ξ E)) h
  simpa only [measureReal_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg (-((n : ℝ) * σ) * L))] using hm

#print axioms nativeClippedRatioMeasure_shift_eq_withDensity
#print axioms nativeClippedRatioMeasure_shift_energyBand_bounds

end NovemberBridge.WilsonClippedForwardShift
