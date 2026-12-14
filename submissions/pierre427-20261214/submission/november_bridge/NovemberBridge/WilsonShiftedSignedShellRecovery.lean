import NovemberBridge.NativeWardForwardBandMass
import NovemberBridge.WilsonConsecutiveClippingCorrection

/-! The signed four-return test after a shift pays for an interior
forward shell, while the negative hard spectrum is damped at the
threshold. The raw test uses only the later adjacent clipping error. -/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonShiftedSignedShellRecovery

open MeasureTheory Set ReflectedSlabTransferTrace NativeWardForwardBandMass
open WilsonClippedWindowMeasure WilsonConsecutiveClippingCorrection
open MathIR.YM.ContinuumBernsteinWidderSpectralBridge MathIR.YM.OsterwalderSeiler

/-- The unclipped signed polynomial itself, evaluated on the clipped
ratio. The additional power preserves the sign and damps small ratios. -/
def shiftedSignedKernel (r : ℕ) (γ x : ℝ) : ℝ :=
  x ^ r * ((x ^ 2 - γ) * (1 - x))

/-- The four returns at offsets r through r + 3 with the same multiplier
as the shifted signed polynomial. -/
def shiftedSignedReturn (r : ℕ) (γ : ℝ) (R : ℕ → ℝ) : ℝ :=
  R (r + 2) - R (r + 3) - γ * (R r - R (r + 1))

private theorem exp_neg_stride_pow (τ E : ℝ) (r : ℕ) :
    (Real.exp (-τ * E)) ^ r = Real.exp (-((r : ℝ) * τ) * E) := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private theorem threshold_sq (τ M : ℝ) :
    (Real.exp (-τ * M)) ^ 2 = Real.exp (-(2 * τ * M)) := by
  simpa only [Nat.cast_ofNat, neg_mul] using exp_neg_stride_pow τ M 2

/-- Recover the unweighted mass of an interior positive shell from the
full signed integral. Only ratios strictly below the threshold incur
a negative penalty, with two additional powers of their threshold. -/
theorem shiftedSigned_shell_le_integral_add_hardTail {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0) {τ L U M : ℝ}
    (hτ : 0 < τ) (hL : 0 < L) (_hLU : L ≤ U) (hUM : U < M) (r : ℕ) :
    Real.exp (-((r : ℝ) * τ) * U) * forwardRatioBandCoefficient τ L U M *
      ν.real (forwardRatioBand τ L U) ≤
        (∫ x, shiftedSignedKernel r (Real.exp (-(2 * τ * M))) x ∂ν) +
          Real.exp (-(((r : ℝ) + 2) * τ) * M) * ν.real (Iio (Real.exp (-τ * M))) := by
  let q := Real.exp (-τ * M)
  let u := Real.exp (-τ * U)
  let γ := Real.exp (-(2 * τ * M))
  let H := Iio q
  let E := forwardRatioBand τ L U
  let c := u ^ r * forwardRatioBandCoefficient τ L U M
  let penalty := q ^ r * γ
  let f := shiftedSignedKernel r γ
  have hγ : q ^ 2 = γ := threshold_sq τ M
  have hq0 : 0 < q := Real.exp_pos _
  have hu0 : 0 < u := Real.exp_pos _
  have hqu : q < u := Real.exp_lt_exp.mpr
    (mul_lt_mul_of_neg_left hUM (neg_neg_of_pos hτ))
  have hE : MeasurableSet E := measurableSet_Icc
  have hH : MeasurableSet H := measurableSet_Iio
  have hf : Continuous f := (continuous_id.pow r).mul
    (((continuous_id.pow 2).sub continuous_const).mul (continuous_const.sub continuous_id))
  have hInt := integrable_of_continuousOn_Icc hν hf.aestronglyMeasurable hf.continuousOn
  let a : ℝ → ℝ := E.indicator (fun _ => c)
  let b : ℝ → ℝ := H.indicator (fun _ => penalty)
  have ha : Integrable a ν := (integrable_const _).indicator hE
  have hb : Integrable b ν := (integrable_const _).indicator hH
  have hPoint : ∀ᵐ x ∂ν, a x - b x ≤ f x := by
    filter_upwards [ae_iff.mpr hν] with x hx
    change x ∈ Icc (0 : ℝ) 1 at hx
    have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hSigned (hxq : q ≤ x) : 0 ≤ (x ^ 2 - γ) * (1 - x) := by
      exact mul_nonneg (sub_nonneg.mpr (hγ.symm.trans_le (pow_le_pow_left₀ hq0.le hxq 2))) hx1
    by_cases hxE : x ∈ E
    · have hxu : u ≤ x := hxE.1
      have hxq := hqu.le.trans hxu
      have hNot : x ∉ H := not_lt_of_ge hxq
      rw [show a x = c from indicator_of_mem hxE _, show b x = 0 from indicator_of_notMem hNot _, sub_zero]
      have hBand := forwardRatioBandCoefficient_le_signed hτ hL hUM hxE
      change forwardRatioBandCoefficient τ L U M ≤ max 0 ((x ^ 2 - γ) * (1 - x)) at hBand
      rw [max_eq_right (hSigned hxq)] at hBand
      exact mul_le_mul (pow_le_pow_left₀ hu0.le hxu r) hBand
        (forwardRatioBandCoefficient_pos hτ hL hUM).le (pow_nonneg hx.1 _)
    · rw [show a x = 0 from indicator_of_notMem hxE _]
      by_cases hxH : x ∈ H
      · have hxq : x ≤ q := hxH.le
        have hLow : -γ ≤ (x ^ 2 - γ) * (1 - x) := by
          calc
            -γ ≤ -γ * (1 - x) :=
              le_mul_of_le_one_right (neg_nonpos.mpr (Real.exp_pos _).le) (sub_le_self _ hx.1)
            _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg x]) hx1
        have hNeg : -penalty ≤ f x := by
          calc
            -penalty = q ^ r * (-γ) := by simp [penalty]
            _ ≤ x ^ r * (-γ) :=
              mul_le_mul_of_nonpos_right (pow_le_pow_left₀ hx.1 hxq r) (neg_nonpos.mpr (Real.exp_pos _).le)
            _ ≤ f x := mul_le_mul_of_nonneg_left hLow (pow_nonneg hx.1 _)
        rw [show b x = penalty from indicator_of_mem hxH _, zero_sub]
        exact hNeg
      · rw [show b x = 0 from indicator_of_notMem hxH _, sub_zero]
        exact mul_nonneg (pow_nonneg hx.1 _) (hSigned (le_of_not_gt hxH))
  have hI := integral_mono_ae (ha.sub hb) hInt hPoint
  change (∫ x, a x - b x ∂ν) ≤ ∫ x, f x ∂ν at hI
  rw [integral_sub ha hb, show a = E.indicator (fun _ => c) by rfl,
    show b = H.indicator (fun _ => penalty) by rfl, integral_indicator hE, integral_indicator hH,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    mul_comm (ν.real E), mul_comm (ν.real H)] at hI
  have hpenalty : penalty = Real.exp (-(((r : ℝ) + 2) * τ) * M) := by
    dsimp only [penalty]
    rw [← hγ, ← pow_add, exp_neg_stride_pow]
    simp only [Nat.cast_add, Nat.cast_ofNat]
  rw [hpenalty] at hI
  dsimp only [c, u] at hI
  rw [exp_neg_stride_pow] at hI
  exact sub_le_iff_le_add.mp hI

/-- Exact polynomial readout from the consecutive clipped power moments
of the original normalized measure. -/
theorem shiftedSigned_integral_eq_shiftedSignedReturn {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0) (r : ℕ) (γ : ℝ) :
    (∫ x, shiftedSignedKernel r γ x ∂ν) = shiftedSignedReturn r γ (fun n => ∫ x, x ^ n ∂ν) := by
  have hPow (n : ℕ) : Integrable (fun x : ℝ => x ^ n) ν :=
    integrable_of_continuousOn_Icc hν
      (continuous_id.pow n).aestronglyMeasurable (continuous_id.pow n).continuousOn
  have hEq (x : ℝ) : shiftedSignedKernel r γ x =
      (x ^ (r + 2) - x ^ (r + 3)) - γ * (x ^ r - x ^ (r + 1)) := by
    unfold shiftedSignedKernel
    rw [pow_add x r 2, pow_add x r 3, pow_add x r 1, pow_one]
    ring
  let A (x : ℝ) := x ^ (r + 2) - x ^ (r + 3)
  let B (x : ℝ) := x ^ r - x ^ (r + 1)
  have hA : Integrable A ν := (hPow _).sub (hPow _)
  have hB : Integrable B ν := (hPow _).sub (hPow _)
  simp_rw [hEq]
  change (∫ x, A x - γ * B x ∂ν) = _
  rw [integral_sub hA (hB.const_mul _), integral_const_mul]
  unfold A B
  rw [integral_sub (hPow _) (hPow _), integral_sub (hPow _) (hPow _)]
  rfl

/-- Recover shell mass on an actual periodic Wilson mark directly from
its four raw shifted returns, paying at most one reflected decrement.
The hard penalty uses the original normalized hard tail of that same
mark. -/
theorem nativeFourOffsetShifted_shell_le_observed_add_reflected
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hl : 3 ≤ l.val) {w d s r a K : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hd : 2 ≤ d)
    (hfit : 2 * w + d + (r + 3) * s + 2 ≤ l.val)
    (ha : a + K * s ≤ l.val - 2 * w - (d + (r + 3) * s))
    {τ L U M : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hLU : L ≤ U) (hUM : U < M) :
    let μ := nativeClippedRatioMeasure l hβ F d s
    let γ := Real.exp (-(2 * τ * M))
    let Δ := ∫ y, y ^ K * (1 - y) ∂nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F) a s
    Real.exp (-((r : ℝ) * τ) * U) * forwardRatioBandCoefficient τ L U M *
      μ.real (forwardRatioBand τ L U) ≤
        shiftedSignedReturn r γ (nativeComplexSlabRay l β F d s) + Δ +
          Real.exp (-(((r : ℝ) + 2) * τ) * M) * μ.real (Iio (Real.exp (-τ * M))) := by
  let μ := nativeClippedRatioMeasure l hβ F d s
  let γ := Real.exp (-(2 * τ * M))
  let Δ := ∫ y, y ^ K * (1 - y) ∂nativeClippedRatioMeasure l hβ (reflectComplexSlabMark _ F) a s
  let R (n : ℕ) := nativeComplexSlabRay l β F d s n
  let C (n : ℕ) := ∫ x, x ^ n ∂μ
  let A := nativeClippingCorrection l hβ F d s
  letI : IsFiniteMeasure μ := nativeClippedRatioMeasure_isFinite l hβ F (by omega) s
  have hμ := nativeClippedRatioMeasure_support l hβ F d s
  have hstep : (r + 1) * s ≤ (r + 3) * s :=
    Nat.mul_le_mul_right s (by omega)
  have hEarlyFit : 2 * w + d + (r + 1) * s + 2 ≤ l.val := by omega
  have hEarlyAnchor : a + K * s ≤ l.val - 2 * w - (d + (r + 1) * s) := by omega
  have hLateFit : 2 * w + d + (r + 2 + 1) * s + 2 ≤ l.val := by simpa [Nat.add_assoc] using hfit
  have hLateAnchor : a + K * s ≤ l.val - 2 * w - (d + (r + 2 + 1) * s) := by
    simpa [Nat.add_assoc] using ha
  have hEarly := (nativeClippingCorrection_succ_sub_bounds_earlier_reflected_stride
    l hβ hl F (n := r) (a := a) (K := K) hd hEarlyFit hEarlyAnchor).1
  have hLate := (nativeClippingCorrection_succ_sub_bounds_earlier_reflected_stride
    l hβ hl F (n := r + 2) (a := a) (K := K) hd hLateFit hLateAnchor).2
  have hEarlyCost : 0 ≤ γ * (A (r + 1) - A r) := mul_nonneg (Real.exp_pos _).le hEarly
  have hLate' : A (r + 3) - A (r + 2) ≤ Δ := by simpa [Nat.add_assoc] using hLate
  have hEq : shiftedSignedReturn r γ C = shiftedSignedReturn r γ R +
      (A (r + 3) - A (r + 2)) - γ * (A (r + 1) - A r) := by
    dsimp [A, C, R, μ, shiftedSignedReturn, nativeClippingCorrection]
    ring
  have hSigned : (∫ x, shiftedSignedKernel r γ x ∂μ) ≤ shiftedSignedReturn r γ R + Δ := by
    rw [shiftedSigned_integral_eq_shiftedSignedReturn hμ]
    change shiftedSignedReturn r γ C ≤ shiftedSignedReturn r γ R + Δ
    rw [hEq]
    linarith only [hLate', hEarlyCost]
  exact (shiftedSigned_shell_le_integral_add_hardTail hμ hτ hL hLU hUM r).trans
    (add_le_add hSigned le_rfl)

#print axioms shiftedSigned_shell_le_integral_add_hardTail
#print axioms nativeFourOffsetShifted_shell_le_observed_add_reflected

end NovemberBridge.WilsonShiftedSignedShellRecovery
