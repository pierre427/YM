import MathIR.YM.SU2WilsonCentreOddContraction
import MathIR.YM.SU2WilsonWindingKilledRoutes
import MathIR.YM.SU2WilsonWindingStripHaar
import MathIR.YM.ResamplingTransferComparator

/-!
# A direct lower bound on long Wilson winding jumps

Opposite winding caps communicate in a single step. Transfer positivity
allows the stationary-mass-square return bound at lag one, and the exact
center seam compares that return to a crossing. A separate row comparison
pairs short endpoint increments with long ones and avoids a squared cap
mass for a narrow winding threshold.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.ResamplingTransferComparator (doobMarkovOp_sq_le_inner)
open MathIR.YM.R2ZeroModeH2TransverseBandBridge (indicatorObs)
open MathIR.YM.R2ZeroModeH2CompressedOperatorBridge (doobMarkovOp_iterate_selfAdjoint)
open MathIR.YM.SU2MultiSliceFiberTemporalGain (doobKernelPow)
open MathIR.YM.SU2ToronCapTwoTime
open MathIR.YM.SU2WilsonCentreOddContraction
open MathIR.YM.SU2WilsonWindingCentreCrossing
open MathIR.YM.SU2WilsonWindingKilledRoutes
open MathIR.YM.SU2WilsonWindingOrbitChord
open MathIR.YM.SU2WilsonWindingStripHaar
open MathIR.YM.VacuumThreeSliceLawWitness
open scoped ENNReal

namespace MathIR.YM.SU2WilsonWindingLongJumpLower

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}
local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S

/-- Wilson transfer positivity extends the stationary-mass-square return
bound to every lag. At an odd lag, the next even-lag norm is dominated by
the odd-lag quadratic form. -/
theorem sq_real_measure_le_rectangleFlow_of_nonneg (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (k : ℕ) {B : Set Cfg} (hB : MeasurableSet B) :
    ((groundStateMeasure E).real B)^2 ≤ rectangleFlow E k B B hB := by
  let m := k / 2
  by_cases he : k % 2 = 0
  · have hk : k = 2 * m := by dsimp [m]; omega
    rw [hk]
    exact sq_real_measure_le_rectangleFlow E m B hB
  · have hk : k = 2 * m + 1 := by dsimp [m]; omega
    rw [hk]
    let π := groundStateMeasure E
    let f := indicatorObs B hB
    let P := doobMarkovOp E
    let g := P^[m] f
    have hReturn : rectangleFlow E (2 * m + 1) B B hB = l2Inner π g (P g) := by
      unfold rectangleFlow l2Inner
      rw [show 2 * m + 1 = m + (m + 1) by omega, Function.iterate_add_apply,
        ← integral_indicator hB]
      calc
        _ = ∫ U, f U * P^[m] (P^[m + 1] f) U ∂π := by
          apply integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
          change B.indicator (fun V => P^[m] (P^[m + 1] f) V) U =
            B.indicator (fun _ => (1 : ℝ)) U * P^[m] (P^[m + 1] f) U
          by_cases hU : U ∈ B <;> simp [hU]
        _ = _ := by
          rw [doobMarkovOp_iterate_selfAdjoint E m f (P^[m + 1] f),
            Function.iterate_succ_apply']
    have h := sq_real_measure_le_rectangleFlow E (m + 1) B hB
    rw [rectangleFlow_even_return_eq_l2NormSq E (m + 1) hB, Function.iterate_succ_apply'] at h
    have hp := doobMarkovOp_sq_le_inner hβ E g
    rw [l2Inner_self_eq_l2NormSq] at hp
    exact (h.trans hp).trans_eq hReturn.symm

/-- Opposite winding endpoint regions communicate at every positive lag,
including a literal one-step jump with winding amplitude greater than one. -/
theorem rectangleFlow_ge_oppositeWinding (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (Q : Finset (spatialTorus3D L).Plaq) (ε : ℝ)
    {k : ℕ} (hk : 0 < k) :
    let A := windingEndpointRegion d Q ε false
    let B := windingEndpointRegion d Q ε true
    let hB := (isOpen_windingEndpointRegion d Q ε true).measurableSet
    Real.exp (-(2 * β * (L : ℝ)^2)) * ((groundStateMeasure E).real B)^2 ≤
      rectangleFlow E k A B hB := by
  intro A B hB
  have hsub : flipOn (centreSet d c) ⁻¹' B ⊆ A :=
    (preimage_windingEndpointRegion_centreSeam d c Q ε true).le
  exact (mul_le_mul_of_nonneg_left (sq_real_measure_le_rectangleFlow_of_nonneg E hβ k hB)
    (Real.exp_pos _).le).trans
    (rectangleFlow_ge_return_of_seam_preimage_subset E hβ d c hk hB hsub)

/-- Opposite winding endpoints witness jumps longer than any fixed
threshold at most one, under the actual stationary one-step law. -/
theorem oneStep_longWinding_ge_oppositeWinding (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (Q : Finset (spatialTorus3D L).Plaq) (ε : ℝ)
    {δ : ℝ} (hδ : δ ≤ 1) :
    Real.exp (-(2 * β * (L : ℝ)^2)) *
        ((groundStateMeasure E).real (windingEndpointRegion d Q ε true))^2 ≤
      (stationaryPairLaw E 1).real (shortWindingStep d δ)ᶜ := by
  let A := windingEndpointRegion d Q ε false
  let B := windingEndpointRegion d Q ε true
  have hA : MeasurableSet A := (isOpen_windingEndpointRegion d Q ε false).measurableSet
  have hB : MeasurableSet B := (isOpen_windingEndpointRegion d Q ε true).measurableSet
  have hSub : A ×ˢ B ⊆ (shortWindingStep d δ)ᶜ := by
    rintro ⟨U,V⟩ hz
    have hU : (1 / 2 : ℝ) < -meanWinding d U := hz.1.1
    have hV : (1 / 2 : ℝ) < meanWinding d V := hz.2.1
    change ¬ |meanWinding d U - meanWinding d V| ≤ δ
    have hAbs := neg_le_abs (meanWinding d U - meanWinding d V)
    linarith only [hU, hV, hAbs, hδ]
  have h := measureReal_mono (μ := stationaryPairLaw E 1) hSub
  rw [stationaryPairLaw_real_prod E 1 hA hB] at h
  exact (rectangleFlow_ge_oppositeWinding E hβ d c Q ε Nat.one_pos).trans h

/-- Reflect the destination of a one-step transition in the exact center
seam. The same area factor controls every source row. -/
private theorem doobKernelK_le_centrePreimage (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (U : Cfg) {H : Set Cfg}
    (hH : MeasurableSet H) :
    doobKernelK E U H ≤ ENNReal.ofReal (Real.exp (2 * β * (L : ℝ)^2)) *
      doobKernelK E U (flipOn (centreSet d c) ⁻¹' H) := by
  let T := flipOn (centreSet d c)
  let π := groundStateMeasure E
  let f : Cfg → ℝ≥0∞ := fun V => doobDensity E U V
  let r := Real.exp (2 * β * (L : ℝ)^2)
  have hMP : MeasurePreserving T π π := measurePreserving_centreSeam E hβ d c
  have hf : Measurable f := measurable_coe_nnreal_ennreal.comp
    (measurable_real_toNNReal.comp (doobKernelBM E).measurable'.of_uncurry_left)
  have hRatio (V : Cfg) : f (T V) ≤ ENNReal.ofReal r * f V := by
    change ENNReal.ofReal (doobKernel E U (T V)) ≤
      ENNReal.ofReal r * ENNReal.ofReal (doobKernel E U V)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (centreSeam_kernel_ratio E hβ d c U V)
  have hChange :
      (∫⁻ V in T ⁻¹' H, f (T V) ∂π) = ∫⁻ V in H, f V ∂π := by
    rw [← lintegral_indicator (hMP.measurable hH), ← lintegral_indicator hH]
    exact hMP.lintegral_comp (hf.indicator hH)
  rw [doobKernelK_apply, withDensity_apply _ hH, withDensity_apply _ (hMP.measurable hH),
    ← hChange, ← lintegral_const_mul _ hf]
  exact lintegral_mono hRatio

/-- Destination reflection has the same likelihood cost at every positive
native lag. The one-step comparison propagates through composition by
integration against the preceding source row. -/
theorem doobKernelPow_le_centrePreimage (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) {k : ℕ} (hk : 0 < k)
    (U : Cfg) {H : Set Cfg} (hH : MeasurableSet H) :
    doobKernelPow E k U H ≤ ENNReal.ofReal (Real.exp (2 * β * (L : ℝ)^2)) *
      doobKernelPow E k U (flipOn (centreSet d c) ⁻¹' H) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hp := (measurePreserving_centreSeam E hβ d c).measurable hH
  induction j generalizing U with
  | zero =>
      simpa [doobKernelPow] using doobKernelK_le_centrePreimage E hβ d c U hH
  | succ j ih =>
      rw [doobKernelPow, Kernel.comp_apply' _ _ _ hH,
        Kernel.comp_apply' _ _ _ hp, ← lintegral_const_mul _
          ((doobKernelPow E (j + 1)).measurable_coe hp)]
      exact lintegral_mono fun V => ih V (Nat.succ_pos j)

private theorem doobKernelPow_short_le_area_mul_long (E : PrincipalEigenpair S β) (hβ : 0 ≤ β)
    (d : Fin 3) (c : Fin L) {k : ℕ} (hk : 0 < k) (U : Cfg) (δ : ℝ) (hU : δ < |meanWinding d U|) :
    let H : Set Cfg := {V | |meanWinding d U - meanWinding d V| ≤ δ}
    doobKernelPow E k U H ≤ ENNReal.ofReal (Real.exp (2 * β * (L : ℝ)^2)) * doobKernelPow E k U Hᶜ := by
  intro H
  let T := flipOn (centreSet d c)
  have hH : MeasurableSet H :=
    measurableSet_le ((measurable_const.sub (continuous_meanWinding d).measurable).abs)
      measurable_const
  have hSub : T ⁻¹' H ⊆ Hᶜ := by
    intro V hTV hV
    have h₁ : |meanWinding d U - meanWinding d V| ≤ δ := hV
    have h₂ : |meanWinding d U - meanWinding d (T V)| ≤ δ := hTV
    rw [meanWinding_centreFlip] at h₂
    have hTri := abs_add_le (meanWinding d U - meanWinding d V)
      (meanWinding d U - -meanWinding d V)
    rw [show meanWinding d U - meanWinding d V + (meanWinding d U - -meanWinding d V) =
      2 * meanWinding d U by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hTri
    linarith only [hTri, h₁, h₂, hU]
  exact (doobKernelPow_le_centrePreimage E hβ d c hk U hH).trans
    (mul_le_mul_right (measure_mono hSub) _)

/-- Pairing each short destination with its seam-flipped destination gives
a lower bound linear in the stationary mass outside the start strip. -/
theorem lagged_longWinding_ge_outsideStrip (E : PrincipalEigenpair S β) (hβ : 0 ≤ β)
    (d : Fin 3) (c : Fin L) {k : ℕ} (hk : 0 < k) (δ : ℝ) :
    (groundStateMeasure E).real {U | δ < |meanWinding d U|} /
        (1 + Real.exp (2 * β * (L : ℝ)^2)) ≤
      (stationaryPairLaw E k).real (shortWindingStep d δ)ᶜ := by
  let π := groundStateMeasure E
  let B : Set Cfg := {U | δ < |meanWinding d U|}
  let A : Set (Cfg × Cfg) := (shortWindingStep d δ)ᶜ
  let r := Real.exp (2 * β * (L : ℝ)^2)
  have hr : 0 < r := Real.exp_pos _
  have hB : MeasurableSet B := measurableSet_lt measurable_const
    (continuous_meanWinding d).measurable.abs
  have hA : MeasurableSet A := (measurableSet_shortWindingStep d δ).compl
  have hPoint (U : Cfg) : B.indicator (fun _ => (1 : ℝ≥0∞)) U ≤
      (1 + ENNReal.ofReal r) * (doobKernelPow E k U) (Prod.mk U ⁻¹' A) := by
    by_cases hU : U ∈ B
    · rw [Set.indicator_of_mem hU]
      let H : Set Cfg := {V | |meanWinding d U - meanWinding d V| ≤ δ}
      have hH : MeasurableSet H :=
        measurableSet_le ((measurable_const.sub (continuous_meanWinding d).measurable).abs)
          measurable_const
      have hshort := doobKernelPow_short_le_area_mul_long E hβ d c hk U δ hU
      change 1 ≤ (1 + ENNReal.ofReal r) * doobKernelPow E k U Hᶜ
      calc
        _ = doobKernelPow E k U H + doobKernelPow E k U Hᶜ := by
          rw [measure_add_measure_compl hH, measure_univ]
        _ ≤ ENNReal.ofReal r * doobKernelPow E k U Hᶜ + doobKernelPow E k U Hᶜ :=
          add_le_add hshort le_rfl
        _ = _ := by rw [add_mul, one_mul, add_comm]
    · simp [hU]
  have hMass : π B ≤ (1 + ENNReal.ofReal r) * stationaryPairLaw E k A := by
    unfold stationaryPairLaw
    rw [Measure.compProd_apply hA, ← lintegral_const_mul _
      (Kernel.measurable_kernel_prodMk_left hA)]
    have hInd : ∫⁻ U, B.indicator (fun _ => (1 : ℝ≥0∞)) U ∂π = π B := by
      rw [lintegral_indicator_const hB, one_mul]
    rw [← hInd]
    exact lintegral_mono hPoint
  have hFinite : (1 + ENNReal.ofReal r) * stationaryPairLaw E k A ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)
      (measure_ne_top _ _)
  have hReal := ENNReal.toReal_mono hFinite hMass
  rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hr.le] at hReal
  change (π B).toReal / (1 + r) ≤ ((stationaryPairLaw E k) A).toReal
  exact (div_le_iff₀ (by positivity : 0 < 1 + r)).mpr (by simpa only [mul_comm] using hReal)

/-- The single native step is the lag-one case of the seam comparison. -/
theorem oneStep_longWinding_ge_outsideStrip (E : PrincipalEigenpair S β) (hβ : 0 ≤ β)
    (d : Fin 3) (c : Fin L) (δ : ℝ) :
    (groundStateMeasure E).real {U | δ < |meanWinding d U|} /
        (1 + Real.exp (2 * β * (L : ℝ)^2)) ≤
      (stationaryPairLaw E 1).real (shortWindingStep d δ)ᶜ :=
  lagged_longWinding_ge_outsideStrip E hβ d c Nat.one_pos δ

/-- At the strip radius supplied by the exact single-link staple law, the
stationary probability outside the start strip is explicit. The remaining
factor is the cost of implementing the full center seam in one step. -/
theorem oneStep_longWinding_ge_stapleScale (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hL : 2 ≤ L) (d : Fin 3) (c : Fin L)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    let s := (1 + 6 * β)⁻¹
    let δ := κ * (s * Real.sqrt (s / 2)) / (L : ℝ)^2
    (1 - 4 * Real.exp 1 * κ) / (1 + Real.exp (2 * β * (L : ℝ)^2)) ≤
      (stationaryPairLaw E 1).real (shortWindingStep d δ)ᶜ := by
  intro s δ
  let π := groundStateMeasure E
  let C : Set Cfg := {U | |meanWinding d U| ≤ δ}
  have hC : MeasurableSet C :=
    measurableSet_le (continuous_meanWinding d).measurable.abs measurable_const
  have hStrip : π.real C ≤ 4 * Real.exp 1 * κ :=
    groundStateMeasure_meanWinding_strip_le hβ hL E d hκ
  have hOut : {U | δ < |meanWinding d U|} = Cᶜ := by
    ext U
    change δ < |meanWinding d U| ↔ ¬ |meanWinding d U| ≤ δ
    exact not_le.symm
  have hOutside : 1 - 4 * Real.exp 1 * κ ≤ π.real {U | δ < |meanWinding d U|} := by
    rw [hOut, probReal_compl_eq_one_sub hC]
    linarith only [hStrip]
  exact (div_le_div_of_nonneg_right hOutside (by positivity)).trans
    (oneStep_longWinding_ge_outsideStrip E hβ d c δ)

#print axioms sq_real_measure_le_rectangleFlow_of_nonneg
#print axioms rectangleFlow_ge_oppositeWinding
#print axioms oneStep_longWinding_ge_oppositeWinding
#print axioms doobKernelPow_le_centrePreimage
#print axioms lagged_longWinding_ge_outsideStrip
#print axioms oneStep_longWinding_ge_outsideStrip
#print axioms oneStep_longWinding_ge_stapleScale

end
end MathIR.YM.SU2WilsonWindingLongJumpLower
