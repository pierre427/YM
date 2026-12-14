import MathIR.YM.SU2JointRefTransverseBandBridge
import MathIR.YM.SU2WilsonToronNullSetBridge
import MathIR.YM.SU2GlobalInvBetaSingleLinkPoincareBridge
import MathIR.YM.SU2SlabLocalDensityRatio

/-!
# Local variance comparison for the Wilson joint reference

The spatial half-action cancels in the ratio of the Wilson and spatial-Gibbs
densities. Normalizing each law on the same cell then bounds variance by the
oscillation of the remaining kinetic tilt.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace MathIR.YM.SU2JointRefLocalVariance

open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.R2ZeroModeH2
open MathIR.YM.R2ZeroModeCoordinate
open MathIR.YM.R2Assembly
open MathIR.YM.R2ZeroModeH2ToronNonDominationBridge
open MathIR.YM.SU2JointRefTransverseBand
open MathIR.YM.SU2WilsonToronNullSet
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.R2ZeroModeH2ChangeOfMeasureBridge
open MathIR.YM.R2ZeroModeH2TransverseBandBridge
open MathIR.YM.SU2GlobalInvBetaSingleLinkPoincare
open MathIR.YM.SU2SlabLocalDensityRatio
open MathIR.YM.SU2SpatialGibbsJointReference

noncomputable section

private theorem normalized_restrictions_compare
    {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (d : X → ℝ≥0∞) (hν : ν = μ.withDensity d)
    (hd : Measurable d) {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ 0)
    (hνA : ν A ≠ 0) {K : ℝ≥0∞}
    (hOsc : ∀ x ∈ A, ∀ y ∈ A, d x ≤ K * d y) :
    condProbMeasure ν A ≤ K • condProbMeasure μ A ∧
      condProbMeasure μ A ≤ K • condProbMeasure ν A := by
  let m := ν A / μ A
  have hMass : (ν A)⁻¹ * m = (μ A)⁻¹ := by
    dsimp [m]
    rw [div_eq_mul_inv, ENNReal.inv_mul_cancel_left hνA (measure_ne_top ν A)]
  have hMean : (∫⁻ y in A, d y ∂μ) = ν A := by rw [hν, withDensity_apply _ hA]
  have hUpper (x : X) (hx : x ∈ A) : d x ≤ K * m := by
    calc
      d x = (d x * μ A) / μ A := (ENNReal.mul_div_cancel_right hμA (measure_ne_top μ A)).symm
      _ ≤ (K * ν A) / μ A := by
        refine ENNReal.div_le_div_right ?_ _
        rw [← setLIntegral_const, ← hMean, ← lintegral_const_mul _ hd]
        exact lintegral_mono_ae ((ae_restrict_mem hA).mono fun y hy => hOsc x hx y hy)
      _ = K * m := by simp [m, div_eq_mul_inv, mul_assoc]
  have hLower (x : X) (hx : x ∈ A) : m ≤ K * d x := by
    apply (ENNReal.div_le_iff hμA (measure_ne_top μ A)).mpr
    rw [← hMean, ← setLIntegral_const]
    exact lintegral_mono_ae ((ae_restrict_mem hA).mono fun y hy => hOsc y hy x hx)
  constructor
  · refine Measure.le_iff.mpr fun B hB => ?_
    simp only [condProbMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB]
    have hSub : ∀ᵐ x ∂μ.restrict (B ∩ A), d x ≤ K * m :=
      (ae_restrict_mem (hB.inter hA)).mono fun x hx => hUpper x hx.2
    calc
      _ ≤ (ν A)⁻¹ * ((K * m) * μ (B ∩ A)) := by
        refine mul_le_mul_right ?_ _
        rw [hν, withDensity_apply _ (hB.inter hA), ← setLIntegral_const]
        exact lintegral_mono_ae hSub
      _ = _ := by
        calc
          _ = K * (( (ν A)⁻¹ * m) * μ (B ∩ A)) := by ac_rfl
          _ = _ := by rw [hMass]
  · refine Measure.le_iff.mpr fun B hB => ?_
    simp only [condProbMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB]
    have hSub : ∀ᵐ x ∂μ.restrict (B ∩ A), m ≤ K * d x :=
      (ae_restrict_mem (hB.inter hA)).mono fun x hx => hLower x hx.2
    calc
      _ = (ν A)⁻¹ * (m * μ (B ∩ A)) := by rw [← hMass, mul_assoc]
      _ ≤ (ν A)⁻¹ * (K * ν (B ∩ A)) := by
        refine mul_le_mul_right ?_ _
        rw [hν, withDensity_apply _ (hB.inter hA), ← lintegral_const_mul _ hd, ← setLIntegral_const]
        exact lintegral_mono_ae hSub
      _ = _ := by ac_rfl

/-- The one-time Wilson density relative to the spatial Gibbs law has no
spatial-action cost in its pointwise oscillation. -/
theorem doobToSpatialGibbsDensity_le_of_chord
    {S : SpatialSlice} {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (U V : SpatialConfig S) :
    doobToSpatialGibbsDensity E U ≤
      Real.exp (2 * β * edgeChordSum U V) * doobToSpatialGibbsDensity E V := by
  let q (X : SpatialConfig S) := E.ψ0 X / Real.exp ((β / 2) * spatialWilsonAction S X)
  have hq (X : SpatialConfig S) : 0 ≤ q X := div_nonneg (E.ψ0_pos X).le (Real.exp_pos _).le
  have hρ (X : SpatialConfig S) : doobToSpatialGibbsDensity E X = spatialGibbsZ S β * q X ^ 2 := by
    have hExp : Real.exp ((β / 2) * spatialWilsonAction S X) ^ 2 =
        Real.exp (β * spatialWilsonAction S X) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    unfold doobToSpatialGibbsDensity spatialGibbsWeight q
    rw [div_pow, hExp, mul_div_assoc]
  rw [hρ, hρ]
  have hc := halfActionNormalizedVacuum_le hβ E U V
  change q U ≤ Real.exp (β * edgeChordSum U V) * q V at hc
  have hsq := pow_le_pow_left₀ (hq U) hc 2
  rw [mul_pow, ← Real.exp_nat_mul] at hsq
  simp only [Nat.cast_ofNat, mul_assoc] at hsq ⊢
  exact (mul_le_mul_of_nonneg_left hsq (spatialGibbsZ_pos S β).le).trans_eq (by ring)

/-- On any common cell with bounded total chord displacement, the two
normalized one-time laws give the same variance to within reciprocal
factors. No ambient-volume factor enters the cell comparison. -/
theorem local_joint_reference_variance_compare
    {S : SpatialSlice} {β D : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    {A : Set (SpatialConfig S)} (hA : MeasurableSet A)
    (hRef : 0 < (spatialGibbsMeasure S β A).toReal)
    (hWilson : 0 < (groundStateMeasure E A).toReal)
    (hDiameter : ∀ U ∈ A, ∀ V ∈ A, edgeChordSum U V ≤ D)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    let Vref := probVar (condProbMeasure (spatialGibbsMeasure S β) A) f
    let Vwilson := probVar (condProbMeasure (groundStateMeasure E) A) f
    Real.exp (-(2 * β * D)) * Vref ≤ Vwilson ∧ Vwilson ≤ Real.exp (2 * β * D) * Vref := by
  let μ := spatialGibbsMeasure S β
  let ν := groundStateMeasure E
  let c := Real.exp (2 * β * D)
  letI := isProbabilityMeasure_condProbMeasure μ hRef
  letI := isProbabilityMeasure_condProbMeasure ν hWilson
  let d := fun U => ENNReal.ofReal (doobToSpatialGibbsDensity E U)
  have hd : Measurable d := ENNReal.measurable_ofReal.comp (measurable_doobToSpatialGibbsDensity E)
  have hμA : μ A ≠ 0 := fun h => hRef.ne' (by rw [show spatialGibbsMeasure S β A = 0 from h, ENNReal.toReal_zero])
  have hνA : ν A ≠ 0 := fun h => hWilson.ne' (by rw [show groundStateMeasure E A = 0 from h, ENNReal.toReal_zero])
  have hOsc (U : SpatialConfig S) (hU : U ∈ A) (V : SpatialConfig S) (hV : V ∈ A) :
      d U ≤ ENNReal.ofReal c * d V := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    exact (doobToSpatialGibbsDensity_le_of_chord hβ E U V).trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hDiameter U hU V hV) (by positivity)))
        (doobToSpatialGibbsDensity_pos E V).le)
  obtain ⟨hHi, hLo⟩ := normalized_restrictions_compare μ ν d
    (groundStateMeasure_eq_withDensity_spatialGibbs E) hd hA hμA hνA hOsc
  have hc : 0 < c := Real.exp_pos _
  refine ⟨?_, var_le_mul_of_measure_le _ _ hc.le hHi f⟩
  have hBack := var_le_mul_of_measure_le _ _ hc.le hLo f
  have hLow := mul_le_mul_of_nonneg_left hBack (inv_nonneg.mpr hc.le)
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hLow
  simpa only [c, Real.exp_neg] using hLow

/-- The transverse-band test on a common cell of inverse-coupling chord
diameter has the stated volume-independent variance comparison. -/
theorem transverseBand_local_variance_compare
    {L : ℕ} [NeZero L] {β κ : ℝ} (hβ : 0 < β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α δ : ℝ)
    {A : Set (SpatialConfig (spatialTorus3D L))} (hA : MeasurableSet A)
    (hRef : 0 < (spatialGibbsMeasure (spatialTorus3D L) β A).toReal)
    (hWilson : 0 < (groundStateMeasure E A).toReal)
    (hDiameter : ∀ U ∈ A, ∀ V ∈ A, edgeChordSum U V ≤ κ / β) :
    let f := compObs (zeroModeCoordFull L n α) (transverseBandInd δ)
    let Vref := probVar (condProbMeasure (spatialGibbsMeasure (spatialTorus3D L) β) A) f
    let Vwilson := probVar (condProbMeasure (groundStateMeasure E) A) f
    Real.exp (-(2 * κ)) * Vref ≤ Vwilson ∧ Vwilson ≤ Real.exp (2 * κ) * Vref := by
  have hScale : 2 * β * (κ / β) = 2 * κ := by field_simp [hβ.ne']
  simpa only [hScale] using local_joint_reference_variance_compare hβ.le E hA hRef hWilson hDiameter
    (compObs (zeroModeCoordFull L n α) (transverseBandInd δ))

/-- Every inverse-coupling chord cap about a flat toron supports a positive
transverse band variance. The same cap and band give a two-sided comparison
between the conditioned Wilson and spatial-Gibbs laws. -/
theorem toronCap_transverseBand_positive_variance_compare
    {L : ℕ} [NeZero L] {β κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (φ : Fin 3 → ℝ) :
    let A := {U | edgeChordSum U (flatConst (L := L) (abelianToron L φ)) < κ / (2 * β)}
    ∃ δ > 0,
      let f := compObs (zeroModeCoordFull L n α) (transverseBandInd δ)
      let Vref := probVar (condProbMeasure (spatialGibbsMeasure (spatialTorus3D L) β) A) f
      let Vwilson := probVar (condProbMeasure (groundStateMeasure E) A) f
      0 < Vwilson ∧ Real.exp (-(2 * κ)) * Vref ≤ Vwilson ∧
        Vwilson ≤ Real.exp (2 * κ) * Vref := by
  intro A
  let S := spatialTorus3D L
  let μ := spatialGibbsMeasure S β
  let W : SpatialConfig S := flatConst (abelianToron L φ)
  let r := κ / (2 * β)
  let F (U : SpatialConfig S) := |toronDefect 0 (zeroModeFull n α U)|
  have hF : Continuous F := ((continuous_toronDefect 0).comp (continuous_zeroModeFull n α)).abs
  have hFW : F W = 0 := by
    change |toronDefect 0 (zeroModeFull n α
      (flatConst (L := L) (abelianToron L φ)))| = 0
    simp only [toronDefect_zero_on_abelianToron n α φ 0, abs_zero]
  have hA : IsOpen A := by
    change IsOpen {U : SpatialConfig S | edgeChordSum U W < r}
    have hPair : Continuous (fun U : SpatialConfig S => (U, W)) :=
      continuous_id.prodMk continuous_const
    have hChord := (continuous_edgeChordSum (S := S)).comp hPair
    simpa only [Function.comp_def] using isOpen_lt hChord (continuous_const (y := r))
  have hWA : W ∈ A := by
    change edgeChordSum W W < r
    rw [edgeChordSum_self]
    exact div_pos hκ (by positivity)
  have hRef : 0 < μ A := spatialGibbsMeasure_open_pos S β hA ⟨W, hWA⟩
  have hWilson : 0 < groundStateMeasure E A := groundStateMeasure_open_pos E hA ⟨W, hWA⟩
  have hHaar : sliceHaar S {U | F U = 0} = 0 := by
    simpa only [F, abs_eq_zero] using sliceHaar_transverseDefect_zero_eq_zero (L := L) n hα
  have hNull : groundStateMeasure E {U | F U = 0} = 0 :=
    groundStateMeasure_absolutelyContinuous_sliceHaar E hHaar
  obtain ⟨U, hUA, hU⟩ : ∃ U ∈ A, F U ≠ 0 := by
    by_contra! h
    exact hWilson.ne' (measure_mono_null h hNull)
  let δ := F U / 2
  have hUpos : 0 < F U := lt_of_le_of_ne (abs_nonneg _) hU.symm
  have hδ : 0 < δ := half_pos hUpos
  let B : Set (SpatialConfig S) := {V | δ ≤ F V}
  have hB : MeasurableSet B := measurableSet_le measurable_const hF.measurable
  let ν := condProbMeasure μ A
  have hRefReal : 0 < (μ A).toReal := ENNReal.toReal_pos hRef.ne' (measure_ne_top μ A)
  have hWilsonReal : 0 < (groundStateMeasure E A).toReal :=
    ENNReal.toReal_pos hWilson.ne' (measure_ne_top _ _)
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_condProbMeasure μ hRefReal
  have hPositive (C : Set (SpatialConfig S)) (hC : MeasurableSet C) (hMass : 0 < μ (C ∩ A)) :
      0 < (ν C).toReal := by
    apply ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    change ((μ A)⁻¹ • μ.restrict A) C ≠ 0
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hC]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) hMass.ne'
  have hMassB : 0 < μ (B ∩ A) := by
    let G : Set (SpatialConfig S) := {V | δ < F V}
    have hG : IsOpen G := isOpen_lt continuous_const hF
    have hUG : U ∈ G := by change δ < F U; dsimp [δ]; linarith
    have hPos : 0 < μ (G ∩ A) := spatialGibbsMeasure_open_pos S β (hG.inter hA) ⟨U, hUG, hUA⟩
    refine hPos.trans_le (measure_mono fun V h => ⟨?_, h.2⟩)
    change δ ≤ F V
    exact le_of_lt (show δ < F V from h.1)
  have hMassBC : 0 < μ (Bᶜ ∩ A) := by
    have hOpen : IsOpen Bᶜ := by
      change IsOpen {V : SpatialConfig S | ¬ δ ≤ F V}
      simpa only [not_le] using isOpen_lt hF (continuous_const (y := δ))
    exact spatialGibbsMeasure_open_pos S β (hOpen.inter hA) ⟨W, by
      change ¬ δ ≤ F W
      rw [hFW]
      exact not_le_of_gt hδ, hWA⟩
  have hComplement : (ν Bᶜ).toReal = 1 - (ν B).toReal := by
    rw [measure_compl hB (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
  let f := compObs (zeroModeCoordFull L n α) (transverseBandInd δ)
  have hf : f = indicatorObs B hB := by
    ext V
    rfl
  have hVarRef : 0 < probVar ν f := by
    rw [hf, probVar_indicator_eq, ← hComplement]
    exact mul_pos (hPositive B hB hMassB) (hPositive Bᶜ hB.compl hMassBC)
  have hDiam (U₁ : SpatialConfig S) (h₁ : U₁ ∈ A) (U₂ : SpatialConfig S) (h₂ : U₂ ∈ A) :
      edgeChordSum U₁ U₂ ≤ κ / β := by
    have hs := edgeChordSum_le_via U₁ U₂ W
    change edgeChordSum U₁ W < r at h₁
    change edgeChordSum U₂ W < r at h₂
    have hr : r + r = κ / β := by
      dsimp [r]
      field_simp
      norm_num
    linarith
  have hCompare := transverseBand_local_variance_compare hβ E n α δ hA.measurableSet
    hRefReal hWilsonReal hDiam
  exact ⟨δ, hδ, lt_of_lt_of_le (mul_pos (Real.exp_pos _) hVarRef) hCompare.1, hCompare⟩

#print axioms doobToSpatialGibbsDensity_le_of_chord
#print axioms local_joint_reference_variance_compare
#print axioms toronCap_transverseBand_positive_variance_compare

end
end MathIR.YM.SU2JointRefLocalVariance
