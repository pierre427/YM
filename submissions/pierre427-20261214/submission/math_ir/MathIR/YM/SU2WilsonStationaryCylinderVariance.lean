import MathIR.YM.SU2WilsonRelativeVarianceThermal

/-!
# Stationary and original-cylinder Wilson plaquette variance

The coincident cylinder trace is a positive mixture of the exact stationary
slice contribution and excited incoming rows. Centering in either ensemble
can be compared through the minimizing property of its own mean.
-/

set_option autoImplicit false

open MeasureTheory
open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2FixedSlicePressureAndExcitedTrace
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PeriodicBarePlaquetteTransition
open MathIR.YM.SU2PeriodicGlueballCanonicalMoments
open MathIR.YM.SU2PeriodicGlueballVacuumWindow
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace (seamGaugeProjectedCyclicKernelIntegral)
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2WilsonRelativeVarianceThermal
open MathIR.YM.WilsonTimeMomentCertificate
open MathIR.YM.WilsonDiscreteThermalSusceptibility (pairCorr)

namespace MathIR.YM.SU2WilsonStationaryCylinderVariance

noncomputable section

variable {S : SpatialSlice} {β : ℝ}

/-- Exact row split of the coincident Wilson observation, including its
transfer-kernel components. -/
theorem periodicEndpoint_eq_stationaryMoment_add_excitedRows (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
    let m := ∫ U, (f U)^2 ∂groundStateMeasure E
    Z * periodicObservation S β f R 0 = m + ∑' i : physPosIdx S hβ,
      if i = physZeroIdx S hβ E then 0 else
        Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E i)) *
          ‖sliceMulPhysOp S f hf (physEigenvec S hβ i.1)‖ ^ 2 := by
  classical
  intro Z m
  let I := physPosIdx S hβ
  let i₀ := physZeroIdx S hβ E
  let e := physExcitationEnergy S hβ E
  let π (i : I) := Real.exp (-((R : ℝ) * e i))
  let N (i : I) := ‖sliceMulPhysOp S f hf (physEigenvec S hβ i.1)‖ ^ 2
  have hZ := physZth_eq_normalized_seamGauge S hβ E R hR
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ.2.2
  have hnorm : markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R =
      Z * periodicObservation S β f R 0 := by
    unfold periodicObservation
    rw [full4DMarkedPeriodicWilsonIntegral_zero_eq_endpoint S β f hf R hR,
      full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral]
    dsimp only [Z]
    rw [hZ.2.1]
    have hden : 0 < seamGaugeProjectedCyclicKernelIntegral S β R := by
      have h := hZpos
      dsimp only [Z] at h
      rw [hZ.2.1] at h
      exact (div_pos_iff_of_pos_right (pow_pos E.r0_pos R)).mp h
    field_simp [E.r0_pos.ne', hden.ne']
  have htrace : Z * periodicObservation S β f R 0 = ∑' i, π i * N i := by
    rw [← hnorm]
    exact (markedSeamEndpointKernelIntegral_div_r0_eq_perNum_add_ker S hβ E f hf hB0 hB R hR).1
  have hNbound (i : I) : N i ≤ B^2 := by
    have h := sliceMulPhysOp_norm_le S f hf hB0 hB (physEigenvec S hβ i.1)
    rw [(physTransferOpL2_spectral S hβ).2.2.2.2.1.1 i, mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hsumπ : Summable π := hZ.1
  have hsum : Summable (fun i => π i * N i) :=
    (hsumπ.mul_right (B^2)).of_nonneg_of_le (fun i => by dsimp [π, N]; positivity)
      (fun i => mul_le_mul_of_nonneg_left (hNbound i) (Real.exp_pos _).le)
  have hπ0 : π i₀ = 1 := by
    have he : e i₀ = 0 := physExcitationEnergy_zero S hβ E
    dsimp only [π]
    rw [he, mul_zero, neg_zero, Real.exp_zero]
  have hN0 : N i₀ = m := by
    change ‖sliceMulPhysOp S f hf (physEigenvec S hβ 0)‖ ^ 2 = m
    rw [← canonical_moment_zero_eq_vacuum_norm S hβ E f hf,
      canonCorr_groundState_eq_doob, Function.iterate_zero_apply, l2Inner_self_eq_l2NormSq]
    rfl
  rw [htrace, hsum.tsum_eq_add_tsum_ite i₀, hπ0, hN0, one_mul]

/-- The exact coincident Wilson observation, multiplied by the partition
in transfer units, exceeds the stationary second moment by at most the
excited partition times the square of a uniform mark bound. -/
theorem periodicEndpoint_sub_stationaryMoment_bounds (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
    let m := ∫ U, (f U)^2 ∂groundStateMeasure E
    m ≤ Z * periodicObservation S β f R 0 ∧
      Z * periodicObservation S β f R 0 ≤ m + B^2 * (Z - 1) := by
  classical
  intro Z m
  let I := physPosIdx S hβ
  let i₀ := physZeroIdx S hβ E
  let e := physExcitationEnergy S hβ E
  let π (i : I) := Real.exp (-((R : ℝ) * e i))
  let N (i : I) := ‖sliceMulPhysOp S f hf (physEigenvec S hβ i.1)‖ ^ 2
  have hZ := physZth_eq_normalized_seamGauge S hβ E R hR
  have hsumπ : Summable π := hZ.1
  have hNbound (i : I) : N i ≤ B^2 := by
    have h := sliceMulPhysOp_norm_le S f hf hB0 hB (physEigenvec S hβ i.1)
    rw [(physTransferOpL2_spectral S hβ).2.2.2.2.1.1 i, mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hsum : Summable (fun i => π i * N i) :=
    (hsumπ.mul_right (B^2)).of_nonneg_of_le (fun i => by dsimp [π, N]; positivity)
      (fun i => mul_le_mul_of_nonneg_left (hNbound i) (Real.exp_pos _).le)
  have htrace := periodicEndpoint_eq_stationaryMoment_add_excitedRows hβ E f hf hB0 hB R hR
  change Z * periodicObservation S β f R 0 =
    m + ∑' i : I, if i = i₀ then 0 else π i * N i at htrace
  rw [htrace]
  constructor
  · apply le_add_of_nonneg_right
    apply tsum_nonneg
    intro i
    split
    · exact le_rfl
    · dsimp [π, N]
      positivity
  · apply add_le_add_right
    have hx := Zth_eq_one_add_exc i₀ (physExcitationEnergy_zero S hβ E) hsumπ
    have hx' : Z - 1 = ∑' i, if i = i₀ then 0 else π i := by
      change Z = 1 + (∑' i, if i = i₀ then 0 else π i) at hx
      linarith only [hx]
    rw [hx', ← tsum_mul_left]
    have hπcut : Summable (fun i => if i = i₀ then 0 else π i) :=
      hsumπ.of_nonneg_of_le
        (fun i => by split <;> [exact le_rfl; exact (Real.exp_pos _).le])
        (fun i => by split <;> [exact (Real.exp_pos _).le; exact le_rfl])
    apply Summable.tsum_le_tsum _ _ (hπcut.mul_left (B^2))
    · intro i
      split_ifs with hi
      · simp
      · rw [mul_comm (B^2)]
        exact mul_le_mul_of_nonneg_left (hNbound i) (Real.exp_pos _).le
    · apply hsum.of_nonneg_of_le
      · intro i
        split
        · exact le_rfl
        · dsimp [π, N]
          positivity
      · intro i
        split
        · dsimp [π, N]
          positivity
        · exact le_rfl

/-- Excited-to-excited interference costs only the excited incoming part of
the coincident trace. The entire stationary second moment is removed from
the endpoint used in the bound. -/
theorem excitedPairContrast_le_endpoint_sub_stationaryMoment (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {R t s : ℕ} [NeZero R] (hR : 2 ≤ R)
    (hmid : 2 * t + s ≤ R) :
    let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
    let m := ∫ U, (f U)^2 ∂groundStateMeasure E
    excitedPairContrast S hβ E f hf R t s ≤
      ((s : ℝ) / ((t : ℝ) + 1)) * (Z * periodicObservation S β f R 0 - m) := by
  classical
  intro Z m
  let I := physPosIdx S hβ
  let ρ := transferValue S hβ E
  let W := sliceMulWeights S hβ f hf
  let i₀ := physZeroIdx S hβ E
  let A := (s : ℝ) / ((t : ℝ) + 1)
  let b (p : I × I) := if p.1 = i₀ then 0 else ρ p.1 ^ R * W p.2 p.1
  let D (p : I × I) := if p.1 = i₀ ∨ p.2 = i₀ then 0 else
    W p.2 p.1 * (pairCorr R t (ρ p.1) (ρ p.2) - pairCorr R (t+s) (ρ p.1) (ρ p.2))
  have hρ (i : I) : 0 < ρ i := Real.exp_pos _
  have hW (i j : I) : 0 ≤ W j i := sliceMulWeights_nonneg S hβ f hf _ _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hb0 (p : I × I) : 0 ≤ b p := by
    dsimp only [b]
    split
    · exact le_rfl
    · exact mul_nonneg (pow_nonneg (hρ _).le _) (hW _ _)
  have hbase : Summable (fun p : I × I => ρ p.1 ^ R * W p.2 p.1) := by
    refine (sliceMul_df_summable_h0 S hβ E f hf hR).congr fun p => ?_
    unfold MathIR.YM.BridgeTwoPeriodicFirstDifference.coef
    rw [show ρ p.1 ^ R = _ from transferValue_pow S hβ E p.1 R]
  have hb : Summable b := hbase.of_nonneg_of_le hb0 fun p => by
    dsimp only [b]
    split
    · exact mul_nonneg (pow_nonneg (hρ _).le _) (hW _ _)
    · exact le_rfl
  have hbs : Summable (fun p : I × I => b p.swap) := hb.comp_injective Prod.swap_injective
  have hbudget := ((hb.add hbs).div_const 2).mul_left A
  have hd (p : I × I) : 0 ≤ D p ∧ D p ≤ A * ((b p + b p.swap) / 2) := by
    by_cases hz : p.1 = i₀ ∨ p.2 = i₀
    · dsimp only [D]
      rw [if_pos hz]
      exact ⟨le_rfl, mul_nonneg hA (div_nonneg (add_nonneg (hb0 _) (hb0 _)) (by norm_num))⟩
    · have hi : p.1 ≠ i₀ := fun h => hz (Or.inl h)
      have hj : p.2 ≠ i₀ := fun h => hz (Or.inr h)
      refine ⟨?_, ?_⟩
      · dsimp only [D]
        rw [if_neg hz]
        exact mul_nonneg (hW _ _) (pairCorr_sub_nonneg hmid (hρ _).le (hρ _).le)
      · dsimp only [D, b, Prod.fst_swap, Prod.snd_swap]
        rw [if_neg hz, if_neg hi, if_neg hj,
          show W p.1 p.2 = W p.2 p.1 from sliceMulWeights_symm S hβ f hf p.1 p.2]
        have hi' := mul_le_mul_of_nonneg_left (pairCorr_sub_le_endpoint hmid (hρ p.1) (hρ p.2)) (hW p.1 p.2)
        exact hi'.trans_eq (by simp only [pairCorr, A, Nat.sub_zero, pow_zero, mul_one]; ring)
  have hsum := (hbudget.of_nonneg_of_le (fun p => (hd p).1) (fun p => (hd p).2)).tsum_le_tsum
    (fun p => (hd p).2) hbudget
  have hswap : (∑' p : I × I, b p.swap) = ∑' p : I × I, b p :=
    (Equiv.prodComm I I).tsum_eq b
  rw [tsum_mul_left, tsum_div_const, hb.tsum_add hbs, hswap] at hsum
  have hsum' : excitedPairContrast S hβ E f hf R t s ≤ A * ∑' p, b p := by
    change (∑' p, D p) ≤ _
    have havg : ((∑' p, b p) + (∑' p, b p)) / 2 = ∑' p, b p := by ring
    rwa [havg] at hsum
  obtain ⟨C, hC⟩ := f.bounded'
  have hC0 := (abs_nonneg (f (fun _ => 1))).trans (hC _)
  let N (i : I) := ‖sliceMulPhysOp S f hf (physEigenvec S hβ i.1)‖ ^ 2
  let bc (i : I) := if i = i₀ then 0 else ρ i ^ R * N i
  have hN (i : I) : N i ≤ C^2 := by
    have h := sliceMulPhysOp_norm_le S f hf hC0 hC (physEigenvec S hβ i.1)
    rw [(physTransferOpL2_spectral S hβ).2.2.2.2.1.1 i, mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hρsum : Summable (fun i : I => ρ i ^ R) := by
    simpa only [ρ, transferValue_pow] using (physZth_eq_normalized_seamGauge S hβ E R hR).1
  have hbc : Summable bc := (hρsum.mul_right (C^2)).of_nonneg_of_le
    (fun i => by dsimp only [bc]; split <;> [exact le_rfl; exact mul_nonneg (pow_nonneg (hρ _).le _) (sq_nonneg _)])
    (fun i => by
      dsimp only [bc]
      split
      · exact mul_nonneg (pow_nonneg (hρ _).le _) (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_left (hN i) (pow_nonneg (hρ _).le _))
  have hbudget' : (∑' p, b p) ≤ ∑' i, bc i := by
    rw [hb.tsum_prod]
    refine ((summable_prod_of_nonneg hb0).mp hb).2.tsum_le_tsum (fun i => ?_) hbc
    by_cases hi : i = i₀
    · simp [b, bc, hi]
    · simp only [b, bc, hi, if_false, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (sliceMulWeights_col_le S hβ f hf hC0 hC i).1
        (pow_nonneg (hρ _).le _)
  have htrace := periodicEndpoint_eq_stationaryMoment_add_excitedRows hβ E f hf hC0 hC R hR
  change Z * periodicObservation S β f R 0 = m + (∑' i : I, if i = i₀ then 0 else
    Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E i)) * N i) at htrace
  have hbceq : (∑' i, bc i) = Z * periodicObservation S β f R 0 - m := by
    rw [htrace, add_sub_cancel_left]
    simp only [bc, ρ, transferValue_pow]
  exact hsum'.trans (mul_le_mul_of_nonneg_left (hbudget'.trans_eq hbceq) hA)

/-- Stationary plaquette variance on the same spatial slice and at the same
coupling as the original periodic cylinder. -/
def stationaryPlaquetteVariance (E : PrincipalEigenpair S β) (q : S.Plaq) : ℝ :=
  ∫ U, (centeredBarePlaquetteDefect E q U)^2 ∂groundStateMeasure E

/-- Shifting the mark from the stationary mean to any other scalar adds the
square of the shift in the stationary second moment. -/
private theorem stationaryMoment_at_center (E : PrincipalEigenpair S β) (q : S.Plaq) (c : ℝ) :
    (∫ U, (barePlaquetteDefect q U - c)^2 ∂groundStateMeasure E) =
      stationaryPlaquetteVariance E q + (∫ U, barePlaquetteDefect q U ∂groundStateMeasure E - c)^2 := by
  let d := barePlaquetteDefect q
  let m := ∫ U, d U ∂groundStateMeasure E
  let f := centeredBarePlaquetteDefect E q
  have hf (U : SpatialConfig S) : f U = d U - m := by
    change d U - m * 1 = _
    rw [mul_one]
  have hmean : ∫ U, f U ∂groundStateMeasure E = 0 := by
    simp_rw [hf]
    rw [integral_sub (d.integrable _) (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hp : (fun U => (d U - c)^2) = fun U => (f U)^2 + 2 * (m - c) * f U + (m - c)^2 := by
    funext U
    rw [hf]
    ring
  change (∫ U, (d U - c)^2 ∂groundStateMeasure E) = _ + (m - c)^2
  rw [hp]
  have hsq : Integrable (fun U => (f U)^2) (groundStateMeasure E) := (f.pow 2).integrable _
  have hlin := (f.integrable (groundStateMeasure E)).const_mul (2 * (m - c))
  have h1 := integral_add (hsq.add hlin)
    (integrable_const (μ := groundStateMeasure E) ((m - c)^2))
  have h2 := integral_add hsq hlin
  simp only [Pi.add_apply] at h1 h2
  rw [h1, h2, integral_const_mul, hmean, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  rfl

/-- The exact cylinder mean minimizes the second moment in that cylinder. -/
private theorem cylinderEndpoint_at_stationary_center (E : PrincipalEigenpair S β)
    (R : ℕ) [NeZero R] (q : S.Plaq) :
    periodicObservation S β (cylinderCenteredPlaquette S β R q) R 0 ≤
      periodicObservation S β (centeredBarePlaquetteDefect E q) R 0 := by
  let w := fun p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R =>
    Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2)
  let f := cylinderCenteredPlaquette S β R q
  let d := cylinderPlaquetteMean S β R q - ∫ U, barePlaquetteDefect q U ∂groundStateMeasure E
  let ν := full4DPeriodicHaar S R
  let z := full4DPeriodicWilsonPartition S β R
  have hw : Integrable w ν := by
    have h := (measurePreserving_temporalGaugeMap S R).integrable_comp_of_integrable
      (integrable_exp_seamGaugePeriodicAction S β R)
    simpa only [w, ν, Function.comp_def, temporalGaugeMap,
      full4DPeriodicWilsonAction_eq_seamGaugePeriodicAction] using h
  have hfi (g : BoundedMeasurableObs (SpatialConfig S)) :
      Integrable (fun p => g (p.1 0) * w p) ν := by
    obtain ⟨b, hb⟩ := g.bounded'
    have hfm : Measurable
        (fun p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R => g (p.1 0)) :=
      g.measurable'.comp ((measurable_pi_apply 0).comp measurable_fst)
    refine (hw.const_mul b).mono' (hfm.aestronglyMeasurable.mul hw.aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hb _) (Real.exp_pos _).le
  have hf (U : SpatialConfig S) : centeredBarePlaquetteDefect E q U = f U + d := by
    change barePlaquetteDefect q U - _ * (1 : ℝ) =
      barePlaquetteDefect q U - _ * (1 : ℝ) + d
    dsimp only [d]
    ring
  have hmean : (∫ p, f (p.1 0) * w p ∂ν) = 0 := cylinderCenteredPlaquette_mean_zero R q
  have heq : (∫ p, centeredBarePlaquetteDefect E q (p.1 0) *
      centeredBarePlaquetteDefect E q (p.1 0) * w p ∂ν) =
        (∫ p, f (p.1 0) * f (p.1 0) * w p ∂ν) + d^2 * z := by
    simp_rw [hf]
    have hpoint (p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R) :
        (f (p.1 0) + d) * (f (p.1 0) + d) * w p =
          f (p.1 0) * f (p.1 0) * w p + (2*d) * (f (p.1 0) * w p) + d^2 * w p := by ring
    simp_rw [hpoint]
    have hsq : Integrable (fun p => f (p.1 0) * f (p.1 0) * w p) ν := hfi (f*f)
    have hlin := (hfi f).const_mul (2 * d)
    have h1 := integral_add (hsq.add hlin) (hw.const_mul (d^2))
    have h2 := integral_add hsq hlin
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2, integral_const_mul, hmean, mul_zero, add_zero, integral_const_mul]
    rfl
  unfold periodicObservation full4DMarkedPeriodicWilsonIntegral
  change _ / z ≤ _ / z
  apply div_le_div_of_nonneg_right _ (full4DPeriodicWilsonPartition_pos S β R).le
  rw [heq]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (full4DPeriodicWilsonPartition_pos S β R).le)

private theorem centeredBarePlaquette_abs_le_two (E : PrincipalEigenpair S β) (q : S.Plaq)
    (U : SpatialConfig S) : |centeredBarePlaquetteDefect E q U| ≤ 2 := by
  let d := barePlaquetteDefect q
  let m := ∫ U, d U ∂groundStateMeasure E
  have hr (V : SpatialConfig S) : 0 ≤ d V ∧ d V ≤ 2 := by
    have h := MathIR.YM.SU2HaarWeylPushforward.halfReTr_mem_Icc (plaqHolonomy S V q)
    change 0 ≤ 1 - MathIR.YM.SU2HaarWeylPushforward.halfReTr (plaqHolonomy S V q) ∧
      1 - MathIR.YM.SU2HaarWeylPushforward.halfReTr (plaqHolonomy S V q) ≤ 2
    constructor <;> linarith [h.1, h.2]
  have h0 : 0 ≤ m := integral_nonneg fun V => (hr V).1
  have h2 : m ≤ 2 := by
    have h := integral_mono (d.integrable (groundStateMeasure E)) (integrable_const (2 : ℝ))
      (fun V => (hr V).2)
    simpa using h
  change |d U - m * 1| ≤ 2
  rw [mul_one]
  exact abs_le.mpr ⟨by linarith [(hr U).1], by linarith [(hr U).2]⟩

/-- The original-period variance multiplied by the exact normalized
partition lies between the stationary variance and the stationary variance
plus four times the full-period excited partition. -/
theorem cylinderVariance_mul_partition_bounds (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (q : S.Plaq) (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    let v := stationaryPlaquetteVariance E q
    let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
    let G := periodicObservation S β (cylinderCenteredPlaquette S β R q) R 0
    v ≤ Z * G ∧ Z * G ≤ v + 4 * (Z - 1) := by
  intro v Z G
  let f := cylinderCenteredPlaquette S β R q
  let c := cylinderPlaquetteMean S β R q
  have hf : IsGaugeInvariantObs S f := by
    intro g U
    change barePlaquetteDefect q (gaugeAct S g U) - c * 1 = barePlaquetteDefect q U - c * 1
    rw [barePlaquetteDefect_gaugeInvariant q g U]
  obtain ⟨B, hB⟩ := f.bounded'
  have hB0 := (abs_nonneg (f (fun _ => 1))).trans (hB _)
  have hlo := (periodicEndpoint_sub_stationaryMoment_bounds hβ E f hf hB0 hB R hR).1
  change (∫ U, (f U)^2 ∂groundStateMeasure E) ≤ Z * G at hlo
  have hmin : v ≤ ∫ U, (f U)^2 ∂groundStateMeasure E := by
    change v ≤ ∫ U, (barePlaquetteDefect q U - c * 1)^2 ∂groundStateMeasure E
    simp_rw [mul_one]
    rw [stationaryMoment_at_center E q c]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨hmin.trans hlo, ?_⟩
  have hz : 0 ≤ Z := zero_le_one.trans (physZth_eq_normalized_seamGauge S hβ E R hR).2.2
  have hcenter := mul_le_mul_of_nonneg_left (cylinderEndpoint_at_stationary_center E R q) hz
  have hg : IsGaugeInvariantObs S (centeredBarePlaquetteDefect E q) := by
    simpa using centeredBarePlaquetteDefect_gaugeInvariant E q 1
  have hhi := (periodicEndpoint_sub_stationaryMoment_bounds hβ E _ hg
    (by norm_num : (0 : ℝ) ≤ 2) (centeredBarePlaquette_abs_le_two E q) R hR).2
  exact hcenter.trans (by norm_num [v, Z, stationaryPlaquetteVariance] at hhi ⊢; exact hhi)

/-- The excited-pair error at a fixed physical increment is bounded by the
lag ratio times the excited fraction of the same coincident trace. The
stationary variance is retained in the denominator of the comparison. -/
theorem varianceNormalizedPlaquette_excitedContrast_le_partitionFraction
    {L R t s : ℕ} [NeZero L] [NeZero R] (hL : 2 ≤ L) (hR : 2 ≤ R) (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (q : (spatialTorus3D L).Plaq)
    (hmid : 2 * t + s ≤ R) {a τ δ : ℝ} (ha : 0 < a) (hτ : 0 < τ)
    (hfit : τ ≤ a * ((t : ℝ) + 1)) (hstep : a * (s : ℝ) ≤ δ) :
    let S := spatialTorus3D L
    let f := cylinderVarianceNormalizedPlaquette S β R q
    let v := stationaryPlaquetteVariance E q
    let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
    excitedPairContrast S hβ E f (cylinderVarianceNormalizedPlaquette_gauge (β := β) R q) R t s / Z ≤
      (δ / τ) * (4 * (Z - 1) / (v + 4 * (Z - 1))) := by
  intro S f v Z
  let F := cylinderCenteredPlaquette S β R q
  let G := periodicObservation S β F R 0
  let A := (s : ℝ) / ((t : ℝ) + 1)
  let D := 4 * (Z - 1)
  let c := cylinderPlaquetteMean S β R q
  have hz1 : 1 ≤ Z := (physZth_eq_normalized_seamGauge S hβ E R hR).2.2
  have hz : 0 < Z := zero_lt_one.trans_le hz1
  have hG : 0 < G := cylinderCenteredPlaquette_variance_pos hL hR hβ E q
  have hZG : 0 < Z * G := mul_pos hz hG
  have hD : 0 ≤ D := by dsimp [D]; linarith only [hz1]
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have hvar := cylinderVariance_mul_partition_bounds hβ E q R hR
  change v ≤ Z * G ∧ Z * G ≤ v + D at hvar
  have hden : 0 < v + D := hZG.trans_le hvar.2
  have hF : v ≤ ∫ U, (F U)^2 ∂groundStateMeasure E := by
    change v ≤ ∫ U, (barePlaquetteDefect q U - c * 1)^2 ∂groundStateMeasure E
    simp_rw [mul_one]
    rw [stationaryMoment_at_center E q c]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hscale : (∫ U, (f U)^2 ∂groundStateMeasure E) =
      (∫ U, (F U)^2 ∂groundStateMeasure E) / G := by
    have hp (U : SpatialConfig S) : (f U)^2 = G⁻¹ * (F U)^2 := by
      change ((Real.sqrt G)⁻¹ * F U)^2 = _
      rw [mul_pow, inv_pow, Real.sq_sqrt hG.le]
    simp_rw [hp]
    rw [integral_const_mul, div_eq_inv_mul]
  have hratio : v / (v + D) ≤ (∫ U, (f U)^2 ∂groundStateMeasure E) / Z := by
    rw [hscale, div_div, mul_comm G Z]
    exact (div_le_div_of_nonneg_left hv hZG hvar.2).trans (div_le_div_of_nonneg_right hF hZG.le)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hδ : 0 ≤ δ := (mul_nonneg ha.le (Nat.cast_nonneg _)).trans hstep
  have hcoef : A ≤ δ / τ := by
    dsimp only [A]
    calc
      _ = (a * (s : ℝ)) / (a * ((t : ℝ) + 1)) := by rw [mul_div_mul_left _ _ ha.ne']
      _ ≤ δ / (a * ((t : ℝ) + 1)) := div_le_div_of_nonneg_right hstep (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left hδ hτ hfit
  have hf : IsGaugeInvariantObs S f := cylinderVarianceNormalizedPlaquette_gauge (β := β) R q
  have h := excitedPairContrast_le_endpoint_sub_stationaryMoment hβ E f hf hR hmid
  change _ ≤ A * (Z * periodicObservation S β f R 0 - _) at h
  have hunit : periodicObservation S β f R 0 = 1 :=
    cylinderVarianceNormalizedPlaquette_endpoint hL hR hβ E q
  rw [hunit, mul_one] at h
  calc
    _ ≤ A * (Z - ∫ U, (f U)^2 ∂groundStateMeasure E) / Z :=
      div_le_div_of_nonneg_right h hz.le
    _ = A * (1 - (∫ U, (f U)^2 ∂groundStateMeasure E) / Z) := by
      rw [mul_div_assoc, sub_div, div_self hz.ne']
    _ ≤ A * (1 - v / (v + D)) := mul_le_mul_of_nonneg_left (sub_le_sub_left hratio 1) hA
    _ = A * (D / (v + D)) := by field_simp [hden.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (div_nonneg hD hden.le)

end

end MathIR.YM.SU2WilsonStationaryCylinderVariance

#print axioms MathIR.YM.SU2WilsonStationaryCylinderVariance.periodicEndpoint_eq_stationaryMoment_add_excitedRows
#print axioms MathIR.YM.SU2WilsonStationaryCylinderVariance.periodicEndpoint_sub_stationaryMoment_bounds
#print axioms MathIR.YM.SU2WilsonStationaryCylinderVariance.cylinderVariance_mul_partition_bounds

#print axioms MathIR.YM.SU2WilsonStationaryCylinderVariance.excitedPairContrast_le_endpoint_sub_stationaryMoment

#print axioms MathIR.YM.SU2WilsonStationaryCylinderVariance.varianceNormalizedPlaquette_excitedContrast_le_partitionFraction
