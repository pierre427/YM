import MathIR.YM.SU2WilsonEarlierThermalContrast
import MathIR.YM.SU2PeriodicPartitionPurityBridge

/-!
# The earlier Wilson excess from its coincident squared tail and purity

The exact excited endpoint rows can be truncated in squared mark amplitude.
A bare thermal purity measurement controls the capped rows, while the
uncapped part keeps the original marked cylinder normalization.
-/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2WilsonThermalTailPurity

open MeasureTheory
open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2LowIncomingPlaquetteRows
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PeriodicBarePlaquetteTransition
open MathIR.YM.SU2PeriodicCylinderClusterLift
open MathIR.YM.SU2PeriodicGlueballCanonicalMoments
open MathIR.YM.SU2PeriodicGlueballVacuumWindow
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.SU2PeriodicPartitionPurity
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2WilsonEarlierThermalContrast
open MathIR.YM.SU2WilsonPhysicalBandExclusion
open MathIR.YM.SU2WilsonRelativeVarianceThermal
open MathIR.YM.SU2WilsonStationaryCylinderVariance
open MathIR.YM.ThermalPartitionPurity
open MathIR.YM.WilsonTimeMomentCertificate (centeredBarePlaquetteDefect)

variable {S : SpatialSlice} {β : ℝ}

/-- A coincident insertion of this mark measures the excess of the
original squared amplitude above the cap. -/
def squaredTailMark (f : BoundedMeasurableObs (SpatialConfig S)) (K : ℝ) :
    BoundedMeasurableObs (SpatialConfig S) where
  toFun U := Real.sqrt (max 0 (f U ^ 2 - K ^ 2))
  measurable' := Real.continuous_sqrt.measurable.comp
    (measurable_const.max ((f.measurable'.pow_const 2).sub measurable_const))
  bounded' := by
    obtain ⟨B, hB⟩ := f.bounded'
    refine ⟨B, fun U => ?_⟩
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (Real.sqrt_le_sqrt (max_le (sq_nonneg _) (sub_le_self _ (sq_nonneg K)))).trans ?_
    rw [Real.sqrt_sq_eq_abs]
    exact hB U

theorem squaredTailMark_gauge (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) (K : ℝ) : IsGaugeInvariantObs S (squaredTailMark f K) := by
  intro g U
  change Real.sqrt (max 0 (f (gaugeAct S g U) ^ 2 - K ^ 2)) =
    Real.sqrt (max 0 (f U ^ 2 - K ^ 2))
  rw [hf g U]

private theorem row_normSq_le_cap_add_tail (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    (K : ℝ) (i : physPosIdx S hβ) :
    ‖sliceMulPhysOp S f hf (physEigenvec S hβ i.1)‖ ^ 2 ≤ K^2 +
      ‖sliceMulPhysOp S (squaredTailMark f K) (squaredTailMark_gauge f hf K)
        (physEigenvec S hβ i.1)‖ ^ 2 := by
  obtain ⟨b, hb, _, hunit, _⟩ := physEigenvec_exists_doobEigenObs hβ E i.1 i.2
  let μ := groundStateMeasure E
  let t := squaredTailMark f K
  have hp (U : SpatialConfig S) : ((f*b) U)^2 ≤ K^2 * (b U)^2 + ((t*b) U)^2 := by
    change (f U * b U)^2 ≤ K^2 * (b U)^2 + (t U * b U)^2
    rw [mul_pow, mul_pow, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    change (f U)^2 ≤ K^2 + (Real.sqrt (max 0 (f U ^ 2 - K ^ 2)))^2
    rw [Real.sq_sqrt (le_max_left _ _)]
    linarith only [le_max_right (0 : ℝ) (f U ^ 2 - K ^ 2)]
  have hb₂ : Integrable (fun U => (b U)^2) μ := (b.pow 2).integrable μ
  have ht₂ : Integrable (fun U => ((t*b) U)^2) μ := ((t*b).pow 2).integrable μ
  have hh := integral_mono (((f*b).pow 2).integrable μ) ((hb₂.const_mul (K^2)).add ht₂) hp
  change (∫ U, ((f*b) U)^2 ∂μ) ≤ ∫ U, K^2 * (b U)^2 + ((t*b) U)^2 ∂μ at hh
  rw [integral_add (hb₂.const_mul (K^2)) ht₂, integral_const_mul] at hh
  change l2NormSq μ (f*b) ≤ K^2 * l2NormSq μ b + l2NormSq μ (t*b) at hh
  rw [hunit, mul_one] at hh
  rw [sliceMulPhysOp_normSq_eq_doob E _ f b hf hb,
    sliceMulPhysOp_normSq_eq_doob E _ (squaredTailMark f K) b (squaredTailMark_gauge f hf K) hb]
  exact hh

private theorem excitedRows_summable (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (g : BoundedMeasurableObs (SpatialConfig S)) (hg : IsGaugeInvariantObs S g)
    {R : ℕ} [NeZero R] (hR : 2 ≤ R) :
    Summable (fun i : physPosIdx S hβ => if i = physZeroIdx S hβ E then 0 else
      Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E i)) *
        ‖sliceMulPhysOp S g hg (physEigenvec S hβ i.1)‖^2) := by
  classical
  obtain ⟨B, hB⟩ := g.bounded'
  have hB0 := (abs_nonneg (g (fun _ => 1))).trans (hB _)
  have hN (i : physPosIdx S hβ) :
      ‖sliceMulPhysOp S g hg (physEigenvec S hβ i.1)‖^2 ≤ B^2 := by
    have h := sliceMulPhysOp_norm_le S g hg hB0 hB (physEigenvec S hβ i.1)
    rw [(physTransferOpL2_spectral S hβ).2.2.2.2.1.1 i, mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  refine ((physZth_eq_normalized_seamGauge S hβ E R hR).1.mul_right (B^2)).of_nonneg_of_le
    (fun i => by split <;> positivity) (fun i => ?_)
  split
  · positivity
  · exact mul_le_mul_of_nonneg_left (hN i) (Real.exp_pos _).le

/-- The coincident excess above the stationary second moment retains the
same subtraction for the tail. The capped piece costs only excited trace. -/
theorem endpointExcess_le_cap_add_tail_excess (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f) (K : ℝ)
    {R : ℕ} [NeZero R] (hR : 2 ≤ R) :
    let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
    let t := squaredTailMark f K
    Z * periodicObservation S β f R 0 - ∫ U, (f U)^2 ∂groundStateMeasure E ≤
      K^2 * excZ (physExcitationEnergy S hβ E) (R : ℝ) (physZeroIdx S hβ E) +
        (Z * periodicObservation S β t R 0 - ∫ U, (t U)^2 ∂groundStateMeasure E) := by
  classical
  intro Z t
  let I := physPosIdx S hβ
  let i₀ := physZeroIdx S hβ E
  let π (i : I) := Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E i))
  let a (i : I) := if i = i₀ then 0 else π i
  let ht := squaredTailMark_gauge f hf K
  let w (i : I) := if i = i₀ then 0 else π i * ‖sliceMulPhysOp S f hf (physEigenvec S hβ i.1)‖^2
  let z (i : I) := if i = i₀ then 0 else π i * ‖sliceMulPhysOp S t ht (physEigenvec S hβ i.1)‖^2
  have ha : Summable a := (physZth_eq_normalized_seamGauge S hβ E R hR).1.of_nonneg_of_le
    (fun i => by dsimp only [a, π]; split <;> positivity)
    (fun i => by dsimp only [a, π]; split <;> [positivity; exact le_rfl])
  have hw : Summable w := excitedRows_summable hβ E f hf hR
  have hz : Summable z := excitedRows_summable hβ E t ht hR
  have hpoint (i : I) : w i ≤ K^2 * a i + z i := by
    by_cases hi : i = i₀
    · simp [w, z, a, hi]
    · simp only [w, z, a, hi, if_false]
      exact (mul_le_mul_of_nonneg_left (row_normSq_le_cap_add_tail hβ E f hf K i)
        (Real.exp_pos _).le).trans_eq (by ring)
  have hh := hw.tsum_le_tsum hpoint ((ha.mul_left (K^2)).add hz)
  rw [(ha.mul_left (K^2)).tsum_add hz, tsum_mul_left] at hh
  obtain ⟨B, hB⟩ := f.bounded'
  obtain ⟨D, hD⟩ := t.bounded'
  have hF := periodicEndpoint_eq_stationaryMoment_add_excitedRows hβ E f hf
    ((abs_nonneg (f (fun _ => 1))).trans (hB _)) hB R hR
  have hT := periodicEndpoint_eq_stationaryMoment_add_excitedRows hβ E t ht
    ((abs_nonneg (t (fun _ => 1))).trans (hD _)) hD R hR
  change Z * periodicObservation S β f R 0 = _ + ∑' i, w i at hF
  change Z * periodicObservation S β t R 0 = _ + ∑' i, z i at hT
  rw [hF, hT, add_sub_cancel_left, add_sub_cancel_left]
  exact hh

/-- Across two periods the capped insertion costs only the decrease in
bare trace. The tail is measured at both periods in transfer units, and
both stationary contributions cancel exactly. -/
theorem endpointDecrement_le_cap_add_tail_decrement
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    (K : ℝ) {Q R : ℕ} [NeZero Q] [NeZero R] (hQ : 2 ≤ Q) (hQR : Q ≤ R) :
    let Z (P : ℕ) := Zth (physExcitationEnergy S hβ E) (P : ℝ)
    let t := squaredTailMark f K
    Z Q * periodicObservation S β f Q 0 - Z R * periodicObservation S β f R 0 ≤
      K^2 * (Z Q - Z R) +
        (Z Q * periodicObservation S β t Q 0 - Z R * periodicObservation S β t R 0) := by
  classical
  intro Z t
  have hR := hQ.trans hQR
  let I := physPosIdx S hβ
  let i₀ := physZeroIdx S hβ E
  let e := physExcitationEnergy S hβ E
  let π (P : ℕ) (i : I) := Real.exp (-((P : ℝ) * e i))
  let Δ (i : I) := π Q i - π R i
  let N (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f) (i : I) :=
    ‖sliceMulPhysOp S f hf (physEigenvec S hβ i.1)‖ ^ 2
  let ht := squaredTailMark_gauge f hf K
  have hπ (P : ℕ) [NeZero P] (hP : 2 ≤ P) : Summable (π P) :=
    (physZth_eq_normalized_seamGauge S hβ E P hP).1
  have hΔ : Summable Δ := (hπ Q hQ).sub (hπ R hR)
  have hΔ₀ (i : I) : 0 ≤ Δ i := sub_nonneg.mpr
    (exp_le_exp_of_le (physExcitationEnergy_nonneg S hβ E) (Nat.cast_le.mpr hQR) i)
  have hΔvac : Δ i₀ = 0 := by
    have he : e i₀ = 0 := physExcitationEnergy_zero S hβ E
    dsimp only [Δ, π]
    simp only [he, mul_zero, neg_zero, Real.exp_zero, sub_self]
  have hZ : Z Q - Z R = ∑' i, Δ i :=
    ((hπ Q hQ).tsum_sub (hπ R hR)).symm
  have hrows (g : BoundedMeasurableObs (SpatialConfig S)) (hg : IsGaugeInvariantObs S g) :
      let w (P : ℕ) (i : I) := if i = i₀ then 0 else π P i * N g hg i
      (Summable fun i => Δ i * N g hg i) ∧
        Z Q * periodicObservation S β g Q 0 - Z R * periodicObservation S β g R 0 =
          ∑' i, Δ i * N g hg i := by
    intro w
    have hsumQ : Summable (w Q) := excitedRows_summable hβ E g hg hQ
    have hsumR : Summable (w R) := excitedRows_summable hβ E g hg hR
    have hd (i : I) : w Q i - w R i = Δ i * N g hg i := by
      by_cases hi : i = i₀
      · simp [w, hi, hΔvac]
      · simp only [w, Δ, hi, if_false, sub_mul]
    refine ⟨(hsumQ.sub hsumR).congr hd, ?_⟩
    obtain ⟨B, hB⟩ := g.bounded'
    have hB₀ := (abs_nonneg (g (fun _ => 1))).trans (hB _)
    have hend (P : ℕ) [NeZero P] (hP : 2 ≤ P) :
        Z P * periodicObservation S β g P 0 =
          (∫ U, (g U)^2 ∂groundStateMeasure E) + ∑' i, w P i :=
      periodicEndpoint_eq_stationaryMoment_add_excitedRows hβ E g hg hB₀ hB P hP
    rw [hend Q hQ, hend R hR, add_sub_add_left_eq_sub, ← hsumQ.tsum_sub hsumR]
    exact tsum_congr hd
  obtain ⟨hsf, hF⟩ := hrows f hf
  obtain ⟨hst, hT⟩ := hrows t ht
  rw [hF, hT, hZ, ← tsum_mul_left, ← (hΔ.mul_left (K^2)).tsum_add hst]
  refine hsf.tsum_le_tsum (fun i => ?_) ((hΔ.mul_left (K^2)).add hst)
  exact (mul_le_mul_of_nonneg_left (row_normSq_le_cap_add_tail hβ E f hf K i)
    (hΔ₀ i)).trans_eq (by simp only [N, t, mul_add, mul_comm (Δ i) (K^2)])

/-- A signed Wilson thermal contrast is controlled by excited trace and
an actual coincident squared-tail insertion at its original period. -/
theorem excitedPairContrast_le_cap_add_tail (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f) (K : ℝ)
    {R u v : ℕ} [NeZero R] (hR : 2 ≤ R) (hmid : 2 * u + v ≤ R) :
    let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
    excitedPairContrast S hβ E f hf R u v ≤
      ((v : ℝ) / ((u : ℝ) + 1)) *
        (K^2 * excZ (physExcitationEnergy S hβ E) (R : ℝ) (physZeroIdx S hβ E) +
          Z * periodicObservation S β (squaredTailMark f K) R 0) := by
  intro Z
  have ha : 0 ≤ (v : ℝ) / ((u : ℝ) + 1) := by positivity
  have h := excitedPairContrast_le_endpoint_sub_stationaryMoment hβ E f hf hR hmid
  have htail := endpointExcess_le_cap_add_tail_excess hβ E f hf K hR
  dsimp only at h htail
  exact h.trans (mul_le_mul_of_nonneg_left
    (htail.trans (add_le_add_right (sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)) _)) ha)

/-- The rescaled mark used in the previous native signed excess, with a
coincident measurement of its squared tail on the same original cylinder. -/
def nativePlaquetteSquaredTailObservation {L R : ℕ} [NeZero L] [NeZero R]
    (E : PrincipalEigenpair (spatialTorus3D L) β) (q : (spatialTorus3D L).Plaq)
    (K : ℝ) : ℝ :=
  periodicObservation (spatialTorus3D L) β
    (squaredTailMark (β • centeredBarePlaquetteDefect E q) K) R 0

/-- Budget for the decrease of the centered, rescaled marked endpoint.
The two squared-tail observations use the same stationary center and cap. -/
def nativePlaquetteEndpointDecrementBudget {L Q R : ℕ} [NeZero L] [NeZero Q] [NeZero R]
    (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (q : (spatialTorus3D L).Plaq) (K : ℝ) : ℝ :=
  let Z (P : ℕ) := Zth (physExcitationEnergy (spatialTorus3D L) hβ E) (P : ℝ)
  K^2 * (Z Q - Z R) +
    (Z Q * nativePlaquetteSquaredTailObservation (R := Q) E q K -
      Z R * nativePlaquetteSquaredTailObservation (R := R) E q K)

/-- Bare all-links purity at periods R and 2R bounds the capped part of
the native excess. Its squared tail is measured at period R. -/
theorem nativePlaquetteThermalExcess_le_purity_add_tail
    {L R u v : ℕ} [NeZero L] [NeZero R] [NeZero (2 * R)]
    (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (p : (spatialTorus3D L).Plaq) (K : ℝ)
    (hu : 1 ≤ u) (hmid : 2 * u + v ≤ R) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hpur : twoLevelPurity q ≤
      allLinksZ (spatialTorus3D L) β (2 * R) / (allLinksZ (spatialTorus3D L) β R)^2) :
    nativePlaquetteThermalExcess hβ E p hu hmid ≤ ((v : ℝ) / ((u : ℝ) + 1)) *
      (K^2 * q + (1+q) * nativePlaquetteSquaredTailObservation (R := R) E p K) := by
  let S := spatialTorus3D L
  let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
  let f := β • centeredBarePlaquetteDefect E p
  let hf := centeredBarePlaquetteDefect_gaugeInvariant E p β
  let t := squaredTailMark f K
  let ht := squaredTailMark_gauge f hf K
  have hR : 2 ≤ R := by omega
  have htrace := physZth_eq_normalized_seamGauge S hβ E R hR
  have hexc := (allLinksZ_purity_controls_excitation S (spatialTorus3D_p0_injective L) hβ E
    R hR hq hq₁ hpur).1
  have hzEq := Zth_eq_one_add_exc (physZeroIdx S hβ E) (physExcitationEnergy_zero S hβ E) htrace.1
  have hz : Z ≤ 1+q := hzEq.trans_le (add_le_add_right hexc 1)
  obtain ⟨B, hB⟩ := t.bounded'
  have hstat := (periodicEndpoint_sub_stationaryMoment_bounds hβ E t ht
    ((abs_nonneg (t (fun _ => 1))).trans (hB _)) hB R hR).1
  have ht0 : 0 ≤ periodicObservation S β t R 0 :=
    nonneg_of_mul_nonneg_right ((integral_nonneg fun _ => sq_nonneg _).trans hstat)
      (zero_lt_one.trans_le htrace.2.2)
  rw [nativePlaquetteThermalExcess_eq_excitedPairContrast]
  exact (excitedPairContrast_le_cap_add_tail hβ E f hf K hR hmid).trans
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hexc (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hz ht0)) (by positivity))

/-- The original unit-variance plaquette thermal term consumes the
purity and squared-tail measurements at the earlier reference lags. -/
theorem cylinderNormalizedPlaquette_thermal_le_purity_add_tail
    {L R t s u v : ℕ} [NeZero L] [NeZero R] [NeZero (2 * R)]
    (hL : 2 ≤ L) (hβ : 1 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (p : (spatialTorus3D L).Plaq) (K : ℝ)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (ht : u + v - 1 ≤ t)
    (hmid : 2 * t + s ≤ R) (hlegs : 2 * u + v ≤ 2 * t + s)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hpur : twoLevelPurity q ≤
      allLinksZ (spatialTorus3D L) β (2 * R) / (allLinksZ (spatialTorus3D L) β R)^2) :
    let S := spatialTorus3D L
    let hβ₀ : 0 ≤ β := zero_le_one.trans hβ
    let f := cylinderVarianceNormalizedPlaquette S β R p
    let hf := cylinderVarianceNormalizedPlaquette_gauge (β := β) R p
    let Z := Zth (physExcitationEnergy S hβ₀ E) (R : ℝ)
    excitedPairContrast S hβ₀ E f hf R t s / Z ≤
      (256 * (s : ℝ) / ((u : ℝ) + 1)) *
        (K^2*q + (1+q) * nativePlaquetteSquaredTailObservation (R := R) E p K) := by
  dsimp only
  have hcap := nativePlaquetteThermalExcess_le_purity_add_tail (zero_le_one.trans hβ) E p K hu
    (hlegs.trans hmid) hq hq₁ hpur
  have hcomp := cylinderNormalizedPlaquette_thermal_le_earlier_native_excess hL hβ E p
    hu hv ht hmid hlegs
  have hv' : (v : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < v)).ne'
  refine hcomp.trans ((mul_le_mul_of_nonneg_left hcap (by positivity)).trans_eq ?_)
  rw [← mul_assoc]
  congr 1
  field_simp

/-- A mesh-independent tolerance test. At fixed physical lag and bounded
physical stride one may take B to bound the ratio of their durations.
The cap is fixed before asking for the corresponding purity threshold. -/
theorem nativePlaquetteThermalExcess_lt_of_purity_tail_certificate
    {L R u v : ℕ} [NeZero L] [NeZero R] [NeZero (2 * R)]
    (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (p : (spatialTorus3D L).Plaq) (K : ℝ)
    (hu : 1 ≤ u) (hmid : 2 * u + v ≤ R)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) (hstride : (v : ℝ) / ((u : ℝ) + 1) ≤ B)
    (htail : nativePlaquetteSquaredTailObservation (R := R) E p K ≤ ε / (4*B))
    (hpur : twoLevelPurity (min (1/2) ((ε / (4*B)) / (1 + K^2))) ≤
      allLinksZ (spatialTorus3D L) β (2 * R) / (allLinksZ (spatialTorus3D L) β R)^2) :
    nativePlaquetteThermalExcess hβ E p hu hmid < ε := by
  let d := ε / (4*B)
  let q := min (1/2 : ℝ) (d / (1 + K^2))
  have hd : 0 < d := by dsimp only [d]; positivity
  have hk : 0 < 1 + K^2 := by positivity
  have hq : 0 ≤ q := le_min (by norm_num) (div_nonneg hd.le hk.le)
  have hq₂ : q ≤ 1/2 := min_le_left _ _
  have hq₁ : q < 1 := hq₂.trans_lt (by norm_num)
  have hbase := nativePlaquetteThermalExcess_le_purity_add_tail hβ E p K hu hmid hq hq₁ hpur
  have hcut : K^2*q ≤ d := by
    have hlarge : (1 + K^2)*q ≤ d := by
      rw [mul_comm]
      exact (le_div_iff₀ hk).mp (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hq).trans hlarge
  have hsmall : (1+q) * nativePlaquetteSquaredTailObservation (R := R) E p K ≤ 2*d := by
    have h := mul_le_mul_of_nonneg_left htail (add_nonneg zero_le_one hq)
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hq₂]) hd.le)
  have hcoef : 0 ≤ (v : ℝ) / ((u : ℝ) + 1) := by positivity
  calc
    _ ≤ ((v : ℝ) / ((u : ℝ) + 1)) * (d + 2*d) :=
      hbase.trans (mul_le_mul_of_nonneg_left (add_le_add hcut hsmall) hcoef)
    _ ≤ B * (d + 2*d) := mul_le_mul_of_nonneg_right hstride (by positivity)
    _ = 3*ε/4 := by
      dsimp only [d]
      field_simp [hB.ne']
      ring
    _ < ε := by linarith only [hε]

#print axioms endpointDecrement_le_cap_add_tail_decrement
#print axioms endpointExcess_le_cap_add_tail_excess
#print axioms excitedPairContrast_le_cap_add_tail
#print axioms nativePlaquetteThermalExcess_le_purity_add_tail
#print axioms nativePlaquetteThermalExcess_lt_of_purity_tail_certificate
#print axioms cylinderNormalizedPlaquette_thermal_le_purity_add_tail

end MathIR.YM.SU2WilsonThermalTailPurity
