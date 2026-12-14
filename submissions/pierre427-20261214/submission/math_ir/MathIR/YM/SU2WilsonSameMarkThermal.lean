import MathIR.YM.SU2MarkedSliceMulPeriodicTraceBridge
import MathIR.YM.SU2PeriodicGlueballCanonicalMoments
import MathIR.YM.WilsonTimeMomentCertificate
import MathIR.YM.SU2WilsonGoodEndpointLocalization
import MathIR.YM.SU2ElectricFluxSeamBridge
import Mathlib.Tactic.LinearCombination

/-!
# Stationary and periodic pair moments for the same Wilson slice mark
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open MeasureTheory
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2WilsonGoodEndpointLocalization
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.SU2MultiSliceFiberTemporalGain
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.SU2ElectricFluxSeam
open MathIR.YM.SU2PeriodicGlueballCanonicalMoments
open MathIR.YM.WilsonTimeMomentCertificate
open MathIR.YM.CanonicalTwoTimeWindow

namespace MathIR.YM.SU2WilsonSameMarkThermal

noncomputable section

variable (S : SpatialSlice) {β : ℝ}
local notation "Obs" => BoundedMeasurableObs (SpatialConfig S)

/-- The vacuum column of the actual marked-trace weights equals the stationary Doob
two-time autocorrelation of the same mark at every strictly positive lag. -/
theorem vac_sliceMulWeights_eq_doobMoment (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : Obs) (hf : IsGaugeInvariantObs S f)
    {k : ℕ} (hk : 1 ≤ k) :
    vac (physExcitationEnergy S hβ E) (sliceMulWeights S hβ f hf) k (physZeroIdx S hβ E) =
      l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[k] f) := by
  rw [← canonical_moment_eq_physical_vacuum_column S hβ E f hf k hk,
    canonCorr_groundState_eq_doob]

/-- A finite complementary-period excited trace controls the error for the same bounded
gauge-invariant autocorrelation. The two corrections have opposite signs, so their
common upper bound suffices without an extra factor of two. -/
theorem abs_allLinksCorrelation_sub_doobMoment_le (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : Obs) (hf : IsGaugeInvariantObs S f)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    {R k : ℕ} [NeZero R] (hk : 1 ≤ k) (hRk : k + 2 ≤ R) :
    |full4DMarkedPeriodicWilsonIntegral S β f R ⟨k, by omega⟩ /
      full4DPeriodicWilsonPartition S β R -
      l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[k] f)| ≤
      B ^ 2 * excZ (physExcitationEnergy S hβ E) ((R : ℝ) - k) (physZeroIdx S hβ E) /
        Zth (physExcitationEnergy S hβ E) R := by
  let e := physExcitationEnergy S hβ E
  let w := sliceMulWeights S hβ f hf
  let j₀ := physZeroIdx S hβ E
  let t := (R : ℝ) - k
  have hR : 2 ≤ R := by omega
  have htR : t ≤ R := sub_le_self _ (Nat.cast_nonneg k)
  have hcast : t = ((R - k : ℕ) : ℝ) := (Nat.cast_sub (by omega : k ≤ R)).symm
  haveI : NeZero (R - k) := ⟨by omega⟩
  have htZ := (physZth_eq_normalized_seamGauge S hβ E (R-k) (by omega)).1
  have htZ' : Summable fun i => Real.exp (-(t * e i)) := by
    rw [hcast]
    exact htZ
  obtain ⟨hRZ, hRZeq, hRZpos⟩ := physZth_eq_normalized_seamGauge S hβ E R hR
  have hZ0 : 0 < Zth e R := zero_lt_one.trans_le hRZpos
  have he : ∀ i, 0 ≤ e i := physExcitationEnergy_nonneg S hβ E
  have hw : ∀ i j, 0 ≤ w i j := sliceMulWeights_nonneg S hβ f hf
  have hcol (i : physPosIdx S hβ) : col w i ≤ B ^ 2 :=
    (sliceMulWeights_col_le S hβ f hf hB0 hB i).2
  have hsum_col (i : physPosIdx S hβ) : Summable fun j => w j i :=
    (physTransferOpL2_endpoint_parseval_split S hβ
      (sliceMulPhysOp S f hf (physEigenvec S hβ i.1))).1
  have hi (i : physPosIdx S hβ) :
      0 ≤ BridgeTwoMarkedThermalToVacuum.inner e w k i ∧
      BridgeTwoMarkedThermalToVacuum.inner e w k i ≤ B ^ 2 :=
    ⟨inner_nonneg hw _ _, (inner_le_col he hw hsum_col (Nat.cast_nonneg k) i).trans (hcol i)⟩
  have hs : Summable fun i =>
      Real.exp (-(t * e i)) * BridgeTwoMarkedThermalToVacuum.inner e w k i :=
    (htZ'.mul_right (B ^ 2)).of_nonneg_of_le
      (fun i => mul_nonneg (Real.exp_pos _).le (hi i).1)
      (fun i => mul_le_mul_of_nonneg_left (hi i).2 (Real.exp_pos _).le)
  let x := excNum e w R k j₀
  let y := excZ e R j₀ * vac e w k j₀
  let z := B ^ 2 * excZ e t j₀
  have hx0 : 0 ≤ x := excNum_nonneg hw R k j₀
  have hy0 : 0 ≤ y := mul_nonneg (excZ_nonneg R j₀) (hi j₀).1
  have hmask (u : ℝ) (hu : Summable fun i => Real.exp (-(u * e i))) :
      Summable (fun i => if i = j₀ then 0 else Real.exp (-(u * e i))) :=
    hu.of_nonneg_of_le (fun _ => by split <;> positivity) (fun _ => by
      split
      · exact (Real.exp_pos _).le
      · rfl)
  have hx : x ≤ z := by
    change (∑' i, if i = j₀ then 0 else
      Real.exp (-(t * e i)) * BridgeTwoMarkedThermalToVacuum.inner e w k i) ≤ _
    rw [show z = ∑' i, (if i = j₀ then 0 else Real.exp (-(t * e i))) * B ^ 2 from
      by unfold z excZ; rw [mul_comm, tsum_mul_right]]
    have hsum := hs.of_nonneg_of_le (g := fun i => if i = j₀ then 0 else
      Real.exp (-(t * e i)) * BridgeTwoMarkedThermalToVacuum.inner e w k i)
      (fun i => by
        split
        · exact le_rfl
        · exact mul_nonneg (Real.exp_pos _).le (hi i).1)
      (fun i => by
        split
        · exact mul_nonneg (Real.exp_pos _).le (hi i).1
        · exact le_rfl)
    exact hsum.tsum_le_tsum (fun i => by
      by_cases h : i = j₀ <;> simp [h, mul_le_mul_of_nonneg_left (hi i).2 (Real.exp_pos _).le])
      ((hmask t htZ').mul_right _)
  have hmono : excZ e R j₀ ≤ excZ e t j₀ :=
    (hmask R hRZ).tsum_le_tsum (fun i => by
      by_cases h : i = j₀ <;> simp [h, exp_le_exp_of_le he htR i]) (hmask t htZ')
  have hy : y ≤ z := by
    unfold y z vac
    exact (mul_le_mul hmono (hi j₀).2 (hi j₀).1 (excZ_nonneg t j₀)).trans_eq (mul_comm _ _)
  have hsame := vac_sliceMulWeights_eq_doobMoment S hβ E f hf hk
  have htrace := full4DMarkedPeriodicWilsonIntegral_div_r0_eq_perNum S hβ E f hf hk
    (by omega : k ≤ R - 1)
  have hpart : full4DPeriodicWilsonPartition S β R / E.r0 ^ R = Zth e R := by
    rw [full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral]
    exact hRZeq.symm
  have hratio : full4DMarkedPeriodicWilsonIntegral S β f R ⟨k, by omega⟩ /
      full4DPeriodicWilsonPartition S β R = perGram e w R k R := by
    unfold perGram
    rw [← hpart, ← htrace, div_div_div_cancel_right₀ (pow_ne_zero _ E.r0_pos.ne')]
  rw [hratio, ← hsame]
  change |perGram e w R k R - vac e w k j₀| ≤ z / Zth e R
  apply (le_div_iff₀ hZ0).2
  rw [← abs_of_pos hZ0, ← abs_mul, mul_comm _ (Zth e R)]
  rw [perGram_sub_vac_eq j₀ (physExcitationEnergy_zero S hβ E) hs hRZ]
  change |x - y| ≤ z
  rw [abs_le]
  constructor <;> linarith

private theorem polarized_goodPair_pointwise (G : Set (SpatialConfig S)) (hG : MeasurableSet G)
    (f : Obs) {B : ℝ} (hB : 0 < B) (U V : SpatialConfig S) :
    let g := indObs G hG * f
    let i₁ : Obs := B • indObs G hG
    let g₂ : Obs := B⁻¹ • g.pow 2
    let p := i₁ + g₂
    let m := i₁ - g₂
    (1 / 2 : ℝ) * (indObs G hG U * indObs G hG V * (f U - f V)^2) =
      (p U * p V - m U * m V) / 4 - g U * g V := by
  change (1 / 2 : ℝ) * (indObs G hG U * indObs G hG V * (f U - f V)^2) =
    (((B * indObs G hG U + B⁻¹ * (indObs G hG U * f U)^2) *
        (B * indObs G hG V + B⁻¹ * (indObs G hG V * f V)^2)) -
      ((B * indObs G hG U - B⁻¹ * (indObs G hG U * f U)^2) *
        (B * indObs G hG V - B⁻¹ * (indObs G hG V * f V)^2))) / 4 -
      (indObs G hG U * f U) * (indObs G hG V * f V)
  by_cases hu : U ∈ G <;> by_cases hv : V ∈ G <;> simp [indObs_apply, hu, hv]
  field_simp [hB.ne']
  ring

private theorem goodPair_polarization_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X Y : Ω → SpatialConfig S}
    (hX : Measurable X) (hY : Measurable Y)
    (W : BoundedMeasurableObs Ω) (G : Set (SpatialConfig S)) (hG : MeasurableSet G)
    (f : Obs) {B : ℝ} (hB : 0 < B) :
    let g := indObs G hG * f
    let i₁ : Obs := B • indObs G hG
    let g₂ : Obs := B⁻¹ • g.pow 2
    let p := i₁ + g₂
    let m := i₁ - g₂
    (1 / 2 : ℝ) * (∫ ω, indObs G hG (X ω) * indObs G hG (Y ω) *
        (f (X ω) - f (Y ω))^2 * W ω ∂μ) =
      ((∫ ω, p (X ω) * p (Y ω) * W ω ∂μ) -
        (∫ ω, m (X ω) * m (Y ω) * W ω ∂μ)) / 4 -
          (∫ ω, g (X ω) * g (Y ω) * W ω ∂μ) := by
  dsimp only
  let g := indObs G hG * f
  let p : Obs := B • indObs G hG + B⁻¹ • g.pow 2
  let m : Obs := B • indObs G hG - B⁻¹ • g.pow 2
  have hi (v : Obs) : Integrable (fun ω => v (X ω) * v (Y ω) * W ω) μ := by
    obtain ⟨C, hC⟩ := v.bounded'
    obtain ⟨D, hD⟩ := W.bounded'
    have hC0 := (abs_nonneg _).trans (hC (fun _ => 1))
    have hmeas := ((v.measurable'.comp hX).mul (v.measurable'.comp hY)).mul W.measurable'
    refine Integrable.of_bound hmeas.aestronglyMeasurable (C * C * D)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hC _) (hC _) (abs_nonneg _) hC0) (hD _) (abs_nonneg _)
      (mul_nonneg hC0 hC0)
  change _ = ((∫ ω, p (X ω) * p (Y ω) * W ω ∂μ) -
    (∫ ω, m (X ω) * m (Y ω) * W ω ∂μ)) / 4 -
      (∫ ω, g (X ω) * g (Y ω) * W ω ∂μ)
  have hd : Integrable (fun ω => (p (X ω) * p (Y ω) * W ω -
      m (X ω) * m (Y ω) * W ω) / 4) μ := ((hi p).sub (hi m)).div_const 4
  rw [← integral_const_mul (1 / 2 : ℝ), ← integral_sub (hi p) (hi m), ← integral_div 4,
    ← integral_sub hd (hi g)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ω => ?_
  have h := polarized_goodPair_pointwise S G hG f hB (X ω) (Y ω)
  change (1 / 2 : ℝ) * (indObs G hG (X ω) * indObs G hG (Y ω) * (f (X ω) - f (Y ω))^2) =
    (p (X ω) * p (Y ω) - m (X ω) * m (Y ω)) / 4 - g (X ω) * g (Y ω) at h
  linear_combination W ω * h

private def periodicBoltzmannObs (R : ℕ) [NeZero R] :
    BoundedMeasurableObs ((Fin R → SpatialConfig S) × PeriodicTemporalConfig S R) where
  toFun p := Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2)
  measurable' := by
    have h := (measurable_exp_seamGaugePeriodicAction_pair S β R).comp
      (measurePreserving_temporalGaugeMap S R).measurable
    convert h using 1
    funext p
    rw [full4DPeriodicWilsonAction_eq_seamGaugePeriodicAction]
    rfl
  bounded' := ⟨(kernelCMax S |β|) ^ R, fun p => by
    rw [abs_of_pos (Real.exp_pos _), exp_full4DPeriodicWilsonAction_eq_seamGaugeKernelProduct]
    have h := Finset.prod_le_prod (s := Finset.univ)
      (f := fun t : Fin R => wilsonTransferKernel S β ((temporalGaugeMap S R p).1 t)
        (seamNextSlice S R (temporalGaugeMap S R p).2 (temporalGaugeMap S R p).1 t))
      (g := fun _ => kernelCMax S |β|)
      (fun _ _ => (wilsonTransferKernel_pos S β _ _).le)
      (fun _ _ => (wilsonTransferKernel_bounds_abs S β _ _).2)
    simpa [temporalGaugeMap] using h⟩

/-- The good-pair squared difference under the actual normalized all-links Wilson law. -/
def allLinksGoodPair (R : ℕ) [NeZero R] (k : Fin R)
    (G : Set (SpatialConfig S)) (hG : MeasurableSet G) (f : Obs) : ℝ :=
  (1 / 2 : ℝ) * (∫ p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R,
    indObs G hG (p.1 0) * indObs G hG (p.1 k) * (f (p.1 0) - f (p.1 k))^2 *
      periodicBoltzmannObs S (β := β) R p ∂full4DPeriodicHaar S R) /
      full4DPeriodicWilsonPartition S β R

/-- The same endpoint-censored squared difference on the actual periodic and stationary
Wilson laws differs by at most three complementary-period excited-trace budgets.
The indicator is shared at both endpoints, and no crossing term from zero extension is used. -/
theorem abs_allLinksGoodPair_sub_goodPairDissip_le
    {L : ℕ} [NeZero L] (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : Set (SpatialConfig (spatialTorus3D L))) (hG : MeasurableSet G)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    (hI : IsGaugeInvariantObs (spatialTorus3D L) (indObs G hG))
    (hf : IsGaugeInvariantObs (spatialTorus3D L) f)
    {B : ℝ} (hB : 0 < B) (hbf : ∀ U, |f U| ≤ B)
    {R k : ℕ} [NeZero R] (hk : 1 ≤ k) (hRk : k + 2 ≤ R) :
    |allLinksGoodPair (spatialTorus3D L) (β := β) R ⟨k, by omega⟩ G hG f -
        goodPairDissip E k G hG f| ≤
      3 * B ^ 2 * excZ (physExcitationEnergy (spatialTorus3D L) hβ E)
        ((R : ℝ) - k) (physZeroIdx (spatialTorus3D L) hβ E) /
          Zth (physExcitationEnergy (spatialTorus3D L) hβ E) R := by
  let T := spatialTorus3D L
  let I := indObs G hG
  let g := I * f
  let p := B • I + B⁻¹ • g.pow 2
  let m := B • I - B⁻¹ • g.pow 2
  let t : Fin R := ⟨k, by omega⟩
  let cp (v : BoundedMeasurableObs (SpatialConfig T)) :=
    full4DMarkedPeriodicWilsonIntegral T β v R t / full4DPeriodicWilsonPartition T β R
  let cv (v : BoundedMeasurableObs (SpatialConfig T)) :=
    l2Inner (groundStateMeasure E) v ((doobMarkovOp E)^[k] v)
  have hperiodic : allLinksGoodPair T (β := β) R t G hG f = (cp p - cp m) / 4 - cp g := by
    have h := goodPair_polarization_integral T (full4DPeriodicHaar T R)
      ((measurable_pi_apply (0 : Fin R)).comp measurable_fst)
      ((measurable_pi_apply t).comp measurable_fst) (periodicBoltzmannObs T (β := β) R) G hG f hB
    unfold allLinksGoodPair
    refine (congrArg (fun x : ℝ => x / full4DPeriodicWilsonPartition T β R) h).trans ?_
    let A := fun v => full4DMarkedPeriodicWilsonIntegral T β v R t
    let Z := full4DPeriodicWilsonPartition T β R
    change ((A p - A m) / 4 - A g) / Z = (A p / Z - A m / Z) / 4 - A g / Z
    ring
  have hstationary : goodPairDissip E k G hG f = (cv p - cv m) / 4 - cv g := by
    let W : BoundedMeasurableObs (ThreeSliceConfig T) := ⟨fun _ => 1, measurable_const,
      ⟨1, fun _ => by norm_num⟩⟩
    have h := goodPair_polarization_integral T (kStepThreeSliceLaw E k)
      (X := Ym) (Y := Y0) (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst) W G hG f hB
    change (1 / 2 : ℝ) * (∫ q, I (Ym q) * I (Y0 q) * (f (Ym q) - f (Y0 q))^2 * 1
      ∂kStepThreeSliceLaw E k) = ((∫ q, p (Ym q) * p (Y0 q) * 1 ∂kStepThreeSliceLaw E k) -
        (∫ q, m (Ym q) * m (Y0 q) * 1 ∂kStepThreeSliceLaw E k)) / 4 -
          (∫ q, g (Ym q) * g (Y0 q) * 1 ∂kStepThreeSliceLaw E k) at h
    simp only [mul_one] at h
    rw [stationaryPairMoment_eq E k, stationaryPairMoment_eq E k,
      stationaryPairMoment_eq E k] at h
    exact h
  have hg : IsGaugeInvariantObs T g := by
    intro γ U
    change I (gaugeAct T γ U) * f (gaugeAct T γ U) = I U * f U
    rw [hI γ U, hf γ U]
  have hp : IsGaugeInvariantObs T p := by
    intro γ U
    change B * I (gaugeAct T γ U) + B⁻¹ * (g (gaugeAct T γ U))^2 =
      B * I U + B⁻¹ * (g U)^2
    rw [hI γ U, hg γ U]
  have hm : IsGaugeInvariantObs T m := by
    intro γ U
    change B * I (gaugeAct T γ U) - B⁻¹ * (g (gaugeAct T γ U))^2 =
      B * I U - B⁻¹ * (g U)^2
    rw [hI γ U, hg γ U]
  have hgn (U : SpatialConfig T) : |g U| ≤ B := by
    change |I U * f U| ≤ _
    by_cases h : U ∈ G <;> simp [I, indObs_apply, h, hbf U, hB.le]
  have hIa (U : SpatialConfig T) : |B * I U| ≤ B := by
    by_cases h : U ∈ G <;> simp [I, indObs_apply, h, abs_of_pos hB, hB.le]
  have hga (U : SpatialConfig T) : |B⁻¹ * (g U)^2| ≤ B := by
    rw [abs_of_nonneg (by positivity)]
    apply (inv_mul_le_iff₀ hB).2
    rw [← pow_two]
    nlinarith only [pow_le_pow_left₀ (abs_nonneg (g U)) (hgn U) 2, sq_abs (g U)]
  have hpn (U : SpatialConfig T) : |p U| ≤ 2 * B := by
    change |B * I U + B⁻¹ * (g U)^2| ≤ _
    exact (abs_add_le _ _).trans (by linarith [hIa U, hga U])
  have hmn (U : SpatialConfig T) : |m U| ≤ 2 * B := by
    change |B * I U - B⁻¹ * (g U)^2| ≤ _
    exact (abs_sub _ _).trans (by linarith [hIa U, hga U])
  let d := excZ (physExcitationEnergy T hβ E) ((R : ℝ) - k) (physZeroIdx T hβ E) /
    Zth (physExcitationEnergy T hβ E) R
  have ep : |cp p - cv p| ≤ (2 * B)^2 * d := by
    have hh := abs_allLinksCorrelation_sub_doobMoment_le T hβ E p hp (by positivity) hpn hk hRk
    simpa only [mul_div_assoc] using hh
  have em : |cp m - cv m| ≤ (2 * B)^2 * d := by
    have hh := abs_allLinksCorrelation_sub_doobMoment_le T hβ E m hm (by positivity) hmn hk hRk
    simpa only [mul_div_assoc] using hh
  have eg : |cp g - cv g| ≤ B^2 * d := by
    have hh := abs_allLinksCorrelation_sub_doobMoment_le T hβ E g hg hB.le hgn hk hRk
    simpa only [mul_div_assoc] using hh
  rw [hperiodic, hstationary]
  change _ ≤ 3 * B ^ 2 * _ / _
  rw [mul_div_assoc]
  change _ ≤ 3 * B ^ 2 * d
  rw [show (cp p - cp m) / 4 - cp g - ((cv p - cv m) / 4 - cv g) =
    ((cp p - cv p) - (cp m - cv m)) / 4 - (cp g - cv g) by ring]
  calc
    _ ≤ |((cp p - cv p) - (cp m - cv m)) / 4| + |cp g - cv g| := abs_sub _ _
    _ ≤ (|cp p - cv p| + |cp m - cv m|) / 4 + |cp g - cv g| := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      exact add_le_add_left (div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num : (0 : ℝ) ≤ 4)) _
    _ ≤ 3 * B^2 * d := by nlinarith only [ep, em, eg]

/-- The selected plaquette collar is gauge invariant and the bare spatial plaquette has
supremum bound one. These give an unconditional actual-mark comparison at any positive
integer lag for which the complementary period is at least two. -/
theorem abs_barePlaquette_allLinksGoodPair_sub_goodPairDissip_le
    {L : ℕ} [NeZero L] (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Q : Finset (spatialTorus3D L).Plaq) (ε : ℝ) (p : (spatialTorus3D L).Plaq)
    {R k : ℕ} [NeZero R] (hk : 1 ≤ k) (hRk : k + 2 ≤ R) :
    let G := (badSliceSet Q ε)ᶜ
    let hG := (measurableSet_badSliceSet Q ε).compl
    let f := bareSpatialPlaquetteObs (spatialTorus3D L) p
    |allLinksGoodPair (spatialTorus3D L) (β := β) R ⟨k, by omega⟩ G hG f -
        goodPairDissip E k G hG f| ≤
      3 * excZ (physExcitationEnergy (spatialTorus3D L) hβ E)
        ((R : ℝ) - k) (physZeroIdx (spatialTorus3D L) hβ E) /
          Zth (physExcitationEnergy (spatialTorus3D L) hβ E) R := by
  have hI : IsGaugeInvariantObs (spatialTorus3D L)
      (indObs (badSliceSet Q ε)ᶜ (measurableSet_badSliceSet Q ε).compl) := by
    intro γ U
    have h : gaugeAct (spatialTorus3D L) γ U ∈ badSliceSet Q ε ↔ U ∈ badSliceSet Q ε := by
      change (∃ q ∈ Q, ε < 1 - halfReTr (plaqHolonomy (spatialTorus3D L)
        (gaugeAct (spatialTorus3D L) γ U) q)) ↔
        (∃ q ∈ Q, ε < 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q))
      simp only [halfReTr_plaqHolonomy_gauge_invariant]
    by_cases hU : U ∈ badSliceSet Q ε
    · simp [indObs_apply, hU, h.mpr hU]
    · simp [indObs_apply, hU, h.not.mpr hU]
  simpa only [one_pow, mul_one] using
    abs_allLinksGoodPair_sub_goodPairDissip_le hβ E _ _ _ hI
      (bareSpatialPlaquetteObs_gaugeInvariant (spatialTorus3D L) p)
      (B := 1) zero_lt_one (bareSpatialPlaquetteObs_abs_le_one (spatialTorus3D L) p) hk hRk

/-- The actual mark and collar are both neutral under every periodic center twist.
The same invariance then holds for each of their polarized multiplication marks. -/
theorem barePlaquette_and_goodCollar_fixed_by_center {L : ℕ} [NeZero L]
    (Q : Finset (spatialTorus3D L).Plaq) (ε : ℝ) (p : (spatialTorus3D L).Plaq)
    (e : Fin 3 → Bool) (U : SpatialConfig (spatialTorus3D L)) :
    let V := flipOn (fluxSet (L := L) e) U
    bareSpatialPlaquetteObs (spatialTorus3D L) p V =
      bareSpatialPlaquetteObs (spatialTorus3D L) p U ∧
    indObs (badSliceSet Q ε)ᶜ (measurableSet_badSliceSet Q ε).compl V =
      indObs (badSliceSet Q ε)ᶜ (measurableSet_badSliceSet Q ε).compl U := by
  dsimp only
  have h (q : (spatialTorus3D L).Plaq) :=
    plaqHolonomy_flipOn (fluxSet (L := L) e) (fluxSet_plaqEven e) U q
  constructor
  · change halfReTr (plaqHolonomy (spatialTorus3D L) (flipOn (fluxSet e) U) p) =
      halfReTr (plaqHolonomy (spatialTorus3D L) U p)
    rw [h]
  · have hc : flipOn (fluxSet e) U ∈ badSliceSet Q ε ↔ U ∈ badSliceSet Q ε := by
      change (∃ q ∈ Q, ε < 1 - halfReTr (plaqHolonomy (spatialTorus3D L)
        (flipOn (fluxSet e) U) q)) ↔
        (∃ q ∈ Q, ε < 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q))
      simp only [h]
    by_cases hU : U ∈ badSliceSet Q ε
    · simp [indObs_apply, hU, hc.mpr hU]
    · simp [indObs_apply, hU, hc.not.mpr hU]

/-- Centering and changing from half-trace to defect cancel pointwise in the good-pair
difference. For a scaled centered mark, only the exact squared scale multiplies the
bare-plaquette matching error. -/
theorem abs_scaledCenteredPlaquette_allLinksGoodPair_sub_goodPairDissip_le
    {L : ℕ} [NeZero L] (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Q : Finset (spatialTorus3D L).Plaq) (ε z : ℝ) (p : (spatialTorus3D L).Plaq)
    {R k : ℕ} [NeZero R] (hk : 1 ≤ k) (hRk : k + 2 ≤ R) :
    let G := (badSliceSet Q ε)ᶜ
    let hG := (measurableSet_badSliceSet Q ε).compl
    let f := z • centeredBarePlaquetteDefect E p
    |allLinksGoodPair (spatialTorus3D L) (β := β) R ⟨k, by omega⟩ G hG f -
        goodPairDissip E k G hG f| ≤
      3 * z ^ 2 * excZ (physExcitationEnergy (spatialTorus3D L) hβ E)
        ((R : ℝ) - k) (physZeroIdx (spatialTorus3D L) hβ E) /
          Zth (physExcitationEnergy (spatialTorus3D L) hβ E) R := by
  let T := spatialTorus3D L
  let G := (badSliceSet Q ε)ᶜ
  let hG := (measurableSet_badSliceSet Q ε).compl
  let f := z • centeredBarePlaquetteDefect E p
  let b := bareSpatialPlaquetteObs T p
  let t : Fin R := ⟨k, by omega⟩
  have hd (U V : SpatialConfig T) : (f U - f V)^2 = z ^ 2 * (b U - b V)^2 := by
    change (z * ((1 - b U) - (∫ W, barePlaquetteDefect p W ∂groundStateMeasure E) * 1) -
      z * ((1 - b V) - (∫ W, barePlaquetteDefect p W ∂groundStateMeasure E) * 1))^2 = _
    ring
  have hper : allLinksGoodPair T (β := β) R t G hG f =
      z^2 * allLinksGoodPair T (β := β) R t G hG b := by
    have hpt : (fun w : (Fin R → SpatialConfig T) × PeriodicTemporalConfig T R =>
        indObs G hG (w.1 0) * indObs G hG (w.1 t) * (f (w.1 0) - f (w.1 t))^2 *
          periodicBoltzmannObs T (β := β) R w) =
        fun w => z^2 * (indObs G hG (w.1 0) * indObs G hG (w.1 t) *
          (b (w.1 0) - b (w.1 t))^2 * periodicBoltzmannObs T (β := β) R w) := by
      funext w
      rw [hd]
      ring
    rw [allLinksGoodPair, allLinksGoodPair, hpt, integral_const_mul]
    ring
  have hstat : goodPairDissip E k G hG f = z^2 * goodPairDissip E k G hG b := by
    have hpt : (fun w : ThreeSliceConfig T =>
        indObs G hG (Ym w) * indObs G hG (Y0 w) * (f (Ym w) - f (Y0 w))^2) =
        fun w => z^2 * (indObs G hG (Ym w) * indObs G hG (Y0 w) *
          (b (Ym w) - b (Y0 w))^2) := by
      funext w
      rw [hd]
      ring
    rw [goodPairDissip, goodPairDissip, hpt, integral_const_mul]
    ring
  dsimp only
  rw [hper, hstat, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg z)]
  have h := mul_le_mul_of_nonneg_left
    (abs_barePlaquette_allLinksGoodPair_sub_goodPairDissip_le hβ E Q ε p hk hRk) (sq_nonneg z)
  exact h.trans_eq (by ring)

end

end MathIR.YM.SU2WilsonSameMarkThermal

#print axioms MathIR.YM.SU2WilsonSameMarkThermal.vac_sliceMulWeights_eq_doobMoment

#print axioms MathIR.YM.SU2WilsonSameMarkThermal.abs_allLinksCorrelation_sub_doobMoment_le

#print axioms MathIR.YM.SU2WilsonSameMarkThermal.abs_allLinksGoodPair_sub_goodPairDissip_le

#print axioms MathIR.YM.SU2WilsonSameMarkThermal.abs_barePlaquette_allLinksGoodPair_sub_goodPairDissip_le

#print axioms MathIR.YM.SU2WilsonSameMarkThermal.barePlaquette_and_goodCollar_fixed_by_center

#print axioms MathIR.YM.SU2WilsonSameMarkThermal.abs_scaledCenteredPlaquette_allLinksGoodPair_sub_goodPairDissip_le
