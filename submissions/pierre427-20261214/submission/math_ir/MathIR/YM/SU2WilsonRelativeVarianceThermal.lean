import MathIR.YM.SU2HighIncomingPlaquetteEndpoint
import MathIR.YM.SU2PeriodicGlueballCanonicalMoments

/-!
# Relative thermal contrast on the original Wilson cylinder

The forward contrast before the temporal midpoint is a sum of nonnegative
symmetrized pairs. The spectral-pair difference is small relative to its own
coincident contribution when the time increment is small relative to the lag.
-/

set_option autoImplicit false

open MeasureTheory
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2FixedSlicePressureAndExcitedTrace
open MathIR.YM.SU2HighIncomingPlaquetteEndpoint (ratio_smoothing)
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PeriodicGlueballCanonicalMoments
open MathIR.YM.SU2PeriodicBarePlaquetteTransition
open MathIR.YM.SU2PeriodicGlueballVacuumWindow
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace (seamGaugeProjectedCyclicKernelIntegral)
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.WilsonDiscreteThermalSusceptibility
open MathIR.YM.WilsonTimeMomentCertificate
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.BridgeTwoMarkedThermalToVacuum (Zth)

namespace MathIR.YM.SU2WilsonRelativeVarianceThermal

noncomputable section

private theorem pairCorr_sub_le_endpoint_of_le {R t s : ℕ} (hmid : 2 * t + s ≤ R)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ x) :
    pairCorr R t x y - pairCorr R (t + s) x y ≤
      ((s : ℝ) / ((t : ℝ) + 1)) * pairCorr R 0 x y := by
  let r := y / x
  let d := R - (2 * t + s)
  let c := (s : ℝ) / ((t : ℝ) + 1)
  have hr0 : 0 ≤ r := div_nonneg hy.le hx.le
  have hr1 : r ≤ 1 := (div_le_one hx).mpr hyx
  have hy' : y = x * r := by dsimp only [r]; field_simp [hx.ne']
  have hxpow : x ^ R = x ^ t * x ^ t * x ^ s * x ^ d := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    dsimp only [d]
    omega
  have hfactor :
      pairCorr R t x y - pairCorr R (t + s) x y =
        (x ^ R / 2) * (r ^ t * (1 - r ^ s) * (1 - r ^ d)) := by
    rw [pairCorr_sub_factor hmid]
    change x ^ t * y ^ t * (x ^ s - y ^ s) * (x ^ d - y ^ d) / 2 = _
    rw [hy', hxpow]
    simp only [mul_pow]
    ring
  have hdecay0 : 0 ≤ r ^ t * (1 - r ^ s) :=
    mul_nonneg (pow_nonneg hr0 _) (sub_nonneg.mpr (pow_le_one₀ hr0 hr1))
  have hdecay : r ^ t * (1 - r ^ s) * (1 - r ^ d) ≤ c := by
    exact (mul_le_of_le_one_right hdecay0 (sub_le_self _ (pow_nonneg hr0 _))).trans
      (ratio_smoothing hr0 hr1 t s)
  have hendpoint : x ^ R / 2 ≤ pairCorr R 0 x y := by
    simp only [pairCorr, pow_zero, Nat.sub_zero, mul_one]
    linarith [pow_nonneg hy.le R]
  rw [hfactor]
  exact (mul_le_mul_of_nonneg_left hdecay (by positivity)).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hendpoint (by dsimp [c]; positivity))

/-- A symmetrized spectral pair changes by at most the lag factor times its
coincident contribution before the midpoint. -/
theorem pairCorr_sub_le_endpoint {R t s : ℕ} (hmid : 2 * t + s ≤ R)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    pairCorr R t x y - pairCorr R (t + s) x y ≤
      ((s : ℝ) / ((t : ℝ) + 1)) * pairCorr R 0 x y := by
  rcases le_total y x with h | h
  · exact pairCorr_sub_le_endpoint_of_le hmid hx hy h
  · simpa only [pairCorr, add_comm] using pairCorr_sub_le_endpoint_of_le hmid hy hx h

variable {S : SpatialSlice} {β : ℝ}

/-- The exact excited-pair thermal contrast, divided by the original partition
function in transfer units, is at most the lag factor times the coincident
second moment of the very same mark in the original Wilson ensemble. -/
theorem excitedPairContrast_div_Z_le_endpoint (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    {R t s : ℕ} [NeZero R] (hR : 2 ≤ R) (hmid : 2 * t + s ≤ R) :
    let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
    0 ≤ excitedPairContrast S hβ E f hf R t s / Z ∧
    excitedPairContrast S hβ E f hf R t s / Z ≤
      ((s : ℝ) / ((t : ℝ) + 1)) * periodicObservation S β f R 0 := by
  classical
  intro Z
  let I := physPosIdx S hβ
  let W := sliceMulWeights S hβ f hf
  let ρ := transferValue S hβ E
  let i₀ := physZeroIdx S hβ E
  let A := (s : ℝ) / ((t : ℝ) + 1)
  let B (p : I × I) := W p.2 p.1 * pairCorr R 0 (ρ p.1) (ρ p.2)
  let D (p : I × I) := if p.1 = i₀ ∨ p.2 = i₀ then 0 else
    W p.2 p.1 * (pairCorr R t (ρ p.1) (ρ p.2) - pairCorr R (t + s) (ρ p.1) (ρ p.2))
  have hZ := physZth_eq_normalized_seamGauge S hβ E R hR
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ.2.2
  have hρ (i : I) : 0 < ρ i := Real.exp_pos _
  have hW (p : I × I) : 0 ≤ W p.2 p.1 := sliceMulWeights_nonneg S hβ f hf _ _
  have hB0 (p : I × I) : 0 ≤ B p :=
    mul_nonneg (hW p) (pairCorr_nonneg R 0 (hρ _).le (hρ _).le)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : Summable B := positive_weighted_pairs_summable S hβ E f hf hR
  have hD (p : I × I) : 0 ≤ D p ∧ D p ≤ A * B p := by
    dsimp only [D]
    split
    · exact ⟨le_rfl, mul_nonneg hA (hB0 p)⟩
    · refine ⟨mul_nonneg (hW p) (pairCorr_sub_nonneg hmid (hρ _).le (hρ _).le), ?_⟩
      calc
        _ ≤ W p.2 p.1 * (A * pairCorr R 0 (ρ p.1) (ρ p.2)) :=
          mul_le_mul_of_nonneg_left (pairCorr_sub_le_endpoint hmid (hρ _) (hρ _)) (hW p)
        _ = A * B p := by dsimp only [B]; ring
  have hbound := ((hB.mul_left A).of_nonneg_of_le
    (fun p => (hD p).1) (fun p => (hD p).2)).tsum_le_tsum
      (fun p => (hD p).2) (hB.mul_left A)
  rw [tsum_mul_left] at hbound
  have hspec := wilson_positive_spectrum_pairCorr S hβ E f hf hR 0 (by omega)
  change (∑' p, B p) = _ at hspec
  obtain ⟨b, hb⟩ := f.bounded'
  have hb0 := (abs_nonneg (f (fun _ => 1))).trans (hb _)
  have hEnd := (markedSeamEndpointKernelIntegral_div_r0_eq_perNum_add_ker
    S hβ E f hf hb0 hb R hR).2.2.1
  have hnorm :
      markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R = Z * periodicObservation S β f R 0 := by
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
  constructor
  · exact div_nonneg (tsum_nonneg fun p => (hD p).1) hZpos.le
  · apply (div_le_iff₀ hZpos).mpr
    calc
      _ ≤ A * ∑' p, B p := hbound
      _ ≤ A * (Z * periodicObservation S β f R 0) := by
        rw [hspec, ← hnorm]
        simpa only [Nat.cast_zero] using mul_le_mul_of_nonneg_left hEnd hA
      _ = _ := by ring

/-- Mean of the bare plaquette defect at time zero under the actual all-links
periodic Wilson law. -/
def cylinderPlaquetteMean (S : SpatialSlice) (β : ℝ) (R : ℕ) [NeZero R]
    (q : S.Plaq) : ℝ :=
  (∫ p, barePlaquetteDefect q (p.1 0) *
    Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2) ∂full4DPeriodicHaar S R) /
      full4DPeriodicWilsonPartition S β R

/-- The plaquette defect centered in the same periodic cylinder. -/
def cylinderCenteredPlaquette (S : SpatialSlice) (β : ℝ) (R : ℕ) [NeZero R]
    (q : S.Plaq) : BoundedMeasurableObs (SpatialConfig S) :=
  barePlaquetteDefect q - cylinderPlaquetteMean S β R q • 1

private theorem cylinderCenteredPlaquette_gauge (R : ℕ) [NeZero R] (q : S.Plaq) :
    IsGaugeInvariantObs S (cylinderCenteredPlaquette S β R q) := by
  intro g U
  change barePlaquetteDefect q (gaugeAct S g U) - cylinderPlaquetteMean S β R q * 1 =
    barePlaquetteDefect q U - cylinderPlaquetteMean S β R q * 1
  rw [barePlaquetteDefect_gaugeInvariant q g U]

/-- The cylinder-centered plaquette has zero mean in the same all-links
periodic ensemble. -/
theorem cylinderCenteredPlaquette_mean_zero (R : ℕ) [NeZero R] (q : S.Plaq) :
    (∫ p, cylinderCenteredPlaquette S β R q (p.1 0) *
      Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2) ∂full4DPeriodicHaar S R) = 0 := by
  let weight := fun p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R =>
    Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2)
  let c := cylinderPlaquetteMean S β R q
  let d := fun p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R =>
    barePlaquetteDefect q (p.1 0)
  have hw : Integrable weight (full4DPeriodicHaar S R) := by
    have h := (measurePreserving_temporalGaugeMap S R).integrable_comp_of_integrable
      (integrable_exp_seamGaugePeriodicAction S β R)
    simpa only [weight, Function.comp_def, temporalGaugeMap,
      full4DPeriodicWilsonAction_eq_seamGaugePeriodicAction] using h
  have hd : Integrable (fun p => d p * weight p) (full4DPeriodicHaar S R) := by
    obtain ⟨b, hb⟩ := (barePlaquetteDefect q).bounded'
    have hdm : Measurable d := (barePlaquetteDefect q).measurable'.comp
      ((measurable_pi_apply 0).comp measurable_fst)
    refine (hw.const_mul b).mono' (hdm.aestronglyMeasurable.mul hw.aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hb _) (Real.exp_pos _).le
  change (∫ p, (d p - c * 1) * weight p ∂full4DPeriodicHaar S R) = 0
  simp_rw [mul_one, sub_mul]
  rw [integral_sub hd (hw.const_mul c), integral_const_mul, sub_eq_zero]
  change _ = c * full4DPeriodicWilsonPartition S β R
  dsimp only [c, cylinderPlaquetteMean]
  exact (div_mul_cancel₀ _ (full4DPeriodicWilsonPartition_pos S β R).ne').symm

/-- The actual cylinder plaquette variance is positive at every finite period
at least two and spatial side at least two. The lower estimate uses the
stationary mark at the same coupling and keeps the exact trace denominator. -/
theorem cylinderCenteredPlaquette_variance_pos
    {L R : ℕ} [NeZero L] [NeZero R] (hL : 2 ≤ L) (hR : 2 ≤ R) (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (q : (spatialTorus3D L).Plaq) :
    0 < periodicObservation (spatialTorus3D L) β
      (cylinderCenteredPlaquette (spatialTorus3D L) β R q) R 0 := by
  let S := spatialTorus3D L
  let f := cylinderCenteredPlaquette S β R q
  let c := cylinderPlaquetteMean S β R q
  have hf : IsGaugeInvariantObs S f := cylinderCenteredPlaquette_gauge R q
  obtain ⟨b, hb⟩ := f.bounded'
  have hb0 := (abs_nonneg (f (fun _ => 1))).trans (hb _)
  have hbound := vacuumNormSq_le_scaled_periodic_zero S hβ E f hf hb0 hb R hR
  rw [← canonical_moment_zero_eq_vacuum_norm S hβ E f hf,
    canonCorr_groundState_eq_doob, Function.iterate_zero_apply, l2Inner_self_eq_l2NormSq] at hbound
  have hstat := stationary_barePlaquette_centered_sq_ge hL E q c
  have hpositive : 0 < ∫ U, (f U)^2 ∂groundStateMeasure E := by
    have hraw : (fun U => (f U)^2) = fun U => (barePlaquetteDefect q U - c)^2 := by
      funext U
      change (barePlaquetteDefect q U - c * 1)^2 = _
      rw [mul_one]
    rw [hraw]
    exact (by positivity : (0 : ℝ) < 1 / (4 * (6 * |β| + 2)^2)).trans_le hstat
  have hZ := zero_lt_one.trans_le (physZth_eq_normalized_seamGauge S hβ E R hR).2.2
  exact pos_of_mul_pos_right (hpositive.trans_le hbound) hZ.le

/-- The actual plaquette mark divided by its own periodic standard deviation. -/
def cylinderVarianceNormalizedPlaquette (S : SpatialSlice) (β : ℝ) (R : ℕ)
    [NeZero R] (q : S.Plaq) : BoundedMeasurableObs (SpatialConfig S) :=
  (Real.sqrt (periodicObservation S β (cylinderCenteredPlaquette S β R q) R 0))⁻¹ •
    cylinderCenteredPlaquette S β R q

theorem cylinderVarianceNormalizedPlaquette_gauge (R : ℕ) [NeZero R] (q : S.Plaq) :
    IsGaugeInvariantObs S (cylinderVarianceNormalizedPlaquette S β R q) := by
  intro g U
  let a := (Real.sqrt (periodicObservation S β (cylinderCenteredPlaquette S β R q) R 0))⁻¹
  change a * cylinderCenteredPlaquette S β R q (gaugeAct S g U) =
    a * cylinderCenteredPlaquette S β R q U
  rw [cylinderCenteredPlaquette_gauge R q g U]

/-- The normalized mark has exactly unit coincident variance in the cylinder
used to define its center and standard deviation. -/
theorem cylinderVarianceNormalizedPlaquette_endpoint
    {L R : ℕ} [NeZero L] [NeZero R] (hL : 2 ≤ L) (hR : 2 ≤ R) (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (q : (spatialTorus3D L).Plaq) :
    periodicObservation (spatialTorus3D L) β
      (cylinderVarianceNormalizedPlaquette (spatialTorus3D L) β R q) R 0 = 1 := by
  let S := spatialTorus3D L
  let f := cylinderCenteredPlaquette S β R q
  let v := periodicObservation S β f R 0
  let a := (Real.sqrt v)⁻¹
  have hv : 0 < v := cylinderCenteredPlaquette_variance_pos hL hR hβ E q
  have hscale : periodicObservation S β (a • f) R 0 = a^2 * v := by
    dsimp only [v]
    unfold periodicObservation full4DMarkedPeriodicWilsonIntegral
    rw [← mul_div_assoc, ← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with p
    change (a * f (p.1 0)) * (a * f (p.1 0)) * _ = a^2 * (f (p.1 0) * f (p.1 0) * _)
    ring
  change periodicObservation S β (a • f) R 0 = 1
  rw [hscale]
  dsimp only [a]
  rw [inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']

/-- Before the midpoint, the actual variance-normalized plaquette has a
thermal excited-pair remainder bounded by the physical step divided by the
physical lag. The same bound holds through mesh refinement with fixed lag
and one or more steps whose physical duration tends to zero. -/
theorem cylinderVarianceNormalizedPlaquette_thermal_physicalWindow
    {L R t s : ℕ} [NeZero L] [NeZero R] (hL : 2 ≤ L) (hR : 2 ≤ R) (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (q : (spatialTorus3D L).Plaq)
    (hmid : 2 * t + s ≤ R) {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ)
    (hfit : τ ≤ a * ((t : ℝ) + 1)) :
    let S := spatialTorus3D L
    let f := cylinderVarianceNormalizedPlaquette S β R q
    let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
    let D := excitedPairContrast S hβ E f (cylinderVarianceNormalizedPlaquette_gauge (β := β) R q) R t s / Z
    0 ≤ D ∧ D ≤ a * (s : ℝ) / τ := by
  dsimp only
  have h := excitedPairContrast_div_Z_le_endpoint hβ E _ (cylinderVarianceNormalizedPlaquette_gauge (β := β) R q)
    hR hmid
  dsimp only at h
  rw [cylinderVarianceNormalizedPlaquette_endpoint hL hR hβ E q, mul_one] at h
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ = (a * (s : ℝ)) / (a * ((t : ℝ) + 1)) := by rw [mul_div_mul_left _ _ ha.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hτ hfit

/-- The actual difference of two same-period normalized plaquette correlations
has the finite-period vacuum arm as its leading term. The error is exactly the
excited-pair contrast and is uniformly bounded at a mesh-small step. -/
theorem cylinderVarianceNormalizedPlaquette_difference_sub_vacuumArm
    {L R t s : ℕ} [NeZero L] [NeZero R] (hL : 2 ≤ L) (ht : 1 ≤ t)
    (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (q : (spatialTorus3D L).Plaq) (hmid : 2 * t + s ≤ R)
    {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (hfit : τ ≤ a * ((t : ℝ) + 1)) :
    let S := spatialTorus3D L
    let f := cylinderVarianceNormalizedPlaquette S β R q
    let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
    let G := periodicObservation S β f R ⟨t, by omega⟩ -
      periodicObservation S β f R ⟨t + s, by omega⟩ -
      vacuumArm S hβ E f (cylinderVarianceNormalizedPlaquette_gauge (β := β) R q) R t s / Z
    0 ≤ G ∧ G ≤ a * (s : ℝ) / τ := by
  intro S f Z G
  have hR : 2 ≤ R := by omega
  have hf : IsGaugeInvariantObs S f := cylinderVarianceNormalizedPlaquette_gauge (β := β) R q
  have hZ : 0 < Z := zero_lt_one.trans_le (physZth_eq_normalized_seamGauge S hβ E R hR).2.2
  have h := scaled_periodic_difference_eq_vacuumArm_add_excited S hβ E f hf ht (by omega) hmid
  have hG : G = excitedPairContrast S hβ E f hf R t s / Z := by
    apply (eq_div_iff hZ.ne').mpr
    dsimp only [G]
    rw [sub_mul, div_mul_cancel₀ _ hZ.ne']
    rw [mul_comm, h]
    ring
  rw [hG]
  exact cylinderVarianceNormalizedPlaquette_thermal_physicalWindow hL hR hβ E q hmid ha hτ hfit

/-- Uniform small-step estimate with a threshold independent of mesh, spatial
box, original period, coupling, prescribed time index and the plaquette.
In a mesh-first limit this applies before taking the original period large. -/
theorem cylinderVarianceNormalizedPlaquette_thermal_smallStep
    {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {L R t s : ℕ} [NeZero L] [NeZero R] (_ : 2 ≤ L) (_ : 2 ≤ R)
      {β : ℝ} (hβ : 0 ≤ β)
      (E : PrincipalEigenpair (spatialTorus3D L) β) (q : (spatialTorus3D L).Plaq)
      (_ : 2 * t + s ≤ R) {a : ℝ} (_ : 0 < a) (_ : τ ≤ a * ((t : ℝ) + 1))
      (_ : a * (s : ℝ) < δ),
      |excitedPairContrast (spatialTorus3D L) hβ E
        (cylinderVarianceNormalizedPlaquette (spatialTorus3D L) β R q)
        (cylinderVarianceNormalizedPlaquette_gauge (β := β) R q) R t s /
        Zth (physExcitationEnergy (spatialTorus3D L) hβ E) (R : ℝ)| < ε := by
  refine ⟨ε * τ, mul_pos hε hτ, ?_⟩
  intro L R t s _ _ hL hR β hβ E q hmid a ha hfit hs
  have h := cylinderVarianceNormalizedPlaquette_thermal_physicalWindow hL hR hβ E q hmid ha hτ hfit
  dsimp only at h
  rw [abs_of_nonneg h.1]
  exact h.2.trans_lt ((div_lt_iff₀ hτ).mpr hs)

end

end MathIR.YM.SU2WilsonRelativeVarianceThermal

#print axioms MathIR.YM.SU2WilsonRelativeVarianceThermal.excitedPairContrast_div_Z_le_endpoint

#print axioms MathIR.YM.SU2WilsonRelativeVarianceThermal.cylinderCenteredPlaquette_variance_pos
#print axioms MathIR.YM.SU2WilsonRelativeVarianceThermal.cylinderVarianceNormalizedPlaquette_endpoint
#print axioms MathIR.YM.SU2WilsonRelativeVarianceThermal.cylinderVarianceNormalizedPlaquette_thermal_physicalWindow

#print axioms MathIR.YM.SU2WilsonRelativeVarianceThermal.cylinderCenteredPlaquette_mean_zero
#print axioms MathIR.YM.SU2WilsonRelativeVarianceThermal.cylinderVarianceNormalizedPlaquette_thermal_smallStep

#print axioms MathIR.YM.SU2WilsonRelativeVarianceThermal.cylinderVarianceNormalizedPlaquette_difference_sub_vacuumArm
