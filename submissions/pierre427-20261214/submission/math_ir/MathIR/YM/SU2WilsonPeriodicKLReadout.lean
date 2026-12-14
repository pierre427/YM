import MathIR.YM.WilsonLateTranslateWindowCriterion
import MathIR.YM.SU2WilsonKLSusceptibility
import MathIR.YM.SU2CenteredPlaquetteHankel
import MathIR.YM.SU2WilsonPurityAmplification
import MathIR.YM.SU2WilsonPhysicalBandExclusion

/-! Periodic Wilson readings for the finite susceptibility threshold test.

classification: derived_lemma.
scope: "exploratory_research".
verification_level: 2 (audited: false, bridge_status: "unassessed").
formal_target: a visible-mode certificate for an actual periodic Wilson mark.
what_it_does_not_establish: a uniform neutral-sector cutoff or continuum mass gap.
-/

set_option autoImplicit false

noncomputable section

open scoped RealInnerProductSpace
open MeasureTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.CanonicalTwoTimeWindow
open MathIR.YM.WilsonTimeMomentCertificate
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PeriodicGlueballCanonicalMoments
open MathIR.YM.SU2PeriodicGlueballVisibleWeight (periodicObservation)
open MathIR.YM.SU2WilsonSameMarkThermal
open MathIR.YM.SU2CenteredPlaquetteHankel (stationaryMoment)
open MathIR.YM.BridgeTwoMarkedThermalToVacuum (excZ Zth excZ_nonneg)
open MathIR.YM.SU2WilsonKLSusceptibility
open MathIR.YM.SU2WilsonPurityAmplification
open MathIR.YM.SU2PeriodicPartitionPurity (allLinksZ)
open MathIR.YM.SU2PeriodicAllLinksHaarBridge (wilsonZ_perLink_eq_full4DPeriodicWilsonPartition)
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward (full4DPeriodicWilsonPartition)

namespace MathIR.YM.SU2WilsonPeriodicKLReadout

variable (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
  (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)

private theorem centeredMark_eq_marked_vacuum
    (hmean : IsVacOrthoObs (groundStateMeasure E) f) :
    centeredMark S E f hf = sliceMulPhysOp S f hf (psi0Phys S E) := by
  have hv : ⟪psi0Phys S E, sliceMulPhysOp S f hf (psi0Phys S E)⟫ = 0 := by
    rw [Submodule.coe_inner]
    change ⟪obsToL2 S E.ψ0, (sliceMulPhysOp S f hf (psi0Phys S E) : Lp ℝ 2 (sliceHaar S))⟫ = 0
    rw [marked_groundState_eq_Lp, obsToL2_inner]
    have h := doobUnitary_inner E (1 : BoundedMeasurableObs (SpatialConfig S)) f
    have h1 : E.ψ0 * (1 : BoundedMeasurableObs (SpatialConfig S)) = E.ψ0 := by
      ext U
      change E.ψ0 U * 1 = _
      exact mul_one _
    rw [h1] at h
    rw [h]
    change (∫ U, 1 * f U ∂groundStateMeasure E) = 0
    simpa only [one_mul, IsVacOrthoObs] using hmean
  simp only [centeredMark, hv, zero_smul, sub_zero]

/-- The KL moment and the stationary same-mark moment, including lag zero,
use the same canonical vacuum and normalization. -/
theorem corr_eq_stationaryMoment (hmean : IsVacOrthoObs (groundStateMeasure E) f) (n : ℕ) :
    corr S E (centeredMark S E f hf) n = stationaryMoment S E f n := by
  rw [stationaryMoment, ← canonCorr_groundState_eq_doob, corr,
    centeredMark_eq_marked_vacuum S E f hf hmean]
  unfold canonCorr
  rw [← obsToL2_inner, obsToL2_norm_pow S E, ← marked_groundState_eq_Lp S E f hf,
    ← physTransferOpL2_pow_coe, inner_smul_right, Submodule.coe_inner]

variable (hβ : 0 ≤ β)

/-- The complementary time arm pays the thermal error in a positive-lag KL reading. -/
def thermalBudget (B : ℝ) (R k : ℕ) : ℝ :=
  B ^ 2 * excZ (physExcitationEnergy S hβ E) ((R : ℝ) - k) (physZeroIdx S hβ E) /
    Zth (physExcitationEnergy S hβ E) R

theorem periodic_sub_budget_le_corr (hmean : IsVacOrthoObs (groundStateMeasure E) f)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B) {R k : ℕ} [NeZero R]
    (hk : 1 ≤ k) (hfit : k + 2 ≤ R) :
    periodicObservation S β f R ⟨k, by omega⟩ - thermalBudget S E hβ B R k ≤
      corr S E (centeredMark S E f hf) k := by
  rw [corr_eq_stationaryMoment S E f hf hmean]
  have h := abs_allLinksCorrelation_sub_doobMoment_le S hβ E f hf hB0 hB hk hfit
  change |periodicObservation S β f R ⟨k, by omega⟩ - stationaryMoment S E f k| ≤
    thermalBudget S E hβ B R k at h
  linarith only [(abs_le.mp h).2]

/-- An upper bound on the same stationary variance and a finite sum of
thermal-corrected periodic reads certify a visible mode above `q`.
Time zero is supplied by the stationary variance itself. -/
theorem exists_visible_rate_gt_of_periodic_readouts
    (hmean : IsVacOrthoObs (groundStateMeasure E) f) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B) {R : ℕ} [NeZero R]
    (times : Finset ℕ) (hfit : ∀ k ∈ times, 1 ≤ k ∧ k + 2 ≤ R)
    {A q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hA : stationaryMoment S E f 0 ≤ A)
    (lower : ℕ → ℝ)
    (hLower : ∀ k (hk : k ∈ times),
      lower k ≤ periodicObservation S β f R ⟨k, by have := (hfit k hk).2; omega⟩ -
        thermalBudget S E hβ B R k)
    (hmargin : q * A / (1-q) < ∑ k ∈ times, lower k) :
    ∃ j, 0 < weight S hβ (centeredMark S E f hf) j ∧ q < rate S hβ E j := by
  let v := centeredMark S E f hf
  have hzero : 0 ∉ times := fun h => by simpa using (hfit 0 h).1
  have hA' : ‖v‖ ^ 2 ≤ A := by
    rwa [← corr_eq_stationaryMoment S E f hf hmean, corr_zero] at hA
  have hsum : ∑ k ∈ times, lower k ≤ ∑ k ∈ times, corr S E v k := by
    refine Finset.sum_le_sum fun k hk => (hLower k hk).trans ?_
    exact periodic_sub_budget_le_corr S E f hf hβ hmean hB0 hB (hfit k hk).1 (hfit k hk).2
  have hcoef : q * ‖v‖ ^ 2 / (1-q) ≤ q * A / (1-q) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA' hq0) (sub_nonneg.mpr hq1.le)
  apply exists_visible_rate_gt_of_finite_marked_sum S hβ E f hf (insert 0 times) hq0 hq1
  change ‖v‖ ^ 2 / (1-q) < ∑ k ∈ insert 0 times, corr S E v k
  rw [Finset.sum_insert hzero, corr_zero]
  have hsplit : ‖v‖ ^ 2 / (1-q) = ‖v‖ ^ 2 + q * ‖v‖ ^ 2 / (1-q) := by
    field_simp [ne_of_gt (sub_pos.mpr hq1)]
    ring
  rw [hsplit]
  exact add_lt_add_right ((hcoef.trans_lt hmargin).trans_le hsum) _

/-- One bare partition-purity reading controls the complementary-arm error
over the whole window with no excited-trace input. -/
theorem thermalBudget_le_of_observed_purity (hp0 : Function.Injective S.p0)
    {B : ℝ} {Q R k : ℕ} [NeZero Q] [NeZero (2*Q)] [NeZero R]
    (hQ : 2 ≤ Q) (hQT : Q ≤ R-k) {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2*Q) /
      (full4DPeriodicWilsonPartition S β Q)^2) :
    thermalBudget S E hβ B R k ≤ B^2 * (purityExcitedCap p) ^ (((R-k : ℕ) : ℝ) / (Q : ℝ)) := by
  haveI : NeZero (R-k) := ⟨by omega⟩
  have hpfull : p ≤ allLinksZ S β (2*Q) / (allLinksZ S β Q)^2 := by
    simpa only [allLinksZ, wilsonZ_perLink_eq_full4DPeriodicWilsonPartition S _ hp0] using hpur
  have he := allLinksZ_excZ_rpow_le_of_observed_purity S hp0 hβ E hQ hQT hp hp1 hpfull
  have hz := (physZth_eq_normalized_seamGauge S hβ E R (by omega)).2.2
  have hk : k ≤ R := by omega
  have he0 := excZ_nonneg (E := physExcitationEnergy S hβ E) ((R : ℝ) - k) (physZeroIdx S hβ E)
  unfold thermalBudget
  calc
    _ ≤ B^2 * excZ (physExcitationEnergy S hβ E) ((R : ℝ) - k) (physZeroIdx S hβ E) :=
      div_le_self (mul_nonneg (sq_nonneg _) he0) hz
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_sub hk] using he) (sq_nonneg _)

/-- Use only bounded-mark and stationary variance data, a bare partition
purity, and finite periodic autocorrelation lower endpoints. -/
theorem exists_visible_rate_gt_of_periodic_readouts_and_purity
    (hmean : IsVacOrthoObs (groundStateMeasure E) f) (hp0 : Function.Injective S.p0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B) {Q R : ℕ}
    [NeZero Q] [NeZero (2*Q)] [NeZero R]
    (hQ : 2 ≤ Q) {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2*Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (times : Finset ℕ) (hfit : ∀ k ∈ times, 1 ≤ k ∧ k + Q ≤ R)
    {A q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hA : stationaryMoment S E f 0 ≤ A)
    (lower : ℕ → ℝ)
    (hLower : ∀ k (hk : k ∈ times),
      lower k ≤ periodicObservation S β f R ⟨k, by have := (hfit k hk).2; omega⟩ -
        B^2 * (purityExcitedCap p) ^ (((R-k : ℕ) : ℝ) / (Q : ℝ)))
    (hmargin : q * A / (1-q) < ∑ k ∈ times, lower k) :
    ∃ j, 0 < weight S hβ (centeredMark S E f hf) j ∧ q < rate S hβ E j := by
  have hfit' (k) (hk : k ∈ times) : 1 ≤ k ∧ k + 2 ≤ R :=
    ⟨(hfit k hk).1, by have := (hfit k hk).2; omega⟩
  refine exists_visible_rate_gt_of_periodic_readouts S E f hf hβ hmean hB0 hB times hfit'
    hq0 hq1 hA lower (fun k hk => (hLower k hk).trans ?_) hmargin
  have hQT : Q ≤ R-k := by have := (hfit k hk).2; omega
  have hB := thermalBudget_le_of_observed_purity S E hβ hp0 (B := B) hQ hQT hp hp1 hpur
  exact sub_le_sub_left hB _

open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.WilsonLateTranslateSpectralExclusion

include hβ in
/-- Bare partition purity supplies an absolute, two-sided error on a periodic
correlator readout at any admissible lag. -/
theorem abs_periodic_sub_corr_le_of_observed_purity
    (hmean : IsVacOrthoObs (groundStateMeasure E) f) (hp0 : Function.Injective S.p0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B) {Q R k : ℕ}
    [NeZero Q] [NeZero (2 * Q)] [NeZero R] (hQ : 2 ≤ Q)
    (hk : 1 ≤ k) (hfit : k + Q ≤ R) {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2 * Q) /
      (full4DPeriodicWilsonPartition S β Q)^2) :
    |periodicObservation S β f R ⟨k, by omega⟩ - corr S E (centeredMark S E f hf) k| ≤
      B^2 * (purityExcitedCap p) ^ (((R - k : ℕ) : ℝ) / (Q : ℝ)) := by
  rw [corr_eq_stationaryMoment S E f hf hmean]
  have h := abs_allLinksCorrelation_sub_doobMoment_le S hβ E f hf hB0 hB hk
    (show k + 2 ≤ R by omega)
  exact h.trans (thermalBudget_le_of_observed_purity S E hβ hp0 hQ
    (show Q ≤ R - k by omega) hp hp1 hpur)

include hβ in
private theorem corr_interval_of_periodic_purity
    (hmean : IsVacOrthoObs (groundStateMeasure E) f) (hp0 : Function.Injective S.p0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B) {Q R k : ℕ}
    [NeZero Q] [NeZero (2 * Q)] [NeZero R] (hQ : 2 ≤ Q)
    (hk : 1 ≤ k) (hfit : k + Q ≤ R) {p lower upper padding : ℝ}
    (hp : 1/2 < p) (hp1 : p < 1)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2 * Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (hlo : lower ≤ periodicObservation S β f R ⟨k, by omega⟩)
    (hup : periodicObservation S β f R ⟨k, by omega⟩ ≤ upper)
    (hpad : B^2 * (purityExcitedCap p) ^ (((R - k : ℕ) : ℝ) / (Q : ℝ)) ≤ padding) :
    lower - padding ≤ corr S E (centeredMark S E f hf) k ∧
      corr S E (centeredMark S E f hf) k ≤ upper + padding := by
  have herr := (abs_periodic_sub_corr_le_of_observed_purity S E f hf hβ hmean hp0
    hB0 hB hQ hk hfit hp hp1 hpur).trans hpad
  exact ⟨by linarith only [hlo, (abs_le.mp herr).2],
    by linarith only [hup, (abs_le.mp herr).1]⟩

include hβ in
/-- Two simultaneous periodic intervals and a partition-purity bound
supply the lower canonical window required by the prepared continuum
criterion. The same early interval certifies a nonzero initial probe. -/
theorem canonical_window_of_periodic_readouts_and_purity
    (hmean : IsVacOrthoObs (groundStateMeasure E) f) (hp0 : Function.Injective S.p0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    (r s : ℕ) (hr : 0 < r) {Q R : ℕ} [NeZero Q] [NeZero (2 * Q)] [NeZero R]
    (hQ : 2 ≤ Q) (hfit : r + (s+s) + r + Q ≤ R)
    {p a K : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2 * Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (lower upper padding : ℕ → ℝ)
    (hEndpoints : ∀ k ∈ ({r+r, r+(s+s)+r} : Finset ℕ),
      ∃ hk : k < R, lower k ≤ periodicObservation S β f R ⟨k, hk⟩ ∧
        periodicObservation S β f R ⟨k, hk⟩ ≤ upper k)
    (hPadding : ∀ k ∈ ({r+r, r+(s+s)+r} : Finset ℕ),
      B^2 * (purityExcitedCap p) ^ (((R - k : ℕ) : ℝ) / (Q : ℝ)) ≤ padding k)
    (hStart : 0 < lower (r+r) - padding (r+r))
    (hMargin : Real.exp (-K * ((s+s : ℕ) : ℝ) * a) *
      (upper (r+r) + padding (r+r)) ≤ lower (r+(s+s)+r) - padding (r+(s+s)+r)) :
    (0 < corr S E (centeredMark S E f hf) (r+r)) ∧
      (Real.exp (-K * ((s+s : ℕ) : ℝ) * a) * corr S E (centeredMark S E f hf) (r+r) ≤
        corr S E (centeredMark S E f hf) (r+(s+s)+r)) := by
  have hInterval (k : ℕ) (hk : k ∈ ({r+r, r+(s+s)+r} : Finset ℕ)) :
      lower k - padding k ≤ corr S E (centeredMark S E f hf) k ∧
        corr S E (centeredMark S E f hf) k ≤ upper k + padding k := by
    have hPos : 1 ≤ k := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    have hFit : k + Q ≤ R := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    obtain ⟨_, hlo, hup⟩ := hEndpoints k hk
    exact corr_interval_of_periodic_purity S E f hf hβ hmean hp0
      hB0 hB hQ hPos hFit hp hp1 hpur hlo hup (hPadding k hk)
  have hEarly := hInterval (r+r) (by simp)
  have hLate := hInterval (r+(s+s)+r) (by simp)
  exact ⟨hStart.trans_le hEarly.1,
    ((mul_le_mul_of_nonneg_left hEarly.2 (Real.exp_pos _).le).trans hMargin).trans hLate.1⟩

include hβ in
/-- Four finite periodic endpoints and a bare partition-purity reading bound
the fraction of initial dissipation in a soft band of the matched vacuum
packet. The packet's reference lag is `a`; `padding` includes both thermal
and measurement allowances. -/
theorem soft_band_fraction_le_of_periodic_readouts_and_purity
    (hmean : IsVacOrthoObs (groundStateMeasure E) f) (hp0 : Function.Injective S.p0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (a s t : ℕ) {Q R : ℕ}
    [NeZero Q] [NeZero (2 * Q)] [NeZero R]
    (hQ : 2 ≤ Q) (ha : 1 ≤ a) (hfit : a + 2 * t + s + Q ≤ R)
    {p u : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (hu : 0 ≤ u)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2 * Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (lower upper padding : ℕ → ℝ)
    (hEndpoints : ∀ k ∈ ({a, a + s, a + 2 * t, a + 2 * t + s} : Finset ℕ),
      ∃ hk : k < R, lower k ≤ periodicObservation S β f R ⟨k, hk⟩ ∧
        periodicObservation S β f R ⟨k, hk⟩ ≤ upper k)
    (hPadding : ∀ k ∈ ({a, a + s, a + 2 * t, a + 2 * t + s} : Finset ℕ),
      B^2 * (purityExcitedCap p) ^ (((R - k : ℕ) : ℝ) / (Q : ℝ)) ≤ padding k)
    (hVar : varAtTranslate ν t = corr S E (centeredMark S E f hf) (a + 2 * t))
    (hInitial : totalDissip ν (s : ℝ) 0 = corr S E (centeredMark S E f hf) a -
      corr S E (centeredMark S E f hf) (a + s))
    (hLater : totalDissip ν (s : ℝ) t = corr S E (centeredMark S E f hf) (a + 2 * t) -
      corr S E (centeredMark S E f hf) (a + 2 * t + s))
    (hNorm : 0 < lower a - padding a - (upper (a + s) + padding (a + s))) :
    bandDissip ν (s : ℝ) u / totalDissip ν (s : ℝ) 0 ≤
      (Real.exp (2 * (t : ℝ) * u) * min
        (dissipWeight (s : ℝ) u * (upper (a + 2 * t) + padding (a + 2 * t)))
        (upper (a + 2 * t) + padding (a + 2 * t) -
          (lower (a + 2 * t + s) - padding (a + 2 * t + s)))) /
        (lower a - padding a - (upper (a + s) + padding (a + s))) := by
  have hInterval (k : ℕ) (hk : k ∈ ({a, a + s, a + 2 * t, a + 2 * t + s} : Finset ℕ)) :
      lower k - padding k ≤ corr S E (centeredMark S E f hf) k ∧
        corr S E (centeredMark S E f hf) k ≤ upper k + padding k := by
    have hka : a ≤ k := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    have hkR : k + Q ≤ R := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    obtain ⟨_, hlo, hup⟩ := hEndpoints k hk
    exact corr_interval_of_periodic_purity S E f hf hβ hmean hp0
      hB0 hB hQ (ha.trans hka) hkR hp hp1 hpur hlo hup (hPadding k hk)
  obtain ⟨hlo₀, _⟩ := hInterval a (by simp)
  obtain ⟨_, hup₁⟩ := hInterval (a + s) (by simp)
  obtain ⟨_, hup₂⟩ := hInterval (a + 2 * t) (by simp)
  obtain ⟨hlo₃, _⟩ := hInterval (a + 2 * t + s) (by simp)
  have hD₀ := sub_le_sub hlo₀ hup₁
  rw [← hInitial] at hD₀
  have hD := sub_le_sub hup₂ hlo₃
  rw [← hLater] at hD
  rw [← hVar] at hup₂
  have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hBand := bandDissip_le_of_absolute_translate_bounds ν hs hu t hup₂ hD
  exact (div_le_div_of_nonneg_right hBand (hNorm.trans_le hD₀).le).trans
    (div_le_div_of_nonneg_left ((bandDissip_nonneg ν hs u).trans hBand) hNorm hD₀)

/-- Three periodic readouts and a partition-purity bound control the
canonical soft-band fraction. The spectrum belongs to the same centered
Wilson mark as the correlators, via its transfer eigenbasis. -/
theorem canonical_soft_band_fraction_le_of_periodic_purity
    (hmean : IsVacOrthoObs (groundStateMeasure E) f) (hp0 : Function.Injective S.p0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    (a s n : ℕ) {Q R : ℕ} [NeZero Q] [NeZero (2 * Q)] [NeZero R]
    (hQ : 2 ≤ Q) (ha : 1 ≤ a) (hfit₁ : a + s + Q ≤ R) (hfit₂ : a + n + Q ≤ R)
    {p q : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q ≤ 1)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2 * Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (lower upper padding : ℕ → ℝ)
    (hEndpoints : ∀ k ∈ ({a, a + s, a + n} : Finset ℕ),
      ∃ hk : k < R, lower k ≤ periodicObservation S β f R ⟨k, hk⟩ ∧
        periodicObservation S β f R ⟨k, hk⟩ ≤ upper k)
    (hPadding : ∀ k ∈ ({a, a + s, a + n} : Finset ℕ),
      B^2 * (purityExcitedCap p) ^ (((R - k : ℕ) : ℝ) / (Q : ℝ)) ≤ padding k)
    (hNorm : 0 < lower a - padding a - (upper (a + s) + padding (a + s))) :
    softRateBandDissip S hβ E (centeredMark S E f hf) a s q /
        (corr S E (centeredMark S E f hf) a - corr S E (centeredMark S E f hf) (a + s)) ≤
      ((1 - q ^ s) * (upper (a+n) + padding (a+n)) / q ^ n) /
        (lower a - padding a - (upper (a + s) + padding (a + s))) := by
  have hInterval (k : ℕ) (hk : k ∈ ({a, a + s, a+n} : Finset ℕ)) :
      lower k - padding k ≤ corr S E (centeredMark S E f hf) k ∧
        corr S E (centeredMark S E f hf) k ≤ upper k + padding k := by
    have hka : a ≤ k := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    have hkR : k + Q ≤ R := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    obtain ⟨_, hlo, hup⟩ := hEndpoints k hk
    exact corr_interval_of_periodic_purity S E f hf hβ hmean hp0
      hB0 hB hQ (ha.trans hka) hkR hp hp1 hpur hlo hup (hPadding k hk)
  have hD₀ := sub_le_sub (hInterval a (by simp)).1 (hInterval (a+s) (by simp)).2
  have hBand := softRateBandDissip_mul_pow_le_corr S hβ E (centeredMark S E f hf)
    (centeredMark_orth S E f hf) ha s n hq.le hq1
  have hUpper := mul_le_mul_of_nonneg_left (hInterval (a+n) (by simp)).2
    (sub_nonneg.mpr (pow_le_one₀ (n := s) hq.le hq1))
  have hBound : softRateBandDissip S hβ E (centeredMark S E f hf) a s q ≤
      (1 - q ^ s) * (upper (a+n) + padding (a+n)) / q ^ n :=
    (le_div_iff₀ (pow_pos hq n)).2 (by
      simpa only [mul_comm (q ^ n)] using hBand.trans hUpper)
  exact (div_le_div_of_nonneg_right hBound (hNorm.trans_le hD₀).le).trans
    (div_le_div_of_nonneg_left ((softRateBandDissip_nonneg S hβ E
      (centeredMark S E f hf) a s q).trans hBound) hNorm hD₀)

/-- Two same-mark periodic reads bound the actual squared-overlap fraction
in the positive-lag reference packet. Modes arbitrarily close to zero energy
retain their full overlap weight. -/
theorem canonical_soft_overlap_fraction_le_of_periodic_purity
    (hmean : IsVacOrthoObs (groundStateMeasure E) f) (hp0 : Function.Injective S.p0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    (a n : ℕ) {Q R : ℕ} [NeZero Q] [NeZero (2 * Q)] [NeZero R]
    (hQ : 2 ≤ Q) (ha : 1 ≤ a) (hfit : a + n + Q ≤ R)
    {p q : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (hq : 0 < q)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2 * Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (lower upper padding : ℕ → ℝ)
    (hEndpoints : ∀ k ∈ ({a, a + n} : Finset ℕ),
      ∃ hk : k < R, lower k ≤ periodicObservation S β f R ⟨k, hk⟩ ∧
        periodicObservation S β f R ⟨k, hk⟩ ≤ upper k)
    (hPadding : ∀ k ∈ ({a, a + n} : Finset ℕ),
      B^2 * (purityExcitedCap p) ^ (((R - k : ℕ) : ℝ) / (Q : ℝ)) ≤ padding k)
    (hNorm : 0 < lower a - padding a) :
    softRateBandOverlap S hβ E (centeredMark S E f hf) a q /
        corr S E (centeredMark S E f hf) a ≤
      ((upper (a + n) + padding (a + n)) / q ^ n) / (lower a - padding a) := by
  have hInterval (k : ℕ) (hk : k ∈ ({a, a + n} : Finset ℕ)) :
      lower k - padding k ≤ corr S E (centeredMark S E f hf) k ∧
        corr S E (centeredMark S E f hf) k ≤ upper k + padding k := by
    have hka : a ≤ k := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    have hkR : k + Q ≤ R := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    obtain ⟨_, hlo, hup⟩ := hEndpoints k hk
    exact corr_interval_of_periodic_purity S E f hf hβ hmean hp0
      hB0 hB hQ (ha.trans hka) hkR hp hp1 hpur hlo hup (hPadding k hk)
  have hLower := (hInterval a (by simp)).1
  have hUpper := (hInterval (a + n) (by simp)).2
  have hBand := softRateBandOverlap_mul_pow_le_corr S hβ E (centeredMark S E f hf)
    (centeredMark_orth S E f hf) ha n hq.le
  have hBound : softRateBandOverlap S hβ E (centeredMark S E f hf) a q ≤
      (upper (a + n) + padding (a + n)) / q ^ n :=
    (le_div_iff₀ (pow_pos hq n)).2 (by
      simpa only [mul_comm (q ^ n)] using hBand.trans hUpper)
  exact (div_le_div_of_nonneg_right hBound (hNorm.trans_le hLower).le).trans
    (div_le_div_of_nonneg_left ((softRateBandOverlap_nonneg S hβ E
      (centeredMark S E f hf) a q).trans hBound) hNorm hLower)

/-- Early, middle and late periodic reads give a quadratic bound on the
canonical soft overlap. The negative middle coefficient uses a lower endpoint
for that lag, with thermal padding already included. -/
theorem canonical_soft_overlap_fraction_le_of_shifted_square
    (hmean : IsVacOrthoObs (groundStateMeasure E) f) (hp0 : Function.Injective S.p0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    (a n : ℕ) {Q R : ℕ} [NeZero Q] [NeZero (2 * Q)] [NeZero R]
    (hQ : 2 ≤ Q) (ha : 1 ≤ a) (hfit : a + n + n + Q ≤ R)
    {p q c : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (hq : 0 ≤ q)
    (hc₀ : 0 ≤ c) (hc : c < q ^ n)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2 * Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (lower upper padding : ℕ → ℝ)
    (hEndpoints : ∀ k ∈ ({a, a + n, a + n + n} : Finset ℕ),
      ∃ hk : k < R, lower k ≤ periodicObservation S β f R ⟨k, hk⟩ ∧
        periodicObservation S β f R ⟨k, hk⟩ ≤ upper k)
    (hPadding : ∀ k ∈ ({a, a + n, a + n + n} : Finset ℕ),
      B^2 * (purityExcitedCap p) ^ (((R - k : ℕ) : ℝ) / (Q : ℝ)) ≤ padding k)
    (hNorm : 0 < lower a - padding a) :
    softRateBandOverlap S hβ E (centeredMark S E f hf) a q /
        corr S E (centeredMark S E f hf) a ≤
      ((upper (a + n + n) + padding (a + n + n) -
          2 * c * (lower (a + n) - padding (a + n)) + c ^ 2 * (upper a + padding a)) /
        (q ^ n - c) ^ 2) / (lower a - padding a) := by
  have hInterval (k : ℕ) (hk : k ∈ ({a, a + n, a + n + n} : Finset ℕ)) :
      lower k - padding k ≤ corr S E (centeredMark S E f hf) k ∧
        corr S E (centeredMark S E f hf) k ≤ upper k + padding k := by
    have hka : a ≤ k := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    have hkR : k + Q ≤ R := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    obtain ⟨_, hlo, hup⟩ := hEndpoints k hk
    exact corr_interval_of_periodic_purity S E f hf hβ hmean hp0
      hB0 hB hQ (ha.trans hka) hkR hp hp1 hpur hlo hup (hPadding k hk)
  obtain ⟨haLo, haHi⟩ := hInterval a (by simp)
  have hMid := mul_le_mul_of_nonneg_left (hInterval (a + n) (by simp)).1
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc₀)
  have hEarly := mul_le_mul_of_nonneg_left haHi (sq_nonneg c)
  have hLate := (hInterval (a + n + n) (by simp)).2
  have hBand := shifted_square_mul_softRateBandOverlap_le_corr S hβ E
    (centeredMark S E f hf) (centeredMark_orth S E f hf) ha n hq hc.le
  have hBound : softRateBandOverlap S hβ E (centeredMark S E f hf) a q ≤
      (upper (a + n + n) + padding (a + n + n) -
          2 * c * (lower (a + n) - padding (a + n)) + c ^ 2 * (upper a + padding a)) /
        (q ^ n - c) ^ 2 :=
    (le_div_iff₀ (pow_pos (sub_pos.mpr hc) 2)).2 (by
      simpa only [mul_comm ((q ^ n - c) ^ 2)] using
        hBand.trans (add_le_add (sub_le_sub hLate hMid) hEarly))
  exact (div_le_div_of_nonneg_right hBound (hNorm.trans_le haLo).le).trans
    (div_le_div_of_nonneg_left ((softRateBandOverlap_nonneg S hβ E
      (centeredMark S E f hf) a q).trans hBound) hNorm haLo)

/-- A finite polynomial certificate propagates periodic Wilson readout and
thermal uncertainties using the sign of each moment coefficient. -/
theorem canonical_soft_overlap_fraction_le_of_polynomial_purity
    (hmean : IsVacOrthoObs (groundStateMeasure E) f) (hp0 : Function.Injective S.p0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    (a : ℕ) {Q R : ℕ} [NeZero Q] [NeZero (2 * Q)] [NeZero R]
    (hQ : 2 ≤ Q) (ha : 1 ≤ a) {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2 * Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (q : ℝ) (lags : Finset ℕ) (coeff : ℕ → ℝ)
    (hFit : ∀ k ∈ insert 0 lags, a + k + Q ≤ R)
    (hNonneg : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ k ∈ lags, coeff k * r ^ k)
    (hAbove : ∀ r ∈ Set.Icc (0 : ℝ) 1, q ≤ r → 1 ≤ ∑ k ∈ lags, coeff k * r ^ k)
    (lower upper padding : ℕ → ℝ)
    (hEndpoints : ∀ k ∈ insert 0 lags, ∃ hk : a + k < R,
      lower (a + k) ≤ periodicObservation S β f R ⟨a + k, hk⟩ ∧
        periodicObservation S β f R ⟨a + k, hk⟩ ≤ upper (a + k))
    (hPadding : ∀ k ∈ insert 0 lags,
      B^2 * (purityExcitedCap p) ^ (((R - (a + k) : ℕ) : ℝ) / (Q : ℝ)) ≤ padding (a + k))
    (hNorm : 0 < lower a - padding a) :
    softRateBandOverlap S hβ E (centeredMark S E f hf) a q /
        corr S E (centeredMark S E f hf) a ≤
      (∑ k ∈ lags, coeff k *
        (if 0 ≤ coeff k then upper (a + k) + padding (a + k)
          else lower (a + k) - padding (a + k))) / (lower a - padding a) := by
  have hInterval (k : ℕ) (hk : k ∈ insert 0 lags) :
      lower (a + k) - padding (a + k) ≤ corr S E (centeredMark S E f hf) (a + k) ∧
        corr S E (centeredMark S E f hf) (a + k) ≤ upper (a + k) + padding (a + k) := by
    obtain ⟨_, hlo, hup⟩ := hEndpoints k hk
    exact corr_interval_of_periodic_purity S E f hf hβ hmean hp0
      hB0 hB hQ (by omega) (hFit k hk) hp hp1 hpur hlo hup (hPadding k hk)
  have hRef := (hInterval 0 (Finset.mem_insert_self 0 lags)).1
  simp only [Nat.add_zero] at hRef
  have hBand := softRateBandOverlap_le_polynomial_corr S hβ E (centeredMark S E f hf)
    (centeredMark_orth S E f hf) ha q lags coeff hNonneg hAbove
  have hEndpoint (k : ℕ) (hk : k ∈ lags) :
      coeff k * corr S E (centeredMark S E f hf) (a + k) ≤ coeff k *
        (if 0 ≤ coeff k then upper (a + k) + padding (a + k)
          else lower (a + k) - padding (a + k)) := by
    obtain ⟨hLo, hHi⟩ := hInterval k (Finset.mem_insert_of_mem hk)
    split_ifs with hc
    · exact mul_le_mul_of_nonneg_left hHi hc
    · exact mul_le_mul_of_nonpos_left hLo (le_of_not_ge hc)
  have hBound := hBand.trans (Finset.sum_le_sum hEndpoint)
  exact (div_le_div_of_nonneg_right hBound (hNorm.trans_le hRef).le).trans
    (div_le_div_of_nonneg_left ((softRateBandOverlap_nonneg S hβ E
      (centeredMark S E f hf) a q).trans hBound) hNorm hRef)

/-- With a linearly growing complementary arm, the bare-purity correction
decays geometrically if the purity cap to the power `g` is below the target
rate. The physical period is `k + Q * (g * (n + 1))`. -/
theorem purity_padding_at_linear_period_le_geom
    (Q g k n : ℕ) (hQ : 0 < Q) {B p b : ℝ}
    (hp : 1/2 < p) (hp1 : p < 1)
    (hb : purityExcitedCap p ^ g ≤ b) :
    B^2 * (purityExcitedCap p) ^
        ((((k + Q * (g * (n + 1))) - k : ℕ) : ℝ) / (Q : ℝ)) ≤ B^2 * b ^ (n + 1) := by
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hexp : ((((k + Q * (g * (n + 1))) - k : ℕ) : ℝ) / (Q : ℝ)) =
      ((g * (n + 1) : ℕ) : ℝ) := by
    rw [Nat.add_sub_cancel_left, Nat.cast_mul]
    field_simp
  rw [hexp, Real.rpow_natCast, pow_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg (purityExcitedCap_spec hp hp1).1.le _) hb _) (sq_nonneg B)

include hβ in
/-- A cofinal padded periodic envelope gives the canonical late-time
envelope on the same centered Wilson mark. -/
theorem canonical_envelope_of_frequently_periodic_readouts_and_purity
    (hmean : IsVacOrthoObs (groundStateMeasure E) f) (hp0 : Function.Injective S.p0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    {a Q : ℕ} (ha : 1 ≤ a) (hQ : 2 ≤ Q) [NeZero Q] [NeZero (2 * Q)]
    (period : ℕ → ℕ) [∀ n, NeZero (period n)]
    (hFit : ∀ n, a + n + Q ≤ period n)
    {p b C : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2 * Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (hLate : ∃ᶠ n : ℕ in atTop,
      periodicObservation S β f (period n) ⟨a + n, by have := hFit n; omega⟩ +
        B^2 * (purityExcitedCap p) ^ (((period n - (a + n) : ℕ) : ℝ) / (Q : ℝ)) ≤
        C * b ^ n) :
    ∃ᶠ n : ℕ in atTop, corr S E (centeredMark S E f hf) (a+n) ≤ C*b^n := by
  refine hLate.mono fun n hn => ?_
  have herr := abs_periodic_sub_corr_le_of_observed_purity S E f hf hβ hmean hp0
    hB0 hB hQ (k := a + n) (by omega) (hFit n) hp hp1 hpur
  linarith only [(abs_le.mp herr).1, hn]

/-- A cofinal geometric upper envelope for periodic reads, padded by a single
bare-purity certificate, caps every rate with positive overlap on the mark. -/
theorem visible_rate_le_of_frequently_periodic_readout_and_purity
    (hmean : IsVacOrthoObs (groundStateMeasure E) f) (hp0 : Function.Injective S.p0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    {a Q : ℕ} (ha : 1 ≤ a) (hQ : 2 ≤ Q) [NeZero Q] [NeZero (2 * Q)]
    (period : ℕ → ℕ) [∀ n, NeZero (period n)]
    (hFit : ∀ n, a + n + Q ≤ period n)
    {p b C : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (hb : 0 ≤ b)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2 * Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (hLate : ∃ᶠ n : ℕ in atTop,
      periodicObservation S β f (period n) ⟨a + n, by have := hFit n; omega⟩ +
        B^2 * (purityExcitedCap p) ^ (((period n - (a + n) : ℕ) : ℝ) / (Q : ℝ)) ≤
        C * b ^ n)
    (j : physPosIdx S hβ) (hWeight : 0 < weight S hβ (centeredMark S E f hf) j) :
    rate S hβ E j ≤ b := by
  exact rate_le_of_frequently_corr_le_geom S hβ E (centeredMark S E f hf)
    (centeredMark_orth S E f hf) ha (C := C) hb
    (canonical_envelope_of_frequently_periodic_readouts_and_purity S E f hf hβ
      hmean hp0 hB0 hB ha hQ period hFit hp hp1 hpur hLate) j hWeight

/-- A purity-padded late envelope on a centered mark that sees the first
excited eigenspace gives a transfer contraction on the whole centered
space. The same-mark overlap is the visibility input. -/
theorem transfer_norm_le_of_periodic_leading_probe
    (hmean : IsVacOrthoObs (groundStateMeasure E) f) (hp0 : Function.Injective S.p0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    {a Q : ℕ} (ha : 1 ≤ a) (hQ : 2 ≤ Q) [NeZero Q] [NeZero (2 * Q)]
    (period : ℕ → ℕ) [∀ n, NeZero (period n)]
    (hFit : ∀ n, a + n + Q ≤ period n)
    {p b C : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (hb : 0 ≤ b)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2 * Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (hLate : ∃ᶠ n : ℕ in atTop,
      periodicObservation S β f (period n) ⟨a + n, by have := hFit n; omega⟩ +
        B^2 * (purityExcitedCap p) ^ (((period n - (a + n) : ℕ) : ℝ) / (Q : ℝ)) ≤
        C * b ^ n)
    (hVisible : 0 < physEigenval S hβ 1 →
      ⟪physEigenvec S hβ 1, centeredMark S E f hf⟫ ≠ 0)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0) :
    ‖physTransferOpL2 S β v‖ / E.r0 ≤ b * ‖v‖ := by
  apply transfer_norm_le_of_first_excited_ratio S hβ E v hb _ hv
  exact first_excited_ratio_le_of_visible_cofinal_corr S hβ E (centeredMark S E f hf)
    (centeredMark_orth S E f hf) hVisible ha hb
    (canonical_envelope_of_frequently_periodic_readouts_and_purity S E f hf hβ
      hmean hp0 hB0 hB ha hQ period hFit hp hp1 hpur hLate)

/-- The first positive excited eigenvector has a bounded gauge-invariant
vacuum-centered Doob mark whose centered physical vector is exactly that
eigenvector. This marks the fixed-box first eigenmode itself. -/
theorem exists_centered_leading_eigenmark (hpos : 0 < physEigenval S hβ 1) :
    ∃ g : BoundedMeasurableObs (SpatialConfig S), ∃ hg : IsGaugeInvariantObs S g,
      IsVacOrthoObs (groundStateMeasure E) g ∧ centeredMark S E g hg = physEigenvec S hβ 1 := by
  obtain ⟨g, hClass, hg, _, _⟩ :=
    MathIR.YM.SU2WilsonPhysicalBandExclusion.physEigenvec_exists_doobEigenObs (S := S) hβ E 1 hpos
  let u := physEigenvec S hβ 1
  have hEig : physTransferOpL2 S β u = physEigenval S hβ 1 • u :=
    (physTransferOpL2_spectral S hβ).2.2.2.1 1
  have hOr : ⟪psi0Phys S E, u⟫ = 0 := by
    have h := physTransferOpL2_selfAdjoint S β (psi0Phys S E) u
    rw [physTransferOpL2_psi0Phys, hEig] at h
    simp only [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left, real_inner_smul_right] at h
    rw [← Submodule.coe_inner] at h
    have hProduct : (E.r0 - physEigenval S hβ 1) * ⟪psi0Phys S E, u⟫ = 0 := by
      linarith only [h]
    exact (mul_eq_zero.mp hProduct).resolve_left
      (sub_ne_zero.mpr (ne_of_gt (physEigenval_excited_le_doeblin S hβ E 1 le_rfl).2))
  have hMean : IsVacOrthoObs (groundStateMeasure E) g := by
    have h := doobUnitary_inner E (1 : BoundedMeasurableObs (SpatialConfig S)) g
    have hOne : E.ψ0 * (1 : BoundedMeasurableObs (SpatialConfig S)) = E.ψ0 := by
      ext U
      exact mul_one (E.ψ0 U)
    rw [hOne, ← obsToL2_inner, hClass] at h
    change ⟪psi0Phys S E, u⟫ = (∫ U, 1 * g U ∂groundStateMeasure E) at h
    rw [hOr] at h
    simpa only [one_mul, IsVacOrthoObs] using h.symm
  have hMarked : sliceMulPhysOp S g hg (psi0Phys S E) = u := by
    apply Subtype.ext
    rw [marked_groundState_eq_Lp, hClass]
  exact ⟨g, hg, hMean, by rw [centeredMark, hMarked, hOr, zero_smul, sub_zero]⟩

private theorem leading_eigenmark_corr (hpos : 0 < physEigenval S hβ 1)
    (hExact : centeredMark S E f hf = physEigenvec S hβ 1) (k : ℕ) :
    corr S E (centeredMark S E f hf) k = (physEigenval S hβ 1 / E.r0)^k := by
  let u := physEigenvec S hβ 1
  have hEig : physTransferOpL2 S β u = physEigenval S hβ 1 • u :=
    (physTransferOpL2_spectral S hβ).2.2.2.1 1
  have hUnit : ‖u‖ = 1 := (physTransferOpL2_spectral S hβ).2.2.2.2.1.1 ⟨1, hpos⟩
  have hPow (n : ℕ) : (physTransferOpL2 S β ^ n) u = (physEigenval S hβ 1)^n • u := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hEig, smul_smul, pow_succ]
  rw [hExact, corr]
  change _ * ⟪u, (physTransferOpL2 S β ^ k) u⟫ = _
  rw [hPow, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right,
    ← Submodule.coe_inner, real_inner_self_eq_norm_sq, hUnit, one_pow, mul_one,
    div_pow, div_eq_mul_inv, inv_pow, mul_comm]

/-- One purity-padded periodic reading of the exact normalized first
excited eigenmark bounds the transfer norm on the whole centered space. -/
theorem transfer_norm_le_of_one_periodic_leading_eigenmark
    (hmean : IsVacOrthoObs (groundStateMeasure E) f)
    (hExact : centeredMark S E f hf = physEigenvec S hβ 1)
    (hp0 : Function.Injective S.p0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B) {Q R k : ℕ}
    [NeZero Q] [NeZero (2 * Q)] [NeZero R] (hQ : 2 ≤ Q)
    (hk : 1 ≤ k) (hfit : k + Q ≤ R) {p b : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (hb : 0 ≤ b)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2 * Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (hRead : periodicObservation S β f R ⟨k, by omega⟩ +
      B^2 * (purityExcitedCap p)^(((R-k : ℕ) : ℝ)/(Q : ℝ)) ≤ b^k)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0) :
    ‖physTransferOpL2 S β v‖ / E.r0 ≤ b * ‖v‖ := by
  apply transfer_norm_le_of_first_excited_ratio S hβ E v hb _ hv
  rcases ((physTransferOpL2_spectral S hβ).1 1).eq_or_lt with hzero | hpos
  · simpa only [← hzero, zero_div] using hb
  · have herr := abs_periodic_sub_corr_le_of_observed_purity S E f hf hβ hmean hp0
      hB0 hB hQ hk hfit hp hp1 hpur
    rw [leading_eigenmark_corr S E f hf hβ hpos hExact] at herr
    apply (pow_le_pow_iff_left₀ (div_nonneg hpos.le E.r0_pos.le) hb (by omega : k ≠ 0)).mp
    linarith only [(abs_le.mp herr).1, hRead]

/-- A normalized approximate leading mark incurs the multiplicative
readout allowance `(1-δ)^2` when its squared Hilbert distance from the
normalized leading eigenvector is at most `2δ`. -/
theorem transfer_norm_le_of_one_periodic_approximate_leading_mark
    (hmean : IsVacOrthoObs (groundStateMeasure E) f)
    (hNorm : ‖centeredMark S E f hf‖ = 1)
    {δ : ℝ} (hδ : δ < 1)
    (hNear : 0 < physEigenval S hβ 1 →
      ‖physEigenvec S hβ 1 - centeredMark S E f hf‖^2 ≤ 2*δ)
    (hp0 : Function.Injective S.p0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B) {Q R k : ℕ}
    [NeZero Q] [NeZero (2 * Q)] [NeZero R] (hQ : 2 ≤ Q)
    (hk : 1 ≤ k) (hfit : k + Q ≤ R) {p b : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (hb : 0 ≤ b)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2 * Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (hRead : periodicObservation S β f R ⟨k, by omega⟩ +
      B^2 * (purityExcitedCap p)^(((R-k : ℕ) : ℝ)/(Q : ℝ)) ≤ (1-δ)^2 * b^k)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0) :
    ‖physTransferOpL2 S β v‖ / E.r0 ≤ b * ‖v‖ := by
  have hOverlap (hpos : 0 < physEigenval S hβ 1) :
      (1-δ)^2 ≤ ⟪physEigenvec S hβ 1, centeredMark S E f hf⟫^2 := by
    have hUnit : ‖physEigenvec S hβ 1‖ = 1 :=
      (physTransferOpL2_spectral S hβ).2.2.2.2.1.1 ⟨1, hpos⟩
    have h := hNear hpos
    rw [norm_sub_sq_real, hUnit, hNorm] at h
    exact pow_le_pow_left₀ (sub_nonneg.mpr hδ.le) (by linarith only [h]) _
  have Herr := abs_periodic_sub_corr_le_of_observed_purity S E f hf hβ hmean hp0
      hB0 hB hQ hk hfit hp hp1 hpur
  have hUpper : corr S E (centeredMark S E f hf) k ≤ (1-δ)^2 * b^k :=
    by linarith only [(abs_le.mp Herr).1, hRead]
  have hIdx : k - 1 + 1 = k := by omega
  apply transfer_norm_le_of_finite_corr_and_leading_overlap S hβ E v (centeredMark S E f hf)
    (centeredMark_orth S E f hf) (sq_pos_of_pos (sub_pos.mpr hδ)) hb hOverlap (k-1) _ hv
  rwa [hIdx]

/-- A purity-corrected first read and a certified second-excitation rate
cap supply the leading overlap used by a finite later upper read. -/
theorem transfer_norm_le_of_periodic_rayleigh_and_late_read
    (hmean : IsVacOrthoObs (groundStateMeasure E) f)
    (hNorm : ‖centeredMark S E f hf‖ = 1)
    (hp0 : Function.Injective S.p0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B) {Q R k : ℕ}
    [NeZero Q] [NeZero (2 * Q)] [NeZero R] (hQ : 2 ≤ Q)
    (hk : 1 ≤ k) (hfit : k + Q ≤ R) {p b c d η : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hcd : c < d) (hη : 0 < η)
    (hFirstCap : physEigenval S hβ 1 / E.r0 ≤ d)
    (hSecond : physEigenval S hβ 2 / E.r0 ≤ c)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2 * Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (hEarly : c + (d-c)*η ≤ periodicObservation S β f R ⟨1, by omega⟩ -
      B^2 * (purityExcitedCap p)^(((R-1 : ℕ) : ℝ)/(Q : ℝ)))
    (hLate : periodicObservation S β f R ⟨k, by omega⟩ +
      B^2 * (purityExcitedCap p)^(((R-k : ℕ) : ℝ)/(Q : ℝ)) ≤ η * b^k)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0) :
    ‖physTransferOpL2 S β v‖ / E.r0 ≤ b * ‖v‖ := by
  have hErr₁ := abs_periodic_sub_corr_le_of_observed_purity S E f hf hβ hmean hp0
    hB0 hB hQ (R := R) (k := 1) le_rfl (by omega) hp hp1 hpur
  have hErrₖ := abs_periodic_sub_corr_le_of_observed_purity S E f hf hβ hmean hp0
    hB0 hB hQ hk hfit hp hp1 hpur
  have hC₁ : c + (d-c)*η ≤ corr S E (centeredMark S E f hf) 1 :=
    by linarith only [hEarly, (abs_le.mp hErr₁).2]
  have hCₖ : corr S E (centeredMark S E f hf) k ≤ η * b^k :=
    by linarith only [hLate, (abs_le.mp hErrₖ).1]
  have hCenter := centeredMark_orth S E f hf
  have hOverlap (hpos : 0 < physEigenval S hβ 1) :
      η ≤ ⟪physEigenvec S hβ 1, centeredMark S E f hf⟫^2 :=
    leading_overlap_of_first_corr_and_second_ratio S hβ E (centeredMark S E f hf)
      hCenter hNorm hpos hc hcd hFirstCap hSecond hC₁
  apply transfer_norm_le_of_finite_corr_and_leading_overlap S hβ E v (centeredMark S E f hf)
    hCenter hη hb hOverlap (k-1) _ hv
  rwa [show k - 1 + 1 = k by omega]

/-- A purity-corrected first lower read and later upper read certify the
full centered transfer norm given a cap on the second excited rate. -/
theorem transfer_norm_le_of_two_periodic_reads_and_second_ratio
    (hmean : IsVacOrthoObs (groundStateMeasure E) f)
    (hNorm : ‖centeredMark S E f hf‖ = 1)
    (hp0 : Function.Injective S.p0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B) {Q R k : ℕ}
    [NeZero Q] [NeZero (2 * Q)] [NeZero R] (hQ : 2 ≤ Q)
    (hk : 1 ≤ k) (hfit : k + Q ≤ R) {p b c L : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (hc : 0 ≤ c) (hcb : c < b) (hcL : c < L)
    (hLag : b < (k : ℝ)*(b-c))
    (hSecond : physEigenval S hβ 2 / E.r0 ≤ c)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2 * Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (hEarly : L ≤ periodicObservation S β f R ⟨1, by omega⟩ -
      B^2 * (purityExcitedCap p)^(((R-1 : ℕ) : ℝ)/(Q : ℝ)))
    (hLate : periodicObservation S β f R ⟨k, by omega⟩ +
      B^2 * (purityExcitedCap p)^(((R-k : ℕ) : ℝ)/(Q : ℝ)) ≤ (L-c)/(b-c) * b^k)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0) :
    ‖physTransferOpL2 S β v‖ / E.r0 ≤ b * ‖v‖ := by
  have hErr₁ := abs_periodic_sub_corr_le_of_observed_purity S E f hf hβ hmean hp0
    hB0 hB hQ (R := R) (k := 1) le_rfl (by omega) hp hp1 hpur
  have hErrₖ := abs_periodic_sub_corr_le_of_observed_purity S E f hf hβ hmean hp0
    hB0 hB hQ hk hfit hp hp1 hpur
  have hC₁ : L ≤ corr S E (centeredMark S E f hf) 1 :=
    by linarith only [hEarly, (abs_le.mp hErr₁).2]
  have hCₖ : corr S E (centeredMark S E f hf) k ≤ (L-c)/(b-c) * b^k :=
    by linarith only [hLate, (abs_le.mp hErrₖ).1]
  have hIdx : k - 1 + 1 = k := by omega
  apply transfer_norm_le_of_first_excited_ratio S hβ E v (hc.trans hcb.le) _ hv
  apply first_excited_ratio_le_of_window_moments S hβ E (centeredMark S E f hf)
    (centeredMark_orth S E f hf) hNorm hc hcb hcL hSecond (k-1) _ hC₁
  · rwa [hIdx]
  · rwa [hIdx]

include hβ in
/-- Two periodic readouts and a bare purity budget certify the
centered transfer norm. The first read charges the leading state
against the excited trace to bound the second state. -/
theorem transfer_norm_le_of_two_periodic_reads_and_purity_budget
    (hmean : IsVacOrthoObs (groundStateMeasure E) f)
    (hNorm : ‖centeredMark S E f hf‖ = 1)
    (hp0 : Function.Injective S.p0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B) {Q R k : ℕ}
    [NeZero Q] [NeZero (2 * Q)] [NeZero R] (hQ : 2 ≤ Q)
    (hk : 1 ≤ k) (hfit : k + Q ≤ R) {p b c L : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (hc : 0 ≤ c) (hcb : c < b) (hcL : c < L)
    (hLag : b < (k : ℝ)*(b-c))
    (hBudget : purityExcitedCap p ≤ L^Q + c^Q)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2 * Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (hEarly : L ≤ periodicObservation S β f R ⟨1, by omega⟩ -
      B^2 * (purityExcitedCap p)^(((R-1 : ℕ) : ℝ)/(Q : ℝ)))
    (hLate : periodicObservation S β f R ⟨k, by omega⟩ +
      B^2 * (purityExcitedCap p)^(((R-k : ℕ) : ℝ)/(Q : ℝ)) ≤ (L-c)/(b-c) * b^k)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0) :
    ‖physTransferOpL2 S β v‖ / E.r0 ≤ b * ‖v‖ := by
  have hErr₁ := abs_periodic_sub_corr_le_of_observed_purity S E f hf hβ hmean hp0
    hB0 hB hQ (R := R) (k := 1) le_rfl (by omega) hp hp1 hpur
  have hC₁ : L ≤ corr S E (centeredMark S E f hf) 1 :=
    by linarith only [hEarly, (abs_le.mp hErr₁).2]
  have hFirst := hC₁.trans (first_corr_le_first_excited_ratio S hβ E (centeredMark S E f hf)
    (centeredMark_orth S E f hf) hNorm)
  have hpur' : p ≤ allLinksZ S β (2*Q) / (allLinksZ S β Q)^2 := by
    simpa only [allLinksZ, wilsonZ_perLink_eq_full4DPeriodicWilsonPartition S _ hp0] using hpur
  have hSecond := second_ratio_le_of_observed_purity_and_first_lower S hp0 hβ E hQ
    hp hp1 (hc.trans hcL.le) hc hFirst hpur' hBudget
  exact transfer_norm_le_of_two_periodic_reads_and_second_ratio S E f hf hβ hmean hNorm
    hp0 hB0 hB hQ hk hfit hp hp1 hc hcb hcL hLag hSecond hpur hEarly hLate v hv

#print axioms transfer_norm_le_of_two_periodic_reads_and_purity_budget
#print axioms transfer_norm_le_of_two_periodic_reads_and_second_ratio
#print axioms transfer_norm_le_of_periodic_rayleigh_and_late_read
#print axioms transfer_norm_le_of_one_periodic_approximate_leading_mark
#print axioms exists_centered_leading_eigenmark
#print axioms transfer_norm_le_of_one_periodic_leading_eigenmark
#print axioms transfer_norm_le_of_periodic_leading_probe
#print axioms canonical_window_of_periodic_readouts_and_purity
#print axioms canonical_envelope_of_frequently_periodic_readouts_and_purity
#print axioms purity_padding_at_linear_period_le_geom
#print axioms visible_rate_le_of_frequently_periodic_readout_and_purity
#print axioms canonical_soft_overlap_fraction_le_of_polynomial_purity
#print axioms canonical_soft_overlap_fraction_le_of_shifted_square
#print axioms canonical_soft_overlap_fraction_le_of_periodic_purity
#print axioms canonical_soft_band_fraction_le_of_periodic_purity
#print axioms abs_periodic_sub_corr_le_of_observed_purity
#print axioms soft_band_fraction_le_of_periodic_readouts_and_purity

#print axioms corr_eq_stationaryMoment
#print axioms periodic_sub_budget_le_corr
#print axioms exists_visible_rate_gt_of_periodic_readouts
#print axioms thermalBudget_le_of_observed_purity
#print axioms exists_visible_rate_gt_of_periodic_readouts_and_purity

end MathIR.YM.SU2WilsonPeriodicKLReadout
