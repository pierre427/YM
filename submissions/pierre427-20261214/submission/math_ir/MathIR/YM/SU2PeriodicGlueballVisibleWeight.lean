import MathIR.YM.SU2FixedSlicePressureAndExcitedTraceBridge
import MathIR.YM.SU2MarkedSliceMulPeriodicTraceBridge

/-!
# Finite-period Wilson observations and visible vacuum spectral weight

The normalized marked 4D Wilson integral at a positive lag bounds the vacuum
column after an explicit nonnegative excited-trace correction. Pairing two
positive lags cancels the vacuum matrix element, even if the mark has been
centered using the periodic mean. The full vacuum-column norm is a lower bound on the same-slice endpoint,
including the vacuum column’s transfer-null-space component.

A positive measurement margin certifies visible nonvacuum weight above a
transfer threshold on the actual physical eigenbasis.
-/

set_option autoImplicit false

open MeasureTheory
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2FixedSlicePressureAndExcitedTrace
open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.BridgeTwoPeriodicFirstDifference (coef fd fd_nonpos perNum_eq_tsum_pair)

namespace MathIR.YM.SU2PeriodicGlueballVisibleWeight

noncomputable section

variable (S : SpatialSlice)

/-- Raw same-mark Wilson two-point function on the full periodic lattice.
A constant shift of the mark is allowed before taking this expectation. -/
def periodicObservation (β : ℝ) (f : BoundedMeasurableObs (SpatialConfig S))
    (R : ℕ) [NeZero R] (t : Fin R) : ℝ :=
  full4DMarkedPeriodicWilsonIntegral S β f R t / full4DPeriodicWilsonPartition S β R

/-- The zero-lag Wilson observation is bounded by the squared uniform mark bound. -/
theorem periodicObservation_zero_le (β : ℝ) (f : BoundedMeasurableObs (SpatialConfig S))
    {B : ℝ} (hB : ∀ U, |f U| ≤ B) (R : ℕ) [NeZero R] :
    periodicObservation S β f R 0 ≤ B ^ 2 := by
  let weight := fun p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R =>
    Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2)
  have hw : Integrable weight (full4DPeriodicHaar S R) := by
    have h := (measurePreserving_temporalGaugeMap S R).integrable_comp_of_integrable
      (integrable_exp_seamGaugePeriodicAction S β R)
    simpa only [weight, Function.comp_def, temporalGaugeMap, full4DPeriodicWilsonAction_eq_seamGaugePeriodicAction]
      using h
  unfold periodicObservation
  apply (div_le_iff₀ (full4DPeriodicWilsonPartition_pos S β R)).mpr
  change (∫ p, f (p.1 0) * f (p.1 0) * weight p ∂full4DPeriodicHaar S R) ≤
    B ^ 2 * ∫ p, weight p ∂full4DPeriodicHaar S R
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => ?_)
    (hw.const_mul _) (Filter.Eventually.of_forall fun p => ?_)
  · exact mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
  · change f (p.1 0) * f (p.1 0) * weight p ≤ B ^ 2 * weight p
    rw [← sq, ← sq_abs (f (p.1 0))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hB _) 2)
      (Real.exp_pos _).le

/-- A volume- and coupling-explicit upper bound on the positive excited part of
the normalized unmarked trace, using the known fixed-slice Doeblin estimate. -/
def excitedTraceBudget (β : ℝ) (n : ℕ) : ℝ :=
  (1 - Real.exp (-sliceVolumeCouplingExponent S β)) ^ (n - 2) *
    (Real.exp (sliceVolumeCouplingExponent S β) - 1)

/-- Vacuum-column weight of positive excited eigenvalues with normalized
(t)-step transfer value strictly above `ρ`. -/
def visibleWeight {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    (t : ℕ) (ρ : ℝ) : ℝ :=
  ∑' j : physPosIdx S hβ,
    if j ≠ physZeroIdx S hβ E ∧
        ρ < Real.exp (-((t : ℝ) * physExcitationEnergy S hβ E j)) then
      sliceMulWeights S hβ f hf j (physZeroIdx S hβ E)
    else 0

private theorem excitedTrace_le_budget {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    excZ (physExcitationEnergy S hβ E) (n : ℝ) (physZeroIdx S hβ E) ≤
      excitedTraceBudget S β n := by
  rw [(physExcZ_eq_normalized_seamGauge_sub_one S hβ E n hn).1]
  exact (physExcZ_le_explicit_volume_coupling S hβ E n hn).2

theorem scaled_periodic_eq_perNum {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {R t : ℕ} [NeZero R] (ht : 1 ≤ t)
    (htR : t ≤ R - 1) :
    Zth (physExcitationEnergy S hβ E) (R : ℝ) * periodicObservation S β f R ⟨t, by omega⟩ =
      perNum (physExcitationEnergy S hβ E) (sliceMulWeights S hβ f hf) (R : ℝ) (t : ℝ) := by
  have hnum := full4DMarkedPeriodicWilsonIntegral_div_r0_eq_perNum S hβ E f hf ht htR
  have hden := physZth_eq_normalized_seamGauge S hβ E R (by omega : 2 ≤ R)
  have hZpos := lt_of_lt_of_le zero_lt_one hden.2.2
  unfold periodicObservation
  rw [full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral,
    hden.2.1, ← hnum]
  have hr0 : E.r0 ^ R ≠ 0 := (pow_pos E.r0_pos R).ne'
  have hz : seamGaugeProjectedCyclicKernelIntegral S β R ≠ 0 := by
    rw [hden.2.1] at hZpos
    exact (div_pos_iff_of_pos_right (pow_pos E.r0_pos R)).mp hZpos |>.ne'
  field_simp

/-- The periodic numerator exceeds its vacuum column by a nonnegative amount
bounded by the excited trace over the unmarked leg. -/
theorem vacuum_le_scaled_periodic_le_vacuum_add_budget {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    {R t : ℕ} [NeZero R] (ht : 1 ≤ t) (hlegs : t + 2 ≤ R) :
    let energies := physExcitationEnergy S hβ E
    let w := sliceMulWeights S hβ f hf
    let i₀ := physZeroIdx S hβ E
    vac energies w (t : ℝ) i₀ ≤
      Zth energies (R : ℝ) * periodicObservation S β f R ⟨t, by omega⟩ ∧
    Zth energies (R : ℝ) * periodicObservation S β f R ⟨t, by omega⟩ ≤
      vac energies w (t : ℝ) i₀ + B ^ 2 * excitedTraceBudget S β (R - t) := by
  classical
  intro energies w i₀
  have hE : ∀ i, 0 ≤ energies i := physExcitationEnergy_nonneg S hβ E
  have hEZ : energies i₀ = 0 := physExcitationEnergy_zero S hβ E
  have hw : ∀ j i, 0 ≤ w j i := sliceMulWeights_nonneg S hβ f hf
  have hcol : ∀ i, Summable fun j => w j i := fun i =>
    (physTransferOpL2_endpoint_parseval_split S hβ
      (sliceMulPhysOp S f hf (physEigenvec S hβ i.1))).1
  have hBcol : ∀ i, col w i ≤ B ^ 2 := fun i =>
    (sliceMulWeights_col_le S hβ f hf hB0 hB i).2
  have hRt : 2 ≤ R - t := by omega
  letI : NeZero (R - t) := ⟨by omega⟩
  have hcast : ((R - t : ℕ) : ℝ) = (R : ℝ) - (t : ℝ) :=
    Nat.cast_sub (by omega : t ≤ R)
  have htherm := (physZth_eq_normalized_seamGauge S hβ E (R - t) hRt).1
  change Summable (fun i => Real.exp (-(((R - t : ℕ) : ℝ) * energies i))) at htherm
  rw [hcast] at htherm
  have hterm : ∀ i, inner energies w (t : ℝ) i ≤ B ^ 2 := fun i =>
    (inner_le_col hE hw hcol (Nat.cast_nonneg t) i).trans (hBcol i)
  have hs : Summable (fun i : physPosIdx S hβ =>
      Real.exp (-(((R : ℝ) - (t : ℝ)) * energies i)) * inner energies w (t : ℝ) i) :=
    (htherm.mul_right (B ^ 2)).of_nonneg_of_le
      (fun i => mul_nonneg (Real.exp_pos _).le (inner_nonneg hw _ i))
      (fun i => mul_le_mul_of_nonneg_left (hterm i) (Real.exp_pos _).le)
  have hsplit := perNum_eq_vac_add_exc i₀ hEZ hs
  have hX : excNum energies w (R : ℝ) (t : ℝ) i₀ ≤
      B ^ 2 * excZ energies ((R : ℝ) - (t : ℝ)) i₀ := by
    unfold excNum excZ
    rw [← tsum_mul_left]
    have hxs : Summable (fun i => if i = i₀ then 0 else
        Real.exp (-(((R : ℝ) - (t : ℝ)) * energies i)) * inner energies w (t : ℝ) i) := by
      refine hs.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
      · split_ifs
        · exact le_rfl
        · exact mul_nonneg (Real.exp_pos _).le (inner_nonneg hw _ i)
      · split_ifs
        · exact mul_nonneg (Real.exp_pos _).le (inner_nonneg hw _ i)
        · exact le_rfl
    have hzs : Summable (fun i => B ^ 2 * if i = i₀ then 0 else
        Real.exp (-(((R : ℝ) - (t : ℝ)) * energies i))) := by
      refine (htherm.mul_left (B ^ 2)).of_nonneg_of_le (fun i => ?_) (fun i => ?_)
      · split_ifs <;> positivity
      · split_ifs
        · simpa using mul_nonneg (sq_nonneg B) (Real.exp_pos _).le
        · rfl
    refine hxs.tsum_le_tsum (fun i => ?_) hzs
    split_ifs
    · rw [mul_zero]
    · exact (mul_le_mul_of_nonneg_left (hterm i) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hscaled := scaled_periodic_eq_perNum S hβ E f hf ht (by omega : t ≤ R - 1)
  change _ ≤ Zth energies _ * periodicObservation S β f R _ ∧
    Zth energies _ * periodicObservation S β f R _ ≤ _
  rw [hscaled, hsplit]
  refine ⟨le_add_of_nonneg_right (excNum_nonneg hw _ _ _), ?_⟩
  rw [← hcast] at hX
  exact add_le_add_right (hX.trans (mul_le_mul_of_nonneg_left
    (excitedTrace_le_budget S hβ E (R - t) hRt) (sq_nonneg B))) _

/-- The same-slice endpoint bounds the full vacuum-column norm, including
components with transfer eigenvalue zero. -/
theorem vacuumNormSq_le_scaled_periodic_zero {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    ‖sliceMulPhysOp S f hf (physEigenvec S hβ 0)‖ ^ 2 ≤
      Zth (physExcitationEnergy S hβ E) (R : ℝ) * periodicObservation S β f R 0 := by
  let energies := physExcitationEnergy S hβ E
  let i₀ := physZeroIdx S hβ E
  let M := sliceMulPhysOp S f hf
  have hz := physZth_eq_normalized_seamGauge S hβ E R hR
  have hZpos := lt_of_lt_of_le zero_lt_one hz.2.2
  have he := markedSeamEndpointKernelIntegral_div_r0_eq_perNum_add_ker S hβ E f hf hB0 hB R hR
  have hs : Summable (fun i : physPosIdx S hβ =>
      Real.exp (-((R : ℝ) * energies i)) * ‖M (physEigenvec S hβ i.1)‖ ^ 2) := by
    refine (hz.1.mul_right (B ^ 2)).of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hm := sliceMulPhysOp_norm_le S f hf hB0 hB (physEigenvec S hβ i.1)
    rw [(physTransferOpL2_spectral S hβ).2.2.2.2.1.1 i, mul_one] at hm
    exact pow_le_pow_left₀ (norm_nonneg _) hm 2
  have hterm := hs.le_tsum i₀ (fun _ _ => by positivity)
  have hz0 : energies i₀ = 0 := physExcitationEnergy_zero S hβ E
  change Real.exp (-((R : ℝ) * energies i₀)) * ‖M (physEigenvec S hβ 0)‖ ^ 2 ≤ _ at hterm
  rw [hz0, mul_zero, neg_zero, Real.exp_zero, one_mul] at hterm
  have hscaled : Zth energies (R : ℝ) * periodicObservation S β f R 0 =
      markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R := by
    change Zth (physExcitationEnergy S hβ E) (R : ℝ) * periodicObservation S β f R 0 = _
    unfold periodicObservation
    rw [full4DMarkedPeriodicWilsonIntegral_zero_eq_endpoint S β f hf R hR,
      full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral, hz.2.1]
    have hr0 : E.r0 ^ R ≠ 0 := (pow_pos E.r0_pos R).ne'
    have hZ : seamGaugeProjectedCyclicKernelIntegral S β R ≠ 0 := by
      rw [hz.2.1] at hZpos
      exact (div_pos_iff_of_pos_right (pow_pos E.r0_pos R)).mp hZpos |>.ne'
    field_simp
  rw [hscaled, he.1]
  exact hterm

/-- A positive finite-period lag difference certifies a transition between
distinct physical excitation levels on the same marked Wilson ensemble.
The initial state of the transition can itself be excited. -/
theorem exists_thermal_transition_of_periodic_difference {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {R t s : ℕ} [NeZero R]
    (ht : 1 ≤ t) (hlegs : t + s ≤ R - 1)
    (hobs : periodicObservation S β f R ⟨t + s, by omega⟩ <
      periodicObservation S β f R ⟨t, by omega⟩) :
    ∃ i j : physPosIdx S hβ,
      physExcitationEnergy S hβ E i < physExcitationEnergy S hβ E j ∧
      0 < sliceMulWeights S hβ f hf j i := by
  classical
  have hR : 2 ≤ R := by omega
  let energies := physExcitationEnergy S hβ E
  let w := sliceMulWeights S hβ f hf
  let c := coef energies w (R : ℝ)
  let ω := MathIR.YM.BridgeTwoPeriodicFirstDifference.omega energies
  have toRealBound (u : ℕ) (hu : u ≤ R - 1) : (u : ℝ) ≤ (R : ℝ) - 1 := by
    have hc : (u : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by exact_mod_cast hu
    simpa only [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one] using hc
  have hsum1 : Summable (fun p => c p * Real.exp (-((t : ℝ) * ω p))) :=
    sliceMul_df_summable_interior S hβ E f hf hR
      (by exact_mod_cast ht) (toRealBound t (by omega))
  have hsum2 : Summable (fun p => c p * Real.exp (-(((t + s : ℕ) : ℝ) * ω p))) :=
    sliceMul_df_summable_interior S hβ E f hf hR
      (by exact_mod_cast (show 1 ≤ t + s by omega)) (toRealBound (t + s) hlegs)
  have hpos := lt_of_lt_of_le zero_lt_one (physZth_eq_normalized_seamGauge S hβ E R hR).2.2
  have hdiff := mul_lt_mul_of_pos_left hobs hpos
  rw [scaled_periodic_eq_perNum S hβ E f hf ht (by omega : t ≤ R - 1),
    scaled_periodic_eq_perNum S hβ E f hf (by omega : 1 ≤ t + s) hlegs,
    perNum_eq_tsum_pair energies w hsum1, perNum_eq_tsum_pair energies w hsum2,
    ← sub_pos, ← hsum1.tsum_sub hsum2] at hdiff
  by_contra! h
  apply (not_le_of_gt hdiff)
  refine tsum_nonpos fun p => ?_
  change c p * Real.exp (-((t : ℝ) * ω p)) - c p * Real.exp (-(((t + s : ℕ) : ℝ) * ω p)) ≤ 0
  rw [← mul_sub, Nat.cast_add]
  change c p * fd (t : ℝ) (s : ℝ) (ω p) ≤ 0
  have hw := sliceMulWeights_nonneg S hβ f hf p.2 p.1
  by_cases hω : 0 < ω p
  · have horder : energies p.1 < energies p.2 := sub_pos.mp hω
    have hz : w p.2 p.1 = 0 := le_antisymm (h p.1 p.2 horder) hw
    simp [c, coef, hz]
  · exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.exp_pos _).le hw)
      (fd_nonpos (Nat.cast_nonneg s) (le_of_not_gt hω))

/-- Quantitative visible-weight bound from two positive lags and a same-slice
measurement. The spectral null space can contribute to the same-slice
measurement but cannot contribute to the two-lag difference. -/
theorem periodic_difference_le_visible_weight {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    {R t s : ℕ} [NeZero R] (ht : 1 ≤ t) (hlegs : t + s + 2 ≤ R)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
    Z * (periodicObservation S β f R ⟨t, by omega⟩ -
        periodicObservation S β f R ⟨t + s, by omega⟩ -
        ρ * periodicObservation S β f R 0) ≤
      B ^ 2 * excitedTraceBudget S β (R - t) + (1 - ρ) * visibleWeight S hβ E f hf t ρ := by
  classical
  intro Z
  let energies := physExcitationEnergy S hβ E
  let w := sliceMulWeights S hβ f hf
  let i₀ := physZeroIdx S hβ E
  let M := sliceMulPhysOp S f hf
  let cut := fun j : physPosIdx S hβ =>
    if j ≠ i₀ ∧ ρ < Real.exp (-((t : ℝ) * energies j)) then w j i₀ else 0
  have hEZ : energies i₀ = 0 := physExcitationEnergy_zero S hβ E
  have hE : ∀ i, 0 ≤ energies i := physExcitationEnergy_nonneg S hβ E
  have hw : ∀ j i, 0 ≤ w j i := sliceMulWeights_nonneg S hβ f hf
  have hcol : ∀ i, Summable fun j => w j i := fun i =>
    (physTransferOpL2_endpoint_parseval_split S hβ (M (physEigenvec S hβ i.1))).1
  have hcut : Summable cut := (hcol i₀).of_nonneg_of_le
    (fun j => by dsimp only [cut]; split_ifs <;> [exact hw _ _; exact le_rfl])
    (fun j => by dsimp only [cut]; split_ifs <;> [exact le_rfl; exact hw _ _])
  have hsum1 := summable_inner_terms hE hw hcol (Nat.cast_nonneg t) i₀
  have hsum2 := summable_inner_terms hE hw hcol (Nat.cast_nonneg (t + s)) i₀
  have hspectral : vac energies w (t : ℝ) i₀ - vac energies w ((t + s : ℕ) : ℝ) i₀ ≤
      ρ * ‖M (physEigenvec S hβ 0)‖ ^ 2 + (1 - ρ) * visibleWeight S hβ E f hf t ρ := by
    unfold vac BridgeTwoMarkedThermalToVacuum.inner
    rw [← hsum1.tsum_sub hsum2]
    calc
      _ ≤ (∑' j, (ρ * w j i₀ + (1 - ρ) * cut j)) := by
        refine (hsum1.sub hsum2).tsum_le_tsum (fun j => ?_)
          ((hcol i₀).mul_left ρ |>.add (hcut.mul_left (1 - ρ)))
        have hlate := mul_nonneg (Real.exp_pos (-(((t + s : ℕ) : ℝ) * energies j))).le (hw j i₀)
        by_cases hj : j = i₀
        · subst j
          simp [cut, hEZ, mul_nonneg hρ0 (hw i₀ i₀)]
        · dsimp only [cut]
          split_ifs with h
          · have hle : Real.exp (-((t : ℝ) * energies j)) * w j i₀ ≤ 1 * w j i₀ :=
              mul_le_mul_of_nonneg_right
                (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (hE j))))
                (hw j i₀)
            linarith
          · have hle : Real.exp (-((t : ℝ) * energies j)) * w j i₀ ≤ ρ * w j i₀ :=
              mul_le_mul_of_nonneg_right (le_of_not_gt (fun hlt => h ⟨hj, hlt⟩)) (hw j i₀)
            linarith
      _ = ρ * col w i₀ + (1 - ρ) * visibleWeight S hβ E f hf t ρ := by
        rw [Summable.tsum_add ((hcol i₀).mul_left ρ) (hcut.mul_left (1 - ρ)),
          tsum_mul_left, tsum_mul_left]
        rfl
      _ ≤ _ := by
        exact add_le_add_left
          (mul_le_mul_of_nonneg_left (sliceMulWeights_col_le S hβ f hf hB0 hB i₀).1 hρ0) _
  have hperiod1 :=
    (vacuum_le_scaled_periodic_le_vacuum_add_budget S hβ E f hf hB0 hB ht
      (by omega : t + 2 ≤ R)).2
  have hperiod2 :=
    (vacuum_le_scaled_periodic_le_vacuum_add_budget S hβ E f hf hB0 hB
      (by omega : 1 ≤ t + s) hlegs).1
  have hperiod0 := vacuumNormSq_le_scaled_periodic_zero S hβ E f hf hB0 hB R (by omega)
  have hperiod0' := mul_le_mul_of_nonneg_left hperiod0 hρ0
  change Z * periodicObservation S β f R ⟨t, by omega⟩ ≤
    vac energies w (t : ℝ) i₀ + B ^ 2 * excitedTraceBudget S β (R - t) at hperiod1
  change vac energies w ((t + s : ℕ) : ℝ) i₀ ≤
    Z * periodicObservation S β f R ⟨t + s, by omega⟩ at hperiod2
  change ρ * ‖M (physEigenvec S hβ 0)‖ ^ 2 ≤
    ρ * (Z * periodicObservation S β f R 0) at hperiod0'
  linarith only [hspectral, hperiod0', hperiod1, hperiod2]

/-- A strict finite-period margin witnesses an actual positive excited
eigenvalue with nonzero vacuum overlap and (e^{-tE_j}>ρ). The input can
use the same-slice variance of a mark shifted by its periodic mean. -/
theorem exists_visible_mode_of_periodic_difference {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    {R t s : ℕ} [NeZero R] (ht : 1 ≤ t) (hlegs : t + s + 2 ≤ R)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hmargin : B ^ 2 * excitedTraceBudget S β (R - t) <
      Zth (physExcitationEnergy S hβ E) (R : ℝ) *
        (periodicObservation S β f R ⟨t, by omega⟩ -
          periodicObservation S β f R ⟨t + s, by omega⟩ -
          ρ * periodicObservation S β f R 0)) :
    ∃ j : physPosIdx S hβ, j ≠ physZeroIdx S hβ E ∧
      0 < sliceMulWeights S hβ f hf j (physZeroIdx S hβ E) ∧
      ρ < Real.exp (-((t : ℝ) * physExcitationEnergy S hβ E j)) := by
  classical
  have hbound := periodic_difference_le_visible_weight S hβ E f hf hB0 hB ht hlegs hρ0
  have hp : 0 < visibleWeight S hβ E f hf t ρ := by
    have hp' : 0 < (1 - ρ) * visibleWeight S hβ E f hf t ρ := by linarith
    exact pos_of_mul_pos_right hp' (sub_nonneg.mpr hρ1)
  by_contra! h
  apply hp.not_ge
  unfold visibleWeight
  exact tsum_nonpos fun j => by
    split_ifs with hj
    · exact le_of_not_gt (fun hw => (not_lt_of_ge (h j hj.1 hw)) hj.2)
    · exact le_rfl

end

end MathIR.YM.SU2PeriodicGlueballVisibleWeight

#print axioms MathIR.YM.SU2PeriodicGlueballVisibleWeight.vacuum_le_scaled_periodic_le_vacuum_add_budget
#print axioms MathIR.YM.SU2PeriodicGlueballVisibleWeight.vacuumNormSq_le_scaled_periodic_zero

#print axioms MathIR.YM.SU2PeriodicGlueballVisibleWeight.periodic_difference_le_visible_weight
#print axioms MathIR.YM.SU2PeriodicGlueballVisibleWeight.exists_visible_mode_of_periodic_difference

#print axioms MathIR.YM.SU2PeriodicGlueballVisibleWeight.exists_thermal_transition_of_periodic_difference

#print axioms MathIR.YM.SU2PeriodicGlueballVisibleWeight.periodicObservation_zero_le
