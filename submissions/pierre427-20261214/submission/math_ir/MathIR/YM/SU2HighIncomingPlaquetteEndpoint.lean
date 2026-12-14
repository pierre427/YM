import MathIR.YM.SU2LowIncomingPlaquetteRows
import MathIR.YM.SU2PeriodicGlueballVisibleWeight

/-!
# Original-period endpoint control of signed Wilson thermal rows

The decay factor for a positive signed transition is a power of its
outgoing-to-incoming transfer ratio. Its incoming Boltzmann weight keeps
the full original period, so a selected positive block is bounded by
the exact same-period one-point square. The result makes no pressure
comparison with a shortened period.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open MeasureTheory
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PeriodicGlueballVacuumWindow
open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.SU2LowIncomingPlaquetteRows
open MathIR.YM.SU2CenteredPlaquetteHankel
open MathIR.YM.SU2PeriodicBarePlaquetteTransition
open MathIR.YM.WilsonTimeMomentCertificate

namespace MathIR.YM.SU2HighIncomingPlaquetteEndpoint

noncomputable section

variable {S : SpatialSlice} {β : ℝ}
local notation "Obs" => BoundedMeasurableObs (SpatialConfig S)

/-- The physical positive signed transition sum with an arbitrary choice
of incoming rows, normalized by the original Wilson period. -/
def selectedPositiveIncrement (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : Obs) (hf : IsGaugeInvariantObs S f)
    (P : physPosIdx S hβ → Prop) [DecidablePred P] (R k s : ℕ) : ℝ :=
  let ρ := transferValue S hβ E
  (∑' i : physPosIdx S hβ, if P i then ρ i^R *
    (∑' j : physPosIdx S hβ, if ρ j < ρ i then
      let r := ρ j/ρ i
      r^k * (1-r^s) * sliceMulWeights S hβ f hf j i else 0) else 0) /
    Zth (physExcitationEnergy S hβ E) (R : ℝ)

/-- Retain the drop over the (k+1) smoothing steps in the forward-increment bound. -/
theorem ratio_smoothing_le_periodDrop {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (k s : ℕ) :
    r^k * (1-r^s) ≤ ((s : ℝ) / ((k : ℝ)+1)) * (1-r^(k+1)) := by
  have hs : 1-r^s ≤ (s : ℝ)*(1-r) := by
    rw [← geom_sum_mul_neg]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h1)
    simpa using Finset.sum_le_sum fun a (_ : a ∈ Finset.range s) => pow_le_one₀ h0 h1 (n := a)
  have hk : ((k : ℝ)+1)*r^k ≤ ∑ i ∈ Finset.range (k+1), r^i := by
    simpa using Finset.sum_le_sum fun i (hi : i ∈ Finset.range (k+1)) =>
      pow_le_pow_of_le_one h0 h1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have h := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr h1)
  rw [geom_sum_mul_neg] at h
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ r^k*((s : ℝ)*(1-r))*((k : ℝ)+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (pow_nonneg h0 _)) (by positivity)
    _ = (s : ℝ)*(((k : ℝ)+1)*r^k*(1-r)) := by ring
    _ ≤ (s : ℝ)*(1-r^(k+1)) := mul_le_mul_of_nonneg_left h (by positivity)

/-- A bounded spectral ratio loses at most `s / (k + 1)` over a forward increment. -/
theorem ratio_smoothing {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (k s : ℕ) :
    r^k * (1-r^s) ≤ (s : ℝ) / ((k : ℝ)+1) :=
  (ratio_smoothing_le_periodDrop h0 h1 k s).trans
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ (pow_nonneg h0 _)))

/-- A positive smoothing buffer improves the directional retention coefficient
to the exponential envelope, which is asymptotically sharp for unit stride. -/
theorem ratio_smoothing_le_exp {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    {k : ℕ} (hk : 0 < k) (s : ℕ) :
    r^k * (1-r^s) ≤ (s : ℝ) / (Real.exp 1 * (k : ℝ)) := by
  let t := (k : ℝ) * (1-r)
  have hs : 1-r^s ≤ (s : ℝ)*(1-r) := by
    rw [← geom_sum_mul_neg]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h1)
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.range s) =>
      pow_le_one₀ h0 h1 (n := i)
  have hr : r ≤ Real.exp (-(1-r)) := by
    simpa using Real.one_sub_le_exp_neg (1-r)
  have hp : r^k ≤ Real.exp (-t) := by
    calc
      _ ≤ (Real.exp (-(1-r)))^k := pow_le_pow_left₀ h0 hr k
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; dsimp [t]; ring
  have ht : t ≤ Real.exp (t-1) := by linarith [Real.add_one_le_exp (t-1)]
  have hmax : Real.exp (-t) * t ≤ Real.exp (-1) := by
    calc
      _ ≤ Real.exp (-t) * Real.exp (t-1) :=
        mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, show -t+(t-1) = -1 by ring]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  calc
    _ ≤ Real.exp (-t) * ((s : ℝ)*(1-r)) :=
      mul_le_mul hp hs (sub_nonneg.mpr (pow_le_one₀ h0 h1)) (Real.exp_pos _).le
    _ = ((s : ℝ)/(k : ℝ)) * (Real.exp (-t)*t) := by
      dsimp [t]
      field_simp [hk'.ne']
    _ ≤ ((s : ℝ)/(k : ℝ))*Real.exp (-1) := by gcongr
    _ = _ := by rw [Real.exp_neg]; ring

#print axioms ratio_smoothing_le_exp

/-- On the original Wilson period, the positive rows of an affine mark
are charged to the zero-separation observation of the unshifted mark.
The estimate uses the actual endpoint expression with its kernel-space
correction. The uniform lag factor is entirely from directional signs. -/
theorem selectedPositiveIncrement_le_endpoint
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (f g : Obs)
    (hf : IsGaugeInvariantObs S f) (hg : IsGaugeInvariantObs S g)
    {b c : ℝ} (hfg : ∀ U, f U = b * g U + c)
    (P : physPosIdx S hβ → Prop) [DecidablePred P]
    (R k s : ℕ) [NeZero R] (hR : 2 ≤ R) :
    selectedPositiveIncrement hβ E f hf P R k s ≤
      ((s : ℝ)/((k : ℝ)+1)) * b^2 * periodicObservation S β g R 0 := by
  let ρ := transferValue S hβ E
  let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
  let W (i j : physPosIdx S hβ) := sliceMulWeights S hβ g hg j i
  let A := ((s : ℝ)/((k : ℝ)+1))*b^2
  let v (i : physPosIdx S hβ) := sliceMulPhysOp S g hg (physEigenvec S hβ i.1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hρ (i : physPosIdx S hβ) : 0 < ρ i := by
    change 0 < transferValue S hβ E i
    rw [transferValue_eq_ratio]
    exact div_pos i.2 E.r0_pos
  obtain ⟨B, hB⟩ := g.bounded'
  have hB0 := (abs_nonneg (g (fun _ => 1))).trans (hB _)
  let row (i j : physPosIdx S hβ) := if ρ j < ρ i then
    (ρ j/ρ i)^k*(1-(ρ j/ρ i)^s)*sliceMulWeights S hβ f hf j i else 0
  have hrow (i j : physPosIdx S hβ) : 0 ≤ row i j ∧ row i j ≤ A * W i j := by
    by_cases hj : ρ j < ρ i
    · have hi : j ≠ i := fun h => hj.ne (congrArg ρ h)
      have hratio0 : 0 ≤ ρ j/ρ i := div_nonneg (hρ j).le (hρ i).le
      have hratio1 : ρ j/ρ i ≤ 1 := (div_le_one (hρ i)).mpr hj.le
      have hw : 0 ≤ W i j := sliceMulWeights_nonneg S hβ g hg j i
      rw [show row i j = (ρ j/ρ i)^k * (1-(ρ j/ρ i)^s) * (b^2 * W i j) by
        dsimp only [row, W]
        rw [if_pos hj, sliceMulWeights_eq_of_affine_offDiag hβ f g hf hg hfg hi]]
      constructor
      · exact mul_nonneg (mul_nonneg (pow_nonneg hratio0 _) (sub_nonneg.mpr (pow_le_one₀ hratio0 hratio1)))
          (mul_nonneg (sq_nonneg _) hw)
      · calc
          _ ≤ ((s : ℝ)/((k : ℝ)+1))*(b^2*W i j) :=
            mul_le_mul_of_nonneg_right (ratio_smoothing hratio0 hratio1 k s) (mul_nonneg (sq_nonneg b) hw)
          _ = _ := by dsimp only [A]; ring
    · simp only [row, if_neg hj, le_rfl, true_and]
      exact mul_nonneg hA (sliceMulWeights_nonneg S hβ g hg j i)
  have hsumW (i : physPosIdx S hβ) : Summable (W i) := by
    have h := (physTransferOpL2_spectral S hβ).2.2.2.2.1.inner_products_summable (v i)
    refine h.congr fun j => ?_
    change ‖(⟪physEigenvec S hβ j.1,v i⟫ : ℝ)‖^2 = ⟪physEigenvec S hβ j.1,v i⟫^2
    rw [Real.norm_eq_abs, sq_abs]
  have hsumRow (i : physPosIdx S hβ) : (∑' j, row i j) ≤ A * ‖v i‖^2 := by
    have hs := ((hsumW i).mul_left A).of_nonneg_of_le (fun j => (hrow i j).1) (fun j => (hrow i j).2)
    have h := hs.tsum_le_tsum (fun j => (hrow i j).2) ((hsumW i).mul_left A)
    rw [tsum_mul_left] at h
    exact h.trans (mul_le_mul_of_nonneg_left (sliceMulWeights_col_le S hβ g hg hB0 hB i).1 hA)
  have hz := physZth_eq_normalized_seamGauge S hβ E R hR
  have hZpos : 0 < Z := zero_lt_one.trans_le hz.2.2
  have hsρ := hz.1.congr fun i => (transferValue_pow S hβ E i R).symm
  have hv (i : physPosIdx S hβ) : ‖v i‖ ≤ B := by
    have h := sliceMulPhysOp_norm_le S g hg hB0 hB (physEigenvec S hβ i.1)
    rwa [(physTransferOpL2_spectral S hβ).2.2.2.2.1.1 i, mul_one] at h
  have hsv : Summable (fun i : physPosIdx S hβ => ρ i^R * ‖v i‖^2) :=
    (hsρ.mul_right (B^2)).of_nonneg_of_le
      (fun i => mul_nonneg (pow_nonneg (hρ i).le _) (sq_nonneg _)) (fun i =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv i) 2)
        (pow_nonneg (hρ i).le _))
  let charge (i : physPosIdx S hβ) := if P i then ρ i^R * (∑' j, row i j) else 0
  have hcharge (i : physPosIdx S hβ) : 0 ≤ charge i ∧ charge i ≤ A * (ρ i^R * ‖v i‖^2) := by
    by_cases hi : P i
    · rw [show charge i = ρ i^R * ∑' j, row i j by simp [charge, hi]]
      refine ⟨mul_nonneg (pow_nonneg (hρ i).le _) (tsum_nonneg fun j => (hrow i j).1), ?_⟩
      calc _ ≤ ρ i^R * (A*‖v i‖^2) := mul_le_mul_of_nonneg_left (hsumRow i) (pow_nonneg (hρ i).le _)
           _ = _ := by ring
    · simp only [charge, if_neg hi, le_rfl, true_and]
      exact mul_nonneg hA (mul_nonneg (pow_nonneg (hρ i).le _) (sq_nonneg _))
  have hsum := (hsv.mul_left A).of_nonneg_of_le (fun i => (hcharge i).1) (fun i => (hcharge i).2)
  have hc := hsum.tsum_le_tsum (fun i => (hcharge i).2) (hsv.mul_left A)
  rw [tsum_mul_left] at hc
  have hEnd := (markedSeamEndpointKernelIntegral_div_r0_eq_perNum_add_ker S hβ E g hg hB0 hB R hR).1
  simp_rw [← transferValue_pow] at hEnd
  have hnorm : markedSeamEndpointKernelIntegral S β g R / E.r0^R =
      Z * periodicObservation S β g R 0 := by
    have hden : 0 < seamGaugeProjectedCyclicKernelIntegral S β R := by
      have hh := hZpos
      change 0 < Zth (physExcitationEnergy S hβ E) (R : ℝ) at hh
      rw [hz.2.1] at hh
      exact (div_pos_iff_of_pos_right (pow_pos E.r0_pos R)).mp hh
    unfold periodicObservation
    rw [full4DMarkedPeriodicWilsonIntegral_zero_eq_endpoint S β g hg R hR,
      full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral]
    dsimp only [Z]
    rw [hz.2.1]
    field_simp [E.r0_pos.ne', hden.ne']
  rw [hEnd] at hnorm
  change (∑' i, charge i) / Z ≤ A * _
  apply (div_le_iff₀ hZpos).mpr
  calc
    _ ≤ A * ∑' i, ρ i^R*‖v i‖^2 := hc
    _ = _ := by
      change A * (∑' i, transferValue S hβ E i^R *
        ‖sliceMulPhysOp S g hg (physEigenvec S hβ i.1)‖^2) = _
      rw [hnorm]
      ring

/-- The positive signed high incoming block of the stationary centered
spatial plaquette. The vacuum is excluded and the effective eigenenergy
cut is imposed on the original transfer. -/
def centeredPlaquetteHighIncrement (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (p : S.Plaq) (R k s : ℕ) (θ : ℝ) : ℝ := by
  classical
  exact selectedPositiveIncrement hβ E (centeredBarePlaquetteDefect E p)
    (by simpa using centeredBarePlaquetteDefect_gaugeInvariant E p 1)
    (fun i => i ≠ physZeroIdx S hβ E ∧ transferValue S hβ E i < θ) R k s

/-- A cutoff-independent bound, on the actual rectangular Wilson cylinder,
for the positive high incoming part of the centered bare plaquette. -/
theorem centeredPlaquetteHighIncrement_le_originalEndpoint
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (p : S.Plaq)
    (R k s : ℕ) [NeZero R] (hR : 2 ≤ R) (θ : ℝ) :
    centeredPlaquetteHighIncrement hβ E p R k s θ ≤
      ((s : ℝ)/((k : ℝ)+1))*periodicObservation S β (barePlaquetteDefect p) R 0 := by
  classical
  unfold centeredPlaquetteHighIncrement
  let d := barePlaquetteDefect p
  let c := -(∫ U, d U ∂groundStateMeasure E)
  have hfg (U : SpatialConfig S) : centeredBarePlaquetteDefect E p U = (1 : ℝ)*d U + c := by
    change d U - (∫ V, d V ∂groundStateMeasure E)*1 = _
    ring
  have h := selectedPositiveIncrement_le_endpoint hβ E
    (centeredBarePlaquetteDefect E p) d
    (by simpa using centeredBarePlaquetteDefect_gaugeInvariant E p 1)
    (barePlaquetteDefect_gaugeInvariant p) hfg
    (fun i => i ≠ physZeroIdx S hβ E ∧ transferValue S hβ E i < θ) R k s hR
  simpa only [one_pow, mul_one] using h

/-- Uniform bound at a physical sampling window. The pair period is the
original one, which need only be large enough to fit the chosen times. -/
theorem centeredPlaquetteHighIncrement_le_of_physicalWindow
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (p : S.Plaq)
    (R k s : ℕ) [NeZero R] (hR : 2 ≤ R) (θ : ℝ)
    {a t δ : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hfit : t ≤ a*((k : ℝ)+1)) (hs : a*(s : ℝ) ≤ δ) :
    centeredPlaquetteHighIncrement hβ E p R k s θ ≤ 4*δ/t := by
  let g := barePlaquetteDefect p
  have hg := barePlaquetteDefect_gaugeInvariant p
  have hB (U : SpatialConfig S) : |g U| ≤ 2 := by
    have h := MathIR.YM.SU2HaarWeylPushforward.halfReTr_mem_Icc (plaqHolonomy S U p)
    apply abs_le.mpr
    change -2 ≤ 1 - MathIR.YM.SU2HaarWeylPushforward.halfReTr (plaqHolonomy S U p) ∧
      1 - MathIR.YM.SU2HaarWeylPushforward.halfReTr (plaqHolonomy S U p) ≤ 2
    constructor <;> linarith [h.1,h.2]
  have hEnd := (markedSeamEndpointKernelIntegral_div_r0_eq_perNum_add_ker S hβ E g hg
    (by norm_num : (0 : ℝ) ≤ 2) hB R hR).2.2.2
  have hz : 0 < full4DPeriodicWilsonPartition S β R := full4DPeriodicWilsonPartition_pos S β R
  have hobs : periodicObservation S β g R 0 ≤ 4 := by
    have hp0 := pow_pos E.r0_pos R
    rw [show (2 : ℝ)^2 = 4 by norm_num, ← mul_div_assoc] at hEnd
    unfold periodicObservation
    rw [full4DMarkedPeriodicWilsonIntegral_zero_eq_endpoint S β g hg R hR]
    apply (div_le_iff₀ hz).mpr
    rw [full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral]
    exact (div_le_div_iff_of_pos_right hp0).mp hEnd
  have hD : 0 ≤ δ := (mul_nonneg ha.le (Nat.cast_nonneg s)).trans hs
  have hcoef : (s : ℝ)/((k : ℝ)+1) ≤ δ/t := by
    calc
      _ = (a*(s : ℝ))/(a*((k : ℝ)+1)) := by
        rw [mul_div_mul_left _ _ ha.ne']
      _ ≤ δ/(a*((k : ℝ)+1)) := div_le_div_of_nonneg_right hs (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left hD ht hfit
  calc
    _ ≤ ((s : ℝ)/((k : ℝ)+1))*periodicObservation S β g R 0 :=
      centeredPlaquetteHighIncrement_le_originalEndpoint hβ E p R k s hR θ
    _ ≤ ((s : ℝ)/((k : ℝ)+1))*4 := mul_le_mul_of_nonneg_left hobs (by positivity)
    _ ≤ _ := by
      rw [mul_div_assoc, mul_comm (4 : ℝ)]
      exact mul_le_mul_of_nonneg_right hcoef (by norm_num)

end

end MathIR.YM.SU2HighIncomingPlaquetteEndpoint

#print axioms MathIR.YM.SU2HighIncomingPlaquetteEndpoint.selectedPositiveIncrement_le_endpoint

#print axioms MathIR.YM.SU2HighIncomingPlaquetteEndpoint.centeredPlaquetteHighIncrement_le_of_physicalWindow
