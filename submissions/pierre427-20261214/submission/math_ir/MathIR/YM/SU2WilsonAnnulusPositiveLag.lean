import MathIR.YM.SU2WilsonReflectedTransitionAnnulus
import MathIR.YM.SU2WilsonStationaryCylinderVariance

/-!
# Bounding the Wilson transition annulus by a positive-lag excess

A positive lag retains enough of an annulus of energy differences to bound
its original-period weight. The stationary vacuum column uses a disjoint
set of pairs, so it can be removed from the coincident normalized comparison.
-/

set_option autoImplicit false

open MeasureTheory
open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.BridgeTwoPeriodicFirstDifference (coef omega perNum_eq_tsum_pair)
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.CanonicalTwoTimeWindow
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2FixedSlicePressureAndExcitedTrace
open MathIR.YM.SU2LowIncomingPlaquetteRows
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PeriodicBarePlaquetteTransition
open MathIR.YM.SU2PeriodicGlueballCanonicalMoments
open MathIR.YM.SU2PeriodicGlueballVacuumWindow (excitedPairContrast)
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2WilsonReflectedTransitionAnnulus
open MathIR.YM.SU2WilsonRelativeVarianceThermal
open MathIR.YM.SU2WilsonStationaryCylinderVariance
open MathIR.YM.WilsonTimeMomentCertificate

namespace MathIR.YM.SU2WilsonAnnulusPositiveLag

noncomputable section

private theorem exp_min_le_positiveLag_pair {R k : ℝ}
    (hk : 0 ≤ k) (e g M : ℝ) (hM : |g-e| ≤ M) :
    Real.exp (-(R * min e g)) ≤ Real.exp (k*M) *
      (Real.exp (-((R-k)*e + k*g)) + Real.exp (-((R-k)*g + k*e))) := by
  rcases le_total e g with h | h
  · rw [min_eq_left h]
    have hΔ := hM
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hΔ
    have h1 : Real.exp (-(R*e)) ≤
        Real.exp (k*M) * Real.exp (-((R-k)*e+k*g)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hΔ hk])
    rw [mul_add]
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right h]
    have hΔ := hM
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at hΔ
    have h1 : Real.exp (-(R*g)) ≤
        Real.exp (k*M) * Real.exp (-((R-k)*g+k*e)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hΔ hk])
    rw [mul_add]
    exact h1.trans (le_add_of_nonneg_left (by positivity))

variable {S : SpatialSlice} {β : ℝ}
variable (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
variable (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)

/-- The annulus and the stationary vacuum column have disjoint incoming
pairs. A positive lag on the same cylinder controls the weighted annulus
after the stationary vacuum column is removed. -/
theorem reflectedExcitedAnnulus_div_le_positiveLag_excess
    {R k : ℕ} [NeZero R] (hk : 1 ≤ k) (hkR : k < R) (η M : ℝ) :
    let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
    reflectedExcitedAnnulus hβ E f hf R η M / Z ≤
      Real.exp ((k : ℝ) * M) *
        (periodicObservation S β f R ⟨k, hkR⟩ - canonCorr E (E.ψ0 * f) k / Z) := by
  classical
  intro Z
  let I := physPosIdx S hβ
  let i₀ := physZeroIdx S hβ E
  let e := physExcitationEnergy S hβ E
  let w := sliceMulWeights S hβ f hf
  let v (p : I × I) := coef e w (R : ℝ) p * Real.exp (-((k : ℝ) * omega e p))
  let a (p : I × I) := if η < transitionEnergy hβ E p ∧ transitionEnergy hβ E p < M then
    reflectedExcitedWeight hβ E f hf R p else 0
  let u (p : I × I) := if p.1 = i₀ ∨ p.2 = i₀ then 0 else v p
  let r (p : I × I) := if p.1 = i₀ then v p else 0
  let C := Real.exp ((k : ℝ) * M)
  have hR : 2 ≤ R := by omega
  have hkReal : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkRReal : (k : ℝ) ≤ (R : ℝ) - 1 := by
    have h : (k : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast (by omega : k+1 ≤ R)
    linarith only [h]
  have hV : Summable v := sliceMul_df_summable_interior S hβ E f hf hR hkReal hkRReal
  have hw (p : I × I) : 0 ≤ w p.2 p.1 := sliceMulWeights_nonneg S hβ f hf _ _
  have hv0 (p : I × I) : 0 ≤ v p := by
    dsimp only [v, coef]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hw p)) (Real.exp_pos _).le
  have hU0 (p : I × I) : 0 ≤ u p := by dsimp only [u]; split <;> [exact le_rfl; exact hv0 p]
  have hU : Summable u := hV.of_nonneg_of_le hU0 fun p => by
    dsimp only [u]
    split <;> [exact hv0 p; exact le_rfl]
  have hR0 (p : I × I) : 0 ≤ r p := by dsimp only [r]; split <;> [exact hv0 p; exact le_rfl]
  have hRsum : Summable r := hV.of_nonneg_of_le hR0 fun p => by
    dsimp only [r]
    split <;> [exact le_rfl; exact hv0 p]
  have hVC (p : I × I) :
      v p = Real.exp (-(((R : ℝ) - k) * e p.1 + (k : ℝ) * e p.2)) * w p.2 p.1 := by
    dsimp only [v, coef, omega]
    rw [mul_right_comm, ← Real.exp_add]
    congr 2
    ring
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hA0 (p : I × I) : 0 ≤ a p := by
    dsimp only [a, reflectedExcitedWeight]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hw p) (by positivity)
    · exact le_rfl
  have hpoint (p : I × I) : a p ≤ C * ((u p + u p.swap)/2) := by
    by_cases hz : p.1 = i₀ ∨ p.2 = i₀
    · have ha : a p = 0 := by simp [a, reflectedExcitedWeight, hz, i₀]
      rw [ha]
      exact mul_nonneg hC (div_nonneg (add_nonneg (hU0 p) (hU0 p.swap)) (by norm_num))
    · by_cases hM : η < transitionEnergy hβ E p ∧ transitionEnergy hβ E p < M
      · have hz' : ¬ (p.swap.1 = i₀ ∨ p.swap.2 = i₀) := fun h => hz h.symm
        have hu : u p = v p := if_neg hz
        have hu' : u p.swap = v p.swap := if_neg hz'
        dsimp only [a, reflectedExcitedWeight]
        rw [if_pos hM, if_neg hz, hu, hu', hVC, hVC]
        simp only [Prod.fst_swap, Prod.snd_swap]
        rw [show w p.1 p.2 = w p.2 p.1 from sliceMulWeights_symm S hβ f hf p.1 p.2]
        have hh := exp_min_le_positiveLag_pair (R := (R : ℝ)) (Nat.cast_nonneg k) (e p.1) (e p.2) M hM.2.le
        have hh' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (by norm_num : (0 : ℝ) ≤ 2))
          (hw p)
        exact hh'.trans_eq (by dsimp only [C, e]; ring)
      · dsimp only [a]
        rw [if_neg hM]
        exact mul_nonneg hC (div_nonneg (add_nonneg (hU0 p) (hU0 p.swap)) (by norm_num))
  have hUswap : Summable (fun p : I × I => u p.swap) := hU.comp_injective Prod.swap_injective
  have hsum := ((hU.add hUswap).div_const 2).mul_left C
  have hcomp := (hsum.of_nonneg_of_le hA0 hpoint).tsum_le_tsum hpoint hsum
  have hswap : (∑' p : I × I, u p.swap) = ∑' p : I × I, u p :=
    (Equiv.prodComm I I).tsum_eq u
  rw [tsum_mul_left, tsum_div_const, hU.tsum_add hUswap, hswap] at hcomp
  have hhalf : ((∑' p, u p) + (∑' p, u p)) / 2 = ∑' p, u p := by ring
  rw [hhalf] at hcomp
  have hsub : (∑' p, u p) + (∑' p, r p) ≤ ∑' p, v p := by
    rw [← hU.tsum_add hRsum]
    refine (hU.add hRsum).tsum_le_tsum (fun p => ?_) hV
    by_cases hi : p.1 = i₀
    · simp [u, r, hi]
    · dsimp only [u, r]
      rw [if_neg hi, add_zero]
      split <;> [exact hv0 p; exact le_rfl]
  have hVeq : (∑' p, v p) = Z * periodicObservation S β f R ⟨k, hkR⟩ := by
    rw [scaled_periodic_eq_perNum S hβ E f hf hk (by omega : k ≤ R-1)]
    exact (perNum_eq_tsum_pair e w hV).symm
  have hReq : (∑' p, r p) = canonCorr E (E.ψ0 * f) k := by
    rw [hRsum.tsum_prod, canonical_moment_eq_physical_vacuum_column S hβ E f hf k hk]
    rw [tsum_eq_single i₀]
    · unfold vac MathIR.YM.BridgeTwoMarkedThermalToVacuum.inner
      apply tsum_congr
      intro j
      change (if i₀ = i₀ then v (i₀,j) else 0) = _
      rw [if_pos rfl, hVC, show e i₀ = 0 from physExcitationEnergy_zero S hβ E,
        mul_zero, zero_add]
    · intro i hi
      change (∑' j, if i = i₀ then v (i,j) else 0) = 0
      simp [hi]
  have hZ : 0 < Z := zero_lt_one.trans_le (physZth_eq_normalized_seamGauge S hβ E R hR).2.2
  have hleft : (∑' p, u p) ≤ Z * periodicObservation S β f R ⟨k, hkR⟩ -
      canonCorr E (E.ψ0 * f) k := by
    rw [hVeq, hReq] at hsub
    linarith only [hsub]
  change (∑' p, a p) / Z ≤ C * _
  calc
    _ ≤ (C * (Z * periodicObservation S β f R ⟨k, hkR⟩ - canonCorr E (E.ψ0 * f) k)) / Z :=
      div_le_div_of_nonneg_right (hcomp.trans (mul_le_mul_of_nonneg_left hleft hC)) hZ.le
    _ = _ := by field_simp [hZ.ne']

/-- A constant shift of the mark contributes no entries to a nonnegative
energy-difference annulus. A rescaling multiplies its exact mass by the
square of the slope. -/
theorem reflectedExcitedAnnulus_affine (g : BoundedMeasurableObs (SpatialConfig S))
    (hg : IsGaugeInvariantObs S g) {b c : ℝ} (hfg : ∀ U, f U = b * g U + c)
    (R : ℕ) {η M : ℝ} (hη : 0 ≤ η) :
    reflectedExcitedAnnulus hβ E f hf R η M =
      b^2 * reflectedExcitedAnnulus hβ E g hg R η M := by
  classical
  unfold reflectedExcitedAnnulus
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  by_cases hb : η < transitionEnergy hβ E p ∧ transitionEnergy hβ E p < M
  · have hne : p.2 ≠ p.1 := by
      intro h
      have hz : transitionEnergy hβ E p = 0 := by simp [transitionEnergy, h]
      exact (not_lt_of_ge hη) (hb.1.trans_eq hz)
    rw [if_pos hb, if_pos hb]
    dsimp only [reflectedExcitedWeight]
    split_ifs
    · rw [mul_zero]
    · rw [sliceMulWeights_eq_of_affine_offDiag hβ f g hf hg hfg hne, mul_assoc]
  · rw [if_neg hb, if_neg hb, mul_zero]

/-- The cylinder-normalized mark is an affine transform of the native
stationary-centered plaquette, with an explicitly squared slope. -/
theorem cylinderVarianceNormalizedPlaquette_affine_native
    {L R : ℕ} [NeZero L] [NeZero R] (hL : 2 ≤ L) (hR : 2 ≤ R)
    (hβ : 0 < β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (q : (spatialTorus3D L).Plaq) :
    let S := spatialTorus3D L
    let f := cylinderVarianceNormalizedPlaquette S β R q
    let g := β • centeredBarePlaquetteDefect E q
    let w := periodicObservation S β (cylinderCenteredPlaquette S β R q) R 0
    ∃ b c : ℝ, (∀ U, f U = b * g U + c) ∧ b^2 = (β^2 * w)⁻¹ := by
  intro S f g w
  let x := (Real.sqrt w)⁻¹
  let m := ∫ U, barePlaquetteDefect q U ∂groundStateMeasure E
  let c := cylinderPlaquetteMean S β R q
  let b := x / β
  have hw : 0 < w := cylinderCenteredPlaquette_variance_pos hL hR hβ.le E q
  have hfg (U : SpatialConfig S) : f U = b * g U + x * (m - c) := by
    change x * (barePlaquetteDefect q U - c * 1) =
      (x / β) * (β * (barePlaquetteDefect q U - m * 1)) + x * (m - c)
    field_simp [hβ.ne']
    ring
  have hb : b^2 = (β^2 * w)⁻¹ := by
    dsimp only [b, x]
    rw [div_pow, inv_pow, Real.sq_sqrt hw.le, div_eq_mul_inv, mul_inv, mul_comm]
  exact ⟨b, x * (m - c), hfg, hb⟩

/-- The positive-lag-two excess of the native coupling-rescaled stationary
mark bounds the annulus of the actual unit-variance cylinder mark. The
denominator is the cylinder variance in the native mark's units. -/
theorem cylinderNormalizedPlaquette_annulus_le_native_lagTwoExcess
    {L R : ℕ} [NeZero L] [NeZero R] (hL : 2 ≤ L) (hR : 3 ≤ R)
    (hβ : 0 < β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (q : (spatialTorus3D L).Plaq) {a η M : ℝ} (ha : 0 < a) (hη : 0 ≤ η) :
    let S := spatialTorus3D L
    let f := cylinderVarianceNormalizedPlaquette S β R q
    let g := β • centeredBarePlaquetteDefect E q
    let hf := cylinderVarianceNormalizedPlaquette_gauge (β := β) R q
    let w := periodicObservation S β (cylinderCenteredPlaquette S β R q) R 0
    let Z := Zth (physExcitationEnergy S hβ.le E) (R : ℝ)
    reflectedExcitedAnnulus hβ.le E f hf R (a*η) (a*M) / Z ≤
      Real.exp (2 * a * M) *
        ((periodicObservation S β g R ⟨2, by omega⟩ - canonCorr E (E.ψ0 * g) 2 / Z) /
          (β^2 * w)) := by
  intro S f g hf w Z
  have hg : IsGaugeInvariantObs S g := centeredBarePlaquetteDefect_gaugeInvariant E q β
  obtain ⟨b, c, hfg, hb⟩ := cylinderVarianceNormalizedPlaquette_affine_native hL (by omega : 2 ≤ R) hβ E q
  have h2 := reflectedExcitedAnnulus_div_le_positiveLag_excess hβ.le E g hg
    (R := R) (k := 2) (by omega) (by omega) (a*η) (a*M)
  change _ ≤ Real.exp ((2 : ℝ) * (a*M)) * _ at h2
  rw [reflectedExcitedAnnulus_affine hβ.le E f hf g hg hfg R (mul_nonneg ha.le hη),
    mul_div_assoc, hb]
  calc
    _ ≤ (β^2 * w)⁻¹ * (Real.exp ((2 : ℝ) * (a*M)) *
        (periodicObservation S β g R ⟨2, by omega⟩ - canonCorr E (E.ψ0 * g) 2 / Z)) :=
      mul_le_mul_of_nonneg_left h2 (hb ▸ sq_nonneg b)
    _ = _ := by simp only [div_eq_mul_inv]; ring

/-- The scaled cylinder variance in original-period transfer units
inherits the stationary conditional variance floor. -/
theorem scaledCylinderPlaquetteVariance_ge
    {L R : ℕ} [NeZero L] [NeZero R] (hL : 2 ≤ L) (hR : 2 ≤ R)
    (hβ : 1 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (q : (spatialTorus3D L).Plaq) :
    let S := spatialTorus3D L
    let hβ₀ : 0 ≤ β := zero_le_one.trans hβ
    let w := periodicObservation S β (cylinderCenteredPlaquette S β R q) R 0
    let Z := Zth (physExcitationEnergy S hβ₀ E) (R : ℝ)
    (1/256 : ℝ) ≤ (β^2 * w) * Z := by
  intro S hβ₀ w Z
  let g := β • centeredBarePlaquetteDefect E q
  have hcv := (cylinderVariance_mul_partition_bounds hβ₀ E q R hR).1
  change stationaryPlaquetteVariance E q ≤ Z * w at hcv
  have hfloor := stationary_betaNormalized_barePlaquette_mass_ge hL hβ E q
  dsimp only at hfloor
  rw [canonSpec_total_toReal, canonCorr_groundState_eq_doob,
    Function.iterate_zero_apply, l2Inner_self_eq_l2NormSq] at hfloor
  change (1 / 256 : ℝ) ≤ ∫ U, (g U)^2 ∂groundStateMeasure E at hfloor
  have hpoint (U : SpatialConfig S) :
      (g U)^2 = β^2 * (centeredBarePlaquetteDefect E q U)^2 := by
    change (β * centeredBarePlaquetteDefect E q U)^2 = _
    exact mul_pow _ _ _
  simp_rw [hpoint, integral_const_mul] at hfloor
  change (1/256 : ℝ) ≤ β^2 * stationaryPlaquetteVariance E q at hfloor
  have h := hfloor.trans (mul_le_mul_of_nonneg_left hcv (sq_nonneg β))
  nlinarith only [h]

/-- On the weak-coupling trajectory, the stationary conditional variance floor
removes the normalized cylinder variance from the error estimate. The input
is the entire native lag-two excess in original-period transfer units. -/
theorem cylinderNormalizedPlaquette_annulus_le_native_lagTwo_transferExcess
    {L R : ℕ} [NeZero L] [NeZero R] (hL : 2 ≤ L) (hR : 3 ≤ R)
    (hβ : 1 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (q : (spatialTorus3D L).Plaq) {a η M : ℝ} (ha : 0 < a) (hη : 0 ≤ η) :
    let S := spatialTorus3D L
    let f := cylinderVarianceNormalizedPlaquette S β R q
    let g := β • centeredBarePlaquetteDefect E q
    let hf := cylinderVarianceNormalizedPlaquette_gauge (β := β) R q
    let hβ₀ : 0 ≤ β := zero_le_one.trans hβ
    let Z := Zth (physExcitationEnergy S hβ₀ E) (R : ℝ)
    reflectedExcitedAnnulus hβ₀ E f hf R (a*η) (a*M) / Z ≤
      256 * Real.exp (2 * a * M) *
        (Z * periodicObservation S β g R ⟨2, by omega⟩ - canonCorr E (E.ψ0 * g) 2) := by
  classical
  intro S f g hf hβ₀ Z
  let w := periodicObservation S β (cylinderCenteredPlaquette S β R q) R 0
  let X := Z * periodicObservation S β g R ⟨2, by omega⟩ - canonCorr E (E.ψ0 * g) 2
  have hR₂ : 2 ≤ R := by omega
  have hb : 0 < β := zero_lt_one.trans_le hβ
  have hz : 0 < Z := zero_lt_one.trans_le (physZth_eq_normalized_seamGauge S hβ₀ E R hR₂).2.2
  have hw : 0 < w := cylinderCenteredPlaquette_variance_pos hL hR₂ hβ₀ E q
  have hNative := cylinderNormalizedPlaquette_annulus_le_native_lagTwoExcess (M := M) hL hR hb E q ha hη
  have hD : (1/256 : ℝ) ≤ (β^2 * w) * Z :=
    scaledCylinderPlaquetteVariance_ge hL hR₂ hβ E q
  have hDpos : 0 < (β^2 * w) * Z := by positivity
  have hn0 : 0 ≤ reflectedExcitedAnnulus hβ₀ E f hf R (a*η) (a*M) := by
    unfold reflectedExcitedAnnulus
    apply tsum_nonneg
    intro p
    dsimp only [reflectedExcitedWeight]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (sliceMulWeights_nonneg S hβ₀ f hf _ _) (by positivity)
    · exact le_rfl
  have hXeq : periodicObservation S β g R ⟨2, by omega⟩ - canonCorr E (E.ψ0 * g) 2 / Z = X / Z := by
    dsimp only [X]
    rw [sub_div, mul_div_cancel_left₀ _ hz.ne']
  have hNative' :
      reflectedExcitedAnnulus hβ₀ E f hf R (a*η) (a*M) / Z ≤
        Real.exp (2*a*M) * (X / Z / (β^2*w)) := by
    dsimp only at hNative
    rw [← hXeq]
    exact hNative
  have hX : 0 ≤ X := by
    have hh := (div_nonneg hn0 hz.le).trans hNative'
    have h1 := nonneg_of_mul_nonneg_right hh (Real.exp_pos _)
    have h2 : 0 ≤ X / Z := by
      simpa only [zero_mul] using (le_div_iff₀ (show 0 < β^2*w by positivity)).mp h1
    simpa only [zero_mul] using (le_div_iff₀ hz).mp h2
  calc
    _ ≤ Real.exp (2*a*M) * (X / Z / (β^2*w)) := hNative'
    _ = Real.exp (2*a*M) * (X / ((β^2*w) * Z)) := by rw [div_div, mul_comm Z]
    _ ≤ Real.exp (2*a*M) * (256 * X) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply (div_le_iff₀ hDpos).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hD (mul_nonneg (by norm_num : (0:ℝ) ≤ 256) hX)]
    _ = _ := by change _ = 256 * Real.exp (2*a*M) * X; ring

/-- At a fixed physical increment, smallness of the same-period native
lag-two excess in transfer units suffices for smallness of the actual
variance-normalized reflected thermal remainder. The cutoff is independent
of the mesh and all finite cylinder sizes. -/
theorem exists_native_lagTwo_excess_bound_for_thermalContrast {τ δ ε : ℝ}
    (hτ : 0 < τ) (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {L R t s : ℕ} [NeZero L] [NeZero R] (_ : 2 ≤ L) (_ : 3 ≤ R)
        {β : ℝ} (hβ : 1 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
        (q : (spatialTorus3D L).Plaq) (_ : 2 * t + s ≤ R)
        {a : ℝ} (_ : 0 < a) (_ : τ ≤ a * (t : ℝ)) (_ : a * (s : ℝ) ≤ δ),
        let S := spatialTorus3D L
        let f := cylinderVarianceNormalizedPlaquette S β R q
        let g := β • centeredBarePlaquetteDefect E q
        let hf := cylinderVarianceNormalizedPlaquette_gauge (β := β) R q
        let hβ₀ : 0 ≤ β := zero_le_one.trans hβ
        let Z := Zth (physExcitationEnergy S hβ₀ E) (R : ℝ)
        excitedPairContrast S hβ₀ E f hf R t s / Z ≤
          ε + (δ / τ) * (256 * Real.exp (2 * a * M) *
            (Z * periodicObservation S β g R ⟨2, by omega⟩ - canonCorr E (E.ψ0 * g) 2)) := by
  obtain ⟨η, M, hη, hM, hAnn⟩ := exists_physicalAnnulus_uniform_remainder hτ hδ hε
  refine ⟨M, hη.trans hM, ?_⟩
  intro L R t s _ _ hL hR β hβ E q hmid a ha hfit hstep
  have h := hAnn hL (by omega : 2 ≤ R) (zero_le_one.trans hβ) E q hmid ha hfit hstep
  have hn := cylinderNormalizedPlaquette_annulus_le_native_lagTwo_transferExcess (M := M)
    hL hR hβ E q ha hη.le
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hn (div_nonneg hδ hτ.le)) _)

end

end MathIR.YM.SU2WilsonAnnulusPositiveLag

#print axioms MathIR.YM.SU2WilsonAnnulusPositiveLag.reflectedExcitedAnnulus_div_le_positiveLag_excess

#print axioms MathIR.YM.SU2WilsonAnnulusPositiveLag.reflectedExcitedAnnulus_affine
#print axioms MathIR.YM.SU2WilsonAnnulusPositiveLag.cylinderNormalizedPlaquette_annulus_le_native_lagTwoExcess

#print axioms MathIR.YM.SU2WilsonAnnulusPositiveLag.cylinderNormalizedPlaquette_annulus_le_native_lagTwo_transferExcess

#print axioms MathIR.YM.SU2WilsonAnnulusPositiveLag.exists_native_lagTwo_excess_bound_for_thermalContrast
