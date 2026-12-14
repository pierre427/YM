import MathIR.YM.SU2WilsonAnnulusPositiveLag

/-!
# Bounding a Wilson thermal contrast by an earlier reflected difference

A same-period comparison of the reflected kernels controls the later
excited-pair contrast at all transition energies. The earlier difference
subtracts the two reflected vacuum paths on the actual Wilson cylinder.
-/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2WilsonEarlierThermalContrast

open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.SU2LowIncomingPlaquetteRows
open MathIR.YM.SU2PeriodicBarePlaquetteTransition
open MathIR.YM.SU2WilsonAnnulusPositiveLag
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PeriodicGlueballCanonicalMoments
open MathIR.YM.SU2PeriodicGlueballVacuumWindow
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2WilsonReflectedTransitionAnnulus
open MathIR.YM.SU2WilsonRelativeVarianceThermal
open MathIR.YM.WilsonDiscreteThermalSusceptibility
open MathIR.YM.WilsonTimeMomentCertificate (centeredBarePlaquetteDefect)

private theorem pow_mul_return_le_earlier
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) {t s u v : ℕ}
    (hv : 1 ≤ v) (ht : u + v - 1 ≤ t) :
    r^t * (1-r^s) ≤ ((s : ℝ) / (v : ℝ)) * (r^u * (1-r^v)) := by
  let A (n : ℕ) := ∑ i ∈ Finset.range n, r ^ i
  have hA (n : ℕ) : A n * (1-r) = 1-r^n := geom_sum_mul_neg r n
  have hupper : A s ≤ s := by
    calc
      _ ≤ ∑ i ∈ Finset.range s, (1 : ℝ) := Finset.sum_le_sum fun i _ => pow_le_one₀ hr₀ hr₁
      _ = _ := by simp
  have hlower : (v : ℝ) * r ^ (v - 1) ≤ A v := by
    calc
      _ = ∑ _i ∈ Finset.range v, r ^ (v - 1) := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        pow_le_pow_of_le_one hr₀ hr₁ (by have := Finset.mem_range.mp hi; omega)
  have hV : 0 < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfactor : (s : ℝ) * r ^ (v-1) ≤ ((s : ℝ) / v) * A v := by
    have h := mul_le_mul_of_nonneg_left hlower (div_nonneg (Nat.cast_nonneg s) hV.le)
    rwa [← mul_assoc, div_mul_cancel₀ _ hV.ne'] at h
  have hpow : r ^ t ≤ r ^ u * r ^ (v-1) := by
    rw [← pow_add, show u + (v - 1) = u + v - 1 by omega]
    exact pow_le_pow_of_le_one hr₀ hr₁ ht
  rw [← hA s, ← hA v]
  calc
    _ = (r^t * A s) * (1-r) := by ring
    _ ≤ (r^t * (s : ℝ)) * (1-r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hupper (pow_nonneg hr₀ _)) (sub_nonneg.mpr hr₁)
    _ ≤ ((r^u * r^(v-1)) * (s : ℝ)) * (1-r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg s)) (sub_nonneg.mpr hr₁)
    _ = (r^u * ((s : ℝ) * r^(v-1))) * (1-r) := by ring
    _ ≤ (r^u * (((s : ℝ) / v) * A v)) * (1-r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor (pow_nonneg hr₀ _)) (sub_nonneg.mpr hr₁)
    _ = _ := by ring

/-- At any nonnegative transition energy, an earlier time difference
bounds the later contrast after dividing by their step counts. -/
theorem reflectedKernel_le_earlier {t s u v d e : ℕ}
    (hv : 1 ≤ v) (ht : u + v - 1 ≤ t) (hreturn : d ≤ e) {ω : ℝ} (hω : 0 ≤ ω) :
    reflectedKernel t s d ω ≤ ((s : ℝ) / (v : ℝ)) * reflectedKernel u v e ω := by
  let r := Real.exp (-ω)
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr₁ : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hω)
  have hp (n : ℕ) : Real.exp (-((n : ℝ) * ω)) = r^n := by
    rw [← mul_neg, Real.exp_nat_mul]
  unfold reflectedKernel
  simp_rw [hp]
  have hreturn' : 1-r^d ≤ 1-r^e := sub_le_sub_left (pow_le_pow_of_le_one hr₀ hr₁ hreturn) 1
  have hd : 0 ≤ 1-r^d := sub_nonneg.mpr (pow_le_one₀ hr₀ hr₁)
  have hv0 : 0 ≤ ((s : ℝ) / v) * (r^u * (1-r^v)) :=
    mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hr₀ _) (sub_nonneg.mpr (pow_le_one₀ hr₀ hr₁)))
  calc
    _ ≤ (((s : ℝ) / v) * (r^u * (1-r^v))) * (1-r^d) :=
      mul_le_mul_of_nonneg_right (pow_mul_return_le_earlier hr₀ hr₁ hv ht) hd
    _ ≤ (((s : ℝ) / v) * (r^u * (1-r^v))) * (1-r^e) := mul_le_mul_of_nonneg_left hreturn' hv0
    _ = _ := by ring

variable {S : SpatialSlice} {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
variable (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)

/-- No transition-energy cutoff is required for the earlier contrast
comparison. Both quantities use the original period and the same mark. -/
theorem excitedPairContrast_le_earlier
    {R t s u v : ℕ} [NeZero R] (hR : 2 ≤ R) (hv : 1 ≤ v) (ht : u + v - 1 ≤ t)
    (hmid : 2 * t + s ≤ R) (hlegs : 2 * u + v ≤ 2 * t + s) :
    excitedPairContrast S hβ E f hf R t s ≤
      ((s : ℝ) / (v : ℝ)) * excitedPairContrast S hβ E f hf R u v := by
  have hmid' : 2 * u + v ≤ R := hlegs.trans hmid
  have he : R - (2 * t + s) ≤ R - (2 * u + v) := by omega
  rw [excitedPairContrast_eq_reflectedKernel hβ E f hf hmid,
    excitedPairContrast_eq_reflectedKernel hβ E f hf hmid', ← tsum_mul_left]
  let D := reflectedExcitedWeight hβ E f hf R
  let k (p : physPosIdx S hβ × physPosIdx S hβ) :=
    reflectedKernel t s (R - (2 * t + s)) (transitionEnergy hβ E p)
  let j (p : physPosIdx S hβ × physPosIdx S hβ) :=
    reflectedKernel u v (R - (2 * u + v)) (transitionEnergy hβ E p)
  let F := (s : ℝ) / (v : ℝ)
  have hD := reflectedExcitedWeight_nonneg hβ E f hf R
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hj (p) : 0 ≤ j p := reflectedKernel_nonneg _ _ _ (abs_nonneg _)
  have hk (p) : 0 ≤ k p := reflectedKernel_nonneg _ _ _ (abs_nonneg _)
  have hj1 (p) : j p ≤ 1 :=
    (reflectedKernel_le_decay _ _ _ (abs_nonneg _)).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))))
  have hJ : Summable (fun p => D p * j p) :=
    (reflectedExcitedWeight_summable hβ E f hf hR).of_nonneg_of_le
      (fun p => mul_nonneg (hD p) (hj p)) (fun p => by simpa using mul_le_mul_of_nonneg_left (hj1 p) (hD p))
  have hle (p) : D p * k p ≤ F * (D p * j p) := by
    rw [← mul_left_comm]
    exact mul_le_mul_of_nonneg_left (reflectedKernel_le_earlier hv ht he (abs_nonneg _)) (hD p)
  have hK : Summable (fun p => D p * k p) :=
    (hJ.mul_left F).of_nonneg_of_le (fun p => mul_nonneg (hD p) (hk p)) hle
  exact hK.tsum_le_tsum hle (hJ.mul_left F)

/-- The earlier control is exactly an actual all-links difference with
both reflected vacuum paths removed at its own two positive lags. -/
theorem excitedPairContrast_div_le_earlier_wilson_excess
    {R t s u v : ℕ} [NeZero R] (hu : 1 ≤ u) (hv : 1 ≤ v) (ht : u + v - 1 ≤ t)
    (hmid : 2 * t + s ≤ R) (hlegs : 2 * u + v ≤ 2 * t + s) :
    let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
    excitedPairContrast S hβ E f hf R t s / Z ≤
      ((s : ℝ) / (v : ℝ)) *
        (periodicObservation S β f R ⟨u, by omega⟩ -
          periodicObservation S β f R ⟨u + v, by omega⟩ -
          vacuumArm S hβ E f hf R u v / Z) := by
  intro Z
  have hR : 2 ≤ R := by omega
  have hZ : 0 < Z := zero_lt_one.trans_le (physZth_eq_normalized_seamGauge S hβ E R hR).2.2
  have h := excitedPairContrast_le_earlier hβ E f hf hR hv ht hmid hlegs
  have hsplit := scaled_periodic_difference_eq_vacuumArm_add_excited S hβ E f hf hu
    (by omega : u + v < R) (by omega)
  change Z * _ = _ at hsplit
  have heq : excitedPairContrast S hβ E f hf R u v / Z =
      periodicObservation S β f R ⟨u, by omega⟩ -
        periodicObservation S β f R ⟨u+v, by omega⟩ - vacuumArm S hβ E f hf R u v / Z := by
    apply (div_eq_iff hZ.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ hZ.ne', mul_comm, hsplit]
    ring
  simpa only [mul_div_assoc, heq] using div_le_div_of_nonneg_right h hZ.le

/-- Center shifts change no excited-pair contrast, even for coincident
energy levels. Only the square of the rescaling survives. -/
theorem excitedPairContrast_affine (g : BoundedMeasurableObs (SpatialConfig S))
    (hg : IsGaugeInvariantObs S g) {b c : ℝ} (hfg : ∀ U, f U = b * g U + c)
    {R t s : ℕ} (hmid : 2 * t + s ≤ R) :
    excitedPairContrast S hβ E f hf R t s = b^2 * excitedPairContrast S hβ E g hg R t s := by
  classical
  rw [excitedPairContrast_eq_reflectedKernel hβ E f hf hmid,
    excitedPairContrast_eq_reflectedKernel hβ E g hg hmid, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  by_cases hdiag : p.2 = p.1
  · have hzero : transitionEnergy hβ E p = 0 := by simp [transitionEnergy, hdiag]
    rw [hzero]
    simp [reflectedKernel]
  · dsimp only [reflectedExcitedWeight]
    split_ifs
    · simp only [zero_mul, mul_zero]
    · rw [sliceMulWeights_eq_of_affine_offDiag hβ f g hf hg hfg hdiag]
      ring

/-- Transfer units for the earlier bare plaquette difference, including
the subtraction of both reflected vacuum paths of the same mark. -/
def nativePlaquetteThermalExcess {L R u v : ℕ} [NeZero L] [NeZero R]
    (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (q : (spatialTorus3D L).Plaq) (hu : 1 ≤ u) (hfit : 2 * u + v ≤ R) : ℝ :=
  let S := spatialTorus3D L
  let g := β • centeredBarePlaquetteDefect E q
  let hg := centeredBarePlaquetteDefect_gaugeInvariant E q β
  Zth (physExcitationEnergy S hβ E) (R : ℝ) *
    (periodicObservation S β g R ⟨u, by omega⟩ -
     periodicObservation S β g R ⟨u+v, by omega⟩) -
    vacuumArm S hβ E g hg R u v

theorem nativePlaquetteThermalExcess_eq_excitedPairContrast
    {L R u v : ℕ} [NeZero L] [NeZero R]
    (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (q : (spatialTorus3D L).Plaq) (hu : 1 ≤ u) (hfit : 2 * u + v ≤ R) :
    nativePlaquetteThermalExcess hβ E q hu hfit =
      excitedPairContrast (spatialTorus3D L) hβ E (β • centeredBarePlaquetteDefect E q)
        (centeredBarePlaquetteDefect_gaugeInvariant E q β) R u v := by
  dsimp only [nativePlaquetteThermalExcess]
  rw [scaled_periodic_difference_eq_vacuumArm_add_excited _ hβ E _ _ hu (by omega) hfit, add_sub_cancel_left]

/-- The original unit-variance cylinder remainder is bounded by one
earlier native signed difference, with a volume-independent coefficient
and no residual contribution outside a selected energy window. -/
theorem cylinderNormalizedPlaquette_thermal_le_earlier_native_excess
    {L R t s u v : ℕ} [NeZero L] [NeZero R] (hL : 2 ≤ L)
    (hβ : 1 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (q : (spatialTorus3D L).Plaq)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (ht : u + v - 1 ≤ t)
    (hmid : 2 * t + s ≤ R) (hlegs : 2 * u + v ≤ 2 * t + s) :
    let S := spatialTorus3D L
    let hβ₀ : 0 ≤ β := zero_le_one.trans hβ
    let f := cylinderVarianceNormalizedPlaquette S β R q
    let hf := cylinderVarianceNormalizedPlaquette_gauge (β := β) R q
    let Z := Zth (physExcitationEnergy S hβ₀ E) (R : ℝ)
    excitedPairContrast S hβ₀ E f hf R t s / Z ≤
      (256 * ((s : ℝ) / (v : ℝ))) *
        nativePlaquetteThermalExcess hβ₀ E q hu (hlegs.trans hmid) := by
  intro S hβ₀ f hf Z
  let g := β • centeredBarePlaquetteDefect E q
  let hg := centeredBarePlaquetteDefect_gaugeInvariant E q β
  let w := periodicObservation S β (cylinderCenteredPlaquette S β R q) R 0
  let X := nativePlaquetteThermalExcess hβ₀ E q hu (hlegs.trans hmid)
  have hR : 2 ≤ R := by omega
  have hb : 0 < β := zero_lt_one.trans_le hβ
  have hz : 0 < Z := zero_lt_one.trans_le (physZth_eq_normalized_seamGauge S hβ₀ E R hR).2.2
  have hw : 0 < w := cylinderCenteredPlaquette_variance_pos hL hR hβ₀ E q
  obtain ⟨b, c, hfg, hbs⟩ := cylinderVarianceNormalizedPlaquette_affine_native hL hR hb E q
  have hD : (1/256 : ℝ) ≤ (β^2 * w) * Z := scaledCylinderPlaquetteVariance_ge hL hR hβ E q
  have hDpos : 0 < (β^2 * w) * Z := by positivity
  have hXeq : X = excitedPairContrast S hβ₀ E g hg R u v :=
    nativePlaquetteThermalExcess_eq_excitedPairContrast hβ₀ E q hu (hlegs.trans hmid)
  have hX : 0 ≤ X := by
    rw [hXeq, excitedPairContrast_eq_reflectedKernel hβ₀ E g hg (hlegs.trans hmid)]
    exact tsum_nonneg fun p => mul_nonneg (reflectedExcitedWeight_nonneg hβ₀ E g hg R p)
      (reflectedKernel_nonneg _ _ _ (abs_nonneg _))
  have hmon := excitedPairContrast_le_earlier hβ₀ E g hg hR hv ht hmid hlegs
  rw [← hXeq] at hmon
  rw [excitedPairContrast_affine hβ₀ E f hf g hg hfg hmid, hbs]
  let C := (s : ℝ) / (v : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  change _ ≤ (256 * C) * X
  calc
    _ ≤ ((β^2*w)⁻¹ * (C * X)) / Z :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmon (inv_nonneg.mpr (by positivity))) hz.le
    _ = (C*X) / ((β^2*w)*Z) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ ≤ _ := by
      apply (div_le_iff₀ hDpos).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hD
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 256) (mul_nonneg hC hX))]

#print axioms reflectedKernel_le_earlier
#print axioms excitedPairContrast_le_earlier
#print axioms excitedPairContrast_div_le_earlier_wilson_excess
#print axioms cylinderNormalizedPlaquette_thermal_le_earlier_native_excess

end MathIR.YM.SU2WilsonEarlierThermalContrast
