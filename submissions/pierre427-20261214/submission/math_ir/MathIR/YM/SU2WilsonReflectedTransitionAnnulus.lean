import MathIR.YM.SU2WilsonRelativeVarianceThermal

/-!
# Energy-difference localization of the Wilson thermal contrast

Reflection combines the two orientations of an excited pair. Its exact
contrast has one decay factor and two return factors. This suppresses
both nearly coincident transfer energies and large energy differences.
All weights use the original periodic Wilson trace.
-/

set_option autoImplicit false

open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2FixedSlicePressureAndExcitedTrace
open MathIR.YM.SU2HighIncomingPlaquetteEndpoint (ratio_smoothing)
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PeriodicGlueballVacuumWindow
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace (seamGaugeProjectedCyclicKernelIntegral)
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2WilsonRelativeVarianceThermal
open MathIR.YM.WilsonDiscreteThermalSusceptibility

namespace MathIR.YM.SU2WilsonReflectedTransitionAnnulus

noncomputable section

private theorem exp_neg_pow (x : ℝ) (n : ℕ) :
    Real.exp (-x) ^ n = Real.exp (-((n : ℝ) * x)) := by
  rw [← Real.exp_nat_mul, mul_neg]

/-- The product of the propagation factor and both reflected return factors. -/
def reflectedKernel (t s d : ℕ) (ω : ℝ) : ℝ :=
  Real.exp (-((t : ℝ) * ω)) * (1 - Real.exp (-((s : ℝ) * ω))) *
    (1 - Real.exp (-((d : ℝ) * ω)))

private theorem reflectedPair_factor_of_le {R t s : ℕ} (hmid : 2 * t + s ≤ R)
    {e g : ℝ} (h : e ≤ g) :
    pairCorr R t (Real.exp (-e)) (Real.exp (-g)) -
      pairCorr R (t + s) (Real.exp (-e)) (Real.exp (-g)) =
      (Real.exp (-((R : ℝ) * min e g)) / 2) *
        reflectedKernel t s (R - (2 * t + s)) |g-e| := by
  let d := R - (2 * t + s)
  have hpow (n : ℕ) : Real.exp (-g)^n =
      Real.exp (-e)^n * Real.exp (-((n : ℝ) * (g-e))) := by
    rw [exp_neg_pow, exp_neg_pow, ← Real.exp_add]
    congr 1
    ring
  have hR : Real.exp (-e)^R =
      Real.exp (-e)^t * Real.exp (-e)^t * Real.exp (-e)^s * Real.exp (-e)^d := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    dsimp only [d]
    omega
  rw [pairCorr_sub_factor hmid, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h),
    ← exp_neg_pow, hR]
  change Real.exp (-e)^t * Real.exp (-g)^t * (Real.exp (-e)^s - Real.exp (-g)^s) *
      (Real.exp (-e)^d - Real.exp (-g)^d) / 2 = _
  rw [hpow t, hpow s, hpow d]
  unfold reflectedKernel
  dsimp only [d]
  ring

/-- Exact symmetric factorization in terms of the energy difference. -/
theorem reflectedPair_factor {R t s : ℕ} (hmid : 2 * t + s ≤ R) (e g : ℝ) :
    pairCorr R t (Real.exp (-e)) (Real.exp (-g)) -
      pairCorr R (t + s) (Real.exp (-e)) (Real.exp (-g)) =
      (Real.exp (-((R : ℝ) * min e g)) / 2) *
        reflectedKernel t s (R - (2 * t + s)) |g-e| := by
  rcases le_total e g with h | h
  · exact reflectedPair_factor_of_le hmid h
  · simpa only [pairCorr, add_comm, min_comm, abs_sub_comm] using
      reflectedPair_factor_of_le (e := g) (g := e) hmid h

private theorem returnFactor_bounds (n : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    0 ≤ 1 - Real.exp (-((n : ℝ) * ω)) ∧
      1 - Real.exp (-((n : ℝ) * ω)) ≤ 1 ∧
      1 - Real.exp (-((n : ℝ) * ω)) ≤ (n : ℝ) * ω := by
  have h : Real.exp (-((n : ℝ) * ω)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) hω))
  have hpos := Real.exp_pos (-((n : ℝ) * ω))
  have hlin := Real.add_one_le_exp (-((n : ℝ) * ω))
  exact ⟨by linarith only [h], by linarith only [hpos], by linarith only [hlin]⟩

theorem reflectedKernel_nonneg (t s d : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    0 ≤ reflectedKernel t s d ω :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (returnFactor_bounds s hω).1)
    (returnFactor_bounds d hω).1

theorem reflectedKernel_le_decay (t s d : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    reflectedKernel t s d ω ≤ Real.exp (-((t : ℝ) * ω)) := by
  unfold reflectedKernel
  calc
    _ ≤ (Real.exp (-((t : ℝ) * ω)) * (1 - Real.exp (-((s : ℝ) * ω)))) * 1 :=
      mul_le_mul_of_nonneg_left (returnFactor_bounds d hω).2.1
        (mul_nonneg (Real.exp_pos _).le (returnFactor_bounds s hω).1)
    _ ≤ _ := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (returnFactor_bounds s hω).2.1
          (Real.exp_pos (-((t : ℝ) * ω))).le)

/-- A near-diagonal pair is suppressed by the product of the two return-leg
scales. The linear estimate remains valid with an unbounded opposite leg. -/
theorem reflectedKernel_le_near (t s d : ℕ) {ω η : ℝ} (hω : 0 ≤ ω) (hη : ω ≤ η) :
    reflectedKernel t s d ω ≤ min ((s : ℝ) * η) ((s : ℝ) * η * ((d : ℝ) * η)) := by
  have he : Real.exp (-((t : ℝ) * ω)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hω))
  have hs := returnFactor_bounds s hω
  have hd := returnFactor_bounds d hω
  have hdrop : reflectedKernel t s d ω ≤
      (1 - Real.exp (-((s : ℝ) * ω))) * (1 - Real.exp (-((d : ℝ) * ω))) := by
    unfold reflectedKernel
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he hs.1) hd.1
  have hsmallS := hs.2.2.trans (mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg s))
  have hsmallD := hd.2.2.trans (mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg d))
  refine le_min ?_ ?_
  · have hprod := mul_le_mul hsmallS hd.2.1 hd.1 (hs.1.trans hsmallS)
    rw [mul_one] at hprod
    exact hdrop.trans hprod
  · exact hdrop.trans (mul_le_mul hsmallS hsmallD hd.1 (hs.1.trans hsmallS))

private theorem reflectedKernel_le_lagRatio (t s d : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    reflectedKernel t s d ω ≤ (s : ℝ) / ((t : ℝ) + 1) := by
  let r := Real.exp (-ω)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hω)
  have h : reflectedKernel t s d ω ≤ r^t * (1-r^s) := by
    dsimp only [r]
    rw [exp_neg_pow, exp_neg_pow]
    unfold reflectedKernel
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (returnFactor_bounds d hω).2.1
      (mul_nonneg (Real.exp_pos _).le (returnFactor_bounds s hω).1)
  exact h.trans (ratio_smoothing hr0 hr1 t s)

variable {S : SpatialSlice} {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
variable (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)

/-- Absolute energy difference of two positive physical transfer modes. -/
def transitionEnergy (p : physPosIdx S hβ × physPosIdx S hβ) : ℝ :=
  |physExcitationEnergy S hβ E p.2 - physExcitationEnergy S hβ E p.1|

/-- Weight of a reflected excited pair with the original period's thermal
factor at the lower of its two energies. -/
def reflectedExcitedWeight (R : ℕ) (p : physPosIdx S hβ × physPosIdx S hβ) : ℝ := by
  classical
  let i₀ := physZeroIdx S hβ E
  let e := physExcitationEnergy S hβ E
  exact if p.1 = i₀ ∨ p.2 = i₀ then 0 else
    sliceMulWeights S hβ f hf p.2 p.1 *
      (Real.exp (-((R : ℝ) * min (e p.1) (e p.2))) / 2)

/-- Original-period marked excited weight in an open annulus of energy
differences, with exactly the spectral selection in the reflected contrast. -/
def reflectedExcitedAnnulus (R : ℕ) (η M : ℝ) : ℝ := by
  classical
  exact ∑' p, if η < transitionEnergy hβ E p ∧ transitionEnergy hβ E p < M then
    reflectedExcitedWeight hβ E f hf R p else 0

/-- The full reflected thermal contrast is exactly the kernel integrated
against its marked excited transitions. -/
theorem excitedPairContrast_eq_reflectedKernel {R t s : ℕ}
    (hmid : 2 * t + s ≤ R) :
    excitedPairContrast S hβ E f hf R t s =
      ∑' p, reflectedExcitedWeight hβ E f hf R p *
        reflectedKernel t s (R - (2 * t + s)) (transitionEnergy hβ E p) := by
  classical
  unfold excitedPairContrast
  apply tsum_congr
  intro p
  dsimp only [reflectedExcitedWeight]
  split
  · rw [zero_mul]
  · simp only [transferValue]
    rw [reflectedPair_factor hmid]
    unfold transitionEnergy
    ring

theorem reflectedExcitedWeight_nonneg (R : ℕ) (p : physPosIdx S hβ × physPosIdx S hβ) :
    0 ≤ reflectedExcitedWeight hβ E f hf R p := by
  classical
  dsimp only [reflectedExcitedWeight]
  split
  · exact le_rfl
  · exact mul_nonneg (sliceMulWeights_nonneg S hβ f hf _ _) (by positivity)

private theorem reflectedExcitedWeight_le_pairEndpoint (R : ℕ)
    (p : physPosIdx S hβ × physPosIdx S hβ) :
    reflectedExcitedWeight hβ E f hf R p ≤ sliceMulWeights S hβ f hf p.2 p.1 *
      pairCorr R 0 (transferValue S hβ E p.1) (transferValue S hβ E p.2) := by
  classical
  dsimp only [reflectedExcitedWeight]
  split
  · exact mul_nonneg (sliceMulWeights_nonneg S hβ f hf _ _)
      (pairCorr_nonneg _ _ (Real.exp_pos _).le (Real.exp_pos _).le)
  · apply mul_le_mul_of_nonneg_left _ (sliceMulWeights_nonneg S hβ f hf _ _)
    unfold pairCorr
    simp only [pow_zero, Nat.sub_zero, mul_one, transferValue_pow]
    rcases le_total (physExcitationEnergy S hβ E p.1) (physExcitationEnergy S hβ E p.2) with h | h
    · rw [min_eq_left h]
      linarith only [Real.exp_pos (-((R : ℝ) * physExcitationEnergy S hβ E p.2))]
    · rw [min_eq_right h]
      linarith only [Real.exp_pos (-((R : ℝ) * physExcitationEnergy S hβ E p.1))]

theorem reflectedExcitedWeight_summable {R : ℕ} [NeZero R] (hR : 2 ≤ R) :
    Summable (reflectedExcitedWeight hβ E f hf R) :=
  (positive_weighted_pairs_summable S hβ E f hf hR).of_nonneg_of_le
    (reflectedExcitedWeight_nonneg hβ E f hf R) (reflectedExcitedWeight_le_pairEndpoint hβ E f hf R)

/-- The total reflected excited weight is at most the coincident marked endpoint. -/
theorem reflectedExcitedWeight_total_le_endpoint {R : ℕ} [NeZero R] (hR : 2 ≤ R) :
    (∑' p, reflectedExcitedWeight hβ E f hf R p) ≤
      Zth (physExcitationEnergy S hβ E) (R : ℝ) * periodicObservation S β f R 0 := by
  let I := physPosIdx S hβ
  let e := physExcitationEnergy S hβ E
  let w := sliceMulWeights S hβ f hf
  let b (p : I × I) := w p.2 p.1 * pairCorr R 0 (transferValue S hβ E p.1) (transferValue S hβ E p.2)
  let Z := Zth e (R : ℝ)
  have hsum : (∑' p, reflectedExcitedWeight hβ E f hf R p) ≤ ∑' p, b p :=
    (reflectedExcitedWeight_summable hβ E f hf hR).tsum_le_tsum
      (reflectedExcitedWeight_le_pairEndpoint hβ E f hf R)
      (positive_weighted_pairs_summable S hβ E f hf hR)
  have hspec : (∑' p, b p) = perNum e w (R : ℝ) 0 := by
    change spectralCorr R (fun p : I × I => w p.2 p.1)
      (fun p => Real.exp (-e p.1)) (fun p => Real.exp (-e p.2)) 0 = _
    simpa only [Nat.cast_zero] using wilson_positive_spectrum_pairCorr S hβ E f hf hR 0 (by omega)
  obtain ⟨B, hB⟩ := f.bounded'
  have hB0 := (abs_nonneg (f (fun _ => 1))).trans (hB _)
  have hEnd : perNum e w (R : ℝ) 0 ≤ markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R :=
    (markedSeamEndpointKernelIntegral_div_r0_eq_perNum_add_ker S hβ E f hf hB0 hB R hR).2.2.1
  have hZ := physZth_eq_normalized_seamGauge S hβ E R hR
  have hnorm : markedSeamEndpointKernelIntegral S β f R / E.r0 ^ R =
      Z * periodicObservation S β f R 0 := by
    unfold periodicObservation
    rw [full4DMarkedPeriodicWilsonIntegral_zero_eq_endpoint S β f hf R hR,
      full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral]
    dsimp only [Z, e]
    rw [hZ.2.1]
    have hden : 0 < seamGaugeProjectedCyclicKernelIntegral S β R := by
      have h := zero_lt_one.trans_le hZ.2.2
      rw [hZ.2.1] at h
      exact (div_pos_iff_of_pos_right (pow_pos E.r0_pos R)).mp h
    field_simp [E.r0_pos.ne', hden.ne']
  exact hsum.trans ((hspec.trans_le hEnd).trans_eq hnorm)

/-- A full-period bound using a marked energy-difference annulus. The
remainder outside it is quadratic near zero and exponentially small at
large gaps, and it is bounded by the original coincident observation. -/
theorem excitedPairContrast_div_le_reflectedAnnulus {R t s : ℕ} [NeZero R]
    (hR : 2 ≤ R) (hmid : 2 * t + s ≤ R) (η M : ℝ) :
    let d := R - (2 * t + s)
    let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
    let C := max (min ((s : ℝ) * η) ((s : ℝ) * η * ((d : ℝ) * η)))
      (Real.exp (-((t : ℝ) * M)))
    excitedPairContrast S hβ E f hf R t s / Z ≤ C * periodicObservation S β f R 0 +
      ((s : ℝ) / ((t : ℝ) + 1)) * (reflectedExcitedAnnulus hβ E f hf R η M / Z) := by
  classical
  intro d Z C
  let I := physPosIdx S hβ
  let w := reflectedExcitedWeight hβ E f hf R
  let Δ := transitionEnergy hβ E
  let A := (s : ℝ) / ((t : ℝ) + 1)
  let wB (p : I × I) := if η < Δ p ∧ Δ p < M then w p else 0
  let K (p : I × I) := reflectedKernel t s d (Δ p)
  have hw := reflectedExcitedWeight_summable hβ E f hf hR
  have hw0 := reflectedExcitedWeight_nonneg hβ E f hf R
  have hΔ (p : I × I) : 0 ≤ Δ p := abs_nonneg _
  have hC : 0 ≤ C := (Real.exp_pos _).le.trans (le_max_right _ _)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB0 (p : I × I) : 0 ≤ wB p := by
    dsimp only [wB]
    split
    · exact hw0 p
    · exact le_rfl
  have hB : Summable wB := hw.of_nonneg_of_le hB0 fun p => by
    dsimp only [wB]
    split
    · exact le_rfl
    · exact hw0 p
  have hk (p : I × I) : w p * K p ≤ C * w p + A * wB p := by
    by_cases hp : η < Δ p ∧ Δ p < M
    · have hbound := mul_le_mul_of_nonneg_left (reflectedKernel_le_lagRatio t s d (hΔ p)) (hw0 p)
      dsimp only [wB]
      rw [if_pos hp]
      exact hbound.trans (by
        change w p * A ≤ C * w p + A * w p
        rw [mul_comm (w p) A]
        exact le_add_of_nonneg_left (mul_nonneg hC (hw0 p)))
    · have hout : K p ≤ C := by
        rcases not_and_or.mp hp with hlow | hhigh
        · exact (reflectedKernel_le_near t s d (hΔ p) (le_of_not_gt hlow)).trans (le_max_left _ _)
        · refine (reflectedKernel_le_decay t s d (hΔ p)).trans (?_ : _ ≤ C)
          apply le_trans _ (le_max_right _ _)
          exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
            (le_of_not_gt hhigh) (Nat.cast_nonneg t)))
      dsimp only [wB]
      rw [if_neg hp, mul_zero, add_zero, mul_comm C]
      exact mul_le_mul_of_nonneg_left hout (hw0 p)
  have htarget := (hw.mul_left C).add (hB.mul_left A)
  have hsum := (htarget.of_nonneg_of_le
    (fun p => mul_nonneg (hw0 p) (reflectedKernel_nonneg t s d (hΔ p))) hk).tsum_le_tsum hk htarget
  rw [(hw.mul_left C).tsum_add (hB.mul_left A), tsum_mul_left, tsum_mul_left] at hsum
  have htotal := reflectedExcitedWeight_total_le_endpoint hβ E f hf hR
  have hz : 0 < Z := zero_lt_one.trans_le (physZth_eq_normalized_seamGauge S hβ E R hR).2.2
  rw [excitedPairContrast_eq_reflectedKernel hβ E f hf hmid]
  apply (div_le_iff₀ hz).mpr
  calc
    _ ≤ C * ∑' p, w p + A * ∑' p, wB p := hsum
    _ ≤ C * (Z * periodicObservation S β f R 0) + A * ∑' p, wB p :=
      add_le_add_left (mul_le_mul_of_nonneg_left htotal hC) _
    _ = _ := by
      change C * (Z * periodicObservation S β f R 0) + A * (∑' p, wB p) =
        (C * periodicObservation S β f R 0 + A * ((∑' p, wB p) / Z)) * Z
      rw [add_mul, mul_assoc A, div_mul_cancel₀ _ hz.ne']
      ring

/-- For the actual unit-variance cylinder plaquette, only an annulus of
physical energy differences is needed at a fixed physical step. Both
excluded parts have volume and period independent bounds. -/
theorem cylinderNormalizedPlaquette_excitedContrast_le_physicalAnnulus
    {L R t s : ℕ} [NeZero L] [NeZero R] (hL : 2 ≤ L) (hR : 2 ≤ R) (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (q : (spatialTorus3D L).Plaq)
    (hmid : 2 * t + s ≤ R) {a τ δ η M : ℝ} (ha : 0 < a) (hτ : 0 < τ)
    (hfit : τ ≤ a * (t : ℝ)) (hstep : a * (s : ℝ) ≤ δ) (hη : 0 ≤ η) (hM : 0 ≤ M) :
    let S := spatialTorus3D L
    let f := cylinderVarianceNormalizedPlaquette S β R q
    let hf := cylinderVarianceNormalizedPlaquette_gauge (β := β) R q
    let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
    excitedPairContrast S hβ E f hf R t s / Z ≤
      max (δ * η) (Real.exp (-(τ * M))) +
        (δ / τ) * (reflectedExcitedAnnulus hβ E f hf R (a*η) (a*M) / Z) := by
  classical
  intro S f hf Z
  have hz : 0 < Z := zero_lt_one.trans_le (physZth_eq_normalized_seamGauge S hβ E R hR).2.2
  have hann : 0 ≤ reflectedExcitedAnnulus hβ E f hf R (a * η) (a * M) := by
    unfold reflectedExcitedAnnulus
    apply tsum_nonneg
    intro p
    split
    · exact reflectedExcitedWeight_nonneg hβ E f hf R p
    · exact le_rfl
  have h := excitedPairContrast_div_le_reflectedAnnulus hβ E f hf hR hmid (a*η) (a*M)
  dsimp only at h
  have hunit : periodicObservation S β f R 0 = 1 :=
    cylinderVarianceNormalizedPlaquette_endpoint hL hR hβ E q
  rw [hunit, mul_one] at h
  refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (div_nonneg hann hz.le)))
  · apply max_le_max
    · refine (min_le_left _ _).trans ?_
      rw [show (s : ℝ) * (a * η) = (a * (s : ℝ)) * η by ring]
      exact mul_le_mul_of_nonneg_right hstep hη
    · apply Real.exp_le_exp.mpr
      rw [show (t : ℝ) * (a * M) = (a * (t : ℝ)) * M by ring]
      exact neg_le_neg (mul_le_mul_of_nonneg_right hfit hM)
  · have hδ := (mul_nonneg ha.le (Nat.cast_nonneg s)).trans hstep
    calc
      _ = (a * (s : ℝ)) / (a * ((t : ℝ) + 1)) := by rw [mul_div_mul_left _ _ ha.ne']
      _ ≤ δ / (a * ((t : ℝ) + 1)) := div_le_div_of_nonneg_right hstep (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left hδ hτ (by nlinarith [ha.le])

/-- For any prescribed error, one fixed compact interval of physical energy
differences suffices for every finite cylinder satisfying the same physical
lag and step bounds. -/
theorem exists_physicalAnnulus_uniform_remainder {τ δ ε : ℝ}
    (hτ : 0 < τ) (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ∃ η M : ℝ, 0 < η ∧ η < M ∧
      ∀ {L R t s : ℕ} [NeZero L] [NeZero R] (_ : 2 ≤ L) (_ : 2 ≤ R)
        {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
        (q : (spatialTorus3D L).Plaq) (_ : 2 * t + s ≤ R)
        {a : ℝ} (_ : 0 < a) (_ : τ ≤ a * (t : ℝ)) (_ : a * (s : ℝ) ≤ δ),
        let S := spatialTorus3D L
        let f := cylinderVarianceNormalizedPlaquette S β R q
        let hf := cylinderVarianceNormalizedPlaquette_gauge (β := β) R q
        let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
        excitedPairContrast S hβ E f hf R t s / Z ≤
          ε + (δ / τ) * (reflectedExcitedAnnulus hβ E f hf R (a*η) (a*M) / Z) := by
  let η := ε / (δ + 1)
  let M := max (η + 1) (-Real.log ε / τ)
  have hη : 0 < η := div_pos hε (by linarith only [hδ])
  have hM : η < M := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_left _ _)
  have hnear : δ * η ≤ ε := by
    dsimp only [η]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < δ + 1 by linarith only [hδ])).mpr
    nlinarith only [hε]
  have hfar : Real.exp (-(τ * M)) ≤ ε := by
    rw [← Real.exp_log hε]
    apply Real.exp_le_exp.mpr
    have h := (div_le_iff₀ hτ).mp (le_max_right (η + 1) (-Real.log ε / τ))
    linarith only [show -Real.log ε ≤ M * τ from h]
  refine ⟨η, M, hη, hM, ?_⟩
  intro L R t s _ _ hL hR β hβ E q hmid a ha hfit hstep
  exact (cylinderNormalizedPlaquette_excitedContrast_le_physicalAnnulus hL hR hβ E q hmid ha
    hτ hfit hstep hη.le (hη.trans hM).le).trans (add_le_add_left (max_le hnear hfar) _)

end

end MathIR.YM.SU2WilsonReflectedTransitionAnnulus

#print axioms MathIR.YM.SU2WilsonReflectedTransitionAnnulus.excitedPairContrast_eq_reflectedKernel

#print axioms MathIR.YM.SU2WilsonReflectedTransitionAnnulus.reflectedKernel_le_near
#print axioms MathIR.YM.SU2WilsonReflectedTransitionAnnulus.excitedPairContrast_div_le_reflectedAnnulus
#print axioms MathIR.YM.SU2WilsonReflectedTransitionAnnulus.cylinderNormalizedPlaquette_excitedContrast_le_physicalAnnulus

#print axioms MathIR.YM.SU2WilsonReflectedTransitionAnnulus.exists_physicalAnnulus_uniform_remainder
