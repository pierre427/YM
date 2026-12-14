import MathIR.YM.SU2WilsonThermalTailPurity
import MathIR.YM.SU2WilsonWindingStationarySpatialDefect

/-!
# A Wilson chessboard bound for the actual thermal tail

Each positive transfer row pays two powers of its eigenvalue when a mark
is supported on a bad plaquette. Summing the original-period rows therefore
costs the excited partition two lattice steps earlier. Removing the
stationary row before summing retains the excited trace in this bound.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonChessboardThermalTail

open MeasureTheory
open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2FixedSlicePressureAndExcitedTrace
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2LowIncomingPlaquetteRows
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PeriodicBarePlaquetteTransition
open MathIR.YM.SU2PeriodicCylinderClusterLift
open MathIR.YM.SU2PeriodicGlueballVacuumWindow
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.SU2PeriodicPartitionPurity
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.SU2WilsonEarlierThermalContrast
open MathIR.YM.SU2WilsonLowEnergyExteriorChessboard
open MathIR.YM.SU2WilsonPhysicalBandExclusion
open MathIR.YM.SU2WilsonRelativeVarianceThermal
open MathIR.YM.SU2WilsonStationaryCylinderVariance
open MathIR.YM.SU2WilsonThermalTailPurity
open MathIR.YM.SU2WilsonWindingStationarySpatialDefect
open MathIR.YM.ThermalPartitionPurity
open MathIR.YM.WilsonTimeMomentCertificate (barePlaquetteDefect centeredBarePlaquetteDefect)

noncomputable section

variable {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))] {β : ℝ}
local notation "S" => spatialTorus3D (2 * (2 * n))
local notation "Cfg" => SpatialConfig S
local notation "Obs" => BoundedMeasurableObs Cfg

private theorem badPlaquette_row_normSq_le (hβ : 1/30 ≤ β) (hβ₀ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (q : (spatialTorus3D (2 * (2 * n))).Plaq) {ε : ℝ} (hε : 0 < ε)
    (g : Obs) (hg : IsGaugeInvariantObs S g) {B : ℝ} (hB : ∀ U, |g U| ≤ B)
    (hsupport : ∀ U, U ∉ badSliceSet {q} ε → g U = 0) (i : physPosIdx S hβ₀) :
    ‖sliceMulPhysOp S g hg (physEigenvec S hβ₀ i.1)‖^2 ≤
      B^2 * chessboardRho2 1 β ε / (transferValue S hβ₀ E i)^2 := by
  obtain ⟨f, hf, _, hone, hEig⟩ := physEigenvec_exists_doobEigenObs hβ₀ E i.1 i.2
  let μ := groundStateMeasure E
  let A := badSliceSet {q} ε
  have hA := measurableSet_badSliceSet {q} ε
  have hf2 : Integrable (fun U => (f U)^2) μ := (f.pow 2).integrable μ
  have hgf2 : Integrable (fun U => ((g*f) U)^2) μ := ((g*f).pow 2).integrable μ
  have hpt (U : Cfg) : ((g*f) U)^2 ≤ B^2 * A.indicator (fun V => (f V)^2) U := by
    change (g U * f U)^2 ≤ _
    rw [mul_pow]
    by_cases hU : U ∈ A
    · rw [Set.indicator_of_mem hU]
      exact mul_le_mul_of_nonneg_right (by
        rw [← sq_abs (g U)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB U) 2) (sq_nonneg _)
    · rw [Set.indicator_of_notMem hU, hsupport U hU]
      simp
  have hh := integral_mono hgf2 ((hf2.indicator hA).const_mul (B^2)) hpt
  rw [integral_const_mul, integral_indicator hA] at hh
  have htail := eigenObs_badSlice_l2Mass_le_chessboard hβ hε E {q} (by simp)
    f (div_pos i.2 E.r0_pos).ne' hEig
  simp only [Finset.card_singleton, hone, mul_one] at htail
  rw [← transferValue_eq_ratio S hβ₀ E i] at htail
  rw [sliceMulPhysOp_normSq_eq_doob E _ g f hg hf]
  exact hh.trans ((mul_le_mul_of_nonneg_left htail (sq_nonneg B)).trans_eq (by ring))

/-- For a mark supported on the bad event of one spatial plaquette, the
actual target-period cylinder excess is controlled by the excited trace
two lattice steps earlier. Both second moments use the same mark. -/
theorem endpointExcess_le_singleton_chessboard_excZ_prev
    (hβ : 1/30 ≤ β) (hβ₀ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (q : (spatialTorus3D (2 * (2 * n))).Plaq) {ε : ℝ} (hε : 0 < ε)
    (g : Obs) (hg : IsGaugeInvariantObs S g) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |g U| ≤ B)
    (hsupport : ∀ U, U ∉ badSliceSet {q} ε → g U = 0)
    {R : ℕ} [NeZero R] (hR : 4 ≤ R) :
    Zth (physExcitationEnergy S hβ₀ E) (R : ℝ) * periodicObservation S β g R 0 -
        ∫ U, (g U)^2 ∂groundStateMeasure E ≤
      B^2 * chessboardRho2 1 β ε *
        excZ (physExcitationEnergy S hβ₀ E) ((R - 2 : ℕ) : ℝ) (physZeroIdx S hβ₀ E) := by
  classical
  let I := physPosIdx S hβ₀
  let i₀ := physZeroIdx S hβ₀ E
  let e := physExcitationEnergy S hβ₀ E
  let ρ := transferValue S hβ₀ E
  let N (i : I) := ‖sliceMulPhysOp S g hg (physEigenvec S hβ₀ i.1)‖^2
  let C := B^2 * chessboardRho2 1 β ε
  let x (i : I) := if i = i₀ then 0 else ρ i ^ R * N i
  let y (i : I) := if i = i₀ then 0 else ρ i ^ (R-2)
  have hR₂ : 2 ≤ R := by omega
  have hP : 2 ≤ R-2 := by omega
  haveI : NeZero (R-2) := ⟨by omega⟩
  have hρ (i : I) : 0 < ρ i := Real.exp_pos _
  have hyBase : Summable (fun i : I => ρ i ^ (R-2)) := by
    simpa only [ρ, transferValue_pow] using (physZth_eq_normalized_seamGauge S hβ₀ E (R-2) hP).1
  have hy : Summable y := hyBase.of_nonneg_of_le
    (fun i => by
      dsimp only [y]
      split <;> [exact le_rfl; exact pow_nonneg (hρ i).le _])
    (fun i => by
      dsimp only [y]
      split <;> [exact pow_nonneg (hρ i).le _; exact le_rfl])
  have hx0 (i : I) : 0 ≤ x i := by
    dsimp only [x]
    split <;> [exact le_rfl; exact mul_nonneg (pow_nonneg (hρ i).le _) (sq_nonneg _)]
  have hxy (i : I) : x i ≤ C * y i := by
    dsimp only [x, y]
    split_ifs with hi
    · rw [mul_zero]
    · have h := badPlaquette_row_normSq_le hβ hβ₀ E q hε g hg hB hsupport i
      change N i ≤ C / (ρ i)^2 at h
      calc
        _ ≤ ρ i ^ R * (C / (ρ i)^2) := mul_le_mul_of_nonneg_left h (pow_nonneg (hρ i).le _)
        _ = C * ρ i ^ (R-2) := by
          have hp : R = (R-2)+2 := by omega
          nth_rw 1 [hp, pow_add]
          field_simp [(hρ i).ne']
  have hx := (hy.mul_left C).of_nonneg_of_le hx0 hxy
  have hh := hx.tsum_le_tsum hxy (hy.mul_left C)
  rw [tsum_mul_left] at hh
  have hrow := periodicEndpoint_eq_stationaryMoment_add_excitedRows hβ₀ E g hg hB0 hB R hR₂
  change Zth e (R : ℝ) * periodicObservation S β g R 0 =
    (∫ U, (g U)^2 ∂groundStateMeasure E) + ∑' i : I, if i = i₀ then 0 else
      Real.exp (-((R : ℝ) * e i)) * N i at hrow
  have hrow' : Zth e (R : ℝ) * periodicObservation S β g R 0 =
      (∫ U, (g U)^2 ∂groundStateMeasure E) + ∑' i, x i := by
    simpa only [x, ρ, e, transferValue_pow] using hrow
  rw [hrow', add_sub_cancel_left]
  change (∑' i, x i) ≤ C * excZ e ((R-2 : ℕ) : ℝ) i₀
  simpa only [y, ρ, e, transferValue_pow, excZ] using hh

/-- Amplitude cap for the stationary-centered native plaquette; an
uncapped value must lie on the marked bad-plaquette event. -/
def chessboardPlaquetteCap (β ε : ℝ) : ℝ :=
  β * (ε + 2 * chessboardRho2 1 β ε)

omit [NeZero (2 * n)] in
private theorem barePlaquette_range (q : (spatialTorus3D (2 * (2 * n))).Plaq) (U : Cfg) :
    0 ≤ barePlaquetteDefect q U ∧ barePlaquetteDefect q U ≤ 2 := by
  have h := halfReTr_mem_Icc (plaqHolonomy S U q)
  change 0 ≤ 1 - halfReTr (plaqHolonomy S U q) ∧
    1 - halfReTr (plaqHolonomy S U q) ≤ 2
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- The actual same-period native tail excess uses no separate marked
measurement. Its upper bound is the lagged excited trace and the singleton
chessboard coefficient. -/
theorem nativePlaquetteSquaredTail_excess_le_chessboard
    (hβ : 1/30 ≤ β) (hβ₀ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (q : (spatialTorus3D (2 * (2 * n))).Plaq) {ε : ℝ} (hε : 0 < ε)
    {R : ℕ} [NeZero R] (hR : 4 ≤ R) :
    let f := β • centeredBarePlaquetteDefect E q
    let tail := squaredTailMark f (chessboardPlaquetteCap β ε)
    Zth (physExcitationEnergy S hβ₀ E) (R : ℝ) * periodicObservation S β tail R 0 -
        ∫ U, (tail U)^2 ∂groundStateMeasure E ≤
      (2*β)^2 * chessboardRho2 1 β ε *
        excZ (physExcitationEnergy S hβ₀ E) ((R - 2 : ℕ) : ℝ) (physZeroIdx S hβ₀ E) := by
  intro f tail
  let K := chessboardPlaquetteCap β ε
  let c := ∫ U, barePlaquetteDefect q U ∂groundStateMeasure E
  have hc0 : 0 ≤ c := integral_nonneg fun U => (barePlaquette_range q U).1
  have hc2 : c ≤ 2 := by
    have h := integral_mono ((barePlaquetteDefect q).integrable (groundStateMeasure E))
      (integrable_const (2 : ℝ)) (fun U => (barePlaquette_range q U).2)
    simpa using h
  have hc := stationary_spatialDefect_mean_le E hβ hε q
  have hχ : 0 ≤ chessboardRho2 1 β ε := by unfold chessboardRho2; positivity
  have hfg (U : Cfg) : f U = β * (barePlaquetteDefect q U - c) := by
    change β * (barePlaquetteDefect q U - c*1) = _
    rw [mul_one]
  have hK : 0 ≤ K := mul_nonneg hβ₀ (by linarith [hε])
  have habs (U : Cfg) : |tail U| ≤ 2*β := by
    change |Real.sqrt (max 0 ((f U)^2 - K^2))| ≤ _
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (Real.sqrt_le_sqrt (max_le (sq_nonneg _) (sub_le_self _ (sq_nonneg K)))).trans ?_
    rw [Real.sqrt_sq_eq_abs, hfg, abs_mul, abs_of_nonneg hβ₀]
    have hbound : |barePlaquetteDefect q U - c| ≤ 2 :=
      abs_le.mpr ⟨by linarith [(barePlaquette_range q U).1], by linarith [(barePlaquette_range q U).2]⟩
    exact (mul_le_mul_of_nonneg_left hbound hβ₀).trans_eq (mul_comm β 2)
  have hsupport (U : Cfg) (hU : U ∉ badSliceSet {q} ε) : tail U = 0 := by
    have hd : barePlaquetteDefect q U ≤ ε := le_of_not_gt (fun h => hU ⟨q, Finset.mem_singleton_self q, h⟩)
    have hc' : c ≤ ε + 2 * chessboardRho2 1 β ε := hc
    have hab : |barePlaquetteDefect q U - c| ≤ ε + 2 * chessboardRho2 1 β ε :=
      abs_le.mpr ⟨by linarith [(barePlaquette_range q U).1], by linarith⟩
    have hf : |f U| ≤ K := by
      rw [hfg, abs_mul, abs_of_nonneg hβ₀]
      exact mul_le_mul_of_nonneg_left hab hβ₀
    have hsq : (f U)^2 ≤ K^2 := by
      rw [← sq_abs (f U)]
      exact pow_le_pow_left₀ (abs_nonneg _) hf 2
    change Real.sqrt (max 0 ((f U)^2 - K^2)) = 0
    rw [max_eq_left (sub_nonpos.mpr hsq), Real.sqrt_zero]
  have hgt : IsGaugeInvariantObs S tail :=
    squaredTailMark_gauge f (centeredBarePlaquetteDefect_gaugeInvariant E q β) K
  exact endpointExcess_le_singleton_chessboard_excZ_prev hβ hβ₀ E q hε tail hgt
    (by positivity) habs hsupport hR

omit [NeZero (2 * n)] in
private theorem excZ_le_prev (hβ₀ : 0 ≤ β) (E : PrincipalEigenpair S β)
    {R : ℕ} [NeZero R] (hR : 4 ≤ R) :
    excZ (physExcitationEnergy S hβ₀ E) (R : ℝ) (physZeroIdx S hβ₀ E) ≤
      excZ (physExcitationEnergy S hβ₀ E) ((R-2 : ℕ) : ℝ) (physZeroIdx S hβ₀ E) := by
  classical
  let e := physExcitationEnergy S hβ₀ E
  let i₀ := physZeroIdx S hβ₀ E
  have hQ : 2 ≤ R-2 := by omega
  haveI : NeZero (R-2) := ⟨by omega⟩
  have hs {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
      Summable (fun i : physPosIdx S hβ₀ => if i = i₀ then 0 else Real.exp (-((k : ℝ) * e i))) :=
    (physZth_eq_normalized_seamGauge S hβ₀ E k hk).1.of_nonneg_of_le
      (fun i => by split <;> positivity)
      (fun i => by split <;> [positivity; exact le_rfl])
  unfold excZ
  refine (hs (show 2 ≤ R by omega)).tsum_le_tsum (fun i => ?_) (hs hQ)
  split_ifs
  · exact le_rfl
  · exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le _ _)) (physExcitationEnergy_nonneg S hβ₀ E i)))

/-- The original signed excess now costs only the unmarked excited trace
two time steps earlier. The cap and the tail both use the actual
stationary-centered native plaquette. -/
theorem nativePlaquetteThermalExcess_le_chessboard_prev_excZ
    (hβ : 1/30 ≤ β) (hβ₀ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (q : (spatialTorus3D (2 * (2 * n))).Plaq) {ε : ℝ} (hε : 0 < ε)
    {R u v : ℕ} [NeZero R] (hR : 4 ≤ R) (hu : 1 ≤ u) (hmid : 2 * u + v ≤ R) :
    nativePlaquetteThermalExcess hβ₀ E q hu hmid ≤
      ((v : ℝ) / ((u : ℝ) + 1)) *
        (chessboardPlaquetteCap β ε ^ 2 + (2*β)^2 * chessboardRho2 1 β ε) *
        excZ (physExcitationEnergy S hβ₀ E) ((R-2 : ℕ) : ℝ) (physZeroIdx S hβ₀ E) := by
  let f := β • centeredBarePlaquetteDefect E q
  let hf := centeredBarePlaquetteDefect_gaugeInvariant E q β
  let K := chessboardPlaquetteCap β ε
  let Z := Zth (physExcitationEnergy S hβ₀ E) (R : ℝ)
  let A := (v : ℝ) / ((u : ℝ) + 1)
  let P := excZ (physExcitationEnergy S hβ₀ E) ((R-2 : ℕ) : ℝ) (physZeroIdx S hβ₀ E)
  have hR₂ : 2 ≤ R := by omega
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have h := excitedPairContrast_le_endpoint_sub_stationaryMoment hβ₀ E f hf hR₂ hmid
  have hcap := endpointExcess_le_cap_add_tail_excess hβ₀ E f hf K hR₂
  have htail := nativePlaquetteSquaredTail_excess_le_chessboard hβ hβ₀ E q hε hR
  have hex := excZ_le_prev hβ₀ E hR
  rw [nativePlaquetteThermalExcess_eq_excitedPairContrast]
  change excitedPairContrast S hβ₀ E f hf R u v ≤ A * (K^2 + (2*β)^2 * chessboardRho2 1 β ε) * P
  calc
    _ ≤ A * (Z * periodicObservation S β f R 0 - ∫ U, (f U)^2 ∂groundStateMeasure E) := h
    _ ≤ A * (K^2 * P + ((2*β)^2 * chessboardRho2 1 β ε * P)) := by
      refine mul_le_mul_of_nonneg_left (hcap.trans ?_) hA
      exact add_le_add (mul_le_mul_of_nonneg_left hex (sq_nonneg _)) htail
    _ = _ := by ring

/-- The coefficient at the logarithmic chessboard cap, after paying the
two-step trace shift. Its dominant factor is quadratic in `log β`. -/
def chessboardThermalLogCoefficient (β : ℝ) : ℝ :=
  (36 * Real.log β + 2 * C_chess^2 / β^2)^2 + 4 * C_chess^2 / β

theorem chessboardThermalLogCoefficient_nonneg {β : ℝ} (hβ : 0 < β) :
    0 ≤ chessboardThermalLogCoefficient β := by unfold chessboardThermalLogCoefficient; positivity

private theorem chessboard_log_coefficient (hβ : 0 < β) :
    let ε := 36 * Real.log β / β
    chessboardPlaquetteCap β ε ^ 2 + (2*β)^2 * chessboardRho2 1 β ε =
      chessboardThermalLogCoefficient β := by
  intro ε
  have hχ : chessboardRho2 1 β ε = C_chess^2 / β^3 := by
    have he : 6 * ((3 : ℝ) + 3) * Real.log β / β = ε := by dsimp only [ε]; ring
    have h := chessboardRho2_log_threshold (p := 3) hβ 1
    rw [he, Nat.cast_one, one_mul, Real.rpow_neg hβ.le, Real.rpow_ofNat,
      ← div_eq_mul_inv] at h
    exact h
  unfold chessboardPlaquetteCap chessboardThermalLogCoefficient
  rw [hχ]
  dsimp only [ε]
  field_simp [hβ.ne']
  ring

/-- At the logarithmic cap the original marked contrast needs only
the excited partition two steps earlier. -/
theorem nativePlaquetteThermalExcess_le_logCoefficient_prev_excZ
    (hβ : 1 < β) (E : PrincipalEigenpair S β) (p : (spatialTorus3D (2 * (2 * n))).Plaq)
    {R u v : ℕ} [NeZero R] (hR : 4 ≤ R) (hu : 1 ≤ u) (hmid : 2 * u + v ≤ R) :
    nativePlaquetteThermalExcess (zero_le_one.trans hβ.le) E p hu hmid ≤
      ((v : ℝ) / ((u : ℝ) + 1)) * chessboardThermalLogCoefficient β *
        excZ (physExcitationEnergy S (zero_le_one.trans hβ.le) E) ((R-2 : ℕ) : ℝ)
          (physZeroIdx S (zero_le_one.trans hβ.le) E) := by
  have hb : 0 < β := zero_lt_one.trans hβ
  have hε : 0 < 36 * Real.log β / β := by
    exact div_pos (mul_pos (by norm_num) (Real.log_pos hβ)) hb
  have h := nativePlaquetteThermalExcess_le_chessboard_prev_excZ (by linarith : 1/30 ≤ β)
    hb.le E p hε hR hu hmid
  rwa [chessboard_log_coefficient hb] at h

/-- One bare purity measurement on the two-step-shorter rectangle suffices
for the whole original native marked contrast. -/
theorem nativePlaquetteThermalExcess_le_logCoefficient_prev_purity
    (hβ : 1 < β) (E : PrincipalEigenpair S β) (p : (spatialTorus3D (2 * (2 * n))).Plaq)
    {R u v : ℕ} [NeZero R] [NeZero (R-2)] [NeZero (2 * (R-2))]
    (hR : 4 ≤ R) (hu : 1 ≤ u) (hmid : 2 * u + v ≤ R)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hpur : twoLevelPurity q ≤ allLinksZ S β (2 * (R-2)) / (allLinksZ S β (R-2))^2) :
    nativePlaquetteThermalExcess (zero_le_one.trans hβ.le) E p hu hmid ≤
      ((v : ℝ) / ((u : ℝ) + 1)) * chessboardThermalLogCoefficient β * q := by
  have hb : 0 < β := zero_lt_one.trans hβ
  have hexc := (allLinksZ_purity_controls_excitation S (spatialTorus3D_p0_injective _) hb.le E
    (R-2) (by omega) hq hq₁ hpur).1
  exact (nativePlaquetteThermalExcess_le_logCoefficient_prev_excZ hβ E p hR hu hmid).trans
    (mul_le_mul_of_nonneg_left hexc
      (mul_nonneg (by positivity) (chessboardThermalLogCoefficient_nonneg hb)))


/-- The same-period cylinder-normalized thermal contrast now needs only
the lagged bare purity. No independent marked tail assumption remains. -/
theorem cylinderNormalizedPlaquette_thermal_le_logCoefficient_prev_purity
    (hβ : 1 < β) (E : PrincipalEigenpair S β) (p : (spatialTorus3D (2 * (2 * n))).Plaq)
    {R t s u v : ℕ} [NeZero R] [NeZero (R-2)] [NeZero (2 * (R-2))]
    (hR : 4 ≤ R) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ht : u+v-1 ≤ t) (hmid : 2*t+s ≤ R) (hlegs : 2*u+v ≤ 2*t+s)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hpur : twoLevelPurity q ≤ allLinksZ S β (2 * (R-2)) / (allLinksZ S β (R-2))^2) :
    let hβ₀ := zero_le_one.trans hβ.le
    let f := cylinderVarianceNormalizedPlaquette S β R p
    let hf := cylinderVarianceNormalizedPlaquette_gauge (β := β) R p
    let Z := Zth (physExcitationEnergy S hβ₀ E) (R : ℝ)
    excitedPairContrast S hβ₀ E f hf R t s / Z ≤
      (256 * (s : ℝ) / ((u : ℝ) + 1)) * (chessboardThermalLogCoefficient β * q) := by
  dsimp only
  have hL : 2 ≤ 2 * (2 * n) := by have := NeZero.pos (2*n); omega
  have hcomp := cylinderNormalizedPlaquette_thermal_le_earlier_native_excess hL hβ.le E p
    hu hv ht hmid hlegs
  have hnative := nativePlaquetteThermalExcess_le_logCoefficient_prev_purity hβ E p hR hu
    (hlegs.trans hmid) hq hq₁ hpur
  have hv' : (v : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < v)).ne'
  exact hcomp.trans ((mul_le_mul_of_nonneg_left hnative (by positivity)).trans_eq (by field_simp [hv']))

/-- The lagged bare purity controls the actual normalized thermal term at
fixed physical lag and bounded physical stride. The product of the purity
surplus estimate and the explicit logarithmic coefficient is the only
remaining small quantity in this inequality. -/
theorem cylinderNormalizedPlaquette_thermal_physical_le_prev_purity
    (hβ : 1 < β) (E : PrincipalEigenpair S β) (p : (spatialTorus3D (2 * (2 * n))).Plaq)
    {R t s u v : ℕ} [NeZero R] [NeZero (R-2)] [NeZero (2 * (R-2))]
    (hR : 4 ≤ R) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ht : u+v-1 ≤ t) (hmid : 2*t+s ≤ R) (hlegs : 2*u+v ≤ 2*t+s)
    {a τ δ q : ℝ} (ha : 0 < a) (hτ : 0 < τ) (hfit : τ ≤ a * ((u : ℝ) + 1))
    (hstep : a * (s : ℝ) ≤ δ) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hpur : twoLevelPurity q ≤ allLinksZ S β (2 * (R-2)) / (allLinksZ S β (R-2))^2) :
    let hβ₀ := zero_le_one.trans hβ.le
    let f := cylinderVarianceNormalizedPlaquette S β R p
    let hf := cylinderVarianceNormalizedPlaquette_gauge (β := β) R p
    let Z := Zth (physExcitationEnergy S hβ₀ E) (R : ℝ)
    excitedPairContrast S hβ₀ E f hf R t s / Z ≤
      (256 * (δ / τ)) * chessboardThermalLogCoefficient β * q := by
  intro hβ₀ f hf Z
  have h := cylinderNormalizedPlaquette_thermal_le_logCoefficient_prev_purity
    hβ E p hR hu hv ht hmid hlegs hq hq₁ hpur
  have hδ : 0 ≤ δ := (mul_nonneg ha.le (Nat.cast_nonneg s)).trans hstep
  have hratio : (s : ℝ) / ((u : ℝ) + 1) ≤ δ / τ := by
    calc
      _ = (a * (s : ℝ)) / (a * ((u : ℝ) + 1)) := by rw [mul_div_mul_left _ _ ha.ne']
      _ ≤ δ / (a * ((u : ℝ) + 1)) := div_le_div_of_nonneg_right hstep (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left hδ hτ hfit
  have hcoeff := chessboardThermalLogCoefficient_nonneg (zero_lt_one.trans hβ)
  calc
    _ ≤ (256 * (s : ℝ) / ((u : ℝ) + 1)) * (chessboardThermalLogCoefficient β * q) := h
    _ = (256 * ((s : ℝ) / ((u : ℝ) + 1))) * chessboardThermalLogCoefficient β * q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hratio (by norm_num)) hcoeff) hq

end

end MathIR.YM.SU2WilsonChessboardThermalTail

#print axioms MathIR.YM.SU2WilsonChessboardThermalTail.endpointExcess_le_singleton_chessboard_excZ_prev
#print axioms MathIR.YM.SU2WilsonChessboardThermalTail.nativePlaquetteSquaredTail_excess_le_chessboard

#print axioms MathIR.YM.SU2WilsonChessboardThermalTail.nativePlaquetteThermalExcess_le_logCoefficient_prev_purity
#print axioms MathIR.YM.SU2WilsonChessboardThermalTail.cylinderNormalizedPlaquette_thermal_le_logCoefficient_prev_purity

#print axioms MathIR.YM.SU2WilsonChessboardThermalTail.cylinderNormalizedPlaquette_thermal_physical_le_prev_purity
