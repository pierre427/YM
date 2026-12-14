import MathIR.YM.SU2WilsonWindingBlockUpper
import MathIR.YM.SU2WilsonLowEnergyExteriorChessboard
import MathIR.YM.WilsonTimeMomentCertificate

/-!
# Stationary spatial defects in the winding block upper bound

The singleton chessboard tail controls the bare spatial plaquette mean
under the ground state, hence also under the middle marginal of the same
three-slice law. The remaining two temporal defects retain their original
Wilson joint law.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonWindingStationarySpatialDefect

open MeasureTheory
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.ResamplingTransferComparator
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2LowEnergyBadExteriorNonconcentration (IsLowEnergyRange)
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.SU2VolumeUniformLocalDoobEscape (incidentPlaqs incidentPlaqs_card_le)
open MathIR.YM.SU2WilsonLocalPlaqJumpMoment (edgeKineticDefect measurable_edgeKineticDefect
  edgeKineticDefect_nonneg edgeKineticDefect_le_two)
open MathIR.YM.SU2WilsonLowEnergyExteriorChessboard
open MathIR.YM.SU2WilsonWindingBlockUpper
open MathIR.YM.SU2WilsonWindingCentreCrossing (meanWindingObs)
open MathIR.YM.SU2WilsonWindingPivotDissipation
open MathIR.YM.SU2WilsonWindingPivotProduct
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.WilsonTimeMomentCertificate (barePlaquetteDefect)

noncomputable section

variable {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))] {β : ℝ}
local notation "L" => (2 * (2 * n))
local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S
local notation "Triple" => (Cfg × Cfg) × Cfg
local notation "Lines" => Fin L × Fin L
local notation "Obs" => BoundedMeasurableObs Cfg

/-- The actual stationary expectation of a singleton chessboard defect
indicator, tested by the unit ground-state observable. -/
theorem stationary_spatialDefect_tail_le (E : PrincipalEigenpair S β)
    (hβ : 1 / 30 ≤ β) {ε : ℝ} (hε : 0 < ε) (q : (spatialTorus3D L).Plaq) :
    (groundStateMeasure E).real (badSliceSet {q} ε) ≤ chessboardRho2 1 β ε := by
  have hrange : IsLowEnergyRange E 1 1 (1 : Obs) := by
    refine ⟨1, (fun U => ?_), by simp⟩
    rw [Function.iterate_one, doobMarkovOp_one]
  have hnorm : l2NormSq (groundStateMeasure E) (1 : Obs) = 1 := by
    simp [l2NormSq, BoundedMeasurableObs.coe_one, probReal_univ]
  have h := badSlice_l2Mass_le_chessboard_of_lowEnergyRange E hβ hε zero_lt_one {q} 1 hrange
  rw [hnorm, mul_one, one_pow, div_one, Finset.card_singleton] at h
  simpa [BoundedMeasurableObs.coe_one, setIntegral_const, smul_eq_mul] using h

/-- Convert the same-law singleton chessboard tail into an actual bare
spatial plaquette mean bound using its exact range `[0,2]`. -/
theorem stationary_spatialDefect_mean_le (E : PrincipalEigenpair S β)
    (hβ : 1 / 30 ≤ β) {ε : ℝ} (hε : 0 < ε) (q : (spatialTorus3D L).Plaq) :
    (∫ U, barePlaquetteDefect q U ∂groundStateMeasure E) ≤ ε + 2 * chessboardRho2 1 β ε := by
  let π := groundStateMeasure E
  let A : Set Cfg := badSliceSet {q} ε
  let D := barePlaquetteDefect q
  have hA : MeasurableSet A := measurableSet_badSliceSet {q} ε
  let I := A.indicator (fun _ : Cfg => (1 : ℝ))
  have hI : Integrable I π := (integrable_const _).indicator hA
  have hint : Integrable (fun U => ε + 2 * I U) π :=
    (integrable_const _).add (hI.const_mul 2)
  calc
    _ ≤ ∫ U, ε + 2 * I U ∂π := integral_mono (D.integrable _) hint (fun U => by
      by_cases hb : U ∈ A
      · have h : D U ≤ 2 := by
          change 1 - halfReTr (plaqHolonomy S U q) ≤ 2
          linarith [(halfReTr_mem_Icc (plaqHolonomy S U q)).1]
        change D U ≤ ε + 2 * A.indicator (fun _ => (1 : ℝ)) U
        rw [Set.indicator_of_mem hb, mul_one]
        linarith
      · have h : D U ≤ ε := by
          exact le_of_not_gt (fun hlt => hb ⟨q, Finset.mem_singleton_self q, hlt⟩)
        change D U ≤ ε + 2 * A.indicator (fun _ => (1 : ℝ)) U
        simpa only [Set.indicator_of_notMem hb, mul_zero, add_zero] using h)
    _ = ε + 2 * π.real A := by
      rw [integral_add (integrable_const _) (hI.const_mul 2), integral_const_mul, integral_const,
        probReal_univ, one_smul]
      unfold I
      rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (stationary_spatialDefect_tail_le E hβ hε q) (by norm_num))

/-- The same spatial estimate on the middle slice of the native stationary
Wilson law, using its exact middle marginal. -/
theorem midpoint_spatialDefect_mean_le (E : PrincipalEigenpair S β)
    (hβ : 1 / 30 ≤ β) {ε : ℝ} (hε : 0 < ε) (q : (spatialTorus3D L).Plaq) :
    (∫ p, barePlaquetteDefect q p.1.2 ∂threeSliceLaw E) ≤ ε + 2 * chessboardRho2 1 β ε := by
  rw [(vacuumThreeSliceLaw_threeSliceLaw E).marg_0 (barePlaquetteDefect q)]
  exact stationary_spatialDefect_mean_le E hβ hε q

/-- Both adjacent time plaquette defects on every diagonal pivot, averaged
over the transverse winding lines and the actual stationary triple. -/
def midpointTemporalDefectMean (E : PrincipalEigenpair S β) (d : Fin 3) : ℝ :=
  ∫ p, (∑ y : Lines, (edgeKineticDefect p.1.1 p.1.2 (windingDiagonalPivot d y) +
    edgeKineticDefect p.2 p.1.2 (windingDiagonalPivot d y))) / ((L : ℕ) : ℝ)^2 ∂threeSliceLaw E

set_option maxHeartbeats 1200000 in
/-- There are at most four incident spatial plaquettes per pivot. The
middle-slice part of the block defect budget has a volume-independent
chessboard estimate, leaving the actual temporal part explicit. -/
theorem midpointLocalDefectMean_le_temporal_add_spatial (E : PrincipalEigenpair S β)
    (hβ : 1 / 30 ≤ β) {ε : ℝ} (hε : 0 < ε) (d : Fin 3) :
    (∫ p, (∑ y : Lines, midpointLocalDefect (windingDiagonalPivot d y) p) /
        ((L : ℕ) : ℝ)^2 ∂threeSliceLaw E) ≤ midpointTemporalDefectMean E d +
      4 * (ε + 2 * chessboardRho2 1 β ε) := by
  let μ := threeSliceLaw E
  let t (y : Lines) (p : Triple) := edgeKineticDefect p.1.1 p.1.2 (windingDiagonalPivot d y) +
    edgeKineticDefect p.2 p.1.2 (windingDiagonalPivot d y)
  let s (y : Lines) (p : Triple) := ∑ q ∈ incidentPlaqs (windingDiagonalPivot d y),
    barePlaquetteDefect q p.1.2
  have ht (y : Lines) : Integrable (t y) μ := by
    let e := windingDiagonalPivot d y
    have hlink (j : Triple → Cfg) (hj : Continuous j) : Continuous (fun p => j p e) :=
      (continuous_apply e).comp hj
    have h0 := hlink _ (continuous_snd.comp continuous_fst)
    have hm := hlink _ (continuous_fst.comp continuous_fst)
    have hp := hlink _ continuous_snd
    have hc : Continuous (t y) := by
      unfold t edgeKineticDefect
      exact (continuous_const.sub (continuous_halfReTr.comp (hm.mul h0.inv))).add
        (continuous_const.sub (continuous_halfReTr.comp (hp.mul h0.inv)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq (q : (spatialTorus3D L).Plaq) : Integrable (fun p : Triple => barePlaquetteDefect q p.1.2) μ := by
    obtain ⟨M, hM⟩ := (barePlaquetteDefect q).bounded'
    refine Integrable.of_bound ((barePlaquetteDefect q).measurable'.comp
      (measurable_snd.comp measurable_fst)).aestronglyMeasurable M (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    exact hM _
  have hs (y : Lines) : Integrable (s y) μ := integrable_finsetSum _ (fun q _ => hq q)
  have htSum : Integrable (fun p => ∑ y : Lines, t y p) μ := integrable_finsetSum _ (fun y _ => ht y)
  have hsSum : Integrable (fun p => ∑ y : Lines, s y p) μ := integrable_finsetSum _ (fun y _ => hs y)
  have hsplit : (fun p : Triple => (∑ y : Lines, midpointLocalDefect (windingDiagonalPivot d y) p) /
      ((L : ℕ) : ℝ)^2) = fun p => (∑ y : Lines, t y p) / ((L : ℕ) : ℝ)^2 + (∑ y : Lines, s y p) / ((L : ℕ) : ℝ)^2 := by
    funext p
    change (∑ y : Lines, (t y p + s y p)) / ((L : ℕ) : ℝ)^2 = _
    rw [Finset.sum_add_distrib, add_div]
  rw [hsplit, integral_add (htSum.div_const _) (hsSum.div_const _)]
  apply add_le_add (le_refl (midpointTemporalDefectMean E d))
  rw [integral_div, integral_finsetSum _ (fun y _ => hs y)]
  have hL : 0 < ((L : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hb : 0 ≤ ε + 2 * chessboardRho2 1 β ε := by unfold chessboardRho2; positivity
  have hOne (y : Lines) : (∫ p, s y p ∂μ) ≤ 4 * (ε + 2 * chessboardRho2 1 β ε) := by
    unfold s
    rw [integral_finsetSum _ (fun q _ => hq q)]
    calc
      _ ≤ ∑ _q ∈ incidentPlaqs (windingDiagonalPivot d y),
          (ε + 2 * chessboardRho2 1 β ε) :=
        Finset.sum_le_sum fun q _ => midpoint_spatialDefect_mean_le E hβ hε q
      _ ≤ 4 * (ε + 2 * chessboardRho2 1 β ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast incidentPlaqs_card_le (windingDiagonalPivot d y)) hb
  calc
    _ ≤ (∑ _ : Lines, 4 * (ε + 2 * chessboardRho2 1 β ε)) / ((L : ℕ) : ℝ)^2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hOne y) (sq_nonneg ((L : ℕ) : ℝ))
    _ = _ := by
      have hcard : (Fintype.card Lines : ℝ) = ((L : ℕ) : ℝ)^2 := by simp [Fintype.card_prod, pow_two]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard,
        mul_div_cancel_left₀ _ (sq_pos_of_pos hL).ne']

/-- The actual winding block upper bound with the stationary spatial term
fully estimated on the same law. -/
theorem windingPivotDissipation_le_temporal_add_chessboard
    (E : PrincipalEigenpair S β) (hβ : 1 / 30 ≤ β) {ε : ℝ} (hε : 0 < ε) (d : Fin 3) :
    windingPivotDissipation (show 2 ≤ L by have := NeZero.pos (2 * n); omega) E d (meanWindingObs d) ≤
      (8 / (β + 4) + (midpointTemporalDefectMean E d +
        4 * (ε + 2 * chessboardRho2 1 β ε))) / ((L : ℕ) : ℝ)^2 := by
  have hL : 2 ≤ L := by have := NeZero.pos (2 * n); omega
  refine (windingPivotDissipation_le_midpointLocalDefects (by linarith) hL E d).trans ?_
  exact div_le_div_of_nonneg_right
    (add_le_add (le_refl _) (midpointLocalDefectMean_le_temporal_add_spatial E hβ hε d)) (sq_nonneg ((L : ℕ) : ℝ))

/-- At logarithmic threshold the spatial part is explicitly
`[96 log β + 8 C_chess²]/β` for the same stationary ground-state law. -/
theorem windingPivotDissipation_le_temporal_add_log_chessboard (E : PrincipalEigenpair S β)
    (hβ : 1 < β) (d : Fin 3) :
    windingPivotDissipation (show 2 ≤ L by have := NeZero.pos (2 * n); omega) E d (meanWindingObs d) ≤
      (8 / (β + 4) + (midpointTemporalDefectMean E d +
        (96 * Real.log β + 8 * C_chess^2) / β)) / ((L : ℕ) : ℝ)^2 := by
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hlog := Real.log_pos hβ
  have hε : 0 < 6 * ((1 : ℝ) + 3) * Real.log β / β := by positivity
  have h := windingPivotDissipation_le_temporal_add_chessboard E (by linarith) hε d
  rw [chessboardRho2_log_threshold hβ₀, Nat.cast_one, one_mul,
    show (-(1 : ℝ)) = (-1 : ℝ) from rfl, Real.rpow_neg_one] at h
  refine h.trans_eq ?_
  ring

#print axioms stationary_spatialDefect_mean_le
#print axioms midpointLocalDefectMean_le_temporal_add_spatial
#print axioms windingPivotDissipation_le_temporal_add_log_chessboard

end
end MathIR.YM.SU2WilsonWindingStationarySpatialDefect
