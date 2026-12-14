import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathIR.YM.SU2UnitaryTraceChessboardEscapeBridge
import MathIR.YM.SU2LowEnergyMultiscaleCoercivityBridge
import MathIR.YM.SU2FixedPhysicalBadBlockBudgetBridge

/-!
# Wilson exterior mass on the inverse-transfer range

The marked chessboard estimate bounds the adjoint of the transfer followed
by restriction to a spatial plaquette event. On the stationary Wilson law,
this controls the squared mass of any vector in a suitably norm-controlled
transfer range. The range contains single eigenfunctions and accommodates
superpositions with the same lower spectral cutoff.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.ResamplingTransferComparator
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2LowEnergyBadExteriorNonconcentration
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.BridgeOneColorFactorization
open MathIR.YM.SU2FixedPhysicalBadBlockBudget
open MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar
open MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction

namespace MathIR.YM.SU2WilsonLowEnergyExteriorChessboard

noncomputable section

variable {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))] {β : ℝ}

local notation "L" => (2 * (2 * n))
local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S
local notation "Obs" => BoundedMeasurableObs Cfg

omit [NeZero (2 * n)] in
/-- A bound on transfer after restriction controls the squared stationary
mass in that event on the norm-controlled inverse-transfer range. -/
theorem l2Mass_le_of_lowEnergyRange_of_restriction
    (E : PrincipalEigenpair S β) {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 < θ)
    (B : Set Cfg) (hB : MeasurableSet B)
    (hMark : ∀ f : Obs, l2NormSq (groundStateMeasure E) (doobMarkovOp E (indObs B hB * f)) ≤
      C * l2NormSq (groundStateMeasure E) (indObs B hB * f))
    (f : Obs) (hf : IsLowEnergyRange E 1 θ f) :
    ∫ U in B, (f U)^2 ∂groundStateMeasure E ≤ C / θ^2 * l2NormSq (groundStateMeasure E) f := by
  obtain ⟨g, hg, hnorm⟩ := hf
  have hfg : f = doobMarkovOp E g := by
    ext U
    exact hg U
  let π := groundStateMeasure E
  let u := indObs B hB * f
  have hmass : ∫ U in B, (f U)^2 ∂π = l2NormSq π u := by
    rw [← integral_indicator hB]
    unfold l2NormSq
    congr 1
    funext U
    change B.indicator (fun U => (f U)^2) U = (indObs B hB U * f U)^2
    by_cases hU : U ∈ B <;> simp [indObs_apply, hU]
  have hpair : l2Inner π u f = l2NormSq π u := by
    unfold l2Inner l2NormSq
    congr 1
    funext U
    change (indObs B hB U * f U) * f U = (indObs B hB U * f U)^2
    by_cases hU : U ∈ B <;> simp [indObs_apply, hU, pow_two]
  have hdual : l2Inner π (doobMarkovOp E u) g = l2NormSq π u := by
    rw [← doobMarkovOp_selfAdjoint E u g, ← hfg, hpair]
  have hcs := l2Inner_sq_le_l2NormSq_mul π (doobMarkovOp E u) g
  rw [hdual] at hcs
  have hprod := hcs.trans (mul_le_mul_of_nonneg_right (hMark f) (l2NormSq_nonneg π g))
  have hcancel : l2NormSq π u ≤ C * l2NormSq π g := by
    rcases eq_or_lt_of_le (l2NormSq_nonneg π u) with hz | hpos
    · rw [← hz]
      exact mul_nonneg hC (l2NormSq_nonneg π g)
    · apply le_of_mul_le_mul_left _ hpos
      simpa only [pow_two, mul_left_comm, mul_comm, mul_assoc] using hprod
  rw [hmass]
  refine hcancel.trans ?_
  calc
    _ = C / θ^2 * (θ^2 * l2NormSq π g) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (div_nonneg hC (sq_nonneg θ))

private theorem badSlice_l2Mass_le_chessboard_of_lowEnergyRange_nonempty
    (E : PrincipalEigenpair S β) {ε θ : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε) (hθ : 0 < θ)
    (Q : Finset (spatialTorus3D L).Plaq) (hQ : 0 < Q.card)
    (f : Obs) (hf : IsLowEnergyRange E 1 θ f) :
    ∫ U in badSliceSet Q ε, (f U)^2 ∂groundStateMeasure E ≤
      chessboardRho2 Q.card β ε / θ^2 * l2NormSq (groundStateMeasure E) f := by
  have hβ₀ : 0 ≤ β := by linarith only [hβ]
  refine l2Mass_le_of_lowEnergyRange_of_restriction E ?_ hθ
    (badSliceSet Q ε) (measurableSet_badSliceSet Q ε) ?_ f hf
  · unfold chessboardRho2
    positivity
  · exact doobMarkovOp_badSlice_l2NormSq_le_chessboard hβ hε E Q hQ

theorem badSlice_l2Mass_le_chessboard_of_lowEnergyRange
    (E : PrincipalEigenpair S β) {ε θ : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε) (hθ : 0 < θ)
    (Q : Finset (spatialTorus3D L).Plaq) (f : Obs) (hf : IsLowEnergyRange E 1 θ f) :
    ∫ U in badSliceSet Q ε, (f U)^2 ∂groundStateMeasure E ≤
      chessboardRho2 Q.card β ε / θ^2 * l2NormSq (groundStateMeasure E) f := by
  by_cases hQ : 0 < Q.card
  · exact badSlice_l2Mass_le_chessboard_of_lowEnergyRange_nonempty E hβ hε hθ Q hQ f hf
  · have he : Q = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he, badSliceSet, chessboardRho2]

omit [NeZero (2 * n)] in
private theorem setIntegral_sq_preimage (E : PrincipalEigenpair S β)
    {D : Set Cfg} (hD : MeasurableSet D) (f : Obs)
    {Y : ThreeSliceConfig S → Cfg} (hY : Measurable Y)
    (hMarg : ∀ g : Obs, ∫ p, g (Y p) ∂threeSliceLaw E = ∫ U, g U ∂groundStateMeasure E) :
    ∫ p in Y ⁻¹' D, (f (Y p))^2 ∂threeSliceLaw E =
      ∫ U in D, (f U)^2 ∂groundStateMeasure E := by
  rw [← integral_indicator (hY hD), ← integral_indicator hD]
  have h (U : Cfg) : D.indicator (fun U => (f U)^2) U = (indObs D hD * (f.pow 2)) U := by
    change _ = indObs D hD U * (f U)^2
    by_cases hU : U ∈ D <;> simp [indObs_apply, hU]
  have h₁ : (Y ⁻¹' D).indicator (fun p => (f (Y p))^2) =
      fun p => (indObs D hD * (f.pow 2)) (Y p) := by
    funext p
    exact h (Y p)
  rw [h₁, hMarg]
  exact integral_congr_ae (Eventually.of_forall fun U => (h U).symm)

/-- Bounds the actual three-slice exterior-weighted squared mass whenever
the adverse event forces a defect on one of the tagged middle-slice plaquettes. -/
theorem weightedBadMass_le_chessboard_of_lowEnergyRange
    (E : PrincipalEigenpair S β) {ε θ : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε) (hθ : 0 < θ)
    (Good : ShiftClass → Set (ThreeSliceConfig S)) (s : ShiftClass)
    (Q : Finset (spatialTorus3D L).Plaq) (hsub : (Good s)ᶜ ⊆ Y0 ⁻¹' badSliceSet Q ε)
    (f : Obs) (hf : IsLowEnergyRange E 1 θ f) :
    weightedBadMass E Good f s ≤
      chessboardRho2 Q.card β ε / θ^2 * l2NormSq (groundStateMeasure E) f := by
  unfold weightedBadMass
  calc
    _ ≤ ∫ p in Y0 ⁻¹' badSliceSet Q ε, (f (Y0 p))^2 ∂threeSliceLaw E :=
      setIntegral_mono_set (memLp_obs_Y0 E f).integrable_sq.integrableOn
        (Eventually.of_forall fun p => sq_nonneg (f (Y0 p))) (Eventually.of_forall hsub)
    _ = ∫ U in badSliceSet Q ε, (f U)^2 ∂groundStateMeasure E :=
      setIntegral_sq_preimage E (measurableSet_badSliceSet Q ε) f
        (vacuumThreeSliceLaw_threeSliceLaw E).meas_0 (vacuumThreeSliceLaw_threeSliceLaw E).marg_0
    _ ≤ _ := badSlice_l2Mass_le_chessboard_of_lowEnergyRange E hβ hε hθ Q f hf

private theorem adjacentSlice_weighted_badSlice_le
    (E : PrincipalEigenpair S β) {ε θ : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε) (hθ : 0 < θ)
    (Q : Finset (spatialTorus3D L).Plaq) (f : Obs) (hf : IsLowEnergyRange E 1 θ f)
    {Y : ThreeSliceConfig S → Cfg} (hY : Measurable Y)
    (hMarg : ∀ g : Obs, ∫ p, g (Y p) ∂threeSliceLaw E = ∫ U, g U ∂groundStateMeasure E)
    (hStep : ∫ p, f (Y0 p) * f (Y p) ∂threeSliceLaw E =
      l2Inner (groundStateMeasure E) f (doobMarkovOp E f)) :
    ∫ p in Y ⁻¹' badSliceSet Q ε, (f (Y0 p))^2 ∂threeSliceLaw E ≤
      2 * (chessboardRho2 Q.card β ε / θ^2 * l2NormSq (groundStateMeasure E) f) +
      4 * (l2NormSq (groundStateMeasure E) f -
        l2Inner (groundStateMeasure E) f (doobMarkovOp E f)) := by
  let μ := threeSliceLaw E
  let π := groundStateMeasure E
  let A := Y ⁻¹' badSliceSet Q ε
  have hA : MeasurableSet A := hY (measurableSet_badSliceSet Q ε)
  have ht := vacuumThreeSliceLaw_threeSliceLaw E
  have h0 := memLp_two_obs_comp (μ := μ) f ht.meas_0
  have h1 := memLp_two_obs_comp (μ := μ) f hY
  have hdiff : Integrable (fun p => (f (Y0 p) - f (Y p))^2) μ := (h0.sub h1).integrable_sq
  have hdiffInt : ∫ p, (f (Y0 p) - f (Y p))^2 ∂μ =
      2 * (l2NormSq π f - l2Inner π f (doobMarkovOp E f)) := by
    have heq : (fun p => (f (Y0 p) - f (Y p))^2) =
        fun p => ((f (Y0 p))^2 + (f (Y p))^2) - 2 * (f (Y0 p) * f (Y p)) := by
      funext p
      ring
    have hMargSq := integral_obs_sq_of_marg E f hMarg
    have hsplit := integral_sub (h0.integrable_sq.add h1.integrable_sq)
      ((h0.integrable_mul h1).const_mul 2)
    have hadd := integral_add h0.integrable_sq h1.integrable_sq
    simp only [Pi.add_apply, Pi.mul_apply] at hsplit hadd
    rw [heq, hsplit, hadd, integral_const_mul, hStep,
      integral_threeSliceLaw_Y0_sq E f, hMargSq, l2Inner_self_eq_l2NormSq]
    ring
  have htail := badSlice_l2Mass_le_chessboard_of_lowEnergyRange E hβ hε hθ Q f hf
  have hmono : ∫ p in A, (f (Y0 p) - f (Y p))^2 ∂μ ≤
      ∫ p, (f (Y0 p) - f (Y p))^2 ∂μ :=
    setIntegral_le_integral hdiff (Eventually.of_forall fun _ => sq_nonneg _)
  have hmark := setIntegral_sq_preimage E (measurableSet_badSliceSet Q ε) f hY hMarg
  calc
    _ ≤ ∫ p in A, 2 * (f (Y p))^2 + 2 * (f (Y0 p) - f (Y p))^2 ∂μ :=
      setIntegral_mono_on h0.integrable_sq.integrableOn
        (((h1.integrable_sq.const_mul 2).add (hdiff.const_mul 2)).integrableOn) hA
        (fun p _ => by nlinarith [sq_nonneg (f (Y0 p) - 2 * f (Y p))])
    _ = 2 * (∫ p in A, (f (Y p))^2 ∂μ) + 2 * (∫ p in A, (f (Y0 p) - f (Y p))^2 ∂μ) := by
      rw [integral_add (h1.integrable_sq.const_mul 2).integrableOn (hdiff.const_mul 2).integrableOn,
        integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      change (∫ p in A, (f (Y p))^2 ∂μ) = _ at hmark
      rw [hmark]
      rw [hdiffInt] at hmono
      linarith

/-- Exterior defects tagged on either neighbouring slice carry a transferred
chessboard bound and an explicit cost of moving the squared test one step. -/
theorem neighbourSlice_weighted_badSlice_le
    (E : PrincipalEigenpair S β) {ε θ : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε) (hθ : 0 < θ)
    (Q : Finset (spatialTorus3D L).Plaq) (f : Obs) (hf : IsLowEnergyRange E 1 θ f)
    (side : Bool) :
    ∫ p in (if side then (Y1 : ThreeSliceConfig S → Cfg) else Ym) ⁻¹' badSliceSet Q ε,
        (f (Y0 p))^2 ∂threeSliceLaw E ≤
      2 * (chessboardRho2 Q.card β ε / θ^2 * l2NormSq (groundStateMeasure E) f) +
      4 * (l2NormSq (groundStateMeasure E) f -
        l2Inner (groundStateMeasure E) f (doobMarkovOp E f)) := by
  have h := vacuumThreeSliceLaw_threeSliceLaw E
  cases side
  · exact adjacentSlice_weighted_badSlice_le E hβ hε hθ Q f hf h.meas_m h.marg_m (h.step_0m f f)
  · exact adjacentSlice_weighted_badSlice_le E hβ hε hθ Q f hf h.meas_1 h.marg_1 (h.step_01 f f)

/-- The norm-controlled transfer range also gives the bad-exterior variance
estimate across the eight physical block shifts. -/
theorem avgBadExteriorCondVar_le_chessboard_of_lowEnergyRange
    (E : PrincipalEigenpair S β) {ε θ : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε) (hθ : 0 < θ)
    (B m K : ℕ) (Good : ShiftClass → Set (ThreeSliceConfig S)) (Q : ShiftClass → Finset (spatialTorus3D L).Plaq)
    (hK : ∀ s, (Q s).card ≤ K)
    (hGood : ∀ s, MeasurableSet[exteriorSigma L B m s] (Good s))
    (hsub : ∀ s, (Good s)ᶜ ⊆ Y0 ⁻¹' badSliceSet (Q s) ε)
    (f : Obs) (hf : IsLowEnergyRange E 1 θ f) :
    avgBadExteriorCondVar E B m Good f ≤
      chessboardRho2 K β ε / θ^2 * l2NormSq (groundStateMeasure E) f := by
  have hshift (s : ShiftClass) :=
    (badExteriorCondVar_le_weightedBadMass E B m s Good (hGood s) f).trans
      (weightedBadMass_le_chessboard_of_lowEnergyRange E hβ hε hθ Good s (Q s) (hsub s) f hf)
  have hρ (s : ShiftClass) : chessboardRho2 (Q s).card β ε ≤ chessboardRho2 K β ε := by
    have hβ' : 0 ≤ β := by linarith
    unfold chessboardRho2
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hK s) (sq_nonneg C_chess))
        (Real.rpow_nonneg hβ' _)) (Real.exp_nonneg _)
  unfold avgBadExteriorCondVar
  calc
    _ ≤ (1 / 8 : ℝ) * ∑ _s : ShiftClass,
        (chessboardRho2 K β ε / θ^2 * l2NormSq (groundStateMeasure E) f) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => (hshift s).trans ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hρ s) (sq_nonneg θ))
        (l2NormSq_nonneg (groundStateMeasure E) f)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

omit [NeZero (2 * n)] in
/-- A finite orthogonal sum of cutoff-band Wilson eigenfunctions has an
inverse-transfer witness with a bound independent of the number of modes. -/
theorem isLowEnergyRange_eigenSum
    (E : PrincipalEigenpair S β) {θ : ℝ} (hθ : 0 < θ) {M : ℕ}
    (e : Fin M → Obs) (r c : Fin M → ℝ)
    (heig : ∀ i, doobMarkovOp E (e i) = r i • e i)
    (hortho : ∀ i j, i ≠ j → l2Inner (groundStateMeasure E) (e i) (e j) = 0)
    (hband : ∀ i, θ ≤ r i) :
    IsLowEnergyRange E 1 θ (∑ i, c i • e i) := by
  let g : Obs := ∑ i, (c i / r i) • e i
  have hr (i : Fin M) : 0 < r i := hθ.trans_le (hband i)
  refine ⟨g, ?_, ?_⟩
  · intro U
    have hg : doobMarkovOp E g = ∑ i, c i • e i := by
      unfold g
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, heig, smul_smul, div_mul_cancel₀ _ (hr i).ne']
    exact (congrArg (fun h : Obs => h U) hg).symm
  · dsimp only [g]
    rw [SU2LowEnergyMultiscaleCoercivity.l2NormSq_eigenSum_eq E e _ hortho,
      SU2LowEnergyMultiscaleCoercivity.l2NormSq_eigenSum_eq E e _ hortho,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (l2NormSq_nonneg (groundStateMeasure E) (e i))
    calc
      θ ^ 2 * (c i / r i)^2 ≤ (r i)^2 * (c i / r i)^2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ.le (hband i) 2) (sq_nonneg _)
      _ = (c i)^2 := by field_simp [(hr i).ne']

/-- A physical spectral band with energies at most `M` supplies the
inverse-transfer range at one lattice time step `a`. -/
theorem badSlice_l2Mass_le_chessboard_on_physicalBand
    (E : PrincipalEigenpair S β) {ε : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε)
    (Q : Finset (spatialTorus3D L).Plaq)
    (a M : ℝ) {d : ℕ} (e : Fin d → Obs) (r c : Fin d → ℝ)
    (heig : ∀ i, doobMarkovOp E (e i) = r i • e i)
    (hortho : ∀ i j, i ≠ j → l2Inner (groundStateMeasure E) (e i) (e j) = 0)
    (hband : ∀ i, Real.exp (-a * M) ≤ r i) :
    let f : Obs := ∑ i, c i • e i
    ∫ U in badSliceSet Q ε, (f U)^2 ∂groundStateMeasure E ≤
      chessboardRho2 Q.card β ε * Real.exp (2 * a * M) *
        l2NormSq (groundStateMeasure E) f := by
  dsimp only
  have hrange := isLowEnergyRange_eigenSum E (Real.exp_pos (-a * M)) e r c heig hortho hband
  have h := badSlice_l2Mass_le_chessboard_of_lowEnergyRange
    E hβ hε (Real.exp_pos (-a * M)) Q _ hrange
  have heq : Real.exp (-a * M)^2 = Real.exp (-(2 * a * M)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [heq, div_eq_mul_inv, ← Real.exp_neg, neg_neg] at h
  exact h

/-- On the physical band the cost of using either adjacent slice is at
most `4 a M` times the stationary squared norm. -/
theorem neighbourSlice_weighted_badSlice_le_on_physicalBand
    (E : PrincipalEigenpair S β) {ε : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε)
    (Q : Finset (spatialTorus3D L).Plaq) (side : Bool)
    (a M : ℝ) {d : ℕ} (e : Fin d → Obs) (r c : Fin d → ℝ)
    (heig : ∀ i, doobMarkovOp E (e i) = r i • e i)
    (hortho : ∀ i j, i ≠ j → l2Inner (groundStateMeasure E) (e i) (e j) = 0)
    (hband : ∀ i, Real.exp (-a * M) ≤ r i) :
    let f : Obs := ∑ i, c i • e i
    ∫ p in (if side then (Y1 : ThreeSliceConfig S → Cfg) else Ym) ⁻¹' badSliceSet Q ε,
        (f (Y0 p))^2 ∂threeSliceLaw E ≤
      (2 * (chessboardRho2 Q.card β ε * Real.exp (2 * a * M)) + 4 * a * M) *
        l2NormSq (groundStateMeasure E) f := by
  dsimp only
  let f : Obs := ∑ i, c i • e i
  let π := groundStateMeasure E
  have hD : l2NormSq π f - l2Inner π f (doobMarkovOp E f) ≤ a * M * l2NormSq π f := by
    have hrew : SU2WilsonNestedBlockingInstantiation.doobDissip E 1 f =
        l2NormSq π f - l2Inner π f (doobMarkovOp E f) := by
      change l2Inner π f (f - doobMarkovOp E f) = _
      unfold l2Inner l2NormSq
      have hx : (fun U => f U * (f - doobMarkovOp E f) U) =
          fun U => (f U)^2 - f U * doobMarkovOp E f U := by
        funext U
        change f U * (f U - doobMarkovOp E f U) = _
        ring
      rw [hx]
      exact integral_sub ((f.pow 2).integrable π) ((f * doobMarkovOp E f).integrable π)
    rw [← hrew, SU2LowEnergyMultiscaleCoercivity.doobDissip_eigenSum_eq E 1 e r c
      (fun i U => congrArg (fun h : Obs => h U) (heig i)) hortho,
      show l2NormSq π f = _ from SU2LowEnergyMultiscaleCoercivity.l2NormSq_eigenSum_eq E e c hortho,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pow_one]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg _) (l2NormSq_nonneg π _))
    linarith [Real.add_one_le_exp (-a * M), hband i]
  have h := neighbourSlice_weighted_badSlice_le
    E hβ hε (Real.exp_pos (-a * M)) Q f
    (isLowEnergyRange_eigenSum E (Real.exp_pos (-a * M)) e r c heig hortho hband) side
  have heq : Real.exp (-a * M)^2 = Real.exp (-(2 * a * M)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [heq, div_eq_mul_inv, ← Real.exp_neg, neg_neg] at h
  change _ ≤ _ * l2NormSq π f
  linarith

/-- The centered collar of one literal block has a uniform tag budget. -/
theorem avgBadExteriorCondVar_centeredCollar_le
    (E : PrincipalEigenpair S β) {ε θ : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε) (hθ : 0 < θ)
    (B m r : ℕ) (j : Fin m × Fin m × Fin m)
    (f : Obs) (hf : IsLowEnergyRange E 1 θ f) :
    avgBadExteriorCondVar E B m (fun s => wilsonPlaqSetGoodExterior L
      (centeredCollarExteriorPlaqs L B m s j r : Set (spatialTorus3D L).Plaq) ε) f ≤
    chessboardRho2 (3 * (2 * B + 2 * r)^3) β ε / θ^2 *
      l2NormSq (groundStateMeasure E) f := by
  apply avgBadExteriorCondVar_le_chessboard_of_lowEnergyRange E hβ hε hθ B m _
    _ (fun s => centeredCollarExteriorPlaqs L B m s j r)
  · exact fun s => centeredCollarExteriorPlaqs_card_le L B m s j r
  · exact fun s => measurableSet_centeredCollarGoodExterior L B m ε s j r
  · intro s p hp
    simpa [wilsonPlaqSetGoodExterior, badSliceSet, lt_sub_iff_add_lt] using hp
  · exact hf

/-- At a threshold of order `log β / β`, the exterior coefficient can be
made any prescribed inverse power of the coupling. -/
theorem chessboardRho2_log_threshold {β p : ℝ} (hβ : 0 < β) (K : ℕ) :
    chessboardRho2 K β (6 * (p + 3) * Real.log β / β) =
      (K : ℝ) * C_chess^2 * β ^ (-p) := by
  have h_exp : -β * (6 * (p + 3) * Real.log β / β) / 6 = Real.log β * (-(p + 3)) := by
    field_simp [hβ.ne']
  rw [chessboardRho2, h_exp, Real.exp_mul, Real.exp_log hβ, mul_assoc ((K : ℝ) * C_chess^2),
    ← Real.rpow_add hβ]
  congr 1
  ring_nf

/-- The explicit physical-band coefficient on the one-loop trajectory tends to
zero for fixed tag count and positive plaquette threshold. -/
theorem chessboard_physicalBand_coeff_tendsto_zero
    (K : ℕ) {ε Λ : ℝ} (hε : 0 < ε) (M : ℝ) :
    Tendsto (fun β : ℝ => chessboardRho2 K β ε * Real.exp (2 * afSpacing Λ β * M)) atTop (𝓝 0) := by
  have hα : 0 < afExponent := by unfold afExponent; positivity
  have hsp : Tendsto (afSpacing Λ) atTop (𝓝 0) := by
    have hx : Tendsto (fun β : ℝ => -afExponent * β) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_neg_iff_pos.mpr hα)).mpr tendsto_id
    have hscale : Tendsto (fun _ : ℝ => Λ⁻¹) atTop (𝓝 Λ⁻¹) := tendsto_const_nhds
    rw [show afSpacing Λ = fun β => Λ⁻¹ * Real.exp (-afExponent * β) from funext (afSpacing_eq Λ)]
    simpa only [mul_zero, Function.comp_apply] using hscale.mul (Real.tendsto_exp_atBot.comp hx)
  have hcorr : Tendsto (fun β : ℝ => Real.exp (2 * afSpacing Λ β * M)) atTop (𝓝 1) := by
    have htwo : Tendsto (fun _ : ℝ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    have hM : Tendsto (fun _ : ℝ => M) atTop (𝓝 M) := tendsto_const_nhds
    change Tendsto (Real.exp ∘ fun β : ℝ => (2 : ℝ) * afSpacing Λ β * M) atTop (𝓝 1)
    simpa only [mul_zero, zero_mul, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp ((htwo.mul hsp).mul hM)
  have hρ : Tendsto (fun β : ℝ => chessboardRho2 K β ε) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (ε / 6) (by positivity)
    have hscale : Tendsto (fun _ : ℝ => (K : ℝ) * C_chess^2) atTop (𝓝 ((K : ℝ) * C_chess^2)) :=
      tendsto_const_nhds
    have heq (β : ℝ) : -β * ε / 6 = -(ε / 6) * β := by ring
    simpa only [chessboardRho2, heq, mul_assoc, mul_zero] using hscale.mul h
  simpa only [zero_mul] using hρ.mul hcorr

/-- A nonempty fixed collar with a threshold in the physical defect range
cannot turn this explicit chessboard coefficient into a one-step order-`a`
budget along the one-loop trajectory. -/
theorem chessboardRho2_div_afSpacing_tendsto_atTop
    {K : ℕ} (hK : 0 < K) {ε Λ : ℝ} (hε : ε ≤ 2) (hΛ : 0 < Λ) :
    Tendsto (fun β : ℝ => chessboardRho2 K β ε / afSpacing Λ β) atTop atTop := by
  let C : ℝ := Λ * K * C_chess^2
  have hC : 0 < C := by
    have hchess : 0 < C_chess := by unfold C_chess; positivity
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    exact mul_pos (mul_pos hΛ hK') (sq_pos_of_pos hchess)
  have hexp : 0 < afExponent - ε / 6 := by
    unfold afExponent
    nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  have ht : Tendsto (fun β : ℝ => C * Real.exp ((afExponent - ε / 6) * β)) atTop atTop := by
    apply (tendsto_const_mul_atTop_of_pos hC).mpr
    exact Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hexp).mpr tendsto_id)
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
  have heq : chessboardRho2 K β ε / afSpacing Λ β =
      (C * Real.exp ((afExponent - ε / 6) * β)) * β^(3 : ℝ) := by
    rw [chessboardRho2, afSpacing_eq, div_eq_mul_inv, mul_inv, inv_inv, ← Real.exp_neg]
    have hx : -β * ε / 6 + -(-afExponent * β) = (afExponent - ε / 6) * β := by ring
    rw [← hx, Real.exp_add]
    unfold C
    ring
  rw [heq]
  exact le_mul_of_one_le_right (mul_nonneg hC.le (Real.exp_nonneg _))
    (Real.one_le_rpow hβ (by norm_num))

omit [NeZero (2 * n)] in
/-- Fraction of the tagged plaquettes with a singleton chessboard defect.
The fraction is zero for an empty tag set. -/
def badPlaquetteDensity (Q : Finset (spatialTorus3D L).Plaq) (ε : ℝ) (U : Cfg) : ℝ :=
  (Q.card : ℝ)⁻¹ * ∑ p ∈ Q, (badSliceSet {p} ε).indicator (fun _ => (1 : ℝ)) U

omit [NeZero (2 * n)] in
/-- The slice has at least the prescribed fraction of tagged defects. -/
def badPlaquetteDensitySet (Q : Finset (spatialTorus3D L).Plaq) (ε δ : ℝ) : Set Cfg :=
  {U | δ ≤ badPlaquetteDensity Q ε U}

omit [NeZero (2 * n)] in
theorem measurableSet_badPlaquetteDensitySet (Q : Finset (spatialTorus3D L).Plaq) (ε δ : ℝ) :
    MeasurableSet (badPlaquetteDensitySet Q ε δ) := by
  unfold badPlaquetteDensitySet
  apply measurableSet_le measurable_const
  unfold badPlaquetteDensity
  exact measurable_const.mul (Finset.measurable_sum Q fun p _ =>
    measurable_const.indicator (measurableSet_badSliceSet {p} ε))

omit [NeZero (2 * n)] in
/-- At the threshold of one bad tag, the density event is exactly the
original union event. The tag count is gained only at a larger tolerance. -/
theorem badPlaquetteDensitySet_one_tag
    (Q : Finset (spatialTorus3D L).Plaq) (hQ : Q.Nonempty) (ε : ℝ) :
    badPlaquetteDensitySet Q ε (Q.card : ℝ)⁻¹ = badSliceSet Q ε := by
  classical
  ext U
  let bad (p : (spatialTorus3D L).Plaq) := (badSliceSet {p} ε).indicator (fun _ => (1 : ℝ)) U
  have hPos : 0 < (Q.card : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hQ.card_pos)
  change (Q.card : ℝ)⁻¹ ≤ (Q.card : ℝ)⁻¹ * (∑ p ∈ Q, bad p) ↔ U ∈ badSliceSet Q ε
  constructor
  · intro h
    by_contra hNo
    have hZero : (∑ p ∈ Q, bad p) = 0 := by
      refine Finset.sum_eq_zero fun p hp => Set.indicator_of_notMem ?_ _
      intro hOne
      exact hNo ⟨p, hp, by simpa [badSliceSet] using hOne⟩
    rw [hZero, mul_zero] at h
    exact hPos.not_ge h
  · rintro ⟨p, hp, hBad⟩
    have hpBad : U ∈ badSliceSet {p} ε := ⟨p, Finset.mem_singleton_self p, hBad⟩
    have hOne : 1 ≤ ∑ q ∈ Q, bad q := by
      have h := Finset.single_le_sum
        (f := bad) (fun q _ => Set.indicator_nonneg (fun _ _ => zero_le_one) U) hp
      simpa only [bad, Set.indicator_of_mem hpBad] using h
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne hPos.le

omit [NeZero (2 * n)] in
/-- The tagged defect fraction is invariant under the actual spatial gauge action. -/
theorem badPlaquetteDensity_gaugeAct (Q : Finset (spatialTorus3D L).Plaq) (ε : ℝ)
    (g : GaugeGroup S) (U : Cfg) :
    badPlaquetteDensity Q ε (gaugeAct S g U) = badPlaquetteDensity Q ε U := by
  unfold badPlaquetteDensity
  apply congrArg (fun v : ℝ => (Q.card : ℝ)⁻¹ * v)
  refine Finset.sum_congr rfl fun p _ => ?_
  have hmem : gaugeAct S g U ∈ badSliceSet {p} ε ↔ U ∈ badSliceSet {p} ε := by
    simp [badSliceSet, halfReTr_plaqHolonomy_gauge_invariant]
  classical
  simp only [Set.indicator_apply, hmem]

omit [NeZero (2 * n)] in
theorem badPlaquetteDensitySet_gaugeAct_iff (Q : Finset (spatialTorus3D L).Plaq) (ε δ : ℝ)
    (g : GaugeGroup S) (U : Cfg) :
    gaugeAct S g U ∈ badPlaquetteDensitySet Q ε δ ↔ U ∈ badPlaquetteDensitySet Q ε δ := by
  change (δ ≤ badPlaquetteDensity Q ε (gaugeAct S g U)) ↔ δ ≤ badPlaquetteDensity Q ε U
  rw [badPlaquetteDensity_gaugeAct]

omit [NeZero (2 * n)] in
/-- A configuration flat on the tagged plaquettes has zero tagged defect density. -/
theorem badPlaquetteDensity_eq_zero_of_flat (Q : Finset (spatialTorus3D L).Plaq) {ε : ℝ}
    (hε : 0 ≤ ε) (U : Cfg) (hflat : ∀ p ∈ Q, plaqHolonomy S U p = 1) :
    badPlaquetteDensity Q ε U = 0 := by
  unfold badPlaquetteDensity
  have hsum : (∑ p ∈ Q, (badSliceSet {p} ε).indicator (fun _ => (1 : ℝ)) U) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    apply Set.indicator_of_notMem
    simp [badSliceSet, hflat p hp, halfReTr_one, not_lt_of_ge hε]
  rw [hsum, mul_zero]

omit [NeZero (2 * n)] in
/-- The complement of a positive density threshold contains all constant
commuting torons, including those with nontrivial winding holonomy. -/
theorem commutingToron_mem_goodPlaquetteDensitySet (Q : Finset (spatialTorus3D L).Plaq)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (h : Fin 3 → SU2Mat) (hcomm : ∀ i j, Commute (h i) (h j)) :
    (fun e => h e.2) ∈ (badPlaquetteDensitySet Q ε δ)ᶜ := by
  change ¬ δ ≤ badPlaquetteDensity Q ε (fun e => h e.2)
  have hflat : ∀ p ∈ Q, plaqHolonomy S (fun e => h e.2) p = 1 := by
    rintro ⟨x, d⟩ _
    unfold plaqHolonomy
    fin_cases d <;>
      · dsimp only [spatialTorus3D]
        rw [(hcomm _ _).eq, mul_inv_cancel_right, mul_inv_cancel]
  rw [badPlaquetteDensity_eq_zero_of_flat Q hε _ hflat]
  exact not_le.mpr hδ

omit [NeZero (2 * n)] in
private theorem badPlaquetteDensity_nonneg (Q : Finset (spatialTorus3D L).Plaq) (ε : ℝ) (U : Cfg) :
    0 ≤ badPlaquetteDensity Q ε U :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- The squared mass of a positive density of tagged defects is controlled
by the singleton chessboard constant divided by that density. The number and
placement of tags do not enter the estimate. -/
theorem badPlaquetteDensity_l2Mass_le_chessboard_of_lowEnergyRange
    (E : PrincipalEigenpair S β) {ε δ θ : ℝ} (hβ : 1 / 30 ≤ β)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ)
    (Q : Finset (spatialTorus3D L).Plaq) (f : Obs) (hf : IsLowEnergyRange E 1 θ f) :
    ∫ U in badPlaquetteDensitySet Q ε δ, (f U)^2 ∂groundStateMeasure E ≤
      chessboardRho2 1 β ε / (δ * θ^2) * l2NormSq (groundStateMeasure E) f := by
  classical
  let π := groundStateMeasure E
  let G := badPlaquetteDensitySet Q ε δ
  let hG := measurableSet_badPlaquetteDensitySet Q ε δ
  let b := chessboardRho2 1 β ε / θ^2 * l2NormSq π f
  have hb : 0 ≤ b := by
    have hβ0 : 0 ≤ β := by linarith
    have hρ : 0 ≤ chessboardRho2 1 β ε := by
      unfold chessboardRho2
      positivity
    exact mul_nonneg (div_nonneg hρ (sq_nonneg θ)) (l2NormSq_nonneg π f)
  have hInt : Integrable (fun U => (f U)^2) π := (f.pow 2).integrable π
  have hEq : (fun U => badPlaquetteDensity Q ε U * (f U)^2) =
      fun U => (Q.card : ℝ)⁻¹ * ∑ p ∈ Q, (badSliceSet {p} ε).indicator (fun V => (f V)^2) U := by
    funext U
    unfold badPlaquetteDensity
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : U ∈ badSliceSet {p} ε <;> simp [hp]
  have hOne (p : (spatialTorus3D L).Plaq) : Integrable ((badSliceSet {p} ε).indicator (fun U => (f U)^2)) π :=
    hInt.indicator (measurableSet_badSliceSet {p} ε)
  have hDensity : Integrable (fun U => badPlaquetteDensity Q ε U * (f U)^2) π := by
    rw [hEq]
    exact (integrable_finsetSum Q (fun p _ => hOne p)).const_mul _
  have hTail : (∫ U, badPlaquetteDensity Q ε U * (f U)^2 ∂π) ≤ b := by
    rw [hEq, integral_const_mul, integral_finsetSum Q (fun p _ => hOne p)]
    calc
      _ ≤ (Q.card : ℝ)⁻¹ * ∑ _ ∈ Q, b := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
        rw [integral_indicator (measurableSet_badSliceSet {p} ε)]
        simpa only [Finset.card_singleton] using
          badSlice_l2Mass_le_chessboard_of_lowEnergyRange E hβ hε hθ {p} f hf
      _ ≤ b := by
        by_cases hQ : Q.card = 0
        · simpa [hQ] using hb
        · have hc : (Q.card : ℝ) ≠ 0 := by exact_mod_cast hQ
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hcomparison :
      δ * (∫ U in G, (f U)^2 ∂π) ≤ ∫ U, badPlaquetteDensity Q ε U * (f U)^2 ∂π := by
    rw [← integral_indicator hG, ← integral_const_mul]
    apply integral_mono ((hInt.indicator hG).const_mul δ) hDensity
    intro U
    change δ * G.indicator (fun V => (f V)^2) U ≤ badPlaquetteDensity Q ε U * (f U)^2
    by_cases hU : U ∈ G
    · rw [Set.indicator_of_mem hU]
      exact mul_le_mul_of_nonneg_right hU (sq_nonneg _)
    · rw [Set.indicator_of_notMem hU, mul_zero]
      exact mul_nonneg (badPlaquetteDensity_nonneg Q ε U) (sq_nonneg _)
  have h := (le_div_iff₀ hδ).mpr (by simpa only [mul_comm] using hcomparison.trans hTail)
  change _ ≤ chessboardRho2 1 β ε / (δ * θ^2) * l2NormSq π f
  refine h.trans_eq ?_
  dsimp [b]
  field_simp

/-- The same singleton bound with the constant unit test controls the
stationary probability of the density event itself. -/
theorem badPlaquetteDensity_groundStateMeasure_le
    (E : PrincipalEigenpair S β) {ε δ : ℝ} (hβ : 1 / 30 ≤ β)
    (hε : 0 < ε) (hδ : 0 < δ) (Q : Finset (spatialTorus3D L).Plaq) :
    (groundStateMeasure E).real (badPlaquetteDensitySet Q ε δ) ≤
      chessboardRho2 1 β ε / δ := by
  have hrange : IsLowEnergyRange E 1 1 (1 : Obs) := by
    refine ⟨1, (fun U => ?_), by simp⟩
    rw [Function.iterate_one, doobMarkovOp_one]
  have hnorm : l2NormSq (groundStateMeasure E) (1 : Obs) = 1 := by
    simp [l2NormSq, BoundedMeasurableObs.coe_one, probReal_univ]
  have h := badPlaquetteDensity_l2Mass_le_chessboard_of_lowEnergyRange
    E hβ hε hδ zero_lt_one Q 1 hrange
  rw [hnorm, mul_one, one_pow, mul_one] at h
  simpa [BoundedMeasurableObs.coe_one, setIntegral_const, smul_eq_mul] using h

/-- The complement of the defect-density event has high stationary
probability without any premise about the good region. -/
theorem goodPlaquetteDensity_groundStateMeasure_ge
    (E : PrincipalEigenpair S β) {ε δ : ℝ} (hβ : 1 / 30 ≤ β)
    (hε : 0 < ε) (hδ : 0 < δ) (Q : Finset (spatialTorus3D L).Plaq) :
    1 - chessboardRho2 1 β ε / δ ≤
      (groundStateMeasure E).real (badPlaquetteDensitySet Q ε δ)ᶜ := by
  rw [probReal_compl_eq_one_sub (measurableSet_badPlaquetteDensitySet Q ε δ)]
  exact sub_le_sub_left (badPlaquetteDensity_groundStateMeasure_le E hβ hε hδ Q) 1


end

end MathIR.YM.SU2WilsonLowEnergyExteriorChessboard

#print axioms MathIR.YM.SU2WilsonLowEnergyExteriorChessboard.badSlice_l2Mass_le_chessboard_of_lowEnergyRange
#print axioms MathIR.YM.SU2WilsonLowEnergyExteriorChessboard.avgBadExteriorCondVar_le_chessboard_of_lowEnergyRange

#print axioms MathIR.YM.SU2WilsonLowEnergyExteriorChessboard.badSlice_l2Mass_le_chessboard_on_physicalBand

#print axioms MathIR.YM.SU2WilsonLowEnergyExteriorChessboard.avgBadExteriorCondVar_centeredCollar_le
#print axioms MathIR.YM.SU2WilsonLowEnergyExteriorChessboard.chessboard_physicalBand_coeff_tendsto_zero

#print axioms MathIR.YM.SU2WilsonLowEnergyExteriorChessboard.neighbourSlice_weighted_badSlice_le

#print axioms MathIR.YM.SU2WilsonLowEnergyExteriorChessboard.neighbourSlice_weighted_badSlice_le_on_physicalBand

#print axioms MathIR.YM.SU2WilsonLowEnergyExteriorChessboard.chessboardRho2_div_afSpacing_tendsto_atTop

#print axioms MathIR.YM.SU2WilsonLowEnergyExteriorChessboard.badPlaquetteDensity_l2Mass_le_chessboard_of_lowEnergyRange
#print axioms MathIR.YM.SU2WilsonLowEnergyExteriorChessboard.badPlaquetteDensity_groundStateMeasure_le

#print axioms MathIR.YM.SU2WilsonLowEnergyExteriorChessboard.goodPlaquetteDensity_groundStateMeasure_ge

#print axioms MathIR.YM.SU2WilsonLowEnergyExteriorChessboard.badPlaquetteDensitySet_gaugeAct_iff
#print axioms MathIR.YM.SU2WilsonLowEnergyExteriorChessboard.commutingToron_mem_goodPlaquetteDensitySet

#print axioms MathIR.YM.SU2WilsonLowEnergyExteriorChessboard.badPlaquetteDensitySet_one_tag
