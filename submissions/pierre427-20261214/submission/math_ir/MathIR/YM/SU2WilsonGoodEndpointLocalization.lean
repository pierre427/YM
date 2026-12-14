import MathIR.YM.SU2WilsonLowEnergyExteriorChessboard
import MathIR.YM.SU2MultiSliceFiberTemporalGainBridge
import MathIR.YM.SU2ToronCapTwoTime

/-! Localized signed correlations on the stationary Wilson law at arbitrary
transfer lag. The collar is tested at the two endpoints of the lag. -/

set_option autoImplicit false
open MeasureTheory Filter
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.BridgeOneColorFactorization
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2LowEnergyBadExteriorNonconcentration
open MathIR.YM.SU2WilsonLowEnergyExteriorChessboard
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.ResamplingTransferComparator
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2MultiSliceFiberTemporalGain
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2SlabLocalDensityRatio (edgeChordSum)
open MathIR.YM.SU2ToronCapTwoTime (rectangleFlow rectangleFlow_source_pointwise)
open MathIR.YM.R2ZeroModeH2TransverseBandBridge (indicatorObs)

namespace MathIR.YM.SU2WilsonGoodEndpointLocalization

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}
local notation "Slice" => spatialTorus3D L
local notation "Cfg" => SpatialConfig Slice
local notation "Obs" => BoundedMeasurableObs Cfg

/-- The original observable extended by zero outside the allowed slice set. -/
def mask (A : Set Cfg) (hA : MeasurableSet A) (f : Obs) : Obs := indObs A hA * f

theorem mask_normSq (E : PrincipalEigenpair Slice β)
    (A : Set Cfg) (hA : MeasurableSet A) (f : Obs) :
    l2NormSq (groundStateMeasure E) (mask A hA f) =
      ∫ U in A, (f U)^2 ∂groundStateMeasure E := by
  unfold l2NormSq
  rw [← integral_indicator hA]
  congr 1
  funext U
  change (indObs A hA U * f U)^2 = A.indicator (fun U => (f U)^2) U
  by_cases hU : U ∈ A <;> simp [indObs_apply, hU]

private theorem mask_compl_eq_sub (A : Set Cfg) (hA : MeasurableSet A) (f : Obs) :
    mask Aᶜ hA.compl f = f - mask A hA f := by
  ext U
  change indObs Aᶜ hA.compl U * f U = f U - indObs A hA U * f U
  by_cases hU : U ∈ A <;> simp [indObs_apply, hU]

private theorem inner_mask_left (E : PrincipalEigenpair Slice β)
    (A : Set Cfg) (hA : MeasurableSet A) (f g : Obs) :
    l2Inner (groundStateMeasure E) (mask A hA f) g =
      l2Inner (groundStateMeasure E) (mask A hA f) (mask A hA g) := by
  unfold l2Inner
  congr 1
  funext U
  change (indObs A hA U * f U) * g U =
    (indObs A hA U * f U) * (indObs A hA U * g U)
  by_cases hU : U ∈ A <;> simp [indObs_apply, hU]

/-- Exact signed loss when censoring either endpoint. Reversibility of the
actual Wilson power accounts for the two identical cross terms. -/
theorem correlation_sub_good_eq (E : PrincipalEigenpair Slice β) (k : ℕ)
    (A : Set Cfg) (hA : MeasurableSet A) (f : Obs) :
    let good := mask Aᶜ hA.compl f
    let bad := mask A hA f
    let π := groundStateMeasure E
    l2Inner π f ((doobMarkovOp E)^[k] f) -
      l2Inner π good ((doobMarkovOp E)^[k] good) =
      2 * l2Inner π bad (mask A hA ((doobMarkovOp E)^[k] f)) -
        l2Inner π bad ((doobMarkovOp E)^[k] bad) := by
  dsimp only
  rw [mask_compl_eq_sub A hA f, SU2MultiscaleEigenDyadicCompression.doobMarkovOp_iterate_sub,
    l2Inner_sub_left, l2Inner_sub_right, l2Inner_sub_right,
    doobMarkovOp_pow_selfAdjoint E k f (mask A hA f),
    l2Inner_comm _ ((doobMarkovOp E)^[k] f) (mask A hA f),
    ← inner_mask_left E A hA f]
  ring

private theorem abs_marked_inner_le (E : PrincipalEigenpair Slice β) (u v : Obs)
    {R : ℝ} (hR : 0 ≤ R) (hu : l2NormSq (groundStateMeasure E) u ≤ R)
    (hv : l2NormSq (groundStateMeasure E) v ≤ R) :
    |l2Inner (groundStateMeasure E) u v| ≤ R := by
  refine (abs_l2Inner_le _ u v).trans ?_
  unfold l2Norm
  calc
    _ ≤ Real.sqrt R * Real.sqrt R :=
      mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = R := Real.mul_self_sqrt hR

/-- A shared bad-endpoint squared-mass budget for `f` and `P^k f`
controls the signed correlation error linearly in that budget. -/
theorem abs_correlation_sub_good_le (E : PrincipalEigenpair Slice β) (k : ℕ)
    (A : Set Cfg) (hA : MeasurableSet A) (f : Obs) {R : ℝ}
    (hf : l2NormSq (groundStateMeasure E) (mask A hA f) ≤ R)
    (hPf : l2NormSq (groundStateMeasure E) (mask A hA ((doobMarkovOp E)^[k] f)) ≤ R) :
    |l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[k] f) -
      l2Inner (groundStateMeasure E) (mask Aᶜ hA.compl f)
        ((doobMarkovOp E)^[k] (mask Aᶜ hA.compl f))| ≤ 3 * R := by
  let bad := mask A hA f
  let π := groundStateMeasure E
  have hR := (l2NormSq_nonneg π bad).trans hf
  have h₁ := abs_marked_inner_le E bad (mask A hA ((doobMarkovOp E)^[k] f)) hR hf hPf
  have h₂ := abs_marked_inner_le E bad ((doobMarkovOp E)^[k] bad) hR hf
    ((SU2WilsonNestedBlockingInstantiation.doobMarkovOp_iterate_l2NormSq_le E k bad).trans hf)
  rw [correlation_sub_good_eq E k A hA f]
  calc
    _ ≤ |2 * l2Inner π bad (mask A hA ((doobMarkovOp E)^[k] f))| +
        |l2Inner π bad ((doobMarkovOp E)^[k] bad)| := abs_sub _ _
    _ ≤ 3 * R := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith

/-- An actual bad collar at the Wilson spectral cutoff costs its square-mass
coefficient at both endpoints, with no factor depending on the lag. -/
theorem abs_correlation_sub_good_badSlice_le
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β) (k : ℕ)
    {ε θ : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε) (hθ : 0 < θ)
    (Q : Finset (spatialTorus3D (2 * (2 * n))).Plaq)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
    (hf : IsLowEnergyRange E 1 θ f)
    (hPf : IsLowEnergyRange E 1 θ ((doobMarkovOp E)^[k] f)) :
    let good := mask (badSliceSet Q ε)ᶜ (measurableSet_badSliceSet Q ε).compl f
    |l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[k] f) -
      l2Inner (groundStateMeasure E) good ((doobMarkovOp E)^[k] good)| ≤
      3 * (chessboardRho2 Q.card β ε / θ^2 * l2NormSq (groundStateMeasure E) f) := by
  dsimp only
  have hρ : 0 ≤ chessboardRho2 Q.card β ε / θ^2 := by
    have hb : 0 ≤ β := by linarith
    unfold chessboardRho2
    positivity
  apply abs_correlation_sub_good_le E k (badSliceSet Q ε) (measurableSet_badSliceSet Q ε) f
  · rw [mask_normSq]
    exact badSlice_l2Mass_le_chessboard_of_lowEnergyRange E hβ hε hθ Q f hf
  · rw [mask_normSq]
    exact (badSlice_l2Mass_le_chessboard_of_lowEnergyRange E hβ hε hθ Q _ hPf).trans
      (mul_le_mul_of_nonneg_left
        (SU2WilsonNestedBlockingInstantiation.doobMarkovOp_iterate_l2NormSq_le E k f) hρ)

/-- The marginal pair of the concrete stationary width-`k` Wilson window
has the standard transfer moment, for different functions at the endpoints. -/
theorem stationaryPairMoment_eq (E : PrincipalEigenpair Slice β) (k : ℕ) (f g : Obs) :
    ∫ p, f (Ym p) * g (Y0 p) ∂kStepThreeSliceLaw E k =
      l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[k] g) := by
  have h := integral_kStepThreeSliceLaw_chain E k f g (constObs Slice 1)
  have hmul : g * constObs Slice 1 = g := by
    ext U
    change g U * 1 = g U
    ring
  rw [doobMarkovOp_pow_const, hmul] at h
  have heq : (fun p : ThreeSliceConfig Slice => f (Ym p) * g (Y0 p) * constObs Slice 1 (Y1 p)) =
      fun p => f (Ym p) * g (Y0 p) := by
    funext p
    change f (Ym p) * g (Y0 p) * 1 = _
    rw [mul_one]
  rw [heq] at h
  exact h

/-- Positive squared differences between two surviving endpoints. -/
def goodPairDissip (E : PrincipalEigenpair Slice β) (k : ℕ)
    (G : Set Cfg) (hG : MeasurableSet G) (f : Obs) : ℝ :=
  (1 / 2 : ℝ) * ∫ p, indObs G hG (Ym p) * indObs G hG (Y0 p) *
    (f (Ym p) - f (Y0 p))^2 ∂kStepThreeSliceLaw E k

/-- The surviving-endpoint square on a crossing, with the other endpoint bad. -/
def crossingEnergy (E : PrincipalEigenpair Slice β) (k : ℕ)
    (G : Set Cfg) (hG : MeasurableSet G) (f : Obs) : ℝ :=
  ∫ p, indObs Gᶜ hG.compl (Ym p) * (mask G hG f (Y0 p))^2 ∂kStepThreeSliceLaw E k

private theorem doobDissip_eq_norm_sub_corr (E : PrincipalEigenpair Slice β)
    (k : ℕ) (f : Obs) :
    doobDissip E k f = l2NormSq (groundStateMeasure E) f -
      l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[k] f) := by
  rw [doobDissip, l2Inner_sub_right, l2Inner_self_eq_l2NormSq]

theorem normSq_sub_mask_compl (E : PrincipalEigenpair Slice β)
    (A : Set Cfg) (hA : MeasurableSet A) (f : Obs) :
    l2NormSq (groundStateMeasure E) f - l2NormSq (groundStateMeasure E) (mask Aᶜ hA.compl f) =
      l2NormSq (groundStateMeasure E) (mask A hA f) := by
  repeat rw [mask_normSq]
  have hi : Integrable (fun U => (f U)^2) (groundStateMeasure E) := (f.pow 2).integrable _
  have hsplit := integral_add_compl hA hi
  unfold l2NormSq
  linarith

/-- Zero-extension changes the physical-step form by at most four times the
shared squared-mass bound. This holds at every lag, including `⌈τ/a⌉`. -/
theorem abs_doobDissip_sub_good_le (E : PrincipalEigenpair Slice β) (k : ℕ)
    (A : Set Cfg) (hA : MeasurableSet A) (f : Obs) {R : ℝ}
    (hf : l2NormSq (groundStateMeasure E) (mask A hA f) ≤ R)
    (hPf : l2NormSq (groundStateMeasure E) (mask A hA ((doobMarkovOp E)^[k] f)) ≤ R) :
    |doobDissip E k f - doobDissip E k (mask Aᶜ hA.compl f)| ≤ 4 * R := by
  have hc := abs_correlation_sub_good_le E k A hA f hf hPf
  let π := groundStateMeasure E
  let g := mask Aᶜ hA.compl f
  have heq : doobDissip E k f - doobDissip E k g =
      l2NormSq π (mask A hA f) - (l2Inner π f ((doobMarkovOp E)^[k] f) -
        l2Inner π g ((doobMarkovOp E)^[k] g)) := by
    rw [doobDissip_eq_norm_sub_corr, doobDissip_eq_norm_sub_corr,
      ← normSq_sub_mask_compl E A hA f]
    ring
  rw [heq]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (l2NormSq_nonneg π _)]
  linarith

/-- The exact positive crossing correction to zero-extension at fixed lag. -/
theorem doobDissip_mask_eq_goodPair_add_crossing
    (E : PrincipalEigenpair Slice β) (k : ℕ) (G : Set Cfg) (hG : MeasurableSet G) (f : Obs) :
    doobDissip E k (mask G hG f) = goodPairDissip E k G hG f + crossingEnergy E k G hG f := by
  let g := mask G hG f
  let I := indObs G hG
  let J := indObs Gᶜ hG.compl
  let μ := kStepThreeSliceLaw E k
  let π := groundStateMeasure E
  have hi (u v : Obs) : Integrable (fun p => u (Ym p) * v (Y0 p)) μ :=
    (memLp_two_obs_comp (μ := μ) u (measurable_fst.comp measurable_fst)).integrable_mul
      (memLp_two_obs_comp (μ := μ) v (measurable_snd.comp measurable_fst))
  have hsplit : ∀ U, I U + J U = 1 := by
    intro U
    by_cases hU : U ∈ G <;> simp [I, J, indObs_apply, hU]
  have hsum : (∫ p, I (Ym p) * (g.pow 2) (Y0 p) ∂μ) +
      (∫ p, J (Ym p) * (g.pow 2) (Y0 p) ∂μ) = l2NormSq π g := by
    rw [← integral_add (hi I (g.pow 2)) (hi J (g.pow 2))]
    have heq : (fun p => I (Ym p) * (g.pow 2) (Y0 p) + J (Ym p) * (g.pow 2) (Y0 p)) =
        fun p => (g.pow 2) (Y0 p) := by
      funext p
      rw [← add_mul, hsplit, one_mul]
    rw [heq, kStepThreeSliceLaw_marg_0 E k]
    rfl
  have hrev : (∫ p, (g.pow 2) (Ym p) * I (Y0 p) ∂μ) =
      ∫ p, I (Ym p) * (g.pow 2) (Y0 p) ∂μ := by
    rw [stationaryPairMoment_eq E k, stationaryPairMoment_eq E k,
      doobMarkovOp_pow_selfAdjoint E k (g.pow 2) I, l2Inner_comm]
  have hpt : (fun p : ThreeSliceConfig Slice =>
      I (Ym p) * I (Y0 p) * (f (Ym p) - f (Y0 p))^2) =
      fun p => ((g.pow 2) (Ym p) * I (Y0 p) + I (Ym p) * (g.pow 2) (Y0 p)) -
        2 * (g (Ym p) * g (Y0 p)) := by
    funext p
    change indObs G hG (Ym p) * indObs G hG (Y0 p) * (f (Ym p) - f (Y0 p))^2 =
      (indObs G hG (Ym p) * f (Ym p))^2 * indObs G hG (Y0 p) +
      indObs G hG (Ym p) * (indObs G hG (Y0 p) * f (Y0 p))^2 -
      2 * ((indObs G hG (Ym p) * f (Ym p)) * (indObs G hG (Y0 p) * f (Y0 p)))
    by_cases hx : Ym p ∈ G <;> by_cases hy : Y0 p ∈ G
    all_goals simp [indObs_apply, hx, hy]
    ring
  change doobDissip E k g =
    (1 / 2 : ℝ) * (∫ p, I (Ym p) * I (Y0 p) * (f (Ym p) - f (Y0 p))^2 ∂μ) +
      (∫ p, J (Ym p) * (g.pow 2) (Y0 p) ∂μ)
  have hsubtract := integral_sub ((hi (g.pow 2) I).add (hi I (g.pow 2))) ((hi g g).const_mul 2)
  simp only [Pi.add_apply] at hsubtract
  rw [doobDissip_eq_norm_sub_corr, hpt, hsubtract,
    integral_add (hi (g.pow 2) I) (hi I (g.pow 2)), integral_const_mul,
    hrev, stationaryPairMoment_eq E k g g]
  linarith

/-- The full lagged Wilson dissipation is the squared difference of
the same observable at both stationary endpoints. -/
theorem doobDissip_eq_half_stationaryPair_diff_sq
    (E : PrincipalEigenpair Slice β) (k : ℕ) (f : Obs) :
    doobDissip E k f =
      (1 / 2 : ℝ) * ∫ p, (f (Ym p) - f (Y0 p))^2 ∂kStepThreeSliceLaw E k := by
  have h := doobDissip_mask_eq_goodPair_add_crossing E k Set.univ MeasurableSet.univ f
  have hmask : mask Set.univ MeasurableSet.univ f = f := by
    ext x
    change indObs Set.univ MeasurableSet.univ x * f x = f x
    simp [indObs_apply]
  rw [hmask] at h
  simpa [goodPairDissip, crossingEnergy, indObs_apply] using h

/-- Restricting the squared difference to two good endpoints only removes
nonnegative energy. The test at the endpoints stays the original observable. -/
theorem goodPairDissip_le_doobDissip
    (E : PrincipalEigenpair Slice β) (k : ℕ) (G : Set Cfg) (hG : MeasurableSet G) (f : Obs) :
    goodPairDissip E k G hG f ≤ doobDissip E k f := by
  let μ := kStepThreeSliceLaw E k
  have hm : Measurable (Ym : ThreeSliceConfig Slice → Cfg) := measurable_fst.comp measurable_fst
  have h0 : Measurable (Y0 : ThreeSliceConfig Slice → Cfg) := measurable_snd.comp measurable_fst
  have hd : Integrable (fun p => (f (Ym p) - f (Y0 p))^2) μ :=
    ((memLp_two_obs_comp (μ := μ) f hm).sub
      (memLp_two_obs_comp (μ := μ) f h0)).integrable_sq
  let q : ThreeSliceConfig Slice → ℝ :=
    fun p => indObs G hG (Ym p) * indObs G hG (Y0 p) * (f (Ym p) - f (Y0 p))^2
  have hq (p : ThreeSliceConfig Slice) : 0 ≤ q p ∧ q p ≤ (f (Ym p) - f (Y0 p))^2 := by
    dsimp only [q]
    by_cases hmG : Ym p ∈ G <;> by_cases h0G : Y0 p ∈ G <;>
      simp [indObs_apply, hmG, h0G, sq_nonneg]
  have hqint : Integrable q μ := by
    have hqm : Measurable q :=
      (((indObs G hG).measurable.comp hm).mul ((indObs G hG).measurable.comp h0)).mul
        (((f.measurable.comp hm).sub (f.measurable.comp h0)).pow_const 2)
    exact hd.mono' hqm.aestronglyMeasurable (Eventually.of_forall fun p => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hq p).1] using (hq p).2)
  rw [doobDissip_eq_half_stationaryPair_diff_sq]
  exact mul_le_mul_of_nonneg_left (integral_mono hqint hd (fun p => (hq p).2)) (by norm_num)

/-- A lower estimate for the surviving pair energy transfers with exactly the
removed squared norm, without projecting the time-evolved test onto the bad set. -/
theorem doobDissip_ge_of_goodPair_lower_sharp (E : PrincipalEigenpair Slice β) (k : ℕ)
    (A : Set Cfg) (hA : MeasurableSet A) (f : Obs) {c : ℝ}
    (hgood : c * l2NormSq (groundStateMeasure E) (mask Aᶜ hA.compl f) ≤
      goodPairDissip E k Aᶜ hA.compl f) :
    c * (l2NormSq (groundStateMeasure E) f -
      l2NormSq (groundStateMeasure E) (mask A hA f)) ≤ doobDissip E k f := by
  have hsplit := normSq_sub_mask_compl E A hA f
  have hnorm : l2NormSq (groundStateMeasure E) f -
      l2NormSq (groundStateMeasure E) (mask A hA f) =
      l2NormSq (groundStateMeasure E) (mask Aᶜ hA.compl f) := by linarith
  rw [hnorm]
  exact hgood.trans (goodPairDissip_le_doobDissip E k Aᶜ hA.compl f)

/-- The energy lost to crossings is bounded by the original bad-endpoint
mass and by the squared difference at the same lag. The free comparison
parameter allows either error coefficient to be weighted more heavily. -/
theorem crossingEnergy_le_badMass_add_doobDissip
    (E : PrincipalEigenpair Slice β) (k : ℕ) (G : Set Cfg) (hG : MeasurableSet G) (f : Obs)
    {δ : ℝ} (hδ : 0 < δ) :
    crossingEnergy E k G hG f ≤
      (1 + δ) * l2NormSq (groundStateMeasure E) (mask Gᶜ hG.compl f) +
      2 * (1 + δ⁻¹) * doobDissip E k f := by
  let μ := kStepThreeSliceLaw E k
  let J := indObs Gᶜ hG.compl
  let goodSq := (mask G hG f).pow 2
  let badSq := (mask Gᶜ hG.compl f).pow 2
  have hm : Measurable (Ym : ThreeSliceConfig Slice → Cfg) := measurable_fst.comp measurable_fst
  have h0 : Measurable (Y0 : ThreeSliceConfig Slice → Cfg) := measurable_snd.comp measurable_fst
  have hi : Integrable (fun p => J (Ym p) * goodSq (Y0 p)) μ :=
    (memLp_two_obs_comp (μ := μ) J hm).integrable_mul (memLp_two_obs_comp (μ := μ) goodSq h0)
  have hb : Integrable (fun p => badSq (Ym p)) μ :=
    (memLp_two_obs_comp (μ := μ) badSq hm).integrable one_le_two
  have hd : Integrable (fun p => (f (Ym p) - f (Y0 p)) ^ 2) μ :=
    ((memLp_two_obs_comp (μ := μ) f hm).sub
      (memLp_two_obs_comp (μ := μ) f h0)).integrable_sq
  have hmul : δ * (1 + δ⁻¹) = δ + 1 := by
    rw [mul_add, mul_one, mul_inv_cancel₀ hδ.ne']
  have hYoung (x y : ℝ) : y^2 ≤ (1 + δ) * x^2 + (1 + δ⁻¹) * (x - y)^2 := by
    apply (mul_le_mul_iff_right₀ hδ).mp
    rw [mul_add, ← mul_assoc, ← mul_assoc, hmul]
    nlinarith [sq_nonneg (δ * x + (x - y))]
  change (∫ p, J (Ym p) * goodSq (Y0 p) ∂μ) ≤ _
  refine (integral_mono hi ((hb.const_mul (1 + δ)).add (hd.const_mul (1 + δ⁻¹))) ?_).trans ?_
  · intro p
    change indObs Gᶜ hG.compl (Ym p) * (indObs G hG (Y0 p) * f (Y0 p))^2 ≤
      (1 + δ) * (indObs Gᶜ hG.compl (Ym p) * f (Ym p))^2 +
        (1 + δ⁻¹) * (f (Ym p) - f (Y0 p))^2
    by_cases hx : Ym p ∈ G <;> by_cases hy : Y0 p ∈ G <;>
      simp [indObs_apply, hx, hy] <;> first
      | exact hYoung (f (Ym p)) (f (Y0 p))
      | positivity
  · change (∫ p, (1 + δ) * badSq (Ym p) + (1 + δ⁻¹) * (f (Ym p) - f (Y0 p))^2 ∂μ) ≤ _
    rw [integral_add (hb.const_mul _) (hd.const_mul _), integral_const_mul, integral_const_mul,
      kStepThreeSliceLaw_marg_m E k badSq, doobDissip_eq_half_stationaryPair_diff_sq]
    change _ * l2NormSq (groundStateMeasure E) (mask Gᶜ hG.compl f) + _ ≤ _
    ring_nf
    exact le_rfl

/-- For a low-energy Wilson test, the bad-endpoint term is supplied by the same
stationary chessboard estimate, with no bound on the time-evolved observable. -/
theorem crossingEnergy_le_chessboard_add_doobDissip
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β) (k : ℕ)
    {ε θ δ : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε) (hθ : 0 < θ) (hδ : 0 < δ)
    (Q : Finset (spatialTorus3D (2 * (2 * n))).Plaq)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
    (hf : IsLowEnergyRange E 1 θ f) :
    crossingEnergy E k (badSliceSet Q ε)ᶜ (measurableSet_badSliceSet Q ε).compl f ≤
      (1 + δ) * (chessboardRho2 Q.card β ε / θ^2 *
        l2NormSq (groundStateMeasure E) f) + 2 * (1 + δ⁻¹) * doobDissip E k f := by
  have h := crossingEnergy_le_badMass_add_doobDissip E k _ (measurableSet_badSliceSet Q ε).compl f hδ
  rw [mask_normSq] at h
  simp only [compl_compl] at h
  have hδ1 : 0 ≤ 1 + δ := by positivity
  have hmass := badSlice_l2Mass_le_chessboard_of_lowEnergyRange E hβ hε hθ Q f hf
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hmass hδ1) le_rfl)

/-- The mean squared test in a surviving chord cell, weighted by the cell's
flow into the bad set, is charged to the same measured crossing energy.
No lower bound on the stationary mass of the cell is needed in this form. -/
theorem cellEscape_mul_maskNormSq_le_crossingEnergy
    (hβ : 0 ≤ β) (E : PrincipalEigenpair Slice β) {k : ℕ} (hk : 0 < k)
    {A G : Set Cfg} (hA : MeasurableSet A) (hG : MeasurableSet G) (hAG : A ⊆ G)
    {D : ℝ} (hD : ∀ U ∈ A, ∀ V ∈ A, edgeChordSum U V ≤ D) (f : Obs) :
    rectangleFlow E k A Gᶜ hG.compl *
        l2NormSq (groundStateMeasure E) (mask A hA f) ≤
      (Real.exp (2 * β * D) * (groundStateMeasure E).real A) *
        crossingEnergy E k G hG (mask A hA f) := by
  let π := groundStateMeasure E
  let b := indicatorObs Gᶜ hG.compl
  let g := (doobMarkovOp E)^[k] b
  let q := (mask A hA f).pow 2
  let c := Real.exp (2 * β * D) * π.real A
  let flow := rectangleFlow E k A Gᶜ hG.compl
  have hpair : ∫ U, q U * g U ∂π = crossingEnergy E k G hG (mask A hA f) := by
    change l2Inner π q ((doobMarkovOp E)^[k] b) = _
    rw [doobMarkovOp_pow_selfAdjoint E k q b, l2Inner_comm,
      ← stationaryPairMoment_eq E k b q]
    apply integral_congr_ae (Eventually.of_forall fun p => ?_)
    change indicatorObs Gᶜ hG.compl (Ym p) * (mask A hA f (Y0 p))^2 =
      indObs Gᶜ hG.compl (Ym p) * (mask G hG (mask A hA f) (Y0 p))^2
    have hb : indicatorObs Gᶜ hG.compl (Ym p) = indObs Gᶜ hG.compl (Ym p) := rfl
    rw [hb]
    by_cases ha : Y0 p ∈ A
    · have hg := hAG ha
      simp [mask, indObs_apply, ha, hg]
    · simp [mask, indObs_apply, ha]
  change flow * (∫ U, q U ∂π) ≤ c * _
  rw [← hpair, ← integral_const_mul, ← integral_const_mul]
  have hq (U : Cfg) : 0 ≤ q U := sq_nonneg _
  have hqg : Integrable (fun U => q U * g U) π := (q * g).integrable π
  refine integral_mono ((q.integrable π).const_mul flow) (hqg.const_mul c) fun U => ?_
  by_cases hU : U ∈ A
  · have h := rectangleFlow_source_pointwise hβ E hk hA hG.compl hD hU
    change flow ≤ c * g U at h
    calc
      _ ≤ (c * g U) * q U := mul_le_mul_of_nonneg_right h (hq U)
      _ = _ := by ring
  · have hz : q U = 0 := by
      change (indObs A hA U * f U)^2 = 0
      simp [indObs_apply, hU]
    simp [hz]

/-- Summed escape from disjoint surviving chord cells charges only one
global crossing term. In particular the estimate has no factor depending
on the number of cells or on their smallest stationary mass. -/
theorem sum_cellEscapeNormSq_le_badMass_add_doobDissip
    (hβ : 0 ≤ β) (E : PrincipalEigenpair Slice β) {k : ℕ} (hk : 0 < k)
    {ι : Type*} [Fintype ι] (A : ι → Set Cfg) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (A i) (A j))
    (G : Set Cfg) (hG : MeasurableSet G) (hAG : ∀ i, A i ⊆ G)
    (hmass : ∀ i, 0 < (groundStateMeasure E).real (A i))
    {D δ : ℝ} (hD : ∀ i, ∀ U ∈ A i, ∀ V ∈ A i, edgeChordSum U V ≤ D)
    (hδ : 0 < δ) (f : Obs) :
    ∑ i, (rectangleFlow E k (A i) Gᶜ hG.compl / (groundStateMeasure E).real (A i)) *
          l2NormSq (groundStateMeasure E) (mask (A i) (hA i) f) ≤
      Real.exp (2 * β * D) *
        ((1 + δ) * l2NormSq (groundStateMeasure E) (mask Gᶜ hG.compl f) +
          2 * (1 + δ⁻¹) * doobDissip E k f) := by
  classical
  let μ := kStepThreeSliceLaw E k
  let e := Real.exp (2 * β * D)
  let J := indObs Gᶜ hG.compl
  let integrand (u : Obs) (p : ThreeSliceConfig Slice) :=
    J (Ym p) * (mask G hG u (Y0 p))^2
  have hm : Measurable (Ym : ThreeSliceConfig Slice → Cfg) := measurable_fst.comp measurable_fst
  have h0 : Measurable (Y0 : ThreeSliceConfig Slice → Cfg) := measurable_snd.comp measurable_fst
  have hInt (u : Obs) : Integrable (integrand u) μ :=
    (memLp_two_obs_comp (μ := μ) J hm).integrable_mul
      (memLp_two_obs_comp (μ := μ) ((mask G hG u).pow 2) h0)
  have hsum :
      ∑ i, crossingEnergy E k G hG (mask (A i) (hA i) f) ≤ crossingEnergy E k G hG f := by
    change (∑ i, ∫ p, integrand (mask (A i) (hA i) f) p ∂μ) ≤ _
    rw [← integral_finsetSum Finset.univ (fun i _ => hInt (mask (A i) (hA i) f))]
    refine integral_mono (integrable_finsetSum _ (fun i _ => hInt (mask (A i) (hA i) f)))
      (hInt f) fun p => ?_
    by_cases hit : ∃ i, Y0 p ∈ A i
    · obtain ⟨i, hi⟩ := hit
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [integrand, J, mask, indObs_apply, hi]
      · intro j _ hji
        have hj : Y0 p ∉ A j := fun hj => Set.disjoint_left.mp (hdisj j i hji) hj hi
        simp [integrand, mask, indObs_apply, hj]
    · have hz (i : ι) : integrand (mask (A i) (hA i) f) p = 0 := by
        have hi : Y0 p ∉ A i := fun hi => hit ⟨i, hi⟩
        simp [integrand, mask, indObs_apply, hi]
      simp only [hz, Finset.sum_const_zero]
      have hJ : 0 ≤ J (Ym p) := by by_cases h : Ym p ∈ G <;> simp [J, indObs_apply, h]
      exact mul_nonneg hJ (sq_nonneg _)
  calc
    _ ≤ ∑ i, e * crossingEnergy E k G hG (mask (A i) (hA i) f) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (hmass i)]
      have h := cellEscape_mul_maskNormSq_le_crossingEnergy hβ E hk (hA i) hG (hAG i) (hD i) f
      simpa [e, mul_assoc, mul_left_comm, mul_comm] using h
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hsum.trans (crossingEnergy_le_badMass_add_doobDissip E k G hG f hδ))
        (Real.exp_nonneg _)

/-- The opposite-endpoint square in the crossing energy is charged to a
marked prediction plus the true two-lag Doob prediction variance. -/
theorem crossingEnergy_le_marked_prediction_add_dissipation
    (E : PrincipalEigenpair Slice β) (k : ℕ) (G : Set Cfg) (hG : MeasurableSet G) (f : Obs) :
    crossingEnergy E k G hG f ≤
      2 * l2NormSq (groundStateMeasure E) (mask Gᶜ hG.compl ((doobMarkovOp E)^[k] f)) +
      2 * doobDissip E (2 * k) f := by
  let μ := kStepThreeSliceLaw E k
  let π := groundStateMeasure E
  let J := indObs Gᶜ hG.compl
  let Pf := (doobMarkovOp E)^[k] f
  let Gsq := (mask G hG f).pow 2
  let Bsq := (mask Gᶜ hG.compl Pf).pow 2
  have hm : Measurable (Ym : ThreeSliceConfig Slice → Cfg) := measurable_fst.comp measurable_fst
  have h0 : Measurable (Y0 : ThreeSliceConfig Slice → Cfg) := measurable_snd.comp measurable_fst
  have hi : Integrable (fun p => J (Ym p) * Gsq (Y0 p)) μ :=
    (memLp_two_obs_comp (μ := μ) J hm).integrable_mul (memLp_two_obs_comp (μ := μ) Gsq h0)
  have hB : Integrable (fun p => Bsq (Ym p)) μ :=
    (memLp_two_obs_comp (μ := μ) Bsq hm).integrable one_le_two
  have hd : Integrable (fun p => (f (Y0 p) - Pf (Ym p))^2) μ :=
    ((memLp_two_obs_comp (μ := μ) f h0).sub (memLp_two_obs_comp (μ := μ) Pf hm)).integrable_sq
  change (∫ p, J (Ym p) * Gsq (Y0 p) ∂μ) ≤ _
  refine (integral_mono hi ((hB.const_mul 2).add (hd.const_mul 2)) (fun p => ?_)).trans ?_
  · change indObs Gᶜ hG.compl (Ym p) * (indObs G hG (Y0 p) * f (Y0 p))^2 ≤
      2 * (indObs Gᶜ hG.compl (Ym p) * Pf (Ym p))^2 +
        2 * (f (Y0 p) - Pf (Ym p))^2
    by_cases hx : Ym p ∈ G
    · simp [indObs_apply, hx, sq_nonneg]
    · by_cases hy : Y0 p ∈ G
      · simp only [indObs_apply, Set.mem_compl_iff, hx, not_false_eq_true, hy,
          Set.indicator_of_mem, one_mul]
        nlinarith [sq_nonneg (f (Y0 p) - 2 * Pf (Ym p))]
      · simp [indObs_apply, hx, hy]
        positivity
  · have hadd := integral_add (hB.const_mul 2) (hd.const_mul 2)
    have heq : (∫ p, (show ThreeSliceConfig Slice → ℝ from
        (fun x => 2 * Bsq (Ym x)) + (fun x => 2 * (f (Y0 x) - Pf (Ym x))^2)) p ∂μ) =
        (∫ p, 2 * Bsq (Ym p) ∂μ) + (∫ p, 2 * (f (Y0 p) - Pf (Ym p))^2 ∂μ) := hadd
    rw [heq]
    change (∫ p, 2 * Bsq (Ym p) ∂μ) + (∫ p, 2 * (f (Y0 p) - Pf (Ym p))^2 ∂μ) ≤ _
    rw [integral_const_mul, integral_const_mul, kStepThreeSliceLaw_marg_m E k Bsq,
      kStepPredResidual_eq_doobDissip_two_mul E k f]
    rfl

/-- A lower comparison on actual good-endpoint pairs at the physical lag
transfers to the original test. The premise concerns the restricted squared
difference and can be used with any independently proved lower constant. -/
theorem doobDissip_ge_of_goodPair_lower (E : PrincipalEigenpair Slice β) (k : ℕ)
    (A : Set Cfg) (hA : MeasurableSet A) (f : Obs) {c R : ℝ} (hc : 0 ≤ c)
    (hf : l2NormSq (groundStateMeasure E) (mask A hA f) ≤ R)
    (hPf : l2NormSq (groundStateMeasure E) (mask A hA ((doobMarkovOp E)^[k] f)) ≤ R)
    (hgood : c * l2NormSq (groundStateMeasure E) (mask Aᶜ hA.compl f) ≤
      goodPairDissip E k Aᶜ hA.compl f) :
    c * l2NormSq (groundStateMeasure E) f - (c + 4) * R ≤ doobDissip E k f := by
  have hR := (l2NormSq_nonneg (groundStateMeasure E) _).trans hPf
  have hcompare := doobDissip_ge_of_goodPair_lower_sharp E k A hA f hgood
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hf)]

/-- Finite orthogonal spectral sums stay in the same inverse-transfer range
after every lag, so their collar error needs only the original one-step
inverse cutoff. -/
theorem abs_correlation_sub_good_on_physicalBand
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β) (k : ℕ)
    {ε : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε)
    (Q : Finset (spatialTorus3D (2 * (2 * n))).Plaq)
    (a M : ℝ) {d : ℕ}
    (e : Fin d → BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
    (r c : Fin d → ℝ)
    (heig : ∀ i, doobMarkovOp E (e i) = r i • e i)
    (hortho : ∀ i j, i ≠ j → l2Inner (groundStateMeasure E) (e i) (e j) = 0)
    (hband : ∀ i, Real.exp (-a * M) ≤ r i) :
    let f := ∑ i, c i • e i
    let good := mask (badSliceSet Q ε)ᶜ (measurableSet_badSliceSet Q ε).compl f
    |l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[k] f) -
      l2Inner (groundStateMeasure E) good ((doobMarkovOp E)^[k] good)| ≤
      3 * (chessboardRho2 Q.card β ε * Real.exp (2 * a * M) * l2NormSq (groundStateMeasure E) f) := by
  dsimp only
  have hθ := Real.exp_pos (-a * M)
  have hF := isLowEnergyRange_eigenSum E hθ e r c heig hortho hband
  have hP : IsLowEnergyRange E 1 (Real.exp (-a * M)) ((doobMarkovOp E)^[k] (∑ i, c i • e i)) := by
    rw [SU2LowEnergyMultiscaleCoercivity.doobMarkovOp_iterate_sum]
    have heq (i : Fin d) : (doobMarkovOp E)^[k] (c i • e i) = (c i * r i^k) • e i := by
      rw [SU2LowEnergyMultiscaleCoercivity.doobMarkovOp_iterate_smul]
      ext U
      have hh := doobMarkovOp_iterate_eigen E (e i)
        (fun V => congrArg (fun g : BoundedMeasurableObs _ => g V) (heig i)) k U
      change c i * ((doobMarkovOp E)^[k] (e i)) U = (c i * r i^k) * e i U
      rw [hh, mul_assoc]
    simp_rw [heq]
    exact isLowEnergyRange_eigenSum E hθ e r (fun i => c i * r i^k) heig hortho hband
  have h := abs_correlation_sub_good_badSlice_le E k hβ hε hθ Q _ hF hP
  have hex : Real.exp (-a * M)^2 = Real.exp (-(2 * a * M)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hex, div_eq_mul_inv, ← Real.exp_neg, neg_neg] at h
  exact h

/-- On a finite orthogonal physical-band packet, the known chessboard mass
bound supplies the entire localization cost. The substantive input is the
lower estimate on the original squared difference restricted to good pairs. -/
theorem doobDissip_ge_of_goodPair_lower_on_physicalBand
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β) (k : ℕ)
    {ε : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε)
    (Q : Finset (spatialTorus3D (2 * (2 * n))).Plaq)
    (a M : ℝ) {d : ℕ}
    (e : Fin d → BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
    (r c : Fin d → ℝ)
    (heig : ∀ i, doobMarkovOp E (e i) = r i • e i)
    (hortho : ∀ i j, i ≠ j → l2Inner (groundStateMeasure E) (e i) (e j) = 0)
    (hband : ∀ i, Real.exp (-a * M) ≤ r i) {γ : ℝ} (hγ : 0 ≤ γ) :
    let f := ∑ i, c i • e i
    let A := badSliceSet Q ε
    let hA := measurableSet_badSliceSet Q ε
    γ * l2NormSq (groundStateMeasure E) (mask Aᶜ hA.compl f) ≤
      goodPairDissip E k Aᶜ hA.compl f →
    γ * (1 - chessboardRho2 Q.card β ε * Real.exp (2 * a * M)) *
      l2NormSq (groundStateMeasure E) f ≤ doobDissip E k f := by
  dsimp only
  intro hgood
  have hbad := badSlice_l2Mass_le_chessboard_on_physicalBand
    E hβ hε Q a M e r c heig hortho hband
  dsimp only at hbad
  rw [← mask_normSq E _ (measurableSet_badSliceSet Q ε)] at hbad
  have hcompare := doobDissip_ge_of_goodPair_lower_sharp E k (badSliceSet Q ε)
    (measurableSet_badSliceSet Q ε) _ hgood
  calc
    _ = γ * (l2NormSq (groundStateMeasure E) (∑ i, c i • e i) -
        chessboardRho2 Q.card β ε * Real.exp (2 * a * M) *
          l2NormSq (groundStateMeasure E) (∑ i, c i • e i)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (sub_le_sub_left hbad _) hγ).trans hcompare

end

end MathIR.YM.SU2WilsonGoodEndpointLocalization

#print axioms MathIR.YM.SU2WilsonGoodEndpointLocalization.abs_correlation_sub_good_badSlice_le

#print axioms MathIR.YM.SU2WilsonGoodEndpointLocalization.abs_correlation_sub_good_on_physicalBand

#print axioms MathIR.YM.SU2WilsonGoodEndpointLocalization.doobDissip_mask_eq_goodPair_add_crossing

#print axioms MathIR.YM.SU2WilsonGoodEndpointLocalization.abs_doobDissip_sub_good_le

#print axioms MathIR.YM.SU2WilsonGoodEndpointLocalization.crossingEnergy_le_marked_prediction_add_dissipation

#print axioms MathIR.YM.SU2WilsonGoodEndpointLocalization.doobDissip_ge_of_goodPair_lower

#print axioms MathIR.YM.SU2WilsonGoodEndpointLocalization.goodPairDissip_le_doobDissip

#print axioms MathIR.YM.SU2WilsonGoodEndpointLocalization.doobDissip_ge_of_goodPair_lower_sharp

#print axioms MathIR.YM.SU2WilsonGoodEndpointLocalization.doobDissip_ge_of_goodPair_lower_on_physicalBand

#print axioms MathIR.YM.SU2WilsonGoodEndpointLocalization.crossingEnergy_le_badMass_add_doobDissip

#print axioms MathIR.YM.SU2WilsonGoodEndpointLocalization.crossingEnergy_le_chessboard_add_doobDissip

#print axioms MathIR.YM.SU2WilsonGoodEndpointLocalization.cellEscape_mul_maskNormSq_le_crossingEnergy

#print axioms MathIR.YM.SU2WilsonGoodEndpointLocalization.sum_cellEscapeNormSq_le_badMass_add_doobDissip
