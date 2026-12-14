import MathIR.YM.SU2WilsonGoodEndpointLocalization
import MathIR.YM.R2ZeroModeH2CoarseTransitionBridge

/-!
# Additive localization of the native Wilson lag form

The mass of the original test outside the good set controls the cost of
extending its restriction by zero. The argument uses stationarity and
native `L²` contraction at the same lag.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonLagGoodLocalization

open MeasureTheory
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.R2ZeroModeH2CoarseTransitionBridge (doobMarkovOp_iterate_sub)
open MathIR.YM.SU2WilsonBadExteriorEscape (indObs indObs_apply)

open MathIR.YM.SU2WilsonGoodEndpointLocalization (mask mask_normSq normSq_sub_mask_compl)
open MathIR.YM.SU2WilsonNestedBlockingInstantiation (doobDissip doobMarkovOp_l2NormSq_le)

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}
local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S
local notation "Obs" => BoundedMeasurableObs Cfg

private theorem l2Norm_le_of_l2NormSq_le {μ : Measure Cfg} {f g : Obs}
    (h : l2NormSq μ f ≤ l2NormSq μ g) : l2Norm μ f ≤ l2Norm μ g := by
  rw [← l2Norm_sq, ← l2Norm_sq] at h
  nlinarith [l2Norm_nonneg μ f, l2Norm_nonneg μ g]

private theorem doobIterate_norm_le (E : PrincipalEigenpair S β) (k : ℕ) (f : Obs) :
    l2Norm (groundStateMeasure E) ((doobMarkovOp E)^[k] f) ≤ l2Norm (groundStateMeasure E) f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (l2Norm_le_of_l2NormSq_le (doobMarkovOp_l2NormSq_le E _)).trans ih

private theorem lag_corr_mask_bound (E : PrincipalEigenpair S β) (k : ℕ)
    (G : Set Cfg) (hG : MeasurableSet G) (f : Obs) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmass : l2NormSq (groundStateMeasure E) (mask Gᶜ hG.compl f) ≤
      δ^2 * l2NormSq (groundStateMeasure E) f) :
    |l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[k] f) -
      l2Inner (groundStateMeasure E) (mask G hG f) ((doobMarkovOp E)^[k] (mask G hG f))| ≤
        2 * δ * l2NormSq (groundStateMeasure E) f := by
  let π := groundStateMeasure E
  let g := mask G hG f
  let b := mask Gᶜ hG.compl f
  let T := (doobMarkovOp E)^[k]
  have hb : b = f - g := by
    ext U
    change indObs Gᶜ hG.compl U * f U = f U - indObs G hG U * f U
    by_cases hU : U ∈ G <;> simp [indObs_apply, hU]
  have hbNorm : l2Norm π b ≤ δ * l2Norm π f := by
    have h := hmass
    change l2NormSq π b ≤ δ^2 * l2NormSq π f at h
    rw [← l2Norm_sq, ← l2Norm_sq, ← mul_pow] at h
    nlinarith [l2Norm_nonneg π b, mul_nonneg hδ (l2Norm_nonneg π f)]
  have hgNorm : l2Norm π g ≤ l2Norm π f := by
    apply l2Norm_le_of_l2NormSq_le
    have hsplit := normSq_sub_mask_compl E Gᶜ hG.compl f
    simp only [compl_compl] at hsplit
    linarith only [hsplit, l2NormSq_nonneg π b]
  have h1 : |l2Inner π b (T f)| ≤ δ * l2NormSq π f := by
    calc
      _ ≤ l2Norm π b * l2Norm π (T f) := abs_l2Inner_le π _ _
      _ ≤ (δ * l2Norm π f) * l2Norm π f := mul_le_mul hbNorm
        (doobIterate_norm_le E k f) (l2Norm_nonneg π _) (mul_nonneg hδ (l2Norm_nonneg π _))
      _ = _ := by rw [← l2Norm_sq]; ring
  have hTb : T b = T f - T g := by
    rw [hb]
    exact doobMarkovOp_iterate_sub E k f g
  have h2 : |l2Inner π g (T b)| ≤ δ * l2NormSq π f := by
    calc
      _ ≤ l2Norm π g * l2Norm π (T b) := abs_l2Inner_le π _ _
      _ ≤ l2Norm π f * (δ * l2Norm π f) := mul_le_mul hgNorm
        ((doobIterate_norm_le E k b).trans hbNorm) (l2Norm_nonneg π _) (l2Norm_nonneg π _)
      _ = _ := by rw [← l2Norm_sq]; ring
  have heq : l2Inner π f (T f) - l2Inner π g (T g) =
      l2Inner π b (T f) + l2Inner π g (T b) := by
    rw [hTb, hb, l2Inner_sub_left, l2Inner_sub_right]
    ring
  change |l2Inner π f (T f) - l2Inner π g (T g)| ≤ 2 * δ * l2NormSq π f
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith only [h1, h2])

private theorem lagDissip_sub_mask_eq (E : PrincipalEigenpair S β) (k : ℕ)
    (G : Set Cfg) (hG : MeasurableSet G) (f : Obs) :
    doobDissip E k f - doobDissip E k (mask G hG f) =
      l2NormSq (groundStateMeasure E) (mask Gᶜ hG.compl f) -
        (l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[k] f) -
        l2Inner (groundStateMeasure E) (mask G hG f) ((doobMarkovOp E)^[k] (mask G hG f))) := by
  have h := normSq_sub_mask_compl E Gᶜ hG.compl f
  simp only [compl_compl] at h
  simp only [doobDissip, l2Inner_sub_right, l2Inner_self_eq_l2NormSq]
  linarith only [h]

/-- Extending the good-region restriction by zero changes the lag form by
at most `(2δ + δ²)‖f‖²`, using only the bad mass of the original test. -/
theorem abs_doobDissip_sub_mask_le_of_badMass (E : PrincipalEigenpair S β) (k : ℕ)
    (G : Set Cfg) (hG : MeasurableSet G) (f : Obs) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmass : (∫ U in Gᶜ, (f U)^2 ∂groundStateMeasure E) ≤ δ^2 * l2NormSq (groundStateMeasure E) f) :
    |doobDissip E k f - doobDissip E k (mask G hG f)| ≤ (2 * δ + δ^2) *
      l2NormSq (groundStateMeasure E) f := by
  rw [← mask_normSq E Gᶜ hG.compl f] at hmass
  have h := lag_corr_mask_bound E k G hG f hδ hmass
  rw [lagDissip_sub_mask_eq E k G hG f]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (l2NormSq_nonneg _ _), add_mul]
  linarith only [hmass, h]

/-- In the direction used to transfer lower bounds, the bad mass
contributes favorably to the stationary norm term. The loss is `2δ‖f‖²`. -/
theorem doobDissip_ge_mask_sub_of_badMass (E : PrincipalEigenpair S β) (k : ℕ)
    (G : Set Cfg) (hG : MeasurableSet G) (f : Obs) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmass : (∫ U in Gᶜ, (f U)^2 ∂groundStateMeasure E) ≤ δ^2 * l2NormSq (groundStateMeasure E) f) :
    doobDissip E k (mask G hG f) - 2 * δ * l2NormSq (groundStateMeasure E) f ≤ doobDissip E k f := by
  rw [← mask_normSq E Gᶜ hG.compl f] at hmass
  have h := (abs_le.mp (lag_corr_mask_bound E k G hG f hδ hmass)).2
  have heq := lagDissip_sub_mask_eq E k G hG f
  linarith only [h, heq, l2NormSq_nonneg (groundStateMeasure E) (mask Gᶜ hG.compl f)]

/-- A lower bound on the cut test transfers to the full test with an
explicit loss for the discarded squared norm and the change in lag form. -/
theorem doobDissip_ge_of_mask_lower_and_badMass (E : PrincipalEigenpair S β) (k : ℕ)
    (G : Set Cfg) (hG : MeasurableSet G) (f : Obs) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hmass : (∫ U in Gᶜ, (f U)^2 ∂groundStateMeasure E) ≤ δ^2 * l2NormSq (groundStateMeasure E) f)
    (hcut : γ * l2NormSq (groundStateMeasure E) (mask G hG f) ≤ doobDissip E k (mask G hG f)) :
    (γ * (1 - δ^2) - 2 * δ) * l2NormSq (groundStateMeasure E) f ≤ doobDissip E k f := by
  have h := doobDissip_ge_mask_sub_of_badMass E k G hG f hδ hmass
  rw [← mask_normSq E Gᶜ hG.compl f] at hmass
  have hsplit := normSq_sub_mask_compl E Gᶜ hG.compl f
  simp only [compl_compl] at hsplit
  have hsurvive : (1 - δ^2) * l2NormSq (groundStateMeasure E) f ≤
      l2NormSq (groundStateMeasure E) (mask G hG f) := by
    rw [sub_mul, one_mul]
    linarith only [hsplit, hmass]
  have hγsurvive := (mul_le_mul_of_nonneg_left hsurvive hγ).trans hcut
  rw [sub_mul, mul_assoc]
  linarith only [h, hγsurvive]

/-- A common concentration estimate and lag lower bound on the masked
family give a common lower bound on the original family. -/
theorem doobDissip_family_ge_of_mask_lower_and_badMass {ι : Type*}
    (E : PrincipalEigenpair S β) (k : ℕ) (G : Set Cfg) (hG : MeasurableSet G)
    (f : ι → Obs) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hmass : ∀ i, (∫ U in Gᶜ, (f i U)^2 ∂groundStateMeasure E) ≤ δ^2 *
        l2NormSq (groundStateMeasure E) (f i))
    (hcut : ∀ i, γ * l2NormSq (groundStateMeasure E) (mask G hG (f i)) ≤
        doobDissip E k (mask G hG (f i))) :
    ∀ i, (γ * (1 - δ^2) - 2 * δ) * l2NormSq (groundStateMeasure E) (f i) ≤ doobDissip E k (f i) :=
  fun i => doobDissip_ge_of_mask_lower_and_badMass E k G hG (f i) hδ hγ (hmass i) (hcut i)

#print axioms abs_doobDissip_sub_mask_le_of_badMass
#print axioms doobDissip_ge_mask_sub_of_badMass
#print axioms doobDissip_family_ge_of_mask_lower_and_badMass

end
end MathIR.YM.SU2WilsonLagGoodLocalization
