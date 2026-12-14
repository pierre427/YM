import MathIR.YM.SU2WilsonProjectedPivotVariance
import MathIR.YM.SU2WilsonCenterEvenQuadratic
import MathIR.YM.R2ZeroModeH2CoarseTransitionBridge

/-!
# Polynomial native Dirichlet floor for the stationary Wilson plaquette

A refresh of one edge is governed by its original Wilson conditional Haar
law. The spatial plaquette character reads a translated half-trace of that
draw. Both time neighbors belong to the conditioning field, so the
stationary variance comparator transfers the local fluctuation floor to
the normalized center-even Wilson transfer.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonStationaryPlaquetteDirichlet

open MeasureTheory ProbabilityTheory
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.BridgeOneColorFactorization (plaqEdge)
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.CanonicalTwoTimeWindow (canonSpec)
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.R2ZeroModeH2CoarseTransitionBridge (doobMarkovOp_iterate_smul)
open MathIR.YM.ResamplingTransferComparator (memLp_two_obs_comp doob_dirichlet_eq)
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2ThreeSlicePinnedDisintegration
open MathIR.YM.SU2ThreeSliceSingleLinkTilt
open MathIR.YM.SU2VolumeUniformLocalDoobEscape (incidentPlaqs mem_incidentPlaqs_of_plaqEdge)
open MathIR.YM.SU2WilsonCenterEvenQuadratic (IsCenterEven centeredBarePlaquetteDefect_centerEven)
open MathIR.YM.SU2WilsonLocalPlaqJumpMoment (updateEdge measurable_updateEdge)
open MathIR.YM.SU2WilsonNestedBlockingInstantiation (doobDissip)
open MathIR.YM.SU2WilsonProjectedPivotVariance
open MathIR.YM.SU2WilsonProjectedWindingStrip (projectedStapleConstant)
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.WilsonTimeMomentCertificate
  (barePlaquetteDefect centeredBarePlaquetteDefect doobDissip_eq_canonical_spectral_moment)

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}
local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S
local notation "Triple" => (Cfg × Cfg) × Cfg
local notation "Edge" => SpatialSlice.Edge (spatialTorus3D L)
local notation "Plaq" => SpatialSlice.Plaq (spatialTorus3D L)

/-- The conditional variance given both neighbors and all other middle
links is the variance of the actual single-link Wilson redraw. -/
theorem condVar_middle_eq_singleLink_ae (hL : 2 ≤ L) (E : PrincipalEigenpair S β)
    (e : Edge) (f : BoundedMeasurableObs Cfg) :
    Var[(fun p : Triple => f p.1.2); threeSliceLaw E | sliceExtSigma S {e}] =ᵐ[threeSliceLaw E]
      fun p => variance (fun g => f (updateEdge p.1.2 e g)) (singleLinkCondLaw β e p.1.1 p.2 p.1.2) := by
  let μ := threeSliceLaw E
  let X : Triple → ℝ := fun p => f p.1.2
  have hX : Measurable X := f.measurable'.comp (measurable_snd.comp measurable_fst)
  have hXp : MemLp X 2 μ := memLp_two_obs_comp f (measurable_snd.comp measurable_fst)
  have hX2 : Measurable (X ^ 2) := hX.pow_const 2
  have h1 := condExp_threeSliceLaw_eq_pinned_ae S β {e} E hX (hXp.integrable one_le_two)
  have h2 := condExp_threeSliceLaw_eq_pinned_ae S β {e} E hX2 hXp.integrable_sq
  have hvar := condVar_ae_eq_condExp_sq_sub_sq_condExp (sliceExtSigma_le S {e}) hXp
  filter_upwards [hvar, h1, h2] with p hp hp1 hp2
  rw [hp]
  change μ[X ^ 2 | sliceExtSigma S {e}] p - (μ[X | sliceExtSigma S {e}] p)^2 = _
  rw [hp1, hp2, integral_pinnedThreeSliceMeasure_singleton_eq hL β e p hX2,
    integral_pinnedThreeSliceMeasure_singleton_eq hL β e p hX]
  let ν := singleLinkCondLaw β e p.1.1 p.2 p.1.2
  have hmeas : Measurable (fun g => f (updateEdge p.1.2 e g)) :=
    f.measurable'.comp ((measurable_updateEdge e).comp (measurable_const.prodMk measurable_id))
  obtain ⟨M, hM⟩ := f.bounded'
  have hf : MemLp (fun g => f (updateEdge p.1.2 e g)) 2 ν :=
    MemLp.of_bound hmeas.aestronglyMeasurable M (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs]; exact hM _)
  exact (variance_eq_sub hf).symm

/-- Each edge incident to the tested plaquette yields the projected
variance floor, on the true stationary conditional (at fixed exterior). -/
theorem centeredPlaquette_singleLink_variance_ge (hβ : 0 ≤ β) (hL : 2 ≤ L)
    (E : PrincipalEigenpair S β) (q : Plaq) (e : Edge) (he : q ∈ incidentPlaqs e) (p : Triple) :
    projectedPivotRadius β ^ 2 / 2 ≤ variance
      (fun g => centeredBarePlaquetteDefect E q (updateEdge p.1.2 e g))
      (singleLinkCondLaw β e p.1.1 p.2 p.1.2) := by
  let A := plaqStaple e q p.1.2
  let c := ∫ U, barePlaquetteDefect q U ∂groundStateMeasure E
  let ν := singleLinkCondLaw β e p.1.1 p.2 p.1.2
  let X : SU2Mat → ℝ := fun g => halfReTr (g * A⁻¹)
  have hX : Measurable X := continuous_halfReTr.measurable.comp (continuous_mul_const _).measurable
  have htrace (g : SU2Mat) : halfReTr (plaqHolonomy S (updateEdge p.1.2 e g) q) = X g := by
    rw [halfReTr_plaqHolonomy_updateEdge_eq_staple hL e he]
    change halfReTr (A * g⁻¹) = halfReTr (g * A⁻¹)
    rw [← MathIR.YM.CanonicalTransferOperatorVacuum.halfReTr_inv (A * g⁻¹), mul_inv_rev, inv_inv]
  have hEq : (fun g => centeredBarePlaquetteDefect E q (updateEdge p.1.2 e g)) =
      fun g => -X g + (1 - c) := by
    funext g
    change 1 - halfReTr (plaqHolonomy S (updateEdge p.1.2 e g) q) - c * 1 = _
    rw [htrace]
    ring
  have hNeg : AEStronglyMeasurable (fun g => -X g) ν := hX.neg.aestronglyMeasurable
  rw [hEq, variance_add_const hNeg, variance_fun_neg]
  exact singleLinkCondLaw_halfReTr_variance_ge hβ e p.1.1 p.2 p.1.2 A⁻¹

/-- The actual stationary center-even plaquette dissipates in one step
at least the projected pivot floor divided by the two-anchor comparator. -/
theorem projectedPivotRadius_sq_div_three_le_centeredPlaquette_doobDissip
    (hβ : 0 ≤ β) (hL : 2 ≤ L) (E : PrincipalEigenpair S β) (q : Plaq) :
    projectedPivotRadius β ^ 2 / 3 ≤ doobDissip E 1 (centeredBarePlaquetteDefect E q) := by
  let e := plaqEdge S q 0
  let f := centeredBarePlaquetteDefect E q
  let m := sliceExtSigma S {e}
  let μ := threeSliceLaw E
  have he : q ∈ incidentPlaqs e := mem_incidentPlaqs_of_plaqEdge q 0
  have hce : @Measurable Triple (ThreeSliceExtParam S {e}) m _ (sliceExtProj S {e}) :=
    comap_measurable (sliceExtProj S {e})
  have hprev : StronglyMeasurable[m] (fun p : Triple => f (Ym p)) :=
    (f.measurable'.comp (measurable_fst.comp hce)).stronglyMeasurable
  have hnext : StronglyMeasurable[m] (fun p : Triple => f (Y1 p)) :=
    (f.measurable'.comp ((measurable_fst.comp measurable_snd).comp hce)).stronglyMeasurable
  have hs := condVar_middle_eq_singleLink_ae hL E e f
  have hlo : ∀ᵐ p ∂μ, projectedPivotRadius β ^ 2 / 2 ≤ Var[(fun p : Triple => f (Y0 p)); μ | m] p := by
    filter_upwards [hs] with p hp
    rw [hp]
    exact centeredPlaquette_singleLink_variance_ge hβ hL E q e he p
  have hint := integral_mono_ae (integrable_const _) (integrable_condVar (μ := μ) (m := m)) hlo
  rw [integral_const, probReal_univ, one_smul] at hint
  have hcmp := threeSliceLaw_condVar_le_three_halves_dirichlet hβ E
    (sliceExtSigma_le S {e}) f hprev hnext
  rw [doob_dirichlet_eq E f] at hcmp
  have hD : doobDissip E 1 f = l2Inner (groundStateMeasure E) f f -
      l2Inner (groundStateMeasure E) f (doobMarkovOp E f) := by
    rw [doobDissip, Function.iterate_one, l2Inner_sub_right]
  rw [← hD] at hcmp
  linarith only [hint.trans hcmp]

/-- The nonnegative normalized Wilson spectrum makes dissipation
nondecreasing from the first step to every positive lag. -/
theorem doobDissip_one_le_positive_lag (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs Cfg) (k : ℕ) (hk : 0 < k) :
    doobDissip E 1 f ≤ doobDissip E k f := by
  let ν := (canonSpec hβ E (E.ψ0 * f)).restrict (Set.Icc (0 : ℝ) 1)
  have hInt (j : ℕ) : Integrable (fun x : ℝ => 1 - x^j) ν :=
    (integrable_const _).sub ((continuous_pow j).continuousOn.integrableOn_compact isCompact_Icc)
  have hMono : ∀ᵐ x ∂ν, 1 - x^1 ≤ 1 - x^k := by
    filter_upwards [ae_restrict_mem (μ := canonSpec hβ E (E.ψ0 * f)) measurableSet_Icc] with x hx
    cases k with
    | zero => omega
    | succ j =>
      rw [pow_one, pow_succ]
      exact sub_le_sub_left (mul_le_of_le_one_left hx.1 (pow_le_one₀ hx.1 hx.2)) _
  rw [doobDissip_eq_canonical_spectral_moment hβ, doobDissip_eq_canonical_spectral_moment hβ]
  exact integral_mono_ae (hInt 1) (hInt k) hMono

/-- The same actual centered observable has the polynomial floor at
every positive lag and lies in the center-even sector. -/
theorem centeredPlaquette_doobDissip_pos_lag (hβ : 0 ≤ β) (hL : 2 ≤ L)
    (E : PrincipalEigenpair S β) (q : Plaq) (k : ℕ) (hk : 0 < k) :
    IsCenterEven S (centeredBarePlaquetteDefect E q) ∧
      projectedPivotRadius β ^ 2 / 3 ≤ doobDissip E k (centeredBarePlaquetteDefect E q) :=
  ⟨centeredBarePlaquetteDefect_centerEven S β E q,
    (projectedPivotRadius_sq_div_three_le_centeredPlaquette_doobDissip hβ hL E q).trans
      (doobDissip_one_le_positive_lag hβ E _ k hk)⟩

omit [NeZero L] in
/-- Coupling rescaling gives a uniform amplitude for the projected pivot. -/
theorem inv_projectedStaple_le_rescaled_pivot (hβ : 1 ≤ β) :
    (28 * projectedStapleConstant)⁻¹ ≤ β * projectedPivotRadius β := by
  have hβ₀ : 0 < β := zero_lt_one.trans_le hβ
  have hC : 0 < projectedStapleConstant := by unfold projectedStapleConstant; positivity
  unfold projectedPivotRadius
  rw [← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hlin : 1 + 6 * β ≤ 7 * β := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hlin (show 0 ≤ 4 * projectedStapleConstant by positivity)]

/-- The inverse-coupling-sized bare fluctuation has a uniform absolute
Dirichlet floor after multiplying the centered plaquette by `β`, at any
positive lag (in particular `⌈s/a⌉`). -/
theorem rescaledCenteredPlaquette_doobDissip_ge (hβ : 1 ≤ β) (hL : 2 ≤ L)
    (E : PrincipalEigenpair S β) (q : Plaq) (k : ℕ) (hk : 0 < k) :
    1 / (3 * (28 * projectedStapleConstant)^2) ≤
      doobDissip E k (β • centeredBarePlaquetteDefect E q) := by
  let f := centeredBarePlaquetteDefect E q
  have hβ₀ : 0 < β := zero_lt_one.trans_le hβ
  have hC : 0 < projectedStapleConstant := by unfold projectedStapleConstant; positivity
  have hRatio := inv_projectedStaple_le_rescaled_pivot hβ
  have hSq := pow_le_pow_left₀ (inv_nonneg.mpr (by positivity :
    (0 : ℝ) ≤ 28 * projectedStapleConstant)) hRatio 2
  have hScale : doobDissip E k (β • f) = β^2 * doobDissip E k f := by
    unfold doobDissip
    rw [doobMarkovOp_iterate_smul, ← smul_sub, l2Inner_smul_left, l2Inner_smul_right]
    ring
  rw [hScale]
  have h := mul_le_mul_of_nonneg_left (centeredPlaquette_doobDissip_pos_lag hβ₀.le hL E q k hk).2
    (sq_nonneg β)
  have hSq' : (1 / (3 * (28 * projectedStapleConstant)^2)) ≤ β^2 * (projectedPivotRadius β)^2 / 3 := by
    have he := div_le_div_of_nonneg_right hSq (by norm_num : (0 : ℝ) ≤ 3)
    rw [inv_pow, mul_pow, mul_pow] at he
    refine (le_of_eq ?_).trans he
    rw [← one_div, div_div, mul_pow, mul_comm 3]
  change _ ≤ β^2 * doobDissip E k f
  exact hSq'.trans (by rw [mul_div_assoc]; exact h)

/-- The uniform absolute floor at the actual rounded positive physical lag. -/
theorem rescaledCenteredPlaquette_doobDissip_physicalLag_ge (hβ : 1 ≤ β) (hL : 2 ≤ L)
    (E : PrincipalEigenpair S β) (q : Plaq) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    1 / (3 * (28 * projectedStapleConstant)^2) ≤
      doobDissip E (Nat.ceil (s / a)) (β • centeredBarePlaquetteDefect E q) :=
  rescaledCenteredPlaquette_doobDissip_ge hβ hL E q _ (Nat.ceil_pos.mpr (div_pos hs ha))

#print axioms rescaledCenteredPlaquette_doobDissip_physicalLag_ge
#print axioms centeredPlaquette_doobDissip_pos_lag
#print axioms condVar_middle_eq_singleLink_ae
#print axioms centeredPlaquette_singleLink_variance_ge
#print axioms projectedPivotRadius_sq_div_three_le_centeredPlaquette_doobDissip

end
end MathIR.YM.SU2WilsonStationaryPlaquetteDirichlet
