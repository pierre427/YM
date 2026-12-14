import MathIR.YM.SU2WilsonTemporalDefectBound
import MathIR.YM.SU2WilsonProjectedPivotVariance
import MathIR.YM.SU2LowEnergyBadExteriorNonconcentrationBridge

/-!
  MathIR/YM/SU2WilsonPlaquetteVarianceFloor.lean
  ----------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, standard axioms only).

  Wave 2 **unconditional, volume-uniform plaquette variance floor & Dirichlet Rayleigh quotient**
  on the real 4D `SU(2)` Wilson lattice:

  1. **Exact Hilbert-space / ground-state variance identification (`centeredMark_norm_sq_eq_groundState_variance`):**
     For every `SpatialSlice S`, `β : ℝ`, `E : PrincipalEigenpair S β`, and gauge-invariant
     `f : BoundedMeasurableObs (SpatialConfig S)`,
       `‖centeredMark S E f hf‖ ^ 2 = variance (fun U => f U) (groundStateMeasure E)`.

  2. **Law of Total Variance on the 4D Wilson three-slice measure (`groundState_variance_ge_of_singleLink_variance_floor`):**
     Using `integral_threeSliceLaw_Y0` and `threeSliceLaw_singleLink_disintegration`, for any
     `2 ≤ L`, any `β : ℝ`, any edge `e : (spatialTorus3D L).Edge`, and any bounded measurable
     observable `f`, if the exact six-staple single-link conditional variance is uniformly bounded
     below by `c`:
       `∀ p, c ≤ variance (fun g => f (updateEdge p.1.2 e g)) (singleLinkCondLaw β e p.1.1 p.2 p.1.2)`
     then `c ≤ variance (fun U => f U) (groundStateMeasure E)` (completely independent of `L`).

  3. **Unconditional volume-uniform plaquette variance floor (`plaquette_variance_ge_uniform`,
     `smearedSinglePlaqVec_bare_norm_sq_ge_uniform`):**
     Combining (2) with `SU2WilsonProjectedPivotVariance.singleLinkCondLaw_halfReTr_variance_ge`
     (for the 6-staple tilted `SU(2)` Haar law with staple norm `≤ 6`), for EVERY `2 ≤ L`,
     EVERY `0 ≤ β`, EVERY `E : PrincipalEigenpair (spatialTorus3D L) β`, and EVERY spatial
     plaquette `p : (spatialTorus3D L).Plaq`:
       `projectedPivotRadius β ^ 2 / 2 ≤ ‖smearedSinglePlaqVec (spatialTorus3D L) E α 0 p‖ ^ 2`
     i.e.
       `(32 * projectedStapleConstant ^ 2 * (1 + 6 * β) ^ 2)⁻¹ ≤ Var_{L,β}(P_p)`
     scaling as `Θ(1 / (1 + 6 β)²)` with **zero dependence on the lattice volume `L`**.

  4. **Unconditional volume-uniform Dirichlet Rayleigh quotient (`exists_singleBarePlaq_dirichletRayleigh_le_uniform`):**
     Combining (3) with Wave 1's volume-uniform Dirichlet energy upper bound
     `exists_singleBarePlaq_oneStepDirichletEnergy_le_uniform` (`E_dir(P_p) ≤ (32 * B) / (3 * β)`),
     for EVERY `2 ≤ L`, EVERY `1 ≤ β`, and EVERY `E : PrincipalEigenpair (spatialTorus3D L) β`,
     there exists a spatial plaquette `p` with:
       - `0 < ‖v_p‖ ^ 2` (and `projectedPivotRadius β ^ 2 / 2 ≤ ‖v_p‖ ^ 2`),
       - `oneStepDirichletEnergy (spatialTorus3D L) E v_p ≤ (32 * stationaryDefectEntropyBudget) / (3 * β)`,
       - `oneStepDirichletEnergy (spatialTorus3D L) E v_p / ‖v_p‖ ^ 2 ≤ barePlaqRayleighBound β`,
     where `barePlaqRayleighBound β = (1024 * stationaryDefectEntropyBudget * projectedStapleConstant ^ 2 * (1 + 6 * β) ^ 2) / (3 * β)`
     is **completely independent of the lattice volume `L`**.

  `what_it_does_not_establish`:
  - For a *bare* single plaquette, `barePlaqRayleighBound β` grows linearly as `O(β)` at large `β`
    (since `E_dir(P_p) ~ O(1/β)` and `Var(P_p) ~ Θ(1/β²)`; even with exact UV 2-gluon cancellation
    a bare plaquette has `E_dir / Var = O(1)`, NOT `O(a)`).
  - Reaching the continuum-limit premise `E_dir(O_sm) / Var(O_sm) ≤ K * a` required by
    `SU2WilsonSlabSurvivalToContinuum.wilson_dirichlet_energy_to_continuum_decay_of_frequently_joint`
    still requires a pre-squaring 3D-smeared or blocked observable at fixed physical radius
    `r₀ = r * a` together with weak-coupling small-field Lipschitz and smeared-variance control.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory Set
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2WilsonKLSusceptibility (centeredMark centeredMark_orth corr corr_zero)
open MathIR.YM.SU2WilsonSlabSurvivalToContinuum
open MathIR.YM.SU2WilsonSmearedPlaquetteDirichlet
open MathIR.YM.SU2WilsonSmearedDirichletDischarge
open MathIR.YM.SU2WilsonLocalDirichletUniform
open MathIR.YM.SU2WilsonStationaryExponentialDefect (stationaryDefectEntropyBudget)
open MathIR.YM.SU2WilsonTemporalDefectBound
open MathIR.YM.VacuumThreeSliceLawWitness (threeSliceLaw isProbabilityMeasure_threeSliceLaw)
open MathIR.YM.SU2ThreeSliceBadExteriorVariance (ThreeSliceConfig)
open MathIR.YM.SU2ThreeSliceSingleLinkTilt
open MathIR.YM.SU2WilsonLocalPlaqJumpMoment (updateEdge)
open MathIR.YM.SU2WilsonProjectedWindingStrip (projectedStapleConstant)
open MathIR.YM.SU2WilsonProjectedPivotVariance
open MathIR.YM.SU2LowEnergyBadExteriorNonconcentration (integral_threeSliceLaw_Y0)

namespace MathIR.YM.SU2WilsonPlaquetteVarianceFloor

/-! ## 1. Exact ground-state variance identification and Law of Total Variance -/

/-- Squared deviation `(f - c)²` packaged as a `BoundedMeasurableObs`. -/
private def subConstSqObs {α : Type*} [MeasurableSpace α]
    (f : BoundedMeasurableObs α) (c : ℝ) : BoundedMeasurableObs α where
  toFun x := (f x - c) ^ 2
  measurable' := (f.measurable'.sub_const c).pow_const 2
  bounded' := by
    obtain ⟨Bf, hBf⟩ := f.bounded'
    refine ⟨(Bf + |c|) ^ 2, fun x => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (hBf x) le_rfl)) 2

/-- Exact identification of the Hilbert-space norm squared `‖centeredMark S E f hf‖²`
with the ground-state probability variance `variance f (groundStateMeasure E)`. -/
theorem centeredMark_norm_sq_eq_groundState_variance (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f) :
    ‖centeredMark S E f hf‖ ^ 2 =
      variance (fun U => f U) (groundStateMeasure E) := by
  set μ := sliceHaar S
  set c := ∫ U, f U ∂(groundStateMeasure E)
  have hc_eq : c = ∫ U, f U * E.ψ0 U ^ 2 ∂μ := by
    change ∫ U, f U ∂(groundStateMeasure E) = _
    rw [integral_groundStateMeasure E f]
    refine integral_congr_ae (.of_forall fun U => ?_)
    ring
  have hvc_inner : ⟪psi0Phys S E, sliceMulPhysOp S f hf (psi0Phys S E)⟫ = c := by
    rw [hc_eq]
    change ⟪obsToL2 S E.ψ0, sliceMulOpL2 S f (obsToL2 S E.ψ0)⟫ = _
    rw [sliceMulOpL2_obsToL2, obsToL2_inner, l2Inner]
    refine integral_congr_ae (.of_forall fun U => ?_)
    change E.ψ0 U * (f U * E.ψ0 U) = f U * E.ψ0 U ^ 2
    ring
  have hvec : ((centeredMark S E f hf : physSubspace S) : Lp ℝ 2 μ) =
      obsToL2 S (mulObs S f E.ψ0 - c • E.ψ0) := by
    change sliceMulOpL2 S f (obsToL2 S E.ψ0) -
        ⟪psi0Phys S E, sliceMulPhysOp S f hf (psi0Phys S E)⟫ • obsToL2 S E.ψ0 = _
    rw [hvc_inner, sliceMulOpL2_obsToL2]
    apply Lp.ext
    filter_upwards [obsToL2_coeFn_ae S (mulObs S f E.ψ0 - c • E.ψ0),
      obsToL2_coeFn_ae S (mulObs S f E.ψ0), obsToL2_coeFn_ae S E.ψ0,
      Lp.coeFn_sub (obsToL2 S (mulObs S f E.ψ0)) (c • obsToL2 S E.ψ0),
      Lp.coeFn_smul c (obsToL2 S E.ψ0)] with U h1 h2 h3 h4 h5
    rw [h1, h4, Pi.sub_apply, h2, h5, Pi.smul_apply, h3]
    rfl
  have hnorm_sq : ‖centeredMark S E f hf‖ ^ 2 = ∫ U, (f U - c) ^ 2 * E.ψ0 U ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, Submodule.coe_inner, hvec, obsToL2_inner, l2Inner]
    refine integral_congr_ae (.of_forall fun U => ?_)
    change (f U * E.ψ0 U - c * E.ψ0 U) * (f U * E.ψ0 U - c * E.ψ0 U) =
      (f U - c) ^ 2 * E.ψ0 U ^ 2
    ring
  have hfm : Measurable (fun U => f U) := f.measurable'
  rw [hnorm_sq, variance_eq_integral hfm.aemeasurable]
  let gObs := subConstSqObs f c
  have hg := integral_groundStateMeasure E gObs
  have hg_lhs : ∫ U, gObs U ∂(groundStateMeasure E) =
      ∫ U, (f U - c) ^ 2 ∂(groundStateMeasure E) := rfl
  have hg_rhs : ∫ U, E.ψ0 U ^ 2 * gObs U ∂μ = ∫ U, (f U - c) ^ 2 * E.ψ0 U ^ 2 ∂μ := by
    refine integral_congr_ae (.of_forall fun U => ?_)
    change E.ψ0 U ^ 2 * (f U - c) ^ 2 = (f U - c) ^ 2 * E.ψ0 U ^ 2
    ring
  rw [← hg_rhs, ← hg, hg_lhs]

/-- Elementary variance-minimizer inequality: for any probability measure `ν`, any bounded
measurable `h : Ω → ℝ`, and any real constant `a : ℝ`,
  `variance h ν ≤ ∫ x, (h x - a) ^ 2 ∂ν`. -/
private theorem variance_le_integral_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {h : Ω → ℝ} (hh_m : Measurable h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) (a : ℝ) :
    variance h ν ≤ ∫ x, (h x - a) ^ 2 ∂ν := by
  set m := ∫ x, h x ∂ν
  have hh_int : Integrable h ν :=
    Integrable.of_bound hh_m.aestronglyMeasurable B
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)
  have hsq_int : Integrable (fun x => (h x - m) ^ 2) ν := by
    refine Integrable.of_bound ((hh_m.sub_const m).pow_const 2).aestronglyMeasurable
      ((B + |m|) ^ 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (hB x) le_rfl)) 2
  have hcross_int : Integrable (fun x => 2 * (m - a) * (h x - m)) ν :=
    (hh_int.sub (integrable_const m)).const_mul (2 * (m - a))
  have hcross_zero : ∫ x, 2 * (m - a) * (h x - m) ∂ν = 0 := by
    rw [integral_const_mul, integral_sub hh_int (integrable_const m),
      integral_const, probReal_univ, one_smul]
    dsimp [m]; ring
  have h1 : ∫ x, (h x - a) ^ 2 ∂ν =
      ∫ x, (((h x - m) ^ 2 + 2 * (m - a) * (h x - m)) + (m - a) ^ 2) ∂ν :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  have h2 : ∫ x, (((h x - m) ^ 2 + 2 * (m - a) * (h x - m)) + (m - a) ^ 2) ∂ν =
      (∫ x, ((h x - m) ^ 2 + 2 * (m - a) * (h x - m)) ∂ν) + ∫ _x, (m - a) ^ 2 ∂ν :=
    integral_add (hsq_int.add hcross_int) (integrable_const ((m - a) ^ 2))
  have h3 : ∫ x, ((h x - m) ^ 2 + 2 * (m - a) * (h x - m)) ∂ν =
      (∫ x, (h x - m) ^ 2 ∂ν) + ∫ x, 2 * (m - a) * (h x - m) ∂ν :=
    integral_add hsq_int hcross_int
  have h4 : ∫ _x, (m - a) ^ 2 ∂ν = (m - a) ^ 2 := by
    rw [integral_const, probReal_univ, one_smul]
  rw [variance_eq_integral hh_m.aemeasurable, h1, h2, h3, h4, hcross_zero]
  dsimp [m]
  nlinarith [sq_nonneg ((∫ x, h x ∂ν) - a)]

/-- **Law of Total Variance lower bound (pointwise conditional variance floor):**
for any `2 ≤ L`, any `β : ℝ`, any `E : PrincipalEigenpair (spatialTorus3D L) β`, any edge `e`,
and any bounded measurable spatial observable `f`, if every single-link conditional variance
under `singleLinkCondLaw β e` is at least `c`, then the global stationary variance
`variance f (groundStateMeasure E)` is also at least `c`. -/
theorem groundState_variance_ge_of_singleLink_variance_floor
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (e : (spatialTorus3D L).Edge)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    {c : ℝ}
    (hfloor : ∀ p : ThreeSliceConfig (spatialTorus3D L),
      c ≤ variance (fun g : SU2Mat => f (updateEdge p.1.2 e g))
            (singleLinkCondLaw β e p.1.1 p.2 p.1.2)) :
    c ≤ variance (fun U => f U) (groundStateMeasure E) := by
  set a := ∫ U, f U ∂(groundStateMeasure E)
  have hfm : Measurable (fun U => f U) := f.measurable'
  rw [variance_eq_integral hfm.aemeasurable]
  let sqObs := subConstSqObs f a
  have hY0 : ∫ U, (f U - a) ^ 2 ∂(groundStateMeasure E) =
      ∫ p, (f p.1.2 - a) ^ 2 ∂(threeSliceLaw E) :=
    (integral_threeSliceLaw_Y0 E sqObs).symm
  rw [hY0]
  let H : ThreeSliceConfig (spatialTorus3D L) → ℝ := fun p => (f p.1.2 - a) ^ 2
  have hH_m : Measurable H :=
    ((f.measurable'.comp (measurable_snd.comp measurable_fst)).sub_const a).pow_const 2
  obtain ⟨Bf, hBf⟩ := f.bounded'
  have hH_int : Integrable H (threeSliceLaw E) := by
    refine Integrable.of_bound hH_m.aestronglyMeasurable ((Bf + |a|) ^ 2)
      (Eventually.of_forall fun p => ?_)
    dsimp only [H]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (hBf p.1.2) le_rfl)) 2
  change c ≤ ∫ p, H p ∂(threeSliceLaw E)
  rw [threeSliceLaw_singleLink_disintegration hL E e hH_m hH_int]
  have hupd_meas : ∀ U : SpatialConfig (spatialTorus3D L),
      Measurable (fun g : SU2Mat => f (updateEdge U e g)) := by
    intro U
    refine f.measurable'.comp (measurable_pi_lambda _ fun e' => ?_)
    by_cases he' : e' = e
    · subst he'
      simp only [updateEdge, Function.update_self]
      exact measurable_id
    · simp [updateEdge, Function.update_of_ne he']
  -- Pointwise lower bound on the inner conditional integral
  have hinner : ∀ p : ThreeSliceConfig (spatialTorus3D L),
      c ≤ ∫ g : SU2Mat, H ((p.1.1, updateEdge p.1.2 e g), p.2)
            ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2) := by
    intro p
    have hvar_le : variance (fun g : SU2Mat => f (updateEdge p.1.2 e g))
          (singleLinkCondLaw β e p.1.1 p.2 p.1.2) ≤
        ∫ g : SU2Mat, (f (updateEdge p.1.2 e g) - a) ^ 2
          ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2) :=
      variance_le_integral_sub_sq (singleLinkCondLaw β e p.1.1 p.2 p.1.2)
        (hupd_meas p.1.2) (fun g => hBf (updateEdge p.1.2 e g)) a
    exact (hfloor p).trans hvar_le
  -- Outer integrand is integrable via conditional expectation identification + boundedness
  have houter_int : Integrable (fun p : ThreeSliceConfig (spatialTorus3D L) =>
      ∫ g : SU2Mat, H ((p.1.1, updateEdge p.1.2 e g), p.2)
        ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2)) (threeSliceLaw E) := by
    refine Integrable.of_bound
      (by
        have hdis := SU2ThreeSlicePinnedDisintegration.condExp_threeSliceLaw_eq_pinned_ae
          (spatialTorus3D L) β {e} E hH_m hH_int
        have hpt : (fun p : ThreeSliceConfig (spatialTorus3D L) =>
            ∫ g : SU2Mat, H ((p.1.1, updateEdge p.1.2 e g), p.2)
              ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2)) =
            fun p => ∫ q, H q ∂(SU2ThreeSlicePinnedDisintegration.pinnedThreeSliceMeasure
              (spatialTorus3D L) β {e}
              (SU2ThreeSlicePinnedDisintegration.sliceExtProj (spatialTorus3D L) {e} p)) := by
          funext p
          exact (integral_pinnedThreeSliceMeasure_singleton_eq hL β e p hH_m).symm
        rw [hpt]
        exact (integrable_condExp (μ := threeSliceLaw E) (f := H)
          (m := SU2ThreeSlicePinnedDisintegration.sliceExtSigma (spatialTorus3D L) {e})).aestronglyMeasurable.congr hdis)
      ((Bf + |a|) ^ 2)
      (Eventually.of_forall fun p => by
        have hnn : 0 ≤ ∫ g : SU2Mat, H ((p.1.1, updateEdge p.1.2 e g), p.2)
            ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2) :=
          integral_nonneg fun g => sq_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        calc ∫ g : SU2Mat, H ((p.1.1, updateEdge p.1.2 e g), p.2)
              ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2)
            ≤ ∫ _g : SU2Mat, ((Bf + |a|) ^ 2)
              ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2) := by
              refine integral_mono ?_ (integrable_const _) fun g => ?_
              · refine Integrable.of_bound
                  (((hupd_meas p.1.2).sub_const a).pow_const 2).aestronglyMeasurable
                  ((Bf + |a|) ^ 2) (Eventually.of_forall fun g' => ?_)
                dsimp only [H]
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  ((abs_sub _ _).trans (add_le_add (hBf _) le_rfl)) 2
              · change (f (updateEdge p.1.2 e g) - a) ^ 2 ≤ (Bf + |a|) ^ 2
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  ((abs_sub _ _).trans (add_le_add (hBf _) le_rfl)) 2
          _ = (Bf + |a|) ^ 2 := by rw [integral_const, probReal_univ, one_smul])
  calc c = ∫ _p, c ∂(threeSliceLaw E) := by rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ p, (∫ g : SU2Mat, H ((p.1.1, updateEdge p.1.2 e g), p.2)
          ∂(singleLinkCondLaw β e p.1.1 p.2 p.1.2)) ∂(threeSliceLaw E) :=
        integral_mono (integrable_const c) houter_int hinner

/-! ## 2. Unconditional volume-uniform plaquette variance floor -/

/-- On `spatialTorus3D L` with `2 ≤ L`, the other three edges `p1 p, p2 p, p3 p` of any
spatial plaquette `p` are distinct from its first edge `p0 p`. -/
private theorem spatialTorus3D_plaq_p0_ne_others {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (p : (spatialTorus3D L).Plaq) :
    (spatialTorus3D L).p1 p ≠ (spatialTorus3D L).p0 p ∧
    (spatialTorus3D L).p2 p ≠ (spatialTorus3D L).p0 p ∧
    (spatialTorus3D L).p3 p ≠ (spatialTorus3D L).p0 p := by
  rcases p with ⟨⟨x1, x2, x3⟩, d⟩
  fin_cases d <;> simp [spatialTorus3D] <;> omega

/-- **Unconditional volume-uniform plaquette variance floor (ground-state measure form):**
for EVERY `2 ≤ L`, EVERY `0 ≤ β`, EVERY `α : ℝ`, EVERY `E : PrincipalEigenpair (spatialTorus3D L) β`,
and EVERY spatial plaquette `p : (spatialTorus3D L).Plaq`:
  `projectedPivotRadius β ^ 2 / 2 ≤ variance (smearedSpatialPlaquetteObs (spatialTorus3D L) α 0 p) (groundStateMeasure E)`. -/
theorem plaquette_variance_ge_uniform {L : ℕ} [NeZero L] (hL : 2 ≤ L) {β α : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (p : (spatialTorus3D L).Plaq) :
    projectedPivotRadius β ^ 2 / 2 ≤
      variance (fun U => smearedSpatialPlaquetteObs (spatialTorus3D L) α 0 p U)
        (groundStateMeasure E) := by
  let S := spatialTorus3D L
  let e := S.p0 p
  obtain ⟨h1, h2, h3⟩ := spatialTorus3D_plaq_p0_ne_others hL p
  refine groundState_variance_ge_of_singleLink_variance_floor hL E e
    (smearedSpatialPlaquetteObs S α 0 p) fun q => ?_
  let U := q.1.2
  let W : SU2Mat := U (S.p1 p) * (U (S.p2 p))⁻¹ * (U (S.p3 p))⁻¹
  have hfun : (fun g : SU2Mat => smearedSpatialPlaquetteObs S α 0 p (updateEdge U e g)) =
      fun g : SU2Mat => halfReTr (g * W) := by
    funext g
    change halfReTr (plaqHolonomy S (updateEdge U e g) p) = halfReTr (g * W)
    have he0 : S.p0 p = e := rfl
    have h1' : S.p1 p ≠ e := h1
    have h2' : S.p2 p ≠ e := h2
    have h3' : S.p3 p ≠ e := h3
    simp only [plaqHolonomy, he0, updateEdge, Function.update_self,
      Function.update_of_ne h1', Function.update_of_ne h2', Function.update_of_ne h3', W, mul_assoc]
  rw [hfun]
  exact singleLinkCondLaw_halfReTr_variance_ge hβ e q.1.1 q.2 q.1.2 W

/-- **Unconditional volume-uniform variance floor on `‖smearedSinglePlaqVec ...‖²` (`corr 0`):**
for EVERY `2 ≤ L`, EVERY `0 ≤ β`, EVERY `α : ℝ`, EVERY `E : PrincipalEigenpair (spatialTorus3D L) β`,
and EVERY spatial plaquette `p : (spatialTorus3D L).Plaq`:
  `projectedPivotRadius β ^ 2 / 2 ≤ ‖smearedSinglePlaqVec (spatialTorus3D L) E α 0 p‖ ^ 2`. -/
theorem smearedSinglePlaqVec_bare_norm_sq_ge_uniform {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {β α : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (p : (spatialTorus3D L).Plaq) :
    projectedPivotRadius β ^ 2 / 2 ≤
      ‖smearedSinglePlaqVec (spatialTorus3D L) E α 0 p‖ ^ 2 := by
  unfold smearedSinglePlaqVec
  rw [centeredMark_norm_sq_eq_groundState_variance]
  exact plaquette_variance_ge_uniform hL hβ E p

/-- Explicit closed-form `Θ(1 / (1 + 6 β)²)` version of the volume-uniform variance floor:
  `(32 * projectedStapleConstant ^ 2 * (1 + 6 * β) ^ 2)⁻¹ ≤ ‖smearedSinglePlaqVec ...‖²`. -/
theorem smearedSinglePlaqVec_bare_norm_sq_ge_explicit {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {β α : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (p : (spatialTorus3D L).Plaq) :
    (32 * projectedStapleConstant ^ 2 * (1 + 6 * β) ^ 2)⁻¹ ≤
      ‖smearedSinglePlaqVec (spatialTorus3D L) E α 0 p‖ ^ 2 := by
  refine le_trans ?_ (smearedSinglePlaqVec_bare_norm_sq_ge_uniform hL hβ E p)
  have hK : 0 < projectedStapleConstant := by unfold projectedStapleConstant; positivity
  have hb : 0 < 1 + 6 * β := by positivity
  unfold projectedPivotRadius
  rw [inv_pow, div_eq_mul_inv]
  field_simp [hK.ne', hb.ne']
  ring_nf
  exact le_rfl

/-- Strict volume-uniform non-degeneracy (`0 < Var(P_p)`) for all `2 ≤ L, 0 ≤ β` and every `p`. -/
theorem smearedSinglePlaqVec_bare_norm_sq_pos {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {β α : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (p : (spatialTorus3D L).Plaq) :
    0 < ‖smearedSinglePlaqVec (spatialTorus3D L) E α 0 p‖ ^ 2 :=
  lt_of_lt_of_le (div_pos (pow_pos (projectedPivotRadius_pos hβ) 2) (by norm_num))
    (smearedSinglePlaqVec_bare_norm_sq_ge_uniform hL hβ E p)

/-! ## 3. Unconditional volume-uniform Dirichlet Rayleigh quotient `E_dir(P_p) / Var(P_p)` -/

/-- Volume-uniform upper bound on the bare single-plaquette Dirichlet Rayleigh quotient
`oneStepDirichletEnergy / Var(P_p)` for `1 ≤ β`. Scales as `O(β)` as `β → ∞`. -/
def barePlaqRayleighBound (β : ℝ) : ℝ :=
  (64 * stationaryDefectEntropyBudget) / (3 * β * projectedPivotRadius β ^ 2)

private theorem stationaryDefectEntropyBudget_pos' : 0 < stationaryDefectEntropyBudget := by
  unfold stationaryDefectEntropyBudget
  have h2 : (1 : ℝ) < 4 := by norm_num
  have hlog : 0 < Real.log 4 := Real.log_pos h2
  positivity

theorem barePlaqRayleighBound_pos {β : ℝ} (hβ : 0 < β) :
    0 < barePlaqRayleighBound β := by
  unfold barePlaqRayleighBound
  exact div_pos (mul_pos (by norm_num) stationaryDefectEntropyBudget_pos')
    (mul_pos (mul_pos (by norm_num) hβ) (pow_pos (projectedPivotRadius_pos hβ.le) 2))

theorem barePlaqRayleighBound_eq_explicit {β : ℝ} (hβ : 0 < β) :
    barePlaqRayleighBound β =
      (1024 * stationaryDefectEntropyBudget * projectedStapleConstant ^ 2 * (1 + 6 * β) ^ 2) /
        (3 * β) := by
  have hK : 0 < projectedStapleConstant := by unfold projectedStapleConstant; positivity
  have hb : 0 < 1 + 6 * β := by positivity
  unfold barePlaqRayleighBound projectedPivotRadius
  field_simp [hβ.ne', hK.ne', hb.ne']
  ring

/-- Explicit linear-in-`β` envelope for `1 ≤ β`:
`barePlaqRayleighBound β ≤ (50176 * stationaryDefectEntropyBudget * projectedStapleConstant ^ 2 / 3) * β`
(completely independent of the lattice volume `L`). -/
theorem barePlaqRayleighBound_le_linear {β : ℝ} (hβ : 1 ≤ β) :
    barePlaqRayleighBound β ≤
      (50176 * stationaryDefectEntropyBudget * projectedStapleConstant ^ 2 / 3) * β := by
  have hβpos : 0 < β := zero_lt_one.trans_le hβ
  rw [barePlaqRayleighBound_eq_explicit hβpos]
  have h16 : (1 + 6 * β) ^ 2 ≤ (7 * β) ^ 2 := by
    nlinarith
  have hK : 0 ≤ projectedStapleConstant ^ 2 := sq_nonneg _
  have hB : 0 ≤ stationaryDefectEntropyBudget := stationaryDefectEntropyBudget_pos'.le
  rw [div_le_iff₀ (by positivity)]
  calc 1024 * stationaryDefectEntropyBudget * projectedStapleConstant ^ 2 * (1 + 6 * β) ^ 2
      ≤ 1024 * stationaryDefectEntropyBudget * projectedStapleConstant ^ 2 * (7 * β) ^ 2 :=
        mul_le_mul_of_nonneg_left h16 (by positivity)
    _ = 50176 * stationaryDefectEntropyBudget * projectedStapleConstant ^ 2 / 3 * β * (3 * β) := by
        ring

/-- **Unconditional, volume-uniform Dirichlet Rayleigh quotient for a single bare plaquette:**
for EVERY `2 ≤ L`, EVERY `1 ≤ β`, and EVERY `E : PrincipalEigenpair (spatialTorus3D L) β`,
there exists a spatial plaquette `p : (spatialTorus3D L).Plaq` such that (with
`v := smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p`):
1. `0 < ‖v‖ ^ 2` and `projectedPivotRadius β ^ 2 / 2 ≤ ‖v‖ ^ 2` (volume-uniform `Θ(1/β²)` variance floor),
2. `oneStepDirichletEnergy (spatialTorus3D L) E v ≤ (32 * stationaryDefectEntropyBudget) / (3 * β)`
   (volume-uniform `O(1/β)` Dirichlet energy upper bound),
3. `oneStepDirichletEnergy (spatialTorus3D L) E v / ‖v‖ ^ 2 ≤ barePlaqRayleighBound β`
   (volume-uniform `O(β)` Rayleigh quotient bound — ZERO `L³` factor, ZERO unpaid hypotheses!). -/
theorem exists_singleBarePlaq_dirichletRayleigh_le_uniform
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 1 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    ∃ p : (spatialTorus3D L).Plaq,
      0 < ‖smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p‖ ^ 2 ∧
      projectedPivotRadius β ^ 2 / 2 ≤ ‖smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p‖ ^ 2 ∧
      oneStepDirichletEnergy (spatialTorus3D L) E (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p) ≤
        (32 * stationaryDefectEntropyBudget) / (3 * β) ∧
      oneStepDirichletEnergy (spatialTorus3D L) E (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p) /
        ‖smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p‖ ^ 2 ≤ barePlaqRayleighBound β := by
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  have hβpos : 0 < β := zero_lt_one.trans_le hβ
  obtain ⟨p, _hne, hdir⟩ := exists_singleBarePlaq_oneStepDirichletEnergy_le_uniform hL hβ E
  have hvar := smearedSinglePlaqVec_bare_norm_sq_ge_uniform hL hβ0 (α := 0) E p
  have hr_pos : 0 < projectedPivotRadius β ^ 2 / 2 :=
    div_pos (pow_pos (projectedPivotRadius_pos hβ0) 2) (by norm_num)
  have hvar_pos : 0 < ‖smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p‖ ^ 2 :=
    lt_of_lt_of_le hr_pos hvar
  refine ⟨p, hvar_pos, hvar, hdir, ?_⟩
  have hnum_nn : 0 ≤ (32 * stationaryDefectEntropyBudget) / (3 * β) :=
    div_nonneg (mul_nonneg (by norm_num) stationaryDefectEntropyBudget_pos'.le) (by positivity)
  calc oneStepDirichletEnergy (spatialTorus3D L) E (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p) /
        ‖smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p‖ ^ 2
      ≤ ((32 * stationaryDefectEntropyBudget) / (3 * β)) /
          ‖smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p‖ ^ 2 :=
        div_le_div_of_nonneg_right hdir hvar_pos.le
    _ ≤ ((32 * stationaryDefectEntropyBudget) / (3 * β)) /
          (projectedPivotRadius β ^ 2 / 2) :=
        div_le_div_of_nonneg_left hnum_nn hr_pos hvar
    _ = barePlaqRayleighBound β := by
        unfold barePlaqRayleighBound
        have hr2 : projectedPivotRadius β ^ 2 ≠ 0 := (pow_pos (projectedPivotRadius_pos hβ0) 2).ne'
        field_simp [hβpos.ne', hr2]
        ring

/-- Same result expressed directly in terms of `corr (spatialTorus3D L) E v 0`. -/
theorem exists_singleBarePlaq_dirichlet_div_corr0_le_uniform
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 1 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    ∃ p : (spatialTorus3D L).Plaq,
      let v := smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p
      0 < corr (spatialTorus3D L) E v 0 ∧
      oneStepDirichletEnergy (spatialTorus3D L) E v / corr (spatialTorus3D L) E v 0 ≤
        barePlaqRayleighBound β := by
  obtain ⟨p, hpos, _, _, hray⟩ := exists_singleBarePlaq_dirichletRayleigh_le_uniform hL hβ E
  refine ⟨p, ?_⟩
  dsimp only
  rw [corr_zero]
  exact ⟨hpos, hray⟩

#print axioms centeredMark_norm_sq_eq_groundState_variance
#print axioms groundState_variance_ge_of_singleLink_variance_floor
#print axioms plaquette_variance_ge_uniform
#print axioms smearedSinglePlaqVec_bare_norm_sq_ge_uniform
#print axioms smearedSinglePlaqVec_bare_norm_sq_ge_explicit
#print axioms exists_singleBarePlaq_dirichletRayleigh_le_uniform
#print axioms exists_singleBarePlaq_dirichlet_div_corr0_le_uniform

end MathIR.YM.SU2WilsonPlaquetteVarianceFloor
