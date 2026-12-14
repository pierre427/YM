/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Regular Conditional Disintegration of `threeSliceLaw E` onto the Normalized Pinned Central-Slice Law

Lean 4.32.0 / MathIR (`scope: exploratory_research`).

## What This Module Establishes

Identifies the normalized pinned central-slice `SU(2)` Wilson probability measure from
`MathIR.YM.SU2PinnedSliceHGRRelay` as the exact regular conditional law of the actual stationary
three-slice vacuum law `threeSliceLaw E` given both complete neighboring time slices `(U_prev, U_next)`
and the spatial exterior `U₀|_{Aᶜ}`, and instantiates this disintegration for the literal RS-2
exterior σ-field `exteriorSigma L B m s`:

1. **Exact `threeSliceLaw E` Haar density & `r₀⁻²` / `ψ₀` accounting:**
   - `threeSliceHaar S := ((sliceHaar S).prod (sliceHaar S)).prod (sliceHaar S)`.
   - `threeSliceOuterFactor E U_prev U_next := (E.r0 ^ 2)⁻¹ * E.ψ0 U_prev * E.ψ0 U_next * exp((β/2)(S_spatial(U_prev) + S_spatial(U_next)))`.
   - `threeSliceDensity E p := threeSliceOuterFactor E (Ym p) (Y1 p) * pinnedCentralSliceWeight S β (Ym p) (Y1 p) (Y0 p)`.
   - `threeSliceDensity_eq_doob_product`: exact algebraic cancellation of `(E.ψ0 U₀)²` in the
     stationary Doob density product `(E.ψ0 U₋)² · (doobKernel E U₋ U₀ · (E.ψ0 U₀)²) · (doobKernel E U₀ U₊ · (E.ψ0 U₊)²)`.
   - `threeSliceLaw_eq_withDensity_haar`: proves `threeSliceLaw E = (threeSliceHaar S).withDensity (ENNReal.ofReal ∘ threeSliceDensity E)`.

2. **Exact active/exterior Haar coordinate split:**
   - `activeExtEquiv S A : SpatialConfig S ≃ᵐ (A → SU2Mat) × ({e // e ∉ A} → SU2Mat)` and
     `threeSliceSplitEquiv S A : ThreeSliceConfig S ≃ᵐ (A → SU2Mat) × ThreeSliceExtParam S A`,
     proved measure-preserving from `sliceHaar S` / `threeSliceHaar S` via
     `measurePreserving_piEquivPiSubtypeProd`.

3. **Parameter measurability, exact disintegration testing identity, and `exteriorSigma L B m s`:**
   - `activeSliceMeasure S β A θ` and its lifted measure `pinnedThreeSliceMeasure S β A θ` on
     `ThreeSliceConfig S` (`IsProbabilityMeasure`).
   - `measurable_integral_pinnedThreeSliceMeasure`: exact parameter measurability of
     `θ ↦ ∫ q, f q ∂(pinnedThreeSliceMeasure S β A θ)`.
   - `threeSliceLaw_disintegration_testing`: for every `sliceExtSigma S A`-measurable set `s` and
     every `f ∈ L¹(threeSliceLaw E)`,
     `∫ p in s, (∫ q, f q ∂(pinnedThreeSliceMeasure S β A (sliceExtProj S A p))) ∂(threeSliceLaw E) = ∫ p in s, f p ∂(threeSliceLaw E)`.
   - `condExp_threeSliceLaw_eq_pinned_ae`: proves
     `(threeSliceLaw E)[f | sliceExtSigma S A] =ᵐ[threeSliceLaw E] fun p => ∫ q, f q ∂(pinnedThreeSliceMeasure S β A (sliceExtProj S A p))`.
   - Literal instantiation for `exteriorSigma L B m s`:
     `threeSliceLaw_exteriorSigma_disintegration_testing` and
     `condExp_threeSliceLaw_exteriorSigma_eq_pinned_ae`.

4. **Exact identification with `pinnedCentralSliceMeasure` & transfer of separator / HGR relay:**
   - For disjoint `P, Q, R : Finset S.Edge` with `A = P ∪ (Q ∪ R)`, proves via
     `measurePreserving_piFinsetUnion` that pushing `activeSliceMeasure S β A θ` forward along
     `splitPQR` equals `pinnedCentralSliceMeasure S β P Q R θ.1 θ.2.1 (extendExt S A θ.2.2)`
     identically (`activeSliceMeasure_map_splitPQR_eq_pinnedCentralSliceMeasure`).
   - Transfers `pinnedCentralSlice_condIndepL2` and `pinnedCentralSlice_hgrLe_relay` across that
     exact regular-conditional-law equality (`threeSlice_regularCondLaw_condIndepL2`,
     `threeSlice_regularCondLaw_hgrLe_relay`, and the literal `exteriorSigma L B m s` form
     `exteriorSigma_regularCondLaw_hgrLe_relay`).

## What This Module Does NOT Establish

- It does **NOT** prove a cutoff-uniform (`L → ∞, β → ∞`) quantitative HGR contraction bound
  `ρ₀ < 1` on `SU(2)` Wilson collars (explicitly left **OPEN**).
- It does **NOT** assert factorization or HGR bounds on the unpinned vacuum law
  `groundStateMeasure E` (where `ψ₀(U₀)²` is nonlocal).
- It does **NOT** duplicate the temporal-loss comparator (`c_time`), Wave 7 escape, canonical-chain
  IMS cutoff, or Stage 16 coarse-law geometry.
- It does **NOT** verify any `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PinnedSliceHGRRelayBridge
import MathIR.YM.SU2ThreeSliceBadExteriorVarianceBridge

set_option maxHeartbeats 1200000
set_option autoImplicit false

namespace MathIR.YM.SU2ThreeSlicePinnedDisintegration

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2PinnedSliceHGRRelay
open MathIR.YM.SU2ThreeSliceBadExteriorVariance

noncomputable section

-- ============================================================================
-- Section 1: Exact `threeSliceLaw E` Haar Density & `r₀⁻²` / `ψ₀` Accounting
-- ============================================================================

section ThreeSliceHaarDensity

variable {S : SpatialSlice} {β : ℝ}

/-- Triple product Haar probability measure on `ThreeSliceConfig S = (Σ × Σ) × Σ`. -/
def threeSliceHaar (S : SpatialSlice) : Measure (ThreeSliceConfig S) :=
  ((sliceHaar S).prod (sliceHaar S)).prod (sliceHaar S)

instance isProbabilityMeasure_threeSliceHaar (S : SpatialSlice) :
    IsProbabilityMeasure (threeSliceHaar S) := by
  unfold threeSliceHaar; infer_instance

/-- The `(U_prev, U_next)`-only prefactor of the stationary three-slice Haar density,
    carrying `r₀⁻²`, both endpoint eigenfunctions `ψ₀(U_prev) · ψ₀(U_next)`, and the
    neighboring-slice spatial actions `exp((β/2)(S_spatial(U_prev) + S_spatial(U_next)))`. -/
def threeSliceOuterFactor (E : PrincipalEigenpair S β)
    (U_prev U_next : SpatialConfig S) : ℝ :=
  (E.r0 ^ 2)⁻¹ * E.ψ0 U_prev * E.ψ0 U_next *
    Real.exp ((β / 2) * spatialWilsonAction S U_prev +
      (β / 2) * spatialWilsonAction S U_next)

lemma threeSliceOuterFactor_pos (E : PrincipalEigenpair S β)
    (U_prev U_next : SpatialConfig S) :
    0 < threeSliceOuterFactor E U_prev U_next := by
  unfold threeSliceOuterFactor
  have hr : 0 < (E.r0 ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos E.r0_pos)
  have h1 : 0 < E.ψ0 U_prev := E.ψ0_pos U_prev
  have h2 : 0 < E.ψ0 U_next := E.ψ0_pos U_next
  have hexp : 0 < Real.exp ((β / 2) * spatialWilsonAction S U_prev +
      (β / 2) * spatialWilsonAction S U_next) := Real.exp_pos _
  positivity

/-- Full stationary three-slice density relative to `threeSliceHaar S`:
    factors cleanly as `threeSliceOuterFactor E (Ym p) (Y1 p) * pinnedCentralSliceWeight S β (Ym p) (Y1 p) (Y0 p)`. -/
def threeSliceDensity (E : PrincipalEigenpair S β) (p : ThreeSliceConfig S) : ℝ :=
  threeSliceOuterFactor E (Ym p) (Y1 p) *
    pinnedCentralSliceWeight S β (Ym p) (Y1 p) (Y0 p)

lemma threeSliceDensity_pos (E : PrincipalEigenpair S β) (p : ThreeSliceConfig S) :
    0 < threeSliceDensity E p :=
  mul_pos (threeSliceOuterFactor_pos E (Ym p) (Y1 p))
    (pinnedCentralSliceWeight_pos S β (Ym p) (Y1 p) (Y0 p))

/-- **Exact algebraic cancellation of `ψ₀(U₀)²` in the three-slice Doob density product:**
    `ψ₀(U₋)² · (doobKernel E U₋ U₀ · ψ₀(U₀)²) · (doobKernel E U₀ U₊ · ψ₀(U₊)²)`
    equals `threeSliceOuterFactor E U₋ U₊ * pinnedCentralSliceWeight S β U₋ U₊ U₀`. -/
theorem threeSliceDensity_eq_doob_product (E : PrincipalEigenpair S β)
    (U_prev U0 U_next : SpatialConfig S) :
    (E.ψ0 U_prev) ^ 2 *
        (doobKernel E U_prev U0 * (E.ψ0 U0) ^ 2) *
        (doobKernel E U0 U_next * (E.ψ0 U_next) ^ 2) =
      threeSliceDensity E ((U_prev, U0), U_next) := by
  unfold threeSliceDensity threeSliceOuterFactor doobKernel Ym Y0 Y1
  have hr : E.r0 ≠ 0 := E.r0_pos.ne'
  have h1 : E.ψ0 U_prev ≠ 0 := (E.ψ0_pos U_prev).ne'
  have h0 : E.ψ0 U0 ≠ 0 := (E.ψ0_pos U0).ne'
  have h2 : E.ψ0 U_next ≠ 0 := (E.ψ0_pos U_next).ne'
  have hK := wilsonTransferKernel_mul_wilsonTransferKernel S β U_prev U0 U_next
  calc
    (E.ψ0 U_prev) ^ 2 *
        (wilsonTransferKernel S β U_prev U0 / (E.r0 * E.ψ0 U_prev * E.ψ0 U0) * (E.ψ0 U0) ^ 2) *
        (wilsonTransferKernel S β U0 U_next / (E.r0 * E.ψ0 U0 * E.ψ0 U_next) * (E.ψ0 U_next) ^ 2)
      = (E.r0 ^ 2)⁻¹ * E.ψ0 U_prev * E.ψ0 U_next *
          (wilsonTransferKernel S β U_prev U0 * wilsonTransferKernel S β U0 U_next) := by
        field_simp [hr, h1, h0, h2]
    _ = (E.r0 ^ 2)⁻¹ * E.ψ0 U_prev * E.ψ0 U_next *
          (Real.exp ((β / 2) * spatialWilsonAction S U_prev +
            (β / 2) * spatialWilsonAction S U_next) *
            pinnedCentralSliceWeight S β U_prev U_next U0) := by
        rw [hK]
    _ = (E.r0 ^ 2)⁻¹ * E.ψ0 U_prev * E.ψ0 U_next *
          Real.exp ((β / 2) * spatialWilsonAction S U_prev +
            (β / 2) * spatialWilsonAction S U_next) *
          pinnedCentralSliceWeight S β U_prev U_next U0 := by
        ring

lemma continuous_spatialWilsonAction (S : SpatialSlice) :
    Continuous (spatialWilsonAction S) :=
  MathIR.YM.CanonicalTransferOperatorVacuum.continuous_spatialWilsonAction S

lemma continuous_interSliceKinetic (S : SpatialSlice) :
    Continuous (fun q : SpatialConfig S × SpatialConfig S => interSliceKinetic S q.1 q.2) := by
  unfold interSliceKinetic
  refine continuous_finsetSum _ fun e _ => ?_
  exact continuous_halfReTr.comp
    (((continuous_apply e).comp continuous_fst).mul (((continuous_apply e).comp continuous_snd).inv))

lemma continuous_pinnedCentralSliceWeight_comp {X : Type*} [TopologicalSpace X]
    (S : SpatialSlice) (β : ℝ)
    {f_prev f_next f0 : X → SpatialConfig S}
    (hprev : Continuous f_prev) (hnext : Continuous f_next) (h0 : Continuous f0) :
    Continuous (fun x => pinnedCentralSliceWeight S β (f_prev x) (f_next x) (f0 x)) := by
  unfold pinnedCentralSliceWeight
  refine Real.continuous_exp.comp ?_
  refine ((continuous_const.mul ?_).add (continuous_const.mul ?_)).add (continuous_const.mul ?_)
  · unfold spatialWilsonAction
    refine continuous_finsetSum _ fun p _ =>
      continuous_halfReTr.comp ((continuous_plaqHolonomy S p).comp h0)
  · unfold interSliceKinetic
    refine continuous_finsetSum _ fun e _ =>
      continuous_halfReTr.comp (((continuous_apply e).comp hprev).mul (((continuous_apply e).comp h0).inv))
  · unfold interSliceKinetic
    refine continuous_finsetSum _ fun e _ =>
      continuous_halfReTr.comp (((continuous_apply e).comp h0).mul (((continuous_apply e).comp hnext).inv))

lemma continuous_pinnedCentralSliceWeight (S : SpatialSlice) (β : ℝ) :
    Continuous (fun p : ThreeSliceConfig S =>
      pinnedCentralSliceWeight S β (Ym p) (Y1 p) (Y0 p)) :=
  continuous_pinnedCentralSliceWeight_comp S β
    (continuous_fst.comp continuous_fst) continuous_snd (continuous_snd.comp continuous_fst)

lemma measurable_threeSliceOuterFactor (E : PrincipalEigenpair S β) :
    Measurable (fun q : SpatialConfig S × SpatialConfig S => threeSliceOuterFactor E q.1 q.2) := by
  unfold threeSliceOuterFactor
  have hψ1 : Measurable (fun q : SpatialConfig S × SpatialConfig S => E.ψ0 q.1) :=
    E.ψ0.measurable'.comp measurable_fst
  have hψ2 : Measurable (fun q : SpatialConfig S × SpatialConfig S => E.ψ0 q.2) :=
    E.ψ0.measurable'.comp measurable_snd
  have hact1 : Measurable (fun q : SpatialConfig S × SpatialConfig S => spatialWilsonAction S q.1) :=
    (continuous_spatialWilsonAction S).measurable.comp measurable_fst
  have hact2 : Measurable (fun q : SpatialConfig S × SpatialConfig S => spatialWilsonAction S q.2) :=
    (continuous_spatialWilsonAction S).measurable.comp measurable_snd
  exact ((measurable_const.mul hψ1).mul hψ2).mul
    (Real.continuous_exp.measurable.comp ((measurable_const.mul hact1).add (measurable_const.mul hact2)))

lemma measurable_threeSliceDensity (E : PrincipalEigenpair S β) :
    Measurable (threeSliceDensity E) := by
  unfold threeSliceDensity
  have houter : Measurable (fun p : ThreeSliceConfig S => threeSliceOuterFactor E (Ym p) (Y1 p)) :=
    (measurable_threeSliceOuterFactor E).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact houter.mul (continuous_pinnedCentralSliceWeight S β).measurable

private lemma lintegral_doobKernelK_eq_haar (E : PrincipalEigenpair S β)
    (U : SpatialConfig S) {g : SpatialConfig S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ V, g V ∂(doobKernelK E U) =
      ∫⁻ V, ENNReal.ofReal (doobKernel E U V * (E.ψ0 V) ^ 2) * g V ∂(sliceHaar S) := by
  have hψ_m : Measurable (fun V : SpatialConfig S => ENNReal.ofReal ((E.ψ0 V) ^ 2)) :=
    ((E.ψ0.measurable').pow_const 2).ennreal_ofReal
  have hdoob_m : Measurable (fun V : SpatialConfig S => ((doobDensity E U V : ℝ≥0) : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (measurable_doobDensity E).of_uncurry_left
  rw [doobKernelK_apply, lintegral_withDensity_eq_lintegral_mul _ hdoob_m hg]
  unfold groundStateMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hψ_m (hdoob_m.mul hg)]
  refine lintegral_congr fun V => ?_
  change ENNReal.ofReal (E.ψ0 V ^ 2) * (↑(doobDensity E U V) * g V) = _
  have hd_eq : ((doobDensity E U V : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (doobKernel E U V) := rfl
  rw [hd_eq, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg (E.ψ0 V)), mul_comm ((E.ψ0 V) ^ 2)]

/-- **Exact Haar density representation of `threeSliceLaw E`:**
    `threeSliceLaw E = (threeSliceHaar S).withDensity (fun p => ENNReal.ofReal (threeSliceDensity E p))`. -/
theorem threeSliceLaw_eq_withDensity_haar (E : PrincipalEigenpair S β) :
    threeSliceLaw E =
      (threeSliceHaar S).withDensity (fun p => ENNReal.ofReal (threeSliceDensity E p)) := by
  have hψ_m : Measurable (fun U : SpatialConfig S => ENNReal.ofReal ((E.ψ0 U) ^ 2)) :=
    ((E.ψ0.measurable').pow_const 2).ennreal_ofReal
  refine Measure.ext fun s hs => ?_
  rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  have hLHS : threeSliceLaw E s =
      ∫⁻ q : SpatialConfig S × SpatialConfig S,
        doobKernelSnd E q (Prod.mk q ⁻¹' s) ∂((groundStateMeasure E) ⊗ₘ (doobKernelK E)) := by
    unfold threeSliceLaw
    exact Measure.compProd_apply hs
  rw [hLHS]
  let φ : SpatialConfig S × SpatialConfig S → ℝ≥0∞ := fun q =>
    ∫⁻ U_next, ENNReal.ofReal (doobKernel E q.2 U_next * (E.ψ0 U_next) ^ 2) *
      s.indicator 1 (q, U_next) ∂(sliceHaar S)
  have hinner : ∀ q : SpatialConfig S × SpatialConfig S,
      doobKernelSnd E q (Prod.mk q ⁻¹' s) = φ q := by
    intro q
    rw [doobKernelSnd_apply]
    have hpre : MeasurableSet (Prod.mk q ⁻¹' s) := hs.preimage (measurable_const.prodMk measurable_id)
    rw [← lintegral_indicator_one hpre]
    have h1 := lintegral_doobKernelK_eq_haar E q.2 (g := (Prod.mk q ⁻¹' s).indicator (1 : SpatialConfig S → ℝ≥0∞))
      (measurable_const.indicator hpre)
    rw [h1]
    refine lintegral_congr fun U_next => ?_
    by_cases h : (q, U_next) ∈ s <;> simp [h]
  simp_rw [hinner]
  have hφ_m : Measurable φ := by
    have h1 : Measurable (fun p : (SpatialConfig S × SpatialConfig S) × SpatialConfig S =>
        ENNReal.ofReal (doobKernel E p.1.2 p.2 * (E.ψ0 p.2) ^ 2) * s.indicator 1 p) := by
      have h0 : Continuous (fun p : ThreeSliceConfig S => p.1.2) := continuous_snd.comp continuous_fst
      have h2 : Continuous (fun p : ThreeSliceConfig S => p.2) := continuous_snd
      have hK_c : Continuous (fun p : ThreeSliceConfig S => wilsonTransferKernel S β p.1.2 p.2) := by
        unfold wilsonTransferKernel
        have ha : Continuous (fun p : ThreeSliceConfig S => Real.exp ((β / 2) * spatialWilsonAction S p.1.2)) :=
          Real.continuous_exp.comp (continuous_const.mul ((continuous_spatialWilsonAction S).comp h0))
        have hb : Continuous (fun p : ThreeSliceConfig S => Real.exp (β * interSliceKinetic S p.1.2 p.2)) := by
          refine Real.continuous_exp.comp (continuous_const.mul ?_)
          unfold interSliceKinetic
          exact continuous_finsetSum _ fun e _ =>
            continuous_halfReTr.comp (((continuous_apply e).comp h0).mul (((continuous_apply e).comp h2).inv))
        have hc : Continuous (fun p : ThreeSliceConfig S => Real.exp ((β / 2) * spatialWilsonAction S p.2)) :=
          Real.continuous_exp.comp (continuous_const.mul ((continuous_spatialWilsonAction S).comp h2))
        exact (ha.mul hb).mul hc
      have hd : Measurable (fun p : ThreeSliceConfig S => doobKernel E p.1.2 p.2) := by
        unfold doobKernel
        exact hK_c.measurable.div
          ((measurable_const.mul (E.ψ0.measurable'.comp (measurable_snd.comp measurable_fst))).mul
            (E.ψ0.measurable'.comp measurable_snd))
      have hψ : Measurable (fun p : ThreeSliceConfig S =>
          (E.ψ0 p.2) ^ 2) := (E.ψ0.measurable'.comp measurable_snd).pow_const 2
      exact (hd.mul hψ).ennreal_ofReal.mul (measurable_const.indicator hs)
    exact h1.lintegral_prod_right'
  rw [Measure.lintegral_compProd hφ_m]
  unfold groundStateMeasure
  have houter_m : Measurable (fun U_prev => ∫⁻ U0, φ (U_prev, U0) ∂(doobKernelK E U_prev)) :=
    hφ_m.lintegral_kernel_prod_right
  rw [lintegral_withDensity_eq_lintegral_mul _ hψ_m houter_m]
  have hstep2 : ∀ U_prev : SpatialConfig S,
      ENNReal.ofReal ((E.ψ0 U_prev) ^ 2) * ∫⁻ U0, φ (U_prev, U0) ∂(doobKernelK E U_prev) =
        ∫⁻ U0, ∫⁻ U_next,
          s.indicator (fun p => ENNReal.ofReal (threeSliceDensity E p)) ((U_prev, U0), U_next)
          ∂(sliceHaar S) ∂(sliceHaar S) := by
    intro U_prev
    have hφ_u : Measurable (fun U0 : SpatialConfig S => φ (U_prev, U0)) :=
      hφ_m.comp (measurable_const.prodMk measurable_id)
    have hd_u : Measurable (fun U0 : SpatialConfig S => doobKernel E U_prev U0) :=
      (doobKernelBM E).measurable'.of_uncurry_left
    have hmeas_u : Measurable (fun V : SpatialConfig S =>
        ENNReal.ofReal (doobKernel E U_prev V * (E.ψ0 V) ^ 2) * φ (U_prev, V)) :=
      ((hd_u.mul ((E.ψ0.measurable').pow_const 2)).ennreal_ofReal).mul hφ_u
    rw [lintegral_doobKernelK_eq_haar E U_prev hφ_u, ← lintegral_const_mul _ hmeas_u]
    refine lintegral_congr fun U0 => ?_
    dsimp only [φ]
    have hd0 : Measurable (fun U_next : SpatialConfig S => doobKernel E U0 U_next) :=
      (doobKernelBM E).measurable'.of_uncurry_left
    have hψ0 : Measurable (fun U_next : SpatialConfig S => (E.ψ0 U_next) ^ 2) :=
      (E.ψ0.measurable').pow_const 2
    have hind0 : Measurable (fun U_next : SpatialConfig S =>
        s.indicator (1 : ThreeSliceConfig S → ℝ≥0∞) ((U_prev, U0), U_next)) :=
      (measurable_const.indicator hs).comp (measurable_const.prodMk measurable_id)
    have hmeas_0 : Measurable (fun U_next : SpatialConfig S =>
        ENNReal.ofReal (doobKernel E U0 U_next * (E.ψ0 U_next) ^ 2) *
          s.indicator (1 : ThreeSliceConfig S → ℝ≥0∞) ((U_prev, U0), U_next)) :=
      ((hd0.mul hψ0).ennreal_ofReal).mul hind0
    rw [← mul_assoc, ← lintegral_const_mul _ hmeas_0]
    refine lintegral_congr fun U_next => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg (E.ψ0 U_prev)),
      ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg (E.ψ0 U_prev))
        (mul_nonneg (doobKernel_pos E U_prev U0).le (sq_nonneg (E.ψ0 U0)))),
      threeSliceDensity_eq_doob_product E U_prev U0 U_next]
    by_cases h : ((U_prev, U0), U_next) ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  have hind_m : Measurable (s.indicator (fun p => ENNReal.ofReal (threeSliceDensity E p))) :=
    (measurable_threeSliceDensity E).ennreal_ofReal.indicator hs
  have hfold1 : ∫⁻ p : ThreeSliceConfig S,
      s.indicator (fun p => ENNReal.ofReal (threeSliceDensity E p)) p ∂(threeSliceHaar S) =
      ∫⁻ q : SpatialConfig S × SpatialConfig S,
        ∫⁻ U_next : SpatialConfig S,
          s.indicator (fun p => ENNReal.ofReal (threeSliceDensity E p)) (q, U_next)
          ∂(sliceHaar S) ∂((sliceHaar S).prod (sliceHaar S)) :=
    lintegral_prod _ hind_m.aemeasurable
  have hfold2 : ∫⁻ q : SpatialConfig S × SpatialConfig S,
        ∫⁻ U_next : SpatialConfig S,
          s.indicator (fun p => ENNReal.ofReal (threeSliceDensity E p)) (q, U_next)
          ∂(sliceHaar S) ∂((sliceHaar S).prod (sliceHaar S)) =
      ∫⁻ U_prev : SpatialConfig S, ∫⁻ U0 : SpatialConfig S, ∫⁻ U_next : SpatialConfig S,
          s.indicator (fun p => ENNReal.ofReal (threeSliceDensity E p)) ((U_prev, U0), U_next)
          ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) :=
    lintegral_prod _ hind_m.lintegral_prod_right'.aemeasurable
  rw [hfold1, hfold2]
  exact lintegral_congr fun U_prev => hstep2 U_prev

/-- Exact Bochner integral change-of-measure formula from `threeSliceLaw E` to `threeSliceHaar S`. -/
theorem integral_threeSliceLaw_eq_haar (E : PrincipalEigenpair S β)
    (f : ThreeSliceConfig S → ℝ) :
    ∫ p, f p ∂(threeSliceLaw E) = ∫ p, threeSliceDensity E p * f p ∂(threeSliceHaar S) := by
  have hEq : threeSliceLaw E =
      (threeSliceHaar S).withDensity (fun p => ((Real.toNNReal (threeSliceDensity E p) : ℝ≥0) : ℝ≥0∞)) :=
    threeSliceLaw_eq_withDensity_haar E
  rw [hEq, integral_withDensity_eq_integral_smul (measurable_threeSliceDensity E).real_toNNReal]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal _ (threeSliceDensity_pos E p).le]

end ThreeSliceHaarDensity

-- ============================================================================
-- Section 2: Active / Exterior Haar Coordinate Split
-- ============================================================================

section ActiveExteriorSplit

variable (S : SpatialSlice) (A : Finset S.Edge)

/-- Exterior parameter space `(U_prev, U_next, U₀|_{Aᶜ})` for a subset `A : Finset S.Edge`. -/
abbrev ThreeSliceExtParam (S : SpatialSlice) (A : Finset S.Edge) : Type :=
  SpatialConfig S × SpatialConfig S × ({e : S.Edge // e ∉ A} → SU2Mat)

/-- Exterior Haar probability measure on `ThreeSliceExtParam S A`. -/
def extParamHaar (S : SpatialSlice) (A : Finset S.Edge) : Measure (ThreeSliceExtParam S A) :=
  (sliceHaar S).prod ((sliceHaar S).prod (Measure.pi (fun _ : {e : S.Edge // e ∉ A} => su2Haar)))

instance isProbabilityMeasure_extParamHaar (S : SpatialSlice) (A : Finset S.Edge) :
    IsProbabilityMeasure (extParamHaar S A) := by
  unfold extParamHaar; infer_instance

/-- Measurable equivalence splitting a single spatial configuration `U : SpatialConfig S`
    into active links `A → SU2Mat` and exterior links `{e // e ∉ A} → SU2Mat`. -/
def activeExtEquiv (S : SpatialSlice) (A : Finset S.Edge) :
    SpatialConfig S ≃ᵐ (A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S.Edge => SU2Mat) (fun e => e ∈ A)

/-- Patch active links `u_act : A → SU2Mat` and exterior links `u_ext : {e // e ∉ A} → SU2Mat`
    into a full spatial configuration. -/
def patchActiveExt (S : SpatialSlice) (A : Finset S.Edge)
    (u_act : A → SU2Mat) (u_ext : {e : S.Edge // e ∉ A} → SU2Mat) : SpatialConfig S :=
  (activeExtEquiv S A).symm (u_act, u_ext)

lemma patchActiveExt_apply (S : SpatialSlice) (A : Finset S.Edge)
    (u_act : A → SU2Mat) (u_ext : {e : S.Edge // e ∉ A} → SU2Mat) (e : S.Edge) :
    patchActiveExt S A u_act u_ext e =
      if h : e ∈ A then u_act ⟨e, h⟩ else u_ext ⟨e, h⟩ := by
  unfold patchActiveExt activeExtEquiv
  by_cases h : e ∈ A <;> simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, h]

/-- `activeExtEquiv S A` preserves Haar probability measure. -/
theorem measurePreserving_activeExtEquiv (S : SpatialSlice) (A : Finset S.Edge) :
    MeasurePreserving (activeExtEquiv S A) (sliceHaar S)
      ((pinnedBlockHaar S A).prod (Measure.pi (fun _ : {e : S.Edge // e ∉ A} => su2Haar))) := by
  unfold activeExtEquiv sliceHaar pinnedBlockHaar
  convert measurePreserving_piEquivPiSubtypeProd (fun _ : S.Edge => su2Haar) (fun e => e ∈ A)

/-- Measurable equivalence splitting `ThreeSliceConfig S` into
    `(active middle links, exterior parameter (U_prev, U_next, U₀|_{Aᶜ}))`. -/
def threeSliceSplitEquiv (S : SpatialSlice) (A : Finset S.Edge) :
    ThreeSliceConfig S ≃ᵐ (A → SU2Mat) × ThreeSliceExtParam S A where
  toFun p :=
    (fun e => Y0 p e.1, (Ym p, Y1 p, fun e => Y0 p e.1))
  invFun q :=
    ((q.2.1, patchActiveExt S A q.1 q.2.2.2), q.2.2.1)
  left_inv p := by
    rcases p with ⟨⟨U_prev, U0⟩, U_next⟩
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext e
    dsimp only
    rw [patchActiveExt_apply]
    by_cases h : e ∈ A <;> simp [Y0, h]
  right_inv q := by
    rcases q with ⟨u_act, ⟨U_prev, U_next, u_ext⟩⟩
    refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))
    · funext e
      change patchActiveExt S A u_act u_ext e.1 = u_act e
      rw [patchActiveExt_apply, dif_pos e.2]
    · funext e
      change patchActiveExt S A u_act u_ext e.1 = u_ext e
      rw [patchActiveExt_apply, dif_neg e.2]
  measurable_toFun := by
    have hm : Measurable (Ym (S := S)) := measurable_fst.comp measurable_fst
    have h0 : Measurable (Y0 (S := S)) := measurable_snd.comp measurable_fst
    have h1 : Measurable (Y1 (S := S)) := measurable_snd
    refine (measurable_pi_lambda _ fun (e : A) => (measurable_pi_apply e.1).comp h0).prodMk ?_
    exact hm.prodMk (h1.prodMk (measurable_pi_lambda _ fun (e : {e : S.Edge // e ∉ A}) =>
      (measurable_pi_apply e.1).comp h0))
  measurable_invFun := by
    have hpatch : Measurable (fun q : (A → SU2Mat) × ThreeSliceExtParam S A =>
        patchActiveExt S A q.1 q.2.2.2) :=
      (activeExtEquiv S A).symm.measurable.comp
        (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    exact ((measurable_fst.comp measurable_snd).prodMk hpatch).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))

/-- `threeSliceSplitEquiv S A` preserves `threeSliceHaar S` onto `(pinnedBlockHaar S A) ⊗ (extParamHaar S A)`. -/
theorem measurePreserving_threeSliceSplitEquiv (S : SpatialSlice) (A : Finset S.Edge) :
    MeasurePreserving (threeSliceSplitEquiv S A) (threeSliceHaar S)
      ((pinnedBlockHaar S A).prod (extParamHaar S A)) := by
  -- Compose standard measure-preserving product permutations with `measurePreserving_activeExtEquiv`.
  let e1 : ThreeSliceConfig S ≃ᵐ
      (SpatialConfig S × ((A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat))) × SpatialConfig S :=
    ((MeasurableEquiv.refl (SpatialConfig S)).prodCongr (activeExtEquiv S A)).prodCongr
      (MeasurableEquiv.refl (SpatialConfig S))
  have hm1 : MeasurePreserving e1 (threeSliceHaar S)
      (((sliceHaar S).prod ((pinnedBlockHaar S A).prod
        (Measure.pi (fun _ : {e : S.Edge // e ∉ A} => su2Haar)))).prod (sliceHaar S)) :=
    ((MeasurePreserving.id (sliceHaar S)).prod (measurePreserving_activeExtEquiv S A)).prod
      (MeasurePreserving.id (sliceHaar S))
  let e2 : (SpatialConfig S × ((A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat))) × SpatialConfig S ≃ᵐ
      (A → SU2Mat) × ThreeSliceExtParam S A :=
    { toFun := fun q => (q.1.2.1, (q.1.1, q.2, q.1.2.2))
      invFun := fun r => ((r.2.1, (r.1, r.2.2.2)), r.2.2.1)
      left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl
      measurable_toFun := by
        exact (measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_fst.comp measurable_fst).prodMk
            (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst))))
      measurable_invFun := by
        exact ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd)) }
  have hm2 : MeasurePreserving e2
      (((sliceHaar S).prod ((pinnedBlockHaar S A).prod
        (Measure.pi (fun _ : {e : S.Edge // e ∉ A} => su2Haar)))).prod (sliceHaar S))
      ((pinnedBlockHaar S A).prod (extParamHaar S A)) := by
    refine ⟨e2.measurable, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply e2.measurable (hs.prod ht)]
    -- Compute on product rectangles by `Measure.prod_apply` / Tonelli!
    let μA := pinnedBlockHaar S A
    let μE := Measure.pi (fun _ : {e : S.Edge // e ∉ A} => su2Haar)
    let μ1 := sliceHaar S
    have hpre_m : MeasurableSet (e2 ⁻¹' (s ×ˢ t)) := e2.measurable (hs.prod ht)
    rw [← lintegral_indicator_one hpre_m]
    change ∫⁻ a, (e2 ⁻¹' (s ×ˢ t)).indicator (fun _ => 1) a ∂((μ1.prod (μA.prod μE)).prod μ1) = _
    rw [lintegral_prod _ (measurable_const.indicator hpre_m).aemeasurable]
    have h1 : ∀ q : SpatialConfig S × ((A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat)),
        ∫⁻ u1, (e2 ⁻¹' (s ×ˢ t)).indicator (fun _ => 1) (q, u1) ∂μ1 =
          s.indicator 1 q.2.1 * ∫⁻ u1, t.indicator 1 (q.1, u1, q.2.2) ∂μ1 := by
      intro q
      by_cases hqs : q.2.1 ∈ s
      · rw [Set.indicator_of_mem hqs, Pi.one_apply, one_mul]
        refine lintegral_congr fun u1 => ?_
        by_cases hqt : (q.1, u1, q.2.2) ∈ t
        · have hmem : (q, u1) ∈ e2 ⁻¹' (s ×ˢ t) := ⟨hqs, hqt⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hqt]
          rfl
        · have hmem : (q, u1) ∉ e2 ⁻¹' (s ×ˢ t) := fun h => hqt h.2
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hqt]
      · rw [Set.indicator_of_notMem hqs, zero_mul]
        have hz : (fun u1 : SpatialConfig S =>
            (e2 ⁻¹' (s ×ˢ t)).indicator (fun _ => (1 : ℝ≥0∞)) (q, u1)) = fun _ => 0 := by
          funext u1
          have hmem : (q, u1) ∉ e2 ⁻¹' (s ×ˢ t) := fun h => hqs h.1
          exact Set.indicator_of_notMem hmem _
        rw [hz, lintegral_zero]
    simp_rw [h1]
    have hφ_m : Measurable (fun q : SpatialConfig S × ((A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat)) =>
        s.indicator 1 q.2.1 * ∫⁻ u1, t.indicator 1 (q.1, u1, q.2.2) ∂μ1) := by
      have ha : Measurable (fun q : SpatialConfig S × ((A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat)) =>
          s.indicator (1 : (A → SU2Mat) → ℝ≥0∞) q.2.1) :=
        (measurable_const.indicator hs).comp (measurable_fst.comp measurable_snd)
      have hb : Measurable (fun q : SpatialConfig S × ((A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat)) =>
          ∫⁻ u1, t.indicator (1 : ThreeSliceExtParam S A → ℝ≥0∞) (q.1, u1, q.2.2) ∂μ1) := by
        have harg : Measurable (fun r : (SpatialConfig S × ((A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat))) × SpatialConfig S =>
            t.indicator (1 : ThreeSliceExtParam S A → ℝ≥0∞) (r.1.1, r.2, r.1.2.2)) :=
          (measurable_const.indicator ht).comp
            ((measurable_fst.comp measurable_fst).prodMk
              (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst))))
        exact harg.lintegral_prod_right'
      exact ha.mul hb
    rw [lintegral_prod _ hφ_m.aemeasurable]
    have h2 : ∀ um : SpatialConfig S,
        ∫⁻ q : (A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat),
          s.indicator 1 q.1 * ∫⁻ u1, t.indicator 1 (um, u1, q.2) ∂μ1 ∂(μA.prod μE) =
          μA s * ∫⁻ q : SpatialConfig S × ({e : S.Edge // e ∉ A} → SU2Mat),
            t.indicator 1 (um, q) ∂(μ1.prod μE) := by
      intro um
      have harg : Measurable (fun q : (A → SU2Mat) × ({e : S.Edge // e ∉ A} → SU2Mat) =>
          s.indicator 1 q.1 * ∫⁻ u1, t.indicator 1 (um, u1, q.2) ∂μ1) :=
        hφ_m.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ harg.aemeasurable]
      have hinner2 : ∀ ua : A → SU2Mat,
          ∫⁻ ue, s.indicator 1 ua * ∫⁻ u1, t.indicator 1 (um, u1, ue) ∂μ1 ∂μE =
            s.indicator 1 ua * ∫⁻ q : SpatialConfig S × ({e : S.Edge // e ∉ A} → SU2Mat),
              t.indicator 1 (um, q) ∂(μ1.prod μE) := by
        intro ua
        have htm : Measurable (fun p : ({e : S.Edge // e ∉ A} → SU2Mat) × SpatialConfig S =>
            t.indicator (1 : ThreeSliceExtParam S A → ℝ≥0∞) (um, p.2, p.1)) :=
          (measurable_const.indicator ht).comp
            (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
        have htm2 : Measurable (fun p : SpatialConfig S × ({e : S.Edge // e ∉ A} → SU2Mat) =>
            t.indicator (1 : ThreeSliceExtParam S A → ℝ≥0∞) (um, p)) :=
          (measurable_const.indicator ht).comp (measurable_const.prodMk measurable_id)
        rw [lintegral_const_mul _ htm.lintegral_prod_right',
          lintegral_lintegral_swap htm.aemeasurable, ← lintegral_prod _ htm2.aemeasurable]
      simp_rw [hinner2]
      change ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) x *
          (∫⁻ q : SpatialConfig S × ({e : S.Edge // e ∉ A} → SU2Mat),
            t.indicator 1 (um, q) ∂(μ1.prod μE)) ∂μA = _
      have h1s : ∫⁻ a, s.indicator (fun _ => (1 : ℝ≥0∞)) a ∂μA = μA s := lintegral_indicator_one hs
      rw [lintegral_mul_const _ (measurable_const.indicator hs), h1s]
    simp_rw [h2]
    have htm_all : Measurable (fun r : ThreeSliceExtParam S A => t.indicator (1 : ThreeSliceExtParam S A → ℝ≥0∞) r) :=
      measurable_const.indicator ht
    rw [lintegral_const_mul _ (htm_all.lintegral_prod_right' (ν := μ1.prod μE))]
    congr 1
    unfold extParamHaar
    rw [← lintegral_prod _ htm_all.aemeasurable, lintegral_indicator_one ht]
  have hcomp : (threeSliceSplitEquiv S A : ThreeSliceConfig S → _) = e2 ∘ e1 := by
    funext p; rfl
  rw [hcomp]
  exact hm2.comp hm1

end ActiveExteriorSplit

-- ============================================================================
-- Section 3: Regular Conditional Disintegration & `exteriorSigma L B m s`
-- ============================================================================

section RegularConditionalDisintegration

variable (S : SpatialSlice) (β : ℝ) (A : Finset S.Edge)

/-- Exterior projection on `ThreeSliceConfig S` keeping `(Ym, Y1, Y0|_{Aᶜ})`.
    For `S = spatialTorus3D L` and `A = activeBlockEdges L B m s`, this is definitionally
    equal to `exteriorProj L B m s`. -/
def sliceExtProj (p : ThreeSliceConfig S) : ThreeSliceExtParam S A :=
  (Ym p, Y1 p, fun e => Y0 p e.1)

lemma measurable_sliceExtProj : Measurable (sliceExtProj S A) :=
  measurable_snd.comp (threeSliceSplitEquiv S A).measurable

/-- Exterior σ-field `σ(Ym, Y1, Y0|_{Aᶜ})` on `ThreeSliceConfig S`.
    For `S = spatialTorus3D L` and `A = activeBlockEdges L B m s`, this is definitionally
    equal to `exteriorSigma L B m s`. -/
abbrev sliceExtSigma : MeasurableSpace (ThreeSliceConfig S) :=
  MeasurableSpace.comap (sliceExtProj S A) inferInstance

lemma sliceExtSigma_le :
    sliceExtSigma S A ≤ (inferInstance : MeasurableSpace (ThreeSliceConfig S)) :=
  (measurable_sliceExtProj S A).comap_le

/-- Exact partition function of the active-block pinned central-slice law for exterior parameter `θ`. -/
def activeSliceZ (θ : ThreeSliceExtParam S A) : ℝ :=
  ∫ u_act : A → SU2Mat,
    pinnedCentralSliceWeight S β θ.1 θ.2.1 (patchActiveExt S A u_act θ.2.2)
    ∂(pinnedBlockHaar S A)

/-- Normalized active-block pinned central-slice probability measure on `A → SU2Mat`. -/
def activeSliceMeasure (θ : ThreeSliceExtParam S A) : Measure (A → SU2Mat) :=
  (pinnedBlockHaar S A).withDensity fun u_act =>
    ENNReal.ofReal (pinnedCentralSliceWeight S β θ.1 θ.2.1 (patchActiveExt S A u_act θ.2.2) /
      activeSliceZ S β A θ)

/-- Lifted regular conditional probability measure on `ThreeSliceConfig S` given `θ = (U₋, U₊, u_ext)`. -/
def pinnedThreeSliceMeasure (θ : ThreeSliceExtParam S A) : Measure (ThreeSliceConfig S) :=
  (activeSliceMeasure S β A θ).map (fun u_act => (threeSliceSplitEquiv S A).symm (u_act, θ))

lemma continuous_patchActiveExt_joint :
    Continuous (fun q : (A → SU2Mat) × ThreeSliceExtParam S A =>
      patchActiveExt S A q.1 q.2.2.2) := by
  refine continuous_pi fun e => ?_
  simp_rw [patchActiveExt_apply]
  by_cases h : e ∈ A
  · simp only [dif_pos h]
    exact (continuous_apply (⟨e, h⟩ : A)).comp continuous_fst
  · simp only [dif_neg h]
    exact (continuous_apply (⟨e, h⟩ : {e : S.Edge // e ∉ A})).comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))

lemma continuous_activeSliceWeight :
    Continuous (fun q : (A → SU2Mat) × ThreeSliceExtParam S A =>
      pinnedCentralSliceWeight S β q.2.1 q.2.2.1 (patchActiveExt S A q.1 q.2.2.2)) :=
  continuous_pinnedCentralSliceWeight_comp S β
    (continuous_fst.comp continuous_snd)
    (continuous_fst.comp (continuous_snd.comp continuous_snd))
    (continuous_patchActiveExt_joint S A)

lemma continuous_activeSliceWeight_fiber (θ : ThreeSliceExtParam S A) :
    Continuous (fun u_act : A → SU2Mat =>
      pinnedCentralSliceWeight S β θ.1 θ.2.1 (patchActiveExt S A u_act θ.2.2)) := by
  have hpatch : Continuous (fun u_act : A → SU2Mat => patchActiveExt S A u_act θ.2.2) := by
    refine continuous_pi fun e => ?_
    simp_rw [patchActiveExt_apply]
    by_cases h : e ∈ A
    · simp only [dif_pos h]; exact continuous_apply (⟨e, h⟩ : A)
    · simp only [dif_neg h]; exact continuous_const
  exact continuous_pinnedCentralSliceWeight_comp S β continuous_const continuous_const hpatch

lemma activeSliceZ_pos (θ : ThreeSliceExtParam S A) :
    0 < activeSliceZ S β A θ := by
  unfold activeSliceZ
  have hcont := continuous_activeSliceWeight_fiber S β A θ
  haveI : Nonempty (A → SU2Mat) := ⟨fun _ => 1⟩
  obtain ⟨u0, _, hu0_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hmin_pos : 0 < pinnedCentralSliceWeight S β θ.1 θ.2.1 (patchActiveExt S A u0 θ.2.2) :=
    pinnedCentralSliceWeight_pos S β θ.1 θ.2.1 _
  have hint : Integrable (fun u_act : A → SU2Mat =>
      pinnedCentralSliceWeight S β θ.1 θ.2.1 (patchActiveExt S A u_act θ.2.2))
      (pinnedBlockHaar S A) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : pinnedCentralSliceWeight S β θ.1 θ.2.1 (patchActiveExt S A u0 θ.2.2) ≤
      ∫ u_act, pinnedCentralSliceWeight S β θ.1 θ.2.1 (patchActiveExt S A u_act θ.2.2)
        ∂(pinnedBlockHaar S A) := by
    have hconst : ∫ _ : A → SU2Mat,
        pinnedCentralSliceWeight S β θ.1 θ.2.1 (patchActiveExt S A u0 θ.2.2)
        ∂(pinnedBlockHaar S A) =
        pinnedCentralSliceWeight S β θ.1 θ.2.1 (patchActiveExt S A u0 θ.2.2) := by
      simp [integral_const, probReal_univ]
    rw [← hconst]
    exact integral_mono (integrable_const _) hint fun u => hu0_min (Set.mem_univ u)
  exact lt_of_lt_of_le hmin_pos hle

lemma measurable_activeSliceZ : Measurable (activeSliceZ S β A) := by
  unfold activeSliceZ
  exact (continuous_activeSliceWeight S β A).measurable.stronglyMeasurable.integral_prod_left.measurable

instance isProbabilityMeasure_activeSliceMeasure (θ : ThreeSliceExtParam S A) :
    IsProbabilityMeasure (activeSliceMeasure S β A θ) := by
  unfold activeSliceMeasure
  set Z := activeSliceZ S β A θ
  have hZ_pos : 0 < Z := activeSliceZ_pos S β A θ
  have hcont := continuous_activeSliceWeight_fiber S β A θ
  have hint : Integrable (fun u_act : A → SU2Mat =>
      pinnedCentralSliceWeight S β θ.1 θ.2.1 (patchActiveExt S A u_act θ.2.2))
      (pinnedBlockHaar S A) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hnn : 0 ≤ᵐ[pinnedBlockHaar S A] fun u_act =>
      pinnedCentralSliceWeight S β θ.1 θ.2.1 (patchActiveExt S A u_act θ.2.2) / Z :=
    Eventually.of_forall fun u => div_nonneg (pinnedCentralSliceWeight_pos S β θ.1 θ.2.1 _).le hZ_pos.le
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const Z) hnn, integral_div]
  change ENNReal.ofReal (Z / Z) = 1
  rw [div_self hZ_pos.ne', ENNReal.ofReal_one]

instance isProbabilityMeasure_pinnedThreeSliceMeasure (θ : ThreeSliceExtParam S A) :
    IsProbabilityMeasure (pinnedThreeSliceMeasure S β A θ) := by
  unfold pinnedThreeSliceMeasure
  have hm : Measurable (fun u_act : A → SU2Mat => (threeSliceSplitEquiv S A).symm (u_act, θ)) :=
    (threeSliceSplitEquiv S A).symm.measurable.comp (measurable_id.prodMk measurable_const)
  exact Measure.isProbabilityMeasure_map hm.aemeasurable

/-- Exact Bochner integral formula under `pinnedThreeSliceMeasure S β A θ`. -/
lemma integral_pinnedThreeSliceMeasure (θ : ThreeSliceExtParam S A)
    {f : ThreeSliceConfig S → ℝ} (hf : Measurable f) :
    ∫ q, f q ∂(pinnedThreeSliceMeasure S β A θ) =
      ∫ u_act,
        (pinnedCentralSliceWeight S β θ.1 θ.2.1 (patchActiveExt S A u_act θ.2.2) /
          activeSliceZ S β A θ) *
          f ((threeSliceSplitEquiv S A).symm (u_act, θ))
        ∂(pinnedBlockHaar S A) := by
  unfold pinnedThreeSliceMeasure
  have hm_emb : Measurable (fun u_act : A → SU2Mat => (threeSliceSplitEquiv S A).symm (u_act, θ)) :=
    (threeSliceSplitEquiv S A).symm.measurable.comp (measurable_id.prodMk measurable_const)
  rw [integral_map hm_emb.aemeasurable hf.aestronglyMeasurable]
  have hw_m : Measurable (fun u_act : A → SU2Mat =>
      pinnedCentralSliceWeight S β θ.1 θ.2.1 (patchActiveExt S A u_act θ.2.2) /
        activeSliceZ S β A θ) :=
    ((continuous_activeSliceWeight S β A).measurable.comp (measurable_id.prodMk measurable_const)).div_const _
  have hEq : activeSliceMeasure S β A θ =
      (pinnedBlockHaar S A).withDensity (fun u_act =>
        ((Real.toNNReal (pinnedCentralSliceWeight S β θ.1 θ.2.1 (patchActiveExt S A u_act θ.2.2) /
          activeSliceZ S β A θ) : ℝ≥0) : ℝ≥0∞)) := rfl
  rw [hEq, integral_withDensity_eq_integral_smul hw_m.real_toNNReal]
  refine integral_congr_ae (Eventually.of_forall fun u_act => ?_)
  have hnn : 0 ≤ pinnedCentralSliceWeight S β θ.1 θ.2.1 (patchActiveExt S A u_act θ.2.2) /
      activeSliceZ S β A θ :=
    div_nonneg (pinnedCentralSliceWeight_pos S β θ.1 θ.2.1 _).le (activeSliceZ_pos S β A θ).le
  simp [NNReal.smul_def, Real.coe_toNNReal _ hnn]

/-- **Parameter measurability:** for any measurable `f : ThreeSliceConfig S → ℝ`,
    `θ ↦ ∫ q, f q ∂(pinnedThreeSliceMeasure S β A θ)` is measurable. -/
theorem measurable_integral_pinnedThreeSliceMeasure
    {f : ThreeSliceConfig S → ℝ} (hf : Measurable f) :
    Measurable (fun θ : ThreeSliceExtParam S A =>
      ∫ q, f q ∂(pinnedThreeSliceMeasure S β A θ)) := by
  have heq : (fun θ : ThreeSliceExtParam S A => ∫ q, f q ∂(pinnedThreeSliceMeasure S β A θ)) =
      fun θ => ∫ u_act,
        (pinnedCentralSliceWeight S β θ.1 θ.2.1 (patchActiveExt S A u_act θ.2.2) /
          activeSliceZ S β A θ) *
          f ((threeSliceSplitEquiv S A).symm (u_act, θ))
        ∂(pinnedBlockHaar S A) := by
    funext θ; exact integral_pinnedThreeSliceMeasure S β A θ hf
  rw [heq]
  have hjoint : Measurable (fun q : (A → SU2Mat) × ThreeSliceExtParam S A =>
      (pinnedCentralSliceWeight S β q.2.1 q.2.2.1 (patchActiveExt S A q.1 q.2.2.2) /
        activeSliceZ S β A q.2) *
        f ((threeSliceSplitEquiv S A).symm q)) := by
    have h1 := (continuous_activeSliceWeight S β A).measurable
    have h2 : Measurable (fun q : (A → SU2Mat) × ThreeSliceExtParam S A => activeSliceZ S β A q.2) :=
      (measurable_activeSliceZ S β A).comp measurable_snd
    have h3 := hf.comp (threeSliceSplitEquiv S A).symm.measurable
    exact (h1.div h2).mul h3
  exact hjoint.stronglyMeasurable.integral_prod_left.measurable

/-- **Exact Regular Conditional Disintegration / Testing Identity for `threeSliceLaw E`:**
    For every measurable `f : ThreeSliceConfig S → ℝ` integrable under `threeSliceLaw E` and every
    `sliceExtSigma S A`-measurable set `s`:
    `∫ p in s, (∫ q, f q ∂(pinnedThreeSliceMeasure S β A (sliceExtProj S A p))) ∂(threeSliceLaw E) = ∫ p in s, f p ∂(threeSliceLaw E)`. -/
theorem threeSliceLaw_disintegration_testing
    (E : PrincipalEigenpair S β)
    {f : ThreeSliceConfig S → ℝ} (hf_m : Measurable f) (hf_int : Integrable f (threeSliceLaw E))
    {s : Set (ThreeSliceConfig S)} (hs : MeasurableSet[sliceExtSigma S A] s) :
    ∫ p in s, (∫ q, f q ∂(pinnedThreeSliceMeasure S β A (sliceExtProj S A p))) ∂(threeSliceLaw E) =
      ∫ p in s, f p ∂(threeSliceLaw E) := by
  have hs_all : MeasurableSet s := sliceExtSigma_le S A s hs
  rcases hs with ⟨B, hB, rfl⟩
  let g : ThreeSliceExtParam S A → ℝ := fun θ => ∫ q, f q ∂(pinnedThreeSliceMeasure S β A θ)
  have hg_m : Measurable g := measurable_integral_pinnedThreeSliceMeasure S β A hf_m
  -- Rewrite both set integrals as full integrals of indicators under `threeSliceHaar S`.
  rw [← integral_indicator hs_all, ← integral_indicator hs_all,
    integral_threeSliceLaw_eq_haar E, integral_threeSliceLaw_eq_haar E]
  -- Pull both Haar integrals across `threeSliceSplitEquiv S A` onto `(pinnedBlockHaar S A) ⊗ (extParamHaar S A)`.
  have hmp := (measurePreserving_threeSliceSplitEquiv S A).symm
  let W : (A → SU2Mat) × ThreeSliceExtParam S A → ℝ := fun q =>
    pinnedCentralSliceWeight S β q.2.1 q.2.2.1 (patchActiveExt S A q.1 q.2.2.2)
  let O : ThreeSliceExtParam S A → ℝ := fun θ => threeSliceOuterFactor E θ.1 θ.2.1
  have hdens_split : ∀ q : (A → SU2Mat) × ThreeSliceExtParam S A,
      threeSliceDensity E ((threeSliceSplitEquiv S A).symm q) = O q.2 * W q := by
    intro ⟨u_act, ⟨U_prev, U_next, u_ext⟩⟩; rfl
  have hproj_split : ∀ q : (A → SU2Mat) × ThreeSliceExtParam S A,
      sliceExtProj S A ((threeSliceSplitEquiv S A).symm q) = q.2 := by
    intro q
    change (threeSliceSplitEquiv S A ((threeSliceSplitEquiv S A).symm q)).2 = q.2
    rw [(threeSliceSplitEquiv S A).apply_symm_apply]
  have hL_pull : ∫ p, threeSliceDensity E p *
        ((sliceExtProj S A ⁻¹' B).indicator (fun p => g (sliceExtProj S A p)) p) ∂(threeSliceHaar S) =
      ∫ q, (B.indicator (fun θ => O θ * g θ) q.2) * W q ∂((pinnedBlockHaar S A).prod (extParamHaar S A)) := by
    rw [← hmp.integral_comp' (g := fun p => threeSliceDensity E p *
      (sliceExtProj S A ⁻¹' B).indicator (fun p => g (sliceExtProj S A p)) p)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [hdens_split q]
    by_cases hq : q.2 ∈ B
    · have hmem : (threeSliceSplitEquiv S A).symm q ∈ sliceExtProj S A ⁻¹' B := by
        change sliceExtProj S A ((threeSliceSplitEquiv S A).symm q) ∈ B
        rwa [hproj_split q]
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hq, hproj_split q]
      ring
    · have hmem : (threeSliceSplitEquiv S A).symm q ∉ sliceExtProj S A ⁻¹' B := by
        change sliceExtProj S A ((threeSliceSplitEquiv S A).symm q) ∉ B
        rwa [hproj_split q]
      simp [hmem, hq]
  have hR_pull : ∫ p, threeSliceDensity E p *
        ((sliceExtProj S A ⁻¹' B).indicator f p) ∂(threeSliceHaar S) =
      ∫ q, (B.indicator O q.2) * (W q * f ((threeSliceSplitEquiv S A).symm q))
        ∂((pinnedBlockHaar S A).prod (extParamHaar S A)) := by
    rw [← hmp.integral_comp' (g := fun p => threeSliceDensity E p *
      (sliceExtProj S A ⁻¹' B).indicator f p)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [hdens_split q]
    by_cases hq : q.2 ∈ B
    · have hmem : (threeSliceSplitEquiv S A).symm q ∈ sliceExtProj S A ⁻¹' B := by
        change sliceExtProj S A ((threeSliceSplitEquiv S A).symm q) ∈ B
        rwa [hproj_split q]
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hq]
      ring
    · have hmem : (threeSliceSplitEquiv S A).symm q ∉ sliceExtProj S A ⁻¹' B := by
        change sliceExtProj S A ((threeSliceSplitEquiv S A).symm q) ∉ B
        rwa [hproj_split q]
      simp [hmem, hq]
  rw [hL_pull, hR_pull]
  -- Establish product integrability of both integrands via `hf_int`.
  have hdens_f_int : Integrable (fun p => threeSliceDensity E p * f p) (threeSliceHaar S) := by
    have hEq : threeSliceLaw E =
        (threeSliceHaar S).withDensity (fun p => ((Real.toNNReal (threeSliceDensity E p) : ℝ≥0) : ℝ≥0∞)) :=
      threeSliceLaw_eq_withDensity_haar E
    rw [hEq] at hf_int
    have h1 := (integrable_withDensity_iff_integrable_smul₀
      (measurable_threeSliceDensity E).real_toNNReal.aemeasurable).mp hf_int
    refine h1.congr (Eventually.of_forall fun p => ?_)
    simp [NNReal.smul_def, Real.coe_toNNReal _ (threeSliceDensity_pos E p).le]
  have hOWf_int : Integrable (fun q : (A → SU2Mat) × ThreeSliceExtParam S A =>
      O q.2 * (W q * f ((threeSliceSplitEquiv S A).symm q)))
      ((pinnedBlockHaar S A).prod (extParamHaar S A)) := by
    have h1 := hmp.integrable_comp_of_integrable hdens_f_int
    refine h1.congr (Eventually.of_forall fun q => ?_)
    change threeSliceDensity E ((threeSliceSplitEquiv S A).symm q) * f ((threeSliceSplitEquiv S A).symm q) = _
    rw [hdens_split q]; ring
  have hR_int : Integrable (fun q : (A → SU2Mat) × ThreeSliceExtParam S A =>
      (B.indicator O q.2) * (W q * f ((threeSliceSplitEquiv S A).symm q)))
      ((pinnedBlockHaar S A).prod (extParamHaar S A)) := by
    have h1 : (fun q : (A → SU2Mat) × ThreeSliceExtParam S A =>
        (B.indicator O q.2) * (W q * f ((threeSliceSplitEquiv S A).symm q))) =
        (Prod.snd ⁻¹' B).indicator (fun q => O q.2 * (W q * f ((threeSliceSplitEquiv S A).symm q))) := by
      funext q; by_cases hq : q.2 ∈ B <;> simp [hq]
    rw [h1]
    exact hOWf_int.indicator (measurable_snd hB)
  have hOWf_fub := (integrable_prod_iff' hOWf_int.aestronglyMeasurable).mp hOWf_int
  have hL_int : Integrable (fun q : (A → SU2Mat) × ThreeSliceExtParam S A =>
      (B.indicator (fun θ => O θ * g θ) q.2) * W q)
      ((pinnedBlockHaar S A).prod (extParamHaar S A)) := by
    have hO_m : Measurable O :=
      (measurable_threeSliceOuterFactor E).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hW_m : Measurable W := (continuous_activeSliceWeight S β A).measurable
    have hmeas : Measurable (fun q : (A → SU2Mat) × ThreeSliceExtParam S A =>
        (B.indicator (fun θ => O θ * g θ) q.2) * W q) :=
      (((hO_m.mul hg_m).indicator hB).comp measurable_snd).mul hW_m
    refine (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Eventually.of_forall fun θ => ?_
      have hcont := continuous_activeSliceWeight_fiber S β A θ
      have h1 : Integrable (fun u_act : A → SU2Mat => W (u_act, θ)) (pinnedBlockHaar S A) :=
        hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact h1.const_mul (B.indicator (fun θ => O θ * g θ) θ)
    · refine hOWf_fub.2.mono' hmeas.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable ?_
      refine Eventually.of_forall fun θ => ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      by_cases hθ : θ ∈ B
      · have hOpos : 0 < O θ := threeSliceOuterFactor_pos E θ.1 θ.2.1
        have hZpos : 0 < activeSliceZ S β A θ := activeSliceZ_pos S β A θ
        have h1 : (fun u_act => ‖B.indicator (fun θ => O θ * g θ) θ * W (u_act, θ)‖) =
            fun u_act => (O θ * |g θ|) * W (u_act, θ) := by
          funext u_act
          rw [Set.indicator_of_mem hθ, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos hOpos, abs_of_pos (pinnedCentralSliceWeight_pos S β θ.1 θ.2.1 _)]
        rw [h1, integral_const_mul]
        change (O θ * |g θ|) * activeSliceZ S β A θ ≤
          ∫ u_act, ‖O θ * (W (u_act, θ) * f ((threeSliceSplitEquiv S A).symm (u_act, θ)))‖
            ∂(pinnedBlockHaar S A)
        have h2 : (fun u_act => ‖O θ * (W (u_act, θ) * f ((threeSliceSplitEquiv S A).symm (u_act, θ)))‖) =
            fun u_act => (O θ * activeSliceZ S β A θ) *
              ‖(W (u_act, θ) / activeSliceZ S β A θ) * f ((threeSliceSplitEquiv S A).symm (u_act, θ))‖ := by
          funext u_act
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_pos hOpos, abs_of_pos (pinnedCentralSliceWeight_pos S β θ.1 θ.2.1 _),
            abs_of_pos (div_pos (pinnedCentralSliceWeight_pos S β θ.1 θ.2.1 _) hZpos)]
          field_simp [hZpos.ne']
        rw [h2, integral_const_mul]
        have hg_eq : g θ = ∫ u_act,
            (W (u_act, θ) / activeSliceZ S β A θ) * f ((threeSliceSplitEquiv S A).symm (u_act, θ))
            ∂(pinnedBlockHaar S A) :=
          integral_pinnedThreeSliceMeasure S β A θ hf_m
        have hnorm := norm_integral_le_integral_norm
          (fun u_act => (W (u_act, θ) / activeSliceZ S β A θ) *
            f ((threeSliceSplitEquiv S A).symm (u_act, θ))) (μ := pinnedBlockHaar S A)
        rw [← hg_eq, Real.norm_eq_abs] at hnorm
        have hOZ_nn : 0 ≤ O θ * activeSliceZ S β A θ := mul_nonneg hOpos.le hZpos.le
        have hmul := mul_le_mul_of_nonneg_left hnorm hOZ_nn
        linarith
      · have h1 : (fun u_act => ‖B.indicator (fun θ => O θ * g θ) θ * W (u_act, θ)‖) = fun _ => 0 := by
          funext u_act; simp [hθ]
        rw [h1, integral_zero]
        exact integral_nonneg fun _ => norm_nonneg _
  -- Apply Fubini (`integral_prod_symm`) on both sides and cancel `activeSliceZ S β A θ`!
  rw [integral_prod_symm _ hL_int, integral_prod_symm _ hR_int]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  dsimp only
  by_cases hθ : θ ∈ B
  · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ, integral_const_mul, integral_const_mul]
    have hg_eq : g θ = ∫ u_act,
        (W (u_act, θ) / activeSliceZ S β A θ) * f ((threeSliceSplitEquiv S A).symm (u_act, θ))
        ∂(pinnedBlockHaar S A) :=
      integral_pinnedThreeSliceMeasure S β A θ hf_m
    have hpull : (fun u_act => (W (u_act, θ) / activeSliceZ S β A θ) *
          f ((threeSliceSplitEquiv S A).symm (u_act, θ))) =
        fun u_act => (activeSliceZ S β A θ)⁻¹ * (W (u_act, θ) *
          f ((threeSliceSplitEquiv S A).symm (u_act, θ))) := by
      funext u_act; ring
    rw [hg_eq, hpull, integral_const_mul]
    change O θ * ((activeSliceZ S β A θ)⁻¹ *
        ∫ u_act, W (u_act, θ) * f ((threeSliceSplitEquiv S A).symm (u_act, θ)) ∂(pinnedBlockHaar S A)) *
        activeSliceZ S β A θ =
      O θ * ∫ u_act, W (u_act, θ) * f ((threeSliceSplitEquiv S A).symm (u_act, θ)) ∂(pinnedBlockHaar S A)
    have hZne : activeSliceZ S β A θ ≠ 0 := (activeSliceZ_pos S β A θ).ne'
    field_simp [hZne]
  · simp [hθ]

/-- **Regular conditional expectation identification for `threeSliceLaw E`:**
    For every measurable `f ∈ L¹(threeSliceLaw E)`, the conditional expectation
    `(threeSliceLaw E)[f | sliceExtSigma S A]` equals a.e. the integral against
    `pinnedThreeSliceMeasure S β A (sliceExtProj S A p)`. -/
theorem condExp_threeSliceLaw_eq_pinned_ae
    (E : PrincipalEigenpair S β)
    {f : ThreeSliceConfig S → ℝ} (hf_m : Measurable f) (hf_int : Integrable f (threeSliceLaw E)) :
    (threeSliceLaw E)[f | sliceExtSigma S A] =ᵐ[threeSliceLaw E]
      fun p => ∫ q, f q ∂(pinnedThreeSliceMeasure S β A (sliceExtProj S A p)) := by
  have hg_m : Measurable (fun θ => ∫ q, f q ∂(pinnedThreeSliceMeasure S β A θ)) :=
    measurable_integral_pinnedThreeSliceMeasure S β A hf_m
  have hg_lift_m : StronglyMeasurable[sliceExtSigma S A]
      (fun p => ∫ q, f q ∂(pinnedThreeSliceMeasure S β A (sliceExtProj S A p))) :=
    (hg_m.comp (comap_measurable (sliceExtProj S A))).stronglyMeasurable
  have hg_int : Integrable (fun p => ∫ q, f q ∂(pinnedThreeSliceMeasure S β A (sliceExtProj S A p)))
      (threeSliceLaw E) := by
    have hpos_int : Integrable (fun p => ∫ q, |f q| ∂(pinnedThreeSliceMeasure S β A (sliceExtProj S A p)))
        (threeSliceLaw E) := by
      -- Bound via `threeSliceLaw_disintegration_testing` on `|f|`.
      have habs_int : Integrable (fun p => |f p|) (threeSliceLaw E) := hf_int.norm
      have habs_m : Measurable (fun p => |f p|) := continuous_abs.measurable.comp hf_m
      have hmp := (measurePreserving_threeSliceSplitEquiv S A).symm
      have hdens_abs_int : Integrable (fun p => threeSliceDensity E p * |f p|) (threeSliceHaar S) := by
        have hEq : threeSliceLaw E =
            (threeSliceHaar S).withDensity (fun p => ((Real.toNNReal (threeSliceDensity E p) : ℝ≥0) : ℝ≥0∞)) :=
          threeSliceLaw_eq_withDensity_haar E
        rw [hEq] at habs_int
        have h1 := (integrable_withDensity_iff_integrable_smul₀
          (measurable_threeSliceDensity E).real_toNNReal.aemeasurable).mp habs_int
        refine h1.congr (Eventually.of_forall fun p => ?_)
        simp [NNReal.smul_def, Real.coe_toNNReal _ (threeSliceDensity_pos E p).le]
      let W : (A → SU2Mat) × ThreeSliceExtParam S A → ℝ := fun q =>
        pinnedCentralSliceWeight S β q.2.1 q.2.2.1 (patchActiveExt S A q.1 q.2.2.2)
      let O : ThreeSliceExtParam S A → ℝ := fun θ => threeSliceOuterFactor E θ.1 θ.2.1
      have hOWa_int : Integrable (fun q : (A → SU2Mat) × ThreeSliceExtParam S A =>
          O q.2 * (W q * |f ((threeSliceSplitEquiv S A).symm q)|))
          ((pinnedBlockHaar S A).prod (extParamHaar S A)) := by
        have h1 := hmp.integrable_comp_of_integrable hdens_abs_int
        refine h1.congr (Eventually.of_forall fun q => ?_)
        change threeSliceDensity E ((threeSliceSplitEquiv S A).symm q) * |f ((threeSliceSplitEquiv S A).symm q)| = _
        have hd : threeSliceDensity E ((threeSliceSplitEquiv S A).symm q) = O q.2 * W q := by
          rcases q with ⟨_, ⟨_, _, _⟩⟩; rfl
        rw [hd]; ring
      have hOWa_fub := (integrable_prod_iff' hOWa_int.aestronglyMeasurable).mp hOWa_int
      have hEq : threeSliceLaw E =
          (threeSliceHaar S).withDensity (fun p => ((Real.toNNReal (threeSliceDensity E p) : ℝ≥0) : ℝ≥0∞)) :=
        threeSliceLaw_eq_withDensity_haar E
      rw [hEq]
      refine (integrable_withDensity_iff_integrable_smul₀
        (measurable_threeSliceDensity E).real_toNNReal.aemeasurable).mpr ?_
      have hback : Integrable (fun p => threeSliceDensity E p *
          ∫ q, |f q| ∂(pinnedThreeSliceMeasure S β A (sliceExtProj S A p))) (threeSliceHaar S) := by
        have hmeas_q : Measurable (fun q : (A → SU2Mat) × ThreeSliceExtParam S A =>
            O q.2 * W q * ∫ r, |f r| ∂(pinnedThreeSliceMeasure S β A q.2)) :=
          (((measurable_threeSliceOuterFactor E).comp
            (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).comp measurable_snd
            |>.mul (continuous_activeSliceWeight S β A).measurable).mul
            ((measurable_integral_pinnedThreeSliceMeasure S β A habs_m).comp measurable_snd)
        have hq_int : Integrable (fun q : (A → SU2Mat) × ThreeSliceExtParam S A =>
            O q.2 * W q * ∫ r, |f r| ∂(pinnedThreeSliceMeasure S β A q.2))
            ((pinnedBlockHaar S A).prod (extParamHaar S A)) := by
          refine (integrable_prod_iff' hmeas_q.aestronglyMeasurable).mpr ⟨?_, ?_⟩
          · refine Eventually.of_forall fun θ => ?_
            have hcont := continuous_activeSliceWeight_fiber S β A θ
            have h1 : Integrable (fun u_act : A → SU2Mat => W (u_act, θ)) (pinnedBlockHaar S A) :=
              hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            change Integrable (fun u_act : A → SU2Mat =>
              O θ * W (u_act, θ) * ∫ r, |f r| ∂(pinnedThreeSliceMeasure S β A θ)) (pinnedBlockHaar S A)
            exact (h1.const_mul (O θ)).mul_const _
          · refine hOWa_fub.2.mono' hmeas_q.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable ?_
            refine Eventually.of_forall fun θ => ?_
            rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
            have hOpos : 0 < O θ := threeSliceOuterFactor_pos E θ.1 θ.2.1
            have hZpos : 0 < activeSliceZ S β A θ := activeSliceZ_pos S β A θ
            have hint_nn : 0 ≤ ∫ r, |f r| ∂(pinnedThreeSliceMeasure S β A θ) :=
              integral_nonneg fun _ => abs_nonneg _
            have hL : (fun u_act => ‖O θ * W (u_act, θ) * ∫ r, |f r| ∂(pinnedThreeSliceMeasure S β A θ)‖) =
                fun u_act => (O θ * ∫ r, |f r| ∂(pinnedThreeSliceMeasure S β A θ)) * W (u_act, θ) := by
              funext u_act
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hOpos,
                abs_of_pos (pinnedCentralSliceWeight_pos S β θ.1 θ.2.1 _), abs_of_nonneg hint_nn]
              ring
            rw [hL, integral_const_mul]
            rw [integral_pinnedThreeSliceMeasure S β A θ habs_m]
            have hpull : (fun u_act => (W (u_act, θ) / activeSliceZ S β A θ) *
                  |f ((threeSliceSplitEquiv S A).symm (u_act, θ))|) =
                fun u_act => (activeSliceZ S β A θ)⁻¹ * (W (u_act, θ) *
                  |f ((threeSliceSplitEquiv S A).symm (u_act, θ))|) := by
              funext u_act; ring
            rw [hpull, integral_const_mul]
            change O θ * ((activeSliceZ S β A θ)⁻¹ *
                ∫ u_act, W (u_act, θ) * |f ((threeSliceSplitEquiv S A).symm (u_act, θ))| ∂(pinnedBlockHaar S A)) *
                activeSliceZ S β A θ ≤
              ∫ u_act, ‖O θ * (W (u_act, θ) * |f ((threeSliceSplitEquiv S A).symm (u_act, θ))|)‖
                ∂(pinnedBlockHaar S A)
            have hR : (fun u_act => ‖O θ * (W (u_act, θ) * |f ((threeSliceSplitEquiv S A).symm (u_act, θ))|)‖) =
                fun u_act => O θ * (W (u_act, θ) * |f ((threeSliceSplitEquiv S A).symm (u_act, θ))|) := by
              funext u_act
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hOpos.le
                (mul_nonneg (pinnedCentralSliceWeight_pos S β θ.1 θ.2.1 _).le (abs_nonneg _)))]
            rw [hR, integral_const_mul]
            have hcancel : O θ * ((activeSliceZ S β A θ)⁻¹ *
                ∫ u_act, W (u_act, θ) * |f ((threeSliceSplitEquiv S A).symm (u_act, θ))| ∂(pinnedBlockHaar S A)) *
                activeSliceZ S β A θ =
              O θ * ∫ u_act, W (u_act, θ) * |f ((threeSliceSplitEquiv S A).symm (u_act, θ))| ∂(pinnedBlockHaar S A) := by
              field_simp [hZpos.ne']
            exact hcancel.le
        have hcomp_int := (measurePreserving_threeSliceSplitEquiv S A).integrable_comp_of_integrable hq_int
        refine hcomp_int.congr (Eventually.of_forall fun p => ?_)
        rcases p with ⟨⟨U_prev, U0⟩, U_next⟩
        change threeSliceOuterFactor E U_prev U_next *
            pinnedCentralSliceWeight S β U_prev U_next
              (patchActiveExt S A (fun e => U0 e.1) (fun e => U0 e.1)) *
            ∫ r, |f r| ∂(pinnedThreeSliceMeasure S β A (U_prev, U_next, fun e => U0 e.1)) =
          threeSliceDensity E ((U_prev, U0), U_next) *
            ∫ r, |f r| ∂(pinnedThreeSliceMeasure S β A (U_prev, U_next, fun e => U0 e.1))
        have hpatch_id : patchActiveExt S A (fun e => U0 e.1) (fun e => U0 e.1) = U0 := by
          funext e; rw [patchActiveExt_apply]; by_cases h : e ∈ A <;> simp [h]
        rw [hpatch_id]; rfl
      refine hback.congr (Eventually.of_forall fun p => ?_)
      simp [NNReal.smul_def, Real.coe_toNNReal _ (threeSliceDensity_pos E p).le]
    refine hpos_int.mono' (hg_lift_m.mono (sliceExtSigma_le S A)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun p => ?_
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm f (μ := pinnedThreeSliceMeasure S β A (sliceExtProj S A p))
  exact (ae_eq_condExp_of_forall_setIntegral_eq (sliceExtSigma_le S A) hf_int
    (fun s _ _ => hg_int.integrableOn)
    (fun s hs _ => threeSliceLaw_disintegration_testing S β A E hf_m hf_int hs)
    hg_lift_m.aestronglyMeasurable).symm

/-- **Literal `exteriorSigma L B m s` disintegration testing identity:**
    instantiates `threeSliceLaw_disintegration_testing` for `S = spatialTorus3D L` and
    `A = activeBlockEdges L B m s` (where `sliceExtSigma = exteriorSigma L B m s` definitionally). -/
theorem threeSliceLaw_exteriorSigma_disintegration_testing
    {L B m : ℕ} [NeZero L] (s : ShiftClass)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    {f : ThreeSliceConfig (spatialTorus3D L) → ℝ}
    (hf_m : Measurable f) (hf_int : Integrable f (threeSliceLaw E))
    {E_set : Set (ThreeSliceConfig (spatialTorus3D L))}
    (hE : MeasurableSet[exteriorSigma L B m s] E_set) :
    ∫ p in E_set,
        (∫ q, f q ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β (activeBlockEdges L B m s)
          (exteriorProj L B m s p))) ∂(threeSliceLaw E) =
      ∫ p in E_set, f p ∂(threeSliceLaw E) :=
  threeSliceLaw_disintegration_testing (spatialTorus3D L) β (activeBlockEdges L B m s) E hf_m hf_int hE

/-- **Literal `exteriorSigma L B m s` regular conditional expectation identification:**
    `(threeSliceLaw E)[f | exteriorSigma L B m s]` equals a.e. the integral against
    `pinnedThreeSliceMeasure (spatialTorus3D L) β (activeBlockEdges L B m s) (exteriorProj L B m s p)`. -/
theorem condExp_threeSliceLaw_exteriorSigma_eq_pinned_ae
    {L B m : ℕ} [NeZero L] (s : ShiftClass)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    {f : ThreeSliceConfig (spatialTorus3D L) → ℝ}
    (hf_m : Measurable f) (hf_int : Integrable f (threeSliceLaw E)) :
    (threeSliceLaw E)[f | exteriorSigma L B m s] =ᵐ[threeSliceLaw E]
      fun p => ∫ q, f q ∂(pinnedThreeSliceMeasure (spatialTorus3D L) β (activeBlockEdges L B m s)
        (exteriorProj L B m s p)) :=
  condExp_threeSliceLaw_eq_pinned_ae (spatialTorus3D L) β (activeBlockEdges L B m s) E hf_m hf_int

end RegularConditionalDisintegration

-- ============================================================================
-- Section 4: Exact Identification with `pinnedCentralSliceMeasure` & HGR Transfer
-- ============================================================================

section PinnedMeasureTransfer

variable (S : SpatialSlice) (β : ℝ)

/-- Extend exterior link values `u_ext : {e // e ∉ A} → SU2Mat` to a full `SpatialConfig S`
    (assigning `1` on `A`, which is never read by `patchEdges`). -/
def extendExt (A : Finset S.Edge) (u_ext : {e : S.Edge // e ∉ A} → SU2Mat) : SpatialConfig S :=
  fun e => if h : e ∈ A then 1 else u_ext ⟨e, h⟩

/-- Measurable equivalence splitting active links on `P ∪ (Q ∪ R)` into `(P, Q, R)` link blocks
    for pairwise disjoint `P, Q, R : Finset S.Edge`. -/
def splitPQR {P Q R : Finset S.Edge}
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R) :
    (↥(P ∪ (Q ∪ R)) → SU2Mat) ≃ᵐ (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) where
  toFun u :=
    (fun e => u ⟨e.1, Finset.mem_union_left _ e.2⟩,
     fun e => u ⟨e.1, Finset.mem_union_right _ (Finset.mem_union_left _ e.2)⟩,
     fun e => u ⟨e.1, Finset.mem_union_right _ (Finset.mem_union_right _ e.2)⟩)
  invFun p e :=
    if hP : e.1 ∈ P then p.1 ⟨e.1, hP⟩
    else if hQ : e.1 ∈ Q then p.2.1 ⟨e.1, hQ⟩
    else p.2.2 ⟨e.1, by
      have h := e.2
      simp only [Finset.mem_union] at h
      rcases h with h1 | (h2 | h3)
      · exact absurd h1 hP
      · exact absurd h2 hQ
      · exact h3⟩
  left_inv u := by
    funext e
    change (if hP : e.1 ∈ P then u ⟨e.1, Finset.mem_union_left _ hP⟩
      else if hQ : e.1 ∈ Q then u ⟨e.1, Finset.mem_union_right _ (Finset.mem_union_left _ hQ)⟩
      else u ⟨e.1, _⟩) = u e
    split_ifs with hP hQ <;> rfl
  right_inv p := by
    rcases p with ⟨x, y, z⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext e; dsimp only; rw [dif_pos e.2]
    · funext e
      have hnotP : e.1 ∉ P := Finset.disjoint_right.mp hPQ e.2
      dsimp only; rw [dif_neg hnotP, dif_pos e.2]
    · funext e
      have hnotP : e.1 ∉ P := Finset.disjoint_right.mp hPR e.2
      have hnotQ : e.1 ∉ Q := Finset.disjoint_right.mp hQR e.2
      dsimp only; rw [dif_neg hnotP, dif_neg hnotQ]
  measurable_toFun := by
    refine (measurable_pi_lambda _ fun (e : P) => measurable_pi_apply _).prodMk ?_
    exact (measurable_pi_lambda _ fun (e : Q) => measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun (e : R) => measurable_pi_apply _)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun e => ?_
    change Measurable fun c : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) =>
      if hP : e.1 ∈ P then c.1 ⟨e.1, hP⟩
      else if hQ : e.1 ∈ Q then c.2.1 ⟨e.1, hQ⟩
      else c.2.2 ⟨e.1, _⟩
    split_ifs with hP hQ
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)

/-- `splitPQR` preserves `pinnedBlockHaar` onto `pinnedBlockHaar P ⊗ (pinnedBlockHaar Q ⊗ pinnedBlockHaar R)`. -/
theorem measurePreserving_splitPQR {P Q R : Finset S.Edge}
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R) :
    MeasurePreserving (splitPQR S hPQ hPR hQR)
      (pinnedBlockHaar S (P ∪ (Q ∪ R)))
      ((pinnedBlockHaar S P).prod ((pinnedBlockHaar S Q).prod (pinnedBlockHaar S R))) := by
  let e_ref : (↥(P ∪ (Q ∪ R)) → SU2Mat) ≃ᵐ (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) :=
    ((MeasurableEquiv.piFinsetUnion (fun _ : S.Edge => SU2Mat)
        (Finset.disjoint_union_right.mpr ⟨hPQ, hPR⟩)).symm).trans
      ((MeasurableEquiv.refl (P → SU2Mat)).prodCongr
        ((MeasurableEquiv.piFinsetUnion (fun _ : S.Edge => SU2Mat) hQR).symm))
  have h1 : MeasurePreserving
      (MeasurableEquiv.piFinsetUnion (fun _ : S.Edge => SU2Mat)
        (Finset.disjoint_union_right.mpr ⟨hPQ, hPR⟩)).symm
      (pinnedBlockHaar S (P ∪ (Q ∪ R)))
      ((pinnedBlockHaar S P).prod (pinnedBlockHaar S (Q ∪ R))) :=
    (measurePreserving_piFinsetUnion (Finset.disjoint_union_right.mpr ⟨hPQ, hPR⟩)
      (fun _ : S.Edge => su2Haar)).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinsetUnion (fun _ : S.Edge => SU2Mat) hQR).symm
      (pinnedBlockHaar S (Q ∪ R))
      ((pinnedBlockHaar S Q).prod (pinnedBlockHaar S R)) :=
    (measurePreserving_piFinsetUnion hQR (fun _ : S.Edge => su2Haar)).symm
  have href : MeasurePreserving e_ref
      (pinnedBlockHaar S (P ∪ (Q ∪ R)))
      ((pinnedBlockHaar S P).prod ((pinnedBlockHaar S Q).prod (pinnedBlockHaar S R))) :=
    ((MeasurePreserving.id (pinnedBlockHaar S P)).prod h2).comp h1
  have heq : (splitPQR S hPQ hPR hQR : (↥(P ∪ (Q ∪ R)) → SU2Mat) → _) = e_ref := by
    funext u
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext e; rfl
    · funext e; rfl
    · funext e; rfl
  rw [heq]
  exact href

/-- Pointwise identity: patching `splitPQR.symm (x, y, z)` with `u_ext` equals
    `patchEdges S P Q R (extendExt S (P ∪ (Q ∪ R)) u_ext) x y z`. -/
lemma patchActiveExt_splitPQR_symm {P Q R : Finset S.Edge}
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (u_ext : {e : S.Edge // e ∉ P ∪ (Q ∪ R)} → SU2Mat)
    (p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat)) :
    patchActiveExt S (P ∪ (Q ∪ R)) ((splitPQR S hPQ hPR hQR).symm p) u_ext =
      patchEdges S P Q R (extendExt S (P ∪ (Q ∪ R)) u_ext) p.1 p.2.1 p.2.2 := by
  funext e
  rw [patchActiveExt_apply]
  unfold patchEdges extendExt splitPQR
  by_cases hP : e ∈ P
  · have hU : e ∈ P ∪ (Q ∪ R) := Finset.mem_union_left _ hP
    simp only [dif_pos hU, dif_pos hP]
    change (if hP' : e ∈ P then p.1 ⟨e, hP'⟩
      else if hQ' : e ∈ Q then p.2.1 ⟨e, hQ'⟩ else p.2.2 ⟨e, _⟩) = p.1 ⟨e, hP⟩
    rw [dif_pos hP]
  · by_cases hQ : e ∈ Q
    · have hU : e ∈ P ∪ (Q ∪ R) := Finset.mem_union_right _ (Finset.mem_union_left _ hQ)
      simp only [dif_pos hU, dif_neg hP, dif_pos hQ]
      change (if hP' : e ∈ P then p.1 ⟨e, hP'⟩
        else if hQ' : e ∈ Q then p.2.1 ⟨e, hQ'⟩ else p.2.2 ⟨e, _⟩) = p.2.1 ⟨e, hQ⟩
      rw [dif_neg hP, dif_pos hQ]
    · by_cases hR : e ∈ R
      · have hU : e ∈ P ∪ (Q ∪ R) := Finset.mem_union_right _ (Finset.mem_union_right _ hR)
        simp only [dif_pos hU, dif_neg hP, dif_neg hQ, dif_pos hR]
        change (if hP' : e ∈ P then p.1 ⟨e, hP'⟩
          else if hQ' : e ∈ Q then p.2.1 ⟨e, hQ'⟩ else p.2.2 ⟨e, _⟩) = p.2.2 ⟨e, hR⟩
        rw [dif_neg hP, dif_neg hQ]
      · have hU : e ∉ P ∪ (Q ∪ R) := by simp [hP, hQ, hR]
        simp only [dif_neg hU, dif_neg hP, dif_neg hQ, dif_neg hR]

/-- **Exact identification of the regular conditional law with `pinnedCentralSliceMeasure`:**
    For pairwise disjoint `P, Q, R : Finset S.Edge` and every exterior parameter
    `θ = (U_prev, U_next, u_ext)`, pushing the active-block regular conditional law
    `activeSliceMeasure S β (P ∪ (Q ∪ R)) θ` forward along `splitPQR` equals
    `pinnedCentralSliceMeasure S β P Q R θ.1 θ.2.1 (extendExt S (P ∪ (Q ∪ R)) θ.2.2)` identically. -/
theorem activeSliceMeasure_map_splitPQR_eq_pinnedCentralSliceMeasure
    {P Q R : Finset S.Edge}
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (θ : ThreeSliceExtParam S (P ∪ (Q ∪ R))) :
    (activeSliceMeasure S β (P ∪ (Q ∪ R)) θ).map (splitPQR S hPQ hPR hQR) =
      pinnedCentralSliceMeasure S β P Q R θ.1 θ.2.1
        (extendExt S (P ∪ (Q ∪ R)) θ.2.2) := by
  let e := splitPQR S hPQ hPR hQR
  have hmp := measurePreserving_splitPQR S hPQ hPR hQR
  let U_ext := extendExt S (P ∪ (Q ∪ R)) θ.2.2
  have hZ_eq : activeSliceZ S β (P ∪ (Q ∪ R)) θ =
      pinnedCentralSliceZ S β P Q R θ.1 θ.2.1 U_ext := by
    unfold activeSliceZ pinnedCentralSliceZ
    rw [← hmp.symm.integral_comp' (g := fun u_act =>
      pinnedCentralSliceWeight S β θ.1 θ.2.1 (patchActiveExt S (P ∪ (Q ∪ R)) u_act θ.2.2))]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [patchActiveExt_splitPQR_symm S hPQ hPR hQR θ.2.2 p]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply e.measurable hs]
  unfold activeSliceMeasure pinnedCentralSliceMeasure
  rw [withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
    ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
  refine lintegral_congr fun p => ?_
  have hmem : (splitPQR S hPQ hPR hQR).symm p ∈ e ⁻¹' s ↔ p ∈ s := by simp [e]
  by_cases hp : p ∈ s
  · have hp' : (splitPQR S hPQ hPR hQR).symm p ∈ e ⁻¹' s := hmem.mpr hp
    rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp,
      patchActiveExt_splitPQR_symm S hPQ hPR hQR θ.2.2 p, hZ_eq]
  · have hp' : (splitPQR S hPQ hPR hQR).symm p ∉ e ⁻¹' s := fun h => hp (hmem.mp h)
    rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]

/-- **Transferred `CondIndepL2` on the regular conditional law of `threeSliceLaw E`:**
    Under `NoStraddlingPlaq S P R`, the `(P, Q, R)`-coordinate pushforward of the regular
    conditional law `activeSliceMeasure S β (P ∪ (Q ∪ R)) θ` of `threeSliceLaw E` satisfies
    `CondIndepL2` between `P` and `R` given collar `Q`. -/
theorem threeSlice_regularCondLaw_condIndepL2
    {P Q R : Finset S.Edge}
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (hsep : NoStraddlingPlaq S P R)
    (θ : ThreeSliceExtParam S (P ∪ (Q ∪ R))) :
    CondIndepL2 ((activeSliceMeasure S β (P ∪ (Q ∪ R)) θ).map (splitPQR S hPQ hPR hQR))
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.1) inferInstance)
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.2.1) inferInstance)
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.2.2) inferInstance) := by
  rw [activeSliceMeasure_map_splitPQR_eq_pinnedCentralSliceMeasure S β hPQ hPR hQR θ]
  exact pinnedCentralSlice_condIndepL2 S β P Q R hsep θ.1 θ.2.1 (extendExt S (P ∪ (Q ∪ R)) θ.2.2)

/-- **Transferred HGR Relay on the regular conditional law of `threeSliceLaw E`:**
    Under `NoStraddlingPlaq S P R`, any HGR bounds `ε₁` on `(P, Q)` and `ε₂` on `(Q, R)` under
    the regular conditional law of `threeSliceLaw E` given `sliceExtSigma S (P ∪ (Q ∪ R))`
    yield `HGRLe` bound `ε₁ * ε₂` on `(P, R)`. -/
theorem threeSlice_regularCondLaw_hgrLe_relay
    {P Q R : Finset S.Edge}
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (hsep : NoStraddlingPlaq S P R)
    (θ : ThreeSliceExtParam S (P ∪ (Q ∪ R)))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hPQ_hgr : HGRLe ((activeSliceMeasure S β (P ∪ (Q ∪ R)) θ).map (splitPQR S hPQ hPR hQR))
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.1) inferInstance)
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.2.1) inferInstance)
      ε₁)
    (hQR_hgr : HGRLe ((activeSliceMeasure S β (P ∪ (Q ∪ R)) θ).map (splitPQR S hPQ hPR hQR))
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.2.1) inferInstance)
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.2.2) inferInstance)
      ε₂) :
    HGRLe ((activeSliceMeasure S β (P ∪ (Q ∪ R)) θ).map (splitPQR S hPQ hPR hQR))
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.1) inferInstance)
      (MeasurableSpace.comap (fun p : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => p.2.2) inferInstance)
      (ε₁ * ε₂) := by
  rw [activeSliceMeasure_map_splitPQR_eq_pinnedCentralSliceMeasure S β hPQ hPR hQR θ] at hPQ_hgr hQR_hgr ⊢
  exact pinnedCentralSlice_hgrLe_relay S β P Q R hsep θ.1 θ.2.1
    (extendExt S (P ∪ (Q ∪ R)) θ.2.2) hε₁ hε₂ hPQ_hgr hQR_hgr

/-- **Literal `exteriorSigma L B m s` HGR Relay Transfer:**
    Whenever `activeBlockEdges L B m s = P ∪ (Q ∪ R)` for pairwise disjoint `P, Q, R` with
    `NoStraddlingPlaq (spatialTorus3D L) P R`, the regular conditional law of `threeSliceLaw E`
    given `exteriorSigma L B m s` satisfies `HGRLe` relay `ε₁ * ε₂` across the collar `Q`. -/
theorem exteriorSigma_regularCondLaw_hgrLe_relay
    {L B m : ℕ} [NeZero L] (s : ShiftClass)
    {P Q R : Finset (spatialTorus3D L).Edge}
    (hA : activeBlockEdges L B m s = P ∪ (Q ∪ R))
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (hsep : NoStraddlingPlaq (spatialTorus3D L) P R)
    (p : ThreeSliceConfig (spatialTorus3D L))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hPQ_hgr : HGRLe
      ((activeSliceMeasure (spatialTorus3D L) β (P ∪ (Q ∪ R))
        (hA ▸ exteriorProj L B m s p)).map (splitPQR (spatialTorus3D L) hPQ hPR hQR))
      (MeasurableSpace.comap (fun q : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => q.1) inferInstance)
      (MeasurableSpace.comap (fun q : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => q.2.1) inferInstance)
      ε₁)
    (hQR_hgr : HGRLe
      ((activeSliceMeasure (spatialTorus3D L) β (P ∪ (Q ∪ R))
        (hA ▸ exteriorProj L B m s p)).map (splitPQR (spatialTorus3D L) hPQ hPR hQR))
      (MeasurableSpace.comap (fun q : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => q.2.1) inferInstance)
      (MeasurableSpace.comap (fun q : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => q.2.2) inferInstance)
      ε₂) :
    HGRLe
      ((activeSliceMeasure (spatialTorus3D L) β (P ∪ (Q ∪ R))
        (hA ▸ exteriorProj L B m s p)).map (splitPQR (spatialTorus3D L) hPQ hPR hQR))
      (MeasurableSpace.comap (fun q : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => q.1) inferInstance)
      (MeasurableSpace.comap (fun q : (P → SU2Mat) × (Q → SU2Mat) × (R → SU2Mat) => q.2.2) inferInstance)
      (ε₁ * ε₂) :=
  threeSlice_regularCondLaw_hgrLe_relay (spatialTorus3D L) β hPQ hPR hQR hsep
    (hA ▸ exteriorProj L B m s p) hε₁ hε₂ hPQ_hgr hQR_hgr

end PinnedMeasureTransfer

end

-- Explicit axiom verification on all headline theorems
#print axioms threeSliceDensity_eq_doob_product
#print axioms threeSliceLaw_eq_withDensity_haar
#print axioms integral_threeSliceLaw_eq_haar
#print axioms measurePreserving_activeExtEquiv
#print axioms measurePreserving_threeSliceSplitEquiv
#print axioms measurable_integral_pinnedThreeSliceMeasure
#print axioms threeSliceLaw_disintegration_testing
#print axioms condExp_threeSliceLaw_eq_pinned_ae
#print axioms threeSliceLaw_exteriorSigma_disintegration_testing
#print axioms condExp_threeSliceLaw_exteriorSigma_eq_pinned_ae
#print axioms activeSliceMeasure_map_splitPQR_eq_pinnedCentralSliceMeasure
#print axioms threeSlice_regularCondLaw_condIndepL2
#print axioms threeSlice_regularCondLaw_hgrLe_relay
#print axioms exteriorSigma_regularCondLaw_hgrLe_relay

end MathIR.YM.SU2ThreeSlicePinnedDisintegration
