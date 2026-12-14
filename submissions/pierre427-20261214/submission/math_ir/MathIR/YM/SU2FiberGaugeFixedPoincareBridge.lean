/-
  Axial gauge fixing of the straight-link Wilson vacuum fibre.

  For β ≥ 0 the principal eigenfunction is gauge invariant. Gauge
  transformations fixed at coarse sites preserve the coarse links.
  The Haar-preserving axial change of variables splits off the tree
  coordinates and keeps every coarse skeleton path fixed by W. For
  bounded gauge-invariant observables, integrating out the tree gives
  the same expectation and variance on the reduced vacuum fibre.

  The reduced coordinates have single-link support and a finite-scale
  coordinate Poincaré estimate with constant exp(48 |β| (b₁³ - 1) L'³).
  The resulting conditional variances use the reduced coordinates.
  Relating these updates to the original random scan and to physical
  Wilson dissipation requires separate comparisons. A bound on the
  weighted exceptional variance remains an input.

  The existing collar certificate diverges at fixed physical block
  width under the stated logarithmic coupling and threshold hypotheses.
-/

import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.SU2VolumeUniformLocalDoobEscapeBridge
import MathIR.YM.SU2MultiscaleSpectralAssemblyBridge
import MathIR.YM.SU2WilsonNestedBlockingInstantiationBridge
import MathIR.YM.SU2FirstScaleIncrementCoercivityBridge
import MathIR.YM.SU2StraightLinkFiberDisintegrationBridge
import MathIR.YM.SU2StraightLinkFiberDirichletBridge
import MathIR.YM.SU2PinnedSpatialLowerComparatorBridge
import MathIR.YM.BalabanCollarEtaColScalingBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter ProbabilityTheory
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.FullSliceHeatBathComparator
open MathIR.YM.SU2VolumeUniformLocalDoobEscape
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2FirstScaleIncrementCoercivity
open MathIR.YM.SU2StraightLinkFiberDisintegration
open MathIR.YM.SU2StraightLinkFiberDirichlet
open MathIR.YM.SU2PinnedSliceHGRRelay
open MathIR.YM.SU2ThreeSliceTemporalComparator
open MathIR.YM.SU2PinnedSpatialLowerComparator
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanCollarEtaColScaling

namespace MathIR.YM.SU2FiberGaugeFixedPoincare

noncomputable section

-- ============================================================================
-- Section 1: Exact Pointwise Gauge Invariance of `E.ψ0` & `FiberGauge`
-- ============================================================================

section Psi0GaugeInvariance

/-- Pointwise inverse of a spatial gauge transformation. -/
def gaugeInv {S : SpatialSlice} (g : GaugeGroup S) : GaugeGroup S :=
  fun x => (g x)⁻¹

lemma gaugeAct_gaugeInv_cancel {S : SpatialSlice} (g : GaugeGroup S) (U : SpatialConfig S) :
    gaugeAct S g (gaugeAct S (gaugeInv g) U) = U := by
  funext e
  simp [gaugeAct, gaugeInv, mul_assoc]

lemma gaugeAct_inv_cancel_left {S : SpatialSlice} (g : GaugeGroup S) (U : SpatialConfig S) :
    gaugeAct S (gaugeInv g) (gaugeAct S g U) = U := by
  funext e
  simp [gaugeAct, gaugeInv, mul_assoc]

/-- **Exact Pointwise Gauge Invariance of `E.ψ0`:**
    For any `S : SpatialSlice`, `β ≥ 0`, `E : PrincipalEigenpair S β`, and any local spatial
    gauge transformation `g : GaugeGroup S`, `E.ψ0 (gaugeAct S g U) = E.ψ0 U` for EVERY `U`.
    Proved unconditionally from `wilsonTransferKernel_gauge_invariant`, `measurePreserving_gaugeAct`,
    and Doeblin fixed-point uniqueness of `doobMarkovOp E`. -/
theorem principalEigenpair_psi0_gauge_invariant {S : SpatialSlice} {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (g : GaugeGroup S) (U : SpatialConfig S) :
    E.ψ0 (gaugeAct S g U) = E.ψ0 U := by
  let ψ_g : BoundedMeasurableObs (SpatialConfig S) :=
    { toFun := fun V => E.ψ0 (gaugeAct S g V)
      measurable' := E.ψ0.measurable'.comp (measurable_gaugeAct S g)
      bounded' := by
        obtain ⟨M, hM⟩ := E.ψ0.bounded'
        exact ⟨M, fun V => hM _⟩ }
  -- Step 1: `transferOp S β ψ_g = E.r0 • ψ_g` pointwise.
  have heigen_g : ∀ V, transferOp S β ψ_g V = E.r0 * ψ_g V := by
    intro V
    unfold transferOp kernelOp
    change ∫ W, wilsonTransferKernel S β V W * E.ψ0 (gaugeAct S g W) ∂(sliceHaar S) =
      E.r0 * E.ψ0 (gaugeAct S g V)
    have hmp := measurePreserving_gaugeAct S g
    have hchg : ∫ W, wilsonTransferKernel S β V W * E.ψ0 (gaugeAct S g W) ∂(sliceHaar S) =
        ∫ W', wilsonTransferKernel S β (gaugeAct S g V) W' * E.ψ0 W' ∂(sliceHaar S) := by
      have h1 : ∀ W, wilsonTransferKernel S β V W * E.ψ0 (gaugeAct S g W) =
          wilsonTransferKernel S β (gaugeAct S g V) (gaugeAct S g W) * E.ψ0 (gaugeAct S g W) := by
        intro W
        rw [wilsonTransferKernel_gauge_invariant S β g V W]
      simp_rw [h1]
      have hm_int : Measurable (fun W' : SpatialConfig S =>
          wilsonTransferKernel S β (gaugeAct S g V) W' * E.ψ0 W') :=
        ((continuous_wilsonTransferKernel S β).comp (continuous_const.prodMk continuous_id)).measurable.mul
          E.ψ0.measurable'
      rw [← integral_map (measurable_gaugeAct S g).aemeasurable hm_int.aestronglyMeasurable,
        hmp.map_eq]
    rw [hchg]
    exact congrArg (fun (obs : BoundedMeasurableObs (SpatialConfig S)) => obs (gaugeAct S g V)) E.eigen
  -- Step 2: `h(V) := ψ_g(V) / E.ψ0(V)` is a pointwise fixed point of `doobMarkovOp E`.
  let h : BoundedMeasurableObs (SpatialConfig S) :=
    { toFun := fun V => ψ_g V / E.ψ0 V
      measurable' := ψ_g.measurable'.div E.ψ0.measurable'
      bounded' := by
        obtain ⟨M, hM⟩ := E.ψ0.bounded'
        refine ⟨M / E.m_ψ, fun V => ?_⟩
        rw [abs_div, abs_of_pos (E.ψ0_pos V)]
        exact div_le_div₀ (le_trans (abs_nonneg _) (hM (gaugeAct S g V)))
          (hM (gaugeAct S g V)) E.m_ψ_pos (E.ψ0_lower V) }
  have hh_apply : ∀ W, h W = ψ_g W / E.ψ0 W := fun _ => rfl
  have hfix : ∀ V, doobMarkovOp E h V = h V := by
    intro V
    rw [doobMarkovOp_eq_kernelOp]
    change ∫ W, (wilsonTransferKernel S β V W / (E.r0 * E.ψ0 V * E.ψ0 W)) * h W
        ∂(groundStateMeasure E) = h V
    have hdens : ∫ W, (wilsonTransferKernel S β V W / (E.r0 * E.ψ0 V * E.ψ0 W)) * h W
          ∂(groundStateMeasure E) =
        ∫ W, (E.ψ0 W) ^ 2 * ((wilsonTransferKernel S β V W / (E.r0 * E.ψ0 V * E.ψ0 W)) * h W)
          ∂(sliceHaar S) := by
      unfold groundStateMeasure
      rw [integral_withDensity_eq_integral_toReal_smul
        (show Measurable (fun U => ENNReal.ofReal ((E.ψ0 U) ^ 2)) from
          (E.ψ0.measurable'.pow_const 2).ennreal_ofReal)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun W => ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
    rw [hdens]
    have hsimp2 : (fun W => (E.ψ0 W) ^ 2 * ((wilsonTransferKernel S β V W / (E.r0 * E.ψ0 V * E.ψ0 W)) * h W)) =
        fun W => (E.r0 * E.ψ0 V)⁻¹ * (wilsonTransferKernel S β V W * ψ_g W) := by
      funext W
      rw [hh_apply W]
      have hpos : E.ψ0 W ≠ 0 := (E.ψ0_pos W).ne'
      have hr0 : E.r0 ≠ 0 := E.r0_pos.ne'
      have hV : E.ψ0 V ≠ 0 := (E.ψ0_pos V).ne'
      field_simp
    rw [hsimp2, integral_const_mul]
    have hT : ∫ W, wilsonTransferKernel S β V W * ψ_g W ∂(sliceHaar S) = E.r0 * ψ_g V := heigen_g V
    rw [hT, hh_apply V]
    have hr0 : E.r0 ≠ 0 := E.r0_pos.ne'
    have hV : E.ψ0 V ≠ 0 := (E.ψ0_pos V).ne'
    field_simp
  -- Step 3: By Doeblin contraction, `h - c` has `L²(groundStateMeasure E)` norm 0, so `h =ᵐ c`.
  let c : ℝ := ∫ W, h W ∂(groundStateMeasure E)
  let hc_obs : BoundedMeasurableObs (SpatialConfig S) :=
    h - c • (1 : BoundedMeasurableObs (SpatialConfig S))
  have hc_obs_apply : ∀ W, hc_obs W = h W - c := fun W => by
    change h W - c * 1 = h W - c; ring
  have hvac : IsVacOrthoObs (groundStateMeasure E) hc_obs := by
    unfold IsVacOrthoObs
    have hpt : (fun W => hc_obs W) = fun W => h W - c := funext hc_obs_apply
    rw [hpt]
    have hint : Integrable (fun W => h W) (groundStateMeasure E) :=
      (memLp_boundedObs (μ := groundStateMeasure E) h).integrable one_le_two
    rw [integral_sub hint (integrable_const c), integral_const, probReal_univ, one_smul, sub_self]
  have hfix_c : doobMarkovOp E hc_obs = hc_obs := by
    ext V
    have hlin : doobMarkovOp E hc_obs =
        doobMarkovOp E h - doobMarkovOp E (c • (1 : BoundedMeasurableObs (SpatialConfig S))) :=
      map_sub (doobMarkovOp E) h (c • (1 : BoundedMeasurableObs (SpatialConfig S)))
    have hconst : doobMarkovOp E (c • (1 : BoundedMeasurableObs (SpatialConfig S))) =
        c • (1 : BoundedMeasurableObs (SpatialConfig S)) := by
      rw [map_smul, doobMarkovOp_one]
    rw [hlin, hconst]
    change doobMarkovOp E h V - c * 1 = h V - c * 1
    rw [hfix V]
  obtain ⟨hε_pos, _, hgap⟩ := doobMarkovOp_finite_volume_doeblin_gap hβ E
  have hcontr := hgap hc_obs hvac
  rw [hfix_c] at hcontr
  have hnorm_zero : l2Norm (groundStateMeasure E) hc_obs = 0 := by
    have hnn : 0 ≤ l2Norm (groundStateMeasure E) hc_obs := Real.sqrt_nonneg _
    nlinarith
  have hsq_zero : ∫ W, (hc_obs W) ^ 2 ∂(groundStateMeasure E) = 0 := by
    have h1 : Real.sqrt (∫ W, (hc_obs W) ^ 2 ∂(groundStateMeasure E)) = 0 := hnorm_zero
    have hnn : 0 ≤ ∫ W, (hc_obs W) ^ 2 ∂(groundStateMeasure E) := integral_nonneg fun _ => sq_nonneg _
    have hsq := congrArg (fun x => x ^ 2) h1
    rw [Real.sq_sqrt hnn] at hsq
    simpa using hsq
  have hae_eq : h =ᵐ[groundStateMeasure E] fun _ => c := by
    have hint_sq : Integrable (fun W => (hc_obs W) ^ 2) (groundStateMeasure E) :=
      (memLp_boundedObs (μ := groundStateMeasure E) hc_obs).integrable_sq
    have hzero_ae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).mp hsq_zero
    filter_upwards [hzero_ae] with W hW
    have hW' : (h W - c) ^ 2 = 0 := by simpa [hc_obs_apply W] using hW
    have hsub : h W - c = 0 := sq_eq_zero_iff.mp hW'
    linarith
  -- Step 4: Apply `h V = (doobMarkovOp E h) V` to upgrade a.e. equality to EVERYWHERE equality!
  have hall : ∀ V, h V = c := by
    intro V
    rw [← hfix V, doobMarkovOp_eq_kernelOp]
    change ∫ W, doobKernel E V W * h W ∂(groundStateMeasure E) = c
    have hcongr : ∫ W, doobKernel E V W * h W ∂(groundStateMeasure E) =
        ∫ W, doobKernel E V W * c ∂(groundStateMeasure E) := by
      refine integral_congr_ae ?_
      filter_upwards [hae_eq] with W hW
      rw [hW]
    rw [hcongr, integral_mul_const]
    have hrow : ∫ W, doobKernel E V W ∂(groundStateMeasure E) = 1 := by
      have h1 : ∫ W, doobKernel E V W * (1 : BoundedMeasurableObs (SpatialConfig S)) W
          ∂(groundStateMeasure E) = 1 := by
        change (kernelOp (groundStateMeasure E) (doobKernelBM E) 1) V = 1
        rw [← doobMarkovOp_eq_kernelOp]
        exact congrArg (fun (obs : BoundedMeasurableObs (SpatialConfig S)) => obs V) (doobMarkovOp_one E)
      simpa using h1
    rw [hrow, one_mul]
  -- Step 5: `c = 1` from `l2NormSq (sliceHaar S) ψ_g = 1` and `c > 0`.
  have hψ_scale : ∀ V, E.ψ0 (gaugeAct S g V) = c * E.ψ0 V := by
    intro V
    have hV := hall V
    dsimp only [h, ψ_g] at hV
    exact (div_eq_iff (E.ψ0_pos V).ne').mp hV
  have hc_pos : 0 < c := by
    have h1 := hψ_scale U
    have h2 : 0 < E.ψ0 (gaugeAct S g U) := E.ψ0_pos _
    have h3 : 0 < E.ψ0 U := E.ψ0_pos _
    nlinarith
  have hnorm_g : l2NormSq (sliceHaar S) ψ_g = 1 := by
    unfold l2NormSq
    have hmp := measurePreserving_gaugeAct S g
    change ∫ V, (E.ψ0 (gaugeAct S g V)) ^ 2 ∂(sliceHaar S) = 1
    have hsq_m : Measurable (fun V : SpatialConfig S => (E.ψ0 V) ^ 2) :=
      E.ψ0.measurable'.pow_const 2
    rw [← integral_map (measurable_gaugeAct S g).aemeasurable hsq_m.aestronglyMeasurable, hmp.map_eq]
    exact E.norm_sq_eq_one
  have hc_sq : c ^ 2 = 1 := by
    have h1 : l2NormSq (sliceHaar S) ψ_g = c ^ 2 * l2NormSq (sliceHaar S) E.ψ0 := by
      unfold l2NormSq
      have hpt : (fun V => (ψ_g V) ^ 2) = fun V => c ^ 2 * (E.ψ0 V) ^ 2 := by
        funext V
        change (E.ψ0 (gaugeAct S g V)) ^ 2 = c ^ 2 * (E.ψ0 V) ^ 2
        rw [hψ_scale V]; ring
      rw [hpt, integral_const_mul]
    rw [hnorm_g, E.norm_sq_eq_one, mul_one] at h1
    exact h1.symm
  have hc_one : c = 1 := by nlinarith
  rw [hψ_scale U, hc_one, one_mul]

end Psi0GaugeInvariance

-- ============================================================================
-- Section 2: Fiber-Preserving Gauge Group `FiberGauge` & Exact `Φ₁`-Invariance
-- ============================================================================

section FiberGaugeGroup

variable (b₁ L' : ℕ) [NeZero b₁] [NeZero L']

/-- The fiber-preserving fine gauge subgroup `G_fiber`: local fine gauge transformations
    equal to `1` at every coarse site `scaleSite b₁ L' X`. -/
def FiberGauge : Type :=
  {g : GaugeGroup (spatialTorus3D (b₁ * L')) //
    ∀ X : (spatialTorus3D L').Site, g (scaleSite b₁ L' X) = 1}

lemma segProd_gaugeAct (g : GaugeGroup (spatialTorus3D (b₁ * L')))
    (U : SpatialConfig (spatialTorus3D (b₁ * L')))
    (p : (spatialTorus3D (b₁ * L')).Site) (d : Fin 3) (n : ℕ) :
    segProd (gaugeAct (spatialTorus3D (b₁ * L')) g U) p d n =
      g p * segProd U p d n * (g (shiftSite p d n))⁻¹ := by
  induction n with
  | zero =>
      fin_cases d <;> simp [segProd, shiftSite]
  | succ n ih =>
      simp only [segProd]
      rw [ih]
      have hdst : (spatialTorus3D (b₁ * L')).dst (shiftSite p d n, d) = shiftSite p d (n + 1) := by
        rcases p with ⟨x, y, z⟩
        have hadd : ∀ a : Fin (b₁ * L'),
            a + Fin.ofNat (b₁ * L') n + 1 = a + Fin.ofNat (b₁ * L') (n + 1) := by
          intro a
          apply Fin.ext
          simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one']
          rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
          have h2 : (n % (b₁ * L') + 1) % (b₁ * L') = (n + 1) % (b₁ * L') := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          calc (a.val + (n % (b₁ * L') + 1)) % (b₁ * L')
              = (a.val % (b₁ * L') + (n % (b₁ * L') + 1) % (b₁ * L')) % (b₁ * L') := Nat.add_mod _ _ _
            _ = (a.val % (b₁ * L') + (n + 1) % (b₁ * L')) % (b₁ * L') := by rw [h2]
            _ = (a.val + (n + 1)) % (b₁ * L') := (Nat.add_mod _ _ _).symm
            _ = (a.val + (n + 1) % (b₁ * L')) % (b₁ * L') := by
                  rw [Nat.add_mod, ← Nat.mod_mod (n + 1) (b₁ * L'), ← Nat.add_mod, Nat.mod_mod]
        fin_cases d
        · simp only [spatialTorus3D, shiftSite]; rw [hadd]
        · simp only [spatialTorus3D, shiftSite]; rw [hadd]
        · simp only [spatialTorus3D, shiftSite]; rw [hadd]
      have hsrc : (spatialTorus3D (b₁ * L')).src (shiftSite p d n, d) = shiftSite p d n := rfl
      unfold gaugeAct
      rw [hsrc, hdst]
      simp [mul_assoc]

lemma shiftSite_scaleSite_eq_scaleSite_dst (e_c : (spatialTorus3D L').Edge) :
    shiftSite (scaleSite b₁ L' e_c.1) e_c.2 b₁ =
      scaleSite b₁ L' ((spatialTorus3D L').dst e_c) := by
  rcases e_c with ⟨⟨X, Y, Z⟩, d⟩
  have hcoord : ∀ a : Fin L',
      scaleCoord b₁ L' a + Fin.ofNat (b₁ * L') b₁ = scaleCoord b₁ L' (a + 1) := by
    intro a
    apply Fin.ext
    have hb : 0 < b₁ := Nat.pos_of_ne_zero (NeZero.ne b₁)
    simp only [Fin.val_add, scaleCoord, Fin.val_ofNat, Fin.val_one']
    have h1 : (b₁ * a.val % (b₁ * L') + b₁ % (b₁ * L')) % (b₁ * L') =
        (b₁ * (a.val + 1)) % (b₁ * L') := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, mul_add, mul_one]
    have h2 : (b₁ * (a.val + 1)) % (b₁ * L') = b₁ * ((a.val + 1) % L') :=
      Nat.mul_mod_mul_left b₁ (a.val + 1) L'
    have h3 : (a.val + 1 % L') % L' = (a.val + 1) % L' := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h4 : b₁ * a.val < b₁ * L' := Nat.mul_lt_mul_of_pos_left a.isLt hb
    rw [← Nat.mod_eq_of_lt h4]
    exact h1.trans (h2.trans (by rw [← h3]))
  fin_cases d
  · simp only [spatialTorus3D, shiftSite, scaleSite]; rw [hcoord]
  · simp only [spatialTorus3D, shiftSite, scaleSite]; rw [hcoord]
  · simp only [spatialTorus3D, shiftSite, scaleSite]; rw [hcoord]

/-- **Exact `FiberGauge`-Invariance of `spatialBlockMap b₁ L'`:**
    Every `g ∈ FiberGauge b₁ L'` preserves the coarse field `Φ₁(U)` identically! -/
theorem spatialBlockMap_fiberGaugeAct (g : FiberGauge b₁ L')
    (U : SpatialConfig (spatialTorus3D (b₁ * L'))) :
    spatialBlockMap b₁ L' (gaugeAct (spatialTorus3D (b₁ * L')) g.1 U) =
      spatialBlockMap b₁ L' U := by
  funext e_c
  unfold spatialBlockMap
  rw [segProd_gaugeAct b₁ L' g.1 U (scaleSite b₁ L' e_c.1) e_c.2 b₁,
    shiftSite_scaleSite_eq_scaleSite_dst b₁ L' e_c,
    g.2 e_c.1, g.2 ((spatialTorus3D L').dst e_c)]
  simp

end FiberGaugeGroup

-- ============================================================================
-- Section 3: Intra-Block Axial Gauge Tree `T_fib` & Closed-Form Holonomy
-- ============================================================================

section FiberAxialTree

variable (b₁ L' : ℕ) [NeZero b₁] [NeZero L']

/-- Intra-block axial gauge tree predicate on fine edges of `spatialTorus3D (b₁ * L')`:
    - `x`-direction (`d = 0`): `x % b₁ < b₁ - 1 ∧ y % b₁ = 0 ∧ z % b₁ = 0`
    - `y`-direction (`d = 1`): `y % b₁ < b₁ - 1 ∧ z % b₁ = 0`
    - `z`-direction (`d = 2`): `z % b₁ < b₁ - 1`
    All `(b₁³ - 1) * L'³` such edges are strictly nonclosing (`FreeEdge b₁ L'`) and form
    a spanning tree inside each `b₁³` block rooted at its coarse corner `scaleSite b₁ L' X`. -/
def isFiberAxialTreeEdge (e : (spatialTorus3D (b₁ * L')).Edge) : Prop :=
  match e.2 with
  | ⟨0, _⟩ => e.1.1.val % b₁ < b₁ - 1 ∧ e.1.2.1.val % b₁ = 0 ∧ e.1.2.2.val % b₁ = 0
  | ⟨1, _⟩ => e.1.2.1.val % b₁ < b₁ - 1 ∧ e.1.2.2.val % b₁ = 0
  | ⟨2, _⟩ => e.1.2.2.val % b₁ < b₁ - 1

instance decidable_isFiberAxialTreeEdge (e : (spatialTorus3D (b₁ * L')).Edge) :
    Decidable (isFiberAxialTreeEdge b₁ L' e) := by
  unfold isFiberAxialTreeEdge
  match e.2 with
  | ⟨0, _⟩ => infer_instance
  | ⟨1, _⟩ => infer_instance
  | ⟨2, _⟩ => infer_instance

/-- Every intra-block axial tree edge is strictly nonclosing (`∉ closingEdges b₁ L'`). -/
lemma isFiberAxialTreeEdge_not_mem_closingEdges {e : (spatialTorus3D (b₁ * L')).Edge}
    (ht : isFiberAxialTreeEdge b₁ L' e) :
    e ∉ closingEdges b₁ L' := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨e_c, _, rfl⟩
  have hb : 0 < b₁ := Nat.pos_of_ne_zero (NeZero.ne b₁)
  have hb1 : b₁ - 1 < b₁ := Nat.sub_lt hb one_pos
  rcases e_c with ⟨⟨X, Y, Z⟩, d⟩
  fin_cases d
  · simp only [closingEdge, shiftSite, scaleSite, isFiberAxialTreeEdge] at ht
    have hv := scaleCoord_val_add_lt b₁ L' X hb1
    rw [hv, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1] at ht
    omega
  · simp only [closingEdge, shiftSite, scaleSite, isFiberAxialTreeEdge] at ht
    have hv := scaleCoord_val_add_lt b₁ L' Y hb1
    rw [hv, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1] at ht
    omega
  · simp only [closingEdge, shiftSite, scaleSite, isFiberAxialTreeEdge] at ht
    have hv := scaleCoord_val_add_lt b₁ L' Z hb1
    rw [hv, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1] at ht
    omega

/-- The finset of intra-block axial tree free edges. -/
def fiberAxialTreeEdges : Finset (FreeEdge b₁ L') :=
  Finset.univ.filter fun e_f => isFiberAxialTreeEdge b₁ L' e_f.val

/-- Subtype of axial-tree free edges (`e_f ∈ fiberAxialTreeEdges b₁ L'`). -/
abbrev TreeFreeEdge : Type := {e_f : FreeEdge b₁ L' // e_f ∈ fiberAxialTreeEdges b₁ L'}

/-- Subtype of physical transverse free edges (`e_f ∉ fiberAxialTreeEdges b₁ L'`). -/
abbrev PhysFreeEdge : Type := {e_f : FreeEdge b₁ L' // e_f ∉ fiberAxialTreeEdges b₁ L'}

/-- Configuration space of the axial-tree free links. -/
abbrev TreeFreeConfig : Type := TreeFreeEdge b₁ L' → SU2Mat

/-- Configuration space of the physical transverse free links. -/
abbrev PhysFreeConfig : Type := PhysFreeEdge b₁ L' → SU2Mat

/-- Product Haar probability measure on axial-tree free links. -/
def treeFreeHaar : Measure (TreeFreeConfig b₁ L') :=
  Measure.pi (fun _ : TreeFreeEdge b₁ L' => su2Haar)

/-- Product Haar probability measure on physical transverse free links. -/
def physFreeHaar : Measure (PhysFreeConfig b₁ L') :=
  Measure.pi (fun _ : PhysFreeEdge b₁ L' => su2Haar)

instance isProbabilityMeasure_treeFreeHaar : IsProbabilityMeasure (treeFreeHaar b₁ L') := by
  unfold treeFreeHaar; infer_instance

instance isProbabilityMeasure_physFreeHaar : IsProbabilityMeasure (physFreeHaar b₁ L') := by
  unfold physFreeHaar; infer_instance

/-- Every skeleton prefix link `(shiftSite (scaleSite e_c.1) e_c.2 j, e_c.2)` (`j < b₁ - 1`)
    lies in `fiberAxialTreeEdges b₁ L'`. -/
lemma prefixStep_mem_fiberAxialTreeEdges (e_c : (spatialTorus3D L').Edge) {j : ℕ}
    (hj : j < b₁ - 1) :
    (⟨(shiftSite (scaleSite b₁ L' e_c.1) e_c.2 j, e_c.2),
        step_lt_not_mem_closingEdges b₁ L' e_c hj⟩ : FreeEdge b₁ L') ∈
      fiberAxialTreeEdges b₁ L' := by
  have hb : 0 < b₁ := Nat.pos_of_ne_zero (NeZero.ne b₁)
  have hj_lt : j < b₁ := lt_trans hj (Nat.sub_lt hb one_pos)
  have hsc : ∀ a : Fin L', (scaleCoord b₁ L' a).val % b₁ = 0 := by
    intro a
    have hv : (scaleCoord b₁ L' a).val = b₁ * a.val := by
      simpa using scaleCoord_val_add_lt b₁ L' a hb
    rw [hv, Nat.mul_mod_right]
  simp only [fiberAxialTreeEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases e_c with ⟨⟨X, Y, Z⟩, d⟩
  fin_cases d
  · simp only [isFiberAxialTreeEdge, shiftSite, scaleSite]
    rw [scaleCoord_val_add_lt b₁ L' X hj_lt, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
    exact ⟨hj, hsc Y, hsc Z⟩
  · simp only [isFiberAxialTreeEdge, shiftSite, scaleSite]
    rw [scaleCoord_val_add_lt b₁ L' Y hj_lt, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
    exact ⟨hj, hsc Z⟩
  · simp only [isFiberAxialTreeEdge, shiftSite, scaleSite]
    rw [scaleCoord_val_add_lt b₁ L' Z hj_lt, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
    exact hj

/-- **Exact Cardinality of the Fiber Axial Tree (`(b₁³ - 1) * L'³`):** -/
theorem fiberAxialTreeEdges_card :
    (fiberAxialTreeEdges b₁ L').card = (b₁ ^ 3 - 1) * L' ^ 3 := by
  have hb : 0 < b₁ := Nat.pos_of_ne_zero (NeZero.ne b₁)
  have hL' : 0 < L' := Nat.pos_of_ne_zero (NeZero.ne L')
  -- Bijection between `fiberAxialTreeEdges` and fine edges satisfying `isFiberAxialTreeEdge`,
  -- which splits by `d ∈ Fin 3` into sizes `(b₁-1)*L'³`, `b₁*(b₁-1)*L'³`, `b₁²*(b₁-1)*L'³`.
  let fineTree : Finset (spatialTorus3D (b₁ * L')).Edge :=
    Finset.univ.filter (isFiberAxialTreeEdge b₁ L')
  have hcard_eq : (fiberAxialTreeEdges b₁ L').card = fineTree.card := by
    refine Finset.card_bij (fun e_f _ => e_f.val) ?_ ?_ ?_
    · intro e_f he_f
      simp only [fiberAxialTreeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he_f
      simp only [fineTree, Finset.mem_filter, Finset.mem_univ, true_and]
      exact he_f
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro e he
      simp only [fineTree, Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine ⟨⟨e, isFiberAxialTreeEdge_not_mem_closingEdges b₁ L' he⟩, ?_, rfl⟩
      simp only [fiberAxialTreeEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact he
  rw [hcard_eq]
  -- Count `x : Fin (b₁ * L')` with `x.val % b₁ < b₁ - 1` and `x.val % b₁ = 0`.
  have hcard_lt : (Finset.univ.filter fun x : Fin (b₁ * L') => x.val % b₁ < b₁ - 1).card =
      (b₁ - 1) * L' := by
    let f : Fin (b₁ - 1) × Fin L' → Fin (b₁ * L') := fun p =>
      ⟨b₁ * p.2.val + p.1.val, by
        have h1 : b₁ * p.2.val + p.1.val < b₁ * (p.2.val + 1) := by
          have : p.1.val < b₁ := lt_trans p.1.isLt (Nat.sub_lt hb one_pos)
          nlinarith
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left b₁ p.2.isLt)⟩
    have hbij : (Finset.univ.filter fun x : Fin (b₁ * L') => x.val % b₁ < b₁ - 1).card =
        (Finset.univ : Finset (Fin (b₁ - 1) × Fin L')).card := by
      refine (Finset.card_bij (fun p _ => f p) ?_ ?_ ?_).symm
      · intro p _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_trans p.1.isLt (Nat.sub_lt hb one_pos))]
        exact p.1.isLt
      · intro p _ q _ hpq
        have hv : b₁ * p.2.val + p.1.val = b₁ * q.2.val + q.1.val := congrArg Fin.val hpq
        have hmod := congrArg (· % b₁) hv
        rw [Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (lt_trans p.1.isLt (Nat.sub_lt hb one_pos)),
          Nat.mod_eq_of_lt (lt_trans q.1.isLt (Nat.sub_lt hb one_pos))] at hmod
        have hdiv : p.2.val = q.2.val := Nat.eq_of_mul_eq_mul_left hb (by omega)
        exact Prod.ext (Fin.ext hmod) (Fin.ext hdiv)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨(⟨x.val % b₁, hx⟩, ⟨x.val / b₁, Nat.div_lt_of_lt_mul (by linarith [mul_comm b₁ L', x.isLt])⟩),
          Finset.mem_univ _, ?_⟩
        apply Fin.ext
        simp only [f]
        exact Nat.div_add_mod x.val b₁
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcard_zero : (Finset.univ.filter fun x : Fin (b₁ * L') => x.val % b₁ = 0).card = L' := by
    have hbij : (Finset.univ.filter fun x : Fin (b₁ * L') => x.val % b₁ = 0).card =
        (Finset.univ : Finset (Fin L')).card := by
      refine (Finset.card_bij (fun q _ => scaleCoord b₁ L' q) ?_ ?_ ?_).symm
      · intro q _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hv : (scaleCoord b₁ L' q).val = b₁ * q.val := by
          simpa using scaleCoord_val_add_lt b₁ L' q hb
        rw [hv, Nat.mul_mod_right]
      · intro q₁ _ q₂ _ hq
        have hv1 : (scaleCoord b₁ L' q₁).val = b₁ * q₁.val := by
          simpa using scaleCoord_val_add_lt b₁ L' q₁ hb
        have hv2 : (scaleCoord b₁ L' q₂).val = b₁ * q₂.val := by
          simpa using scaleCoord_val_add_lt b₁ L' q₂ hb
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hb (by linarith [congrArg Fin.val hq]))
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hdiv : x.val / b₁ < L' := Nat.div_lt_of_lt_mul (by linarith [mul_comm b₁ L', x.isLt])
        refine ⟨⟨x.val / b₁, hdiv⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        have hv : (scaleCoord b₁ L' ⟨x.val / b₁, hdiv⟩).val = b₁ * (x.val / b₁) := by
          simpa using scaleCoord_val_add_lt b₁ L' ⟨x.val / b₁, hdiv⟩ hb
        rw [hv]
        have := Nat.div_add_mod x.val b₁
        omega
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  -- Split `fineTree` into `d = 0`, `d = 1`, `d = 2`!
  let S_lt := Finset.univ.filter fun x : Fin (b₁ * L') => x.val % b₁ < b₁ - 1
  let S_0 := Finset.univ.filter fun x : Fin (b₁ * L') => x.val % b₁ = 0
  let S_all : Finset (Fin (b₁ * L')) := Finset.univ
  have hsplit : fineTree.card =
      (S_lt ×ˢ (S_0 ×ˢ S_0)).card + (S_all ×ˢ (S_lt ×ˢ S_0)).card + (S_all ×ˢ (S_all ×ˢ S_lt)).card := by
    let F0 := fineTree.filter fun e => e.2 = ⟨0, by omega⟩
    let F1 := fineTree.filter fun e => e.2 = ⟨1, by omega⟩
    let F2 := fineTree.filter fun e => e.2 = ⟨2, by omega⟩
    have hunion : fineTree = F0 ∪ (F1 ∪ F2) := by
      ext ⟨p, d⟩
      simp only [F0, F1, F2, Finset.mem_union, Finset.mem_filter]
      fin_cases d <;> simp
    have hd01 : Disjoint F0 (F1 ∪ F2) := by
      rw [Finset.disjoint_left]
      intro e he0 he12
      simp only [F0, F1, F2, Finset.mem_union, Finset.mem_filter] at he0 he12
      rcases he12 with h1 | h2
      · have := he0.2.symm.trans h1.2; simp at this
      · have := he0.2.symm.trans h2.2; simp at this
    have hd12 : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [F1, F2, Finset.mem_filter] at he1 he2
      have := he1.2.symm.trans he2.2; simp at this
    rw [hunion, Finset.card_union_of_disjoint hd01, Finset.card_union_of_disjoint hd12, ← add_assoc]
    have hc0 : F0.card = (S_lt ×ˢ (S_0 ×ˢ S_0)).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro ⟨⟨x, y, z⟩, d⟩ he
        simp only [F0, fineTree, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he with ⟨ht, rfl⟩
        simp only [S_lt, S_0, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ht
      · intro ⟨p₁, d₁⟩ h1 ⟨p₂, d₂⟩ h2 hp
        simp only [F0, Finset.mem_filter] at h1 h2
        exact Prod.ext hp (h1.2.trans h2.2.symm)
      · intro ⟨x, y, z⟩ hxyz
        simp only [S_lt, S_0, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hxyz
        refine ⟨((x, y, z), ⟨0, by omega⟩), ?_, rfl⟩
        simpa [F0, fineTree, isFiberAxialTreeEdge] using hxyz
    have hc1 : F1.card = (S_all ×ˢ (S_lt ×ˢ S_0)).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro ⟨⟨x, y, z⟩, d⟩ he
        simp only [F1, fineTree, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he with ⟨ht, rfl⟩
        simp only [S_all, S_lt, S_0, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ht
      · intro ⟨p₁, d₁⟩ h1 ⟨p₂, d₂⟩ h2 hp
        simp only [F1, Finset.mem_filter] at h1 h2
        exact Prod.ext hp (h1.2.trans h2.2.symm)
      · intro ⟨x, y, z⟩ hxyz
        simp only [S_all, S_lt, S_0, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hxyz
        refine ⟨((x, y, z), ⟨1, by omega⟩), ?_, rfl⟩
        simpa [F1, fineTree, isFiberAxialTreeEdge] using hxyz
    have hc2 : F2.card = (S_all ×ˢ (S_all ×ˢ S_lt)).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro ⟨⟨x, y, z⟩, d⟩ he
        simp only [F2, fineTree, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he with ⟨ht, rfl⟩
        simp only [S_all, S_lt, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ht
      · intro ⟨p₁, d₁⟩ h1 ⟨p₂, d₂⟩ h2 hp
        simp only [F2, Finset.mem_filter] at h1 h2
        exact Prod.ext hp (h1.2.trans h2.2.symm)
      · intro ⟨x, y, z⟩ hxyz
        simp only [S_all, S_lt, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hxyz
        refine ⟨((x, y, z), ⟨2, by omega⟩), ?_, rfl⟩
        simpa [F2, fineTree, isFiberAxialTreeEdge] using hxyz
    rw [hc0, hc1, hc2]
  rw [hsplit]
  simp only [Finset.card_product, S_all, Finset.card_univ, Fintype.card_fin]
  rw [hcard_lt, hcard_zero]
  have hpoly : (b₁ - 1) * L' * (L' * L') + b₁ * L' * ((b₁ - 1) * L' * L') +
      b₁ * L' * (b₁ * L' * ((b₁ - 1) * L')) = (b₁ ^ 3 - 1) * L' ^ 3 := by
    have hb1 : 1 ≤ b₁ := hb
    zify [hb1, Nat.one_le_pow 3 b₁ hb]
    ring
  exact hpoly

/-- **Exact Cardinality of the Physical Transverse Free Links (`2 * (b₁³ - 1) * L'³`):** -/
theorem physFreeEdge_card :
    Fintype.card (PhysFreeEdge b₁ L') = 2 * (b₁ ^ 3 - 1) * L' ^ 3 := by
  have hfree_card : Fintype.card (FreeEdge b₁ L') = 3 * (b₁ * L') ^ 3 - 3 * L' ^ 3 := by
    have h1 : Fintype.card (FreeEdge b₁ L') = (fiberFreeEdges b₁ L').card := by
      unfold FreeEdge fiberFreeEdges
      rw [Fintype.card_subtype]
      congr 1; ext e; simp
    rw [h1, fiberFreeEdges_card b₁ L']
  have hcompl : Fintype.card (PhysFreeEdge b₁ L') + (fiberAxialTreeEdges b₁ L').card =
      Fintype.card (FreeEdge b₁ L') := by
    unfold PhysFreeEdge
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.sub_add_cancel (Finset.card_le_univ _)]
  have htree := fiberAxialTreeEdges_card b₁ L'
  have hb : 0 < b₁ := Nat.pos_of_ne_zero (NeZero.ne b₁)
  have hge1 : 1 ≤ b₁ ^ 3 := Nat.one_le_pow 3 b₁ hb
  have hge2 : 3 * L' ^ 3 ≤ 3 * (b₁ * L') ^ 3 := by
    have : L' ^ 3 ≤ (b₁ * L') ^ 3 := by
      rw [mul_pow]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (pow_ne_zero 3 (NeZero.ne b₁)))
    omega
  zify [hge1, hge2] at hcompl htree hfree_card ⊢
  linarith

/-- Helper: ordered product of `k` consecutive links along direction `d` starting from `p`
    using a `TreeFreeConfig`, when all `k` links lie in `fiberAxialTreeEdges`. -/
def treeSegProd (u_tree : TreeFreeConfig b₁ L')
    (p : (spatialTorus3D (b₁ * L')).Site) (d : Fin 3) :
    (k : ℕ) → (∀ j < k, (shiftSite p d j, d) ∉ closingEdges b₁ L' ∧
      isFiberAxialTreeEdge b₁ L' (shiftSite p d j, d)) → SU2Mat
  | 0, _ => 1
  | k + 1, hk =>
      treeSegProd u_tree p d k (fun j hj => hk j (Nat.lt_succ_of_lt hj)) *
        u_tree ⟨⟨(shiftSite p d k, d), (hk k (Nat.lt_succ_self k)).1⟩, by
          simp only [fiberAxialTreeEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hk k (Nat.lt_succ_self k)).2⟩

lemma measurable_treeSegProd (p : (spatialTorus3D (b₁ * L')).Site) (d : Fin 3)
    (k : ℕ) (hk : ∀ j < k, (shiftSite p d j, d) ∉ closingEdges b₁ L' ∧
      isFiberAxialTreeEdge b₁ L' (shiftSite p d j, d)) :
    Measurable (fun u_tree : TreeFreeConfig b₁ L' => treeSegProd b₁ L' u_tree p d k hk) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
      simp only [treeSegProd]
      exact (ih _).mul (measurable_pi_apply _)

/-- Block base coordinate `b₁ * (x / b₁)` as a `Fin (b₁ * L')`. -/
def blockBaseCoord (x : Fin (b₁ * L')) : Fin (b₁ * L') :=
  ⟨b₁ * (x.val / b₁), lt_of_le_of_lt (Nat.mul_div_le x.val b₁) x.isLt⟩

lemma blockBaseCoord_add_lt (x : Fin (b₁ * L')) {j : ℕ} (hj : j ≤ x.val % b₁) :
    (blockBaseCoord b₁ L' x + Fin.ofNat (b₁ * L') j).val = b₁ * (x.val / b₁) + j := by
  have hle : b₁ * (x.val / b₁) + j ≤ x.val := by
    have := Nat.div_add_mod x.val b₁
    omega
  have hlt : b₁ * (x.val / b₁) + j < b₁ * L' := lt_of_le_of_lt hle x.isLt
  have hj_lt : j < b₁ * L' := lt_of_le_of_lt (Nat.le_add_left j _) hlt
  simp only [Fin.val_add, blockBaseCoord, Fin.val_ofNat, Nat.mod_eq_of_lt hj_lt]
  exact Nat.mod_eq_of_lt hlt

lemma blockBaseCoord_add_mod (x : Fin (b₁ * L')) :
    blockBaseCoord b₁ L' x + Fin.ofNat (b₁ * L') (x.val % b₁) = x := by
  apply Fin.ext
  rw [blockBaseCoord_add_lt b₁ L' x le_rfl]
  exact Nat.div_add_mod x.val b₁

omit [NeZero b₁] [NeZero L'] in
lemma blockBaseCoord_mod_zero (x : Fin (b₁ * L')) :
    (blockBaseCoord b₁ L' x).val % b₁ = 0 := by
  simp [blockBaseCoord]

/-- Proof that the `x`-leg links of `fiberTreeHolonomy` are in `fiberAxialTreeEdges`. -/
lemma xLeg_tree_proof (p : (spatialTorus3D (b₁ * L')).Site) :
    ∀ j < p.1.val % b₁,
      (shiftSite (blockBaseCoord b₁ L' p.1, blockBaseCoord b₁ L' p.2.1, blockBaseCoord b₁ L' p.2.2)
          ⟨0, by omega⟩ j, ⟨0, by omega⟩) ∉ closingEdges b₁ L' ∧
      isFiberAxialTreeEdge b₁ L'
        (shiftSite (blockBaseCoord b₁ L' p.1, blockBaseCoord b₁ L' p.2.1, blockBaseCoord b₁ L' p.2.2)
          ⟨0, by omega⟩ j, ⟨0, by omega⟩) := by
  intro j hj
  have hb : 0 < b₁ := Nat.pos_of_ne_zero (NeZero.ne b₁)
  have hmod_lt : p.1.val % b₁ < b₁ := Nat.mod_lt _ hb
  have hj_lt : j < b₁ - 1 := by omega
  have ht : isFiberAxialTreeEdge b₁ L'
      (shiftSite (blockBaseCoord b₁ L' p.1, blockBaseCoord b₁ L' p.2.1, blockBaseCoord b₁ L' p.2.2)
        ⟨0, by omega⟩ j, ⟨0, by omega⟩) := by
    simp only [isFiberAxialTreeEdge, shiftSite]
    rw [blockBaseCoord_add_lt b₁ L' p.1 (le_of_lt hj), Nat.mul_add_mod,
      Nat.mod_eq_of_lt (lt_trans hj hmod_lt)]
    exact ⟨hj_lt, blockBaseCoord_mod_zero b₁ L' p.2.1, blockBaseCoord_mod_zero b₁ L' p.2.2⟩
  exact ⟨isFiberAxialTreeEdge_not_mem_closingEdges b₁ L' ht, ht⟩

/-- Proof that the `y`-leg links of `fiberTreeHolonomy` are in `fiberAxialTreeEdges`. -/
lemma yLeg_tree_proof (p : (spatialTorus3D (b₁ * L')).Site) :
    ∀ j < p.2.1.val % b₁,
      (shiftSite (p.1, blockBaseCoord b₁ L' p.2.1, blockBaseCoord b₁ L' p.2.2)
          ⟨1, by omega⟩ j, ⟨1, by omega⟩) ∉ closingEdges b₁ L' ∧
      isFiberAxialTreeEdge b₁ L'
        (shiftSite (p.1, blockBaseCoord b₁ L' p.2.1, blockBaseCoord b₁ L' p.2.2)
          ⟨1, by omega⟩ j, ⟨1, by omega⟩) := by
  intro j hj
  have hb : 0 < b₁ := Nat.pos_of_ne_zero (NeZero.ne b₁)
  have hmod_lt : p.2.1.val % b₁ < b₁ := Nat.mod_lt _ hb
  have hj_lt : j < b₁ - 1 := by omega
  have ht : isFiberAxialTreeEdge b₁ L'
      (shiftSite (p.1, blockBaseCoord b₁ L' p.2.1, blockBaseCoord b₁ L' p.2.2)
        ⟨1, by omega⟩ j, ⟨1, by omega⟩) := by
    simp only [isFiberAxialTreeEdge, shiftSite]
    rw [blockBaseCoord_add_lt b₁ L' p.2.1 (le_of_lt hj), Nat.mul_add_mod,
      Nat.mod_eq_of_lt (lt_trans hj hmod_lt)]
    exact ⟨hj_lt, blockBaseCoord_mod_zero b₁ L' p.2.2⟩
  exact ⟨isFiberAxialTreeEdge_not_mem_closingEdges b₁ L' ht, ht⟩

/-- Proof that the `z`-leg links of `fiberTreeHolonomy` are in `fiberAxialTreeEdges`. -/
lemma zLeg_tree_proof (p : (spatialTorus3D (b₁ * L')).Site) :
    ∀ j < p.2.2.val % b₁,
      (shiftSite (p.1, p.2.1, blockBaseCoord b₁ L' p.2.2)
          ⟨2, by omega⟩ j, ⟨2, by omega⟩) ∉ closingEdges b₁ L' ∧
      isFiberAxialTreeEdge b₁ L'
        (shiftSite (p.1, p.2.1, blockBaseCoord b₁ L' p.2.2)
          ⟨2, by omega⟩ j, ⟨2, by omega⟩) := by
  intro j hj
  have hb : 0 < b₁ := Nat.pos_of_ne_zero (NeZero.ne b₁)
  have hmod_lt : p.2.2.val % b₁ < b₁ := Nat.mod_lt _ hb
  have hj_lt : j < b₁ - 1 := by omega
  have ht : isFiberAxialTreeEdge b₁ L'
      (shiftSite (p.1, p.2.1, blockBaseCoord b₁ L' p.2.2)
        ⟨2, by omega⟩ j, ⟨2, by omega⟩) := by
    simp only [isFiberAxialTreeEdge, shiftSite]
    rw [blockBaseCoord_add_lt b₁ L' p.2.2 (le_of_lt hj), Nat.mul_add_mod,
      Nat.mod_eq_of_lt (lt_trans hj hmod_lt)]
    exact hj_lt
  exact ⟨isFiberAxialTreeEdge_not_mem_closingEdges b₁ L' ht, ht⟩

/-- **Closed-Form Fiber-Internal Axial Tree Holonomy `g(u_tree) : FiberGauge b₁ L'`:**
    Depends ONLY on the axial-tree links `u_tree : TreeFreeConfig b₁ L'` (never on `u_phys`),
    equals `1` at every coarse site `scaleSite b₁ L' X`, and trivializes every tree link! -/
def fiberTreeHolonomyFun (u_tree : TreeFreeConfig b₁ L') :
    GaugeGroup (spatialTorus3D (b₁ * L')) :=
  fun p =>
    treeSegProd b₁ L' u_tree
        (blockBaseCoord b₁ L' p.1, blockBaseCoord b₁ L' p.2.1, blockBaseCoord b₁ L' p.2.2)
        ⟨0, by omega⟩ (p.1.val % b₁) (xLeg_tree_proof b₁ L' p) *
      treeSegProd b₁ L' u_tree
        (p.1, blockBaseCoord b₁ L' p.2.1, blockBaseCoord b₁ L' p.2.2)
        ⟨1, by omega⟩ (p.2.1.val % b₁) (yLeg_tree_proof b₁ L' p) *
      treeSegProd b₁ L' u_tree
        (p.1, p.2.1, blockBaseCoord b₁ L' p.2.2)
        ⟨2, by omega⟩ (p.2.2.val % b₁) (zLeg_tree_proof b₁ L' p)

lemma fiberTreeHolonomyFun_coarse_eq_one (u_tree : TreeFreeConfig b₁ L')
    (X : (spatialTorus3D L').Site) :
    fiberTreeHolonomyFun b₁ L' u_tree (scaleSite b₁ L' X) = 1 := by
  have hb : 0 < b₁ := Nat.pos_of_ne_zero (NeZero.ne b₁)
  have hsc : ∀ a : Fin L', (scaleCoord b₁ L' a).val % b₁ = 0 := by
    intro a
    have hv : (scaleCoord b₁ L' a).val = b₁ * a.val := by
      simpa using scaleCoord_val_add_lt b₁ L' a hb
    rw [hv, Nat.mul_mod_right]
  unfold fiberTreeHolonomyFun
  rcases X with ⟨x, y, z⟩
  simp only [scaleSite, hsc x, hsc y, hsc z, treeSegProd, mul_one]

/-- Packaged as an element of `FiberGauge b₁ L'`. -/
def fiberTreeHolonomy (u_tree : TreeFreeConfig b₁ L') : FiberGauge b₁ L' :=
  ⟨fiberTreeHolonomyFun b₁ L' u_tree, fiberTreeHolonomyFun_coarse_eq_one b₁ L' u_tree⟩

lemma measurable_fiberTreeHolonomyFun (p : (spatialTorus3D (b₁ * L')).Site) :
    Measurable (fun u_tree : TreeFreeConfig b₁ L' => fiberTreeHolonomyFun b₁ L' u_tree p) :=
  ((measurable_treeSegProd b₁ L' _ _ _ _).mul (measurable_treeSegProd b₁ L' _ _ _ _)).mul
    (measurable_treeSegProd b₁ L' _ _ _ _)

/-- Helper: `treeSegProd` is proof-irrelevant in its `hk` argument. -/
lemma treeSegProd_congr_proof (u_tree : TreeFreeConfig b₁ L')
    (p : (spatialTorus3D (b₁ * L')).Site) (d : Fin 3) (k : ℕ)
    (hk₁ hk₂ : ∀ j < k, (shiftSite p d j, d) ∉ closingEdges b₁ L' ∧
      isFiberAxialTreeEdge b₁ L' (shiftSite p d j, d)) :
    treeSegProd b₁ L' u_tree p d k hk₁ = treeSegProd b₁ L' u_tree p d k hk₂ :=
  rfl

/-- Helper: `treeSegProd` with `p₁ = p₂` and `k₁ = k₂`. -/
lemma treeSegProd_congr (u_tree : TreeFreeConfig b₁ L')
    {p₁ p₂ : (spatialTorus3D (b₁ * L')).Site} (hp : p₁ = p₂) (d : Fin 3)
    {k₁ k₂ : ℕ} (hk_eq : k₁ = k₂)
    (hk₁ : ∀ j < k₁, (shiftSite p₁ d j, d) ∉ closingEdges b₁ L' ∧
      isFiberAxialTreeEdge b₁ L' (shiftSite p₁ d j, d))
    (hk₂ : ∀ j < k₂, (shiftSite p₂ d j, d) ∉ closingEdges b₁ L' ∧
      isFiberAxialTreeEdge b₁ L' (shiftSite p₂ d j, d)) :
    treeSegProd b₁ L' u_tree p₁ d k₁ hk₁ = treeSegProd b₁ L' u_tree p₂ d k₂ hk₂ := by
  subst hp; subst hk_eq
  exact treeSegProd_congr_proof b₁ L' u_tree p₁ d k₁ hk₁ hk₂

/-- Key step lemma: incrementing a coordinate `x` with `x % b₁ < b₁ - 1` stays in the same block. -/
lemma add_one_val_eq_of_mod_lt (x : Fin (b₁ * L')) (h : x.val % b₁ < b₁ - 1) :
    (x + 1).val = x.val + 1 ∧ (x + 1).val % b₁ = x.val % b₁ + 1 ∧
      blockBaseCoord b₁ L' (x + 1) = blockBaseCoord b₁ L' x := by
  have hb : 0 < b₁ := Nat.pos_of_ne_zero (NeZero.ne b₁)
  have hlt_b : x.val % b₁ + 1 < b₁ := by omega
  have hdiv_le : b₁ * (x.val / b₁) + (x.val % b₁ + 1) < b₁ * (x.val / b₁ + 1) := by nlinarith
  have hdiv_lt_L' : x.val / b₁ < L' := Nat.div_lt_of_lt_mul (by linarith [mul_comm b₁ L', x.isLt])
  have hx1_lt : x.val + 1 < b₁ * L' := by
    have := Nat.div_add_mod x.val b₁
    have hmul : b₁ * (x.val / b₁ + 1) ≤ b₁ * L' := Nat.mul_le_mul_left b₁ hdiv_lt_L'
    omega
  have h1 : (x + 1).val = x.val + 1 := by
    simp only [Fin.val_add, Fin.val_one']
    rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left 1 x.val) hx1_lt), Nat.mod_eq_of_lt hx1_lt]
  have hmod : (x + 1).val % b₁ = x.val % b₁ + 1 := by
    conv_lhs => rw [h1, ← Nat.div_add_mod x.val b₁, add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_b]
  have hdiv_eq : (x + 1).val / b₁ = x.val / b₁ := by
    have hdm := Nat.div_add_mod (x + 1).val b₁
    have hdm0 := Nat.div_add_mod x.val b₁
    rw [hmod] at hdm
    have hmul : b₁ * ((x + 1).val / b₁) = b₁ * (x.val / b₁) := by omega
    exact Nat.eq_of_mul_eq_mul_left hb hmul
  have hbase : blockBaseCoord b₁ L' (x + 1) = blockBaseCoord b₁ L' x := by
    apply Fin.ext; simp only [blockBaseCoord, hdiv_eq]
  exact ⟨h1, hmod, hbase⟩

/-- **Exact Tree-Edge Holonomy Step Identity:**
    For EVERY axial-tree edge `e_t : TreeFreeEdge b₁ L'`,
    `g(src e_t) * u_tree e_t = g(dst e_t)`. -/
theorem fiberTreeHolonomyFun_tree_step (u_tree : TreeFreeConfig b₁ L') (e_t : TreeFreeEdge b₁ L') :
    fiberTreeHolonomyFun b₁ L' u_tree ((spatialTorus3D (b₁ * L')).src e_t.1.1) * u_tree e_t =
      fiberTreeHolonomyFun b₁ L' u_tree ((spatialTorus3D (b₁ * L')).dst e_t.1.1) := by
  have ht : isFiberAxialTreeEdge b₁ L' e_t.1.1 := by
    have hm := e_t.2
    simp only [fiberAxialTreeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm
  rcases e_t with ⟨⟨⟨⟨x, y, z⟩, d⟩, hnc⟩, hmem⟩
  dsimp only [spatialTorus3D] at ht ⊢
  fin_cases d
  · -- `x`-direction: `x % b₁ < b₁ - 1`, `y % b₁ = 0`, `z % b₁ = 0`
    rcases ht with ⟨hx, hy, hz⟩
    obtain ⟨_, hmod, hbase⟩ := add_one_val_eq_of_mod_lt b₁ L' x hx
    unfold fiberTreeHolonomyFun
    simp only [hy, hz, hmod, treeSegProd, mul_one]
    have hshift : shiftSite (blockBaseCoord b₁ L' x, blockBaseCoord b₁ L' y, blockBaseCoord b₁ L' z)
        ⟨0, by omega⟩ (x.val % b₁) = (x, y, z) := by
      simp only [shiftSite]
      have hy0 : blockBaseCoord b₁ L' y = y := by
        simpa [hy] using blockBaseCoord_add_mod b₁ L' y
      have hz0 : blockBaseCoord b₁ L' z = z := by
        simpa [hz] using blockBaseCoord_add_mod b₁ L' z
      rw [blockBaseCoord_add_mod b₁ L' x, hy0, hz0]
    have hprev := treeSegProd_congr b₁ L' u_tree
      (p₁ := (blockBaseCoord b₁ L' (x + 1), blockBaseCoord b₁ L' y, blockBaseCoord b₁ L' z))
      (p₂ := (blockBaseCoord b₁ L' x, blockBaseCoord b₁ L' y, blockBaseCoord b₁ L' z))
      (by rw [hbase]) ⟨0, by omega⟩ rfl
      (fun j hj => xLeg_tree_proof b₁ L' (x + 1, y, z) j (by rw [hmod]; exact Nat.lt_succ_of_lt hj))
      (xLeg_tree_proof b₁ L' (x, y, z))
    rw [hprev]
    congr 1
    apply congrArg u_tree
    apply Subtype.ext; apply Subtype.ext
    refine Prod.ext ?_ rfl
    dsimp only; rw [hbase, hshift]
  · -- `y`-direction: `y % b₁ < b₁ - 1`, `z % b₁ = 0`
    rcases ht with ⟨hy, hz⟩
    obtain ⟨_, hmod, hbase⟩ := add_one_val_eq_of_mod_lt b₁ L' y hy
    unfold fiberTreeHolonomyFun
    simp only [hz, hmod, treeSegProd, mul_one, mul_assoc]
    have hshift : shiftSite (x, blockBaseCoord b₁ L' y, blockBaseCoord b₁ L' z)
        ⟨1, by omega⟩ (y.val % b₁) = (x, y, z) := by
      simp only [shiftSite]
      have hz0 : blockBaseCoord b₁ L' z = z := by
        simpa [hz] using blockBaseCoord_add_mod b₁ L' z
      rw [blockBaseCoord_add_mod b₁ L' y, hz0]
    have hx_eq := treeSegProd_congr b₁ L' u_tree
      (p₁ := (blockBaseCoord b₁ L' x, blockBaseCoord b₁ L' (y + 1), blockBaseCoord b₁ L' z))
      (p₂ := (blockBaseCoord b₁ L' x, blockBaseCoord b₁ L' y, blockBaseCoord b₁ L' z))
      (by rw [hbase]) ⟨0, by omega⟩ rfl
      (xLeg_tree_proof b₁ L' (x, y + 1, z)) (xLeg_tree_proof b₁ L' (x, y, z))
    have hy_prev := treeSegProd_congr b₁ L' u_tree
      (p₁ := (x, blockBaseCoord b₁ L' (y + 1), blockBaseCoord b₁ L' z))
      (p₂ := (x, blockBaseCoord b₁ L' y, blockBaseCoord b₁ L' z))
      (by rw [hbase]) ⟨1, by omega⟩ rfl
      (fun j hj => yLeg_tree_proof b₁ L' (x, y + 1, z) j (by rw [hmod]; exact Nat.lt_succ_of_lt hj))
      (yLeg_tree_proof b₁ L' (x, y, z))
    rw [hx_eq, hy_prev]
    congr 2
    apply congrArg u_tree
    apply Subtype.ext; apply Subtype.ext
    refine Prod.ext ?_ rfl
    dsimp only; rw [hbase, hshift]
  · -- `z`-direction: `z % b₁ < b₁ - 1`
    have hz : z.val % b₁ < b₁ - 1 := ht
    obtain ⟨_, hmod, hbase⟩ := add_one_val_eq_of_mod_lt b₁ L' z hz
    unfold fiberTreeHolonomyFun
    simp only [hmod, treeSegProd, mul_assoc]
    have hshift : shiftSite (x, y, blockBaseCoord b₁ L' z)
        ⟨2, by omega⟩ (z.val % b₁) = (x, y, z) := by
      simp only [shiftSite]
      rw [blockBaseCoord_add_mod b₁ L' z]
    have hx_eq := treeSegProd_congr b₁ L' u_tree
      (p₁ := (blockBaseCoord b₁ L' x, blockBaseCoord b₁ L' y, blockBaseCoord b₁ L' (z + 1)))
      (p₂ := (blockBaseCoord b₁ L' x, blockBaseCoord b₁ L' y, blockBaseCoord b₁ L' z))
      (by rw [hbase]) ⟨0, by omega⟩ rfl
      (xLeg_tree_proof b₁ L' (x, y, z + 1)) (xLeg_tree_proof b₁ L' (x, y, z))
    have hy_eq := treeSegProd_congr b₁ L' u_tree
      (p₁ := (x, blockBaseCoord b₁ L' y, blockBaseCoord b₁ L' (z + 1)))
      (p₂ := (x, blockBaseCoord b₁ L' y, blockBaseCoord b₁ L' z))
      (by rw [hbase]) ⟨1, by omega⟩ rfl
      (yLeg_tree_proof b₁ L' (x, y, z + 1)) (yLeg_tree_proof b₁ L' (x, y, z))
    have hz_prev := treeSegProd_congr b₁ L' u_tree
      (p₁ := (x, y, blockBaseCoord b₁ L' (z + 1)))
      (p₂ := (x, y, blockBaseCoord b₁ L' z))
      (by rw [hbase]) ⟨2, by omega⟩ rfl
      (fun j hj => zLeg_tree_proof b₁ L' (x, y, z + 1) j (by rw [hmod]; exact Nat.lt_succ_of_lt hj))
      (zLeg_tree_proof b₁ L' (x, y, z))
    rw [hx_eq, hy_eq, hz_prev]
    congr 3
    apply congrArg u_tree
    apply Subtype.ext; apply Subtype.ext
    refine Prod.ext ?_ rfl
    dsimp only; rw [hbase, hshift]

-- ============================================================================
-- Section 4: Exact Measure-Preserving Axial Splitting and Coarse Skeleton Constancy
-- ============================================================================

/-- Embed `(W, u_phys)` into `SpatialConfig (spatialTorus3D (b₁ * L'))` in the exact
    fiber-axial gauge: tree links = `1`, physical free links = `u_phys`, closing links = `W e_c`. -/
def physToFreeByOne (u_phys : PhysFreeConfig b₁ L') : FreeConfig b₁ L' :=
  fun e_f => if h : e_f ∈ fiberAxialTreeEdges b₁ L' then 1 else u_phys ⟨e_f, h⟩

lemma measurable_physToFreeByOne :
    Measurable (physToFreeByOne b₁ L') := by
  refine measurable_pi_lambda _ fun e_f => ?_
  dsimp only [physToFreeByOne]
  split_ifs with h
  · exact measurable_const
  · exact measurable_pi_apply (⟨e_f, h⟩ : PhysFreeEdge b₁ L')

/-- **Exact Trivialization of `prefixProd` in the Fiber-Axial Gauge:**
    Since every skeleton prefix link lies in `fiberAxialTreeEdges`, `prefixProd` is `1`
    identically on `physToFreeByOne u_phys`! -/
theorem prefixProd_physToFreeByOne_eq_one (u_phys : PhysFreeConfig b₁ L')
    (e_c : (spatialTorus3D L').Edge) :
    prefixProd b₁ L' (physToFreeByOne b₁ L' u_phys) e_c = 1 := by
  unfold prefixProd
  suffices ∀ (n : ℕ) (hn : n ≤ b₁ - 1),
      freeSegProd b₁ L' (physToFreeByOne b₁ L' u_phys) e_c n hn = 1 from this (b₁ - 1) le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [freeSegProd, ih (Nat.le_of_succ_le hn), one_mul]
      dsimp only [physToFreeByOne]
      rw [dif_pos (prefixStep_mem_fiberAxialTreeEdges b₁ L' e_c (Nat.lt_of_succ_le hn))]

/-- Exact embedding of gauge-fixed physical fiber configurations into `SpatialConfig (b₁ * L')`. -/
def fiberPhysEmbed (W : SpatialConfig (spatialTorus3D L')) (u_phys : PhysFreeConfig b₁ L') :
    SpatialConfig (spatialTorus3D (b₁ * L')) :=
  fiberCoordEquiv b₁ L' (W, physToFreeByOne b₁ L' u_phys)

lemma measurable_fiberPhysEmbed (W : SpatialConfig (spatialTorus3D L')) :
    Measurable (fiberPhysEmbed b₁ L' W) :=
  (fiberCoordEquiv b₁ L').measurable.comp
    (measurable_const.prodMk (measurable_physToFreeByOne b₁ L'))

/-- **Exact Coarse-Grid Skeleton Holonomy Fixing on the Fiber:**
    In the exact fiber-axial gauge `fiberPhysEmbed W u_phys`, EVERY closing link equals `W e_c`
    identically (independent of `u_phys`), and every skeleton prefix link equals `1`.
    Consequently, all coarse-grid skeleton paths (including the 3 winding Polyakov loops along
    the coarse axes) are fixed by `W`, while off-skeleton Polyakov lines and soft intra-block
    transverse modes remain active in the `2 * (b₁³ - 1) * L'³` physical transverse links. -/
theorem fiberPhysEmbed_closing_eq_coarse (W : SpatialConfig (spatialTorus3D L'))
    (u_phys : PhysFreeConfig b₁ L') (e_c : (spatialTorus3D L').Edge) :
    fiberPhysEmbed b₁ L' W u_phys (closingEdge b₁ L' e_c) = W e_c := by
  unfold fiberPhysEmbed
  rw [fiberCoordEquiv_apply_closing, prefixProd_physToFreeByOne_eq_one, inv_one, one_mul]

/-- Triangular shear measurable equivalence on `TreeFreeConfig × PhysFreeConfig`:
    `(u_tree, u_phys) ↦ (u_tree, fun e_p => g(src e_p)⁻¹ * u_phys e_p * g(dst e_p))`,
    where `g = fiberTreeHolonomyFun u_tree`. -/
def fiberAxialShear :
    TreeFreeConfig b₁ L' × PhysFreeConfig b₁ L' ≃ᵐ
      TreeFreeConfig b₁ L' × PhysFreeConfig b₁ L' where
  toFun p :=
    (p.1, fun e_p =>
      (fiberTreeHolonomyFun b₁ L' p.1 ((spatialTorus3D (b₁ * L')).src e_p.1.1))⁻¹ *
        p.2 e_p *
        fiberTreeHolonomyFun b₁ L' p.1 ((spatialTorus3D (b₁ * L')).dst e_p.1.1))
  invFun q :=
    (q.1, fun e_p =>
      fiberTreeHolonomyFun b₁ L' q.1 ((spatialTorus3D (b₁ * L')).src e_p.1.1) *
        q.2 e_p *
        (fiberTreeHolonomyFun b₁ L' q.1 ((spatialTorus3D (b₁ * L')).dst e_p.1.1))⁻¹)
  left_inv p := by
    rcases p with ⟨u_tree, u_phys⟩
    refine Prod.ext rfl ?_
    funext e_p; simp [mul_assoc]
  right_inv q := by
    rcases q with ⟨u_tree, u_phys⟩
    refine Prod.ext rfl ?_
    funext e_p; simp [mul_assoc]
  measurable_toFun :=
    Measurable.prodMk measurable_fst (measurable_pi_lambda _ fun e_p =>
      (((measurable_fiberTreeHolonomyFun b₁ L' ((spatialTorus3D (b₁ * L')).src e_p.1.1)).comp measurable_fst).inv.mul
        ((measurable_pi_apply e_p).comp measurable_snd)).mul
        ((measurable_fiberTreeHolonomyFun b₁ L' ((spatialTorus3D (b₁ * L')).dst e_p.1.1)).comp measurable_fst))
  measurable_invFun :=
    Measurable.prodMk measurable_fst (measurable_pi_lambda _ fun e_p =>
      (((measurable_fiberTreeHolonomyFun b₁ L' ((spatialTorus3D (b₁ * L')).src e_p.1.1)).comp measurable_fst).mul
        ((measurable_pi_apply e_p).comp measurable_snd)).mul
        ((measurable_fiberTreeHolonomyFun b₁ L' ((spatialTorus3D (b₁ * L')).dst e_p.1.1)).comp measurable_fst).inv)

/-- **Exact Axial-Gauge Coordinate Change on `FreeConfig b₁ L'`:**
    `TreeFreeConfig b₁ L' × PhysFreeConfig b₁ L' ≃ᵐ FreeConfig b₁ L'`. -/
def fiberAxialEquiv :
    TreeFreeConfig b₁ L' × PhysFreeConfig b₁ L' ≃ᵐ FreeConfig b₁ L' :=
  (fiberAxialShear b₁ L').trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : FreeEdge b₁ L' => SU2Mat)
      (fun e_f => e_f ∈ fiberAxialTreeEdges b₁ L')).symm

/-- **Exact Gauge-Orbit Factorization Identity:**
    For EVERY `W`, `u_tree`, `u_phys`:
    `fiberCoordEquiv (W, fiberAxialEquiv (u_tree, u_phys))` equals the `FiberGauge` transform
    of `fiberPhysEmbed W u_phys` by `(fiberTreeHolonomy u_tree)⁻¹`! -/
theorem fiberCoordEquiv_fiberAxialEquiv_eq_gaugeAct
    (W : SpatialConfig (spatialTorus3D L'))
    (u_tree : TreeFreeConfig b₁ L') (u_phys : PhysFreeConfig b₁ L') :
    fiberCoordEquiv b₁ L' (W, fiberAxialEquiv b₁ L' (u_tree, u_phys)) =
      gaugeAct (spatialTorus3D (b₁ * L')) (gaugeInv (fiberTreeHolonomyFun b₁ L' u_tree))
        (fiberPhysEmbed b₁ L' W u_phys) := by
  let g := fiberTreeHolonomyFun b₁ L' u_tree
  let U_rhs := gaugeAct (spatialTorus3D (b₁ * L')) (gaugeInv g) (fiberPhysEmbed b₁ L' W u_phys)
  -- First check that BOTH sides have the exact same `Φ₁` (= `W`)!
  have hphi_rhs : spatialBlockMap b₁ L' U_rhs = W := by
    let g_inv_fg : FiberGauge b₁ L' :=
      ⟨gaugeInv g, fun X => by
        simp [gaugeInv, g, fiberTreeHolonomyFun_coarse_eq_one b₁ L' u_tree X]⟩
    have h1 := spatialBlockMap_fiberGaugeAct b₁ L' g_inv_fg (fiberPhysEmbed b₁ L' W u_phys)
    change spatialBlockMap b₁ L' U_rhs = spatialBlockMap b₁ L' (fiberPhysEmbed b₁ L' W u_phys) at h1
    rw [h1]
    exact spatialBlockMap_fiberCoordEquiv b₁ L' W (physToFreeByOne b₁ L' u_phys)
  -- Second, check that BOTH sides agree on every `FreeEdge` (`e ∉ closingEdges`)!
  have hfree : ∀ (e : (spatialTorus3D (b₁ * L')).Edge) (he : e ∉ closingEdges b₁ L'),
      fiberCoordEquiv b₁ L' (W, fiberAxialEquiv b₁ L' (u_tree, u_phys)) e = U_rhs e := by
    intro e he
    rw [fiberCoordEquiv_apply_free b₁ L' W _ e he]
    let e_f : FreeEdge b₁ L' := ⟨e, he⟩
    by_cases ht : e_f ∈ fiberAxialTreeEdges b₁ L'
    · -- Tree edge: LHS = `u_tree ⟨e_f, ht⟩`, RHS = `g(src e)⁻¹ * 1 * g(dst e) = u_tree ⟨e_f, ht⟩`!
      have hL : fiberAxialEquiv b₁ L' (u_tree, u_phys) e_f = u_tree ⟨e_f, ht⟩ := by
        simp [fiberAxialEquiv, fiberAxialShear, MeasurableEquiv.piEquivPiSubtypeProd,
          Equiv.piEquivPiSubtypeProd, dif_pos ht]
      rw [hL]
      dsimp only [U_rhs, gaugeAct, gaugeInv, fiberPhysEmbed]
      rw [fiberCoordEquiv_apply_free b₁ L' W _ e he]
      dsimp only [physToFreeByOne]
      rw [dif_pos ht, mul_one, inv_inv]
      have hstep := fiberTreeHolonomyFun_tree_step b₁ L' u_tree ⟨e_f, ht⟩
      change g ((spatialTorus3D (b₁ * L')).src e) * u_tree ⟨e_f, ht⟩ =
        g ((spatialTorus3D (b₁ * L')).dst e) at hstep
      rw [← hstep, inv_mul_cancel_left]
    · -- Physical free edge: LHS = `g(src e)⁻¹ * u_phys ⟨e_f, ht⟩ * g(dst e)` = RHS!
      have hL : fiberAxialEquiv b₁ L' (u_tree, u_phys) e_f =
          (g ((spatialTorus3D (b₁ * L')).src e))⁻¹ * u_phys ⟨e_f, ht⟩ *
            g ((spatialTorus3D (b₁ * L')).dst e) := by
        simp [fiberAxialEquiv, fiberAxialShear, MeasurableEquiv.piEquivPiSubtypeProd,
          Equiv.piEquivPiSubtypeProd, dif_neg ht, g]
        rfl
      rw [hL]
      dsimp only [U_rhs, gaugeAct, gaugeInv, fiberPhysEmbed]
      rw [fiberCoordEquiv_apply_free b₁ L' W _ e he]
      dsimp only [physToFreeByOne]
      rw [dif_neg ht, inv_inv]
  -- Since `fiberCoordEquiv` is a bijection determined uniquely by `(Φ₁ U, U|_{FreeEdge})`,
  -- matching `Φ₁` and all `FreeEdge`s forces equality everywhere!
  have hsymm : (fiberCoordEquiv b₁ L').symm U_rhs = (W, fiberAxialEquiv b₁ L' (u_tree, u_phys)) := by
    apply Prod.ext
    · rw [fiberCoordEquiv_symm_fst, hphi_rhs]
    · funext e_f
      have h1 := hfree e_f.1 e_f.2
      rw [fiberCoordEquiv_apply_free b₁ L' W _ e_f.1 e_f.2] at h1
      have h2 : fiberCoordEquiv b₁ L' ((fiberCoordEquiv b₁ L').symm U_rhs) e_f.1 = U_rhs e_f.1 := by
        rw [(fiberCoordEquiv b₁ L').apply_symm_apply]
      rw [fiberCoordEquiv_apply_free b₁ L' _ _ e_f.1 e_f.2] at h2
      exact h2.trans h1.symm
  rw [← hsymm, (fiberCoordEquiv b₁ L').apply_symm_apply]

/-- **Exact Product-Haar Preservation of `fiberAxialEquiv`:** -/
theorem measurePreserving_fiberAxialEquiv :
    MeasurePreserving (fiberAxialEquiv b₁ L')
      ((treeFreeHaar b₁ L').prod (physFreeHaar b₁ L')) (freeHaar b₁ L') := by
  have hshear : MeasurePreserving (fiberAxialShear b₁ L')
      ((treeFreeHaar b₁ L').prod (physFreeHaar b₁ L'))
      ((treeFreeHaar b₁ L').prod (physFreeHaar b₁ L')) := by
    refine ⟨(fiberAxialShear b₁ L').measurable, ?_⟩
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply (fiberAxialShear b₁ L').measurable hs,
      Measure.prod_apply ((fiberAxialShear b₁ L').measurable hs),
      Measure.prod_apply hs]
    refine lintegral_congr fun u_tree => ?_
    let g := fiberTreeHolonomyFun b₁ L' u_tree
    let T_u : PhysFreeConfig b₁ L' → PhysFreeConfig b₁ L' :=
      fun u_phys e_p =>
        (g ((spatialTorus3D (b₁ * L')).src e_p.1.1))⁻¹ * u_phys e_p *
          g ((spatialTorus3D (b₁ * L')).dst e_p.1.1)
    have hT_mp : MeasurePreserving T_u (physFreeHaar b₁ L') (physFreeHaar b₁ L') := by
      unfold physFreeHaar
      let f_coord : PhysFreeEdge b₁ L' → SU2Mat → SU2Mat :=
        fun e_p U =>
          (g ((spatialTorus3D (b₁ * L')).src e_p.1.1))⁻¹ * U *
            g ((spatialTorus3D (b₁ * L')).dst e_p.1.1)
      change MeasurePreserving (fun (u_phys : PhysFreeConfig b₁ L') (e_p : PhysFreeEdge b₁ L') =>
          f_coord e_p (u_phys e_p))
        (Measure.pi fun _ : PhysFreeEdge b₁ L' => su2Haar)
        (Measure.pi fun _ : PhysFreeEdge b₁ L' => su2Haar)
      refine MeasureTheory.measurePreserving_pi (fun _ : PhysFreeEdge b₁ L' => su2Haar)
        (fun _ : PhysFreeEdge b₁ L' => su2Haar) (f := f_coord) fun e_p => ?_
      have hL : MeasurePreserving
          (fun U : SU2Mat => (g ((spatialTorus3D (b₁ * L')).src e_p.1.1))⁻¹ * U)
          su2Haar su2Haar :=
        ⟨(continuous_const_mul _).measurable, isMulLeftInvariant_su2Haar.map_mul_left_eq_self _⟩
      have hR : MeasurePreserving
          (fun U : SU2Mat => U * g ((spatialTorus3D (b₁ * L')).dst e_p.1.1))
          su2Haar su2Haar :=
        ⟨(continuous_mul_const _).measurable, isMulRightInvariant_su2Haar.map_mul_right_eq_self _⟩
      exact hR.comp hL
    have hpre : Prod.mk u_tree ⁻¹' ((fiberAxialShear b₁ L') ⁻¹' s) =
        T_u ⁻¹' (Prod.mk u_tree ⁻¹' s) := rfl
    rw [hpre, ← Measure.map_apply hT_mp.measurable (measurable_prodMk_left hs), hT_mp.map_eq]
  have hsplit : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : FreeEdge b₁ L' => SU2Mat)
        (fun e_f => e_f ∈ fiberAxialTreeEdges b₁ L'))
      (freeHaar b₁ L')
      ((treeFreeHaar b₁ L').prod (physFreeHaar b₁ L')) := by
    unfold freeHaar treeFreeHaar physFreeHaar
    convert measurePreserving_piEquivPiSubtypeProd
      (fun _ : FreeEdge b₁ L' => su2Haar) (fun e_f => e_f ∈ fiberAxialTreeEdges b₁ L')
  exact hsplit.symm.comp hshear

end FiberAxialTree

-- ============================================================================
-- Section 5: Exact Gauge-Fixed Reduction of `fiberCondLaw E W`
-- ============================================================================

section GaugeFixedFiberReduction

variable {b₁ L' : ℕ} [NeZero b₁] [NeZero L'] {β : ℝ}

/-- A spatial observable is `FiberGauge`-invariant if it is unchanged by every
    fine gauge transformation equal to `1` at all coarse sites. -/
def IsFiberGaugeInvariant (f : SpatialConfig (spatialTorus3D (b₁ * L')) → ℝ) : Prop :=
  ∀ (g : FiberGauge b₁ L') (U : SpatialConfig (spatialTorus3D (b₁ * L'))),
    f (gaugeAct (spatialTorus3D (b₁ * L')) g.1 U) = f U

/-- **Reduced Physical Transverse Vacuum Fibre Law `fiberPhysCondLaw E W`:**
    Supported strictly on the `2 * (b₁³ - 1) * L'³` physical transverse free links
    `PhysFreeConfig b₁ L'`, with all `(b₁³ - 1) * L'³` axial-tree links fixed to `1`. -/
def fiberPhysCondLaw (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) : Measure (PhysFreeConfig b₁ L') :=
  (physFreeHaar b₁ L').withDensity
    (fun u_phys => ENNReal.ofReal
      ((E.ψ0 (fiberPhysEmbed b₁ L' W u_phys)) ^ 2 / coarseMarginalZ E W))

/-- Exact reduction of `coarseMarginalZ E W` to an integral over `physFreeHaar b₁ L'`. -/
theorem coarseMarginalZ_eq_phys (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) :
    coarseMarginalZ E W =
      ∫ u_phys, (E.ψ0 (fiberPhysEmbed b₁ L' W u_phys)) ^ 2 ∂(physFreeHaar b₁ L') := by
  unfold coarseMarginalZ
  have hmp := measurePreserving_fiberAxialEquiv b₁ L'
  rw [← hmp.integral_comp (fiberAxialEquiv b₁ L').measurableEmbedding]
  have hpt : (fun p : TreeFreeConfig b₁ L' × PhysFreeConfig b₁ L' =>
      (E.ψ0 (fiberCoordEquiv b₁ L' (W, fiberAxialEquiv b₁ L' p))) ^ 2) =
      fun p => (E.ψ0 (fiberPhysEmbed b₁ L' W p.2)) ^ 2 := by
    funext ⟨u_tree, u_phys⟩
    rw [fiberCoordEquiv_fiberAxialEquiv_eq_gaugeAct,
      principalEigenpair_psi0_gauge_invariant hβ E]
  rw [hpt]
  obtain ⟨M, hM⟩ := E.ψ0.bounded'
  have hint : Integrable (fun p : TreeFreeConfig b₁ L' × PhysFreeConfig b₁ L' =>
      (E.ψ0 (fiberPhysEmbed b₁ L' W p.2)) ^ 2)
      ((treeFreeHaar b₁ L').prod (physFreeHaar b₁ L')) := by
    refine Integrable.of_bound
      ((((E.ψ0.measurable'.comp (measurable_fiberPhysEmbed b₁ L' W)).comp measurable_snd).pow_const 2).aestronglyMeasurable)
      (M ^ 2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : |E.ψ0 (fiberPhysEmbed b₁ L' W p.2)| ≤ M := hM (fiberPhysEmbed b₁ L' W p.2)
    nlinarith [sq_abs (E.ψ0 (fiberPhysEmbed b₁ L' W p.2)), abs_nonneg (E.ψ0 (fiberPhysEmbed b₁ L' W p.2))]
  rw [integral_prod _ hint]
  dsimp only
  rw [integral_const, probReal_univ, one_smul]

/-- `fiberPhysCondLaw E W` is a probability measure for every `W` (`β ≥ 0`). -/
lemma isProbabilityMeasure_fiberPhysCondLaw (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) :
    IsProbabilityMeasure (fiberPhysCondLaw E W) := by
  constructor
  unfold fiberPhysCondLaw
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  obtain ⟨M, hM⟩ := E.ψ0.bounded'
  have hint : Integrable (fun u_phys =>
      (E.ψ0 (fiberPhysEmbed b₁ L' W u_phys)) ^ 2 / coarseMarginalZ E W) (physFreeHaar b₁ L') := by
    refine (Integrable.of_bound
      (((E.ψ0.measurable'.comp (measurable_fiberPhysEmbed b₁ L' W)).pow_const 2).aestronglyMeasurable)
      (M ^ 2) (Eventually.of_forall fun u_phys => ?_)).div_const _
    change ‖(E.ψ0 (fiberPhysEmbed b₁ L' W u_phys)) ^ 2‖ ≤ M ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : |E.ψ0 (fiberPhysEmbed b₁ L' W u_phys)| ≤ M := hM (fiberPhysEmbed b₁ L' W u_phys)
    nlinarith [sq_abs (E.ψ0 (fiberPhysEmbed b₁ L' W u_phys)), abs_nonneg (E.ψ0 (fiberPhysEmbed b₁ L' W u_phys))]
  have hnn : ∀ u_phys, 0 ≤ (E.ψ0 (fiberPhysEmbed b₁ L' W u_phys)) ^ 2 / coarseMarginalZ E W :=
    fun _ => div_nonneg (sq_nonneg _) (coarseMarginalZ_pos E W).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
    integral_div, ← coarseMarginalZ_eq_phys hβ E W, div_self (coarseMarginalZ_pos E W).ne',
    ENNReal.ofReal_one]

/-- **Exact Gauge-Fixed Fiber Expectation Reduction (`fiberCondLaw E W` ↔ `fiberPhysCondLaw E W`):**
    For EVERY bounded measurable `FiberGauge`-invariant observable `f`,
    its expectation under `fiberCondLaw E W` equals identically its expectation under the
    reduced `2 * (b₁³ - 1) * L'³`-link physical fiber law `fiberPhysCondLaw E W`. -/
theorem fiberCondLaw_gaugeInvariant_integral_eq_phys (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L'))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    (hinv : IsFiberGaugeInvariant (b₁ := b₁) (L' := L') f) :
    ∫ u_free, f (fiberCoordEquiv b₁ L' (W, u_free)) ∂(fiberCondLaw E W) =
      ∫ u_phys, f (fiberPhysEmbed b₁ L' W u_phys) ∂(fiberPhysCondLaw E W) := by
  unfold fiberCondLaw fiberPhysCondLaw
  have hm1 : Measurable (fun u_free =>
      ENNReal.ofReal ((E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 / coarseMarginalZ E W)) :=
    ((((E.ψ0.measurable'.comp ((fiberCoordEquiv b₁ L').measurable.comp
      (measurable_const.prodMk measurable_id))).pow_const 2).div_const _).ennreal_ofReal)
  have hm2 : Measurable (fun u_phys =>
      ENNReal.ofReal ((E.ψ0 (fiberPhysEmbed b₁ L' W u_phys)) ^ 2 / coarseMarginalZ E W)) :=
    ((((E.ψ0.measurable'.comp (measurable_fiberPhysEmbed b₁ L' W)).pow_const 2).div_const _).ennreal_ofReal)
  rw [integral_withDensity_eq_integral_toReal_smul hm1 (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hm2 (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hmp := measurePreserving_fiberAxialEquiv b₁ L'
  rw [← hmp.integral_comp (fiberAxialEquiv b₁ L').measurableEmbedding]
  have hpt : (fun p : TreeFreeConfig b₁ L' × PhysFreeConfig b₁ L' =>
      (ENNReal.ofReal ((E.ψ0 (fiberCoordEquiv b₁ L' (W, fiberAxialEquiv b₁ L' p))) ^ 2 /
        coarseMarginalZ E W)).toReal • f (fiberCoordEquiv b₁ L' (W, fiberAxialEquiv b₁ L' p))) =
      fun p => (ENNReal.ofReal ((E.ψ0 (fiberPhysEmbed b₁ L' W p.2)) ^ 2 /
        coarseMarginalZ E W)).toReal • f (fiberPhysEmbed b₁ L' W p.2) := by
    funext ⟨u_tree, u_phys⟩
    rw [fiberCoordEquiv_fiberAxialEquiv_eq_gaugeAct]
    let g_inv_fg : FiberGauge b₁ L' :=
      ⟨gaugeInv (fiberTreeHolonomyFun b₁ L' u_tree), fun X => by
        simp [gaugeInv, fiberTreeHolonomyFun_coarse_eq_one b₁ L' u_tree X]⟩
    rw [principalEigenpair_psi0_gauge_invariant hβ E, hinv g_inv_fg]
  rw [hpt]
  obtain ⟨M_ψ, hM_ψ⟩ := E.ψ0.bounded'
  obtain ⟨M_f, hM_f⟩ := f.bounded'
  have hint : Integrable (fun p : TreeFreeConfig b₁ L' × PhysFreeConfig b₁ L' =>
      (ENNReal.ofReal ((E.ψ0 (fiberPhysEmbed b₁ L' W p.2)) ^ 2 / coarseMarginalZ E W)).toReal •
        f (fiberPhysEmbed b₁ L' W p.2))
      ((treeFreeHaar b₁ L').prod (physFreeHaar b₁ L')) := by
    have hm_int : Measurable (fun p : TreeFreeConfig b₁ L' × PhysFreeConfig b₁ L' =>
        ((E.ψ0 (fiberPhysEmbed b₁ L' W p.2)) ^ 2 / coarseMarginalZ E W) *
          f (fiberPhysEmbed b₁ L' W p.2)) :=
      ((((E.ψ0.measurable'.comp (measurable_fiberPhysEmbed b₁ L' W)).comp measurable_snd).pow_const 2).div_const _).mul
        ((f.measurable'.comp (measurable_fiberPhysEmbed b₁ L' W)).comp measurable_snd)
    have heq_f : (fun p : TreeFreeConfig b₁ L' × PhysFreeConfig b₁ L' =>
        (ENNReal.ofReal ((E.ψ0 (fiberPhysEmbed b₁ L' W p.2)) ^ 2 / coarseMarginalZ E W)).toReal •
          f (fiberPhysEmbed b₁ L' W p.2)) =
        fun p => ((E.ψ0 (fiberPhysEmbed b₁ L' W p.2)) ^ 2 / coarseMarginalZ E W) *
          f (fiberPhysEmbed b₁ L' W p.2) := by
      funext p
      rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (coarseMarginalZ_pos E W).le)]
    rw [heq_f]
    refine Integrable.of_bound hm_int.aestronglyMeasurable
      (M_ψ ^ 2 / coarseMarginalZ E W * M_f) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (coarseMarginalZ_pos E W).le)]
    have h1 : (E.ψ0 (fiberPhysEmbed b₁ L' W p.2)) ^ 2 ≤ M_ψ ^ 2 := by
      have h0 : |E.ψ0 (fiberPhysEmbed b₁ L' W p.2)| ≤ M_ψ := hM_ψ (fiberPhysEmbed b₁ L' W p.2)
      nlinarith [sq_abs (E.ψ0 (fiberPhysEmbed b₁ L' W p.2)), abs_nonneg (E.ψ0 (fiberPhysEmbed b₁ L' W p.2))]
    exact mul_le_mul (div_le_div_of_nonneg_right h1 (coarseMarginalZ_pos E W).le)
      (hM_f _) (abs_nonneg _) (div_nonneg (sq_nonneg _) (coarseMarginalZ_pos E W).le)
  rw [integral_prod _ hint]
  dsimp only
  rw [integral_const, probReal_univ, one_smul]

/-- **Exact Gauge-Fixed Fiber Variance Reduction (`fiberCondLaw E W` ↔ `fiberPhysCondLaw E W`):**
    For EVERY bounded measurable `FiberGauge`-invariant observable `f`,
    its variance under the actual normalized vacuum fibre law `fiberCondLaw E W` equals
    IDENTICALLY its variance under the reduced `2 * (b₁³ - 1) * L'³`-link physical fiber law
    `fiberPhysCondLaw E W`! -/
theorem fiberCondLaw_gaugeInvariant_var_eq_phys (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L'))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    (hinv : IsFiberGaugeInvariant (b₁ := b₁) (L' := L') f) :
    centeredVar (fiberCondLaw E W) (fun u_free => f (fiberCoordEquiv b₁ L' (W, u_free))) =
      centeredVar (fiberPhysCondLaw E W) (fun u_phys => f (fiberPhysEmbed b₁ L' W u_phys)) := by
  unfold centeredVar
  have hmean := fiberCondLaw_gaugeInvariant_integral_eq_phys hβ E W f hinv
  rw [hmean]
  let c := ∫ u_phys, f (fiberPhysEmbed b₁ L' W u_phys) ∂(fiberPhysCondLaw E W)
  let f_sq : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))) :=
    { toFun := fun U => (f U - c) ^ 2
      measurable' := (f.measurable'.sub measurable_const).pow_const 2
      bounded' := by
        obtain ⟨M, hM⟩ := f.bounded'
        refine ⟨(M + |c|) ^ 2, fun U => ?_⟩
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 : |f U - c| ≤ M + |c| := (abs_sub _ _).trans (add_le_add (hM U) le_rfl)
        nlinarith [sq_abs (f U - c), abs_nonneg (f U - c)] }
  have hinv_sq : IsFiberGaugeInvariant (b₁ := b₁) (L' := L') f_sq := by
    intro g U
    change (f (gaugeAct (spatialTorus3D (b₁ * L')) g.1 U) - c) ^ 2 = (f U - c) ^ 2
    rw [hinv g U]
  exact fiberCondLaw_gaugeInvariant_integral_eq_phys hβ E W f_sq hinv_sq

end GaugeFixedFiberReduction

-- ============================================================================
-- Section 6: Good/Exceptional Variance Split, Gauge-Fixed First-Scale Plug-In,
--            & Weak-Coupling Trajectory Scaling Audit
-- ============================================================================

section GoodExceptionalAndScalingAudit

/-- **Exact Good/Exceptional Variance Decomposition on any Probability Space:**
    For any probability measure `μ`, any measurable regular event `S_reg`, any real number
    `c_reg` (in particular, the conditional mean of `h` on `S_reg`), and any bounded measurable `h`:
    `centeredVar μ h ≤ ∫ x in S_reg, (h x - c_reg)² dμ + ∫ x in S_regᶜ, (h x - c_reg)² dμ`.
    When `c_reg = (μ S_reg).toReal⁻¹ * ∫ x in S_reg, h x dμ` (with `μ S_reg > 0`), the first term
    is literally `(μ S_reg).toReal * centeredVar (μ[|S_reg]) h`, and the second term is the
    explicit `μ`-weighted exceptional-region tail `Err_exc`! -/
theorem centeredVar_le_good_add_exceptional {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S_reg : Set Ω} (hS : MeasurableSet S_reg)
    {h : Ω → ℝ} (hh_m : Measurable h) (hh_bd : ∃ M, ∀ x, |h x| ≤ M) (c_reg : ℝ) :
    centeredVar μ h ≤
      (∫ x in S_reg, (h x - c_reg) ^ 2 ∂μ) + (∫ x in S_regᶜ, (h x - c_reg) ^ 2 ∂μ) := by
  have h1 : centeredVar μ h ≤ ∫ x, (h x - c_reg) ^ 2 ∂μ :=
    centeredVar_le_integral_sq_sub hh_m hh_bd c_reg
  obtain ⟨M, hM⟩ := hh_bd
  have hint : Integrable (fun x => (h x - c_reg) ^ 2) μ := by
    refine Integrable.of_bound ((hh_m.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((M + |c_reg|) ^ 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have habs : |h x - c_reg| ≤ M + |c_reg| := (abs_sub _ _).trans (add_le_add (hM x) le_rfl)
    nlinarith [sq_abs (h x - c_reg), abs_nonneg (h x - c_reg)]
  have hsplit : ∫ x, (h x - c_reg) ^ 2 ∂μ =
      (∫ x in S_reg, (h x - c_reg) ^ 2 ∂μ) + (∫ x in S_regᶜ, (h x - c_reg) ^ 2 ∂μ) :=
    (integral_add_compl hS hint).symm
  linarith

/-- **Gauge-Fixed Good/Exceptional First-Scale Coercivity Reduction (Pierre's Milestone `f4e99a159`):**
    On the `FiberGauge`-invariant observable sector, reduces the first physical-scale coercivity
    integral `∫_{Φ₁⁻¹ G_c} (f - π[f | Φ₁])² dπ` directly to:
    1. A gauge-fixed Poincaré inequality on the reduced `2 * (b₁³ - 1) * L'³`-link physical
       fiber law `fiberPhysCondLaw E W` restricted to a regular fiber event `S_reg W`,
    2. An explicit `ψ₀²`-weighted exceptional fiber tail `Err_exc W`, and
    3. Wave 7's separate fibre-to-physical-Doob energy comparison `C_loc_to_doob` (`seq 3949`). -/
theorem firstScale_coercivity_of_physFiber_poincare_and_exc
    {b₁ b₂ L₂ : ℕ} [NeZero b₁] [NeZero b₂] [NeZero L₂] {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * (b₂ * L₂))) β)
    (k : ℕ)
    {G_c : Set (SpatialConfig (spatialTorus3D (b₂ * L₂)))} (hG_c : MeasurableSet G_c)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂)))))
    (hinv : IsFiberGaugeInvariant (b₁ := b₁) (L' := b₂ * L₂) f)
    (E_phys : SpatialConfig (spatialTorus3D (b₂ * L₂)) → ℝ)
    (Err_exc : SpatialConfig (spatialTorus3D (b₂ * L₂)) → ℝ)
    (hE_int : IntegrableOn E_phys G_c (coarseMarginalLaw E))
    (hErr_int : IntegrableOn Err_exc G_c (coarseMarginalLaw E))
    {C_fib C_loc_to_doob : ℝ} (hC_fib : 0 ≤ C_fib)
    (hPhysPoincare : ∀ W ∈ G_c,
      centeredVar (fiberPhysCondLaw E W) (fun u_phys => f (fiberPhysEmbed b₁ (b₂ * L₂) W u_phys)) ≤
        C_fib * E_phys W + Err_exc W)
    (hDissipCmp :
      ∫ W in G_c, E_phys W ∂(coarseMarginalLaw E) ≤ C_loc_to_doob * doobDissip E k f) :
    ∫ U in (phi1 b₁ b₂ L₂) ⁻¹' G_c,
        (f U - (groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U) ^ 2
        ∂(groundStateMeasure E) ≤
      (C_fib * C_loc_to_doob) * doobDissip E k f +
        ∫ W in G_c, Err_exc W ∂(coarseMarginalLaw E) := by
  have hdis := firstScale_fluctuation_setIntegral_eq_avg_fiberCondVar E hG_c f
  change ∫ U in (spatialBlockMap b₁ (b₂ * L₂)) ⁻¹' G_c,
      (f U - (groundStateMeasure E)[fun V => f V |
        MeasurableSpace.comap (spatialBlockMap b₁ (b₂ * L₂)) inferInstance] U) ^ 2
      ∂(groundStateMeasure E) ≤ _
  rw [hdis]
  have hpt : ∀ W ∈ G_c,
      centeredVar (fiberCondLaw E W)
          (fun u_free => f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))) ≤
        C_fib * E_phys W + Err_exc W := by
    intro W hW
    rw [fiberCondLaw_gaugeInvariant_var_eq_phys hβ E W f hinv]
    exact hPhysPoincare W hW
  obtain ⟨M, hM⟩ := f.bounded'
  have hvar_int : IntegrableOn
      (fun W => centeredVar (fiberCondLaw E W)
        (fun u_free => f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))))
      G_c (coarseMarginalLaw E) := by
    -- Reuse the measurability/boundedness of fiber centeredVar from `firstScale_fluctuation_setIntegral_eq_avg_fiberCondVar`.
    -- Directly: `centeredVar (fiberCondLaw E W) h_W ≤ (2 * M)²` and measurable in `W`.
    have hmeas_mean : Measurable (fun W : SpatialConfig (spatialTorus3D (b₂ * L₂)) =>
        ∫ u_free, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) ∂(fiberCondLaw E W)) := by
      have heq : (fun W : SpatialConfig (spatialTorus3D (b₂ * L₂)) =>
          ∫ u_free, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) ∂(fiberCondLaw E W)) =
          fun W => (coarseMarginalZ E W)⁻¹ *
            ∫ u_free, (E.ψ0 (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))) ^ 2 *
              f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) ∂(freeHaar b₁ (b₂ * L₂)) := by
        funext W
        change ∫ u_free, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))
            ∂((freeHaar b₁ (b₂ * L₂)).withDensity
              (fun u_free => ENNReal.ofReal
                ((E.ψ0 (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))) ^ 2 / coarseMarginalZ E W))) = _
        rw [integral_withDensity_eq_integral_toReal_smul
          (show Measurable (fun u_free => ENNReal.ofReal
              ((E.ψ0 (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))) ^ 2 / coarseMarginalZ E W)) from
            (((E.ψ0.measurable'.comp ((fiberCoordEquiv b₁ (b₂ * L₂)).measurable.comp
              (measurable_const.prodMk measurable_id))).pow_const 2).div_const _).ennreal_ofReal)
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun u_free => ?_)
        dsimp only
        rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (coarseMarginalZ_pos E W).le)]
        ring
      rw [heq]
      refine (measurable_coarseMarginalZ E).inv.mul ?_
      have hm_prod : Measurable (fun p : SpatialConfig (spatialTorus3D (b₂ * L₂)) × FreeConfig b₁ (b₂ * L₂) =>
          (E.ψ0 (fiberCoordEquiv b₁ (b₂ * L₂) p)) ^ 2 * f (fiberCoordEquiv b₁ (b₂ * L₂) p)) :=
        ((E.ψ0.measurable'.comp (fiberCoordEquiv b₁ (b₂ * L₂)).measurable).pow_const 2).mul
          (f.measurable'.comp (fiberCoordEquiv b₁ (b₂ * L₂)).measurable)
      exact hm_prod.stronglyMeasurable.integral_prod_right.measurable
    have hmeas_var : Measurable (fun W : SpatialConfig (spatialTorus3D (b₂ * L₂)) =>
        centeredVar (fiberCondLaw E W)
          (fun u_free => f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)))) := by
      have heq : (fun W : SpatialConfig (spatialTorus3D (b₂ * L₂)) =>
          centeredVar (fiberCondLaw E W)
            (fun u_free => f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)))) =
          fun W => (coarseMarginalZ E W)⁻¹ *
            ∫ u_free, (E.ψ0 (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))) ^ 2 *
              (f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) -
                ∫ v, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, v)) ∂(fiberCondLaw E W)) ^ 2
              ∂(freeHaar b₁ (b₂ * L₂)) := by
        funext W
        unfold centeredVar
        change ∫ u_free, (f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) -
            ∫ v, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, v)) ∂(fiberCondLaw E W)) ^ 2
            ∂((freeHaar b₁ (b₂ * L₂)).withDensity
              (fun u_free => ENNReal.ofReal
                ((E.ψ0 (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))) ^ 2 / coarseMarginalZ E W))) = _
        rw [integral_withDensity_eq_integral_toReal_smul
          (show Measurable (fun u_free => ENNReal.ofReal
              ((E.ψ0 (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))) ^ 2 / coarseMarginalZ E W)) from
            (((E.ψ0.measurable'.comp ((fiberCoordEquiv b₁ (b₂ * L₂)).measurable.comp
              (measurable_const.prodMk measurable_id))).pow_const 2).div_const _).ennreal_ofReal)
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun u_free => ?_)
        dsimp only
        rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (coarseMarginalZ_pos E W).le)]
        ring
      rw [heq]
      refine (measurable_coarseMarginalZ E).inv.mul ?_
      have hm_prod : Measurable (fun p : SpatialConfig (spatialTorus3D (b₂ * L₂)) × FreeConfig b₁ (b₂ * L₂) =>
          (E.ψ0 (fiberCoordEquiv b₁ (b₂ * L₂) p)) ^ 2 *
            (f (fiberCoordEquiv b₁ (b₂ * L₂) p) -
              ∫ v, f (fiberCoordEquiv b₁ (b₂ * L₂) (p.1, v)) ∂(fiberCondLaw E p.1)) ^ 2) :=
        ((E.ψ0.measurable'.comp (fiberCoordEquiv b₁ (b₂ * L₂)).measurable).pow_const 2).mul
          (((f.measurable'.comp (fiberCoordEquiv b₁ (b₂ * L₂)).measurable).sub
            (hmeas_mean.comp measurable_fst)).pow_const 2)
      exact hm_prod.stronglyMeasurable.integral_prod_right.measurable
    refine Integrable.of_bound hmeas_var.aestronglyMeasurable ((2 * M) ^ 2) (Eventually.of_forall fun W => ?_)
    rw [Real.norm_of_nonneg (centeredVar_nonneg _ _)]
    have hmean_bd : |∫ u_free, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) ∂(fiberCondLaw E W)| ≤ M := by
      have hint_f : Integrable (fun u_free => f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)))
          (fiberCondLaw E W) :=
        Integrable.of_bound
          ((f.measurable'.comp ((fiberCoordEquiv b₁ (b₂ * L₂)).measurable.comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
          M (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hM _)
      calc |∫ u_free, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) ∂(fiberCondLaw E W)|
          ≤ ∫ u_free, |f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))| ∂(fiberCondLaw E W) :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _u, M ∂(fiberCondLaw E W) := integral_mono hint_f.abs (integrable_const M) fun _ => hM _
        _ = M := by simp [probReal_univ]
    have hsq_bd : ∀ u_free,
        (f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) -
          ∫ v, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, v)) ∂(fiberCondLaw E W)) ^ 2 ≤ (2 * M) ^ 2 := by
      intro u_free
      have habs : |f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) -
          ∫ v, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, v)) ∂(fiberCondLaw E W)| ≤ 2 * M := by
        calc _ ≤ |f _| + |∫ v, f _ ∂(fiberCondLaw E W)| := abs_sub _ _
          _ ≤ M + M := add_le_add (hM _) hmean_bd
          _ = 2 * M := by ring
      nlinarith [sq_abs (f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) -
          ∫ v, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, v)) ∂(fiberCondLaw E W)),
        abs_nonneg (f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) -
          ∫ v, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, v)) ∂(fiberCondLaw E W))]
    calc centeredVar (fiberCondLaw E W) (fun u_free => f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)))
        ≤ ∫ _u, (2 * M) ^ 2 ∂(fiberCondLaw E W) := by
            unfold centeredVar
            refine integral_mono ?_ (integrable_const _) hsq_bd
            refine Integrable.of_bound
              ((((f.measurable'.comp ((fiberCoordEquiv b₁ (b₂ * L₂)).measurable.comp
                (measurable_const.prodMk measurable_id))).sub measurable_const).pow_const 2).aestronglyMeasurable)
              ((2 * M) ^ 2) (Eventually.of_forall fun u_free => by
                rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_bd u_free)
      _ = (2 * M) ^ 2 := by simp [probReal_univ]
  have hrhs_int : IntegrableOn (fun W => C_fib * E_phys W + Err_exc W) G_c (coarseMarginalLaw E) :=
    (hE_int.const_mul C_fib).add hErr_int
  have hmono : ∫ W in G_c,
        centeredVar (fiberCondLaw E W) (fun u_free => f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)))
        ∂(coarseMarginalLaw E) ≤
      ∫ W in G_c, (C_fib * E_phys W + Err_exc W) ∂(coarseMarginalLaw E) :=
    setIntegral_mono_on hvar_int hrhs_int hG_c hpt
  rw [integral_add (hE_int.const_mul C_fib) hErr_int, integral_const_mul] at hmono
  have hmul : C_fib * ∫ W in G_c, E_phys W ∂(coarseMarginalLaw E) ≤
      (C_fib * C_loc_to_doob) * doobDissip E k f := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hDissipCmp hC_fib
  linarith

/-- **Sharpened Gauge-Fixed Finite-Scale Oscillation on `fiberPhysCondLaw E W`:**
    Because `fiberPhysEmbed W u_phys` fixes all `(b₁³ - 1) * L'³` axial-tree links to `1`
    and all `3 * L'³` closing links to `W e_c`, ANY two physical fiber configurations
    `u_phys, u_phys'` agree outside the `2 * (b₁³ - 1) * L'³` physical free edges — strictly
    eliminating 1/3 of all free degrees of freedom (the entire `G_fiber` gauge orbit) from
    the `ψ₀²` oscillation bound (`exp(-24 * |β| * (b₁³ - 1) * L'³)` vs `exp(-36 * |β| * (b₁³ - 1) * L'³)`). -/
theorem psi0_sq_physFiber_ratio_ge
    {b₁ L' : ℕ} [NeZero b₁] [NeZero L'] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L'))
    (u_phys u_phys' : PhysFreeConfig b₁ L') :
    Real.exp (-(24 * |β| * ((b₁ ^ 3 - 1) * L' ^ 3 : ℕ))) *
        (E.ψ0 (fiberPhysEmbed b₁ L' W u_phys)) ^ 2 ≤
      (E.ψ0 (fiberPhysEmbed b₁ L' W u_phys')) ^ 2 := by
  let A : Finset (spatialTorus3D (b₁ * L')).Edge :=
    Finset.univ.filter fun e => ∃ h : e ∉ closingEdges b₁ L',
      (⟨e, h⟩ : FreeEdge b₁ L') ∉ fiberAxialTreeEdges b₁ L'
  have hcard : A.card = 2 * (b₁ ^ 3 - 1) * L' ^ 3 := by
    rw [← physFreeEdge_card b₁ L']
    refine Finset.card_bij (fun e he =>
      ⟨⟨e, (Finset.mem_filter.mp he).2.choose⟩, (Finset.mem_filter.mp he).2.choose_spec⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg (fun x : PhysFreeEdge b₁ L' => x.1.1) h) ?_
    intro ⟨⟨e, hnc⟩, hnt⟩ _
    refine ⟨e, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hnc, hnt⟩⟩
  have hagree : ∀ e ∉ A, fiberPhysEmbed b₁ L' W u_phys' e = fiberPhysEmbed b₁ L' W u_phys e := by
    intro e he
    by_cases hcl : e ∈ closingEdges b₁ L'
    · rcases Finset.mem_image.mp hcl with ⟨e_c, _, rfl⟩
      rw [fiberPhysEmbed_closing_eq_coarse, fiberPhysEmbed_closing_eq_coarse]
    · have ht : (⟨e, hcl⟩ : FreeEdge b₁ L') ∈ fiberAxialTreeEdges b₁ L' := by
        by_contra hnt
        exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hcl, hnt⟩⟩)
      unfold fiberPhysEmbed
      rw [fiberCoordEquiv_apply_free b₁ L' W _ e hcl, fiberCoordEquiv_apply_free b₁ L' W _ e hcl]
      simp [physToFreeByOne, dif_pos ht]
  have h1 := principalEigenpair_psi0_ratio_ge_of_agree_outside E
    (A := A) (V := fiberPhysEmbed b₁ L' W u_phys) (V' := fiberPhysEmbed b₁ L' W u_phys') hagree
  rw [hcard] at h1
  have hcast : (-6 * |β| * ((2 * (b₁ ^ 3 - 1) * L' ^ 3 : ℕ) : ℝ)) =
      -(12 * |β| * (((b₁ ^ 3 - 1) * L' ^ 3 : ℕ) : ℝ)) := by
    push_cast; ring
  rw [hcast] at h1
  have hpos1 : 0 ≤ Real.exp (-(12 * |β| * (((b₁ ^ 3 - 1) * L' ^ 3 : ℕ) : ℝ))) *
      E.ψ0 (fiberPhysEmbed b₁ L' W u_phys) :=
    mul_nonneg (Real.exp_pos _).le (E.ψ0_pos _).le
  have hsq := pow_le_pow_left₀ hpos1 h1 2
  have hexp : (Real.exp (-(12 * |β| * (((b₁ ^ 3 - 1) * L' ^ 3 : ℕ) : ℝ)))) ^ 2 =
      Real.exp (-(24 * |β| * (((b₁ ^ 3 - 1) * L' ^ 3 : ℕ) : ℝ))) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  calc Real.exp (-(24 * |β| * (((b₁ ^ 3 - 1) * L' ^ 3 : ℕ) : ℝ))) *
          (E.ψ0 (fiberPhysEmbed b₁ L' W u_phys)) ^ 2
      = (Real.exp (-(12 * |β| * (((b₁ ^ 3 - 1) * L' ^ 3 : ℕ) : ℝ))) *
          E.ψ0 (fiberPhysEmbed b₁ L' W u_phys)) ^ 2 := by rw [mul_pow, hexp]
    _ ≤ (E.ψ0 (fiberPhysEmbed b₁ L' W u_phys')) ^ 2 := hsq

/-- **Exact 1-Edge Fine Support in the Fiber-Axial Gauge:**
    Because all skeleton prefix links are fixed to `1` in `fiberPhysEmbed W u_phys`, updating a
    single physical transverse link `e_p : PhysFreeEdge b₁ L'` leaves EVERY other fine link
    (including all closing links `W e_c`) strictly unchanged! This halves the fine support from
    `≤ 2` (un-gauge-fixed `freeEdgeAffectedFineEdges`) to exactly `1`. -/
theorem fiberPhysEmbed_update_agree_outside_single
    {b₁ L' : ℕ} [NeZero b₁] [NeZero L']
    (W : SpatialConfig (spatialTorus3D L')) (u_phys : PhysFreeConfig b₁ L')
    (e_p : PhysFreeEdge b₁ L') (g : SU2Mat)
    {e : (spatialTorus3D (b₁ * L')).Edge} (he : e ∉ ({e_p.1.1} : Finset _)) :
    fiberPhysEmbed b₁ L' W (Function.update u_phys e_p g) e =
      fiberPhysEmbed b₁ L' W u_phys e := by
  by_cases hcl : e ∈ closingEdges b₁ L'
  · rcases Finset.mem_image.mp hcl with ⟨e_c, _, rfl⟩
    rw [fiberPhysEmbed_closing_eq_coarse, fiberPhysEmbed_closing_eq_coarse]
  · unfold fiberPhysEmbed
    rw [fiberCoordEquiv_apply_free b₁ L' W _ e hcl, fiberCoordEquiv_apply_free b₁ L' W _ e hcl]
    dsimp only [physToFreeByOne]
    by_cases ht : (⟨e, hcl⟩ : FreeEdge b₁ L') ∈ fiberAxialTreeEdges b₁ L'
    · rw [dif_pos ht, dif_pos ht]
    · rw [dif_neg ht, dif_neg ht]
      apply Function.update_of_ne
      intro heq
      apply he
      rw [Finset.mem_singleton]
      exact congrArg (fun x : PhysFreeEdge b₁ L' => x.1.1) heq

/-- **Halved Single-Coordinate `ψ₀²` Oscillation in the Fiber-Axial Gauge (`exp(-12 |β|)`):**
    Updating a single physical transverse link `e_p` incurs at most `exp(-12 |β|)` in `ψ₀²`
    (halving the un-gauge-fixed `exp(-24 |β|)` loss of `SU2StraightLinkFiberDirichletBridge`). -/
theorem psi0_sq_physFiber_singleUpdate_ratio_ge
    {b₁ L' : ℕ} [NeZero b₁] [NeZero L'] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (u_phys : PhysFreeConfig b₁ L')
    (e_p : PhysFreeEdge b₁ L') (g : SU2Mat) :
    Real.exp (-(12 * |β|)) * (E.ψ0 (fiberPhysEmbed b₁ L' W u_phys)) ^ 2 ≤
      (E.ψ0 (fiberPhysEmbed b₁ L' W (Function.update u_phys e_p g))) ^ 2 := by
  have h1 := principalEigenpair_psi0_ratio_ge_of_agree_outside E
    (A := {e_p.1.1})
    (V := fiberPhysEmbed b₁ L' W u_phys)
    (V' := fiberPhysEmbed b₁ L' W (Function.update u_phys e_p g))
    (fun e he => fiberPhysEmbed_update_agree_outside_single W u_phys e_p g he)
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at h1
  have hpos1 : 0 ≤ Real.exp (-6 * |β|) * E.ψ0 (fiberPhysEmbed b₁ L' W u_phys) :=
    mul_nonneg (Real.exp_pos _).le (E.ψ0_pos _).le
  have hsq := pow_le_pow_left₀ hpos1 h1 2
  have hexp : (Real.exp (-6 * |β|)) ^ 2 = Real.exp (-(12 * |β|)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  calc Real.exp (-(12 * |β|)) * (E.ψ0 (fiberPhysEmbed b₁ L' W u_phys)) ^ 2
      = (Real.exp (-6 * |β|) * E.ψ0 (fiberPhysEmbed b₁ L' W u_phys)) ^ 2 := by rw [mul_pow, hexp]
    _ ≤ (E.ψ0 (fiberPhysEmbed b₁ L' W (Function.update u_phys e_p g))) ^ 2 := hsq

/-- Exterior σ-algebra on `PhysFreeConfig b₁ L'` holding all physical links except `e_p` fixed. -/
@[reducible] def physExtSigma (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] (e_p : PhysFreeEdge b₁ L') :
    MeasurableSpace (PhysFreeConfig b₁ L') :=
  MeasurableSpace.comap (fun u_phys : PhysFreeConfig b₁ L' => fun e : {x : PhysFreeEdge b₁ L' // x ≠ e_p} => u_phys e.1) inferInstance

lemma physExtSigma_le (b₁ L' : ℕ) [NeZero b₁] [NeZero L'] (e_p : PhysFreeEdge b₁ L') :
    physExtSigma b₁ L' e_p ≤ (inferInstance : MeasurableSpace (PhysFreeConfig b₁ L')) :=
  (measurable_pi_lambda _ fun e => measurable_pi_apply e.1).comap_le

/-- **Actual Gauge-Fixed Single-Coordinate Fibre Poincaré Inequality (`fiberPhysCondLaw E W`):**
    For EVERY `β ≥ 0`, every coarse config `W`, and every bounded measurable `h` on `PhysFreeConfig b₁ L'`:
    `l2Var (fiberPhysCondLaw E W) h ≤ exp(48 * |β| * (b₁³ - 1) * L'³) * ∑ e_p : PhysFreeEdge b₁ L', ∫ (h - (fiberPhysCondLaw E W)[h | physExtSigma e_p])² ∂(fiberPhysCondLaw E W)`.
    - Strictly eliminates 1/3 of all free degrees of freedom (`2 (b₁³ - 1) L'³` vs `3 (b₁³ - 1) L'³`)
      and halves the single-coordinate `ψ₀²` oscillation (`exp(-12 |β|)` vs `exp(-24 |β|)`).
    - Makes the exact cutoff/volume scaling `exp(48 * |β| * (b₁³ - 1) * L'³)` transparent
      (growing super-polynomially as `(ℓ/a)³ L'³ log(1/a)` along `a b(a) → ℓ`, `β(a) ~ log(1/a)`). -/
theorem physFiber_poincare_finiteScale
    {b₁ L' : ℕ} [NeZero b₁] [NeZero L'] {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L'))
    (h : BoundedMeasurableObs (PhysFreeConfig b₁ L')) :
    l2Var (fiberPhysCondLaw E W) h ≤
      Real.exp (48 * |β| * (((b₁ ^ 3 - 1) * L' ^ 3 : ℕ) : ℝ)) *
        ∑ e_p : PhysFreeEdge b₁ L',
          ∫ u_phys, (h u_phys - (fiberPhysCondLaw E W)[(h : PhysFreeConfig b₁ L' → ℝ) |
            physExtSigma b₁ L' e_p] u_phys) ^ 2 ∂(fiberPhysCondLaw E W) := by
  haveI : IsProbabilityMeasure (fiberPhysCondLaw E W) := isProbabilityMeasure_fiberPhysCondLaw hβ E W
  -- Step 1: Exact product-Haar Efron–Stein tensorization on `physFreeHaar b₁ L'` by lifting `h`
  -- to `sliceHaar (spatialTorus3D (b₁ * L'))` and applying `sliceHaar_var_le_sum_extCondVar_of_cover`!
  have hhaar_tens : l2Var (physFreeHaar b₁ L') h ≤
      ∑ e_p : PhysFreeEdge b₁ L',
        ∫ u_phys, (h u_phys - (physFreeHaar b₁ L')[(h : PhysFreeConfig b₁ L' → ℝ) |
          physExtSigma b₁ L' e_p] u_phys) ^ 2 ∂(physFreeHaar b₁ L') := by
    let S := spatialTorus3D (b₁ * L')
    let proj : SpatialConfig S → PhysFreeConfig b₁ L' := fun U e_p => U e_p.1.1
    have hproj_mp : MeasurePreserving proj (sliceHaar S) (physFreeHaar b₁ L') := by
      -- Split `sliceHaar S` into `PhysFreeEdge` and its complement via `piEquivPiSubtypeProd`.
      let pPred : S.Edge → Prop := fun e => ∃ hnc : e ∉ closingEdges b₁ L',
        (⟨e, hnc⟩ : FreeEdge b₁ L') ∉ fiberAxialTreeEdges b₁ L'
      letI : DecidablePred pPred := fun e => Classical.dec (pPred e)
      let eSub : {e : S.Edge // pPred e} ≃ PhysFreeEdge b₁ L' :=
        { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          invFun := fun y => ⟨y.1.1, ⟨y.1.2, y.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsplit : MeasurePreserving
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S.Edge => SU2Mat) pPred)
          (sliceHaar S)
          ((Measure.pi fun _ : {e : S.Edge // pPred e} => su2Haar).prod
            (Measure.pi fun _ : {e : S.Edge // ¬ pPred e} => su2Haar)) := by
        unfold sliceHaar
        convert measurePreserving_piEquivPiSubtypeProd (fun _ : S.Edge => su2Haar) pPred
      have hfst : MeasurePreserving Prod.fst
          ((Measure.pi fun _ : {e : S.Edge // pPred e} => su2Haar).prod
            (Measure.pi fun _ : {e : S.Edge // ¬ pPred e} => su2Haar))
          (Measure.pi fun _ : {e : S.Edge // pPred e} => su2Haar) :=
        MeasureTheory.measurePreserving_fst
      have hcongr : MeasurePreserving
          (MeasurableEquiv.piCongrLeft (fun _ : PhysFreeEdge b₁ L' => SU2Mat) eSub)
          (Measure.pi fun _ : {e : S.Edge // pPred e} => su2Haar)
          (physFreeHaar b₁ L') := by
        unfold physFreeHaar
        exact measurePreserving_piCongrLeft (fun _ => su2Haar) eSub
      have hcomp := hcongr.comp (hfst.comp hsplit)
      have heq : (⇑(MeasurableEquiv.piCongrLeft (fun _ : PhysFreeEdge b₁ L' => SU2Mat) eSub) ∘
          Prod.fst ∘ ⇑(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S.Edge => SU2Mat) pPred)) = proj := by
        funext U e_p
        simp [proj, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eSub]
      rwa [heq] at hcomp
    let H : BoundedMeasurableObs (SpatialConfig S) :=
      { toFun := fun U => h (proj U)
        measurable' := h.measurable'.comp hproj_mp.measurable
        bounded' := by obtain ⟨M, hM⟩ := h.bounded'; exact ⟨M, fun U => hM _⟩ }
    have hvar_eq : l2Var (sliceHaar S) H = l2Var (physFreeHaar b₁ L') h := by
      unfold l2Var l2Mean
      have hmean : ∫ U, H U ∂(sliceHaar S) = ∫ u, h u ∂(physFreeHaar b₁ L') := by
        change ∫ U, h (proj U) ∂(sliceHaar S) = ∫ u, h u ∂(physFreeHaar b₁ L')
        rw [← integral_map hproj_mp.measurable.aemeasurable
          (show Measurable (⇑h) from h.measurable').aestronglyMeasurable, hproj_mp.map_eq]
      rw [hmean]
      change ∫ U, (h (proj U) - ∫ v, h v ∂(physFreeHaar b₁ L')) ^ 2 ∂(sliceHaar S) = _
      have hsq_m : Measurable (fun u : PhysFreeConfig b₁ L' =>
          (h u - ∫ v, h v ∂(physFreeHaar b₁ L')) ^ 2) :=
        ((show Measurable (⇑h) from h.measurable').sub measurable_const).pow_const 2
      rw [← integral_map hproj_mp.measurable.aemeasurable hsq_m.aestronglyMeasurable, hproj_mp.map_eq]
    have hcov : (Finset.univ : Finset S.Edge).biUnion (fun e => ({e} : Finset S.Edge)) = Finset.univ := by
      ext e; simp
    have hslice := sliceHaar_var_le_sum_extCondVar_of_cover S (fun e => ({e} : Finset S.Edge)) hcov H
    rw [hvar_eq] at hslice
    refine hslice.trans ?_
    -- Split the sum over `S.Edge` into `PhysFreeEdge` (matching `physExtSigma`) and non-physical edges (= 0!).
    let physSet : Finset S.Edge :=
      Finset.univ.image (fun e_p : PhysFreeEdge b₁ L' => e_p.1.1)
    have hsum_split :
        ∑ e : S.Edge, ∫ U, (H U - (sliceHaar S)[(H : SpatialConfig S → ℝ) |
            spatialExtSigma S {e}] U) ^ 2 ∂(sliceHaar S) =
        ∑ e ∈ physSet, ∫ U, (H U - (sliceHaar S)[(H : SpatialConfig S → ℝ) |
            spatialExtSigma S {e}] U) ^ 2 ∂(sliceHaar S) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot => ?_
      -- Since `e` is not a `PhysFreeEdge`, `H` is `spatialExtSigma S {e}`-measurable!
      have hH_meas : StronglyMeasurable[spatialExtSigma S {e}] (H : SpatialConfig S → ℝ) := by
        let H_ext : ({x : S.Edge // x ∉ ({e} : Finset S.Edge)} → SU2Mat) → ℝ :=
          fun u_ext => h (fun e_p => u_ext ⟨e_p.1.1, by
            intro hmem
            rw [Finset.mem_singleton] at hmem
            exact hnot (Finset.mem_image.mpr ⟨e_p, Finset.mem_univ _, hmem⟩)⟩)
        have hm_ext : Measurable H_ext :=
          h.measurable'.comp (measurable_pi_lambda _ fun e_p => measurable_pi_apply _)
        have hcomp : (H : SpatialConfig S → ℝ) = H_ext ∘ spatialExtProj S {e} := rfl
        rw [hcomp]
        exact (hm_ext.comp (comap_measurable (spatialExtProj S {e}))).stronglyMeasurable
      have hH_int : Integrable (H : SpatialConfig S → ℝ) (sliceHaar S) :=
        (memLp_boundedObs (μ := sliceHaar S) H).integrable one_le_two
      rw [condExp_of_stronglyMeasurable (spatialExtSigma_le S {e}) hH_meas hH_int]
      have hz : (fun U => (H U - H U) ^ 2) = fun _ => 0 := by funext _; ring
      rw [hz, integral_zero]
    rw [hsum_split]
    have hsum_bij :
        ∑ e ∈ physSet, ∫ U, (H U - (sliceHaar S)[(H : SpatialConfig S → ℝ) |
            spatialExtSigma S {e}] U) ^ 2 ∂(sliceHaar S) =
        ∑ e_p : PhysFreeEdge b₁ L',
          ∫ U, (H U - (sliceHaar S)[(H : SpatialConfig S → ℝ) |
            spatialExtSigma S {e_p.1.1}] U) ^ 2 ∂(sliceHaar S) := by
      refine Finset.sum_image fun a _ b _ hab => ?_
      exact Subtype.ext (Subtype.ext hab)
    rw [hsum_bij]
    refine Finset.sum_le_sum fun e_p _ => ?_
    -- By `L²`-projection optimality under `sliceHaar S`: since `u_phys ↦ (physFreeHaar)[h | physExtSigma e_p]`
    -- composed with `proj` is `spatialExtSigma S {e_p.1.1}`-measurable,
    -- `∫ (H - E[H | spatialExtSigma {e_p}])² ≤ ∫ (H - E[h | physExtSigma e_p] ∘ proj)² = ∫ (h - E[h | physExtSigma e_p])²`!
    let g_p : PhysFreeConfig b₁ L' → ℝ :=
      (physFreeHaar b₁ L')[(h : PhysFreeConfig b₁ L' → ℝ) | physExtSigma b₁ L' e_p]
    have hg_sm : StronglyMeasurable[physExtSigma b₁ L' e_p] g_p := stronglyMeasurable_condExp
    have hle_comap : MeasurableSpace.comap proj (physExtSigma b₁ L' e_p) ≤ spatialExtSigma S {e_p.1.1} := by
      unfold physExtSigma spatialExtSigma
      rw [MeasurableSpace.comap_comp]
      have hfact : (fun u_phys : PhysFreeConfig b₁ L' => fun e : {x : PhysFreeEdge b₁ L' // x ≠ e_p} => u_phys e.1) ∘ proj =
          (fun (u_ext : {x : S.Edge // x ∉ ({e_p.1.1} : Finset S.Edge)} → SU2Mat)
            (e : {x : PhysFreeEdge b₁ L' // x ≠ e_p}) =>
              u_ext ⟨e.1.1.1, by
                intro hmem; rw [Finset.mem_singleton] at hmem
                exact e.2 (Subtype.ext (Subtype.ext hmem))⟩) ∘ spatialExtProj S {e_p.1.1} := rfl
      rw [hfact, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        ((measurable_pi_lambda _ fun e => measurable_pi_apply _).comap_le)
    have hg_lift_sm : StronglyMeasurable[spatialExtSigma S {e_p.1.1}] (g_p ∘ proj) :=
      (hg_sm.comp_measurable (comap_measurable proj)).mono hle_comap
    have hg_lp_phys : MemLp g_p 2 (physFreeHaar b₁ L') :=
      (memLp_boundedObs (μ := physFreeHaar b₁ L') h).condExp one_le_two
    have hg_lp_slice : MemLp (g_p ∘ proj) 2 (sliceHaar S) :=
      hg_lp_phys.comp_measurePreserving hproj_mp
    have hH_lp : MemLp (H : SpatialConfig S → ℝ) 2 (sliceHaar S) :=
      memLp_boundedObs (μ := sliceHaar S) H
    have hpy := integral_sq_sub_eq_condVar_add (spatialExtSigma_le S {e_p.1.1}) hH_lp hg_lp_slice hg_lift_sm
    have hcv : ∫ U, Var[(H : SpatialConfig S → ℝ); sliceHaar S | spatialExtSigma S {e_p.1.1}] U ∂(sliceHaar S) =
        ∫ U, (H U - (sliceHaar S)[(H : SpatialConfig S → ℝ) | spatialExtSigma S {e_p.1.1}] U) ^ 2 ∂(sliceHaar S) := by
      unfold condVar
      exact integral_condExp (spatialExtSigma_le S {e_p.1.1})
    rw [hcv] at hpy
    have hnn : 0 ≤ ∫ U, ((sliceHaar S)[(H : SpatialConfig S → ℝ) | spatialExtSigma S {e_p.1.1}] U - (g_p ∘ proj) U) ^ 2
        ∂(sliceHaar S) := integral_nonneg fun _ => sq_nonneg _
    have hpull : ∫ U, (H U - (g_p ∘ proj) U) ^ 2 ∂(sliceHaar S) =
        ∫ u_phys, (h u_phys - g_p u_phys) ^ 2 ∂(physFreeHaar b₁ L') := by
      change ∫ U, (h (proj U) - g_p (proj U)) ^ 2 ∂(sliceHaar S) = _
      have hsq_m : AEStronglyMeasurable (fun u_phys : PhysFreeConfig b₁ L' => (h u_phys - g_p u_phys) ^ 2)
          (Measure.map proj (sliceHaar S)) := by
        rw [hproj_mp.map_eq]
        exact (((show Measurable (⇑h) from h.measurable').aestronglyMeasurable.sub
          (hg_sm.mono (physExtSigma_le b₁ L' e_p)).aestronglyMeasurable).pow 2)
      rw [← integral_map hproj_mp.measurable.aemeasurable hsq_m, hproj_mp.map_eq]
    linarith
  -- Step 2: Apply Holley–Stroock density sandwich `l2Var_le_ratio_mul_sum_condVar_of_density_sandwich`
  -- with `W_min = exp(-24 |β| (b₁³ - 1) L'³) * Z`, `W_max = exp(24 |β| (b₁³ - 1) L'³) * Z`,
  -- ratio `W_max / W_min = exp(48 |β| (b₁³ - 1) L'³)`!
  let Z := coarseMarginalZ E W
  let C_exp := Real.exp (24 * |β| * (((b₁ ^ 3 - 1) * L' ^ 3 : ℕ) : ℝ))
  let W_fn : PhysFreeConfig b₁ L' → ℝ := fun u_phys => (E.ψ0 (fiberPhysEmbed b₁ L' W u_phys)) ^ 2
  have hZ_pos : 0 < Z := coarseMarginalZ_pos E W
  have hZ_eq : ∫ u_phys, W_fn u_phys ∂(physFreeHaar b₁ L') = Z :=
    (coarseMarginalZ_eq_phys hβ E W).symm
  have hW_m : Measurable W_fn :=
    (E.ψ0.measurable'.comp (measurable_fiberPhysEmbed b₁ L' W)).pow_const 2
  have hW_int : Integrable W_fn (physFreeHaar b₁ L') := by
    obtain ⟨M, hM⟩ := E.ψ0.bounded'
    refine Integrable.of_bound hW_m.aestronglyMeasurable (M ^ 2) (Eventually.of_forall fun u_phys => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : |E.ψ0 (fiberPhysEmbed b₁ L' W u_phys)| ≤ M := hM (fiberPhysEmbed b₁ L' W u_phys)
    nlinarith [sq_abs (E.ψ0 (fiberPhysEmbed b₁ L' W u_phys)), abs_nonneg (E.ψ0 (fiberPhysEmbed b₁ L' W u_phys))]
  have hW_lo : ∀ u_phys, C_exp⁻¹ * Z ≤ W_fn u_phys := by
    intro u_phys
    have h1 : ∫ u', Real.exp (-(24 * |β| * (((b₁ ^ 3 - 1) * L' ^ 3 : ℕ) : ℝ))) * W_fn u'
          ∂(physFreeHaar b₁ L') ≤
        ∫ _u', W_fn u_phys ∂(physFreeHaar b₁ L') :=
      integral_mono (hW_int.const_mul _) (integrable_const _)
        fun u' => psi0_sq_physFiber_ratio_ge E W u' u_phys
    rw [integral_const_mul, hZ_eq, integral_const, probReal_univ, one_smul, Real.exp_neg] at h1
    exact h1
  have hW_hi : ∀ u_phys, W_fn u_phys ≤ C_exp * Z := by
    intro u_phys
    have h1 : ∫ _u', Real.exp (-(24 * |β| * (((b₁ ^ 3 - 1) * L' ^ 3 : ℕ) : ℝ))) * W_fn u_phys
          ∂(physFreeHaar b₁ L') ≤
        ∫ u', W_fn u' ∂(physFreeHaar b₁ L') :=
      integral_mono (integrable_const _) hW_int
        fun u' => psi0_sq_physFiber_ratio_ge E W u_phys u'
    rw [integral_const, probReal_univ, one_smul, hZ_eq, Real.exp_neg] at h1
    have hC_pos : 0 < C_exp := Real.exp_pos _
    have h2 := mul_le_mul_of_nonneg_left h1 hC_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at h2
  have hhs := l2Var_le_ratio_mul_sum_condVar_of_density_sandwich
    (ν := physFreeHaar b₁ L') (W := W_fn) (Z := Z)
    (W_min := C_exp⁻¹ * Z) (W_max := C_exp * Z)
    hW_m (mul_pos (inv_pos.mpr (Real.exp_pos _)) hZ_pos) hZ_pos hW_lo hW_hi hZ_eq
    (physExtSigma b₁ L') (physExtSigma_le b₁ L') h hhaar_tens
  have hratio : (C_exp * Z) / (C_exp⁻¹ * Z) =
      Real.exp (48 * |β| * (((b₁ ^ 3 - 1) * L' ^ 3 : ℕ) : ℝ)) := by
    have hC_pos : 0 < C_exp := Real.exp_pos _
    have h1 : (C_exp * Z) / (C_exp⁻¹ * Z) = C_exp * C_exp := by
      field_simp [hZ_pos.ne', hC_pos.ne']
    rw [h1]
    dsimp only [C_exp]
    rw [← Real.exp_add]
    congr 1; ring
  rw [hratio] at hhs
  exact hhs

/-- **Concrete Weak-Coupling Trajectory Obstruction for Single-Scale Collar Regularity:**
    Along ANY fixed-physical-block-width trajectory `a(k) → 0⁺`, `b(k) ≥ c_ℓ / a(k)` (so
    `a(k) * b(k) → ℓ > 0`) with asymptotic-freedom coupling `1 ≤ β(k) ≤ C_β * log(1 / a(k))`,
    the existing single-scale Bałaban collar failure constant `etaCol d (b k) (β k) (p k)`
    diverges to `+∞` for EVERY admissible threshold `p(k)` (`b(k)² * p(k)² ≤ β(k)`).
    Consequently, existing single-scale collar regularity CANNOT directly certify regularity
    of an entire physical-width `b(a) ~ ℓ/a` vacuum fibre in one step — cutoff-uniform
    control of `fiberPhysCondLaw E W` needs a sharper comparison. Multiscale
    contraction and localized density estimates are candidate approaches. -/
theorem singleScale_collar_vacuous_on_physical_fiber_trajectory
    {d : ℕ} (hd : 2 ≤ d)
    {a β p : ℕ → ℝ} {b : ℕ → ℕ} {c_ℓ C_β : ℝ}
    (hc_ℓ : 0 < c_ℓ) (hC_β : 0 < C_β)
    (ha_pos : ∀ k, 0 < a k) (ha_tendsto : Tendsto a atTop (nhds 0))
    (hb2 : ∀ k, 2 ≤ b k)
    (hb_phys : ∀ k, c_ℓ / a k ≤ (b k : ℝ))
    (hβ_ge1 : ∀ k, 1 ≤ β k)
    (hβ_af : ∀ k, β k ≤ C_β * Real.log (1 / a k))
    (hp_pos : ∀ k, 0 < p k)
    (hsmall : ∀ k, (b k : ℝ) ^ 2 * (p k) ^ 2 ≤ β k) :
    Tendsto (fun k => etaCol d (b k) (β k) (p k)) atTop atTop :=
  etaCol_tendsto_atTop_fixed_physical_width hd a β p b hc_ℓ hC_β one_pos
    ha_pos ha_tendsto hb2 hb_phys hβ_ge1 hβ_af hp_pos (fun k => by simpa using hsmall k)

end GoodExceptionalAndScalingAudit

#print axioms principalEigenpair_psi0_gauge_invariant
#print axioms spatialBlockMap_fiberGaugeAct
#print axioms isFiberAxialTreeEdge_not_mem_closingEdges
#print axioms fiberAxialTreeEdges_card
#print axioms physFreeEdge_card
#print axioms fiberTreeHolonomyFun_tree_step
#print axioms prefixProd_physToFreeByOne_eq_one
#print axioms fiberPhysEmbed_closing_eq_coarse
#print axioms fiberCoordEquiv_fiberAxialEquiv_eq_gaugeAct
#print axioms measurePreserving_fiberAxialEquiv
#print axioms coarseMarginalZ_eq_phys
#print axioms fiberCondLaw_gaugeInvariant_integral_eq_phys
#print axioms fiberCondLaw_gaugeInvariant_var_eq_phys
#print axioms centeredVar_le_good_add_exceptional
#print axioms firstScale_coercivity_of_physFiber_poincare_and_exc
#print axioms psi0_sq_physFiber_ratio_ge
#print axioms fiberPhysEmbed_update_agree_outside_single
#print axioms psi0_sq_physFiber_singleUpdate_ratio_ge
#print axioms physFiber_poincare_finiteScale
#print axioms singleScale_collar_vacuous_on_physical_fiber_trajectory

end

end MathIR.YM.SU2FiberGaugeFixedPoincare
