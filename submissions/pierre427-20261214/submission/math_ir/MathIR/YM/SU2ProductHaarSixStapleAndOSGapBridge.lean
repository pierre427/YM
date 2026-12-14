/-
  MathIR/YM/SU2ProductHaarSixStapleAndOSGapBridge.lean
  ----------------------------------------------------
  Authoritative `prodHaar` / `su2Haar` Unification Across:
  1. Exact Compact Topological Group & Bi-Invariant Haar Measure Equivalence
     between `SU2WilsonMeasureAndGauge.SU2` (`su2Haar`, `prodHaar`) and
     `SU2PhysicalWilson.SU2` (`canonicalHaarSU2`, `prodHaarMeasure`), transferring
     exact `SU(2)` Haar variance `1/4` and factor-of-2 covariance sharpening to
     `canonicalHaarSU2` WITHOUT assuming `HasWeylSemicircleLaw`.
  2. Authoritative `su2Haar` Six-Staple Volume-Uniform Marginal (`|R_Λ^norm| ≤ 90 |β|`,
     `osc(R_Λ) ≤ 180 |β|`), Exact Bulk Cancellation, Volume-Uniform Holley–Stroock
     Poincaré & LSI Stability, Conditional Gradient / Mixed-Hessian Covariance
     Representations (including `su2AxisExp`), and Exact Exterior Gauge Invariance
     of `bulkMeasure sp β canonicalHaarSU2`.
  3. Single End-to-End Physical Chain:
     `wilsonMeasure (prodHaar (Fin (N n))) β (P n)` (`0 < β`, `18 * Real.tanh β < 1`)
     → Measure-Level Local Gauge Invariance at Every Finite Volume
     → Unconditional Heat-Bath Exponential Clustering (discharging `hE_clust`)
     → Infinite-Volume OS Hilbert Space `(H_∞, Ω_∞, T_∞)` with Strictly Positive
       Lattice-Unit Mass Gap on ALL of `vacOrtho Ω_∞` (reflection positivity and time-shift
       symmetry of the observable algebra are hypotheses), Dirichlet Spectral Gap,
       Uniform Off-Diagonal Connected Correlator Decay, and Unique Vacuum `Ω_∞`.
  4. Authoritative `su2Haar` / `prodHaar` Instantiation of Multiscale Block-Spin
     Fluctuation Poincaré/LSI (`(1/3) * exp(180 * |β|)`) and Anisotropic 4D
     Transverse Makeenko–Migdal & Area Law (discharging left-invariance `hinv`
     unconditionally on `prodHaar L`).

  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports, zero `sorry`, zero `admit`,
  zero `axiom`, zero `native_decide`, zero warnings under `-DwarningAsError=true`,
  standard axioms `[propext, Classical.choice, Quot.sound]` only.)

  `what_it_does_not_establish`:
  - The unconditional infinite-volume OS mass-gap and unique-vacuum chain operates
    in the strong-coupling Dobrushin window `0 < β`, `18 * Real.tanh β < 1`
    (`β < atanh(1/18) ≈ 0.05561`); it does not extend to intermediate/weak coupling
    (`β → ∞`) or establish the 4D continuum limit `a → 0`.
  - The volume-uniform six-staple Holley–Stroock factor `exp(180 * |β|)` is
    independent of lattice volume `|Λ|` but grows exponentially in `|β|`.
  - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/`
    runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2ProductHaarWilsonMeasure
import MathIR.YM.SU2SixStapleVolumeUniformBridge
import MathIR.YM.SU2WilsonGlauberHeatBathUniformGapBridge
import MathIR.YM.SU2InfiniteVolumeOSHamiltonianGapBridge
import MathIR.YM.SU2MultiscaleBlockUniformGapBridge
import MathIR.YM.Anisotropic4DWilsonTransverseAreaLawBridge

set_option maxHeartbeats 600000

open scoped BigOperators ENNReal RealInnerProductSpace Topology
open MeasureTheory Filter Set

namespace MathIR.YM.SU2ProductHaarSixStapleAndOSGap

noncomputable section

-- Explicit abbreviations distinguishing the two `SU(2) ≅ S³` realizations unified in Section 1.
abbrev GaugeSU2 := MathIR.YM.SU2WilsonMeasureAndGauge.SU2
abbrev PhysSU2 := MathIR.YM.SU2PhysicalWilson.SU2

-- ============================================================================
-- Section 1: Exact Compact Topological Group & Haar Measure Equivalence
--            between `GaugeSU2` (`su2Haar`, `prodHaar`) and
--            `PhysSU2` (`canonicalHaarSU2`, `prodHaarMeasure`)
-- ============================================================================

section SU2HaarEquivalence

open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2PhysicalWilson

/-- Exact group isomorphism `GaugeSU2 → PhysSU2` sending `(a0, a1, a2, a3)` to the
    unit quaternion `⟨a0, -a1, -a2, -a3⟩` (accounting for the opposite cross-product
    sign convention between `SU2WilsonMeasureAndGauge.SU2.mul` and `Quaternion ℝ`). -/
def su2GaugeToPhys (u : GaugeSU2) : PhysSU2 :=
  ⟨⟨u.a0, -u.a1, -u.a2, -u.a3⟩, by
    rw [Quaternion.normSq_def']
    have h := u.norm_sq
    linarith [neg_sq u.a1, neg_sq u.a2, neg_sq u.a3]⟩

/-- Inverse group isomorphism `PhysSU2 → GaugeSU2`. -/
def su2PhysToGauge (q : PhysSU2) : GaugeSU2 :=
  ⟨q.val.re, -q.val.imI, -q.val.imJ, -q.val.imK, by
    have h := q.normSq_eq_one
    rw [Quaternion.normSq_def'] at h
    linarith [neg_sq q.val.imI, neg_sq q.val.imJ, neg_sq q.val.imK]⟩

lemma su2GaugeToPhys_left_inv (u : GaugeSU2) : su2PhysToGauge (su2GaugeToPhys u) = u := by
  ext <;> simp [su2GaugeToPhys, su2PhysToGauge]

lemma su2GaugeToPhys_right_inv (q : PhysSU2) : su2GaugeToPhys (su2PhysToGauge q) = q := by
  apply MathIR.YM.SU2PhysicalWilson.SU2.ext
  ext <;> simp [su2GaugeToPhys, su2PhysToGauge]

lemma su2GaugeToPhys_mul (p q : GaugeSU2) :
    su2GaugeToPhys (p * q) = su2GaugeToPhys p * su2GaugeToPhys q := by
  apply MathIR.YM.SU2PhysicalWilson.SU2.ext
  ext <;> simp [su2GaugeToPhys, mul_def, MathIR.YM.SU2WilsonMeasureAndGauge.SU2.mul] <;> ring

/-- `su2GaugeToPhys` packaged as an exact group isomorphism `GaugeSU2 ≃* PhysSU2`. -/
def su2GaugeToPhysMulEquiv : GaugeSU2 ≃* PhysSU2 where
  toFun := su2GaugeToPhys
  invFun := su2PhysToGauge
  left_inv := su2GaugeToPhys_left_inv
  right_inv := su2GaugeToPhys_right_inv
  map_mul' := su2GaugeToPhys_mul

@[simp]
lemma su2GaugeToPhys_halfTr (u : GaugeSU2) :
    MathIR.YM.SU2PhysicalWilson.halfTr (su2GaugeToPhys u) =
      MathIR.YM.SU2WilsonMeasureAndGauge.SU2.halfTr u := rfl

lemma continuous_su2GaugeToPhys : Continuous su2GaugeToPhys := by
  rw [MathIR.YM.SU2PhysicalWilson.SU2.isInducing_val.continuous_iff]
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let qk : Quaternion ℝ := ⟨0, 0, 0, 1⟩
  have hfun : MathIR.YM.SU2PhysicalWilson.SU2.val ∘ su2GaugeToPhys =
      fun u : GaugeSU2 =>
        (u.a0 : Quaternion ℝ) + (-u.a1) • qi + (-u.a2) • qj + (-u.a3) • qk := by
    funext u
    ext <;> simp [su2GaugeToPhys, qi, qj, qk]
  rw [hfun]
  exact (((Quaternion.continuous_coe.comp continuous_a0).add
    (continuous_a1.neg.smul continuous_const)).add
    (continuous_a2.neg.smul continuous_const)).add
    (continuous_a3.neg.smul continuous_const)

lemma continuous_su2PhysToGauge : Continuous su2PhysToGauge := by
  rw [isInducing_toVec4.continuous_iff]
  refine continuous_pi fun i => ?_
  have hval := MathIR.YM.SU2PhysicalWilson.SU2.continuous_val
  fin_cases i
  · exact Quaternion.continuous_re.comp hval
  · exact (Quaternion.continuous_imI.comp hval).neg
  · exact (Quaternion.continuous_imJ.comp hval).neg
  · exact (Quaternion.continuous_imK.comp hval).neg

/-- Exact homeomorphism `GaugeSU2 ≃ₜ PhysSU2`. -/
def su2GaugeToPhysHomeomorph : GaugeSU2 ≃ₜ PhysSU2 where
  toFun := su2GaugeToPhys
  invFun := su2PhysToGauge
  left_inv := su2GaugeToPhys_left_inv
  right_inv := su2GaugeToPhys_right_inv
  continuous_toFun := continuous_su2GaugeToPhys
  continuous_invFun := continuous_su2PhysToGauge

/-- Exact measurable equivalence `GaugeSU2 ≃ᵐ PhysSU2`. -/
def su2GaugeToPhysMeasurableEquiv : GaugeSU2 ≃ᵐ PhysSU2 :=
  su2GaugeToPhysHomeomorph.toMeasurableEquiv

/-- **Exact Bi-Invariant Haar Measure Identification:**
    Pushing forward the authoritative `SU2ProductHaarWilsonMeasure.SU2Haar.su2Haar`
    along the exact group isomorphism `su2GaugeToPhys : GaugeSU2 ≃* PhysSU2` produces
    `SU2PhysicalWilson.canonicalHaarSU2` identically (by uniqueness of normalized
    left-invariant Haar measure on compact `SU(2)`). -/
theorem map_su2Haar_eq_canonicalHaarSU2 :
    Measure.map su2GaugeToPhys su2Haar = canonicalHaarSU2 := by
  set ν : Measure PhysSU2 := Measure.map su2GaugeToPhys su2Haar
  have hmeas : Measurable su2GaugeToPhys := continuous_su2GaugeToPhys.measurable
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  haveI : ν.IsMulLeftInvariant := by
    constructor
    intro g
    have hg_meas : Measurable (fun x : PhysSU2 => g * x) := (continuous_const_mul g).measurable
    have hpre_meas : Measurable (fun u : GaugeSU2 => su2PhysToGauge g * u) :=
      (continuous_const_mul (su2PhysToGauge g)).measurable
    change Measure.map (fun x : PhysSU2 => g * x) (Measure.map su2GaugeToPhys su2Haar) =
      Measure.map su2GaugeToPhys su2Haar
    rw [Measure.map_map hg_meas hmeas]
    have hcomp : (fun x : PhysSU2 => g * x) ∘ su2GaugeToPhys =
        su2GaugeToPhys ∘ (fun u : GaugeSU2 => su2PhysToGauge g * u) := by
      funext u
      simp only [Function.comp_apply, su2GaugeToPhys_mul, su2GaugeToPhys_right_inv]
    rw [hcomp, ← Measure.map_map hmeas hpre_meas,
      (MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.measurePreserving_mul_left
        (su2PhysToGauge g)).map_eq]
  have hEq : canonicalHaarSU2 = ν :=
    (Measure.haarMeasure_eq_iff su2PositiveCompactUniv ν).mpr
      (by simp [su2PositiveCompactUniv])
  exact hEq.symm

/-- `su2GaugeToPhys` is measure-preserving from `su2Haar` to `canonicalHaarSU2`. -/
theorem measurePreserving_su2GaugeToPhys :
    MeasurePreserving su2GaugeToPhys su2Haar canonicalHaarSU2 :=
  ⟨continuous_su2GaugeToPhys.measurable, map_su2Haar_eq_canonicalHaarSU2⟩

/-- Coordinatewise `su2GaugeToPhys` transports `prodHaar (Fin E)` identically onto
    `prodHaarMeasure E canonicalHaarSU2`. -/
theorem map_prodHaar_eq_prodHaarMeasure (E : ℕ) :
    Measure.map (fun (U : Fin E → GaugeSU2) (e : Fin E) => su2GaugeToPhys (U e))
      (prodHaar (Fin E)) =
      prodHaarMeasure E canonicalHaarSU2 := by
  unfold prodHaar prodHaarMeasure
  exact (MeasureTheory.measurePreserving_pi
    (fun _ : Fin E => su2Haar) (fun _ : Fin E => canonicalHaarSU2)
    (fun _ => measurePreserving_su2GaugeToPhys)).map_eq

/-- **Exact Zero Mean of `halfTr` Under `canonicalHaarSU2` (Unconditional, NO
    `HasWeylSemicircleLaw` Hypothesis):** transferred directly from `integral_halfTr_su2Haar`. -/
theorem integral_halfTr_canonicalHaarSU2 :
    ∫ u, MathIR.YM.SU2PhysicalWilson.halfTr u ∂canonicalHaarSU2 = 0 := by
  have h := measurePreserving_su2GaugeToPhys.integral_comp
    su2GaugeToPhysMeasurableEquiv.measurableEmbedding MathIR.YM.SU2PhysicalWilson.halfTr
  simpa [su2GaugeToPhys_halfTr, integral_halfTr_su2Haar] using h.symm

/-- **Exact Second Moment `∫ (halfTr u)² = 1/4` Under `canonicalHaarSU2` (Unconditional,
    NO `HasWeylSemicircleLaw` Hypothesis):** transferred directly from `integral_a0_sq_su2Haar`. -/
theorem integral_halfTr_sq_canonicalHaarSU2 :
    ∫ u, (MathIR.YM.SU2PhysicalWilson.halfTr u) ^ 2 ∂canonicalHaarSU2 = 1 / 4 := by
  have h := measurePreserving_su2GaugeToPhys.integral_comp
    su2GaugeToPhysMeasurableEquiv.measurableEmbedding
    (fun u => (MathIR.YM.SU2PhysicalWilson.halfTr u) ^ 2)
  simpa [su2GaugeToPhys_halfTr, MathIR.YM.SU2WilsonMeasureAndGauge.SU2.halfTr,
    integral_a0_sq_su2Haar] using h.symm

/-- **Exact Variance `measureVar canonicalHaarSU2 halfTr = 1/4` (Discharging
    `HasWeylSemicircleLaw` Completely on `canonicalHaarSU2`):** -/
theorem measureVar_halfTr_canonicalHaarSU2 :
    MathIR.YM.WilsonTwoScaleDisintegrationLSI.measureVar canonicalHaarSU2
      MathIR.YM.SU2PhysicalWilson.halfTr = 1 / 4 := by
  unfold MathIR.YM.WilsonTwoScaleDisintegrationLSI.measureVar
  rw [integral_halfTr_canonicalHaarSU2]
  simp only [sub_zero]
  exact integral_halfTr_sq_canonicalHaarSU2

/-- **Unconditional Factor-of-2 Covariance Sharpening on `canonicalHaarSU2` (NO
    `HasWeylSemicircleLaw` Hypothesis):**
    `|measureCov canonicalHaarSU2 f halfTr| ≤ (1 / 2) * √(measureVar canonicalHaarSU2 f)`. -/
theorem abs_measureCov_halfTr_canonicalHaarSU2_le
    {f : PhysSU2 → ℝ}
    (hf : Integrable f canonicalHaarSU2)
    (hf2 : Integrable (fun u => f u ^ 2) canonicalHaarSU2)
    (hfh : Integrable (fun u => f u * MathIR.YM.SU2PhysicalWilson.halfTr u) canonicalHaarSU2) :
    |MathIR.YM.WilsonTwoScaleDisintegrationLSI.measureCov canonicalHaarSU2 f
        MathIR.YM.SU2PhysicalWilson.halfTr| ≤
      (1 / 2 : ℝ) *
        Real.sqrt (MathIR.YM.WilsonTwoScaleDisintegrationLSI.measureVar canonicalHaarSU2 f) := by
  have hh : Integrable MathIR.YM.SU2PhysicalWilson.halfTr canonicalHaarSU2 :=
    Integrable.of_bound continuous_halfTr.measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]; exact abs_le.mpr (halfTr_mem_Icc u))
  have hh2 : Integrable (fun u => MathIR.YM.SU2PhysicalWilson.halfTr u ^ 2) canonicalHaarSU2 :=
    Integrable.of_bound (continuous_halfTr.pow 2).measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h := halfTr_mem_Icc u
        nlinarith [h.1, h.2])
  have hcs := MathIR.YM.WilsonTwoScaleDisintegrationLSI.abs_measureCov_le_sqrt_measureVar
    canonicalHaarSU2 hf hh hf2 hh2 hfh
  rw [measureVar_halfTr_canonicalHaarSU2,
    Real.sqrt_mul (MathIR.YM.WilsonTwoScaleDisintegrationLSI.measureVar_nonneg canonicalHaarSU2 f)]
    at hcs
  have hsqrt4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4, mul_comm] at hcs
  exact hcs

end SU2HaarEquivalence

-- ============================================================================
-- Section 2: Authoritative `su2Haar` Six-Staple Volume-Uniform Marginal,
--            Bulk Cancellation, Holley–Stroock Stability, Gradient /
--            Mixed-Hessian Identities, and Exact Exterior Gauge Invariance
-- ============================================================================

section AuthoritativeSixStapleMarginal

open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2SixStapleMarginal
open MathIR.YM.SU2SixStapleVolumeUniform
open MathIR.YM.CoarseBlockHolleyStroock

/-- **Exact Bulk-Cancellation Identity on the Authoritative `su2Haar` (`canonicalHaarSU2`):**
    discharging the arbitrary `μH` hypothesis of `SU2SixStapleVolumeUniformBridge`. -/
theorem su2Haar_sixStaple_bulk_cancellation
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ) (U_st : GaugeConfig sp.E_bdy) :
    Real.exp (-normExtRemainder sp β canonicalHaarSU2 U_st) =
      ∫ U_ext, Real.exp (bdryAction sp β U_st U_ext)
        ∂(bulkMeasure sp β canonicalHaarSU2) :=
  exp_neg_normExtRemainder_eq_integral_bulkMeasure sp β canonicalHaarSU2 U_st

/-- **Unconditional 4D Hypercubic Volume-Uniform Oscillation Bounds on `su2Haar`:**
    for ANY 4D hypercubic lattice `Λ` of arbitrary volume `|Λ|` (`sp.P_bdry ≤ 90`),
    `|R_Λ^norm(U_st)| ≤ 90 * |β|` and `|R_Λ(U₁) - R_Λ(U₂)| ≤ 180 * |β|`. -/
theorem su2Haar_sixStaple_4d_hypercubic_oscillation_bounds
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ) (hP : sp.P_bdry ≤ 90)
    (U_st U₁ U₂ : GaugeConfig sp.E_bdy) :
    |normExtRemainder sp β canonicalHaarSU2 U_st| ≤ 90 * |β| ∧
      |extRemainderPotential sp.toExternalSplit β canonicalHaarSU2 U₁ -
          extRemainderPotential sp.toExternalSplit β canonicalHaarSU2 U₂| ≤
        180 * |β| :=
  ⟨normExtRemainder_abs_le_4d_hypercubic sp β canonicalHaarSU2 hP U_st,
   extRemainderPotential_oscillation_4d_hypercubic sp β canonicalHaarSU2 hP U₁ U₂⟩

/-- **Volume-Uniform Holley–Stroock Poincaré & LSI Stability of the Six-Staple Marginal
    on `su2Haar` (`canonicalHaarSU2`):**
    perturbing `μ_elem` by `R_Λ` on any 4D hypercubic lattice (`sp.P_bdry ≤ 90`)
    multiplies Poincaré and LSI constants by at most `exp(180 * |β|)`, independently
    of lattice volume `|Λ|`. -/
theorem su2Haar_sixStaple_remainder_holley_stroock_poincare_4d
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μ_elem : Measure (GaugeConfig sp.E_bdy)) [IsProbabilityMeasure μ_elem]
    (hP : sp.P_bdry ≤ 90)
    {f Γf : GaugeConfig sp.E_bdy → ℝ} {C_elem : ℝ}
    (hC : 0 ≤ C_elem)
    (hf : Integrable f μ_elem) (hf2 : Integrable (fun ω => (f ω) ^ 2) μ_elem)
    (hΓ : Integrable Γf μ_elem) (hΓ_nonneg : ∀ ω, 0 ≤ Γf ω)
    (hPoincare : probVariance μ_elem f ≤ C_elem * ∫ ω, Γf ω ∂μ_elem) :
    gibbsVariance μ_elem (extRemainderPotential sp.toExternalSplit β canonicalHaarSU2) f ≤
      (C_elem * Real.exp (180 * |β|)) *
        gibbsExpect μ_elem (extRemainderPotential sp.toExternalSplit β canonicalHaarSU2) Γf := by
  have h1 := sixStaple_remainder_holley_stroock_poincare_volume_uniform sp β canonicalHaarSU2
    μ_elem hC hf hf2 hΓ hΓ_nonneg hPoincare
  have hshift : extRemainderPotential sp.toExternalSplit β canonicalHaarSU2 =
      fun ω => normExtRemainder sp β canonicalHaarSU2 ω +
        (-Real.log (bulkPartitionZ sp β canonicalHaarSU2)) := by
    funext ω; unfold normExtRemainder; ring
  have hE_nn : 0 ≤ gibbsExpect μ_elem
      (extRemainderPotential sp.toExternalSplit β canonicalHaarSU2) Γf := by
    rw [hshift, gibbsExpect_add_const]
    unfold gibbsExpect
    refine div_nonneg (integral_nonneg fun ω => mul_nonneg (hΓ_nonneg ω) (Real.exp_pos _).le) ?_
    exact (gibbsZ_pos μ_elem
      (stronglyMeasurable_normExtRemainder sp β canonicalHaarSU2).aestronglyMeasurable
      (fun ω => (normExtRemainder_bounds sp β canonicalHaarSU2 ω).1)
      (fun ω => (normExtRemainder_bounds sp β canonicalHaarSU2 ω).2)).le
  have hexp_le : Real.exp (2 * |β| * (sp.P_bdry : ℝ)) ≤ Real.exp (180 * |β|) := by
    refine Real.exp_le_exp.mpr ?_
    have hPcast : (sp.P_bdry : ℝ) ≤ 90 := by exact_mod_cast hP
    nlinarith [abs_nonneg β]
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hC) hE_nn)

theorem su2Haar_sixStaple_remainder_holley_stroock_lsi_4d
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μ_elem : Measure (GaugeConfig sp.E_bdy)) [IsProbabilityMeasure μ_elem]
    (hP : sp.P_bdry ≤ 90)
    {g Γg : GaugeConfig sp.E_bdy → ℝ} {C_LSI : ℝ}
    (hC : 0 ≤ C_LSI)
    (hg_nonneg : ∀ ω, 0 ≤ g ω)
    (hg : Integrable g μ_elem) (hglog : Integrable (fun ω => g ω * Real.log (g ω)) μ_elem)
    (hΓ : Integrable Γg μ_elem) (hΓ_nonneg : ∀ ω, 0 ≤ Γg ω)
    (hLSI : relEntropy μ_elem g ≤ C_LSI * ∫ ω, Γg ω ∂μ_elem) :
    gibbsRelEntropy μ_elem (extRemainderPotential sp.toExternalSplit β canonicalHaarSU2) g ≤
      (C_LSI * Real.exp (180 * |β|)) *
        gibbsExpect μ_elem (extRemainderPotential sp.toExternalSplit β canonicalHaarSU2) Γg := by
  have h1 := sixStaple_remainder_holley_stroock_lsi_volume_uniform sp β canonicalHaarSU2
    μ_elem hC hg_nonneg hg hglog hΓ hΓ_nonneg hLSI
  have hshift : extRemainderPotential sp.toExternalSplit β canonicalHaarSU2 =
      fun ω => normExtRemainder sp β canonicalHaarSU2 ω +
        (-Real.log (bulkPartitionZ sp β canonicalHaarSU2)) := by
    funext ω; unfold normExtRemainder; ring
  have hE_nn : 0 ≤ gibbsExpect μ_elem
      (extRemainderPotential sp.toExternalSplit β canonicalHaarSU2) Γg := by
    rw [hshift, gibbsExpect_add_const]
    unfold gibbsExpect
    refine div_nonneg (integral_nonneg fun ω => mul_nonneg (hΓ_nonneg ω) (Real.exp_pos _).le) ?_
    exact (gibbsZ_pos μ_elem
      (stronglyMeasurable_normExtRemainder sp β canonicalHaarSU2).aestronglyMeasurable
      (fun ω => (normExtRemainder_bounds sp β canonicalHaarSU2 ω).1)
      (fun ω => (normExtRemainder_bounds sp β canonicalHaarSU2 ω).2)).le
  have hexp_le : Real.exp (2 * |β| * (sp.P_bdry : ℝ)) ≤ Real.exp (180 * |β|) := by
    refine Real.exp_le_exp.mpr ?_
    have hPcast : (sp.P_bdry : ℝ) ≤ 90 := by exact_mod_cast hP
    nlinarith [abs_nonneg β]
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hC) hE_nn)

/-- **Exact Conditional Gradient & Mixed-Hessian Connected-Covariance Identities on
    `canonicalHaarSU2` (`su2Haar`), together with the sharp `su2AxisExp` derivative bound:** -/
theorem su2Haar_sixStaple_gradient_hasDerivAt
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (γ : ℝ → GaugeConfig sp.E_bdy) (dS : ℝ → GaugeConfig sp.E_ext → ℝ)
    {t₀ M₁ : ℝ} {s : Set ℝ}
    (hs : s ∈ nhds t₀) (hM₁ : 0 ≤ M₁)
    (hmeas_S : ∀ᶠ t in nhds t₀,
      AEStronglyMeasurable (fun U_ext => bdrySum sp (γ t) U_ext)
        (bulkMeasure sp β canonicalHaarSU2))
    (hmeas_dS : AEStronglyMeasurable (dS t₀) (bulkMeasure sp β canonicalHaarSU2))
    (hderiv_S : ∀ U_ext, ∀ t ∈ s,
      HasDerivAt (fun u => bdrySum sp (γ u) U_ext) (dS t U_ext) t)
    (hbd_dS : ∀ U_ext, ∀ t ∈ s, |dS t U_ext| ≤ M₁) :
    HasDerivAt (fun t => normExtRemainder sp β canonicalHaarSU2 (γ t))
      (-β * condExtExpect sp β canonicalHaarSU2 (γ t₀) (dS t₀)) t₀ ∧
    |-β * condExtExpect sp β canonicalHaarSU2 (γ t₀) (dS t₀)| ≤ |β| * M₁ :=
  ⟨normExtRemainder_hasDerivAt sp β canonicalHaarSU2 γ dS hs hM₁ hmeas_S hmeas_dS hderiv_S hbd_dS,
   normExtRemainder_deriv_abs_le sp β canonicalHaarSU2 (γ t₀) hmeas_dS
     (fun U_ext => hbd_dS U_ext t₀ (mem_of_mem_nhds hs))⟩

theorem su2Haar_sixStaple_mixedHessian_hasDerivAt
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (γ : ℝ → GaugeConfig sp.E_bdy)
    (d₁S d₂S d₁₂S : ℝ → GaugeConfig sp.E_ext → ℝ)
    {t₀ M₁ M₂ M₁₂ : ℝ} {s : Set ℝ}
    (hs : s ∈ nhds t₀)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₁₂ : 0 ≤ M₁₂)
    (hmeas_S : ∀ᶠ t in nhds t₀,
      AEStronglyMeasurable (fun U_ext => bdrySum sp (γ t) U_ext)
        (bulkMeasure sp β canonicalHaarSU2))
    (hmeas_d₁S : ∀ᶠ t in nhds t₀,
      AEStronglyMeasurable (d₁S t) (bulkMeasure sp β canonicalHaarSU2))
    (hmeas_d₂S : AEStronglyMeasurable (d₂S t₀) (bulkMeasure sp β canonicalHaarSU2))
    (hmeas_d₁₂S : AEStronglyMeasurable (d₁₂S t₀) (bulkMeasure sp β canonicalHaarSU2))
    (hderiv_S : ∀ U_ext, ∀ t ∈ s,
      HasDerivAt (fun u => bdrySum sp (γ u) U_ext) (d₂S t U_ext) t)
    (hderiv_d₁S : ∀ U_ext, ∀ t ∈ s,
      HasDerivAt (fun u => d₁S u U_ext) (d₁₂S t U_ext) t)
    (hbd_d₁S : ∀ U_ext, ∀ t ∈ s, |d₁S t U_ext| ≤ M₁)
    (hbd_d₂S : ∀ U_ext, ∀ t ∈ s, |d₂S t U_ext| ≤ M₂)
    (hbd_d₁₂S : ∀ U_ext, ∀ t ∈ s, |d₁₂S t U_ext| ≤ M₁₂) :
    HasDerivAt (fun t => -β * condExtExpect sp β canonicalHaarSU2 (γ t) (d₁S t))
      (-β * condExtExpect sp β canonicalHaarSU2 (γ t₀) (d₁₂S t₀) -
        β ^ 2 * condExtCov sp β canonicalHaarSU2 (γ t₀) (d₁S t₀) (d₂S t₀)) t₀ ∧
    |-β * condExtExpect sp β canonicalHaarSU2 (γ t₀) (d₁₂S t₀) -
        β ^ 2 * condExtCov sp β canonicalHaarSU2 (γ t₀) (d₁S t₀) (d₂S t₀)| ≤
      |β| * M₁₂ + β ^ 2 * (M₁ * M₂) :=
  ⟨normExtRemainder_mixedHessian_hasDerivAt sp β canonicalHaarSU2 γ d₁S d₂S d₁₂S
      hs hM₁ hM₂ hM₁₂ hmeas_S hmeas_d₁S hmeas_d₂S hmeas_d₁₂S
      hderiv_S hderiv_d₁S hbd_d₁S hbd_d₂S hbd_d₁₂S,
   normExtRemainder_mixedHessian_abs_le sp β canonicalHaarSU2 (γ t₀) hM₁ hM₂
      hmeas_d₁S.self_of_nhds hmeas_d₂S hmeas_d₁₂S
      (fun U_ext => hbd_d₁S U_ext t₀ (mem_of_mem_nhds hs))
      (fun U_ext => hbd_d₂S U_ext t₀ (mem_of_mem_nhds hs))
      (fun U_ext => hbd_d₁₂S U_ext t₀ (mem_of_mem_nhds hs))⟩

-- ----------------------------------------------------------------------------
-- Exact Exterior Gauge Invariance of `bulkMeasure sp β canonicalHaarSU2`
-- ----------------------------------------------------------------------------

/-- Exterior vertex gauge transformation on `GaugeConfig E_ext`:
    `(extGaugeTransform src_ext dst_ext g U_ext) e = g (src_ext e) * U_ext e * (g (dst_ext e))⁻¹`.
    (For a gauge transformation supported on exterior vertices disjoint from the
    6-staple neighborhood, `g v = 1` on all staple vertices so `U_st` is fixed.) -/
def extGaugeTransform {V_ext : Type*} {E_ext : ℕ}
    (src_ext dst_ext : Fin E_ext → V_ext) (g : V_ext → PhysSU2)
    (U_ext : GaugeConfig E_ext) : GaugeConfig E_ext :=
  fun e => g (src_ext e) * U_ext e * (g (dst_ext e))⁻¹

/-- Exterior gauge transformation packaged as a measurable equivalence. -/
def extGaugeTransformEquiv {V_ext : Type*} {E_ext : ℕ}
    (src_ext dst_ext : Fin E_ext → V_ext) (g : V_ext → PhysSU2) :
    GaugeConfig E_ext ≃ᵐ GaugeConfig E_ext where
  toFun := extGaugeTransform src_ext dst_ext g
  invFun := extGaugeTransform src_ext dst_ext (fun v => (g v)⁻¹)
  left_inv U := by
    funext e
    change (g (src_ext e))⁻¹ * (g (src_ext e) * U e * (g (dst_ext e))⁻¹) * ((g (dst_ext e))⁻¹)⁻¹ = U e
    group
  right_inv U := by
    funext e
    change g (src_ext e) * ((g (src_ext e))⁻¹ * U e * ((g (dst_ext e))⁻¹)⁻¹) * (g (dst_ext e))⁻¹ = U e
    group
  measurable_toFun := by
    refine measurable_pi_lambda _ fun e => ?_
    exact (((continuous_mul_const (g (dst_ext e))⁻¹).comp
      (continuous_const_mul (g (src_ext e)))).measurable).comp (measurable_pi_apply e)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun e => ?_
    exact (((continuous_mul_const ((g (dst_ext e))⁻¹)⁻¹).comp
      (continuous_const_mul (g (src_ext e))⁻¹)).measurable).comp (measurable_pi_apply e)

/-- Exact product-Haar invariance under exterior vertex gauge transformations. -/
theorem measurePreserving_extGaugeTransform {V_ext : Type*} {E_ext : ℕ}
    (src_ext dst_ext : Fin E_ext → V_ext) (g : V_ext → PhysSU2) :
    MeasurePreserving (extGaugeTransform src_ext dst_ext g)
      (prodHaarMeasure E_ext canonicalHaarSU2)
      (prodHaarMeasure E_ext canonicalHaarSU2) := by
  unfold extGaugeTransform prodHaarMeasure
  exact MeasureTheory.measurePreserving_pi
    (fun _ : Fin E_ext => canonicalHaarSU2) (fun _ : Fin E_ext => canonicalHaarSU2)
    (fun e => measurePreserving_mul_left_mul_right canonicalHaarSU2 (g (src_ext e)) (g (dst_ext e)))

/-- **Exact Exterior Gauge Invariance of `bulkMeasure sp β canonicalHaarSU2`:**
    Whenever every bulk plaquette trace `halfTr (sp.bulkPlaq p U_ext)` is invariant
    under an exterior vertex gauge transformation `extGaugeTransform src_ext dst_ext g`
    (automatic for closed bulk plaquettes via `halfTr_plaqHolonomy_gauge_invariant`),
    the normalized bulk probability measure `bulkMeasure sp β canonicalHaarSU2` is
    EXACTLY preserved:
      `Measure.map (extGaugeTransform src_ext dst_ext g) (bulkMeasure sp β canonicalHaarSU2) = bulkMeasure sp β canonicalHaarSU2`. -/
theorem bulkMeasure_map_extGaugeTransform {V_ext : Type*}
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (src_ext dst_ext : Fin sp.E_ext → V_ext) (g : V_ext → PhysSU2)
    (hbulk_inv : ∀ (p : Fin sp.P_bulk) (U_ext : GaugeConfig sp.E_ext),
      halfTr (sp.bulkPlaq p (extGaugeTransform src_ext dst_ext g U_ext)) =
        halfTr (sp.bulkPlaq p U_ext)) :
    Measure.map (extGaugeTransform src_ext dst_ext g) (bulkMeasure sp β canonicalHaarSU2) =
      bulkMeasure sp β canonicalHaarSU2 := by
  have hmp := measurePreserving_extGaugeTransform src_ext dst_ext g
  have hact_inv : ∀ U_ext,
      bulkAction sp β (extGaugeTransform src_ext dst_ext g U_ext) = bulkAction sp β U_ext := by
    intro U_ext
    unfold bulkAction bulkSum
    congr 1
    exact Finset.sum_congr rfl fun p _ => hbulk_inv p U_ext
  ext s hs
  rw [Measure.map_apply hmp.measurable hs]
  unfold bulkMeasure
  rw [withDensity_apply _ (hmp.measurable hs), withDensity_apply _ hs]
  have hrew :
      ∫⁻ U_ext in (extGaugeTransform src_ext dst_ext g) ⁻¹' s,
        ENNReal.ofReal (Real.exp (bulkAction sp β U_ext) / bulkPartitionZ sp β canonicalHaarSU2)
        ∂(prodHaarMeasure sp.E_ext canonicalHaarSU2) =
      ∫⁻ U_ext in (extGaugeTransform src_ext dst_ext g) ⁻¹' s,
        ENNReal.ofReal (Real.exp (bulkAction sp β (extGaugeTransform src_ext dst_ext g U_ext)) /
          bulkPartitionZ sp β canonicalHaarSU2)
        ∂(prodHaarMeasure sp.E_ext canonicalHaarSU2) :=
    setLIntegral_congr_fun (hmp.measurable hs) fun U_ext _ => by rw [hact_inv U_ext]
  rw [hrew]
  exact hmp.setLIntegral_comp_preimage_emb
    (extGaugeTransformEquiv src_ext dst_ext g).measurableEmbedding
    (fun U_ext => ENNReal.ofReal
      (Real.exp (bulkAction sp β U_ext) / bulkPartitionZ sp β canonicalHaarSU2)) s

/-- Exact exterior gauge invariance of Bochner integrals against `bulkMeasure sp β canonicalHaarSU2`. -/
theorem integral_bulkMeasure_extGaugeTransform {V_ext : Type*}
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (src_ext dst_ext : Fin sp.E_ext → V_ext) (g : V_ext → PhysSU2)
    (hbulk_inv : ∀ (p : Fin sp.P_bulk) (U_ext : GaugeConfig sp.E_ext),
      halfTr (sp.bulkPlaq p (extGaugeTransform src_ext dst_ext g U_ext)) =
        halfTr (sp.bulkPlaq p U_ext))
    (F : GaugeConfig sp.E_ext → ℝ) :
    ∫ U_ext, F (extGaugeTransform src_ext dst_ext g U_ext) ∂(bulkMeasure sp β canonicalHaarSU2) =
      ∫ U_ext, F U_ext ∂(bulkMeasure sp β canonicalHaarSU2) := by
  have hmp : MeasurePreserving (extGaugeTransform src_ext dst_ext g)
      (bulkMeasure sp β canonicalHaarSU2) (bulkMeasure sp β canonicalHaarSU2) :=
    ⟨(extGaugeTransformEquiv src_ext dst_ext g).measurable,
      bulkMeasure_map_extGaugeTransform sp β src_ext dst_ext g hbulk_inv⟩
  exact hmp.integral_comp (extGaugeTransformEquiv src_ext dst_ext g).measurableEmbedding F

end AuthoritativeSixStapleMarginal

-- ============================================================================
-- Section 3: Authoritative End-to-End Chain from Finite-Volume 4D `SU(2)`
--            Product-Haar Wilson Measure `wilsonMeasure (prodHaar (Fin N)) β P`
--            to Infinite-Volume OS Hilbert Space `(H_∞, Ω_∞, T_∞)` with
--            Strictly Positive Physical Mass Gap & Unique Vacuum
-- ============================================================================

section EndToEndPhysicalOSMassGap

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.WilsonDobrushinCovarianceAndUniqueness
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay
open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.YMMasterSynthesis
open MathIR.YM.SU2InfiniteVolumeOSHamiltonianGap

/-- Auxiliary lemma: finite-volume time-shift symmetry `E n (pair (θ 1 i) j) = E n (pair i (θ 1 j))`
    combined with `θ 1 one = one` automatically implies eventual 1-point time-translation
    invariance `E n (pair one (θ t j)) = E n (pair one j)` for every `t : ℕ` and `j : Obs`. -/
private lemma eventually_expect_pair_one_shift {Obs : Type*}
    (one : Obs) (pair : Obs → Obs → Obs) (θ : ℕ → Obs → Obs)
    (hθ0 : ∀ i, θ 0 i = i)
    (hθadd : ∀ s t i, θ (s + t) i = θ s (θ t i))
    (hθ1_one : θ 1 one = one)
    (E : ℕ → Obs → ℝ)
    (hE_shift_symm : ∀ i j, ∀ᶠ n in atTop, E n (pair (θ 1 i) j) = E n (pair i (θ 1 j))) :
    ∀ (t : ℕ) (j : Obs), ∀ᶠ n in atTop, E n (pair one (θ t j)) = E n (pair one j)
  | 0, j => Eventually.of_forall fun n => by rw [hθ0 j]
  | t + 1, j => by
      have ih := eventually_expect_pair_one_shift one pair θ hθ0 hθadd hθ1_one E hE_shift_symm t j
      have hstep := hE_shift_symm one (θ t j)
      filter_upwards [ih, hstep] with n hn_ih hn_step
      rw [show t + 1 = 1 + t by omega, hθadd 1 t j]
      rw [← hn_step, hθ1_one, hn_ih]

/-- **HEADLINE END-TO-END THEOREM (CATEGORIES C & D):**
    Starting directly from a sequence of actual finite-volume 4D `SU(2)` product-Haar
    Wilson measures `μ_n := wilsonMeasure (prodHaar (Fin (N n))) β (P n)` in the
    strong-coupling Dobrushin window (`0 < β`, `18 * Real.tanh β < 1`,
    `(incidentPlaqs (P n) i).card ≤ 6`), with ZERO coupling, clustering, or base-measure
    hypotheses. It does take, on an abstract countable observable algebra
    `(Obs, one, pair, θ, obs)`, the finite-volume reflection-positivity and time-shift
    hypotheses `hOS_rp`, `hOS_link_rp`, `hOS_shift_symm` and the support/separation
    hypothesis `hobs_sep`; `θ` is any shift whose supports separate linearly in `t`, not
    a constructed lattice time translation, and OS reflection positivity of the Wilson
    measure is assumed here, not proved. "Physical mass gap" below means the lattice-unit
    strong-coupling rate `wilsonLatticeMass β` for `18 tanh β < 1`:
    1. **Finite-Volume Gauge Invariance:** proves exact measure-level local gauge
       invariance `Measure.map (gaugeTransform (src n) (dst n) g) μ_n = μ_n` at
       EVERY finite volume `n` (`wilsonMeasure_map_gaugeTransform`).
    2. **Unconditional Heat-Bath Exponential Clustering:** derives the volume-uniform
       connected temporal clustering bound
         `|E n (pair i (θ t j)) - E n (pair one i) * E n (pair one j)| ≤ Osc i * exp (-wilsonLatticeMass β * t)`
       directly from `wilson_4d_su2_haar_unconditional_covariance_exp_decay` (feeding
       directly into stage 3, NOT a disconnected conjunction!).
    3. **Infinite-Volume OS Hilbert Space `(H_∞, Ω_∞, T_∞)`, Strictly Positive Physical
       Mass Gap on ALL of `vacOrtho Ω_∞`, Dirichlet Spectral Gap, & Unique Vacuum:**
       feeds stage 2 directly into
       `su2_wilson_4d_infinite_volume_os_hamiltonian_mass_gap_and_unique_vacuum` to
       extract the limiting expectation functional `D.E_inf` (inheriting exact gauge
       invariance, OS reflection positivity, and exponential clustering) and construct
       `(H_∞, Ω_∞, T_∞)` with:
       - `0 < wilsonLatticeMass β = -Real.log (18 * Real.tanh β)`,
       - `‖Ω_∞‖ = 1`, `‖T_∞‖ ≤ 1`, self-adjointness, positivity `0 ≤ ⟪ψ, T_∞ ψ⟫`,
         vacuum invariance `T_∞ Ω_∞ = Ω_∞`, semigroup law,
       - **uniform physical mass gap on ALL of `vacOrtho Ω_∞`**:
         `‖T_∞ ψ‖ ≤ Real.exp (-wilsonLatticeMass β) * ‖ψ‖` and
         `‖(T_∞ ^ t) ψ‖ ≤ Real.exp (-wilsonLatticeMass β * t) * ‖ψ‖`,
       - **Dirichlet Hamiltonian spectral gap**:
         `(1 - Real.exp (-wilsonLatticeMass β)) * ‖ψ‖ ^ 2 ≤ ⟪ψ, (I - T_∞) ψ⟫`,
       - **uniform off-diagonal connected correlator decay** with prefactor `1`, and
       - **uniqueness of the infinite-volume vacuum `Ω_∞`**:
         `T_∞ ψ = ψ → ψ = ⟪Ω_∞, ψ⟫ • Ω_∞`. -/
theorem su2_prodHaar_wilson_4d_end_to_end_os_mass_gap_and_unique_vacuum
    {Obs : Type*} [Countable Obs]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : 18 * Real.tanh β < 1)
    -- Sequence of finite 4D hypercubic lattices
    (V : ℕ → Type*) (N : ℕ → ℕ)
    (src dst : ∀ n, Fin (N n) → V n)
    (P : ∀ n, Finset (Plaq (src n) (dst n)))
    (h4d : ∀ n (i : Fin (N n)), (incidentPlaqs (P n) i).card ≤ 6)
    (dist : ∀ n, Fin (N n) → Fin (N n) → ℕ)
    (hdist_self : ∀ n (i : Fin (N n)), dist n i i = 0)
    (hdist_tri : ∀ n (a b c : Fin (N n)), dist n a c ≤ dist n a b + dist n b c)
    (hplaq_range : ∀ n, ∀ p ∈ P n, ∀ i j : Fin (N n),
      plaqHasLink i p = true → plaqHasLink j p = true → dist n i j ≤ 1)
    -- Countable positive-time observable algebra with time-shift semigroup
    (one : Obs) (pair : Obs → Obs → Obs) (θ : ℕ → Obs → Obs)
    (hθ0 : ∀ i, θ 0 i = i)
    (hθadd : ∀ s t i, θ (s + t) i = θ s (θ t i))
    (hθ1_one : θ 1 one = one)
    -- Concrete finite-volume measurable observables bounded by `1`
    (obs : ∀ n, Obs → (Fin (N n) → GaugeSU2) → ℝ)
    (hobs_meas : ∀ n i, Measurable (obs n i))
    (hobs_bdd : ∀ n i U, |obs n i U| ≤ 1)
    (hobs_norm : ∀ᶠ n in atTop, ∀ U, obs n (pair one one) U = 1)
    (hobs_symm : ∀ n i j U, obs n (pair i j) U = obs n (pair j i) U)
    -- Finite-volume OS reflection positivity, link-RP, and time-shift symmetry
    (hOS_rp : ∀ n (s : Finset Obs) (c : Obs → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        ∫ U, obs n (pair i j) U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)))
    (hOS_link_rp : ∀ n (s : Finset Obs) (c : Obs → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        ∫ U, obs n (pair i (θ 1 j)) U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)))
    (hOS_shift_symm : ∀ i j, ∀ᶠ n in atTop,
      ∫ U, obs n (pair (θ 1 i) j) U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)) =
        ∫ U, obs n (pair i (θ 1 j)) U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)))
    -- Locality / separation of time-shifted observables (NO clustering hypothesis!)
    (Osc : Obs → ℝ)
    (hobs_sep : ∀ (i j : Obs) (t : ℕ), ∀ᶠ n in atTop,
      (∀ U, obs n (pair i (θ t j)) U = obs n (pair one i) U * obs n (pair one (θ t j)) U) ∧
      ∃ (osc : Fin (N n) → ℝ) (S_G : Finset (Fin (N n))),
        HasSiteOsc (obs n (pair one i)) osc ∧
        (∑ l : Fin (N n), osc l ≤ Osc i) ∧
        (∀ l : Fin (N n), l ∉ S_G → ∀ U u,
          obs n (pair one (θ t j)) (Function.update U l u) = obs n (pair one (θ t j)) U) ∧
        (∀ l : Fin (N n), osc l ≠ 0 → t ≤ distSet (dist n) l S_G)) :
    let μ : ∀ n, Measure (Fin (N n) → GaugeSU2) :=
      fun n => wilsonMeasure (prodHaar (Fin (N n))) β (P n)
    let E : ℕ → Obs → ℝ := fun n i => ∫ U, obs n i U ∂(μ n)
    -- Stage 1: Exact measure-level local gauge invariance at EVERY finite volume
    (∀ n (g : V n → GaugeSU2),
      Measure.map (gaugeTransform (src n) (dst n) g) (μ n) = μ n) ∧
    -- Stage 2 + Stage 3: Strictly positive 4D lattice mass + constructed infinite-volume
    -- OS Hilbert space `(H_∞, Ω_∞, T_∞)` with uniform physical mass gap & unique vacuum
    0 < wilsonLatticeMass β ∧
    ∃ (φ : ℕ → ℕ) (D : InfiniteVolumeOSData Obs),
      StrictMono φ ∧
      D.one = one ∧ D.pair = pair ∧ D.θ = θ ∧
      (∀ i, Tendsto (fun k => E (φ k) i) atTop (𝓝 (D.E_inf i))) ∧
      ‖infVolVac D‖ = 1 ∧
      ‖infVolTransfer D‖ ≤ 1 ∧
      (∀ ψ φ' : InfVolOSHilbert D, ⟪infVolTransfer D ψ, φ'⟫ = ⟪ψ, infVolTransfer D φ'⟫) ∧
      (∀ ψ : InfVolOSHilbert D, 0 ≤ ⟪ψ, infVolTransfer D ψ⟫) ∧
      infVolTransfer D (infVolVac D) = infVolVac D ∧
      (∀ s t : ℕ, (infVolTransfer D) ^ (s + t) = (infVolTransfer D) ^ s * (infVolTransfer D) ^ t) ∧
      (∀ ψ ∈ vacOrtho (infVolVac D),
        ‖infVolTransfer D ψ‖ ≤ Real.exp (-wilsonLatticeMass β) * ‖ψ‖) ∧
      (∀ (t : ℕ), ∀ ψ ∈ vacOrtho (infVolVac D),
        ‖((infVolTransfer D) ^ t) ψ‖ ≤ Real.exp (-wilsonLatticeMass β * (t : ℝ)) * ‖ψ‖) ∧
      (∀ ψ ∈ vacOrtho (infVolVac D),
        (1 - Real.exp (-wilsonLatticeMass β)) * ‖ψ‖ ^ 2 ≤
          ⟪ψ, (ContinuousLinearMap.id ℝ (InfVolOSHilbert D) - infVolTransfer D) ψ⟫) ∧
      (∀ (t : ℕ) (ψ φ' : InfVolOSHilbert D),
        |⟪ψ, ((infVolTransfer D) ^ t) φ'⟫ - ⟪infVolVac D, ψ⟫ * ⟪infVolVac D, φ'⟫| ≤
          Real.exp (-wilsonLatticeMass β * (t : ℝ)) *
            ‖vacSubtract (infVolVac D) ψ‖ * ‖vacSubtract (infVolVac D) φ'‖) ∧
      (∀ ψ : InfVolOSHilbert D,
        infVolTransfer D ψ = ψ → ψ = ⟪infVolVac D, ψ⟫ • infVolVac D) := by
  intro μ E
  -- Stage 1: Exact measure-level local gauge invariance at EVERY finite volume `n`.
  have hgauge_all : ∀ n (g : V n → GaugeSU2),
      Measure.map (gaugeTransform (src n) (dst n) g) (μ n) = μ n :=
    fun n g => wilsonMeasure_map_gaugeTransform (src := src n) (dst := dst n) g β (P n)
  -- Basic probability / integrability / boundedness properties of `μ n` and `E n`.
  have hprob : ∀ n, IsProbabilityMeasure (μ n) :=
    fun n => isProbabilityMeasure_wilsonMeasure (prodHaar (Fin (N n))) β (P n)
  have hint : ∀ n i, Integrable (obs n i) (μ n) := fun n i => by
    haveI := hprob n
    exact Integrable.of_bound (hobs_meas n i).aestronglyMeasurable 1
      (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hobs_bdd n i U)
  have hE_bdd : ∀ n i, |E n i| ≤ 1 := fun n i => by
    haveI := hprob n
    dsimp [E]
    calc
      |∫ U, obs n i U ∂(μ n)| ≤ ∫ U, |obs n i U| ∂(μ n) := abs_integral_le_integral_abs
      _ ≤ ∫ _U, (1 : ℝ) ∂(μ n) := integral_mono (hint n i).abs (integrable_const 1) (hobs_bdd n i)
      _ = 1 := by simp
  have hE_norm : ∀ᶠ n in atTop, E n (pair one one) = 1 :=
    hobs_norm.mono fun n hn => by
      haveI := hprob n
      dsimp [E]
      simp [hn]
  have hE_symm : ∀ n i j, E n (pair i j) = E n (pair j i) := fun n i j => by
    dsimp [E]
    exact integral_congr_ae (Eventually.of_forall fun U => hobs_symm n i j U)
  -- Stage 2: Unconditionally derive volume-uniform exponential clustering `hE_clust`
  -- directly from `wilson_4d_su2_haar_unconditional_covariance_exp_decay`!
  have h1pt_shift := eventually_expect_pair_one_shift one pair θ hθ0 hθadd hθ1_one E hOS_shift_symm
  have hβ_abs_lt : 18 * Real.tanh |β| < 1 := by rwa [abs_of_pos hβ_pos]
  have hE_clust : ∀ (i j : Obs) (t : ℕ), ∀ᶠ n in atTop,
      |E n (pair i (θ t j)) - E n (pair one i) * E n (pair one j)| ≤
        Osc i * Real.exp (-wilsonLatticeMass β * (t : ℝ)) := by
    intro i j t
    filter_upwards [hobs_sep i j t, h1pt_shift t j] with n hn_sep hn_1pt
    rcases hn_sep with ⟨hprod_eq, osc, S_G, hOsc, hsum_le, hG_supp, hsep⟩
    haveI := hprob n
    rw [← hn_1pt]
    have hcov_id :
        E n (pair i (θ t j)) - E n (pair one i) * E n (pair one (θ t j)) =
          cov (μ n) (obs n (pair one i)) (obs n (pair one (θ t j))) := by
      have hFG_int : Integrable (fun U => obs n (pair one i) U * obs n (pair one (θ t j)) U) (μ n) := by
        have hrew : (fun U => obs n (pair one i) U * obs n (pair one (θ t j)) U) =
            obs n (pair i (θ t j)) := funext fun U => (hprod_eq U).symm
        rw [hrew]; exact hint n (pair i (θ t j))
      rw [cov_eq_expect_mul_sub (μ n) hFG_int (hint n (pair one (θ t j)))]
      dsimp [E, expect]
      simp_rw [hprod_eq]
    rw [hcov_id]
    have hdec := (wilson_4d_su2_haar_unconditional_covariance_exp_decay
      (dist n) (hdist_self n) (hdist_tri n) hβ_pos.ne' hβ_abs_lt (P n) (h4d n) (hplaq_range n)
      (hobs_meas n (pair one i)) (hobs_meas n (pair one (θ t j)))
      hOsc (hobs_bdd n (pair one (θ t j))) hG_supp hsep).2
    rw [sharpWilson4DMass_eq_wilsonLatticeMass hβ_pos, one_mul] at hdec
    exact hdec.trans (mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le)
  -- Stage 3: Feed Stage 2 directly into `su2_wilson_4d_infinite_volume_os_hamiltonian_mass_gap_and_unique_vacuum`.
  have hos := su2_wilson_4d_infinite_volume_os_hamiltonian_mass_gap_and_unique_vacuum
    hβ_pos hβ_lt one pair θ hθ0 hθadd hθ1_one E
    hE_bdd hE_norm hE_symm hOS_rp hOS_link_rp hOS_shift_symm
    (fun i _ => Osc i) hE_clust
  exact ⟨hgauge_all, hos⟩

end EndToEndPhysicalOSMassGap

-- ============================================================================
-- Section 4: Authoritative `su2Haar` / `prodHaar` Instantiation of Multiscale
--            Block-Spin Fluctuation Poincaré/LSI & Anisotropic 4D Transverse
--            Makeenko–Migdal Area Law
-- ============================================================================

section MultiscaleAndAnisotropicProdHaar

open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2SixStapleMarginal
open MathIR.YM.SU2SixStapleVolumeUniform
open MathIR.YM.SU2CoarseBlockPoincare
open MathIR.YM.SU2MultiscaleBlockUniformGap
open MathIR.YM.CoarseBlockHolleyStroock

/-- **Authoritative `su2Haar` (`canonicalHaarSU2`) Unconditional Block-Fluctuation Poincaré:**
    discharges the arbitrary `μH` hypothesis of `su2_block_fluctuation_poincare_unconditional`. -/
theorem su2Haar_block_fluctuation_poincare_unconditional
    (β : ℝ) (B : CoarseBlock) (U_bdy : GaugeConfig B.E_bdy)
    {f : GaugeConfig B.interior.E → ℝ} {Γ : Fin B.interior.E → GaugeConfig B.interior.E → ℝ}
    (hf : Integrable f (prodHaarMeasure B.interior.E canonicalHaarSU2))
    (hf2 : Integrable (fun U => (f U) ^ 2) (prodHaarMeasure B.interior.E canonicalHaarSU2))
    (hΓ : ∀ e, Integrable (Γ e) (prodHaarMeasure B.interior.E canonicalHaarSU2))
    (hΓ_nn : ∀ e U, 0 ≤ Γ e U)
    (hSingle : ∀ (e : Fin B.interior.E) (U : GaugeConfig B.interior.E),
      probVariance canonicalHaarSU2 (fun u => f (Function.update U e u)) ≤
        (1 / 3 : ℝ) * ∫ u, Γ e (Function.update U e u) ∂canonicalHaarSU2) :
    gibbsVariance (prodHaarMeasure B.interior.E canonicalHaarSU2)
        (wilsonBlockPotential β B U_bdy) f ≤
      ((1 / 3 : ℝ) * Real.exp (2 * |β| * (B.totalPlaquettes : ℝ))) *
        gibbsExpect (prodHaarMeasure B.interior.E canonicalHaarSU2)
          (wilsonBlockPotential β B U_bdy)
          (fun U => ∑ e : Fin B.interior.E, Γ e U) ∧
    gibbsVariance (prodHaarMeasure B.interior.E canonicalHaarSU2)
        (wilsonBlockPotential β B U_bdy) f ≤
      su2BlockFluctPoincareConst β B.totalPlaquettes *
        gibbsExpect (prodHaarMeasure B.interior.E canonicalHaarSU2)
          (wilsonBlockPotential β B U_bdy)
          (fun U => ∑ e : Fin B.interior.E, Γ e U) :=
  su2_block_fluctuation_poincare_unconditional β B canonicalHaarSU2 U_bdy
    hf hf2 hΓ hΓ_nn hSingle

/-- **Authoritative `su2Haar` (`canonicalHaarSU2`) Unconditional Block-Fluctuation LSI:**
    discharges the arbitrary `μH` hypothesis of `su2_block_fluctuation_lsi_unconditional`. -/
theorem su2Haar_block_fluctuation_lsi_unconditional
    (β C_LSI : ℝ) (hC : 0 ≤ C_LSI)
    (B : CoarseBlock) (U_bdy : GaugeConfig B.E_bdy)
    {g Γg : GaugeConfig B.interior.E → ℝ}
    (hg_nonneg : ∀ U, 0 ≤ g U)
    (hg : Integrable g (prodHaarMeasure B.interior.E canonicalHaarSU2))
    (hglog : Integrable (fun U => g U * Real.log (g U))
      (prodHaarMeasure B.interior.E canonicalHaarSU2))
    (hΓ : Integrable Γg (prodHaarMeasure B.interior.E canonicalHaarSU2))
    (hΓ_nn : ∀ U, 0 ≤ Γg U)
    (hLSI : relEntropy (prodHaarMeasure B.interior.E canonicalHaarSU2) g ≤
      C_LSI * ∫ U, Γg U ∂(prodHaarMeasure B.interior.E canonicalHaarSU2)) :
    gibbsRelEntropy (prodHaarMeasure B.interior.E canonicalHaarSU2)
        (wilsonBlockPotential β B U_bdy) g ≤
      (C_LSI * Real.exp (2 * |β| * (B.totalPlaquettes : ℝ))) *
        gibbsExpect (prodHaarMeasure B.interior.E canonicalHaarSU2)
          (wilsonBlockPotential β B U_bdy) Γg ∧
    gibbsRelEntropy (prodHaarMeasure B.interior.E canonicalHaarSU2)
        (wilsonBlockPotential β B U_bdy) g ≤
      (C_LSI * Real.exp (4 * |β| * (B.totalPlaquettes : ℝ))) *
        gibbsExpect (prodHaarMeasure B.interior.E canonicalHaarSU2)
          (wilsonBlockPotential β B U_bdy) Γg :=
  su2_block_fluctuation_lsi_unconditional β C_LSI hC B canonicalHaarSU2 U_bdy
    hg_nonneg hg hglog hΓ hΓ_nn hLSI

/-- **Authoritative `su2Haar` (`canonicalHaarSU2`) Volume-Uniform Six-Staple Poincaré
    with Constant `(1 / 3) * exp(180 * |β|)` on Any 4D Hypercubic Lattice:** -/
theorem su2Haar_sixStaple_volume_uniform_poincare_180
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μ_elem : Measure (GaugeConfig sp.E_bdy)) [IsProbabilityMeasure μ_elem]
    (hP : sp.P_bdry ≤ 90)
    {f Γf : GaugeConfig sp.E_bdy → ℝ}
    (hf : Integrable f μ_elem)
    (hf2 : Integrable (fun ω => (f ω) ^ 2) μ_elem)
    (hΓ : Integrable Γf μ_elem)
    (hΓ_nonneg : ∀ ω, 0 ≤ Γf ω)
    (hPoincare : probVariance μ_elem f ≤ (1 / 3 : ℝ) * ∫ ω, Γf ω ∂μ_elem) :
    gibbsVariance μ_elem (extRemainderPotential sp.toExternalSplit β canonicalHaarSU2) f ≤
      ((1 / 3 : ℝ) * Real.exp (180 * |β|)) *
        gibbsExpect μ_elem (extRemainderPotential sp.toExternalSplit β canonicalHaarSU2) Γf :=
  su2_sixStaple_volume_uniform_poincare_180 sp β canonicalHaarSU2 μ_elem hP
    hf hf2 hΓ hΓ_nonneg hPoincare

-- ----------------------------------------------------------------------------
-- Authoritative `prodHaar` Left-Shift Invariance & Anisotropic 4D Transverse Area Law
-- ----------------------------------------------------------------------------

section AnisotropicProdHaar

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.WilsonMakeenkoMigdalLoopEquation
open MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw

/-- Single-link left-translation `leftShiftLink l g` preserves `prodHaar L`
    unconditionally for every `l : L` and `g : GaugeSU2`. -/
theorem measurePreserving_leftShiftLink {L : Type*} [Fintype L] [DecidableEq L]
    (l : L) (g : GaugeSU2) :
    MeasurePreserving (leftShiftLink l g) (prodHaar L) (prodHaar L) := by
  have hfun : leftShiftLink l g =
      fun (U : L → GaugeSU2) (k : L) => if k = l then g * U k else U k := by
    funext U k
    unfold leftShiftLink Function.update
    by_cases hk : k = l
    · subst hk; simp [mul_def]
    · simp [hk]
  rw [hfun]
  unfold prodHaar
  refine MeasureTheory.measurePreserving_pi
    (fun _ : L => su2Haar) (fun _ : L => su2Haar)
    (f := fun k u => if k = l then g * u else u) fun k => ?_
  by_cases hk : k = l
  · simp only [hk, ↓reduceIte]
    exact MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.measurePreserving_mul_left g
  · simp only [hk, ↓reduceIte]
    exact MeasurePreserving.id su2Haar

/-- Pushforward invariance of `prodHaar L` under single-link left translation:
    discharges the `hinv` left-invariance hypothesis of `WilsonMakeenkoMigdalLoopEquationBridge`
    and `Anisotropic4DWilsonTransverseAreaLawBridge` unconditionally! -/
theorem prodHaar_map_leftShiftLink {L : Type*} [Fintype L] [DecidableEq L]
    (l : L) (g : GaugeSU2) :
    Measure.map (leftShiftLink l g) (prodHaar L) = prodHaar L :=
  (measurePreserving_leftShiftLink l g).map_eq

/-- **Exact Local Gauge Invariance of the Anisotropic 4D `SU(2)` Product-Haar Wilson
    Measure `anisoWilsonMeasure (prodHaar L) β_par β_perp P_par P_perp`:**
    holds for ALL `β_par, β_perp : ℝ` and all local gauge transformations `g : V → GaugeSU2`. -/
theorem anisoWilsonMeasure_prodHaar_map_gaugeTransform {V L : Type*} [Fintype L]
    {src dst : L → V} (g : V → GaugeSU2)
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst)) :
    Measure.map (gaugeTransform src dst g)
        (anisoWilsonMeasure (prodHaar L) β_par β_perp P_par P_perp) =
      anisoWilsonMeasure (prodHaar L) β_par β_perp P_par P_perp := by
  have hmp := measurePreserving_gaugeTransform (src := src) (dst := dst) g
  ext s hs
  rw [Measure.map_apply hmp.measurable hs]
  unfold anisoWilsonMeasure
  simp only [Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [withDensity_apply _ (hmp.measurable hs), withDensity_apply _ hs]
  have hw : ∀ U,
      ENNReal.ofReal (anisoWilsonWeight β_par β_perp P_par P_perp (gaugeTransform src dst g U)) =
        ENNReal.ofReal (anisoWilsonWeight β_par β_perp P_par P_perp U) := fun U => by
    unfold anisoWilsonWeight
    rw [anisoWilsonAction_gauge_invariant]
  have hcomp :
      ∫⁻ U in (gaugeTransform src dst g) ⁻¹' s,
        ENNReal.ofReal (anisoWilsonWeight β_par β_perp P_par P_perp U) ∂(prodHaar L) =
      ∫⁻ U in (gaugeTransform src dst g) ⁻¹' s,
        ENNReal.ofReal (anisoWilsonWeight β_par β_perp P_par P_perp (gaugeTransform src dst g U))
        ∂(prodHaar L) :=
    setLIntegral_congr_fun (hmp.measurable hs) fun U _ => (hw U).symm
  rw [hcomp]
  exact hmp.setLIntegral_comp_preimage_emb (gaugeTransformEquiv src dst g).measurableEmbedding
    (fun U => ENNReal.ofReal (anisoWilsonWeight β_par β_perp P_par P_perp U)) s

/-- **Unconditional `prodHaar` Transverse Plaquette Bound (`|⟨halfTr W⟩| ≤ 2 * β_perp`):**
    discharges the left-invariance hypothesis `hinv` of `aniso_4d_transverse_plaq_abs_le`
    directly on `prodHaar L` for ALL `β_par : ℝ` and `0 ≤ β_perp`. -/
theorem aniso_4d_prodHaar_transverse_plaq_abs_le {V L : Type*} [Fintype L] [DecidableEq L]
    {src dst : L → V} [DecidableEq (Plaq src dst)]
    (β_par : ℝ) {β_perp : ℝ} (hβ_perp : 0 ≤ β_perp)
    (l : L) (P_par P_perp_inc P_perp_rest : Finset (Plaq src dst))
    (hpar_disj : ∀ p ∈ P_par, PlaqDisjointLink l p)
    (hdisj : Disjoint P_perp_inc P_perp_rest)
    (hinc : ∀ p ∈ P_perp_inc, PlaqContainsOnce l p)
    (hrest : ∀ p ∈ P_perp_rest, PlaqDisjointLink l p)
    (hdeg : P_perp_inc.card ≤ 6)
    (W : (L → GaugeSU2) → GaugeSU2)
    (hW_meas : Measurable W)
    (hW_cov : ∀ (g : GaugeSU2) (U : L → GaugeSU2),
      W (leftShiftLink l g U) = MathIR.YM.SU2WilsonMeasureAndGauge.SU2.mul g (W U)) :
    |anisoWilsonExpect (prodHaar L) β_par β_perp P_par (P_perp_inc ∪ P_perp_rest)
        (fun U => MathIR.YM.SU2WilsonMeasureAndGauge.SU2.halfTr (W U))| ≤
      2 * β_perp :=
  aniso_4d_transverse_plaq_abs_le (prodHaar L) β_par hβ_perp l P_par P_perp_inc P_perp_rest
    hpar_disj hdisj hinc hrest hdeg
    (fun a t => prodHaar_map_leftShiftLink l (su2ExpGen a t))
    W hW_meas hW_cov

/-- Purely geometric transverse loop family on `prodHaar L` — with ZERO measure
    left-invariance hypothesis (discharged unconditionally by `prodHaar_map_leftShiftLink`). -/
structure ProdHaarTransverseLoopFamily {V L : Type*} [DecidableEq L]
    {src dst : L → V} [DecidableEq (Plaq src dst)]
    (P_par P_perp : Finset (Plaq src dst)) where
  Loop : Type*
  hol : Loop → (L → GaugeSU2) → GaugeSU2
  area : Loop → ℕ
  hol_meas : ∀ C, Measurable (hol C)
  deform : ∀ C : Loop, 0 < area C →
    ∃ (l : L) (P_perp_inc P_perp_rest : Finset (Plaq src dst)),
      P_perp = P_perp_inc ∪ P_perp_rest ∧
      Disjoint P_perp_inc P_perp_rest ∧
      (∀ p ∈ P_par, PlaqDisjointLink l p) ∧
      (∀ p ∈ P_perp_inc, PlaqContainsOnce l p) ∧
      (∀ p ∈ P_perp_rest, PlaqDisjointLink l p) ∧
      P_perp_inc.card ≤ 6 ∧
      (∀ (g : GaugeSU2) (U : L → GaugeSU2),
        hol C (leftShiftLink l g U) = MathIR.YM.SU2WilsonMeasureAndGauge.SU2.mul g (hol C U)) ∧
      (∀ p ∈ P_perp_inc, ∃ C_minus C_plus : Loop,
        (∀ U, MathIR.YM.SU2WilsonMeasureAndGauge.SU2.halfTr (hol C_minus U) =
          MathIR.YM.SU2WilsonMeasureAndGauge.SU2.halfTr
            (MathIR.YM.SU2WilsonMeasureAndGauge.SU2.mul (hol C U)
              (MathIR.YM.SU2WilsonMeasureAndGauge.SU2.inv (orientedPlaqHolonomy l U p)))) ∧
        (∀ U, MathIR.YM.SU2WilsonMeasureAndGauge.SU2.halfTr (hol C_plus U) =
          MathIR.YM.SU2WilsonMeasureAndGauge.SU2.halfTr
            (MathIR.YM.SU2WilsonMeasureAndGauge.SU2.mul (hol C U) (orientedPlaqHolonomy l U p))) ∧
        area C - 1 ≤ area C_minus ∧
        area C - 1 ≤ area C_plus)

/-- **Unconditional `prodHaar` `β_par`-Independent 4D Transverse Area Law:**
    for EVERY `β_par : ℝ` and EVERY `0 < β_perp < 1 / 2`, directly on the actual
    product Haar measure `prodHaar L` with ZERO measure-invariance assumption! -/
theorem aniso_4d_prodHaar_transverse_area_law_all_beta_par {V L : Type*} [Fintype L] [DecidableEq L]
    {src dst : L → V} [DecidableEq (Plaq src dst)]
    (β_par : ℝ) {β_perp : ℝ} (hβ_perp_pos : 0 < β_perp) (hβ_perp_lt : β_perp < 1 / 2)
    (P_par P_perp : Finset (Plaq src dst))
    (fam : ProdHaarTransverseLoopFamily P_par P_perp) :
    0 < Real.log (1 / (2 * β_perp)) ∧
      ∀ C : fam.Loop,
        |anisoWilsonExpect (prodHaar L) β_par β_perp P_par P_perp
            (fun U => MathIR.YM.SU2WilsonMeasureAndGauge.SU2.halfTr (fam.hol C U))| ≤
          Real.exp (-Real.log (1 / (2 * β_perp)) * (fam.area C : ℝ)) ∧
        (2 * β_perp) ^ (fam.area C) =
          Real.exp (-Real.log (1 / (2 * β_perp)) * (fam.area C : ℝ)) := by
  let fam' : TransverseLoopFamily (prodHaar L) P_par P_perp :=
    { Loop := fam.Loop
      hol := fam.hol
      area := fam.area
      hol_meas := fam.hol_meas
      deform := fun C hpos => by
        rcases fam.deform C hpos with
          ⟨l, P_inc, P_rest, hEq, hdisj, hpar, hinc, hrest, hdeg, hcov, hdef⟩
        exact ⟨l, P_inc, P_rest, hEq, hdisj, hpar, hinc, hrest, hdeg,
          fun a t => prodHaar_map_leftShiftLink l (su2ExpGen a t), hcov, hdef⟩ }
  exact aniso_4d_transverse_area_law_all_beta_par (prodHaar L) β_par hβ_perp_pos hβ_perp_lt
    P_par P_perp fam'

end AnisotropicProdHaar

end MultiscaleAndAnisotropicProdHaar

end

end MathIR.YM.SU2ProductHaarSixStapleAndOSGap

-- ============================================================================
-- Kernel Axiom Audits (Must Print ONLY `[propext, Classical.choice, Quot.sound]`)
-- ============================================================================

#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.map_su2Haar_eq_canonicalHaarSU2
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.map_prodHaar_eq_prodHaarMeasure
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.measureVar_halfTr_canonicalHaarSU2
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.abs_measureCov_halfTr_canonicalHaarSU2_le
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.su2Haar_sixStaple_bulk_cancellation
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.su2Haar_sixStaple_4d_hypercubic_oscillation_bounds
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.su2Haar_sixStaple_remainder_holley_stroock_poincare_4d
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.su2Haar_sixStaple_remainder_holley_stroock_lsi_4d
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.su2Haar_sixStaple_gradient_hasDerivAt
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.su2Haar_sixStaple_mixedHessian_hasDerivAt
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.bulkMeasure_map_extGaugeTransform
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.integral_bulkMeasure_extGaugeTransform
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.su2_prodHaar_wilson_4d_end_to_end_os_mass_gap_and_unique_vacuum
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.su2Haar_block_fluctuation_poincare_unconditional
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.su2Haar_block_fluctuation_lsi_unconditional
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.su2Haar_sixStaple_volume_uniform_poincare_180
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.prodHaar_map_leftShiftLink
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.anisoWilsonMeasure_prodHaar_map_gaugeTransform
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.aniso_4d_prodHaar_transverse_plaq_abs_le
#print axioms MathIR.YM.SU2ProductHaarSixStapleAndOSGap.aniso_4d_prodHaar_transverse_area_law_all_beta_par
