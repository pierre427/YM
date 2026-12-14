import MathIR.YM.SU2WilsonSmearedLinkLipschitz

/-!
  MathIR/YM/SU2WilsonLocalDirichletUniform.lean
  ---------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, standard axioms only).

  Phase 5 volume-uniform local Dirichlet bound (eliminating the global `|S.Edge| = 3 M³`
  Cauchy–Schwarz factor from `barePlaqSum_oneStepDirichletEnergy_le`):

  1. **Per-edge two-slice temporal defect & finite-support local Dirichlet bound**
     (`twoSliceExpectedEdgeTemporalDefect`,
      `oneStepDirichletEnergy_le_of_local_lip_temporalDefect`):
     For ANY gauge-invariant observable `f` supported on a finite edge set `A : Finset S.Edge`
     with local link-Lipschitz bound
       `(f U₀ - f U₁)² ≤ L_f² * ∑ e ∈ A, sqNorm4 (q(U₀ e) - q(U₁ e))`,
     proves the **volume-uniform** (no `|S.Edge|` factor!) bound:
       `oneStepDirichletEnergy S E (centeredMark S E f hf)
          ≤ L_f² * ∑ e ∈ A, twoSliceExpectedEdgeTemporalDefect S E e`.

  2. **Volume-uniform single bare spatial plaquette bound (`singleBarePlaq_oneStepDirichletEnergy_le`,
     `singleBarePlaq_oneStepDirichletEnergy_le_sixteen_mul`):**
     For ANY spatial plaquette `p : S.Plaq` on ANY `SpatialSlice S`:
       `oneStepDirichletEnergy S E (smearedSinglePlaqVec S E α 0 p)
          ≤ 4 * (twoSliceExpectedEdgeTemporalDefect S E (S.p0 p) +
                 twoSliceExpectedEdgeTemporalDefect S E (S.p1 p) +
                 twoSliceExpectedEdgeTemporalDefect S E (S.p2 p) +
                 twoSliceExpectedEdgeTemporalDefect S E (S.p3 p))`,
     and whenever each edge satisfies `twoSliceExpectedEdgeTemporalDefect S E e ≤ D_link`,
       `oneStepDirichletEnergy S E (smearedSinglePlaqVec S E α 0 p) ≤ 16 * D_link`
     — completely volume-uniform `O(1 / β)` with ZERO `M³` factor!

  3. **Unconditional `hNonzero` for any single smeared/bare spatial plaquette**
     (`smearedSinglePlaqVec_ne_zero_of_spatialTorus3D`):
     On `spatialTorus3D M` (`2 ≤ M`), for EVERY plaquette `p`, EVERY `β : ℝ`, EVERY
     `0 ≤ α < 1/5`, and EVERY `n : ℕ`, `smearedSinglePlaqVec (spatialTorus3D M) E α n p ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter Topology MeasureTheory
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2WilsonKLSusceptibility (centeredMark centeredMark_orth)
open MathIR.YM.SU2WilsonSlabSurvivalToContinuum
open MathIR.YM.SU2WilsonSmearedPlaquetteDirichlet
open MathIR.YM.SU2WilsonSmearedDirichletDischarge
open MathIR.YM.SU2WilsonSmearedLinkLipschitz
open MathIR.Bridge.CompactGroupOSInstantiation

namespace MathIR.YM.SU2WilsonLocalDirichletUniform

/-! ## 1. Per-edge two-slice temporal defect and volume-uniform local Dirichlet bound -/

/-- Expected temporal plaquette defect on a single spatial edge `e` under the two-slice
ground-state measure. -/
def twoSliceExpectedEdgeTemporalDefect (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (e : S.Edge) : ℝ :=
  ∫ U₀, (∫ U₁, (1 - halfReTr (U₀ e * (U₁ e)⁻¹)) *
    twoSliceWeight S E U₀ U₁ ∂(sliceHaar S)) ∂(sliceHaar S)

theorem twoSliceExpectedEdgeTemporalDefect_nonneg (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (e : S.Edge) :
    0 ≤ twoSliceExpectedEdgeTemporalDefect S E e := by
  unfold twoSliceExpectedEdgeTemporalDefect
  refine integral_nonneg fun U₀ => integral_nonneg fun U₁ => ?_
  exact mul_nonneg (by linarith [(halfReTr_mem_Icc (U₀ e * (U₁ e)⁻¹)).2])
    (twoSliceWeight_nonneg S E U₀ U₁)

/-- **Volume-uniform local-support Dirichlet bound (zero `|S.Edge|` factor):**
if `(f U₀ - f U₁)² ≤ L_f² * ∑ e ∈ A, sqNorm4 (q(U₀ e) - q(U₁ e))` for a finite edge set
`A : Finset S.Edge`, then
  `oneStepDirichletEnergy S E (centeredMark S E f hf)
     ≤ L_f² * ∑ e ∈ A, twoSliceExpectedEdgeTemporalDefect S E e`. -/
theorem oneStepDirichletEnergy_le_of_local_lip_temporalDefect (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    (A : Finset S.Edge) {L_f : ℝ}
    (hLip : ∀ U₀ U₁ : SpatialConfig S,
      (f U₀ - f U₁) ^ 2 ≤
        L_f ^ 2 * ∑ e ∈ A, sqNorm4 (fun i => (su2ToS3 (U₀ e)).1 i - (su2ToS3 (U₁ e)).1 i)) :
    oneStepDirichletEnergy S E (centeredMark S E f hf) ≤
      L_f ^ 2 * ∑ e ∈ A, twoSliceExpectedEdgeTemporalDefect S E e := by
  set μ := sliceHaar S
  rw [oneStepDirichletEnergy_eq_half_twoSlice_sq S E f hf]
  -- Integrability bounds on `μ.prod μ`
  obtain ⟨Bf, hBf⟩ := f.bounded'
  obtain ⟨Bψ, hBψ⟩ := E.ψ0.bounded'
  obtain ⟨BK, hBK⟩ := (wilsonTransferKernelBM S β).bounded'
  have hBψ0 : 0 ≤ Bψ := (abs_nonneg _).trans (hBψ (fun _ => 1))
  have hBK0 : 0 ≤ BK := (abs_nonneg _).trans (hBK (fun _ => 1) (fun _ => 1))
  have hW_bound : ∀ U₀ U₁, |twoSliceWeight S E U₀ U₁| ≤ Bψ ^ 2 * BK / E.r0 := fun U₀ U₁ => by
    rw [abs_of_nonneg (twoSliceWeight_nonneg S E U₀ U₁)]
    unfold twoSliceWeight
    have h1 := (le_abs_self _).trans (hBψ U₀)
    have h2 := (le_abs_self _).trans (hBψ U₁)
    have h3 : wilsonTransferKernel S β U₀ U₁ ≤ BK := (le_abs_self _).trans (hBK U₀ U₁)
    refine div_le_div_of_nonneg_right ?_ E.r0_pos.le
    calc E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁
        = (E.ψ0 U₀ * E.ψ0 U₁) * wilsonTransferKernel S β U₀ U₁ := by ring
      _ ≤ (Bψ * Bψ) * BK := mul_le_mul (mul_le_mul h1 h2 (E.ψ0_pos U₁).le hBψ0) h3
          (by unfold wilsonTransferKernel; positivity) (mul_nonneg hBψ0 hBψ0)
      _ = Bψ ^ 2 * BK := by ring
  have hW_meas : Measurable (fun q : SpatialConfig S × SpatialConfig S =>
      twoSliceWeight S E q.1 q.2) := by
    unfold twoSliceWeight
    exact (((E.ψ0.measurable'.comp measurable_fst).mul
      (wilsonTransferKernelBM S β).measurable').mul
      (E.ψ0.measurable'.comp measurable_snd)).div_const E.r0
  have hEdge_int : ∀ e : S.Edge,
      Integrable (fun q : SpatialConfig S × SpatialConfig S =>
        (1 - halfReTr (q.1 e * (q.2 e)⁻¹)) * twoSliceWeight S E q.1 q.2) (μ.prod μ) := by
    intro e
    have hc : Continuous (fun q : SpatialConfig S × SpatialConfig S =>
        1 - halfReTr (q.1 e * (q.2 e)⁻¹)) :=
      continuous_const.sub (continuous_halfReTr.comp
        (((continuous_apply e).comp continuous_fst).mul
          ((continuous_apply e).comp continuous_snd).inv))
    refine Integrable.of_bound (hc.measurable.mul hW_meas).aestronglyMeasurable
      (2 * (Bψ ^ 2 * BK / E.r0)) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hnn : 0 ≤ 1 - halfReTr (q.1 e * (q.2 e)⁻¹) := by
      linarith [(halfReTr_mem_Icc (q.1 e * (q.2 e)⁻¹)).2]
    have hub : 1 - halfReTr (q.1 e * (q.2 e)⁻¹) ≤ 2 := by
      linarith [(halfReTr_mem_Icc (q.1 e * (q.2 e)⁻¹)).1]
    rw [abs_of_nonneg hnn]
    exact mul_le_mul hub (hW_bound q.1 q.2) (abs_nonneg _) (by norm_num)
  have hLHS_int : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      (f q.1 - f q.2) ^ 2 * twoSliceWeight S E q.1 q.2) (μ.prod μ) := by
    have hBf0 : 0 ≤ Bf := (abs_nonneg _).trans (hBf (fun _ => 1))
    refine Integrable.of_bound
      ((((f.measurable'.comp measurable_fst).sub (f.measurable'.comp measurable_snd)).pow_const 2).mul
        hW_meas).aestronglyMeasurable
      ((Bf + Bf) ^ 2 * (Bψ ^ 2 * BK / E.r0)) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul
      (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hBf q.1) (hBf q.2))) 2)
      (hW_bound q.1 q.2) (abs_nonneg _) (by positivity)
  have hSum_int : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      ∑ e ∈ A, (1 - halfReTr (q.1 e * (q.2 e)⁻¹)) * twoSliceWeight S E q.1 q.2) (μ.prod μ) :=
    integrable_finsetSum A fun e _ => hEdge_int e
  have hRHS_eq :
      L_f ^ 2 * ∑ e ∈ A, twoSliceExpectedEdgeTemporalDefect S E e =
        (1 / 2) * ∫ q : SpatialConfig S × SpatialConfig S,
          (2 * L_f ^ 2) * (∑ e ∈ A, (1 - halfReTr (q.1 e * (q.2 e)⁻¹)) *
            twoSliceWeight S E q.1 q.2) ∂(μ.prod μ) := by
    have h1 : ∑ e ∈ A, twoSliceExpectedEdgeTemporalDefect S E e =
        ∫ q : SpatialConfig S × SpatialConfig S,
          ∑ e ∈ A, (1 - halfReTr (q.1 e * (q.2 e)⁻¹)) * twoSliceWeight S E q.1 q.2 ∂(μ.prod μ) := by
      rw [integral_finsetSum A fun e _ => hEdge_int e]
      refine Finset.sum_congr rfl fun e _ => ?_
      unfold twoSliceExpectedEdgeTemporalDefect
      exact (integral_prod _ (hEdge_int e)).symm
    rw [h1, integral_const_mul]
    ring
  rw [← integral_prod _ hLHS_int, hRHS_eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine integral_mono hLHS_int (hSum_int.const_mul (2 * L_f ^ 2)) fun q => ?_
  have hpt := hLip q.1 q.2
  simp_rw [quatDiffSq_eq_two_mul_temporalDefect, ← Finset.mul_sum] at hpt
  have hmul := mul_le_mul_of_nonneg_right hpt (twoSliceWeight_nonneg S E q.1 q.2)
  calc (f q.1 - f q.2) ^ 2 * twoSliceWeight S E q.1 q.2
      ≤ L_f ^ 2 * (2 * ∑ e ∈ A, (1 - halfReTr (q.1 e * (q.2 e)⁻¹))) *
          twoSliceWeight S E q.1 q.2 := hmul
    _ = 2 * L_f ^ 2 * ∑ e ∈ A, (1 - halfReTr (q.1 e * (q.2 e)⁻¹)) *
          twoSliceWeight S E q.1 q.2 := by
        rw [← Finset.sum_mul]; ring

/-! ## 2. Volume-uniform single spatial plaquette Dirichlet bound & `hNonzero` -/

/-- Centered gauge-invariant vector in `physSubspace S` for a single `n`-step APE-smeared
spatial plaquette `p`. -/
def smearedSinglePlaqVec (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
    (α : ℝ) (n : ℕ) (p : S.Plaq) : physSubspace S :=
  centeredMark S E (smearedSpatialPlaquetteObs S α n p)
    (smearedSpatialPlaquetteObs_gaugeInvariant S α n p)

theorem smearedSinglePlaqVec_orth (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
    (α : ℝ) (n : ℕ) (p : S.Plaq) :
    ⟪psi0Phys S E, smearedSinglePlaqVec S E α n p⟫ = 0 :=
  centeredMark_orth S E (smearedSpatialPlaquetteObs S α n p)
    (smearedSpatialPlaquetteObs_gaugeInvariant S α n p)

/-- **Volume-uniform exact Dirichlet bound for a single bare spatial plaquette (`n = 0`):**
holds on ANY `SpatialSlice S` with constant `4` per edge (ZERO `|S.Edge|` factor!). -/
theorem singleBarePlaq_oneStepDirichletEnergy_le (S : SpatialSlice) {β α : ℝ}
    (E : PrincipalEigenpair S β) (p : S.Plaq) :
    oneStepDirichletEnergy S E (smearedSinglePlaqVec S E α 0 p) ≤
      4 * (twoSliceExpectedEdgeTemporalDefect S E (S.p0 p) +
           twoSliceExpectedEdgeTemporalDefect S E (S.p1 p) +
           twoSliceExpectedEdgeTemporalDefect S E (S.p2 p) +
           twoSliceExpectedEdgeTemporalDefect S E (S.p3 p)) := by
  set μ := sliceHaar S
  let f := smearedSpatialPlaquetteObs S α 0 p
  let hf := smearedSpatialPlaquetteObs_gaugeInvariant S α 0 p
  rw [show smearedSinglePlaqVec S E α 0 p = centeredMark S E f hf from rfl]
  rw [oneStepDirichletEnergy_eq_half_twoSlice_sq S E f hf]
  -- Pointwise 4-edge bound: `(f U₀ - f U₁)² ≤ 4 * (d0² + d1² + d2² + d3²)`
  have hpt : ∀ U₀ U₁ : SpatialConfig S,
      (f U₀ - f U₁) ^ 2 ≤
        8 * ((1 - halfReTr (U₀ (S.p0 p) * (U₁ (S.p0 p))⁻¹)) +
             (1 - halfReTr (U₀ (S.p1 p) * (U₁ (S.p1 p))⁻¹)) +
             (1 - halfReTr (U₀ (S.p2 p) * (U₁ (S.p2 p))⁻¹)) +
             (1 - halfReTr (U₀ (S.p3 p) * (U₁ (S.p3 p))⁻¹))) := by
    intro U₀ U₁
    have h1 : |f U₀ - f U₁| ≤
        qDist (U₀ (S.p0 p)) (U₁ (S.p0 p)) + qDist (U₀ (S.p1 p)) (U₁ (S.p1 p)) +
        qDist (U₀ (S.p2 p)) (U₁ (S.p2 p)) + qDist (U₀ (S.p3 p)) (U₁ (S.p3 p)) :=
      (abs_halfReTr_sub_le_qDist _ _).trans (qDist_plaqHolonomy_le S U₀ U₁ p)
    have hsq : (f U₀ - f U₁) ^ 2 ≤
        (qDist (U₀ (S.p0 p)) (U₁ (S.p0 p)) + qDist (U₀ (S.p1 p)) (U₁ (S.p1 p)) +
         qDist (U₀ (S.p2 p)) (U₁ (S.p2 p)) + qDist (U₀ (S.p3 p)) (U₁ (S.p3 p))) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hcs4 : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
      intro a b c d
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
        sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
    have h4 := hsq.trans (hcs4 _ _ _ _)
    simp_rw [qDist_sq, quatDiffSq_eq_two_mul_temporalDefect] at h4
    linarith
  -- Integrate pointwise bound over `μ.prod μ`
  obtain ⟨Bψ, hBψ⟩ := E.ψ0.bounded'
  obtain ⟨BK, hBK⟩ := (wilsonTransferKernelBM S β).bounded'
  have hBψ0 : 0 ≤ Bψ := (abs_nonneg _).trans (hBψ (fun _ => 1))
  have hBK0 : 0 ≤ BK := (abs_nonneg _).trans (hBK (fun _ => 1) (fun _ => 1))
  have hW_bound : ∀ U₀ U₁, |twoSliceWeight S E U₀ U₁| ≤ Bψ ^ 2 * BK / E.r0 := fun U₀ U₁ => by
    rw [abs_of_nonneg (twoSliceWeight_nonneg S E U₀ U₁)]
    unfold twoSliceWeight
    have h1 := (le_abs_self _).trans (hBψ U₀)
    have h2 := (le_abs_self _).trans (hBψ U₁)
    have h3 : wilsonTransferKernel S β U₀ U₁ ≤ BK := (le_abs_self _).trans (hBK U₀ U₁)
    refine div_le_div_of_nonneg_right ?_ E.r0_pos.le
    calc E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁
        = (E.ψ0 U₀ * E.ψ0 U₁) * wilsonTransferKernel S β U₀ U₁ := by ring
      _ ≤ (Bψ * Bψ) * BK := mul_le_mul (mul_le_mul h1 h2 (E.ψ0_pos U₁).le hBψ0) h3
          (by unfold wilsonTransferKernel; positivity) (mul_nonneg hBψ0 hBψ0)
      _ = Bψ ^ 2 * BK := by ring
  have hW_meas : Measurable (fun q : SpatialConfig S × SpatialConfig S =>
      twoSliceWeight S E q.1 q.2) := by
    unfold twoSliceWeight
    exact (((E.ψ0.measurable'.comp measurable_fst).mul
      (wilsonTransferKernelBM S β).measurable').mul
      (E.ψ0.measurable'.comp measurable_snd)).div_const E.r0
  have hEdge_int : ∀ e : S.Edge,
      Integrable (fun q : SpatialConfig S × SpatialConfig S =>
        (1 - halfReTr (q.1 e * (q.2 e)⁻¹)) * twoSliceWeight S E q.1 q.2) (μ.prod μ) := by
    intro e
    have hc : Continuous (fun q : SpatialConfig S × SpatialConfig S =>
        1 - halfReTr (q.1 e * (q.2 e)⁻¹)) :=
      continuous_const.sub (continuous_halfReTr.comp
        (((continuous_apply e).comp continuous_fst).mul
          ((continuous_apply e).comp continuous_snd).inv))
    refine Integrable.of_bound (hc.measurable.mul hW_meas).aestronglyMeasurable
      (2 * (Bψ ^ 2 * BK / E.r0)) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hnn : 0 ≤ 1 - halfReTr (q.1 e * (q.2 e)⁻¹) := by
      linarith [(halfReTr_mem_Icc (q.1 e * (q.2 e)⁻¹)).2]
    have hub : 1 - halfReTr (q.1 e * (q.2 e)⁻¹) ≤ 2 := by
      linarith [(halfReTr_mem_Icc (q.1 e * (q.2 e)⁻¹)).1]
    rw [abs_of_nonneg hnn]
    exact mul_le_mul hub (hW_bound q.1 q.2) (abs_nonneg _) (by norm_num)
  have hLHS_int : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      (f q.1 - f q.2) ^ 2 * twoSliceWeight S E q.1 q.2) (μ.prod μ) := by
    obtain ⟨Bf, hBf⟩ := f.bounded'
    have hBf0 : 0 ≤ Bf := (abs_nonneg _).trans (hBf (fun _ => 1))
    refine Integrable.of_bound
      ((((f.measurable'.comp measurable_fst).sub (f.measurable'.comp measurable_snd)).pow_const 2).mul
        hW_meas).aestronglyMeasurable
      ((Bf + Bf) ^ 2 * (Bψ ^ 2 * BK / E.r0)) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul
      (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hBf q.1) (hBf q.2))) 2)
      (hW_bound q.1 q.2) (abs_nonneg _) (by positivity)
  have hI0 := hEdge_int (S.p0 p)
  have hI1 := hEdge_int (S.p1 p)
  have hI2 := hEdge_int (S.p2 p)
  have hI3 := hEdge_int (S.p3 p)
  have hI01 : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      (1 - halfReTr (q.1 (S.p0 p) * (q.2 (S.p0 p))⁻¹)) * twoSliceWeight S E q.1 q.2 +
      (1 - halfReTr (q.1 (S.p1 p) * (q.2 (S.p1 p))⁻¹)) * twoSliceWeight S E q.1 q.2) (μ.prod μ) :=
    hI0.add hI1
  have hI23 : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      (1 - halfReTr (q.1 (S.p2 p) * (q.2 (S.p2 p))⁻¹)) * twoSliceWeight S E q.1 q.2 +
      (1 - halfReTr (q.1 (S.p3 p) * (q.2 (S.p3 p))⁻¹)) * twoSliceWeight S E q.1 q.2) (μ.prod μ) :=
    hI2.add hI3
  have hSum_int : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      ((1 - halfReTr (q.1 (S.p0 p) * (q.2 (S.p0 p))⁻¹)) * twoSliceWeight S E q.1 q.2 +
       (1 - halfReTr (q.1 (S.p1 p) * (q.2 (S.p1 p))⁻¹)) * twoSliceWeight S E q.1 q.2) +
      ((1 - halfReTr (q.1 (S.p2 p) * (q.2 (S.p2 p))⁻¹)) * twoSliceWeight S E q.1 q.2 +
       (1 - halfReTr (q.1 (S.p3 p) * (q.2 (S.p3 p))⁻¹)) * twoSliceWeight S E q.1 q.2)) (μ.prod μ) :=
    hI01.add hI23
  have hRHS_eq :
      4 * (twoSliceExpectedEdgeTemporalDefect S E (S.p0 p) +
           twoSliceExpectedEdgeTemporalDefect S E (S.p1 p) +
           twoSliceExpectedEdgeTemporalDefect S E (S.p2 p) +
           twoSliceExpectedEdgeTemporalDefect S E (S.p3 p)) =
        (1 / 2) * ∫ q : SpatialConfig S × SpatialConfig S,
          8 * (((1 - halfReTr (q.1 (S.p0 p) * (q.2 (S.p0 p))⁻¹)) * twoSliceWeight S E q.1 q.2 +
                (1 - halfReTr (q.1 (S.p1 p) * (q.2 (S.p1 p))⁻¹)) * twoSliceWeight S E q.1 q.2) +
               ((1 - halfReTr (q.1 (S.p2 p) * (q.2 (S.p2 p))⁻¹)) * twoSliceWeight S E q.1 q.2 +
                (1 - halfReTr (q.1 (S.p3 p) * (q.2 (S.p3 p))⁻¹)) * twoSliceWeight S E q.1 q.2))
          ∂(μ.prod μ) := by
    rw [integral_const_mul, integral_add hI01 hI23, integral_add hI0 hI1, integral_add hI2 hI3]
    rw [integral_prod _ hI0, integral_prod _ hI1, integral_prod _ hI2, integral_prod _ hI3]
    unfold twoSliceExpectedEdgeTemporalDefect
    ring
  rw [← integral_prod _ hLHS_int, hRHS_eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine integral_mono hLHS_int (hSum_int.const_mul 8) fun q => ?_
  have hmul := mul_le_mul_of_nonneg_right (hpt q.1 q.2) (twoSliceWeight_nonneg S E q.1 q.2)
  linarith

/-- **Explicit volume-uniform corollary:** if every edge has per-link temporal defect `≤ D_link`,
then `oneStepDirichletEnergy S E (smearedSinglePlaqVec S E α 0 p) ≤ 16 * D_link`
(completely independent of spatial volume `M³`!). -/
theorem singleBarePlaq_oneStepDirichletEnergy_le_sixteen_mul (S : SpatialSlice) {β α D_link : ℝ}
    (E : PrincipalEigenpair S β) (p : S.Plaq)
    (hD : ∀ e : S.Edge, twoSliceExpectedEdgeTemporalDefect S E e ≤ D_link) :
    oneStepDirichletEnergy S E (smearedSinglePlaqVec S E α 0 p) ≤ 16 * D_link := by
  have h := singleBarePlaq_oneStepDirichletEnergy_le S (α := α) E p
  linarith [hD (S.p0 p), hD (S.p1 p), hD (S.p2 p), hD (S.p3 p)]

private theorem spatialTorus3D_p0_inj_local (M : ℕ) [NeZero M] :
    Function.Injective (spatialTorus3D M).p0 := by
  intro ⟨x, d⟩ ⟨y, e⟩ h
  fin_cases d <;> fin_cases e <;> simp [spatialTorus3D] at h <;> exact Prod.ext h rfl

private theorem spatialTorus3D_p1_inj_local (M : ℕ) [NeZero M] :
    Function.Injective (spatialTorus3D M).p1 := by
  intro ⟨⟨x1, x2, x3⟩, d⟩ ⟨⟨y1, y2, y3⟩, e⟩ h
  fin_cases d <;> fin_cases e <;> simp [spatialTorus3D] at h <;>
    rcases h with ⟨rfl, rfl, rfl⟩ <;> rfl

private theorem spatialTorus3D_p2_inj_local (M : ℕ) [NeZero M] :
    Function.Injective (spatialTorus3D M).p2 := by
  intro ⟨⟨x1, x2, x3⟩, d⟩ ⟨⟨y1, y2, y3⟩, e⟩ h
  fin_cases d <;> fin_cases e <;> simp [spatialTorus3D] at h <;>
    rcases h with ⟨rfl, rfl, rfl⟩ <;> rfl

private theorem spatialTorus3D_p3_inj_local (M : ℕ) [NeZero M] :
    Function.Injective (spatialTorus3D M).p3 := by
  intro ⟨x, d⟩ ⟨y, e⟩ h
  fin_cases d <;> fin_cases e <;> simp [spatialTorus3D] at h <;> exact Prod.ext h rfl

/-- **Unconditional `hNonzero` for ANY single smeared/bare spatial plaquette on `spatialTorus3D M`:**
holds for EVERY `2 ≤ M`, EVERY `β : ℝ`, EVERY `0 ≤ α < 1/5`, EVERY `n : ℕ`, and EVERY `p`. -/
theorem smearedSinglePlaqVec_ne_zero_of_spatialTorus3D {M : ℕ} [NeZero M] (hM : 2 ≤ M)
    {β α : ℝ} (E : PrincipalEigenpair (spatialTorus3D M) β)
    (hα0 : 0 ≤ α) (hα5 : α < 1 / 5) (n : ℕ) (p : (spatialTorus3D M).Plaq) :
    smearedSinglePlaqVec (spatialTorus3D M) E α n p ≠ 0 := by
  let S := spatialTorus3D M
  let e₀ : S.Edge := S.p0 p
  let U₁ : SpatialConfig S := fun _ => 1
  let U₂ : SpatialConfig S := fun e => if e = e₀ then negOneSU2 else 1
  have hU₁ : IsCentralPM S U₁ := fun _ => Or.inl rfl
  have hU₂ : IsCentralPM S U₂ := fun e => by dsimp [U₂]; split_ifs; exact Or.inr rfl; exact Or.inl rfl
  obtain ⟨hfix1, hcont1⟩ := apeSmear_fixed_and_continuousAt_of_centralPM
    (spatialTorus3D_p0_inj_local M) (spatialTorus3D_p1_inj_local M)
    (spatialTorus3D_p2_inj_local M) (spatialTorus3D_p3_inj_local M) hα0 hα5 hU₁ n
  obtain ⟨hfix2, hcont2⟩ := apeSmear_fixed_and_continuousAt_of_centralPM
    (spatialTorus3D_p0_inj_local M) (spatialTorus3D_p1_inj_local M)
    (spatialTorus3D_p2_inj_local M) (spatialTorus3D_p3_inj_local M) hα0 hα5 hU₂ n
  have hobs_cont : ∀ U, ContinuousAt (apeSmear S α n) U →
      ContinuousAt (smearedSpatialPlaquetteObs S α n p) U := by
    intro U hU
    change ContinuousAt (fun V => halfReTr (plaqHolonomy S (apeSmear S α n V) p)) U
    exact (continuous_halfReTr.comp (continuous_plaqHolonomy S p)).continuousAt.comp hU
  have hval1 : smearedSpatialPlaquetteObs S α n p U₁ = 1 := by
    change halfReTr (plaqHolonomy S (apeSmear S α n U₁) p) = 1
    rw [hfix1]
    have : plaqHolonomy S U₁ p = 1 := by simp [plaqHolonomy, U₁]
    rw [this, SU2WilsonSmearedDirichletDischarge.halfReTr_one]
  have hval2 : smearedSpatialPlaquetteObs S α n p U₂ = -1 := by
    change halfReTr (plaqHolonomy S (apeSmear S α n U₂) p) = -1
    rw [hfix2]
    rcases p with ⟨⟨x, y, z⟩, d⟩
    have hne1 : S.p1 ((x, y, z), d) ≠ e₀ := by
      intro h; have := congrArg Prod.snd h
      fin_cases d <;> simp [S, e₀, spatialTorus3D] at this
    have hne2 : S.p2 ((x, y, z), d) ≠ e₀ := by
      intro h
      fin_cases d
      · have h1 := congrArg (fun q => q.1.2.1) h
        simp [S, e₀, spatialTorus3D] at h1
        omega
      · have h1 := congrArg (fun q => q.1.2.2) h
        simp [S, e₀, spatialTorus3D] at h1
        omega
      · have h1 := congrArg (fun q => q.1.1) h
        simp [S, e₀, spatialTorus3D] at h1
        omega
    have hne3 : S.p3 ((x, y, z), d) ≠ e₀ := by
      intro h; have := congrArg Prod.snd h
      fin_cases d <;> simp [S, e₀, spatialTorus3D] at this
    have hhol : plaqHolonomy S U₂ ((x, y, z), d) = negOneSU2 := by
      simp [plaqHolonomy, U₂, e₀, hne1, hne2, hne3]
    rw [hhol, halfReTr_negOneSU2]
  have hsep : smearedSpatialPlaquetteObs S α n p U₁ ≠ smearedSpatialPlaquetteObs S α n p U₂ := by
    rw [hval1, hval2]; norm_num
  unfold smearedSinglePlaqVec
  exact centeredMark_ne_zero_of_continuousAt_separating E
    (smearedSpatialPlaquetteObs S α n p) (smearedSpatialPlaquetteObs_gaugeInvariant S α n p)
    (hobs_cont U₁ hcont1) (hobs_cont U₂ hcont2) hsep

#print axioms twoSliceExpectedEdgeTemporalDefect_nonneg
#print axioms oneStepDirichletEnergy_le_of_local_lip_temporalDefect
#print axioms smearedSinglePlaqVec_orth
#print axioms singleBarePlaq_oneStepDirichletEnergy_le
#print axioms singleBarePlaq_oneStepDirichletEnergy_le_sixteen_mul
#print axioms smearedSinglePlaqVec_ne_zero_of_spatialTorus3D

end MathIR.YM.SU2WilsonLocalDirichletUniform
