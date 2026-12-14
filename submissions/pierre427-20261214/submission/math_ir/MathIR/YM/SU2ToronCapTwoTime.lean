import Mathlib.Algebra.Order.Chebyshev
import MathIR.YM.SU2JointRefLocalVariance
import MathIR.YM.SU2MultiSliceFiberTemporalGainBridge

/-!
# Two-time comparison inside Wilson chord cells

A change of the initial slice in the normalized Wilson transition changes
only a kinetic tilt, divided by its own normalization. At any positive
lag the same comparison survives, since the remaining steps preserve
positivity. Reversibility permits the estimate at both ends.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace MathIR.YM.SU2ToronCapTwoTime

open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.R2ZeroModeH2CoarseTransitionBridge
open MathIR.YM.R2ZeroModeH2CompressedOperatorBridge
open MathIR.YM.R2ZeroModeH2TransverseBandBridge
open MathIR.YM.SU2SlabLocalDensityRatio
open MathIR.YM.SU2MultiSliceFiberTemporalGain
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2UnitaryTraceChessboardEscape (l2Inner_sq_le_l2NormSq_mul)
open MathIR.YM.SU2JointRefLocalVariance
open MathIR.YM.SU2SpatialGibbsJointReference
open MathIR.YM.SU2JointRefTransverseBand (spatialGibbsMeasure_open_pos)
open MathIR.YM.SU2GlobalInvBetaSingleLinkPoincare
open MathIR.YM.R2Assembly
open MathIR.YM.R2ZeroModeCoordinate
open MathIR.YM.R2ZeroModeH2
open MathIR.YM.R2ZeroModeH2ChangeOfMeasureBridge

noncomputable section

variable {S : SpatialSlice} {β : ℝ}

private theorem doobKernel_le_of_start_chord (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (U V X : SpatialConfig S) :
    doobKernel E U X ≤ Real.exp (2 * β * edgeChordSum V U) * doobKernel E V X := by
  let w (Y : SpatialConfig S) := Real.exp ((β / 2) * spatialWilsonAction S Y)
  let c := Real.exp (β * edgeChordSum V U)
  let q (Y : SpatialConfig S) := E.ψ0 Y / w Y
  have hw (Y : SpatialConfig S) : 0 < w Y := Real.exp_pos _
  have hq (Y : SpatialConfig S) : 0 < q Y := div_pos (E.ψ0_pos Y) (hw Y)
  have hVac : q V ≤ c * q U := halfActionNormalizedVacuum_le hβ E V U
  have hInv : (q U)⁻¹ ≤ c * (q V)⁻¹ := by
    rw [← one_div, ← one_div, mul_one_div]
    exact (div_le_div_iff₀ (hq U) (hq V)).mpr (by simpa only [one_mul] using hVac)
  have hKin : Real.exp (β * interSliceKinetic S U X) ≤
      c * Real.exp (β * interSliceKinetic S V X) := by
    dsimp [c]
    rw [← Real.exp_add]
    have h := Real.exp_le_exp.mp (kinetic_start_tilt_bounds hβ V U X).2
    exact Real.exp_le_exp.mpr (by linarith only [h])
  have hKernel (Y : SpatialConfig S) : doobKernel E Y X =
      ((q Y)⁻¹ * Real.exp (β * interSliceKinetic S Y X)) *
        (w X / (E.r0 * E.ψ0 X)) := by
    unfold doobKernel wilsonTransferKernel q
    field_simp [E.r0_pos.ne', (E.ψ0_pos Y).ne', (E.ψ0_pos X).ne', (hw Y).ne']
    congr 1 <;> dsimp [w] <;> congr 1 <;> ring
  rw [hKernel U, hKernel V]
  have he : Real.exp (2 * β * edgeChordSum V U) = c * c := by
    dsimp [c]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  calc
    _ ≤ ((c * (q V)⁻¹) * (c * Real.exp (β * interSliceKinetic S V X))) *
        (w X / (E.r0 * E.ψ0 X)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hInv hKin (Real.exp_pos _).le (by positivity [hq V, Real.exp_pos (β * edgeChordSum V U)]))
        (by positivity [hw X, E.r0_pos, E.ψ0_pos X])
    _ = _ := by ring

/-- Pointwise likelihood comparison at any positive Wilson lag. Only the
first temporal bond contributes the start-slice chord factor. -/
theorem doobIterate_le_of_start_chord (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {k : ℕ} (hk : 0 < k)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : ∀ U, 0 ≤ f U)
    (U V : SpatialConfig S) :
    (doobMarkovOp E)^[k] f U ≤ Real.exp (2 * β * edgeChordSum V U) *
      (doobMarkovOp E)^[k] f V := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Function.iterate_succ_apply']
  let g := (doobMarkovOp E)^[j] f
  have hg : ∀ X, 0 ≤ g X := doobMarkovOp_iterate_nonneg E j hf
  let π := groundStateMeasure E
  let c := Real.exp (2 * β * edgeChordSum V U)
  change doobMarkovOp E g U ≤ c * doobMarkovOp E g V
  rw [doobMarkovOp_eq_kernelOp E g]
  change (∫ X, doobKernel E U X * g X ∂π) ≤ c * ∫ X, doobKernel E V X * g X ∂π
  rw [← integral_const_mul]
  refine integral_mono (kernelOp_integrable_right π (doobKernelBM E) g U)
    ((kernelOp_integrable_right π (doobKernelBM E) g V).const_mul c) fun X => ?_
  simpa only [c, mul_assoc] using mul_le_mul_of_nonneg_right
    (doobKernel_le_of_start_chord hβ E U V X) (hg X)

/-- Two-time mass of a rectangle under the stationary Wilson law. -/
def rectangleFlow (E : PrincipalEigenpair S β) (k : ℕ)
    (B C : Set (SpatialConfig S)) (hC : MeasurableSet C) : ℝ :=
  ∫ U in B, (doobMarkovOp E)^[k] (indicatorObs C hC) U ∂(groundStateMeasure E)

private theorem indicatorObs_nonneg {X : Type} [MeasurableSpace X]
    (B : Set X) (hB : MeasurableSet B) (x : X) : 0 ≤ indicatorObs B hB x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

private theorem rectangleFlow_nonneg (E : PrincipalEigenpair S β) (k : ℕ)
    (B C : Set (SpatialConfig S)) (hC : MeasurableSet C) :
    0 ≤ rectangleFlow E k B C hC :=
  integral_nonneg (doobMarkovOp_iterate_nonneg E k (indicatorObs_nonneg C hC))

private theorem integral_indicatorObs_mul (μ : Measure (SpatialConfig S))
    (A : Set (SpatialConfig S)) (hA : MeasurableSet A)
    (g : BoundedMeasurableObs (SpatialConfig S)) :
    ∫ U, indicatorObs A hA U * g U ∂μ = ∫ U in A, g U ∂μ := by
  rw [← integral_indicator hA]
  apply integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change A.indicator (fun _ => (1 : ℝ)) U * g U = A.indicator (fun V => g V) U
  by_cases hU : U ∈ A <;> simp [hU]

/-- Reversibility of the stationary two-endpoint rectangle flow. -/
theorem rectangleFlow_symm (E : PrincipalEigenpair S β) (k : ℕ)
    (B C : Set (SpatialConfig S)) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    rectangleFlow E k B C hC = rectangleFlow E k C B hB := by
  unfold rectangleFlow
  rw [← integral_indicatorObs_mul _ B hB, ← integral_indicatorObs_mul _ C hC]
  rw [doobMarkovOp_iterate_selfAdjoint E k]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

/-- Each slice in a small source cell has an outgoing probability bounded
below by the cell-averaged flow, with its source-cell likelihood factor. -/
theorem rectangleFlow_source_pointwise (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {k : ℕ} (hk : 0 < k)
    {A C : Set (SpatialConfig S)} (hA : MeasurableSet A) (hC : MeasurableSet C)
    {D : ℝ} (hD : ∀ U ∈ A, ∀ V ∈ A, edgeChordSum U V ≤ D)
    {V : SpatialConfig S} (hV : V ∈ A) :
    rectangleFlow E k A C hC ≤ (Real.exp (2 * β * D) * (groundStateMeasure E).real A) *
      (doobMarkovOp E)^[k] (indicatorObs C hC) V := by
  let π := groundStateMeasure E
  let c := Real.exp (2 * β * D)
  let g := (doobMarkovOp E)^[k] (indicatorObs C hC)
  have hg := doobMarkovOp_iterate_nonneg E k (indicatorObs_nonneg C hC) V
  calc
    _ ≤ ∫ _ in A, c * g V ∂π := by
      apply setIntegral_mono_on (g.integrable π).integrableOn (integrable_const _).integrableOn hA
      intro U hU
      exact (doobIterate_le_of_start_chord hβ E hk _ (indicatorObs_nonneg C hC) U V).trans
        (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD V hV U hU) (by positivity))) hg)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]; ring

private theorem rectangleFlow_source_compare (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {k : ℕ} (hk : 0 < k)
    {A B C : Set (SpatialConfig S)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hBA : B ⊆ A) {D : ℝ}
    (hD : ∀ U ∈ A, ∀ V ∈ A, edgeChordSum U V ≤ D) :
    (groundStateMeasure E).real B * rectangleFlow E k A C hC ≤
      (Real.exp (2 * β * D) * (groundStateMeasure E).real A) * rectangleFlow E k B C hC := by
  let π := groundStateMeasure E
  let c := Real.exp (2 * β * D)
  let g := (doobMarkovOp E)^[k] (indicatorObs C hC)
  calc
    _ = ∫ _ in B, rectangleFlow E k A C hC ∂π := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ V in B, (c * π.real A) * g V ∂π :=
      setIntegral_mono_on (integrable_const _).integrableOn ((g.integrable π).const_mul _).integrableOn
        hB (fun _ hV => rectangleFlow_source_pointwise hβ E hk hA hC hD (hBA hV))
    _ = _ := by rw [integral_const_mul]; rfl

private theorem rectangleFlow_cross_cell_row (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {k : ℕ} (hk : 0 < k)
    {A A' C : Set (SpatialConfig S)} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hC : MeasurableSet C) (hCA' : C ⊆ A')
    {D D' : ℝ} (hD : ∀ U ∈ A, ∀ V ∈ A, edgeChordSum U V ≤ D)
    (hD' : ∀ U ∈ A', ∀ V ∈ A', edgeChordSum U V ≤ D')
    (hπA : 0 < (groundStateMeasure E).real A) (hπA' : 0 < (groundStateMeasure E).real A')
    {V : SpatialConfig S} (hV : V ∈ A) :
    (Real.exp (-(2 * β * (D + D'))) * rectangleFlow E k A A' hA' /
      ((groundStateMeasure E).real A * (groundStateMeasure E).real A')) *
      (groundStateMeasure E).real C ≤ (doobMarkovOp E)^[k] (indicatorObs C hC) V := by
  let π := groundStateMeasure E
  let c := Real.exp (2 * β * D)
  let c' := Real.exp (2 * β * D')
  let g := (doobMarkovOp E)^[k] (indicatorObs C hC)
  have hc : 0 < c := Real.exp_pos _
  have hc' : 0 < c' := Real.exp_pos _
  have h1 := rectangleFlow_source_pointwise hβ E hk hA hC hD hV
  have h2 := rectangleFlow_source_compare hβ E hk hA' hC hA hCA' hD'
  rw [rectangleFlow_symm E k A' A hA' hA, rectangleFlow_symm E k C A hC hA] at h2
  change rectangleFlow E k A C hC ≤ (c * π.real A) * g V at h1
  change π.real C * rectangleFlow E k A A' hA' ≤ (c' * π.real A') * rectangleFlow E k A C hC at h2
  have hExp : Real.exp (-(2 * β * (D + D'))) = (c * c')⁻¹ := by
    dsimp [c, c']
    rw [← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  rw [hExp]
  apply le_of_mul_le_mul_right ?_ (mul_pos (mul_pos hc hπA) (mul_pos hc' hπA'))
  calc
    _ = π.real C * rectangleFlow E k A A' hA' := by
      change ((c * c')⁻¹ * rectangleFlow E k A A' hA' / (π.real A * π.real A')) *
        π.real C * ((c * π.real A) * (c' * π.real A')) = _
      rw [div_eq_mul_inv]
      calc
        _ = ((c * c')⁻¹ * (c * c')) *
            ((π.real A * π.real A')⁻¹ * (π.real A * π.real A')) *
            (π.real C * rectangleFlow E k A A' hA') := by ring
        _ = _ := by
          rw [inv_mul_cancel₀ (mul_pos hc hc').ne',
            inv_mul_cancel₀ (mul_pos hπA hπA').ne', one_mul, one_mul]
    _ ≤ (c' * π.real A') * rectangleFlow E k A C hC := h2
    _ ≤ (c' * π.real A') * ((c * π.real A) * g V) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hc'.le hπA'.le)
    _ = _ := by change _ = g V * _; ring

/-- Relative two-time mass inside a cross-cell rectangle. Each endpoint charges
its own cell's chord diameter. The prefactor retains the actual between-cell
Wilson flow at the same positive lag. -/
theorem rectangleFlow_ge_of_cross_cells (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {k : ℕ} (hk : 0 < k)
    {A A' B C : Set (SpatialConfig S)} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hBA : B ⊆ A) (hCA' : C ⊆ A')
    {D D' : ℝ} (hD : ∀ U ∈ A, ∀ V ∈ A, edgeChordSum U V ≤ D)
    (hD' : ∀ U ∈ A', ∀ V ∈ A', edgeChordSum U V ≤ D')
    (hπA : 0 < (groundStateMeasure E).real A) (hπA' : 0 < (groundStateMeasure E).real A') :
    Real.exp (-(2 * β * (D + D'))) *
        ((groundStateMeasure E).real B / (groundStateMeasure E).real A) *
        ((groundStateMeasure E).real C / (groundStateMeasure E).real A') *
        rectangleFlow E k A A' hA' ≤ rectangleFlow E k B C hC := by
  let π := groundStateMeasure E
  let c := Real.exp (-(2 * β * (D + D'))) * rectangleFlow E k A A' hA' / (π.real A * π.real A')
  let g := (doobMarkovOp E)^[k] (indicatorObs C hC)
  calc
    _ = ∫ _ in B, c * π.real C ∂π := by
      rw [setIntegral_const, smul_eq_mul]
      dsimp [c]
      ring
    _ ≤ ∫ V in B, g V ∂π :=
      setIntegral_mono_on (integrable_const _).integrableOn (g.integrable π).integrableOn hB
        (fun _ hV => rectangleFlow_cross_cell_row hβ E hk hA hA' hC hCA' hD hD' hπA hπA' (hBA hV))
    _ = _ := rfl

/-- The concrete stationary endpoint law on the pair `(Y_{-k},Y_0)`. -/
def stationaryPairLaw (E : PrincipalEigenpair S β) (k : ℕ) :
    Measure (SpatialConfig S × SpatialConfig S) :=
  groundStateMeasure E ⊗ₘ doobKernelPow E k

instance (E : PrincipalEigenpair S β) (k : ℕ) : IsProbabilityMeasure (stationaryPairLaw E k) := by
  unfold stationaryPairLaw
  infer_instance

/-- The endpoint law is the first-pair marginal of the actual stationary three-slice law. -/
theorem stationaryPairLaw_eq_map_fst (E : PrincipalEigenpair S β) (k : ℕ) :
    stationaryPairLaw E k = Measure.map Prod.fst (kStepThreeSliceLaw E k) := by
  exact (Measure.fst_compProd _ _).symm

private theorem doobIterate_indicator_eq_real (E : PrincipalEigenpair S β) (k : ℕ)
    {C : Set (SpatialConfig S)} (hC : MeasurableSet C) (U : SpatialConfig S) :
    (doobMarkovOp E)^[k] (indicatorObs C hC) U = (doobKernelPow E k U).real C := by
  rw [← integral_doobKernelPow E k (indicatorObs C hC) U]
  change (∫ V, C.indicator (fun _ => (1 : ℝ)) V ∂(doobKernelPow E k U)) = _
  rw [integral_indicator hC, setIntegral_const, smul_eq_mul, mul_one]

/-- The between-cell flow is exactly the real mass of the rectangle under
the native stationary endpoint law. -/
theorem stationaryPairLaw_real_prod (E : PrincipalEigenpair S β) (k : ℕ)
    {B C : Set (SpatialConfig S)} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    (stationaryPairLaw E k).real (B ×ˢ C) = rectangleFlow E k B C hC := by
  rw [Measure.real_def, stationaryPairLaw, Measure.compProd_apply_prod hB hC]
  let g := (doobMarkovOp E)^[k] (indicatorObs C hC)
  have hnon (U : SpatialConfig S) : 0 ≤ g U :=
    doobMarkovOp_iterate_nonneg E k (indicatorObs_nonneg C hC) U
  have hkernel (U : SpatialConfig S) : doobKernelPow E k U C = ENNReal.ofReal (g U) := by
    rw [show g U = _ from doobIterate_indicator_eq_real E k hC U, Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [hkernel]
  rw [← ofReal_integral_eq_lintegral_ofReal (g.integrable _)
    (Filter.Eventually.of_forall hnon), ENNReal.toReal_ofReal (integral_nonneg hnon)]
  rfl

/-- On any two positive-mass chord cells, the restricted stationary Wilson pair
law dominates a scalar multiple of the product of the stationary restrictions.
The scalar is the true normalized cross-cell flow with one likelihood factor
per endpoint. This applies to arbitrary measurable subsets of the pair space. -/
theorem stationaryPairLaw_cross_cell_domination (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {k : ℕ} (hk : 0 < k)
    {A A' : Set (SpatialConfig S)} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    {D D' : ℝ} (hD : ∀ U ∈ A, ∀ V ∈ A, edgeChordSum U V ≤ D)
    (hD' : ∀ U ∈ A', ∀ V ∈ A', edgeChordSum U V ≤ D')
    (hπA : 0 < (groundStateMeasure E).real A) (hπA' : 0 < (groundStateMeasure E).real A') :
    ENNReal.ofReal (Real.exp (-(2 * β * (D + D'))) * rectangleFlow E k A A' hA' /
        ((groundStateMeasure E).real A * (groundStateMeasure E).real A')) •
      (((groundStateMeasure E).restrict A).prod ((groundStateMeasure E).restrict A')) ≤
        (stationaryPairLaw E k).restrict (A ×ˢ A') := by
  let π := groundStateMeasure E
  let c := Real.exp (-(2 * β * (D + D'))) * rectangleFlow E k A A' hA' / (π.real A * π.real A')
  have hc : 0 ≤ c := div_nonneg
    (mul_nonneg (Real.exp_pos _).le (rectangleFlow_nonneg E k A A' hA'))
    (mul_nonneg hπA.le hπA'.le)
  have hrow {V : SpatialConfig S} (hV : V ∈ A)
      {C : Set (SpatialConfig S)} (hC : MeasurableSet C) (hsub : C ⊆ A') :
      ENNReal.ofReal c * π C ≤ doobKernelPow E k V C := by
    have h := rectangleFlow_cross_cell_row hβ E hk hA hA' hC hsub hD hD' hπA hπA' hV
    rw [doobIterate_indicator_eq_real E k hC V] at h
    change c * (π C).toReal ≤ (doobKernelPow E k V C).toReal at h
    have h' := ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'
  refine Measure.le_iff.2 fun Q hQ => ?_
  change (ENNReal.ofReal c • ((π.restrict A).prod (π.restrict A'))) Q ≤
    (stationaryPairLaw E k).restrict (A ×ˢ A') Q
  rw [Measure.smul_apply, smul_eq_mul, Measure.prod_apply hQ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.restrict_apply hQ,
    stationaryPairLaw, Measure.compProd_apply (hQ.inter (hA.prod hA'))]
  calc
    _ ≤ ∫⁻ V in A, doobKernelPow E k V (Prod.mk V ⁻¹' (Q ∩ (A ×ˢ A'))) ∂π := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with V hV
      have hSection : MeasurableSet (Prod.mk V ⁻¹' Q) := measurable_prodMk_left hQ
      have heq : Prod.mk V ⁻¹' (Q ∩ (A ×ˢ A')) = (Prod.mk V ⁻¹' Q) ∩ A' := by
        ext W
        simp [hV]
      rw [Measure.restrict_apply hSection, heq]
      exact hrow hV (hSection.inter hA') Set.inter_subset_right
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

/-- The diameter of the full link configuration space is at most twice its edge count. -/
private theorem edgeChordSum_le_two_card (U V : SpatialConfig S) :
    edgeChordSum U V ≤ 2 * (Fintype.card S.Edge : ℝ) := by
  open MathIR.YM.SU2UnitaryTraceChessboardEscape MathIR.YM.SU2HaarWeylPushforward in
  calc
    _ = ∑ e : S.Edge, Real.sqrt (s3DistSq (U e) (V e)) := rfl
    _ ≤ ∑ _e : S.Edge, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro e _
      rw [← s3DistSq_mul_right (U e) (V e) (V e)⁻¹, mul_inv_cancel, s3DistSq_one_eq]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num,
        by linarith [(halfReTr_mem_Icc (U e * (V e)⁻¹)).1]⟩
    _ = _ := by simp [mul_comm]

/-- Positive-lag Wilson flows have a fixed-box minorization from the kinetic
likelihood alone. Averaging the start against stationarity removes the spatial
Wilson potential from the exponent. -/
theorem rectangleFlow_ge_finite_volume_minorization
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) {k : ℕ} (hk : 0 < k)
    {B C : Set (SpatialConfig S)} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    Real.exp (-(4 * β * (Fintype.card S.Edge : ℝ))) *
      (groundStateMeasure E).real B * (groundStateMeasure E).real C ≤ rectangleFlow E k B C hC := by
  let π := groundStateMeasure E
  let g := (doobMarkovOp E)^[k] (indicatorObs C hC)
  let c := Real.exp (-(4 * β * (Fintype.card S.Edge : ℝ)))
  have havg : rectangleFlow E k Set.univ C hC = π.real C := by
    unfold rectangleFlow
    rw [Measure.restrict_univ, integral_doobMarkovOp_iterate E k]
    change (∫ U, C.indicator (fun _ => (1 : ℝ)) U ∂π) = _
    rw [integral_indicator hC, setIntegral_const, smul_eq_mul, mul_one]
  have hpoint (V : SpatialConfig S) : c * π.real C ≤ g V := by
    have h := rectangleFlow_source_pointwise hβ E hk MeasurableSet.univ hC
      (fun U _ W _ => edgeChordSum_le_two_card U W) (Set.mem_univ V)
    rw [havg, probReal_univ, mul_one] at h
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(4 * β * (Fintype.card S.Edge : ℝ)))).le
    have hc : c * Real.exp (2 * β * (2 * (Fintype.card S.Edge : ℝ))) = 1 := by
      dsimp [c]
      rw [← Real.exp_add, show -(4 * β * (Fintype.card S.Edge : ℝ)) +
        2 * β * (2 * (Fintype.card S.Edge : ℝ)) = 0 by ring, Real.exp_zero]
    rwa [← mul_assoc, hc, one_mul] at h'
  calc
    _ = ∫ _ in B, c * π.real C ∂π := by
      rw [setIntegral_const, smul_eq_mul]
      change c * π.real B * π.real C = π.real B * (c * π.real C)
      ring
    _ ≤ ∫ V in B, g V ∂π :=
      setIntegral_mono_on (integrable_const _).integrableOn (g.integrable π).integrableOn hB
        (fun V _ => hpoint V)
    _ = _ := rfl

theorem sum_centered_sq_eq_pair {ι : Type*} [Fintype ι] (p m : ι → ℝ)
    (hp : 0 < ∑ i, p i) :
    let P := ∑ i, p i
    let μ := (∑ i, p i * m i) / P
    (∑ i, ∑ j, p i * p j * (m i - m j)^2) = 2 * P * ∑ i, p i * (m i - μ)^2 := by
  let P := ∑ i, p i
  let μ := (∑ i, p i * m i) / P
  let d (i : ι) := m i - μ
  let V := ∑ i, p i * (d i)^2
  have hcenter : (∑ i, p i * d i) = 0 := by
    simp only [d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change (∑ i, p i * m i) - P * ((∑ i, p i * m i) / P) = 0
    field_simp [show P ≠ 0 from hp.ne']
    simp
  have hsplit (i : ι) : (∑ j, p i * p j * (m i - m j)^2) =
      (p i * (d i)^2) * P + p i * V := by
    have hrow : (∑ j, p i * p j * (m i - m j)^2) =
        (p i * (d i)^2) * P + p i * V - (2 * p i * d i) * (∑ j, p j * d j) := by
      dsimp only [P, V]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by dsimp only [d]; ring)
    rw [hrow, hcenter, mul_zero, sub_zero]
  change _ = 2 * P * V
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  change V * P + P * V = _
  ring

/-- A lower comparison checked on the actual rectangle flows gives the weighted
Poincaré inequality for any assignment of one real mean to each surviving cell. -/
theorem rectangleFlow_weighted_mean_poincare {ι : Type*} [Fintype ι]
    (E : PrincipalEigenpair S β) (k : ℕ)
    (A : ι → Set (SpatialConfig S)) (hA : ∀ i, MeasurableSet (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hP : 0 < (groundStateMeasure E).real (⋃ i, A i)) (m : ι → ℝ) (η : ℝ)
    (hflow : ∀ i j, η * (groundStateMeasure E).real (A i) * (groundStateMeasure E).real (A j) /
      (groundStateMeasure E).real (⋃ i, A i) ≤ rectangleFlow E k (A i) (A j) (hA j)) :
    let p := fun i => (groundStateMeasure E).real (A i)
    let P := (groundStateMeasure E).real (⋃ i, A i)
    let μ := (∑ i, p i * m i) / P
    η * (∑ i, p i * (m i - μ)^2) ≤
      (1 / 2 : ℝ) * ∑ i, ∑ j, rectangleFlow E k (A i) (A j) (hA j) * (m i - m j)^2 := by
  intro p P μ
  have hsum : P = ∑ i, p i := measureReal_iUnion_fintype hdis hA
  have hspos : 0 < ∑ i, p i := hsum ▸ hP
  have hcor : (∑ i, ∑ j, p i * p j * (m i - m j)^2) =
      2 * P * (∑ i, p i * (m i - μ)^2) := by
    change _ = 2 * P * (∑ i, p i * (m i - ((∑ j, p j * m j) / P))^2)
    rw [hsum]
    exact sum_centered_sq_eq_pair p m hspos
  have hscaled : (∑ i, ∑ j, (η * p i * p j / P) * (m i - m j)^2) =
      (η / P) * (∑ i, ∑ j, p i * p j * (m i - m j)^2) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  calc
    _ = (1 / 2 : ℝ) * ∑ i, ∑ j, (η * p i * p j / P) * (m i - m j)^2 := by
      rw [hscaled, hcor]
      have hP' : P ≠ 0 := hP.ne'
      field_simp [hP']
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hflow i j) (sq_nonneg _)

private theorem weighted_center_minimizes {ι : Type*} [Fintype ι]
    (p m : ι → ℝ) (hP : 0 < ∑ i, p i) (a : ℝ) :
    let P := ∑ i, p i
    let μ := (∑ i, p i * m i) / P
    (∑ i, p i * (m i - μ)^2) ≤ ∑ i, p i * (m i - a)^2 := by
  let P := ∑ i, p i
  let μ := (∑ i, p i * m i) / P
  have hcenter : (∑ i, p i * (m i - μ)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ]
    change (∑ i, p i * m i) - P * ((∑ i, p i * m i) / P) = 0
    rw [mul_div_cancel₀ _ hP.ne', sub_self]
  have hsplit :
      (∑ i, p i * (m i - a)^2) =
        (∑ i, p i * (m i - μ)^2) + (2 * (μ - a)) * (∑ i, p i * (m i - μ)) +
          P * (μ - a)^2 := by
    dsimp only [P]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  change (∑ i, p i * (m i - μ)^2) ≤ _
  rw [hsplit, hcenter, mul_zero, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg hP.le (sq_nonneg _))

private theorem star_sum_le_half_double_sum {ι : Type*} [Fintype ι] (hub : ι)
    (q : ι → ι → ℝ) (hpos : ∀ i j, 0 ≤ q i j)
    (hsym : ∀ i j, q i j = q j i) (hself : q hub hub = 0) :
    (∑ i, q i hub) ≤ (1 / 2 : ℝ) * ∑ i, ∑ j, q i j := by
  classical
  have hrows : (∑ i ∈ Finset.univ.erase hub, q i hub) ≤
      ∑ i ∈ Finset.univ.erase hub, ∑ j, q i j :=
    Finset.sum_le_sum fun i _ => Finset.single_le_sum (fun j _ => hpos i j) (Finset.mem_univ hub)
  have he : (∑ i ∈ Finset.univ.erase hub, q i hub) = ∑ i, q i hub := by
    simpa only [hself, add_zero] using
      (Finset.sum_erase_add Finset.univ (fun i => q i hub) (Finset.mem_univ hub))
  have htotal : (∑ i ∈ Finset.univ.erase hub, ∑ j, q i j) + (∑ j, q hub j) =
      ∑ i, ∑ j, q i j :=
    Finset.sum_erase_add Finset.univ (fun i => ∑ j, q i j) (Finset.mem_univ hub)
  have hhub : (∑ j, q hub j) = ∑ j, q j hub :=
    Finset.sum_congr rfl fun j _ => hsym hub j
  rw [he] at hrows
  rw [hhub] at htotal
  linarith

/-- A star of actual Wilson rectangle flows suffices to control the weighted
variance of the cell means. Only the flow to the selected hub is tested for
each other cell. Reversibility counts those edges in both orientations. -/
theorem rectangleFlow_weighted_mean_poincare_of_hub {ι : Type*} [Fintype ι]
    (E : PrincipalEigenpair S β) (k : ℕ)
    (A : ι → Set (SpatialConfig S)) (hA : ∀ i, MeasurableSet (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hP : 0 < (groundStateMeasure E).real (⋃ i, A i))
    (m : ι → ℝ) (hub : ι) {η : ℝ} (hη : 0 ≤ η)
    (hflow : ∀ i, i ≠ hub → η * (groundStateMeasure E).real (A i) ≤
      rectangleFlow E k (A i) (A hub) (hA hub)) :
    let p := fun i => (groundStateMeasure E).real (A i)
    let P := (groundStateMeasure E).real (⋃ i, A i)
    let μ := (∑ i, p i * m i) / P
    η * (∑ i, p i * (m i - μ)^2) ≤
      (1 / 2 : ℝ) * ∑ i, ∑ j, rectangleFlow E k (A i) (A j) (hA j) * (m i - m j)^2 := by
  intro p P μ
  let q : ι → ι → ℝ := fun i j => rectangleFlow E k (A i) (A j) (hA j) * (m i - m j)^2
  have hmass : P = ∑ i, p i := measureReal_iUnion_fintype hdis hA
  have hP' : 0 < ∑ i, p i := hmass ▸ hP
  have hmin : (∑ i, p i * (m i - μ)^2) ≤ ∑ i, p i * (m i - m hub)^2 := by
    change (∑ i, p i * (m i - (∑ j, p j * m j) / P)^2) ≤ _
    rw [hmass]
    exact weighted_center_minimizes p m hP' (m hub)
  calc
    _ ≤ η * (∑ i, p i * (m i - m hub)^2) := mul_le_mul_of_nonneg_left hmin hη
    _ ≤ ∑ i, q i hub := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i = hub
      · subst i
        simp [q]
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hflow i hi) (sq_nonneg _)
    _ ≤ _ := by
      apply star_sum_le_half_double_sum hub q
      · exact fun i j => mul_nonneg (rectangleFlow_nonneg E k (A i) (A j) (hA j)) (sq_nonneg _)
      · intro i j
        dsimp only [q]
        rw [rectangleFlow_symm E k (A i) (A j) (hA i) (hA j), ← neg_sub (m j)]
        ring
      · simp [q]

#print axioms rectangleFlow_weighted_mean_poincare_of_hub

/-- Length-weighted load routed through an ordered pair of cells. Every
occurrence of the edge contributes, including repeated traversals. -/
def rectanglePathLoad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (weight : ι × ι → ℝ) (len : ι × ι → ℕ) (route : ι × ι → ℕ → ι) (e : ι × ι) : ℝ :=
  ∑ ij, ∑ t ∈ Finset.range (len ij),
    if e = (route ij t, route ij (t + 1)) then weight ij * (len ij : ℝ) else 0

/-- Canonical path comparison for the edge capacities actually used by the routes. -/
theorem weighted_mean_poincare_of_path_capacities {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : 0 < ∑ i, p i) (capacity : ι → ι → ℝ)
    (m : ι → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (len : ι × ι → ℕ) (route : ι × ι → ℕ → ι)
    (hstart : ∀ ij, route ij 0 = ij.1) (hend : ∀ ij, route ij (len ij) = ij.2)
    (hload : ∀ e : ι × ι, e.1 ≠ e.2 →
      rectanglePathLoad (fun ij => η * p ij.1 * p ij.2 / (∑ i, p i)) len route e ≤ capacity e.1 e.2) :
    let P := ∑ i, p i
    let μ := (∑ i, p i * m i) / P
    η * (∑ i, p i * (m i - μ)^2) ≤
      (1 / 2 : ℝ) * ∑ i, ∑ j, capacity i j * (m i - m j)^2 := by
  intro P μ
  let w (ij : ι × ι) := η * p ij.1 * p ij.2 / P
  let g (e : ι × ι) := (m e.1 - m e.2)^2
  let edge (ij : ι × ι) (t : ℕ) := (route ij t, route ij (t + 1))
  let charge (ij : ι × ι) (t : ℕ) (e : ι × ι) :=
    if e = edge ij t then w ij * (len ij : ℝ) else 0
  have hpair : (∑ ij : ι × ι, p ij.1 * p ij.2 * g ij) =
      2 * P * ∑ i, p i * (m i - μ)^2 := by
    rw [Fintype.sum_prod_type]
    change _ = 2 * P * (∑ i, p i * (m i - (∑ j, p j * m j) / P)^2)
    exact sum_centered_sq_eq_pair p m hP
  have hscale : (∑ ij, w ij * g ij) =
      (η / P) * ∑ ij : ι × ι, p ij.1 * p ij.2 * g ij := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ij _ => by dsimp only [w]; ring
  have hsteps (ij : ι × ι) :
      g ij ≤ (len ij : ℝ) * ∑ t ∈ Finset.range (len ij), g (edge ij t) := by
    have htel : (∑ t ∈ Finset.range (len ij), (m (route ij t) - m (route ij (t + 1)))) =
        m ij.1 - m ij.2 := by
      rw [Finset.sum_range_sub', hstart, hend]
    simpa only [g, edge, htel, Finset.card_range] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.range (len ij))
        (f := fun t => m (route ij t) - m (route ij (t + 1))))
  have hroute :
      (∑ ij, w ij * g ij) ≤ (∑ ij, ∑ t ∈ Finset.range (len ij),
        w ij * (len ij : ℝ) * g (edge ij t)) := by
    refine Finset.sum_le_sum fun ij _ => ?_
    have hw : 0 ≤ w ij := by
      exact div_nonneg (mul_nonneg (mul_nonneg hη (hp ij.1)) (hp ij.2)) hP.le
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsteps ij) hw
  have hload_eq :
      (∑ ij, ∑ t ∈ Finset.range (len ij), w ij * (len ij : ℝ) * g (edge ij t)) =
        ∑ e, rectanglePathLoad w len route e * g e := by
    have hsingle (ij : ι × ι) (t : ℕ) :
        (∑ e, charge ij t e * g e) = w ij * (len ij : ℝ) * g (edge ij t) := by
      simp only [charge, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp_rw [← hsingle, rectanglePathLoad, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
  have hbound :
      (∑ e, rectanglePathLoad w len route e * g e) ≤
        ∑ e : ι × ι, capacity e.1 e.2 * g e := by
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases he : e.1 = e.2
    · simp [g, he]
    · exact mul_le_mul_of_nonneg_right (hload e he) (sq_nonneg _)
  calc
    _ = (1 / 2 : ℝ) * ∑ ij, w ij * g ij := by
      rw [hscale, hpair]
      field_simp [show P ≠ 0 from hP.ne']
    _ ≤ (1 / 2 : ℝ) * ∑ e : ι × ι, capacity e.1 e.2 * g e :=
      mul_le_mul_of_nonneg_left (hroute.trans (hload_eq.le.trans hbound)) (by norm_num)
    _ = _ := by rw [Fintype.sum_prod_type]

/-- A routed comparison only needs flow where the chosen cell paths carry
load. Its length and congestion costs replace the full-box chord diameter.
A self-step has exactly zero energy, and a zero-length path is allowed. -/
theorem rectangleFlow_weighted_mean_poincare_of_paths {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : PrincipalEigenpair S β) (k : ℕ)
    (A : ι → Set (SpatialConfig S)) (hA : ∀ i, MeasurableSet (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hP : 0 < (groundStateMeasure E).real (⋃ i, A i))
    (m : ι → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (len : ι × ι → ℕ) (route : ι × ι → ℕ → ι)
    (hstart : ∀ ij, route ij 0 = ij.1) (hend : ∀ ij, route ij (len ij) = ij.2)
    (hload : ∀ e : ι × ι, e.1 ≠ e.2 →
      rectanglePathLoad (fun ij =>
        η * (groundStateMeasure E).real (A ij.1) * (groundStateMeasure E).real (A ij.2) /
          (groundStateMeasure E).real (⋃ i, A i)) len route e ≤
        rectangleFlow E k (A e.1) (A e.2) (hA e.2)) :
    let p := fun i => (groundStateMeasure E).real (A i)
    let P := (groundStateMeasure E).real (⋃ i, A i)
    let μ := (∑ i, p i * m i) / P
    η * (∑ i, p i * (m i - μ)^2) ≤
      (1 / 2 : ℝ) * ∑ i, ∑ j, rectangleFlow E k (A i) (A j) (hA j) * (m i - m j)^2 := by
  have hmass := measureReal_iUnion_fintype (μ := groundStateMeasure E) hdis hA
  simp only [hmass] at hP hload ⊢
  exact weighted_mean_poincare_of_path_capacities _ (fun _ => ENNReal.toReal_nonneg)
    hP _ m hη len route hstart hend hload

#print axioms rectangleFlow_weighted_mean_poincare_of_paths

/-- An unconditional fixed-volume instance of the cell-mean comparison. Its
coefficient decays exponentially in the spatial edge count at positive coupling. -/
theorem rectangleFlow_weighted_mean_poincare_finite_volume
    {ι : Type*} [Fintype ι] (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) {k : ℕ} (hk : 0 < k)
    (A : ι → Set (SpatialConfig S)) (hA : ∀ i, MeasurableSet (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hP : 0 < (groundStateMeasure E).real (⋃ i, A i)) (m : ι → ℝ) :
    let p := fun i => (groundStateMeasure E).real (A i)
    let P := (groundStateMeasure E).real (⋃ i, A i)
    let μ := (∑ i, p i * m i) / P
    (Real.exp (-(4 * β * (Fintype.card S.Edge : ℝ))) * P) * (∑ i, p i * (m i - μ)^2) ≤
      (1 / 2 : ℝ) * ∑ i, ∑ j, rectangleFlow E k (A i) (A j) (hA j) * (m i - m j)^2 := by
  dsimp only
  apply rectangleFlow_weighted_mean_poincare E k A hA hdis hP m
  intro i j
  let P := (groundStateMeasure E).real (⋃ i, A i)
  let c := Real.exp (-(4 * β * (Fintype.card S.Edge : ℝ)))
  have heq : (c * P) * (groundStateMeasure E).real (A i) * (groundStateMeasure E).real (A j) / P =
      c * (groundStateMeasure E).real (A i) * (groundStateMeasure E).real (A j) := by
    field_simp [show P ≠ 0 from hP.ne']
  change (c * P) * (groundStateMeasure E).real (A i) * (groundStateMeasure E).real (A j) / P ≤ _
  rw [heq]
  exact rectangleFlow_ge_finite_volume_minorization hβ E hk (hA i) (hA j)

/-- Within one common cell the cross-cell comparison charges the cell diameter
at both ends of the same stationary Wilson pair. -/
theorem rectangleFlow_ge_of_common_cell (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {k : ℕ} (hk : 0 < k)
    {A B C : Set (SpatialConfig S)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hBA : B ⊆ A) (hCA : C ⊆ A)
    {D : ℝ} (hD : ∀ U ∈ A, ∀ V ∈ A, edgeChordSum U V ≤ D)
    (hπA : 0 < (groundStateMeasure E).real A) :
    Real.exp (-(4 * β * D)) *
        ((groundStateMeasure E).real B / (groundStateMeasure E).real A) *
        ((groundStateMeasure E).real C / (groundStateMeasure E).real A) *
        rectangleFlow E k A A hA ≤ rectangleFlow E k B C hC := by
  rw [show 4 * β * D = 2 * β * (D + D) by ring]
  exact rectangleFlow_ge_of_cross_cells hβ E hk hA hA hB hC hBA hCA hD hD hπA hπA

/-- An even-lag rectangle is the inner product of the two indicators after
half of that lag under the same stationary law. -/
theorem rectangleFlow_even_eq_l2Inner (E : PrincipalEigenpair S β)
    (M : ℕ) {A B : Set (SpatialConfig S)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    rectangleFlow E (2 * M) A B hB =
      l2Inner (groundStateMeasure E) ((doobMarkovOp E)^[M] (indicatorObs A hA))
        ((doobMarkovOp E)^[M] (indicatorObs B hB)) := by
  unfold rectangleFlow
  rw [← integral_indicatorObs_mul _ A hA, two_mul, Function.iterate_add_apply,
    doobMarkovOp_iterate_selfAdjoint E M]
  rfl

/-- Reversibility expresses the diagonal rectangle at twice a given lag as
the squared norm of the indicator propagated for that lag. -/
theorem rectangleFlow_even_return_eq_l2NormSq (E : PrincipalEigenpair S β)
    (M : ℕ) {A : Set (SpatialConfig S)} (hA : MeasurableSet A) :
    rectangleFlow E (2 * M) A A hA =
      l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[M] (indicatorObs A hA)) := by
  rw [rectangleFlow_even_eq_l2Inner E M hA hA]
  simp only [l2Inner, l2NormSq, pow_two]

/-- Return mass at an even lag dominates the square of the stationary cell
mass. Retaining the actual return mass can give a stronger bound. -/
theorem sq_real_measure_le_rectangleFlow (E : PrincipalEigenpair S β) (M : ℕ)
    (A : Set (SpatialConfig S)) (hA : MeasurableSet A) :
    ((groundStateMeasure E).real A)^2 ≤ rectangleFlow E (2 * M) A A hA := by
  let π := groundStateMeasure E
  let f := indicatorObs A hA
  let g := (doobMarkovOp E)^[M] f
  have hInt : ∫ U, g U ∂π = π.real A := by
    rw [integral_doobMarkovOp_iterate E M f]
    change ∫ U, A.indicator (fun _ => (1 : ℝ)) U ∂π = _
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  have hcs := l2Inner_sq_le_l2NormSq_mul π g (1 : BoundedMeasurableObs (SpatialConfig S))
  have hNorm : l2NormSq π (1 : BoundedMeasurableObs (SpatialConfig S)) = 1 := by
    change ∫ _U, (1 : ℝ)^2 ∂π = 1
    rw [one_pow, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
  have hInner : l2Inner π g (1 : BoundedMeasurableObs (SpatialConfig S)) = π.real A := by
    change ∫ U, g U * 1 ∂π = _
    simpa only [mul_one] using hInt
  rwa [hNorm, hInner, mul_one, ← rectangleFlow_even_return_eq_l2NormSq E M hA] at hcs

private theorem rectangleFlow_mono (E : PrincipalEigenpair S β) (k : ℕ)
    {B C B' C' : Set (SpatialConfig S)} (hC : MeasurableSet C) (hC' : MeasurableSet C')
    (hBB' : B ⊆ B') (hCC' : C ⊆ C') :
    rectangleFlow E k B C hC ≤ rectangleFlow E k B' C' hC' := by
  let π := groundStateMeasure E
  let g := (doobMarkovOp E)^[k] (indicatorObs C hC)
  let g' := (doobMarkovOp E)^[k] (indicatorObs C' hC')
  have hDiff (U : SpatialConfig S) : 0 ≤ (indicatorObs C' hC' - indicatorObs C hC) U := by
    change 0 ≤ C'.indicator (fun _ => (1 : ℝ)) U - C.indicator (fun _ => (1 : ℝ)) U
    by_cases hU : U ∈ C
    · simp [hU, hCC' hU]
    · simp [hU, Set.indicator_nonneg (fun _ _ => zero_le_one)]
  have hg (U : SpatialConfig S) : g U ≤ g' U := by
    have h := doobMarkovOp_iterate_nonneg E k hDiff U
    rw [doobMarkovOp_iterate_sub] at h
    exact sub_nonneg.mp h
  calc
    _ ≤ ∫ U in B, g' U ∂π :=
      setIntegral_mono (g.integrable π).integrableOn (g'.integrable π).integrableOn hg
    _ ≤ _ := setIntegral_mono_set (g'.integrable π).integrableOn
      (Filter.Eventually.of_forall fun U => doobMarkovOp_iterate_nonneg E k (indicatorObs_nonneg C' hC') U)
      (Filter.Eventually.of_forall fun _ h => hBB' h)

/-- Within a common cell, the lower bound on the two-time crossing carries
the conditional Bernoulli variance and the actual Wilson return mass. -/
theorem rectangleFlow_cross_ge_conditioned_variance (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {k : ℕ} (hk : 0 < k)
    {A B : Set (SpatialConfig S)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {D : ℝ} (hD : ∀ U ∈ A, ∀ V ∈ A, edgeChordSum U V ≤ D)
    (hπA : 0 < (groundStateMeasure E).real A) :
    Real.exp (-(4 * β * D)) *
      probVar (condProbMeasure (groundStateMeasure E) A) (indicatorObs B hB) *
      rectangleFlow E k A A hA ≤ rectangleFlow E k B Bᶜ hB.compl := by
  let π := groundStateMeasure E
  let ν := condProbMeasure π A
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_condProbMeasure π hπA
  have hCond (C : Set (SpatialConfig S)) (hC : MeasurableSet C) :
      (ν C).toReal = π.real (C ∩ A) / π.real A := by
    unfold ν condProbMeasure
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hC,
      ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
    rfl
  have hComplement : (ν Bᶜ).toReal = 1 - (ν B).toReal := by
    rw [measure_compl hB (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
  have hVar : probVar ν (indicatorObs B hB) =
      (π.real (B ∩ A) / π.real A) * (π.real (Bᶜ ∩ A) / π.real A) := by
    rw [probVar_indicator_eq, ← hComplement, hCond B hB, hCond Bᶜ hB.compl]
  rw [hVar, ← mul_assoc]
  exact (rectangleFlow_ge_of_common_cell hβ E hk hA (hB.inter hA) (hB.compl.inter hA)
    Set.inter_subset_right Set.inter_subset_right hD hπA).trans
    (rectangleFlow_mono E k (hB.compl.inter hA) hB.compl Set.inter_subset_left Set.inter_subset_left)

/-- On the actual Wilson transverse band, the full two-time Dirichlet
form dominates the Gibbs-conditioned cap variance times the Wilson return
mass. The estimate holds at any positive even lag, including the lag in
physical units. -/
theorem transverseBand_dirichlet_ge_cell_reference
    {L : ℕ} [NeZero L] {β κ : ℝ} (hβ : 0 < β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α δ : ℝ)
    {M : ℕ} (hM : 0 < M)
    {A : Set (SpatialConfig (spatialTorus3D L))} (hA : MeasurableSet A)
    (hRef : 0 < (spatialGibbsMeasure (spatialTorus3D L) β A).toReal)
    (hWilson : 0 < (groundStateMeasure E).real A)
    (hD : ∀ U ∈ A, ∀ V ∈ A, edgeChordSum U V ≤ κ / β) :
    let f := compObs (zeroModeCoordFull L n α) (transverseBandInd δ)
    let Vref := probVar (condProbMeasure (spatialGibbsMeasure (spatialTorus3D L) β) A) f
    Real.exp (-(6 * κ)) * Vref * rectangleFlow E (2 * M) A A hA ≤
      coarseDirichlet2M E (zeroModeCoordFull L n α) M (transverseBandInd δ) := by
  let Z := zeroModeCoordFull L n α
  let band := transverseBandSet δ
  have hBand : MeasurableSet band := measurableSet_transverseBandSet δ
  let B := Z.toFun ⁻¹' band
  have hB : MeasurableSet B := Z.measurable hBand
  let f := compObs Z (transverseBandInd δ)
  let Vref := probVar (condProbMeasure (spatialGibbsMeasure (spatialTorus3D L) β) A) f
  let Vwilson := probVar (condProbMeasure (groundStateMeasure E) A) f
  change Real.exp (-(6 * κ)) * Vref * rectangleFlow E (2 * M) A A hA ≤
    coarseDirichlet2M E Z M (transverseBandInd δ)
  have hf : f = indicatorObs B hB := by
    ext U
    rfl
  have hg : compObs Z (1 - transverseBandInd δ) = indicatorObs Bᶜ hB.compl := by
    ext U
    change 1 - band.indicator (fun _ => (1 : ℝ)) (Z.toFun U) =
      Bᶜ.indicator (fun _ => (1 : ℝ)) U
    by_cases hU : Z.toFun U ∈ band
    · have hBc : U ∉ Bᶜ := fun h => h hU
      simp [hU, hBc]
    · have hBc : U ∈ Bᶜ := hU
      simp [hU, hBc]
  have hExit : coarseDirichlet2M E Z M (transverseBandInd δ) =
      rectangleFlow E (2 * M) B Bᶜ hB.compl := by
    change coarseDirichlet2M E Z M (indicatorObs band hBand) = _
    rw [coarseDirichlet2M_indicator_eq_exit_prob]
    change (∫ U, f U * (doobMarkovOp E)^[2 * M] (compObs Z (1 - transverseBandInd δ)) U
      ∂(groundStateMeasure E)) = _
    rw [hf, hg, integral_indicatorObs_mul]
    rfl
  have hCross := rectangleFlow_cross_ge_conditioned_variance hβ.le E
    (Nat.mul_pos (by decide : 0 < 2) hM) hA hB hD hWilson
  rw [← hf, ← hExit] at hCross
  change Real.exp (-(4 * β * (κ / β))) * Vwilson * rectangleFlow E (2 * M) A A hA ≤ _ at hCross
  have hScale : 4 * β * (κ / β) = 4 * κ := by field_simp [hβ.ne']
  rw [hScale] at hCross
  have hVar : Real.exp (-(2 * κ)) * Vref ≤ Vwilson :=
    (transverseBand_local_variance_compare hβ E n α δ hA hRef hWilson hD).1
  have hExp : Real.exp (-(6 * κ)) = Real.exp (-(4 * κ)) * Real.exp (-(2 * κ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hExp, mul_assoc (Real.exp (-(4 * κ)))]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVar (Real.exp_pos _).le)
    (rectangleFlow_nonneg E _ _ _ hA)).trans hCross

/-- Every inverse-coupling cap about a flat toron has a transverse indicator
with strictly positive actual Wilson Dirichlet form at the prescribed
physical lag. The quantitative comparison retains the true return mass. -/
theorem toronCap_transverseBand_physicalDirichlet
    {L : ℕ} [NeZero L] {β κ τ a : ℝ}
    (hβ : 0 < β) (hκ : 0 < κ) (hτ : 0 < τ) (ha : 0 < a)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (φ : Fin 3 → ℝ) :
    let W := flatConst (L := L) (abelianToron L φ)
    let A := {U | edgeChordSum U W < κ / (2 * β)}
    ∃ hA : MeasurableSet A, ∃ δ > 0,
      let f := compObs (zeroModeCoordFull L n α) (transverseBandInd δ)
      let Vref := probVar (condProbMeasure (spatialGibbsMeasure (spatialTorus3D L) β) A) f
      let lower := Real.exp (-(6 * κ)) * Vref * rectangleFlow E (2 * ⌈τ / a⌉₊) A A hA
      0 < lower ∧ lower ≤
        coarseDirichlet2M E (zeroModeCoordFull L n α) ⌈τ / a⌉₊ (transverseBandInd δ) := by
  intro W A
  let S := spatialTorus3D L
  let r := κ / (2 * β)
  have hr : 0 < r := div_pos hκ (by positivity)
  have hOpen : IsOpen A := by
    change IsOpen {U : SpatialConfig S | edgeChordSum U W < r}
    have hPair : Continuous (fun U : SpatialConfig S => (U, W)) :=
      continuous_id.prodMk continuous_const
    have hChord := (continuous_edgeChordSum (S := S)).comp hPair
    simpa only [Function.comp_def] using isOpen_lt hChord (continuous_const (y := r))
  have hWA : W ∈ A := by
    change edgeChordSum W W < r
    rwa [edgeChordSum_self]
  have hRef : 0 < (spatialGibbsMeasure S β A).toReal :=
    ENNReal.toReal_pos (spatialGibbsMeasure_open_pos S β hOpen ⟨W, hWA⟩).ne' (measure_ne_top _ _)
  have hWilson : 0 < (groundStateMeasure E).real A :=
    ENNReal.toReal_pos (groundStateMeasure_open_pos E hOpen ⟨W, hWA⟩).ne' (measure_ne_top _ _)
  have hD : ∀ U ∈ A, ∀ V ∈ A, edgeChordSum U V ≤ κ / β := by
    intro U hU V hV
    have hUV := edgeChordSum_le_via U V W
    change edgeChordSum U W < r at hU
    change edgeChordSum V W < r at hV
    have hsum : r + r = κ / β := by dsimp [r]; field_simp; norm_num
    linarith
  obtain ⟨δ, hδ, hVwilson, _, hVarUpper⟩ :=
    toronCap_transverseBand_positive_variance_compare hβ hκ E n hα φ
  let f := compObs (zeroModeCoordFull L n α) (transverseBandInd δ)
  let Vref := probVar (condProbMeasure (spatialGibbsMeasure S β) A) f
  let Vwilson := probVar (condProbMeasure (groundStateMeasure E) A) f
  change 0 < Vwilson at hVwilson
  change Vwilson ≤ Real.exp (2 * κ) * Vref at hVarUpper
  have hVref : 0 < Vref := pos_of_mul_pos_right
    (hVwilson.trans_le hVarUpper) (Real.exp_pos _).le
  have hM : 0 < ⌈τ / a⌉₊ := Nat.ceil_pos.mpr (div_pos hτ ha)
  have hReturn : 0 < rectangleFlow E (2 * ⌈τ / a⌉₊) A A hOpen.measurableSet :=
    (sq_pos_of_pos hWilson).trans_le (sq_real_measure_le_rectangleFlow E ⌈τ / a⌉₊ A hOpen.measurableSet)
  exact ⟨hOpen.measurableSet, δ, hδ, mul_pos (mul_pos (Real.exp_pos _) hVref) hReturn,
    transverseBand_dirichlet_ge_cell_reference hβ E n α δ hM hOpen.measurableSet hRef hWilson hD⟩

#print axioms doobIterate_le_of_start_chord
#print axioms rectangleFlow_source_pointwise
#print axioms rectangleFlow_ge_of_cross_cells
#print axioms stationaryPairLaw_cross_cell_domination
#print axioms rectangleFlow_ge_finite_volume_minorization
#print axioms rectangleFlow_weighted_mean_poincare
#print axioms rectangleFlow_weighted_mean_poincare_finite_volume
#print axioms rectangleFlow_ge_of_common_cell
#print axioms toronCap_transverseBand_physicalDirichlet

end

end MathIR.YM.SU2ToronCapTwoTime
