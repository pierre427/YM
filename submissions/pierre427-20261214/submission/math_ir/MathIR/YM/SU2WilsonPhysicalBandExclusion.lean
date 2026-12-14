import MathIR.YM.SU2PhysicalTransferEigenbasisBridge
import MathIR.YM.SU2WilsonGoodCellCoercivity
import MathIR.YM.SU2WilsonWeightedClassDensity
import MathIR.YM.SU2MultiscaleEigenDyadicCompressionBridge

/-! Recover pointwise stationary Wilson modes from the positive physical
transfer spectrum and connect good-endpoint coercivity to that spectrum. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SU2WilsonGoodEndpointLocalization
open MathIR.YM.SU2WilsonGoodCellCoercivity
open MathIR.YM.SU2WilsonOrbitCellCoercivity
open MathIR.YM.SU2ToronCapTwoTime (rectangleFlow rectanglePathLoad)
open MathIR.YM.SU2SlabLocalDensityRatio (edgeChordSum)
open MathIR.YM.SU2WilsonLowEnergyExteriorChessboard
open MathIR.YM.SU2WilsonWeightedClassDensity (doobDissip_ge_of_goodPair_lower_on_physicalBand_log
  eventually_weightedExteriorCoefficient_le_spacing_tolerance_sq)
open MathIR.YM.SU2FixedPhysicalBadBlockBudget (afSpacing afSpacing_pos)
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.SU2LowEnergyBadExteriorNonconcentration
open MathIR.YM.R2ZeroModeH2CoarseTransitionBridge (integral_doobMarkovOp_iterate)
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2MultiscaleEigenDyadicCompression

namespace MathIR.YM.SU2WilsonPhysicalBandExclusion

noncomputable section

variable {S : SpatialSlice} {β : ℝ}

private theorem wilsonKernelBound (S : SpatialSlice) (β : ℝ) (U V : SpatialConfig S) :
    |Function.uncurry (wilsonTransferKernel S β) (U, V)| ≤ kernelCMax S |β| := by
  rw [Function.uncurry_apply_pair, abs_of_pos (wilsonTransferKernel_pos S β U V)]
  exact (wilsonTransferKernel_bounds_abs S β U V).2

/-- A concrete bounded representative of the Wilson kernel applied to an
arbitrary Haar (L^2) vector. The integral is defined at every slice. -/
private def kernelRepresentative (x : Lp ℝ 2 (sliceHaar S)) :
    BoundedMeasurableObs (SpatialConfig S) where
  toFun U := ∫ V, wilsonTransferKernel S β U V * x V ∂(sliceHaar S)
  measurable' := by
    let x' := (Lp.aestronglyMeasurable x).mk (x : SpatialConfig S → ℝ)
    have hx' : StronglyMeasurable x' := (Lp.aestronglyMeasurable x).stronglyMeasurable_mk
    have hEq (U : SpatialConfig S) :
        (∫ V, wilsonTransferKernel S β U V * x V ∂(sliceHaar S)) =
          ∫ V, wilsonTransferKernel S β U V * x' V ∂(sliceHaar S) := by
      apply integral_congr_ae
      filter_upwards [(Lp.aestronglyMeasurable x).ae_eq_mk] with V hV
      rw [hV]
    simp_rw [hEq]
    exact (((measurable_wilsonTransferKernel S β).stronglyMeasurable.mul
      (hx'.comp_measurable measurable_snd)).integral_prod_right').measurable
  bounded' := by
    refine ⟨kernelCMax S |β| * ‖x‖, ?_⟩
    intro U
    let K := Function.uncurry (wilsonTransferKernel S β)
    have hk := inner_kernelSlice_eq_integral (sliceHaar S) K
      (measurable_wilsonTransferKernel S β) (kernelCMax_pos S |β|).le
      (wilsonKernelBound S β) U x
    change |∫ V, K (U, V) * x V ∂(sliceHaar S)| ≤ _
    rw [← hk]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (kernelSlice_norm_le (sliceHaar S) K
        (measurable_wilsonTransferKernel S β) (kernelCMax_pos S |β|).le
        (wilsonKernelBound S β) U) (norm_nonneg x))

private theorem kernelRepresentative_ae (x : Lp ℝ 2 (sliceHaar S)) :
    (transferOpL2 S β x : SpatialConfig S → ℝ) =ᵐ[sliceHaar S] kernelRepresentative (β := β) x := by
  unfold transferOpL2
  filter_upwards [kernelOp_coeFn_ae (sliceHaar S) (Function.uncurry (wilsonTransferKernel S β))
    (measurable_wilsonTransferKernel S β) (kernelCMax_pos S |β|).le
    (wilsonKernelBound S β) x] with U hU
  rw [hU, inner_kernelSlice_eq_integral]
  rfl

/-- Every positive-eigenvalue Haar (L^2) mode has a bounded representative
which satisfies the canonical Wilson eigen-equation pointwise. -/
theorem transferOp_exists_bounded_eigenRepresentative
    (x : Lp ℝ 2 (sliceHaar S)) {lam : ℝ} (hlam : 0 < lam)
    (hx : transferOpL2 S β x = lam • x) :
    ∃ g : BoundedMeasurableObs (SpatialConfig S),
      obsToL2 S g = x ∧ transferOp S β g = lam • g := by
  let G := kernelRepresentative (β := β) x
  let g := lam⁻¹ • G
  have hg : (g : SpatialConfig S → ℝ) =ᵐ[sliceHaar S] (x : SpatialConfig S → ℝ) := by
    have hG := kernelRepresentative_ae (β := β) x
    rw [hx] at hG
    filter_upwards [hG, Lp.coeFn_smul lam x] with U hU hs
    change lam⁻¹ * G U = x U
    change (lam • x : Lp ℝ 2 (sliceHaar S)) U = G U at hU
    rw [← hU, hs, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
  refine ⟨g, Lp.ext ((obsToL2_coeFn_ae S g).trans hg), ?_⟩
  ext U
  have heq : transferOp S β g U = G U := by
    rw [transferOp_apply]
    apply integral_congr_ae
    exact hg.mono fun V hV => congrArg (fun z => wilsonTransferKernel S β U V * z) hV
  rw [heq]
  change G U = lam * (lam⁻¹ * G U)
  rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]

/-- A positive physical eigenvector gives a pointwise Doob eigenfunction.
Ground-state conjugation preserves its norm and its Haar (L^2) class. -/
theorem physEigenvec_exists_doobEigenObs (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (i : ℕ) (hi : 0 < physEigenval S hβ i) :
    ∃ f : BoundedMeasurableObs (SpatialConfig S),
      obsToL2 S (E.ψ0 * f) = (physEigenvec S hβ i).1 ∧
      IsGaugeInvariantObs S f ∧ l2NormSq (groundStateMeasure E) f = 1 ∧
      doobMarkovOp E f = (physEigenval S hβ i / E.r0) • f := by
  have hspec := physTransferOpL2_spectral S hβ
  have hEig : transferOpL2 S β (physEigenvec S hβ i).1 =
      physEigenval S hβ i • (physEigenvec S hβ i).1 :=
    congrArg (fun v : physSubspace S => v.1) (hspec.2.2.2.1 i)
  obtain ⟨u, hu, huEig⟩ := transferOp_exists_bounded_eigenRepresentative _ hi hEig
  let g := gaugeProj S u
  have hg : obsToL2 S g = (physEigenvec S hβ i).1 := by
    change obsToL2 S (gaugeProj S u) = _
    rw [← gaugeProjL2_obsToL2, hu]
    exact (mem_physSubspace_iff S _).mp (physEigenvec S hβ i).2
  have hgEig : transferOp S β g = physEigenval S hβ i • g := by
    change transferOp S β (gaugeProj S u) = _
    rw [transferOp_comm_gaugeProj, huEig, LinearMap.map_smul]
  let f := invPsi0 E * g
  have hVacGI : IsGaugeInvariantObs S E.ψ0 := by
    rw [(canonicalPrincipalEigenpair_unique S β E).2]
    exact canonicalPrincipalEigenpair_gaugeInvariant S β
  have hfGI : IsGaugeInvariantObs S f := by
    intro A U
    change (E.ψ0 (gaugeAct S A U))⁻¹ * g (gaugeAct S A U) = (E.ψ0 U)⁻¹ * g U
    rw [hVacGI A U, gaugeProj_gauge_invariant S u A U]
  have hMul : E.ψ0 * f = g := by
    ext U
    change E.ψ0 U * ((E.ψ0 U)⁻¹ * g U) = g U
    rw [← mul_assoc, mul_inv_cancel₀ (E.ψ0_pos U).ne', one_mul]
  have hUnit : ‖physEigenvec S hβ i‖ = 1 := hspec.2.2.2.2.1.1 ⟨i, hi⟩
  have hNorm : l2NormSq (groundStateMeasure E) f = 1 := by
    rw [← l2Inner_self_eq_l2NormSq, ← doobUnitary_inner E, hMul, ← obsToL2_inner, hg]
    rw [real_inner_self_eq_norm_sq]
    change ‖physEigenvec S hβ i‖ ^ 2 = 1
    rw [hUnit, one_pow]
  refine ⟨f, by rw [hMul, hg], hfGI, hNorm, ?_⟩
  ext U
  rw [doobMarkovOp_apply, hMul, hgEig]
  change (E.r0 * E.ψ0 U)⁻¹ * (physEigenval S hβ i * g U) =
    (physEigenval S hβ i / E.r0) * ((E.ψ0 U)⁻¹ * g U)
  field_simp [E.r0_pos.ne', (E.ψ0_pos U).ne']

private theorem doobEigen_lowEnergyRange {L : ℕ} [NeZero L]
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) {r θ : ℝ}
    (hθ : 0 < θ) (hrθ : θ ≤ r) (hEig : doobMarkovOp E f = r • f) :
    IsLowEnergyRange E 1 θ f := by
  have hr : 0 < r := hθ.trans_le hrθ
  refine ⟨r⁻¹ • f, ?_, ?_⟩
  · intro U
    rw [Function.iterate_one, LinearMap.map_smul, hEig]
    change f U = r⁻¹ * (r * f U)
    rw [← mul_assoc (r⁻¹) r (f U), inv_mul_cancel₀ hr.ne', one_mul (f U)]
  · rw [l2NormSq_smul_obs, ← mul_assoc, ← mul_pow]
    apply mul_le_of_le_one_left (l2NormSq_nonneg _ _)
    have hq : θ * r⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hr]
      exact hrθ
    exact pow_le_one₀ (mul_nonneg hθ.le (inv_nonneg.mpr hr.le)) hq

private theorem badSlice_maskNormSq_le_of_doobEigen
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    {ε a M : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε)
    (Q : Finset (spatialTorus3D (2 * (2 * n))).Plaq)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
    {r : ℝ} (hband : Real.exp (-a * M) ≤ r) (hEig : doobMarkovOp E f = r • f) :
    l2NormSq (groundStateMeasure E) (mask (badSliceSet Q ε) (measurableSet_badSliceSet Q ε) f) ≤
      (chessboardRho2 Q.card β ε * Real.exp (2 * a * M)) * l2NormSq (groundStateMeasure E) f := by
  have hRange := doobEigen_lowEnergyRange E f (Real.exp_pos (-a * M)) hband hEig
  have hbad := badSlice_l2Mass_le_chessboard_of_lowEnergyRange E
    hβ hε (Real.exp_pos (-a * M)) Q f hRange
  have hExp : (Real.exp (-a * M)) ^ 2 = Real.exp (-(2 * a * M)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hExp, div_eq_mul_inv, ← Real.exp_neg, neg_neg] at hbad
  rwa [mask_normSq]

/-- The actual low physical transfer modes in the positive spectrum satisfy
the chessboard localization bound for the stationary Wilson law. -/
theorem physEigenvec_goodEndpointNormSq
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    {ε : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε)
    (Q : Finset (spatialTorus3D (2 * (2 * n))).Plaq) {hβ₀ : 0 ≤ β}
    (i : ℕ) (a M : ℝ)
    (hband : Real.exp (-a * M) ≤ physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ i / E.r0) :
    ∃ f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * n)))),
      obsToL2 (spatialTorus3D (2 * (2 * n))) (E.ψ0 * f) = (physEigenvec (spatialTorus3D (2 * (2 * n))) hβ₀ i).1 ∧
      IsGaugeInvariantObs (spatialTorus3D (2 * (2 * n))) f ∧ l2NormSq (groundStateMeasure E) f = 1 ∧
      doobMarkovOp E f = (physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ i / E.r0) • f ∧
      1 - chessboardRho2 Q.card β ε * Real.exp (2 * a * M) ≤
        l2NormSq (groundStateMeasure E) (mask (badSliceSet Q ε)ᶜ
          (measurableSet_badSliceSet Q ε).compl f) := by
  let S := spatialTorus3D (2 * (2 * n))
  let r := physEigenval S hβ₀ i / E.r0
  have hr : 0 < r := (Real.exp_pos _).trans_le hband
  have hi : 0 < physEigenval S hβ₀ i := (div_pos_iff_of_pos_right E.r0_pos).mp hr
  obtain ⟨f, hf, hGI, hnorm, hEig⟩ := physEigenvec_exists_doobEigenObs hβ₀ E i hi
  have hbad := badSlice_maskNormSq_le_of_doobEigen E hβ hε Q f hband hEig
  rw [hnorm, mul_one] at hbad
  have hmask := normSq_sub_mask_compl E (badSliceSet Q ε) (measurableSet_badSliceSet Q ε) f
  rw [hnorm] at hmask
  exact ⟨f, hf, hGI, hnorm, hEig, by linarith⟩

/-- The exact fixed-lag good-endpoint input on the centered physical band. -/
def GoodPairLowerOnBand {L : ℕ} [NeZero L]
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Q : Finset (spatialTorus3D L).Plaq) (ε a M : ℝ) (k : ℕ) (γ : ℝ) : Prop :=
  ∀ (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (r : ℝ),
    IsGaugeInvariantObs (spatialTorus3D L) f →
    Real.exp (-a * M) ≤ r → doobMarkovOp E f = r • f →
    (∫ U, f U ∂(groundStateMeasure E)) = 0 →
    let G := (badSliceSet Q ε)ᶜ
    let hG := (measurableSet_badSliceSet Q ε).compl
    γ * l2NormSq (groundStateMeasure E) (mask G hG f) ≤ goodPairDissip E k G hG f

private theorem norm_le_cellVariance_add_cellGraph
    {L : ℕ} [NeZero L] (E : PrincipalEigenpair (spatialTorus3D L) β)
    {ι : Type*} [Fintype ι] (A : ι → Set (SpatialConfig (spatialTorus3D L)))
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hp : ∀ i, 0 < (groundStateMeasure E).real (A i))
    (hpG : 0 < (groundStateMeasure E).real (⋃ i, A i))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    (hf : (∫ U, f U ∂groundStateMeasure E) = 0)
    {η H : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hGraph : η * (∑ i, (groundStateMeasure E).real (A i) *
      (cellMean E (A i) f - cellMean E (⋃ j, A j) f)^2) ≤ H) :
    let π := groundStateMeasure E
    let G := ⋃ i, A i
    let c := π.real Gᶜ / π.real G
    η * (l2NormSq π f -
      (1 + c) * l2NormSq π (mask Gᶜ (MeasurableSet.iUnion hA).compl f)) ≤
      (∑ i, π.real (A i) * cellVariance E (A i) f) + H := by
  classical
  intro π G c
  let W := ∑ i, π.real (A i) * cellVariance E (A i) f
  let V := ∑ i, π.real (A i) * (cellMean E (A i) f - cellMean E G f)^2
  have hTotal : π.real G * cellVariance E G f = W + V :=
    goodMass_mul_cellVariance_iUnion_eq E A hA hdis hp hpG f
  have hCenter := goodMass_mul_cellVariance_ge_of_centered E (MeasurableSet.iUnion hA) hpG f hf
  rw [← normSq_sub_mask_compl E G (MeasurableSet.iUnion hA) f, hTotal] at hCenter
  change _ - _ - c * _ ≤ W + V at hCenter
  have hW : 0 ≤ W := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hp i).le (div_nonneg
      (integral_nonneg fun U => sq_nonneg (f U - cellMean E (A i) f)) (hp i).le)
  have hH : η * V ≤ H := hGraph
  have hScaled := mul_le_mul_of_nonneg_left hCenter hη
  have hWithin := mul_le_mul_of_nonneg_right hη₁ hW
  change _ ≤ W + H
  nlinarith only [hScaled, hWithin, hH]

/-- A graph lower bound on the actual centered Wilson band modes suffices.
The margin pays for escaping within-cell variance using the same event and
lag as the good-pair dissipation. -/
theorem goodPairLowerOnBand_of_cellGraph_and_escape
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    {ε a M D δ η γ : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε)
    (Q : Finset (spatialTorus3D (2 * (2 * n))).Plaq) {k : ℕ} (hk : 0 < k)
    {ι : Type*} [Fintype ι]
    (A : ι → Set (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hCover : (⋃ i, A i) = (badSliceSet Q ε)ᶜ)
    (hD : ∀ i, ∀ U ∈ A i, ∀ V ∈ A i, edgeChordSum U V ≤ D)
    (hp : ∀ i, 0 < (groundStateMeasure E).real (A i))
    (hpG : 0 < (groundStateMeasure E).real (⋃ i, A i))
    (hδ : 0 < δ) (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hγ : 0 ≤ γ)
    (hGraph : ∀ (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
      (r : ℝ), IsGaugeInvariantObs (spatialTorus3D (2 * (2 * n))) f →
      Real.exp (-a * M) ≤ r → doobMarkovOp E f = r • f →
      (∫ U, f U ∂groundStateMeasure E) = 0 →
      η * (∑ i, (groundStateMeasure E).real (A i) *
        (cellMean E (A i) f - cellMean E (⋃ j, A j) f)^2) ≤
      (1 / 2 : ℝ) * ∑ i, ∑ j, rectangleFlow E k (A i) (A j) (hA j) *
        (cellMean E (A i) f - cellMean E (A j) f)^2)
    (hMargin :
      let α := Real.exp (-(2 * β * (D + D)))
      let C := Real.exp (2 * β * D)
      let b := chessboardRho2 Q.card β ε * Real.exp (2 * a * M)
      let c := (groundStateMeasure E).real (badSliceSet Q ε) /
        (groundStateMeasure E).real (⋃ i, A i)
      let d := 1 - Real.exp ((k : ℝ) * (-a * M))
      γ + α * C * ((1 + δ) * b + 2 * (1 + δ⁻¹) * d) ≤ α * η * (1 - (1 + c) * b)) :
    GoodPairLowerOnBand E Q ε a M k γ := by
  classical
  intro f r hGI hband hEig hf
  let π := groundStateMeasure E
  let G := ⋃ i, A i
  let hG := MeasurableSet.iUnion hA
  let B := badSliceSet Q ε
  let hB := measurableSet_badSliceSet Q ε
  let N := l2NormSq π f
  let NBad := l2NormSq π (mask B hB f)
  let α := Real.exp (-(2 * β * (D + D)))
  let C := Real.exp (2 * β * D)
  let b := chessboardRho2 Q.card β ε * Real.exp (2 * a * M)
  let c := π.real B / π.real G
  let d := 1 - Real.exp ((k : ℝ) * (-a * M))
  have hGC : G = Bᶜ := hCover
  have hBC : (⋃ i, A i)ᶜ = B := by rw [hCover, compl_compl]
  have hBad : NBad ≤ b * N := badSlice_maskNormSq_le_of_doobEigen E hβ hε Q f hband hEig
  have hLag : doobDissip E k f ≤ d * N := by
    rw [doobDissip_eigen_eq E k f r (fun U => congrArg
      (fun g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * n)))) => g U) hEig)]
    apply mul_le_mul_of_nonneg_right _ (l2NormSq_nonneg π f)
    rw [sub_le_sub_iff_left, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hband _
  have hCell := norm_le_cellVariance_add_cellGraph E A hA hdis hp hpG f hf hη hη₁
    (hGraph f r hGI hband hEig hf)
  simp only [hBC] at hCell
  have hEscape := chordCellVariance_add_graph_le_goodPair_add_escape
    (by linarith : 0 ≤ β) E hk A hA hdis hD hp hδ f
  simp only [hBC] at hEscape
  have hα : 0 ≤ α := Real.exp_nonneg _
  have hc : 0 ≤ c := div_nonneg ENNReal.toReal_nonneg hpG.le
  have hBadScaled := mul_le_mul_of_nonneg_left hBad (show 0 ≤ 1 + c by positivity)
  have hLower := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hBadScaled N) hη) hα
  have hBound := hLower.trans ((mul_le_mul_of_nonneg_left hCell hα).trans hEscape)
  have hLoss := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hBad (show 0 ≤ 1 + δ by positivity))
    (mul_le_mul_of_nonneg_left hLag (show 0 ≤ 2 * (1 + δ⁻¹) by positivity)))
      (show 0 ≤ α * C by positivity)
  have hMarginN := mul_le_mul_of_nonneg_right hMargin (l2NormSq_nonneg π f)
  change (γ + α * C * ((1 + δ) * b + 2 * (1 + δ⁻¹) * d)) * N ≤
    α * η * (1 - (1 + c) * b) * N at hMarginN
  change α * (η * (N - (1 + c) * (b * N))) ≤ goodPairDissip E k G hG f +
    α * C * ((1 + δ) * NBad + 2 * (1 + δ⁻¹) * doobDissip E k f) at hBound
  have hFull : γ * N ≤ goodPairDissip E k G hG f := by
    nlinarith only [hBound, hLoss, hMarginN]
  have hSplit := normSq_sub_mask_compl E G hG f
  have hSurv : γ * l2NormSq π (mask G hG f) ≤ goodPairDissip E k G hG f :=
    (mul_le_mul_of_nonneg_left
      (by linarith only [hSplit, l2NormSq_nonneg π (mask Gᶜ hG.compl f)]) hγ).trans hFull
  simpa only [hGC] using hSurv

/-- The finite-volume rectangle bound supplies the graph hypothesis without
a separate estimate. The resulting margin still depends on the spatial edge count. -/
theorem goodPairLowerOnBand_of_finite_volume_cells
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    {ε a M D δ γ : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε)
    (Q : Finset (spatialTorus3D (2 * (2 * n))).Plaq) {k : ℕ} (hk : 0 < k)
    {ι : Type*} [Fintype ι]
    (A : ι → Set (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hCover : (⋃ i, A i) = (badSliceSet Q ε)ᶜ)
    (hD : ∀ i, ∀ U ∈ A i, ∀ V ∈ A i, edgeChordSum U V ≤ D)
    (hp : ∀ i, 0 < (groundStateMeasure E).real (A i))
    (hpG : 0 < (groundStateMeasure E).real (⋃ i, A i))
    (hδ : 0 < δ) (hγ : 0 ≤ γ)
    (hMargin :
      let P := (groundStateMeasure E).real (⋃ i, A i)
      let m := Fintype.card (spatialTorus3D (2 * (2 * n))).Edge
      let η := Real.exp (-(4 * β * (m : ℝ))) * P
      let α := Real.exp (-(2 * β * (D + D)))
      let C := Real.exp (2 * β * D)
      let b := chessboardRho2 Q.card β ε * Real.exp (2 * a * M)
      let c := (groundStateMeasure E).real (badSliceSet Q ε) / P
      let d := 1 - Real.exp ((k : ℝ) * (-a * M))
      γ + α * C * ((1 + δ) * b + 2 * (1 + δ⁻¹) * d) ≤ α * η * (1 - (1 + c) * b)) :
    GoodPairLowerOnBand E Q ε a M k γ := by
  let P := (groundStateMeasure E).real (⋃ i, A i)
  let x := 4 * β * (Fintype.card (spatialTorus3D (2 * (2 * n))).Edge : ℝ)
  have hβ₀ : 0 ≤ β := by linarith
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hη : 0 ≤ Real.exp (-x) * P := mul_nonneg (Real.exp_nonneg _) hpG.le
  have hη₁ : Real.exp (-x) * P ≤ 1 :=
    calc
      Real.exp (-x) * P ≤ 1 * P := mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) hpG.le
      _ ≤ 1 := by simpa only [one_mul] using (measureReal_le_one : P ≤ 1)
  refine goodPairLowerOnBand_of_cellGraph_and_escape E hβ hε Q hk A hA hdis hCover hD hp hpG
    hδ hη hη₁ hγ ?_ hMargin
  intro f _ _ _ _ _
  rw [cellMean_iUnion_eq E A hA hdis hp f]
  exact MathIR.YM.SU2ToronCapTwoTime.rectangleFlow_weighted_mean_poincare_finite_volume
    hβ₀ E hk A hA hdis hpG (fun i => cellMean E (A i) f)

private theorem physical_secondEigenval_lt_of_bandDissipation
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    {a M T : ℝ}
    (hM : 0 ≤ M) (hβ₀ : 0 ≤ β)
    (k : ℕ)
    (hTime : a * (k : ℝ) ≤ T)
    (hLower : ∀ (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
      (r : ℝ), IsGaugeInvariantObs (spatialTorus3D (2 * (2 * n))) f →
      Real.exp (-a * M) ≤ r → doobMarkovOp E f = r • f →
      (∫ U, f U ∂groundStateMeasure E) = 0 → l2NormSq (groundStateMeasure E) f = 1 →
      1 - Real.exp (-M * T) < doobDissip E k f) :
    physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 1 <
      Real.exp (-a * M) * physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 0 := by
  let S := spatialTorus3D (2 * (2 * n))
  let r := physEigenval S hβ₀ 1 / E.r0
  have hTop := (physEigenval_zero_eq_r0 S hβ₀ E).1
  rw [show physEigenval S hβ₀ 0 = E.r0 from hTop]
  apply (div_lt_iff₀ E.r0_pos).mp
  change r < Real.exp (-a * M)
  by_contra! hband
  have hpos : 0 < physEigenval S hβ₀ 1 :=
    (div_pos_iff_of_pos_right E.r0_pos).mp ((Real.exp_pos _).trans_le hband)
  obtain ⟨f, _, hGI, hnorm, hEig⟩ := physEigenvec_exists_doobEigenObs hβ₀ E 1 hpos
  have hr : r < 1 := (div_lt_one E.r0_pos).mpr (physEigenval_excited_le_doeblin S hβ₀ E 1 le_rfl).2
  have hMean : (∫ U, f U ∂(groundStateMeasure E)) = 0 := by
    have hStat := integral_doobMarkovOp_iterate E 1 f
    rw [Function.iterate_one, hEig] at hStat
    change (∫ U, r * f U ∂(groundStateMeasure E)) = _ at hStat
    rw [integral_const_mul] at hStat
    have heq : (r - 1) * (∫ U, f U ∂(groundStateMeasure E)) = 0 := by linarith
    exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hr.ne)
  have hLo := hLower f r hGI hband hEig hMean hnorm
  have hPow : Real.exp (-M * T) ≤ r ^ k := by
    calc
      _ ≤ Real.exp ((k : ℝ) * (-a * M)) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right hTime hM]
      _ = Real.exp (-a * M) ^ k := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hband _
  rw [doobDissip_eigen_eq E k f r (fun U =>
    congrArg (fun g : BoundedMeasurableObs (SpatialConfig S) => g U) hEig), hnorm, mul_one] at hLo
  linarith

/-- Coercivity on good endpoints, with the explicit chessboard loss, excludes
the proposed low-energy band in the actual compact physical transfer
spectrum. It is enough to check good pairs on centered bounded Doob modes. -/
theorem physical_secondEigenval_lt_of_goodPair
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    {ε a M T γ : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε)
    (hM : 0 ≤ M) (hγ : 0 ≤ γ) (hβ₀ : 0 ≤ β)
    (Q : Finset (spatialTorus3D (2 * (2 * n))).Plaq) (k : ℕ)
    (hTime : a * (k : ℝ) ≤ T)
    (hMargin : 1 - Real.exp (-M * T) <
      γ * (1 - chessboardRho2 Q.card β ε * Real.exp (2 * a * M)))
    (hGood : GoodPairLowerOnBand E Q ε a M k γ) :
    physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 1 <
      Real.exp (-a * M) * physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 0 := by
  refine physical_secondEigenval_lt_of_bandDissipation E hM hβ₀ k hTime ?_
  intro f r hGI hband hEig hMean hNorm
  have hbad := badSlice_maskNormSq_le_of_doobEigen E hβ hε Q f hband hEig
  rw [hNorm, mul_one] at hbad
  have hSplit := normSq_sub_mask_compl E (badSliceSet Q ε)ᶜ
    (measurableSet_badSliceSet Q ε).compl f
  simp only [compl_compl, hNorm] at hSplit
  have hMass : 1 - chessboardRho2 Q.card β ε * Real.exp (2 * a * M) ≤
      l2NormSq (groundStateMeasure E)
        (mask (badSliceSet Q ε)ᶜ (measurableSet_badSliceSet Q ε).compl f) := by
    linarith only [hbad, hSplit]
  exact hMargin.trans_le (((mul_le_mul_of_nonneg_left hMass hγ).trans
    (hGood f r hGI hband hEig hMean)).trans
      (goodPairDissip_le_doobDissip E k _ (measurableSet_badSliceSet Q ε).compl f))

/-- A bad-mass bound and the cell graph can be verified on any measurable
partition of the chosen good event. The mass bound concerns the exact
complement of that partition under the same stationary law. -/
private theorem physical_secondEigenval_lt_of_cellGraph_of_badMass_of_energy
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    {a M T D η b : ℝ} {k : ℕ}
    (hβ₀ : 0 ≤ β) (hM : 0 ≤ M) (hTime : a * (k : ℝ) ≤ T)
    {ι : Type*} [Fintype ι]
    (A : ι → Set (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hp : ∀ i, 0 < (groundStateMeasure E).real (A i))
    (hpG : 0 < (groundStateMeasure E).real (⋃ i, A i))
    (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hGraph : ∀ (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
      (r : ℝ), IsGaugeInvariantObs (spatialTorus3D (2 * (2 * n))) f →
      Real.exp (-a * M) ≤ r → doobMarkovOp E f = r • f →
      (∫ U, f U ∂groundStateMeasure E) = 0 →
      η * (∑ i, (groundStateMeasure E).real (A i) *
        (cellMean E (A i) f - cellMean E (⋃ j, A j) f)^2) ≤
      (1 / 2 : ℝ) * ∑ i, ∑ j, rectangleFlow E k (A i) (A j) (hA j) *
        (cellMean E (A i) f - cellMean E (A j) f)^2)
    (hBadMass : ∀ (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
      (r : ℝ), Real.exp (-a * M) ≤ r → doobMarkovOp E f = r • f →
      l2NormSq (groundStateMeasure E) (mask (⋃ i, A i)ᶜ (MeasurableSet.iUnion hA).compl f) ≤
        b * l2NormSq (groundStateMeasure E) f)
    (hEnergy : ∀ f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * n)))),
      IsGaugeInvariantObs (spatialTorus3D (2 * (2 * n))) f →
      Real.exp (-(2 * β * (D + D))) *
        ((∑ i, (groundStateMeasure E).real (A i) * cellVariance E (A i) f) +
          (1 / 2 : ℝ) * ∑ i, ∑ j, rectangleFlow E k (A i) (A j) (hA j) *
            (cellMean E (A i) f - cellMean E (A j) f)^2) ≤ doobDissip E k f)
    (hMargin :
      let α := Real.exp (-(2 * β * (D + D)))
      let c := (groundStateMeasure E).real (⋃ i, A i)ᶜ /
        (groundStateMeasure E).real (⋃ i, A i)
      1 - Real.exp (-M * T) < α * η * (1 - (1 + c) * b)) :
    physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 1 <
      Real.exp (-a * M) * physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 0 := by
  refine physical_secondEigenval_lt_of_bandDissipation E hM hβ₀ k hTime ?_
  intro f r hGI hband hEig hf hNorm
  let G := ⋃ i, A i
  let π := groundStateMeasure E
  let c := π.real Gᶜ / π.real G
  let α := Real.exp (-(2 * β * (D + D)))
  have hBad := hBadMass f r hband hEig
  rw [hNorm, mul_one] at hBad
  have hCell := norm_le_cellVariance_add_cellGraph E A hA hdis hp hpG f hf hη hη₁
    (hGraph f r hGI hband hEig hf)
  simp only [hNorm] at hCell
  have hc : 0 ≤ c := div_nonneg ENNReal.toReal_nonneg hpG.le
  have hBadScaled := mul_le_mul_of_nonneg_left hBad (show 0 ≤ 1 + c by positivity)
  have hScaled := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (sub_le_sub_left hBadScaled 1) hη).trans hCell)
    (show 0 ≤ α from Real.exp_nonneg _)
  have hFull := hEnergy f hGI
  refine hMargin.trans_le ?_
  calc
    α * η * (1 - (1 + c) * b) = α * (η * (1 - (1 + c) * b)) := by ring
    _ ≤ _ := hScaled.trans hFull

/-- A bad-mass bound and the cell graph can be verified on any measurable
partition of the chosen good event. The mass bound concerns the exact
complement of that partition under the same stationary law. -/
theorem physical_secondEigenval_lt_of_cellGraph_of_badMass
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    {a M T D η b : ℝ} {k : ℕ} (hk : 0 < k)
    (hβ₀ : 0 ≤ β) (hM : 0 ≤ M) (hTime : a * (k : ℝ) ≤ T)
    {ι : Type*} [Fintype ι]
    (A : ι → Set (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hD₀ : 0 ≤ D) (hD : ∀ i, ∀ U ∈ A i, ∀ V ∈ A i, edgeChordSum U V ≤ D)
    (hp : ∀ i, 0 < (groundStateMeasure E).real (A i))
    (hpG : 0 < (groundStateMeasure E).real (⋃ i, A i))
    (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hGraph : ∀ (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
      (r : ℝ), IsGaugeInvariantObs (spatialTorus3D (2 * (2 * n))) f →
      Real.exp (-a * M) ≤ r → doobMarkovOp E f = r • f →
      (∫ U, f U ∂groundStateMeasure E) = 0 →
      η * (∑ i, (groundStateMeasure E).real (A i) *
        (cellMean E (A i) f - cellMean E (⋃ j, A j) f)^2) ≤
      (1 / 2 : ℝ) * ∑ i, ∑ j, rectangleFlow E k (A i) (A j) (hA j) *
        (cellMean E (A i) f - cellMean E (A j) f)^2)
    (hBadMass : ∀ (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
      (r : ℝ), Real.exp (-a * M) ≤ r → doobMarkovOp E f = r • f →
      l2NormSq (groundStateMeasure E) (mask (⋃ i, A i)ᶜ (MeasurableSet.iUnion hA).compl f) ≤
        b * l2NormSq (groundStateMeasure E) f)
    (hMargin :
      let α := Real.exp (-(2 * β * (D + D)))
      let c := (groundStateMeasure E).real (⋃ i, A i)ᶜ /
        (groundStateMeasure E).real (⋃ i, A i)
      1 - Real.exp (-M * T) < α * η * (1 - (1 + c) * b)) :
    physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 1 <
      Real.exp (-a * M) * physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 0 :=
  physical_secondEigenval_lt_of_cellGraph_of_badMass_of_energy E (k := k) hβ₀ hM hTime
    A hA hdis hp hpG hη hη₁ hGraph hBadMass
    (fun f _ => chordCellVariance_add_graph_le_fullDissipation hβ₀ E hk A hA hdis hD₀ hD hp f)
    hMargin

/-- Crossing pairs in the full stationary dissipation recover the escaping
within-cell variance. A graph bound on the surviving cell means then excludes
the physical band with only the chessboard centering loss. -/
theorem physical_secondEigenval_lt_of_cellGraph
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    {ε a M T D η : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε)
    (Q : Finset (spatialTorus3D (2 * (2 * n))).Plaq) {k : ℕ} (hk : 0 < k)
    (hβ₀ : 0 ≤ β) (hM : 0 ≤ M) (hTime : a * (k : ℝ) ≤ T)
    {ι : Type*} [Fintype ι]
    (A : ι → Set (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hCover : (⋃ i, A i) = (badSliceSet Q ε)ᶜ)
    (hD₀ : 0 ≤ D) (hD : ∀ i, ∀ U ∈ A i, ∀ V ∈ A i, edgeChordSum U V ≤ D)
    (hp : ∀ i, 0 < (groundStateMeasure E).real (A i))
    (hpG : 0 < (groundStateMeasure E).real (⋃ i, A i))
    (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hGraph : ∀ (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
      (r : ℝ), IsGaugeInvariantObs (spatialTorus3D (2 * (2 * n))) f →
      Real.exp (-a * M) ≤ r → doobMarkovOp E f = r • f →
      (∫ U, f U ∂groundStateMeasure E) = 0 →
      η * (∑ i, (groundStateMeasure E).real (A i) *
        (cellMean E (A i) f - cellMean E (⋃ j, A j) f)^2) ≤
      (1 / 2 : ℝ) * ∑ i, ∑ j, rectangleFlow E k (A i) (A j) (hA j) *
        (cellMean E (A i) f - cellMean E (A j) f)^2)
    (hMargin :
      let α := Real.exp (-(2 * β * (D + D)))
      let b := chessboardRho2 Q.card β ε * Real.exp (2 * a * M)
      let c := (groundStateMeasure E).real (badSliceSet Q ε) /
        (groundStateMeasure E).real (⋃ i, A i)
      1 - Real.exp (-M * T) < α * η * (1 - (1 + c) * b)) :
    physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 1 <
      Real.exp (-a * M) * physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 0 := by
  have hBC : (⋃ i, A i)ᶜ = badSliceSet Q ε := by rw [hCover, compl_compl]
  refine physical_secondEigenval_lt_of_cellGraph_of_badMass E
    (b := chessboardRho2 Q.card β ε * Real.exp (2 * a * M)) hk hβ₀ hM hTime A hA hdis
    hD₀ hD hp hpG hη hη₁ hGraph ?_ ?_
  · intro f r hband hEig
    simpa only [hBC] using badSlice_maskNormSq_le_of_doobEigen E hβ hε Q f hband hEig
  · simpa only [hBC] using hMargin

/-- Good cells may cover the slices with a small density of bad tagged
plaquettes. Singleton chessboard estimates supply both the stationary mass
and the mode's exterior mass with no factor growing in the tag count. -/
theorem physical_secondEigenval_lt_of_paths_on_goodDensity
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    {ε δ a M T D η : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε) (hδ : 0 < δ)
    (hq : chessboardRho2 1 β ε / δ < 1)
    (Q : Finset (spatialTorus3D (2 * (2 * n))).Plaq) {k : ℕ} (hk : 0 < k)
    (hβ₀ : 0 ≤ β) (hM : 0 ≤ M) (hTime : a * (k : ℝ) ≤ T)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Set (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hCover : (⋃ i, A i) = (badPlaquetteDensitySet Q ε δ)ᶜ)
    (hD₀ : 0 ≤ D) (hD : ∀ i, ∀ U ∈ A i, ∀ V ∈ A i, edgeChordSum U V ≤ D)
    (hp : ∀ i, 0 < (groundStateMeasure E).real (A i))
    (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (len : ι × ι → ℕ) (route : ι × ι → ℕ → ι)
    (hStart : ∀ ij, route ij 0 = ij.1) (hEnd : ∀ ij, route ij (len ij) = ij.2)
    (hLoad : ∀ e : ι × ι, e.1 ≠ e.2 →
      rectanglePathLoad (fun ij =>
        η * (groundStateMeasure E).real (A ij.1) * (groundStateMeasure E).real (A ij.2) /
          (groundStateMeasure E).real (⋃ i, A i)) len route e ≤
        rectangleFlow E k (A e.1) (A e.2) (hA e.2))
    (hMargin :
      let α := Real.exp (-(2 * β * (D + D)))
      let q := chessboardRho2 1 β ε / δ
      1 - Real.exp (-M * T) < α * η * (1 - q * Real.exp (2 * a * M) / (1 - q))) :
    physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 1 <
      Real.exp (-a * M) * physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 0 := by
  let π := groundStateMeasure E
  let G := ⋃ i, A i
  let B := badPlaquetteDensitySet Q ε δ
  let q := chessboardRho2 1 β ε / δ
  let b := q * Real.exp (2 * a * M)
  let α := Real.exp (-(2 * β * (D + D)))
  have hBC : (⋃ i, A i)ᶜ = B := by rw [hCover, compl_compl]
  have hBadProb : π.real B ≤ q := badPlaquetteDensity_groundStateMeasure_le E hβ hε hδ Q
  have hSplit := measureReal_add_measureReal_compl (μ := π) (MeasurableSet.iUnion hA)
  rw [hBC] at hSplit
  have hSum : π.real G + π.real B = 1 := by simpa using hSplit
  have hGoodProb : 1 - q ≤ π.real G := by linarith only [hBadProb, hSum]
  have hq' : 0 < 1 - q := sub_pos.mpr hq
  have hpG : 0 < π.real G := hq'.trans_le hGoodProb
  refine physical_secondEigenval_lt_of_cellGraph_of_badMass E (b := b) hk hβ₀ hM hTime A hA hdis
    hD₀ hD hp hpG hη hη₁ ?_ ?_ ?_
  · intro f _ _ _ _ _
    rw [cellMean_iUnion_eq E A hA hdis hp f]
    exact MathIR.YM.SU2ToronCapTwoTime.rectangleFlow_weighted_mean_poincare_of_paths
      E k A hA hdis hpG (fun i => cellMean E (A i) f) hη len route hStart hEnd hLoad
  · intro f r hband hEig
    simp only [hBC]
    rw [mask_normSq]
    have hf := doobEigen_lowEnergyRange E f (Real.exp_pos (-a * M)) hband hEig
    have hmass := badPlaquetteDensity_l2Mass_le_chessboard_of_lowEnergyRange
      E hβ hε hδ (Real.exp_pos (-a * M)) Q f hf
    have hExp : (Real.exp (-a * M)) ^ 2 = Real.exp (-(2 * a * M)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hExp, ← div_div, div_eq_mul_inv _ (Real.exp _), ← Real.exp_neg, neg_neg] at hmass
    exact hmass
  · have hRatio : (1 + π.real Gᶜ / π.real G) * b = b / π.real G := by
      change (1 + (π.real (⋃ i, A i)ᶜ) / π.real G) * b = b / π.real G
      rw [hBC]
      field_simp [hpG.ne']
      nlinarith only [congrArg (· * b) hSum]
    have hb : 0 ≤ b := mul_nonneg (ENNReal.toReal_nonneg.trans hBadProb) (Real.exp_nonneg _)
    have hCompare := div_le_div_of_nonneg_left hb hq' hGoodProb
    exact hMargin.trans_le (mul_le_mul_of_nonneg_left
      (by rw [hRatio]; exact sub_le_sub_left hCompare 1)
      (mul_nonneg (Real.exp_nonneg _) hη))

/-- A cell-mean graph estimate on the exact stationary good-density event
gives physical spectral exclusion using orbit chord geometry. -/
theorem physical_secondEigenval_lt_of_orbit_cellGraph_on_goodDensity
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    {ε δ a M T D η : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε) (hδ : 0 < δ)
    (hq : chessboardRho2 1 β ε / δ < 1)
    (Q : Finset (spatialTorus3D (2 * (2 * n))).Plaq) {k : ℕ} (hk : 0 < k)
    (hβ₀ : 0 ≤ β) (hM : 0 ≤ M) (hTime : a * (k : ℝ) ≤ T)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Set (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
    (hA : ∀ i, MeasurableSet (A i)) (hAg : ∀ i, GaugeClosed (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hCover : (⋃ i, A i) =ᵐ[groundStateMeasure E] (badPlaquetteDensitySet Q ε δ)ᶜ)
    (hD₀ : 0 ≤ D) (hD : ∀ i, OrbitChordBound (A i) D)
    (hp : ∀ i, 0 < (groundStateMeasure E).real (A i))
    (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hGraph : let P := (groundStateMeasure E).real (⋃ i, A i)
      0 < P → ∀ m : ι → ℝ,
        η * (∑ i, (groundStateMeasure E).real (A i) *
          (m i - (∑ j, (groundStateMeasure E).real (A j) * m j) / P)^2) ≤
        (1 / 2 : ℝ) * ∑ i, ∑ j, rectangleFlow E k (A i) (A j) (hA j) *
          (m i - m j)^2)
    (hMargin :
      let α := Real.exp (-(2 * β * (D + D)))
      let q := chessboardRho2 1 β ε / δ
      1 - Real.exp (-M * T) < α * η * (1 - q * Real.exp (2 * a * M) / (1 - q))) :
    physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 1 <
      Real.exp (-a * M) * physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 0 := by
  let π := groundStateMeasure E
  let G := ⋃ i, A i
  let B := badPlaquetteDensitySet Q ε δ
  let q := chessboardRho2 1 β ε / δ
  let b := q * Real.exp (2 * a * M)
  let α := Real.exp (-(2 * β * (D + D)))
  have hBC : (⋃ i, A i)ᶜ =ᵐ[π] B := ae_eq_set_compl.mpr hCover
  have hBCmass : π.real (⋃ i, A i)ᶜ = π.real B := measureReal_congr hBC
  have hBadProb : π.real B ≤ q := badPlaquetteDensity_groundStateMeasure_le E hβ hε hδ Q
  have hSplit := measureReal_add_measureReal_compl (μ := π) (MeasurableSet.iUnion hA)
  rw [hBCmass] at hSplit
  have hSum : π.real G + π.real B = 1 := by simpa using hSplit
  have hGoodProb : 1 - q ≤ π.real G := by linarith only [hBadProb, hSum]
  have hq' : 0 < 1 - q := sub_pos.mpr hq
  have hpG : 0 < π.real G := hq'.trans_le hGoodProb
  refine physical_secondEigenval_lt_of_cellGraph_of_badMass_of_energy E
    (b := b) (D := D) (k := k) hβ₀ hM hTime A hA hdis hp hpG hη hη₁ ?_ ?_ ?_ ?_
  · intro f _ _ _ _ _
    rw [cellMean_iUnion_eq E A hA hdis hp f]
    exact hGraph hpG (fun i => cellMean E (A i) f)
  · intro f r hband hEig
    rw [mask_normSq]
    change (∫ U in (⋃ i, A i)ᶜ, f U ^ 2 ∂π) ≤ b * l2NormSq π f
    have hf := doobEigen_lowEnergyRange E f (Real.exp_pos (-a * M)) hband hEig
    have hmass := badPlaquetteDensity_l2Mass_le_chessboard_of_lowEnergyRange
      E hβ hε hδ (Real.exp_pos (-a * M)) Q f hf
    have hExp : (Real.exp (-a * M)) ^ 2 = Real.exp (-(2 * a * M)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hExp, ← div_div, div_eq_mul_inv _ (Real.exp _), ← Real.exp_neg, neg_neg] at hmass
    calc
      _ = ∫ U in B, f U ^ 2 ∂π := setIntegral_congr_set hBC
      _ ≤ _ := hmass
  · exact fun f hf => orbitCellVariance_add_graph_le_fullDissipation hβ₀ E hk A hA hAg hdis
      hD₀ hD hp f hf
  · have hRatio : (1 + π.real Gᶜ / π.real G) * b = b / π.real G := by
      change (1 + (π.real (⋃ i, A i)ᶜ) / π.real G) * b = b / π.real G
      rw [hBCmass]
      field_simp [hpG.ne']
      nlinarith only [congrArg (· * b) hSum]
    have hb : 0 ≤ b := mul_nonneg (ENNReal.toReal_nonneg.trans hBadProb) (Real.exp_nonneg _)
    have hCompare := div_le_div_of_nonneg_left hb hq' hGoodProb
    exact hMargin.trans_le (mul_le_mul_of_nonneg_left
      (by rw [hRatio]; exact sub_le_sub_left hCompare 1)
      (mul_nonneg (Real.exp_nonneg _) hη))

/-- Native gauge-orbit cells at bounded bad-plaquette density feed the same
canonical paths criterion. Only the orbit-aligned kinetic diameter is used
on the physical eigenmode. -/
theorem physical_secondEigenval_lt_of_orbit_paths_on_goodDensity
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    {ε δ a M T D η : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε) (hδ : 0 < δ)
    (hq : chessboardRho2 1 β ε / δ < 1)
    (Q : Finset (spatialTorus3D (2 * (2 * n))).Plaq) {k : ℕ} (hk : 0 < k)
    (hβ₀ : 0 ≤ β) (hM : 0 ≤ M) (hTime : a * (k : ℝ) ≤ T)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Set (SpatialConfig (spatialTorus3D (2 * (2 * n)))))
    (hA : ∀ i, MeasurableSet (A i)) (hAg : ∀ i, GaugeClosed (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hCover : (⋃ i, A i) =ᵐ[groundStateMeasure E] (badPlaquetteDensitySet Q ε δ)ᶜ)
    (hD₀ : 0 ≤ D) (hD : ∀ i, OrbitChordBound (A i) D)
    (hp : ∀ i, 0 < (groundStateMeasure E).real (A i))
    (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (len : ι × ι → ℕ) (route : ι × ι → ℕ → ι)
    (hStart : ∀ ij, route ij 0 = ij.1) (hEnd : ∀ ij, route ij (len ij) = ij.2)
    (hLoad : ∀ e : ι × ι, e.1 ≠ e.2 →
      rectanglePathLoad (fun ij =>
        η * (groundStateMeasure E).real (A ij.1) * (groundStateMeasure E).real (A ij.2) /
          (groundStateMeasure E).real (⋃ i, A i)) len route e ≤
        rectangleFlow E k (A e.1) (A e.2) (hA e.2))
    (hMargin :
      let α := Real.exp (-(2 * β * (D + D)))
      let q := chessboardRho2 1 β ε / δ
      1 - Real.exp (-M * T) < α * η * (1 - q * Real.exp (2 * a * M) / (1 - q))) :
    physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 1 <
      Real.exp (-a * M) * physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 0 := by
  refine physical_secondEigenval_lt_of_orbit_cellGraph_on_goodDensity E hβ hε hδ hq Q hk
    hβ₀ hM hTime A hA hAg hdis hCover hD₀ hD hp hη hη₁ ?_ hMargin
  dsimp only
  intro hP m
  exact MathIR.YM.SU2ToronCapTwoTime.rectangleFlow_weighted_mean_poincare_of_paths
    E k A hA hdis hP m hη len route hStart hEnd hLoad

/-- At fixed positive plaquette threshold and defect tolerance, the explicit
density centering loss vanishes along the pinned one-loop mesh trajectory. -/
theorem goodDensity_centeringLoss_tendsto_zero
    {ε Λ : ℝ} (hε : 0 < ε) (δ M : ℝ) :
    Filter.Tendsto (fun β : ℝ =>
      let q := chessboardRho2 1 β ε / δ
      q * Real.exp (2 * MathIR.YM.SU2FixedPhysicalBadBlockBudget.afSpacing Λ β * M) /
        (1 - q)) Filter.atTop (𝓝 0) := by
  have hρ : Filter.Tendsto (fun β : ℝ => chessboardRho2 1 β ε) Filter.atTop (𝓝 0) := by
    simpa using chessboard_physicalBand_coeff_tendsto_zero 1 (Λ := Λ) hε 0
  have hq : Filter.Tendsto (fun β : ℝ => chessboardRho2 1 β ε / δ) Filter.atTop (𝓝 0) := by
    simpa only [zero_div] using hρ.div_const δ
  have hb : Filter.Tendsto (fun β : ℝ =>
      chessboardRho2 1 β ε / δ *
        Real.exp (2 * MathIR.YM.SU2FixedPhysicalBadBlockBudget.afSpacing Λ β * M))
      Filter.atTop (𝓝 0) := by
    simpa only [zero_div, div_mul_eq_mul_div] using
      (chessboard_physicalBand_coeff_tendsto_zero 1 (Λ := Λ) hε M).div_const δ
  have hone : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (𝓝 1) :=
    tendsto_const_nhds
  have hden : Filter.Tendsto (fun β : ℝ => 1 - chessboardRho2 1 β ε / δ)
      Filter.atTop (𝓝 1) := by
    simpa only [sub_zero] using hone.sub hq
  simpa only [Pi.div_def, zero_div] using hb.div hden one_ne_zero

/-- One positive lower coefficient at a fixed physical lag and a quarter
chessboard loss give an explicit physical rate uniform for (a ≤ a₀).
The lower coefficient is required on the actual good pairs only. -/
theorem physical_secondEigenval_lt_at_fixedTime_of_goodPair
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    {ε a a₀ s γ : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε)
    (ha : 0 < a) (ha₀ : a ≤ a₀) (hs : 0 < s) (hγ : 0 < γ) (hβ₀ : 0 ≤ β)
    (Q : Finset (spatialTorus3D (2 * (2 * n))).Plaq)
    (hLoss : chessboardRho2 Q.card β ε *
      Real.exp (2 * a * (γ / (2 * (s + a₀)))) ≤ 1 / 4)
    (hGood : GoodPairLowerOnBand E Q ε a (γ / (2 * (s + a₀))) ⌈s / a⌉₊ γ) :
    physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 1 <
      Real.exp (-a * (γ / (2 * (s + a₀)))) * physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 0 := by
  let T := s + a₀
  let M := γ / (2 * T)
  let k := ⌈s / a⌉₊
  have hT : 0 < T := add_pos hs (ha.trans_le ha₀)
  have hM : 0 ≤ M := div_nonneg hγ.le (by positivity)
  have hk : (k : ℝ) < s / a + 1 := Nat.ceil_lt_add_one (div_pos hs ha).le
  have hLag : a * (k : ℝ) ≤ T := by
    have h := mul_lt_mul_of_pos_left hk ha
    rw [mul_add, mul_one, mul_div_cancel₀ _ ha.ne'] at h
    exact h.le.trans (add_le_add_right ha₀ s)
  refine physical_secondEigenval_lt_of_goodPair E hβ hε hM hγ.le hβ₀ Q k hLag ?_ hGood
  have ht : M * T = γ / 2 := by
    dsimp [M]
    field_simp [hT.ne']
  have hUpper : 1 - Real.exp (-M * T) ≤ γ / 2 := by
    have h := Real.add_one_le_exp (-(M * T))
    rw [ht] at h
    rw [neg_mul, ht]
    linarith
  have hLower := mul_le_mul_of_nonneg_left (sub_le_sub_left hLoss 1) hγ.le
  exact hUpper.trans_lt (lt_of_lt_of_le (show γ / 2 < γ * (1 - 1 / 4) by linarith) hLower)

/-- The fixed-lag coercivity input on the original all-tag half-density
event. The test is a centered gauge-invariant eigenfunction of the same
stationary transfer as the good-pair law. -/
def OriginalGoodPairLowerOnBand {n : ℕ} [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    (a M : ℝ) (k : ℕ) (γ : ℝ) : Prop :=
  ∀ (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * n))))) (r : ℝ),
    IsGaugeInvariantObs (spatialTorus3D (2 * (2 * n))) f →
    Real.exp (-a * M) ≤ r → doobMarkovOp E f = r • f →
    (∫ U, f U ∂groundStateMeasure E) = 0 →
    let ε := 22 * Real.log β / β
    let B := badPlaquetteDensitySet
      (Finset.univ : Finset (spatialTorus3D (2 * (2 * n))).Plaq) ε (1/2)
    let hB := measurableSet_badPlaquetteDensitySet
      (Finset.univ : Finset (spatialTorus3D (2 * (2 * n))).Plaq) ε (1/2)
    γ * l2NormSq (groundStateMeasure E) (mask Bᶜ hB.compl f) ≤ goodPairDissip E k Bᶜ hB.compl f

/-- The common scalar step for transferring a retained-pair coefficient
to the physical second eigenvalue at a rounded positive time. -/
theorem physical_secondEigenval_lt_at_fixedTime_of_band_lower
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    {a a₀ s γ b : ℝ} (ha : 0 < a) (ha₀ : a ≤ a₀) (hs : 0 < s)
    (hγ : 0 < γ) (hβ₀ : 0 ≤ β) (hLoss : b ≤ 1/4)
    (hLower : ∀ (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * n))))) (r : ℝ),
      IsGaugeInvariantObs (spatialTorus3D (2 * (2 * n))) f →
      Real.exp (-a * (γ / (2 * (s+a₀)))) ≤ r → doobMarkovOp E f = r • f →
      (∫ U, f U ∂groundStateMeasure E) = 0 →
      γ * (1 - b) * l2NormSq (groundStateMeasure E) f ≤ doobDissip E ⌈s / a⌉₊ f) :
    physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 1 <
      Real.exp (-a * (γ / (2 * (s + a₀)))) * physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 0 := by
  let T := s + a₀
  let M := γ / (2 * T)
  let k := ⌈s / a⌉₊
  have hT : 0 < T := add_pos hs (ha.trans_le ha₀)
  have hM : 0 ≤ M := div_nonneg hγ.le (by positivity)
  have hk : (k : ℝ) < s / a + 1 := Nat.ceil_lt_add_one (div_pos hs ha).le
  have hLag : a * (k : ℝ) ≤ T := by
    have h := mul_lt_mul_of_pos_left hk ha
    rw [mul_add, mul_one, mul_div_cancel₀ _ ha.ne'] at h
    exact h.le.trans (add_le_add_right ha₀ s)
  refine physical_secondEigenval_lt_of_bandDissipation E hM hβ₀ k hLag ?_
  intro f r hGI hband hEig hMean hNorm
  have hD := hLower f r hGI hband hEig hMean
  rw [hNorm, mul_one] at hD
  have ht : M * T = γ / 2 := by
    dsimp [M]
    field_simp [hT.ne']
  have hUpper : 1 - Real.exp (-M * T) ≤ γ / 2 := by
    have h := Real.add_one_le_exp (-(M * T))
    rw [ht] at h
    rw [neg_mul, ht]
    linarith
  have hMargin := (mul_le_mul_of_nonneg_left (sub_le_sub_left hLoss 1) hγ.le).trans hD
  exact hUpper.trans_lt ((show γ / 2 < γ * (1 - 1 / 4) by linarith).trans_le hMargin)

/-- At a fixed physical lag, coercivity on the original good pairs excludes
the corresponding band of the actual compact physical transfer spectrum.
The loss is the exponentially small weighted exterior for that band. -/
theorem physical_secondEigenval_lt_at_fixedTime_of_originalGoodPair
    {n : ℕ} [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    {a a₀ s γ : ℝ} (hβ : 1 < β) (hstrong : 4*C_chess^3 ≤ β)
    (ha : 0 < a) (ha₀ : a ≤ a₀) (hs : 0 < s) (hγ : 0 < γ) (hβ₀ : 0 ≤ β)
    (hLoss : 6 * (1/2:ℝ)^(n*(2*(2*n))^2) *
      Real.exp (2 * a * (γ / (2 * (s + a₀)))) ≤ 1/4)
    (hGood : OriginalGoodPairLowerOnBand E a (γ / (2 * (s + a₀))) ⌈s / a⌉₊ γ) :
    physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 1 <
      Real.exp (-a * (γ / (2 * (s + a₀)))) * physEigenval (spatialTorus3D (2 * (2 * n))) hβ₀ 0 := by
  refine physical_secondEigenval_lt_at_fixedTime_of_band_lower E ha ha₀ hs hγ hβ₀ hLoss ?_
  intro f r hGI hband hEig hMean
  have hlo := doobDissip_ge_of_goodPair_lower_on_physicalBand_log E ⌈s / a⌉₊ hβ hstrong
    a (γ / (2 * (s+a₀))) (d := 1) (fun _ => f) (fun _ => r) (fun _ => 1)
    (fun _ => hEig) (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun _ => hband) hγ.le
  simp only [Fin.sum_univ_one, one_smul] at hlo
  exact hlo (hGood f r hGI hband hEig hMean)

/-- On sufficiently large tori with coupling at most the side and
one-loop spacing, the explicit localization loss in the fixed-time
physical gap criterion is automatic. -/
theorem eventually_physical_secondEigenval_lt_at_fixedTime_of_af_originalGoodPair
    {Λ a₀ s γ : ℝ} (hΛ : 0 < Λ) (ha₀ : 0 < a₀) (hs : 0 < s) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero (2*n)] [NeZero (2*(2*n))] (β : ℝ) (hβ₀ : 0 ≤ β),
        1 < β → 4*C_chess^3 ≤ β → β ≤ ((2*(2*n) : ℕ) : ℝ) →
        ∀ E : PrincipalEigenpair (spatialTorus3D (2*(2*n))) β,
          let a := afSpacing Λ β
          let M := γ / (2 * (s + a₀))
          a ≤ a₀ → OriginalGoodPairLowerOnBand E a M ⌈s / a⌉₊ γ →
          physEigenval (spatialTorus3D (2*(2*n))) hβ₀ 1 <
            Real.exp (-a * M) * physEigenval (spatialTorus3D (2*(2*n))) hβ₀ 0 := by
  let M := γ / (2 * (s + a₀))
  let ρ := 1 / (2*a₀)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  filter_upwards [eventually_weightedExteriorCoefficient_le_spacing_tolerance_sq hΛ hM hρ]
    with n hn
  intro _ _ β hβ₀ hβ hstrong hside E a M' ha hGood
  have hspacing : 0 < a := afSpacing_pos hΛ β
  have hTol : ρ * a ≤ 1 / 2 := by
    calc
      _ ≤ ρ * a₀ := mul_le_mul_of_nonneg_left ha hρ.le
      _ = _ := by dsimp [ρ]; field_simp [ha₀.ne']
  have hTolSq : (ρ * a)^2 ≤ 1 / 4 := by
    calc
      _ ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (mul_nonneg hρ.le hspacing.le) hTol 2
      _ = _ := by norm_num
  exact physical_secondEigenval_lt_at_fixedTime_of_originalGoodPair E hβ hstrong hspacing
    ha hs hγ hβ₀ ((hn β hβ₀ hside).trans hTolSq) hGood

#print axioms eventually_physical_secondEigenval_lt_at_fixedTime_of_af_originalGoodPair
#print axioms physical_secondEigenval_lt_at_fixedTime_of_originalGoodPair
#print axioms physEigenvec_goodEndpointNormSq
#print axioms goodPairLowerOnBand_of_cellGraph_and_escape
#print axioms goodPairLowerOnBand_of_finite_volume_cells
#print axioms physical_secondEigenval_lt_of_cellGraph_of_badMass
#print axioms physical_secondEigenval_lt_of_cellGraph
#print axioms physical_secondEigenval_lt_of_paths_on_goodDensity
#print axioms goodDensity_centeringLoss_tendsto_zero
#print axioms physical_secondEigenval_lt_at_fixedTime_of_goodPair

end
end MathIR.YM.SU2WilsonPhysicalBandExclusion

#print axioms MathIR.YM.SU2WilsonPhysicalBandExclusion.physical_secondEigenval_lt_of_orbit_paths_on_goodDensity
