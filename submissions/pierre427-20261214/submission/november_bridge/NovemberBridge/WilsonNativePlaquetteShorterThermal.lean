import NovemberBridge.WilsonMarkedShorterPeriod
import MathIR.YM.SU2PeriodicGlueballVisibleWeight

/-!
# Shorter Wilson thermal budget for the native spatial plaquette

A real single-slice multiplication mark has symmetric squared matrix
elements. Its two-arm reflected weight is bounded by its squared mark on
the shorter periodic cycle. We keep the physical partition of the original
cycle in the denominator.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonNativePlaquetteShorterThermal

open ReflectedSlabTransferTrace WilsonThermalTransitionWindow WilsonMarkedShorterPeriod
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.SU2PeriodicGlueballVacuumWindow
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2PeriodicGlueballCanonicalMoments
open MathIR.YM.WilsonTimeMomentCertificate
open MathIR.Bridge.CompactGroupOSInstantiation

set_option maxHeartbeats 800000 in
/-- The two arms of a self-adjoint mark can be put on the incoming arm
without losing their total length. The square retains the marked rows. -/
theorem numer_le_endpoint_of_symmetric {ι : Type*} [DecidableEq ι]
    (D : SpectralPairData ι) (hsym : ∀ i j, D.c i j = D.c j i)
    {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    D.numer p q ≤ D.numer (p + q) 0 := by
  let X (a b : ℕ) (ij : ι × ι) := D.ρ ij.1 ^ a * (D.ρ ij.2 ^ b * D.c ij.1 ij.2)
  have hpos (a b : ℕ) : 0 ≤ X a b :=
    fun ij => mul_nonneg (D.pow_nonneg' _ _) (mul_nonneg (D.pow_nonneg' _ _) (D.c_nonneg _ _))
  have hsum {a : ℕ} (ha : 2 ≤ a) (b : ℕ) : Summable (X a b) := by
    apply (summable_prod_of_nonneg (hpos a b)).mpr
    refine ⟨?_, ?_⟩
    · intro i
      change Summable (fun j => D.ρ i^a * (D.ρ j^b * D.c i j))
      exact (D.summable_row_pow b i).mul_left (D.ρ i^a)
    have heq : (fun i => ∑' j, X a b (i, j)) = (fun i => D.ρ i^a * D.inner b i) := by
      funext i
      change (∑' j, D.ρ i^a * (D.ρ j^b * D.c i j)) = D.ρ i^a * ∑' j, D.ρ j^b * D.c i j
      rw [tsum_mul_left]
    rw [heq]
    exact ((D.summable_pow ha).mul_right D.B).of_nonneg_of_le
      (fun i => mul_nonneg (D.pow_nonneg' i _) (D.inner_nonneg b i))
      (fun i => mul_le_mul_of_nonneg_left (D.inner_le b i) (D.pow_nonneg' i _))
  have hnum {a : ℕ} (ha : 2 ≤ a) (b : ℕ) : (∑' ij, X a b ij) = D.numer a b := by
    rw [(hsum ha b).tsum_prod]
    unfold SpectralPairData.numer SpectralPairData.inner
    apply tsum_congr
    intro i
    change (∑' j, D.ρ i^a * (D.ρ j^b * D.c i j)) = D.ρ i^a * ∑' j, D.ρ j^b * D.c i j
    rw [tsum_mul_left]
  let e := Equiv.prodComm ι ι
  have hswap (a b : ℕ) : (∑' ij, X a b (e ij)) = ∑' ij, X a b ij := e.tsum_eq _
  have hswapSum {a : ℕ} (ha : 2 ≤ a) (b : ℕ) : Summable (fun ij => X a b (e ij)) :=
    (hsum ha b).comp_injective e.injective
  have hn : 2 ≤ p + q := by omega
  have hle (ij : ι × ι) :
      X p q ij + X p q (e ij) ≤ X (p + q) 0 ij + X (p + q) 0 (e ij) := by
    rcases ij with ⟨i,j⟩
    have hD : 0 ≤ D.c i j := D.c_nonneg i j
    have hm : 0 ≤ (D.ρ i^p - D.ρ j^p) * (D.ρ i^q - D.ρ j^q) := by
      rcases le_total (D.ρ i) (D.ρ j) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (pow_le_pow_left₀ (D.ρ_nonneg i) h p))
          (sub_nonpos.mpr (pow_le_pow_left₀ (D.ρ_nonneg i) h q))
      · exact mul_nonneg
          (sub_nonneg.mpr (pow_le_pow_left₀ (D.ρ_nonneg j) h p))
          (sub_nonneg.mpr (pow_le_pow_left₀ (D.ρ_nonneg j) h q))
    dsimp [X, e]
    rw [hsym j i]
    simp only [pow_add, pow_zero, one_mul]
    linarith [mul_nonneg hm hD]
  have h := ((hsum hp q).add (hswapSum hp q)).tsum_le_tsum hle
    ((hsum hn 0).add (hswapSum hn 0))
  rw [(hsum hp q).tsum_add (hswapSum hp q),
    (hsum hn 0).tsum_add (hswapSum hn 0), hswap, hswap, hnum hp, hnum hn] at h
  linarith

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)

private theorem singleSliceNormCoef_eq
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hf : IsGaugeInvariantObs (NovSpatialTorus l) f)
    (i j : physPosIdx (NovSpatialTorus l) hβ) :
    normCoef l hβ (singleSliceToSlabMark f) (singleSliceToSlabMark_gaugeInvariant f hf) i j =
      sliceMulWeights (NovSpatialTorus l) hβ f hf j i := by
  unfold normCoef sliceMulWeights
  simp only [mul_zero, pow_zero, div_one]
  have hM : slabMarkPhysOp (NovSpatialTorus l) β (singleSliceToSlabMark f)
      (singleSliceToSlabMark_gaugeInvariant f hf) (physEigenvec (NovSpatialTorus l) hβ i.1) =
        sliceMulPhysOp (NovSpatialTorus l) f hf (physEigenvec (NovSpatialTorus l) hβ i.1) := by
    apply Subtype.ext
    rw [slabMarkPhysOp_apply_coe, slabMarkOpL2_singleSliceToSlabMark]
    rfl
  rw [hM]

private theorem normPartition_eq_Zth (R : ℕ) :
    normPartition l hβ R =
      Zth (physExcitationEnergy (NovSpatialTorus l) hβ
        (canonicalPrincipalEigenpair (NovSpatialTorus l) β)) (R : ℝ) := by
  unfold normPartition Zth
  apply tsum_congr
  intro i
  rw [← transferValue_pow, transferValue_eq_ratio, normEig, (physEigenval_zero_eq_r0 _ hβ _).1]

private theorem singleSliceEndpoint_eq_perNum
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hf : IsGaugeInvariantObs (NovSpatialTorus l) f) (R : ℕ) :
    (unitCapSpecData l hβ (singleSliceToSlabMark f) (singleSliceToSlabMark_gaugeInvariant f hf)).numer R 0 =
      perNum (physExcitationEnergy (NovSpatialTorus l) hβ
        (canonicalPrincipalEigenpair (NovSpatialTorus l) β))
        (sliceMulWeights (NovSpatialTorus l) hβ f hf) (R : ℝ) 0 := by
  unfold SpectralPairData.numer perNum SpectralPairData.inner MathIR.YM.BridgeTwoMarkedThermalToVacuum.inner
  simp only [sub_zero, zero_mul, neg_zero, Real.exp_zero, one_mul, pow_zero]
  apply tsum_congr
  intro i
  change normEig l hβ i^R * (∑' j, normCoef l hβ (singleSliceToSlabMark f) _ i j) = _
  simp_rw [singleSliceNormCoef_eq l hβ f hf]
  rw [← transferValue_pow, transferValue_eq_ratio, normEig, (physEigenval_zero_eq_r0 _ hβ _).1]

/-- The original long-period normalization of the shortened cycle is
controlled by the same slice mark's actual one-point second moment at the
shorter time period, on the original spatial torus and coupling. -/
theorem singleSlice_shorter_le_periodicSquare
    (hl : 3 ≤ l.val) (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hf : IsGaugeInvariantObs (NovSpatialTorus l) f) {p d : ℕ} (hp : 2 ≤ p) :
    let F := singleSliceToSlabMark f
    let R := p + d
    letI : NeZero R := ⟨by omega⟩
    (unitCapSpecData l hβ F (singleSliceToSlabMark_gaugeInvariant f hf)).numer p d /
      normPartition l hβ l.val ≤
      normPartition l hβ R / normPartition l hβ l.val *
        periodicObservation (NovSpatialTorus l) β f R 0 := by
  dsimp only
  let S := NovSpatialTorus l
  let V := canonicalPrincipalEigenpair S β
  let R := p + d
  letI : NeZero R := ⟨by omega⟩
  let F := singleSliceToSlabMark f
  let hF := singleSliceToSlabMark_gaugeInvariant f hf
  let D := unitCapSpecData l hβ F hF
  obtain ⟨μ, hμ, hgap⟩ := exists_physTransferGap l hβ
  have hZ := one_le_normPartition l hβ F hl hF μ hμ.le hgap
  have hsym (i j : physPosIdx S hβ) : D.c i j = D.c j i := by
    change normCoef l hβ F hF i j = normCoef l hβ F hF j i
    rw [singleSliceNormCoef_eq l hβ f hf, singleSliceNormCoef_eq l hβ f hf]
    exact sliceMulWeights_symm S hβ f hf j i
  have hfirst := numer_le_endpoint_of_symmetric D hsym hp d
  obtain ⟨B, hB⟩ := f.bounded'
  have hB0 := (abs_nonneg (f (fun _ => 1))).trans (hB _)
  have hEnd := (markedSeamEndpointKernelIntegral_div_r0_eq_perNum_add_ker S hβ V f hf hB0 hB R
    (by omega)).2.2.1
  rw [← singleSliceEndpoint_eq_perNum l hβ f hf R] at hEnd
  have hzr := physZth_eq_normalized_seamGauge S hβ V R (by omega)
  have hzR : 0 < seamGaugeProjectedCyclicKernelIntegral S β R := by
    have ht : 0 < Zth (physExcitationEnergy S hβ V) (R : ℝ) :=
      zero_lt_one.trans_le hzr.2.2
    rw [hzr.2.1] at ht
    exact (div_pos_iff_of_pos_right (pow_pos V.r0_pos R)).mp ht
  have heq : markedSeamEndpointKernelIntegral S β f R / V.r0^R =
      normPartition l hβ R * periodicObservation S β f R 0 := by
    unfold periodicObservation
    rw [full4DMarkedPeriodicWilsonIntegral_zero_eq_endpoint S β f hf R (by omega),
      full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral,
      normPartition_eq_Zth, hzr.2.1]
    field_simp [V.r0_pos.ne', hzR.ne']
  have h := div_le_div_of_nonneg_right (hfirst.trans (hEnd.trans_eq heq)) (by linarith [hZ] :
    0 ≤ normPartition l hβ l.val)
  simpa only [mul_div_right_comm] using h

/-- The actual native spatial plaquette's finite-volume high-incoming
budget pays only the short-to-long normalized partition ratio. The cap
`1` follows from the plaquette half trace itself. -/
theorem nativePlaquette_thermal_le_low_add_shortPartition
    (hl : 3 ≤ l.val) (x : (NovSpatialTorus l).Site)
    {p d m : ℕ} (hp : 2 ≤ p) (hlen : l.val - d = p + m) (a E : ℝ) :
    let f := spatialPlaqMark l x
    let F := singleSliceToSlabMark f
    let hF := singleSliceToSlabMark_gaugeInvariant f (spatialPlaqMark_gaugeInvariant l x)
    let D := unitCapSpecData l hβ F hF
    D.bss (l.val - d) d / normPartition l hβ l.val ≤
      lowIncoming D (l.val - d) d (Real.exp (-(a * E))) / normPartition l hβ l.val +
        Real.exp (-E * (a * (m : ℝ))) *
          (normPartition l hβ (p + d) / normPartition l hβ l.val) := by
  dsimp only
  let S := NovSpatialTorus l
  let V := canonicalPrincipalEigenpair S β
  let f := spatialPlaqMark l x
  let hf := spatialPlaqMark_gaugeInvariant l x
  let F := singleSliceToSlabMark f
  let hF := singleSliceToSlabMark_gaugeInvariant f hf
  let D := unitCapSpecData l hβ F hF
  let R := p + d
  letI : NeZero R := ⟨by omega⟩
  obtain ⟨μ, hμ, hgap⟩ := exists_physTransferGap l hβ
  have hZ := one_le_normPartition l hβ F hl hF μ hμ.le hgap
  have hZR := (physZth_eq_normalized_seamGauge S hβ V R (by omega)).2.2
  rw [← normPartition_eq_Zth l hβ R] at hZR
  have hobs : periodicObservation S β f R 0 ≤ 1 := by
    have hB (U : SpatialConfig S) : |f U| ≤ (1 : ℝ) :=
      abs_le.mpr (halfReTr_mem_Icc _)
    have h := (markedSeamEndpointKernelIntegral_div_r0_eq_perNum_add_ker S hβ V f hf
      (by norm_num : (0 : ℝ) ≤ 1) hB R (by omega)).2.2.2
    rw [one_pow, one_mul] at h
    have hp0 := pow_pos V.r0_pos R
    unfold periodicObservation
    rw [full4DMarkedPeriodicWilsonIntegral_zero_eq_endpoint S β f hf R (by omega),
      full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral]
    apply (div_le_one _).mpr ((div_le_div_iff_of_pos_right hp0).mp h)
    rw [← full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral]
    exact full4DPeriodicWilsonPartition_pos S β R
  have hshort : D.numer p d / normPartition l hβ l.val ≤
      normPartition l hβ R / normPartition l hβ l.val :=
    (singleSlice_shorter_le_periodicSquare l hβ hl f hf hp).trans
      (mul_le_of_le_one_right (div_nonneg (by linarith [hZR]) (by linarith [hZ])) hobs)
  have h := bss_le_lowIncoming_add_shorter_marked D hp d m (Real.exp_pos (-(a * E))).le
  have hscaled := div_le_div_of_nonneg_right h (by linarith [hZ] :
    0 ≤ normPartition l hβ l.val)
  have he : Real.exp (-(a * E))^m = Real.exp (-E * (a * (m : ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [add_div, mul_div_assoc, he, ← hlen] at hscaled
  exact hscaled.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hshort (Real.exp_pos _).le))

private theorem reflectedMoment_eq_nativeSpatialPlaquettePair
    (x : (NovSpatialTorus l).Site) (t : ℕ) (ht : t < l.val) :
    reflectedMoment l (singleSliceToSlabMark (spatialPlaqMark l x)) β t =
      nativeSpatialPlaquettePair l β x t ht := by
  have h0 : 2 * 0 + t < l.val := by omega
  unfold reflectedMoment nativeSpatialPlaquettePair
  rw [dif_pos h0]
  have hrev : reflectSlabMark (NovSpatialTorus l) (singleSliceToSlabMark (spatialPlaqMark l x)) =
      singleSliceToSlabMark (spatialPlaqMark l x) := rfl
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [hrev, Nat.zero_add]
  rw [novTime3SlabMark_singleSliceToSlabMark l 0 l.pos,
    novTime3SlabMark_singleSliceToSlabMark l t ht]

/-- An identity configuration and a single centre-flipped edge realize
opposite values for this exact native plaquette mark. -/
theorem spatialPlaqMark_realizes_one_and_negOne (hl : 3 ≤ l.val) (x : (NovSpatialTorus l).Site) :
    ∃ u v : SpatialConfig (NovSpatialTorus l),
      spatialPlaqMark l x u = 1 ∧ spatialPlaqMark l x v = -1 := by
  let S := NovSpatialTorus l
  let P : S.Plaq := (x, 0)
  let e := S.p0 P
  let v : SpatialConfig S := fun y => if y = e then su2NegOne else 1
  refine ⟨fun _ => 1, v, ?_, ?_⟩
  · change halfReTr (plaqHolonomy S (fun _ => 1) P) = 1
    simp [plaqHolonomy, halfReTr_one]
  · have h1 : S.p1 P ≠ e := by
      intro h
      exact (by decide : (1 : Fin 3) ≠ 0) (congrArg Prod.snd h)
    have h3 : S.p3 P ≠ e := by
      intro h
      exact (by decide : (1 : Fin 3) ≠ 0) (congrArg Prod.snd h)
    have hn : (1 : Fin l.val) ≠ 0 := by
      intro h
      have hh := congrArg Fin.val h
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hh
      exact (by decide : (1 : ℕ) ≠ 0) hh
    have h2 : S.p2 P ≠ e := by
      intro h
      have hh : x.2.1 + 1 = x.2.1 := congrArg (fun y : S.Edge => y.1.2.1) h
      exact hn (add_left_cancel (hh.trans (add_zero _).symm))
    change halfReTr (plaqHolonomy S v P) = -1
    unfold plaqHolonomy v
    rw [if_pos rfl, if_neg h1, if_neg h2, if_neg h3]
    simpa only [inv_one, mul_one, halfReTr_one] using halfReTr_su2NegOne_mul (1 : SU2Mat)

/-- Width-zero stationary vacuum launch, retaining the original long-cycle
normalization when used in the thermal comparison. -/
theorem singleSlice_vacuumDiff_eq_stationary
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hf : IsGaugeInvariantObs (NovSpatialTorus l) f) (k s : ℕ) (hk : 0 < k) :
    let S := NovSpatialTorus l
    let V := canonicalPrincipalEigenpair S β
    let D := unitCapSpecData l hβ (singleSliceToSlabMark f) (singleSliceToSlabMark_gaugeInvariant f hf)
    D.b0s k - D.b0s (k+s) =
      l2Inner (groundStateMeasure V) f ((doobMarkovOp V)^[k] f) -
        l2Inner (groundStateMeasure V) f ((doobMarkovOp V)^[k+s] f) := by
  dsimp only
  let S := NovSpatialTorus l
  let V := canonicalPrincipalEigenpair S β
  let F := singleSliceToSlabMark f
  let hF := singleSliceToSlabMark_gaugeInvariant f hf
  let D := unitCapSpecData l hβ F hF
  have hcol (t : ℕ) (ht : 0 < t) : D.c D.i₀ D.i₀ + D.b0s t =
      l2Inner (groundStateMeasure V) f ((doobMarkovOp V)^[t] f) := by
    have hsplit : D.inner t D.i₀ = D.c D.i₀ D.i₀ + D.b0s t := by
      unfold SpectralPairData.inner SpectralPairData.b0s
      rw [(D.summable_row_pow t D.i₀).tsum_eq_add_tsum_ite D.i₀, D.ρ_i₀, one_pow, one_mul]
    rw [← hsplit, ← canonCorr_groundState_eq_doob,
      canonical_moment_eq_physical_vacuum_column S hβ V f hf t ht]
    unfold SpectralPairData.inner vac MathIR.YM.BridgeTwoMarkedThermalToVacuum.inner
    apply tsum_congr
    intro i
    change normEig l hβ i^t * normCoef l hβ F hF (topIdx l hβ) i = _
    rw [← transferValue_pow, transferValue_eq_ratio, normEig, (physEigenval_zero_eq_r0 _ hβ _).1,
      singleSliceNormCoef_eq l hβ f hf]
    rfl
  linarith [hcol k hk, hcol (k+s) (by omega)]

/-- The signed first difference of the literal native plaquette pair has
the stationary launch difference plus a low incoming and a short-cycle
pressure term. All contributions use the original long normalization. -/
theorem nativeSpatialPlaquettePair_firstDiff_le_stationary_add_shortPartition
    (hl : 3 ≤ l.val) (x : (NovSpatialTorus l).Site) {p d m k s : ℕ}
    (hp : 2 ≤ p) (hd : 0 < d) (hdk : d ≤ k) (hlen : l.val - d = p + m)
    (hfit : k + s + 2 ≤ l.val) (a E : ℝ) :
    let S := NovSpatialTorus l
    let V := canonicalPrincipalEigenpair S β
    let f := spatialPlaqMark l x
    let F := singleSliceToSlabMark f
    let hF := singleSliceToSlabMark_gaugeInvariant f (spatialPlaqMark_gaugeInvariant l x)
    let D := unitCapSpecData l hβ F hF
    let Z := normPartition l hβ l.val
    nativeSpatialPlaquettePair l β x k (by omega) -
      nativeSpatialPlaquettePair l β x (k+s) (by omega) ≤
      (l2Inner (groundStateMeasure V) f ((doobMarkovOp V)^[k] f) -
        l2Inner (groundStateMeasure V) f ((doobMarkovOp V)^[k+s] f)) / Z +
      ((s : ℝ) / (((k-d : ℕ) : ℝ) + 1)) *
        (lowIncoming D (l.val-d) d (Real.exp (-(a*E))) / Z +
          Real.exp (-E * (a * (m : ℝ))) * (normPartition l hβ (p+d) / Z)) := by
  dsimp only
  let f := spatialPlaqMark l x
  let F := singleSliceToSlabMark f
  let hf := spatialPlaqMark_gaugeInvariant l x
  let hF := singleSliceToSlabMark_gaugeInvariant f hf
  have h := reflectedMoment_firstDiff_le_vac_add_thermal l hβ F hl hF (a := d) (k := k) (s := s)
    hd hdk (by simpa only [mul_zero, zero_add] using hfit)
  dsimp only at h
  rw [reflectedMoment_eq_nativeSpatialPlaquettePair l x k (by omega),
    reflectedMoment_eq_nativeSpatialPlaquettePair l x (k+s) (by omega),
    add_div, mul_div_assoc, singleSlice_vacuumDiff_eq_stationary l hβ f hf k s (by omega)] at h
  simp only [mul_zero, Nat.sub_zero] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (nativePlaquette_thermal_le_low_add_shortPartition l hβ hl x hp hlen a E) (by positivity)))

/-- A bound on the growth of the normalized short-to-long partition ratio
strictly below the energy cutoff gives exponential period suppression of
the high-incoming charge. The hypothesis may be checked on the mesh family
with the spatial slice, coupling and removed physical time matched. -/
theorem highIncoming_pressure_le_exp {P γ E t : ℝ}
    (hP : P ≤ Real.exp (γ * t)) :
    Real.exp (-E * t) * P ≤ Real.exp (-(E - γ) * t) := by
  calc
    _ ≤ Real.exp (-E * t) * Real.exp (γ * t) :=
      mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end NovemberBridge.WilsonNativePlaquetteShorterThermal

#print axioms NovemberBridge.WilsonNativePlaquetteShorterThermal.numer_le_endpoint_of_symmetric
#print axioms NovemberBridge.WilsonNativePlaquetteShorterThermal.singleSlice_shorter_le_periodicSquare

#print axioms NovemberBridge.WilsonNativePlaquetteShorterThermal.nativePlaquette_thermal_le_low_add_shortPartition

#print axioms NovemberBridge.WilsonNativePlaquetteShorterThermal.nativeSpatialPlaquettePair_firstDiff_le_stationary_add_shortPartition

#print axioms NovemberBridge.WilsonNativePlaquetteShorterThermal.spatialPlaqMark_realizes_one_and_negOne
