import MathIR.YM.SU2WilsonClassDensityCrossing
import MathIR.YM.SU2WilsonLowEnergyExteriorChessboard
import MathIR.YM.SU2WilsonLagGoodLocalization

/-!
# Weighted Wilson spatial class defect bounds

The actual pair restriction controls the stationary transfer on states
supported by a simultaneous defect event. This gives a weighted density
estimate on the inverse range of the same stationary transfer.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology
open MathIR.YM.SU2WilsonClassDensityCrossing (spatialClassGoodSet_subset_originalGood)
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.ResamplingTransferComparator (doobMarkovOp_sq_le_inner)
open MathIR.YM.SU2BlockedChessboardDyadicLink (twoSlice_trace_quadratic_le_of_tail restrictedWilsonSymmKernel)
open MathIR.YM.SU2LowEnergyBadExteriorNonconcentration (IsLowEnergyRange)
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.SU2WilsonBadExteriorEscape (indObs indObs_apply)
open MathIR.YM.SU2WilsonStationaryClassDensity
open MathIR.YM.SU2WilsonLowEnergyExteriorChessboard
open MathIR.YM.SU2WilsonGoodEndpointLocalization (mask mask_normSq goodPairDissip
  doobDissip_ge_of_goodPair_lower_sharp)
open MathIR.YM.SU2WilsonLagGoodLocalization (doobDissip_ge_of_mask_lower_and_badMass)
open MathIR.YM.SU2WilsonNestedBlockingInstantiation (doobDissip)

namespace MathIR.YM.SU2WilsonWeightedClassDensity

noncomputable section

variable {m : ℕ} [NeZero (2*m)] [NeZero (2*(2*m))] {β : ℝ}
local notation "L" => (2 * (2 * m))
local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S
local notation "Obs" => BoundedMeasurableObs Cfg

omit [NeZero (2*m)] in
private theorem doob_restricted_quadratic_eq (E : PrincipalEigenpair S β)
    (A : Set Cfg) (hA : MeasurableSet A) (f : Obs) :
    let u := indObs A hA * f
    let φ := E.ψ0 * u
    let K := restrictedWilsonSymmKernel β (A ×ˢ A) (hA.prod hA)
      (fun _ _ => and_comm)
    (1 / E.r0) * l2Inner (sliceHaar S) φ (opK K φ) =
      l2Inner (groundStateMeasure E) u (doobMarkovOp E u) := by
  intro u φ K
  let μ := sliceHaar S
  have hφ (U : Cfg) (h : U ∉ A) : φ U = 0 := by
    change E.ψ0 U * (indObs A hA U * f U) = 0
    simp [indObs_apply, h]
  have hop (U : Cfg) (hU : U ∈ A) :
      opK K φ U = transferOp S β φ U := by
    change (∫ V : Cfg, (A ×ˢ A).indicator (fun _ => (1:ℝ)) (U,V) *
        wilsonTransferKernel S β U V * φ V ∂μ) =
      ∫ V : Cfg, wilsonTransferKernel S β U V * φ V ∂μ
    apply integral_congr_ae (ae_of_all _ fun V => ?_)
    by_cases hV : V ∈ A
    · rw [Set.indicator_of_mem (show (U,V) ∈ A ×ˢ A from ⟨hU,hV⟩), one_mul]
    · rw [hφ V hV, mul_zero, mul_zero]
  have hq : l2Inner μ φ (opK K φ) = l2Inner μ φ (transferOp S β φ) := by
    unfold l2Inner
    apply integral_congr_ae (ae_of_all _ fun U => ?_)
    by_cases hU : U ∈ A
    · rw [hop U hU]
    · rw [hφ U hU, zero_mul, zero_mul]
  rw [hq, ← doobUnitary_inner, ← doobUnitary_intertwines]
  change _ = l2Inner μ φ (E.r0⁻¹ • transferOp S β φ)
  rw [l2Inner_smul_right, one_div]

/-- An even-period bound on a tail of periods controls the squared
stationary transfer norm on the restricted same-class defect region. -/
theorem doobMarkovOp_classAllBad_l2NormSq_le_of_period_tail
    (E : PrincipalEigenpair S β) (hβ : 0 ≤ β) {ε b : ℝ} (hb : 0 ≤ b)
    (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m)) (N : ℕ)
    (hPeriod : ∀ (n : ℕ) [NeZero (2*n)] [NeZero (2*(2*n))], N ≤ n →
      let A := classAllBad o c Q ε
      let B := A ×ˢ A
      tempGaugeExpect L β n (fun U => ∏ j : ZMod (2*n), B.indicator (fun _ => (1 : ℝ))
        (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤
        (b ^ Q.card) ^ (2*n))
    (f : Obs) :
    let A := classAllBad o c Q ε
    let u := indObs A (measurableSet_classAllBad o c Q ε) * f
    l2NormSq (groundStateMeasure E) (doobMarkovOp E u) ≤
      (Real.sqrt b)^Q.card * l2NormSq (groundStateMeasure E) u := by
  intro A u
  let φ := E.ψ0 * u
  have hA : MeasurableSet A := measurableSet_classAllBad o c Q ε
  have h := twoSlice_trace_quadratic_le_of_tail E (pow_nonneg hb Q.card) (A ×ˢ A)
    (hA.prod hA) (fun _ _ => and_comm) N hPeriod φ
  have hq := doob_restricted_quadratic_eq E A hA f
  change (1 / E.r0) * _ = l2Inner (groundStateMeasure E) u (doobMarkovOp E u) at hq
  rw [hq] at h
  rw [← l2Inner_self_eq_l2NormSq, doobUnitary_inner, l2Inner_self_eq_l2NormSq] at h
  have hr : Real.sqrt (b^Q.card) = (Real.sqrt b)^Q.card := by
    induction Q.card with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hb k), ih, pow_succ]
  rw [← l2Inner_self_eq_l2NormSq]
  exact (doobMarkovOp_sq_le_inner hβ E u).trans (hr ▸ h)

/-- The squared stationary transfer norm after restricting to all selected
same-class defects pays the square of the stationary class rate per mark. -/
theorem doobMarkovOp_classAllBad_l2NormSq_le
    (E : PrincipalEigenpair S β) {ε : ℝ} (hβ : 1/30 ≤ β) (hε : 0 < ε)
    (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m)) (f : Obs) :
    let A := classAllBad o c Q ε
    let u := indObs A (measurableSet_classAllBad o c Q ε) * f
    l2NormSq (groundStateMeasure E) (doobMarkovOp E u) ≤
      (stationaryClassRate β ε)^ (2*Q.card) * l2NormSq (groundStateMeasure E) u := by
  let b := C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have h := doobMarkovOp_classAllBad_l2NormSq_le_of_period_tail E (by linarith only [hβ])
    hb o c Q 0 (fun n _ _ _ => tempGaugeExpect_even_classAllBad_pair_le (n := n) hβ hε o c Q) f
  rw [show (stationaryClassRate β ε)^(2*Q.card) = (Real.sqrt b)^Q.card by
    rw [pow_mul, stationaryClassRate, Real.sq_sqrt (Real.sqrt_nonneg b)]]
  exact h

/-- Simultaneous class defects have geometrically small squared mass
for states in the one-step low-energy range. -/
theorem classAllBad_l2Mass_le_of_lowEnergyRange
    (E : PrincipalEigenpair S β) {ε θ : ℝ} (hβ : 1/30 ≤ β) (hε : 0 < ε) (hθ : 0 < θ)
    (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m)) (f : Obs)
    (hf : IsLowEnergyRange E 1 θ f) :
    ∫ U in classAllBad o c Q ε, (f U)^2 ∂groundStateMeasure E ≤
      (stationaryClassRate β ε)^(2*Q.card) / θ^2 * l2NormSq (groundStateMeasure E) f := by
  refine l2Mass_le_of_lowEnergyRange_of_restriction E (pow_nonneg (Real.sqrt_nonneg _) _) hθ
    (classAllBad o c Q ε) (measurableSet_classAllBad o c Q ε) ?_ f hf
  exact doobMarkovOp_classAllBad_l2NormSq_le E hβ hε o c Q

omit [NeZero (2*m)] in
private theorem squaredObsMeasure_real (E : PrincipalEigenpair S β) (f : Obs)
    {A : Set Cfg} (hA : MeasurableSet A) :
    ((groundStateMeasure E).withDensity (fun U => ENNReal.ofReal ((f U)^2))).real A =
      ∫ U in A, (f U)^2 ∂groundStateMeasure E := by
  have hi : IntegrableOn (fun U => (f U)^2) A (groundStateMeasure E) :=
    ((f.pow 2).integrable _).integrableOn
  have h₀ : 0 ≤ᵐ[(groundStateMeasure E).restrict A] (fun U => (f U)^2) :=
    ae_of_all _ fun U => sq_nonneg _
  rw [Measure.real_def, withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hi h₀,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae h₀)]

private theorem classBadCount_l2Mass_le_of_tag_bound
    (E : PrincipalEigenpair S β) {ε θ u : ℝ}
    (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m)) (k : ℕ) (f : Obs)
    (hMass : ∀ q : Finset (SpatialClassIdx m),
      ∫ U in classAllBad o c q ε, (f U)^2 ∂groundStateMeasure E ≤
        u^q.card / θ^2 * l2NormSq (groundStateMeasure E) f) :
    ∫ U in classBadCountSet o c Q ε k, (f U)^2 ∂groundStateMeasure E ≤
      (Q.card.choose k : ℝ) * (u^k / θ^2) * l2NormSq (groundStateMeasure E) f := by
  let π := groundStateMeasure E
  let μ := π.withDensity (fun U => ENNReal.ofReal ((f U)^2))
  let B := classBadCountSet o c Q ε k
  let A (q : Finset (SpatialClassIdx m)) := classAllBad o c q ε
  let d := u^k / θ^2 * l2NormSq π f
  have hB : MeasurableSet B := measurableSet_classBadCountSet o c Q ε k
  have hEq : B = ⋃ q ∈ Q.powersetCard k, A q := classBadCountSet_eq_biUnion o c Q ε k
  calc
    _ = μ.real B := (squaredObsMeasure_real E f hB).symm
    _ ≤ ∑ q ∈ Q.powersetCard k, μ.real (A q) := by
      rw [hEq]
      exact measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ Q.powersetCard k, d := by
      refine Finset.sum_le_sum fun q hq => ?_
      rw [squaredObsMeasure_real E f (measurableSet_classAllBad o c q ε)]
      simpa only [d, (Finset.mem_powersetCard.mp hq).2] using
        hMass q
    _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; unfold d; ring

/-- A weighted binomial bound for the defect count on the stationary
inverse-transfer range. -/
theorem classBadCount_l2Mass_le_of_lowEnergyRange
    (E : PrincipalEigenpair S β) {ε θ : ℝ} (hβ : 1/30 ≤ β) (hε : 0 < ε) (hθ : 0 < θ)
    (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m)) (k : ℕ) (f : Obs)
    (hf : IsLowEnergyRange E 1 θ f) :
    ∫ U in classBadCountSet o c Q ε k, (f U)^2 ∂groundStateMeasure E ≤
      (Q.card.choose k : ℝ) * ((stationaryClassRate β ε)^(2*k) / θ^2) *
        l2NormSq (groundStateMeasure E) f := by
  rw [pow_mul]
  exact classBadCount_l2Mass_le_of_tag_bound E o c Q k f fun q => by
    simpa only [pow_mul] using classAllBad_l2Mass_le_of_lowEnergyRange E hβ hε hθ o c q f hf

/-- The six-class count estimate uses any nonnegative per-mark
upper coefficient for the squared mass on simultaneous defects. -/
theorem spatialClassGood_compl_l2Mass_le_of_tag_bound
    (E : PrincipalEigenpair S β) {ε θ u : ℝ} (hu : 0 ≤ u)
    (k d : ℕ) (hsize : L^2 * (2*m) ≤ d*k) (hrate : (2:ℝ)^d * u ≤ 1/2)
    (f : Obs) (hMass : ∀ (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m)),
      ∫ U in classAllBad o c Q ε, (f U)^2 ∂groundStateMeasure E ≤
        u^Q.card / θ^2 * l2NormSq (groundStateMeasure E) f) :
    ∫ U in (spatialClassGoodSet (m := m) ε k)ᶜ, (f U)^2 ∂groundStateMeasure E ≤
      6 * ((1/2:ℝ)^k / θ^2) * l2NormSq (groundStateMeasure E) f := by
  let π := groundStateMeasure E
  let μ := π.withDensity (fun U => ENNReal.ofReal ((f U)^2))
  let B (c : Fin 3 × Fin 2) := classBadCountSet c.1 c.2 (Finset.univ : Finset (SpatialClassIdx m)) ε k
  have hB (c : Fin 3 × Fin 2) : MeasurableSet (B c) := measurableSet_classBadCountSet _ _ _ _ _
  rw [← squaredObsMeasure_real E f (measurableSet_spatialClassGoodSet (m := m) ε k).compl,
    spatialClassGoodSet, compl_compl]
  change μ.real (⋃ c, B c) ≤ _
  refine (measureReal_iUnion_fintype_le B).trans ?_
  have hcard : (Finset.univ : Finset (SpatialClassIdx m)).card ≤ d*k := by
    rwa [Finset.card_univ, spatialClassIdx_card]
  have hcount : ((Finset.univ : Finset (SpatialClassIdx m)).card.choose k : ℝ) *
      u^k ≤ (1/2:ℝ)^k := by
    have hch : ((Finset.univ : Finset (SpatialClassIdx m)).card.choose k : ℝ) ≤ (2:ℝ)^(d*k) := by
      refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) hcard)
      exact_mod_cast Nat.choose_le_two_pow _ _
    calc
      _ ≤ (2:ℝ)^(d*k) * u^k := mul_le_mul_of_nonneg_right hch (pow_nonneg hu _)
      _ = ((2:ℝ)^d * u)^k := by rw [mul_pow, pow_mul _ d]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hrate k
  calc
    _ ≤ ∑ _c : Fin 3 × Fin 2, ((1/2:ℝ)^k / θ^2) * l2NormSq π f := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [squaredObsMeasure_real E f (hB c)]
      refine (classBadCount_l2Mass_le_of_tag_bound E c.1 c.2 _ k f (hMass c.1 c.2)).trans ?_
      rw [← mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcount (sq_nonneg _))
        (l2NormSq_nonneg π f)
    _ = _ := by simp [π, Fintype.card_prod, nsmul_eq_mul, mul_assoc]

/-- The full six-class exterior has small stationary squared mass in the
norm-controlled inverse range. The counting cost is charged per bad tag. -/
theorem spatialClassGood_compl_l2Mass_le_of_lowEnergyRange
    (E : PrincipalEigenpair S β) {ε θ : ℝ} (hβ : 1/30 ≤ β) (hε : 0 < ε) (hθ : 0 < θ)
    (k d : ℕ) (hsize : L^2 * (2*m) ≤ d*k)
    (hrate : (2:ℝ)^d * (stationaryClassRate β ε)^2 ≤ 1/2)
    (f : Obs) (hf : IsLowEnergyRange E 1 θ f) :
    ∫ U in (spatialClassGoodSet (m := m) ε k)ᶜ, (f U)^2 ∂groundStateMeasure E ≤
      6 * ((1/2:ℝ)^k / θ^2) * l2NormSq (groundStateMeasure E) f :=
  spatialClassGood_compl_l2Mass_le_of_tag_bound E (sq_nonneg _) k d hsize hrate f
    (fun o c Q => by
      simpa only [pow_mul] using classAllBad_l2Mass_le_of_lowEnergyRange E hβ hε hθ o c Q f hf)

/-- The six-class count bound gives the same mass estimate on the
original all-plaquette half-density exterior for an orthogonal transfer
packet. The caller supplies a native one-step bound on each class mask. -/
theorem originalGood_compl_l2Mass_le_on_physicalBand_of_class_restriction
    (E : PrincipalEigenpair S β) {ε u : ℝ} (hu : 0 ≤ u) (hrate : 4*u ≤ 1/2)
    (a M : ℝ) {d : ℕ} (e : Fin d → Obs) (r c : Fin d → ℝ)
    (heig : ∀ i, doobMarkovOp E (e i) = r i • e i)
    (hortho : ∀ i j, i ≠ j → l2Inner (groundStateMeasure E) (e i) (e j) = 0)
    (hband : ∀ i, Real.exp (-a * M) ≤ r i)
    (hRestrict : ∀ (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m)) (g : Obs),
      let v := indObs (classAllBad o c Q ε) (measurableSet_classAllBad o c Q ε) * g
      l2NormSq (groundStateMeasure E) (doobMarkovOp E v) ≤
        u^Q.card * l2NormSq (groundStateMeasure E) v) :
    let f : Obs := ∑ i, c i • e i
    ∫ U in badPlaquetteDensitySet Finset.univ ε (1/2), (f U)^2 ∂groundStateMeasure E ≤
      6 * (1/2:ℝ)^(m*L^2) * Real.exp (2*a*M) * l2NormSq (groundStateMeasure E) f := by
  intro f
  let θ := Real.exp (-a*M)
  let k := m*L^2
  have hsize : L^2 * (2*m) ≤ 2*k := by dsimp [k]; rw [show L^2 * (2*m) = 2*(m*L^2) by ring]
  have hf : IsLowEnergyRange E 1 θ f :=
    isLowEnergyRange_eigenSum E (Real.exp_pos (-a*M)) e r c heig hortho hband
  have hAll := spatialClassGood_compl_l2Mass_le_of_tag_bound E hu k 2 hsize
    (by simpa only [show (2:ℝ)^2 = 4 by norm_num] using hrate) f (fun o c Q =>
      l2Mass_le_of_lowEnergyRange_of_restriction E (pow_nonneg hu _) (Real.exp_pos _)
        (classAllBad o c Q ε) (measurableSet_classAllBad o c Q ε) (hRestrict o c Q) f hf)
  have hsub : badPlaquetteDensitySet Finset.univ ε (1/2) ⊆ (spatialClassGoodSet (m := m) ε k)ᶜ := by
    have hinc := Set.compl_subset_compl.mpr (spatialClassGoodSet_subset_originalGood (m := m) (ε := ε))
    rwa [compl_compl] at hinc
  have hmass :
      (∫ U in badPlaquetteDensitySet Finset.univ ε (1/2), (f U)^2 ∂groundStateMeasure E) ≤
        ∫ U in (spatialClassGoodSet (m := m) ε k)ᶜ, (f U)^2 ∂groundStateMeasure E :=
    setIntegral_mono_set ((f.pow 2).integrable _).integrableOn
      (ae_of_all _ fun U => sq_nonneg (f U)) (ae_of_all _ fun _ hU => hsub hU)
  refine hmass.trans (hAll.trans_eq ?_)
  have heq : θ^2 = Real.exp (-(2*a*M)) := by
    dsimp [θ]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [heq, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  ring

/-- The actual original half-density exterior has exponentially small
weighted mass for every finite packet in the physical transfer band. -/
theorem originalGood_compl_l2Mass_le_on_physicalBand_log
    (E : PrincipalEigenpair S β) (hβ : 1 < β) (hstrong : 4*C_chess^3 ≤ β)
    (a M : ℝ) {d : ℕ} (e : Fin d → Obs) (r c : Fin d → ℝ)
    (heig : ∀ i, doobMarkovOp E (e i) = r i • e i)
    (hortho : ∀ i j, i ≠ j → l2Inner (groundStateMeasure E) (e i) (e j) = 0)
    (hband : ∀ i, Real.exp (-a * M) ≤ r i) :
    let ε := 22 * Real.log β / β
    let f : Obs := ∑ i, c i • e i
    ∫ U in badPlaquetteDensitySet Finset.univ ε (1/2), (f U)^2 ∂groundStateMeasure E ≤
      6 * (1/2:ℝ)^(m*L^2) * Real.exp (2*a*M) * l2NormSq (groundStateMeasure E) f := by
  intro ε
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hε : 0 < ε := div_pos (mul_pos (by norm_num) (Real.log_pos hβ)) hβ₀
  have hrate : 4 * (stationaryClassRate β ε)^2 ≤ 1/2 := by
    have hs : C_chess^3 / β ≤ 1/4 := by
      apply (div_le_iff₀ hβ₀).mpr
      linarith only [hstrong]
    rw [stationaryClassRate_log hβ₀]
    have hsq := pow_le_pow_left₀ (div_nonneg (pow_nonneg C_chess_pos.le _) hβ₀.le) hs 2
    linarith only [hsq]
  exact originalGood_compl_l2Mass_le_on_physicalBand_of_class_restriction E (sq_nonneg _) hrate
    a M e r c heig hortho hband (fun o c Q g => by
      simpa only [pow_mul] using doobMarkovOp_classAllBad_l2NormSq_le E (by linarith) hε o c Q g)

/-- A lower bound on the original pair energy restricted to good endpoints
transfers to the physical band with the weighted class-density loss. -/
theorem doobDissip_ge_of_goodPair_lower_on_physicalBand_log
    (E : PrincipalEigenpair S β) (k : ℕ) (hβ : 1 < β) (hstrong : 4*C_chess^3 ≤ β)
    (a M : ℝ) {d : ℕ} (e : Fin d → Obs) (r c : Fin d → ℝ)
    (heig : ∀ i, doobMarkovOp E (e i) = r i • e i)
    (hortho : ∀ i j, i ≠ j → l2Inner (groundStateMeasure E) (e i) (e j) = 0)
    (hband : ∀ i, Real.exp (-a * M) ≤ r i) {γ : ℝ} (hγ : 0 ≤ γ) :
    let f : Obs := ∑ i, c i • e i
    let B := badPlaquetteDensitySet (Finset.univ : Finset (spatialTorus3D L).Plaq) (22 * Real.log β / β) (1/2)
    let hB := measurableSet_badPlaquetteDensitySet (Finset.univ : Finset (spatialTorus3D L).Plaq)
      (22 * Real.log β / β) (1/2)
    let b := 6 * (1/2:ℝ)^(m*L^2) * Real.exp (2*a*M)
    γ * l2NormSq (groundStateMeasure E) (mask Bᶜ hB.compl f) ≤
      goodPairDissip E k Bᶜ hB.compl f →
    γ * (1 - b) * l2NormSq (groundStateMeasure E) f ≤ doobDissip E k f := by
  intro f B hB b hgood
  have hbad : ∫ U in B, (f U)^2 ∂groundStateMeasure E ≤
      b * l2NormSq (groundStateMeasure E) f :=
    originalGood_compl_l2Mass_le_on_physicalBand_log E hβ hstrong a M e r c heig hortho hband
  rw [← mask_normSq E B hB f] at hbad
  have hcompare := doobDissip_ge_of_goodPair_lower_sharp E k B hB f hgood
  calc
    _ = γ * (l2NormSq (groundStateMeasure E) f - b * l2NormSq (groundStateMeasure E) f) := by
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (sub_le_sub_left hbad _) hγ).trans hcompare

/-- A lower bound for the zero-extended good-region packet also transfers,
with the explicit lag-form correction from its removed squared mass. -/
theorem doobDissip_ge_of_mask_lower_on_physicalBand_log
    (E : PrincipalEigenpair S β) (k : ℕ) (hβ : 1 < β) (hstrong : 4*C_chess^3 ≤ β)
    (a M : ℝ) {d : ℕ} (e : Fin d → Obs) (r c : Fin d → ℝ)
    (heig : ∀ i, doobMarkovOp E (e i) = r i • e i)
    (hortho : ∀ i j, i ≠ j → l2Inner (groundStateMeasure E) (e i) (e j) = 0)
    (hband : ∀ i, Real.exp (-a * M) ≤ r i) {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hbudget : 6 * (1/2:ℝ)^(m*L^2) * Real.exp (2*a*M) ≤ δ^2) :
    let f : Obs := ∑ i, c i • e i
    let B := badPlaquetteDensitySet (Finset.univ : Finset (spatialTorus3D L).Plaq) (22 * Real.log β / β) (1/2)
    let hB := measurableSet_badPlaquetteDensitySet (Finset.univ : Finset (spatialTorus3D L).Plaq)
      (22 * Real.log β / β) (1/2)
    γ * l2NormSq (groundStateMeasure E) (mask Bᶜ hB.compl f) ≤
      doobDissip E k (mask Bᶜ hB.compl f) →
    (γ * (1 - δ^2) - 2*δ) * l2NormSq (groundStateMeasure E) f ≤ doobDissip E k f := by
  intro f B hB hcut
  have hbad : ∫ U in B, (f U)^2 ∂groundStateMeasure E ≤
      δ^2 * l2NormSq (groundStateMeasure E) f :=
    (originalGood_compl_l2Mass_le_on_physicalBand_log E hβ hstrong a M e r c heig hortho hband).trans
      (mul_le_mul_of_nonneg_right hbudget (l2NormSq_nonneg _ _))
  apply doobDissip_ge_of_mask_lower_and_badMass E k Bᶜ hB.compl f hδ hγ _ hcut
  simpa only [compl_compl] using hbad

open MathIR.YM.SU2FixedPhysicalBadBlockBudget (afExponent afSpacing afSpacing_eq)

/-- The volume tail absorbs a fixed exponential in the coupling, with a
geometric factor left over uniformly for couplings below the spatial side. -/
theorem eventually_classExterior_mul_exp_le_geometric {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℝ, β ≤ ((2*(2*m) : ℕ) : ℝ) →
      (1/2:ℝ)^(m*(2*(2*m))^2) * Real.exp (t * β) ≤ (1/2:ℝ)^m := by
  have hpow : Tendsto (fun m : ℕ => (1/2:ℝ)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hstep : ∀ᶠ m : ℕ in atTop,
      (1/2:ℝ)^m * Real.exp (4 * t) < 1/2 := by
    have ht := hpow.mul_const (Real.exp (4 * t))
    simp only [zero_mul] at ht
    exact (tendsto_order.mp ht).2 _ (by norm_num)
  filter_upwards [hstep] with m hm β hLβ
  have hside : ((2*(2*m) : ℕ) : ℝ) = 4 * (m : ℝ) := by push_cast; ring
  have hsize : m ≤ (2*(2*m))^2 := by
    rw [pow_two]
    by_cases hm₀ : m = 0
    · simp [hm₀]
    · exact (show m ≤ 2*(2*m) by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hβexp : Real.exp (t * β) ≤ (Real.exp (4 * t))^m := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [hside] at hLβ
    calc
      _ ≤ t * (4 * (m : ℝ)) := mul_le_mul_of_nonneg_left hLβ (by positivity)
      _ = _ := by ring
  have hbase : (1/2:ℝ)^((2*(2*m))^2) * Real.exp (4 * t) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hsize) (Real.exp_pos _).le).trans hm.le
  calc
    _ ≤ (1/2:ℝ)^(m*(2*(2*m))^2) * (Real.exp (4 * t))^m :=
      mul_le_mul_of_nonneg_left hβexp (by positivity)
    _ = ((1/2:ℝ)^((2*(2*m))^2) * Real.exp (4 * t))^m := by
      rw [mul_pow ((1/2:ℝ)^((2*(2*m))^2)) (Real.exp (4 * t)),
        ← pow_mul, Nat.mul_comm m ((2*(2*m))^2)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase _

/-- Along the repository's one-loop spacing, the weighted exterior coefficient
is smaller than any prescribed multiple of the squared time step, uniformly
for nonnegative couplings at most the spatial side. -/
theorem eventually_weightedExteriorCoefficient_div_afSpacing_sq_lt
    {Λ M η : ℝ} (hΛ : 0 < Λ) (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℝ, 0 ≤ β → β ≤ ((2*(2*m) : ℕ) : ℝ) →
      6 * (1/2:ℝ)^(m*(2*(2*m))^2) * Real.exp (2 * afSpacing Λ β * M) /
        (afSpacing Λ β)^2 < η := by
  have hα : 0 ≤ afExponent := by unfold afExponent; positivity
  have hpow : Tendsto (fun m : ℕ => (1/2:ℝ)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let C := 6 * Real.exp (2 * Λ⁻¹ * M) * Λ^2
  have hsmall : ∀ᶠ m : ℕ in atTop, C * (1/2:ℝ)^m < η := by
    have ht := hpow.const_mul C
    simp only [mul_zero] at ht
    exact (tendsto_order.mp ht).2 _ hη
  filter_upwards [eventually_classExterior_mul_exp_le_geometric
    (show 0 ≤ 2 * afExponent by positivity [hα]), hsmall] with m hm hsmall β hβ hLβ
  have hcoefficient := hm β hLβ
  rw [show (2 * afExponent) * β = 2 * afExponent * β by ring] at hcoefficient
  have ha : afSpacing Λ β ≤ Λ⁻¹ := by
    rw [afSpacing_eq]
    simpa only [mul_one, neg_mul] using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα hβ))) (inv_nonneg.mpr hΛ.le)
  have hweight : Real.exp (2 * afSpacing Λ β * M) ≤ Real.exp (2 * Λ⁻¹ * M) := by
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hM (sub_nonneg.mpr ha)])
  have hinv : ((afSpacing Λ β)^2)⁻¹ = Λ^2 * Real.exp (2 * afExponent * β) := by
    have hone : (afSpacing Λ β)⁻¹ = Λ * Real.exp (afExponent * β) := by
      rw [afSpacing_eq, mul_inv, inv_inv, neg_mul, Real.exp_neg, inv_inv]
    rw [← inv_pow, hone, mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    rw [show afExponent * β + afExponent * β = 2 * afExponent * β by ring]
  rw [div_eq_mul_inv, hinv]
  calc
    _ = 6 * Real.exp (2 * afSpacing Λ β * M) * Λ^2 *
        ((1/2:ℝ)^(m*(2*(2*m))^2) * Real.exp (2 * afExponent * β)) := by ring
    _ ≤ C * (1/2:ℝ)^m := by
      unfold C
      gcongr
    _ < η := hsmall

/-- This form supplies the budget in the lag-form transfer at any positive
target tolerance, with the loss parameter proportional to the physical spacing. -/
theorem eventually_weightedExteriorCoefficient_le_spacing_tolerance_sq
    {Λ M ρ : ℝ} (hΛ : 0 < Λ) (hM : 0 ≤ M) (hρ : 0 < ρ) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℝ, 0 ≤ β → β ≤ ((2*(2*m) : ℕ) : ℝ) →
      6 * (1/2:ℝ)^(m*(2*(2*m))^2) * Real.exp (2 * afSpacing Λ β * M) ≤
        (ρ * afSpacing Λ β)^2 := by
  filter_upwards [eventually_weightedExteriorCoefficient_div_afSpacing_sq_lt hΛ hM
    (sq_pos_of_pos hρ)] with m hm β hβ hside
  have ha := MathIR.YM.SU2FixedPhysicalBadBlockBudget.afSpacing_pos hΛ β
  rw [mul_pow ρ (afSpacing Λ β)]
  exact ((div_lt_iff₀ (sq_pos_of_pos ha)).mp (hm β hβ hside)).le

#print axioms eventually_weightedExteriorCoefficient_le_spacing_tolerance_sq
#print axioms doobDissip_ge_of_goodPair_lower_on_physicalBand_log
#print axioms doobDissip_ge_of_mask_lower_on_physicalBand_log
#print axioms eventually_weightedExteriorCoefficient_div_afSpacing_sq_lt
#print axioms originalGood_compl_l2Mass_le_on_physicalBand_log
#print axioms classBadCount_l2Mass_le_of_lowEnergyRange
#print axioms doobMarkovOp_classAllBad_l2NormSq_le

end
end MathIR.YM.SU2WilsonWeightedClassDensity
