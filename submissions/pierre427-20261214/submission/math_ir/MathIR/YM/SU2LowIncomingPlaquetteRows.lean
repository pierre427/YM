import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathIR.YM.SU2WilsonPhysicalBandExclusion
import MathIR.YM.SU2CenteredPlaquetteHankel

/-!
# Plaquette rows of the low-energy Wilson transfer

The exact physical eigenvector has a stationary Doob representative. Its
plaquette-defect square is estimated under the corresponding squared
eigenfunction weight. Diagonal scalar shifts disappear from the
off-diagonal transition weights used in the signed thermal difference.
-/

set_option autoImplicit false

open MeasureTheory Filter
open scoped RealInnerProductSpace
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2WilsonPhysicalBandExclusion
open MathIR.YM.SU2LowEnergyBadExteriorNonconcentration
open MathIR.YM.SU2WilsonLowEnergyExteriorChessboard
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PeriodicBarePlaquetteTransition
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.WilsonTimeMomentCertificate
open MathIR.YM.SU2PeriodicGlueballVacuumWindow
open MathIR.YM.BridgeTwoMarkedThermalToVacuum

namespace MathIR.YM.SU2LowIncomingPlaquetteRows

noncomputable section

/-- The squared marked vector is computed on the exact Doob representative
of the original Haar-space eigenvector. -/
theorem sliceMulPhysOp_normSq_eq_doob {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (u : physSubspace S)
    (d f : BoundedMeasurableObs (SpatialConfig S)) (hd : IsGaugeInvariantObs S d)
    (hf : obsToL2 S (E.ψ0 * f) = u.1) :
    ‖sliceMulPhysOp S d hd u‖^2 = l2NormSq (groundStateMeasure E) (d*f) := by
  have hm : (sliceMulPhysOp S d hd u).1 = obsToL2 S (E.ψ0 * (d*f)) := by
    change sliceMulOpL2 S d u.1 = _
    rw [← hf, sliceMulOpL2_obsToL2]
    congr 1
    ext U
    change d U * (E.ψ0 U * f U) = E.ψ0 U * (d U * f U)
    ring
  rw [← real_inner_self_eq_norm_sq, Submodule.coe_inner, hm, obsToL2_inner,
    doobUnitary_inner E, l2Inner_self_eq_l2NormSq]

/-- On distinct physical eigenmodes, a constant change to the scalar
mark drops out exactly. The slope is retained explicitly. -/
theorem sliceMulWeights_eq_of_affine_offDiag {S : SpatialSlice} {β : ℝ} (hβ : 0 ≤ β)
    (f g : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) (hg : IsGaugeInvariantObs S g)
    {c b : ℝ} (hfg : ∀ U, f U = b * g U + c)
    {i j : physPosIdx S hβ} (hij : j ≠ i) :
    sliceMulWeights S hβ f hf j i = b^2 * sliceMulWeights S hβ g hg j i := by
  let u := physEigenvec S hβ i.1
  let v := physEigenvec S hβ j.1
  have hop : sliceMulPhysOp S f hf u = b • sliceMulPhysOp S g hg u + c • u := by
    apply Subtype.ext
    change sliceMulOpL2 S f u.1 = b • sliceMulOpL2 S g u.1 + c • u.1
    apply Lp.ext
    filter_upwards [sliceMulOpL2_coeFn_ae S f u.1, sliceMulOpL2_coeFn_ae S g u.1,
      Lp.coeFn_add (b • sliceMulOpL2 S g u.1) (c • u.1),
      Lp.coeFn_smul b (sliceMulOpL2 S g u.1), Lp.coeFn_smul c u.1] with U hF hG hAdd hB hC
    rw [hF, hAdd, Pi.add_apply, hB, hC, Pi.smul_apply, Pi.smul_apply, hG, hfg]
    simp only [smul_eq_mul]
    ring
  have hvu : ⟪v,u⟫ = 0 :=
    (physTransferOpL2_spectral S hβ).2.2.2.2.1.inner_eq_zero hij
  change ⟪v,sliceMulPhysOp S f hf u⟫^2 = b^2 * ⟪v,sliceMulPhysOp S g hg u⟫^2
  have hsmul (a : ℝ) (w : physSubspace S) : ⟪v,a • w⟫ = a * ⟪v,w⟫ := by
    rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right, ← Submodule.coe_inner]
  rw [hop, inner_add_right, hsmul, hsmul, hvu, mul_zero, add_zero, mul_pow]

variable {n : ℕ} [NeZero (2*n)] [NeZero (2*(2*n))] {β : ℝ}
local notation "L" => (2*(2*n))
local notation "Slice" => spatialTorus3D L
local notation "Cfg" => SpatialConfig Slice
local notation "Obs" => BoundedMeasurableObs Cfg

/-- The exact low-banded Wilson eigenvector cannot carry significant
unscaled one-plaquette defect square. The bound is independent of torus
volume and of the number of low eigenvalues. -/
theorem barePlaquette_markedEigenrow_normSq_le
    (hβ : 1/30 ≤ β) (hβ₀ : 0 ≤ β) (E : PrincipalEigenpair Slice β)
    (i : physPosIdx Slice hβ₀) (p : (spatialTorus3D L).Plaq) {ε θ : ℝ}
    (hε : 0 < ε) (hθ : 0 < θ) (hi : θ ≤ physEigenval Slice hβ₀ i.1/E.r0) :
    ‖sliceMulPhysOp Slice (barePlaquetteDefect p) (barePlaquetteDefect_gaugeInvariant p)
      (physEigenvec Slice hβ₀ i.1)‖^2 ≤ ε^2 + 4 * (chessboardRho2 1 β ε / θ^2) := by
  obtain ⟨f, hf, _, hf1, hEig⟩ := physEigenvec_exists_doobEigenObs hβ₀ E i.1 i.2
  let μ := groundStateMeasure E
  let d := barePlaquetteDefect p
  have hD (U : Cfg) : 0 ≤ d U ∧ d U ≤ 2 := by
    have hb := halfReTr_mem_Icc (plaqHolonomy Slice U p)
    change 0 ≤ 1-halfReTr (plaqHolonomy Slice U p) ∧ 1-halfReTr (plaqHolonomy Slice U p) ≤ 2
    constructor <;> linarith [hb.1,hb.2]
  let A := badSliceSet {p} ε
  have hA : MeasurableSet A := measurableSet_badSliceSet {p} ε
  have hcut : ∫ U in A, (f U)^2 ∂μ ≤ chessboardRho2 1 β ε / θ^2 := by
    have h := eigenObs_badSlice_l2Mass_le_chessboard hβ hε E {p} (by simp) f
      (div_pos i.2 E.r0_pos).ne' hEig
    simp only [Finset.card_singleton, hf1, mul_one] at h
    apply h.trans
    have hρ : 0 ≤ chessboardRho2 1 β ε := by
      unfold chessboardRho2
      positivity
    exact div_le_div_of_nonneg_left hρ (sq_pos_of_pos hθ) (pow_le_pow_left₀ hθ.le hi 2)
  have hf2 : Integrable (fun U => (f U)^2) μ := (f.pow 2).integrable μ
  have hgf2 : Integrable (fun U => ((d*f) U)^2) μ := ((d*f).pow 2).integrable μ
  have hm (U : Cfg) : ((d*f) U)^2 ≤
      ε^2 * (f U)^2 + 4 * A.indicator (fun U => (f U)^2) U := by
    change (d U * f U)^2 ≤ _
    rw [mul_pow]
    by_cases hU : U ∈ A
    · rw [Set.indicator_of_mem hU]
      have h4 : (d U)^2 ≤ 4 := by nlinarith [(hD U).1,(hD U).2]
      have hmul := mul_le_mul_of_nonneg_right h4 (sq_nonneg (f U))
      nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg (f U))]
    · rw [Set.indicator_of_notMem hU, mul_zero, add_zero]
      have hle : d U ≤ ε := by
        by_contra! hn
        exact hU ⟨p, Finset.mem_singleton_self p, hn⟩
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hD U).1 hle 2) (sq_nonneg _)
  have hh := integral_mono hgf2 ((hf2.const_mul (ε^2)).add ((hf2.indicator hA).const_mul 4)) hm
  change (∫ U, ((d*f) U)^2 ∂μ) ≤
    ∫ U, ε^2 * (f U)^2 + 4 * A.indicator (fun U => (f U)^2) U ∂μ at hh
  rw [integral_add (hf2.const_mul (ε^2)) ((hf2.indicator hA).const_mul 4),
    integral_const_mul, integral_const_mul, integral_indicator hA] at hh
  change l2NormSq μ (d*f) ≤ ε^2 * l2NormSq μ f + 4 * ∫ U in A, (f U)^2 ∂μ at hh
  rw [hf1, mul_one] at hh
  rw [sliceMulPhysOp_normSq_eq_doob E _ d f (barePlaquetteDefect_gaugeInvariant p) hf]
  linarith

/-- Every off-diagonal transition out of a low physical eigenstate is
controlled by the same localized plaquette square. This applies equally
to the centered defect and the bare half trace. -/
theorem affinePlaquette_markedEigenrow_le
    (hβ : 1/30 ≤ β) (hβ₀ : 0 ≤ β) (E : PrincipalEigenpair Slice β)
    (i : physPosIdx Slice hβ₀) (p : (spatialTorus3D L).Plaq) {ε θ b c : ℝ}
    (hε : 0 < ε) (hθ : 0 < θ) (hi : θ ≤ physEigenval Slice hβ₀ i.1/E.r0)
    (f : Obs) (hf : IsGaugeInvariantObs Slice f)
    (hfg : ∀ U, f U = b * barePlaquetteDefect p U + c) :
    (∑' j, if j = i then 0 else sliceMulWeights Slice hβ₀ f hf j i) ≤
      b^2 * (ε^2 + 4 * (chessboardRho2 1 β ε / θ^2)) := by
  let d := barePlaquetteDefect p
  let hd := barePlaquetteDefect_gaugeInvariant p
  let w := sliceMulWeights Slice hβ₀ d hd
  have hs : Summable (fun j => w j i) := by
    have h := (physTransferOpL2_spectral Slice hβ₀).2.2.2.2.1.inner_products_summable
      (sliceMulPhysOp Slice d hd (physEigenvec Slice hβ₀ i.1))
    refine h.congr fun j => ?_
    change ‖(⟪physEigenvec Slice hβ₀ j.1,
      sliceMulPhysOp Slice d hd (physEigenvec Slice hβ₀ i.1)⟫ : ℝ)‖^2 = w j i
    simp [w, sliceMulWeights, Real.norm_eq_abs, sq_abs]
  have heq : (fun j => if j = i then 0 else sliceMulWeights Slice hβ₀ f hf j i) =
      fun j => b^2 * (if j = i then 0 else w j i) := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp only [if_neg hj]
      exact sliceMulWeights_eq_of_affine_offDiag hβ₀ f d hf hd hfg hj
  have hle : (∑' j, if j = i then 0 else w j i) ≤ ∑' j, w j i := by
    have hw (j : physPosIdx Slice hβ₀) : 0 ≤ w j i := sliceMulWeights_nonneg Slice hβ₀ d hd j i
    have hs' : Summable (fun j => if j = i then 0 else w j i) :=
      hs.of_nonneg_of_le
        (fun j => by split_ifs <;> simp only [le_rfl, hw])
        (fun j => by split_ifs <;> simp only [le_rfl, hw])
    exact hs'.tsum_le_tsum
      (fun j => by split_ifs <;> simp only [le_rfl, hw]) hs
  have hB (U : Cfg) : |d U| ≤ 2 := by
    have h := halfReTr_mem_Icc (plaqHolonomy Slice U p)
    apply abs_le.mpr
    change -2 ≤ 1-halfReTr (plaqHolonomy Slice U p) ∧
      1-halfReTr (plaqHolonomy Slice U p) ≤ 2
    constructor <;> linarith [h.1,h.2]
  have hnorm := (sliceMulWeights_col_le Slice hβ₀ d hd (by norm_num : (0 : ℝ) ≤ 2) hB i).1
  rw [heq, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hle.trans (hnorm.trans
    (barePlaquette_markedEigenrow_normSq_le hβ hβ₀ E i p hε hθ hi))) (sq_nonneg _)

/-- The signed low-incoming thermal increment retains only transitions to
strictly lower normalized transfer values and exactly the original period
in its row weights. This is a contribution to the actual physical Wilson
pairing between the two plaquette marks. -/
def positiveLowIncomingIncrement (hβ : 0 ≤ β) (E : PrincipalEigenpair Slice β)
    (f : Obs) (hf : IsGaugeInvariantObs Slice f) (R k s : ℕ) (θ : ℝ) : ℝ :=
  (∑' i : physPosIdx Slice hβ, if i = physZeroIdx Slice hβ E ∨ transferValue Slice hβ E i < θ
    then 0 else transferValue Slice hβ E i^R *
      (∑' j : physPosIdx Slice hβ, if transferValue Slice hβ E j < transferValue Slice hβ E i then
        let r := transferValue Slice hβ E j / transferValue Slice hβ E i
        r^k * (1-r^s) * sliceMulWeights Slice hβ f hf j i else 0)) /
    Zth (physExcitationEnergy Slice hβ E) (R : ℝ)

omit [NeZero (2 * n)] in
/-- Exact row factorization of the positive signed increment, before
summing or taking any continuum limit. -/
theorem positiveTransition_factor (hβ : 0 ≤ β) (E : PrincipalEigenpair Slice β)
    (i j : physPosIdx Slice hβ) {R k s : ℕ} (hR : k+s ≤ R) :
    let xi := transferValue Slice hβ E i
    let xj := transferValue Slice hβ E j
    xi^(R-k) * xj^k - xi^(R-(k+s)) * xj^(k+s) =
      xi^R * ((xj/xi)^k * (1-(xj/xi)^s)) := by
  dsimp only
  set xi := transferValue Slice hβ E i
  set xj := transferValue Slice hβ E j
  have hx : 0 < xi := by
    change 0 < transferValue Slice hβ E i
    rw [transferValue_eq_ratio]
    exact div_pos i.2 E.r0_pos
  have hphase (d : ℕ) (hd : d ≤ R) : xi^(R-d) * xj^d = xi^R * (xj/xi)^d := by
    conv_rhs => rw [show R = (R-d)+d by omega]
    rw [pow_add, div_pow]
    field_simp [hx.ne']
  rw [hphase k (by omega), hphase (k+s) hR, pow_add]
  ring

/-- The entire positive signed low block for the actual centered
plaquette has the one-eigenrow bound. The number of low modes does not
enter, since the period weights sum to at most the original partition. -/
theorem positiveLowIncomingIncrement_affinePlaquette_le
    (hβ : 1/30 ≤ β) (hβ₀ : 0 ≤ β) (E : PrincipalEigenpair Slice β)
    (p : (spatialTorus3D L).Plaq) {ε θ b c : ℝ} (hε : 0 < ε) (hθ : 0 < θ)
    (f : Obs) (hf : IsGaugeInvariantObs Slice f)
    (hfg : ∀ U, f U = b * barePlaquetteDefect p U + c)
    (R k s : ℕ) [NeZero R] (hR : 2 ≤ R) :
    positiveLowIncomingIncrement hβ₀ E f hf R k s θ ≤
      b^2 * (ε^2 + 4 * (chessboardRho2 1 β ε / θ^2)) := by
  let ρ := transferValue Slice hβ₀ E
  let idx := physPosIdx Slice hβ₀
  let W (i j : idx) := sliceMulWeights Slice hβ₀ f hf j i
  let C := b^2 * (ε^2 + 4 * (chessboardRho2 1 β ε / θ^2))
  have hρ (i : idx) : 0 < ρ i := by
    change 0 < transferValue Slice hβ₀ E i
    rw [transferValue_eq_ratio]
    exact div_pos i.2 E.r0_pos
  have hC : 0 ≤ C := by
    dsimp [C]
    unfold chessboardRho2
    positivity
  let row (i j : idx) := if ρ j < ρ i then
      (ρ j / ρ i)^k * (1-(ρ j/ρ i)^s) * W i j else 0
  let off (i j : idx) := if j=i then 0 else W i j
  have hrow (i j : idx) : 0 ≤ row i j ∧ row i j ≤ off i j := by
    by_cases hji : ρ j < ρ i
    · have hne : j ≠ i := fun h => hji.ne (congrArg ρ h)
      have hz : 0 ≤ ρ j/ρ i := div_nonneg (hρ j).le (hρ i).le
      have h1 : ρ j/ρ i ≤ 1 := (div_le_one (hρ i)).mpr hji.le
      have hs : 0 ≤ 1-(ρ j/ρ i)^s := sub_nonneg.mpr (pow_le_one₀ hz h1)
      have hw : 0 ≤ W i j := sliceMulWeights_nonneg Slice hβ₀ f hf j i
      simp only [row, off, if_pos hji, if_neg hne]
      constructor
      · exact mul_nonneg (mul_nonneg (pow_nonneg hz _) hs) hw
      · apply mul_le_of_le_one_left hw
        exact (mul_le_of_le_one_left hs (pow_le_one₀ hz h1)).trans
          (sub_le_self _ (pow_nonneg hz _))
    · simp only [row, if_neg hji, le_rfl, true_and, off]
      split_ifs
      · exact le_rfl
      · exact sliceMulWeights_nonneg Slice hβ₀ f hf j i
  have hs (i : idx) : Summable (off i) := by
    have h := (physTransferOpL2_spectral Slice hβ₀).2.2.2.2.1.inner_products_summable
      (sliceMulPhysOp Slice f hf (physEigenvec Slice hβ₀ i.1))
    have hW : Summable (W i) := by
      refine h.congr fun j => ?_
      change ‖(⟪physEigenvec Slice hβ₀ j.1,
        sliceMulPhysOp Slice f hf (physEigenvec Slice hβ₀ i.1)⟫ : ℝ)‖^2 = W i j
      simp [W, sliceMulWeights, Real.norm_eq_abs, sq_abs]
    exact hW.of_nonneg_of_le
      (fun j => by
        dsimp only [off]
        split_ifs
        · exact le_rfl
        · exact sliceMulWeights_nonneg Slice hβ₀ f hf j i)
      (fun j => by
        dsimp only [off]
        split_ifs
        · exact sliceMulWeights_nonneg Slice hβ₀ f hf j i
        · exact le_rfl)
  have hrows (i : idx) (hi : θ ≤ ρ i) : (∑' j, row i j) ≤ C := by
    have hsum := (hs i).of_nonneg_of_le (fun j => (hrow i j).1) (fun j => (hrow i j).2)
    apply (hsum.tsum_le_tsum (fun j => (hrow i j).2) (hs i)).trans
    exact affinePlaquette_markedEigenrow_le hβ hβ₀ E i p hε hθ
      (by simpa only [ρ, transferValue_eq_ratio] using hi) f hf hfg
  let charge (i : idx) := if i=physZeroIdx Slice hβ₀ E ∨ ρ i<θ then 0 else ρ i^R * ∑' j, row i j
  have hz := physZth_eq_normalized_seamGauge Slice hβ₀ E R hR
  have hz' : Summable (fun i : idx => ρ i^R) :=
    hz.1.congr fun i => (transferValue_pow Slice hβ₀ E i R).symm
  have hcharge (i : idx) : 0 ≤ charge i ∧ charge i ≤ ρ i^R*C := by
    by_cases hh : i=physZeroIdx Slice hβ₀ E ∨ ρ i<θ
    · simp [charge, hh, mul_nonneg (pow_nonneg (hρ i).le _) hC]
    · have hθi : θ ≤ ρ i := le_of_not_gt (fun hh' => hh (Or.inr hh'))
      simpa only [charge, if_neg hh] using
        And.intro (mul_nonneg (pow_nonneg (hρ i).le _) (tsum_nonneg fun j => (hrow i j).1))
          (mul_le_mul_of_nonneg_left (hrows i hθi) (pow_nonneg (hρ i).le _))
  have hsum := (hz'.mul_right C).of_nonneg_of_le (fun i => (hcharge i).1) (fun i => (hcharge i).2)
  have h := hsum.tsum_le_tsum (fun i => (hcharge i).2) (hz'.mul_right C)
  rw [tsum_mul_right] at h
  have hpart : (∑' i : idx, ρ i^R) = Zth (physExcitationEnergy Slice hβ₀ E) (R : ℝ) := by
    unfold Zth
    exact tsum_congr fun i => transferValue_pow Slice hβ₀ E i R
  rw [hpart] at h
  change (∑' i, charge i) / _ ≤ C
  apply (div_le_iff₀ (zero_lt_one.trans_le hz.2.2)).mpr
  exact h.trans_eq (mul_comm _ _)

/-- A shrinking threshold gives an explicit gauge-invariant centered
plaquette bound, uniform in the volume and the three time integers. -/
theorem positiveLowIncomingIncrement_centeredPlaquette_le
    (hβ : 1 < β) (hβ₀ : 0 ≤ β) (E : PrincipalEigenpair Slice β)
    (p : (spatialTorus3D L).Plaq) (R k s : ℕ) [NeZero R] (hR : 2 ≤ R)
    {θ : ℝ} (hθ : (1/2 : ℝ) ≤ θ) :
    positiveLowIncomingIncrement hβ₀ E (centeredBarePlaquetteDefect E p)
      (by simpa using centeredBarePlaquetteDefect_gaugeInvariant E p 1) R k s θ ≤
      (30 * Real.log β / β)^2 + 16 * C_chess^2 * β^(-2 : ℝ) := by
  let ε := 30 * Real.log β / β
  have hε : 0 < ε := div_pos (mul_pos (by norm_num) (Real.log_pos hβ)) (by linarith)
  have hθ₀ : 0 < θ := by linarith
  have h := positiveLowIncomingIncrement_affinePlaquette_le (by linarith) hβ₀ E p
    hε hθ₀ _ (by simpa using centeredBarePlaquetteDefect_gaugeInvariant E p 1)
    (b := 1) (c := -(∫ U, barePlaquetteDefect p U ∂groundStateMeasure E))
    (fun U => by
      change barePlaquetteDefect p U - (∫ U, barePlaquetteDefect p U ∂groundStateMeasure E)*1 = _
      ring) R k s hR
  have he : ε = 6 * ((2 : ℝ)+3) * Real.log β / β := by norm_num [ε]
  have hs := chessboardRho2_log_threshold (show 0 < β by linarith) (p := 2) 1
  rw [← he, Nat.cast_one, one_mul] at hs
  rw [hs, one_pow, one_mul] at h
  refine h.trans ?_
  have hθ2 : (1/2 : ℝ)^2 ≤ θ^2 := pow_le_pow_left₀ (by norm_num) hθ 2
  have hr := div_le_div_of_nonneg_left
    (show 0 ≤ C_chess^2 * β^(-2 : ℝ) by positivity)
    (show 0 < (1/2 : ℝ)^2 by norm_num) hθ2
  change ε^2 + 4 * (C_chess^2 * β^(-2 : ℝ) / θ^2) ≤
    ε^2 + 16 * C_chess^2 * β^(-2 : ℝ)
  refine add_le_add le_rfl ?_
  calc
    _ ≤ 4 * (C_chess^2 * β^(-2 : ℝ) / (1/2 : ℝ)^2) := mul_le_mul_of_nonneg_left hr (by norm_num)
    _ = _ := by ring

open Topology in
/-- The bound tends to zero independently of how the time period and
the two sampled times vary with the mesh, provided the cutoff stays
above one half in normalized transfer units. -/
theorem centeredPlaquette_lowBound_tendsto_zero :
    Tendsto (fun β : ℝ => (30 * Real.log β / β)^2 + 16 * C_chess^2 * β^(-2 : ℝ)) atTop (𝓝 0) := by
  have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hl : Tendsto (fun β : ℝ => Real.log β / β) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero, pow_one] using hlog
  have hl' : Tendsto (fun β : ℝ => (30*Real.log β/β)^2) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (30 : ℝ)) (f := (atTop : Filter ℝ))).mul hl
    simpa only [mul_zero, ← mul_div_assoc, zero_pow (by norm_num : (2:ℕ) ≠ 0)] using h.pow 2
  have ht : Tendsto (fun β : ℝ => β^(-2 : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)
  have hc : Tendsto (fun _ : ℝ => 16*C_chess^2) atTop (𝓝 (16*C_chess^2)) := tendsto_const_nhds
  simpa only [mul_zero, add_zero, zero_add] using hl'.add (hc.mul ht)

end

end MathIR.YM.SU2LowIncomingPlaquetteRows

#print axioms MathIR.YM.SU2LowIncomingPlaquetteRows.barePlaquette_markedEigenrow_normSq_le

#print axioms MathIR.YM.SU2LowIncomingPlaquetteRows.affinePlaquette_markedEigenrow_le

#print axioms MathIR.YM.SU2LowIncomingPlaquetteRows.positiveLowIncomingIncrement_affinePlaquette_le

#print axioms MathIR.YM.SU2LowIncomingPlaquetteRows.positiveLowIncomingIncrement_centeredPlaquette_le
#print axioms MathIR.YM.SU2LowIncomingPlaquetteRows.centeredPlaquette_lowBound_tendsto_zero
