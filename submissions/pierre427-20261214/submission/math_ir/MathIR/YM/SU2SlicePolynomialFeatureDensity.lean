import MathIR.YM.WilsonTimeMomentCertificate
import MathIR.YM.SU2PhysicalTransferOperatorTraceBridge
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Link-coordinate monomial features detect every nonzero slice observable

**What this proves (Lean 4.32.0, pinned Mathlib).**

* `l2NormSq_eq_zero_of_monomial_moments_eq_zero`: on any finite spatial slice `S`,
  a bounded measurable observable `F` on `SpatialConfig S = S.Edge → SU(2)`
  whose integrals against every monomial in the `4|E|` quaternion link
  coordinates vanish has zero `L²(sliceHaar)` norm (so is zero almost everywhere).
  Proof: link-coordinate polynomials form a point-separating subalgebra of
  `C(SpatialConfig S, ℝ)` (Stone–Weierstrass), continuous functions are dense in
  `L²(sliceHaar S)`, so `F ⊥ L²` and `‖F‖₂ = 0`.
* `exists_feature_ne_zero_of_sq_pos`: for every bounded measurable mark `f`
  with positive ground-state second moment, the transfer-kernel feature
  integral `∫ ψ₀ f e^{(β/2)S_sp} · ∏ x_i^{d_i} d sliceHaar` is nonzero for some
  multi-index `d`. This is the `hfeature` input of
  `WilsonTimeMomentCertificate.canonical_centered_firstDifference_pos_of_feature`.
* `canonical_firstDifference_pos_of_sq_pos`: hence, at every `β > 0`, every
  ground-state-centered bounded measurable mark that is not almost surely zero
  has a strictly positive canonical first difference `C(1) - C(2) > 0`.

This removes the polynomial-mark restriction of the bare-plaquette argument
(`stationary_betaNormalized_barePlaquette_feature_ne_zero`, which needed the mark
to be a degree-4 link polynomial). The polynomial-pairing expansion used here is
re-derived locally (the corresponding lemma in `WilsonTimeMomentCertificate` is
private and not edited).

**What this does not prove.** No quantitative lower bound: the positive first
difference is not bounded below in terms of the mark's variance, and nothing is
uniform in the slice size or `β`. Finite slice, fixed `β > 0`, lattice units.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace ENNReal
open MeasureTheory Filter
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.ResamplingTransferComparator
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.CanonicalTwoTimeWindow
open MathIR.YM.WilsonTimeMomentCertificate

namespace MathIR.YM.SU2SlicePolynomialFeatureDensity

noncomputable section

variable {S : SpatialSlice}

/-- Index type of the `4|E|` real link coordinates. -/
abbrev CoordIdx (S : SpatialSlice) := Fin (Fintype.card (S.Edge × Fin 4))

/-- The link coordinates as continuous functions. -/
def coordCM (i : CoordIdx S) : C(SpatialConfig S, ℝ) where
  toFun U := linkCoordObs S ((coordEquiv S).symm i) U
  continuous_toFun := by
    have h : Continuous fun U : SpatialConfig S =>
        (su2ToS3Homeomorph (U ((coordEquiv S).symm i).1)).1 ((coordEquiv S).symm i).2 :=
      ((continuous_apply _).comp continuous_subtype_val).comp
        (su2ToS3Homeomorph.continuous.comp (continuous_apply _))
    exact h

/-- The link-coordinate polynomial subalgebra of `C(SpatialConfig S, ℝ)`. -/
def coordAlgebra (S : SpatialSlice) : Subalgebra ℝ C(SpatialConfig S, ℝ) :=
  Algebra.adjoin ℝ (Set.range (coordCM (S := S)))

theorem coordAlgebra_separatesPoints : (coordAlgebra S).SeparatesPoints := by
  intro U V hUV
  obtain ⟨e, he⟩ : ∃ e, U e ≠ V e := by
    by_contra! h
    exact hUV (funext h)
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, (su2ToS3 (U e)).1 k ≠ (su2ToS3 (V e)).1 k := by
    by_contra! h
    exact he (su2ToS3Homeomorph.injective (Subtype.ext (funext h)))
  refine ⟨coordCM (coordEquiv S (e, k)),
    ⟨coordCM (coordEquiv S (e, k)), Algebra.subset_adjoin ⟨_, rfl⟩, rfl⟩, ?_⟩
  change linkCoordObs S ((coordEquiv S).symm (coordEquiv S (e, k))) U ≠
    linkCoordObs S ((coordEquiv S).symm (coordEquiv S (e, k))) V
  rw [Equiv.symm_apply_apply]
  exact hk

/-- Every element of the coordinate algebra is evaluation of a real polynomial. -/
theorem exists_mvPolynomial_of_mem {a : C(SpatialConfig S, ℝ)} (ha : a ∈ coordAlgebra S) :
    ∃ P : MvPolynomial (CoordIdx S) ℝ, ∀ U, a U =
      MvPolynomial.eval (fun i => linkCoordObs S ((coordEquiv S).symm i) U) P := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨MvPolynomial.X i, fun U => by simp [coordCM]⟩
  | algebraMap r => exact ⟨MvPolynomial.C r, fun U => by simp⟩
  | add x y _ _ hx hy =>
      obtain ⟨P, hP⟩ := hx
      obtain ⟨Q, hQ⟩ := hy
      exact ⟨P + Q, fun U => by simp [hP U, hQ U]⟩
  | mul x y _ _ hx hy =>
      obtain ⟨P, hP⟩ := hx
      obtain ⟨Q, hQ⟩ := hy
      exact ⟨P * Q, fun U => by simp [hP U, hQ U]⟩

private theorem continuous_eval_coords (R : MvPolynomial (CoordIdx S) ℝ) :
    Continuous fun U : SpatialConfig S =>
      MvPolynomial.eval (fun i => linkCoordObs S ((coordEquiv S).symm i) U) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP =>
      simp only [map_mul, MvPolynomial.eval_X]; exact hP.mul (coordCM i).continuous

/-- Vanishing monomial moments give vanishing pairings with every polynomial. -/
theorem integral_mul_eval_eq_zero (F : BoundedMeasurableObs (SpatialConfig S))
    (hF : ∀ d : CoordIdx S → ℕ,
      ∫ U, F U * ∏ i, linkCoordObs S ((coordEquiv S).symm i) U ^ d i ∂sliceHaar S = 0)
    (P : MvPolynomial (CoordIdx S) ℝ) :
    ∫ U, F U * MvPolynomial.eval (fun i => linkCoordObs S ((coordEquiv S).symm i) U) P
      ∂sliceHaar S = 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
      have hrw : (fun U => F U * MvPolynomial.eval
          (fun i => linkCoordObs S ((coordEquiv S).symm i) U) (MvPolynomial.monomial s a)) =
          fun U => a * (F U * ∏ i, linkCoordObs S ((coordEquiv S).symm i) U ^ s i) := by
        funext U
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        ring
      rw [hrw, integral_const_mul, hF s, mul_zero]
  | add P Q hP hQ =>
      have hm (R : MvPolynomial (CoordIdx S) ℝ) : Integrable (fun U => F U *
          MvPolynomial.eval (fun i => linkCoordObs S ((coordEquiv S).symm i) U) R)
          (sliceHaar S) := by
        have hc : Continuous fun U : SpatialConfig S =>
            MvPolynomial.eval (fun i => linkCoordObs S ((coordEquiv S).symm i) U) R :=
          continuous_eval_coords R
        obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
        exact (F.integrable (sliceHaar S)).mul_bdd hc.aestronglyMeasurable
          (c := C) (Eventually.of_forall fun U => hC U (Set.mem_univ U))
      simp only [map_add, mul_add]
      rw [integral_add (hm P) (hm Q), hP, hQ, add_zero]

/-- **Monomial moments determine a bounded slice observable.** -/
theorem l2NormSq_eq_zero_of_monomial_moments_eq_zero (F : BoundedMeasurableObs (SpatialConfig S))
    (hF : ∀ d : CoordIdx S → ℕ,
      ∫ U, F U * ∏ i, linkCoordObs S ((coordEquiv S).symm i) U ^ d i ∂sliceHaar S = 0) :
    ∫ U, F U * F U ∂sliceHaar S = 0 := by
  haveI : (sliceHaar S).WeaklyRegular := Measure.Regular.weaklyRegular
  let T : C(SpatialConfig S, ℝ) →L[ℝ] Lp ℝ 2 (sliceHaar S) :=
    ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ
  have hTF (φ : C(SpatialConfig S, ℝ)) : ⟪obsToL2 S F, T φ⟫ = ∫ U, F U * φ U ∂sliceHaar S := by
    change ⟪obsToL2 S F, ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ φ⟫ = _
    rw [continuousMap_toLp_eq_obsToL2, obsToL2_inner]
    rfl
  -- the pairing vanishes on the coordinate algebra
  have hA : ∀ φ ∈ coordAlgebra S, ⟪obsToL2 S F, T φ⟫ = 0 := by
    intro φ hφ
    obtain ⟨P, hP⟩ := exists_mvPolynomial_of_mem hφ
    rw [hTF]
    simp_rw [hP]
    exact integral_mul_eval_eq_zero F hF P
  -- hence on its closure, which is everything
  have hclosed : IsClosed {φ : C(SpatialConfig S, ℝ) | ⟪obsToL2 S F, T φ⟫ = 0} :=
    isClosed_eq (continuous_const.inner T.continuous) continuous_const
  have hall : ∀ φ : C(SpatialConfig S, ℝ), ⟪obsToL2 S F, T φ⟫ = 0 := by
    intro φ
    have hmem : φ ∈ (coordAlgebra S).topologicalClosure := by
      rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _
        coordAlgebra_separatesPoints]
      trivial
    exact (hclosed.closure_subset_iff.mpr hA) hmem
  -- density of continuous functions in `L²`
  have hdense : DenseRange T :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sliceHaar S) (𝕜 := ℝ) (by norm_num)
  have hzero := congrFun (hdense.equalizer (continuous_const.inner continuous_id)
    continuous_const (funext hall)) (obsToL2 S F)
  rw [id, obsToL2_inner] at hzero
  exact hzero

/-- **Feature detection.** A mark with positive ground-state second moment has a
nonzero transfer-kernel monomial feature. -/
theorem exists_feature_ne_zero_of_sq_pos {β : ℝ} (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S))
    (hsq : 0 < ∫ U, (f U) ^ 2 ∂groundStateMeasure E) :
    ∃ d : Fin (Fintype.card (S.Edge × Fin 4)) → ℕ,
      (∫ x, (E.ψ0 * f * (-(negHalfSpatialObs S β)).exp) x *
        (∏ i, linkCoordObs S ((coordEquiv S).symm i) x ^ d i) ∂sliceHaar S) ≠ 0 := by
  by_contra! hall
  let V := (-(negHalfSpatialObs S β)).exp
  let F := E.ψ0 * f * V
  have h0 := l2NormSq_eq_zero_of_monomial_moments_eq_zero F hall
  have hnonneg : ∀ U, 0 ≤ F U * F U := fun U => mul_self_nonneg _
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnonneg)
    ((F * F).integrable (sliceHaar S))).mp h0
  have hf0 : ∀ᵐ U ∂sliceHaar S, (E.ψ0 U) ^ 2 * (f U) ^ 2 = 0 := by
    filter_upwards [hae] with U hU
    change F U * F U = 0 at hU
    have hFU : F U = 0 := mul_self_eq_zero.mp hU
    change E.ψ0 U * f U * V U = 0 at hFU
    have hV : V U ≠ 0 := (Real.exp_pos _).ne'
    have hψ : E.ψ0 U ≠ 0 := (E.ψ0_pos U).ne'
    have : f U = 0 := by
      rcases mul_eq_zero.mp hFU with h | h
      · exact (mul_eq_zero.mp h).resolve_left hψ
      · exact absurd h hV
    rw [this]; ring
  have hint : ∫ U, (f U) ^ 2 ∂groundStateMeasure E = 0 := by
    change ∫ U, (f.pow 2) U ∂groundStateMeasure E = 0
    rw [integral_groundStateMeasure E (f.pow 2)]
    calc
      _ = ∫ _ : SpatialConfig S, (0 : ℝ) ∂sliceHaar S := by
        apply integral_congr_ae
        filter_upwards [hf0] with U hU
        exact hU
      _ = 0 := integral_zero _ _
  exact hsq.ne' hint

/-- **Positive first difference for every nonzero centered mark.** At `β > 0`,
a ground-state-centered bounded measurable mark with positive second moment has a
strictly positive canonical first difference. -/
theorem canonical_firstDifference_pos_of_sq_pos {β : ℝ} (hβ : 0 < β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hmean : MathIR.YM.SU2PinnedSliceHGRRelay.l2Mean (groundStateMeasure E) f = 0)
    (hsq : 0 < ∫ U, (f U) ^ 2 ∂groundStateMeasure E) :
    0 < canonCorr E (E.ψ0 * f) 1 - canonCorr E (E.ψ0 * f) 2 := by
  obtain ⟨d, hd⟩ := exists_feature_ne_zero_of_sq_pos E f hsq
  exact canonical_centered_firstDifference_pos_of_feature hβ E f hmean d hd

open MathIR.YM.SU2PinnedSliceHGRRelay (l2Mean)
open MathIR.YM.SU2MultiSliceFiberTemporalGain (doobMarkovOp_pow_selfAdjoint)
open MathIR.YM.SU2UnitaryTraceChessboardEscape (l2Inner_sq_le_l2NormSq_mul)

/-- The actual positive-coupling Doob operator has no kernel on bounded slice
observables modulo the stationary ground-state measure. -/
theorem doob_l2NormSq_eq_zero_only_of_mark_eq_zero {β : ℝ} (hβ : 0 < β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hPf : l2NormSq (groundStateMeasure E) (doobMarkovOp E f) = 0) :
    l2NormSq (groundStateMeasure E) f = 0 := by
  let π := groundStateMeasure E
  let P := doobMarkovOp E
  have zero_pairing (g : BoundedMeasurableObs (SpatialConfig S)) :
      l2Inner π g (P f) = 0 := by
    have h := l2Inner_sq_le_l2NormSq_mul π g (P f)
    rw [show l2NormSq π (P f) = 0 from hPf, mul_zero] at h
    exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
  have hmean : l2Mean π f = 0 := by
    have hm : l2Mean π f = l2Inner π 1 f := by simp [l2Mean, l2Inner]
    rw [hm, ← doobMarkovOp_one E, ← doobMarkovOp_selfAdjoint E]
    exact zero_pairing 1
  by_contra hn
  have ht : 0 < ∫ U, (f U)^2 ∂π := by
    change 0 < l2NormSq π f
    exact lt_of_le_of_ne (integral_nonneg fun U => sq_nonneg (f U)) (Ne.symm hn)
  have hD := canonical_firstDifference_pos_of_sq_pos hβ E f hmean ht
  rw [canonCorr_groundState_eq_doob, canonCorr_groundState_eq_doob,
    Function.iterate_one, Function.iterate_succ_apply', Function.iterate_one] at hD
  have hsecond : l2Inner π f (P (P f)) = l2NormSq π (P f) :=
    (doobMarkovOp_selfAdjoint E f (P f)).trans (l2Inner_self_eq_l2NormSq π (P f))
  rw [zero_pairing f, hsecond, hPf, sub_zero] at hD
  exact (lt_irrefl (0 : ℝ)) hD

private theorem doob_hankel_pair {β : ℝ} (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (a b : ℕ) :
    l2Inner (groundStateMeasure E) ((doobMarkovOp E)^[a] f) ((doobMarkovOp E)^[b] f) =
      canonCorr E (E.ψ0 * f) (a + b) := by
  rw [canonCorr_groundState_eq_doob, Function.iterate_add_apply]
  exact (doobMarkovOp_pow_selfAdjoint E a f ((doobMarkovOp E)^[b] f)).symm

/-- A bounded mark that is not a Doob eigenfunction has a strict stationary
Gram on the two genuinely positive lags 1 and 2. Injectivity discharges the
kernel issue that would otherwise allow a zero mode plus one visible mode. -/
theorem doob_positive_lag_gram_det_pos_of_noneigen {β : ℝ} (hβ : 0 < β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hnoncol : ∀ r : ℝ, 0 < l2NormSq (groundStateMeasure E) (doobMarkovOp E f - r • f)) :
    0 < canonCorr E (E.ψ0 * f) 2 * canonCorr E (E.ψ0 * f) 4 -
      canonCorr E (E.ψ0 * f) 3 ^ 2 := by
  let π := groundStateMeasure E
  let P := doobMarkovOp E
  let a := P f
  let b := P a
  have hAA : l2Inner π a a = canonCorr E (E.ψ0 * f) 2 := by
    simpa [a, P] using doob_hankel_pair E f 1 1
  have hAB : l2Inner π a b = canonCorr E (E.ψ0 * f) 3 := by
    simpa [a, b, P, Function.iterate_succ_apply'] using doob_hankel_pair E f 1 2
  have hBB : l2Inner π b b = canonCorr E (E.ψ0 * f) 4 := by
    simpa [a, b, P, Function.iterate_succ_apply'] using doob_hankel_pair E f 2 2
  have ha : 0 < l2Inner π a a := by
    rw [l2Inner_self_eq_l2NormSq]
    simpa [a, P] using hnoncol 0
  let c := l2Inner π a b / l2Inner π a a
  have hres : 0 < l2NormSq π (b - c • a) := by
    by_contra! hn
    have hz : l2NormSq π (b - c • a) = 0 := le_antisymm hn
      (integral_nonneg fun U => sq_nonneg ((b - c • a) U))
    have hzero : l2NormSq π (P (a - c • f)) = 0 := by
      simpa only [map_sub, map_smul, a, b] using hz
    exact (hnoncol c).ne' (doob_l2NormSq_eq_zero_only_of_mark_eq_zero hβ E _ hzero)
  have identity :
      l2Inner π a a * l2NormSq π (b - c • a) =
        l2Inner π a a * l2Inner π b b - (l2Inner π a b)^2 := by
    rw [← l2Inner_self_eq_l2NormSq]
    simp only [l2Inner_sub_left, l2Inner_sub_right, l2Inner_smul_left, l2Inner_smul_right]
    rw [l2Inner_comm π b a]
    dsimp only [c]
    field_simp [ha.ne']
    ring
  rw [← hAA, ← hAB, ← hBB, ← identity]
  exact mul_pos ha hres

def sideThreeBoundary (p : (spatialTorus3D 3).Plaq) :
    List (spatialTorus3D 3).Edge :=
  let S := spatialTorus3D 3
  [S.p0 p, S.p1 p, S.p2 p, S.p3 p]

/-- Each spatial plaquette on the concrete side-three torus has four distinct
boundary links, as required by the independent-link kinetic convolution. -/
theorem sideThreeBoundary_nodup :
    ∀ p : (spatialTorus3D 3).Plaq, (sideThreeBoundary p).Nodup := by
  decide

/-- Any other spatial plaquette has a boundary link outside the chosen origin
plaquette. Flipping such a link cancels its mixed product-Haar character terms. -/
theorem sideThree_other_plaquette_has_external_link :
    let p : (spatialTorus3D 3).Plaq := ((0, 0, 0), 0)
    ∀ q : (spatialTorus3D 3).Plaq, q ≠ p →
      ∃ e : (spatialTorus3D 3).Edge, e ∈ sideThreeBoundary q ∧ e ∉ sideThreeBoundary p := by
  decide

end

end MathIR.YM.SU2SlicePolynomialFeatureDensity

#print axioms MathIR.YM.SU2SlicePolynomialFeatureDensity.l2NormSq_eq_zero_of_monomial_moments_eq_zero
#print axioms MathIR.YM.SU2SlicePolynomialFeatureDensity.canonical_firstDifference_pos_of_sq_pos
#print axioms MathIR.YM.SU2SlicePolynomialFeatureDensity.doob_l2NormSq_eq_zero_only_of_mark_eq_zero
#print axioms MathIR.YM.SU2SlicePolynomialFeatureDensity.doob_positive_lag_gram_det_pos_of_noneigen
#print axioms MathIR.YM.SU2SlicePolynomialFeatureDensity.sideThreeBoundary_nodup
#print axioms MathIR.YM.SU2SlicePolynomialFeatureDensity.sideThree_other_plaquette_has_external_link
