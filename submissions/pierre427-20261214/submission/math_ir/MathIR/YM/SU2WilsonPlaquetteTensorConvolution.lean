import Mathlib.MeasureTheory.Group.IntegralConvolution
import MathIR.YM.SU2WilsonOrderedPathLaw
import MathIR.YM.SU2PeriodicAllLinksHaarBridge
import MathIR.YM.SU2SlicePolynomialFeatureDensity
import MathIR.YM.SU2NonAbelianHigherValencePolymerBridge
import MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling

/-!
# Tensor convolution of Wilson plaquette characters

A normalized Wilson kinetic step averages a spin character of an oriented
plaquette by the fourth power of its one-link character ratio.
-/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2WilsonPlaquetteTensorConvolution

open MeasureTheory
open scoped ENNReal BigOperators
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2MultiPlaquetteHaarPolymer
open MathIR.YM.SU2WilsonCharacterConvolution
open MathIR.YM.SU2WilsonTiltProduct
open MathIR.YM.SU2WilsonTiltTranslation
open MathIR.YM.SU2WilsonOrderedPathLaw
open MathIR.YM.SU2AxialBlockingFiberConvolution (haarConv)

private theorem haarTilt_character (β : ℝ) (n : ℕ) (u : SU2) :
    (∫ x, tiltDensity β x * su2CharOnSU2 n (x⁻¹ * u) ∂su2Haar) =
      wilsonCharRatio β n * su2CharOnSU2 n u := by
  let b (j : ℕ) : ℂ := if j = n then 1 else 0
  let B (j : ℕ) : ℝ := if j = n then n + 1 else 0
  have hb (x : SU2) :
      HasSum (fun j => b j * (su2CharOnSU2 j x : ℂ)) (su2CharOnSU2 n x : ℂ) := by
    convert hasSum_ite_eq n (su2CharOnSU2 n x : ℂ) using 1
    funext j
    by_cases h : j = n <;> simp [b, h]
  have hb_le (j : ℕ) (x : SU2) : ‖b j * (su2CharOnSU2 j x : ℂ)‖ ≤ B j := by
    by_cases h : j = n
    · subst j
      simpa [b, B, Real.norm_eq_abs] using abs_su2CharOnSU2_le n x
    · simp [b, B, h]
  have hconv := haarConv_wilsonCharacterSeries
    (f := fun x => (tiltDensity β x : ℂ)) (g := fun x => (su2CharOnSU2 n x : ℂ))
    (fun j => (plaqSpinCoeff β j : ℂ)) b
    (fun x => by simpa only [tiltDensity, Complex.ofReal_mul] using
      Complex.hasSum_ofReal.mpr (wilson_exp_halfTr_div_c0_hasSum β x))
    hb (summable_plaqSpinMajorant β) (hasSum_ite_eq n (n + 1 : ℝ)).summable
    (fun j x => by simpa only [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] using
      abs_plaqSpinCoeff_mul_char_le β j x) hb_le u
  simp only [haarConv, ← Complex.ofReal_mul, integral_complex_ofReal] at hconv
  rw [tsum_eq_single n] at hconv
  · have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (show (n + 1 : ℕ) ≠ 0 by omega)
    apply Complex.ofReal_injective
    rw [hconv]
    simp only [b, if_pos rfl, mul_one]
    push_cast [plaqSpinCoeff]
    field_simp
  · intro j hj
    simp [b, hj]

/-- The normalized one-link tilt acts on a spin character by its character ratio. -/
theorem integral_tiltLaw_character (β : ℝ) (n : ℕ) (u : SU2) :
    (∫ x, su2CharOnSU2 n (u * x) ∂tiltLaw β) =
      wilsonCharRatio β n * su2CharOnSU2 n u := by
  have hm : Measurable (fun x => su2CharOnSU2 n (u * x)) :=
    (measurable_su2CharOnSU2 n).comp (measurable_const.mul measurable_id)
  conv_lhs =>
    rw [← tiltLaw_inv β, integral_map measurable_inv.aemeasurable hm.aestronglyMeasurable]
  have hchar (x : SU2) : su2CharOnSU2 n (u * x⁻¹) = su2CharOnSU2 n (x⁻¹ * u) :=
    su2CharOnSU2_mul_comm n u x⁻¹
  simp_rw [hchar]
  have he : (fun x => ENNReal.ofReal (tiltDensity β x)) =
      fun x => ((tiltDensity β x).toNNReal : ℝ≥0∞) := by
    funext x
    rfl
  rw [tiltLaw, he, integral_withDensity_eq_integral_smul (measurable_tiltDensity β).real_toNNReal]
  change (∫ x, (Real.toNNReal (tiltDensity β x) : ℝ) * su2CharOnSU2 n (x⁻¹ * u) ∂su2Haar) = _
  simpa only [Real.coe_toNNReal _ (tiltDensity_nonneg β _)] using haarTilt_character β n u


private theorem integrable_shifted_character (n : ℕ) (u : SU2) (μ : Measure SU2)
    [IsFiniteMeasure μ] : Integrable (fun x => su2CharOnSU2 n (u * x)) μ :=
  Integrable.of_bound
    ((measurable_su2CharOnSU2 n).comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    (n + 1) (.of_forall fun x => abs_su2CharOnSU2_le n (u * x))

/-- The spin multiplier for any number of independent link tilts is the
product of the one-link multipliers. -/
theorem integral_orderedLaw_character (β : ℝ) (n k : ℕ) (u : SU2) :
    (∫ x, su2CharOnSU2 n (u * x) ∂orderedLaw k (fun _ => tiltLaw β)) =
      wilsonCharRatio β n ^ k * su2CharOnSU2 n u := by
  induction k generalizing u with
  | zero => simp [orderedLaw, integral_dirac]
  | succ k ih =>
    change (∫ x, su2CharOnSU2 n (u * x) ∂(tiltLaw β ∗ₘ orderedLaw k (fun _ => tiltLaw β))) = _
    rw [integral_mconv (integrable_shifted_character n u _)]
    simp_rw [← mul_assoc u, ih]
    rw [integral_const_mul, integral_tiltLaw_character, pow_succ, mul_assoc]

/-- Taking an oriented product of independent Wilson link updates multiplies
each spin character by one copy of its normalized character ratio per link. -/
theorem integral_orientedProduct_character (β : ℝ) (n k : ℕ) (a : Fin k → SU2)
    (forward : Fin k → Bool) :
    (∫ x, su2CharOnSU2 n (orderedMul k (fun i => oriented (forward i) (x i)))
      ∂Measure.pi (fun i => Measure.dirac (a i) ∗ₘ tiltLaw β)) =
        wilsonCharRatio β n ^ k * su2CharOnSU2 n (orderedMul k (fun i => oriented (forward i) (a i))) := by
  let X (x : Fin k → SU2) := orderedMul k (fun i => oriented (forward i) (x i))
  have hX : Measurable X := (measurable_orderedMul k).comp
    (measurable_pi_lambda _ fun i => (measurable_oriented _).comp (measurable_pi_apply i))
  have hmap :
      (Measure.pi (fun i => Measure.dirac (a i) ∗ₘ tiltLaw β)).map X =
        Measure.dirac (X a) ∗ₘ orderedLaw k (fun _ => tiltLaw β) := by
    simpa [X, Function.comp_def] using map_oriented_product (fun i => Measure.dirac (a i) ∗ₘ tiltLaw β)
      a (fun _ => 1) forward (fun _ => β) (fun _ => rfl)
  change (∫ x, su2CharOnSU2 n (X x) ∂_) = wilsonCharRatio β n ^ k * su2CharOnSU2 n (X a)
  have hmul : Measurable (fun y => X a * y) := measurable_const.mul measurable_id
  rw [← integral_map hX.aemeasurable (measurable_su2CharOnSU2 n).aestronglyMeasurable, hmap,
    Measure.dirac_mconv, integral_map hmul.aemeasurable
      (measurable_su2CharOnSU2 n).aestronglyMeasurable]
  exact integral_orderedLaw_character β n k (X a)


private theorem measurePreserving_select {I J : Type*} [Fintype I] [Fintype J]
    (μ : J → Measure SU2) [∀ j, IsProbabilityMeasure (μ j)]
    (e : I → J) (he : Function.Injective e) :
    MeasurePreserving (fun (x : J → SU2) i => x (e i))
      (Measure.pi μ) (Measure.pi (fun i => μ (e i))) := by
  classical
  let p : J → Prop := fun j => j ∈ Set.range e
  letI : DecidablePred p := Classical.decPred p
  letI : Fintype {j : J // p j} := Subtype.fintype p
  letI : Fintype {j : J // ¬ p j} := Subtype.fintype _
  let r : I ≃ {j : J // p j} := Equiv.ofInjective e he
  have hr : MeasurePreserving (fun (f : {j : J // p j} → SU2) i => f (r i))
      (Measure.pi (fun j : {j : J // p j} => μ j)) (Measure.pi (fun i => μ (e i))) := by
    have h := measurePreserving_piCongrLeft (fun i => μ (e i)) r.symm
    have hfun : ⇑(MeasurableEquiv.piCongrLeft (fun _ : I => SU2) r.symm) =
        fun (f : {j : J // p j} → SU2) (i : I) => f (r i) := by
      funext f i
      simpa [MeasurableEquiv.piCongrLeft] using
        Equiv.piCongrLeft_apply_apply (fun _ : I => SU2) r.symm f (r i)
    have hμ : (fun j : {j : J // p j} => μ (e (r.symm j))) = (fun j : {j : J // p j} => μ j) := by
      funext j
      exact congrArg (μ ∘ Subtype.val) (r.apply_symm_apply j)
    rwa [hfun, hμ] at h
  have hs := measurePreserving_piEquivPiSubtypeProd μ p
  have hf := measurePreserving_fst (μ := Measure.pi (fun j : {j : J // p j} => μ j))
    (ν := Measure.pi (fun j : {j : J // ¬ p j} => μ j))
  exact hr.comp (hf.comp hs)

open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.SU2PeriodicAllLinksHaarBridge
open MathIR.YM.SU2BipartiteDecimationTwoScaleMixing (pi_withDensity_eq)

/-- The ordered positive links underlying the canonical plaquette boundary. -/
def plaquetteEdges (S : SpatialSlice) (p : S.Plaq) : Fin 4 → S.Edge :=
  [S.p0 p, S.p1 p, S.p2 p, S.p3 p].get

private def plaquetteForward (i : Fin 4) : Bool := decide (i.val < 2)

/-- The spin character of the actual matrix-valued Wilson plaquette. -/
def plaquetteCharacter (S : SpatialSlice) (p : S.Plaq) (n : ℕ) (U : SpatialConfig S) : ℝ :=
  su2CharOnSU2 n (su2MatToSU2 (CanonicalTransferOperatorVacuum.plaqHolonomy S U p))

private theorem transport_plaquette (S : SpatialSlice) (p : S.Plaq) (U : SpatialConfig S) :
    orderedMul 4 (fun i =>
      oriented (plaquetteForward i) (su2MatToSU2 (U (plaquetteEdges S p i)))) =
        su2MatToSU2 (CanonicalTransferOperatorVacuum.plaqHolonomy S U p) := by
  simp only [CanonicalTransferOperatorVacuum.plaqHolonomy, su2MatToSU2_mul, su2MatToSU2_inv]
  change su2MatToSU2 (U (S.p0 p)) * (su2MatToSU2 (U (S.p1 p)) *
      ((su2MatToSU2 (U (S.p2 p)))⁻¹ * ((su2MatToSU2 (U (S.p3 p)))⁻¹ * 1))) =
        su2MatToSU2 (U (S.p0 p)) * su2MatToSU2 (U (S.p1 p)) *
          (su2MatToSU2 (U (S.p2 p)))⁻¹ * (su2MatToSU2 (U (S.p3 p)))⁻¹
  simp [mul_assoc]

private theorem shiftedTilt_eq_withDensity (β : ℝ) (a : SU2) :
    Measure.dirac a ∗ₘ tiltLaw β =
      su2Haar.withDensity (fun x => ENNReal.ofReal (tiltDensity β (a⁻¹ * x))) := by
  rw [Measure.dirac_mconv]
  change (su2Haar.withDensity _).map (MeasurableEquiv.mulLeft a) = _
  exact map_haar_withDensity _ (measurePreserving_mul_left a) _ (measurable_tiltDensity β).ennreal_ofReal

private theorem matrixKineticDensity_eq_prod (S : SpatialSlice) (β : ℝ) (U V : SpatialConfig S) :
    Real.exp (β * interSliceKinetic S U V) / wilsonCharCoeff β 0 ^ Fintype.card S.Edge =
      ∏ e : S.Edge, tiltDensity β ((su2MatToSU2 (U e))⁻¹ * su2MatToSU2 (V e)) := by
  rw [interSliceKinetic, Finset.mul_sum, Real.exp_sum]
  simp only [tiltDensity, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  congr 2
  have h : SU2.halfTr ((su2MatToSU2 (U e))⁻¹ * su2MatToSU2 (V e)) =
      SU2.halfTr (su2MatToSU2 (U e) * (su2MatToSU2 (V e))⁻¹) := by
    calc
      _ = SU2.halfTr (((su2MatToSU2 (U e))⁻¹ * su2MatToSU2 (V e))⁻¹) :=
        (SU2.halfTr_inv _).symm
      _ = _ := by
        rw [mul_inv_rev, inv_inv]
        exact SU2.halfTr_mul_comm _ _
  rw [h]
  change _ = SU2.halfTr (SU2.mul (su2MatToSU2 (U e)) (SU2.inv (su2MatToSU2 (V e))))
  rw [← su2MatToSU2_inv, ← su2MatToSU2_mul, halfTr_su2MatToSU2]

/-- The spin character of a finite oriented word in the matrix links,
evaluated after transporting each link to the quaternion Wilson group. -/
def wordCharacter (S : SpatialSlice) {k : ℕ} (e : Fin k → S.Edge)
    (forward : Fin k → Bool) (n : ℕ) (U : SpatialConfig S) : ℝ :=
  su2CharOnSU2 n (orderedMul k (fun i => oriented (forward i) (su2MatToSU2 (U (e i)))))

/-- The normalized matrix Wilson kinetic row is the independent product
of translated one-link tilted laws after transporting each SU(2) link. -/
theorem integral_matrixKinetic_eq_pi_tilt (S : SpatialSlice) (β : ℝ) (U : SpatialConfig S)
    (g : (S.Edge → SU2) → ℝ) (hg : Measurable g) :
    (∫ V, (Real.exp (β * interSliceKinetic S U V) / wilsonCharCoeff β 0 ^ Fintype.card S.Edge) *
        g (fun e => su2MatToSU2 (V e)) ∂sliceHaar S) =
      ∫ x, g x ∂Measure.pi (fun e => Measure.dirac (su2MatToSU2 (U e)) ∗ₘ tiltLaw β) := by
  let a (e : S.Edge) := su2MatToSU2 (U e)
  let d (i : S.Edge) (x : SU2) := tiltDensity β ((a i)⁻¹ * x)
  let D (x : S.Edge → SU2) := ∏ i : S.Edge, d i (x i)
  let q : SpatialConfig S → S.Edge → SU2 := fun V i => su2MatToSU2 (V i)
  let μ (i : S.Edge) := Measure.dirac (a i) ∗ₘ tiltLaw β
  haveI (i : S.Edge) : IsProbabilityMeasure (μ i) := by dsimp [μ]; infer_instance
  have hd (i : S.Edge) : Measurable (d i) :=
    (measurable_tiltDensity β).comp (measurable_const.mul measurable_id)
  have hD : Measurable D :=
    Finset.measurable_prod _ fun i _ => (hd i).comp (measurable_pi_apply i)
  have hq : MeasurePreserving q (sliceHaar S) (Measure.pi (fun _ : S.Edge => su2Haar)) := by
    refine measurePreserving_pi _ _ fun _ => ?_
    rw [← MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.su2HaarOnSU2_eq_su2Haar]
    exact measurePreserving_su2MatToSU2
  have hμ (i : S.Edge) : μ i = su2Haar.withDensity (fun x => ENNReal.ofReal (d i x)) :=
    shiftedTilt_eq_withDensity β (a i)
  haveI (i : S.Edge) : SigmaFinite (su2Haar.withDensity (fun x => ENNReal.ofReal (d i x))) := by
    rw [← hμ i]
    infer_instance
  have hm : Measure.pi μ =
      (Measure.pi (fun _ : S.Edge => su2Haar)).withDensity (fun x => ENNReal.ofReal (D x)) := by
    rw [show μ = (fun i => su2Haar.withDensity (fun x => ENNReal.ofReal (d i x))) from funext hμ]
    rw [pi_withDensity_eq _ _ (fun i => (hd i).ennreal_ofReal)]
    congr 1
    funext x
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => tiltDensity_nonneg β ((a i)⁻¹ * x i))).symm
  have hD_nonneg (x : S.Edge → SU2) : 0 ≤ D x :=
    Finset.prod_nonneg fun i _ => tiltDensity_nonneg β ((a i)⁻¹ * x i)
  have hweighted : (∫ x, D x * g x ∂Measure.pi (fun _ : S.Edge => su2Haar)) =
      ∫ x, g x ∂Measure.pi μ := by
    rw [hm]
    change _ = ∫ x, g x ∂((Measure.pi (fun _ : S.Edge => su2Haar)).withDensity
      (fun x => (Real.toNNReal (D x) : ℝ≥0∞)))
    rw [integral_withDensity_eq_integral_smul hD.real_toNNReal]
    change _ = ∫ x, (Real.toNNReal (D x) : ℝ) * g x ∂_
    simp_rw [Real.coe_toNNReal _ (hD_nonneg _)]
  have hmatrix : (fun V => (Real.exp (β * interSliceKinetic S U V) /
      wilsonCharCoeff β 0 ^ Fintype.card S.Edge) * g (q V)) =
        fun V => D (q V) * g (q V) := by
    funext V
    rw [matrixKineticDensity_eq_prod]
  let F (x : S.Edge → SU2) := D x * g x
  rw [hmatrix]
  change (∫ V, F (q V) ∂sliceHaar S) = _
  rw [← integral_map hq.measurable.aemeasurable (show Measurable F from hD.mul hg).aestronglyMeasurable,
    hq.map_eq]
  change (∫ x, D x * g x ∂Measure.pi (fun _ : S.Edge => su2Haar)) = _
  rw [hweighted]

/-- A distinct-link oriented word acquires one exact kinetic multiplier for
each of its links. The word need not be closed. -/
theorem integral_matrixKinetic_wordCharacter (S : SpatialSlice) (β : ℝ)
    {k : ℕ} (e : Fin k → S.Edge) (he : Function.Injective e) (forward : Fin k → Bool)
    (n : ℕ) (U : SpatialConfig S) :
    (∫ V, (Real.exp (β * interSliceKinetic S U V) / wilsonCharCoeff β 0 ^ Fintype.card S.Edge) *
      wordCharacter S e forward n V ∂sliceHaar S) =
        wilsonCharRatio β n ^ k * wordCharacter S e forward n U := by
  let a (e : S.Edge) := su2MatToSU2 (U e)
  let μ (e : S.Edge) := Measure.dirac (a e) ∗ₘ tiltLaw β
  haveI (i : S.Edge) : IsProbabilityMeasure (μ i) := by dsimp [μ]; infer_instance
  let g (x : S.Edge → SU2) := su2CharOnSU2 n
    (orderedMul k (fun i => oriented (forward i) (x (e i))))
  have hg : Measurable g :=
    (measurable_su2CharOnSU2 n).comp ((measurable_orderedMul k).comp
      (measurable_pi_lambda _ fun i => (measurable_oriented _).comp (measurable_pi_apply (e i))))
  change (∫ V, (Real.exp (β * interSliceKinetic S U V) / wilsonCharCoeff β 0 ^ Fintype.card S.Edge) *
    g (fun i => su2MatToSU2 (V i)) ∂sliceHaar S) = _
  rw [integral_matrixKinetic_eq_pi_tilt S β U g hg]
  let f (x : Fin k → SU2) := su2CharOnSU2 n
    (orderedMul k (fun i => oriented (forward i) (x i)))
  have hf : Measurable f := (measurable_su2CharOnSU2 n).comp
    ((measurable_orderedMul k).comp (measurable_pi_lambda _ fun i =>
      (measurable_oriented (forward i)).comp (measurable_pi_apply i)))
  let select := fun (x : S.Edge → SU2) i => x (e i)
  have hs : MeasurePreserving select (Measure.pi μ) (Measure.pi (fun i => μ (e i))) :=
    measurePreserving_select μ e he
  change (∫ x, f (select x) ∂Measure.pi μ) = _
  rw [← integral_map hs.measurable.aemeasurable hf.aestronglyMeasurable, hs.map_eq]
  exact integral_orientedProduct_character β n k (a ∘ e) forward

/-- Two distinct-link words on disjoint edge sets have independent character
updates in the normalized Wilson kinetic row. -/
theorem integral_matrixKinetic_twoWordCharacters (S : SpatialSlice) (β : ℝ)
    {k l : ℕ} (e : Fin k → S.Edge) (f : Fin l → S.Edge)
    (hef : Function.Injective (Sum.elim e f)) (forward : Fin k → Bool)
    (forward' : Fin l → Bool) (n m : ℕ) (U : SpatialConfig S) :
    (∫ V, (Real.exp (β * interSliceKinetic S U V) / wilsonCharCoeff β 0 ^ Fintype.card S.Edge) *
      (wordCharacter S e forward n V * wordCharacter S f forward' m V) ∂sliceHaar S) =
      (wilsonCharRatio β n ^ k * wordCharacter S e forward n U) *
        (wilsonCharRatio β m ^ l * wordCharacter S f forward' m U) := by
  let a (i : S.Edge) := su2MatToSU2 (U i)
  let μ (i : S.Edge) := Measure.dirac (a i) ∗ₘ tiltLaw β
  haveI (i : S.Edge) : IsProbabilityMeasure (μ i) := by dsimp [μ]; infer_instance
  let F (x : Fin k → SU2) := su2CharOnSU2 n
    (orderedMul k (fun i => oriented (forward i) (x i)))
  let G (x : Fin l → SU2) := su2CharOnSU2 m
    (orderedMul l (fun i => oriented (forward' i) (x i)))
  have hF : Measurable F := (measurable_su2CharOnSU2 n).comp
    ((measurable_orderedMul k).comp (measurable_pi_lambda _ fun i =>
      (measurable_oriented _).comp (measurable_pi_apply i)))
  have hG : Measurable G := (measurable_su2CharOnSU2 m).comp
    ((measurable_orderedMul l).comp (measurable_pi_lambda _ fun i =>
      (measurable_oriented _).comp (measurable_pi_apply i)))
  let pick (x : S.Edge → SU2) : (Fin k → SU2) × (Fin l → SU2) := (x ∘ e, x ∘ f)
  let Q (v : (Fin k → SU2) × (Fin l → SU2)) : ℝ := F v.1 * G v.2
  let g (x : S.Edge → SU2) : ℝ := Q (pick x)
  have hpick : MeasurePreserving pick (Measure.pi μ)
      ((Measure.pi fun i => μ (e i)).prod (Measure.pi fun j => μ (f j))) := by
    have hselect := measurePreserving_select μ (Sum.elim e f) hef
    have hsplit := measurePreserving_sumPiEquivProdPi
      (X := fun _ : Fin k ⊕ Fin l => SU2) (fun i => μ (Sum.elim e f i))
    exact hsplit.comp hselect
  have hQ : Measurable Q := (hF.comp measurable_fst).mul (hG.comp measurable_snd)
  change (∫ V, (Real.exp (β * interSliceKinetic S U V) / wilsonCharCoeff β 0 ^ Fintype.card S.Edge) *
    g (fun i => su2MatToSU2 (V i)) ∂sliceHaar S) = _
  rw [integral_matrixKinetic_eq_pi_tilt S β U g (hQ.comp hpick.measurable)]
  change (∫ x, Q (pick x) ∂Measure.pi μ) = _
  rw [← integral_map hpick.measurable.aemeasurable hQ.aestronglyMeasurable, hpick.map_eq]
  change (∫ x, F x.1 * G x.2 ∂((Measure.pi fun i => μ (e i)).prod
    (Measure.pi fun j => μ (f j)))) = _
  rw [integral_prod_mul]
  exact congrArg₂ (· * ·) (integral_orientedProduct_character β n k (a ∘ e) forward)
    (integral_orientedProduct_character β m l (a ∘ f) forward')

/-- On any plaquette with four distinct links, the matrix Wilson kinetic factor
acts on its spin character by the fourth power of the exact one-link ratio. -/
theorem integral_matrixKinetic_plaquetteCharacter (S : SpatialSlice) (β : ℝ)
    (p : S.Plaq) (hp : Function.Injective (plaquetteEdges S p))
    (n : ℕ) (U : SpatialConfig S) :
    (∫ V, (Real.exp (β * interSliceKinetic S U V) / wilsonCharCoeff β 0 ^ Fintype.card S.Edge) *
      plaquetteCharacter S p n V ∂sliceHaar S) =
        wilsonCharRatio β n ^ 4 * plaquetteCharacter S p n U := by
  have h (V : SpatialConfig S) :
      wordCharacter S (plaquetteEdges S p) plaquetteForward n V = plaquetteCharacter S p n V :=
    congrArg (su2CharOnSU2 n) (transport_plaquette S p V)
  simpa only [h] using
    integral_matrixKinetic_wordCharacter S β (plaquetteEdges S p) hp plaquetteForward n U

/-- Every plaquette of the side-three torus has the exact kinetic character multiplier. -/
theorem integral_sideThreeKinetic_plaquetteCharacter (β : ℝ)
    (p : (spatialTorus3D 3).Plaq) (n : ℕ) (U : SpatialConfig (spatialTorus3D 3)) :
    (∫ V, (Real.exp (β * interSliceKinetic (spatialTorus3D 3) U V) /
      wilsonCharCoeff β 0 ^ Fintype.card (spatialTorus3D 3).Edge) *
      plaquetteCharacter (spatialTorus3D 3) p n V ∂sliceHaar (spatialTorus3D 3)) =
        wilsonCharRatio β n ^ 4 * plaquetteCharacter (spatialTorus3D 3) p n U :=
  integral_matrixKinetic_plaquetteCharacter _ β p
    (List.Nodup.injective_get (SU2SlicePolynomialFeatureDensity.sideThreeBoundary_nodup p)) n U


open MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling
open MathIR.YM.SU2NonAbelianHigherValencePolymer (su2MatChar)

/-- The matrix Haar normalization used in the conjugated ground equation
equals the coefficient of the trivial Wilson character. -/
theorem kineticLinkZ_eq_wilsonCharCoeff_zero (β : ℝ) :
    kineticLinkZ β = wilsonCharCoeff β 0 := by
  have h : Continuous (fun x : ℝ => Real.exp (β * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [kineticLinkZ, SU2HaarWeylPushforward.su2Haar_integral_halfReTr_eq_su2WeylAvg h]
  simp [wilsonCharCoeff, su2Char]

/-- The normalized density in the conjugated ground equation uses the same
product of single-link normalizers as character convolution. -/
theorem kineticDensity_eq_charNormalized (S : SpatialSlice) (β : ℝ) (U V : SpatialConfig S) :
    kineticDensity S β U V =
      Real.exp (β * interSliceKinetic S U V) / wilsonCharCoeff β 0 ^ Fintype.card S.Edge := by
  simp only [kineticDensity, kineticZ, kineticLinkZ_eq_wilsonCharCoeff_zero]

/-- The ordered matrix holonomy of an oriented word in spatial links. -/
def wordHolonomy (S : SpatialSlice) {k : ℕ} (e : Fin k → S.Edge)
    (forward : Fin k → Bool) (U : SpatialConfig S) : MathIR.Bridge.CompactGroupOSInstantiation.SU2Mat :=
  (List.ofFn (fun i => if forward i then U (e i) else (U (e i))⁻¹)).prod

private theorem transport_word {k : ℕ}
    (u : Fin k → MathIR.Bridge.CompactGroupOSInstantiation.SU2Mat) (forward : Fin k → Bool) :
    orderedMul k (fun i => oriented (forward i) (su2MatToSU2 (u i))) =
      su2MatToSU2 ((List.ofFn (fun i => if forward i then u i else (u i)⁻¹)).prod) := by
  induction k with
  | zero => exact su2MatToSU2_one.symm
  | succ k ih =>
    rw [orderedMul, List.ofFn_succ, List.prod_cons, su2MatToSU2_mul]
    change oriented (forward 0) (su2MatToSU2 (u 0)) *
        orderedMul k (fun i => oriented (forward i.succ) (su2MatToSU2 (u i.succ))) =
      su2MatToSU2 (if forward 0 then u 0 else (u 0)⁻¹) * _
    rw [ih (fun i => u i.succ) (fun i => forward i.succ)]
    cases forward 0
    · simp [oriented, su2MatToSU2_inv]
      rfl
    · simp [oriented]

theorem wordCharacter_eq_su2MatChar (S : SpatialSlice) {k : ℕ}
    (e : Fin k → S.Edge) (forward : Fin k → Bool) (n : ℕ) (U : SpatialConfig S) :
    wordCharacter S e forward n U = su2MatChar n (wordHolonomy S e forward U) := by
  rw [wordCharacter, wordHolonomy, transport_word (fun i => U (e i)),
    su2CharOnSU2_eq_su2Char_arccos, halfTr_su2MatToSU2, su2MatChar]

/-- Exact matrix character action for any distinct-link oriented word, using
the normalized kinetic density of the conjugated physical ground equation. -/
theorem integral_kineticDensity_word_su2MatChar (S : SpatialSlice) (β : ℝ) {k : ℕ}
    (e : Fin k → S.Edge) (he : Function.Injective e) (forward : Fin k → Bool)
    (n : ℕ) (U : SpatialConfig S) :
    (∫ V, kineticDensity S β U V * su2MatChar n (wordHolonomy S e forward V) ∂sliceHaar S) =
      wilsonCharRatio β n ^ k * su2MatChar n (wordHolonomy S e forward U) := by
  simpa only [wordCharacter_eq_su2MatChar, kineticDensity_eq_charNormalized] using
    integral_matrixKinetic_wordCharacter S β e he forward n U

/-- The quaternion character of the plaquette is the existing matrix character
used in the physical Haar moment identities. -/
theorem plaquetteCharacter_eq_su2MatChar (S : SpatialSlice) (p : S.Plaq) (n : ℕ)
    (U : SpatialConfig S) :
    plaquetteCharacter S p n U = su2MatChar n (CanonicalTransferOperatorVacuum.plaqHolonomy S U p) := by
  rw [plaquetteCharacter, su2CharOnSU2_eq_su2Char_arccos, halfTr_su2MatToSU2, su2MatChar]

/-- The kinetic density of the conjugated ground equation diagonalizes the
matrix plaquette character used in the Haar moment computation. -/
theorem integral_kineticDensity_su2MatChar (S : SpatialSlice) (β : ℝ) (p : S.Plaq)
    (hp : Function.Injective (plaquetteEdges S p)) (n : ℕ) (U : SpatialConfig S) :
    (∫ V, kineticDensity S β U V * su2MatChar n (CanonicalTransferOperatorVacuum.plaqHolonomy S V p)
      ∂sliceHaar S) =
        wilsonCharRatio β n ^ 4 * su2MatChar n (CanonicalTransferOperatorVacuum.plaqHolonomy S U p) := by
  simpa only [← plaquetteCharacter_eq_su2MatChar, kineticDensity_eq_charNormalized] using
    integral_matrixKinetic_plaquetteCharacter S β p hp n U

/-- Exact matrix character diagonalization on every side-three plaquette
for the same matrix kinetic density used in the conjugated ground equation. -/
theorem integral_sideThreeKineticDensity_su2MatChar (β : ℝ) (p : (spatialTorus3D 3).Plaq)
    (n : ℕ) (U : SpatialConfig (spatialTorus3D 3)) :
    (∫ V, kineticDensity (spatialTorus3D 3) β U V *
      su2MatChar n (CanonicalTransferOperatorVacuum.plaqHolonomy (spatialTorus3D 3) V p)
      ∂sliceHaar (spatialTorus3D 3)) =
        wilsonCharRatio β n ^ 4 *
          su2MatChar n (CanonicalTransferOperatorVacuum.plaqHolonomy (spatialTorus3D 3) U p) := by
  simpa only [← plaquetteCharacter_eq_su2MatChar, kineticDensity_eq_charNormalized] using
    integral_sideThreeKinetic_plaquetteCharacter β p n U

/-- The same disjoint-word factorization for two physical plaquette characters. -/
theorem integral_kineticDensity_twoPlaquette_su2MatChar (S : SpatialSlice) (β : ℝ)
    (p q : S.Plaq) (hpq : Function.Injective (Sum.elim (plaquetteEdges S p) (plaquetteEdges S q)))
    (n m : ℕ) (U : SpatialConfig S) :
    (∫ V, kineticDensity S β U V *
      (su2MatChar n (CanonicalTransferOperatorVacuum.plaqHolonomy S V p) *
        su2MatChar m (CanonicalTransferOperatorVacuum.plaqHolonomy S V q)) ∂sliceHaar S) =
      (wilsonCharRatio β n ^ 4 * su2MatChar n (CanonicalTransferOperatorVacuum.plaqHolonomy S U p)) *
        (wilsonCharRatio β m ^ 4 * su2MatChar m (CanonicalTransferOperatorVacuum.plaqHolonomy S U q)) := by
  have h (r : S.Plaq) (j : ℕ) (V : SpatialConfig S) :
      wordCharacter S (plaquetteEdges S r) plaquetteForward j V =
        su2MatChar j (CanonicalTransferOperatorVacuum.plaqHolonomy S V r) :=
    (congrArg (su2CharOnSU2 j) (transport_plaquette S r V)).trans
      (plaquetteCharacter_eq_su2MatChar S r j V)
  simpa only [h, kineticDensity_eq_charNormalized] using
    integral_matrixKinetic_twoWordCharacters S β (plaquetteEdges S p) (plaquetteEdges S q)
      hpq plaquetteForward plaquetteForward n m U

#print axioms integral_kineticDensity_twoPlaquette_su2MatChar

#print axioms integral_tiltLaw_character
#print axioms integral_orientedProduct_character
#print axioms integral_kineticDensity_word_su2MatChar
#print axioms integral_matrixKinetic_plaquetteCharacter
#print axioms integral_sideThreeKinetic_plaquetteCharacter
#print axioms integral_sideThreeKineticDensity_su2MatChar

end MathIR.YM.SU2WilsonPlaquetteTensorConvolution
