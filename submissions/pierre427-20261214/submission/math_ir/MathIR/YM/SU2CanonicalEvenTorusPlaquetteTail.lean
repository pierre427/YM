import MathIR.YM.CanonicalSU2WilsonMeasure
import MathIR.YM.CanonicalSU2WilsonTrunkBridge
import MathIR.YM.SU2LocalPlaquetteUVLocalizationBridge

/-! The normalized even-torus plaquette estimate in canonical Wilson coordinates. -/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2CanonicalEvenTorusPlaquetteTail

open MeasureTheory
open scoped ENNReal NNReal
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.CanonicalSU2Wilson
open MathIR.YM.SU2HaarWeylPushforward (su2Haar halfReTr continuous_halfReTr halfReTr_eq_coord0)
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
  (Torus4D TorusLink TorusPlaq torusStep torusShift torusPlaqHolonomy
    torusWilsonWeight torusWilsonZ torusWilsonExpect)
open MathIR.YM.SU2WilsonMeasureAndGauge (SU2)
open MathIR.YM.CanonicalSU2WilsonTrunkBridge
  (su2MulEquiv su2MeasurableEquiv measurePreserving_physToGauge halfTr_physToGauge su2MeasurableEquiv_symm_apply)
open MathIR.YM.SU2LocalPlaquetteUVLocalization (torus_single_plaq_exp_moment_bound)

variable {m : ℕ} [NeZero (2*m)]

private def siteEquiv (m : ℕ) [NeZero (2*m)] : Site (2*m) ≃ Torus4D m :=
  Equiv.piCongrRight (fun _ => (ZMod.finEquiv (2*m)).toEquiv)

/-- The canonical and native even-periodic oriented links have the same coordinates. -/
def linkEquiv (m : ℕ) [NeZero (2*m)] : Link (2*m) ≃ TorusLink m :=
  (siteEquiv m).prodCongr (Equiv.refl _)

/-- Canonical and native even-periodic plaquettes have the same base and orientation. -/
def faceEquiv (m : ℕ) [NeZero (2*m)] : Plaq (2*m) ≃ TorusPlaq m :=
  (siteEquiv m).prodCongr (Equiv.refl _)

private theorem siteEquiv_shift (hL : 3 ≤ 2*m) (x : Site (2*m)) (ν : Fin 4) :
    siteEquiv m (shiftSite (2*m) hL x ν) = torusStep (siteEquiv m x) ν := by
  funext i
  by_cases hi : i = ν
  · subst i
    change ZMod.finEquiv (2*m) (shiftSite (2*m) hL x ν ν) =
      Function.update (siteEquiv m x) ν ((siteEquiv m x) ν + 1) ν
    rw [Function.update_self]
    change ZMod.finEquiv (2*m) (shiftSite (2*m) hL x ν ν) =
      ZMod.finEquiv (2*m) (x ν) + 1
    rw [← map_one (ZMod.finEquiv (2*m)), ← map_add]
    congr 1
    apply Fin.ext
    simp only [shiftSite, ↓reduceIte, Fin.val_add, Fin.val_one']
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2*m)]
  · change ZMod.finEquiv (2*m) (shiftSite (2*m) hL x ν i) =
      Function.update (siteEquiv m x) ν ((siteEquiv m x) ν + 1) i
    rw [Function.update_of_ne hi]
    simp only [shiftSite, hi, if_false]
    rfl

private def toGauge : SU2Mat ≃* SU2 :=
  su2MatMulEquivQuatSU2.trans su2MulEquiv.symm

private def toGaugeMeas : SU2Mat ≃ᵐ SU2 :=
  su2MatMeasurableEquivQuatSU2.trans su2MeasurableEquiv.symm

private theorem toGauge_halfTr (u : SU2Mat) :
    SU2.halfTr (toGauge u) = halfReTr u := by
  change SU2.halfTr (su2MeasurableEquiv.symm (su2MatHomeomorphQuatSU2 u)) = _
  rw [su2MeasurableEquiv_symm_apply, halfTr_physToGauge, halfReTr_eq_coord0]
  rfl

/-- Reindex a canonical matrix field as a quaternion field on the native even torus. -/
def configEquiv (m : ℕ) [NeZero (2*m)] :
    GaugeConfig (2*m) ≃ᵐ (TorusLink m → SU2) :=
  (MeasurableEquiv.piCongrLeft (fun _ : TorusLink m => SU2Mat) (linkEquiv m)).trans
    (MeasurableEquiv.piCongrRight (fun _ => toGaugeMeas))

private theorem configEquiv_apply_link (U : GaugeConfig (2*m)) (e : Link (2*m)) :
    configEquiv m U (linkEquiv m e) = toGauge (U e) := by
  change toGauge (MeasurableEquiv.piCongrLeft (fun _ : TorusLink m => SU2Mat) (linkEquiv m)
    U (linkEquiv m e)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => SU2Mat)]

/-- Agreement on a native link pulls back to agreement on the corresponding
canonical link, even if other links have been changed. -/
theorem configEquiv_symm_apply_eq_of_agree (U V : TorusLink m → SU2) (e : Link (2*m))
    (he : U (linkEquiv m e) = V (linkEquiv m e)) :
    (configEquiv m).symm U e = (configEquiv m).symm V e := by
  apply toGauge.injective
  rw [← configEquiv_apply_link, ← configEquiv_apply_link,
    MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]
  exact he

private theorem measurePreserving_configEquiv :
    MeasurePreserving (configEquiv m) (prodHaar (2*m))
      (MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.prodHaar (TorusLink m)) := by
  have hQ : MeasurePreserving su2MatMeasurableEquivQuatSU2 su2Haar
      MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2 :=
    ⟨su2MatMeasurableEquivQuatSU2.measurable, su2Haar_map_toQuatSU2_eq_canonicalHaarSU2⟩
  have h := measurePreserving_physToGauge.comp hQ
  exact (measurePreserving_pi (fun _ : TorusLink m => su2Haar)
    (fun _ => MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.su2Haar) (fun _ => h)).comp
      (measurePreserving_piCongrLeft (α := fun _ => SU2Mat) (fun _ => su2Haar) (linkEquiv m))

private theorem holonomy_configEquiv (hL : 3 ≤ 2*m) (U : GaugeConfig (2*m)) (p : Plaq (2*m)) :
    torusPlaqHolonomy (configEquiv m U) (faceEquiv m p) =
      toGauge (plaqHolonomy (2*m) hL U p) := by
  unfold torusPlaqHolonomy plaqHolonomy plaqLink1 plaqLink2 plaqLink3 plaqLink4
  change configEquiv m U (siteEquiv m p.1,p.2.1.1) *
    configEquiv m U (torusStep (siteEquiv m p.1) p.2.1.1,p.2.1.2) *
    (configEquiv m U (torusStep (siteEquiv m p.1) p.2.1.2,p.2.1.1))⁻¹ *
    (configEquiv m U (siteEquiv m p.1,p.2.1.2))⁻¹ = _
  rw [← siteEquiv_shift hL, ← siteEquiv_shift hL]
  change configEquiv m U (linkEquiv m (p.1,p.2.1.1)) *
    configEquiv m U (linkEquiv m (shiftSite (2*m) hL p.1 p.2.1.1,p.2.1.2)) *
    (configEquiv m U (linkEquiv m (shiftSite (2*m) hL p.1 p.2.1.2,p.2.1.1)))⁻¹ *
    (configEquiv m U (linkEquiv m (p.1,p.2.1.2)))⁻¹ = _
  simp only [configEquiv_apply_link, map_mul, map_inv]

/-- Reindexing the same native field in canonical coordinates preserves the
oriented plaquette half-trace. -/
theorem halfReTr_plaqHolonomy_configEquiv_symm (hL : 3 ≤ 2*m) (V : TorusLink m → SU2)
    (p : Plaq (2*m)) :
    halfReTr (plaqHolonomy (2*m) hL ((configEquiv m).symm V) p) =
      SU2.halfTr (torusPlaqHolonomy V (faceEquiv m p)) := by
  rw [← toGauge_halfTr, ← holonomy_configEquiv, MeasurableEquiv.apply_symm_apply]

private theorem weight_configEquiv (hL : 3 ≤ 2*m) (β : ℝ) (U : GaugeConfig (2*m)) :
    torusWilsonWeight m β (configEquiv m U) =
      Real.exp (-β * (Fintype.card (Plaq (2*m)) : ℝ)) * wilsonWeight (2*m) hL β U := by
  unfold torusWilsonWeight wilsonWeight wilsonAction
  rw [← (faceEquiv m).sum_comp, ← Real.exp_add]
  congr 1
  simp only [holonomy_configEquiv hL, toGauge_halfTr]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- Exact normalized Wilson expectation transport for arbitrary real
observables, including measurable event indicators. -/
theorem integral_canonicalWilsonMeasure_eq_torusWilsonExpect (hL : 3 ≤ 2*m) (β : ℝ)
    (F : (TorusLink m → SU2) → ℝ) :
    (∫ U, F (configEquiv m U) ∂canonicalWilsonMeasure (2*m) hL β) =
      torusWilsonExpect m β F := by
  let B := Real.exp (-β * (Fintype.card (Plaq (2*m)) : ℝ))
  let Z := wilsonZ (2*m) hL β
  let w := wilsonWeight (2*m) hL β
  have hZ : 0 < Z := wilsonZ_pos (2*m) hL β
  have hB : 0 < B := Real.exp_pos _
  have hmp := measurePreserving_configEquiv (m := m)
  have hZtorus : torusWilsonZ m β = B*Z := by
    unfold torusWilsonZ
    rw [← hmp.integral_comp' (g := torusWilsonWeight m β)]
    simp_rw [weight_configEquiv hL β]
    rw [integral_const_mul]
    rfl
  have hN : (∫ V, F V * torusWilsonWeight m β V ∂MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.prodHaar (TorusLink m)) =
      B * ∫ U, w U * F (configEquiv m U) ∂prodHaar (2*m) := by
    rw [← hmp.integral_comp' (g := fun V => F V * torusWilsonWeight m β V), ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
      change F (configEquiv m U) * torusWilsonWeight m β (configEquiv m U) =
        B*(w U*F (configEquiv m U))
      rw [weight_configEquiv hL β]
      ring)
  unfold torusWilsonExpect
  rw [hZtorus,hN]
  change (∫ U, F (configEquiv m U) ∂(prodHaar (2*m)).withDensity
    (fun U => ENNReal.ofReal (w U/Z))) = _
  have hm : Measurable (fun U => w U/Z) :=
    ((continuous_wilsonWeight (2*m) hL β).div_const _).measurable
  rw [show (fun U => ENNReal.ofReal (w U/Z)) =
    (fun U => ((Real.toNNReal (w U/Z) : ℝ≥0) : ℝ≥0∞)) from rfl,
    integral_withDensity_eq_integral_smul hm.real_toNNReal]
  have hCoeff (U : GaugeConfig (2*m)) : 0 ≤ w U/Z := div_nonneg (Real.exp_pos _).le hZ.le
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hCoeff _), smul_eq_mul]
  have hProd (U : GaugeConfig (2*m)) : w U/Z * F (configEquiv m U) =
      (w U*F (configEquiv m U))/Z := by ring
  simp_rw [hProd]
  rw [integral_div]
  field_simp [hB.ne', hZ.ne']

/-- Exponential moment for any elementary face on the canonical even periodic Wilson law. -/
theorem canonical_even_plaquette_exp_moment (hL : 3 ≤ 2*m) {β t : ℝ}
    (hβ : 1 ≤ β) (ht0 : 0 ≤ t) (htβ : t ≤ β) (p : Plaq (2*m)) :
    (∫ U, Real.exp (t*(1-halfReTr (plaqHolonomy (2*m) hL U p)))
      ∂canonicalWilsonMeasure (2*m) hL β) ≤ Real.exp 30 * β^6 := by
  have h := torus_single_plaq_exp_moment_bound m hβ ht0 htβ (faceEquiv m p)
  rw [← integral_canonicalWilsonMeasure_eq_torusWilsonExpect hL β] at h
  simpa only [holonomy_configEquiv hL, toGauge_halfTr] using h


/-- The exponential moment gives a volume-uniform one-face large-field probability. -/
theorem canonical_even_strict_plaquette_tail (hL : 3 ≤ 2*m) {β : ℝ} (hβ : 1 ≤ β)
    (p : Plaq (2*m)) (δ : ℝ) :
    (canonicalWilsonMeasure (2*m) hL β).real
      {U | δ < 1-halfReTr (plaqHolonomy (2*m) hL U p)} ≤
      Real.exp (30-β*δ) * β^6 := by
  let P := canonicalWilsonMeasure (2*m) hL β
  let d (U : GaugeConfig (2*m)) := 1-halfReTr (plaqHolonomy (2*m) hL U p)
  let A := {U | δ < d U}
  have hd : Continuous d := continuous_const.sub (continuous_halfReTr.comp (continuous_plaqHolonomy _ _ _))
  have hA : MeasurableSet A := measurableSet_lt measurable_const hd.measurable
  have he : Continuous (fun U => Real.exp (β*d U)) :=
    Real.continuous_exp.comp (continuous_const.mul hd)
  have hi := he.integrable_of_hasCompactSupport (μ := P) (HasCompactSupport.of_compactSpace _)
  have hM : Real.exp (β*δ) * P.real A ≤ ∫ U, Real.exp (β*d U) ∂P := by
    rw [← integral_indicator_one hA, ← integral_const_mul]
    refine integral_mono ((integrable_const _).indicator hA |>.const_mul _) hi (fun U => ?_)
    by_cases h : U ∈ A
    · rw [Set.indicator_of_mem h]
      change Real.exp (β*δ)*1 ≤ _
      rw [mul_one, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left h.le (by linarith)
    · rw [Set.indicator_of_notMem h]
      change Real.exp (β*δ)*0 ≤ _
      rw [mul_zero]
      exact Real.exp_nonneg _
  have h := hM.trans (canonical_even_plaquette_exp_moment hL hβ (by linarith) le_rfl p)
  apply (le_of_mul_le_mul_left ?_ (Real.exp_pos (β*δ)))
  calc
    Real.exp (β*δ) * P.real A ≤ Real.exp 30 * β^6 := h
    _ = Real.exp (β*δ) * (Real.exp (30-β*δ) * β^6) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring

#print axioms configEquiv_symm_apply_eq_of_agree
#print axioms integral_canonicalWilsonMeasure_eq_torusWilsonExpect
#print axioms canonical_even_plaquette_exp_moment

#print axioms halfReTr_plaqHolonomy_configEquiv_symm

end MathIR.YM.SU2CanonicalEvenTorusPlaquetteTail
