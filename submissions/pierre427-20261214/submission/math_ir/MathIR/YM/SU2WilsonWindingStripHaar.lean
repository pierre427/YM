import MathIR.YM.SU2WilsonWindingPivot
import MathIR.YM.SU2ThreeSliceSingleLinkTiltBridge

/-!
# Quantitative winding-strip mass from the exact Wilson link conditional

The winding mean is affine in a single Haar pivot. The middle-slice
conditional of that pivot has the original Wilson staple tilt. A shrinking
Haar cap bounds the tilt's normalized density with a power of the coupling.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonWindingStripHaar

open MeasureTheory Set ProbabilityTheory
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2ThreeSliceSingleLinkTilt
open MathIR.YM.SU2ThreeSlicePinnedDisintegration
open MathIR.YM.R2ZeroModeH2TransverseBandBridge (indicatorObs)
open MathIR.YM.SU2WilsonWindingOrbitChord
open MathIR.YM.SU2WilsonWindingPivot
open MathIR.YM.SU2WilsonLocalPlaqJumpMoment (updateEdge measurable_updateEdge)
open MathIR.YM.SU2VolumeUniformLocalDoobEscape (mergeOn)
open MathIR.YM.VacuumThreeSliceLawWitness
open scoped ENNReal

noncomputable section

def capLower (s : ℝ) : ℝ := s * Real.sqrt (s / 2) / Real.pi

/-- An upper bound on the normalized density of a Wilson one-link tilt of
norm at most six. It depends only on the coupling. -/
def stapleDensityBound (β : ℝ) : ℝ :=
  Real.exp 1 / capLower (1 + 6 * β)⁻¹

theorem stapleDensityBound_pos {β : ℝ} (hβ : 0 ≤ β) : 0 < stapleDensityBound β := by
  unfold stapleDensityBound capLower
  positivity

private theorem stapleDensityBound_nonneg {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ stapleDensityBound β :=
  (stapleDensityBound_pos hβ).le

private theorem haar_cap_lower {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    capLower s ≤ su2Haar.real {g | 1 - s ≤ halfReTr g} := by
  rw [measureReal_def, show {g : SU2Mat | 1 - s ≤ halfReTr g} = halfReTr ⁻¹' Ici (1 - s) from rfl,
    ← Measure.map_apply measurable_halfReTr measurableSet_Ici, map_halfReTr_su2Haar,
    weylSemicircleMeasure, withDensity_apply _ measurableSet_Ici]
  let J := Icc (1 - s) (1 - s / 2)
  have hJ : J ⊆ Ici (1 - s) := fun _ h => h.1
  have hlen : (1 - s / 2) - (1 - s) = s / 2 := by ring
  have hc : 0 ≤ capLower s := by unfold capLower; positivity
  have h := calc
    ENNReal.ofReal (capLower s) = ∫⁻ _ in J,
        ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (s / 2)) ∂volume := by
      rw [lintegral_const, Measure.restrict_apply_univ, show volume J =
        ENNReal.ofReal (s / 2) by rw [show J = Icc (1-s) (1-s/2) from rfl, Real.volume_Icc, hlen],
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold capLower
      ring
    _ ≤ ∫⁻ x in J, ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) ∂volume := by
      apply setLIntegral_mono_ae (by fun_prop)
      refine ae_of_all _ fun x hx => ENNReal.ofReal_le_ofReal ?_
      have hx₀ : 0 ≤ x := by linarith only [hs₁, hx.1]
      have hx₁ : x ≤ 1 := by linarith only [hs, hx.2]
      have hs2 : s / 2 ≤ 1 - x ^ 2 := by nlinarith only [hx.2, mul_nonneg hx₀ (sub_nonneg.mpr hx₁)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs2) (by positivity)
    _ ≤ _ := lintegral_mono_set hJ
  rw [← ENNReal.toReal_ofReal hc]
  exact ENNReal.toReal_mono (by
    rw [← withDensity_apply _ measurableSet_Ici, ← weylSemicircleMeasure, ← map_halfReTr_su2Haar]
    exact measure_ne_top _ _) h

/-- A rotated Haar cap gives a lower bound for the exact staple normalizer. -/
theorem exp_tilt_sub_one_mul_capLower_le_partition {β s : ℝ} (hβ : 0 ≤ β)
    (W : Fin 4 → ℝ) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (hsR : β * tiltNorm W * s ≤ 1) :
    Real.exp (β * tiltNorm W - 1) * capLower s ≤ singleLinkTiltZ β W := by
  let R := tiltNorm W
  let c := capLower s
  have hR : 0 ≤ R := tiltNorm_nonneg W
  have hdot (g : SU2Mat) : quatDot W (su2ToS3 g).1 = R * halfReTr ((tiltDir W)⁻¹ * g) := by
    by_cases h : 0 < R
    · exact quatDot_eq_tiltNorm_mul_halfReTr h g
    · have hR₀ : tiltNorm W = 0 := le_antisymm (le_of_not_gt h) hR
      have hw := (tiltNorm_eq_zero_iff W).1 hR₀
      simp [R, quatDot, hR₀, hw]
  let B : Set SU2Mat := {g | 1 - s ≤ halfReTr ((tiltDir W)⁻¹ * g)}
  have hB : MeasurableSet B := measurableSet_le measurable_const
    (measurable_halfReTr.comp (measurable_const.mul measurable_id))
  have hcap : c ≤ su2Haar.real B := by
    have hmp := measurePreserving_mul_left su2Haar ((tiltDir W)⁻¹)
    have hB' : MeasurableSet {g : SU2Mat | 1 - s ≤ halfReTr g} :=
      measurableSet_le measurable_const measurable_halfReTr
    unfold Measure.real
    rw [show B = (fun g : SU2Mat => (tiltDir W)⁻¹ * g) ⁻¹'
        {g | 1 - s ≤ halfReTr g} from rfl, hmp.measure_preimage hB'.nullMeasurableSet]
    exact haar_cap_lower hs hs₁
  let F := fun g : SU2Mat => Real.exp (β * quatDot W (su2ToS3 g).1)
  have hF : Integrable F su2Haar :=
    (continuous_exp_quatDot β W).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ Real.exp (β * R - 1) * su2Haar.real B := mul_le_mul_of_nonneg_left hcap (Real.exp_nonneg _)
    _ = ∫ _ in B, Real.exp (β * R - 1) ∂su2Haar := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ g in B, F g ∂su2Haar := by
      apply setIntegral_mono_on (integrable_const _).integrableOn hF.integrableOn hB
      intro g hg
      change 1 - s ≤ halfReTr ((tiltDir W)⁻¹ * g) at hg
      apply Real.exp_le_exp.mpr
      rw [hdot, ← mul_assoc]
      have h := mul_le_mul_of_nonneg_left hg (mul_nonneg hβ hR)
      linarith only [h, hsR]
    _ ≤ _ := setIntegral_le_integral hF (ae_of_all _ fun _ => Real.exp_nonneg _)

/-- A coupling-polynomial same-link comparison for the exact tilted Haar law. -/
theorem singleLinkTiltMeasure_real_le_stapleDensityBound
    {β : ℝ} (hβ : 0 ≤ β) (W : Fin 4 → ℝ) (hW : tiltNorm W ≤ 6)
    {A : Set SU2Mat} (hA : MeasurableSet A) :
    (singleLinkTiltMeasure β W).real A ≤ stapleDensityBound β * su2Haar.real A := by
  let R := tiltNorm W
  let s := (1 + 6 * β)⁻¹
  let c := capLower s
  have hb : 0 < 1 + 6 * β := by positivity
  have hs : 0 < s := inv_pos.mpr hb
  have hs₁ : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hc : 0 < c := by dsimp [c, capLower]; positivity
  have hR : 0 ≤ R := tiltNorm_nonneg W
  have hdot (g : SU2Mat) : quatDot W (su2ToS3 g).1 = R * halfReTr ((tiltDir W)⁻¹ * g) := by
    by_cases h : 0 < R
    · exact quatDot_eq_tiltNorm_mul_halfReTr h g
    · have hR₀ : tiltNorm W = 0 := le_antisymm (le_of_not_gt h) hR
      have hw := (tiltNorm_eq_zero_iff W).1 hR₀
      simp [R, quatDot, hR₀, hw]
  have hsR : β * R * s ≤ 1 := by
    change (β * R) * (1 + 6 * β)⁻¹ ≤ 1
    rw [← div_eq_mul_inv]
    exact (div_le_one hb).2 (by have := mul_le_mul_of_nonneg_left hW hβ; linarith)
  have hden : Real.exp (β * R - 1) * c ≤ singleLinkTiltZ β W :=
    exp_tilt_sub_one_mul_capLower_le_partition hβ W hs.le hs₁ hsR
  have hY (g : SU2Mat) :
      Real.exp (β * quatDot W (su2ToS3 g).1) / singleLinkTiltZ β W ≤ stapleDensityBound β := by
    have h1 : Real.exp (β * quatDot W (su2ToS3 g).1) ≤ Real.exp (β * R) := by
      apply Real.exp_le_exp.mpr
      rw [hdot, ← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg hβ hR) (halfReTr_mem_Icc _).2
    calc
      _ ≤ Real.exp (β * R) / (Real.exp (β * R - 1) * c) :=
        div_le_div₀ (Real.exp_nonneg _) h1 (mul_pos (Real.exp_pos _) hc) hden
      _ = stapleDensityBound β := by
        change _ = Real.exp 1 / c
        rw [div_mul_eq_div_div, ← Real.exp_sub]
        ring_nf
  have h := calc
    (singleLinkTiltMeasure β W) A = ∫⁻ g in A,
        ENNReal.ofReal (Real.exp (β * quatDot W (su2ToS3 g).1) / singleLinkTiltZ β W) ∂su2Haar := by
      rw [singleLinkTiltMeasure, withDensity_apply _ hA]
    _ ≤ ∫⁻ _ in A, ENNReal.ofReal (stapleDensityBound β) ∂su2Haar :=
      lintegral_mono fun g => ENNReal.ofReal_le_ofReal (hY g)
    _ = ENNReal.ofReal (stapleDensityBound β) * su2Haar A := by
      rw [lintegral_const, Measure.restrict_apply_univ]
  have hfin : ENNReal.ofReal (stapleDensityBound β) * su2Haar A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hh := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (stapleDensityBound_nonneg hβ)] at hh
  exact hh

#print axioms singleLinkTiltMeasure_real_le_stapleDensityBound

/-- A translated Haar half-trace assigns each interval at most its length times \(2 / \pi\). -/
theorem su2Haar_halfReTr_Icc_le (W : SU2Mat) {a b : ℝ} (hab : a ≤ b) :
    su2Haar.real {g | halfReTr (g * W) ∈ Icc a b} ≤ (2 / Real.pi) * (b - a) := by
  let J : Set ℝ := Icc a b
  have hJ : MeasurableSet J := measurableSet_Icc
  let A : Set SU2Mat := halfReTr ⁻¹' J
  have hA : MeasurableSet A := hJ.preimage measurable_halfReTr
  have hmp := measurePreserving_mul_right su2Haar W
  have hset : su2Haar {g | halfReTr (g * W) ∈ Icc a b} = weylSemicircleMeasure J := by
    change su2Haar ((fun g : SU2Mat => g * W) ⁻¹' A) = _
    rw [hmp.measure_preimage hA.nullMeasurableSet, ← map_halfReTr_su2Haar,
      Measure.map_apply measurable_halfReTr hJ]
  have h := calc
    weylSemicircleMeasure J =
        ∫⁻ x in J, ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x^2)) ∂volume := by
      rw [weylSemicircleMeasure, withDensity_apply _ hJ]
    _ ≤ ∫⁻ _ in J, ENNReal.ofReal (2 / Real.pi) ∂volume := by
      refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
      exact mul_le_of_le_one_right (by positivity) (calc
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg x])
        _ = 1 := Real.sqrt_one)
    _ = ENNReal.ofReal ((2 / Real.pi) * (b - a)) := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.ofReal_mul (by positivity)]
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.mpr hab))] at hh
  rw [measureReal_def, hset]
  exact hh

variable {L : ℕ} [NeZero L]
local notation "Slice" => spatialTorus3D L
local notation "Cfg" => SpatialConfig Slice
local notation "Triple" => (Cfg × Cfg) × Cfg

/-- A one-link interval estimate lifts to the stationary winding mean by
the exact conditional law. The transverse area is the affine scale of the
winding readout. -/
theorem groundStateMeasure_meanWinding_Icc_le_of_linkTilt {β C : ℝ} (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (d : Fin 3) {a b : ℝ} (hab : a ≤ b)
    (hTilt : ∀ (w : Fin 4 → ℝ), tiltNorm w ≤ 6 → ∀ (V : SU2Mat) (x y : ℝ), x ≤ y →
      (singleLinkTiltMeasure β w).real {g | halfReTr (g * V) ∈ Icc x y} ≤ C * (y-x)) :
    (groundStateMeasure E).real {U | meanWinding d U ∈ Icc a b} ≤
      C * ((L : ℝ)^2 * (b-a)) := by
  classical
  let A : Set Cfg := {U | meanWinding d U ∈ Icc a b}
  have hA : MeasurableSet A := measurableSet_Icc.preimage (continuous_meanWinding d).measurable
  let f := indicatorObs A hA
  let H : Triple → ℝ := fun p => f p.1.2
  have hH : Measurable H := f.measurable'.comp (measurable_snd.comp measurable_fst)
  have hHi : Integrable H (threeSliceLaw E) := by
    refine Integrable.of_bound hH.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    change ‖A.indicator (fun _ => (1 : ℝ)) p.1.2‖ ≤ 1
    by_cases h : p.1.2 ∈ A <;> simp [h]
  have hMarg := (vacuumThreeSliceLaw_threeSliceLaw E).marg_0 f
  change (∫ p, H p ∂threeSliceLaw E) = ∫ U, f U ∂groundStateMeasure E at hMarg
  have hIndicator : (∫ U, f U ∂groundStateMeasure E) = (groundStateMeasure E).real A := by
    change (∫ U, A.indicator (fun _ => (1 : ℝ)) U ∂groundStateMeasure E) = _
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  rw [hIndicator] at hMarg
  rw [← hMarg, threeSliceLaw_singleLink_disintegration hL E (windingPivot d) hH hHi]
  let K := C * ((L : ℝ)^2 * (b-a))
  have hOuter : Integrable (fun p : Triple =>
      ∫ g, H ((p.1.1, updateEdge p.1.2 (windingPivot d) g), p.2)
        ∂singleLinkCondLaw β (windingPivot d) p.1.1 p.2 p.1.2) (threeSliceLaw E) := by
    let e := windingPivot (L := L) d
    have hm : Measurable (fun p : Triple =>
        ∫ g, H ((p.1.1, updateEdge p.1.2 e g), p.2)
          ∂singleLinkCondLaw β e p.1.1 p.2 p.1.2) := by
      have hp := (measurable_integral_pinnedThreeSliceMeasure Slice β {e} hH).comp
        (measurable_sliceExtProj Slice {e})
      simpa only [Function.comp_def, integral_pinnedThreeSliceMeasure_singleton_eq hL β e _ hH]
        using hp
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    let ν := singleLinkCondLaw β e p.1.1 p.2 p.1.2
    let B : Set SU2Mat := {g | updateEdge p.1.2 e g ∈ A}
    have hB : MeasurableSet B :=
      hA.preimage ((measurable_updateEdge e).comp (measurable_const.prodMk measurable_id))
    change ‖∫ g, B.indicator (fun _ => (1 : ℝ)) g ∂ν‖ ≤ 1
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ν.real B from ENNReal.toReal_nonneg)]
    exact (measureReal_mono (μ := ν) (Set.subset_univ B)).trans_eq probReal_univ
  have hBound (p : Triple) :
      ∫ g, H ((p.1.1, updateEdge p.1.2 (windingPivot d) g), p.2)
          ∂singleLinkCondLaw β (windingPivot d) p.1.1 p.2 p.1.2 ≤ K := by
    let e := windingPivot (L := L) d
    let ν := singleLinkCondLaw β e p.1.1 p.2 p.1.2
    let B : Set SU2Mat := {g | updateEdge p.1.2 e g ∈ A}
    have hB : MeasurableSet B :=
      hA.preimage ((measurable_updateEdge e).comp (measurable_const.prodMk measurable_id))
    change (∫ g, B.indicator (fun _ => (1 : ℝ)) g ∂ν) ≤ K
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
    obtain ⟨W, z, hW⟩ := meanWinding_refresh_affine d p.1.2
    let a' := (L : ℝ)^2 * a - z
    let b' := (L : ℝ)^2 * b - z
    have hL' : 0 ≤ ((L : ℝ)^2) := sq_nonneg _
    have hab' : a' ≤ b' := sub_le_sub_right (mul_le_mul_of_nonneg_left hab hL') _
    have hsub : B ⊆ {g | halfReTr (g * W) ∈ Icc a' b'} := by
      intro g hg
      change meanWinding d (updateEdge p.1.2 e g) ∈ Icc a b at hg
      have hu : mergeOn Slice {windingPivot d} p.1.2 (fun _ => g) = updateEdge p.1.2 e g := by
        funext x
        simp [mergeOn, updateEdge, Function.update, e]
      have h := hW (fun _ => g)
      rw [hu] at h
      exact ⟨by dsimp [a']; linarith only [h, mul_le_mul_of_nonneg_left hg.1 hL'],
        by dsimp [b']; linarith only [h, mul_le_mul_of_nonneg_left hg.2 hL']⟩
    calc
      _ ≤ ν.real {g | halfReTr (g * W) ∈ Icc a' b'} := measureReal_mono hsub
      _ ≤ C * (b' - a') :=
        hTilt _ (singleLinkTiltNorm_le_six _ _ _ _) W a' b' hab'
      _ = K := by dsimp [K, a', b']; ring
  have h := integral_mono hOuter (integrable_const K) hBound
  simpa [K, probReal_univ] using h

/-- A quantitative strip bound using the global normalized density of the
one-link Wilson staple tilt. -/
theorem groundStateMeasure_meanWinding_Icc_le {β : ℝ} (hβ : 0 ≤ β) (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (d : Fin 3) {a b : ℝ} (hab : a ≤ b) :
    (groundStateMeasure E).real {U | meanWinding d U ∈ Icc a b} ≤
      stapleDensityBound β * ((2 / Real.pi) * ((L : ℝ)^2 * (b - a))) := by
  rw [← mul_assoc]
  apply groundStateMeasure_meanWinding_Icc_le_of_linkTilt hL E d hab
  intro w hw V x y hxy
  have hA : MeasurableSet {g : SU2Mat | halfReTr (g * V) ∈ Icc x y} :=
    measurableSet_Icc.preimage (measurable_halfReTr.comp (measurable_id.mul measurable_const))
  rw [mul_assoc]
  exact (singleLinkTiltMeasure_real_le_stapleDensityBound hβ w hw hA).trans
    (mul_le_mul_of_nonneg_left (su2Haar_halfReTr_Icc_le V hxy) (stapleDensityBound_nonneg hβ))

#print axioms groundStateMeasure_meanWinding_Icc_le

/-- The symmetric strip of this width has cutoff-independent stationary
mass bound. The radius shrinks as the inverse three-halves power of the
coupling and the inverse transverse lattice area. -/
theorem groundStateMeasure_meanWinding_strip_le {β : ℝ} (hβ : 0 ≤ β) (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (d : Fin 3) {κ : ℝ} (hκ : 0 ≤ κ) :
    let s := (1 + 6 * β)⁻¹
    let r := κ * (s * Real.sqrt (s / 2)) / (L : ℝ)^2
    (groundStateMeasure E).real {U | |meanWinding d U| ≤ r} ≤ 4 * Real.exp 1 * κ := by
  intro s r
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : 0 < Real.sqrt (s / 2) := by positivity
  have hL' : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have he : {U : Cfg | |meanWinding d U| ≤ r} = {U | meanWinding d U ∈ Icc (-r) r} := by
    ext U
    change |meanWinding d U| ≤ r ↔ -r ≤ meanWinding d U ∧ meanWinding d U ≤ r
    exact abs_le
  rw [he]
  refine (groundStateMeasure_meanWinding_Icc_le hβ hL E d (show -r ≤ r by linarith)).trans_eq ?_
  change Real.exp 1 / (s * Real.sqrt (s / 2) / Real.pi) *
    ((2 / Real.pi) * ((L : ℝ)^2 * (r - -r))) = _
  dsimp only [r]
  field_simp [hs.ne', hs'.ne', hL'.ne', Real.pi_ne_zero]
  ring

#print axioms groundStateMeasure_meanWinding_strip_le

end

end MathIR.YM.SU2WilsonWindingStripHaar
