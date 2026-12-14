import MathIR.YM.R2ZeroModeH2RawKineticDefectLBBridge
import MathIR.YM.SU2VolumeUniformLocalDoobEscapeBridge
import MathIR.YM.SU2NonAbelianHigherValencePolymerBridge
import MathIR.YM.CanonicalSU2WilsonMeasure

/-! Mixed product-Haar moments of the Wilson action with any marked spatial plaquette. -/

set_option autoImplicit false

namespace MathIR.YM.SU2SpatialTorusPlaquetteHaarMoments

open MeasureTheory Filter
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalSU2Wilson (weyl_even_moment_eq_catalan s3Moment_zero_odd)
open MathIR.YM.SU2VolumeUniformLocalDoobEscape
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2NonAbelianHigherValencePolymer
open MathIR.YM.R2ZeroModeH2RawKineticDefectLBBridge

noncomputable section

variable {L : ℕ} [NeZero L]

local notation "S" => spatialTorus3D L
local notation "X" => SpatialConfig S
local notation "μslice" => sliceHaar S

/-- Normalized oriented plaquette half-trace on the physical slice. -/
def plaquetteHalfTrace (p : (S).Plaq) (U : X) : ℝ :=
  halfReTr (plaqHolonomy S U p)

/-- A center flip at a link outside the plaquette leaves its holonomy unchanged. -/
theorem holonomy_flip_external (q : (S).Plaq) (e : (S).Edge)
    (he : e ∉ spatialTorus3DPlaquetteBoundary q) (U : X) :
    plaqHolonomy S (flipOn (fun l => l = e) U) q = plaqHolonomy S U q := by
  have hn₀ : (S).p0 q ≠ e := fun h => he (by simp [spatialTorus3DPlaquetteBoundary, h])
  have hn₁ : (S).p1 q ≠ e := fun h => he (by simp [spatialTorus3DPlaquetteBoundary, h])
  have hn₂ : (S).p2 q ≠ e := fun h => he (by simp [spatialTorus3DPlaquetteBoundary, h])
  have hn₃ : (S).p3 q ≠ e := fun h => he (by simp [spatialTorus3DPlaquetteBoundary, h])
  simp [plaqHolonomy, flipOn, hn₀, hn₁, hn₂, hn₃]

/-- Flipping exactly one of the four distinct boundary links negates the half-trace. -/
theorem halfTrace_flip_boundary (hL : 2 ≤ L) (q : (S).Plaq) (e : (S).Edge)
    (he : e ∈ spatialTorus3DPlaquetteBoundary q) (U : X) :
    plaquetteHalfTrace q (flipOn (fun l => l = e) U) = -plaquetteHalfTrace q U := by
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ :=
    spatialTorus3D_plaq_edges_distinct hL q
  have h : plaqHolonomy S (flipOn (fun l => l = e) U) q =
      su2NegOne * plaqHolonomy S U q := by
    simp only [spatialTorus3DPlaquetteBoundary, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · simp [plaqHolonomy, flipOn, h01.symm, h02.symm, h03.symm, mul_assoc]
    · simp [plaqHolonomy, flipOn, h01, h12.symm, h13.symm, mul_assoc, mul_negOne_mul]
    · simp only [plaqHolonomy, flipOn, h02, h12, h23.symm, if_false, if_true,
        inv_negOne_mul, mul_assoc, mul_negOne_mul]
    · simp only [plaqHolonomy, flipOn, h03, h13, h23, if_false, if_true,
        inv_negOne_mul, mul_assoc, mul_negOne_mul]
  unfold plaquetteHalfTrace
  rw [h, halfReTr_su2NegOne_mul]

private theorem off_mark_mixed_Haar_zero (hL : 2 ≤ L) (p q : (S).Plaq) (hq : q ≠ p)
    (F : SU2Mat → ℝ) (hF : Continuous F) :
    (∫ U, plaquetteHalfTrace q U * F (plaqHolonomy S U p) ∂μslice) = 0 := by
  obtain ⟨e, he, he₀⟩ := spatialTorus3D_other_plaquette_has_external_link hL hq
  let g : X → ℝ := fun U => plaquetteHalfTrace q U * F (plaqHolonomy S U p)
  let σ := flipOn (fun l : (S).Edge => l = e)
  have hmp : MeasurePreserving σ μslice μslice := measurePreserving_flipOn _
  have hg : Measurable g :=
    (measurable_halfReTr.comp (measurable_plaqHolonomy S q)).mul
      (hF.measurable.comp (measurable_plaqHolonomy S p))
  have hp : (fun U => g (σ U)) = fun U => -g U := by
    funext U
    unfold g σ
    rw [halfTrace_flip_boundary hL _ _ he, holonomy_flip_external p _ he₀, neg_mul]
  have hi := (integral_map (μ := μslice) hmp.measurable.aemeasurable hg.aestronglyMeasurable)
  rw [hmp.map_eq, hp, integral_neg] at hi
  change (∫ U, g U ∂μslice) = 0
  linarith

private theorem continuous_bound {F : SU2Mat → ℝ} (hF : Continuous F) :
    ∃ B : ℝ, ∀ u, |F u| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨B, fun u => by simpa only [Real.norm_eq_abs] using hB u (Set.mem_univ u)⟩

/-- The physical plaquette holonomy has exactly the single-link Haar law in
the product-Haar slice. The proof resamples only the first boundary link. -/
theorem integral_plaqHolonomy_eq_haar (hL : 2 ≤ L) (q : (S).Plaq) (F : SU2Mat → ℝ) (hF : Continuous F) :
    (∫ U, F (plaqHolonomy S U q) ∂μslice) = ∫ G, F G ∂su2Haar := by
  obtain ⟨B, hB⟩ := continuous_bound hF
  rw [integral_sliceHaar_mergeOn S {(S).p0 q}
    (F := fun U => F (plaqHolonomy S U q))
    (hF.measurable.comp (measurable_plaqHolonomy S q)) (fun U => hB (plaqHolonomy S U q))]
  have hi (V : X) :
      (∫ W, F (plaqHolonomy S (mergeOn S {(S).p0 q} V W) q) ∂μslice) = ∫ G, F G ∂su2Haar := by
    have hmp := measurePreserving_plaqHolonomy_merge_singleton hL q V
    have hh := integral_map (μ := μslice) hmp.measurable.aemeasurable hF.measurable.aestronglyMeasurable
    rw [hmp.map_eq] at hh
    exact hh.symm
  simp_rw [hi]
  simp

/-- Every mixed Haar moment with the spatial Wilson action reduces exactly
to the marked plaquette. All other summands are odd in an external link. -/
theorem integral_spatialWilsonAction_mul_plaq_eq_haar (hL : 2 ≤ L) (p : (S).Plaq) (F : SU2Mat → ℝ) (hF : Continuous F) :
    (∫ U, spatialWilsonAction S U * F (plaqHolonomy S U p) ∂μslice) =
      ∫ G, halfReTr G * F G ∂su2Haar := by
  unfold spatialWilsonAction
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  · rw [Finset.sum_eq_single p]
    · exact integral_plaqHolonomy_eq_haar hL p _ (continuous_halfReTr.mul hF)
    · intro q _ hq
      exact off_mark_mixed_Haar_zero hL p q hq F hF
    · simp
  · intro q _
    obtain ⟨B, hB⟩ := continuous_bound hF
    refine Integrable.of_bound
      (((measurable_halfReTr.comp (measurable_plaqHolonomy S q)).mul
        (hF.measurable.comp (measurable_plaqHolonomy S p))).aestronglyMeasurable)
      B (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (halfReTr_mem_Icc _))).trans (hB _)

private theorem char_one_eq (U : SU2Mat) : su2MatChar 1 U = 2 * halfReTr U := by
  simp [su2MatChar, su2Char,
    Real.cos_arccos (halfReTr_mem_Icc U).1 (halfReTr_mem_Icc U).2]

private theorem char_two_eq (U : SU2Mat) : su2MatChar 2 U = 4 * halfReTr U ^ 2 - 1 := by
  simp [su2MatChar, su2Char,
    Real.cos_arccos (halfReTr_mem_Icc U).1 (halfReTr_mem_Icc U).2]
  ring

private theorem haar_halfTrace_sq :
    (∫ G : SU2Mat, halfReTr G ^ 2 ∂su2Haar) = 1 / 4 := by
  rw [su2Haar_integral_halfReTr_pow]
  have h := weyl_even_moment_eq_catalan 1
  norm_num [catalan_one] at h
  exact h

/-- Product-Haar squared norm of the full spatial action. Each elementary
plaquette contributes its own Haar variance and every cross term vanishes. -/
theorem integral_spatialWilsonAction_sq_eq_card_div_four (hL : 2 ≤ L) :
    (∫ U, spatialWilsonAction S U ^ 2 ∂μslice) = (Fintype.card (S).Plaq : ℝ) / 4 := by
  have hterm (p : (S).Plaq) :
      (∫ U, spatialWilsonAction S U * halfReTr (plaqHolonomy S U p) ∂μslice) = 1 / 4 :=
    (integral_spatialWilsonAction_mul_plaq_eq_haar hL p halfReTr continuous_halfReTr).trans
      (by simpa only [pow_two] using haar_halfTrace_sq)
  have hi (p : (S).Plaq) : Integrable
      (fun U => spatialWilsonAction S U * halfReTr (plaqHolonomy S U p)) μslice := by
    refine Integrable.of_bound (((continuous_spatialWilsonAction S).mul
      (continuous_halfReTr.comp (continuous_plaqHolonomy S p))).measurable.aestronglyMeasurable)
      (Fintype.card (S).Plaq : ℝ) (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (halfReTr_mem_Icc _))).trans
      (abs_spatialWilsonAction_le S U)
  calc
    _ = ∫ U, ∑ p : (S).Plaq, spatialWilsonAction S U * halfReTr (plaqHolonomy S U p)
        ∂μslice := by
      apply integral_congr_ae
      filter_upwards with U
      rw [pow_two, ← Finset.mul_sum]
      rfl
    _ = _ := by
      rw [integral_finsetSum _ (fun p _ => hi p)]
      simp [hterm, div_eq_mul_inv]

private theorem haar_halfTrace_fourth :
    (∫ G : SU2Mat, halfReTr G ^ 4 ∂su2Haar) = 1 / 8 := by
  rw [su2Haar_integral_halfReTr_pow]
  have h := weyl_even_moment_eq_catalan 2
  norm_num [catalan_two] at h
  linarith

private theorem integrable_halfTrace_pow (n : ℕ) :
    Integrable (fun G : SU2Mat => halfReTr G ^ n) su2Haar :=
  Integrable.of_bound ((continuous_halfReTr.pow n).measurable.aestronglyMeasurable) 1
    (Eventually.of_forall fun G => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (halfReTr_mem_Icc G)))

/-- The physical slice moment of the spatial Wilson action with the
highest-weight-one character of the marked plaquette is exactly one half. -/
theorem integral_spatialWilsonAction_mul_chi_one (hL : 2 ≤ L) (p : (S).Plaq) :
    (∫ U, spatialWilsonAction S U * su2MatChar 1 (plaqHolonomy S U p) ∂μslice) =
      1 / 2 := by
  rw [integral_spatialWilsonAction_mul_plaq_eq_haar hL p _ (continuous_su2MatChar 1)]
  simp_rw [char_one_eq, show ∀ x : ℝ, x * (2 * x) = 2 * x ^ 2 by intro x; ring]
  rw [integral_const_mul, haar_halfTrace_sq]
  norm_num

private theorem haar_halfTrace_odd (n : ℕ) :
    (∫ G : SU2Mat, halfReTr G ^ (2 * n + 1) ∂su2Haar) = 0 := by
  rw [su2Haar_integral_halfReTr_pow, s3Moment_zero_odd, mul_zero]

/-- The spatial Wilson action has zero Haar moment against the
highest-weight-two character of the marked plaquette. -/
theorem integral_spatialWilsonAction_mul_chi_two (hL : 2 ≤ L) (p : (S).Plaq) :
    (∫ U, spatialWilsonAction S U * su2MatChar 2 (plaqHolonomy S U p) ∂μslice) =
      0 := by
  rw [integral_spatialWilsonAction_mul_plaq_eq_haar hL p _ (continuous_su2MatChar 2)]
  simp_rw [char_two_eq, show ∀ x : ℝ, x * (4 * x ^ 2 - 1) = 4 * x ^ 3 - x ^ 1 by intro x; ring]
  rw [integral_sub ((integrable_halfTrace_pow 3).const_mul 4) (integrable_halfTrace_pow 1),
    integral_const_mul]
  have h₁ := haar_halfTrace_odd 0
  have h₃ := haar_halfTrace_odd 1
  norm_num at h₃
  rw [h₃, h₁]
  ring

/-- The physical slice moment of the spatial Wilson action with the marked plaquette
half-trace times the highest-weight-two character is exactly one quarter. -/
theorem integral_spatialWilsonAction_mul_x_chi_two (hL : 2 ≤ L) (p : (S).Plaq) :
    (∫ U, spatialWilsonAction S U *
      (plaquetteHalfTrace p U * su2MatChar 2 (plaqHolonomy S U p))
      ∂μslice) = 1 / 4 := by
  change (∫ U, spatialWilsonAction S U *
    (fun G => halfReTr G * su2MatChar 2 G) (plaqHolonomy S U p) ∂μslice) = _
  rw [integral_spatialWilsonAction_mul_plaq_eq_haar hL p (fun G => halfReTr G * su2MatChar 2 G)
    (continuous_halfReTr.mul (continuous_su2MatChar 2))]
  simp_rw [char_two_eq, show ∀ x : ℝ, x * (x * (4 * x ^ 2 - 1)) = 4 * x ^ 4 - x ^ 2 by intro x; ring]
  rw [integral_sub ((integrable_halfTrace_pow 4).const_mul 4) (integrable_halfTrace_pow 2),
    integral_const_mul, haar_halfTrace_fourth, haar_halfTrace_sq]
  norm_num

/-- The marked plaquette highest-weight-one character is centered under product Haar. -/
theorem integral_plaq_chi_one (hL : 2 ≤ L) (p : (S).Plaq) :
    (∫ U, su2MatChar 1 (plaqHolonomy S U p) ∂μslice) = 0 := by
  rw [integral_plaqHolonomy_eq_haar hL p _ (continuous_su2MatChar 1)]
  simp_rw [char_one_eq]
  rw [integral_const_mul]
  have h := haar_halfTrace_odd 0
  norm_num at h
  rw [h, mul_zero]

/-- The marked plaquette highest-weight-two character is centered under product Haar. -/
theorem integral_plaq_chi_two (hL : 2 ≤ L) (p : (S).Plaq) :
    (∫ U, su2MatChar 2 (plaqHolonomy S U p) ∂μslice) = 0 := by
  rw [integral_plaqHolonomy_eq_haar hL p _ (continuous_su2MatChar 2)]
  simp_rw [char_two_eq]
  rw [integral_sub ((integrable_halfTrace_pow 2).const_mul 4) (integrable_const 1),
    integral_const_mul, haar_halfTrace_sq]
  norm_num

/-- The marked plaquette half-trace times its highest-weight-two character is centered
under product Haar. -/
theorem integral_plaq_x_chi_two (hL : 2 ≤ L) (p : (S).Plaq) :
    (∫ U, plaquetteHalfTrace p U * su2MatChar 2 (plaqHolonomy S U p)
      ∂μslice) = 0 := by
  calc
    _ = ∫ G, halfReTr G * su2MatChar 2 G ∂su2Haar :=
      integral_plaqHolonomy_eq_haar hL p (fun G => halfReTr G * su2MatChar 2 G)
        (continuous_halfReTr.mul (continuous_su2MatChar 2))
    _ = _ := (integral_spatialWilsonAction_mul_plaq_eq_haar hL p _
      (continuous_su2MatChar 2)).symm.trans (integral_spatialWilsonAction_mul_chi_two hL p)

end

end MathIR.YM.SU2SpatialTorusPlaquetteHaarMoments

#print axioms MathIR.YM.SU2SpatialTorusPlaquetteHaarMoments.integral_plaqHolonomy_eq_haar
#print axioms MathIR.YM.SU2SpatialTorusPlaquetteHaarMoments.integral_spatialWilsonAction_mul_plaq_eq_haar
#print axioms MathIR.YM.SU2SpatialTorusPlaquetteHaarMoments.integral_spatialWilsonAction_mul_chi_one
#print axioms MathIR.YM.SU2SpatialTorusPlaquetteHaarMoments.integral_spatialWilsonAction_mul_x_chi_two
#print axioms MathIR.YM.SU2SpatialTorusPlaquetteHaarMoments.integral_spatialWilsonAction_mul_chi_two

#print axioms MathIR.YM.SU2SpatialTorusPlaquetteHaarMoments.integral_spatialWilsonAction_sq_eq_card_div_four
