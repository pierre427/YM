import MathIR.YM.SU2WilsonProjectedWindingStrip
import Mathlib.Probability.Moments.Variance

/-!
# Variance of a translated Wilson pivot readout

The projected interval estimate at the conditional mean forces at least
half of the one-link probability outside a radius inversely proportional
to the coupling. The same bound applies to every Wilson pivot on every
frozen exterior and temporal pair.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonProjectedPivotVariance

open MeasureTheory ProbabilityTheory Set
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2ThreeSliceSingleLinkTilt
open MathIR.YM.SU2WilsonProjectedWindingStrip

noncomputable section

/-- A uniform radius at which a shifted half-trace interval has mass at
most one half under any tilt of staple norm at most six. -/
def projectedPivotRadius (β : ℝ) : ℝ :=
  (4 * projectedStapleConstant * (1 + 6 * β))⁻¹

theorem projectedPivotRadius_pos {β : ℝ} (hβ : 0 ≤ β) :
    0 < projectedPivotRadius β := by
  unfold projectedPivotRadius projectedStapleConstant
  positivity

/-- Uniform variance floor for a translated half-trace of the exact
tilted Haar law. -/
theorem singleLinkTiltMeasure_halfReTr_variance_ge {β : ℝ} (hβ : 0 ≤ β)
    (V : SU2Mat) (w : Fin 4 → ℝ) (hw : tiltNorm w ≤ 6) :
    projectedPivotRadius β ^ 2 / 2 ≤
      variance (fun g => halfReTr (g * V)) (singleLinkTiltMeasure β w) := by
  let μ := singleLinkTiltMeasure β w
  let f : SU2Mat → ℝ := fun g => halfReTr (g * V)
  let a := ∫ g, f g ∂μ
  let r := projectedPivotRadius β
  let C : Set SU2Mat := {g | f g ∈ Icc (a - r) (a + r)}
  have hr : 0 < r := projectedPivotRadius_pos hβ
  have hf : Measurable f := measurable_halfReTr.comp (measurable_id.mul measurable_const)
  have hC : MeasurableSet C := hf measurableSet_Icc
  have hsmall : μ.real C ≤ 1 / 2 := by
    refine (singleLinkTiltMeasure_halfReTr_Icc_le hβ (show a-r ≤ a+r by linarith)
      V w hw).trans_eq ?_
    have hK : 0 < projectedStapleConstant := by unfold projectedStapleConstant; positivity
    have hb : 0 < 1 + 6 * β := by positivity
    dsimp [r, projectedPivotRadius]
    field_simp [hK.ne', hb.ne']
    ring
  have hlarge : (1 / 2 : ℝ) ≤ μ.real Cᶜ := by
    rw [probReal_compl_eq_one_sub hC]
    linarith only [hsmall]
  let G : SU2Mat → ℝ := fun g => (f g - a)^2
  have hG : Integrable G μ := by
    refine Integrable.of_bound ((hf.sub_const a).pow_const 2).aestronglyMeasurable
      ((1 + |a|)^2) (ae_of_all _ fun g => ?_)
    change ‖(f g - a)^2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (f g-a)]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    exact (abs_sub _ _).trans (add_le_add (abs_le.mpr (halfReTr_mem_Icc (g * V))) le_rfl)
  have hG₀ : 0 ≤ᵐ[μ] G := ae_of_all _ fun _ => sq_nonneg _
  have hsub : Cᶜ ⊆ {g | r^2 ≤ G g} := by
    intro g hg
    change r^2 ≤ (f g - a)^2
    have ht : r < |f g - a| := by
      by_contra! h
      obtain ⟨h₁, h₂⟩ := abs_le.mp h
      exact hg ⟨by linarith only [h₁], by linarith only [h₂]⟩
    rw [← sq_abs (f g - a)]
    exact pow_le_pow_left₀ hr.le ht.le 2
  change _ ≤ variance f μ
  rw [variance_eq_integral hf.aemeasurable]
  calc
    r^2 / 2 = r^2 * (1 / 2) := by ring
    _ ≤ r^2 * μ.real Cᶜ := mul_le_mul_of_nonneg_left hlarge (sq_nonneg _)
    _ ≤ r^2 * μ.real {g | r^2 ≤ G g} :=
      mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)
    _ ≤ ∫ g, G g ∂μ := mul_meas_ge_le_integral_of_nonneg hG₀ hG _

/-- The same lower bound holds for every pivot of the actual Wilson
three-slice conditional law. -/
theorem singleLinkCondLaw_halfReTr_variance_ge {L : ℕ} [NeZero L] {β : ℝ}
    (hβ : 0 ≤ β) (e : (spatialTorus3D L).Edge)
    (U V X : SpatialConfig (spatialTorus3D L)) (W : SU2Mat) :
    projectedPivotRadius β ^ 2 / 2 ≤
      variance (fun g => halfReTr (g * W)) (singleLinkCondLaw β e U V X) :=
  singleLinkTiltMeasure_halfReTr_variance_ge hβ W _ (singleLinkTiltNorm_le_six e U V X)

#print axioms singleLinkTiltMeasure_halfReTr_variance_ge
#print axioms singleLinkCondLaw_halfReTr_variance_ge

end
end MathIR.YM.SU2WilsonProjectedPivotVariance
