import MathIR.YM.SU2PeriodicPlaquetteAveraging
import MathIR.YM.SU2PeriodicPlaquetteConcentration

/-!
# Bare spatial plaquette marks on two Wilson cylinders

The product of two bare half-trace marks approaches one uniformly in the
original period and insertion times. The resulting two-cylinder comparison
retains the distinct Wilson normalization of each cylinder.
-/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2BareMarkedCylinderComparison

open Filter MeasureTheory Topology
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.SU2PeriodicPlaquetteAveraging
open MathIR.YM.SU2PeriodicPlaquetteConcentration
open MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson

variable {L : ℕ} [NeZero L]
local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S

/-- The spatial Wilson plaquette mark, with its bare half-trace normalization. -/
def plaquetteMark (q : (spatialTorus3D L).Plaq) : BoundedMeasurableObs Cfg where
  toFun U := halfReTr (plaqHolonomy S U q)
  measurable' := continuous_halfReTr.measurable.comp (measurable_plaqHolonomy S q)
  bounded' := ⟨1, fun U => abs_le.mpr (halfReTr_mem_Icc (plaqHolonomy S U q))⟩

/-- The normalized product of two half-trace marks lies in the same interval
on every positive period of the original rectangular Wilson cylinder. -/
theorem periodicObservation_plaquetteMark_bounds {R : ℕ} [NeZero R] {β : ℝ} (hβ : 1 ≤ β)
    (q : (spatialTorus3D L).Plaq) (t : Fin R) :
    periodicObservation S β (plaquetteMark q) R t ∈ Set.Icc
      (1 - 12 * uvPlaqDefectBound (2 / 3) β) 1 := by
  let X := (Fin R → Cfg) × PeriodicTemporalConfig S R
  let μ := full4DPeriodicHaar S R
  let Z := full4DPeriodicWilsonPartition S β R
  let w := fun p : X => Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2)
  let f := fun (u : Fin R) (p : X) => plaquetteMark q (p.1 u)
  let d := fun (u : Fin R) (p : X) => 1 - f u p
  have hwpos (p : X) : 0 ≤ w p := (Real.exp_pos _).le
  have hZ : 0 < Z := full4DPeriodicWilsonPartition_pos S β R
  have hV : 0 < (R : ℝ) * (L : ℝ)^3 := by
    exact mul_pos (Nat.cast_pos.mpr (NeZero.pos R)) (pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _)
  have hw : Integrable w μ := by
    have h := (measurePreserving_temporalGaugeMap S R).integrable_comp_of_integrable
      (integrable_exp_seamGaugePeriodicAction S β R)
    simpa only [w, μ, Function.comp_def, temporalGaugeMap,
      full4DPeriodicWilsonAction_eq_seamGaugePeriodicAction] using h
  have hf (u : Fin R) : Measurable (f u) := (plaquetteMark q).measurable'.comp
    ((measurable_pi_apply u).comp measurable_fst)
  have habs (u : Fin R) (p : X) : |f u p| ≤ 1 := abs_le.mpr (halfReTr_mem_Icc _)
  have hd (u : Fin R) (p : X) : 0 ≤ d u p ∧ d u p ≤ 2 := by
    have hp := abs_le.mp (habs u p)
    exact ⟨by dsimp [d]; linarith [hp.2], by dsimp [d]; linarith [hp.1]⟩
  have hdi (u : Fin R) : Integrable (fun p => d u p * w p) μ := by
    refine (hw.const_mul 2).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (measurable_const.sub (hf u)).aestronglyMeasurable.mul hw.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hd u p).1 (hwpos p))]
      exact mul_le_mul_of_nonneg_right (hd u p).2 (hwpos p)
  have hfi : Integrable (fun p => f 0 p * f t p * w p) μ := by
    refine hw.mono' (((hf 0).mul (hf t)).aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
    apply ae_of_all _ fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hwpos p)]
    exact mul_le_of_le_one_left (hwpos p) (mul_le_one₀ (habs 0 p) (abs_nonneg _) (habs t p))
  have hD (u : Fin R) : (∫ p, d u p * w p ∂μ) ≤ 6 * uvPlaqDefectBound (2 / 3) β * Z := by
    obtain ⟨x, j⟩ := q
    have h := (spatialPlaquetteDefect_mul_volume_le_total β u x j).trans
      (totalDefectIntegral_le L R hβ)
    change ((R : ℝ) * (L : ℝ)^3) * (∫ p, d u p * w p ∂μ) ≤
      6 * ((R : ℝ) * (L : ℝ)^3) * uvPlaqDefectBound (2 / 3) β * Z at h
    apply (le_of_mul_le_mul_left ?_ hV)
    convert h using 1
    ring
  have hlo : Z - ((∫ p, d 0 p * w p ∂μ) + ∫ p, d t p * w p ∂μ)
      ≤ ∫ p, f 0 p * f t p * w p ∂μ := by
    have hh := integral_mono (hw.sub ((hdi 0).add (hdi t))) hfi (fun p => by
      change w p - (d 0 p * w p + d t p * w p) ≤ _
      have he := mul_nonneg (mul_nonneg (hd 0 p).1 (hd t p).1) (hwpos p)
      dsimp only [d] at he ⊢
      nlinarith only [he])
    change (∫ p, w p - (d 0 p * w p + d t p * w p) ∂μ) ≤ _ at hh
    have hsplit := integral_sub hw ((hdi 0).add (hdi t))
    change (∫ p, w p - (d 0 p * w p + d t p * w p) ∂μ) =
      Z - ∫ p, d 0 p * w p + d t p * w p ∂μ at hsplit
    rw [integral_add (hdi 0) (hdi t)] at hsplit
    exact hsplit ▸ hh
  have hhi : (∫ p, f 0 p * f t p * w p ∂μ) ≤ Z := by
    refine integral_mono hfi hw fun p => ?_
    have hmul : f 0 p * f t p ≤ 1 :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_one₀ (habs 0 p) (abs_nonneg _) (habs t p))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hmul (hwpos p)
  change (1 - 12 * uvPlaqDefectBound (2 / 3) β ≤ (∫ p, f 0 p * f t p * w p ∂μ) / Z) ∧
    (∫ p, f 0 p * f t p * w p ∂μ) / Z ≤ 1
  exact ⟨(le_div_iff₀ hZ).mpr (by linarith [hlo, hD 0, hD t]),
    (div_le_iff₀ hZ).mpr (by simpa using hhi)⟩

/-- Each term keeps the partition function of its own actual Wilson period.
The bound is independent of both periods, the spatial size, and the mark times. -/
theorem abs_periodicObservation_plaquetteMark_sub_le
    {R₁ R₂ : ℕ} [NeZero R₁] [NeZero R₂] {β : ℝ} (hβ : 1 ≤ β)
    (q : (spatialTorus3D L).Plaq) (t₁ : Fin R₁) (t₂ : Fin R₂) :
    |periodicObservation S β (plaquetteMark q) R₁ t₁ -
      periodicObservation S β (plaquetteMark q) R₂ t₂| ≤ 12 * uvPlaqDefectBound (2 / 3) β := by
  have h₁ := periodicObservation_plaquetteMark_bounds hβ q t₁
  have h₂ := periodicObservation_plaquetteMark_bounds hβ q t₂
  exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₂.1, h₁.2]⟩

theorem abs_periodicObservation_plaquetteMark_sub_eventually_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ (L R₁ R₂ : ℕ) [NeZero L] [NeZero R₁] [NeZero R₂]
      (q : (spatialTorus3D L).Plaq) (t₁ : Fin R₁) (t₂ : Fin R₂),
      |periodicObservation (spatialTorus3D L) β (plaquetteMark q) R₁ t₁ -
        periodicObservation (spatialTorus3D L) β (plaquetteMark q) R₂ t₂| < ε := by
  have hlim : Tendsto (fun β => 12 * uvPlaqDefectBound (2 / 3) β) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_uvPlaqDefectBound_atTop (2 / 3)).const_mul 12
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually_lt_const hε] with β hβ hlim'
  intro L R₁ R₂ _ _ _ q t₁ t₂
  exact (abs_periodicObservation_plaquetteMark_sub_le hβ q t₁ t₂).trans_lt hlim'

#print axioms periodicObservation_plaquetteMark_bounds
#print axioms abs_periodicObservation_plaquetteMark_sub_le
#print axioms abs_periodicObservation_plaquetteMark_sub_eventually_lt

end MathIR.YM.SU2BareMarkedCylinderComparison
