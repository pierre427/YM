import MathIR.Bridge.MeasureDensityTransport
import MathIR.YM.SU2WilsonTiltProduct

/-! # Deterministic factors and orientation in products of Wilson link laws -/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2WilsonTiltTranslation

open MeasureTheory
open scoped ENNReal
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2WilsonTiltProduct
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2MultiPlaquetteHaarPolymer
open MathIR.YM.SU2BipartiteDecimationTwoScaleMixing

theorem map_haar_withDensity (e : SU2 ≃ᵐ SU2)
    (he : MeasurePreserving e su2Haar su2Haar) (f : SU2 → ℝ≥0∞) (hf : Measurable f) :
    (su2Haar.withDensity f).map e = su2Haar.withDensity (f ∘ e.symm) := by
  rw [MathIR.Bridge.MeasureDensityTransport.map_withDensity_of_equiv _ e _ hf, he.map_eq]

instance tiltLaw_probability (z : ℝ) : IsProbabilityMeasure (tiltLaw z) where
  measure_univ := by
    have hc : Continuous (fun x : ℝ => Real.exp (z * x)) := by fun_prop
    have hint : ∫ u, Real.exp (z * SU2.halfTr u) ∂su2Haar = wilsonCharCoeff z 0 := by
      rw [← MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.su2HaarOnSU2_eq_su2Haar,
        su2HaarOnSU2_integral_halfTr_eq_su2WeylAvg hc]
      simp [wilsonCharCoeff, su2Char]
    have hi : Integrable (tiltDensity z) su2Haar :=
      ((hc.comp continuous_a0).div_const _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [tiltLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (tiltDensity_nonneg z))]
    unfold tiltDensity
    rw [integral_div, hint, div_self (wilsonCharCoeff_zero_pos z).ne', ENNReal.ofReal_one]

theorem tiltLaw_inv (z : ℝ) :
    (tiltLaw z).map (fun u : SU2 => u⁻¹) = tiltLaw z := by
  change (su2Haar.withDensity _).map (MeasurableEquiv.inv SU2) = _
  rw [map_haar_withDensity _ measurePreserving_inv _ (measurable_tiltDensity z).ennreal_ofReal]
  rfl

theorem tiltLaw_dirac_comm (z : ℝ) (a : SU2) :
    tiltLaw z ∗ₘ Measure.dirac a = Measure.dirac a ∗ₘ tiltLaw z := by
  rw [Measure.mconv_dirac, Measure.dirac_mconv]
  change (su2Haar.withDensity _).map (MeasurableEquiv.mulRight a) =
    (su2Haar.withDensity _).map (MeasurableEquiv.mulLeft a)
  rw [map_haar_withDensity _ (measurePreserving_mul_right a) _ (measurable_tiltDensity z).ennreal_ofReal,
    map_haar_withDensity _ (measurePreserving_mul_left a) _ (measurable_tiltDensity z).ennreal_ofReal]
  congr 1
  funext u
  change ENNReal.ofReal (tiltDensity z (u * a⁻¹)) = ENNReal.ofReal (tiltDensity z (a⁻¹ * u))
  unfold tiltDensity
  have h : SU2.halfTr (u * a⁻¹) = SU2.halfTr (a⁻¹ * u) := SU2.halfTr_mul_comm u a⁻¹
  rw [h] -- the half-trace is unchanged by cycling two factors

/-- Traversal of a positive link or its reverse. -/
def oriented (forward : Bool) (u : SU2) : SU2 := if forward then u else u⁻¹

theorem measurable_oriented (forward : Bool) : Measurable (oriented forward) := by
  cases forward
  · exact measurable_inv
  · exact measurable_id

theorem map_oriented_shiftedTilt (z : ℝ) (a c : SU2) (forward : Bool) :
    (Measure.dirac a ∗ₘ tiltLaw z).map (fun u => c * oriented forward u) =
      Measure.dirac (c * oriented forward a) ∗ₘ tiltLaw z := by
  have ml (g : SU2) : Measurable (fun u : SU2 => g * u) := measurable_const.mul measurable_id
  have mr (g : SU2) : Measurable (fun u : SU2 => u * g) := measurable_id.mul_const _
  have mo : Measurable (fun u : SU2 => c * oriented forward u) :=
    measurable_const.mul (measurable_oriented forward)
  rw [Measure.dirac_mconv, Measure.dirac_mconv, Measure.map_map mo (ml a)]
  cases forward with
  | true =>
    congr 1
    funext x
    change c * (a * x) = (c * a) * x
    exact (mul_assoc _ _ _).symm
  | false =>
    change (tiltLaw z).map (fun u : SU2 => c * (a * u)⁻¹) =
        (tiltLaw z).map (fun u => (c * a⁻¹) * u)
    calc
      _ = (((tiltLaw z).map (fun u : SU2 => u⁻¹)).map (fun u => u * a⁻¹)).map (fun u => c * u) := by
        rw [Measure.map_map (mr a⁻¹) measurable_inv, Measure.map_map (ml c) ((mr a⁻¹).comp measurable_inv)]
        congr 1
        funext u
        simp [Function.comp_def, mul_inv_rev]
      _ = _ := by
        rw [tiltLaw_inv, ← Measure.mconv_dirac, tiltLaw_dirac_comm, Measure.dirac_mconv,
          Measure.map_map (ml c) (ml a⁻¹)]
        congr 1
        funext u
        exact (mul_assoc _ _ _).symm

/-- A single link from the actual finite Wilson disintegration is a
left translate of a normalized central tilt. -/
theorem singleLinkCondMeasure_eq_shiftedTilt {V L : Type*} [DecidableEq L]
    {src dst : L → V} (P : Finset (Plaq src dst)) (I : Finset L)
    (i : L) (U : {l : L // l ∉ I} → SU2)
    {β : ℝ} (hb : 0 ≤ β) (hd : (incPlaqs P i).card ≤ 6)
    (hs : ∀ p ∈ incPlaqs P i, PlaqContainsOnce i p) :
    ∃ (a : SU2) (z : ℝ), (0 ≤ z ∧ z ≤ 6 * β) ∧
      singleLinkCondMeasure β P I i U = Measure.dirac a ∗ₘ tiltLaw z := by
  obtain ⟨a, z, h₀, h₁, hser⟩ :=
    MathIR.YM.SU2WilsonConditionalCharacterBudget.singleLinkCondDensity_character_series P I i U hb hd hs
  refine ⟨a, z, ⟨h₀, h₁⟩, ?_⟩
  rw [Measure.dirac_mconv]
  change (su2Haar.withDensity _) = (su2Haar.withDensity _).map (MeasurableEquiv.mulLeft a)
  rw [map_haar_withDensity _ (measurePreserving_mul_left a) _ (measurable_tiltDensity z).ennreal_ofReal]
  congr 1
  funext u
  exact congrArg ENNReal.ofReal ((hser u).1.unique (wilson_exp_halfTr_div_c0_hasSum z (a⁻¹ * u)))

#print axioms singleLinkCondMeasure_eq_shiftedTilt
#print axioms map_oriented_shiftedTilt

end MathIR.YM.SU2WilsonTiltTranslation
