import MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling
import MathIR.YM.SU2SlicePolynomialFeatureDensity

/-!
# Conjugated kinetic equation for actual Wilson slice marks

Conjugating the physical Doob mark by the same mean-one ground state
identifies its character projections with those of the kinetic operator.
-/

set_option autoImplicit false

open MeasureTheory Filter
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling
open MathIR.YM.SU2SlicePolynomialFeatureDensity
open MathIR.YM.CanonicalTwoTimeWindow

namespace MathIR.YM.SU2WilsonConjugatedMarkEquation

noncomputable section

variable (S : SpatialSlice) (β : ℝ) (E : PrincipalEigenpair S β)
local notation "Cfg" => SpatialConfig S
local notation "Haar" => sliceHaar S
local notation "Obs" => BoundedMeasurableObs Cfg

/-- The actual Doob mark under spatial half-weight conjugation. The same
normalization as the ground equation applies to every bounded mark. -/
theorem conjugated_doob_mark (f : Obs) (U : Cfg) :
    (∫ V, kineticDensity S β U V *
      ((spatialWeight S β V * meanOneGround S β E V) * f V) ∂Haar) =
      normalizedGroundValue S β E * meanOneGround S β E U * doobMarkovOp E f U := by
  let c := (∫ V, groundSeed S β E V ∂Haar)⁻¹
  let μ := Real.exp (-(β / 2) * spatialWilsonAction S U)
  have hpoint (V : Cfg) :
      kineticDensity S β U V *
        ((spatialWeight S β V * meanOneGround S β E V) * f V) =
      (c * μ / kineticZ S β) * (wilsonTransferKernel S β U V * (E.ψ0 * f) V) := by
    have h (x : ℝ) :
        Real.exp (β * x) * Real.exp (-(β / 2) * x) = Real.exp ((β / 2) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hz : μ * Real.exp ((β / 2) * spatialWilsonAction S U) = 1 := by
      dsimp [μ]
      rw [← Real.exp_add, show -(β / 2) * spatialWilsonAction S U +
        β / 2 * spatialWilsonAction S U = 0 by ring, Real.exp_zero]
    change Real.exp (β * interSliceKinetic S U V) / kineticZ S β *
      ((Real.exp (β * spatialWilsonAction S V) *
        (c * (Real.exp (-(β / 2) * spatialWilsonAction S V) * E.ψ0 V))) * f V) =
      (c * μ / kineticZ S β) * (wilsonTransferKernel S β U V * (E.ψ0 V * f V))
    unfold wilsonTransferKernel
    calc
      _ = Real.exp (β * interSliceKinetic S U V) / kineticZ S β *
        (c * ((Real.exp (β * spatialWilsonAction S V) *
          Real.exp (-(β / 2) * spatialWilsonAction S V)) * E.ψ0 V) * f V) := by ring
      _ = _ := by
        rw [h]
        linear_combination -(c * Real.exp (β * interSliceKinetic S U V) *
          Real.exp ((β / 2) * spatialWilsonAction S V) * E.ψ0 V * f V / kineticZ S β) * hz
  simp_rw [hpoint]
  rw [integral_const_mul, ← transferOp_apply, doobMarkovOp_apply]
  change (c * μ / kineticZ S β) * transferOp S β (E.ψ0 * f) U =
    (E.r0 / kineticZ S β) * (c * (μ * E.ψ0 U)) *
      ((E.r0 * E.ψ0 U)⁻¹ * transferOp S β (E.ψ0 * f) U)
  field_simp [E.r0_pos.ne', (E.ψ0_pos U).ne']

/-- A kinetic eigenfunction tests the actual marked Doob equation in its
own mode. Symmetry and Fubini use the original product Haar law on both
slices. -/
theorem conjugated_doob_mark_moment (f χ : Obs) (a : ℝ)
    (hχ : ∀ V, (∫ U, kineticDensity S β V U * χ U ∂Haar) = a * χ V) :
    normalizedGroundValue S β E *
        (∫ U, meanOneGround S β E U * doobMarkovOp E f U * χ U ∂Haar) =
      a * ∫ V, spatialWeight S β V * meanOneGround S β E V * f V * χ V ∂Haar := by
  let F := spatialWeight S β * meanOneGround S β E * f
  have hKC : Continuous (fun p : Cfg × Cfg => kineticDensity S β p.1 p.2) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_interSliceKinetic S))).div_const _
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hKC.continuousOn
  obtain ⟨B, hB⟩ := F.bounded'
  obtain ⟨D, hD⟩ := χ.bounded'
  have hB0 := (abs_nonneg _).trans (hB (fun _ => 1))
  have hInt : Integrable (fun p : Cfg × Cfg => (kineticDensity S β p.1 p.2 * F p.2) * χ p.1)
      (Measure.prod Haar Haar) := by
    apply Integrable.of_bound
      ((hKC.measurable.mul (F.measurable'.comp measurable_snd)).mul
        (χ.measurable'.comp measurable_fst)).aestronglyMeasurable (K * B * D)
    filter_upwards with p
    change ‖(kineticDensity S β p.1 p.2 * F p.2) * χ p.1‖ ≤ K * B * D
    rw [norm_mul, norm_mul, Real.norm_eq_abs (F p.2), Real.norm_eq_abs (χ p.1)]
    have hk := hK p (Set.mem_univ _)
    exact mul_le_mul (mul_le_mul hk (hB p.2) (abs_nonneg _) ((norm_nonneg _).trans hk))
      (hD p.1) (abs_nonneg _) (mul_nonneg ((norm_nonneg _).trans hk) hB0)
  calc
    _ = ∫ U, (∫ V, (kineticDensity S β U V * F V) * χ U ∂Haar) ∂Haar := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with U
      rw [integral_mul_const, show (∫ V, kineticDensity S β U V * F V ∂Haar) = _ from
        conjugated_doob_mark S β E f U]
      ring
    _ = ∫ V, (∫ U, (kineticDensity S β U V * F V) * χ U ∂Haar) ∂Haar :=
      integral_integral_swap hInt
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with V
      simp_rw [kineticDensity_symm S β _ V,
        show ∀ U, kineticDensity S β V U * F V * χ U =
          (kineticDensity S β V U * χ U) * F V by intro U; ring]
      rw [integral_mul_const, hχ]
      change a * χ V * (spatialWeight S β V * meanOneGround S β E V * f V) = _
      ring

private theorem ae_doob_smul_of_l2_zero (f : Obs) (η : ℝ)
    (hz : l2NormSq (groundStateMeasure E) (doobMarkovOp E f - η • f) = 0) :
    ∀ᵐ U ∂Haar, doobMarkovOp E f U = η * f U := by
  let d := doobMarkovOp E f - η • f
  have hEq : (fun U => (d U)^2) =ᵐ[groundStateMeasure E] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun U => sq_nonneg (d U))
      ((d.pow 2).integrable _)).mp hz
  have hAC : Haar ≪ groundStateMeasure E := by
    unfold groundStateMeasure
    apply withDensity_absolutelyContinuous'
    · exact (ENNReal.measurable_ofReal.comp (E.ψ0.pow 2).measurable').aemeasurable
    · exact Eventually.of_forall fun U => (ENNReal.ofReal_pos.mpr (pow_pos (E.ψ0_pos U) 2)).ne'
  filter_upwards [hAC.ae_le hEq] with U hU
  change (doobMarkovOp E f U - η * f U)^2 = 0 at hU
  nlinarith only [hU]

/-- A nonzero determinant of two kinetic projections rules out a
single Doob eigenfunction for the same physical mark. Injectivity of the
positive-coupling operator then yields a positive minor at lags 2, 3, 4. -/
theorem positive_lag_gram_of_two_kinetic_projections (hβ : 0 < β)
    (f χ₁ χ₂ : Obs) (a₁ a₂ : ℝ)
    (hχ₁ : ∀ V, (∫ U, kineticDensity S β V U * χ₁ U ∂Haar) = a₁ * χ₁ V)
    (hχ₂ : ∀ V, (∫ U, kineticDensity S β V U * χ₂ U ∂Haar) = a₂ * χ₂ V)
    (hcross :
      let u (χ : Obs) := ∫ U, meanOneGround S β E U * f U * χ U ∂Haar
      let v (χ : Obs) := ∫ U, spatialWeight S β U * meanOneGround S β E U * f U * χ U ∂Haar
      a₂ * v χ₂ * u χ₁ - a₁ * v χ₁ * u χ₂ ≠ 0) :
    0 < canonCorr E (E.ψ0 * f) 2 * canonCorr E (E.ψ0 * f) 4 -
      canonCorr E (E.ψ0 * f) 3 ^ 2 := by
  apply doob_positive_lag_gram_det_pos_of_noneigen hβ E f
  intro η
  by_contra! hn
  have hz : l2NormSq (groundStateMeasure E) (doobMarkovOp E f - η • f) = 0 :=
    le_antisymm hn (integral_nonneg fun _ => sq_nonneg _)
  have hEig := ae_doob_smul_of_l2_zero S β E f η hz
  let r := normalizedGroundValue S β E
  let u (χ : Obs) := ∫ U, meanOneGround S β E U * f U * χ U ∂Haar
  let v (χ : Obs) := ∫ U, spatialWeight S β U * meanOneGround S β E U * f U * χ U ∂Haar
  have hproj (χ : Obs) (a : ℝ)
      (hχ : ∀ V, (∫ U, kineticDensity S β V U * χ U ∂Haar) = a * χ V) :
      a * v χ = r * η * u χ := by
    have heq : (∫ U, meanOneGround S β E U * doobMarkovOp E f U * χ U ∂Haar) = η * u χ := by
      change _ = η * ∫ U, meanOneGround S β E U * f U * χ U ∂Haar
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hEig] with U hU
      rw [hU]
      ring
    have h := conjugated_doob_mark_moment S β E f χ a hχ
    rw [heq] at h
    change r * (η * u χ) = a * v χ at h
    rw [mul_assoc]
    exact h.symm
  apply hcross
  change a₂ * v χ₂ * u χ₁ - a₁ * v χ₁ * u χ₂ = 0
  rw [hproj χ₂ a₂ hχ₂, hproj χ₁ a₁ hχ₁]
  ring

end

end MathIR.YM.SU2WilsonConjugatedMarkEquation

#print axioms MathIR.YM.SU2WilsonConjugatedMarkEquation.conjugated_doob_mark
#print axioms MathIR.YM.SU2WilsonConjugatedMarkEquation.conjugated_doob_mark_moment

#print axioms MathIR.YM.SU2WilsonConjugatedMarkEquation.positive_lag_gram_of_two_kinetic_projections
