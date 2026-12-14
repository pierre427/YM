import MathIR.YM.BalabanStage3BackgroundField

/-! Event comparison from the Bałaban small-field likelihood ratio. -/

set_option autoImplicit false

open MeasureTheory

namespace MathIR.YM.BalabanStage3BackgroundField

/-- Transfer an event through the comparison on the good set. The error
for its complement is paid once, under the target law. -/
theorem GaussianComparisonBridge.event_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Ω A : Set X} {δ ε : ℝ} (B : GaussianComparisonBridge μ ν Ω δ ε)
    (hε : ε < 1) (hA : MeasurableSet A) :
    (μ A).toReal ≤ (Real.exp (2 * δ) / (1 - ε)) * (ν A).toReal + ε := by
  let C := Real.exp (2 * δ) / (1 - ε)
  have hC : 0 ≤ C := div_nonneg (Real.exp_pos _).le (by linarith)
  obtain ⟨_, _, hratio⟩ := B.ratio_le hε
  haveI : IsProbabilityMeasure (ν.withDensity fun x => ENNReal.ofReal (B.w x)) :=
    B.density ▸ inferInstance
  have hgood : (μ (A ∩ Ω)).toReal ≤ C * (ν (A ∩ Ω)).toReal := by
    rw [B.density, setIntegral_density ν B.w B.w_meas B.w_nonneg (hA.inter B.Ω_meas)]
    have hwi := integrable_density ν B.w B.w_meas B.w_nonneg
    have hmono := setIntegral_mono_on hwi.integrableOn
      (integrable_const C).integrableOn (hA.inter B.Ω_meas) (fun x hx => by
        have h := (abs_le.mp (hratio x hx.2)).2
        change B.w x - 1 ≤ C - 1 at h
        linarith)
    simpa only [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] using hmono
  have hsub : A ⊆ (A ∩ Ω) ∪ Ωᶜ := by
    intro x hx
    by_cases h : x ∈ Ω
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  have hunion : (μ A).toReal ≤ (μ (A ∩ Ω)).toReal + (μ Ωᶜ).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))
  exact hunion.trans (add_le_add
    (hgood.trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)) hC))
    B.large_field_μ)

#print axioms GaussianComparisonBridge.event_le

end MathIR.YM.BalabanStage3BackgroundField
