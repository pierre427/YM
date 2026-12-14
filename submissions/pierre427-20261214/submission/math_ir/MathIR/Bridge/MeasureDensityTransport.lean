import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Transport of a density by a measurable equivalence
-/

set_option autoImplicit false

noncomputable section

namespace MathIR.Bridge.MeasureDensityTransport

open MeasureTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Mapping a density along a measurable equivalence composes the density
with the inverse equivalence and pushes forward the reference measure. -/
theorem map_withDensity_of_equiv (μ : Measure X) (e : X ≃ᵐ Y) (f : X → ℝ≥0∞)
    (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hφ' : Measurable (fun x => φ (e x)) := hφ.comp e.measurable
  rw [lintegral_map hφ e.measurable, lintegral_withDensity_eq_lintegral_mul _ hf hφ',
    lintegral_withDensity_eq_lintegral_mul _ (hf.comp e.symm.measurable) hφ]
  have hψ : Measurable (fun y => f (e.symm y) * φ y) := (hf.comp e.symm.measurable).mul hφ
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [lintegral_map hψ e.measurable]
  simp

end MathIR.Bridge.MeasureDensityTransport
