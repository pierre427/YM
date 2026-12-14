import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Temporal gauge fixing with product Haar

The ordered temporal products send the original independent Haar variables
to a Haar-distributed closing holonomy. Conditional Haar preservation of
the spatial gauge transformations gives the joint pushforward.
-/

set_option autoImplicit false

open MeasureTheory

namespace MathIR.YM.PeriodicTemporalGaugeHaar

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

/-- Multiply in increasing time order. -/
def orderedProduct : (n : ℕ) → (Fin n → G) → G
  | 0, _ => 1
  | n + 1, v => orderedProduct n (fun t => v t.castSucc) * v (Fin.last n)

theorem measurable_orderedProduct :
    ∀ n, Measurable (orderedProduct (G := G) n)
  | 0 => measurable_const
  | n + 1 => ((measurable_orderedProduct n).comp
      (measurable_pi_lambda _ fun _ => measurable_pi_apply _)).mul
        (measurable_pi_apply (Fin.last n))

/-- The product is Haar since the last variable is Haar and independent of the prefix. -/
theorem measurePreserving_orderedProduct (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (n : ℕ) :
    MeasurePreserving (orderedProduct (G := G) (n + 1)) (Measure.pi fun _ => μ) μ := by
  let τ : Measure (Fin n → G) := Measure.pi fun _ => μ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => G) (Fin.last n)
  have he : MeasurePreserving e (Measure.pi fun _ => μ) (μ.prod τ) :=
    measurePreserving_piFinSuccAbove _ _
  have hm : Measurable (fun p : (Fin n → G) × G => orderedProduct n p.1 * p.2) :=
    ((measurable_orderedProduct n).comp measurable_fst).mul measurable_snd
  have hskew := (MeasurePreserving.id τ).skew_product (g := fun u w => orderedProduct n u * w)
    hm (.of_forall fun u => (measurePreserving_mul_left μ (orderedProduct n u)).map_eq)
  have hp := (measurePreserving_snd (μ := τ) (ν := μ)).comp
    (hskew.comp ((Measure.measurePreserving_swap (μ := μ) (ν := τ)).comp he))
  convert hp using 1
  ext v
  simp only [Function.comp_apply, Prod.swap, e, MeasurableEquiv.piFinSuccAbove,
    MeasurableEquiv.coe_mk, Fin.insertNthEquiv_symm_apply]
  change orderedProduct n (fun t => v t.castSucc) * _ =
    orderedProduct n (fun t => v ((Fin.last n).succAbove t)) * _
  simp only [Fin.succAbove_last]

/-- A measurable spatial gauge change that preserves Haar at every fixed
temporal configuration preserves the joint law with the remaining seam. -/
theorem measurePreserving_fix {X V H : Type*}
    [MeasurableSpace X] [MeasurableSpace V] [MeasurableSpace H]
    (μ : Measure X) (ν : Measure V) (σ : Measure H)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {seam : V → H} {fix : V → X → X}
    (hs : MeasurePreserving seam ν σ)
    (hf : Measurable (Function.uncurry fix))
    (hfix : ∀ v, MeasurePreserving (fix v) μ μ) :
    MeasurePreserving (fun p : X × V => (fix p.2 p.1, seam p.2))
      (μ.prod ν) (μ.prod σ) := by
  exact Measure.measurePreserving_swap.comp
    ((hs.skew_product hf (.of_forall fun v => (hfix v).map_eq)).comp Measure.measurePreserving_swap)

end MathIR.YM.PeriodicTemporalGaugeHaar
