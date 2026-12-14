import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A bounded two-seam covariance can use an averaged crossed-pair
density discrepancy, even when a worst-case cross-ratio is large. -/

open MeasureTheory
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace MathIR.StatMech.AveragedSeamDeterminant

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Exchange the right coordinates of the two seam pairs. -/
def cross (z : (X × Y) × (X × Y)) : (X × Y) × (X × Y) :=
  ((z.1.1, z.2.2), (z.2.1, z.1.2))

theorem measurable_cross : Measurable (cross (X := X) (Y := Y)) := by
  unfold cross
  fun_prop

/-- The direct and crossed laws charge any crossing-invariant event
equally. For such an event the exceptional weight can be estimated under
independent draws alone. -/
theorem crossed_measure_eq_on_invariant (ν : Measure (X × Y))
    {B : Set ((X × Y) × (X × Y))} (hB : MeasurableSet B)
    (hInv : ∀ w, cross w ∈ B ↔ w ∈ B) :
    Measure.map cross (ν.prod ν) B = (ν.prod ν) B := by
  rw [Measure.map_apply measurable_cross hB]
  have hPreimage : cross ⁻¹' B = B := Set.ext hInv
  rw [hPreimage]

/-- Covariance in the joint seam law is the difference of the same test
on a pair of independent copies and on the crossed copies. -/
theorem covariance_eq_uncrossed_sub_crossed (ν : Measure (X × Y))
    [IsProbabilityMeasure ν] (f : X → ℝ) (g : Y → ℝ)
    (hf : Measurable f) (hg : Measurable g) :
    (∫ z, f z.1 * g z.2 ∂ν) - (∫ z, f z.1 ∂ν) * (∫ z, g z.2 ∂ν) =
      (∫ w, f w.1.1 * g w.1.2 ∂ν.prod ν) -
        ∫ w, f w.1.1 * g w.1.2 ∂Measure.map cross (ν.prod ν) := by
  have hm : Measurable (fun w : (X × Y) × (X × Y) => f w.1.1 * g w.1.2) :=
    (hf.comp measurable_fst.fst).mul (hg.comp measurable_fst.snd)
  rw [integral_map measurable_cross.aemeasurable hm.aestronglyMeasurable]
  change _ = (∫ w, f w.1.1 * g w.1.2 ∂ν.prod ν) -
    ∫ w, f w.1.1 * g w.2.2 ∂ν.prod ν
  rw [integral_fun_fst (μ := ν) (ν := ν) (fun z : X × Y => f z.1 * g z.2),
    integral_prod_mul (μ := ν) (ν := ν) (fun z : X × Y => f z.1) (fun z : X × Y => g z.2)]
  simp

/-- Total integrated density discrepancy controls covariance. The two density
identities ensure the input is the same joint law and its crossed replicas. -/
theorem abs_covariance_le_integral_density_sub (ν : Measure (X × Y))
    [IsProbabilityMeasure ν] (f : X → ℝ) (g : Y → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ 1) (bg : ∀ y, |g y| ≤ 1)
    (ρ : Measure ((X × Y) × (X × Y))) (d c : (X × Y) × (X × Y) → ℝ≥0)
    (hd : Measurable d) (hc : Measurable c)
    (di : Integrable (fun x => (d x : ℝ)) ρ) (ci : Integrable (fun x => (c x : ℝ)) ρ)
    (hD : ν.prod ν = ρ.withDensity (fun w => (d w : ℝ≥0∞)))
    (hC : Measure.map cross (ν.prod ν) = ρ.withDensity (fun w => (c w : ℝ≥0∞))) :
    |(∫ z, f z.1 * g z.2 ∂ν) - (∫ z, f z.1 ∂ν) * (∫ z, g z.2 ∂ν)| ≤
      ∫ w, |(d w : ℝ) - (c w : ℝ)| ∂ρ := by
  let h (w : (X × Y) × (X × Y)) := f w.1.1 * g w.1.2
  have hm : Measurable h :=
    (hf.comp measurable_fst.fst).mul (hg.comp measurable_fst.snd)
  have hb (w) : |h w| ≤ 1 := by
    unfold h
    rw [abs_mul]
    exact mul_le_one₀ (bf _) (abs_nonneg (g _)) (bg _)
  have hi (s : (X × Y) × (X × Y) → ℝ≥0) (hs : Measurable s)
      (si : Integrable (fun w => (s w : ℝ)) ρ) :
      Integrable (fun w => (s w : ℝ) * h w) ρ := by
    refine si.mono (hs.coe_nnreal_real.mul hm).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun w => by
      simp only [Real.norm_eq_abs, abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb w) (abs_nonneg (s w : ℝ))
  rw [covariance_eq_uncrossed_sub_crossed ν f g hf hg]
  change |(∫ w, h w ∂ν.prod ν) - ∫ w, h w ∂Measure.map cross (ν.prod ν)| ≤ _
  rw [hC, hD, integral_withDensity_eq_integral_smul hd,
    integral_withDensity_eq_integral_smul hc]
  change |(∫ w, (d w : ℝ) * h w ∂ρ) - ∫ w, (c w : ℝ) * h w ∂ρ| ≤ _
  rw [← integral_sub (hi d hd di) (hi c hc ci)]
  refine abs_integral_le_integral_abs.trans (integral_mono ?_ (di.sub ci).abs ?_)
  · exact ((hi d hd di).sub (hi c hc ci)).abs
  · intro w
    change |(d w : ℝ) * h w - (c w : ℝ) * h w| ≤ |(d w : ℝ) - (c w : ℝ)|
    rw [← sub_mul, abs_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hb w) (abs_nonneg ((d w : ℝ) - (c w : ℝ)))

/-- Test the relative defect outside a measurable exceptional set.
The exceptional set is charged only its weight under the sum of the two
replica densities. -/
theorem integral_density_sub_le_good_bad {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) (d c : Ω → ℝ≥0)
    (di : Integrable (fun x => (d x : ℝ)) ρ) (ci : Integrable (fun x => (c x : ℝ)) ρ)
    {B : Set Ω} (hB : MeasurableSet B) {ε : ℝ} (he : 0 ≤ ε)
    (hg : ∀ w ∉ B, |(d w : ℝ) - (c w : ℝ)| ≤ ε * ((d w : ℝ) + (c w : ℝ))) :
    (∫ w, |(d w : ℝ) - (c w : ℝ)| ∂ρ) ≤
      ε * (∫ w, (d w : ℝ) + (c w : ℝ) ∂ρ) +
        ∫ w in B, (d w : ℝ) + (c w : ℝ) ∂ρ := by
  rw [← integral_indicator hB, ← integral_const_mul]
  have hi : Integrable (fun w => (d w : ℝ) + (c w : ℝ)) ρ := di.add ci
  rw [← integral_add (hi.const_mul ε) (hi.indicator hB)]
  refine integral_mono (di.sub ci).abs ((hi.const_mul ε).add (hi.indicator hB)) ?_
  intro w
  change |(d w : ℝ) - (c w : ℝ)| ≤ ε * ((d w : ℝ) + (c w : ℝ)) +
    B.indicator (fun z => (d z : ℝ) + (c z : ℝ)) w
  have hd : 0 ≤ (d w : ℝ) := NNReal.zero_le_coe
  have hc : 0 ≤ (c w : ℝ) := NNReal.zero_le_coe
  by_cases hw : w ∈ B
  · rw [Set.indicator_of_mem hw]
    refine (abs_le.mpr ⟨by linarith, by linarith⟩ :
      |(d w : ℝ) - (c w : ℝ)| ≤ (d w : ℝ) + (c w : ℝ)).trans ?_
    linarith [mul_nonneg he (add_nonneg hd hc)]
  · rw [Set.indicator_of_notMem hw, add_zero]
    exact hg w hw

/-- With probability-normalized replicas, the typical contribution is
at most twice the relative threshold. The other term is twice the
exceptional-set probability in the equally weighted direct/crossed mixture. -/
theorem abs_covariance_le_of_good_bad (ν : Measure (X × Y))
    [IsProbabilityMeasure ν] (f : X → ℝ) (g : Y → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ 1) (bg : ∀ y, |g y| ≤ 1)
    (ρ : Measure ((X × Y) × (X × Y))) (d c : (X × Y) × (X × Y) → ℝ≥0)
    (hd : Measurable d) (hc : Measurable c)
    (di : Integrable (fun x => (d x : ℝ)) ρ) (ci : Integrable (fun x => (c x : ℝ)) ρ)
    (hD : ν.prod ν = ρ.withDensity (fun w => (d w : ℝ≥0∞)))
    (hC : Measure.map cross (ν.prod ν) = ρ.withDensity (fun w => (c w : ℝ≥0∞)))
    {B : Set ((X × Y) × (X × Y))} (hB : MeasurableSet B) {ε : ℝ} (he : 0 ≤ ε)
    (hgood : ∀ w ∉ B, |(d w : ℝ) - (c w : ℝ)| ≤ ε * ((d w : ℝ) + (c w : ℝ))) :
    |(∫ z, f z.1 * g z.2 ∂ν) - (∫ z, f z.1 ∂ν) * (∫ z, g z.2 ∂ν)| ≤
      2 * ε + ∫ w in B, (d w : ℝ) + (c w : ℝ) ∂ρ := by
  have hDirect : ∫ w, (d w : ℝ) ∂ρ = 1 := by
    calc
      _ = ∫ _w, (1 : ℝ) ∂ρ.withDensity (fun w => (d w : ℝ≥0∞)) := by
        rw [integral_withDensity_eq_integral_smul hd]
        change _ = ∫ w, (d w : ℝ) * 1 ∂ρ
        simp only [mul_one]
      _ = 1 := by rw [← hD]; simp
  have hCross : ∫ w, (c w : ℝ) ∂ρ = 1 := by
    calc
      _ = ∫ _w, (1 : ℝ) ∂ρ.withDensity (fun w => (c w : ℝ≥0∞)) := by
        rw [integral_withDensity_eq_integral_smul hc]
        change _ = ∫ w, (c w : ℝ) * 1 ∂ρ
        simp only [mul_one]
      _ = 1 := by
        rw [← hC, integral_map measurable_cross.aemeasurable
          (measurable_const (a := (1 : ℝ))).aestronglyMeasurable]
        simp
  have hMass : ∫ w, (d w : ℝ) + (c w : ℝ) ∂ρ = 2 := by
    rw [integral_add di ci, hDirect, hCross]
    norm_num
  refine (abs_covariance_le_integral_density_sub ν f g hf hg bf bg ρ d c hd hc di ci hD hC).trans ?_
  simpa only [hMass, mul_comm ε 2] using
    integral_density_sub_le_good_bad ρ d c di ci hB he hgood

/-- A two-sided cross-ratio bound on the typical set gives the
relative density threshold without division by either density. -/
theorem relative_defect_le_of_crossRatio {a b t : ℝ} (ht : 1 ≤ t)
    (hab : a ≤ t * b) (hba : b ≤ t * a) :
    |a - b| ≤ ((t - 1) / (t + 1)) * (a + b) := by
  have hpos : 0 < t + 1 := by linarith
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hpos).mpr
  rw [← abs_of_pos hpos, ← abs_mul]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

#print axioms measurable_cross
#print axioms crossed_measure_eq_on_invariant
#print axioms covariance_eq_uncrossed_sub_crossed
#print axioms abs_covariance_le_integral_density_sub
#print axioms integral_density_sub_le_good_bad
#print axioms abs_covariance_le_of_good_bad
#print axioms relative_defect_le_of_crossRatio

end MathIR.StatMech.AveragedSeamDeterminant
