/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.MeasurableLIntegral
import MathIR.YM.BalabanStage15SeparatedBlocks
import MathIR.YM.BalabanBlockMomentNormalization
import MathIR.YM.BalabanStage16SmallField
import MathIR.YM.WilsonOptimalCouplingAndTensorizationBridge

/-! # Covariance bounds from a coupling to independent configurations -/

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanExteriorCovarianceCoupling

/-- Complete any coupling of submeasures by coupling their leftover
marginals with a normalized product. Both original marginal laws remain
exact, and the leftover branch has precisely the unmatched mass. -/
theorem exists_coupling_add_residual_of_marginal_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (σ : Measure (X × Y)) (hμ : σ.map Prod.fst ≤ μ) (hν : σ.map Prod.snd ≤ ν) :
    ∃ η : Measure (X × Y),
      η.map Prod.fst = μ - σ.map Prod.fst ∧ η.map Prod.snd = ν - σ.map Prod.snd ∧
      η Set.univ = 1 - σ Set.univ ∧
      (σ + η).map Prod.fst = μ ∧ (σ + η).map Prod.snd = ν := by
  let l := μ - σ.map Prod.fst
  let r := ν - σ.map Prod.snd
  let m := 1 - σ Set.univ
  haveI : IsFiniteMeasure (σ.map Prod.fst) := isFiniteMeasure_of_le μ hμ
  haveI : IsFiniteMeasure (σ.map Prod.snd) := isFiniteMeasure_of_le ν hν
  have hl : l Set.univ = m := by
    rw [Measure.sub_apply MeasurableSet.univ hμ, measure_univ, Measure.map_apply measurable_fst MeasurableSet.univ,
      Set.preimage_univ]
  have hr : r Set.univ = m := by
    rw [Measure.sub_apply MeasurableSet.univ hν, measure_univ, Measure.map_apply measurable_snd MeasurableSet.univ,
      Set.preimage_univ]
  have hm : m ≠ ⊤ := ne_of_lt ((tsub_le_self : 1 - σ Set.univ ≤ 1).trans_lt ENNReal.one_lt_top)
  letI : IsFiniteMeasure l := ⟨by rw [hl]; exact lt_top_iff_ne_top.mpr hm⟩
  letI : IsFiniteMeasure r := ⟨by rw [hr]; exact lt_top_iff_ne_top.mpr hm⟩
  have hFinish (η : Measure (X × Y)) (hL : η.map Prod.fst = l) (hR : η.map Prod.snd = r) :
      (σ + η).map Prod.fst = μ ∧ (σ + η).map Prod.snd = ν := by
    constructor
    · rw [Measure.map_add _ _ measurable_fst, hL, add_comm]
      exact Measure.sub_add_cancel_of_le hμ
    · rw [Measure.map_add _ _ measurable_snd, hR, add_comm]
      exact Measure.sub_add_cancel_of_le hν
  by_cases h0 : m = 0
  · have hL : (0 : Measure (X × Y)).map Prod.fst = l := by
      rw [Measure.map_zero]
      exact (Measure.measure_univ_eq_zero.mp (hl.trans h0)).symm
    have hR : (0 : Measure (X × Y)).map Prod.snd = r := by
      rw [Measure.map_zero]
      exact (Measure.measure_univ_eq_zero.mp (hr.trans h0)).symm
    exact ⟨0, hL, hR, h0.symm, hFinish 0 hL hR⟩
  · let η := m⁻¹ • l.prod r
    have hL : η.map Prod.fst = l := by
      dsimp only [η]
      rw [Measure.map_smul, Measure.map_fst_prod, hr, smul_smul,
        ENNReal.inv_mul_cancel h0 hm, one_smul]
    have hR : η.map Prod.snd = r := by
      dsimp only [η]
      rw [Measure.map_smul, Measure.map_snd_prod, hl, smul_smul,
        ENNReal.inv_mul_cancel h0 hm, one_smul]
    have hU : η Set.univ = m := by
      rw [← hl, ← hL, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
    exact ⟨η, hL, hR, hU, hFinish η hL hR⟩

#print axioms exists_coupling_add_residual_of_marginal_le

private theorem smul_cond_le_of_le_mass {Z : Type*} [MeasurableSpace Z] (ξ : Measure Z) [IsFiniteMeasure ξ]
    (A : Set Z) {m : ℝ≥0∞} (hξ : ξ A ≠ 0) (hm : m ≤ ξ A) : m • cond ξ A ≤ ξ := by
  rw [ProbabilityTheory.cond, smul_smul]
  have h : m * (ξ A)⁻¹ ≤ 1 := (mul_le_mul_of_nonneg_right hm zero_le).trans_eq (ENNReal.mul_inv_cancel hξ (measure_ne_top ξ A))
  refine le_trans (b := ξ.restrict A) ?_ Measure.restrict_le_self
  refine Measure.le_iff.mpr fun U hU => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h zero_le).trans_eq (one_mul _)


/-- A coupling of the two capped laws can be used on a maximal jointly
successful branch. Completing it with the residual marginals preserves
both original laws and makes success exactly the joint cap event. -/
theorem exists_exact_coupling_with_common_cap_branch
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set X} {T : Set Y} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hμ : μ S ≠ 0) (hν : ν T ≠ 0)
    (γ : Measure (X × Y))
    (hLeft : γ.map Prod.fst = cond μ S) (hRight : γ.map Prod.snd = cond ν T) :
    let m := min (μ S) (ν T)
    ∃ π : Measure (X × Y), π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
      π.restrict (S ×ˢ T) = m • γ ∧ π (S ×ˢ T)ᶜ = 1 - m := by
  let m := min (μ S) (ν T)
  let σ := m • γ
  let V := S ×ˢ T
  have hV : MeasurableSet V := hS.prod hT
  letI : IsProbabilityMeasure (cond μ S) := cond_isProbabilityMeasure hμ
  have hγU : γ Set.univ = 1 := by
    rw [← show γ.map Prod.fst Set.univ = γ Set.univ by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ], hLeft, measure_univ]
  have hσU : σ Set.univ = m := by
    rw [show σ = m • γ from rfl, Measure.smul_apply, smul_eq_mul, hγU, mul_one]
  have hσL : σ.map Prod.fst = m • cond μ S := by
    exact (Measure.map_smul m γ Prod.fst).trans (congrArg (fun ξ : Measure X => m • ξ) hLeft)
  have hσR : σ.map Prod.snd = m • cond ν T := by
    exact (Measure.map_smul m γ Prod.snd).trans (congrArg (fun ξ : Measure Y => m • ξ) hRight)
  have hDomL : σ.map Prod.fst ≤ μ := by
    rw [hσL]
    exact smul_cond_le_of_le_mass μ S hμ (show m ≤ μ S from min_le_left (μ S) (ν T))
  have hDomR : σ.map Prod.snd ≤ ν := by
    rw [hσR]
    exact smul_cond_le_of_le_mass ν T hν (show m ≤ ν T from min_le_right (μ S) (ν T))
  haveI : IsFiniteMeasure (σ.map Prod.fst) := isFiniteMeasure_of_le μ hDomL
  haveI : IsFiniteMeasure (σ.map Prod.snd) := isFiniteMeasure_of_le ν hDomR
  obtain ⟨η, hηL, hηR, hηU, hπL, hπR⟩ :=
    exists_coupling_add_residual_of_marginal_le σ hDomL hDomR
  have hOutsideL : σ (Prod.fst ⁻¹' Sᶜ) = 0 := by
    rw [← Measure.map_apply measurable_fst hS.compl, hσL, Measure.smul_apply, smul_eq_mul,
      cond_apply hS, Set.inter_compl_self, measure_empty, mul_zero, mul_zero]
  have hOutsideR : σ (Prod.snd ⁻¹' Tᶜ) = 0 := by
    rw [← Measure.map_apply measurable_snd hT.compl, hσR, Measure.smul_apply, smul_eq_mul,
      cond_apply hT, Set.inter_compl_self, measure_empty, mul_zero, mul_zero]
  have hOutside : σ Vᶜ = 0 := by
    have hSub : Vᶜ ⊆ Prod.fst ⁻¹' Sᶜ ∪ Prod.snd ⁻¹' Tᶜ := by
      intro z hz
      by_cases hL : z.1 ∈ S
      · by_cases hR : z.2 ∈ T
        · exact False.elim (hz ⟨hL, hR⟩)
        · exact Or.inr hR
      · exact Or.inl hL
    apply le_zero_iff.mp
    exact (measure_mono hSub).trans ((measure_union_le _ _).trans_eq (by rw [hOutsideL, hOutsideR, add_zero]))
  have hInside : η V = 0 := by
    apply le_zero_iff.mp
    rcases le_total (μ S) (ν T) with h | h
    · refine (measure_mono (show V ⊆ Prod.fst ⁻¹' S from fun _ hx => hx.1)).trans ?_
      rw [← Measure.map_apply measurable_fst hS, hηL, Measure.sub_apply hS]
      · rw [hσL, Measure.smul_apply, smul_eq_mul, cond_apply_self hμ (measure_ne_top μ S), mul_one, show m = μ S from min_eq_left h, tsub_self]
      · rw [hσL]
        exact smul_cond_le_of_le_mass μ S hμ (show m ≤ μ S from min_le_left (μ S) (ν T))
    · refine (measure_mono (show V ⊆ Prod.snd ⁻¹' T from fun _ hx => hx.2)).trans ?_
      rw [← Measure.map_apply measurable_snd hT, hηR, Measure.sub_apply hT]
      · rw [hσR, Measure.smul_apply, smul_eq_mul, cond_apply_self hν (measure_ne_top ν T), mul_one, show m = ν T from min_eq_right h, tsub_self]
      · rw [hσR]
        exact smul_cond_le_of_le_mass ν T hν (show m ≤ ν T from min_le_right (μ S) (ν T))
  have hσRes : σ.restrict V = σ := by
    have h := Measure.restrict_add_restrict_compl (μ := σ) hV
    rwa [Measure.restrict_eq_zero.mpr hOutside, add_zero] at h
  have hηFail : η Vᶜ = η Set.univ := by
    have h := measure_add_measure_compl hV (μ := η)
    rwa [hInside, zero_add] at h
  refine ⟨σ + η, hπL, hπR, ?_, ?_⟩
  · rw [Measure.restrict_add, hσRes, Measure.restrict_eq_zero.mpr hInside, add_zero]
  · rw [Measure.add_apply _ _ Vᶜ, hOutside, zero_add, hηFail, hηU, hσU]

#print axioms exists_exact_coupling_with_common_cap_branch


/-- A restriction to the complement carries the exact remaining marginal
after removing the marginal of the selected event. -/
theorem map_restrict_compl_eq_sub_of_finite
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure X) [IsFiniteMeasure π] {S : Set X} (hS : MeasurableSet S)
    {f : X → Y} (hf : Measurable f) :
    (π.restrict Sᶜ).map f = π.map f - (π.restrict S).map f := by
  letI : IsFiniteMeasure ((π.restrict S).map f) :=
    isFiniteMeasure_of_le (π.map f) (Measure.map_mono Measure.restrict_le_self hf)
  have hs : (π.restrict Sᶜ).map f + (π.restrict S).map f = π.map f := by
    rw [← Measure.map_add _ _ hf, add_comm, Measure.restrict_add_restrict_compl hS]
  rw [← hs, Measure.add_sub_cancel]

/-- A coupling cost on the successful branch adds to the cost on the exact
failure branch, whose contribution is bounded by its mass times the cost cap. -/
theorem integral_le_success_cost_add_of_restrict_eq_smul
    {X : Type*} [MeasurableSpace X]
    (π σ : Measure X) [IsFiniteMeasure π] {S : Set X} (hS : MeasurableSet S)
    (m : ℝ≥0∞) (hσ : π.restrict S = m • σ)
    {c : X → ℝ} (hc : Measurable c) {B : ℝ} (hc0 : ∀ x, 0 ≤ c x) (hcB : ∀ x, c x ≤ B) :
    (∫ x, c x ∂π) ≤ m.toReal * (∫ x, c x ∂σ) + B * π.real Sᶜ := by
  have hI : Integrable c π := Integrable.of_bound hc.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_of_nonneg (hc0 x)] using hcB x)
  have hFail : (∫ x in Sᶜ, c x ∂π) ≤ B * π.real Sᶜ := by
    have h := integral_mono (μ := π.restrict Sᶜ) hI.integrableOn (integrable_const B) hcB
    simpa only [setIntegral_const, smul_eq_mul, mul_comm (π.real Sᶜ)] using h
  rw [← integral_add_compl hS hI, hσ, integral_smul_measure, smul_eq_mul]
  exact add_le_add le_rfl hFail

#print axioms map_restrict_compl_eq_sub_of_finite
#print axioms integral_le_success_cost_add_of_restrict_eq_smul

private noncomputable def couplingResidualKernel
    {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (K J : Kernel A X) [IsFiniteKernel J] (h : ∀ a, J a ≤ K a) : Kernel A X :=
  ⟨fun a => K a - J a, Measure.measurable_of_measurable_coe _ fun S hS => by
    have hEq : (fun a => (K a - J a) S) = fun a => K a S - J a S := by
      funext a
      exact Measure.sub_apply hS (h a)
    rw [hEq]
    exact (K.measurable_coe hS).sub (J.measurable_coe hS)⟩

private noncomputable def scaleKernelByMeasurableMass
    {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (K : Kernel A X) (c : A → ℝ≥0∞) (hc : Measurable c) : Kernel A X :=
  ⟨fun a => c a • K a, Measure.measurable_of_measurable_coe _ fun S hS => by
    simp_rw [Measure.smul_apply, smul_eq_mul]
    exact hc.mul (K.measurable_coe hS)⟩

/-- A measurable family of subcouplings can be completed by a measurable
family of residual couplings. The original kernel marginals hold pointwise,
including states with no remaining mass. -/
theorem exists_measurable_coupling_completion_of_marginal_le
    {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel A X) (J : Kernel A Y) [IsMarkovKernel K] [IsMarkovKernel J]
    (σ : Kernel A (X × Y)) [IsFiniteKernel σ]
    (hL : ∀ a, (σ a).map Prod.fst ≤ K a) (hR : ∀ a, (σ a).map Prod.snd ≤ J a) :
    ∃ η : Kernel A (X × Y),
      (∀ a, (η a).map Prod.fst = K a - (σ a).map Prod.fst) ∧
      (∀ a, (η a).map Prod.snd = J a - (σ a).map Prod.snd) ∧
      (∀ a, η a Set.univ = 1 - σ a Set.univ) ∧
      (∀ a, ((σ + η) a).map Prod.fst = K a) ∧
      (∀ a, ((σ + η) a).map Prod.snd = J a) ∧
      IsMarkovKernel (σ + η) := by
  have hLf (a : A) : σ.fst a ≤ K a := by
    simpa only [Kernel.fst_apply] using hL a
  have hRf (a : A) : σ.snd a ≤ J a := by
    simpa only [Kernel.snd_apply] using hR a
  let l := couplingResidualKernel K σ.fst hLf
  let r := couplingResidualKernel J σ.snd hRf
  have hl (a : A) : l a = K a - (σ a).map Prod.fst := by
    change K a - σ.fst a = _
    rw [Kernel.fst_apply]
  have hr (a : A) : r a = J a - (σ a).map Prod.snd := by
    change J a - σ.snd a = _
    rw [Kernel.snd_apply]
  letI : IsFiniteKernel l := isFiniteKernel_of_le (ν := K) (fun a => by
    rw [hl]; exact Measure.sub_le)
  letI : IsFiniteKernel r := isFiniteKernel_of_le (ν := J) (fun a => by
    rw [hr]; exact Measure.sub_le)
  let m (a : A) := 1 - σ a Set.univ
  have hMass : Measurable m := measurable_const.sub (σ.measurable_coe MeasurableSet.univ)
  let η := scaleKernelByMeasurableMass (l ×ₖ r) (fun a => (m a)⁻¹) hMass.inv
  have hLmass (a : A) : l a Set.univ = m a := by
    rw [hl, Measure.sub_apply MeasurableSet.univ (hL a), measure_univ,
      Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
  have hRmass (a : A) : r a Set.univ = m a := by
    rw [hr, Measure.sub_apply MeasurableSet.univ (hR a), measure_univ,
      Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ]
  have hComp (a : A) : (η a).map Prod.fst = l a ∧ (η a).map Prod.snd = r a := by
    have hEta : η a = (m a)⁻¹ • (l a).prod (r a) := by
      change (m a)⁻¹ • (l ×ₖ r) a = _
      rw [Kernel.prod_apply]
    have hmT : m a ≠ ⊤ := ne_of_lt (tsub_le_self.trans_lt ENNReal.one_lt_top)
    by_cases h0 : m a = 0
    · have hl0 : l a = 0 := Measure.measure_univ_eq_zero.mp ((hLmass a).trans h0)
      have hr0 : r a = 0 := Measure.measure_univ_eq_zero.mp ((hRmass a).trans h0)
      simp [hEta, hl0, hr0]
    · constructor
      · rw [hEta, Measure.map_smul, Measure.map_fst_prod, hRmass, smul_smul,
          ENNReal.inv_mul_cancel h0 hmT, one_smul]
      · rw [hEta, Measure.map_smul, Measure.map_snd_prod, hLmass, smul_smul,
          ENNReal.inv_mul_cancel h0 hmT, one_smul]
  have hUniv (a : A) : η a Set.univ = m a := by
    rw [← hLmass a, ← (hComp a).1, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
  have hLeft (a : A) : ((σ + η) a).map Prod.fst = K a := by
    change (σ a + η a).map Prod.fst = _
    rw [Measure.map_add _ _ measurable_fst, (hComp a).1, hl, add_comm, Measure.sub_add_cancel_of_le (hL a)]
  have hRight (a : A) : ((σ + η) a).map Prod.snd = J a := by
    change (σ a + η a).map Prod.snd = _
    rw [Measure.map_add _ _ measurable_snd, (hComp a).2, hr, add_comm, Measure.sub_add_cancel_of_le (hR a)]
  have hMarkov : IsMarkovKernel (σ + η) := ⟨fun a => ⟨by
    rw [← show (((σ + η) a).map Prod.fst) Set.univ = ((σ + η) a) Set.univ by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ], hLeft, measure_univ]⟩⟩
  exact ⟨η, fun a => (hComp a).1.trans (hl a), fun a => (hComp a).2.trans (hr a),
    hUniv, hLeft, hRight, hMarkov⟩

#print axioms exists_measurable_coupling_completion_of_marginal_le

/-- A coupling of one sample from the original law and an independent
pair gives a covariance estimate in terms of the two mean changes in
the tests along that coupling. -/
theorem abs_covariance_le_coupling_displacements
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (γ : Measure (X × (X × X))) (hγ₁ : γ.map Prod.fst = μ) (hγ₂ : γ.map Prod.snd = μ.prod μ)
    (F G : X → ℝ) (hF : Measurable F) (hG : Measurable G) (C D : ℝ)
    (hFC : ∀ x, |F x| ≤ C) (hGD : ∀ x, |G x| ≤ D) :
    |covariance F G μ| ≤
      D * (∫ z, |F z.1 - F z.2.1| ∂γ) + C * ∫ z, |G z.1 - G z.2.2| ∂γ := by
  letI : IsProbabilityMeasure γ := ⟨by
    have h := congrFun (congrArg (fun m : Measure X => fun s => m s) hγ₁) Set.univ
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
    exact h.trans (measure_univ (μ := μ))⟩
  have hF₂ : MemLp F 2 μ := MemLp.of_bound hF.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hFC x)
  have hG₂ : MemLp G 2 μ := MemLp.of_bound hG.aestronglyMeasurable D
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hGD x)
  let L := fun z : X × (X × X) => F z.1 * G z.1
  let R := fun z : X × (X × X) => F z.2.1 * G z.2.2
  let U := fun z : X × (X × X) => F z.1 - F z.2.1
  let V := fun z : X × (X × X) => G z.1 - G z.2.2
  have hC : 0 ≤ C := by
    obtain ⟨x⟩ : Nonempty X := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg (F x)).trans (hFC x)
  have hD : 0 ≤ D := by
    obtain ⟨x⟩ : Nonempty X := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg (G x)).trans (hGD x)
  have hB (x y : X) : ‖F x * G y‖ ≤ C * D := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hFC x) (hGD y) (abs_nonneg _) hC
  have hL : Integrable L γ :=
    Integrable.of_bound ((hF.mul hG).comp measurable_fst).aestronglyMeasurable (C * D)
      (Filter.Eventually.of_forall fun z => hB z.1 z.1)
  have hR : Integrable R γ :=
    Integrable.of_bound (((hF.comp measurable_fst).mul (hG.comp measurable_snd)).comp
      measurable_snd).aestronglyMeasurable (C * D) (Filter.Eventually.of_forall fun z => hB z.2.1 z.2.2)
  have hU : Integrable U γ :=
    Integrable.of_bound ((hF.comp measurable_fst).sub
      (hF.comp (measurable_fst.comp measurable_snd))).aestronglyMeasurable (2 * C)
      (Filter.Eventually.of_forall fun z => by
        change ‖F z.1 - F z.2.1‖ ≤ _
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith [hFC z.1, hFC z.2.1]))
  have hV : Integrable V γ :=
    Integrable.of_bound ((hG.comp measurable_fst).sub
      (hG.comp (measurable_snd.comp measurable_snd))).aestronglyMeasurable (2 * D)
      (Filter.Eventually.of_forall fun z => by
        change ‖G z.1 - G z.2.2‖ ≤ _
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith [hGD z.1, hGD z.2.2]))
  have hLeft : (∫ z, L z ∂γ) = ∫ x, F x * G x ∂μ := by
    have hm : Measurable (fun x => F x * G x) := hF.mul hG
    rw [← hγ₁, integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
  have hRight : (∫ z, R z ∂γ) = (∫ x, F x ∂μ) * ∫ x, G x ∂μ := by
    have hm : Measurable (fun z : X × X => F z.1 * G z.2) :=
      (hF.comp measurable_fst).mul (hG.comp measurable_snd)
    rw [← integral_prod_mul, ← hγ₂, integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
  have hCov : covariance F G μ = ∫ z, (L z - R z) ∂γ := by
    rw [covariance_eq_sub hF₂ hG₂, integral_sub hL hR, hLeft, hRight]
    rfl
  have hPoint (z : X × (X × X)) : |L z - R z| ≤ D * |U z| + C * |V z| := by
    have hRep : L z - R z = G z.1 * U z + F z.2.1 * V z := by dsimp [L, R, U, V]; ring
    rw [hRep]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hGD z.1) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hFC z.2.1) (abs_nonneg _)))
  rw [hCov]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ z, D * |U z| + C * |V z| ∂γ :=
      integral_mono (by simpa only [Pi.sub_apply] using (hL.sub hR).abs)
        ((hU.abs.const_mul D).add (hV.abs.const_mul C)) hPoint
    _ = _ := by
      rw [integral_add (hU.abs.const_mul D) (hV.abs.const_mul C), integral_const_mul, integral_const_mul]

private theorem integral_abs_displacement_le_cost_add_bad
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) (γ : Measure Ω) [IsProbabilityMeasure γ]
    (p p' : Ω → X) (hp : Measurable p) (hp' : Measurable p')
    (hm : γ.map p = μ) (hm' : γ.map p' = μ) (S : Set X) (hS : MeasurableSet S)
    (U : X → ℝ) (C K : ℝ) (hB : ∀ x, |U x| ≤ C)
    (cost : Ω → ℝ) (hCost : Integrable cost γ) (hPos : ∀ z, 0 ≤ cost z) (hK : 0 ≤ K)
    (hGood : ∀ z, p z ∈ S → p' z ∈ S → |U (p z) - U (p' z)| ≤ K * cost z) :
    (∫ z, |U (p z) - U (p' z)| ∂γ) ≤ K * (∫ z, cost z ∂γ) + 4 * C * μ.real Sᶜ := by
  classical
  let B : X → ℝ := Sᶜ.indicator (fun _ => 1)
  have hBM : Measurable B := measurable_const.indicator hS.compl
  have hbInt (w : Ω → X) (hw : Measurable w) : Integrable (fun z => B (w z)) γ :=
    Integrable.of_bound (hBM.comp hw).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => by
      by_cases hz : w z ∈ S <;> simp [B, hz])
  have hbMean (w : Ω → X) (hw : Measurable w) (hwMap : γ.map w = μ) :
      (∫ z, B (w z) ∂γ) = μ.real Sᶜ := by
    rw [← integral_map hw.aemeasurable hBM.aestronglyMeasurable, hwMap]
    exact integral_indicator_one hS.compl
  have hC : 0 ≤ C := by
    obtain ⟨z⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure γ
    exact (abs_nonneg _).trans (hB (p z))
  have hPt (z : Ω) : |U (p z) - U (p' z)| ≤ K * cost z + 2 * C * (B (p z) + B (p' z)) := by
    have hMax : |U (p z) - U (p' z)| ≤ 2 * C :=
      (abs_sub _ _).trans (by linarith [hB (p z), hB (p' z)])
    have hKC : 0 ≤ K * cost z := mul_nonneg hK (hPos z)
    by_cases h : p z ∈ S <;> by_cases h' : p' z ∈ S
    · simpa [B, h, h'] using hGood z h h'
    · simp only [B, Set.indicator_of_mem ((show p' z ∈ Sᶜ from h')),
        Set.indicator_of_notMem (show p z ∉ Sᶜ from fun hz => hz h), zero_add, mul_one]
      linarith
    · simp only [B, Set.indicator_of_mem ((show p z ∈ Sᶜ from h)),
        Set.indicator_of_notMem (show p' z ∉ Sᶜ from fun hz => hz h'), add_zero, mul_one]
      linarith
    · simp only [B, Set.indicator_of_mem ((show p z ∈ Sᶜ from h)),
        Set.indicator_of_mem ((show p' z ∈ Sᶜ from h'))]
      linarith
  have hIntB : Integrable (fun z => 2 * C * (B (p z) + B (p' z))) γ := by
    exact ((hbInt p hp).add (hbInt p' hp')).const_mul (2 * C)
  calc
    _ ≤ ∫ z, K * cost z + 2 * C * (B (p z) + B (p' z)) ∂γ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        ((hCost.const_mul K).add hIntB) (Filter.Eventually.of_forall hPt)
    _ = _ := by
      rw [integral_add (hCost.const_mul K) hIntB, integral_const_mul, integral_const_mul,
        integral_add (hbInt p hp) (hbInt p' hp'), hbMean p hp hm, hbMean p' hp' hm']
      ring

open MathIR.YM.BalabanBlockExteriorSensitivity
open MathIR.YM.BalabanBlockMomentNormalization
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanStage14
open MathIR.YM.BalabanStage15
open MathIR.YM.BalabanStage15RealDLR
open MathIR.YM.BalabanStage15SeparatedBlocks
open MathIR.YM.BalabanStage16
open MathIR.YM.SU2WilsonMeasureAndGauge

variable {d s N : ℕ} [NeZero s] [NeZero N]


/-- Any coupling of the exact conditional chart laws can be used on the
joint success branch of a coupling of the original regional Wilson laws.
The complement has the exact unmatched box mass. -/
theorem exists_specKR_coupling_with_boxChart_success
    {β : ℝ} (hβ : 0 < β) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (e e' : XL d s N R → SU2) (p : ℝ)
    (hLeftMass : specKRBlockChartMeasure β v R e (regionalEuclideanBox R p) ≠ 0)
    (hRightMass : specKRBlockChartMeasure β v R e' (regionalEuclideanBox R p) ≠ 0)
    (γ : Measure (EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) ×
      EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)))
    (hLeft : γ.map Prod.fst = cond (specKRBlockChartMeasure β v R e) (regionalEuclideanBox R p))
    (hRight : γ.map Prod.snd = cond (specKRBlockChartMeasure β v R e') (regionalEuclideanBox R p)) :
    let B := upperGnomonicFillingBox (ι := RL d s N R) (((s : ℝ) / Real.sqrt β) * p)
    let f := regionalBlockChartLift (s := s) β R
    let μ := specKR β v R e
    let ν := specKR β v R e'
    let m := min (μ B) (ν B)
    ∃ π : Measure ((RL d s N R → SU2) × (RL d s N R → SU2)),
      π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
      π.restrict (B ×ˢ B) = m • γ.map (fun z => (f z.1, f z.2)) ∧
      π (B ×ˢ B)ᶜ = 1 - m := by
  let X := EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)
  let B := upperGnomonicFillingBox (ι := RL d s N R) (((s : ℝ) / Real.sqrt β) * p)
  let f := regionalBlockChartLift (s := s) β R
  let μ := specKR β v R e
  let ν := specKR β v R e'
  let lift (z : X × X) := (f z.1, f z.2)
  letI : IsProbabilityMeasure μ := ⟨specKR_univ β v R e⟩
  letI : IsProbabilityMeasure ν := ⟨specKR_univ β v R e'⟩
  have hB : MeasurableSet B := measurableSet_upperGnomonicFillingBox _
  have hμ : μ B ≠ 0 := (specKRBlockChartMeasure_box_eq_specKR_fillingBox hβ v R e p) ▸ hLeftMass
  have hν : ν B ≠ 0 := (specKRBlockChartMeasure_box_eq_specKR_fillingBox hβ v R e' p) ▸ hRightMass
  have hf : Measurable f := measurable_regionalBlockChartLift β R
  have hlift : Measurable lift := (hf.comp measurable_fst).prodMk (hf.comp measurable_snd)
  have hL : (γ.map lift).map Prod.fst = cond μ B := by
    rw [Measure.map_map measurable_fst hlift, show Prod.fst ∘ lift = f ∘ Prod.fst from rfl,
      ← Measure.map_map hf measurable_fst, hLeft]
    exact map_cond_specKRBlockChartMeasure_box_eq_cond_specKR_fillingBox hβ v R e p
  have hR : (γ.map lift).map Prod.snd = cond ν B := by
    rw [Measure.map_map measurable_snd hlift, show Prod.snd ∘ lift = f ∘ Prod.snd from rfl,
      ← Measure.map_map hf measurable_snd, hRight]
    exact map_cond_specKRBlockChartMeasure_box_eq_cond_specKR_fillingBox hβ v R e' p
  exact exists_exact_coupling_with_common_cap_branch hB hB hμ hν (γ.map lift) hL hR

#print axioms exists_specKR_coupling_with_boxChart_success


/-- The failure branch in the exact regional Wilson coupling has the
original marginals minus the successful mass of each conditioned law.
It is the restriction to failure, so it can be handed to a subsequent
update without replacing either residual marginal. -/
theorem exists_specKR_coupling_with_exact_boxChart_failure_marginals
    {β : ℝ} (hβ : 0 < β) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (e e' : XL d s N R → SU2) (p : ℝ)
    (hLeftMass : specKRBlockChartMeasure β v R e (regionalEuclideanBox R p) ≠ 0)
    (hRightMass : specKRBlockChartMeasure β v R e' (regionalEuclideanBox R p) ≠ 0)
    (γ : Measure (EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) ×
      EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)))
    (hLeft : γ.map Prod.fst = cond (specKRBlockChartMeasure β v R e) (regionalEuclideanBox R p))
    (hRight : γ.map Prod.snd = cond (specKRBlockChartMeasure β v R e') (regionalEuclideanBox R p)) :
    let B := upperGnomonicFillingBox (ι := RL d s N R) (((s : ℝ) / Real.sqrt β) * p)
    let f := regionalBlockChartLift (s := s) β R
    let μ := specKR β v R e
    let ν := specKR β v R e'
    let m := min (μ B) (ν B)
    ∃ π : Measure ((RL d s N R → SU2) × (RL d s N R → SU2)),
      π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
      π.restrict (B ×ˢ B) = m • γ.map (fun z => (f z.1, f z.2)) ∧
      π (B ×ˢ B)ᶜ = 1 - m ∧
      (π.restrict (B ×ˢ B)ᶜ).map Prod.fst = μ - m • cond μ B ∧
      (π.restrict (B ×ˢ B)ᶜ).map Prod.snd = ν - m • cond ν B := by
  let X := EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)
  let B := upperGnomonicFillingBox (ι := RL d s N R) (((s : ℝ) / Real.sqrt β) * p)
  let f := regionalBlockChartLift (s := s) β R
  let μ := specKR β v R e
  let ν := specKR β v R e'
  let m := min (μ B) (ν B)
  let lift (z : X × X) := (f z.1, f z.2)
  have hB : MeasurableSet B := measurableSet_upperGnomonicFillingBox _
  letI : IsProbabilityMeasure μ := ⟨specKR_univ β v R e⟩
  obtain ⟨π, hπL, hπR, hπS, hπM⟩ :=
    exists_specKR_coupling_with_boxChart_success hβ v R e e' p hLeftMass hRightMass γ hLeft hRight
  change π.map Prod.fst = μ at hπL
  change π.map Prod.snd = ν at hπR
  change π.restrict (B ×ˢ B) = m • γ.map lift at hπS
  letI : IsFiniteMeasure π := ⟨by
    rw [← show π.map Prod.fst Set.univ = π Set.univ by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ],
      hπL, measure_univ]
    exact ENNReal.one_lt_top⟩
  have hf : Measurable f := measurable_regionalBlockChartLift β R
  have hlift : Measurable lift := (hf.comp measurable_fst).prodMk (hf.comp measurable_snd)
  have hL : (γ.map lift).map Prod.fst = cond μ B := by
    rw [Measure.map_map measurable_fst hlift, show Prod.fst ∘ lift = f ∘ Prod.fst from rfl,
      ← Measure.map_map hf measurable_fst, hLeft]
    exact map_cond_specKRBlockChartMeasure_box_eq_cond_specKR_fillingBox hβ v R e p
  have hR : (γ.map lift).map Prod.snd = cond ν B := by
    rw [Measure.map_map measurable_snd hlift, show Prod.snd ∘ lift = f ∘ Prod.snd from rfl,
      ← Measure.map_map hf measurable_snd, hRight]
    exact map_cond_specKRBlockChartMeasure_box_eq_cond_specKR_fillingBox hβ v R e' p
  exact ⟨π, hπL, hπR, hπS, hπM,
    by rw [map_restrict_compl_eq_sub_of_finite π (hB.prod hB) measurable_fst, hπL, hπS, Measure.map_smul, hL],
    by rw [map_restrict_compl_eq_sub_of_finite π (hB.prod hB) measurable_snd, hπR, hπS, Measure.map_smul, hR]⟩

#print axioms exists_specKR_coupling_with_exact_boxChart_failure_marginals

/-- Covariance in the exact Wilson law is controlled by displacement of
the actual one-block conditional means along a coupling with independent
copies of that same law. -/
theorem abs_condLaw5_block_covariance_le_coupling
    (β : ℝ) (v : Block d N × Fin d → SU2) (q r : Block d N) (hSep : ¬ InCollar q r)
    (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (C D : ℝ)
    (hFC : ∀ a, |f a| ≤ C) (hGD : ∀ b, |g b| ≤ D)
    (γ : Measure ((Link d s N → SU2) × ((Link d s N → SU2) × (Link d s N → SU2))))
    (hγ₁ : γ.map Prod.fst = condLaw5 β v)
    (hγ₂ : γ.map Prod.snd = (condLaw5 β v).prod (condLaw5 β v)) :
    let U := fun W => ∫ a, f a ∂specKV β v q (extOf q W)
    let V := fun W => ∫ b, g b ∂specKV β v r (extOf r W)
    |covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
      (fun W => g (fun b => W b.1.1.1)) (condLaw5 β v)| ≤
      D * (∫ z, |U z.1 - U z.2.1| ∂γ) + C * ∫ z, |V z.1 - V z.2.2| ∂γ := by
  let U := fun W => ∫ a, f a ∂specKV β v q (extOf q W)
  let V := fun W => ∫ b, g b ∂specKV β v r (extOf r W)
  have hU : Measurable U := (measurable_integral_specKV β v q f hf).comp (measurable_extOf q)
  have hV : Measurable V := (measurable_integral_specKV β v r g hg).comp (measurable_extOf r)
  have hUb (W : Link d s N → SU2) : |U W| ≤ C := by
    simpa only [U, Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := specKV β v q (extOf q W)) (f := f) (C := C)
        (Filter.Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hFC a)
  have hVb (W : Link d s N → SU2) : |V W| ≤ D := by
    simpa only [V, Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := specKV β v r (extOf r W)) (f := g) (C := D)
        (Filter.Eventually.of_forall fun b => by simpa only [Real.norm_eq_abs] using hGD b)
  dsimp only
  rw [condLaw5_twoBlock_covariance_eq_specKV β v q r hSep f g hf hg C D hFC hGD]
  exact abs_covariance_le_coupling_displacements (condLaw5 β v) γ hγ₁ hγ₂ U V hU hV C D hUb hVb

private theorem measurable_qd_comp {X : Type*} [MeasurableSpace X]
    {u v : X → SU2} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun x => qd (u x) (v x) := by
  have hSq (p r : SU2) : qd p r = Real.sqrt ((p.a0 - r.a0) ^ 2 + (p.a1 - r.a1) ^ 2 +
        (p.a2 - r.a2) ^ 2 + (p.a3 - r.a3) ^ 2) := by
    rw [← qd_sq, Real.sqrt_sq (qd_nonneg _ _)]
  simp_rw [hSq]
  exact Real.continuous_sqrt.measurable.comp
    (((((SU2.measurable_a0.comp hu).sub (SU2.measurable_a0.comp hv)).pow_const 2).add
        (((SU2.measurable_a1.comp hu).sub (SU2.measurable_a1.comp hv)).pow_const 2)).add
        (((SU2.measurable_a2.comp hu).sub (SU2.measurable_a2.comp hv)).pow_const 2) |>.add
        (((SU2.measurable_a3.comp hu).sub (SU2.measurable_a3.comp hv)).pow_const 2))

/-- The exact event that exterior links of touching plaquettes obey the
chordal cutoff. It constrains only free links outside the chosen block. -/
def smallTouchingExterior (q : Block d N) (ε : ℝ) : Set (Link d s N → SU2) :=
  {W | ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (extOf q W c) SU2.one ≤ ε}

theorem measurableSet_smallTouchingExterior (q : Block d N) (ε : ℝ) :
    MeasurableSet (smallTouchingExterior (s := s) q ε) := by
  classical
  have hSet : smallTouchingExterior (s := s) q ε =
      ⋂ c : EL d s N q, ⋂ _ : TouchLink q c.1.1.1, {W | qd (extOf q W c) SU2.one ≤ ε} := by
    ext W
    simp [smallTouchingExterior]
  rw [hSet]
  exact MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_qd_comp ((measurable_pi_apply c).comp (measurable_extOf q))
      measurable_const) measurable_const

/-- Chordal transport cost on the touching exterior links only. -/
noncomputable def touchingExteriorCost (q : Block d N) (W W' : Link d s N → SU2) : ℝ :=
  ∑ c ∈ touchingExteriorLinks (s := s) q, qd (extOf q W c) (extOf q W' c)

private theorem touchingExteriorCost_integrable {Ω : Type*} [MeasurableSpace Ω]
    (γ : Measure Ω) [IsProbabilityMeasure γ] (q : Block d N)
    (p p' : Ω → (Link d s N → SU2)) (hp : Measurable p) (hp' : Measurable p') :
    Integrable (fun z => touchingExteriorCost q (p z) (p' z)) γ := by
  have hm (c : EL d s N q) : Measurable fun z => qd (extOf q (p z) c) (extOf q (p' z) c) :=
    measurable_qd_comp ((measurable_pi_apply c).comp ((measurable_extOf q).comp hp))
      ((measurable_pi_apply c).comp ((measurable_extOf q).comp hp'))
  have hb (u v : SU2) : qd u v ≤ 2 := by
    rw [← norm_gaugeToPhys_sub]
    exact (norm_sub_le _ _).trans_eq (by norm_num [MathIR.YM.SU2PhysicalWilson.SU2.norm_val])
  refine Integrable.of_bound (Finset.measurable_sum _ fun c _ => hm c).aestronglyMeasurable
    (2 * (touchingExteriorLinks (s := s) q).card) (Filter.Eventually.of_forall fun z => ?_)
  rw [touchingExteriorCost, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => qd_nonneg _ _)]
  calc
    _ ≤ ∑ c ∈ touchingExteriorLinks (s := s) q, (2 : ℝ) := Finset.sum_le_sum fun _ _ => hb _ _
    _ = _ := by simp [mul_comm]

/-- The expectation of the exact conditional-mean change along a coupling
is bounded by touching-link transport and the original law's bad-collar
mass. Both coupling endpoints must have the same exact marginal. -/
theorem integral_specKV_mean_displacement_le_touching_cost_add_bad
    {Ω : Type*} [MeasurableSpace Ω] (γ : Measure Ω) [IsProbabilityMeasure γ]
    (p p' : Ω → (Link d s N → SU2)) (hp : Measurable p) (hp' : Measurable p')
    {β ε κ : ℝ} (hβ : 1 ≤ β) (hε : 0 ≤ ε) (hscale : β * ε ^ 2 ≤ κ ^ 2)
    (hm : γ.map p = condLaw5 β (fun _ => 1)) (hm' : γ.map p' = condLaw5 β (fun _ => 1))
    (q : Block d N) (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ a, |f a| ≤ C) :
    let U := fun W => ∫ a, f a ∂specKV β (fun _ => 1) q (extOf q W)
    (∫ z, |U (p z) - U (p' z)| ∂γ) ≤
      256 * C * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ *
          (∫ z, touchingExteriorCost q (p z) (p' z) ∂γ) +
        4 * C * (condLaw5 β (fun _ => 1)).real (smallTouchingExterior (s := s) q ε)ᶜ := by
  let U := fun W => ∫ a, f a ∂specKV β (fun _ => 1) q (extOf q W)
  let K := 256 * C * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ
  have hUb (W : Link d s N → SU2) : |U W| ≤ C := by
    simpa only [U, Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := specKV β (fun _ => 1) q (extOf q W)) (f := f) (C := C)
        (Filter.Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hC a)
  have hC₀ : 0 ≤ C := (abs_nonneg (f (fun _ => 1))).trans (hC (fun _ => 1))
  have hK : 0 ≤ K := by unfold K identityBlockChordMomentConstant; positivity
  have hCost := touchingExteriorCost_integrable γ q p p' hp hp'
  have hPoint (z : Ω) (h : p z ∈ smallTouchingExterior q ε) (h' : p' z ∈ smallTouchingExterior q ε) :
      |U (p z) - U (p' z)| ≤ K * touchingExteriorCost q (p z) (p' z) := by
    have h := abs_integral_specKV_sub_le_sqrt_beta_mul_touching_displacement
      hβ hε hscale q (extOf q (p z)) (extOf q (p' z)) h h' f hf C hC
    simpa only [U, K, touchingExteriorCost, qd_comm] using h
  exact integral_abs_displacement_le_cost_add_bad _ γ p p' hp hp' hm hm' _
    (measurableSet_smallTouchingExterior q ε) U C K hUb _ hCost
    (fun _ => Finset.sum_nonneg fun _ _ => qd_nonneg _ _) hK hPoint

set_option maxHeartbeats 750000 in
/-- For the identity-coarse Wilson law, any coupling with two independent
copies bounds separated-block covariance by the two touching-link
transport costs and the two exact bad-collar masses. -/
theorem abs_condLaw5_block_covariance_le_touching_cost_add_bad {β ε κ : ℝ}
    (hβ : 1 ≤ β) (hε : 0 ≤ ε) (hscale : β * ε ^ 2 ≤ κ ^ 2)
    (q r : Block d N) (hSep : ¬ InCollar q r)
    (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (C D : ℝ)
    (hFC : ∀ a, |f a| ≤ C) (hGD : ∀ b, |g b| ≤ D)
    (γ : Measure ((Link d s N → SU2) × ((Link d s N → SU2) × (Link d s N → SU2))))
    (hγ₁ : γ.map Prod.fst = condLaw5 β (fun _ => 1))
    (hγ₂ : γ.map Prod.snd = (condLaw5 β (fun _ => 1)).prod (condLaw5 β (fun _ => 1))) :
    let μ := condLaw5 (d := d) (s := s) (N := N) β (fun _ => (1 : SU2))
    let Q := 256 * C * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ
    let R := 256 * D * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N r)) κ
    |covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
      (fun W => g (fun b => W b.1.1.1)) μ| ≤
      D * (Q * (∫ z, touchingExteriorCost q z.1 z.2.1 ∂γ) + 4 * C * μ.real (smallTouchingExterior q ε)ᶜ) +
      C * (R * (∫ z, touchingExteriorCost r z.1 z.2.2 ∂γ) + 4 * D * μ.real (smallTouchingExterior r ε)ᶜ) := by
  let μ := condLaw5 (d := d) (s := s) (N := N) β (fun _ => (1 : SU2))
  letI : IsProbabilityMeasure γ := ⟨by
    have h := congrArg (fun m : Measure (Link d s N → SU2) => m Set.univ) hγ₁
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
    exact h.trans (measure_univ (μ := μ))⟩
  have hmQ : γ.map (Prod.fst ∘ Prod.snd) = μ := by
    rw [← Measure.map_map measurable_fst measurable_snd, hγ₂,
      (measurePreserving_fst (μ := μ) (ν := μ)).map_eq]
  have hmR : γ.map (Prod.snd ∘ Prod.snd) = μ := by
    rw [← Measure.map_map measurable_snd measurable_snd, hγ₂,
      (measurePreserving_snd (μ := μ) (ν := μ)).map_eq]
  have hQ := integral_specKV_mean_displacement_le_touching_cost_add_bad γ Prod.fst
    (Prod.fst ∘ Prod.snd) measurable_fst (measurable_fst.comp measurable_snd)
    hβ hε hscale hγ₁ hmQ q f hf C hFC
  have hR := integral_specKV_mean_displacement_le_touching_cost_add_bad γ Prod.fst
    (Prod.snd ∘ Prod.snd) measurable_fst (measurable_snd.comp measurable_snd)
    hβ hε hscale hγ₁ hmR r g hg D hGD
  have hC₀ : 0 ≤ C := (abs_nonneg (f (fun _ => 1))).trans (hFC (fun _ => 1))
  have hD₀ : 0 ≤ D := (abs_nonneg (g (fun _ => 1))).trans (hGD (fun _ => 1))
  exact (abs_condLaw5_block_covariance_le_coupling β (fun _ => 1) q r hSep f g hf hg C D
    hFC hGD γ hγ₁ hγ₂).trans
      (add_le_add (mul_le_mul_of_nonneg_left hQ hD₀) (mul_le_mul_of_nonneg_left hR hC₀))

/-- Only exterior free links on touching plaquettes are retained. -/
abbrev TouchingExteriorConfig (q : Block d N) :=
  {c : EL d s N q // c ∈ touchingExteriorLinks (s := s) q} → SU2

/-- Restriction of a full configuration to the exact touching exterior. -/
def readTouchingExterior (q : Block d N) (W : Link d s N → SU2) : TouchingExteriorConfig (s := s) q :=
  fun c => extOf q W c.1

theorem measurable_readTouchingExterior (q : Block d N) :
    Measurable (readTouchingExterior (s := s) q) :=
  measurable_pi_lambda _ fun c => (measurable_pi_apply c.1).comp (measurable_extOf q)

omit [NeZero N] in
private theorem twoBlockLift_of_common_collar (q r b : Block d N)
    (hq : InCollar q b) (hr : InCollar r b) (i : Fin d) :
    ∃ z : ℤ, -2 ≤ z ∧ z ≤ 2 ∧ (z : ZMod N) = r i - q i := by
  have lift (q' : Block d N) (hb : InCollar q' b) :
      ∃ z : ℤ, -1 ≤ z ∧ z ≤ 1 ∧ (z : ZMod N) = b i - q' i := by
    rcases hb i with hZero | hOne | hNeg
    · exact ⟨0, by decide, by decide, by simpa only [Int.cast_zero] using hZero.symm⟩
    · exact ⟨1, by decide, by decide, by simpa only [Int.cast_one] using hOne.symm⟩
    · exact ⟨-1, by decide, by decide, by simpa only [Int.cast_neg, Int.cast_one] using hNeg.symm⟩
  obtain ⟨a, ha, ha', haq⟩ := lift q hq
  obtain ⟨c, hc, hc', hcr⟩ := lift r hr
  refine ⟨a - c, by omega, by omega, ?_⟩
  rw [Int.cast_sub, haq, hcr]
  abel

/-- If two touching profiles share a free link, each coordinate of the
center displacement has a periodic lift in the interval `[-2, 2]`. -/
theorem touchingProfiles_overlap_imp_twoBlockLift
    (q r : Block d N) (c : ↥(touchingExteriorLinks (s := s) q))
    (e : ↥(touchingExteriorLinks (s := s) r)) (h : c.1.1.1.1 = e.1.1.1.1)
    (i : Fin d) : ∃ z : ℤ, -2 ≤ z ∧ z ≤ 2 ∧ (z : ZMod N) = r i - q i := by
  classical
  have hc : TouchLink q c.1.1.1.1 := (Finset.mem_filter.mp c.2).2
  have he : TouchLink r e.1.1.1.1 := (Finset.mem_filter.mp e.2).2
  rw [← h] at he
  exact twoBlockLift_of_common_collar q r _ hc.inCollar he.inCollar i

/-- Installing a block filling changes only the coordinates of a touching
profile based in that block. -/
def fillTouchingExterior (q b : Block d N) (a : BL d s N b → SU2)
    (x : TouchingExteriorConfig (s := s) q) : TouchingExteriorConfig (s := s) q :=
  fun c => if hb : blk c.1.1.1.1.1 = b then a ⟨c.1.1, hb⟩ else x c

theorem fillTouchingExterior_eq_of_not_inCollar (q b : Block d N) (h : ¬ InCollar q b)
    (a : BL d s N b → SU2) (x : TouchingExteriorConfig (s := s) q) :
    fillTouchingExterior q b a x = x := by
  classical
  funext c
  have hc : TouchLink q c.1.1.1.1 := (Finset.mem_filter.mp c.2).2
  unfold fillTouchingExterior
  refine dif_neg fun hb => h ?_
  have hIn := hc.inCollar
  rwa [hb] at hIn

/-- At center separation beyond two collar steps in any periodic
coordinate, a single block update leaves at least one profile fixed. -/
theorem fillTouchingExterior_one_eq_of_no_twoBlockLift (q r b : Block d N)
    (i : Fin d) (h : ¬ ∃ z : ℤ, -2 ≤ z ∧ z ≤ 2 ∧ (z : ZMod N) = r i - q i)
    (a : BL d s N b → SU2) (x : TouchingExteriorConfig (s := s) q)
    (y : TouchingExteriorConfig (s := s) r) :
    fillTouchingExterior q b a x = x ∨ fillTouchingExterior r b a y = y := by
  classical
  by_cases hq : InCollar q b
  · exact Or.inr (fillTouchingExterior_eq_of_not_inCollar r b
      (fun hr => h (twoBlockLift_of_common_collar q r b hq hr i)) a y)
  · exact Or.inl (fillTouchingExterior_eq_of_not_inCollar q b hq a x)

theorem readTouchingExterior_mergeV (v : Block d N × Fin d → SU2) (q b : Block d N)
    (a : BL d s N b → SU2) (W : Link d s N → SU2) :
    readTouchingExterior q (mergeV v b a (extOf b W)) =
      fillTouchingExterior q b a (readTouchingExterior q W) := by
  funext c
  by_cases hb : blk c.1.1.1.1.1 = b
  · simpa only [fillTouchingExterior, dif_pos hb, readTouchingExterior, extOf] using
      mergeV_block v b a (extOf b W) ⟨c.1.1, hb⟩
  · simpa only [fillTouchingExterior, dif_neg hb, readTouchingExterior, extOf] using
      mergeV_ext v b a (extOf b W) ⟨c.1.1, hb⟩

private theorem qd_internal_le_owner_action
    (W : Link d s N → SU2) (hT : ∀ l, IsTree l → W l = 1)
    (b : Block d N) (r : Cell d s) (κ μ : Fin d)
    (hκ : (r κ).val + 1 < s) (hμ : (r μ).val + 1 < s) :
    qd (plaqT W (siteEquiv s N d (b, r)) κ μ) SU2.one ≤
      Real.sqrt (2 * Tloc b W) := by
  have ht : 0 ≤ Real.sqrt (2 * Tloc b W) := Real.sqrt_nonneg _
  by_cases hκμ : κ = μ
  · subst hκμ; rw [qd_plaqT_diag]; exact ht
  set y := siteEquiv s N d (b, r) with hy
  have hby : blk y = b := by rw [hy, blk_siteEquiv]
  by_cases hTb : Tch (blk y) y κ μ
  · apply qd_plaqT_le_of_pdev_le
    rw [← hby]
    exact halfTr_le_Tloc (blk y) W y κ μ hTb
  · rw [qd_plaqT_eq_zero_of_links W y κ μ ?_]; · exact ht
    intro k
    have hk : linkPos y κ μ k ∉ Bset d s N b := fun hk => hTb ⟨k, by rw [hby]; exact hk⟩
    fin_cases k
    · exact eq_one_of_internal_not_mem W hT hκ hk
    · have e1 : y + unitVec κ = siteEquiv s N d (b, Function.update r κ ⟨(r κ).val + 1, hκ⟩) :=
        (siteEquiv_update b r κ _ rfl).symm
      change W (y + unitVec κ, μ) = 1
      change (y + unitVec κ, μ) ∉ Bset d s N b at hk
      rw [e1] at hk ⊢
      exact eq_one_of_internal_not_mem W hT (by rw [Function.update_of_ne (Ne.symm hκμ)]; exact hμ) hk
    · have e2 : y + unitVec μ = siteEquiv s N d (b, Function.update r μ ⟨(r μ).val + 1, hμ⟩) :=
        (siteEquiv_update b r μ _ rfl).symm
      change W (y + unitVec μ, κ) = 1
      change (y + unitVec μ, κ) ∉ Bset d s N b at hk
      rw [e2] at hk ⊢
      exact eq_one_of_internal_not_mem W hT (by rw [Function.update_of_ne hκμ]; exact hκ) hk
    · exact eq_one_of_internal_not_mem W hT hμ hk

private theorem qd_straddle_le_owner_action
    (W : Link d s N → SU2) (b : Block d N) (α : Fin d) (r : Cell d s)
    (κ : Fin d) (hκα : κ ≠ α) (hα : (r α).val + 1 = s) (hκ : (r κ).val + 1 < s) :
    qd (plaqT W (siteEquiv s N d (b, r)) κ α) SU2.one ≤
      Real.sqrt (2 * Tloc b W) := by
  set y := siteEquiv s N d (b, r) with hy
  have hby : blk y = b := by rw [hy, blk_siteEquiv]
  have e1 : y + unitVec κ = siteEquiv s N d (b, Function.update r κ ⟨(r κ).val + 1, hκ⟩) :=
    (siteEquiv_update b r κ _ rfl).symm
  have hTb : Tch (blk y) y κ α := by
    refine ⟨1, ?_⟩
    rw [linkPos_one, mem_Bset_iff, hy, blk_siteEquiv, e1, blk_siteEquiv]
    refine ⟨⟨fun ht => ?_, fun hx => ?_⟩, rfl⟩
    · have := ((isTree_siteEquiv _ _ _).mp ht).2
      rw [Function.update_of_ne (Ne.symm hκα)] at this; omega
    · have := congrFun (cell_eq_of_isAx hx) κ
      simp [lineCell, Function.update_of_ne hκα] at this
  apply qd_plaqT_le_of_pdev_le
  rw [← hby]
  exact halfTr_le_Tloc (blk y) W y κ α hTb

/-- Every link of the identity-coarse pinned field is controlled by the
actual Wilson action touching its owner block. -/
theorem qd_pinned_link_le_owner_action
    (W : Link d s N → SU2) (hT : ∀ l, IsTree l → W l = 1)
    (hAxis : ∀ j, W (axLink j) = 1) (l : Link d s N) :
    qd (W l) SU2.one ≤
      ((regLen d s : ℝ) * s) * Real.sqrt (2 * Tloc (blk l.1) W) := by
  rcases l with ⟨x, α⟩
  let b := blk x
  let r := cellOf x
  let t := Real.sqrt (2 * Tloc b W)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hx : siteEquiv s N d (b, r) = x := siteEquiv_blk_cellOf x
  have hI (z : Cell d s) (κ μ : Fin d) (hκ : (z κ).val + 1 < s) (hμ : (z μ).val + 1 < s) :
      qd (plaqT W (siteEquiv s N d (b, z)) κ μ) SU2.one ≤ t :=
    qd_internal_le_owner_action W hT b z κ μ hκ hμ
  have hS (z : Cell d s) (κ : Fin d) (hκα : κ ≠ α) (hα : (z α).val + 1 = s)
      (hκ : (z κ).val + 1 < s) (_ : ∀ j < κ, j ≠ α → (z j).val = 0) :
      qd (plaqT W (siteEquiv s N d (b, z)) κ α) SU2.one ≤ t :=
    qd_straddle_le_owner_action W b α z κ hκα hα hκ
  change qd (W (x, α)) SU2.one ≤ (regLen d s : ℝ) * s * t
  rw [← hx]
  rcases Nat.lt_or_ge ((r α).val + 1) s with h | h
  · have h1 := reg_internal_le W b ht hI r α h
    rw [MathIR.YM.BalabanStage6.gaugeFix_of_tree W hT] at h1
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.pos s
    have hRl : (0 : ℝ) ≤ regLen d s := Nat.cast_nonneg _
    have hScale : (regLen d s : ℝ) * t ≤ (regLen d s : ℝ) * s * t := by
      have := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hRl ht)
      nlinarith
    exact h1.trans hScale
  · have hrα : (r α).val + 1 = s := by have := (r α).isLt; omega
    have h1 := reg_cross_ext W hT ht b α hI hS _ r hrα rfl
    rw [hAxis, ← BalabanStage4Regularity.one_def, qd_self, zero_add] at h1
    have h2 : ((∑ j ∈ Finset.univ.filter (· ≠ α), (r j).val : ℕ) : ℝ) ≤ regLen d s := by
      exact_mod_cast sum_lt_le_regLen r α
    exact h1.trans (by calc
      _ ≤ (regLen d s : ℝ) * (s * t) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring)

private theorem sum_link_owner_eq (F : Block d N → ℝ) :
    (∑ l : Link d s N, F (blk l.1)) = (d * (s : ℝ) ^ d) * ∑ b : Block d N, F b := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun l : Link d s N => blk l.1)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show (∑ l ∈ (Finset.univ : Finset (Link d s N)) with blk l.1 = b, F (blk l.1)) =
      ∑ _l ∈ Finset.univ.filter (fun l : Link d s N => blk l.1 = b), F b from by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.mp hl).2]]
  rw [Finset.sum_const, nsmul_eq_mul, card_links_blk b]

private theorem qd_sq_pinned_link_le_owner_action
    (W : Link d s N → SU2) (hT : ∀ l, IsTree l → W l = 1)
    (hAxis : ∀ j, W (axLink j) = 1) (l : Link d s N) :
    qd (W l) SU2.one ^ 2 ≤
      (2 * ((regLen d s : ℝ) * s) ^ 2) * Tloc (blk l.1) W := by
  let L : ℝ := (regLen d s : ℝ) * s
  have h := pow_le_pow_left₀ (qd_nonneg _ _) (qd_pinned_link_le_owner_action W hT hAxis l) 2
  change qd (W l) SU2.one ^ 2 ≤ (L * Real.sqrt (2 * Tloc (blk l.1) W)) ^ 2 at h
  rw [mul_pow, Real.sq_sqrt (by positivity [Tloc_nonneg (blk l.1) W])] at h
  linarith only [h]

/-- The Wilson action controls the summed squared link chords in the
identity-coarse axial gauge, uniformly in the torus side length. -/
theorem sum_qd_sq_pinned_le_wilsonDev
    (W : Link d s N → SU2) (hT : ∀ l, IsTree l → W l = 1)
    (hAxis : ∀ j, W (axLink j) = 1) :
    (∑ l : Link d s N, qd (W l) SU2.one ^ 2) ≤
      (6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2) * wilsonDev W := by
  classical
  let L : ℝ := (regLen d s : ℝ) * s
  have hSq (l : Link d s N) : qd (W l) SU2.one ^ 2 ≤
      (2 * L ^ 2) * Tloc (blk l.1) W := qd_sq_pinned_link_le_owner_action W hT hAxis l
  have hTR : TR Finset.univ W ≤ wilsonDev W := by
    unfold TR wilsonDev
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
    by_cases h : TchR Finset.univ x μ ν
    · rw [if_pos h]
    · rw [if_neg h]
      exact (wilsonDev_term_bounds W x μ ν).1
  have hLocal : (∑ b : Block d N, Tloc b W) ≤ 3 * wilsonDev W :=
    (sum_Tloc_le_TR Finset.univ W).trans (mul_le_mul_of_nonneg_left hTR (by norm_num))
  calc
    (∑ l : Link d s N, qd (W l) SU2.one ^ 2) ≤
        ∑ l : Link d s N, (2 * L ^ 2) * Tloc (blk l.1) W := by
      exact Finset.sum_le_sum fun l _ => hSq l
    _ = (2 * L ^ 2) * ((d * (s : ℝ) ^ d) * ∑ b : Block d N, Tloc b W) := by
      rw [← Finset.mul_sum, sum_link_owner_eq (fun b => Tloc b W)]
    _ ≤ (2 * L ^ 2) * ((d * (s : ℝ) ^ d) * (3 * wilsonDev W)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLocal (by positivity)) (by positivity)
    _ = _ := by dsimp only [L]; ring

/-- On the identity-coarse conditional Wilson field, the regional action
controls all updated free-link chords for any exterior. The owner block of
each updated link lies in the region, so the action outside it is not charged. -/
theorem sum_qd_sq_region_le_TR
    (R : Finset (Block d N)) (a : RL d s N R → SU2) (e : XL d s N R → SU2) :
    (∑ c : RL d s N R, qd (a c) SU2.one ^ 2) ≤
      (6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2) *
        TR R (mergeR (fun _ => 1) R a e) := by
  classical
  let v : Block d N × Fin d → SU2 := fun _ => 1
  let W := mergeR v R a e
  let L : ℝ := (regLen d s : ℝ) * s
  let owner (l : Link d s N) := blk l.1
  let active := (Finset.univ : Finset (Link d s N)).filter fun l => owner l ∈ R
  let toLink : RL d s N R ↪ Link d s N :=
    ⟨fun c => c.1.1.1, fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h))⟩
  have hActive : Finset.univ.map toLink ⊆ active := by
    intro l hl
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩
  let regional (b : Block d N) := if b ∈ R then Tloc b W else 0
  have hOwnerSum : (∑ l ∈ active, Tloc (owner l) W) =
      ((d : ℝ) * (s : ℝ) ^ d) * ∑ b ∈ R, Tloc b W := by
    calc
      _ = ∑ l : Link d s N, regional (owner l) := by
        simp only [active, Finset.sum_filter, regional]
      _ = _ := by
        rw [sum_link_owner_eq regional]
        congr 1
        have hFilter := (Finset.sum_filter (s := (Finset.univ : Finset (Block d N)))
          (fun b => b ∈ R) (fun b => Tloc b W)).symm
        rwa [Finset.filter_mem_eq_inter, Finset.univ_inter] at hFilter
  have hSq (l : Link d s N) : qd (W l) SU2.one ^ 2 ≤ (2 * L ^ 2) * Tloc (owner l) W := by
    have h := pow_le_pow_left₀ (qd_nonneg _ _)
      (qd_pinned_link_le_owner_action W
        (fun _ h => mergeR_tree v R a e h) (fun j => mergeR_axLink v R a e j) l) 2
    change qd (W l) SU2.one ^ 2 ≤ (L * Real.sqrt (2 * Tloc (owner l) W)) ^ 2 at h
    rw [mul_pow, Real.sq_sqrt (by positivity [Tloc_nonneg (owner l) W])] at h
    linarith only [h]
  calc
    (∑ c : RL d s N R, qd (a c) SU2.one ^ 2) =
        ∑ l ∈ Finset.univ.map toLink, qd (W l) SU2.one ^ 2 := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [show W (toLink c) = a c from mergeR_block v R a e c]
    _ ≤ ∑ l ∈ active, qd (W l) SU2.one ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hActive (fun l _ _ => sq_nonneg (qd (W l) SU2.one))
    _ ≤ ∑ l ∈ active, (2 * L ^ 2) * Tloc (owner l) W :=
      Finset.sum_le_sum fun l _ => hSq l
    _ = (2 * L ^ 2) * (((d : ℝ) * (s : ℝ) ^ d) * ∑ b ∈ R, Tloc b W) := by
      rw [← Finset.mul_sum, hOwnerSum]
    _ ≤ (2 * L ^ 2) * (((d : ℝ) * (s : ℝ) ^ d) * (3 * TR R W)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sum_Tloc_le_TR R W) (by positivity)) (by positivity)
    _ = _ := by change _ = _ * TR R W; dsimp only [L]; ring

/-- The identity exterior case of regional Wilson action coercivity. -/
theorem sum_qd_sq_region_le_TR_identity_exterior
    (R : Finset (Block d N)) (a : RL d s N R → SU2) :
    (∑ c : RL d s N R, qd (a c) SU2.one ^ 2) ≤
      (6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2) *
        TR R (mergeR (fun _ => 1) R a (fun _ => 1)) :=
  sum_qd_sq_region_le_TR R a (fun _ => 1)

/-- A touching exterior coordinate is controlled by the action of its owner block. -/
theorem qd_readTouchingExterior_le_owner_action
    (q : Block d N) (W : Link d s N → SU2)
    (hTree : ∀ l, IsTree l → W l = 1)
    (hAxis : ∀ j, W (axLink j) = 1)
    (c : ↥(touchingExteriorLinks (s := s) q)) :
    qd (readTouchingExterior q W c) SU2.one ≤
      (regLen d s : ℝ) * s * Real.sqrt (2 * Tloc (blk c.1.1.1.1.1) W) :=
  qd_pinned_link_le_owner_action W hTree hAxis c.1.1.1.1

private theorem qd_mul_pair_le (a b c e : SU2) :
    qd (SU2.mul a b) (SU2.mul c e) ≤ qd a c + qd b e := by
  have h := qd_triangle (SU2.mul a b) (SU2.mul c b) (SU2.mul c e)
  rwa [qd_mul_right, qd_mul_left] at h

omit [NeZero s] [NeZero N] in
private theorem qd_plaqT_pair_le_slots (U W : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) :
    qd (plaqT U x μ ν) (plaqT W x μ ν) ≤
      ∑ i : Fin 4, qd (U (linkPos x μ ν i)) (W (linkPos x μ ν i)) := by
  let a := U (x, μ)
  let b := U (x + unitVec μ, ν)
  let c := U (x + unitVec ν, μ)
  let e := U (x, ν)
  let a' := W (x, μ)
  let b' := W (x + unitVec μ, ν)
  let c' := W (x + unitVec ν, μ)
  let e' := W (x, ν)
  have h1 := qd_mul_pair_le (SU2.mul (SU2.mul a b) (SU2.inv c)) (SU2.inv e)
    (SU2.mul (SU2.mul a' b') (SU2.inv c')) (SU2.inv e')
  have h2 := qd_mul_pair_le (SU2.mul a b) (SU2.inv c) (SU2.mul a' b') (SU2.inv c')
  have h3 := qd_mul_pair_le a b a' b'
  rw [MathIR.YM.BalabanStage11.qd_inv] at h1 h2
  rw [Fin.sum_univ_four, linkPos_zero, linkPos_one, linkPos_two, linkPos_three]
  change qd (SU2.mul (SU2.mul (SU2.mul a b) (SU2.inv c)) (SU2.inv e))
    (SU2.mul (SU2.mul (SU2.mul a' b') (SU2.inv c')) (SU2.inv e')) ≤ _
  change _ ≤ qd a a' + qd b b' + qd c c' + qd e e'
  linarith only [h1, h2, h3]

private theorem sum_linkPos_weight_le (w : Link d s N → ℝ) (hw : ∀ l, 0 ≤ w l) :
    (∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, ∑ i : Fin 4, w (linkPos x μ ν i)) ≤
      (4 * (d : ℝ)) * ∑ l : Link d s N, w l := by
  classical
  let Slot := Site d s N × Fin d × Fin d × Fin 4
  let link (p : Slot) := linkPos p.1 p.2.1 p.2.2.1 p.2.2.2
  have hCount (l : Link d s N) :
      ((Finset.univ.filter (fun p : Slot => link p = l)).card : ℝ) ≤ 4 * d := by
    rw [Finset.natCast_card_filter]
    simp only [Slot, Fintype.sum_prod_type, link, Fin.sum_univ_four, Finset.sum_add_distrib, eq_comm (b := l)]
    linarith only [sum_linkPos_le l 0, sum_linkPos_le l 1, sum_linkPos_le l 2, sum_linkPos_le l 3]
  calc
    (∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, ∑ i : Fin 4, w (linkPos x μ ν i)) =
        ∑ l : Link d s N, ∑ p ∈ (Finset.univ : Finset Slot) with link p = l, w (link p) := by
      rw [Finset.sum_fiberwise]
      simp only [Slot, Fintype.sum_prod_type, link]
    _ ≤ ∑ l : Link d s N, (4 * (d : ℝ)) * w l := by
      refine Finset.sum_le_sum fun l _ => ?_
      calc
        _ = ((Finset.univ.filter (fun p : Slot => link p = l)).card : ℝ) * w l := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hCount l) (hw l)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Replacing link values changes the regional Wilson action by a
quadratic budget on the links of its touching plaquettes. -/
theorem TR_le_twice_add_touching_link_chords
    (R : Finset (Block d N)) (U W : Link d s N → SU2) :
    let w (l : Link d s N) :=
      if ∃ (x : Site d s N) (μ ν : Fin d) (i : Fin 4), TchR R x μ ν ∧ linkPos x μ ν i = l
      then qd (U l) (W l) ^ 2 else 0
    TR R U ≤ 2 * TR R W + (16 * (d : ℝ)) * ∑ l : Link d s N, w l := by
  classical
  let w (l : Link d s N) :=
    if ∃ (x : Site d s N) (μ ν : Fin d) (i : Fin 4), TchR R x μ ν ∧ linkPos x μ ν i = l
    then qd (U l) (W l) ^ 2 else 0
  let g (V : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) :=
    if TchR R x μ ν then (if μ < ν then 1 - SU2.halfTr (plaqT V x μ ν) else 0) else 0
  have hw (l) : 0 ≤ w l := by dsimp only [w]; split_ifs <;> positivity
  have hP (x : Site d s N) (μ ν : Fin d) :
      g U x μ ν ≤ 2 * g W x μ ν + 4 * ∑ i : Fin 4, w (linkPos x μ ν i) := by
    have hW : 0 ≤ ∑ i : Fin 4, w (linkPos x μ ν i) :=
      Finset.sum_nonneg fun i _ => hw (linkPos x μ ν i)
    by_cases h : TchR R x μ ν
    · by_cases hμν : μ < ν
      · simp only [g, h, hμν, if_true, SU2.halfTr]
        let D (i : Fin 4) := qd (U (linkPos x μ ν i)) (W (linkPos x μ ν i))
        have hWeight (i : Fin 4) : w (linkPos x μ ν i) = D i ^ 2 :=
          if_pos ⟨x, μ, ν, i, h, rfl⟩
        have hTri := (qd_triangle (plaqT U x μ ν) (plaqT W x μ ν) SU2.one).trans
          (add_le_add_left (qd_plaqT_pair_le_slots U W x μ ν) _)
        have hSq := pow_le_pow_left₀ (qd_nonneg _ _) hTri 2
        rw [qd_one_sq, chord, add_comm] at hSq
        let p := qd (plaqT W x μ ν) SU2.one
        have hp : p ^ 2 = 2 * (1 - (plaqT W x μ ν).a0) := by rw [qd_one_sq, chord]
        have hCS : (∑ i : Fin 4, D i) ^ 2 ≤ 4 * ∑ i : Fin 4, D i ^ 2 := by
          simp only [Fin.sum_univ_four]
          nlinarith only [sq_nonneg (D 0 - D 1), sq_nonneg (D 0 - D 2),
            sq_nonneg (D 0 - D 3), sq_nonneg (D 1 - D 2), sq_nonneg (D 1 - D 3),
            sq_nonneg (D 2 - D 3)]
        simp only [hWeight]
        change 2 * (1 - (plaqT U x μ ν).a0) ≤ (p + ∑ i : Fin 4, D i) ^ 2 at hSq
        nlinarith only [hSq, hp, hCS, sq_nonneg (p - ∑ i : Fin 4, D i)]
      · simp only [g, h, hμν, if_true, if_false]
        positivity
    · simp only [g, h, if_false]
      positivity
  calc
    TR R U ≤ ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
        (2 * g W x μ ν + 4 * ∑ i : Fin 4, w (linkPos x μ ν i)) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => hP x μ ν
    _ = 2 * TR R W + 4 * (∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
        ∑ i : Fin 4, w (linkPos x μ ν i)) := by
      simp only [TR, g, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      have hSum := sum_linkPos_weight_le w hw
      linarith only [hSum]

/-- The squared free-link displacement of the true exterior across
plaquettes touching the region. -/
noncomputable def exteriorChordBudget (R : Finset (Block d N)) (e : XL d s N R → SU2) : ℝ :=
  ∑ l : Link d s N,
    if ∃ (x : Site d s N) (μ ν : Fin d) (i : Fin 4), TchR R x μ ν ∧ linkPos x μ ν i = l
    then qd (mergeR (fun _ => 1) R (fun _ => 1) e l) SU2.one ^ 2 else 0

/-- The regional action with arbitrary fixed exterior controls the filling
chords up to an explicit exterior budget. The second estimate bounds the
identity filling by the same budget. -/
theorem TR_arbitrary_exterior_coercivity
    (R : Finset (Block d N)) (a : RL d s N R → SU2) (e : XL d s N R → SU2) :
    (∑ c : RL d s N R, qd (a c) SU2.one ^ 2) ≤
      (6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2) *
        (2 * TR R (mergeR (fun _ => 1) R a e) + (16 * (d : ℝ)) * exteriorChordBudget R e) ∧
    TR R (mergeR (fun _ => 1) R (fun _ => 1) e) ≤ (16 * (d : ℝ)) * exteriorChordBudget R e := by
  classical
  let v : Block d N × Fin d → SU2 := fun _ => 1
  let e₀ : XL d s N R → SU2 := fun _ => 1
  let a₀ : RL d s N R → SU2 := fun _ => 1
  let U := mergeR v R a e₀
  let W := mergeR v R a e
  let I := mergeR v R a₀ e
  let Z : Link d s N → SU2 := fun _ => 1
  have hPair (l : Link d s N) : qd (U l) (W l) = qd (I l) SU2.one := by
    by_cases ha : IsAx l
    · obtain ⟨j, rfl⟩ := ha
      have hU := mergeR_axLink v R a e₀ j
      have hW := mergeR_axLink v R a e j
      have hI := mergeR_axLink v R a₀ e j
      change U (axLink j) = 1 at hU
      change W (axLink j) = 1 at hW
      change I (axLink j) = 1 at hI
      rw [hU, hW, hI, ← BalabanStage4Regularity.one_def]
    by_cases ht : IsTree l
    · have hU : U l = 1 := mergeR_tree v R a e₀ ht
      have hW : W l = 1 := mergeR_tree v R a e ht
      have hI : I l = 1 := mergeR_tree v R a₀ e ht
      rw [hU, hW, hI, ← BalabanStage4Regularity.one_def]
    by_cases hb : blk l.1 ∈ R
    · let c : RL d s N R := ⟨⟨⟨l, ht⟩, ha⟩, hb⟩
      have hU : U l = a c := mergeR_block v R a e₀ c
      have hW : W l = a c := mergeR_block v R a e c
      have hI : I l = 1 := mergeR_block v R a₀ e c
      rw [hU, hW, hI, ← BalabanStage4Regularity.one_def, qd_self, qd_self]
    · let c : XL d s N R := ⟨⟨⟨l, ht⟩, ha⟩, hb⟩
      have hU : U l = 1 := mergeR_ext v R a e₀ c
      have hW : W l = e c := mergeR_ext v R a e c
      have hI : I l = e c := mergeR_ext v R a₀ e c
      rw [hU, hW, hI, ← BalabanStage4Regularity.one_def, qd_comm]
  have hCompare := TR_le_twice_add_touching_link_chords R U W
  simp only [hPair] at hCompare
  have hZero : TR R Z = 0 := by
    unfold TR
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    have hQ : qd (plaqT Z x μ ν) SU2.one = 0 :=
      qd_plaqT_eq_zero_of_links _ _ _ _ (fun _ => rfl)
    have hSq := congrArg (fun z : ℝ => z ^ 2) hQ
    change qd (plaqT Z x μ ν) SU2.one ^ 2 = (0 : ℝ) ^ 2 at hSq
    rw [qd_one_sq, chord] at hSq
    split_ifs <;> change _ = 0 <;> first | rfl | change 1 - (plaqT Z x μ ν).a0 = 0; linarith only [hSq]
  have hRefill := TR_le_twice_add_touching_link_chords R I Z
  change TR R I ≤ 2 * TR R Z + (16 * (d : ℝ)) * exteriorChordBudget R e at hRefill
  rw [hZero, mul_zero, zero_add] at hRefill
  exact ⟨(sum_qd_sq_region_le_TR_identity_exterior R a).trans
    (mul_le_mul_of_nonneg_left hCompare (by positivity)), hRefill⟩

/-- The same-exterior Wilson action difference between an actual fill and the
identity refill controls the filling chords after adding the exterior budget. -/
theorem sum_qd_sq_region_le_refill_gap_add_exterior
    (R : Finset (Block d N)) (a : RL d s N R → SU2) (e : XL d s N R → SU2) :
    (∑ c : RL d s N R, qd (a c) SU2.one ^ 2) ≤
      (6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2) *
        (TR R (mergeR (fun _ => 1) R a e) -
          TR R (mergeR (fun _ => 1) R (fun _ => 1) e) +
          (16 * (d : ℝ)) * exteriorChordBudget R e) := by
  have hRefill := (TR_arbitrary_exterior_coercivity R a e).2
  exact (sum_qd_sq_region_le_TR R a e).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hRefill]) (by positivity))

set_option maxHeartbeats 1000000 in
/-- On the normalized regional Wilson fibre with any fixed exterior, a
filling-chord threshold above the identity-refill budget has an exponential
tail. The exterior budget can be the actual refill action or any upper bound
on it. -/
theorem specKR_fillingChord_tail_of_refill_bound
    (hs : 2 ≤ s) (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β)
    (R : Finset (Block d N)) (e : XL d s N R → SU2) (u σ : ℝ)
    (hRefill : TR R (mergeR (fun _ => 1) R (fun _ => 1) e) ≤ σ) :
    let B := 6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2
    specKR β (fun _ => 1) R e
      {a | B * (u + σ) < ∑ c : RL d s N R, qd (a c) SU2.one ^ 2} ≤
      ENNReal.ofReal (tailBound d β u (R.card * (d * s ^ d))) := by
  let v : Block d N × Fin d → SU2 := fun _ => 1
  let a₀ : RL d s N R → SU2 := fun _ => 1
  let B : ℝ := 6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2
  refine (measure_mono ?_).trans (specKR_tail_sharp hs hd (t := u) hβ v R e a₀)
  intro a ha
  change B * (u + σ) < ∑ c : RL d s N R, qd (a c) SU2.one ^ 2 at ha
  have hChord := sum_qd_sq_region_le_TR R a e
  change (∑ c : RL d s N R, qd (a c) SU2.one ^ 2) ≤ B * TR R (mergeR v R a e) at hChord
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hAct : u + σ < TR R (mergeR v R a e) :=
    lt_of_mul_lt_mul_left (ha.trans_le hChord) hB
  change TR R (mergeR v R a₀ e) ≤ σ at hRefill
  change wilsonDev (mergeR v R a₀ e) + u < wilsonDev (mergeR v R a e)
  rw [wilsonDev_splitR R (mergeR v R a₀ e), wilsonDev_splitR R (mergeR v R a e),
    FR_mergeR v R a₀ a e]
  linarith only [hRefill, hAct]

private theorem exteriorChordBudget_le_owner_budget
    (R : Finset (Block d N)) (W : Link d s N → SU2) (budget : Block d N → ℝ)
    (hBudget : ∀ b, 0 ≤ budget b)
    (hLink : ∀ l : Link d s N, IsFree l → blk l.1 ∈ outerShell R →
      qd (W l) SU2.one ^ 2 ≤ budget (blk l.1)) :
    exteriorChordBudget R (extR R W) ≤ (d * (s : ℝ) ^ d) * ∑ b ∈ outerShell R, budget b := by
  classical
  let v : Block d N × Fin d → SU2 := fun _ => 1
  let a : RL d s N R → SU2 := fun _ => 1
  let e := extR R W
  let I := mergeR v R a e
  let F (b : Block d N) := if b ∈ outerShell R then budget b else 0
  let w (l : Link d s N) :=
    if ∃ (x : Site d s N) (μ ν : Fin d) (i : Fin 4), TchR R x μ ν ∧ linkPos x μ ν i = l
    then qd (I l) SU2.one ^ 2 else 0
  have hF (b : Block d N) : 0 ≤ F b := by
    dsimp only [F]
    split_ifs
    · exact hBudget b
    · rfl
  have hPoint (l : Link d s N) : w l ≤ F (blk l.1) := by
    unfold w
    by_cases h : ∃ (x : Site d s N) (μ ν : Fin d) (i : Fin 4), TchR R x μ ν ∧ linkPos x μ ν i = l
    · rw [if_pos h]
      by_cases ha : IsAx l
      · obtain ⟨j, rfl⟩ := ha
        rw [show I (axLink j) = 1 from mergeR_axLink v R a e j,
          ← BalabanStage4Regularity.one_def, qd_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
        exact hF _
      by_cases ht : IsTree l
      · rw [show I l = 1 from mergeR_tree v R a e ht,
          ← BalabanStage4Regularity.one_def, qd_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
        exact hF _
      by_cases hb : blk l.1 ∈ R
      · rw [show I l = 1 from mergeR_block v R a e ⟨⟨⟨l, ht⟩, ha⟩, hb⟩,
          ← BalabanStage4Regularity.one_def, qd_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
        exact hF _
      obtain ⟨x, μ, ν, i, ⟨q, hq, hTch⟩, hi⟩ := h
      have hCol : InCollar q (blk l.1) :=
        TouchLink.inCollar (show TouchLink q l from ⟨x, μ, ν, i, hTch, hi⟩)
      have hs : blk l.1 ∈ outerShell R :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, q, hq, hCol⟩
      rw [show I l = W l from mergeR_ext v R a e ⟨⟨⟨l, ht⟩, ha⟩, hb⟩]
      change qd (W l) SU2.one ^ 2 ≤ (if blk l.1 ∈ outerShell R then budget (blk l.1) else 0)
      rw [if_pos hs]
      exact hLink l ⟨ht, ha⟩ hs
    · rw [if_neg h]; exact hF _
  have hField :
      (∑ l : Link d s N, F (blk l.1)) = d * (s : ℝ) ^ d * ∑ b ∈ outerShell R, budget b := by
    rw [sum_link_owner_eq]
    congr 1
    have hFilter := (Finset.sum_filter (s := (Finset.univ : Finset (Block d N)))
      (fun b => b ∈ outerShell R) (fun b => budget b)).symm
    rwa [Finset.filter_mem_eq_inter, Finset.univ_inter] at hFilter
  change (∑ l, w l) ≤ _
  exact (Finset.sum_le_sum fun l _ => hPoint l).trans_eq hField

/-- The exterior chord budget of an actual pinned Wilson configuration
is paid by the summed action of its outer shell. -/
theorem exteriorChordBudget_le_outerShell_action
    (R : Finset (Block d N)) (W : Link d s N → SU2)
    (hT : ∀ l, IsTree l → W l = 1) (hAxis : ∀ j, W (axLink j) = 1) :
    exteriorChordBudget R (extR R W) ≤
      (2 * ((regLen d s : ℝ) * s) ^ 2 * d * (s : ℝ) ^ d) *
        ∑ b ∈ outerShell R, Tloc b W := by
  let L : ℝ := (regLen d s : ℝ) * s
  have hPoint (l : Link d s N) : qd (W l) SU2.one ^ 2 ≤ 2 * L ^ 2 * Tloc (blk l.1) W :=
    qd_sq_pinned_link_le_owner_action W hT hAxis l
  calc
    _ ≤ (d * (s : ℝ) ^ d) * ∑ b ∈ outerShell R, 2 * L ^ 2 * Tloc b W :=
      exteriorChordBudget_le_owner_budget R W _
        (fun b => mul_nonneg (by positivity) (Tloc_nonneg b W)) (fun l _ _ => hPoint l)
    _ = _ := by rw [← Finset.mul_sum]; dsimp only [L]; ring

/-- Exterior free links fixed outside the active region pay only their
cold chord cap. The remaining exterior budget is charged to the actual
Wilson action on the active shell. -/
theorem exteriorChordBudget_le_active_shell_add_cold_pins
    (R U : Finset (Block d N)) (W : Link d s N → SU2)
    (hT : ∀ l, IsTree l → W l = 1) (hAxis : ∀ j, W (axLink j) = 1)
    (ε : ℝ)
    (hCold : ∀ l : Link d s N, IsFree l → blk l.1 ∈ outerShell R → blk l.1 ∉ U →
      qd (W l) SU2.one ≤ ε) :
    exteriorChordBudget R (extR R W) ≤ (d * (s : ℝ) ^ d) *
      ∑ b ∈ outerShell R, if b ∈ U
        then 2 * ((regLen d s : ℝ) * s) ^ 2 * Tloc b W else ε ^ 2 := by
  let L : ℝ := (regLen d s : ℝ) * s
  let budget (b : Block d N) := if b ∈ U then 2 * L ^ 2 * Tloc b W else ε ^ 2
  refine exteriorChordBudget_le_owner_budget R W budget ?_ ?_
  · intro b
    dsimp only [budget]
    split_ifs
    · exact mul_nonneg (by positivity) (Tloc_nonneg b W)
    · exact sq_nonneg _
  · intro l hl hs
    dsimp only [budget]
    by_cases hb : blk l.1 ∈ U
    · rw [if_pos hb]
      exact qd_sq_pinned_link_le_owner_action W hT hAxis l
    · rw [if_neg hb]
      exact pow_le_pow_left₀ (qd_nonneg _ _) (hCold l hl hs hb) 2


open MathIR.YM.BalabanSmallFieldHaarBallVolume MathIR.YM.BalabanBackgroundFieldFluctuationRG
  MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar in
/-- The one-link Wilson normalizer has the cubic Haar lower power. -/
private theorem zetaH_ge_cubic {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ENNReal.ofReal (Real.exp (-(t * (δ ^ 2 / 2))) * (δ ^ 3 / (4 * Real.pi))) ≤ zetaH t := by
  let B := su2Ball δ
  have hball := (MathIR.YM.BalabanHaarCubicBall.su2Haar_su2Ball_cubic_bounds hδ hδ₁).1
  calc ENNReal.ofReal (Real.exp (-(t * (δ ^ 2 / 2))) * (δ ^ 3 / (4 * Real.pi)))
      = ENNReal.ofReal (Real.exp (-(t * (δ ^ 2 / 2)))) *
          ENNReal.ofReal (δ ^ 3 / (4 * Real.pi)) := (ENNReal.ofReal_mul (Real.exp_pos _).le)
    _ ≤ ENNReal.ofReal (Real.exp (-(t * (δ ^ 2 / 2)))) * su2Haar B := by
        gcongr
        calc ENNReal.ofReal (δ ^ 3 / (4 * Real.pi))
            ≤ ENNReal.ofReal (su2Haar B).toReal := ENNReal.ofReal_le_ofReal hball
          _ = su2Haar B := ENNReal.ofReal_toReal (measure_ne_top _ _)
    _ = ∫⁻ _ in B, ENNReal.ofReal (Real.exp (-(t * (δ ^ 2 / 2)))) ∂su2Haar :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ g in B, ENNReal.ofReal (Real.exp (-(t * (1 - g.a0)))) ∂su2Haar := by
        refine setLIntegral_mono (measurable_expw t) fun g hg => ?_
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have h1 : su2DistSq g 1 ≤ δ ^ 2 := hg
        rw [MathIR.YM.BalabanStage6.su2DistSq_one_eq, qd_one_sq] at h1
        simp only [chord] at h1
        have : 1 - g.a0 ≤ δ ^ 2 / 2 := by linarith
        nlinarith
    _ ≤ zetaH t := setLIntegral_le_lintegral _ _


section RegionalActionPartition

open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

/-- The regional normalizer after canceling the action of plaquettes
which touch no link updated by the regional heat bath. -/
noncomputable def regionActionPartition
    (β : ℝ) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (e : XL d s N R → SU2) : ℝ≥0∞ :=
  ∫⁻ a, ENNReal.ofReal (Real.exp (-(β * TR R (mergeR v R a e)))) ∂prodHaar (RL d s N R)

private theorem measurable_TR_mergeR (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e : XL d s N R → SU2) :
    Measurable (fun a : RL d s N R → SU2 => TR R (mergeR v R a e)) := by
  have hEq (a : RL d s N R → SU2) :
      TR R (mergeR v R a e) = wilsonDev (mergeR v R a e) - FR R (mergeR v R (fun _ => 1) e) := by
    rw [wilsonDev_splitR R, FR_mergeR v R a (fun _ => 1) e, add_sub_cancel_right]
  simp_rw [hEq]
  exact (continuous_wilsonDev.measurable.comp (measurable_mergeR_left v R e)).sub measurable_const

private theorem symmQuad_TR_mergeR (hs : 2 ≤ s) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e : XL d s N R → SU2) :
    SymmQuad (4 * d : ℝ) fun a : RL d s N R → SU2 => TR R (mergeR v R a e) := by
  intro a i g
  have h := symmQuad_mergeR hs v R e a i g
  simp only [wilsonDev_splitR R] at h
  simp_rw [FR_mergeR v R _ (fun _ => 1) e] at h
  linarith only [h]

/-- The normalizer at any regional filling has a lower bound at the exact
Wilson action, with the one-link cubic Haar power. -/
theorem regionActionPartition_ge_cubic
    (hs : 2 ≤ s) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (e : XL d s N R → SU2) (a : RL d s N R → SU2) :
    ENNReal.ofReal (Real.exp (-(β * TR R (mergeR v R a e)))) *
      (ENNReal.ofReal (Real.exp (-(β * (4 * d) * (δ ^ 2 / 2))) *
        (δ ^ 3 / (4 * Real.pi)))) ^ Fintype.card (RL d s N R) ≤
      regionActionPartition β v R e := by
  have hC := zetaH_ge_cubic (t := β * (4 * d : ℝ)) (by positivity) hδ hδ₁
  exact (mul_le_mul_right (pow_le_pow_left' hC _) _).trans
    (lintegral_exp_ge hβ (measurable_TR_mergeR v R e) (symmQuad_TR_mergeR hs v R e) a)

private theorem regionActionPartition_le_gaussian_of_action_lower
    (β rate offset : ℝ) (hr : 0 < rate)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (e : XL d s N R → SU2)
    (hLower : ∀ a : RL d s N R → SU2,
      rate * (∑ c, qd (a c) SU2.one ^ 2) ≤ β * TR R (mergeR v R a e) + offset) :
    let K := (2 / Real.pi) * Real.sqrt 2 * ((1 / (2 * rate)) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2))
    regionActionPartition β v R e ≤ ENNReal.ofReal (Real.exp offset) *
      ENNReal.ofReal (K ^ Fintype.card (RL d s N R)) := by
  let K := (2 / Real.pi) * Real.sqrt 2 * ((1 / (2 * rate)) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2))
  let q (a : RL d s N R → SU2) := ∑ c, qd (a c) SU2.one ^ 2
  let f (a : RL d s N R → SU2) := Real.exp (-(rate * q a))
  have hq : Measurable q := by
    refine Finset.measurable_sum _ fun c _ => ?_
    simp_rw [qd_one_sq, chord]
    exact measurable_const.mul (measurable_const.sub (SU2.measurable_a0.comp (measurable_pi_apply c)))
  have hf : Measurable f :=
    Real.measurable_exp.comp ((measurable_const.mul hq).neg)
  have hfInt : Integrable f (prodHaar (RL d s N R)) := by
    refine Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun a => ?_)
    have hqa : 0 ≤ q a := Finset.sum_nonneg fun c _ => sq_nonneg (qd (a c) SU2.one)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hqa))
  have hPt (a : RL d s N R → SU2) :
      ENNReal.ofReal (Real.exp (-(β * TR R (mergeR v R a e)))) ≤
        ENNReal.ofReal (Real.exp offset) * ENNReal.ofReal (f a) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [f]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := hLower a
    change rate * q a ≤ _ at h
    linarith only [h]
  change regionActionPartition β v R e ≤
    ENNReal.ofReal (Real.exp offset) * ENNReal.ofReal (K ^ Fintype.card (RL d s N R))
  calc
    _ ≤ ∫⁻ a, ENNReal.ofReal (Real.exp offset) * ENNReal.ofReal (f a) ∂prodHaar (RL d s N R) :=
      lintegral_mono hPt
    _ = ENNReal.ofReal (Real.exp offset) *
        ENNReal.ofReal (∫ a, f a ∂prodHaar (RL d s N R)) := by
      rw [lintegral_const_mul _ hf.ennreal_ofReal,
        ofReal_integral_eq_lintegral_ofReal hfInt (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)]
    _ ≤ _ := mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (MathIR.YM.BalabanHaarCubicBall.integral_prodHaar_chord_gaussian_le _ hr)) _

omit [NeZero s] in
private theorem regionalCoercivityCoeff_pos (hs : 2 ≤ s) (hd : 2 ≤ d) :
    0 < 6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2 := by
  have hLen : 0 < regLen d s := by
    unfold regLen
    exact Nat.mul_pos (by omega) (by omega)
  have : 0 < (regLen d s : ℝ) := by exact_mod_cast hLen
  have : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  positivity

/-- The exact regional partition at half coupling is bounded by a
product-Haar Gaussian and the explicit fixed-exterior energy cost. -/
theorem regionActionPartition_half_le_gaussian
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β)
    (R : Finset (Block d N)) (e : XL d s N R → SU2) :
    let B := 6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2
    let rate := β / (4 * B)
    let K := (2 / Real.pi) * Real.sqrt 2 * ((1 / (2 * rate)) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2))
    regionActionPartition (β / 2) (fun _ => 1) R e ≤
      ENNReal.ofReal (Real.exp (4 * β * (d : ℝ) * exteriorChordBudget R e)) *
        ENNReal.ofReal (K ^ Fintype.card (RL d s N R)) := by
  let B : ℝ := 6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2
  let rate := β / (4 * B)
  have hB : 0 < B := regionalCoercivityCoeff_pos hs hd
  have hr : 0 < rate := by dsimp only [rate]; positivity
  have hRate : rate * B = β / 4 := by dsimp only [rate]; field_simp
  apply regionActionPartition_le_gaussian_of_action_lower _ rate _ hr
  intro a
  have hQ := (TR_arbitrary_exterior_coercivity R a e).1
  change (∑ c, qd (a c) SU2.one ^ 2) ≤
    B * (2 * TR R (mergeR (fun _ => 1) R a e) + 16 * (d : ℝ) * exteriorChordBudget R e) at hQ
  have h := mul_le_mul_of_nonneg_left hQ hr.le
  rw [← mul_assoc, hRate] at h
  linarith only [h]

/-- Direct regional coercivity controls the exact regional partition by a
product-Haar Gaussian at rate `β / B`, for every fixed exterior and identity
coarse pins. The coefficient and the exact number of updated free links are
the same for all exterior values. -/
theorem regionActionPartition_le_gaussian_identity_coarse
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β)
    (R : Finset (Block d N)) (e : XL d s N R → SU2) :
    let B := 6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2
    let rate := β / B
    let K := (2 / Real.pi) * Real.sqrt 2 * ((1 / (2 * rate)) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2))
    regionActionPartition β (fun _ => 1) R e ≤
      ENNReal.ofReal (K ^ Fintype.card (RL d s N R)) := by
  let B : ℝ := 6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2
  let rate := β / B
  have hB : 0 < B := regionalCoercivityCoeff_pos hs hd
  have hr : 0 < rate := div_pos hβ hB
  have hRate : rate * B = β := div_mul_cancel₀ β hB.ne'
  have h := regionActionPartition_le_gaussian_of_action_lower β rate (0 : ℝ) hr
    (fun _ => 1) R e fun a => by
      have hQ := sum_qd_sq_region_le_TR R a e
      change (∑ c, qd (a c) SU2.one ^ 2) ≤ B * TR R (mergeR (fun _ => 1) R a e) at hQ
      simpa only [← mul_assoc, hRate, add_zero] using mul_le_mul_of_nonneg_left hQ hr.le
  simpa only [Real.exp_zero, ENNReal.ofReal_one, one_mul] using h

set_option maxHeartbeats 1000000 in
private theorem lintegral_specKR_regionAction
    (β : ℝ) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (e : XL d s N R → SU2) (f : (RL d s N R → SU2) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ a, f a ∂specKR β v R e =
      (regionActionPartition β v R e)⁻¹ *
        ∫⁻ a, ENNReal.ofReal (Real.exp (-(β * TR R (mergeR v R a e)))) *
          f a ∂prodHaar (RL d s N R) := by
  let A := ENNReal.ofReal (Real.exp (-(β * FR R (mergeR v R (fun _ => 1) e))))
  let w (a : RL d s N R → SU2) := ENNReal.ofReal (Real.exp (-(β * TR R (mergeR v R a e))))
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_const.mul (measurable_TR_mergeR v R e)).neg))
  have hFactor (a : RL d s N R → SU2) : boltz β (mergeR v R a e) = A * w a := by
    unfold boltz
    rw [wilsonDev_splitR R, FR_mergeR v R a (fun _ => 1) e]
    dsimp only [A, w]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have hZ : specZR β v R e = A * regionActionPartition β v R e := by
    unfold specZR regionActionPartition
    simp_rw [hFactor]
    exact lintegral_const_mul A hw
  have hA0 : A ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hAt : A ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lintegral_specKR β v R e f hf, hZ,
    ENNReal.mul_inv (Or.inl hA0) (Or.inl hAt)]
  simp_rw [hFactor, mul_assoc]
  have hIntegral :
      (∫⁻ a, A * (w a * f a) ∂prodHaar (RL d s N R)) =
        A * ∫⁻ a, w a * f a ∂prodHaar (RL d s N R) :=
    lintegral_const_mul A (f := fun a => w a * f a) (hw.mul hf)
  rw [hIntegral]
  generalize ∫⁻ a, w a * f a ∂prodHaar (RL d s N R) = I
  calc
    _ = (A⁻¹ * A) * ((regionActionPartition β v R e)⁻¹ * I) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hA0 hAt, one_mul]

/-- Bounds on the regional action difference control the normalized Wilson likelihood ratio.
An exterior-dependent constant contributes equally to both bounds and cancels. -/
theorem specKR_apply_le_of_regional_action_difference
    {β : ℝ} (hβ : 0 ≤ β) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e e' : XL d s N R → SU2)
    {lo hi : ℝ} (hl : ∀ a, lo ≤ TR R (mergeR v R a e) - TR R (mergeR v R a e'))
    (hh : ∀ a, TR R (mergeR v R a e) - TR R (mergeR v R a e') ≤ hi)
    (S : Set (RL d s N R → SU2)) (hS : MeasurableSet S) :
    specKR β v R e S ≤ ENNReal.ofReal (Real.exp (β * (hi - lo))) * specKR β v R e' S := by
  let ρ := prodHaar (RL d s N R)
  let w (x : XL d s N R → SU2) (a : RL d s N R → SU2) :=
    ENNReal.ofReal (Real.exp (-(β * TR R (mergeR v R a x))))
  let A := ENNReal.ofReal (Real.exp (-(β * lo)))
  let B := ENNReal.ofReal (Real.exp (β * hi))
  let Z (x : XL d s N R → SU2) := regionActionPartition β v R x
  have hMeas (x : XL d s N R → SU2) : Measurable (w x) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_TR_mergeR v R x)).neg))
  have hA (a) : w e a ≤ A * w e' a := by
    dsimp only [w, A]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (hl a) hβ]
  have hB (a) : w e' a ≤ B * w e a := by
    dsimp only [w, B]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (hh a) hβ]
  have hZ : Z e' ≤ B * Z e := by
    change (∫⁻ a, w e' a ∂ρ) ≤ B * ∫⁻ a, w e a ∂ρ
    rw [← lintegral_const_mul B (hMeas e)]
    exact lintegral_mono hB
  have hInv : (Z e)⁻¹ ≤ B * (Z e')⁻¹ := by
    have h := ENNReal.inv_le_inv.mpr hZ
    have hB0 : B ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hBt : B ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.mul_inv (Or.inl hB0) (Or.inl hBt)] at h
    have hMul := mul_le_mul_right h B
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hB0 hBt, one_mul] at hMul
  have hApply (x : XL d s N R → SU2) :
      specKR β v R x S = (Z x)⁻¹ * ∫⁻ a in S, w x a ∂ρ := by
    have hIndicator : Measurable (S.indicator (fun _ : RL d s N R → SU2 => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hS
    rw [← lintegral_indicator_one hS]
    change (∫⁻ a, S.indicator (fun _ => (1 : ℝ≥0∞)) a ∂specKR β v R x) = _
    rw [lintegral_specKR_regionAction β v R x _ hIndicator]
    congr 1
    rw [← lintegral_indicator hS]
    congr 1
    ext a
    by_cases ha : a ∈ S <;> simp [ha, w]
  have hSInt : (∫⁻ a in S, w e a ∂ρ) ≤ A * ∫⁻ a in S, w e' a ∂ρ := by
    rw [← lintegral_const_mul A (hMeas e')]
    exact lintegral_mono hA
  have hAB : A * B = ENNReal.ofReal (Real.exp (β * (hi - lo))) := by
    dsimp only [A, B]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  rw [hApply e, hApply e', ← hAB]
  exact (mul_le_mul' hInv hSInt).trans_eq (by ac_rfl)

/-- The boundary displacement counted with plaquette-slot multiplicity. The
untouched far exterior is absent from this quantity. -/
noncomputable def regionalTouchingChordSum (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e e' : XL d s N R → SU2) : ℝ :=
  ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
    if TchR R x μ ν ∧ μ < ν then
      ∑ i : Fin 4, qd (mergeR v R (fun _ => 1) e (linkPos x μ ν i))
        (mergeR v R (fun _ => 1) e' (linkPos x μ ν i))
    else 0

private theorem qd_mergeR_exterior_eq_identity_filling (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (a : RL d s N R → SU2) (e e' : XL d s N R → SU2)
    (l : Link d s N) :
    qd (mergeR v R a e l) (mergeR v R a e' l) =
      qd (mergeR v R (fun _ => 1) e l) (mergeR v R (fun _ => 1) e' l) := by
  by_cases h : IsFree l ∧ blk l.1 ∈ R
  · let c : RL d s N R := ⟨⟨⟨l, h.1.1⟩, h.1.2⟩, h.2⟩
    change qd (mergeR v R a e c.1.1.1) (mergeR v R a e' c.1.1.1) =
      qd (mergeR v R (fun _ => 1) e c.1.1.1) (mergeR v R (fun _ => 1) e' c.1.1.1)
    simp only [mergeR_block, qd_self]
  · rw [mergeR_off v R a (fun _ => 1) e l h, mergeR_off v R a (fun _ => 1) e' l h]

private theorem abs_halfTr_sub_le_qd (U W : SU2) : |SU2.halfTr U - SU2.halfTr W| ≤ qd U W := by
  change |U.a0 - W.a0| ≤ qd U W
  apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (qd_nonneg U W)
  rw [sq_abs, qd_sq]
  nlinarith only [sq_nonneg (U.a1 - W.a1), sq_nonneg (U.a2 - W.a2), sq_nonneg (U.a3 - W.a3)]

theorem abs_TR_mergeR_exterior_sub_le_touchingChordSum
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (a : RL d s N R → SU2) (e e' : XL d s N R → SU2) :
    |TR R (mergeR v R a e) - TR R (mergeR v R a e')| ≤ regionalTouchingChordSum v R e e' := by
  simp only [TR, regionalTouchingChordSum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  by_cases ht : TchR R x μ ν <;> by_cases hμν : μ < ν
  · simp only [ht, hμν, and_self, if_true]
    rw [show 1 - SU2.halfTr (plaqT (mergeR v R a e) x μ ν) -
      (1 - SU2.halfTr (plaqT (mergeR v R a e') x μ ν)) =
      -(SU2.halfTr (plaqT (mergeR v R a e) x μ ν) -
        SU2.halfTr (plaqT (mergeR v R a e') x μ ν)) by ring, abs_neg]
    exact ((abs_halfTr_sub_le_qd _ _).trans (qd_plaqT_pair_le_slots _ _ x μ ν)).trans_eq
      (Finset.sum_congr rfl fun i _ => qd_mergeR_exterior_eq_identity_filling v R a e e' _)
  all_goals simp [ht, hμν]

/-- A Wilson regional event probability changes by at most the exponential
of twice the inverse temperature times the touching boundary displacement. -/
theorem specKR_apply_le_of_touchingChordSum {β : ℝ} (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (e e' : XL d s N R → SU2)
    (S : Set (RL d s N R → SU2)) (hS : MeasurableSet S) :
    specKR β v R e S ≤ ENNReal.ofReal (Real.exp (2 * β * regionalTouchingChordSum v R e e')) *
      specKR β v R e' S := by
  have h := fun a => abs_le.mp (abs_TR_mergeR_exterior_sub_le_touchingChordSum v R a e e')
  rw [show 2 * β * regionalTouchingChordSum v R e e' =
    β * (regionalTouchingChordSum v R e e' - -regionalTouchingChordSum v R e e') by ring]
  exact
    specKR_apply_le_of_regional_action_difference hβ v R e e' (fun a => (h a).1) (fun a => (h a).2) S hS

/-- A subprobability common to two marginals can be drawn on the diagonal,
with the remaining mass paired using the normalized residual measures. -/
private theorem exists_coupling_with_common_measure {X : Type*}
    [MeasurableSpace X] [MeasurableEq X]
    (μ ν κ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsFiniteMeasure κ] (hμ : κ ≤ μ) (hν : κ ≤ ν) :
    ∃ γ : Measure (X × X), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      κ Set.univ ≤ γ {z | z.1 = z.2} := by
  let Δ : X → X × X := fun x => (x, x)
  let D := κ.map Δ
  let P := μ - κ
  let Q := ν - κ
  let t := 1 - κ Set.univ
  have hP : P Set.univ = t := by simp [P, t, Measure.sub_apply MeasurableSet.univ hμ, measure_univ]
  have hQ : Q Set.univ = t := by simp [Q, t, Measure.sub_apply MeasurableSet.univ hν, measure_univ]
  have hΔ : Measurable Δ := measurable_id.prodMk measurable_id
  have hD₁ : D.map Prod.fst = κ := by
    change (κ.map Δ).map Prod.fst = κ
    rw [Measure.map_map measurable_fst hΔ]
    exact Measure.map_id
  have hD₂ : D.map Prod.snd = κ := by
    change (κ.map Δ).map Prod.snd = κ
    rw [Measure.map_map measurable_snd hΔ]
    exact Measure.map_id
  have hDiag : D {z | z.1 = z.2} = κ Set.univ := by
    rw [Measure.map_apply hΔ (measurableSet_eq_fun measurable_fst measurable_snd)]
    simp [Δ]
  by_cases ht : t = 0
  · have hP0 : P = 0 := Measure.measure_univ_eq_zero.mp (hP.trans ht)
    have hQ0 : Q = 0 := Measure.measure_univ_eq_zero.mp (hQ.trans ht)
    have e₁ := Measure.sub_add_cancel_of_le hμ
    have e₂ := Measure.sub_add_cancel_of_le hν
    change P + κ = μ at e₁
    change Q + κ = ν at e₂
    rw [hP0, zero_add] at e₁
    rw [hQ0, zero_add] at e₂
    exact ⟨D, hD₁.trans e₁, hD₂.trans e₂, hDiag.ge⟩
  · have ht' : t ≠ ∞ := ne_of_lt ((tsub_le_self : t ≤ (1 : ℝ≥0∞)).trans_lt ENNReal.one_lt_top)
    let γ := D + t⁻¹ • P.prod Q
    have hResidual₁ : (t⁻¹ • P.prod Q).map Prod.fst = P := by
      rw [Measure.map_smul, Measure.map_fst_prod, hQ, smul_smul, ENNReal.inv_mul_cancel ht ht', one_smul]
    have hResidual₂ : (t⁻¹ • P.prod Q).map Prod.snd = Q := by
      rw [Measure.map_smul, Measure.map_snd_prod, hP, smul_smul, ENNReal.inv_mul_cancel ht ht', one_smul]
    refine ⟨γ, ?_, ?_, ?_⟩
    · dsimp only [γ]
      rw [Measure.map_add _ _ measurable_fst, hD₁, hResidual₁, add_comm]
      exact Measure.sub_add_cancel_of_le hμ
    · dsimp only [γ]
      rw [Measure.map_add _ _ measurable_snd, hD₂, hResidual₂, add_comm]
      exact Measure.sub_add_cancel_of_le hν
    · rw [← hDiag]
      dsimp only [γ]
      rw [Measure.add_apply]
      exact le_add_of_nonneg_right bot_le

/-- A fixed pair of exact regional Wilson updates can be coupled to agree
with probability at least the exponential of minus twice the inverse
temperature times their touching boundary chord distance. -/
theorem exists_specKR_coupling_eq_of_touchingChordSum {β : ℝ} (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (e e' : XL d s N R → SU2) :
    ∃ γ : Measure ((RL d s N R → SU2) × (RL d s N R → SU2)),
      γ.map Prod.fst = specKR β v R e ∧ γ.map Prod.snd = specKR β v R e' ∧
      ENNReal.ofReal (Real.exp (-(2 * β * regionalTouchingChordSum v R e e'))) ≤ γ {z | z.1 = z.2} := by
  let μ := specKR β v R e
  let ν := specKR β v R e'
  let B := 2 * β * regionalTouchingChordSum v R e e'
  let A := ENNReal.ofReal (Real.exp B)
  let a := ENNReal.ofReal (Real.exp (-B))
  have hD : 0 ≤ regionalTouchingChordSum v R e e' := by
    unfold regionalTouchingChordSum
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split
    · exact Finset.sum_nonneg fun _ _ => qd_nonneg _ _
    · exact le_rfl
  have ha : a ≤ 1 := by
    calc
      a ≤ ENNReal.ofReal 1 :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) hβ) hD)))
      _ = 1 := ENNReal.ofReal_one
  have hCancel : a * A = 1 := by
    dsimp only [a, A]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  let κ : Measure (RL d s N R → SU2) := a • μ
  have hκμ : κ ≤ μ := by
    rw [Measure.le_iff]
    intro S _
    change a * μ S ≤ μ S
    exact (mul_le_mul_left ha (μ S)).trans_eq (one_mul _)
  have hκν : κ ≤ ν := by
    rw [Measure.le_iff]
    intro S hS
    change a * μ S ≤ ν S
    have h := specKR_apply_le_of_touchingChordSum hβ v R e e' S hS
    change μ S ≤ A * ν S at h
    exact (mul_le_mul_right h a).trans_eq (by rw [← mul_assoc, hCancel, one_mul])
  letI : IsProbabilityMeasure μ := ⟨specKR_univ β v R e⟩
  letI : IsProbabilityMeasure ν := ⟨specKR_univ β v R e'⟩
  letI : IsFiniteMeasure κ := ⟨lt_of_le_of_lt (hκμ _) (measure_lt_top μ _)⟩
  obtain ⟨γ, hγ₁, hγ₂, hγ⟩ := exists_coupling_with_common_measure μ ν κ hκμ hκν
  refine ⟨γ, hγ₁, hγ₂, ?_⟩
  change a * μ Set.univ ≤ _ at hγ
  simpa only [measure_univ, mul_one] using hγ

/-- Cross multiplication compares an event and its complement together. The
same two partition functions occur on both sides and require no bound. -/
theorem specKR_cross_inequality_of_regional_action_difference
    {β : ℝ} (hβ : 0 ≤ β) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e e' : XL d s N R → SU2)
    {lo hi : ℝ} (hl : ∀ a, lo ≤ TR R (mergeR v R a e) - TR R (mergeR v R a e'))
    (hh : ∀ a, TR R (mergeR v R a e) - TR R (mergeR v R a e') ≤ hi)
    (S : Set (RL d s N R → SU2)) (hS : MeasurableSet S) :
    specKR β v R e S * specKR β v R e' Sᶜ ≤
      ENNReal.ofReal (Real.exp (β * (hi - lo))) *
        (specKR β v R e' S * specKR β v R e Sᶜ) := by
  let ρ := prodHaar (RL d s N R)
  let w (x : XL d s N R → SU2) (a : RL d s N R → SU2) :=
    ENNReal.ofReal (Real.exp (-(β * TR R (mergeR v R a x))))
  let A := ENNReal.ofReal (Real.exp (-(β * lo)))
  let B := ENNReal.ofReal (Real.exp (β * hi))
  let Z (x : XL d s N R → SU2) := regionActionPartition β v R x
  let J (x : XL d s N R → SU2) (T : Set (RL d s N R → SU2)) := ∫⁻ a in T, w x a ∂ρ
  have hMeas (x : XL d s N R → SU2) : Measurable (w x) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_TR_mergeR v R x)).neg))
  have hEvent : J e S ≤ A * J e' S := by
    dsimp only [J]
    rw [← lintegral_const_mul A (hMeas e')]
    refine lintegral_mono fun a => ?_
    dsimp only [w, A]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left (hl a) hβ]))
  have hComp : J e' Sᶜ ≤ B * J e Sᶜ := by
    dsimp only [J]
    rw [← lintegral_const_mul B (hMeas e)]
    refine lintegral_mono fun a => ?_
    dsimp only [w, B]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left (hh a) hβ]))
  have hApply (x : XL d s N R → SU2) (T : Set (RL d s N R → SU2)) (hT : MeasurableSet T) :
      specKR β v R x T = (Z x)⁻¹ * J x T := by
    have hIndicator : Measurable (T.indicator (fun _ : RL d s N R → SU2 => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hT
    rw [← lintegral_indicator_one hT]
    change (∫⁻ a, T.indicator (fun _ => (1 : ℝ≥0∞)) a ∂specKR β v R x) = _
    rw [lintegral_specKR_regionAction β v R x _ hIndicator]
    congr 1
    dsimp only [J]
    rw [← lintegral_indicator hT]
    congr 1
    ext a
    by_cases ha : a ∈ T <;> simp [ha, w]
  have hAB : A * B = ENNReal.ofReal (Real.exp (β * (hi - lo))) := by
    dsimp only [A, B]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  rw [hApply e S hS, hApply e' Sᶜ hS.compl, hApply e' S hS, hApply e Sᶜ hS.compl, ← hAB]
  exact (mul_le_mul_left (mul_le_mul' hEvent hComp) ((Z e)⁻¹ * (Z e')⁻¹)).trans_eq
    (by ac_rfl) |>.trans' (le_of_eq (by ac_rfl))

private theorem probability_sub_le_of_cross_inequality {p q K : ℝ}
    (hp : p ≤ 1) (hq : 0 ≤ q) (hK : 1 ≤ K)
    (hCross : p * (1 - q) ≤ K ^ 2 * (q * (1 - p))) :
    p - q ≤ (K - 1) / (K + 1) := by
  let d := p - q
  have hLine : 0 ≤ 1 - d := by dsimp [d]; linarith
  have hSq : 0 ≤ K ^ 2 - 1 := by nlinarith
  have hAM : 4 * (q * (1 - p)) ≤ (1 - d) ^ 2 := by
    dsimp only [d]
    nlinarith only [sq_nonneg (1 - p - q)]
  have hQuad : 4 * d ≤ (K ^ 2 - 1) * (1 - d) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hAM hSq
    dsimp only [d] at *
    nlinarith only [h, hCross]
  apply (le_div_iff₀ (by linarith : 0 < K + 1)).mpr
  change d * (K + 1) ≤ K - 1
  by_contra! h
  have hStrict : K * (1 - d) < 1 + d := by nlinarith only [h]
  have h := pow_lt_pow_left₀ hStrict (mul_nonneg (by linarith : 0 ≤ K) hLine)
    (by norm_num : (2 : ℕ) ≠ 0)
  nlinarith only [h, hQuad]

/-- Pairing an event with its complement improves the bound from an action
oscillation by taking the square root of the likelihood factor. -/
theorem abs_specKR_real_sub_le_of_regional_action_difference
    {β : ℝ} (hβ : 0 ≤ β) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e e' : XL d s N R → SU2)
    {lo hi : ℝ} (hl : ∀ a, lo ≤ TR R (mergeR v R a e) - TR R (mergeR v R a e'))
    (hh : ∀ a, TR R (mergeR v R a e) - TR R (mergeR v R a e') ≤ hi)
    (S : Set (RL d s N R → SU2)) (hS : MeasurableSet S) :
    let K := Real.exp (β * (hi - lo) / 2)
    |(specKR β v R e).real S - (specKR β v R e').real S| ≤ (K - 1) / (K + 1) := by
  let μ := specKR β v R e
  let ν := specKR β v R e'
  let K := Real.exp (β * (hi - lo) / 2)
  letI : IsProbabilityMeasure μ := ⟨specKR_univ β v R e⟩
  letI : IsProbabilityMeasure ν := ⟨specKR_univ β v R e'⟩
  have hK : 1 ≤ K := Real.one_le_exp
    (div_nonneg (mul_nonneg hβ (sub_nonneg.mpr
      ((hl (fun _ => 1)).trans (hh (fun _ => 1))))) (by norm_num))
  have hCast : ENNReal.ofReal (Real.exp (β * (hi - lo))) = ENNReal.ofReal K ^ 2 := by
    rw [pow_two, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    dsimp [K]
    rw [← Real.exp_add]
    congr 2
    ring
  have hReal (T : Set (RL d s N R → SU2)) (hT : MeasurableSet T) :
      μ.real T * ν.real Tᶜ ≤ K ^ 2 * (ν.real T * μ.real Tᶜ) := by
    have h := specKR_cross_inequality_of_regional_action_difference hβ v R e e' hl hh T hT
    rw [hCast] at h
    have hb : ENNReal.ofReal K ^ 2 * (ν T * μ Tᶜ) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (measure_ne_top ν T) (measure_ne_top μ Tᶜ))
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (zero_le_one.trans hK)] using ENNReal.toReal_mono hb h
  have hF := hReal S hS
  have hR := hReal Sᶜ hS.compl
  rw [compl_compl] at hR
  rw [measureReal_compl hS, measureReal_compl hS, probReal_univ, probReal_univ] at hF hR
  have hForward := probability_sub_le_of_cross_inequality
    (measureReal_le_one (μ := μ) (s := S)) (measureReal_nonneg (μ := ν) (s := S)) hK hF
  have hBackward := probability_sub_le_of_cross_inequality
    (measureReal_le_one (μ := ν) (s := S)) (measureReal_nonneg (μ := μ) (s := S)) hK
    (by simpa only [mul_comm (1 - μ.real S), mul_comm (1 - ν.real S)] using hR)
  exact abs_le.mpr ⟨by linarith only [hBackward], hForward⟩

/-- With touching-slot chord sum D, any filling event changes probability
by at most (exp(β D) - 1) / (exp(β D) + 1). -/
theorem abs_specKR_real_sub_le_touchingChordSum_half_exponent
    {β : ℝ} (hβ : 0 ≤ β) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e e' : XL d s N R → SU2)
    (S : Set (RL d s N R → SU2)) (hS : MeasurableSet S) :
    let K := Real.exp (β * regionalTouchingChordSum v R e e')
    |(specKR β v R e).real S - (specKR β v R e').real S| ≤ (K - 1) / (K + 1) := by
  have h := fun a => abs_le.mp (abs_TR_mergeR_exterior_sub_le_touchingChordSum v R a e e')
  have hBound := abs_specKR_real_sub_le_of_regional_action_difference hβ v R e e'
    (fun a => (h a).1) (fun a => (h a).2) S hS
  dsimp only at hBound ⊢
  rw [show β * (regionalTouchingChordSum v R e e' - -regionalTouchingChordSum v R e e') / 2 =
    β * regionalTouchingChordSum v R e e' by ring] at hBound
  exact hBound

/-- The touching chord cost is measurable as a function of the two
regional boundary profiles. -/
theorem measurable_regionalTouchingChordSum (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) :
    Measurable (fun z : (XL d s N R → SU2) × (XL d s N R → SU2) =>
      regionalTouchingChordSum v R z.1 z.2) := by
  classical
  have hLink (l : Link d s N) :
      Measurable (fun e : XL d s N R → SU2 => mergeR v R (fun _ => 1) e l) :=
    (measurable_pi_apply l).comp ((measurable_mergeR v R).comp
      (measurable_const.prodMk measurable_id))
  unfold regionalTouchingChordSum
  refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun μ _ =>
    Finset.measurable_sum _ fun ν _ => ?_
  by_cases h : TchR R x μ ν ∧ μ < ν
  · simp only [if_pos h]
    exact Finset.measurable_sum _ fun i _ =>
      measurable_qd_comp ((hLink (linkPos x μ ν i)).comp measurable_fst)
        ((hLink (linkPos x μ ν i)).comp measurable_snd)
  · simp only [if_neg h]
    exact measurable_const

private theorem regionalTouchingChordSum_nonneg (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e e' : XL d s N R → SU2) :
    0 ≤ regionalTouchingChordSum v R e e' := by
  classical
  unfold regionalTouchingChordSum
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => ?_
  split
  · exact Finset.sum_nonneg fun _ _ => qd_nonneg _ _
  · exact le_rfl

/-- A single final Wilson update with two randomly distributed exteriors.
The difference of event probabilities averaged over the two marginals is
bounded by the expected touching chord comparison under their joint law. -/
theorem abs_integral_specKR_real_sub_le_touchingChordSum {β : ℝ} (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (S : Set (RL d s N R → SU2)) (hS : MeasurableSet S)
    (γ : Measure ((XL d s N R → SU2) × (XL d s N R → SU2))) [IsFiniteMeasure γ] :
    |(∫ e, (specKR β v R e).real S ∂γ.map Prod.fst) -
      (∫ e, (specKR β v R e).real S ∂γ.map Prod.snd)| ≤
      ∫ z, (Real.exp (β * regionalTouchingChordSum v R z.1 z.2) - 1) /
        (Real.exp (β * regionalTouchingChordSum v R z.1 z.2) + 1) ∂γ := by
  let P (e : XL d s N R → SU2) := (specKR β v R e).real S
  let E (z : (XL d s N R → SU2) × (XL d s N R → SU2)) :=
    Real.exp (β * regionalTouchingChordSum v R z.1 z.2)
  let B (z : (XL d s N R → SU2) × (XL d s N R → SU2)) := (E z - 1) / (E z + 1)
  have hP : Measurable P := by
    have h := measurable_lintegral_specKR β v R
      (fun z => S.indicator (fun _ => (1 : ℝ≥0∞)) z.1)
      ((measurable_const.indicator hS).comp measurable_fst)
    have h' : Measurable (fun e => (∫⁻ a, S.indicator (fun _ => (1 : ℝ≥0∞)) a
        ∂specKR β v R e).toReal) := h.ennreal_toReal
    have hEvent (e : XL d s N R → SU2) : (∫⁻ a, S.indicator (fun _ => (1 : ℝ≥0∞)) a
        ∂specKR β v R e) = specKR β v R e S := lintegral_indicator_one hS
    simp_rw [hEvent] at h'
    exact h'
  have hPBound (e : XL d s N R → SU2) : ‖P e‖ ≤ 1 := by
    letI : IsProbabilityMeasure (specKR β v R e) := ⟨specKR_univ β v R e⟩
    simpa only [P, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      using (measureReal_le_one (μ := specKR β v R e) (s := S))
  have hF : Integrable (P ∘ Prod.fst) γ :=
    Integrable.of_bound (hP.comp measurable_fst).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => hPBound z.1)
  have hG : Integrable (P ∘ Prod.snd) γ :=
    Integrable.of_bound (hP.comp measurable_snd).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => hPBound z.2)
  have hE : Measurable E := Real.measurable_exp.comp
    (measurable_const.mul (measurable_regionalTouchingChordSum v R))
  have hB : Measurable B := (hE.sub measurable_const).div (hE.add measurable_const)
  have hBInt : Integrable B γ := by
    refine Integrable.of_bound hB.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
    have hOne : 1 ≤ E z := Real.one_le_exp (mul_nonneg hβ
      (regionalTouchingChordSum_nonneg v R z.1 z.2))
    have hPos : 0 < E z + 1 := by linarith
    change |(E z - 1) / (E z + 1)| ≤ 1
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hOne) hPos.le)]
    exact (div_le_one hPos).2 (by linarith)
  change |(∫ e, P e ∂γ.map Prod.fst) - (∫ e, P e ∂γ.map Prod.snd)| ≤ ∫ z, B z ∂γ
  rw [integral_map measurable_fst.aemeasurable hP.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hP.aestronglyMeasurable]
  change |(∫ z, (P ∘ Prod.fst) z ∂γ) - (∫ z, (P ∘ Prod.snd) z ∂γ)| ≤ ∫ z, B z ∂γ
  rw [← integral_sub hF hG]
  refine abs_integral_le_integral_abs.trans (integral_mono (hF.sub hG).abs hBInt fun z => ?_)
  exact abs_specKR_real_sub_le_touchingChordSum_half_exponent hβ v R z.1 z.2 S hS

/-- Bounds on probabilities of measurable events control the mass of
the common submeasure. A measurable hull extends the bound to all sets
in the formula for the measure infimum. -/
private theorem common_univ_ge_of_event_difference {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {δ : ℝ}
    (hδ : ∀ S, MeasurableSet S → ν.real S - μ.real S ≤ δ) :
    ENNReal.ofReal (1 - δ) ≤ (μ ⊓ ν) Set.univ := by
  rw [Measure.inf_apply MeasurableSet.univ]
  refine le_sInf ?_
  rintro _ ⟨t, rfl⟩
  simp only [Set.inter_univ]
  let T := toMeasurable μ t
  have hT : MeasurableSet T := measurableSet_toMeasurable μ t
  have hSum : 1 - δ ≤ μ.real T + ν.real Tᶜ := by
    rw [measureReal_compl hT, probReal_univ]
    linarith only [hδ T hT]
  calc
    _ ≤ ENNReal.ofReal (μ.real T + ν.real Tᶜ) := ENNReal.ofReal_le_ofReal hSum
    _ = μ T + ν Tᶜ := by
      rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
      simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := add_le_add (measure_toMeasurable t).le
      (measure_mono (Set.compl_subset_compl.mpr (subset_toMeasurable μ t)))

/-- The sharp event comparison gives a common measure with mass at least
2 / (1 + exp(β D)), and hence an exact coupling with at least that
probability of agreeing on all updated coordinates. -/
theorem exists_specKR_coupling_eq_of_touchingChordSum_overlap {β : ℝ} (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (e e' : XL d s N R → SU2) :
    ∃ γ : Measure ((RL d s N R → SU2) × (RL d s N R → SU2)),
      γ.map Prod.fst = specKR β v R e ∧ γ.map Prod.snd = specKR β v R e' ∧
      ENNReal.ofReal (2 / (1 + Real.exp (β * regionalTouchingChordSum v R e e'))) ≤
        γ {z | z.1 = z.2} := by
  let μ := specKR β v R e
  let ν := specKR β v R e'
  let κ := μ ⊓ ν
  let K := Real.exp (β * regionalTouchingChordSum v R e e')
  letI : IsProbabilityMeasure μ := ⟨specKR_univ β v R e⟩
  letI : IsProbabilityMeasure ν := ⟨specKR_univ β v R e'⟩
  have hμ : κ ≤ μ := inf_le_left
  have hν : κ ≤ ν := inf_le_right
  letI : IsFiniteMeasure κ := ⟨lt_of_le_of_lt (hμ _) (measure_lt_top μ _)⟩
  have hδ (S : Set (RL d s N R → SU2)) (hS : MeasurableSet S) :
      ν.real S - μ.real S ≤ (K - 1) / (K + 1) := by
    have h := (abs_le.mp (abs_specKR_real_sub_le_touchingChordSum_half_exponent
      hβ v R e e' S hS)).1
    change -((K - 1) / (K + 1)) ≤ μ.real S - ν.real S at h
    linarith only [h]
  have hκ := common_univ_ge_of_event_difference μ ν hδ
  have hEq : 1 - (K - 1) / (K + 1) = 2 / (1 + K) := by
    rw [add_comm (1 : ℝ) K]
    have hK : 0 < K := Real.exp_pos _
    field_simp
    linarith
  rw [hEq] at hκ
  obtain ⟨γ, hγ₁, hγ₂, hγ⟩ := exists_coupling_with_common_measure μ ν κ hμ hν
  exact ⟨γ, hγ₁, hγ₂, hκ.trans hγ⟩

/-- A coupling bounds expectations of a common bounded test by its range
times the probability of unequal samples. -/
private theorem abs_integral_sub_le_of_coupling_disagreement {X : Type*}
    [MeasurableSpace X] [MeasurableEq X] (μ ν : Measure X) (γ : Measure (X × X))
    [IsFiniteMeasure γ] (h₁ : γ.map Prod.fst = μ) (h₂ : γ.map Prod.snd = ν)
    (F : X → ℝ) (hF : Measurable F) {lo hi : ℝ}
    (hBound : ∀ x, lo ≤ F x ∧ F x ≤ hi) :
    |(∫ x, F x ∂μ) - ∫ x, F x ∂ν| ≤ (hi - lo) * γ.real {z | z.1 ≠ z.2} := by
  let Bad : Set (X × X) := {z | z.1 ≠ z.2}
  have hBad : MeasurableSet Bad := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hNorm (x : X) : ‖F x‖ ≤ max |lo| |hi| := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le lo).trans (hBound x).1),
      (hBound x).2.trans ((le_abs_self hi).trans (le_max_right _ _))⟩
  have hL : Integrable (F ∘ Prod.fst) γ :=
    Integrable.of_bound (hF.comp measurable_fst).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun z => hNorm z.1)
  have hR : Integrable (F ∘ Prod.snd) γ :=
    Integrable.of_bound (hF.comp measurable_snd).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun z => hNorm z.2)
  have hInd : Integrable (Bad.indicator (fun _ => hi - lo)) γ :=
    (integrable_const _).indicator hBad
  have hDom (z : X × X) : |F z.1 - F z.2| ≤ Bad.indicator (fun _ => hi - lo) z := by
    by_cases hz : z.1 = z.2
    · simp [Bad, hz]
    · rw [Set.indicator_of_mem (show z ∈ Bad from hz), abs_le]
      exact ⟨by linarith only [(hBound z.1).1, (hBound z.2).2],
        by linarith only [(hBound z.1).2, (hBound z.2).1]⟩
  rw [← h₁, ← h₂, integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable]
  change |(∫ z, (F ∘ Prod.fst) z ∂γ) - ∫ z, (F ∘ Prod.snd) z ∂γ| ≤ (hi - lo) * γ.real Bad
  rw [← integral_sub hL hR]
  calc
    _ ≤ ∫ z, |F z.1 - F z.2| ∂γ := abs_integral_le_integral_abs
    _ ≤ ∫ z, Bad.indicator (fun _ => hi - lo) z ∂γ :=
      integral_mono (hL.sub hR).abs hInd hDom
    _ = _ := by rw [integral_indicator hBad, integral_const]; simp [Measure.real, mul_comm]

/-- The sharp regional Wilson comparison controls any common measurable
bounded continuation test on the filling coordinates. -/
theorem abs_integral_specKR_sub_le_of_bounded_filling_test {β : ℝ} (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (e e' : XL d s N R → SU2)
    (F : (RL d s N R → SU2) → ℝ) (hF : Measurable F)
    {lo hi : ℝ} (hRange : lo ≤ hi) (hBound : ∀ a, lo ≤ F a ∧ F a ≤ hi) :
    let K := Real.exp (β * regionalTouchingChordSum v R e e')
    |(∫ a, F a ∂specKR β v R e) - ∫ a, F a ∂specKR β v R e'| ≤
      (hi - lo) * ((K - 1) / (K + 1)) := by
  let K := Real.exp (β * regionalTouchingChordSum v R e e')
  obtain ⟨γ, h₁, h₂, hAgree⟩ := exists_specKR_coupling_eq_of_touchingChordSum_overlap hβ v R e e'
  have hUniv : γ Set.univ = 1 := by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst MeasurableSet.univ,
      h₁, specKR_univ]
  letI : IsProbabilityMeasure γ := ⟨hUniv⟩
  let D : Set ((RL d s N R → SU2) × (RL d s N R → SU2)) := {z | z.1 = z.2}
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hPos : 0 < K := Real.exp_pos _
  have hDen : 0 < K + 1 := by linarith
  have hReal : 2 / (1 + K) ≤ γ.real D := by
    change ENNReal.ofReal (2 / (1 + K)) ≤ γ D at hAgree
    exact (by
      simpa only [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / (1 + K))]
        using ENNReal.toReal_mono (measure_ne_top γ D) hAgree)
  have hEq : 1 - 2 / (1 + K) = (K - 1) / (K + 1) := by
    rw [add_comm (1 : ℝ) K]
    field_simp
    ring
  have hBad : γ.real Dᶜ ≤ (K - 1) / (K + 1) := by
    rw [measureReal_compl hD, probReal_univ, ← hEq]
    exact sub_le_sub_left hReal _
  exact (abs_integral_sub_le_of_coupling_disagreement _ _ γ h₁ h₂ F hF hBound).trans
    (mul_le_mul_of_nonneg_left hBad (sub_nonneg.mpr hRange))

open MathIR.YM.WilsonOptimalCouplingAndTensorization in
private theorem tvDist_eq_densityMeasure_real_sub_on_lt {S : Type*} [MeasurableSpace S]
    (μ : Measure S) {p q : S → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hpInt : Integrable p μ) (hqInt : Integrable q μ)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp1 : ∫ x, p x ∂μ = 1) (hq1 : ∫ x, q x ∂μ = 1) :
    tvDist μ p q =
      (densityMeasure μ p).real {x | q x < p x} -
      (densityMeasure μ q).real {x | q x < p x} := by
  let A : Set S := {x | q x < p x}
  have hA : MeasurableSet A := measurableSet_lt hq hp
  have hReal (f : S → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
      (densityMeasure μ f).real A = ∫ x in A, f x ∂μ := by
    rw [Measure.real, densityMeasure, withDensity_apply _ hA]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hf0) hf.aestronglyMeasurable).symm
  change tvDist μ p q = (densityMeasure μ p).real A - (densityMeasure μ q).real A
  rw [hReal p hp hp0, hReal q hq hq0, ← integral_sub hpInt.integrableOn hqInt.integrableOn,
    ← integral_indicator hA, ← one_sub_overlap_eq_tv μ hpInt hqInt hp1 hq1,
    ← integral_excessLeft μ hpInt hqInt hp1]
  congr 1
  funext x
  by_cases hx : q x < p x
  · rw [Set.indicator_of_mem (show x ∈ A from hx)]
    simp [excessLeft, overlapDensity, min_eq_right hx.le]
  · rw [Set.indicator_of_notMem (show x ∉ A from hx)]
    simp [excessLeft, overlapDensity, min_eq_left (le_of_not_gt hx)]


set_option maxHeartbeats 1500000 in
open MathIR.YM.WilsonOptimalCouplingAndTensorization in
/-- The disagreement of the selected coupling is witnessed by a measurable filling event. -/
private theorem exists_measurable_specKR_coupling_with_event
    (β : ℝ) (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) :
    ∃ γ : ((XL d s N R → SU2) × (XL d s N R → SU2)) →
        Measure ((RL d s N R → SU2) × (RL d s N R → SU2)),
      Measurable γ ∧ ∀ e e',
        (γ (e, e')).map Prod.fst = specKR (s := s) β v R e ∧
        (γ (e, e')).map Prod.snd = specKR (s := s) β v R e' ∧
        ∃ A : Set (RL d s N R → SU2), MeasurableSet A ∧
          (γ (e, e')).real {z | z.1 ≠ z.2} =
            (specKR (s := s) β v R e).real A - (specKR (s := s) β v R e').real A := by
  let ρ := prodHaar (RL d s N R)
  let w (e : XL d s N R → SU2) (a : RL d s N R → SU2) :=
    (specZR (s := s) β v R e)⁻¹ * boltz β (mergeR v R a e)
  have hB : Measurable (fun z : (XL d s N R → SU2) × (RL d s N R → SU2) =>
      boltz β (mergeR v R z.2 z.1)) :=
    (measurable_boltz (d := d) (s := s) (N := N) β).comp
      ((measurable_mergeR v R).comp measurable_swap)
  have hZ : Measurable (specZR (s := s) β v R) := by
    exact hB.lintegral_prod_right'
  have hInv : Measurable (fun z : (XL d s N R → SU2) × (RL d s N R → SU2) =>
      (specZR (s := s) β v R z.1)⁻¹) := hZ.inv.comp measurable_fst
  have hw : Measurable (Function.uncurry w) := by
    change Measurable (fun z : (XL d s N R → SU2) × (RL d s N R → SU2) =>
      (specZR (s := s) β v R z.1)⁻¹ * boltz β (mergeR v R z.2 z.1))
    exact hInv.mul hB
  have hSlice (e : XL d s N R → SU2) : Measurable (w e) := by
    change Measurable (fun a : RL d s N R → SU2 =>
      (specZR (s := s) β v R e)⁻¹ * boltz β (mergeR v R a e))
    exact measurable_const.mul (measurable_boltz_mergeR (s := s) β v R e)
  have hNe (e : XL d s N R → SU2) (a : RL d s N R → SU2) : w e a ≠ ∞ := by
    apply ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (specZR_ne (s := s) β v R e).1)
    exact ne_of_lt ((boltz_bounds β (mergeR v R a e)).2.trans_lt ENNReal.ofReal_lt_top)
  have hInt (e : XL d s N R → SU2) : ∫⁻ a, w e a ∂ρ = 1 := by
    dsimp only [w]
    rw [lintegral_const_mul _ (measurable_boltz_mergeR (s := s) β v R e)]
    change (specZR (s := s) β v R e)⁻¹ * specZR (s := s) β v R e = 1
    exact ENNReal.inv_mul_cancel (specZR_ne (s := s) β v R e).1 (specZR_ne (s := s) β v R e).2
  let p (e : XL d s N R → SU2) (a : RL d s N R → SU2) := (w e a).toReal
  have hp (e : XL d s N R → SU2) : Measurable (p e) := (hSlice e).ennreal_toReal
  have hPInt (e : XL d s N R → SU2) : Integrable (p e) ρ :=
    integrable_toReal_of_lintegral_ne_top (hSlice e).aemeasurable (by rw [hInt]; exact ENNReal.one_ne_top)
  have hPone (e : XL d s N R → SU2) : ∫ a, p e a ∂ρ = 1 := by
    change ∫ a, (w e a).toReal ∂ρ = 1
    rw [integral_toReal (hSlice e).aemeasurable (Filter.Eventually.of_forall (fun a => (hNe e a).lt_top)), hInt]
    exact ENNReal.toReal_one
  have hEq (e : XL d s N R → SU2) : densityMeasure ρ (p e) = specKR (s := s) β v R e := by
    have hd : (fun a => ENNReal.ofReal (p e a)) = w e :=
      funext fun a => ENNReal.ofReal_toReal (hNe e a)
    unfold densityMeasure
    rw [hd]
    exact withDensity_smul _ (measurable_boltz_mergeR (s := s) β v R e)
  let γ := fun x : (XL d s N R → SU2) × (XL d s N R → SU2) => maximalCoupling ρ (p x.1) (p x.2)
  refine ⟨γ, ?_, ?_⟩
  · exact measurable_maximalCoupling ρ _ _
      (hw.ennreal_toReal.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (hw.ennreal_toReal.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  · intro e e'
    have hNonneg (x : XL d s N R → SU2) (a : RL d s N R → SU2) : 0 ≤ p x a :=
      ENNReal.toReal_nonneg
    refine ⟨(maximalCoupling_fst ρ (hp e) (hp e') (hPInt e) (hPInt e') (hNonneg e)
      (hNonneg e') (hPone e) (hPone e')).trans (hEq e),
      (maximalCoupling_snd ρ (hp e) (hp e') (hPInt e) (hPInt e') (hNonneg e)
        (hNonneg e') (hPone e) (hPone e')).trans (hEq e'), ?_⟩
    have hDiag : MeasurableSet {z : (RL d s N R → SU2) × (RL d s N R → SU2) | z.1 = z.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hTV := maximalCoupling_disagreement_eq_tv ρ hDiag.compl (hp e) (hp e')
      (hPInt e) (hPInt e') (hPone e) (hPone e')
    have hEvent := tvDist_eq_densityMeasure_real_sub_on_lt ρ (hp e) (hp e')
      (hPInt e) (hPInt e') (hNonneg e) (hNonneg e') (hPone e) (hPone e')
    have hS : MeasurableSet {a | p e' a < p e a} := measurableSet_lt (hp e') (hp e)
    refine ⟨{a | p e' a < p e a}, hS, ?_⟩
    rw [show γ (e, e') = maximalCoupling ρ (p e) (p e') from rfl, hTV, hEvent, hEq e, hEq e']

/-- A canonical jointly measurable pair of regional updates with the two
exact Wilson specifications as marginals. Both use the same Haar reference. -/
theorem exists_measurable_specKR_coupling
    (β : ℝ) (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) :
    ∃ γ : ((XL d s N R → SU2) × (XL d s N R → SU2)) →
        Measure ((RL d s N R → SU2) × (RL d s N R → SU2)),
      Measurable γ ∧ ∀ e e',
        (γ (e, e')).map Prod.fst = specKR (s := s) β v R e ∧
        (γ (e, e')).map Prod.snd = specKR (s := s) β v R e' := by
  obtain ⟨γ, hγ, h⟩ := exists_measurable_specKR_coupling_with_event (s := s) β v R
  exact ⟨γ, hγ, fun e e' => ⟨(h e e').1, (h e e').2.1⟩⟩

/-- A jointly measurable family of exact regional Wilson couplings satisfying
the sharp touching-chord disagreement bound for each exterior pair. -/
theorem exists_measurable_specKR_coupling_of_touchingChordSum
    {β : ℝ} (hβ : 0 ≤ β) (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) :
    ∃ γ : ((XL d s N R → SU2) × (XL d s N R → SU2)) →
        Measure ((RL d s N R → SU2) × (RL d s N R → SU2)),
      Measurable γ ∧ ∀ e e',
        (γ (e, e')).map Prod.fst = specKR (s := s) β v R e ∧
        (γ (e, e')).map Prod.snd = specKR (s := s) β v R e' ∧
        (γ (e, e')).real {z | z.1 ≠ z.2} ≤
          (Real.exp (β * regionalTouchingChordSum v R e e') - 1) /
            (Real.exp (β * regionalTouchingChordSum v R e e') + 1) := by
  obtain ⟨γ, hγ, h⟩ := exists_measurable_specKR_coupling_with_event (s := s) β v R
  refine ⟨γ, hγ, fun e e' => ?_⟩
  obtain ⟨hl, hr, A, hA, hd⟩ := h e e'
  refine ⟨hl, hr, ?_⟩
  calc
    _ = _ := hd
    _ ≤ |(specKR β v R e).real A - (specKR β v R e').real A| := le_abs_self _
    _ ≤ _ := abs_specKR_real_sub_le_touchingChordSum_half_exponent hβ v R e e' A hA

/-- Averaging the sharp comparison for a common bounded continuation test
over a joint exterior law. Both expectations use the same coarse pins and
filling test. -/
theorem abs_integral_specKR_sub_le_averaged_bounded_filling_test {β : ℝ} (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (F : (RL d s N R → SU2) → ℝ) (hF : Measurable F)
    {lo hi : ℝ} (hRange : lo ≤ hi) (hBound : ∀ a, lo ≤ F a ∧ F a ≤ hi)
    (γ : Measure ((XL d s N R → SU2) × (XL d s N R → SU2))) [IsFiniteMeasure γ] :
    |(∫ e, (∫ a, F a ∂specKR β v R e) ∂γ.map Prod.fst) -
      (∫ e, (∫ a, F a ∂specKR β v R e) ∂γ.map Prod.snd)| ≤
      ∫ z, (hi - lo) * ((Real.exp (β * regionalTouchingChordSum v R z.1 z.2) - 1) /
        (Real.exp (β * regionalTouchingChordSum v R z.1 z.2) + 1)) ∂γ := by
  letI (e : XL d s N R → SU2) : IsProbabilityMeasure (specKR β v R e) :=
    ⟨specKR_univ β v R e⟩
  let P := fun e => ∫ a, F a ∂specKR β v R e
  let J := fun e => ∫⁻ a, ENNReal.ofReal (F a - lo) ∂specKR β v R e
  have hNorm (a : RL d s N R → SU2) : ‖F a‖ ≤ max |lo| |hi| := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le lo).trans (hBound a).1),
      (hBound a).2.trans ((le_abs_self hi).trans (le_max_right _ _))⟩
  have hFInt (e : XL d s N R → SU2) : Integrable F (specKR β v R e) :=
    Integrable.of_bound hF.aestronglyMeasurable _ (Filter.Eventually.of_forall hNorm)
  have hJ : Measurable J := measurable_lintegral_specKR β v R _
    ((hF.sub_const lo).ennreal_ofReal.comp measurable_fst)
  have hP : Measurable P := by
    have hEq (e : XL d s N R → SU2) : P e = (J e).toReal + lo := by
      have hInt :
          (∫ a, F a - lo ∂specKR β v R e) = P e - lo := by
        rw [integral_sub (hFInt e) (integrable_const lo), integral_const]
        simp [P]
      have hReal : (∫ a, F a - lo ∂specKR β v R e) = (J e).toReal :=
        integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun a => sub_nonneg.mpr (hBound a).1)
          (hF.sub_const lo).aestronglyMeasurable
      linarith only [hInt, hReal]
    rw [show P = (fun e => (J e).toReal + lo) from funext hEq]
    exact hJ.ennreal_toReal.add_const lo
  have hPBound (e : XL d s N R → SU2) : ‖P e‖ ≤ max |lo| |hi| := by
    change ‖∫ a, F a ∂specKR β v R e‖ ≤ _
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := specKR β v R e)
        (Filter.Eventually.of_forall hNorm))
  have hFst : Integrable (P ∘ Prod.fst) γ :=
    Integrable.of_bound (hP.comp measurable_fst).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun z => hPBound z.1)
  have hSnd : Integrable (P ∘ Prod.snd) γ :=
    Integrable.of_bound (hP.comp measurable_snd).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun z => hPBound z.2)
  let E (z : (XL d s N R → SU2) × (XL d s N R → SU2)) :=
    Real.exp (β * regionalTouchingChordSum v R z.1 z.2)
  let C (z : (XL d s N R → SU2) × (XL d s N R → SU2)) := (E z - 1) / (E z + 1)
  have hE : Measurable E := Real.measurable_exp.comp
    (measurable_const.mul (measurable_regionalTouchingChordSum v R))
  have hC : Measurable C := (hE.sub_const 1).div (hE.add_const 1)
  have hCInt : Integrable C γ := by
    refine Integrable.of_bound hC.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
    have hOne : 1 ≤ E z := Real.one_le_exp (mul_nonneg hβ
      (regionalTouchingChordSum_nonneg v R z.1 z.2))
    have hPos : 0 < E z + 1 := by linarith
    change |(E z - 1) / (E z + 1)| ≤ 1
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hOne) hPos.le)]
    exact (div_le_one hPos).2 (by linarith)
  change |(∫ e, P e ∂γ.map Prod.fst) - (∫ e, P e ∂γ.map Prod.snd)| ≤
    ∫ z, (hi - lo) * C z ∂γ
  rw [integral_map measurable_fst.aemeasurable hP.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hP.aestronglyMeasurable]
  change |(∫ z, (P ∘ Prod.fst) z ∂γ) - (∫ z, (P ∘ Prod.snd) z ∂γ)| ≤
    ∫ z, (hi - lo) * C z ∂γ
  rw [← integral_sub hFst hSnd]
  refine abs_integral_le_integral_abs.trans (integral_mono (hFst.sub hSnd).abs
    (hCInt.const_mul (hi - lo)) fun z => ?_)
  exact abs_integral_specKR_sub_le_of_bounded_filling_test hβ v R z.1 z.2 F hF hRange hBound

private theorem exp_odds_difference_le_half {x : ℝ} (hx : 0 ≤ x) :
    (Real.exp x - 1) / (Real.exp x + 1) ≤ x / 2 := by
  let G (t : ℝ) := t / 2 - (Real.exp t - 1) / (Real.exp t + 1)
  have hPos (t : ℝ) : 0 < Real.exp t + 1 := by positivity
  have hD (t : ℝ) : HasDerivAt G
      (1 / 2 - (Real.exp t * (Real.exp t + 1) - (Real.exp t - 1) * Real.exp t) /
        (Real.exp t + 1) ^ 2) t :=
    ((hasDerivAt_id t).div_const 2).sub
      (((Real.hasDerivAt_exp t).sub_const 1).fun_div
        ((Real.hasDerivAt_exp t).add_const 1) (hPos t).ne')
  have hMono : Monotone G := monotone_of_deriv_nonneg (fun t => (hD t).differentiableAt) fun t => by
    rw [(hD t).deriv]
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (sq_pos_of_pos (hPos t))]
    nlinarith only [sq_nonneg (Real.exp t - 1)]
  have h := hMono hx
  have hZero : G 0 = 0 := by simp [G]
  rw [hZero] at h
  exact sub_nonneg.mp h

private theorem qd_le_two (p q : SU2) : qd p q ≤ 2 := by
  rw [← norm_gaugeToPhys_sub]
  exact (norm_sub_le _ _).trans_eq (by norm_num [MathIR.YM.SU2PhysicalWilson.SU2.norm_val])

private theorem integrable_regionalTouchingChordSum (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N))
    (γ : Measure ((XL d s N R → SU2) × (XL d s N R → SU2))) [IsFiniteMeasure γ] :
    Integrable (fun z => regionalTouchingChordSum v R z.1 z.2) γ := by
  let C := ∑ _x : Site d s N, ∑ _μ : Fin d, ∑ _ν : Fin d, ∑ _i : Fin 4, (2 : ℝ)
  refine Integrable.of_bound
    (measurable_regionalTouchingChordSum v R).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (regionalTouchingChordSum_nonneg v R z.1 z.2)]
  unfold regionalTouchingChordSum C
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ =>
    Finset.sum_le_sum fun ν _ => ?_
  split
  · exact Finset.sum_le_sum fun _ _ => qd_le_two _ _
  · exact Finset.sum_nonneg fun _ _ => by norm_num

/-- The mean touching-link displacement alone bounds the change of a common
bounded test under one exact regional Wilson update. The coefficient is
half the inverse temperature times the range of the test. -/
theorem abs_integral_specKR_sub_le_mean_touchingChordSum {β : ℝ} (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (F : (RL d s N R → SU2) → ℝ) (hF : Measurable F)
    {lo hi : ℝ} (hRange : lo ≤ hi) (hBound : ∀ a, lo ≤ F a ∧ F a ≤ hi)
    (γ : Measure ((XL d s N R → SU2) × (XL d s N R → SU2))) [IsFiniteMeasure γ] :
    |(∫ e, (∫ a, F a ∂specKR β v R e) ∂γ.map Prod.fst) -
      (∫ e, (∫ a, F a ∂specKR β v R e) ∂γ.map Prod.snd)| ≤
      ((hi - lo) * (β / 2)) * ∫ z, regionalTouchingChordSum v R z.1 z.2 ∂γ := by
  let D (z : (XL d s N R → SU2) × (XL d s N R → SU2)) :=
    regionalTouchingChordSum v R z.1 z.2
  let E (z : (XL d s N R → SU2) × (XL d s N R → SU2)) := Real.exp (β * D z)
  have hD (z : (XL d s N R → SU2) × (XL d s N R → SU2)) : 0 ≤ D z :=
    regionalTouchingChordSum_nonneg v R z.1 z.2
  have hInt : Integrable D γ := integrable_regionalTouchingChordSum v R γ
  refine (abs_integral_specKR_sub_le_averaged_bounded_filling_test
    hβ v R F hF hRange hBound γ).trans ?_
  rw [← integral_const_mul]
  change (∫ z, (hi - lo) * ((E z - 1) / (E z + 1)) ∂γ) ≤
    ∫ z, ((hi - lo) * (β / 2)) * D z ∂γ
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => ?_)
    (hInt.const_mul _) (Filter.Eventually.of_forall fun z => ?_)
  · have hE : 1 ≤ E z := Real.one_le_exp (mul_nonneg hβ (hD z))
    exact mul_nonneg (sub_nonneg.mpr hRange) (div_nonneg (sub_nonneg.mpr hE) (by linarith))
  · calc
      _ ≤ (hi - lo) * (β * D z / 2) := mul_le_mul_of_nonneg_left
        (exp_odds_difference_le_half (mul_nonneg hβ (hD z))) (sub_nonneg.mpr hRange)
      _ = _ := by ring

private def IsRegionalTouchingLink (R : Finset (Block d N)) (l : Link d s N) : Prop :=
  ∃ x : Site d s N, ∃ μ ν : Fin d, TchR R x μ ν ∧ μ < ν ∧ ∃ i, linkPos x μ ν i = l

private noncomputable def regionalTouchingLinkWeight (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e e' : XL d s N R → SU2) (l : Link d s N) : ℝ := by
  classical
  exact if IsRegionalTouchingLink R l then
    qd (mergeR v R (fun _ => 1) e l) (mergeR v R (fun _ => 1) e' l)
  else 0

/-- Chordal displacement counted once per link on the plaquettes touching the
region. Common filling and pinned links contribute zero. -/
noncomputable def regionalTouchingLinkCost (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e e' : XL d s N R → SU2) : ℝ :=
  ∑ l : Link d s N, regionalTouchingLinkWeight v R e e' l

/-- The regional slot cost is controlled by unweighted touching-link
displacement with a lattice-volume independent incidence factor. -/
theorem regionalTouchingChordSum_le_linkCost (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e e' : XL d s N R → SU2) :
    regionalTouchingChordSum v R e e' ≤ (4 * (d : ℝ)) * regionalTouchingLinkCost v R e e' := by
  classical
  let w := regionalTouchingLinkWeight v R e e'
  have hw (l : Link d s N) : 0 ≤ w l := by
    unfold w regionalTouchingLinkWeight
    split
    · exact qd_nonneg _ _
    · exact le_rfl
  refine le_trans ?_ (sum_linkPos_weight_le w hw)
  unfold regionalTouchingChordSum
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ =>
    Finset.sum_le_sum fun ν _ => ?_
  split
  · rename_i h
    refine Finset.sum_le_sum fun i _ => ?_
    have ht : IsRegionalTouchingLink R (linkPos x μ ν i) :=
      ⟨x, μ, ν, h.1, h.2, i, rfl⟩
    simp only [w, regionalTouchingLinkWeight, if_pos ht, le_refl]
  · exact Finset.sum_nonneg fun i _ => hw (linkPos x μ ν i)

/-- The free exterior links read by an update of the region. Each supported
link is listed once, even when several touching plaquettes contain it. -/
noncomputable def regionalTouchingExteriorLinks (R : Finset (Block d N)) :
    Finset (Link d s N) := by
  classical
  exact Finset.univ.filter fun l => IsRegionalTouchingLink R l ∧ IsFree l ∧ blk l.1 ∉ R

/-- The unweighted regional cost reads precisely the touching free exterior. -/
theorem regionalTouchingLinkCost_extR_eq (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (W W' : Link d s N → SU2) :
    regionalTouchingLinkCost v R (extR R W) (extR R W') =
      ∑ l ∈ regionalTouchingExteriorLinks R, qd (W l) (W' l) := by
  classical
  unfold regionalTouchingLinkCost regionalTouchingExteriorLinks
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold regionalTouchingLinkWeight
  by_cases hTouch : IsRegionalTouchingLink R l
  · rw [if_pos hTouch]
    by_cases hFree : IsFree l
    · by_cases hIn : blk l.1 ∈ R
      · rw [if_neg (fun h => h.2.2 hIn)]
        let c : RL d s N R := ⟨⟨⟨l, hFree.1⟩, hFree.2⟩, hIn⟩
        change qd (mergeR v R (fun _ => 1) (extR R W) c.1.1.1)
          (mergeR v R (fun _ => 1) (extR R W') c.1.1.1) = 0
        rw [mergeR_block, mergeR_block, qd_self]
      · rw [if_pos ⟨hTouch, hFree, hIn⟩]
        let c : XL d s N R := ⟨⟨⟨l, hFree.1⟩, hFree.2⟩, hIn⟩
        change qd (mergeR v R (fun _ => 1) (extR R W) c.1.1.1)
          (mergeR v R (fun _ => 1) (extR R W') c.1.1.1) = _
        simp only [mergeR_ext, extR]
        rfl
    · rw [if_neg (fun h => hFree h.2.1)]
      by_cases hTree : IsTree l
      · rw [mergeR_tree _ _ _ _ hTree, mergeR_tree _ _ _ _ hTree, qd_self]
      · have hAx : IsAx l := by
          by_contra hNoAx
          exact hFree ⟨hTree, hNoAx⟩
        obtain ⟨q, rfl⟩ := hAx
        rw [mergeR_axLink, mergeR_axLink, qd_self]
  · rw [if_neg hTouch, if_neg (fun h => hTouch h.1)]

/-- After updating U, the touching cost read by a later region R is the
unchanged exterior cost plus the displacement on exactly those links of
the later exterior that were refilled by U. -/
theorem regionalTouchingLinkCost_after_merge_eq (v : Block d N × Fin d → SU2)
    (U R : Finset (Block d N)) (a a' : RL d s N U → SU2) (e e' : XL d s N U → SU2) :
    regionalTouchingLinkCost v R (extR R (mergeR v U a e)) (extR R (mergeR v U a' e')) =
      regionalTouchingLinkCost v R
        (extR R (mergeR v U (fun _ => 1) e)) (extR R (mergeR v U (fun _ => 1) e')) +
      ∑ l ∈ (regionalTouchingExteriorLinks R).filter (fun l => blk l.1 ∈ U),
        qd (mergeR v U a e l) (mergeR v U a' e' l) := by
  classical
  rw [regionalTouchingLinkCost_extR_eq, regionalTouchingLinkCost_extR_eq,
    Finset.sum_filter (s := regionalTouchingExteriorLinks R), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hFree : IsFree l := ((Finset.mem_filter.mp hl).2).2.1
  by_cases hU : blk l.1 ∈ U
  · rw [if_pos hU]
    let c : RL d s N U := ⟨⟨⟨l, hFree.1⟩, hFree.2⟩, hU⟩
    have hZero : qd (mergeR v U (fun _ => 1) e l) (mergeR v U (fun _ => 1) e' l) = 0 := by
      change qd (mergeR v U (fun _ => 1) e c.1.1.1) (mergeR v U (fun _ => 1) e' c.1.1.1) = 0
      rw [mergeR_block, mergeR_block, qd_self]
    rw [hZero, zero_add]
  · rw [if_neg hU, add_zero]
    rw [mergeR_off v U a (fun _ => 1) e l (fun h => hU h.2),
      mergeR_off v U a' (fun _ => 1) e' l (fun h => hU h.2)]

private theorem integrable_regionalTouchingLinkCost (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N))
    (γ : Measure ((XL d s N R → SU2) × (XL d s N R → SU2))) [IsFiniteMeasure γ] :
    Integrable (fun z => regionalTouchingLinkCost v R z.1 z.2) γ := by
  classical
  have hW (l : Link d s N) : Measurable (fun z : (XL d s N R → SU2) × (XL d s N R → SU2) =>
      regionalTouchingLinkWeight v R z.1 z.2 l) := by
    by_cases h : IsRegionalTouchingLink R l
    · simp only [regionalTouchingLinkWeight, if_pos h]
      have hl : Measurable (fun e : XL d s N R → SU2 => mergeR v R (fun _ => 1) e l) :=
        (measurable_pi_apply l).comp ((measurable_mergeR v R).comp
          (measurable_const.prodMk measurable_id))
      exact measurable_qd_comp (hl.comp measurable_fst) (hl.comp measurable_snd)
    · simp only [regionalTouchingLinkWeight, if_neg h]
      exact measurable_const
  refine Integrable.of_bound (Finset.measurable_sum _ fun l _ => hW l).aestronglyMeasurable
    (∑ _l : Link d s N, (2 : ℝ)) (Filter.Eventually.of_forall fun z => ?_)
  have hNonneg (l : Link d s N) : 0 ≤ regionalTouchingLinkWeight v R z.1 z.2 l := by
    unfold regionalTouchingLinkWeight
    split
    · exact qd_nonneg _ _
    · exact le_rfl
  rw [regionalTouchingLinkCost, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun l _ => hNonneg l)]
  refine Finset.sum_le_sum fun l _ => ?_
  unfold regionalTouchingLinkWeight
  split
  · exact qd_le_two _ _
  · norm_num

/-- The later update's exterior when the first region is given the same
placeholder filling on both sides. -/
noncomputable def regionalNextExteriorBase (v : Block d N × Fin d → SU2)
    (U R : Finset (Block d N)) (e : XL d s N U → SU2) : XL d s N R → SU2 :=
  extR R (mergeR v U (fun _ => 1) e)

/-- At least one updated free link differs between the paired full fields. -/
def regionalActiveDisagreement (U : Finset (Block d N)) :
    Set ((Link d s N → SU2) × (Link d s N → SU2)) :=
  {p | ∃ c : RL d s N U, p.1 c.1.1.1 ≠ p.2 c.1.1.1}

private theorem measurableSet_regionalActiveDisagreement (U : Finset (Block d N)) :
    MeasurableSet (regionalActiveDisagreement (s := s) U) := by
  let read (W : Link d s N → SU2) (c : RL d s N U) := W c.1.1.1
  have hm : Measurable read := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have he : regionalActiveDisagreement (s := s) U = {p | read p.1 ≠ read p.2} := by
    ext p
    change (∃ c, read p.1 c ≠ read p.2 c) ↔ read p.1 ≠ read p.2
    exact ⟨fun ⟨c, h⟩ he => h (congrFun he c), fun h => by
      by_contra! he
      exact h (funext he)⟩
  rw [he]
  exact (measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp measurable_snd)).compl

/-- The first update contributes to the later touching cost only on the
intersection of its refilled region with the later free exterior. -/
theorem regionalNextTouchingCost_le (v : Block d N × Fin d → SU2)
    (U R : Finset (Block d N)) (p : (Link d s N → SU2) × (Link d s N → SU2)) :
    regionalTouchingLinkCost v R (extR R p.1) (extR R p.2) ≤
      regionalTouchingLinkCost v R
        (regionalNextExteriorBase v U R (extR U p.1)) (regionalNextExteriorBase v U R (extR U p.2)) +
      (regionalActiveDisagreement (s := s) U).indicator
        (fun _ => (2 : ℝ) * ((regionalTouchingExteriorLinks (s := s) R).filter (fun l => blk l.1 ∈ U)).card) p := by
  classical
  let T := (regionalTouchingExteriorLinks (s := s) R).filter (fun l => blk l.1 ∈ U)
  let a (W : Link d s N → SU2) (c : RL d s N U) := W c.1.1.1
  have hRec (W : Link d s N → SU2) :
      extR R (mergeR v U (a W) (extR U W)) = extR R W := by
    funext c
    by_cases hc : blk c.1.1.1.1 ∈ U
    · let c' : RL d s N U := ⟨c.1, hc⟩
      change mergeR v U (a W) (extR U W) c'.1.1.1 = W c'.1.1.1
      rw [mergeR_block]
    · let c' : XL d s N U := ⟨c.1, hc⟩
      change mergeR v U (a W) (extR U W) c'.1.1.1 = W c'.1.1.1
      rw [mergeR_ext]
      rfl
  have hEq := regionalTouchingLinkCost_after_merge_eq v U R (a p.1) (a p.2)
    (extR U p.1) (extR U p.2)
  rw [hRec, hRec] at hEq
  rw [hEq]
  refine add_le_add le_rfl ?_
  change (∑ l ∈ T, qd (mergeR v U (a p.1) (extR U p.1) l)
    (mergeR v U (a p.2) (extR U p.2) l)) ≤ _
  by_cases hBad : p ∈ regionalActiveDisagreement (s := s) U
  · rw [Set.indicator_of_mem hBad]
    calc
      _ ≤ ∑ _l ∈ T, (2 : ℝ) := Finset.sum_le_sum fun _ _ => qd_le_two _ _
      _ = _ := by simp [T, nsmul_eq_mul, mul_comm]
  · rw [Set.indicator_of_notMem hBad]
    refine Finset.sum_nonpos fun l hl => ?_
    have hU := (Finset.mem_filter.mp hl).2
    have hFree := ((Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2).2.1
    let c : RL d s N U := ⟨⟨⟨l, hFree.1⟩, hFree.2⟩, hU⟩
    have he : a p.1 c = a p.2 c := by
      by_contra h
      exact hBad ⟨c, h⟩
    change qd (mergeR v U (a p.1) (extR U p.1) c.1.1.1)
      (mergeR v U (a p.2) (extR U p.2) c.1.1.1) ≤ 0
    rw [mergeR_block, mergeR_block, he, qd_self]

set_option maxHeartbeats 1200000 in
/-- A coupled first update transports the baseline exterior cost and pays
at most two per refilled link in the next exterior on active disagreement. -/
theorem integral_regionalNextTouchingCost_le (v : Block d N × Fin d → SU2)
    (U R : Finset (Block d N))
    (Γ : Measure ((Link d s N → SU2) × (Link d s N → SU2))) [IsFiniteMeasure Γ]
    (μ : Measure ((XL d s N U → SU2) × (XL d s N U → SU2)))
    (hExt : Γ.map (fun p => (extR U p.1, extR U p.2)) = μ) {C : ℝ}
    (hBad : Γ.real (regionalActiveDisagreement (s := s) U) ≤ C) :
    (∫ p, regionalTouchingLinkCost v R (extR R p.1) (extR R p.2) ∂Γ) ≤
      (∫ z, regionalTouchingLinkCost v R
        (regionalNextExteriorBase v U R z.1) (regionalNextExteriorBase v U R z.2) ∂μ) +
      (2 * (((regionalTouchingExteriorLinks (s := s) R).filter fun l => blk l.1 ∈ U).card : ℝ)) * C := by
  let E (p : (Link d s N → SU2) × (Link d s N → SU2)) := (extR U p.1, extR U p.2)
  let F (p : (Link d s N → SU2) × (Link d s N → SU2)) := (extR R p.1, extR R p.2)
  let H (z : (XL d s N U → SU2) × (XL d s N U → SU2)) :=
    (regionalNextExteriorBase v U R z.1, regionalNextExteriorBase v U R z.2)
  let D (z : (XL d s N R → SU2) × (XL d s N R → SU2)) := regionalTouchingLinkCost v R z.1 z.2
  let B : ℝ := 2 * (((regionalTouchingExteriorLinks (s := s) R).filter fun l => blk l.1 ∈ U).card : ℝ)
  let I := (regionalActiveDisagreement (s := s) U).indicator (fun _ => B)
  have hE : Measurable E :=
    ((measurable_extR U).comp measurable_fst).prodMk ((measurable_extR U).comp measurable_snd)
  have hF : Measurable F :=
    ((measurable_extR R).comp measurable_fst).prodMk ((measurable_extR R).comp measurable_snd)
  have hH : Measurable H := by
    have hMerge : Measurable (fun e : XL d s N U → SU2 => mergeR v U (fun _ => 1) e) :=
      (measurable_mergeR v U).comp (measurable_const.prodMk measurable_id)
    have hP : Measurable (regionalNextExteriorBase (s := s) v U R) :=
      (measurable_extR R).comp hMerge
    exact (hP.comp measurable_fst).prodMk (hP.comp measurable_snd)
  letI : IsFiniteMeasure μ := by rw [← hExt]; infer_instance
  have hD : Integrable (D ∘ F) Γ :=
    (integrable_regionalTouchingLinkCost v R (Γ.map F)).comp_aemeasurable hF.aemeasurable
  have hBase : Integrable (D ∘ H) μ :=
    (integrable_regionalTouchingLinkCost v R (μ.map H)).comp_aemeasurable hH.aemeasurable
  have hBase' : Integrable (D ∘ H ∘ E) Γ := by
    have hb : Integrable (D ∘ H) (Γ.map E) := by rwa [hExt]
    exact hb.comp_aemeasurable hE.aemeasurable
  have hI : Integrable I Γ := (integrable_const B).indicator (measurableSet_regionalActiveDisagreement (s := s) U)
  have hMean := integral_mono hD (hBase'.add hI) (regionalNextTouchingCost_le v U R)
  change (∫ p, (D ∘ F) p ∂Γ) ≤ (∫ z, (D ∘ H) z ∂μ) + B * C
  refine hMean.trans ?_
  change (∫ p, (D ∘ H ∘ E) p + I p ∂Γ) ≤ _
  rw [integral_add hBase' hI]
  have hMap : (∫ p, (D ∘ H ∘ E) p ∂Γ) = ∫ z, (D ∘ H) z ∂μ := by
    rw [← hExt] at hBase ⊢
    exact (integral_map hE.aemeasurable hBase.aestronglyMeasurable).symm
  rw [hMap]
  refine add_le_add le_rfl ?_
  change ∫ p, (regionalActiveDisagreement (s := s) U).indicator (fun _ => B) p ∂Γ ≤ B * C
  rw [integral_indicator (measurableSet_regionalActiveDisagreement (s := s) U), integral_const, smul_eq_mul,
    mul_comm]
  have hMass : (Γ.restrict (regionalActiveDisagreement (s := s) U)).real Set.univ =
      Γ.real (regionalActiveDisagreement (s := s) U) := by
    simp only [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [hMass]
  exact mul_le_mul_of_nonneg_left hBad (by dsimp only [B]; positivity)

/-- A mean unweighted displacement bound from an exterior coupling feeds
directly into one exact Wilson update, without a box-size factor. -/
theorem abs_integral_specKR_sub_le_mean_touchingLinkCost {β : ℝ} (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (F : (RL d s N R → SU2) → ℝ) (hF : Measurable F)
    {lo hi : ℝ} (hRange : lo ≤ hi) (hBound : ∀ a, lo ≤ F a ∧ F a ≤ hi)
    (γ : Measure ((XL d s N R → SU2) × (XL d s N R → SU2))) [IsFiniteMeasure γ] :
    |(∫ e, (∫ a, F a ∂specKR β v R e) ∂γ.map Prod.fst) -
      (∫ e, (∫ a, F a ∂specKR β v R e) ∂γ.map Prod.snd)| ≤
      ((hi - lo) * (2 * (d : ℝ) * β)) * ∫ z, regionalTouchingLinkCost v R z.1 z.2 ∂γ := by
  have hMean : (∫ z, regionalTouchingChordSum v R z.1 z.2 ∂γ) ≤
      (4 * (d : ℝ)) * ∫ z, regionalTouchingLinkCost v R z.1 z.2 ∂γ := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_regionalTouchingChordSum v R γ)
      ((integrable_regionalTouchingLinkCost v R γ).const_mul _)
      (fun z => regionalTouchingChordSum_le_linkCost v R z.1 z.2)
  refine (abs_integral_specKR_sub_le_mean_touchingChordSum hβ v R F hF hRange hBound γ).trans
    ((mul_le_mul_of_nonneg_left hMean
      (mul_nonneg (sub_nonneg.mpr hRange) (div_nonneg hβ (by norm_num)))).trans_eq ?_)
  ring

/-- Sample one exterior pair and then apply the sharp measurable Wilson
coupling. The resulting law couples the two exact mixed filling laws.
Its disagreement is controlled by the input mean touching-link cost. -/
theorem exists_specKR_mixed_coupling_of_mean_touchingLinkCost {β : ℝ} (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (μ : Measure ((XL d s N R → SU2) × (XL d s N R → SU2))) [IsProbabilityMeasure μ] :
    ∃ Γ : Measure ((RL d s N R → SU2) × (RL d s N R → SU2)),
      IsProbabilityMeasure Γ ∧
      Γ.map Prod.fst = (μ.map Prod.fst).bind (specKR (s := s) β v R) ∧
      Γ.map Prod.snd = (μ.map Prod.snd).bind (specKR (s := s) β v R) ∧
      Γ.real {z | z.1 ≠ z.2} ≤
        (2 * (d : ℝ) * β) * ∫ z, regionalTouchingLinkCost v R z.1 z.2 ∂μ := by
  let X := XL d s N R → SU2
  let Y := RL d s N R → SU2
  obtain ⟨κ, hκ, hUpdate⟩ := exists_measurable_specKR_coupling_of_touchingChordSum
    (s := s) hβ v R
  let Γ := μ.bind κ
  have hSpec : Measurable (specKR (s := s) β v R) := by
    rw [show specKR (s := s) β v R = (fun e => (κ (e, e)).map Prod.fst)
      from funext fun e => (hUpdate e e).1.symm]
    exact (Measure.measurable_map Prod.fst measurable_fst).comp
      (hκ.comp (measurable_id.prodMk measurable_id))
  have hMarg (f : Y × Y → Y) (g : X × X → X) (hf : Measurable f) (hg : Measurable g)
      (h : ∀ z, (κ z).map f = specKR (s := s) β v R (g z)) :
      Γ.map f = (μ.map g).bind (specKR (s := s) β v R) := by
    ext S hS
    rw [Measure.map_apply hf hS, Measure.bind_apply hS hSpec.aemeasurable]
    change μ.bind κ (f ⁻¹' S) = ∫⁻ e, specKR β v R e S ∂μ.map g
    have hEvalS : Measurable (fun e : X => specKR β v R e S) :=
      (Measure.measurable_coe hS).comp hSpec
    rw [Measure.bind_apply (hf hS) hκ.aemeasurable, lintegral_map hEvalS hg]
    apply lintegral_congr
    intro z
    rw [← Measure.map_apply hf hS, h z]
  have hUniv (z : X × X) : κ z Set.univ = 1 := by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst MeasurableSet.univ,
      (hUpdate z.1 z.2).1, specKR_univ]
  have hProb : IsProbabilityMeasure Γ := by
    refine ⟨?_⟩
    change μ.bind κ Set.univ = 1
    rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]
    simp [hUniv]
  refine ⟨Γ, hProb, hMarg Prod.fst Prod.fst measurable_fst measurable_fst
    (fun z => (hUpdate z.1 z.2).1), hMarg Prod.snd Prod.snd measurable_snd measurable_snd
    (fun z => (hUpdate z.1 z.2).2.1), ?_⟩
  let Bad : Set (Y × Y) := {z | z.1 ≠ z.2}
  have hBad : MeasurableSet Bad := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hEval : Measurable (fun z => κ z Bad) := (Measure.measurable_coe hBad).comp hκ
  have hFinite (z : X × X) : κ z Bad < ∞ :=
    (measure_mono (Set.subset_univ Bad)).trans_lt (by rw [hUniv]; exact ENNReal.one_lt_top)
  have hDisagree : Γ.real Bad = ∫ z, (κ z).real Bad ∂μ := by
    change (μ.bind κ Bad).toReal = _
    rw [Measure.bind_apply hBad hκ.aemeasurable]
    exact (integral_toReal hEval.aemeasurable (Filter.Eventually.of_forall hFinite)).symm
  change Γ.real Bad ≤ _
  rw [hDisagree, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
    ((integrable_regionalTouchingLinkCost v R μ).const_mul _)
    (Filter.Eventually.of_forall fun z => ?_)
  calc
    _ ≤ (Real.exp (β * regionalTouchingChordSum v R z.1 z.2) - 1) /
        (Real.exp (β * regionalTouchingChordSum v R z.1 z.2) + 1) := (hUpdate z.1 z.2).2.2
    _ ≤ β * regionalTouchingChordSum v R z.1 z.2 / 2 :=
      exp_odds_difference_le_half (mul_nonneg hβ (regionalTouchingChordSum_nonneg v R z.1 z.2))
    _ ≤ β * ((4 * (d : ℝ)) * regionalTouchingLinkCost v R z.1 z.2) / 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (regionalTouchingChordSum_le_linkCost v R z.1 z.2) hβ)
        (by norm_num)
    _ = _ := by ring

private theorem abs_measureReal_sub_le_of_symmetric_likelihood
    {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C : ℝ} (hC : 0 ≤ C)
    (hForward : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal C * ν S)
    (hReverse : ∀ S, MeasurableSet S → ν S ≤ ENNReal.ofReal C * μ S)
    (S : Set X) (hS : MeasurableSet S) :
    |μ.real S - ν.real S| ≤ (C - 1) / (C + 1) := by
  have hReal (a b : Measure X) [IsProbabilityMeasure b] (T : Set X)
      (h : a T ≤ ENNReal.ofReal C * b T) : a.real T ≤ C * b.real T := by
    have hFinite : ENNReal.ofReal C * b T ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top b T)
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using
      ENNReal.toReal_mono hFinite h
  have hP := hReal μ ν S (hForward S hS)
  have hQ := hReal ν μ S (hReverse S hS)
  have hPc := hReal μ ν Sᶜ (hForward Sᶜ hS.compl)
  have hQc := hReal ν μ Sᶜ (hReverse Sᶜ hS.compl)
  rw [measureReal_compl hS, measureReal_compl hS, probReal_univ, probReal_univ] at hPc hQc
  have hDen : 0 < C + 1 := by linarith
  have hUpper : μ.real S - ν.real S ≤ (C - 1) / (C + 1) :=
    (le_div_iff₀ hDen).mpr (by nlinarith only [hP, hQc])
  have hLower : ν.real S - μ.real S ≤ (C - 1) / (C + 1) :=
    (le_div_iff₀ hDen).mpr (by nlinarith only [hQ, hPc])
  exact abs_le.mpr ⟨by linarith only [hLower], hUpper⟩

/-- A probability difference bound on the same regional filling space,
using the exact touching boundary displacement. -/
theorem abs_specKR_real_sub_le_touchingChordSum
    {β : ℝ} (hβ : 0 ≤ β) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e e' : XL d s N R → SU2)
    (S : Set (RL d s N R → SU2)) (hS : MeasurableSet S) :
    let C := Real.exp (2 * β * regionalTouchingChordSum v R e e')
    |(specKR β v R e).real S - (specKR β v R e').real S| ≤ (C - 1) / (C + 1) := by
  letI : IsProbabilityMeasure (specKR β v R e) := ⟨specKR_univ β v R e⟩
  letI : IsProbabilityMeasure (specKR β v R e') := ⟨specKR_univ β v R e'⟩
  have hSymm : regionalTouchingChordSum v R e' e = regionalTouchingChordSum v R e e' := by
    simp only [regionalTouchingChordSum, qd_comm]
  apply abs_measureReal_sub_le_of_symmetric_likelihood _ _ (Real.exp_pos _).le
  · exact fun T hT => specKR_apply_le_of_touchingChordSum hβ v R e e' T hT
  · intro T hT
    rw [← hSymm]
    exact specKR_apply_le_of_touchingChordSum hβ v R e' e T hT
  · exact hS

set_option maxHeartbeats 1000000 in
/-- Exact regional Wilson action tails can be estimated using the ratio
of the regional partitions at half and full coupling. -/
theorem specKR_TR_tail_le_partition_ratio
    {β : ℝ} (hβ : 0 ≤ β) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (e : XL d s N R → SU2) (u : ℝ) :
    specKR β v R e {a | u < TR R (mergeR v R a e)} ≤
      (regionActionPartition β v R e)⁻¹ *
        (ENNReal.ofReal (Real.exp (-(β * u / 2))) * regionActionPartition (β / 2) v R e) := by
  let S : Set (RL d s N R → SU2) := {a | u < TR R (mergeR v R a e)}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const (measurable_TR_mergeR v R e)
  rw [← lintegral_indicator_one hSm,
    lintegral_specKR_regionAction β v R e _ (measurable_one.indicator hSm)]
  refine mul_le_mul_right ?_ _
  let F (a : RL d s N R → SU2) := ENNReal.ofReal (Real.exp (-(β / 2 * TR R (mergeR v R a e))))
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_const.mul (measurable_TR_mergeR v R e)).neg))
  rw [show regionActionPartition (β / 2) v R e = ∫⁻ a, F a ∂prodHaar (RL d s N R) from rfl,
    ← lintegral_const_mul _ hF]
  refine lintegral_mono fun a => ?_
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha, Pi.one_apply, mul_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (show u ≤ TR R (mergeR v R a e) from ha.le) hβ
    linarith only [h]
  · rw [Set.indicator_of_notMem ha, mul_zero]
    exact zero_le

private theorem regional_gaussian_power_identity {β B : ℝ} (hβ : 0 < β) (hB : 0 < B) :
    (1 / (2 * (β / (4 * B)))) ^ (3 / 2 : ℝ) =
      (2 * B) ^ (3 / 2 : ℝ) * (1 / Real.sqrt β) ^ 3 := by
  have hS : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hBase : 1 / (2 * (β / (4 * B))) = (2 * B) / β := by
    field_simp
    ring
  have hPower : β ^ (3 / 2 : ℝ) = Real.sqrt β ^ 3 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num,
      Real.rpow_mul_natCast hβ.le, ← Real.sqrt_eq_rpow]
  rw [hBase, Real.div_rpow (by positivity) hβ.le, hPower, div_pow, one_pow]
  ring

private theorem regional_cubic_power_identity {β : ℝ} (hβ : 0 < β) (d : ℕ) :
    -(β * (4 * (d : ℝ)) * ((1 / Real.sqrt β) ^ 2 / 2)) = -(2 * (d : ℝ)) := by
  rw [div_pow, one_pow, Real.sq_sqrt hβ.le]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
/-- Above the explicit fixed-exterior energy budget, the exact Wilson
regional kernel has a thermal tail with a coupling-independent cost per
updated link. -/
theorem specKR_TR_tail_le_thermal
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    (R : Finset (Block d N)) (e : XL d s N R → SU2)
    (u : ℝ) (hu : 80 * (d : ℝ) * exteriorChordBudget R e ≤ u) :
    let B := 6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2
    let M := max 1 ((2 / Real.pi) * Real.sqrt 2 *
      ((2 * B) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2)) / (Real.exp (-(2 * (d : ℝ))) / (4 * Real.pi)))
    specKR β (fun _ => 1) R e {a | u < TR R (mergeR (fun _ => 1) R a e)} ≤
      ENNReal.ofReal (Real.exp (-(β * u / 4)) * M ^ Fintype.card (RL d s N R)) := by
  let B := 6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2
  let K := (2 / Real.pi) * Real.sqrt 2 * ((2 * B) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2))
  let L := Real.exp (-(2 * (d : ℝ))) / (4 * Real.pi)
  let δ := 1 / Real.sqrt β
  let Q := exteriorChordBudget R e
  let n := Fintype.card (RL d s N R)
  let v : Block d N × Fin d → SU2 := fun _ => 1
  let a₀ : RL d s N R → SU2 := fun _ => 1
  have hBp : 0 < B := by
    have hLen : 0 < regLen d s := by unfold regLen; exact Nat.mul_pos (by omega) (by omega)
    have : 0 < (regLen d s : ℝ) := by exact_mod_cast hLen
    have : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    dsimp only [B]
    positivity
  have hβp : 0 < β := by linarith
  have hδp : 0 < δ := by dsimp only [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    have hS := Real.sqrt_le_sqrt hβ
    rw [Real.sqrt_one] at hS
    dsimp only [δ]
    exact (div_le_one (Real.sqrt_pos.2 hβp)).2 hS
  have hL : 0 < L := by dsimp only [L]; positivity
  have hK : 0 ≤ K := by
    have : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    dsimp only [K]
    positivity
  let lower := Real.exp (-(16 * β * (d : ℝ) * Q)) * (L * δ ^ 3) ^ n
  let upper := Real.exp (4 * β * (d : ℝ) * Q) * (K * δ ^ 3) ^ n
  have hLower : ENNReal.ofReal lower ≤ regionActionPartition β v R e := by
    have h := regionActionPartition_ge_cubic hs hβp.le hδp.le hδ₁ v R e a₀
    rw [show -(β * (4 * (d : ℝ)) * (δ ^ 2 / 2)) = -(2 * (d : ℝ)) from
      regional_cubic_power_identity hβp d] at h
    have hId := (TR_arbitrary_exterior_coercivity R a₀ e).2
    refine le_trans ?_ h
    dsimp only [lower, L]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (by positivity)]
    have hCoef : Real.exp (-(2 * (d : ℝ))) / (4 * Real.pi) * δ ^ 3 =
        Real.exp (-(2 * (d : ℝ))) * (δ ^ 3 / (4 * Real.pi)) := by ring
    rw [hCoef]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
    have hScaled := mul_le_mul_of_nonneg_left hId hβp.le
    dsimp only [Q]
    linarith only [hScaled]
  have hUpper : regionActionPartition (β / 2) v R e ≤ ENNReal.ofReal upper := by
    have h := regionActionPartition_half_le_gaussian hs hd hβp R e
    dsimp only at h
    have hCoef : (2 / Real.pi) * Real.sqrt 2 *
        ((1 / (2 * (β / (4 * B)))) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2)) = K * δ ^ 3 := by
      rw [regional_gaussian_power_identity hβp hBp]
      dsimp only [K, δ]
      ring
    change _ ≤ ENNReal.ofReal (Real.exp (4 * β * (d : ℝ) * Q)) *
      ENNReal.ofReal (((2 / Real.pi) * Real.sqrt 2 *
        ((1 / (2 * (β / (4 * B)))) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2))) ^ n) at h
    rw [hCoef] at h
    dsimp only [upper]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact h
  have hlo : 0 < lower := by dsimp only [lower]; positivity
  have hb : -β * u / 2 + 4 * β * (d : ℝ) * Q + 16 * β * (d : ℝ) * Q ≤ -(β * u / 4) := by
    have hScaled := mul_le_mul_of_nonneg_left hu hβp.le
    change β * (80 * (d : ℝ) * Q) ≤ β * u at hScaled
    linarith only [hScaled]
  have hExp :
      (Real.exp (-(16 * β * (d : ℝ) * Q)))⁻¹ * Real.exp (-(β * u / 2)) *
          Real.exp (4 * β * (d : ℝ) * Q) ≤ Real.exp (-(β * u / 4)) := by
    rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hb]
  have hPower : ((L * δ ^ 3) ^ n)⁻¹ * (K * δ ^ 3) ^ n = (K / L) ^ n := by
    rw [← inv_pow, ← mul_pow]
    congr 1
    field_simp [hL.ne', hδp.ne']
  change specKR β v R e {a | u < TR R (mergeR v R a e)} ≤
    ENNReal.ofReal (Real.exp (-(β * u / 4)) * (max 1 (K / L)) ^ n)
  refine (specKR_TR_tail_le_partition_ratio hβp.le v R e u).trans ?_
  calc
    _ ≤ (ENNReal.ofReal lower)⁻¹ *
        (ENNReal.ofReal (Real.exp (-(β * u / 2))) * ENNReal.ofReal upper) :=
      mul_le_mul' (ENNReal.inv_le_inv.mpr hLower) (mul_le_mul_right hUpper _)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_inv_of_pos hlo, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hlo.le)]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [lower, upper]
      rw [mul_inv_rev]
      calc
        _ = ((Real.exp (-(16 * β * (d : ℝ) * Q)))⁻¹ * Real.exp (-(β * u / 2)) *
            Real.exp (4 * β * (d : ℝ) * Q)) * (((L * δ ^ 3) ^ n)⁻¹ * (K * δ ^ 3) ^ n) := by ring
        _ ≤ _ := by
          rw [hPower]
          have hKdiv : 0 ≤ K / L := div_nonneg hK hL.le
          have hCompare : (K / L) ^ n ≤ (max 1 (K / L)) ^ n :=
            pow_le_pow_left₀ hKdiv (le_max_right (1 : ℝ) (K / L)) n
          exact mul_le_mul hExp hCompare (pow_nonneg hKdiv _) (Real.exp_nonneg _)

set_option maxHeartbeats 1000000 in
/-- Above twice the action of any chosen same-exterior reference fill, the
normalized regional Wilson law has a thermal tail. Haar powers cancel
at the exact number of updated links, leaving a cost independent of coupling. -/
theorem specKR_TR_tail_le_thermal_above_reference
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    (R : Finset (Block d N)) (e : XL d s N R → SU2)
    (a₀ : RL d s N R → SU2) (u : ℝ) :
    let B := 6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2
    let K := (2 / Real.pi) * Real.sqrt 2 * (B ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2))
    let L := Real.exp (-(2 * (d : ℝ))) / (4 * Real.pi)
    specKR β (fun _ => 1) R e
      {a | 2 * TR R (mergeR (fun _ => 1) R a₀ e) + u < TR R (mergeR (fun _ => 1) R a e)} ≤
      ENNReal.ofReal (Real.exp (-(β * u / 2)) * (K / L) ^ Fintype.card (RL d s N R)) := by
  let B : ℝ := 6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2
  let K := (2 / Real.pi) * Real.sqrt 2 * (B ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2))
  let L := Real.exp (-(2 * (d : ℝ))) / (4 * Real.pi)
  let δ := 1 / Real.sqrt β
  let n := Fintype.card (RL d s N R)
  let v : Block d N × Fin d → SU2 := fun _ => 1
  let q := TR R (mergeR v R a₀ e)
  have hBp : 0 < B := regionalCoercivityCoeff_pos hs hd
  have hβp : 0 < β := by linarith
  have hδp : 0 < δ := by dsimp only [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    have hS := Real.sqrt_le_sqrt hβ
    rw [Real.sqrt_one] at hS
    exact (div_le_one (Real.sqrt_pos.2 hβp)).2 hS
  have hL : 0 < L := by dsimp only [L]; positivity
  let lower := Real.exp (-(β * q)) * (L * δ ^ 3) ^ n
  have hLower : ENNReal.ofReal lower ≤ regionActionPartition β v R e := by
    have h := regionActionPartition_ge_cubic hs hβp.le hδp.le hδ₁ v R e a₀
    rw [show -(β * (4 * (d : ℝ)) * (δ ^ 2 / 2)) = -(2 * (d : ℝ)) from
      regional_cubic_power_identity hβp d] at h
    dsimp only [lower, L]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (by positivity)]
    have hCoef : Real.exp (-(2 * (d : ℝ))) / (4 * Real.pi) * δ ^ 3 =
        Real.exp (-(2 * (d : ℝ))) * (δ ^ 3 / (4 * Real.pi)) := by ring
    rw [hCoef]
    exact h
  have hUpper : regionActionPartition (β / 2) v R e ≤ ENNReal.ofReal ((K * δ ^ 3) ^ n) := by
    have h := regionActionPartition_le_gaussian_identity_coarse hs hd (β := β / 2)
      (div_pos hβp (by norm_num)) R e
    have hPower := regional_gaussian_power_identity hβp (show 0 < B / 2 by positivity)
    rw [show (4 : ℝ) * (B / 2) = 2 * B by ring, show (2 : ℝ) * (B / 2) = B by ring] at hPower
    have hCoef : (2 / Real.pi) * Real.sqrt 2 *
        ((1 / (2 * ((β / 2) / B))) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2)) = K * δ ^ 3 := by
      rw [show β / 2 / B = β / (2 * B) by rw [div_div]]
      rw [hPower]
      dsimp only [K, δ]
      ring
    change _ ≤ ENNReal.ofReal (((2 / Real.pi) * Real.sqrt 2 *
      ((1 / (2 * ((β / 2) / B))) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2))) ^ n) at h
    simpa only [hCoef] using h
  have hlo : 0 < lower := by dsimp only [lower]; positivity
  have hExp : (Real.exp (-(β * q)))⁻¹ * Real.exp (-(β * (2 * q + u) / 2)) =
      Real.exp (-(β * u / 2)) := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have hPower : ((L * δ ^ 3) ^ n)⁻¹ * (K * δ ^ 3) ^ n = (K / L) ^ n := by
    rw [← inv_pow, ← mul_pow]
    congr 1
    field_simp [hL.ne', hδp.ne']
  change specKR β v R e {a | 2 * q + u < TR R (mergeR v R a e)} ≤
    ENNReal.ofReal (Real.exp (-(β * u / 2)) * (K / L) ^ n)
  refine (specKR_TR_tail_le_partition_ratio hβp.le v R e (2 * q + u)).trans ?_
  calc
    _ ≤ (ENNReal.ofReal lower)⁻¹ *
        (ENNReal.ofReal (Real.exp (-(β * (2 * q + u) / 2))) * ENNReal.ofReal ((K * δ ^ 3) ^ n)) :=
      mul_le_mul' (ENNReal.inv_le_inv.mpr hLower) (mul_le_mul_right hUpper _)
    _ = _ := by
      rw [← ENNReal.ofReal_inv_of_pos hlo, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hlo.le)]
      congr 1
      dsimp only [lower]
      rw [mul_inv_rev, ← hExp, ← hPower]
      ring

end RegionalActionPartition

omit [NeZero N] in
private theorem inCollar_reverse {q b : Block d N} (h : InCollar q b) : InCollar b q := by
  intro i
  rw [show q i - b i = -(b i - q i) by abel]
  rcases h i with hZero | hOne | hNeg
  · left
    simp [hZero]
  · right; right
    simp [hOne]
  · right; left
    simp [hNeg]

set_option maxHeartbeats 1000000 in
/-- The action of the identity refill is controlled by the actual summed
energy of its exterior shell, uniformly in the size of the region. -/
theorem TR_identity_refill_le_outerShell_action
    (R : Finset (Block d N)) (W : Link d s N → SU2)
    (hTree : ∀ l, IsTree l → W l = 1)
    (hAxis : ∀ j, W (axLink j) = 1) :
    TR R (mergeR (fun _ => 1) R (fun _ => 1) (extR R W)) ≤
      (64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2 * 3 ^ d) *
        ∑ b ∈ outerShell R, Tloc b W := by
  classical
  let v : Block d N × Fin d → SU2 := fun _ => 1
  let e := extR R W
  let W₀ := mergeR v R (fun _ => 1) e
  let E (q : Block d N) := ∑ b ∈ outerShell R, if InCollar q b then Tloc b W else 0
  let A : ℝ := (regLen d s : ℝ) * s
  let K : ℝ := 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * A ^ 2
  have hA : 0 ≤ A := by positivity
  have hK : 0 ≤ K := by positivity
  have hE (q) : 0 ≤ E q := by
    exact Finset.sum_nonneg fun b _ => by split <;> first | exact Tloc_nonneg _ _ | exact le_rfl
  have hLocal (q) (hq : q ∈ R) : Tloc q W₀ ≤ K * E q := by
    let ε := A * Real.sqrt (2 * E q)
    have hε : 0 ≤ ε := mul_nonneg hA (Real.sqrt_nonneg _)
    have hGood : extOf q W₀ ∈ BE ε q := by
      intro c hc
      by_cases hn : blk c.1.1.1.1 ∈ R
      · change qd (W₀ c.1.1.1) SU2.one ≤ ε
        rw [show W₀ c.1.1.1 = 1 from mergeR_block v R (fun _ => 1) e ⟨c.1, hn⟩,
            ← BalabanStage4Regularity.one_def, qd_self]
        exact hε
      · have hcol := hc.inCollar
        have hm : blk c.1.1.1.1 ∈ outerShell R :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, q, hq, hcol⟩
        have hsum : Tloc (blk c.1.1.1.1) W ≤ E q := by
          have h := Finset.single_le_sum (f := fun b => if InCollar q b then Tloc b W else 0)
            (fun b _ => by split <;> first | exact Tloc_nonneg _ _ | exact le_rfl) hm
          simpa only [if_pos hcol, E] using h
        have ht : c ∈ touchingExteriorLinks (s := s) q := by simp [touchingExteriorLinks, hc]
        change qd (W₀ c.1.1.1) SU2.one ≤ ε
        rw [show W₀ c.1.1.1 = W c.1.1.1 from mergeR_ext v R (fun _ => 1) e ⟨c.1, hn⟩]
        exact (qd_readTouchingExterior_le_owner_action q W hTree hAxis ⟨c, ht⟩).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hA)
    have hv : LocSmall (s := s) 0 q v := by
      intro j _
      change qd (1 : SU2) SU2.one ≤ 0
      rw [← BalabanStage4Regularity.one_def, qd_self]
    have h := Tloc_one_le_of_BE le_rfl hε hv hGood
    change Tloc q (mergeV v q (fun _ => 1) (extOf q (mergeR v R (fun _ => 1) e))) ≤ _ at h
    rw [mergeV_extOf_mergeR_one v e hq] at h
    refine h.trans_eq ?_
    unfold thetaBE ε K
    rw [zero_add, mul_pow, Real.sq_sqrt (by linarith [hE q])]
    ring
  have hSum : (∑ q ∈ R, E q) ≤ (3 : ℝ) ^ d * ∑ b ∈ outerShell R, Tloc b W := by
    unfold E
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hbR : b ∉ R := (Finset.mem_filter.mp hb).2.1
    have hSub : (R.filter fun q => InCollar q b) ⊆ shellBlocks b := by
      intro q hq
      obtain ⟨hqR, hqCol⟩ := Finset.mem_filter.mp hq
      exact mem_shellBlocks.mpr ⟨inCollar_reverse hqCol, fun h => hbR (h ▸ hqR)⟩
    have hCard : (R.filter fun q => InCollar q b).card ≤ 3 ^ d :=
      ((Finset.card_le_card hSub).trans (card_shellBlocks_le b)).trans (Nat.sub_le _ _)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (Tloc_nonneg b W)
  calc
    TR R W₀ ≤ ∑ q ∈ R, Tloc q W₀ := TR_le_sum_Tloc R W₀
    _ ≤ ∑ q ∈ R, K * E q := Finset.sum_le_sum hLocal
    _ = K * ∑ q ∈ R, E q := (Finset.mul_sum _ _ _).symm
    _ ≤ K * ((3 : ℝ) ^ d * ∑ b ∈ outerShell R, Tloc b W) := mul_le_mul_of_nonneg_left hSum hK
    _ = _ := by dsimp only [K, A]; ring

private theorem measure_event_le_of_regional_tail
    (μ : Measure (Link d s N → SU2)) (β : ℝ)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (hDLR : ∀ (F : (Link d s N → SU2) → ℝ≥0∞), Measurable F →
      ∀ (G : (XL d s N R → SU2) → ℝ≥0∞), Measurable G →
        (∫⁻ W, F W * G (extR R W) ∂μ) =
          ∫⁻ W, (∫⁻ a, F (mergeR v R a (extR R W)) ∂specKR β v R (extR R W)) *
            G (extR R W) ∂μ)
    (A : Set (Link d s N → SU2)) (hAm : MeasurableSet A)
    (G : Set (XL d s N R → SU2)) (hG : MeasurableSet G) (D : ℝ≥0∞)
    (hTail : ∀ e : XL d s N R → SU2, specKR β v R e ((fun a => mergeR v R a e) ⁻¹' A) ≤ D) :
    μ (A ∩ extR R ⁻¹' G) ≤ D * μ (extR R ⁻¹' G) := by
  have hGm := measurable_extR R hG
  have hprod (W : Link d s N → SU2) :
      (A ∩ extR R ⁻¹' G).indicator (1 : (Link d s N → SU2) → ℝ≥0∞) W =
        A.indicator 1 W * G.indicator 1 (extR R W) := by
    by_cases hA : W ∈ A <;> by_cases hB : extR R W ∈ G <;>
      simp [Set.indicator, hA, hB]
  rw [← lintegral_indicator_one (hAm.inter hGm), lintegral_congr hprod,
    hDLR _ (measurable_one.indicator hAm) _ (measurable_one.indicator hG),
    ← lintegral_indicator_one hGm, ← lintegral_const_mul _ (measurable_one.indicator hGm)]
  refine lintegral_mono fun W => ?_
  have hEval (e : XL d s N R → SU2) :
      (∫⁻ a, A.indicator (1 : (Link d s N → SU2) → ℝ≥0∞) (mergeR v R a e) ∂specKR β v R e) =
        specKR β v R e ((fun a => mergeR v R a e) ⁻¹' A) := by
    rw [← lintegral_indicator_one ((measurable_mergeR_left v R e) hAm)]
    exact lintegral_congr fun a => by
      by_cases ha : mergeR v R a e ∈ A <;> simp [Set.indicator, ha]
  rw [hEval]
  exact mul_le_mul_left (hTail (extR R W)) _

private theorem condLaw5_event_le_of_regional_tail
    (β : ℝ) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (A : Set (Link d s N → SU2)) (hAm : MeasurableSet A)
    (G : Set (XL d s N R → SU2)) (hG : MeasurableSet G) (D : ℝ≥0∞)
    (hTail : ∀ e : XL d s N R → SU2, specKR β v R e ((fun a => mergeR v R a e) ⁻¹' A) ≤ D) :
    condLaw5 β v (A ∩ extR R ⁻¹' G) ≤ D * condLaw5 β v (extR R ⁻¹' G) := by
  exact measure_event_le_of_regional_tail (condLaw5 β v) β v R
    (condLaw5_DLR_region_cond β v R) A hAm G hG D hTail

private theorem condLaw5_event_le_of_identity_refill_gap
    (hs : 2 ≤ s) (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β)
    (R : Finset (Block d N)) (t : ℝ)
    (A : Set (Link d s N → SU2)) (hAm : MeasurableSet A)
    (G : Set (XL d s N R → SU2)) (hG : MeasurableSet G)
    (hGap : ∀ (e : XL d s N R → SU2) (a : RL d s N R → SU2),
      mergeR (fun _ => 1) R a e ∈ A →
        wilsonDev (mergeR (fun _ => 1) R (fun _ => 1) e) + t <
          wilsonDev (mergeR (fun _ => 1) R a e)) :
    condLaw5 β (fun _ => 1) (A ∩ extR R ⁻¹' G) ≤
      ENNReal.ofReal (tailBound d β t (R.card * (d * s ^ d))) *
        condLaw5 β (fun _ => 1) (extR R ⁻¹' G) := by
  let v : Block d N × Fin d → SU2 := fun _ => 1
  let D := ENNReal.ofReal (tailBound d β t (R.card * (d * s ^ d)))
  refine condLaw5_event_le_of_regional_tail β v R A hAm G hG D fun e => ?_
  refine (measure_mono ?_).trans (specKR_tail_sharp hs hd hβ v R e (fun _ => 1))
  exact fun a ha => hGap e a ha

/-- Coupling-independent entropy cost per free link in the thermal tail. -/
noncomputable def regionalThermalEntropy (d s : ℕ) : ℝ :=
  let B := 6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2
  max 1 ((2 / Real.pi) * Real.sqrt 2 *
    ((2 * B) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2)) / (Real.exp (-(2 * (d : ℝ))) / (4 * Real.pi)))

/-- The amount of shell action needed to pay the arbitrary-exterior
Gaussian cost with a strict margin at the stopping step. -/
noncomputable def regionalThermalShellFactor (d s : ℕ) : ℝ :=
  480 * (d : ℝ) * (2 * ((regLen d s : ℝ) * s) ^ 2 * d * (s : ℝ) ^ d)

/-- Per-link entropy factor obtained from direct regional coercivity. -/
noncomputable def regionalDirectThermalEntropy (d s : ℕ) : ℝ :=
  let B := 6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2
  max 1 ((2 / Real.pi) * Real.sqrt 2 *
    (B ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2)) / (Real.exp (-(2 * (d : ℝ))) / (4 * Real.pi)))

set_option maxHeartbeats 1000000 in
/-- The cheap-shell event has a stronger thermal rate when the regional tail
uses the identity refill at the actual exterior as its reference. -/
theorem condLaw5_directThermal_hot_region_cheap_shell_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    (R : Finset (Block d N)) (u : ℝ)
    (G : Set (XL d s N R → SU2)) (hG : MeasurableSet G) :
    condLaw5 β (fun _ => 1)
      ({W | u < (∑ q ∈ R, Tloc q W) ∧
        regionalThermalShellFactor d s * (∑ b ∈ outerShell R, Tloc b W) ≤ ∑ q ∈ R, Tloc q W} ∩
        extR R ⁻¹' G) ≤
      ENNReal.ofReal (Real.exp (-(2 * β * u / 15)) *
        regionalDirectThermalEntropy d s ^ (R.card * (d * s ^ d))) *
        condLaw5 β (fun _ => 1) (extR R ⁻¹' G) := by
  let v : Block d N × Fin d → SU2 := fun _ => 1
  let E (W : Link d s N → SU2) := ∑ q ∈ R, Tloc q W
  let S (W : Link d s N → SU2) := ∑ b ∈ outerShell R, Tloc b W
  let A := {W | u < E W ∧ regionalThermalShellFactor d s * S W ≤ E W}
  let B := 6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2
  let K := (2 / Real.pi) * Real.sqrt 2 * (B ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2))
  let L := Real.exp (-(2 * (d : ℝ))) / (4 * Real.pi)
  have hK : 0 ≤ K / L := by
    have : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    dsimp only [K, L, B]
    positivity
  have hE : Measurable E := Finset.measurable_sum _ fun q _ => (continuous_Tloc q).measurable
  have hS : Measurable S := Finset.measurable_sum _ fun b _ => (continuous_Tloc b).measurable
  have hAm : MeasurableSet A := (measurableSet_lt measurable_const hE).inter
    (measurableSet_le (measurable_const.mul hS) hE)
  refine condLaw5_event_le_of_regional_tail β v R A hAm G hG _ fun e => ?_
  have hSubset : (fun a => mergeR v R a e) ⁻¹' A ⊆
      {a | 2 * TR R (mergeR v R (fun _ => 1) e) + 4 * u / 15 < TR R (mergeR v R a e)} := by
    intro a ha
    let W := mergeR v R a e
    have hA : u < E W ∧ regionalThermalShellFactor d s * S W ≤ E W := ha
    have hAct : E W ≤ 3 * TR R W := sum_Tloc_le_TR R W
    have hRefill := (TR_arbitrary_exterior_coercivity R a e).2
    have hQ := exteriorChordBudget_le_outerShell_action R W
      (fun _ hl => mergeR_tree v R a e hl) (fun j => mergeR_axLink v R a e j)
    change exteriorChordBudget R (extR R W) ≤
      (2 * ((regLen d s : ℝ) * s) ^ 2 * d * (s : ℝ) ^ d) * S W at hQ
    rw [show extR R W = e from extR_mergeR v R a e] at hQ
    have hPay := mul_le_mul_of_nonneg_left hQ (show (0 : ℝ) ≤ d by positivity)
    have hShell := hA.2
    unfold regionalThermalShellFactor at hShell
    change 2 * TR R (mergeR v R (fun _ => 1) e) + 4 * u / 15 < TR R W
    linarith only [hA.1, hAct, hRefill, hPay, hShell]
  refine (measure_mono hSubset).trans ((specKR_TR_tail_le_thermal_above_reference
    hs hd hβ R e (fun _ => 1) (4 * u / 15)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  change Real.exp (-(β * (4 * u / 15) / 2)) * (K / L) ^ Fintype.card (RL d s N R) ≤
    Real.exp (-(2 * β * u / 15)) * (max 1 (K / L)) ^ (R.card * (d * s ^ d))
  rw [show -(β * (4 * u / 15) / 2) = -(2 * β * u / 15) by ring]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ hK (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (card_RL_le R))) (Real.exp_nonneg _)

set_option maxHeartbeats 1000000 in
/-- On the same identity-coarse Wilson law, a hot region whose shell can
pay the thermal exterior budget has a coupling-independent entropy
factor. The exterior observation can be any measurable event. -/
private theorem measure_thermal_hot_region_cheap_shell_le
    (μ : Measure (Link d s N → SU2)) (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    (R : Finset (Block d N)) {u : ℝ} (hu : 0 ≤ u)
    (hDLR : ∀ (F : (Link d s N → SU2) → ℝ≥0∞), Measurable F →
      ∀ (G : (XL d s N R → SU2) → ℝ≥0∞), Measurable G →
        (∫⁻ W, F W * G (extR R W) ∂μ) =
          ∫⁻ W, (∫⁻ a, F (mergeR (fun _ => 1) R a (extR R W)) ∂specKR β (fun _ => 1) R (extR R W)) *
            G (extR R W) ∂μ)
    (G : Set (XL d s N R → SU2)) (hG : MeasurableSet G) :
    μ
      ({W | u < (∑ q ∈ R, Tloc q W) ∧
        regionalThermalShellFactor d s * (∑ b ∈ outerShell R, Tloc b W) ≤ ∑ q ∈ R, Tloc q W} ∩
        extR R ⁻¹' G) ≤
      ENNReal.ofReal (Real.exp (-(β * u / 12)) *
        regionalThermalEntropy d s ^ (R.card * (d * s ^ d))) *
        μ (extR R ⁻¹' G) := by
  let v : Block d N × Fin d → SU2 := fun _ => 1
  let E (W : Link d s N → SU2) := ∑ q ∈ R, Tloc q W
  let S (W : Link d s N → SU2) := ∑ b ∈ outerShell R, Tloc b W
  let A := {W | u < E W ∧ regionalThermalShellFactor d s * S W ≤ E W}
  let M := regionalThermalEntropy d s
  have hM : 1 ≤ M := le_max_left _ _
  have hβp : 0 ≤ β := by linarith
  have hE : Measurable E := Finset.measurable_sum _ fun q _ => (continuous_Tloc q).measurable
  have hS : Measurable S := Finset.measurable_sum _ fun b _ => (continuous_Tloc b).measurable
  have hAm : MeasurableSet A := (measurableSet_lt measurable_const hE).inter
    (measurableSet_le (measurable_const.mul hS) hE)
  refine measure_event_le_of_regional_tail μ β v R hDLR A hAm G hG _ fun e => ?_
  let t := max (u / 3) (80 * (d : ℝ) * exteriorChordBudget R e)
  have ht : 80 * (d : ℝ) * exteriorChordBudget R e ≤ t := le_max_right _ _
  have hSubset : (fun a => mergeR v R a e) ⁻¹' A ⊆ {a | t < TR R (mergeR v R a e)} := by
    intro a ha
    let W := mergeR v R a e
    have hA : u < E W ∧ regionalThermalShellFactor d s * S W ≤ E W := ha
    have hR : E W ≤ 3 * TR R W := sum_Tloc_le_TR R W
    have hQ := exteriorChordBudget_le_outerShell_action R W
      (fun _ hl => mergeR_tree v R a e hl) (fun j => mergeR_axLink v R a e j)
    change exteriorChordBudget R (extR R W) ≤
      (2 * ((regLen d s : ℝ) * s) ^ 2 * d * (s : ℝ) ^ d) * S W at hQ
    rw [show extR R W = e from extR_mergeR v R a e] at hQ
    have hScaled := mul_le_mul_of_nonneg_left hQ (show 0 ≤ (d : ℝ) by positivity)
    have hShell := hA.2
    unfold regionalThermalShellFactor at hShell
    change t < TR R W
    apply max_lt
    · linarith only [hA.1, hR]
    · linarith only [hScaled, hShell, hA.1, hu, hR]
  refine (measure_mono hSubset).trans ((specKR_TR_tail_le_thermal hs hd hβ R e t ht).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  change Real.exp (-(β * t / 4)) * M ^ Fintype.card (RL d s N R) ≤
    Real.exp (-(β * u / 12)) * M ^ (R.card * (d * s ^ d))
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (pow_le_pow_right₀ hM (card_RL_le R))
    (pow_nonneg (zero_le_one.trans hM) _) (Real.exp_nonneg _)
  have hScaled := mul_le_mul_of_nonneg_left (show u / 3 ≤ t from le_max_left _ _) hβp
  linarith only [hScaled]

set_option maxHeartbeats 1000000 in
/-- On the same identity-coarse Wilson law, a hot region whose shell can
pay the thermal exterior budget has a coupling-independent entropy
factor. The exterior observation can be any measurable event. -/
theorem condLaw5_thermal_hot_region_cheap_shell_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    (R : Finset (Block d N)) {u : ℝ} (hu : 0 ≤ u)
    (G : Set (XL d s N R → SU2)) (hG : MeasurableSet G) :
    condLaw5 β (fun _ => 1)
      ({W | u < (∑ q ∈ R, Tloc q W) ∧
        regionalThermalShellFactor d s * (∑ b ∈ outerShell R, Tloc b W) ≤ ∑ q ∈ R, Tloc q W} ∩
        extR R ⁻¹' G) ≤
      ENNReal.ofReal (Real.exp (-(β * u / 12)) *
        regionalThermalEntropy d s ^ (R.card * (d * s ^ d))) *
        condLaw5 β (fun _ => 1) (extR R ⁻¹' G) := by
  exact measure_thermal_hot_region_cheap_shell_le (condLaw5 β (fun _ => 1)) hs hd hβ R hu
    (condLaw5_DLR_region_cond β (fun _ => 1) R) G hG

set_option maxHeartbeats 1000000 in
/-- Exact same-law conditional hot-region tail with the actual shell energy
as the repair budget. The exterior event is arbitrary. -/
theorem condLaw5_hot_region_small_shell_le
    (hs : 2 ≤ s) (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β)
    (R : Finset (Block d N)) (u σ : ℝ) (G : Set (XL d s N R → SU2))
    (hG : MeasurableSet G) :
    let C := 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2 * 3 ^ d
    condLaw5 β (fun _ => 1)
      ({W | u < (∑ q ∈ R, Tloc q W) ∧ (∑ b ∈ outerShell R, Tloc b W) ≤ σ} ∩ extR R ⁻¹' G) ≤
      ENNReal.ofReal (tailBound d β (u / 3 - C * σ) (R.card * (d * s ^ d))) *
        condLaw5 β (fun _ => 1) (extR R ⁻¹' G) := by
  classical
  let v : Block d N × Fin d → SU2 := fun _ => 1
  let C := 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2 * 3 ^ d
  let A : Set (Link d s N → SU2) :=
    {W | u < (∑ q ∈ R, Tloc q W) ∧ (∑ b ∈ outerShell R, Tloc b W) ≤ σ}
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const (Finset.measurable_sum _ fun q _ => (continuous_Tloc q).measurable)).inter
      (measurableSet_le (Finset.measurable_sum _ fun b _ => (continuous_Tloc b).measurable) measurable_const)
  refine condLaw5_event_le_of_identity_refill_gap hs hd hβ R _ A hAm G hG ?_
  intro e a ha
  let W := mergeR v R a e
  have hA : u < (∑ q ∈ R, Tloc q W) ∧ (∑ b ∈ outerShell R, Tloc b W) ≤ σ := ha
  have hR := sum_Tloc_le_TR R W
  have hCert := TR_identity_refill_le_outerShell_action R W
    (fun l hl => mergeR_tree v R a e hl) (fun j => mergeR_axLink v R a e j)
  change TR R (mergeR v R (fun _ => 1) (extR R W)) ≤
    C * ∑ b ∈ outerShell R, Tloc b W at hCert
  rw [show extR R W = e from extR_mergeR v R a e] at hCert
  have hCert' := hCert.trans (mul_le_mul_of_nonneg_left hA.2 (show 0 ≤ C by positivity))
  change wilsonDev (mergeR v R (fun _ => 1) e) + (u / 3 - C * σ) < wilsonDev W
  rw [wilsonDev_splitR R (mergeR v R (fun _ => 1) e), wilsonDev_splitR R W]
  rw [show FR R W = FR R (mergeR v R (fun _ => 1) e) from FR_mergeR v R a (fun _ => 1) e]
  linarith [hA.1, hR, hCert']

set_option maxHeartbeats 1000000 in
/-- The Wilson probability of a hot region whose actual exterior shell can
pay at most one sixth of the region energy. Any measurable exterior event
may be retained in this comparison. -/
theorem condLaw5_hot_region_cheap_shell_le
    (hs : 2 ≤ s) (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β)
    (R : Finset (Block d N)) (u : ℝ) (G : Set (XL d s N R → SU2))
    (hG : MeasurableSet G) :
    let C := 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2 * 3 ^ d
    condLaw5 β (fun _ => 1)
      ({W | u < (∑ q ∈ R, Tloc q W) ∧
        6 * C * (∑ b ∈ outerShell R, Tloc b W) ≤ ∑ q ∈ R, Tloc q W} ∩ extR R ⁻¹' G) ≤
      ENNReal.ofReal (tailBound d β (u / 6) (R.card * (d * s ^ d))) *
        condLaw5 β (fun _ => 1) (extR R ⁻¹' G) := by
  classical
  let C := 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2 * 3 ^ d
  let v : Block d N × Fin d → SU2 := fun _ => 1
  let E (W : Link d s N → SU2) := ∑ q ∈ R, Tloc q W
  let B (W : Link d s N → SU2) := ∑ b ∈ outerShell R, Tloc b W
  let A := {W | u < E W ∧ 6 * C * B W ≤ E W}
  have hE : Measurable E :=
    Finset.measurable_sum _ fun q _ => (continuous_Tloc q).measurable
  have hB : Measurable B :=
    Finset.measurable_sum _ fun b _ => (continuous_Tloc b).measurable
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const hE).inter
      (measurableSet_le (measurable_const.mul hB) hE)
  refine condLaw5_event_le_of_identity_refill_gap hs hd hβ R _ A hAm G hG ?_
  intro e a ha
  let W := mergeR v R a e
  have hA : u < E W ∧ 6 * C * B W ≤ E W := ha
  have hR : E W ≤ 3 * TR R W := sum_Tloc_le_TR R W
  have hCert := TR_identity_refill_le_outerShell_action R W
    (fun l hl => mergeR_tree v R a e hl) (fun j => mergeR_axLink v R a e j)
  change TR R (mergeR v R (fun _ => 1) (extR R W)) ≤ C * B W at hCert
  rw [show extR R W = e from extR_mergeR v R a e] at hCert
  change wilsonDev (mergeR v R (fun _ => 1) e) + u / 6 < wilsonDev W
  rw [wilsonDev_splitR R (mergeR v R (fun _ => 1) e), wilsonDev_splitR R W]
  rw [show FR R W = FR R (mergeR v R (fun _ => 1) e) from FR_mergeR v R a (fun _ => 1) e]
  linarith only [hA.1, hA.2, hR, hCert]

private theorem thermal_energy_stops_or_grows (E B : ℕ → ℝ) (F u : ℝ) (hF : 0 < F)
    (hStep : ∀ j, E (j + 1) = E j + B j) (k : ℕ) (hHot : u < E 0) :
    let r : ℝ := 1 + F⁻¹
    (∃ j < k, r ^ j * u < E j ∧ F * B j ≤ E j) ∨ r ^ k * u < E k := by
  let r : ℝ := 1 + F⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  change (∃ j < k, r ^ j * u < E j ∧ F * B j ≤ E j) ∨ r ^ k * u < E k
  induction k with
  | zero => exact Or.inr (by simpa using hHot)
  | succ k ih =>
    rcases ih with ⟨j, hj, hU, hCheap⟩ | hU
    · exact Or.inl ⟨j, hj.trans (Nat.lt_succ_self k), hU, hCheap⟩
    by_cases hCheap : F * B k ≤ E k
    · exact Or.inl ⟨k, Nat.lt_succ_self k, hU, hCheap⟩
    · right
      have hB : E k / F < B k :=
        (div_lt_iff₀ hF).2 (by simpa only [mul_comm F] using lt_of_not_ge hCheap)
      calc
        r ^ (k + 1) * u = r * (r ^ k * u) := by rw [pow_succ']; ring
        _ < r * E k := mul_lt_mul_of_pos_left hU hr
        _ = E k + E k / F := by rw [div_eq_mul_inv]; dsimp only [r]; ring
        _ < E (k + 1) := by rwa [hStep, add_lt_add_iff_left]

/-- Either a cheap shell is reached within the search radius, or the
terminal region has the corresponding geometrically amplified energy. -/
theorem shellGrowth_stops_or_energy_grows
    (A : Finset (Block d N)) (W : Link d s N → SU2)
    (u C : ℝ) (hC : 0 < C) (k : ℕ)
    (hHot : u < ∑ q ∈ A, Tloc q W) :
    let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
    let E (j : ℕ) := ∑ q ∈ R j, Tloc q W
    let B (j : ℕ) := ∑ b ∈ outerShell (R j), Tloc b W
    let r : ℝ := 1 + (6 * C)⁻¹
    (∃ j < k, r ^ j * u < E j ∧ 6 * C * B j ≤ E j) ∨
      r ^ k * u < E k := by
  classical
  let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
  let E (j : ℕ) := ∑ q ∈ R j, Tloc q W
  let B (j : ℕ) := ∑ b ∈ outerShell (R j), Tloc b W
  have h6C : 0 < 6 * C := by positivity
  have hStep (j : ℕ) : E (j + 1) = E j + B j := by
    have hDisjoint : Disjoint (R j) (outerShell (R j)) := by
      refine Finset.disjoint_left.mpr fun b hb hShell => ?_
      exact ((Finset.mem_filter.mp hShell).2.1) hb
    change (∑ q ∈ R (j + 1), Tloc q W) = _
    rw [show R (j + 1) = R j ∪ outerShell (R j) from
      Function.iterate_succ_apply' _ _ _, Finset.sum_union hDisjoint]
  exact thermal_energy_stops_or_grows E B (6 * C) u h6C hStep k hHot

private theorem measure_stopping_union_of_nested_regions
    (μ : Measure (Link d s N → SU2)) (R : ℕ → Finset (Block d N)) (hR : Monotone R)
    (Hot End : Set (Link d s N → SU2)) (Stop : ℕ → Set (Link d s N → SU2))
    (k : ℕ) (rate : ℕ → ℝ≥0∞)
    (hCover : ∀ W ∈ Hot, (∃ j < k, W ∈ Stop j) ∨ W ∈ End)
    (hStop : ∀ j < k, ∀ (G : Set (XL d s N (R j) → SU2)), MeasurableSet G →
      μ (Stop j ∩ extR (R j) ⁻¹' G) ≤ rate j * μ (extR (R j) ⁻¹' G))
    (G : Set (XL d s N (R k) → SU2)) (hG : MeasurableSet G) :
    μ (Hot ∩ extR (R k) ⁻¹' G) ≤
      (∑ j ∈ Finset.range k, rate j) * μ (extR (R k) ⁻¹' G) + μ (End ∩ extR (R k) ⁻¹' G) := by
  let Obs := extR (R k) ⁻¹' G
  have hAt (j : ℕ) (hj : j ∈ Finset.range k) : μ (Stop j ∩ Obs) ≤ rate j * μ Obs := by
    have hSub : R j ⊆ R k := hR (Finset.mem_range.mp hj).le
    let restrict (e : XL d s N (R j) → SU2) (c : XL d s N (R k)) : SU2 :=
      e ⟨c.1, fun hc => c.2 (hSub hc)⟩
    have hRestrict : Measurable restrict :=
      measurable_pi_lambda _ fun c => measurable_pi_apply (⟨c.1, fun hc => c.2 (hSub hc)⟩ : XL d s N (R j))
    have hObs : Obs = extR (R j) ⁻¹' (restrict ⁻¹' G) := rfl
    rw [hObs]
    exact hStop j (Finset.mem_range.mp hj) _ (hRestrict hG)
  have hEvent : Hot ∩ Obs ⊆ (⋃ j ∈ Finset.range k, Stop j ∩ Obs) ∪ (End ∩ Obs) := by
    intro W hW
    rcases hCover W hW.1 with ⟨j, hj, hS⟩ | hEnd
    · exact Or.inl (Set.mem_biUnion (Finset.mem_range.mpr hj) ⟨hS, hW.2⟩)
    · exact Or.inr ⟨hEnd, hW.2⟩
  calc
    _ ≤ μ ((⋃ j ∈ Finset.range k, Stop j ∩ Obs) ∪ (End ∩ Obs)) := measure_mono hEvent
    _ ≤ μ (⋃ j ∈ Finset.range k, Stop j ∩ Obs) + μ (End ∩ Obs) := measure_union_le _ _
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact add_le_add_left
        ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hAt)) _

private theorem measure_shellGrowth_of_stopping_bound
    (μ : Measure (Link d s N → SU2)) (A : Finset (Block d N)) (u F : ℝ) (hF : 0 < F) (k : ℕ)
    (rate : ℕ → ℝ≥0∞) :
    let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
    let r : ℝ := 1 + F⁻¹
    (∀ j < k, ∀ (G : Set (XL d s N (R j) → SU2)), MeasurableSet G →
      μ
        ({W | r ^ j * u < (∑ q ∈ R j, Tloc q W) ∧
          F * (∑ b ∈ outerShell (R j), Tloc b W) ≤ ∑ q ∈ R j, Tloc q W} ∩ extR (R j) ⁻¹' G) ≤
        rate j * μ (extR (R j) ⁻¹' G)) →
    ∀ (G : Set (XL d s N (R k) → SU2)), MeasurableSet G →
      μ
        ({W | u < ∑ q ∈ A, Tloc q W} ∩ extR (R k) ⁻¹' G) ≤
      (∑ j ∈ Finset.range k, rate j) * μ (extR (R k) ⁻¹' G) +
      μ ({W | r ^ k * u < ∑ q ∈ R k, Tloc q W} ∩ extR (R k) ⁻¹' G) := by
  classical
  let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
  let r : ℝ := 1 + F⁻¹
  change (∀ j < k, ∀ (G : Set (XL d s N (R j) → SU2)), _) →
    ∀ (G : Set (XL d s N (R k) → SU2)), _
  intro hStopRegion G hG
  let Stop (j : ℕ) : Set (Link d s N → SU2) :=
    {W | r ^ j * u < (∑ q ∈ R j, Tloc q W) ∧
      F * (∑ b ∈ outerShell (R j), Tloc b W) ≤ ∑ q ∈ R j, Tloc q W}
  let End : Set (Link d s N → SU2) := {W | r ^ k * u < ∑ q ∈ R k, Tloc q W}
  have hR : Monotone R := monotone_nat_of_le_succ fun j => by
    rw [show R (j + 1) = R j ∪ outerShell (R j) from Function.iterate_succ_apply' _ _ _]
    exact Finset.subset_union_left
  have hCover (W : Link d s N → SU2) (hW : u < ∑ q ∈ A, Tloc q W) :
      (∃ j < k, W ∈ Stop j) ∨ W ∈ End := by
    have hGrowth := shellGrowth_stops_or_energy_grows A W u (F / 6) (by positivity) k hW
    have hFactor : 6 * (F / 6) = F := by ring
    dsimp only at hGrowth
    rw [hFactor] at hGrowth
    exact hGrowth
  exact measure_stopping_union_of_nested_regions μ R hR _ End Stop k rate hCover hStopRegion G hG

private theorem condLaw5_shellGrowth_of_stopping_bound
    (β : ℝ) (A : Finset (Block d N)) (u F : ℝ) (hF : 0 < F) (k : ℕ)
    (rate : ℕ → ℝ≥0∞) :
    let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
    let r : ℝ := 1 + F⁻¹
    (∀ (j : ℕ) (G : Set (XL d s N (R j) → SU2)), MeasurableSet G →
      condLaw5 β (fun _ => 1)
        ({W | r ^ j * u < (∑ q ∈ R j, Tloc q W) ∧
          F * (∑ b ∈ outerShell (R j), Tloc b W) ≤ ∑ q ∈ R j, Tloc q W} ∩ extR (R j) ⁻¹' G) ≤
        rate j * condLaw5 β (fun _ => 1) (extR (R j) ⁻¹' G)) →
    ∀ (G : Set (XL d s N (R k) → SU2)), MeasurableSet G →
      condLaw5 β (fun _ => 1)
        ({W | u < ∑ q ∈ A, Tloc q W} ∩ extR (R k) ⁻¹' G) ≤
      (∑ j ∈ Finset.range k, rate j) * condLaw5 β (fun _ => 1) (extR (R k) ⁻¹' G) +
      condLaw5 β (fun _ => 1) ({W | r ^ k * u < ∑ q ∈ R k, Tloc q W} ∩ extR (R k) ⁻¹' G) := by
  classical
  let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
  let r : ℝ := 1 + F⁻¹
  change (∀ (j : ℕ) (G : Set (XL d s N (R j) → SU2)), _) →
    ∀ (G : Set (XL d s N (R k) → SU2)), _
  intro hStopRegion G hG
  exact measure_shellGrowth_of_stopping_bound (condLaw5 β (fun _ => 1)) A u F hF k rate
    (fun j _ G hG => hStopRegion j G hG) G hG

/-- The probability paid before radius `k` is the sum of the regional
stopping rates. The residual event carries the amplified terminal energy
under the same exterior observation. -/
theorem condLaw5_shellGrowth_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β)
    (A : Finset (Block d N)) (u : ℝ) (k : ℕ) :
    let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
    let C := 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2 * 3 ^ d
    let r : ℝ := 1 + (6 * C)⁻¹
    ∀ (G : Set (XL d s N (R k) → SU2)), MeasurableSet G →
      condLaw5 β (fun _ => 1)
        ({W | u < ∑ q ∈ A, Tloc q W} ∩ extR (R k) ⁻¹' G) ≤
      (∑ j ∈ Finset.range k,
        ENNReal.ofReal (tailBound d β (r ^ j * u / 6) ((R j).card * (d * s ^ d)))) *
        condLaw5 β (fun _ => 1) (extR (R k) ⁻¹' G) +
      condLaw5 β (fun _ => 1) ({W | r ^ k * u < ∑ q ∈ R k, Tloc q W} ∩ extR (R k) ⁻¹' G) := by
  classical
  let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
  let C := 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2 * 3 ^ d
  let r : ℝ := 1 + (6 * C)⁻¹
  let rate (j : ℕ) := ENNReal.ofReal (tailBound d β (r ^ j * u / 6) ((R j).card * (d * s ^ d)))
  have hC : 0 < C := by
    have hLen : 0 < regLen d s := by
      unfold regLen
      exact Nat.mul_pos (by omega) (by omega)
    have : 0 < (regLen d s : ℝ) := by exact_mod_cast hLen
    have : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    dsimp only [C]
    positivity
  exact condLaw5_shellGrowth_of_stopping_bound β A u (6 * C) (by positivity) k rate
    (fun j G hG => condLaw5_hot_region_cheap_shell_le hs (by omega) hβ (R j) (r ^ j * u) G hG)

/-- The touching Wilson action has a block-local cap, including on the
smallest periodic tori. -/
theorem Tloc_le_block_cap (q : Block d N) (W : Link d s N → SU2) :
    Tloc q W ≤ 8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d := by
  classical
  have h := sum_touch_le (Bset d s N q)
    (fun x μ ν => if Tch q x μ ν then (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0) else 0)
    (M := 2) (by norm_num)
    (fun x μ ν => by
      by_cases hT : Tch q x μ ν
      · rw [if_pos hT]
        exact (wilsonDev_term_bounds W x μ ν).2
      · simp [hT]) (fun x μ ν hZero => by
      have hT : ¬ Tch q x μ ν := fun ⟨j, hj⟩ => hZero j hj
      simp [hT])
  rw [card_Bset] at h
  calc
    Tloc q W ≤ 2 * (4 * d * (Fintype.card (BL d s N q) : ℝ)) := h
    _ ≤ 2 * (4 * d * (d * (s : ℝ) ^ d)) := by
      gcongr
      exact card_BL_le q
    _ = 8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d := by ring

/-- A (k)-step periodic collar expansion has at most
`A.card * (2 * k + 1)^d` blocks, with wraparound counted by an image. -/
theorem card_shellGrowthRegion_le (A : Finset (Block d N)) (k : ℕ) :
    ((fun S => S ∪ outerShell S)^[k] A).card ≤ A.card * (2 * k + 1) ^ d := by
  classical
  let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
  have hOffset (j : ℕ) (b : Block d N) (hb : b ∈ R j) :
      ∃ q ∈ A, ∃ z : Fin d → ℤ, (∀ i, -(j : ℤ) ≤ z i ∧ z i ≤ j) ∧
        ∀ i, b i = q i + (z i : ZMod N) := by
    induction j generalizing b with
    | zero =>
      exact ⟨b, hb, fun _ => 0, fun _ => by simp, fun _ => by simp⟩
    | succ j ih =>
      rw [show R (j + 1) = R j ∪ outerShell (R j) from Function.iterate_succ_apply' _ _ _] at hb
      rcases Finset.mem_union.mp hb with hb | hb
      · obtain ⟨q, hq, z, hz, heq⟩ := ih b hb
        exact ⟨q, hq, z, fun i => by have := hz i; omega, heq⟩
      · obtain ⟨_, b', hb', hCol⟩ := (Finset.mem_filter.mp hb).2
        obtain ⟨q, hq, z, hz, heq⟩ := ih b' hb'
        have hUnit (i : Fin d) :
            ∃ t : ℤ, -1 ≤ t ∧ t ≤ 1 ∧ b i - b' i = (t : ZMod N) := by
          rcases hCol i with h0 | h1 | hn
          · exact ⟨0, by omega, by omega, by simpa using h0⟩
          · exact ⟨1, by omega, by omega, by simpa using h1⟩
          · exact ⟨-1, by omega, by omega, by simpa using hn⟩
        choose t ht using hUnit
        refine ⟨q, hq, fun i => z i + t i, fun i => ?_, fun i => ?_⟩
        · have := hz i
          have := ht i
          change -((j + 1 : ℕ) : ℤ) ≤ z i + t i ∧ z i + t i ≤ ((j + 1 : ℕ) : ℤ)
          omega
        · rw [Int.cast_add, ← add_assoc, ← heq i, ← (ht i).2.2]
          abel
  let Around (q : Block d N) : Finset (Block d N) :=
    Finset.univ.image fun f : Fin d → Fin (2 * k + 1) =>
      fun i => q i + ((((f i : ℕ) : ℤ) - (k : ℤ) : ℤ) : ZMod N)
  have hCover : R k ⊆ A.biUnion Around := by
    intro b hb
    obtain ⟨q, hq, z, hz, heq⟩ := hOffset k b hb
    refine Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image.mpr ?_⟩
    let f (i : Fin d) : Fin (2 * k + 1) := ⟨(z i + k).toNat, by have := hz i; omega⟩
    refine ⟨f, Finset.mem_univ _, funext fun i => ?_⟩
    have hfi : ((f i : ℕ) : ℤ) - (k : ℤ) = z i := by
      have := hz i
      change (((z i + (k : ℤ)).toNat : ℕ) : ℤ) - (k : ℤ) = z i
      omega
    change q i + ((((f i : ℕ) : ℤ) - (k : ℤ) : ℤ) : ZMod N) = b i
    rw [hfi, heq i]
  calc
    (R k).card ≤ (A.biUnion Around).card := Finset.card_le_card hCover
    _ ≤ ∑ q ∈ A, (Around q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ A, (2 * k + 1) ^ d := by
      refine Finset.sum_le_sum fun q _ => ?_
      exact Finset.card_image_le.trans (by simp)
    _ = A.card * (2 * k + 1) ^ d := by simp

/-- With sufficient energy amplification at the protected radius, the
terminal event is impossible and only the regional stopping rates remain.
The bound on the number of free links is independent of the full volume. -/
theorem condLaw5_shellGrowth_le_of_terminal_cap
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β)
    (A : Finset (Block d N)) (u : ℝ) (k : ℕ) :
    let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
    let C := 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2 * 3 ^ d
    let r : ℝ := 1 + (6 * C)⁻¹
    (A.card : ℝ) * (2 * (k : ℝ) + 1) ^ d * (8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d) ≤ r ^ k * u →
    ∀ (G : Set (XL d s N (R k) → SU2)), MeasurableSet G →
      condLaw5 β (fun _ => 1)
        ({W | u < ∑ q ∈ A, Tloc q W} ∩ extR (R k) ⁻¹' G) ≤
      (∑ j ∈ Finset.range k,
        ENNReal.ofReal (tailBound d β (r ^ j * u / 6)
          (A.card * (2 * j + 1) ^ d * (d * s ^ d)))) *
        condLaw5 β (fun _ => 1) (extR (R k) ⁻¹' G) := by
  classical
  let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
  let C := 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2 * 3 ^ d
  let r : ℝ := 1 + (6 * C)⁻¹
  change _ → ∀ (G : Set (XL d s N (R k) → SU2)), _
  intro hBudget G hG
  let D := 8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d
  have hCap (W : Link d s N → SU2) : (∑ q ∈ R k, Tloc q W) ≤ r ^ k * u := by
    have hVol : ((R k).card : ℝ) ≤ (A.card : ℝ) * (2 * (k : ℝ) + 1) ^ d := by
      exact_mod_cast card_shellGrowthRegion_le A k
    calc
      (∑ q ∈ R k, Tloc q W) ≤ ∑ _q ∈ R k, D :=
        Finset.sum_le_sum fun q _ => Tloc_le_block_cap q W
      _ = ((R k).card : ℝ) * D := by simp [nsmul_eq_mul]
      _ ≤ (A.card : ℝ) * (2 * (k : ℝ) + 1) ^ d * D :=
        mul_le_mul_of_nonneg_right hVol (by positivity)
      _ ≤ r ^ k * u := hBudget
  have hEmpty : {W : Link d s N → SU2 | r ^ k * u < ∑ q ∈ R k, Tloc q W} = ∅ := by
    ext W
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact not_lt_of_ge (hCap W)
  have h := condLaw5_shellGrowth_le hs hd hβ A u k G hG
  change _ ≤ _ + condLaw5 β (fun _ : Block d N × Fin d => 1)
    ({W | r ^ k * u < ∑ q ∈ R k, Tloc q W} ∩ extR (R k) ⁻¹' G) at h
  rw [hEmpty, Set.empty_inter, measure_empty, add_zero] at h
  refine h.trans (mul_le_mul_left (Finset.sum_le_sum fun j _ => ?_) _)
  apply ENNReal.ofReal_le_ofReal
  unfold tailBound
  have hCount := Nat.mul_le_mul_right (d * s ^ d) (card_shellGrowthRegion_le A j)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_entLink d β) hCount) (Real.exp_nonneg _)

set_option maxHeartbeats 1000000 in
private theorem condLaw5_thermal_shellGrowth_of_rate
    (hs : 2 ≤ s) (hd : 2 ≤ d) (β scale M : ℝ) (hM : 1 ≤ M)
    (hStop : ∀ (T : Finset (Block d N)) (x : ℝ), 0 ≤ x →
      ∀ (G : Set (XL d s N T → SU2)), MeasurableSet G →
      condLaw5 β (fun _ => 1)
        ({W | x < (∑ q ∈ T, Tloc q W) ∧
          regionalThermalShellFactor d s * (∑ b ∈ outerShell T, Tloc b W) ≤ ∑ q ∈ T, Tloc q W} ∩
          extR T ⁻¹' G) ≤
        ENNReal.ofReal (Real.exp (-(2 * (β * x / scale))) * M ^ (T.card * (d * s ^ d))) *
          condLaw5 β (fun _ => 1) (extR T ⁻¹' G))
    (A : Finset (Block d N)) (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
    let F := regionalThermalShellFactor d s
    let r : ℝ := 1 + F⁻¹
    (A.card : ℝ) * (2 * (k : ℝ) + 1) ^ d * (8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d) ≤ r ^ k * u →
    ∀ (G : Set (XL d s N (R k) → SU2)), MeasurableSet G →
      condLaw5 β (fun _ => 1)
        ({W | u < ∑ q ∈ A, Tloc q W} ∩ extR (R k) ⁻¹' G) ≤
      (∑ j ∈ Finset.range k,
        ENNReal.ofReal (Real.exp (-(2 * (β * (r ^ j * u) / scale))) *
          M ^ (A.card * (2 * j + 1) ^ d * (d * s ^ d)))) *
        condLaw5 β (fun _ => 1) (extR (R k) ⁻¹' G) := by
  classical
  let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
  let F := regionalThermalShellFactor d s
  let r : ℝ := 1 + F⁻¹
  change _ → ∀ (G : Set (XL d s N (R k) → SU2)), _
  intro hBudget G hG
  let D := 8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d
  have hCap (W : Link d s N → SU2) : (∑ q ∈ R k, Tloc q W) ≤ r ^ k * u := by
    have hVol : ((R k).card : ℝ) ≤ (A.card : ℝ) * (2 * (k : ℝ) + 1) ^ d := by
      exact_mod_cast card_shellGrowthRegion_le A k
    calc
      (∑ q ∈ R k, Tloc q W) ≤ ∑ _q ∈ R k, D :=
        Finset.sum_le_sum fun q _ => Tloc_le_block_cap q W
      _ = ((R k).card : ℝ) * D := by simp [nsmul_eq_mul]
      _ ≤ (A.card : ℝ) * (2 * (k : ℝ) + 1) ^ d * D :=
        mul_le_mul_of_nonneg_right hVol (by positivity)
      _ ≤ r ^ k * u := hBudget
  have hEmpty : {W : Link d s N → SU2 | r ^ k * u < ∑ q ∈ R k, Tloc q W} = ∅ := by
    ext W
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact not_lt_of_ge (hCap W)
  have hF : 0 < F := by
    have hLen : 0 < regLen d s := by
      unfold regLen
      exact Nat.mul_pos (by omega) (by omega)
    have : 0 < (regLen d s : ℝ) := by exact_mod_cast hLen
    have : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    dsimp only [F, regionalThermalShellFactor]
    positivity
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  let rate (j : ℕ) := ENNReal.ofReal (Real.exp (-(2 * (β * (r ^ j * u) / scale))) *
    M ^ ((R j).card * (d * s ^ d)))
  have h := condLaw5_shellGrowth_of_stopping_bound β A u F hF k rate
    (fun j G hG => hStop (R j) (r ^ j * u)
      (mul_nonneg (pow_nonneg hr _) hu) G hG) G hG
  change _ ≤ _ + condLaw5 β (fun _ : Block d N × Fin d => 1)
    ({W | r ^ k * u < ∑ q ∈ R k, Tloc q W} ∩ extR (R k) ⁻¹' G) at h
  rw [hEmpty, Set.empty_inter, measure_empty, add_zero] at h
  refine h.trans (mul_le_mul_left (Finset.sum_le_sum fun j _ => ?_) _)
  apply ENNReal.ofReal_le_ofReal
  have hCount := Nat.mul_le_mul_right (d * s ^ d) (card_shellGrowthRegion_le A j)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hM hCount) (Real.exp_nonneg _)

set_option maxHeartbeats 1000000 in
/-- The hot-seed probability under any observation beyond the protected
radius has a finite sum of thermal stopping rates. The periodic block
count and the entropy cost are uniform in the full volume. -/
theorem condLaw5_thermal_shellGrowth_le_of_terminal_cap
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    (A : Finset (Block d N)) (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
    let F := regionalThermalShellFactor d s
    let r : ℝ := 1 + F⁻¹
    (A.card : ℝ) * (2 * (k : ℝ) + 1) ^ d * (8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d) ≤ r ^ k * u →
    ∀ (G : Set (XL d s N (R k) → SU2)), MeasurableSet G →
      condLaw5 β (fun _ => 1)
        ({W | u < ∑ q ∈ A, Tloc q W} ∩ extR (R k) ⁻¹' G) ≤
      (∑ j ∈ Finset.range k,
        ENNReal.ofReal (Real.exp (-(β * (r ^ j * u) / 12)) *
          regionalThermalEntropy d s ^ (A.card * (2 * j + 1) ^ d * (d * s ^ d)))) *
        condLaw5 β (fun _ => 1) (extR (R k) ⁻¹' G) := by
  have hExp (x : ℝ) : -(2 * (β * x / 24)) = -(β * x / 12) := by ring
  have h := condLaw5_thermal_shellGrowth_of_rate hs hd β 24
    (regionalThermalEntropy d s) (le_max_left _ _) (fun T x hx G hG => by
      simpa only [hExp] using condLaw5_thermal_hot_region_cheap_shell_le hs hd hβ T hx G hG)
    A u hu k
  simpa only [hExp] using h

/-- The refill-based stopping rates through the same protected collar. -/
theorem condLaw5_directThermal_shellGrowth_le_of_terminal_cap
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    (A : Finset (Block d N)) (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
    let F := regionalThermalShellFactor d s
    let r : ℝ := 1 + F⁻¹
    (A.card : ℝ) * (2 * (k : ℝ) + 1) ^ d * (8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d) ≤ r ^ k * u →
    ∀ (G : Set (XL d s N (R k) → SU2)), MeasurableSet G →
      condLaw5 β (fun _ => 1)
        ({W | u < ∑ q ∈ A, Tloc q W} ∩ extR (R k) ⁻¹' G) ≤
      (∑ j ∈ Finset.range k,
        ENNReal.ofReal (Real.exp (-(2 * β * (r ^ j * u) / 15)) *
          regionalDirectThermalEntropy d s ^ (A.card * (2 * j + 1) ^ d * (d * s ^ d)))) *
        condLaw5 β (fun _ => 1) (extR (R k) ⁻¹' G) := by
  have hExp (x : ℝ) : -(2 * (β * x / 15)) = -(2 * β * x / 15) := by ring
  have h := condLaw5_thermal_shellGrowth_of_rate hs hd β 15
    (regionalDirectThermalEntropy d s) (le_max_left _ _) (fun T x _ G hG => by
      simpa only [hExp] using condLaw5_directThermal_hot_region_cheap_shell_le hs hd hβ T x G hG)
    A u hu k
  simpa only [hExp] using h

private theorem thermal_stopping_sum_le
    (k : ℕ) (x r M : ℝ) (hx : 0 ≤ x) (hr : 1 ≤ r) (hM : 1 ≤ M)
    (n : ℕ → ℕ) (hEntropy : ∀ j < k, (n j : ℝ) * Real.log M ≤ x * r ^ j)
    (hStep : Real.log 2 ≤ x * (r - 1)) :
    (∑ j ∈ Finset.range k, ENNReal.ofReal (Real.exp (-(2 * x * r ^ j)) * M ^ n j)) ≤
      ENNReal.ofReal (2 * Real.exp (-x)) := by
  have hPos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hRate (j : ℕ) (hj : j ∈ Finset.range k) :
      Real.exp (-(2 * x * r ^ j)) * M ^ n j ≤
        Real.exp (-x) * (1 / 2 : ℝ) ^ j := by
    have hPow : 1 + (j : ℝ) * (r - 1) ≤ r ^ j :=
      one_add_mul_sub_le_pow (by linarith) j
    have hP := mul_le_mul_of_nonneg_left hPow hx
    have hS := mul_le_mul_of_nonneg_left hStep (show 0 ≤ (j : ℝ) from Nat.cast_nonneg _)
    have hE := hEntropy j (Finset.mem_range.mp hj)
    have hHalf : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : 0 < (2 : ℝ)), one_div]
    rw [← Real.exp_log hPos, ← Real.exp_nat_mul, ← Real.exp_add, ← hHalf,
      ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hP, hS, hE]
  calc
    _ ≤ ∑ j ∈ Finset.range k, ENNReal.ofReal (Real.exp (-x) * (1 / 2 : ℝ) ^ j) :=
      Finset.sum_le_sum fun j hj => ENNReal.ofReal_le_ofReal (hRate j hj)
    _ = ENNReal.ofReal (Real.exp (-x) * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), Finset.mul_sum]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (sum_geometric_two_le k) (Real.exp_nonneg _))

/-- If the amplified energy dominates the geometric entropy through the
protected radius, the original Wilson law has an exponential hot-seed
bound under each measurable observation beyond that radius. -/
theorem condLaw5_thermal_shellGrowth_le_exponential
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    (A : Finset (Block d N)) (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
    let r : ℝ := 1 + (regionalThermalShellFactor d s)⁻¹
    let M := regionalThermalEntropy d s
    (A.card : ℝ) * (2 * (k : ℝ) + 1) ^ d * (8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d) ≤ r ^ k * u →
    (∀ j < k, (↑(A.card * (2 * j + 1) ^ d * (d * s ^ d)) : ℝ) * Real.log M ≤
      β * u / 24 * r ^ j) →
    Real.log 2 ≤ β * u / 24 * (r - 1) →
    ∀ (G : Set (XL d s N (R k) → SU2)), MeasurableSet G →
      condLaw5 β (fun _ => 1)
        ({W | u < ∑ q ∈ A, Tloc q W} ∩ extR (R k) ⁻¹' G) ≤
      ENNReal.ofReal (2 * Real.exp (-(β * u / 24))) *
        condLaw5 β (fun _ => 1) (extR (R k) ⁻¹' G) := by
  let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
  let r : ℝ := 1 + (regionalThermalShellFactor d s)⁻¹
  let M := regionalThermalEntropy d s
  change _ → _ → _ → ∀ (G : Set (XL d s N (R k) → SU2)), _
  intro hBudget hEntropy hStep G hG
  have hr : 1 ≤ r := by
    dsimp only [r]
    exact le_add_of_nonneg_right (inv_nonneg.mpr (by unfold regionalThermalShellFactor; positivity))
  have hM : 1 ≤ M := le_max_left _ _
  have hx : 0 ≤ β * u / 24 := div_nonneg (mul_nonneg (zero_le_one.trans hβ) hu) (by norm_num)
  have h := condLaw5_thermal_shellGrowth_le_of_terminal_cap hs hd hβ A u hu k hBudget G hG
  refine h.trans (mul_le_mul_left ?_ _)
  have hSum := thermal_stopping_sum_le k (β * u / 24) r M hx hr hM
    (fun j => A.card * (2 * j + 1) ^ d * (d * s ^ d)) hEntropy hStep
  change (∑ j ∈ Finset.range k,
    ENNReal.ofReal (Real.exp (-(β * (r ^ j * u) / 12)) *
      M ^ (A.card * (2 * j + 1) ^ d * (d * s ^ d)))) ≤ _
  simp_rw [show ∀ j : ℕ, -(β * (r ^ j * u) / 12) = -(2 * (β * u / 24) * r ^ j) by
    intro j; ring]
  exact hSum

/-- A closed exponential bound from the refill-based finite-collar rates. -/
theorem condLaw5_directThermal_shellGrowth_le_exponential
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    (A : Finset (Block d N)) (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
    let r : ℝ := 1 + (regionalThermalShellFactor d s)⁻¹
    let M := regionalDirectThermalEntropy d s
    (A.card : ℝ) * (2 * (k : ℝ) + 1) ^ d * (8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d) ≤ r ^ k * u →
    (∀ j < k, (↑(A.card * (2 * j + 1) ^ d * (d * s ^ d)) : ℝ) * Real.log M ≤
      β * u / 15 * r ^ j) →
    Real.log 2 ≤ β * u / 15 * (r - 1) →
    ∀ (G : Set (XL d s N (R k) → SU2)), MeasurableSet G →
      condLaw5 β (fun _ => 1)
        ({W | u < ∑ q ∈ A, Tloc q W} ∩ extR (R k) ⁻¹' G) ≤
      ENNReal.ofReal (2 * Real.exp (-(β * u / 15))) *
        condLaw5 β (fun _ => 1) (extR (R k) ⁻¹' G) := by
  let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
  let r : ℝ := 1 + (regionalThermalShellFactor d s)⁻¹
  let M := regionalDirectThermalEntropy d s
  change _ → _ → _ → ∀ (G : Set (XL d s N (R k) → SU2)), _
  intro hBudget hEntropy hStep G hG
  have hr : 1 ≤ r := by
    dsimp only [r]
    exact le_add_of_nonneg_right (inv_nonneg.mpr (by unfold regionalThermalShellFactor; positivity))
  have hM : 1 ≤ M := le_max_left _ _
  have hx : 0 ≤ β * u / 15 := div_nonneg (mul_nonneg (zero_le_one.trans hβ) hu) (by norm_num)
  have h := condLaw5_directThermal_shellGrowth_le_of_terminal_cap hs hd hβ A u hu k hBudget G hG
  refine h.trans (mul_le_mul_left ?_ _)
  have hSum := thermal_stopping_sum_le k (β * u / 15) r M hx hr hM
    (fun j => A.card * (2 * j + 1) ^ d * (d * s ^ d)) hEntropy hStep
  change (∑ j ∈ Finset.range k,
    ENNReal.ofReal (Real.exp (-(2 * β * (r ^ j * u) / 15)) *
      M ^ (A.card * (2 * j + 1) ^ d * (d * s ^ d)))) ≤ _
  simp_rw [show ∀ j : ℕ, -(2 * β * (r ^ j * u) / 15) = -(2 * (β * u / 15) * r ^ j) by
    intro j; ring]
  exact hSum

section ThermalThreshold

open scoped Topology

private theorem tending_collar_ratio (d : ℕ) {r : ℝ} (hr : 1 < r) :
    Filter.Tendsto (fun j : ℕ => (2 * (j : ℝ) + 1) ^ d / r ^ j)
      Filter.atTop (nhds 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d hr).comp (Filter.tendsto_add_atTop_nat 1)
  have hBound : Filter.Tendsto
      (fun j : ℕ => (2 : ℝ) ^ d * r * (((j + 1 : ℕ) : ℝ) ^ d / r ^ (j + 1)))
      Filter.atTop (nhds 0) := by
    simpa using h.const_mul ((2 : ℝ) ^ d * r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound
    (fun _ => by positivity) fun j => ?_
  have hrp : 0 < r := zero_lt_one.trans hr
  rw [pow_succ]
  have hDen : (2 : ℝ) ^ d * r * (((j + 1 : ℕ) : ℝ) ^ d / (r ^ j * r)) =
      (2 * ((j + 1 : ℕ) : ℝ)) ^ d / r ^ j := by
    rw [mul_pow]
    field_simp
  rw [hDen]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hrp.le _)
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith

set_option maxHeartbeats 1000000 in
omit [NeZero s] in
private theorem exists_thermal_radius_parameters_for_rate
    (hs : 2 ≤ s) (hd : 2 ≤ d) (r : ℝ) (hr : 1 < r) :
    ∃ K > (0 : ℝ), ∀ {θ : ℝ}, 0 < θ →
      ∃ k : ℕ, ∀ {β : ℝ}, 1 ≤ β → K ≤ β * θ → ∀ m₀ : ℕ, 0 < m₀ →
        let u := (m₀ : ℝ) * θ
        let M := regionalThermalEntropy d s;
        (m₀ : ℝ) * (2 * (k : ℝ) + 1) ^ d * (8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d) ≤ r ^ k * u ∧
        (∀ j < k, (↑(m₀ * (2 * j + 1) ^ d * (d * s ^ d)) : ℝ) * Real.log M ≤
          β * u / 24 * r ^ j) ∧
        Real.log 2 ≤ β * u / 24 * (r - 1) := by
  let M := regionalThermalEntropy d s
  let D := 8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d
  have hsR : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hrp : 0 < r := zero_lt_one.trans hr
  have hM : 1 ≤ M := le_max_left _ _
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hConv := tending_collar_ratio d hr
  obtain ⟨S, hS⟩ := hConv.bddAbove_range
  let E := (d : ℝ) * (s : ℝ) ^ d * Real.log M
  have hEnonneg : 0 ≤ E := by dsimp only [E]; positivity
  let K₀ := max 1 (max (S * E) (Real.log 2 / (r - 1)))
  have hK₀ : 1 ≤ K₀ := le_max_left _ _
  refine ⟨24 * K₀, by linarith, ?_⟩
  intro θ hθ
  have hEvent : ∀ᶠ j : ℕ in Filter.atTop, (2 * (j : ℝ) + 1) ^ d / r ^ j < θ / D :=
    hConv.eventually (Iio_mem_nhds (div_pos hθ hD))
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hEvent
  refine ⟨k, ?_⟩
  intro β hβ hCut
  have hCut' : K₀ ≤ β * θ / 24 := by linarith only [hCut]
  have hKEn : S * E ≤ β * θ / 24 := (le_max_left _ _).trans ((le_max_right _ _).trans hCut')
  have hKStep : Real.log 2 / (r - 1) ≤ β * θ / 24 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hCut')
  intro m₀ hm₀
  let m : ℝ := m₀
  let u := m * θ
  have hm : 1 ≤ m := by
    change (1 : ℝ) ≤ (m₀ : ℝ)
    exact_mod_cast Nat.succ_le_of_lt hm₀
  have hmp : 0 ≤ m := zero_le_one.trans hm
  have hu : 0 ≤ u := mul_nonneg hmp hθ.le
  have hBudget : m * (2 * (k : ℝ) + 1) ^ d * D ≤ r ^ k * u := by
    have h := (div_lt_iff₀ (pow_pos hrp _)).mp (hk k le_rfl)
    have h' := mul_le_mul_of_nonneg_right h.le hD.le
    have hCancel : θ / D * r ^ k * D = θ * r ^ k := by field_simp
    rw [hCancel] at h'
    have h'' := mul_le_mul_of_nonneg_left h' hmp
    dsimp only [u]
    linarith only [h'']
  have hEntropy (j : ℕ) (_ : j < k) :
      (↑(m₀ * (2 * j + 1) ^ d * (d * s ^ d)) : ℝ) * Real.log M ≤ β * u / 24 * r ^ j := by
    have hPoly : (2 * (j : ℝ) + 1) ^ d ≤ S * r ^ j :=
      (div_le_iff₀ (pow_pos hrp _)).mp (hS (Set.mem_range_self j))
    have h₁ : (2 * (j : ℝ) + 1) ^ d * E ≤ (β * θ / 24) * r ^ j := calc
      _ ≤ (S * r ^ j) * E := mul_le_mul_of_nonneg_right hPoly hEnonneg
      _ = (S * E) * r ^ j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKEn (pow_nonneg hrp.le _)
    have h₂ := mul_le_mul_of_nonneg_left h₁ hmp
    push_cast
    dsimp only [E] at h₂
    dsimp only [m, u] at h₂ ⊢
    linarith only [h₂]
  have hStep : Real.log 2 ≤ β * u / 24 * (r - 1) := by
    have hθβ : 0 ≤ β * θ / 24 := by positivity [zero_le_one.trans hβ, hθ.le]
    have hMul := mul_le_mul_of_nonneg_right hm hθβ
    have hSlope := (div_le_iff₀ (sub_pos.mpr hr)).mp hKStep
    have hScaled := mul_le_mul_of_nonneg_right hMul (sub_nonneg.mpr hr.le)
    dsimp only [u]
    linarith only [hSlope, hScaled]
  exact ⟨hBudget, hEntropy, hStep⟩

set_option maxHeartbeats 1000000 in
omit [NeZero s] in
private theorem exists_thermal_radius_parameters (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∀ {θ : ℝ}, 0 < θ →
      ∃ k : ℕ, ∀ {β : ℝ}, 1 ≤ β → K ≤ β * θ → ∀ m₀ : ℕ, 0 < m₀ →
        let u := (m₀ : ℝ) * θ
        let r : ℝ := 1 + (regionalThermalShellFactor d s)⁻¹
        let M := regionalThermalEntropy d s
        (m₀ : ℝ) * (2 * (k : ℝ) + 1) ^ d * (8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d) ≤ r ^ k * u ∧
        (∀ j < k, (↑(m₀ * (2 * j + 1) ^ d * (d * s ^ d)) : ℝ) * Real.log M ≤
          β * u / 24 * r ^ j) ∧
        Real.log 2 ≤ β * u / 24 * (r - 1) := by
  let F := regionalThermalShellFactor d s
  have hLen : 0 < regLen d s := by unfold regLen; exact Nat.mul_pos (by omega) (by omega)
  have hLenR : 0 < (regLen d s : ℝ) := by exact_mod_cast hLen
  have hsR : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hF : 0 < F := by dsimp only [F, regionalThermalShellFactor]; positivity
  exact exists_thermal_radius_parameters_for_rate hs hd (1 + F⁻¹)
    (lt_add_of_pos_right _ (inv_pos.mpr hF))

set_option maxHeartbeats 1000000 in
/-- For each dimension and block width, a fixed thermal threshold
suffices for exponential suppression of any prescribed nonempty set of
hot blocks. The required protected radius is uniform in the torus and in
the number and shape of the prescribed blocks. -/
theorem exists_thermal_hot_blocks_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∀ {β θ : ℝ}, 1 ≤ β → 0 < θ → K ≤ β * θ →
      ∃ k : ℕ, ∀ (A : Finset (Block d N)), A.Nonempty →
        let R := (fun S => S ∪ outerShell S)^[k] A
        ∀ (G : Set (XL d s N R → SU2)), MeasurableSet G →
          condLaw5 β (fun _ => 1)
            ({W | ∀ q ∈ A, θ < Tloc q W} ∩ extR R ⁻¹' G) ≤
          ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / 24))) *
            condLaw5 β (fun _ => 1) (extR R ⁻¹' G) := by
  obtain ⟨K, hK, hParams⟩ := exists_thermal_radius_parameters hs hd
  refine ⟨K, hK, ?_⟩
  intro β θ hβ hθ hCut
  obtain ⟨k, hk⟩ := hParams hθ
  refine ⟨k, ?_⟩
  intro A hA
  let R := (fun S => S ∪ outerShell S)^[k] A
  change ∀ (G : Set (XL d s N R → SU2)), _
  intro G hG
  let m : ℝ := A.card
  let u := m * θ
  have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) hθ.le
  obtain ⟨hBudget, hEntropy, hStep⟩ := hk hβ hCut A.card hA.card_pos
  have hSubset : {W : Link d s N → SU2 | ∀ q ∈ A, θ < Tloc q W} ∩ extR R ⁻¹' G ⊆
      {W | u < ∑ q ∈ A, Tloc q W} ∩ extR R ⁻¹' G := by
    intro W hW
    have hSum := Finset.sum_lt_sum_of_nonempty hA (fun q hq => hW.1 q hq)
    have hsum : u < ∑ q ∈ A, Tloc q W := by
      simpa only [u, m, Finset.sum_const, nsmul_eq_mul] using hSum
    exact ⟨hsum, hW.2⟩
  exact (measure_mono hSubset).trans
    (condLaw5_thermal_shellGrowth_le_exponential hs hd hβ A u hu k hBudget hEntropy hStep G hG)

/-- Prescribed hot link blocks have the same thermal suppression under
the exact Wilson law, with arbitrary observations beyond the protected
radius. The threshold applies to any link based in each prescribed block. -/
theorem exists_thermal_hot_link_blocks_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∀ {β θ : ℝ}, 1 ≤ β → 0 < θ → K ≤ β * θ →
      ∃ k : ℕ, ∀ (A : Finset (Block d N)), A.Nonempty →
        let R := (fun S => S ∪ outerShell S)^[k] A
        ∀ (G : Set (XL d s N R → SU2)), MeasurableSet G →
          condLaw5 β (fun _ => 1)
            ({W | ∀ q ∈ A, ∃ l : Link d s N, blk l.1 = q ∧
              ((regLen d s : ℝ) * s) * Real.sqrt (2 * θ) < qd (W l) SU2.one} ∩ extR R ⁻¹' G) ≤
          ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / 24))) *
            condLaw5 β (fun _ => 1) (extR R ⁻¹' G) := by
  obtain ⟨K, hK, hBlocks⟩ := exists_thermal_hot_blocks_le (N := N) hs hd
  refine ⟨K, hK, ?_⟩
  intro β θ hβ hθ hCut
  obtain ⟨k, hk⟩ := hBlocks hβ hθ hCut
  refine ⟨k, ?_⟩
  intro A hA
  let R := (fun S => S ∪ outerShell S)^[k] A
  change ∀ (G : Set (XL d s N R → SU2)), _
  intro G hG
  refine le_trans ?_ (hk A hA G hG)
  apply measure_mono_ae
  filter_upwards [ae_gauge (d := d) (s := s) (N := N) β] with W hPinned hW
  refine ⟨fun q hq => ?_, hW.2⟩
  obtain ⟨l, hl, hHot⟩ := hW.1 q hq
  by_contra! hCold
  have h := qd_pinned_link_le_owner_action W hPinned.1 hPinned.2 l
  rw [hl] at h
  have hScale : (regLen d s : ℝ) * s * Real.sqrt (2 * Tloc q W) ≤
      (regLen d s : ℝ) * s * Real.sqrt (2 * θ) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hCold])) (by positivity)
  exact (not_lt_of_ge (h.trans hScale)) hHot

/-- A prescribed set of hot blocks may be witnessed by either member of
a coupling. The marginal exponential estimate suffices without an
independence assumption. -/
private theorem measure_two_copies_hot_le_of_marginal_bounds
    {X I : Type*} [MeasurableSpace X]
    (μ₁ μ₂ : Measure X) (γ : Measure (X × X)) (h₁ : γ.map Prod.fst = μ₁) (h₂ : γ.map Prod.snd = μ₂)
    (H : I → Set X) (hH : ∀ i, MeasurableSet (H i))
    (A : Finset I) (hA : A.Nonempty) (c : ℝ) (hc : 0 ≤ c)
    (hTail₁ : ∀ B : Finset I, B ⊆ A → B.Nonempty →
      μ₁ (⋂ i ∈ B, H i) ≤ ENNReal.ofReal (2 * Real.exp (-(c * (B.card : ℝ)))))
    (hTail₂ : ∀ B : Finset I, B ⊆ A → B.Nonempty →
      μ₂ (⋂ i ∈ B, H i) ≤ ENNReal.ofReal (2 * Real.exp (-(c * (B.card : ℝ))))) :
    γ {z | ∀ i ∈ A, z.1 ∈ H i ∨ z.2 ∈ H i} ≤
      (2 : ℝ≥0∞) ^ A.card * ENNReal.ofReal (2 * Real.exp (-(c * (A.card : ℝ) / 2))) := by
  classical
  let hot (B : Finset I) := ⋂ i ∈ B, H i
  let split (B : Finset I) := Prod.fst ⁻¹' hot B ∩ Prod.snd ⁻¹' hot (A \ B)
  let rate := ENNReal.ofReal (2 * Real.exp (-(c * (A.card : ℝ) / 2)))
  have hMeas (B : Finset I) : MeasurableSet (hot B) :=
    Finset.measurableSet_biInter _ fun i _ => hH i
  have hBound (μ : Measure X) (hTail : ∀ B : Finset I, B ⊆ A → B.Nonempty →
      μ (hot B) ≤ ENNReal.ofReal (2 * Real.exp (-(c * (B.card : ℝ)))))
      (B : Finset I) (hBA : B ⊆ A) (hB : A.card ≤ 2 * B.card) : μ (hot B) ≤ rate := by
    have hNonempty : B.Nonempty := Finset.card_pos.mp (by have := hA.card_pos; omega)
    apply (hTail B hBA hNonempty).trans
    apply ENNReal.ofReal_le_ofReal
    rw [mul_le_mul_iff_right₀ (by norm_num : 0 < (2 : ℝ))]
    apply Real.exp_le_exp.mpr
    have h : (A.card : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast hB
    have := mul_le_mul_of_nonneg_left h hc
    linarith
  have hSplit (B : Finset I) (hB : B ∈ A.powerset) : γ (split B) ≤ rate := by
    have hCard := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hB)
    by_cases h : A.card ≤ 2 * B.card
    · refine (measure_mono (show split B ⊆ Prod.fst ⁻¹' hot B from Set.inter_subset_left)).trans ?_
      rw [← Measure.map_apply measurable_fst (hMeas B), h₁]
      exact hBound μ₁ hTail₁ B (Finset.mem_powerset.mp hB) h
    · have h' : A.card ≤ 2 * (A \ B).card := by omega
      refine (measure_mono (show split B ⊆ Prod.snd ⁻¹' hot (A \ B) from Set.inter_subset_right)).trans ?_
      rw [← Measure.map_apply measurable_snd (hMeas (A \ B)), h₂]
      exact hBound μ₂ hTail₂ (A \ B) Finset.sdiff_subset h'
  have hCover : {z : X × X | ∀ i ∈ A, z.1 ∈ H i ∨ z.2 ∈ H i} ⊆
      ⋃ B ∈ A.powerset, split B := by
    intro z hz
    let B := A.filter (fun i => z.1 ∈ H i)
    have hB : B ∈ A.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    refine Set.mem_biUnion hB ⟨?_, ?_⟩
    · exact Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun hi => (Finset.mem_filter.mp hi).2
    · refine Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun hi => ?_
      obtain ⟨hiA, hiB⟩ := Finset.mem_sdiff.mp hi
      exact (hz i hiA).resolve_left fun h => hiB (Finset.mem_filter.mpr ⟨hiA, h⟩)
  calc
    _ ≤ γ (⋃ B ∈ A.powerset, split B) := measure_mono hCover
    _ ≤ ∑ B ∈ A.powerset, γ (split B) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _B ∈ A.powerset, rate := Finset.sum_le_sum hSplit
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]

/-- Cover the two-copy witness by subsets of exactly half the prescribed
size rounded up in a single copy, instead of all assignments of witnesses. -/
private theorem measure_two_copies_hot_le_of_majority_cover
    {X I : Type*} [MeasurableSpace X]
    (μ₁ μ₂ : Measure X) (γ : Measure (X × X)) (h₁ : γ.map Prod.fst = μ₁) (h₂ : γ.map Prod.snd = μ₂)
    (H : I → Set X) (hH : ∀ i, MeasurableSet (H i))
    (A : Finset I) (hA : A.Nonempty) (c : ℝ)
    (hTail₁ : ∀ B : Finset I, B ⊆ A → B.Nonempty →
      μ₁ (⋂ i ∈ B, H i) ≤ ENNReal.ofReal (2 * Real.exp (-(c * (B.card : ℝ)))))
    (hTail₂ : ∀ B : Finset I, B ⊆ A → B.Nonempty →
      μ₂ (⋂ i ∈ B, H i) ≤ ENNReal.ofReal (2 * Real.exp (-(c * (B.card : ℝ))))) :
    let r := (A.card + 1) / 2
    γ {z | ∀ i ∈ A, z.1 ∈ H i ∨ z.2 ∈ H i} ≤
      2 * (A.card.choose r : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(c * (r : ℝ)))) := by
  classical
  dsimp only
  let r := (A.card + 1) / 2
  let hot (B : Finset I) := ⋂ i ∈ B, H i
  let side (f : X × X → X) := ⋃ B ∈ A.powersetCard r, f ⁻¹' hot B
  let rate := ENNReal.ofReal (2 * Real.exp (-(c * (r : ℝ))))
  have hr : 0 < r := by have := hA.card_pos; dsimp [r]; omega
  have hMeas (B : Finset I) : MeasurableSet (hot B) :=
    Finset.measurableSet_biInter _ fun i _ => hH i
  have hSide (f : X × X → X) (hf : Measurable f) (μ : Measure X) (hMap : γ.map f = μ)
      (hTail : ∀ B : Finset I, B ⊆ A → B.Nonempty →
        μ (hot B) ≤ ENNReal.ofReal (2 * Real.exp (-(c * (B.card : ℝ))))) :
      γ (side f) ≤ (A.card.choose r : ℝ≥0∞) * rate := by
    calc
      _ ≤ ∑ B ∈ A.powersetCard r, γ (f ⁻¹' hot B) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _B ∈ A.powersetCard r, rate := by
        apply Finset.sum_le_sum
        intro B hB
        obtain ⟨hBA, hCard⟩ := Finset.mem_powersetCard.mp hB
        rw [← Measure.map_apply hf (hMeas B), hMap]
        simpa only [hCard, rate] using hTail B hBA (Finset.card_pos.mp (by simpa only [hCard] using hr))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  have hCover : {z : X × X | ∀ i ∈ A, z.1 ∈ H i ∨ z.2 ∈ H i} ⊆
      side Prod.fst ∪ side Prod.snd := by
    intro z hz
    let B := A.filter (fun i => z.1 ∈ H i)
    have hBA : B ⊆ A := Finset.filter_subset _ _
    by_cases hB : r ≤ B.card
    · obtain ⟨D, hDB, hCard⟩ := Finset.exists_subset_card_eq hB
      refine Or.inl (Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨hDB.trans hBA, hCard⟩) ?_)
      exact Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun hi => (Finset.mem_filter.mp (hDB hi)).2
    · have hCard := Finset.card_sdiff_add_card_eq_card hBA
      have hr' : r ≤ (A \ B).card := by dsimp only [r] at hB ⊢; omega
      obtain ⟨D, hDB, hCardD⟩ := Finset.exists_subset_card_eq hr'
      refine Or.inr (Set.mem_biUnion
        (Finset.mem_powersetCard.mpr ⟨hDB.trans Finset.sdiff_subset, hCardD⟩) ?_)
      refine Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun hi => ?_
      obtain ⟨hiA, hiB⟩ := Finset.mem_sdiff.mp (hDB hi)
      exact (hz i hiA).resolve_left fun h => hiB (Finset.mem_filter.mpr ⟨hiA, h⟩)
  calc
    _ ≤ γ (side Prod.fst ∪ side Prod.snd) := measure_mono hCover
    _ ≤ γ (side Prod.fst) + γ (side Prod.snd) := measure_union_le _ _
    _ ≤ (A.card.choose r : ℝ≥0∞) * rate + (A.card.choose r : ℝ≥0∞) * rate :=
      add_le_add (hSide Prod.fst measurable_fst μ₁ h₁ hTail₁)
        (hSide Prod.snd measurable_snd μ₂ h₂ hTail₂)
    _ = _ := by rw [← two_mul, ← mul_assoc]

/-- A prescribed set of hot blocks may be witnessed by either member of
a coupling. The marginal exponential estimate suffices without an
independence assumption. -/
private theorem measure_two_copies_hot_le
    {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) (γ : Measure (X × X)) (h₁ : γ.map Prod.fst = μ) (h₂ : γ.map Prod.snd = μ)
    (H : I → Set X) (hH : ∀ i, MeasurableSet (H i))
    (A : Finset I) (hA : A.Nonempty) (c : ℝ) (hc : 0 ≤ c)
    (hTail : ∀ B : Finset I, B.Nonempty →
      μ (⋂ i ∈ B, H i) ≤ ENNReal.ofReal (2 * Real.exp (-(c * (B.card : ℝ))))) :
    γ {z | ∀ i ∈ A, z.1 ∈ H i ∨ z.2 ∈ H i} ≤
      (2 : ℝ≥0∞) ^ A.card * ENNReal.ofReal (2 * Real.exp (-(c * (A.card : ℝ) / 2))) :=
  measure_two_copies_hot_le_of_marginal_bounds μ μ γ h₁ h₂ H hH A hA c hc
    (fun B _ hB => hTail B hB) (fun B _ hB => hTail B hB)

/-- In any coupling of two exact identity-coarse Wilson fields, a
prescribed set of hot-link blocks may be witnessed by either copy.
The bound is uniform in the volume and the coupling. -/
theorem exists_thermal_two_copy_hot_link_blocks_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∀ {β θ : ℝ}, 1 ≤ β → 0 < θ → K ≤ β * θ →
      let μ := condLaw5 (d := d) (s := s) (N := N) β (fun _ => 1)
      ∀ (γ : Measure ((Link d s N → SU2) × (Link d s N → SU2))),
        γ.map Prod.fst = μ → γ.map Prod.snd = μ →
        ∀ (A : Finset (Block d N)), A.Nonempty →
          let H (q : Block d N) :=
            {W : Link d s N → SU2 | ∃ l : Link d s N, blk l.1 = q ∧
              ((regLen d s : ℝ) * s) * Real.sqrt (2 * θ) < qd (W l) SU2.one}
          γ {z | ∀ q ∈ A, z.1 ∈ H q ∨ z.2 ∈ H q} ≤
            (2 : ℝ≥0∞) ^ A.card * ENNReal.ofReal (2 * Real.exp (-(β * θ * (A.card : ℝ) / 48))) := by
  classical
  obtain ⟨K, hK, hLinks⟩ := exists_thermal_hot_link_blocks_le (N := N) hs hd
  refine ⟨K, hK, ?_⟩
  intro β θ hβ hθ hCut
  obtain ⟨k, hk⟩ := hLinks hβ hθ hCut
  let μ := condLaw5 (d := d) (s := s) (N := N) β (fun _ => 1)
  change ∀ (γ : Measure ((Link d s N → SU2) × (Link d s N → SU2))), _
  intro γ h₁ h₂ A hA
  let p : ℝ := ((regLen d s : ℝ) * s) * Real.sqrt (2 * θ)
  let H (q : Block d N) := {W : Link d s N → SU2 |
    ∃ l : Link d s N, blk l.1 = q ∧ p < qd (W l) SU2.one}
  change γ {z | ∀ q ∈ A, z.1 ∈ H q ∨ z.2 ∈ H q} ≤ _
  have hH (q : Block d N) : MeasurableSet (H q) := by
    rw [show H q = ⋃ l ∈ (Finset.univ : Finset (Link d s N)).filter (fun l => blk l.1 = q),
        {W | p < qd (W l) SU2.one} by ext W; simp [H]]
    refine Finset.measurableSet_biUnion _ fun l _ => measurableSet_lt measurable_const ?_
    simp_rw [show ∀ u : SU2, qd u SU2.one = Real.sqrt (chord u) from fun u =>
      (Real.sqrt_sq (qd_nonneg _ _)).symm.trans (congrArg Real.sqrt (qd_one_sq u))]
    refine Real.continuous_sqrt.measurable.comp ?_
    exact measurable_const.mul (measurable_const.sub (SU2.measurable_a0.comp (measurable_pi_apply l)))
  have hMarginal (B : Finset (Block d N)) (hB : B.Nonempty) :
      μ (⋂ q ∈ B, H q) ≤ ENNReal.ofReal (2 * Real.exp (-(β * ((B.card : ℝ) * θ) / 24))) := by
    have h := hk B hB Set.univ MeasurableSet.univ
    simp only [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at h
    rw [show (⋂ q ∈ B, H q) = {W | ∀ q ∈ B, ∃ l : Link d s N,
      blk l.1 = q ∧ p < qd (W l) SU2.one} by ext W; simp [H]]
    exact h
  have hc : 0 ≤ β * θ / 24 := by positivity [zero_le_one.trans hβ, hθ.le]
  have h := measure_two_copies_hot_le μ γ h₁ h₂ H hH A hA (β * θ / 24) hc
    (fun B hB => by
      rw [show -(β * θ / 24 * (B.card : ℝ)) = -(β * ((B.card : ℝ) * θ) / 24) by ring]
      exact hMarginal B hB)
  rw [show -(β * θ * (A.card : ℝ) / 48) = -(β * θ / 24 * (A.card : ℝ) / 2) by ring]
  exact h

/-- The direct-coercivity entropy factor never exceeds the original one:
it uses `B` in place of `2 * B` under the same monotone formula. -/
private theorem regionalDirectThermalEntropy_le (d s : ℕ) :
    regionalDirectThermalEntropy d s ≤ regionalThermalEntropy d s := by
  unfold regionalDirectThermalEntropy regionalThermalEntropy
  have hB : 0 ≤ 6 * (d : ℝ) * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2 := by positivity
  have hPow := Real.rpow_le_rpow hB (le_mul_of_one_le_left hB (by norm_num : (1 : ℝ) ≤ 2))
    (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hGamma : 0 ≤ Real.Gamma (3 / 2) := (Real.Gamma_pos_of_pos (by norm_num)).le
  apply max_le_max le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow hGamma) (by positivity)

set_option maxHeartbeats 1000000 in
/-- Any thermal rate `scale ≤ 24` and per-link entropy `M` no larger than
the original one inherit the protected radius parameters of
`exists_thermal_radius_parameters_for_rate`. A contour bound at that rate
then suppresses prescribed hot blocks uniformly in the torus. -/
private theorem exists_thermal_hot_blocks_uniform_of_rate
    (hs : 2 ≤ s) (hd : 2 ≤ d) (scale M : ℝ) (hScale : 0 < scale) (hScale24 : scale ≤ 24)
    (hM : 0 < M) (hMle : M ≤ regionalThermalEntropy d s)
    (hContour : ∀ (volume : ℕ) [NeZero volume] {β : ℝ}, 1 ≤ β →
    ∀ (A : Finset (Block d volume)) (u : ℝ) (_ : 0 ≤ u) (k : ℕ),
    let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
    let r : ℝ := 1 + (regionalThermalShellFactor d s)⁻¹
    (A.card : ℝ) * (2 * (k : ℝ) + 1) ^ d * (8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d) ≤ r ^ k * u →
    (∀ j < k, (↑(A.card * (2 * j + 1) ^ d * (d * s ^ d)) : ℝ) * Real.log M ≤
      β * u / scale * r ^ j) →
    Real.log 2 ≤ β * u / scale * (r - 1) →
    ∀ (G : Set (XL d s volume (R k) → SU2)), MeasurableSet G →
      condLaw5 β (fun _ => 1)
        ({W | u < ∑ q ∈ A, Tloc q W} ∩ extR (R k) ⁻¹' G) ≤
      ENNReal.ofReal (2 * Real.exp (-(β * u / scale))) *
        condLaw5 β (fun _ => 1) (extR (R k) ⁻¹' G)) :
    ∃ K > (0 : ℝ), ∀ {θ : ℝ}, 0 < θ →
      ∃ k : ℕ, ∀ {β : ℝ}, 1 ≤ β → K ≤ β * θ →
        ∀ (volume : ℕ) [NeZero volume] (A : Finset (Block d volume)), A.Nonempty →
        let R := (fun S => S ∪ outerShell S)^[k] A
        ∀ (G : Set (XL d s volume R → SU2)), MeasurableSet G →
          condLaw5 β (fun _ => 1)
            ({W | ∀ q ∈ A, θ < Tloc q W} ∩ extR R ⁻¹' G) ≤
          ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / scale))) *
            condLaw5 β (fun _ => 1) (extR R ⁻¹' G) := by
  let F := regionalThermalShellFactor d s
  let r : ℝ := 1 + F⁻¹
  have hLen : 0 < regLen d s := by unfold regLen; exact Nat.mul_pos (by omega) (by omega)
  have hLenR : 0 < (regLen d s : ℝ) := by exact_mod_cast hLen
  have hsR : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hF : 0 < F := by dsimp only [F, regionalThermalShellFactor]; positivity
  have hr : 1 < r := lt_add_of_pos_right _ (inv_pos.mpr hF)
  have hrp : 0 < r := zero_lt_one.trans hr
  have hLogM : Real.log M ≤ Real.log (regionalThermalEntropy d s) := Real.log_le_log hM hMle
  obtain ⟨K, hK, hParams⟩ := exists_thermal_radius_parameters_for_rate hs hd r hr
  refine ⟨K, hK, ?_⟩
  intro θ hθ
  obtain ⟨k, hk⟩ := hParams hθ
  refine ⟨k, ?_⟩
  intro β hβ hCut volume _ A hA
  let R := (fun S => S ∪ outerShell S)^[k] A
  change ∀ (G : Set (XL d s volume R → SU2)), _
  intro G hG
  let m : ℝ := A.card
  let u := m * θ
  have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) hθ.le
  obtain ⟨hBudget, hEntropy24, hStep24⟩ := hk hβ hCut A.card hA.card_pos
  have hRate : β * u / 24 ≤ β * u / scale :=
    div_le_div_of_nonneg_left (mul_nonneg (zero_le_one.trans hβ) hu) hScale hScale24
  have hEntropy (j : ℕ) (hj : j < k) :
      (↑(A.card * (2 * j + 1) ^ d * (d * s ^ d)) : ℝ) * Real.log M ≤
        β * u / scale * r ^ j :=
    (mul_le_mul_of_nonneg_left hLogM (Nat.cast_nonneg _)).trans
      ((hEntropy24 j hj).trans (mul_le_mul_of_nonneg_right hRate (pow_nonneg hrp.le _)))
  have hStep : Real.log 2 ≤ β * u / scale * (r - 1) :=
    hStep24.trans (mul_le_mul_of_nonneg_right hRate (sub_nonneg.mpr hr.le))
  have hSubset : {W : Link d s volume → SU2 | ∀ q ∈ A, θ < Tloc q W} ∩ extR R ⁻¹' G ⊆
      {W | u < ∑ q ∈ A, Tloc q W} ∩ extR R ⁻¹' G := by
    intro W hW
    have hSum := Finset.sum_lt_sum_of_nonempty hA (fun q hq => hW.1 q hq)
    have hsum : u < ∑ q ∈ A, Tloc q W := by
      simpa only [u, m, Finset.sum_const, nsmul_eq_mul] using hSum
    exact ⟨hsum, hW.2⟩
  exact (measure_mono hSubset).trans
    (hContour volume hβ A u hu k hBudget hEntropy hStep G hG)

set_option maxHeartbeats 1000000 in
/-- The refill-based finite-collar rate `15` gives exponential suppression
of prescribed hot blocks, with the threshold and protected radius uniform
in the torus and in the number and shape of the prescribed blocks. -/
theorem exists_directThermal_hot_blocks_uniform_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∀ {θ : ℝ}, 0 < θ →
      ∃ k : ℕ, ∀ {β : ℝ}, 1 ≤ β → K ≤ β * θ →
        ∀ (volume : ℕ) [NeZero volume] (A : Finset (Block d volume)), A.Nonempty →
        let R := (fun S => S ∪ outerShell S)^[k] A
        ∀ (G : Set (XL d s volume R → SU2)), MeasurableSet G →
          condLaw5 β (fun _ => 1)
            ({W | ∀ q ∈ A, θ < Tloc q W} ∩ extR R ⁻¹' G) ≤
          ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / 15))) *
            condLaw5 β (fun _ => 1) (extR R ⁻¹' G) := by
  apply exists_thermal_hot_blocks_uniform_of_rate hs hd 15 (regionalDirectThermalEntropy d s)
    (by norm_num) (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
    (regionalDirectThermalEntropy_le d s)
  intro volume _ β hβ A u hu k
  exact condLaw5_directThermal_shellGrowth_le_exponential hs hd hβ A u hu k

/-- Hot-block suppression at any rate transfers to the event that some
link based in each prescribed block is far from the identity. -/
private theorem exists_thermal_hot_link_blocks_uniform_of_rate
    (scale : ℝ) (hBlockBound :
    ∃ K > (0 : ℝ), ∀ {θ : ℝ}, 0 < θ →
      ∃ k : ℕ, ∀ {β : ℝ}, 1 ≤ β → K ≤ β * θ →
        ∀ (volume : ℕ) [NeZero volume] (A : Finset (Block d volume)), A.Nonempty →
        let R := (fun S => S ∪ outerShell S)^[k] A
        ∀ (G : Set (XL d s volume R → SU2)), MeasurableSet G →
          condLaw5 β (fun _ => 1)
            ({W | ∀ q ∈ A, θ < Tloc q W} ∩ extR R ⁻¹' G) ≤
          ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / scale))) *
            condLaw5 β (fun _ => 1) (extR R ⁻¹' G)) :
    ∃ K > (0 : ℝ), ∀ {θ : ℝ}, 0 < θ →
      ∃ k : ℕ, ∀ {β : ℝ}, 1 ≤ β → K ≤ β * θ →
        ∀ (volume : ℕ) [NeZero volume] (A : Finset (Block d volume)), A.Nonempty →
        let R := (fun S => S ∪ outerShell S)^[k] A
        ∀ (G : Set (XL d s volume R → SU2)), MeasurableSet G →
          condLaw5 β (fun _ => 1)
            ({W | ∀ q ∈ A, ∃ l : Link d s volume, blk l.1 = q ∧
              ((regLen d s : ℝ) * s) * Real.sqrt (2 * θ) < qd (W l) SU2.one} ∩ extR R ⁻¹' G) ≤
          ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / scale))) *
            condLaw5 β (fun _ => 1) (extR R ⁻¹' G) := by
  obtain ⟨K, hK, hBlocks⟩ := hBlockBound
  refine ⟨K, hK, ?_⟩
  intro θ hθ
  obtain ⟨k, hk⟩ := hBlocks hθ
  refine ⟨k, ?_⟩
  intro β hβ hCut volume _ A hA
  let R := (fun S => S ∪ outerShell S)^[k] A
  change ∀ (G : Set (XL d s volume R → SU2)), _
  intro G hG
  refine le_trans ?_ (hk hβ hCut volume A hA G hG)
  apply measure_mono_ae
  filter_upwards [ae_gauge (d := d) (s := s) (N := volume) β] with W hPinned hW
  refine ⟨fun q hq => ?_, hW.2⟩
  obtain ⟨l, hl, hHot⟩ := hW.1 q hq
  by_contra! hCold
  have h := qd_pinned_link_le_owner_action W hPinned.1 hPinned.2 l
  rw [hl] at h
  have hScale : (regLen d s : ℝ) * s * Real.sqrt (2 * Tloc q W) ≤
      (regLen d s : ℝ) * s * Real.sqrt (2 * θ) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hCold])) (by positivity)
  exact (not_lt_of_ge (h.trans hScale)) hHot

/-- Prescribed hot link blocks under the exact Wilson law have the
refill-based rate `15`, with arbitrary observations beyond the protected
radius and constants uniform in the torus. -/
theorem exists_directThermal_hot_link_blocks_uniform_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∀ {θ : ℝ}, 0 < θ →
      ∃ k : ℕ, ∀ {β : ℝ}, 1 ≤ β → K ≤ β * θ →
        ∀ (volume : ℕ) [NeZero volume] (A : Finset (Block d volume)), A.Nonempty →
        let R := (fun S => S ∪ outerShell S)^[k] A
        ∀ (G : Set (XL d s volume R → SU2)), MeasurableSet G →
          condLaw5 β (fun _ => 1)
            ({W | ∀ q ∈ A, ∃ l : Link d s volume, blk l.1 = q ∧
              ((regLen d s : ℝ) * s) * Real.sqrt (2 * θ) < qd (W l) SU2.one} ∩ extR R ⁻¹' G) ≤
          ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / 15))) *
            condLaw5 β (fun _ => 1) (extR R ⁻¹' G) :=
  exists_thermal_hot_link_blocks_uniform_of_rate 15 (exists_directThermal_hot_blocks_uniform_le hs hd)

/-- In any coupling of two exact identity-coarse Wilson fields, a
prescribed set of hot-link blocks may be witnessed by either copy. A
one-copy rate `scale` gives the two-copy rate `2 * scale`, uniformly in
the volume and the coupling. -/
private theorem exists_thermal_two_copy_hot_link_blocks_uniform_of_rate
    (scale : ℝ) (hScale : 0 < scale) (hLinkBound :
    ∃ K > (0 : ℝ), ∀ {θ : ℝ}, 0 < θ →
      ∃ k : ℕ, ∀ {β : ℝ}, 1 ≤ β → K ≤ β * θ →
        ∀ (volume : ℕ) [NeZero volume] (A : Finset (Block d volume)), A.Nonempty →
        let R := (fun S => S ∪ outerShell S)^[k] A
        ∀ (G : Set (XL d s volume R → SU2)), MeasurableSet G →
          condLaw5 β (fun _ => 1)
            ({W | ∀ q ∈ A, ∃ l : Link d s volume, blk l.1 = q ∧
              ((regLen d s : ℝ) * s) * Real.sqrt (2 * θ) < qd (W l) SU2.one} ∩ extR R ⁻¹' G) ≤
          ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / scale))) *
            condLaw5 β (fun _ => 1) (extR R ⁻¹' G)) :
    ∃ K > (0 : ℝ), ∀ {β θ : ℝ}, 1 ≤ β → 0 < θ → K ≤ β * θ →
      ∀ (volume : ℕ) [NeZero volume],
      let μ := condLaw5 (d := d) (s := s) (N := volume) β (fun _ => 1)
      ∀ (γ : Measure ((Link d s volume → SU2) × (Link d s volume → SU2))),
        γ.map Prod.fst = μ → γ.map Prod.snd = μ →
        ∀ (A : Finset (Block d volume)), A.Nonempty →
          let H (q : Block d volume) :=
            {W : Link d s volume → SU2 | ∃ l : Link d s volume, blk l.1 = q ∧
              ((regLen d s : ℝ) * s) * Real.sqrt (2 * θ) < qd (W l) SU2.one}
          γ {z | ∀ q ∈ A, z.1 ∈ H q ∨ z.2 ∈ H q} ≤
            (2 : ℝ≥0∞) ^ A.card * ENNReal.ofReal (2 * Real.exp (-(β * θ * (A.card : ℝ) / (2 * scale)))) := by
  classical
  obtain ⟨K, hK, hLinks⟩ := hLinkBound
  refine ⟨K, hK, ?_⟩
  intro β θ hβ hθ hCut
  obtain ⟨k, hk⟩ := hLinks hθ
  intro volume _
  let μ := condLaw5 (d := d) (s := s) (N := volume) β (fun _ => 1)
  change ∀ (γ : Measure ((Link d s volume → SU2) × (Link d s volume → SU2))), _
  intro γ h₁ h₂ A hA
  let p : ℝ := ((regLen d s : ℝ) * s) * Real.sqrt (2 * θ)
  let H (q : Block d volume) := {W : Link d s volume → SU2 |
    ∃ l : Link d s volume, blk l.1 = q ∧ p < qd (W l) SU2.one}
  change γ {z | ∀ q ∈ A, z.1 ∈ H q ∨ z.2 ∈ H q} ≤ _
  have hH (q : Block d volume) : MeasurableSet (H q) := by
    rw [show H q = ⋃ l ∈ (Finset.univ : Finset (Link d s volume)).filter (fun l => blk l.1 = q),
        {W | p < qd (W l) SU2.one} by ext W; simp [H]]
    refine Finset.measurableSet_biUnion _ fun l _ => measurableSet_lt measurable_const ?_
    simp_rw [show ∀ u : SU2, qd u SU2.one = Real.sqrt (chord u) from fun u =>
      (Real.sqrt_sq (qd_nonneg _ _)).symm.trans (congrArg Real.sqrt (qd_one_sq u))]
    refine Real.continuous_sqrt.measurable.comp ?_
    exact measurable_const.mul (measurable_const.sub (SU2.measurable_a0.comp (measurable_pi_apply l)))
  have hMarginal (B : Finset (Block d volume)) (hB : B.Nonempty) :
      μ (⋂ q ∈ B, H q) ≤ ENNReal.ofReal (2 * Real.exp (-(β * ((B.card : ℝ) * θ) / scale))) := by
    have h := hk hβ hCut volume B hB Set.univ MeasurableSet.univ
    simp only [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at h
    rw [show (⋂ q ∈ B, H q) = {W | ∀ q ∈ B, ∃ l : Link d s volume,
      blk l.1 = q ∧ p < qd (W l) SU2.one} by ext W; simp [H]]
    exact h
  have hc : 0 ≤ β * θ / scale := by positivity [zero_le_one.trans hβ, hθ.le]
  have h := measure_two_copies_hot_le μ γ h₁ h₂ H hH A hA (β * θ / scale) hc
    (fun B hB => by
      rw [show -(β * θ / scale * (B.card : ℝ)) = -(β * ((B.card : ℝ) * θ) / scale) by ring]
      exact hMarginal B hB)
  rw [show -(β * θ * (A.card : ℝ) / (2 * scale)) = -(β * θ / scale * (A.card : ℝ) / 2) by
    rw [mul_comm (2 : ℝ) scale, ← div_div]
    ring]
  exact h

/-- In any coupling of two exact identity-coarse Wilson fields, the
refill-based one-copy rate `15` gives a two-copy hot-link rate `30`,
uniformly in the volume and the coupling. -/
theorem exists_directThermal_two_copy_hot_link_blocks_uniform_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∀ {β θ : ℝ}, 1 ≤ β → 0 < θ → K ≤ β * θ →
      ∀ (volume : ℕ) [NeZero volume],
      let μ := condLaw5 (d := d) (s := s) (N := volume) β (fun _ => 1)
      ∀ (γ : Measure ((Link d s volume → SU2) × (Link d s volume → SU2))),
        γ.map Prod.fst = μ → γ.map Prod.snd = μ →
        ∀ (A : Finset (Block d volume)), A.Nonempty →
          let H (q : Block d volume) :=
            {W : Link d s volume → SU2 | ∃ l : Link d s volume, blk l.1 = q ∧
              ((regLen d s : ℝ) * s) * Real.sqrt (2 * θ) < qd (W l) SU2.one}
          γ {z | ∀ q ∈ A, z.1 ∈ H q ∨ z.2 ∈ H q} ≤
            (2 : ℝ≥0∞) ^ A.card * ENNReal.ofReal (2 * Real.exp (-(β * θ * (A.card : ℝ) / 30))) := by
  simpa only [show (2 : ℝ) * 15 = 30 by norm_num] using
    exists_thermal_two_copy_hot_link_blocks_uniform_of_rate 15 (by norm_num)
      (exists_directThermal_hot_link_blocks_uniform_le hs hd)

end ThermalThreshold

/-- The exact regional Wilson specification as a measurable Markov
kernel from frozen exterior links to regional filling links. -/
noncomputable def regionalWilsonFillingKernel (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) : Kernel (XL d s N R → SU2) (RL d s N R → SU2) :=
  ⟨specKR β v R, Measure.measurable_of_measurable_coe _ fun S hS => by
    let F (z : (RL d s N R → SU2) × (XL d s N R → SU2)) :=
      S.indicator (fun _ => (1 : ℝ≥0∞)) z.1
    have hF : Measurable F := (measurable_const.indicator hS).comp measurable_fst
    have h := measurable_lintegral_specKR β v R F hF
    have hEq : (fun e => ∫⁻ a, F (a, e) ∂specKR β v R e) = fun e => specKR β v R e S := by
      funext e
      exact lintegral_indicator_one hS
    exact hEq ▸ h⟩

@[simp] theorem regionalWilsonFillingKernel_apply (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e : XL d s N R → SU2) :
    regionalWilsonFillingKernel β v R e = specKR β v R e := rfl

instance regionalWilsonFillingKernel_isMarkov (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) : IsMarkovKernel (regionalWilsonFillingKernel (s := s) β v R) :=
  ⟨fun e => ⟨specKR_univ β v R e⟩⟩

/-- Conditioning a measurable kernel on a fixed measurable set preserves
measurability, including parameters whose cap has zero mass. -/
noncomputable def conditionOnFixedSetKernel
    {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (K : Kernel A X) {S : Set X} (hS : MeasurableSet S) : Kernel A X :=
  ⟨fun a => cond (K a) S, Measure.measurable_of_measurable_coe _ fun T hT => by
    simp_rw [cond_apply' hT]
    exact (K.measurable_coe hS).inv.mul (K.measurable_coe (hS.inter hT))⟩

#print axioms regionalWilsonFillingKernel_isMarkov

/-- Conditional expectation under one exact regional Wilson heat-bath
update. The old field supplies exactly the exterior free links. -/
noncomputable def regionalHeatBath (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (F : (Link d s N → SU2) → ℝ≥0∞) :
    (Link d s N → SU2) → ℝ≥0∞ :=
  fun W => ∫⁻ a, F (mergeR v R a (extR R W)) ∂specKR β v R (extR R W)

private theorem measurable_regionalHeatBath (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (regionalHeatBath β v R F) :=
  (measurable_lintegral_specKR β v R _ (hF.comp (measurable_mergeR v R))).comp (measurable_extR R)

/-- Reversibility of the exact regional heat bath under its original
coarse-pinned Wilson law. -/
theorem lintegral_regionalHeatBath_reversal
    (β : ℝ) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (F G : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ W, F W * regionalHeatBath β v R G W ∂condLaw5 β v) =
      ∫⁻ W, regionalHeatBath β v R F W * G W ∂condLaw5 β v := by
  let inner (H : (Link d s N → SU2) → ℝ≥0∞) (e : XL d s N R → SU2) :=
    ∫⁻ a, H (mergeR v R a e) ∂specKR β v R e
  have hMeas (H : (Link d s N → SU2) → ℝ≥0∞) (hH : Measurable H) :
      Measurable (inner H) :=
    measurable_lintegral_specKR β v R _ (hH.comp (measurable_mergeR v R))
  change (∫⁻ W, F W * inner G (extR R W) ∂condLaw5 β v) =
    ∫⁻ W, inner F (extR R W) * G W ∂condLaw5 β v
  calc
    _ = ∫⁻ W, inner F (extR R W) * inner G (extR R W) ∂condLaw5 β v :=
      condLaw5_DLR_region_cond β v R F hF (inner G) (hMeas G hG)
    _ = ∫⁻ W, inner G (extR R W) * inner F (extR R W) ∂condLaw5 β v :=
      lintegral_congr fun _ => mul_comm _ _
    _ = ∫⁻ W, G W * inner F (extR R W) ∂condLaw5 β v :=
      (condLaw5_DLR_region_cond β v R G hG (inner F) (hMeas F hF)).symm
    _ = _ := lintegral_congr fun _ => mul_comm _ _

/-- The expected terminal test under a finite prescribed sequence of
the same exact regional heat-bath updates. -/
noncomputable def regionalHeatBathSequence (β : ℝ) (v : Block d N × Fin d → SU2)
    (regions : List (Finset (Block d N))) (F : (Link d s N → SU2) → ℝ≥0∞) :
    (Link d s N → SU2) → ℝ≥0∞ :=
  regions.foldr (regionalHeatBath β v) F

private theorem measurable_regionalHeatBathSequence
    (β : ℝ) (v : Block d N × Fin d → SU2) (regions : List (Finset (Block d N)))
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (regionalHeatBathSequence β v regions F) := by
  induction regions with
  | nil => exact hF
  | cons R rs ih => exact measurable_regionalHeatBath β v R _ ih

/-- Under the exact coarse-pinned Wilson law, reversing a prescribed
finite schedule exchanges the initial and terminal tests. -/
theorem lintegral_regionalHeatBathSequence_reversal
    (β : ℝ) (v : Block d N × Fin d → SU2) (regions : List (Finset (Block d N)))
    (F G : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ W, F W * regionalHeatBathSequence β v regions G W ∂condLaw5 β v) =
      ∫⁻ W, regionalHeatBathSequence β v regions.reverse F W * G W ∂condLaw5 β v := by
  induction regions generalizing F with
  | nil => rfl
  | cons R rs ih =>
    calc
      _ = ∫⁻ W, regionalHeatBath β v R F W *
          regionalHeatBathSequence β v rs G W ∂condLaw5 β v :=
        lintegral_regionalHeatBath_reversal β v R F _ hF
          (measurable_regionalHeatBathSequence β v rs G hG)
      _ = ∫⁻ W, regionalHeatBathSequence β v rs.reverse
          (regionalHeatBath β v R F) W * G W ∂condLaw5 β v :=
        ih _ (measurable_regionalHeatBath β v R F hF)
      _ = _ := by simp [regionalHeatBathSequence, List.foldr_append]

/-- The original Wilson law is stationary under every prescribed
sequence of these regional updates. -/
theorem lintegral_regionalHeatBathSequence_stationary
    (β : ℝ) (v : Block d N × Fin d → SU2) (regions : List (Finset (Block d N)))
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ W, regionalHeatBathSequence β v regions F W ∂condLaw5 β v) =
      ∫⁻ W, F W ∂condLaw5 β v := by
  induction regions with
  | nil => rfl
  | cons R rs ih =>
    exact (condLaw5_DLR_region β v R (regionalHeatBathSequence β v rs F)
      (measurable_regionalHeatBathSequence β v rs F hF)).symm.trans ih

private theorem set_lintegral_le_of_exterior_event_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (ext : X → Y) (hExt : Measurable ext) (S : Set X) (C : ℝ≥0∞)
    (hBound : ∀ G : Set Y, MeasurableSet G → μ (S ∩ ext ⁻¹' G) ≤ C * μ (ext ⁻¹' G))
    (L : Y → ℝ≥0∞) (hL : Measurable L) :
    (∫⁻ x in S, L (ext x) ∂μ) ≤ C * ∫⁻ x, L (ext x) ∂μ := by
  have hDom : (μ.restrict S).map ext ≤ C • μ.map ext := by
    refine Measure.le_iff.mpr fun G hG => ?_
    rw [Measure.map_apply hExt hG, Measure.restrict_apply (hExt hG),
      Measure.smul_apply, Measure.map_apply hExt hG, smul_eq_mul, Set.inter_comm]
    exact hBound G hG
  have h := lintegral_mono' hDom (le_refl L)
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hL hExt, lintegral_map hL hExt] at h
  exact h

/-- A terminal hot-block event under a finite prescribed exact heat-bath
schedule obeys the original thermal bound against a starting weight
whose reverse-evolved expectation reads only the protected exterior. -/
theorem exists_thermal_hot_blocks_after_regional_updates_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∀ {β θ : ℝ}, 1 ≤ β → 0 < θ → K ≤ β * θ →
      ∃ k : ℕ, ∀ (A : Finset (Block d N)), A.Nonempty →
        let R := (fun S => S ∪ outerShell S)^[k] A
        let Hot : Set (Link d s N → SU2) := {W | ∀ q ∈ A, θ < Tloc q W}
        let v : Block d N × Fin d → SU2 := fun _ => 1
        ∀ (regions : List (Finset (Block d N))) (J : (Link d s N → SU2) → ℝ≥0∞),
          Measurable J →
          (∃ L : (XL d s N R → SU2) → ℝ≥0∞, Measurable L ∧
            regionalHeatBathSequence β v regions.reverse J = L ∘ extR R) →
          (∫⁻ W, J W * regionalHeatBathSequence β v regions (Hot.indicator 1) W
            ∂condLaw5 β v) ≤ ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / 24))) *
              ∫⁻ W, J W ∂condLaw5 β v := by
  obtain ⟨K, hK, hHot⟩ := exists_thermal_hot_blocks_le (N := N) hs hd
  refine ⟨K, hK, ?_⟩
  intro β θ hβ hθ hCut
  obtain ⟨k, hk⟩ := hHot hβ hθ hCut
  refine ⟨k, ?_⟩
  intro A hA
  let R := (fun S => S ∪ outerShell S)^[k] A
  let Hot : Set (Link d s N → SU2) := {W | ∀ q ∈ A, θ < Tloc q W}
  let v : Block d N × Fin d → SU2 := fun _ => 1
  let μ := condLaw5 (s := s) β v
  let C := ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / 24)))
  change ∀ (regions : List (Finset (Block d N))) (J : (Link d s N → SU2) → ℝ≥0∞), _
  intro regions J hJ hExterior
  obtain ⟨L, hL, hBack⟩ := hExterior
  have hHotM : MeasurableSet Hot := by
    rw [show Hot = ⋂ q ∈ A, {W | θ < Tloc q W} by ext W; simp [Hot]]
    exact Finset.measurableSet_biInter _ fun q _ =>
      measurableSet_lt measurable_const (continuous_Tloc q).measurable
  have hInd (W : Link d s N → SU2) :
      L (extR R W) * Hot.indicator 1 W = Hot.indicator (L ∘ extR R) W := by
    by_cases hW : W ∈ Hot <;> simp [Set.indicator, hW]
  calc
    (∫⁻ W, J W * regionalHeatBathSequence β v regions (Hot.indicator 1) W ∂μ) =
        ∫⁻ W, regionalHeatBathSequence β v regions.reverse J W * Hot.indicator 1 W ∂μ :=
      lintegral_regionalHeatBathSequence_reversal β v regions J _ hJ (measurable_one.indicator hHotM)
    _ = ∫⁻ W in Hot, L (extR R W) ∂μ := by
      rw [hBack, ← lintegral_indicator hHotM]
      exact lintegral_congr hInd
    _ ≤ C * ∫⁻ W, L (extR R W) ∂μ :=
      set_lintegral_le_of_exterior_event_bound μ _ (measurable_extR R) Hot C (hk A hA) L hL
    _ = C * ∫⁻ W, J W ∂μ := by
      change C * (∫⁻ W, (L ∘ extR R) W ∂μ) = _
      rw [← hBack, lintegral_regionalHeatBathSequence_stationary β v _ J hJ]

/-- Regions separated by the block collar relation do not share any
plaquette that touches free links in both regions. -/
theorem no_common_touching_plaquette_of_block_separation
    (R Q : Finset (Block d N))
    (hSep : ∀ p ∈ R, ∀ q ∈ Q, ¬ InCollar p q)
    (x : Site d s N) (μ ν : Fin d) (hR : TchR R x μ ν) :
    ¬ TchR Q x μ ν := by
  rintro ⟨q, hq, j, hj⟩
  obtain ⟨p, hp, i, hi⟩ := hR
  have hCol := collar_of_plaq p x μ ν i j ((mem_Bset_iff p _).mp hi).2
  rw [((mem_Bset_iff q _).mp hj).2] at hCol
  exact hSep p hp q hq hCol

set_option maxHeartbeats 1000000 in
/-- If no plaquette touching an update touches a free link in the
protected region, a test of that region's exterior remains a test of
the same exterior after the update. -/
theorem regionalHeatBath_factors_through_separated_exterior
    (β : ℝ) (v : Block d N × Fin d → SU2) (R Q : Finset (Block d N))
    (hSep : ∀ (x : Site d s N) (μ ν : Fin d), TchR R x μ ν → ¬ TchR Q x μ ν)
    (L : (XL d s N Q → SU2) → ℝ≥0∞) (hL : Measurable L) :
    ∃ L' : (XL d s N Q → SU2) → ℝ≥0∞, Measurable L' ∧
      regionalHeatBath β v R (L ∘ extR Q) = L' ∘ extR Q := by
  classical
  let F := L ∘ extR Q
  have hF : Measurable F := hL.comp (measurable_extR Q)
  have hSame (W W' : Link d s N → SU2) (hEq : extR Q W = extR Q W') :
      regionalHeatBath β v R F W = regionalHeatBath β v R F W' := by
    let U (a : RL d s N R → SU2) := mergeR v R a (extR R W)
    let U' (a : RL d s N R → SU2) := mergeR v R a (extR R W')
    have hLink (a : RL d s N R → SU2) (l : Link d s N) (hOff : blk l.1 ∉ Q) :
        U a l = U' a l := by
      by_cases ha : IsAx l
      · obtain ⟨j, rfl⟩ := ha
        exact (mergeR_axLink v R a (extR R W) j).trans (mergeR_axLink v R a (extR R W') j).symm
      by_cases ht : IsTree l
      · exact (mergeR_tree v R a (extR R W) ht).trans (mergeR_tree v R a (extR R W') ht).symm
      let c : FL d s N := ⟨⟨l, ht⟩, ha⟩
      by_cases hb : blk l.1 ∈ R
      · exact (mergeR_block v R a (extR R W) ⟨c, hb⟩).trans (mergeR_block v R a (extR R W') ⟨c, hb⟩).symm
      · exact (mergeR_ext v R a (extR R W) ⟨c, hb⟩).trans
          ((congrFun hEq ⟨c, hOff⟩).trans (mergeR_ext v R a (extR R W') ⟨c, hb⟩).symm)
    have hTest (a : RL d s N R → SU2) : F (U a) = F (U' a) := by
      have hOut : extR Q (U a) = extR Q (U' a) :=
        funext fun c => hLink a c.1.1.1 c.2
      exact congrArg L hOut
    have hAction (a : RL d s N R → SU2) : TR R (U a) = TR R (U' a) := by
      unfold TR
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ν _ => ?_
      by_cases h : TchR R x μ ν
      · have hP : plaqT (U a) x μ ν = plaqT (U' a) x μ ν := by
          refine plaqT_congr _ _ _ _ _ fun j => ?_
          let l := linkPos x μ ν j
          change U a l = U' a l
          by_cases ha : IsAx l
          · obtain ⟨qμ, hqμ⟩ := ha
            rw [← hqμ]
            exact (mergeR_axLink v R a (extR R W) qμ).trans
              (mergeR_axLink v R a (extR R W') qμ).symm
          by_cases ht : IsTree l
          · exact (mergeR_tree v R a (extR R W) ht).trans
              (mergeR_tree v R a (extR R W') ht).symm
          have hOff : blk l.1 ∉ Q := fun hb =>
            links_off_of_not_tchR (hSep x μ ν h) j ⟨⟨ht, ha⟩, hb⟩
          exact hLink a l hOff
        simp only [h, if_true, hP]
      · simp only [h, if_false]
    have hDen : regionActionPartition β v R (extR R W) = regionActionPartition β v R (extR R W') := by
      unfold regionActionPartition
      refine lintegral_congr fun a => ?_
      change ENNReal.ofReal (Real.exp (-(β * TR R (U a)))) =
        ENNReal.ofReal (Real.exp (-(β * TR R (U' a))))
      rw [hAction a]
    have hLin (e : XL d s N R → SU2) :
        (∫⁻ a, F (mergeR v R a e) ∂specKR β v R e) =
          (regionActionPartition β v R e)⁻¹ *
            ∫⁻ a, ENNReal.ofReal (Real.exp (-(β * TR R (mergeR v R a e)))) *
              F (mergeR v R a e) ∂MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.prodHaar (RL d s N R) :=
      lintegral_specKR_regionAction β v R e (fun a => F (mergeR v R a e))
        (hF.comp (measurable_mergeR_left v R e))
    let w (X : Link d s N → SU2) := ENNReal.ofReal (Real.exp (-(β * TR R X))) * F X
    have hNum :
        (∫⁻ a, w (U a) ∂MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.prodHaar (RL d s N R)) =
          ∫⁻ a, w (U' a) ∂MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.prodHaar (RL d s N R) := by
      refine lintegral_congr fun a => ?_
      dsimp only [w]
      rw [hAction a, hTest a]
    calc
      _ = (regionActionPartition β v R (extR R W))⁻¹ *
          ∫⁻ a, w (U a) ∂MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.prodHaar (RL d s N R) :=
        hLin (extR R W)
      _ = (regionActionPartition β v R (extR R W'))⁻¹ *
          ∫⁻ a, w (U' a) ∂MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.prodHaar (RL d s N R) :=
        congrArg₂ (· * ·) (congrArg Inv.inv hDen) hNum
      _ = _ := (hLin (extR R W')).symm
  let rep (e : XL d s N Q → SU2) := mergeR v Q (fun _ => 1) e
  have hRep : Measurable rep := (measurable_mergeR v Q).comp (measurable_const.prodMk measurable_id)
  refine ⟨regionalHeatBath β v R F ∘ rep, (measurable_regionalHeatBath β v R F hF).comp hRep, ?_⟩
  funext W
  exact hSame W (rep (extR Q W)) (extR_mergeR v Q (fun _ => 1) (extR Q W)).symm

/-- Updates confined to the protected region leave every exterior test
unchanged, even though such an update can touch the protected boundary. -/
theorem regionalHeatBath_exterior_eq_of_subset
    (β : ℝ) (v : Block d N × Fin d → SU2) (R Q : Finset (Block d N))
    (hSub : R ⊆ Q) (L : (XL d s N Q → SU2) → ℝ≥0∞) :
    regionalHeatBath β v R (L ∘ extR Q) = L ∘ extR Q := by
  funext W
  have hExt (a : RL d s N R → SU2) : extR Q (mergeR v R a (extR R W)) = extR Q W := by
    funext c
    exact mergeR_ext v R a (extR R W) ⟨c.1, fun hb => c.2 (hSub hb)⟩
  simp only [regionalHeatBath, Function.comp_apply, hExt, lintegral_const, specKR_univ, mul_one]

/-- Exterior measurability persists through a prescribed schedule when
each update is hidden inside the protected region or separated from it
at the level of the plaquettes read by that update. -/
theorem regionalHeatBathSequence_factors_through_protected_exterior
    (β : ℝ) (v : Block d N × Fin d → SU2)
    (regions : List (Finset (Block d N))) (Q : Finset (Block d N))
    (hRegions : ∀ R ∈ regions, R ⊆ Q ∨ ∀ (x : Site d s N) (μ ν : Fin d), TchR R x μ ν → ¬ TchR Q x μ ν)
    (L : (XL d s N Q → SU2) → ℝ≥0∞) (hL : Measurable L) :
    ∃ L' : (XL d s N Q → SU2) → ℝ≥0∞, Measurable L' ∧
      regionalHeatBathSequence β v regions (L ∘ extR Q) = L' ∘ extR Q := by
  induction regions with
  | nil => exact ⟨L, hL, rfl⟩
  | cons R rs ih =>
    obtain ⟨Ls, hLs, hEq⟩ := ih
      (fun q hq => hRegions q (List.mem_cons_of_mem R hq))
    have hR := hRegions R (List.mem_cons_self ..)
    change ∃ L', Measurable L' ∧
      regionalHeatBath β v R (regionalHeatBathSequence β v rs (L ∘ extR Q)) = L' ∘ extR Q
    rw [hEq]
    rcases hR with hSub | hSep
    · exact ⟨Ls, hLs, regionalHeatBath_exterior_eq_of_subset β v R Q hSub Ls⟩
    · exact regionalHeatBath_factors_through_separated_exterior β v R Q hSep Ls hLs

/-- A starting weight on the exterior does not spoil the terminal
thermal estimate when each prescribed update is internal to the
protected region or reads no plaquette touching it. -/
theorem exists_thermal_hot_blocks_after_protected_updates_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∀ {β θ : ℝ}, 1 ≤ β → 0 < θ → K ≤ β * θ →
      ∃ k : ℕ, ∀ (A : Finset (Block d N)), A.Nonempty →
        let Q := (fun S => S ∪ outerShell S)^[k] A
        let Hot : Set (Link d s N → SU2) := {W | ∀ q ∈ A, θ < Tloc q W}
        let v : Block d N × Fin d → SU2 := fun _ => 1
        ∀ (regions : List (Finset (Block d N))) (L : (XL d s N Q → SU2) → ℝ≥0∞),
          Measurable L →
          (∀ R ∈ regions, R ⊆ Q ∨ ∀ (x : Site d s N) (μ ν : Fin d), TchR R x μ ν → ¬ TchR Q x μ ν) →
          (∫⁻ W, L (extR Q W) * regionalHeatBathSequence β v regions (Hot.indicator 1) W
            ∂condLaw5 β v) ≤ ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / 24))) *
              ∫⁻ W, L (extR Q W) ∂condLaw5 β v := by
  obtain ⟨K, hK, hUpdates⟩ := exists_thermal_hot_blocks_after_regional_updates_le (N := N) hs hd
  refine ⟨K, hK, ?_⟩
  intro β θ hβ hθ hCut
  obtain ⟨k, hk⟩ := hUpdates hβ hθ hCut
  refine ⟨k, ?_⟩
  intro A hA
  let Q := (fun S => S ∪ outerShell S)^[k] A
  let v : Block d N × Fin d → SU2 := fun _ => 1
  change ∀ (regions : List (Finset (Block d N))) (L : (XL d s N Q → SU2) → ℝ≥0∞), _
  intro regions L hL hSep
  have hRev : ∀ R ∈ regions.reverse, R ⊆ Q ∨ ∀ (x : Site d s N) (μ ν : Fin d), TchR R x μ ν → ¬ TchR Q x μ ν :=
    fun R hR => hSep R (List.mem_reverse.mp hR)
  exact hk A hA regions (L ∘ extR Q) (hL.comp (measurable_extR Q))
    (regionalHeatBathSequence_factors_through_protected_exterior β v regions.reverse Q hRev L hL)

/-- In reverse order a full protected-collar refresh turns any measurable
`ℝ≥0∞`-valued starting weight into an exterior weight. The other reverse updates preserve it when
their regions are contained in the collar or separated at the plaquette level. -/
theorem regionalHeatBathSequence_reverse_factors_of_protected_refresh
    (β : ℝ) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (before after : List (Finset (Block d N)))
    (hInside : ∀ T ∈ after, T ⊆ R ∨
      ∀ (x : Site d s N) (μ ν : Fin d), TchR T x μ ν → ¬ TchR R x μ ν)
    (J : (Link d s N → SU2) → ℝ≥0∞) (hJ : Measurable J) :
    ∃ L : (XL d s N R → SU2) → ℝ≥0∞, Measurable L ∧
      regionalHeatBathSequence β v (before ++ (R :: after)).reverse J = L ∘ extR R := by
  let J' := regionalHeatBathSequence β v before.reverse J
  let L (e : XL d s N R → SU2) := ∫⁻ a, J' (mergeR v R a e) ∂specKR β v R e
  have hJ' := measurable_regionalHeatBathSequence β v before.reverse J hJ
  have hL : Measurable L :=
    measurable_lintegral_specKR β v R _ (hJ'.comp (measurable_mergeR v R))
  have hFold : regionalHeatBathSequence β v (before ++ (R :: after)).reverse J =
      regionalHeatBathSequence β v after.reverse (regionalHeatBath β v R J') := by
    simp [regionalHeatBathSequence, List.reverse_append, List.reverse_cons, List.foldr_append, J']
  rw [hFold, show regionalHeatBath β v R J' = L ∘ extR R from rfl]
  exact regionalHeatBathSequence_factors_through_protected_exterior β v after.reverse R
    (fun T hT => hInside T (List.mem_reverse.mp hT)) L hL

set_option maxHeartbeats 1000000 in
/-- A full collar refresh followed by protected updates transfers the
sharper hot-block estimate to the initial measure `(condLaw5 β v).withDensity J`, after any
prescribed prefix. The assumption on the start is that it has a measurable
`ℝ≥0∞`-valued density `J` with respect to the exact identity-coarse Wilson
law; no normalization of `J` is needed, and the bound is relative to
`∫⁻ J ∂condLaw5 β v`. Initial laws singular to the Wilson law, such as a
point mass at a fixed configuration, are not covered. -/
theorem exists_directThermal_hot_blocks_after_protected_refresh_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∀ {θ : ℝ}, 0 < θ →
      ∃ k : ℕ, ∀ {β : ℝ}, 1 ≤ β → K ≤ β * θ →
        ∀ (volume : ℕ) [NeZero volume] (A : Finset (Block d volume)), A.Nonempty →
        let R := (fun S => S ∪ outerShell S)^[k] A
        let Hot : Set (Link d s volume → SU2) := {W | ∀ q ∈ A, θ < Tloc q W}
        let v : Block d volume × Fin d → SU2 := fun _ => 1
        ∀ (before after : List (Finset (Block d volume))), (∀ T ∈ after, T ⊆ R ∨
          ∀ (x : Site d s volume) (μ ν : Fin d), TchR T x μ ν → ¬ TchR R x μ ν) →
        ∀ (J : (Link d s volume → SU2) → ℝ≥0∞), Measurable J →
          (∫⁻ W, J W * regionalHeatBathSequence β v (before ++ (R :: after)) (Hot.indicator 1) W
            ∂condLaw5 β v) ≤ ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / 15))) *
              ∫⁻ W, J W ∂condLaw5 β v := by
  obtain ⟨K, hK, hHot⟩ := exists_directThermal_hot_blocks_uniform_le hs hd
  refine ⟨K, hK, ?_⟩
  intro θ hθ
  obtain ⟨k, hk⟩ := hHot hθ
  refine ⟨k, ?_⟩
  intro β hβ hCut volume _ A hA
  let R := (fun S => S ∪ outerShell S)^[k] A
  let Hot : Set (Link d s volume → SU2) := {W | ∀ q ∈ A, θ < Tloc q W}
  let v : Block d volume × Fin d → SU2 := fun _ => 1
  let μ := condLaw5 (s := s) β v
  let C := ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / 15)))
  change ∀ (before after : List (Finset (Block d volume))), (∀ T ∈ after, T ⊆ R ∨
          ∀ (x : Site d s volume) (μ ν : Fin d), TchR T x μ ν → ¬ TchR R x μ ν) →
    ∀ J, Measurable J → _
  intro before after hInside J hJ
  let regions := before ++ (R :: after)
  obtain ⟨L, hL, hBack⟩ :=
    regionalHeatBathSequence_reverse_factors_of_protected_refresh β v R before after hInside J hJ
  have hHotM : MeasurableSet Hot := by
    rw [show Hot = ⋂ q ∈ A, {W | θ < Tloc q W} by ext W; simp [Hot]]
    exact Finset.measurableSet_biInter _ fun q _ =>
      measurableSet_lt measurable_const (continuous_Tloc q).measurable
  have hInd (W : Link d s volume → SU2) :
      L (extR R W) * Hot.indicator 1 W = Hot.indicator (L ∘ extR R) W := by
    by_cases hW : W ∈ Hot <;> simp [Set.indicator, hW]
  calc
    (∫⁻ W, J W * regionalHeatBathSequence β v regions (Hot.indicator 1) W ∂μ) =
        ∫⁻ W, regionalHeatBathSequence β v regions.reverse J W * Hot.indicator 1 W ∂μ :=
      lintegral_regionalHeatBathSequence_reversal β v regions J _ hJ (measurable_one.indicator hHotM)
    _ = ∫⁻ W in Hot, L (extR R W) ∂μ := by
      change (∫⁻ W, regionalHeatBathSequence β v (before ++ (R :: after)).reverse J W *
        Hot.indicator 1 W ∂μ) = _
      rw [hBack, ← lintegral_indicator hHotM]
      exact lintegral_congr hInd
    _ ≤ C * ∫⁻ W, L (extR R W) ∂μ :=
      set_lintegral_le_of_exterior_event_bound μ _ (measurable_extR R) Hot C
        (hk hβ hCut volume A hA) L hL
    _ = C * ∫⁻ W, J W ∂μ := by
      change C * (∫⁻ W, (L ∘ extR R) W ∂μ) = _
      rw [← hBack, lintegral_regionalHeatBathSequence_stationary β v _ J hJ]

/-- Apply a regional update and then a nonnegative likelihood of its
observed exterior at each step of a prescribed history. -/
noncomputable def regionalHeatBathExteriorHistory
    (β : ℝ) (v : Block d N × Fin d → SU2) (Q : Finset (Block d N))
    (history : List (Finset (Block d N) × ((XL d s N Q → SU2) → ℝ≥0∞)))
    (F : (Link d s N → SU2) → ℝ≥0∞) : (Link d s N → SU2) → ℝ≥0∞ :=
  history.foldr
    (fun obs G => regionalHeatBath β v obs.1 (fun W => obs.2 (extR Q W) * G W))
    F

private theorem measurable_regionalHeatBathExteriorHistory
    (β : ℝ) (v : Block d N × Fin d → SU2) (Q : Finset (Block d N))
    (history : List (Finset (Block d N) × ((XL d s N Q → SU2) → ℝ≥0∞)))
    (hObs : ∀ obs ∈ history, Measurable obs.2)
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (regionalHeatBathExteriorHistory β v Q history F) := by
  induction history with
  | nil => exact hF
  | cons obs rest ih =>
    exact measurable_regionalHeatBath β v obs.1 _
      (((hObs obs (List.mem_cons_self ..)).comp (measurable_extR Q)).mul
        (ih (fun obs' hobs' => hObs obs' (List.mem_cons_of_mem obs hobs'))))

/-- Every such prescribed history can be transferred to a nonnegative
terminal exterior weight under the original Wilson law. -/
theorem regionalHeatBathExteriorHistory_terminal_weight
    (β : ℝ) (v : Block d N × Fin d → SU2) (Q : Finset (Block d N))
    (history : List (Finset (Block d N) × ((XL d s N Q → SU2) → ℝ≥0∞)))
    (hObs : ∀ obs ∈ history, Measurable obs.2)
    (hRegions : ∀ obs ∈ history, obs.1 ⊆ Q ∨ ∀ (x : Site d s N) (μ ν : Fin d),
      TchR obs.1 x μ ν → ¬ TchR Q x μ ν)
    (L : (XL d s N Q → SU2) → ℝ≥0∞) (hL : Measurable L) :
    ∃ L' : (XL d s N Q → SU2) → ℝ≥0∞, Measurable L' ∧
      ∀ (F : (Link d s N → SU2) → ℝ≥0∞), Measurable F →
        (∫⁻ W, L (extR Q W) * regionalHeatBathExteriorHistory β v Q history F W ∂condLaw5 β v) =
          ∫⁻ W, L' (extR Q W) * F W ∂condLaw5 β v := by
  induction history generalizing L with
  | nil => exact ⟨L, hL, fun _ _ => rfl⟩
  | cons obs rest ih =>
    have hObs₀ := hObs obs (List.mem_cons_self ..)
    have hObs' (o) (ho : o ∈ rest) := hObs o (List.mem_cons_of_mem obs ho)
    have hRegions' (o) (ho : o ∈ rest) := hRegions o (List.mem_cons_of_mem obs ho)
    have hStep :
        ∃ T : (XL d s N Q → SU2) → ℝ≥0∞, Measurable T ∧
          regionalHeatBath β v obs.1 (L ∘ extR Q) = T ∘ extR Q := by
      rcases hRegions obs (List.mem_cons_self ..) with hSub | hSep
      · exact ⟨L, hL, regionalHeatBath_exterior_eq_of_subset β v obs.1 Q hSub L⟩
      · exact regionalHeatBath_factors_through_separated_exterior β v obs.1 Q hSep L hL
    obtain ⟨T, hT, hStep⟩ := hStep
    let J : (XL d s N Q → SU2) → ℝ≥0∞ := fun e => T e * obs.2 e
    have hJ : Measurable J := hT.mul hObs₀
    obtain ⟨L', hL', hRest⟩ := ih hObs' hRegions' J hJ
    refine ⟨L', hL', fun F hF => ?_⟩
    let G := regionalHeatBathExteriorHistory β v Q rest F
    have hG : Measurable G := measurable_regionalHeatBathExteriorHistory β v Q rest hObs' F hF
    let V : (Link d s N → SU2) → ℝ≥0∞ := fun W => obs.2 (extR Q W) * G W
    have hV : Measurable V := (hObs₀.comp (measurable_extR Q)).mul hG
    change (∫⁻ W, (L ∘ extR Q) W * regionalHeatBath β v obs.1 V W ∂condLaw5 β v) = _
    rw [lintegral_regionalHeatBath_reversal β v obs.1 _ _ (hL.comp (measurable_extR Q)) hV, hStep]
    calc
      _ = ∫⁻ W, J (extR Q W) * G W ∂condLaw5 β v :=
        lintegral_congr fun W => (mul_assoc _ _ _).symm
      _ = _ := hRest F hF

/-- A prescribed protected heat-bath history, with arbitrary measurable
nonnegative exterior likelihoods, retains the thermal hot-block bound
after weighting by the entire observation history. -/
theorem exists_thermal_hot_blocks_after_exterior_history_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∀ {β θ : ℝ}, 1 ≤ β → 0 < θ → K ≤ β * θ →
      ∃ k : ℕ, ∀ (A : Finset (Block d N)), A.Nonempty →
        let Q := (fun S => S ∪ outerShell S)^[k] A
        let Hot : Set (Link d s N → SU2) := {W | ∀ q ∈ A, θ < Tloc q W}
        let v : Block d N × Fin d → SU2 := fun _ => 1
        ∀ (history : List (Finset (Block d N) × ((XL d s N Q → SU2) → ℝ≥0∞)))
          (L : (XL d s N Q → SU2) → ℝ≥0∞),
          Measurable L →
          (∀ obs ∈ history, Measurable obs.2) →
          (∀ obs ∈ history, obs.1 ⊆ Q ∨ ∀ (x : Site d s N) (μ ν : Fin d),
            TchR obs.1 x μ ν → ¬ TchR Q x μ ν) →
          (∫⁻ W, L (extR Q W) *
              regionalHeatBathExteriorHistory β v Q history (Hot.indicator 1) W ∂condLaw5 β v) ≤
            ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / 24))) *
              ∫⁻ W, L (extR Q W) *
                regionalHeatBathExteriorHistory β v Q history 1 W ∂condLaw5 β v := by
  obtain ⟨K, hK, hThermal⟩ := exists_thermal_hot_blocks_le (N := N) hs hd
  refine ⟨K, hK, ?_⟩
  intro β θ hβ hθ hCut
  obtain ⟨k, hk⟩ := hThermal hβ hθ hCut
  refine ⟨k, ?_⟩
  intro A hA
  let Q := (fun S => S ∪ outerShell S)^[k] A
  let Hot : Set (Link d s N → SU2) := {W | ∀ q ∈ A, θ < Tloc q W}
  let v : Block d N × Fin d → SU2 := fun _ => 1
  let μ := condLaw5 (s := s) β v
  let C := ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / 24)))
  change ∀ (history : List (Finset (Block d N) × ((XL d s N Q → SU2) → ℝ≥0∞)))
    (L : (XL d s N Q → SU2) → ℝ≥0∞), _
  intro history L hL hObs hRegions
  obtain ⟨L', hL', hAdj⟩ :=
    regionalHeatBathExteriorHistory_terminal_weight β v Q history hObs hRegions L hL
  have hHotM : MeasurableSet Hot := by
    rw [show Hot = ⋂ q ∈ A, {W | θ < Tloc q W} by ext W; simp [Hot]]
    exact Finset.measurableSet_biInter _ fun q _ =>
      measurableSet_lt measurable_const (continuous_Tloc q).measurable
  have hInd (W : Link d s N → SU2) :
      L' (extR Q W) * Hot.indicator 1 W = Hot.indicator (L' ∘ extR Q) W := by
    by_cases hW : W ∈ Hot <;> simp [Set.indicator, hW]
  calc
    _ = ∫⁻ W, L' (extR Q W) * Hot.indicator 1 W ∂μ :=
      hAdj _ (measurable_one.indicator hHotM)
    _ = ∫⁻ W in Hot, L' (extR Q W) ∂μ := by
      rw [← lintegral_indicator hHotM]
      exact lintegral_congr hInd
    _ ≤ C * ∫⁻ W, L' (extR Q W) ∂μ :=
      set_lintegral_le_of_exterior_event_bound μ _ (measurable_extR Q) Hot C (hk A hA) L' hL'
    _ = _ := by
      rw [hAdj 1 measurable_one]
      simp only [Pi.one_apply, mul_one]
      rfl

/-- A prescribed prefix followed by a full protected refresh transfers any
measurable `ℝ≥0∞`-valued starting weight, read as a density with respect to
the exact Wilson law, into an exterior weight. The later
exterior-likelihood history gives one common terminal weight for every test. -/
theorem regionalHeatBathExteriorHistory_terminal_weight_after_refresh
    (β : ℝ) (v : Block d N × Fin d → SU2) (Q : Finset (Block d N))
    (before : List (Finset (Block d N)))
    (history : List (Finset (Block d N) × ((XL d s N Q → SU2) → ℝ≥0∞)))
    (hObs : ∀ obs ∈ history, Measurable obs.2)
    (hRegions : ∀ obs ∈ history, obs.1 ⊆ Q ∨ ∀ (x : Site d s N) (μ ν : Fin d),
      TchR obs.1 x μ ν → ¬ TchR Q x μ ν)
    (J : (Link d s N → SU2) → ℝ≥0∞) (hJ : Measurable J) :
    ∃ L : (XL d s N Q → SU2) → ℝ≥0∞, Measurable L ∧
      ∀ (F : (Link d s N → SU2) → ℝ≥0∞), Measurable F →
        (∫⁻ W, J W * regionalHeatBathSequence β v (before ++ [Q])
          (regionalHeatBathExteriorHistory β v Q history F) W ∂condLaw5 β v) =
        ∫⁻ W, L (extR Q W) * F W ∂condLaw5 β v := by
  obtain ⟨L₀, hL₀, hBack⟩ :=
    regionalHeatBathSequence_reverse_factors_of_protected_refresh β v Q before []
      (by simp) J hJ
  obtain ⟨L, hL, hHistory⟩ :=
    regionalHeatBathExteriorHistory_terminal_weight β v Q history hObs hRegions L₀ hL₀
  refine ⟨L, hL, fun F hF => ?_⟩
  let G := regionalHeatBathExteriorHistory β v Q history F
  have hG : Measurable G := measurable_regionalHeatBathExteriorHistory β v Q history hObs F hF
  calc
    _ = ∫⁻ W, regionalHeatBathSequence β v (before ++ [Q]).reverse J W * G W
        ∂condLaw5 β v :=
      lintegral_regionalHeatBathSequence_reversal β v (before ++ [Q]) J G hJ hG
    _ = ∫⁻ W, L₀ (extR Q W) * G W ∂condLaw5 β v := by
      simp only [hBack, Function.comp_apply]
    _ = _ := hHistory F hF

set_option maxHeartbeats 1000000 in
/-- The sharper hot-block estimate holds relative to the exact total mass of
a protected observation history following a full collar refresh. The prefix
is arbitrary; the start is any law with a measurable `ℝ≥0∞`-valued density
`J` with respect to the exact identity-coarse Wilson law. -/
theorem exists_directThermal_hot_blocks_after_refreshed_exterior_history_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∀ {θ : ℝ}, 0 < θ →
      ∃ k : ℕ, ∀ {β : ℝ}, 1 ≤ β → K ≤ β * θ →
        ∀ (volume : ℕ) [NeZero volume] (A : Finset (Block d volume)), A.Nonempty →
        let Q := (fun S => S ∪ outerShell S)^[k] A
        let Hot : Set (Link d s volume → SU2) := {W | ∀ q ∈ A, θ < Tloc q W}
        let v : Block d volume × Fin d → SU2 := fun _ => 1
        ∀ (before : List (Finset (Block d volume)))
          (history : List (Finset (Block d volume) × ((XL d s volume Q → SU2) → ℝ≥0∞)))
          (J : (Link d s volume → SU2) → ℝ≥0∞),
          Measurable J →
          (∀ obs ∈ history, Measurable obs.2) →
          (∀ obs ∈ history, obs.1 ⊆ Q ∨ ∀ (x : Site d s volume) (μ ν : Fin d),
            TchR obs.1 x μ ν → ¬ TchR Q x μ ν) →
          (∫⁻ W, J W * regionalHeatBathSequence β v (before ++ [Q])
            (regionalHeatBathExteriorHistory β v Q history (Hot.indicator 1)) W ∂condLaw5 β v) ≤
            ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / 15))) *
              ∫⁻ W, J W * regionalHeatBathSequence β v (before ++ [Q])
                (regionalHeatBathExteriorHistory β v Q history 1) W ∂condLaw5 β v := by
  obtain ⟨K, hK, hThermal⟩ := exists_directThermal_hot_blocks_uniform_le hs hd
  refine ⟨K, hK, ?_⟩
  intro θ hθ
  obtain ⟨k, hk⟩ := hThermal hθ
  refine ⟨k, ?_⟩
  intro β hβ hCut volume _ A hA
  let Q := (fun S => S ∪ outerShell S)^[k] A
  let Hot : Set (Link d s volume → SU2) := {W | ∀ q ∈ A, θ < Tloc q W}
  let v : Block d volume × Fin d → SU2 := fun _ => 1
  let μ := condLaw5 (s := s) β v
  let C := ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / 15)))
  change ∀ (before : List (Finset (Block d volume)))
    (history : List (Finset (Block d volume) × ((XL d s volume Q → SU2) → ℝ≥0∞)))
    (J : (Link d s volume → SU2) → ℝ≥0∞), _
  intro before history J hJ hObs hRegions
  obtain ⟨L, hL, hAdj⟩ :=
    regionalHeatBathExteriorHistory_terminal_weight_after_refresh β v Q before
      history hObs hRegions J hJ
  have hHotM : MeasurableSet Hot := by
    rw [show Hot = ⋂ q ∈ A, {W | θ < Tloc q W} by ext W; simp [Hot]]
    exact Finset.measurableSet_biInter _ fun q _ =>
      measurableSet_lt measurable_const (continuous_Tloc q).measurable
  have hInd (W : Link d s volume → SU2) :
      L (extR Q W) * Hot.indicator 1 W = Hot.indicator (L ∘ extR Q) W := by
    by_cases hW : W ∈ Hot <;> simp [Set.indicator, hW]
  calc
    _ = ∫⁻ W, L (extR Q W) * Hot.indicator 1 W ∂μ :=
      hAdj _ (measurable_one.indicator hHotM)
    _ = ∫⁻ W in Hot, L (extR Q W) ∂μ := by
      rw [← lintegral_indicator hHotM]
      exact lintegral_congr hInd
    _ ≤ C * ∫⁻ W, L (extR Q W) ∂μ :=
      set_lintegral_le_of_exterior_event_bound μ _ (measurable_extR Q) Hot C
        (hk hβ hCut volume A hA) L hL
    _ = _ := by
      rw [hAdj 1 measurable_one]
      simp only [Pi.one_apply, mul_one]
      rfl

section SubregionDLR

open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

/-- Free links of the large region lying outside the subregion. -/
private abbrev RegionalRemainder (R U : Finset (Block d N)) :=
  {c : RL d s N U // blk c.1.1.1.1 ∉ R}

private def subregionIndexEquiv {R U : Finset (Block d N)} (hRU : R ⊆ U) :
    {c : RL d s N U // blk c.1.1.1.1 ∈ R} ≃ RL d s N R where
  toFun c := ⟨c.1.1, c.2⟩
  invFun c := ⟨⟨c.1, hRU c.2⟩, c.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

private noncomputable def eSplitRegionalSubregion {R U : Finset (Block d N)} (hRU : R ⊆ U) :
    (RL d s N U → SU2) ≃ᵐ (RL d s N R → SU2) × (RegionalRemainder (s := s) R U → SU2) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : RL d s N U => SU2)
    (fun c => blk c.1.1.1.1 ∈ R)).trans
      ((MeasurableEquiv.piCongrLeft (fun _ : RL d s N R => SU2)
        (subregionIndexEquiv (s := s) hRU)).prodCongr (MeasurableEquiv.refl _))

private theorem measurePreserving_eSplitRegionalSubregion
    {R U : Finset (Block d N)} (hRU : R ⊆ U) :
    MeasurePreserving (eSplitRegionalSubregion (s := s) hRU) (prodHaar (RL d s N U))
      ((prodHaar (RL d s N R)).prod (prodHaar (RegionalRemainder (s := s) R U))) := by
  have hA := measurePreserving_piEquivPiSubtypeProd (fun _ : RL d s N U => su2Haar)
    (fun c => blk c.1.1.1.1 ∈ R)
  have hB := measurePreserving_piCongrLeft (fun _ : RL d s N R => su2Haar) (subregionIndexEquiv (s := s) hRU)
  exact (hB.prod (MeasurePreserving.id _)).comp hA


private theorem eSplitRegionalSubregion_symm_apply
    {R U : Finset (Block d N)} (hRU : R ⊆ U)
    (b : RL d s N R → SU2) (z : RegionalRemainder (s := s) R U → SU2) (c : RL d s N U) :
    (eSplitRegionalSubregion hRU).symm (b, z) c =
      if h : blk c.1.1.1.1 ∈ R then b ⟨c.1, h⟩ else z ⟨c, h⟩ := by
  by_cases h : blk c.1.1.1.1 ∈ R <;>
    simp [eSplitRegionalSubregion, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
      subregionIndexEquiv, h] <;> rfl

private noncomputable def regionalSubregionExterior
    (v : Block d N × Fin d → SU2) {R U : Finset (Block d N)} (hRU : R ⊆ U)
    (e : XL d s N U → SU2) (z : RegionalRemainder (s := s) R U → SU2) : XL d s N R → SU2 :=
  extR R (mergeR v U ((eSplitRegionalSubregion hRU).symm ((fun _ => 1), z)) e)

private theorem mergeR_subregion_rejoin
    (v : Block d N × Fin d → SU2) {R U : Finset (Block d N)} (hRU : R ⊆ U)
    (e : XL d s N U → SU2) (a : RL d s N R → SU2) (z : RegionalRemainder (s := s) R U → SU2) :
    mergeR v U ((eSplitRegionalSubregion hRU).symm (a, z)) e =
      mergeR v R a (regionalSubregionExterior v hRU e z) := by
  funext l
  by_cases ha : IsAx l
  · obtain ⟨j, rfl⟩ := ha
    rw [mergeR_axLink, mergeR_axLink]
  by_cases ht : IsTree l
  · rw [mergeR_tree v U _ e ht, mergeR_tree v R _ _ ht]
  let c : FL d s N := ⟨⟨l, ht⟩, ha⟩
  by_cases hR : blk l.1 ∈ R
  · have hc : blk c.1.1.1 ∈ R := hR
    rw [show mergeR v U ((eSplitRegionalSubregion hRU).symm (a, z)) e l =
          (eSplitRegionalSubregion hRU).symm (a, z) ⟨c, hRU hR⟩ from mergeR_block v U ((eSplitRegionalSubregion hRU).symm (a, z)) e ⟨c, hRU hR⟩,
        show mergeR v R a (regionalSubregionExterior v hRU e z) l = a ⟨c, hR⟩ from mergeR_block v R a (regionalSubregionExterior v hRU e z) ⟨c, hR⟩]
    rw [eSplitRegionalSubregion_symm_apply]
    exact dif_pos hc
  · have hc : blk c.1.1.1 ∉ R := hR
    rw [show mergeR v R a (regionalSubregionExterior v hRU e z) l =
        regionalSubregionExterior v hRU e z ⟨c, hR⟩ from mergeR_ext v R a (regionalSubregionExterior v hRU e z) ⟨c, hR⟩]
    change _ = mergeR v U ((eSplitRegionalSubregion hRU).symm ((fun _ => 1), z)) e l
    by_cases hU : blk l.1 ∈ U
    · rw [show mergeR v U ((eSplitRegionalSubregion hRU).symm (a, z)) e l =
            (eSplitRegionalSubregion hRU).symm (a, z) ⟨c, hU⟩ from mergeR_block v U ((eSplitRegionalSubregion hRU).symm (a, z)) e ⟨c, hU⟩,
          show mergeR v U ((eSplitRegionalSubregion hRU).symm ((fun _ => 1), z)) e l =
            (eSplitRegionalSubregion hRU).symm ((fun _ => 1), z) ⟨c, hU⟩ from mergeR_block v U ((eSplitRegionalSubregion hRU).symm ((fun _ => 1), z)) e ⟨c, hU⟩,
          eSplitRegionalSubregion_symm_apply, eSplitRegionalSubregion_symm_apply, dif_neg hc, dif_neg hc]
    · exact (mergeR_ext v U _ e ⟨c, hU⟩).trans (mergeR_ext v U _ e ⟨c, hU⟩).symm


/-- Resampling a subregion under a fixed larger-region Wilson
specification preserves that same specification. -/
theorem lintegral_specKR_regionalHeatBath_of_subset
    (β : ℝ) (v : Block d N × Fin d → SU2) {R U : Finset (Block d N)} (hRU : R ⊆ U)
    (e : XL d s N U → SU2) (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ a, regionalHeatBath β v R F (mergeR v U a e) ∂specKR β v U e) =
      ∫⁻ a, F (mergeR v U a e) ∂specKR β v U e := by
  let Z := RegionalRemainder (s := s) R U
  let E := regionalSubregionExterior v hRU e
  let S := eSplitRegionalSubregion (s := s) hRU
  let W (a : RL d s N U → SU2) := mergeR v U a e
  have hChart := measurePreserving_eSplitRegionalSubregion (s := s) hRU
  have hTransport (G : (Link d s N → SU2) → ℝ≥0∞) (hG : Measurable G) :
      (∫⁻ a, G (W a) ∂specKR β v U e) =
      (specZR β v U e)⁻¹ *
        ∫⁻ z : Z → SU2, ∫⁻ b : RL d s N R → SU2,
          boltz β (mergeR v R b (E z)) * G (mergeR v R b (E z)) ∂prodHaar (RL d s N R)
          ∂prodHaar Z := by
    let H (a : RL d s N U → SU2) := boltz β (W a) * G (W a)
    have hH : Measurable H :=
      (measurable_boltz_mergeR β v U e).mul (hG.comp (measurable_mergeR_left v U e))
    have hMove := hChart.symm.lintegral_comp_emb S.symm.measurableEmbedding H
    have hBase : (∫⁻ a, G (W a) ∂specKR β v U e) =
        (specZR β v U e)⁻¹ * ∫⁻ a, H a ∂prodHaar (RL d s N U) :=
      lintegral_specKR β v U e (fun a => G (W a)) (hG.comp (measurable_mergeR_left v U e))
    rw [hBase]
    have hInt :
        (∫⁻ a, H a ∂prodHaar (RL d s N U)) =
          ∫⁻ p, H (S.symm p) ∂(prodHaar (RL d s N R)).prod (prodHaar Z) := hMove.symm
    change (specZR β v U e)⁻¹ * (∫⁻ a, H a ∂prodHaar (RL d s N U)) = _
    have hFubini :
        (∫⁻ p, H (S.symm p) ∂(prodHaar (RL d s N R)).prod (prodHaar Z)) =
          ∫⁻ z, ∫⁻ b, H (S.symm (b, z)) ∂prodHaar (RL d s N R) ∂prodHaar Z :=
      lintegral_prod_symm _ (hH.comp S.symm.measurable).aemeasurable
    rw [hInt, hFubini]
    refine congrArg ((specZR β v U e)⁻¹ * ·) (lintegral_congr fun z => lintegral_congr fun b => ?_)
    change boltz β (mergeR v U (S.symm (b, z)) e) * G (mergeR v U (S.symm (b, z)) e) = _
    rw [mergeR_subregion_rejoin v hRU e b z]
  change (∫⁻ a, regionalHeatBath β v R F (W a) ∂specKR β v U e) =
    ∫⁻ a, F (W a) ∂specKR β v U e
  rw [hTransport F hF, hTransport (regionalHeatBath β v R F)
    (measurable_regionalHeatBath β v R F hF)]
  refine congrArg ((specZR β v U e)⁻¹ * ·) (lintegral_congr fun z => ?_)
  have hMeas : Measurable (fun b : RL d s N R → SU2 => F (mergeR v R b (E z))) :=
    hF.comp (measurable_mergeR_left v R (E z))
  have hZ := specZR_ne β v R (E z)
  simp only [regionalHeatBath, extR_mergeR]
  rw [lintegral_mul_const _ (measurable_boltz_mergeR β v R (E z)),
    lintegral_specKR β v R (E z) _ hMeas]
  change specZR β v R (E z) *
    ((specZR β v R (E z))⁻¹ * ∫⁻ b, boltz β (mergeR v R b (E z)) *
      F (mergeR v R b (E z)) ∂prodHaar (RL d s N R)) = _
  exact ENNReal.mul_inv_cancel_left hZ.1 hZ.2


/-- The full-field law induced by the exact specification of a region
with its exterior fixed. -/
noncomputable def regionalWilsonFieldLaw (β : ℝ) (v : Block d N × Fin d → SU2)
    (U : Finset (Block d N)) (e : XL d s N U → SU2) : Measure (Link d s N → SU2) :=
  (specKR β v U e).map (fun a => mergeR v U a e)

private theorem measurable_map_wilson_section {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (κ : Kernel X Y) [IsMarkovKernel κ] (G : X × Y → Z) (hG : Measurable G) :
    Measurable (fun x => (κ x).map (fun y => G (x, y))) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hSec (x : X) : Measurable (fun y => G (x, y)) :=
    hG.comp (measurable_const.prodMk measurable_id)
  simp_rw [Measure.map_apply (hSec _) hS]
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) (hG hS)

private theorem map_bind_of_wilson_projections {X Y X' Y' : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    (μ : Measure X) (κ : X → Measure Y) (hκ : Measurable κ)
    (η : X' → Measure Y') (hη : Measurable η)
    (f : Y → Y') (g : X → X') (hf : Measurable f) (hg : Measurable g)
    (hMap : ∀ x, (κ x).map f = η (g x)) :
    (μ.bind κ).map f = (μ.map g).bind η := by
  refine Measure.ext fun S hS => ?_
  have hEval : Measurable (fun x => η x S) := (Measure.measurable_coe hS).comp hη
  rw [Measure.map_apply hf hS, Measure.bind_apply (hf hS) hκ.aemeasurable,
    Measure.bind_apply hS hη.aemeasurable, lintegral_map hEval hg]
  exact lintegral_congr fun x => by rw [← Measure.map_apply hf hS, hMap x]

set_option maxHeartbeats 1500000 in
/-- The coupled regional heat bath retains the entire input pair of
exteriors and reconstructs both exact full-field marginals. The failure
bound concerns the updated free links, with exteriors left in place. -/
theorem exists_regionalWilsonFieldLaw_joint_heatBath {β : ℝ} (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (μ : Measure ((XL d s N R → SU2) × (XL d s N R → SU2))) [IsProbabilityMeasure μ] :
    ∃ Γ : Measure ((Link d s N → SU2) × (Link d s N → SU2)),
      IsProbabilityMeasure Γ ∧
      Γ.map Prod.fst = (μ.map Prod.fst).bind (regionalWilsonFieldLaw (s := s) β v R) ∧
      Γ.map Prod.snd = (μ.map Prod.snd).bind (regionalWilsonFieldLaw (s := s) β v R) ∧
      Γ.map (fun p => (extR R p.1, extR R p.2)) = μ ∧
      Γ.real {p | ∃ c : RL d s N R, p.1 c.1.1.1 ≠ p.2 c.1.1.1} ≤
        (2 * (d : ℝ) * β) * ∫ z, regionalTouchingLinkCost v R z.1 z.2 ∂μ := by
  let X := XL d s N R → SU2
  let Y := RL d s N R → SU2
  let W := Link d s N → SU2
  obtain ⟨κ, hκ, hUpdate⟩ := exists_measurable_specKR_coupling_of_touchingChordSum (s := s) hβ v R
  have hProb (z : X × X) : IsProbabilityMeasure (κ z) := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst MeasurableSet.univ,
      (hUpdate z.1 z.2).1, specKR_univ]⟩
  let H : Kernel (X × X) (Y × Y) := ⟨κ, hκ⟩
  letI : IsMarkovKernel H := ⟨hProb⟩
  let G (p : (X × X) × (Y × Y)) : W × W :=
    (mergeR v R p.2.1 p.1.1, mergeR v R p.2.2 p.1.2)
  have hG : Measurable G :=
    ((measurable_mergeR v R).comp (measurable_snd.fst.prodMk measurable_fst.fst)).prodMk
      ((measurable_mergeR v R).comp (measurable_snd.snd.prodMk measurable_fst.snd))
  have hGSec (z : X × X) : Measurable (fun a => G (z, a)) :=
    hG.comp (measurable_const.prodMk measurable_id)
  let L (z : X × X) := (κ z).map (fun a => G (z, a))
  have hL : Measurable L := measurable_map_wilson_section H G hG
  have hLaw : Measurable (regionalWilsonFieldLaw (s := s) β v R) := by
    let S : Kernel X Y := ⟨specKR β v R, by
      rw [show specKR (s := s) β v R = (fun e => (κ (e, e)).map Prod.fst)
        from funext fun e => (hUpdate e e).1.symm]
      exact (Measure.measurable_map Prod.fst measurable_fst).comp
        (hκ.comp (measurable_id.prodMk measurable_id))⟩
    letI : IsMarkovKernel S := ⟨fun e => ⟨specKR_univ β v R e⟩⟩
    exact measurable_map_wilson_section S (fun z => mergeR v R z.2 z.1)
      ((measurable_mergeR v R).comp measurable_swap)
  let F (p : W × W) := (extR R p.1, extR R p.2)
  have hF : Measurable F :=
    ((measurable_extR R).comp measurable_fst).prodMk ((measurable_extR R).comp measurable_snd)
  let Γ := μ.bind L
  have hLuniv (z : X × X) : L z Set.univ = 1 := by
    letI := hProb z
    simp [L, Measure.map_apply (hGSec z) MeasurableSet.univ]
  have hΓ : IsProbabilityMeasure Γ := ⟨by
    change μ.bind L Set.univ = 1
    rw [Measure.bind_apply MeasurableSet.univ hL.aemeasurable]
    simp [hLuniv]⟩
  refine ⟨Γ, hΓ, ?_, ?_, ?_, ?_⟩
  · refine map_bind_of_wilson_projections μ L hL _ hLaw _ _ measurable_fst measurable_fst fun z => ?_
    change ((κ z).map (fun a => G (z, a))).map Prod.fst = _
    rw [Measure.map_map measurable_fst (hGSec z)]
    change (κ z).map ((fun a => mergeR v R a z.1) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_mergeR_left v R z.1) measurable_fst, (hUpdate z.1 z.2).1]
    rfl
  · refine map_bind_of_wilson_projections μ L hL _ hLaw _ _ measurable_snd measurable_snd fun z => ?_
    change ((κ z).map (fun a => G (z, a))).map Prod.snd = _
    rw [Measure.map_map measurable_snd (hGSec z)]
    change (κ z).map ((fun a => mergeR v R a z.2) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_mergeR_left v R z.2) measurable_snd, (hUpdate z.1 z.2).2.1]
    rfl
  · change Γ.map F = μ
    have hMap (z : X × X) : (L z).map F = Measure.dirac z := by
      change ((κ z).map (fun a => G (z, a))).map F = _
      rw [Measure.map_map hF (hGSec z)]
      have he : F ∘ (fun a => G (z, a)) = fun _ => z := by
        funext a
        simp [F, G, extR_mergeR]
      rw [he]
      letI := hProb z
      simp
    simpa only [Measure.map_id, Measure.bind_dirac] using
      map_bind_of_wilson_projections μ L hL Measure.dirac Measure.measurable_dirac F id
        hF measurable_id hMap
  · let B : Set (W × W) := {p | ∃ c : RL d s N R, p.1 c.1.1.1 ≠ p.2 c.1.1.1}
    let C : Set (Y × Y) := {a | a.1 ≠ a.2}
    have hC : MeasurableSet C := (measurableSet_eq_fun measurable_fst measurable_snd).compl
    have hB : MeasurableSet B := by
      let read (w : W) (c : RL d s N R) := w c.1.1.1
      have hRead : Measurable read := measurable_pi_lambda _ fun _ => measurable_pi_apply _
      have he : B = {p | read p.1 ≠ read p.2} := by
        ext p
        change (∃ c, read p.1 c ≠ read p.2 c) ↔ read p.1 ≠ read p.2
        exact ⟨fun ⟨c, h⟩ he => h (congrFun he c), fun h => by
          by_contra! hEq
          exact h (funext hEq)⟩
      rw [he]
      exact (measurableSet_eq_fun (hRead.comp measurable_fst) (hRead.comp measurable_snd)).compl
    have hEvent (z : X × X) : L z B = κ z C := by
      rw [show L z B = (κ z).map (fun a => G (z, a)) B from rfl, Measure.map_apply (hGSec z) hB]
      congr 1
      ext a
      change (∃ c : RL d s N R, mergeR v R a.1 z.1 c.1.1.1 ≠ mergeR v R a.2 z.2 c.1.1.1) ↔ a.1 ≠ a.2
      simp only [mergeR_block]
      exact ⟨fun ⟨c, h⟩ he => h (congrFun he c), fun h => by
        by_contra! he
        exact h (funext he)⟩
    have hEval : Measurable (fun z => κ z C) := (Measure.measurable_coe hC).comp hκ
    have hDisagree : Γ.real B = ∫ z, (κ z).real C ∂μ := by
      change (μ.bind L B).toReal = _
      rw [Measure.bind_apply hB hL.aemeasurable]
      simp_rw [hEvent]
      exact (integral_toReal hEval.aemeasurable (Filter.Eventually.of_forall fun z => by
        letI := hProb z
        exact (measure_ne_top (κ z) C).lt_top)).symm
    change Γ.real B ≤ _
    rw [hDisagree, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
      ((integrable_regionalTouchingLinkCost v R μ).const_mul _)
      (Filter.Eventually.of_forall fun z => ?_)
    calc
      _ ≤ (Real.exp (β * regionalTouchingChordSum v R z.1 z.2) - 1) /
          (Real.exp (β * regionalTouchingChordSum v R z.1 z.2) + 1) := (hUpdate z.1 z.2).2.2
      _ ≤ β * regionalTouchingChordSum v R z.1 z.2 / 2 :=
        exp_odds_difference_le_half (mul_nonneg hβ (regionalTouchingChordSum_nonneg v R z.1 z.2))
      _ ≤ β * ((4 * (d : ℝ)) * regionalTouchingLinkCost v R z.1 z.2) / 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (regionalTouchingChordSum_le_linkCost v R z.1 z.2) hβ)
          (by norm_num)
      _ = _ := by ring

set_option maxHeartbeats 1500000 in
/-- Two consecutive coupled Wilson updates. The second disagreement pays
the part of its boundary already displaced before the first update and the
overlap of its free exterior with the first region's refilled links. -/
theorem exists_regionalWilsonFieldLaw_two_heatBaths {β : ℝ} (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (U R : Finset (Block d N))
    (μ : Measure ((XL d s N U → SU2) × (XL d s N U → SU2))) [IsProbabilityMeasure μ] :
    ∃ Γ₁ : Measure ((Link d s N → SU2) × (Link d s N → SU2)),
      IsProbabilityMeasure Γ₁ ∧
      Γ₁.map Prod.fst = (μ.map Prod.fst).bind (regionalWilsonFieldLaw (s := s) β v U) ∧
      Γ₁.map Prod.snd = (μ.map Prod.snd).bind (regionalWilsonFieldLaw (s := s) β v U) ∧
      Γ₁.map (fun q => (extR U q.1, extR U q.2)) = μ ∧
      let ν := Γ₁.map (fun q => (extR R q.1, extR R q.2))
      ∃ Γ₂ : Measure ((Link d s N → SU2) × (Link d s N → SU2)),
        IsProbabilityMeasure Γ₂ ∧
        Γ₂.map Prod.fst = (ν.map Prod.fst).bind (regionalWilsonFieldLaw (s := s) β v R) ∧
        Γ₂.map Prod.snd = (ν.map Prod.snd).bind (regionalWilsonFieldLaw (s := s) β v R) ∧
        Γ₂.map (fun q => (extR R q.1, extR R q.2)) = ν ∧
        Γ₂.real (regionalActiveDisagreement (s := s) R) ≤
          (2 * (d : ℝ) * β) *
            ((∫ z, regionalTouchingLinkCost v R
              (regionalNextExteriorBase v U R z.1) (regionalNextExteriorBase v U R z.2) ∂μ) +
            (2 * (((regionalTouchingExteriorLinks (s := s) R).filter
              fun l => blk l.1 ∈ U).card : ℝ)) *
              ((2 * (d : ℝ) * β) * ∫ z, regionalTouchingLinkCost v U z.1 z.2 ∂μ)) := by
  obtain ⟨Γ₁, hΓ₁, h₁, h₂, hExt, hBad⟩ := exists_regionalWilsonFieldLaw_joint_heatBath hβ v U μ
  refine ⟨Γ₁, hΓ₁, h₁, h₂, hExt, ?_⟩
  let F (q : (Link d s N → SU2) × (Link d s N → SU2)) := (extR R q.1, extR R q.2)
  let ν := Γ₁.map F
  letI : IsProbabilityMeasure Γ₁ := hΓ₁
  have hF : Measurable F :=
    ((measurable_extR R).comp measurable_fst).prodMk ((measurable_extR R).comp measurable_snd)
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hF.aemeasurable
  obtain ⟨Γ₂, hΓ₂, h₁', h₂', hExt', hBad'⟩ := exists_regionalWilsonFieldLaw_joint_heatBath hβ v R ν
  refine ⟨Γ₂, hΓ₂, h₁', h₂', hExt', hBad'.trans ?_⟩
  have hM := integrable_regionalTouchingLinkCost v R ν
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show (∫ z, regionalTouchingLinkCost v R z.1 z.2 ∂ν) =
      (∫ q, regionalTouchingLinkCost v R (extR R q.1) (extR R q.2) ∂Γ₁) from
    integral_map hF.aemeasurable hM.aestronglyMeasurable]
  exact integral_regionalNextTouchingCost_le v U R Γ₁ μ hExt hBad

/-- Regional DLR inside a larger fixed-exterior Wilson specification. -/
theorem lintegral_regionalWilsonFieldLaw_heatBath_of_subset
    (β : ℝ) (v : Block d N × Fin d → SU2) {R U : Finset (Block d N)}
    (hRU : R ⊆ U) (e : XL d s N U → SU2)
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ W, F W ∂regionalWilsonFieldLaw β v U e) =
      ∫⁻ W, regionalHeatBath β v R F W ∂regionalWilsonFieldLaw β v U e := by
  unfold regionalWilsonFieldLaw
  rw [lintegral_map hF (measurable_mergeR_left v U e),
    lintegral_map (measurable_regionalHeatBath β v R F hF) (measurable_mergeR_left v U e)]
  exact (lintegral_specKR_regionalHeatBath_of_subset β v hRU e F hF).symm

/-- Conditional DLR under a fixed exterior of the larger region.
The retained subregion exterior observation can be arbitrary. -/
theorem lintegral_regionalWilsonFieldLaw_heatBath_cond_of_subset
    (β : ℝ) (v : Block d N × Fin d → SU2) {R U : Finset (Block d N)}
    (hRU : R ⊆ U) (e : XL d s N U → SU2)
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F)
    (G : (XL d s N R → SU2) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ W, F W * G (extR R W) ∂regionalWilsonFieldLaw β v U e) =
      ∫⁻ W, regionalHeatBath β v R F W * G (extR R W) ∂regionalWilsonFieldLaw β v U e := by
  have hT : Measurable (fun W : Link d s N → SU2 => F W * G (extR R W)) :=
    hF.mul (hG.comp (measurable_extR R))
  rw [lintegral_regionalWilsonFieldLaw_heatBath_of_subset β v hRU e _ hT]
  refine lintegral_congr fun W => ?_
  simp only [regionalHeatBath, extR_mergeR]
  exact lintegral_mul_const _ (hF.comp (measurable_mergeR_left v R _))


/-- The thermal hot-shell bound holds inside a larger Wilson region
whose exterior is fixed arbitrarily. The observation can involve any
measurable part of the smaller region's exterior. -/
theorem regionalWilsonFieldLaw_thermal_hot_region_cheap_shell_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    {R U : Finset (Block d N)} (hRU : R ⊆ U) (e : XL d s N U → SU2)
    {u : ℝ} (hu : 0 ≤ u) (G : Set (XL d s N R → SU2)) (hG : MeasurableSet G) :
    regionalWilsonFieldLaw β (fun _ => 1) U e
      ({W | u < (∑ q ∈ R, Tloc q W) ∧
        regionalThermalShellFactor d s * (∑ b ∈ outerShell R, Tloc b W) ≤ ∑ q ∈ R, Tloc q W} ∩
        extR R ⁻¹' G) ≤
      ENNReal.ofReal (Real.exp (-(β * u / 12)) *
        regionalThermalEntropy d s ^ (R.card * (d * s ^ d))) *
        regionalWilsonFieldLaw β (fun _ => 1) U e (extR R ⁻¹' G) :=
  measure_thermal_hot_region_cheap_shell_le (regionalWilsonFieldLaw β (fun _ => 1) U e)
    hs hd hβ R hu (lintegral_regionalWilsonFieldLaw_heatBath_cond_of_subset β (fun _ => 1) hRU e) G hG

set_option maxHeartbeats 1000000 in
/-- A collar of thermal stopping rates is valid inside an arbitrary
fixed-exterior Wilson specification if the protected radius lies inside
the updated region. -/
theorem regionalWilsonFieldLaw_thermal_shellGrowth_le_of_terminal_cap
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    (U : Finset (Block d N)) (e : XL d s N U → SU2)
    (A : Finset (Block d N)) (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
    let F := regionalThermalShellFactor d s
    let r : ℝ := 1 + F⁻¹
    R k ⊆ U →
    (A.card : ℝ) * (2 * (k : ℝ) + 1) ^ d * (8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d) ≤ r ^ k * u →
    ∀ (G : Set (XL d s N (R k) → SU2)), MeasurableSet G →
      regionalWilsonFieldLaw β (fun _ => 1) U e
        ({W | u < ∑ q ∈ A, Tloc q W} ∩ extR (R k) ⁻¹' G) ≤
      (∑ j ∈ Finset.range k,
        ENNReal.ofReal (Real.exp (-(β * (r ^ j * u) / 12)) *
          regionalThermalEntropy d s ^ (A.card * (2 * j + 1) ^ d * (d * s ^ d)))) *
        regionalWilsonFieldLaw β (fun _ => 1) U e (extR (R k) ⁻¹' G) := by
  classical
  let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
  let F := regionalThermalShellFactor d s
  let r : ℝ := 1 + F⁻¹
  change R k ⊆ U → _ → ∀ (G : Set (XL d s N (R k) → SU2)), _
  intro hRU hBudget G hG
  let D := 8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d
  have hCap (W : Link d s N → SU2) : (∑ q ∈ R k, Tloc q W) ≤ r ^ k * u := by
    have hVol : ((R k).card : ℝ) ≤ (A.card : ℝ) * (2 * (k : ℝ) + 1) ^ d := by
      exact_mod_cast card_shellGrowthRegion_le A k
    calc
      (∑ q ∈ R k, Tloc q W) ≤ ∑ _q ∈ R k, D :=
        Finset.sum_le_sum fun q _ => Tloc_le_block_cap q W
      _ = ((R k).card : ℝ) * D := by simp [nsmul_eq_mul]
      _ ≤ (A.card : ℝ) * (2 * (k : ℝ) + 1) ^ d * D :=
        mul_le_mul_of_nonneg_right hVol (by positivity)
      _ ≤ r ^ k * u := hBudget
  have hEmpty : {W : Link d s N → SU2 | r ^ k * u < ∑ q ∈ R k, Tloc q W} = ∅ := by
    ext W
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact not_lt_of_ge (hCap W)
  have hF : 0 < F := by
    have hLen : 0 < regLen d s := by
      unfold regLen
      exact Nat.mul_pos (by omega) (by omega)
    have : 0 < (regLen d s : ℝ) := by exact_mod_cast hLen
    have : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    dsimp only [F, regionalThermalShellFactor]
    positivity
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  let rate (j : ℕ) := ENNReal.ofReal (Real.exp (-(β * (r ^ j * u) / 12)) *
    regionalThermalEntropy d s ^ ((R j).card * (d * s ^ d)))
  have hR : Monotone R := monotone_nat_of_le_succ fun j => by
    rw [show R (j + 1) = R j ∪ outerShell (R j) from Function.iterate_succ_apply' _ _ _]
    exact Finset.subset_union_left
  let μ := regionalWilsonFieldLaw β (fun _ => 1) U e
  have h := measure_shellGrowth_of_stopping_bound μ A u F hF k rate
    (fun j hj G hG => regionalWilsonFieldLaw_thermal_hot_region_cheap_shell_le hs hd hβ
      ((hR hj.le).trans hRU) e (mul_nonneg (pow_nonneg hr _) hu) G hG) G hG
  change _ ≤ _ + μ
    ({W | r ^ k * u < ∑ q ∈ R k, Tloc q W} ∩ extR (R k) ⁻¹' G) at h
  rw [hEmpty, Set.empty_inter, measure_empty, add_zero] at h
  refine h.trans (mul_le_mul_left (Finset.sum_le_sum fun j _ => ?_) _)
  apply ENNReal.ofReal_le_ofReal
  have hCount := Nat.mul_le_mul_right (d * s ^ d) (card_shellGrowthRegion_le A j)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (show 1 ≤ regionalThermalEntropy d s from le_max_left _ _) hCount) (Real.exp_nonneg _)


/-- Exponential hot-seed suppression inside a protected collar under
the exact regional Wilson law with a fixed arbitrary exterior. -/
theorem regionalWilsonFieldLaw_thermal_shellGrowth_le_exponential
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    (U : Finset (Block d N)) (e : XL d s N U → SU2)
    (A : Finset (Block d N)) (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
    let r : ℝ := 1 + (regionalThermalShellFactor d s)⁻¹
    let M := regionalThermalEntropy d s
    R k ⊆ U →
    (A.card : ℝ) * (2 * (k : ℝ) + 1) ^ d * (8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d) ≤ r ^ k * u →
    (∀ j < k, (↑(A.card * (2 * j + 1) ^ d * (d * s ^ d)) : ℝ) * Real.log M ≤
      β * u / 24 * r ^ j) →
    Real.log 2 ≤ β * u / 24 * (r - 1) →
    ∀ (G : Set (XL d s N (R k) → SU2)), MeasurableSet G →
      regionalWilsonFieldLaw β (fun _ => 1) U e
        ({W | u < ∑ q ∈ A, Tloc q W} ∩ extR (R k) ⁻¹' G) ≤
      ENNReal.ofReal (2 * Real.exp (-(β * u / 24))) *
        regionalWilsonFieldLaw β (fun _ => 1) U e (extR (R k) ⁻¹' G) := by
  let R (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
  let r : ℝ := 1 + (regionalThermalShellFactor d s)⁻¹
  let M := regionalThermalEntropy d s
  change R k ⊆ U → _ → _ → _ → ∀ (G : Set (XL d s N (R k) → SU2)), _
  intro hRU hBudget hEntropy hStep G hG
  have hr : 1 ≤ r := by
    dsimp only [r]
    exact le_add_of_nonneg_right (inv_nonneg.mpr (by unfold regionalThermalShellFactor; positivity))
  have hM : 1 ≤ M := le_max_left _ _
  have hx : 0 ≤ β * u / 24 := div_nonneg (mul_nonneg (zero_le_one.trans hβ) hu) (by norm_num)
  have h := regionalWilsonFieldLaw_thermal_shellGrowth_le_of_terminal_cap hs hd hβ U e A u hu k hRU hBudget G hG
  refine h.trans (mul_le_mul_left ?_ _)
  have hSum := thermal_stopping_sum_le k (β * u / 24) r M hx hr hM
    (fun j => A.card * (2 * j + 1) ^ d * (d * s ^ d)) hEntropy hStep
  change (∑ j ∈ Finset.range k,
    ENNReal.ofReal (Real.exp (-(β * (r ^ j * u) / 12)) *
      M ^ (A.card * (2 * j + 1) ^ d * (d * s ^ d)))) ≤ _
  simp_rw [show ∀ j : ℕ, -(β * (r ^ j * u) / 12) = -(2 * (β * u / 24) * r ^ j) by
    intro j; ring]
  exact hSum

set_option maxHeartbeats 1000000 in
/-- A fixed-exterior Wilson specification suppresses prescribed hot
blocks with a thermal threshold and a protective radius independent of
both the exterior data and the size of the enclosing finite volume. -/
theorem exists_thermal_hot_blocks_in_regional_field_uniform_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∀ {θ : ℝ}, 0 < θ →
      ∃ k : ℕ, ∀ {β : ℝ}, 1 ≤ β → K ≤ β * θ →
        ∀ (volume : ℕ) [NeZero volume] (U : Finset (Block d volume)) (e : XL d s volume U → SU2)
        (A : Finset (Block d volume)), A.Nonempty →
        let R := (fun S => S ∪ outerShell S)^[k] A
        R ⊆ U →
        ∀ (G : Set (XL d s volume R → SU2)), MeasurableSet G →
          regionalWilsonFieldLaw β (fun _ => 1) U e
            ({W | ∀ q ∈ A, θ < Tloc q W} ∩ extR R ⁻¹' G) ≤
          ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / 24))) *
            regionalWilsonFieldLaw β (fun _ => 1) U e (extR R ⁻¹' G) := by
  obtain ⟨K, hK, hParams⟩ := exists_thermal_radius_parameters hs hd
  refine ⟨K, hK, ?_⟩
  intro θ hθ
  obtain ⟨k, hk⟩ := hParams hθ
  refine ⟨k, ?_⟩
  intro β hβ hCut volume _ U e A hA
  let R := (fun S => S ∪ outerShell S)^[k] A
  change R ⊆ U → ∀ (G : Set (XL d s volume R → SU2)), _
  intro hRU G hG
  let m : ℝ := A.card
  let u := m * θ
  have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) hθ.le
  obtain ⟨hBudget, hEntropy, hStep⟩ := hk hβ hCut A.card hA.card_pos
  have hSubset : {W : Link d s volume → SU2 | ∀ q ∈ A, θ < Tloc q W} ∩ extR R ⁻¹' G ⊆
      {W | u < ∑ q ∈ A, Tloc q W} ∩ extR R ⁻¹' G := by
    intro W hW
    have hSum := Finset.sum_lt_sum_of_nonempty hA (fun q hq => hW.1 q hq)
    have hsum : u < ∑ q ∈ A, Tloc q W := by
      simpa only [u, m, Finset.sum_const, nsmul_eq_mul] using hSum
    exact ⟨hsum, hW.2⟩
  exact (measure_mono hSubset).trans
    (regionalWilsonFieldLaw_thermal_shellGrowth_le_exponential hs hd hβ U e A u hu k
      hRU hBudget hEntropy hStep G hG)


/-- Fixed-volume specialization of the uniform fixed-exterior bound. -/
theorem exists_thermal_hot_blocks_in_regional_field_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∀ {β θ : ℝ}, 1 ≤ β → 0 < θ → K ≤ β * θ →
      ∃ k : ℕ, ∀ (U : Finset (Block d N)) (e : XL d s N U → SU2)
        (A : Finset (Block d N)), A.Nonempty →
        let R := (fun S => S ∪ outerShell S)^[k] A
        R ⊆ U →
        ∀ (G : Set (XL d s N R → SU2)), MeasurableSet G →
          regionalWilsonFieldLaw β (fun _ => 1) U e
            ({W | ∀ q ∈ A, θ < Tloc q W} ∩ extR R ⁻¹' G) ≤
          ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / 24))) *
            regionalWilsonFieldLaw β (fun _ => 1) U e (extR R ⁻¹' G) := by
  obtain ⟨K, hK, hUniform⟩ := exists_thermal_hot_blocks_in_regional_field_uniform_le hs hd
  refine ⟨K, hK, ?_⟩
  intro β θ hβ hθ hCut
  obtain ⟨k, hk⟩ := hUniform hθ
  exact ⟨k, hk hβ hCut N⟩

set_option maxHeartbeats 1000000 in
private theorem measurable_exteriorChordBudget (R : Finset (Block d N)) :
    Measurable (exteriorChordBudget (s := s) R) := by
  classical
  let v : Block d N × Fin d → SU2 := fun _ => 1
  let a : RL d s N R → SU2 := fun _ => 1
  have hM : Measurable (fun e : XL d s N R → SU2 => mergeR v R a e) :=
    (measurable_mergeR v R).comp (measurable_const.prodMk measurable_id)
  unfold exteriorChordBudget
  refine Finset.measurable_sum _ fun l _ => ?_
  by_cases h : ∃ (x : Site d s N) (μ ν : Fin d) (i : Fin 4), TchR R x μ ν ∧ linkPos x μ ν i = l
  · simp only [if_pos h, qd_one_sq, chord]
    have hA : Measurable (fun e : XL d s N R → SU2 => (mergeR v R a e l).a0) :=
      SU2.measurable_a0.comp ((measurable_pi_apply l).comp hM)
    exact measurable_const.mul (measurable_const.sub hA)
  · simp only [if_neg h]
    exact measurable_const

private theorem measurable_hot_exterior_budget_event
    (R : Finset (Block d N)) (u : ℝ) :
    MeasurableSet {W : Link d s N → SU2 | u < (∑ q ∈ R, Tloc q W) ∧
      480 * (d : ℝ) * exteriorChordBudget R (extR R W) ≤ ∑ q ∈ R, Tloc q W} := by
  have hE : Measurable (fun W : Link d s N → SU2 => ∑ q ∈ R, Tloc q W) :=
    Finset.measurable_sum _ fun q _ => (continuous_Tloc q).measurable
  exact (measurableSet_lt measurable_const hE).inter
    (measurableSet_le (measurable_const.mul ((measurable_exteriorChordBudget R).comp (measurable_extR R))) hE)

set_option maxHeartbeats 1000000 in
/-- The exact fixed-exterior Wilson law has the thermal rate when the
actual exterior chord budget is covered by the regional action. -/
theorem regionalWilsonFieldLaw_thermal_hot_region_exterior_budget_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    {R U : Finset (Block d N)} (hRU : R ⊆ U) (eU : XL d s N U → SU2)
    {u : ℝ} (hu : 0 ≤ u) (G : Set (XL d s N R → SU2)) (hG : MeasurableSet G) :
    regionalWilsonFieldLaw β (fun _ => 1) U eU
      ({W | u < (∑ q ∈ R, Tloc q W) ∧
        480 * (d : ℝ) * exteriorChordBudget R (extR R W) ≤ ∑ q ∈ R, Tloc q W} ∩ extR R ⁻¹' G) ≤
      ENNReal.ofReal (Real.exp (-(β * u / 12)) *
        regionalThermalEntropy d s ^ (R.card * (d * s ^ d))) *
        regionalWilsonFieldLaw β (fun _ => 1) U eU (extR R ⁻¹' G) := by
  let v : Block d N × Fin d → SU2 := fun _ => 1
  let μ := regionalWilsonFieldLaw β v U eU
  let E (W : Link d s N → SU2) := ∑ q ∈ R, Tloc q W
  let A := {W | u < E W ∧ 480 * (d : ℝ) * exteriorChordBudget R (extR R W) ≤ E W}
  have hAm : MeasurableSet A := measurable_hot_exterior_budget_event R u
  let M := regionalThermalEntropy d s
  have hM : 1 ≤ M := le_max_left _ _
  have hβp : 0 ≤ β := by linarith
  refine measure_event_le_of_regional_tail μ β v R
    (lintegral_regionalWilsonFieldLaw_heatBath_cond_of_subset β v hRU eU) A hAm G hG _ fun e => ?_
  let t := max (u / 3) (80 * (d : ℝ) * exteriorChordBudget R e)
  have ht : 80 * (d : ℝ) * exteriorChordBudget R e ≤ t := le_max_right _ _
  have hSub : (fun a => mergeR v R a e) ⁻¹' A ⊆ {a | t < TR R (mergeR v R a e)} := by
    intro a ha
    let W := mergeR v R a e
    have hA : u < E W ∧ 480 * (d : ℝ) * exteriorChordBudget R (extR R W) ≤ E W := ha
    have hR : E W ≤ 3 * TR R W := sum_Tloc_le_TR R W
    rw [show extR R W = e from extR_mergeR v R a e] at hA
    change t < TR R W
    apply max_lt
    · linarith only [hA.1, hR]
    · linarith only [hA.1, hA.2, hu, hR]
  refine (measure_mono hSub).trans ((specKR_TR_tail_le_thermal hs hd hβ R e t ht).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  change Real.exp (-(β * t / 4)) * M ^ Fintype.card (RL d s N R) ≤
    Real.exp (-(β * u / 12)) * M ^ (R.card * (d * s ^ d))
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (pow_le_pow_right₀ hM (card_RL_le R))
    (pow_nonneg (zero_le_one.trans hM) _) (Real.exp_nonneg _)
  have hScaled := mul_le_mul_of_nonneg_left (show u / 3 ≤ t from le_max_left _ _) hβp
  linarith only [hScaled]


set_option maxHeartbeats 1000000 in
/-- In a fixed-exterior Wilson specification, cold pins on the outer
shell pay their squared chord cap. The active shell pays only its
realized action. -/
theorem regionalWilsonFieldLaw_thermal_hot_region_with_cold_pins_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    {R U : Finset (Block d N)} (hRU : R ⊆ U) (eU : XL d s N U → SU2)
    (ε : ℝ) (hCold : ∀ c : XL d s N U, blk c.1.1.1.1 ∈ outerShell R → qd (eU c) SU2.one ≤ ε)
    {u : ℝ} (hu : 0 ≤ u) (G : Set (XL d s N R → SU2)) (hG : MeasurableSet G) :
    let L : ℝ := (regLen d s : ℝ) * s
    regionalWilsonFieldLaw β (fun _ => 1) U eU
      ({W | u < (∑ q ∈ R, Tloc q W) ∧
        480 * (d : ℝ) * (d * (s : ℝ) ^ d) *
          (∑ b ∈ outerShell R, if b ∈ U then 2 * L ^ 2 * Tloc b W else ε ^ 2) ≤
            ∑ q ∈ R, Tloc q W} ∩ extR R ⁻¹' G) ≤
      ENNReal.ofReal (Real.exp (-(β * u / 12)) *
        regionalThermalEntropy d s ^ (R.card * (d * s ^ d))) *
        regionalWilsonFieldLaw β (fun _ => 1) U eU (extR R ⁻¹' G) := by
  classical
  let v : Block d N × Fin d → SU2 := fun _ => 1
  let μ := regionalWilsonFieldLaw β v U eU
  let L : ℝ := (regLen d s : ℝ) * s
  let E (W : Link d s N → SU2) := ∑ q ∈ R, Tloc q W
  let B (W : Link d s N → SU2) :=
    ∑ b ∈ outerShell R, if b ∈ U then 2 * L ^ 2 * Tloc b W else ε ^ 2
  let A := {W | u < E W ∧ 480 * (d : ℝ) * (d * (s : ℝ) ^ d) * B W ≤ E W}
  let A' := {W | u < E W ∧ 480 * (d : ℝ) * exteriorChordBudget R (extR R W) ≤ E W}
  let Obs := extR R ⁻¹' G
  have hE : Measurable E :=
    Finset.measurable_sum _ fun q _ => (continuous_Tloc q).measurable
  have hB : Measurable B := by
    refine Finset.measurable_sum _ fun b _ => ?_
    by_cases hb : b ∈ U
    · simp only [if_pos hb]
      exact measurable_const.mul (continuous_Tloc b).measurable
    · simp only [if_neg hb]
      exact measurable_const
  have hA : MeasurableSet A := (measurableSet_lt measurable_const hE).inter
    (measurableSet_le (measurable_const.mul hB) hE)
  have hA' : MeasurableSet A' := measurable_hot_exterior_budget_event R u
  have hObs : MeasurableSet Obs := measurable_extR R hG
  have hCompare : μ (A ∩ Obs) ≤ μ (A' ∩ Obs) := by
    dsimp only [μ, regionalWilsonFieldLaw]
    rw [Measure.map_apply (measurable_mergeR_left v U eU) (hA.inter hObs),
      Measure.map_apply (measurable_mergeR_left v U eU) (hA'.inter hObs)]
    refine measure_mono fun a ha => ?_
    let W := mergeR v U a eU
    have ha' : W ∈ A ∩ Obs := ha
    have hColdW (l : Link d s N) (hl : IsFree l) (hshell : blk l.1 ∈ outerShell R)
        (hout : blk l.1 ∉ U) : qd (W l) SU2.one ≤ ε := by
      let c : XL d s N U := ⟨⟨⟨l, hl.1⟩, hl.2⟩, hout⟩
      rw [show W l = eU c from mergeR_ext v U a eU c]
      exact hCold c hshell
    have hQ := exteriorChordBudget_le_active_shell_add_cold_pins R U W
      (fun _ hl => mergeR_tree v U a eU hl) (fun j => mergeR_axLink v U a eU j) ε hColdW
    change exteriorChordBudget R (extR R W) ≤ (d * (s : ℝ) ^ d) * B W at hQ
    have hScaled := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 480 * (d : ℝ) by positivity)
    refine ⟨⟨ha'.1.1, ?_⟩, ha'.2⟩
    exact hScaled.trans (by simpa only [mul_assoc] using ha'.1.2)
  exact hCompare.trans (regionalWilsonFieldLaw_thermal_hot_region_exterior_budget_le hs hd hβ hRU eU hu G hG)

private theorem closedCollar_mono {R S : Finset (Block d N)} (hRS : R ⊆ S) :
    R ∪ outerShell R ⊆ S ∪ outerShell S := by
  classical
  intro b hb
  rcases Finset.mem_union.mp hb with hb | hb
  · exact Finset.mem_union_left _ (hRS hb)
  · obtain ⟨_, _, q, hq, hCol⟩ := Finset.mem_filter.mp hb
    by_cases hbS : b ∈ S
    · exact Finset.mem_union_left _ hbS
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hbS, q, hRS hq, hCol⟩)

/-- Collar expansion within an active region leaves its fixed pins
out of the set of variables resampled. -/
noncomputable def activeCollarRegion (U A : Finset (Block d N)) (k : ℕ) : Finset (Block d N) :=
  (fun R => R ∪ (outerShell R ∩ U))^[k] A

theorem activeCollarRegion_succ (U A : Finset (Block d N)) (k : ℕ) :
    activeCollarRegion U A (k + 1) =
      activeCollarRegion U A k ∪ (outerShell (activeCollarRegion U A k) ∩ U) :=
  Function.iterate_succ_apply' _ _ _

theorem activeCollarRegion_subset_active
    (U A : Finset (Block d N)) (hA : A ⊆ U) (k : ℕ) :
    activeCollarRegion U A k ⊆ U := by
  induction k with
  | zero => exact hA
  | succ k ih =>
    rw [activeCollarRegion_succ]
    exact Finset.union_subset ih Finset.inter_subset_right

theorem activeCollarRegion_subset_closed
    (U A : Finset (Block d N)) (k : ℕ) :
    activeCollarRegion U A k ⊆ (fun R => R ∪ outerShell R)^[k] A := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih =>
    rw [activeCollarRegion_succ, Function.iterate_succ_apply']
    exact (Finset.union_subset_union (Finset.Subset.refl _) Finset.inter_subset_left).trans
      (closedCollar_mono ih)

theorem outerShell_activeCollarRegion_subset_closed_succ
    (U A : Finset (Block d N)) (k : ℕ) :
    outerShell (activeCollarRegion U A k) ⊆ (fun R => R ∪ outerShell R)^[k + 1] A := by
  rw [Function.iterate_succ_apply']
  exact Finset.subset_union_right.trans (closedCollar_mono (activeCollarRegion_subset_closed U A k))

private theorem activeCollarRegion_sum_succ
    (U A : Finset (Block d N)) (j : ℕ) (W : Link d s N → SU2) :
    (∑ b ∈ activeCollarRegion U A (j + 1), Tloc b W) =
      (∑ b ∈ activeCollarRegion U A j, Tloc b W) +
      ∑ b ∈ outerShell (activeCollarRegion U A j) ∩ U, Tloc b W := by
  classical
  rw [activeCollarRegion_succ, Finset.sum_union]
  refine Finset.disjoint_left.mpr fun b hb hShell => ?_
  exact ((Finset.mem_filter.mp (Finset.mem_inter.mp hShell).1).2.1) hb

private theorem shell_cold_budget_split
    (R U : Finset (Block d N)) (W : Link d s N → SU2) (L ε : ℝ) :
    (∑ b ∈ outerShell R, if b ∈ U then 2 * L ^ 2 * Tloc b W else ε ^ 2) =
      2 * L ^ 2 * (∑ b ∈ outerShell R ∩ U, Tloc b W) +
        (((outerShell R) \ U).card : ℝ) * ε ^ 2 := by
  classical
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]

private theorem card_outerShell_activeCollarRegion_sdiff_le
    (U A : Finset (Block d N)) (j : ℕ) :
    ((outerShell (activeCollarRegion U A j)) \ U).card ≤ A.card * (2 * (j + 1) + 1) ^ d := by
  classical
  exact (Finset.card_le_card Finset.sdiff_subset).trans
    ((Finset.card_le_card (outerShell_activeCollarRegion_subset_closed_succ U A j)).trans
      (card_shellGrowthRegion_le A (j + 1)))

set_option maxHeartbeats 1000000 in
/-- Thermal stopping inside an active collar can go around fixed cold
pins. The only fixed exterior links constrained are those read by the
shells visited before the protected radius. -/
theorem regionalWilsonFieldLaw_thermal_activeCollar_le_of_terminal_cap
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    (U : Finset (Block d N)) (e : XL d s N U → SU2)
    (A : Finset (Block d N)) (hA : A ⊆ U) (u : ℝ) (hu : 0 ≤ u) (ε : ℝ) (k : ℕ) :
    let R := activeCollarRegion U A
    let F := 2 * regionalThermalShellFactor d s
    let r : ℝ := 1 + F⁻¹
    (∀ j < k, ∀ c : XL d s N U, blk c.1.1.1.1 ∈ outerShell (R j) → qd (e c) SU2.one ≤ ε) →
    (∀ j < k, 960 * (d : ℝ) * (d * (s : ℝ) ^ d) *
      (((outerShell (R j)) \ U).card : ℝ) * ε ^ 2 ≤ r ^ j * u) →
    ((R k).card : ℝ) * (8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d) ≤ r ^ k * u →
    ∀ (G : Set (XL d s N (R k) → SU2)), MeasurableSet G →
      regionalWilsonFieldLaw β (fun _ => 1) U e
        ({W | u < ∑ q ∈ A, Tloc q W} ∩ extR (R k) ⁻¹' G) ≤
      (∑ j ∈ Finset.range k, ENNReal.ofReal (Real.exp (-(β * (r ^ j * u) / 12)) *
        regionalThermalEntropy d s ^ ((R j).card * (d * s ^ d)))) *
        regionalWilsonFieldLaw β (fun _ => 1) U e (extR (R k) ⁻¹' G) := by
  classical
  let R := activeCollarRegion U A
  let F := 2 * regionalThermalShellFactor d s
  let r : ℝ := 1 + F⁻¹
  let L : ℝ := (regLen d s : ℝ) * s
  let μ := regionalWilsonFieldLaw β (fun _ => 1) U e
  change (∀ j < k, ∀ c : XL d s N U, _) → _ → _ →
    ∀ (G : Set (XL d s N (R k) → SU2)), _
  intro hCold hPins hBudget G hG
  let E (j : ℕ) (W : Link d s N → SU2) := ∑ b ∈ R j, Tloc b W
  let B (j : ℕ) (W : Link d s N → SU2) := ∑ b ∈ outerShell (R j) ∩ U, Tloc b W
  let Stop (j : ℕ) : Set (Link d s N → SU2) :=
    {W | r ^ j * u < E j W ∧ F * B j W ≤ E j W}
  let Hot : Set (Link d s N → SU2) := {W | u < ∑ b ∈ A, Tloc b W}
  let End : Set (Link d s N → SU2) := {W | r ^ k * u < E k W}
  let rate (j : ℕ) := ENNReal.ofReal (Real.exp (-(β * (r ^ j * u) / 12)) *
    regionalThermalEntropy d s ^ ((R j).card * (d * s ^ d)))
  have hF : 0 < F := by
    have hLen : 0 < regLen d s := by unfold regLen; exact Nat.mul_pos (by omega) (by omega)
    have : 0 < (regLen d s : ℝ) := by exact_mod_cast hLen
    have : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    dsimp only [F, regionalThermalShellFactor]
    positivity
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hR : Monotone R := monotone_nat_of_le_succ fun j => by
    change activeCollarRegion U A j ⊆ activeCollarRegion U A (j + 1)
    rw [activeCollarRegion_succ]
    exact Finset.subset_union_left
  have hCover (W) (hW : W ∈ Hot) : (∃ j < k, W ∈ Stop j) ∨ W ∈ End :=
    thermal_energy_stops_or_grows (fun j => E j W) (fun j => B j W) F u hF
      (fun j => activeCollarRegion_sum_succ U A j W) k hW
  have hEnd : End = ∅ := by
    ext W
    simp only [End, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    apply not_lt_of_ge
    calc
      E k W ≤ ∑ _q ∈ R k, (8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d) :=
        Finset.sum_le_sum fun q _ => Tloc_le_block_cap q W
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := hBudget
  have hStop (j : ℕ) (hj : j < k) (G' : Set (XL d s N (R j) → SU2)) (hG' : MeasurableSet G') :
      μ (Stop j ∩ extR (R j) ⁻¹' G') ≤ rate j * μ (extR (R j) ⁻¹' G') := by
    refine (measure_mono ?_).trans
      (regionalWilsonFieldLaw_thermal_hot_region_with_cold_pins_le hs hd hβ
        (activeCollarRegion_subset_active U A hA j) e ε (hCold j hj)
        (mul_nonneg (pow_nonneg hr _) hu) G' hG')
    intro W hW
    have hA₁ : r ^ j * u < E j W := hW.1.1
    have hA₂ : F * B j W ≤ E j W := hW.1.2
    refine ⟨⟨hA₁, ?_⟩, hW.2⟩
    change 480 * (d : ℝ) * (d * (s : ℝ) ^ d) *
      (∑ b ∈ outerShell (R j), if b ∈ U then 2 * L ^ 2 * Tloc b W else ε ^ 2) ≤ E j W
    rw [shell_cold_budget_split]
    have hColdCost := hPins j hj
    dsimp only [F, regionalThermalShellFactor] at hA₂
    change 2 * (480 * (d : ℝ) * (2 * L ^ 2 * d * (s : ℝ) ^ d)) * B j W ≤ E j W at hA₂
    change 480 * (d : ℝ) * (d * (s : ℝ) ^ d) *
      (2 * L ^ 2 * B j W + (((outerShell (R j)) \ U).card : ℝ) * ε ^ 2) ≤ E j W
    linarith only [hA₁, hA₂, hColdCost]
  have h := measure_stopping_union_of_nested_regions μ R hR Hot End Stop k rate hCover hStop G hG
  rw [hEnd, Set.empty_inter, measure_empty, add_zero] at h
  exact h

open scoped Topology in
set_option maxHeartbeats 1000000 in
/-- A prescribed hot set remains thermally suppressed when the protected
collar has holes occupied by fixed cold pins. Only fixed links within the
full protected collar need to be cold. -/
theorem exists_thermal_hot_blocks_with_cold_pins_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∃ P > (0 : ℝ),
      ∀ {θ : ℝ}, 0 < θ →
      ∃ k : ℕ, ∀ {β ε : ℝ}, 1 ≤ β → K ≤ β * θ → P * ε ^ 2 ≤ θ →
        ∀ (volume : ℕ) [NeZero volume]
        (U : Finset (Block d volume)) (e : XL d s volume U → SU2)
        (A : Finset (Block d volume)), A.Nonempty → A ⊆ U →
        let Q := (fun S => S ∪ outerShell S)^[k] A
        let R := activeCollarRegion U A k
        (∀ c : XL d s volume U, blk c.1.1.1.1 ∈ Q → qd (e c) SU2.one ≤ ε) →
        ∀ (G : Set (XL d s volume R → SU2)), MeasurableSet G →
          regionalWilsonFieldLaw β (fun _ => 1) U e
            ({W | ∀ q ∈ A, θ < Tloc q W} ∩ extR R ⁻¹' G) ≤
          ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / 24))) *
            regionalWilsonFieldLaw β (fun _ => 1) U e (extR R ⁻¹' G) := by
  let F := 2 * regionalThermalShellFactor d s
  let r : ℝ := 1 + F⁻¹
  have hLen : 0 < regLen d s := by unfold regLen; exact Nat.mul_pos (by omega) (by omega)
  have hLen' : 0 < (regLen d s : ℝ) := by exact_mod_cast hLen
  have hs' : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hF : 0 < F := by dsimp only [F, regionalThermalShellFactor]; positivity
  have hr : 1 < r := lt_add_of_pos_right _ (inv_pos.mpr hF)
  have hrp : 0 < r := zero_lt_one.trans hr
  obtain ⟨K, hK, hParams⟩ := exists_thermal_radius_parameters_for_rate hs hd r hr
  obtain ⟨S₀, hS₀⟩ := (tending_collar_ratio d hr).bddAbove_range
  let S := max 1 S₀
  have hS : 0 < S := zero_lt_one.trans_le (le_max_left _ _)
  let P := 960 * (d : ℝ) * (d * (s : ℝ) ^ d) * S * r
  have hP : 0 < P := by dsimp only [P]; positivity
  refine ⟨K, hK, P, hP, ?_⟩
  intro θ hθ
  obtain ⟨k, hk⟩ := hParams hθ
  refine ⟨k, ?_⟩
  intro β ε hβ hCut hPinScale volume _ U e A hA hAU
  let Q (j : ℕ) := (fun S => S ∪ outerShell S)^[j] A
  let R := activeCollarRegion U A
  change (∀ c : XL d s volume U, blk c.1.1.1.1 ∈ Q k → qd (e c) SU2.one ≤ ε) →
    ∀ (G : Set (XL d s volume (R k) → SU2)), _
  intro hCold G hG
  let μ := regionalWilsonFieldLaw β (fun _ => 1) U e
  let m : ℝ := A.card
  let u := m * θ
  let M := regionalThermalEntropy d s
  let D := 8 * (d : ℝ) ^ 2 * (s : ℝ) ^ d
  have hM : 1 ≤ M := le_max_left _ _
  have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) hθ.le
  have hx : 0 ≤ β * u / 24 := div_nonneg (mul_nonneg (zero_le_one.trans hβ) hu) (by norm_num)
  obtain ⟨hCap, hEntropy, hSlope⟩ := hk hβ hCut A.card hA.card_pos
  have hQ : Monotone Q := monotone_nat_of_le_succ fun j => by
    rw [show Q (j + 1) = Q j ∪ outerShell (Q j) from Function.iterate_succ_apply' _ _ _]
    exact Finset.subset_union_left
  have hCold' (j : ℕ) (hj : j < k) (c : XL d s volume U)
      (hc : blk c.1.1.1.1 ∈ outerShell (R j)) : qd (e c) SU2.one ≤ ε :=
    hCold c ((hQ (Nat.succ_le_of_lt hj)) (outerShell_activeCollarRegion_subset_closed_succ U A j hc))
  have hPins (j : ℕ) (_ : j < k) :
      960 * (d : ℝ) * (d * (s : ℝ) ^ d) *
        (((outerShell (R j)) \ U).card : ℝ) * ε ^ 2 ≤ r ^ j * u := by
    have hCount : (((outerShell (R j)) \ U).card : ℝ) ≤ m * (2 * ((j + 1 : ℕ) : ℝ) + 1) ^ d := by
      dsimp only [m]
      exact_mod_cast card_outerShell_activeCollarRegion_sdiff_le U A j
    have hRatio := (hS₀ (Set.mem_range_self (j + 1))).trans (le_max_right (1 : ℝ) S₀)
    have hPoly := (div_le_iff₀ (pow_pos hrp (j + 1))).mp hRatio
    have hCount' := hCount.trans (mul_le_mul_of_nonneg_left hPoly (show 0 ≤ m by positivity))
    have hScale := mul_le_mul_of_nonneg_right hCount'
      (show 0 ≤ 960 * (d : ℝ) * (d * (s : ℝ) ^ d) * ε ^ 2 by positivity)
    have hFinal := mul_le_mul_of_nonneg_left hPinScale (show 0 ≤ m * r ^ j by positivity)
    rw [show r ^ (j + 1) = r ^ j * r from pow_succ r j] at hScale
    dsimp only [P, S] at hFinal
    dsimp only [u]
    linarith only [hScale, hFinal]
  have hCap' : ((R k).card : ℝ) * D ≤ r ^ k * u := by
    have hCount : ((R k).card : ℝ) ≤ m * (2 * (k : ℝ) + 1) ^ d := by
      dsimp only [m]
      exact_mod_cast (Finset.card_le_card (activeCollarRegion_subset_closed U A k)).trans
        (card_shellGrowthRegion_le A k)
    exact (mul_le_mul_of_nonneg_right hCount (by dsimp only [D]; positivity)).trans hCap
  have h := regionalWilsonFieldLaw_thermal_activeCollar_le_of_terminal_cap hs hd hβ U e A hAU u hu ε k
    hCold' hPins hCap' G hG
  have hSum := thermal_stopping_sum_le k (β * u / 24) r M hx hr.le hM
    (fun j => A.card * (2 * j + 1) ^ d * (d * s ^ d)) hEntropy hSlope
  have hThermal :
      (∑ j ∈ Finset.range k, ENNReal.ofReal (Real.exp (-(β * (r ^ j * u) / 12)) *
        M ^ ((R j).card * (d * s ^ d)))) ≤ ENNReal.ofReal (2 * Real.exp (-(β * u / 24))) := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hSum
    apply ENNReal.ofReal_le_ofReal
    rw [show -(2 * (β * u / 24) * r ^ j) = -(β * (r ^ j * u) / 12) by ring]
    have hVol := (Finset.card_le_card (activeCollarRegion_subset_closed U A j)).trans
      (card_shellGrowthRegion_le A j)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (Nat.mul_le_mul_right _ hVol)) (Real.exp_nonneg _)
  have hSubset : {W : Link d s volume → SU2 | ∀ q ∈ A, θ < Tloc q W} ∩ extR (R k) ⁻¹' G ⊆
      {W | u < ∑ q ∈ A, Tloc q W} ∩ extR (R k) ⁻¹' G := by
    intro W hW
    have hSum := Finset.sum_lt_sum_of_nonempty hA (fun q hq => hW.1 q hq)
    have hsum : u < ∑ q ∈ A, Tloc q W := by
      simpa only [u, m, Finset.sum_const, nsmul_eq_mul] using hSum
    exact ⟨hsum, hW.2⟩
  exact (measure_mono hSubset).trans (h.trans (mul_le_mul_left hThermal _))

/-- The fixed-exterior specification preserves its exterior and the tree
and axis gauge pins simultaneously almost surely. -/
theorem regionalWilsonFieldLaw_ae_fixed_pins
    (β : ℝ) (v : Block d N × Fin d → SU2) (U : Finset (Block d N))
    (e : XL d s N U → SU2) :
    ∀ᵐ W ∂regionalWilsonFieldLaw β v U e,
      extR U W = e ∧ (∀ l, IsTree l → W l = 1) ∧ ∀ j, W (axLink j) = v j := by
  classical
  let f (a : RL d s N U → SU2) := mergeR v U a e
  have hf : Measurable f := measurable_mergeR_left v U e
  have hExt : ∀ᵐ W ∂regionalWilsonFieldLaw β v U e, extR U W = e := by
    have hM : MeasurableSet {W | extR U W = e} := measurable_extR U (measurableSet_singleton e)
    exact (ae_map_iff hf.aemeasurable hM).2
      (Filter.Eventually.of_forall fun a => extR_mergeR v U a e)
  refine hExt.and ((ae_all_iff.mpr fun l => ?_).and (ae_all_iff.mpr fun j => ?_))
  · by_cases hl : IsTree l
    · have hM : MeasurableSet {W : Link d s N → SU2 | W l = 1} := by
        change MeasurableSet ((fun W : Link d s N → SU2 => W l) ⁻¹' {1})
        exact (measurable_pi_apply l) (measurableSet_singleton (1 : SU2))
      exact ((ae_map_iff hf.aemeasurable hM).2
        (Filter.Eventually.of_forall fun a => mergeR_tree v U a e hl)).mono fun W h _ => h
    · exact Filter.Eventually.of_forall fun W h => (hl h).elim
  · have hM : MeasurableSet {W : Link d s N → SU2 | W (axLink j) = v j} := by
      change MeasurableSet ((fun W : Link d s N → SU2 => W (axLink j)) ⁻¹' {v j})
      exact (measurable_pi_apply (axLink j)) (measurableSet_singleton (v j))
    exact (ae_map_iff hf.aemeasurable hM).2
      (Filter.Eventually.of_forall fun a => mergeR_axLink v U a e j)

set_option maxHeartbeats 1000000 in
/-- A prescribed set of hot-link blocks is thermally suppressed when
the surrounding protected collar includes fixed cold pins. -/
theorem exists_thermal_hot_link_blocks_with_cold_pins_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∃ P > (0 : ℝ),
      ∀ {θ : ℝ}, 0 < θ →
      ∃ k : ℕ, ∀ {β ε : ℝ}, 1 ≤ β → K ≤ β * θ → P * ε ^ 2 ≤ θ →
        ∀ (volume : ℕ) [NeZero volume]
        (U : Finset (Block d volume)) (e : XL d s volume U → SU2)
        (A : Finset (Block d volume)), A.Nonempty → A ⊆ U →
        let Q := (fun S => S ∪ outerShell S)^[k] A
        let R := activeCollarRegion U A k
        (∀ c : XL d s volume U, blk c.1.1.1.1 ∈ Q → qd (e c) SU2.one ≤ ε) →
        ∀ (G : Set (XL d s volume R → SU2)), MeasurableSet G →
          regionalWilsonFieldLaw β (fun _ => 1) U e
            ({W | ∀ q ∈ A, ∃ l : Link d s volume, blk l.1 = q ∧
              ((regLen d s : ℝ) * s) * Real.sqrt (2 * θ) < qd (W l) SU2.one} ∩ extR R ⁻¹' G) ≤
          ENNReal.ofReal (2 * Real.exp (-(β * ((A.card : ℝ) * θ) / 24))) *
            regionalWilsonFieldLaw β (fun _ => 1) U e (extR R ⁻¹' G) := by
  obtain ⟨K, hK, P, hP, hBlocks⟩ := exists_thermal_hot_blocks_with_cold_pins_le hs hd
  refine ⟨K, hK, P, hP, ?_⟩
  intro θ hθ
  obtain ⟨k, hk⟩ := hBlocks hθ
  refine ⟨k, ?_⟩
  intro β ε hβ hCut hPinScale volume _ U e A hA hAU
  let Q := (fun S => S ∪ outerShell S)^[k] A
  let R := activeCollarRegion U A k
  change (∀ c : XL d s volume U, blk c.1.1.1.1 ∈ Q → qd (e c) SU2.one ≤ ε) →
    ∀ (G : Set (XL d s volume R → SU2)), _
  intro hCold G hG
  refine le_trans ?_ (hk hβ hCut hPinScale volume U e A hA hAU hCold G hG)
  apply measure_mono_ae
  filter_upwards [regionalWilsonFieldLaw_ae_fixed_pins β (fun _ => 1) U e] with W hPinned hW
  refine ⟨fun q hq => ?_, hW.2⟩
  obtain ⟨l, hl, hHot⟩ := hW.1 q hq
  by_contra! hCold'
  have h := qd_pinned_link_le_owner_action W hPinned.2.1 hPinned.2.2 l
  rw [hl] at h
  have ht : (regLen d s : ℝ) * s * Real.sqrt (2 * Tloc q W) ≤
      (regLen d s : ℝ) * s * Real.sqrt (2 * θ) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hCold'])) (by positivity)
  exact (not_lt_of_ge (h.trans ht)) hHot

private theorem closedCollar_iterate_mono_seed
    {A B : Finset (Block d N)} (hAB : A ⊆ B) (k : ℕ) :
    (fun R => R ∪ outerShell R)^[k] A ⊆ (fun R => R ∪ outerShell R)^[k] B := by
  induction k with
  | zero => exact hAB
  | succ k ih => simpa only [Function.iterate_succ_apply'] using closedCollar_mono ih

/-- The exact Wilson regional update loses at most a cardinality-weighted
thermal penalty when restricted to its block-scaled upper chart box.
Fixed exteriors may be arbitrary beyond the protected cold-pin collar. -/
theorem exists_specKRBlockChart_thermal_mass_loss_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∃ P > (0 : ℝ),
      ∀ {β θ ε : ℝ}, 1 ≤ β → 0 < θ → K ≤ β * θ → P * ε ^ 2 ≤ θ →
      ∃ k : ℕ, ∀ (U : Finset (Block d N)) (e : XL d s N U → SU2),
        let Q := (fun S => S ∪ outerShell S)^[k] U
        let χ := ((regLen d s : ℝ) * s) * Real.sqrt (2 * θ)
        (∀ c : XL d s N U, blk c.1.1.1.1 ∈ Q → qd (e c) SU2.one ≤ ε) →
        ∀ (p : ℝ), χ ≤ 1 → 2 * χ ≤ ((s : ℝ) / Real.sqrt β) * p →
        1 - specKRBlockChartMeasure β (fun _ => 1) U e (regionalEuclideanBox U p) ≤
          (Fintype.card (RL d s N U) : ℝ≥0∞) *
            ENNReal.ofReal (2 * Real.exp (-(β * θ / 24))) := by
  classical
  obtain ⟨K, hK, P, hP, hLinks⟩ := exists_thermal_hot_link_blocks_with_cold_pins_le hs hd
  refine ⟨K, hK, P, hP, ?_⟩
  intro β θ ε hβ hθ hCut hPinScale
  obtain ⟨k, hk⟩ := hLinks hθ
  refine ⟨k, ?_⟩
  intro U e
  let Q := (fun S => S ∪ outerShell S)^[k] U
  let χ := ((regLen d s : ℝ) * s) * Real.sqrt (2 * θ)
  change (∀ c : XL d s N U, blk c.1.1.1.1 ∈ Q → qd (e c) SU2.one ≤ ε) →
    ∀ p : ℝ, χ ≤ 1 → 2 * χ ≤ ((s : ℝ) / Real.sqrt β) * p → _
  intro hCold p hχ hBox
  refine (one_sub_specKRBlockChartMeasure_box_le_sum_chord_tails
    (show 0 < β by linarith) (fun _ => 1) U e hχ hBox).trans ?_
  let C := ENNReal.ofReal (2 * Real.exp (-(β * θ / 24)))
  have hEach (c : RL d s N U) : specKR β (fun _ => 1) U e {a | χ < qd (a c) SU2.one} ≤ C := by
    let b := blk c.1.1.1.1
    let A : Finset (Block d N) := {b}
    have hAU : A ⊆ U := Finset.singleton_subset_iff.mpr c.2
    have hPin : ∀ c' : XL d s N U,
        blk c'.1.1.1.1 ∈ (fun S => S ∪ outerShell S)^[k] A → qd (e c') SU2.one ≤ ε :=
      fun c' hc' => hCold c' (closedCollar_iterate_mono_seed hAU k hc')
    have hHit := hk hβ hCut hPinScale N U e A (Finset.singleton_nonempty b) hAU hPin Set.univ MeasurableSet.univ
    have hProb : regionalWilsonFieldLaw β (fun _ => 1) U e Set.univ = 1 := by
      rw [regionalWilsonFieldLaw, Measure.map_apply (measurable_mergeR_left _ _ _) MeasurableSet.univ,
        Set.preimage_univ, specKR_univ]
    simp only [Set.preimage_univ, Set.inter_univ, hProb, mul_one, A, Finset.card_singleton,
      Nat.cast_one, one_mul] at hHit
    let B : Set (Link d s N → SU2) := {W | χ < qd (W c.1.1.1) SU2.one}
    have hB : MeasurableSet B := measurableSet_lt measurable_const
      (measurable_qd_comp (measurable_pi_apply c.1.1.1) measurable_const)
    have hEq : regionalWilsonFieldLaw β (fun _ => 1) U e B =
        specKR β (fun _ => 1) U e {a | χ < qd (a c) SU2.one} := by
      rw [regionalWilsonFieldLaw, Measure.map_apply (measurable_mergeR_left _ _ _) hB]
      congr 1
      ext a
      simp [B, mergeR_block]
    rw [← hEq]
    refine (measure_mono ?_).trans hHit
    intro W hW q hq
    have hqb : q = b := Finset.mem_singleton.mp hq
    exact ⟨c.1.1.1, hqb.symm, hW⟩
  calc
    _ ≤ ∑ _c : RL d s N U, C := Finset.sum_le_sum fun c _ => hEach c
    _ = _ := by simp [C, nsmul_eq_mul]

set_option maxHeartbeats 1000000 in
/-- Two Wilson regional specifications can have different fixed
exteriors and active regions. In any coupling, the prescribed hot-link
event satisfies both the assignment bound and the fixed-size majority bound. -/
theorem exists_thermal_two_copy_hot_link_blocks_with_cold_pins_bounds
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∃ P > (0 : ℝ),
      ∀ {θ : ℝ}, 0 < θ →
      ∃ k : ℕ, ∀ {β ε : ℝ}, 1 ≤ β → K ≤ β * θ → P * ε ^ 2 ≤ θ →
        ∀ (volume : ℕ) [NeZero volume] (U₁ U₂ : Finset (Block d volume)) (e₁ : XL d s volume U₁ → SU2) (e₂ : XL d s volume U₂ → SU2)
        (A : Finset (Block d volume)), A.Nonempty → A ⊆ U₁ → A ⊆ U₂ →
        let Q := (fun S => S ∪ outerShell S)^[k] A
        (∀ c : XL d s volume U₁, blk c.1.1.1.1 ∈ Q → qd (e₁ c) SU2.one ≤ ε) →
        (∀ c : XL d s volume U₂, blk c.1.1.1.1 ∈ Q → qd (e₂ c) SU2.one ≤ ε) →
        ∀ (γ : Measure ((Link d s volume → SU2) × (Link d s volume → SU2))),
          γ.map Prod.fst = regionalWilsonFieldLaw β (fun _ => 1) U₁ e₁ →
          γ.map Prod.snd = regionalWilsonFieldLaw β (fun _ => 1) U₂ e₂ →
          let H (q : Block d volume) := {W : Link d s volume → SU2 | ∃ l : Link d s volume, blk l.1 = q ∧
            ((regLen d s : ℝ) * s) * Real.sqrt (2 * θ) < qd (W l) SU2.one}
          γ {z | ∀ q ∈ A, z.1 ∈ H q ∨ z.2 ∈ H q} ≤
            (2 : ℝ≥0∞) ^ A.card * ENNReal.ofReal (2 * Real.exp (-(β * θ * (A.card : ℝ) / 48))) ∧
          γ {z | ∀ q ∈ A, z.1 ∈ H q ∨ z.2 ∈ H q} ≤
            2 * (A.card.choose ((A.card + 1) / 2) : ℝ≥0∞) *
              ENNReal.ofReal (2 * Real.exp (-(β * θ / 24 * (((A.card + 1) / 2 : ℕ) : ℝ)))) := by
  classical
  obtain ⟨K, hK, P, hP, hLinks⟩ := exists_thermal_hot_link_blocks_with_cold_pins_le hs hd
  refine ⟨K, hK, P, hP, ?_⟩
  intro θ hθ
  obtain ⟨k, hk⟩ := hLinks hθ
  refine ⟨k, ?_⟩
  intro β ε hβ hCut hPinScale volume _ U₁ U₂ e₁ e₂ A hA hAU₁ hAU₂
  let Q := (fun S => S ∪ outerShell S)^[k] A
  change (∀ c : XL d s volume U₁, blk c.1.1.1.1 ∈ Q → qd (e₁ c) SU2.one ≤ ε) →
    (∀ c : XL d s volume U₂, blk c.1.1.1.1 ∈ Q → qd (e₂ c) SU2.one ≤ ε) → _
  intro hCold₁ hCold₂ γ h₁ h₂
  let p : ℝ := ((regLen d s : ℝ) * s) * Real.sqrt (2 * θ)
  let H (q : Block d volume) := {W : Link d s volume → SU2 |
    ∃ l : Link d s volume, blk l.1 = q ∧ p < qd (W l) SU2.one}
  change γ {z | ∀ q ∈ A, z.1 ∈ H q ∨ z.2 ∈ H q} ≤
    (2 : ℝ≥0∞) ^ A.card * ENNReal.ofReal (2 * Real.exp (-(β * θ * (A.card : ℝ) / 48))) ∧
    γ {z | ∀ q ∈ A, z.1 ∈ H q ∨ z.2 ∈ H q} ≤
      2 * (A.card.choose ((A.card + 1) / 2) : ℝ≥0∞) *
        ENNReal.ofReal (2 * Real.exp (-(β * θ / 24 * (((A.card + 1) / 2 : ℕ) : ℝ))))
  have hH (q : Block d volume) : MeasurableSet (H q) := by
    rw [show H q = ⋃ l ∈ (Finset.univ : Finset (Link d s volume)).filter (fun l => blk l.1 = q),
        {W | p < qd (W l) SU2.one} by ext W; simp [H]]
    exact Finset.measurableSet_biUnion _ fun l _ =>
      measurableSet_lt measurable_const (measurable_qd_comp (measurable_pi_apply l) measurable_const)
  have hTail (U : Finset (Block d volume)) (e : XL d s volume U → SU2) (hAU : A ⊆ U)
      (hCold : ∀ c : XL d s volume U, blk c.1.1.1.1 ∈ Q → qd (e c) SU2.one ≤ ε)
      (B : Finset (Block d volume)) (hBA : B ⊆ A) (hB : B.Nonempty) :
      regionalWilsonFieldLaw β (fun _ => 1) U e (⋂ q ∈ B, H q) ≤
        ENNReal.ofReal (2 * Real.exp (-(β * θ / 24 * (B.card : ℝ)))) := by
    have hCold' (c : XL d s volume U) (hc : blk c.1.1.1.1 ∈ (fun S => S ∪ outerShell S)^[k] B) :
        qd (e c) SU2.one ≤ ε := hCold c (closedCollar_iterate_mono_seed hBA k hc)
    have h := hk hβ hCut hPinScale volume U e B hB (hBA.trans hAU) hCold' Set.univ MeasurableSet.univ
    simp only [Set.preimage_univ, Set.inter_univ] at h
    have hProb : regionalWilsonFieldLaw β (fun _ => 1) U e Set.univ = 1 := by
      unfold regionalWilsonFieldLaw
      rw [Measure.map_apply (measurable_mergeR_left _ U e) MeasurableSet.univ,
        Set.preimage_univ, specKR_univ]
    rw [hProb, mul_one] at h
    rw [show (⋂ q ∈ B, H q) = {W | ∀ q ∈ B, ∃ l : Link d s volume,
      blk l.1 = q ∧ p < qd (W l) SU2.one} by ext W; simp [H]]
    rw [show -(β * θ / 24 * (B.card : ℝ)) = -(β * ((B.card : ℝ) * θ) / 24) by ring]
    exact h
  have hc : 0 ≤ β * θ / 24 := by positivity [zero_le_one.trans hβ, hθ.le]
  refine ⟨?_, measure_two_copies_hot_le_of_majority_cover _ _ γ h₁ h₂ H hH A hA _
    (hTail U₁ e₁ hAU₁ hCold₁) (hTail U₂ e₂ hAU₂ hCold₂)⟩
  rw [show -(β * θ * (A.card : ℝ) / 48) = -(β * θ / 24 * (A.card : ℝ) / 2) by ring]
  exact measure_two_copies_hot_le_of_marginal_bounds _ _ γ h₁ h₂ H hH A hA _ hc
    (hTail U₁ e₁ hAU₁ hCold₁) (hTail U₂ e₂ hAU₂ hCold₂)
/-- Two Wilson regional specifications can have different fixed
exteriors and active regions. In any coupling, hot-link witnesses
from either field still have an exponential prescribed-set bound. -/
theorem exists_thermal_two_copy_hot_link_blocks_with_cold_pins_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∃ P > (0 : ℝ),
      ∀ {θ : ℝ}, 0 < θ →
      ∃ k : ℕ, ∀ {β ε : ℝ}, 1 ≤ β → K ≤ β * θ → P * ε ^ 2 ≤ θ →
        ∀ (volume : ℕ) [NeZero volume]
        (U₁ U₂ : Finset (Block d volume))
        (e₁ : XL d s volume U₁ → SU2) (e₂ : XL d s volume U₂ → SU2)
        (A : Finset (Block d volume)), A.Nonempty → A ⊆ U₁ → A ⊆ U₂ →
        let Q := (fun S => S ∪ outerShell S)^[k] A
        (∀ c : XL d s volume U₁, blk c.1.1.1.1 ∈ Q → qd (e₁ c) SU2.one ≤ ε) →
        (∀ c : XL d s volume U₂, blk c.1.1.1.1 ∈ Q → qd (e₂ c) SU2.one ≤ ε) →
        ∀ (γ : Measure ((Link d s volume → SU2) × (Link d s volume → SU2))),
          γ.map Prod.fst = regionalWilsonFieldLaw β (fun _ => 1) U₁ e₁ →
          γ.map Prod.snd = regionalWilsonFieldLaw β (fun _ => 1) U₂ e₂ →
          let H (q : Block d volume) := {W : Link d s volume → SU2 | ∃ l : Link d s volume, blk l.1 = q ∧
            ((regLen d s : ℝ) * s) * Real.sqrt (2 * θ) < qd (W l) SU2.one}
          γ {z | ∀ q ∈ A, z.1 ∈ H q ∨ z.2 ∈ H q} ≤
            (2 : ℝ≥0∞) ^ A.card * ENNReal.ofReal (2 * Real.exp (-(β * θ * (A.card : ℝ) / 48))) := by
  obtain ⟨K, hK, P, hP, hBounds⟩ := exists_thermal_two_copy_hot_link_blocks_with_cold_pins_bounds hs hd
  refine ⟨K, hK, P, hP, ?_⟩
  intro θ hθ
  obtain ⟨k, hk⟩ := hBounds hθ
  refine ⟨k, ?_⟩
  intro β ε hβ hCut hPinScale volume _ U₁ U₂ e₁ e₂ A hA hAU₁ hAU₂ _ hCold₁ hCold₂ γ h₁ h₂
  exact (hk hβ hCut hPinScale volume U₁ U₂ e₁ e₂ A hA hAU₁ hAU₂
    hCold₁ hCold₂ γ h₁ h₂).1


end SubregionDLR

private noncomputable def extendTouchingExterior (q : Block d N)
    (x : TouchingExteriorConfig (s := s) q) (c : EL d s N q) : SU2 := by
  classical
  exact if h : c ∈ touchingExteriorLinks (s := s) q then x ⟨c, h⟩ else 1

private theorem measurable_extendTouchingExterior (q : Block d N) :
    Measurable (extendTouchingExterior (s := s) q) := by
  classical
  refine measurable_pi_lambda _ fun c => ?_
  by_cases h : c ∈ touchingExteriorLinks (s := s) q
  · simpa only [extendTouchingExterior, dif_pos h] using
      (measurable_pi_apply (⟨c, h⟩ : {c : EL d s N q // c ∈ touchingExteriorLinks (s := s) q}) :
        Measurable fun x : TouchingExteriorConfig (s := s) q => x ⟨c, h⟩)
  · simpa only [extendTouchingExterior, dif_neg h] using
      (measurable_const : Measurable fun _ : TouchingExteriorConfig (s := s) q => (1 : SU2))

/-- The one-block conditional mean as a function of the exact touching
exterior alone. -/
noncomputable def touchingExteriorMean (β : ℝ) (v : Block d N × Fin d → SU2)
    (q : Block d N) (f : (BL d s N q → SU2) → ℝ) (x : TouchingExteriorConfig (s := s) q) : ℝ :=
  ∫ a, f a ∂specKV β v q (extendTouchingExterior q x)

theorem measurable_touchingExteriorMean (β : ℝ) (v : Block d N × Fin d → SU2)
    (q : Block d N) (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) :
    Measurable (touchingExteriorMean β v q f) :=
  (measurable_integral_specKV β v q f hf).comp (measurable_extendTouchingExterior q)

theorem touchingExteriorMean_read (β : ℝ) (v : Block d N × Fin d → SU2)
    (q : Block d N) (f : (BL d s N q → SU2) → ℝ) (W : Link d s N → SU2) :
    touchingExteriorMean β v q f (readTouchingExterior q W) = ∫ a, f a ∂specKV β v q (extOf q W) := by
  classical
  unfold touchingExteriorMean
  have he : specKV β v q (extendTouchingExterior q (readTouchingExterior q W)) =
      specKV β v q (extOf q W) := by
    refine specKV_local β q v v _ _ (fun _ _ => rfl) fun c hc => ?_
    have h : c ∈ touchingExteriorLinks (s := s) q := by simp [touchingExteriorLinks, hc]
    simp only [extendTouchingExterior, dif_pos h, readTouchingExterior]
  rw [he]

/-- The actual joint marginal of the two touching exteriors under the
same coarse-conditioned Wilson law. -/
noncomputable def touchingExteriorJointLaw (β : ℝ)
    (v : Block d N × Fin d → SU2) (q r : Block d N) :
    Measure (TouchingExteriorConfig (s := s) q × TouchingExteriorConfig (s := s) r) :=
  (condLaw5 β v).map (fun W => (readTouchingExterior q W, readTouchingExterior r W))

/-- A native single-block Gibbs update preserves the exact joint touching
profile law when the exterior for the update comes from that same Wilson law. -/
theorem lintegral_touchingExteriorJointLaw_eq_block_update (β : ℝ)
    (v : Block d N × Fin d → SU2) (q r b : Block d N)
    (F : TouchingExteriorConfig (s := s) q × TouchingExteriorConfig (s := s) r → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ z, F z ∂touchingExteriorJointLaw β v q r) =
      ∫⁻ W, (∫⁻ a, F (fillTouchingExterior q b a (readTouchingExterior q W),
                        fillTouchingExterior r b a (readTouchingExterior r W))
        ∂specKV β v b (extOf b W)) ∂condLaw5 β v := by
  have hm := (measurable_readTouchingExterior (s := s) q).prodMk
    (measurable_readTouchingExterior (s := s) r)
  rw [touchingExteriorJointLaw, lintegral_map hF hm]
  simpa only [readTouchingExterior_mergeV] using condLaw5_DLR_v β v b
    (fun W => F (readTouchingExterior q W, readTouchingExterior r W)) (hF.comp hm)

/-- The exact covariance of separated block tests is the covariance of
their one-block means under the joint law of the two touching exteriors. -/
theorem condLaw5_twoBlock_covariance_eq_touchingExteriorJointLaw (β : ℝ)
    (v : Block d N × Fin d → SU2) (q r : Block d N) (hSep : ¬ InCollar q r)
    (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (C D : ℝ)
    (hFC : ∀ a, |f a| ≤ C) (hGD : ∀ b, |g b| ≤ D) :
    covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
      (fun W => g (fun b => W b.1.1.1)) (condLaw5 β v) =
    covariance (fun x => touchingExteriorMean β v q f x.1) (fun x => touchingExteriorMean β v r g x.2)
      (touchingExteriorJointLaw β v q r) := by
  have hZ := (measurable_readTouchingExterior (s := s) q).prodMk
    (measurable_readTouchingExterior (s := s) r)
  have hF : Measurable fun x : TouchingExteriorConfig (s := s) q × TouchingExteriorConfig (s := s) r =>
      touchingExteriorMean β v q f x.1 :=
    (measurable_touchingExteriorMean β v q f hf).comp measurable_fst
  have hG : Measurable fun x : TouchingExteriorConfig (s := s) q × TouchingExteriorConfig (s := s) r =>
      touchingExteriorMean β v r g x.2 :=
    (measurable_touchingExteriorMean β v r g hg).comp measurable_snd
  rw [condLaw5_twoBlock_covariance_eq_specKV β v q r hSep f g hf hg C D hFC hGD,
    touchingExteriorJointLaw, covariance_map_fun hF.aestronglyMeasurable hG.aestronglyMeasurable hZ.aemeasurable]
  simp only [touchingExteriorMean_read]

set_option maxHeartbeats 500000 in
/-- A coupling of a joint law to the product of its own marginals bounds
its two-coordinate covariance by the actual test displacements. -/
theorem abs_joint_covariance_le_marginal_product_coupling
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure (X × Y)) [IsProbabilityMeasure ν]
    (γ : Measure ((X × Y) × (X × Y))) (hγ₁ : γ.map Prod.fst = ν)
    (hγ₂ : γ.map Prod.snd = (ν.map Prod.fst).prod (ν.map Prod.snd))
    (F : X → ℝ) (G : Y → ℝ) (hF : Measurable F) (hG : Measurable G) (C D : ℝ)
    (hFC : ∀ x, |F x| ≤ C) (hGD : ∀ y, |G y| ≤ D) :
    |covariance (fun z => F z.1) (fun z => G z.2) ν| ≤
      D * (∫ z, |F z.1.1 - F z.2.1| ∂γ) + C * ∫ z, |G z.1.2 - G z.2.2| ∂γ := by
  letI : IsProbabilityMeasure γ := ⟨by
    have h := congrArg (fun m : Measure (X × Y) => m Set.univ) hγ₁
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
    exact h.trans (measure_univ (μ := ν))⟩
  letI : IsProbabilityMeasure (ν.map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  letI : IsProbabilityMeasure (ν.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  let J := fun z : X × Y => F z.1 * G z.2
  let U := fun z : (X × Y) × (X × Y) => F z.1.1 - F z.2.1
  let V := fun z : (X × Y) × (X × Y) => G z.1.2 - G z.2.2
  obtain ⟨z₀⟩ : Nonempty (X × Y) := nonempty_of_isProbabilityMeasure ν
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hFC z₀.1)
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hGD z₀.2)
  have hJ : Measurable J := (hF.comp measurable_fst).mul (hG.comp measurable_snd)
  have hB (z : X × Y) : ‖J z‖ ≤ C * D := by
    rw [Real.norm_eq_abs, show J z = F z.1 * G z.2 from rfl, abs_mul]
    exact mul_le_mul (hFC _) (hGD _) (abs_nonneg _) hC₀
  have hL : Integrable (fun z => J z.1) γ :=
    Integrable.of_bound (hJ.comp measurable_fst).aestronglyMeasurable (C * D)
      (Filter.Eventually.of_forall fun z => hB z.1)
  have hR : Integrable (fun z => J z.2) γ :=
    Integrable.of_bound (hJ.comp measurable_snd).aestronglyMeasurable (C * D)
      (Filter.Eventually.of_forall fun z => hB z.2)
  have hU : Integrable U γ :=
    Integrable.of_bound ((hF.comp (measurable_fst.comp measurable_fst)).sub
      (hF.comp (measurable_fst.comp measurable_snd))).aestronglyMeasurable (2 * C)
      (Filter.Eventually.of_forall fun z => by
        change ‖F z.1.1 - F z.2.1‖ ≤ _
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith [hFC z.1.1, hFC z.2.1]))
  have hV : Integrable V γ :=
    Integrable.of_bound ((hG.comp (measurable_snd.comp measurable_fst)).sub
      (hG.comp (measurable_snd.comp measurable_snd))).aestronglyMeasurable (2 * D)
      (Filter.Eventually.of_forall fun z => by
        change ‖G z.1.2 - G z.2.2‖ ≤ _
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith [hGD z.1.2, hGD z.2.2]))
  have hF₂ : MemLp (fun z : X × Y => F z.1) 2 ν :=
    MemLp.of_bound (hF.comp measurable_fst).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hFC z.1)
  have hG₂ : MemLp (fun z : X × Y => G z.2) 2 ν :=
    MemLp.of_bound (hG.comp measurable_snd).aestronglyMeasurable D
      (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hGD z.2)
  have hLeft : (∫ z, J z.1 ∂γ) = ∫ z, J z ∂ν := by
    rw [← hγ₁, integral_map measurable_fst.aemeasurable hJ.aestronglyMeasurable]
  have hRight : (∫ z, J z.2 ∂γ) =
      (∫ z, F z.1 ∂ν) * ∫ z, G z.2 ∂ν := by
    rw [← integral_map measurable_snd.aemeasurable hJ.aestronglyMeasurable, hγ₂]
    change (∫ z, F z.1 * G z.2 ∂(ν.map Prod.fst).prod (ν.map Prod.snd)) = _
    rw [integral_prod_mul, integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hG.aestronglyMeasurable]
  have hCov : covariance (fun z => F z.1) (fun z => G z.2) ν = ∫ z, (J z.1 - J z.2) ∂γ := by
    rw [covariance_eq_sub hF₂ hG₂, integral_sub hL hR, hLeft, hRight]
    rfl
  have hPt (z : (X × Y) × (X × Y)) : |J z.1 - J z.2| ≤ D * |U z| + C * |V z| := by
    have hRep : J z.1 - J z.2 = G z.1.2 * U z + F z.2.1 * V z := by dsimp [J, U, V]; ring
    rw [hRep]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hGD _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hFC _) (abs_nonneg _)))
  rw [hCov]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ z, D * |U z| + C * |V z| ∂γ :=
      integral_mono (by simpa only [Pi.sub_apply] using (hL.sub hR).abs)
        ((hU.abs.const_mul D).add (hV.abs.const_mul C)) hPt
    _ = _ := by
      rw [integral_add (hU.abs.const_mul D) (hV.abs.const_mul C), integral_const_mul, integral_const_mul]

set_option maxHeartbeats 650000 in
/-- A coupling is needed only for the finite touching-exterior marginal.
Its target is the product of the two marginals of the same Wilson law. -/
theorem abs_condLaw5_block_covariance_le_touchingExteriorJointCoupling
    (β : ℝ) (v : Block d N × Fin d → SU2) (q r : Block d N) (hSep : ¬ InCollar q r)
    (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (C D : ℝ) (hFC : ∀ a, |f a| ≤ C) (hGD : ∀ b, |g b| ≤ D)
    (γ : Measure ((TouchingExteriorConfig (s := s) q × TouchingExteriorConfig (s := s) r) ×
      (TouchingExteriorConfig (s := s) q × TouchingExteriorConfig (s := s) r)))
    (hγ₁ : γ.map Prod.fst = touchingExteriorJointLaw β v q r)
    (hγ₂ : γ.map Prod.snd =
      ((touchingExteriorJointLaw β v q r).map Prod.fst).prod ((touchingExteriorJointLaw β v q r).map Prod.snd)) :
    let U := touchingExteriorMean β v q f
    let V := touchingExteriorMean β v r g
    |covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
      (fun W => g (fun b => W b.1.1.1)) (condLaw5 β v)| ≤
      D * (∫ z, |U z.1.1 - U z.2.1| ∂γ) + C * ∫ z, |V z.1.2 - V z.2.2| ∂γ := by
  let ν := touchingExteriorJointLaw (s := s) β v q r
  let U := touchingExteriorMean β v q f
  let V := touchingExteriorMean β v r g
  letI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (((measurable_readTouchingExterior (s := s) q).prodMk
      (measurable_readTouchingExterior (s := s) r)).aemeasurable)
  have hUb (x : TouchingExteriorConfig (s := s) q) : |U x| ≤ C := by
    simpa only [U, touchingExteriorMean, Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := specKV β v q (extendTouchingExterior q x))
        (f := f) (C := C) (Filter.Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hFC a)
  have hVb (x : TouchingExteriorConfig (s := s) r) : |V x| ≤ D := by
    simpa only [V, touchingExteriorMean, Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := specKV β v r (extendTouchingExterior r x))
        (f := g) (C := D) (Filter.Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hGD a)
  dsimp only
  rw [condLaw5_twoBlock_covariance_eq_touchingExteriorJointLaw β v q r hSep f g hf hg C D hFC hGD]
  exact abs_joint_covariance_le_marginal_product_coupling ν γ hγ₁ hγ₂ U V
    (measurable_touchingExteriorMean β v q f hf) (measurable_touchingExteriorMean β v r g hg) C D hUb hVb

/-- The cutoff event on a touching exterior configuration itself. -/
def smallTouchingProfile (q : Block d N) (ε : ℝ) : Set (TouchingExteriorConfig (s := s) q) :=
  {x | ∀ c, qd (x c) SU2.one ≤ ε}

theorem measurableSet_smallTouchingProfile (q : Block d N) (ε : ℝ) :
    MeasurableSet (smallTouchingProfile (s := s) q ε) := by
  have hEq : smallTouchingProfile (s := s) q ε = ⋂ c, {x | qd (x c) SU2.one ≤ ε} := by
    ext x
    simp [smallTouchingProfile]
  rw [hEq]
  exact MeasurableSet.iInter fun c => measurableSet_le
    (measurable_qd_comp (measurable_pi_apply c) measurable_const) measurable_const

/-- Sum of chordal displacements intrinsic to the finite touching exterior. -/
noncomputable def touchingProfileCost (q : Block d N)
    (x y : TouchingExteriorConfig (s := s) q) : ℝ :=
  ∑ c ∈ (touchingExteriorLinks (s := s) q).attach, qd (x c) (y c)

/-- The part of touching-profile transport on links based in block `b`. -/
noncomputable def touchingProfileBlockCost (q b : Block d N)
    (x y : TouchingExteriorConfig (s := s) q) : ℝ := by
  classical
  exact ∑ c ∈ ((touchingExteriorLinks (s := s) q).attach.filter (fun c => blk c.1.1.1.1.1 = b)),
    qd (x c) (y c)

/-- Only the cost on updated coordinates changes after coupled fillings
of a single block. This compares arbitrary initial profiles and fillings. -/
theorem touchingProfileCost_fill_sub_eq_blockCost_sub (q b : Block d N)
    (a a' : BL d s N b → SU2) (x y : TouchingExteriorConfig (s := s) q) :
    touchingProfileCost q (fillTouchingExterior q b a x) (fillTouchingExterior q b a' y) -
      touchingProfileCost q x y =
    touchingProfileBlockCost q b (fillTouchingExterior q b a x) (fillTouchingExterior q b a' y) -
      touchingProfileBlockCost q b x y := by
  classical
  unfold touchingProfileCost touchingProfileBlockCost
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hb : blk c.1.1.1.1.1 = b
  · rw [if_pos hb]
  · simp only [if_neg hb, fillTouchingExterior, dif_neg hb, sub_self]

private theorem touchingProfileCost_integrable {Ω : Type*} [MeasurableSpace Ω]
    (γ : Measure Ω) [IsProbabilityMeasure γ] (q : Block d N)
    (p p' : Ω → TouchingExteriorConfig (s := s) q) (hp : Measurable p) (hp' : Measurable p') :
    Integrable (fun z => touchingProfileCost q (p z) (p' z)) γ := by
  let E := (touchingExteriorLinks (s := s) q).attach
  have hm : Measurable fun z => ∑ c ∈ E, qd (p z c) (p' z c) :=
    Finset.measurable_sum _ fun c _ =>
      measurable_qd_comp ((measurable_pi_apply c).comp hp) ((measurable_pi_apply c).comp hp')
  have hb (u v : SU2) : qd u v ≤ 2 := by
    rw [← norm_gaugeToPhys_sub]
    exact (norm_sub_le _ _).trans_eq (by norm_num [MathIR.YM.SU2PhysicalWilson.SU2.norm_val])
  refine Integrable.of_bound hm.aestronglyMeasurable (2 * E.card)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [touchingProfileCost, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => qd_nonneg _ _)]
  calc
    _ ≤ ∑ c ∈ E, (2 : ℝ) := Finset.sum_le_sum fun _ _ => hb _ _
    _ = _ := by simp [mul_comm]

set_option maxHeartbeats 900000 in
/-- The exact block mean has a global chordal response on the touching
exterior for any fixed coarse field. -/
theorem abs_touchingExteriorMean_sub_le_beta_mul_profileCost {β : ℝ} (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N)
    (x y : TouchingExteriorConfig (s := s) q)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a| ≤ C) :
    |touchingExteriorMean β v q f x - touchingExteriorMean β v q f y| ≤
      (16 * β * d * C) * touchingProfileCost q x y := by
  classical
  let T := {c : EL d s N q // c ∈ touchingExteriorLinks (s := s) q}
  let E (S : Finset T) : TouchingExteriorConfig (s := s) q := fun c => if c ∈ S then x c else y c
  let U (S : Finset T) := touchingExteriorMean β v q f (E S)
  let K := 16 * β * d * C
  have hStep (S : Finset T) (c : T) (hc : c ∉ S) : |U (insert c S) - U S| ≤ K * qd (x c) (y c) := by
    let a := extendTouchingExterior q (E (insert c S))
    let b := extendTouchingExterior q (E S)
    have hSame (j : EL d s N q) (hj : j ≠ c.1) : a j = b j := by
      by_cases hm : j ∈ touchingExteriorLinks (s := s) q
      · have hne : (⟨j, hm⟩ : T) ≠ c := fun h => hj (congrArg Subtype.val h)
        simp only [a, b, extendTouchingExterior, dif_pos hm, E, Finset.mem_insert, hne, false_or]
      · simp only [a, b, extendTouchingExterior, dif_neg hm]
    have hOff (j : EL d s N q) (hj : j.1.1.1 ∉ ({c.1.1.1.1} : Finset (Link d s N))) : a j = b j :=
      hSame j fun h => hj (Finset.mem_singleton.mpr (congrArg (fun j : EL d s N q => j.1.1.1) h))
    have hClose (j : EL d s N q) : qd (a j) (b j) ≤ qd (x c) (y c) := by
      by_cases hj : j = c.1
      · subst j
        obtain ⟨c, hMem⟩ := c
        simp only [a, b, extendTouchingExterior, dif_pos hMem, E, Finset.mem_insert_self, if_true,
          if_neg hc, le_refl]
      · rw [hSame j hj, qd_self]
        exact qd_nonneg _ _
    have h := abs_integral_specKV_sub_le_of_exterior_link_changes β hβ v q a b
      {c.1.1.1.1} (qd_nonneg (x c) (y c)) hOff hClose f hf (-C) C
      (fun w => (abs_le.mp (hC w)).1) (fun w => (abs_le.mp (hC w)).2)
    rw [Finset.card_singleton, Nat.cast_one, mul_one] at h
    exact h.trans_eq (by dsimp [K]; ring)
  have hTel (S : Finset T) : |U S - U ∅| ≤ K * ∑ c ∈ S, qd (x c) (y c) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert c S hc ih =>
      rw [show U (insert c S) - U ∅ = (U (insert c S) - U S) + (U S - U ∅) by ring]
      exact (abs_add_le _ _).trans ((add_le_add (hStep S c hc) ih).trans_eq
        (by rw [Finset.sum_insert hc, mul_add]))
  have hFull : E (touchingExteriorLinks (s := s) q).attach = x := by
    funext c
    unfold E
    split
    · rfl
    · rename_i h
      exact (h (Finset.mem_attach (touchingExteriorLinks (s := s) q) c)).elim
  have hEmpty : E ∅ = y := by funext c; simp [E]
  simpa only [U, hFull, hEmpty, touchingProfileCost] using
    hTel (touchingExteriorLinks (s := s) q).attach

set_option maxHeartbeats 650000 in
private theorem abs_touchingExteriorMean_sub_le_profileCost {β ε κ : ℝ}
    (hβ : 1 ≤ β) (hε : 0 ≤ ε) (hscale : β * ε ^ 2 ≤ κ ^ 2)
    (q : Block d N) (x y : TouchingExteriorConfig (s := s) q)
    (hx : x ∈ smallTouchingProfile q ε) (hy : y ∈ smallTouchingProfile q ε)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a| ≤ C) :
    |touchingExteriorMean β (fun _ => 1) q f x - touchingExteriorMean β (fun _ => 1) q f y| ≤
      256 * C * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ *
        touchingProfileCost q x y := by
  classical
  have hmem (c : EL d s N q) (hc : TouchLink q c.1.1.1) : c ∈ touchingExteriorLinks (s := s) q := by
    simp [touchingExteriorLinks, hc]
  have hxe (c : EL d s N q) (hc : TouchLink q c.1.1.1) :
      qd (extendTouchingExterior q x c) SU2.one ≤ ε := by
    simpa only [extendTouchingExterior, dif_pos (hmem c hc)] using hx ⟨c, hmem c hc⟩
  have hye (c : EL d s N q) (hc : TouchLink q c.1.1.1) :
      qd (extendTouchingExterior q y c) SU2.one ≤ ε := by
    simpa only [extendTouchingExterior, dif_pos (hmem c hc)] using hy ⟨c, hmem c hc⟩
  have h := abs_integral_specKV_sub_le_sqrt_beta_mul_touching_displacement hβ hε hscale
    q (extendTouchingExterior q x) (extendTouchingExterior q y) hxe hye f hf C hC
  have hCost :
      (∑ c ∈ touchingExteriorLinks (s := s) q, qd (extendTouchingExterior q y c) (extendTouchingExterior q x c)) =
        touchingProfileCost q x y := by
    rw [← Finset.sum_attach (touchingExteriorLinks (s := s) q)]
    unfold touchingProfileCost
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [extendTouchingExterior, dif_pos c.2, qd_comm]
  rw [hCost] at h
  exact h

/-- Integrate the local and global response on their respective parts of
the coupling. The bad part pays chordal displacement only where it occurs. -/
theorem integral_touchingExteriorMean_displacement_le_split_profileCost
    {Ω : Type*} [MeasurableSpace Ω] (γ : Measure Ω) [IsProbabilityMeasure γ]
    (q : Block d N) (x y : Ω → TouchingExteriorConfig (s := s) q)
    (hx : Measurable x) (hy : Measurable y)
    {β ε κ : ℝ} (hβ : 1 ≤ β) (hε : 0 ≤ ε) (hscale : β * ε ^ 2 ≤ κ ^ 2)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a| ≤ C) :
    let G := x ⁻¹' smallTouchingProfile q ε ∩ y ⁻¹' smallTouchingProfile q ε
    let K := 256 * C * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ
    (∫ z, |touchingExteriorMean β (fun _ => 1) q f (x z) -
        touchingExteriorMean β (fun _ => 1) q f (y z)| ∂γ) ≤
      K * (∫ z in G, touchingProfileCost q (x z) (y z) ∂γ) +
      (16 * β * d * C) * (∫ z in Gᶜ, touchingProfileCost q (x z) (y z) ∂γ) := by
  let G := x ⁻¹' smallTouchingProfile q ε ∩ y ⁻¹' smallTouchingProfile q ε
  let K := 256 * C * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ
  let U := touchingExteriorMean β (fun _ => 1) q f
  let A := fun z => |U (x z) - U (y z)|
  let c := fun z => touchingProfileCost q (x z) (y z)
  have hG : MeasurableSet G :=
    (hx (measurableSet_smallTouchingProfile q ε)).inter (hy (measurableSet_smallTouchingProfile q ε))
  have hU : Measurable U := measurable_touchingExteriorMean β (fun _ => 1) q f hf
  have hUb (e) : |U e| ≤ C := by
    simpa only [U, touchingExteriorMean, Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := specKV β (fun _ => 1) q (extendTouchingExterior q e))
        (f := f) (C := C) (Filter.Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hC a)
  have hA : Integrable A γ := by
    refine Integrable.of_bound (((hU.comp hx).sub (hU.comp hy)).abs.aestronglyMeasurable) (2 * C)
      (Filter.Eventually.of_forall fun z => ?_)
    dsimp [A]
    rw [abs_abs]
    exact (abs_sub _ _).trans (by linarith [hUb (x z), hUb (y z)])
  have hc : Integrable c γ := touchingProfileCost_integrable γ q x y hx hy
  change (∫ z, A z ∂γ) ≤ K * (∫ z in G, c z ∂γ) + (16 * β * d * C) * (∫ z in Gᶜ, c z ∂γ)
  rw [← integral_add_compl hG hA, ← integral_const_mul, ← integral_const_mul]
  refine add_le_add ?_ ?_
  · exact setIntegral_mono_on hA.integrableOn (hc.const_mul K).integrableOn hG fun z hz =>
      abs_touchingExteriorMean_sub_le_profileCost hβ hε hscale q (x z) (y z) hz.1 hz.2 f hf C hC
  · exact setIntegral_mono_on hA.integrableOn (hc.const_mul _).integrableOn hG.compl fun z _ =>
      abs_touchingExteriorMean_sub_le_beta_mul_profileCost (zero_le_one.trans hβ)
        (fun _ => 1) q (x z) (y z) f hf C hC

/-- With both coupling endpoints sampled from one touching marginal, the
one-block mean displacement is controlled by intrinsic transport and the
bad-profile mass of that marginal. -/
theorem integral_touchingExteriorMean_displacement_le_profileCost_add_bad
    {Ω : Type*} [MeasurableSpace Ω] (γ : Measure Ω) [IsProbabilityMeasure γ]
    (q : Block d N) (ν : Measure (TouchingExteriorConfig (s := s) q))
    (p p' : Ω → TouchingExteriorConfig (s := s) q) (hp : Measurable p) (hp' : Measurable p')
    (hm : γ.map p = ν) (hm' : γ.map p' = ν)
    {β ε κ : ℝ} (hβ : 1 ≤ β) (hε : 0 ≤ ε) (hscale : β * ε ^ 2 ≤ κ ^ 2)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a| ≤ C) :
    let U := touchingExteriorMean β (fun _ => 1) q f
    (∫ z, |U (p z) - U (p' z)| ∂γ) ≤
      256 * C * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ *
        (∫ z, touchingProfileCost q (p z) (p' z) ∂γ) + 4 * C * ν.real (smallTouchingProfile q ε)ᶜ := by
  let U := touchingExteriorMean β (fun _ => 1) q f
  let K := 256 * C * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ
  have hUb (x : TouchingExteriorConfig (s := s) q) : |U x| ≤ C := by
    simpa only [U, touchingExteriorMean, Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := specKV β (fun _ => 1) q (extendTouchingExterior q x))
        (f := f) (C := C) (Filter.Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hC a)
  have hC₀ : 0 ≤ C := (abs_nonneg (f (fun _ => 1))).trans (hC (fun _ => 1))
  have hK : 0 ≤ K := by unfold K identityBlockChordMomentConstant; positivity
  exact integral_abs_displacement_le_cost_add_bad ν γ p p' hp hp' hm hm' _
    (measurableSet_smallTouchingProfile q ε) U C K hUb _
    (touchingProfileCost_integrable γ q p p' hp hp')
    (fun _ => Finset.sum_nonneg fun _ _ => qd_nonneg _ _) hK
    (fun z h h' => abs_touchingExteriorMean_sub_le_profileCost hβ hε hscale q (p z) (p' z) h h' f hf C hC)

set_option maxHeartbeats 650000 in
/-- The exact separated covariance admits a two-rate transport bound.
Bad profiles contribute only their actual coupling displacement. -/
theorem abs_condLaw5_block_covariance_le_split_profile_transport {β ε κ : ℝ}
    (hβ : 1 ≤ β) (hε : 0 ≤ ε) (hscale : β * ε ^ 2 ≤ κ ^ 2)
    (q r : Block d N) (hSep : ¬ InCollar q r)
    (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (C D : ℝ) (hFC : ∀ a, |f a| ≤ C) (hGD : ∀ b, |g b| ≤ D)
    (γ : Measure ((TouchingExteriorConfig (s := s) q × TouchingExteriorConfig (s := s) r) ×
      (TouchingExteriorConfig (s := s) q × TouchingExteriorConfig (s := s) r)))
    (hγ₁ : γ.map Prod.fst = touchingExteriorJointLaw β (fun _ => 1) q r)
    (hγ₂ : γ.map Prod.snd = ((touchingExteriorJointLaw β (fun _ => 1) q r).map Prod.fst).prod
      ((touchingExteriorJointLaw β (fun _ => 1) q r).map Prod.snd)) :
    let Gq := (Prod.fst ∘ Prod.fst) ⁻¹' smallTouchingProfile q ε ∩
      (Prod.fst ∘ Prod.snd) ⁻¹' smallTouchingProfile q ε
    let Gr := (Prod.snd ∘ Prod.fst) ⁻¹' smallTouchingProfile r ε ∩
      (Prod.snd ∘ Prod.snd) ⁻¹' smallTouchingProfile r ε
    let Kq := 256 * C * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ
    let Kr := 256 * D * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N r)) κ
    |covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
      (fun W => g (fun b => W b.1.1.1)) (condLaw5 β (fun _ => 1))| ≤
      D * (Kq * (∫ z in Gq, touchingProfileCost q z.1.1 z.2.1 ∂γ) +
        16 * β * d * C * (∫ z in Gqᶜ, touchingProfileCost q z.1.1 z.2.1 ∂γ)) +
      C * (Kr * (∫ z in Gr, touchingProfileCost r z.1.2 z.2.2 ∂γ) +
        16 * β * d * D * (∫ z in Grᶜ, touchingProfileCost r z.1.2 z.2.2 ∂γ)) := by
  let ν := touchingExteriorJointLaw (s := s) β (fun _ => 1) q r
  letI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (((measurable_readTouchingExterior (s := s) q).prodMk
      (measurable_readTouchingExterior (s := s) r)).aemeasurable)
  letI : IsProbabilityMeasure γ := ⟨by
    have h := congrArg (fun m : Measure (TouchingExteriorConfig (s := s) q ×
      TouchingExteriorConfig (s := s) r) => m Set.univ) hγ₁
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
    exact h.trans (measure_univ (μ := ν))⟩
  have hQ := integral_touchingExteriorMean_displacement_le_split_profileCost γ q
    (Prod.fst ∘ Prod.fst) (Prod.fst ∘ Prod.snd) (measurable_fst.comp measurable_fst)
    (measurable_fst.comp measurable_snd) hβ hε hscale f hf C hFC
  have hR := integral_touchingExteriorMean_displacement_le_split_profileCost γ r
    (Prod.snd ∘ Prod.fst) (Prod.snd ∘ Prod.snd) (measurable_snd.comp measurable_fst)
    (measurable_snd.comp measurable_snd) hβ hε hscale g hg D hGD
  have hC₀ : 0 ≤ C := (abs_nonneg (f (fun _ => 1))).trans (hFC (fun _ => 1))
  have hD₀ : 0 ≤ D := (abs_nonneg (g (fun _ => 1))).trans (hGD (fun _ => 1))
  exact (abs_condLaw5_block_covariance_le_touchingExteriorJointCoupling
    β (fun _ => 1) q r hSep f g hf hg C D hFC hGD γ hγ₁ hγ₂).trans
      (add_le_add (mul_le_mul_of_nonneg_left hQ hD₀) (mul_le_mul_of_nonneg_left hR hC₀))

set_option maxHeartbeats 800000 in
/-- A coupling of the joint touching exterior to its product marginals
gives the transport-cost bound for separated tests under the exact
identity-coarse Wilson law, with bad-profile masses from those marginals. -/
theorem abs_condLaw5_block_covariance_le_profile_transport_add_bad {β ε κ : ℝ}
    (hβ : 1 ≤ β) (hε : 0 ≤ ε) (hscale : β * ε ^ 2 ≤ κ ^ 2)
    (q r : Block d N) (hSep : ¬ InCollar q r)
    (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (C D : ℝ) (hFC : ∀ a, |f a| ≤ C) (hGD : ∀ b, |g b| ≤ D)
    (γ : Measure ((TouchingExteriorConfig (s := s) q × TouchingExteriorConfig (s := s) r) ×
      (TouchingExteriorConfig (s := s) q × TouchingExteriorConfig (s := s) r)))
    (hγ₁ : γ.map Prod.fst = touchingExteriorJointLaw β (fun _ => 1) q r)
    (hγ₂ : γ.map Prod.snd = ((touchingExteriorJointLaw β (fun _ => 1) q r).map Prod.fst).prod
      ((touchingExteriorJointLaw β (fun _ => 1) q r).map Prod.snd)) :
    let ν := touchingExteriorJointLaw (s := s) β (fun _ => 1) q r
    let Kq := 256 * C * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ
    let Kr := 256 * D * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N r)) κ
    |covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
      (fun W => g (fun b => W b.1.1.1)) (condLaw5 β (fun _ => 1))| ≤
      D * (Kq * (∫ z, touchingProfileCost q z.1.1 z.2.1 ∂γ) + 4 * C * (ν.map Prod.fst).real
        (smallTouchingProfile q ε)ᶜ) +
      C * (Kr * (∫ z, touchingProfileCost r z.1.2 z.2.2 ∂γ) + 4 * D * (ν.map Prod.snd).real
        (smallTouchingProfile r ε)ᶜ) := by
  let ν := touchingExteriorJointLaw (s := s) β (fun _ => 1) q r
  let νq := ν.map Prod.fst
  let νr := ν.map Prod.snd
  letI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (((measurable_readTouchingExterior (s := s) q).prodMk
      (measurable_readTouchingExterior (s := s) r)).aemeasurable)
  letI : IsProbabilityMeasure νq := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  letI : IsProbabilityMeasure νr := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  letI : IsProbabilityMeasure γ := ⟨by
    have h := congrArg (fun m : Measure (TouchingExteriorConfig (s := s) q ×
      TouchingExteriorConfig (s := s) r) => m Set.univ) hγ₁
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
    exact h.trans (measure_univ (μ := ν))⟩
  have hq₁ : γ.map (Prod.fst ∘ Prod.fst) = νq := by rw [← Measure.map_map measurable_fst measurable_fst, hγ₁]
  have hr₁ : γ.map (Prod.snd ∘ Prod.fst) = νr := by rw [← Measure.map_map measurable_snd measurable_fst, hγ₁]
  have hq₂ : γ.map (Prod.fst ∘ Prod.snd) = νq := by
    rw [← Measure.map_map measurable_fst measurable_snd, hγ₂,
      (measurePreserving_fst (μ := νq) (ν := νr)).map_eq]
  have hr₂ : γ.map (Prod.snd ∘ Prod.snd) = νr := by
    rw [← Measure.map_map measurable_snd measurable_snd, hγ₂,
      (measurePreserving_snd (μ := νq) (ν := νr)).map_eq]
  have hQ := integral_touchingExteriorMean_displacement_le_profileCost_add_bad γ q νq
    (Prod.fst ∘ Prod.fst) (Prod.fst ∘ Prod.snd)
    (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
    hq₁ hq₂ hβ hε hscale f hf C hFC
  have hR := integral_touchingExteriorMean_displacement_le_profileCost_add_bad γ r νr
    (Prod.snd ∘ Prod.fst) (Prod.snd ∘ Prod.snd)
    (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
    hr₁ hr₂ hβ hε hscale g hg D hGD
  have hC₀ : 0 ≤ C := (abs_nonneg (f (fun _ => 1))).trans (hFC (fun _ => 1))
  have hD₀ : 0 ≤ D := (abs_nonneg (g (fun _ => 1))).trans (hGD (fun _ => 1))
  exact (abs_condLaw5_block_covariance_le_touchingExteriorJointCoupling
    β (fun _ => 1) q r hSep f g hf hg C D hFC hGD γ hγ₁ hγ₂).trans
      (add_le_add (mul_le_mul_of_nonneg_left hQ hD₀) (mul_le_mul_of_nonneg_left hR hC₀))

/-- The Stage 10 collar estimate gives the failure probability of the
intrinsic profile event under the exact touching marginal. -/
theorem touchingExterior_marginal_bad_le_etaCol
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 1 ≤ β) (hp : 0 < p)
    (hsp : (s : ℝ) ^ 2 * p ^ 2 ≤ β) (q : Block d N) :
    let ε := Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β))
    ((condLaw5 β (fun _ => 1)).map (readTouchingExterior (s := s) q)).real
      (smallTouchingProfile q ε)ᶜ ≤ etaCol d s β p := by
  classical
  let ε := Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β))
  let μ := condLaw5 (d := d) (s := s) (N := N) β (fun _ => (1 : SU2))
  have hEq : readTouchingExterior (s := s) q ⁻¹' smallTouchingProfile q ε = goodSet (s := s) ε q := by
    ext W
    change (∀ c : {c : EL d s N q // c ∈ touchingExteriorLinks (s := s) q},
      qd (extOf q W c.1) SU2.one ≤ ε) ↔ ∀ c : EL d s N q,
        TouchLink q c.1.1.1 → qd (extOf q W c) SU2.one ≤ ε
    constructor
    · intro h c hc
      have hm : c ∈ touchingExteriorLinks (s := s) q := by simp [touchingExteriorLinks, hc]
      exact h ⟨c, hm⟩
    · intro h c
      have hc : TouchLink q c.1.1.1.1 := (Finset.mem_filter.mp c.2).2
      exact h c.1 hc
  change (μ.map (readTouchingExterior (s := s) q)).real (smallTouchingProfile q ε)ᶜ ≤ _
  rw [Measure.real, Measure.map_apply (measurable_readTouchingExterior q)
      (measurableSet_smallTouchingProfile q ε).compl, Set.preimage_compl, hEq]
  change μ.real (goodSet (s := s) ε q)ᶜ ≤ _
  rw [measureReal_compl (measurableSet_goodSet ε q), probReal_univ]
  have h := good_prob_one_ge hs hd hβ hp hsp q
  change 1 - etaCol d s β p ≤ μ.real (goodSet (s := s) ε q) at h
  linarith

set_option maxHeartbeats 800000 in
/-- The exact separated-block covariance bound with the Stage 10 cutoff
and both projected failure probabilities discharged. -/
theorem abs_condLaw5_block_covariance_le_profile_transport_add_etaCol
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 1 ≤ β) (hp : 0 < p)
    (hsp : (s : ℝ) ^ 2 * p ^ 2 ≤ β)
    (q r : Block d N) (hSep : ¬ InCollar q r)
    (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (C D : ℝ) (hFC : ∀ a, |f a| ≤ C) (hGD : ∀ b, |g b| ≤ D)
    (γ : Measure ((TouchingExteriorConfig (s := s) q × TouchingExteriorConfig (s := s) r) ×
      (TouchingExteriorConfig (s := s) q × TouchingExteriorConfig (s := s) r)))
    (hγ₁ : γ.map Prod.fst = touchingExteriorJointLaw β (fun _ => 1) q r)
    (hγ₂ : γ.map Prod.snd = ((touchingExteriorJointLaw β (fun _ => 1) q r).map Prod.fst).prod
      ((touchingExteriorJointLaw β (fun _ => 1) q r).map Prod.snd)) :
    let κ := Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2))
    let Kq := 256 * C * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ
    let Kr := 256 * D * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N r)) κ
    |covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
      (fun W => g (fun b => W b.1.1.1)) (condLaw5 β (fun _ => 1))| ≤
      D * Kq * (∫ z, touchingProfileCost q z.1.1 z.2.1 ∂γ) +
      C * Kr * (∫ z, touchingProfileCost r z.1.2 z.2.2 ∂γ) + 8 * C * D * etaCol d s β p := by
  let ε := Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β))
  let κ := Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2))
  have hβ₀ : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hscale : β * ε ^ 2 ≤ κ ^ 2 := by
    dsimp [ε, κ]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
    exact le_rfl
  have hcov := abs_condLaw5_block_covariance_le_profile_transport_add_bad
    hβ (Real.sqrt_nonneg _) hscale q r hSep f g hf hg C D hFC hGD γ hγ₁ hγ₂
  have hq : (touchingExteriorJointLaw (s := s) β (fun _ => 1) q r).map Prod.fst =
      (condLaw5 β (fun _ => 1)).map (readTouchingExterior (s := s) q) := by
    rw [touchingExteriorJointLaw, Measure.map_map measurable_fst
      ((measurable_readTouchingExterior (s := s) q).prodMk
        (measurable_readTouchingExterior (s := s) r))]
    rfl
  have hr : (touchingExteriorJointLaw (s := s) β (fun _ => 1) q r).map Prod.snd =
      (condLaw5 β (fun _ => 1)).map (readTouchingExterior (s := s) r) := by
    rw [touchingExteriorJointLaw, Measure.map_map measurable_snd
      ((measurable_readTouchingExterior (s := s) q).prodMk
        (measurable_readTouchingExterior (s := s) r))]
    rfl
  dsimp only at hcov
  rw [hq, hr] at hcov
  have hC₀ : 0 ≤ C := (abs_nonneg (f (fun _ => 1))).trans (hFC (fun _ => 1))
  have hD₀ : 0 ≤ D := (abs_nonneg (g (fun _ => 1))).trans (hGD (fun _ => 1))
  let Tq := 256 * C * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N q)) κ *
    (∫ z, touchingProfileCost q z.1.1 z.2.1 ∂γ)
  let Tr := 256 * D * Real.sqrt β * d * identityBlockChordMomentConstant d s (Fintype.card (BL d s N r)) κ *
    (∫ z, touchingProfileCost r z.1.2 z.2.2 ∂γ)
  have hQ := mul_le_mul_of_nonneg_left (touchingExterior_marginal_bad_le_etaCol hs hd hβ hp hsp q)
    (show 0 ≤ 4 * C by positivity)
  have hR := mul_le_mul_of_nonneg_left (touchingExterior_marginal_bad_le_etaCol hs hd hβ hp hsp r)
    (show 0 ≤ 4 * D by positivity)
  have hTail : _ ≤ D * (Tq + 4 * C * etaCol d s β p) + C * (Tr + 4 * D * etaCol d s β p) :=
    add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right hQ Tq) hD₀)
      (mul_le_mul_of_nonneg_left (add_le_add_right hR Tr) hC₀)
  refine (hcov.trans hTail).trans_eq ?_
  dsimp [Tq, Tr, κ]
  ring

#print axioms exists_thermal_hot_blocks_in_regional_field_uniform_le
#print axioms exists_thermal_hot_link_blocks_with_cold_pins_le
#print axioms exists_thermal_two_copy_hot_link_blocks_with_cold_pins_bounds
#print axioms exists_thermal_two_copy_hot_link_blocks_with_cold_pins_le
#print axioms abs_specKR_real_sub_le_touchingChordSum
#print axioms specKR_cross_inequality_of_regional_action_difference
#print axioms measurable_regionalTouchingChordSum
#print axioms abs_integral_specKR_real_sub_le_touchingChordSum
#print axioms abs_specKR_real_sub_le_touchingChordSum_half_exponent
#print axioms exists_specKRBlockChart_thermal_mass_loss_le
#print axioms specKR_apply_le_of_touchingChordSum
#print axioms exists_specKR_coupling_eq_of_touchingChordSum
#print axioms exists_specKR_coupling_eq_of_touchingChordSum_overlap
#print axioms exists_measurable_specKR_coupling
#print axioms exists_measurable_specKR_coupling_of_touchingChordSum
#print axioms abs_integral_specKR_sub_le_of_bounded_filling_test
#print axioms abs_integral_specKR_sub_le_averaged_bounded_filling_test
#print axioms abs_integral_specKR_sub_le_mean_touchingChordSum
#print axioms regionalTouchingChordSum_le_linkCost
#print axioms regionalTouchingLinkCost_extR_eq
#print axioms regionalTouchingLinkCost_after_merge_eq
#print axioms regionalNextTouchingCost_le
#print axioms integral_regionalNextTouchingCost_le
#print axioms abs_integral_specKR_sub_le_mean_touchingLinkCost
#print axioms exists_specKR_mixed_coupling_of_mean_touchingLinkCost
#print axioms exists_regionalWilsonFieldLaw_joint_heatBath
#print axioms exists_regionalWilsonFieldLaw_two_heatBaths
#print axioms regionalWilsonFieldLaw_ae_fixed_pins
#print axioms exists_thermal_hot_blocks_with_cold_pins_le
#print axioms regionalWilsonFieldLaw_thermal_activeCollar_le_of_terminal_cap
#print axioms regionalWilsonFieldLaw_thermal_hot_region_with_cold_pins_le
#print axioms outerShell_activeCollarRegion_subset_closed_succ
#print axioms exists_thermal_hot_blocks_in_regional_field_le
#print axioms regionalWilsonFieldLaw_thermal_shellGrowth_le_exponential
#print axioms regionalWilsonFieldLaw_thermal_shellGrowth_le_of_terminal_cap
#print axioms regionalWilsonFieldLaw_thermal_hot_region_cheap_shell_le
#print axioms lintegral_regionalWilsonFieldLaw_heatBath_cond_of_subset
#print axioms exists_thermal_hot_blocks_after_exterior_history_le
#print axioms regionalHeatBathExteriorHistory_terminal_weight
#print axioms exists_thermal_hot_blocks_after_protected_updates_le
#print axioms regionalHeatBathSequence_factors_through_protected_exterior
#print axioms exists_thermal_hot_blocks_after_regional_updates_le
#print axioms lintegral_regionalHeatBathSequence_reversal
#print axioms lintegral_regionalHeatBathSequence_stationary
#print axioms exists_thermal_two_copy_hot_link_blocks_le
#print axioms exists_directThermal_hot_blocks_after_refreshed_exterior_history_le
#print axioms regionalHeatBathExteriorHistory_terminal_weight_after_refresh
#print axioms exists_directThermal_hot_blocks_after_protected_refresh_le
#print axioms regionalHeatBathSequence_reverse_factors_of_protected_refresh
#print axioms exists_directThermal_two_copy_hot_link_blocks_uniform_le
#print axioms exists_directThermal_hot_link_blocks_uniform_le
#print axioms exists_directThermal_hot_blocks_uniform_le
#print axioms exists_thermal_hot_link_blocks_le
#print axioms exists_thermal_hot_blocks_le
#print axioms condLaw5_directThermal_shellGrowth_le_exponential
#print axioms condLaw5_directThermal_shellGrowth_le_of_terminal_cap
#print axioms condLaw5_thermal_shellGrowth_le_exponential
#print axioms condLaw5_thermal_shellGrowth_le_of_terminal_cap
#print axioms condLaw5_shellGrowth_le_of_terminal_cap
#print axioms card_shellGrowthRegion_le
#print axioms Tloc_le_block_cap
#print axioms condLaw5_shellGrowth_le
#print axioms shellGrowth_stops_or_energy_grows
#print axioms condLaw5_hot_region_cheap_shell_le
#print axioms condLaw5_hot_region_small_shell_le
#print axioms TR_identity_refill_le_outerShell_action
#print axioms condLaw5_directThermal_hot_region_cheap_shell_le
#print axioms condLaw5_thermal_hot_region_cheap_shell_le
#print axioms specKR_TR_tail_le_thermal
#print axioms specKR_TR_tail_le_thermal_above_reference
#print axioms specKR_TR_tail_le_partition_ratio
#print axioms regionActionPartition_le_gaussian_identity_coarse
#print axioms regionActionPartition_half_le_gaussian
#print axioms regionActionPartition_ge_cubic
#print axioms exteriorChordBudget_le_active_shell_add_cold_pins
#print axioms exteriorChordBudget_le_outerShell_action
#print axioms TR_arbitrary_exterior_coercivity
#print axioms TR_le_twice_add_touching_link_chords
#print axioms specKR_fillingChord_tail_of_refill_bound
#print axioms sum_qd_sq_region_le_refill_gap_add_exterior
#print axioms sum_qd_sq_region_le_TR
#print axioms sum_qd_sq_region_le_TR_identity_exterior
#print axioms sum_qd_sq_pinned_le_wilsonDev
#print axioms qd_pinned_link_le_owner_action
#print axioms qd_readTouchingExterior_le_owner_action
#print axioms touchingProfileCost_fill_sub_eq_blockCost_sub
#print axioms touchingProfiles_overlap_imp_twoBlockLift
#print axioms fillTouchingExterior_eq_of_not_inCollar
#print axioms fillTouchingExterior_one_eq_of_no_twoBlockLift
#print axioms readTouchingExterior_mergeV
#print axioms lintegral_touchingExteriorJointLaw_eq_block_update

#print axioms abs_condLaw5_block_covariance_le_split_profile_transport

#print axioms integral_touchingExteriorMean_displacement_le_split_profileCost

#print axioms abs_touchingExteriorMean_sub_le_beta_mul_profileCost

#print axioms abs_condLaw5_block_covariance_le_profile_transport_add_etaCol

#print axioms touchingExterior_marginal_bad_le_etaCol

#print axioms abs_condLaw5_block_covariance_le_profile_transport_add_bad

#print axioms integral_touchingExteriorMean_displacement_le_profileCost_add_bad

#print axioms abs_condLaw5_block_covariance_le_touchingExteriorJointCoupling

#print axioms abs_joint_covariance_le_marginal_product_coupling

#print axioms condLaw5_twoBlock_covariance_eq_touchingExteriorJointLaw

#print axioms abs_condLaw5_block_covariance_le_touching_cost_add_bad

#print axioms integral_specKV_mean_displacement_le_touching_cost_add_bad

#print axioms abs_condLaw5_block_covariance_le_coupling

#print axioms abs_covariance_le_coupling_displacements

end MathIR.YM.BalabanExteriorCovarianceCoupling
