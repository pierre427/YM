/-
  MathIR/YM/SU2ProductHaarTransferAndGaugeFixBridge.lean
  ------------------------------------------------------
  Exact Measure-Level Gauge-Orbit Averaging Projection `gaugeAvg`,
  Gauge-Covariant RG Pushforward Measure Invariance, and Unconditional
  Product-Haar Maximal-Tree Gauge-Fixing Reduction on the Authoritative
  Physical Wilson Measure `wilsonMeasure (prodHaar L) β P`
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorry`, zero warnings,
  standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities A, B, C & D):
  Makes `SU2ProductHaarWilsonMeasure.prodHaar` and
  `wilsonMeasure (prodHaar L) β P` the authoritative physical measure for:

  1. **Exact Measure-Level Gauge-Orbit Averaging Projection `gaugeAvg` on
     `wilsonMeasure (prodHaar L) β P`:**
     - Defines `gaugeAvg src dst F U := ∫ g : V → SU2, F (gaugeTransform src dst g U) ∂(prodHaar V)`.
     - Proves `gaugeAvg_gaugeTransform` (exact gauge invariance of `gaugeAvg`),
       `gaugeAvg_eq_self_of_isGaugeInvariant`, `isGaugeInvariant_iff_gaugeAvg_eq`,
       and `gaugeAvg_idem` (exact idempotence).
     - Proves `integral_wilsonMeasure_eq_wilsonExpect` connecting Bochner integration
       against `wilsonMeasure μ₀ β P` directly to `wilsonExpect μ₀ β P`.
     - Proves `integral_gaugeAvg_wilsonMeasure` and `wilsonExpect_gaugeAvg` (exact
       expectation preservation via Fubini + `wilsonMeasure_map_gaugeTransform`).
     - Proves `integral_mul_gaugeAvg_wilsonMeasure` (exact `L²(wilsonMeasure)`
       self-adjointness of `gaugeAvg`).
     - Proves `wilsonExpect_eq_zero_of_gaugeAvg_eq_zero` (general Elitzur-type
       vanishing criterion) and `wilsonExpect_halfTr_link_eq_zero` (Elitzur's
       theorem for any open link with `src l ≠ dst l`).

  2. **Exact Measure-Level Gauge Invariance of Gauge-Covariant Block-Spin RG
     Pushforward Measures:**
     - For any measurable gauge-covariant blocking map
       `B : (L → SU2) → (L_coarse → SU2)` intertwining a fine gauge transformation
       `g : V → SU2` with a coarse gauge transformation `g_coarse g : V_coarse → SU2`,
       defines `blockedWilsonMeasure B β P := Measure.map B (wilsonMeasure (prodHaar L) β P)`.
     - Proves `isProbabilityMeasure_blockedWilsonMeasure`,
       `blockedWilsonMeasure_map_gaugeTransform` (exact measure-level coarse gauge
       invariance `Measure.map (gaugeTransform src_c dst_c (g_coarse g)) μ_blocked = μ_blocked`),
       `integral_blockedWilsonMeasure_gaugeTransform` (exact coarse expectation
       invariance), `integral_gaugeAvg_blockedWilsonMeasure`, and
       `blockedWilsonMeasure_elitzur_of_gaugeAvg_eq_zero` (coarse Elitzur vanishing).

  3. **Unconditional Product-Haar Discharge of Maximal-Tree Gauge Fixing &
     Gauge-Orbit Reduction:**
     - Constructs `TreeGaugeFixing`, `RootedForest`, and `RootedForest.toTreeGaugeFixing`
       directly on the `SU2WilsonMeasureAndGauge` / `SU2ProductHaarWilsonMeasure` stack.
     - Proves `wilsonExpect_prodHaar_gaugeFix_eq`,
       `integral_prodHaar_maximalTree_reduction`,
       `wilsonZ_prodHaar_maximalTree_reduction`, and
       `wilsonExpect_prodHaar_maximalTree_reduction` unconditionally on `prodHaar L`
       for every bounded measurable gauge-invariant observable, discharging all
       base-measure and bi-invariance hypotheses on `su2Haar` and `prodHaar L`.

  `what_it_does_not_establish`:
  - Does not compute the explicit coarse effective action `S_eff` (Radon–Nikodym
    derivative of `blockedWilsonMeasure B β P` with respect to `prodHaar L_coarse`)
    or prove multiscale RG contraction.
  - Does not establish reflection positivity, uniform-in-volume exponential clustering,
    a positive lattice transfer-matrix mass gap, or the continuum limit of 4D `SU(2)`
    Yang–Mills (`scope: "exploratory_research"`).
-/

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import MathIR.YM.SU2ProductHaarWilsonMeasure

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

namespace MathIR.YM.SU2ProductHaarTransferAndGaugeFix

-- ============================================================================
-- Section 0: Foundational Action & Measure Identities on `prodHaar` / `wilsonMeasure`
-- ============================================================================

section ActionAndMeasureIdentities

variable {V L : Type*}

/-- Gauge invariance predicate on link configurations `L → SU2`. -/
def IsGaugeInvariant (src dst : L → V) (F : (L → SU2) → ℝ) : Prop :=
  ∀ (g : V → SU2) (U : L → SU2), F (gaugeTransform src dst g U) = F U

/-- Composition law of local `SU(2)` gauge transformations:
    `gaugeTransform g₁ (gaugeTransform g₂ U) = gaugeTransform (g₁ * g₂) U`. -/
lemma gaugeTransform_comp (src dst : L → V) (g₁ g₂ : V → SU2) (U : L → SU2) :
    gaugeTransform src dst g₁ (gaugeTransform src dst g₂ U) =
      gaugeTransform src dst (fun v => g₁ v * g₂ v) U := by
  funext l
  change g₁ (src l) * ((g₂ (src l) * (U l * (g₂ (dst l))⁻¹)) * (g₁ (dst l))⁻¹) =
    (g₁ (src l) * g₂ (src l)) * (U l * (g₁ (dst l) * g₂ (dst l))⁻¹)
  group

/-- Identity local gauge transformation fixes every link configuration. -/
lemma gaugeTransform_one (src dst : L → V) (U : L → SU2) :
    gaugeTransform src dst (fun _ => (1 : SU2)) U = U := by
  funext l
  change (1 : SU2) * (U l * (1 : SU2)⁻¹) = U l
  group

/-- Joint measurability of `(g, U) ↦ gaugeTransform src dst g U`. -/
lemma measurable_gaugeTransform_uncurry (src dst : L → V) :
    Measurable (fun p : (V → SU2) × (L → SU2) => gaugeTransform src dst p.1 p.2) := by
  refine measurable_pi_lambda _ fun l => ?_
  have hg_src : Measurable (fun p : (V → SU2) × (L → SU2) => p.1 (src l)) :=
    (measurable_pi_apply (src l)).comp measurable_fst
  have hU_l : Measurable (fun p : (V → SU2) × (L → SU2) => p.2 l) :=
    (measurable_pi_apply l).comp measurable_snd
  have hg_dst_inv : Measurable (fun p : (V → SU2) × (L → SU2) => SU2.inv (p.1 (dst l))) :=
    SU2.measurable_inv.comp ((measurable_pi_apply (dst l)).comp measurable_fst)
  exact SU2.measurable_mul.comp (hg_src.prodMk (SU2.measurable_mul.comp (hU_l.prodMk hg_dst_inv)))

/-- Joint measurability of `(U, g) ↦ gaugeTransform src dst g U`. -/
lemma measurable_gaugeTransform_swap (src dst : L → V) :
    Measurable (fun p : (L → SU2) × (V → SU2) => gaugeTransform src dst p.2 p.1) :=
  (measurable_gaugeTransform_uncurry src dst).comp measurable_swap

/-- Right multiplication on the vertex gauge group `(V → SU2)` as a measurable equivalence. -/
def mulRightProdEquiv (g₀ : V → SU2) : (V → SU2) ≃ᵐ (V → SU2) where
  toFun := fun g v => g v * g₀ v
  invFun := fun g v => g v * (g₀ v)⁻¹
  left_inv g := by funext v; group
  right_inv g := by funext v; group
  measurable_toFun := measurable_pi_lambda _ fun v =>
    (continuous_mul_const (g₀ v)).measurable.comp (measurable_pi_apply v)
  measurable_invFun := measurable_pi_lambda _ fun v =>
    (continuous_mul_const (g₀ v)⁻¹).measurable.comp (measurable_pi_apply v)

/-- Pointwise inversion on the vertex gauge group `(V → SU2)` as a measurable equivalence. -/
def invProdEquiv (V : Type*) : (V → SU2) ≃ᵐ (V → SU2) where
  toFun := fun g v => (g v)⁻¹
  invFun := fun g v => (g v)⁻¹
  left_inv g := by funext v; group
  right_inv g := by funext v; group
  measurable_toFun := measurable_pi_lambda _ fun v =>
    continuous_inv.measurable.comp (measurable_pi_apply v)
  measurable_invFun := measurable_pi_lambda _ fun v =>
    continuous_inv.measurable.comp (measurable_pi_apply v)

/-- Right multiplication on `(V → SU2)` preserves `prodHaar V`. -/
lemma measurePreserving_mulRightProd [Fintype V] (g₀ : V → SU2) :
    MeasurePreserving (mulRightProdEquiv g₀) (prodHaar V) (prodHaar V) := by
  unfold prodHaar
  exact MeasureTheory.measurePreserving_pi (fun _ : V => su2Haar) (fun _ : V => su2Haar)
    (fun v => measurePreserving_mul_right (g₀ v))

/-- Pointwise inversion on `(V → SU2)` preserves `prodHaar V`. -/
lemma measurePreserving_invProd [Fintype V] :
    MeasurePreserving (invProdEquiv V) (prodHaar V) (prodHaar V) := by
  unfold prodHaar
  exact MeasureTheory.measurePreserving_pi (fun _ : V => su2Haar) (fun _ : V => su2Haar)
    (fun _ => measurePreserving_inv)

/-- Exact measure-preserving local gauge invariance of `wilsonMeasure (prodHaar L) β P`. -/
lemma measurePreserving_gaugeTransform_wilsonMeasure [Fintype L]
    (src dst : L → V) (g : V → SU2) (β : ℝ) (P : Finset (Plaq src dst)) :
    MeasurePreserving (gaugeTransform src dst g)
      (wilsonMeasure (prodHaar L) β P) (wilsonMeasure (prodHaar L) β P) :=
  ⟨(gaugeTransformEquiv src dst g).measurable, wilsonMeasure_map_gaugeTransform g β P⟩

/-- **Exact Identification of Bochner Integration Against `wilsonMeasure` with `wilsonExpect`:**
    For any probability base measure `μ₀`, any `β`, `P`, and any `F : (L → SU2) → ℝ`,
    `∫ U, F U ∂(wilsonMeasure μ₀ β P) = wilsonExpect μ₀ β P F`. -/
theorem integral_wilsonMeasure_eq_wilsonExpect {src dst : L → V}
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) (F : (L → SU2) → ℝ) :
    ∫ U, F U ∂(wilsonMeasure μ₀ β P) = wilsonExpect μ₀ β P F := by
  unfold wilsonMeasure wilsonExpect
  rw [integral_smul_measure]
  have hZpos : 0 < wilsonZ μ₀ β P := wilsonZ_pos μ₀ β P
  have htoReal : ((ENNReal.ofReal (wilsonZ μ₀ β P))⁻¹).toReal = (wilsonZ μ₀ β P)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le]
  rw [htoReal, smul_eq_mul]
  congr 1
  have hmeas_w : Measurable (fun U => ENNReal.ofReal (wilsonWeight β P U)) :=
    (measurable_wilsonWeight β P).ennreal_ofReal
  have hlt_top : ∀ᵐ U ∂μ₀, ENNReal.ofReal (wilsonWeight β P U) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_w hlt_top]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (wilsonWeight_pos β P U).le, smul_eq_mul, mul_comm]

/-- Helper: integrability of a bounded measurable function on any probability space. -/
private lemma integrable_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bd : ∀ x, |f x| ≤ C) :
    Integrable f μ := by
  refine Integrable.of_bound hf_meas.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using hf_bd x

end ActionAndMeasureIdentities

-- ============================================================================
-- Section 1: Exact Measure-Level Gauge-Orbit Averaging Projection `gaugeAvg`
-- ============================================================================

section GaugeOrbitAveraging

variable {V L : Type*} [Fintype V]

/-- **Measure-Level Gauge-Orbit Averaging Operator `gaugeAvg`:**
    averages an observable `F : (L → SU2) → ℝ` over the full local gauge group
    `(V → SU2)` with respect to the normalized product Haar measure `prodHaar V`. -/
noncomputable def gaugeAvg (src dst : L → V) (F : (L → SU2) → ℝ) (U : L → SU2) : ℝ :=
  ∫ g : V → SU2, F (gaugeTransform src dst g U) ∂(prodHaar V)

/-- **Exact Gauge Invariance of `gaugeAvg`:**
    for every `F`, `g : V → SU2`, and `U : L → SU2`,
    `gaugeAvg src dst F (gaugeTransform src dst g U) = gaugeAvg src dst F U`. -/
theorem gaugeAvg_gaugeTransform (src dst : L → V) (F : (L → SU2) → ℝ)
    (g : V → SU2) (U : L → SU2) :
    gaugeAvg src dst F (gaugeTransform src dst g U) = gaugeAvg src dst F U := by
  unfold gaugeAvg
  simp_rw [gaugeTransform_comp]
  exact (measurePreserving_mulRightProd g).integral_comp
    (mulRightProdEquiv g).measurableEmbedding (fun h => F (gaugeTransform src dst h U))

/-- `gaugeAvg src dst F` is always gauge-invariant. -/
theorem isGaugeInvariant_gaugeAvg (src dst : L → V) (F : (L → SU2) → ℝ) :
    IsGaugeInvariant src dst (gaugeAvg src dst F) :=
  fun g U => gaugeAvg_gaugeTransform src dst F g U

/-- **Fixed Points of `gaugeAvg`:**
    every gauge-invariant observable satisfies `gaugeAvg src dst F = F`. -/
theorem gaugeAvg_eq_self_of_isGaugeInvariant (src dst : L → V) {F : (L → SU2) → ℝ}
    (hF : IsGaugeInvariant src dst F) :
    gaugeAvg src dst F = F := by
  funext U
  unfold gaugeAvg
  simp_rw [hF _ U]
  simp

/-- Characterization of gauge-invariant observables as exact fixed points of `gaugeAvg`. -/
theorem isGaugeInvariant_iff_gaugeAvg_eq (src dst : L → V) (F : (L → SU2) → ℝ) :
    IsGaugeInvariant src dst F ↔ gaugeAvg src dst F = F :=
  ⟨gaugeAvg_eq_self_of_isGaugeInvariant src dst, fun h g U => by
    rw [← h]; exact gaugeAvg_gaugeTransform src dst F g U⟩

/-- **Exact Idempotence of `gaugeAvg`:**
    `gaugeAvg src dst (gaugeAvg src dst F) = gaugeAvg src dst F`. -/
theorem gaugeAvg_idem (src dst : L → V) (F : (L → SU2) → ℝ) :
    gaugeAvg src dst (gaugeAvg src dst F) = gaugeAvg src dst F :=
  gaugeAvg_eq_self_of_isGaugeInvariant src dst (isGaugeInvariant_gaugeAvg src dst F)

/-- **Exact Expectation Preservation of `gaugeAvg` on Any Gauge-Invariant Probability Measure:**
    if `μ` is a probability measure on `L → SU2` invariant under `gaugeTransform src dst g`
    for every `g : V → SU2`, then for every bounded measurable `F`,
    `∫ U, gaugeAvg src dst F U ∂μ = ∫ U, F U ∂μ`. -/
theorem integral_gaugeAvg_of_gaugeInvariant_measure (src dst : L → V)
    (μ : Measure (L → SU2)) [IsProbabilityMeasure μ]
    (hμ : ∀ g : V → SU2, Measure.map (gaugeTransform src dst g) μ = μ)
    (F : (L → SU2) → ℝ) (hF_meas : Measurable F)
    (hF_bd : ∃ C : ℝ, ∀ U : L → SU2, |F U| ≤ C) :
    ∫ U, gaugeAvg src dst F U ∂μ = ∫ U, F U ∂μ := by
  rcases hF_bd with ⟨C, hC⟩
  have hint : Integrable
      (Function.uncurry fun U (g : V → SU2) => F (gaugeTransform src dst g U))
      (μ.prod (prodHaar V)) :=
    integrable_of_bounded (μ.prod (prodHaar V))
      (hF_meas.comp (measurable_gaugeTransform_swap src dst))
      (fun p => hC (gaugeTransform src dst p.2 p.1))
  unfold gaugeAvg
  rw [integral_integral_swap hint]
  have hinner : ∀ g : V → SU2,
      (∫ U, F (gaugeTransform src dst g U) ∂μ) = ∫ U, F U ∂μ := fun g =>
    (⟨(gaugeTransformEquiv src dst g).measurable, hμ g⟩ : MeasurePreserving _ μ μ).integral_comp
      (gaugeTransformEquiv src dst g).measurableEmbedding F
  simp_rw [hinner]
  simp

/-- **Exact Expectation Preservation of `gaugeAvg` on the Physical Wilson Measure
    `wilsonMeasure (prodHaar L) β P`:** -/
theorem integral_gaugeAvg_wilsonMeasure [Fintype L]
    (src dst : L → V) (β : ℝ) (P : Finset (Plaq src dst))
    (F : (L → SU2) → ℝ) (hF_meas : Measurable F)
    (hF_bd : ∃ C : ℝ, ∀ U : L → SU2, |F U| ≤ C) :
    ∫ U, gaugeAvg src dst F U ∂(wilsonMeasure (prodHaar L) β P) =
      ∫ U, F U ∂(wilsonMeasure (prodHaar L) β P) := by
  haveI : IsProbabilityMeasure (wilsonMeasure (prodHaar L) β P) :=
    isProbabilityMeasure_wilsonMeasure (prodHaar L) β P
  exact integral_gaugeAvg_of_gaugeInvariant_measure src dst
    (wilsonMeasure (prodHaar L) β P)
    (fun g => wilsonMeasure_map_gaugeTransform g β P)
    F hF_meas hF_bd

/-- Equivalent `wilsonExpect` form of exact expectation preservation of `gaugeAvg`. -/
theorem wilsonExpect_gaugeAvg [Fintype L]
    (src dst : L → V) (β : ℝ) (P : Finset (Plaq src dst))
    (F : (L → SU2) → ℝ) (hF_meas : Measurable F)
    (hF_bd : ∃ C : ℝ, ∀ U : L → SU2, |F U| ≤ C) :
    wilsonExpect (prodHaar L) β P (gaugeAvg src dst F) =
      wilsonExpect (prodHaar L) β P F := by
  rw [← integral_wilsonMeasure_eq_wilsonExpect, ← integral_wilsonMeasure_eq_wilsonExpect]
  exact integral_gaugeAvg_wilsonMeasure src dst β P F hF_meas hF_bd

/-- **Exact Self-Adjointness of `gaugeAvg` in `L²(wilsonMeasure (prodHaar L) β P)`:**
    for all bounded measurable `F, G : (L → SU2) → ℝ`,
    `∫ U, F U * gaugeAvg src dst G U ∂μW = ∫ U, gaugeAvg src dst F U * G U ∂μW`. -/
theorem integral_mul_gaugeAvg_wilsonMeasure [Fintype L]
    (src dst : L → V) (β : ℝ) (P : Finset (Plaq src dst))
    (F G : (L → SU2) → ℝ)
    (hF_meas : Measurable F) (hF_bd : ∃ CF : ℝ, ∀ U, |F U| ≤ CF)
    (hG_meas : Measurable G) (hG_bd : ∃ CG : ℝ, ∀ U, |G U| ≤ CG) :
    ∫ U, F U * gaugeAvg src dst G U ∂(wilsonMeasure (prodHaar L) β P) =
      ∫ U, gaugeAvg src dst F U * G U ∂(wilsonMeasure (prodHaar L) β P) := by
  set μW := wilsonMeasure (prodHaar L) β P
  haveI : IsProbabilityMeasure μW := isProbabilityMeasure_wilsonMeasure (prodHaar L) β P
  rcases hF_bd with ⟨CF, hCF⟩
  rcases hG_bd with ⟨CG, hCG⟩
  have hCF_nn : 0 ≤ CF := le_trans (abs_nonneg _) (hCF (fun _ => 1))
  have hint₁ : Integrable
      (Function.uncurry fun U (g : V → SU2) => F U * G (gaugeTransform src dst g U))
      (μW.prod (prodHaar V)) := by
    refine integrable_of_bounded (μW.prod (prodHaar V))
      ((hF_meas.comp measurable_fst).mul (hG_meas.comp (measurable_gaugeTransform_swap src dst)))
      (C := CF * CG) fun p => ?_
    dsimp only [Function.uncurry]
    rw [abs_mul]
    exact mul_le_mul (hCF p.1) (hCG _) (abs_nonneg _) hCF_nn
  have hint₂ : Integrable
      (Function.uncurry fun (g : V → SU2) (U : L → SU2) =>
        F (gaugeTransform src dst (fun v => (g v)⁻¹) U) * G U)
      ((prodHaar V).prod μW) := by
    have hinv_meas : Measurable (fun p : (V → SU2) × (L → SU2) =>
        gaugeTransform src dst (fun v => (p.1 v)⁻¹) p.2) :=
      (measurable_gaugeTransform_uncurry src dst).comp
        (((invProdEquiv V).measurable.comp measurable_fst).prodMk measurable_snd)
    refine integrable_of_bounded ((prodHaar V).prod μW)
      ((hF_meas.comp hinv_meas).mul (hG_meas.comp measurable_snd))
      (C := CF * CG) fun p => ?_
    dsimp only [Function.uncurry]
    rw [abs_mul]
    exact mul_le_mul (hCF _) (hCG p.2) (abs_nonneg _) hCF_nn
  have hstep1 :
      ∫ U, F U * gaugeAvg src dst G U ∂μW =
        ∫ U, (∫ g : V → SU2, F U * G (gaugeTransform src dst g U) ∂(prodHaar V)) ∂μW := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    unfold gaugeAvg
    rw [← integral_const_mul]
  rw [hstep1, integral_integral_swap hint₁]
  have hchange : ∀ g : V → SU2,
      (∫ U, F U * G (gaugeTransform src dst g U) ∂μW) =
        ∫ U, F (gaugeTransform src dst (fun v => (g v)⁻¹) U) * G U ∂μW := by
    intro g
    let ginv : V → SU2 := fun v => (g v)⁻¹
    have hmp := measurePreserving_gaugeTransform_wilsonMeasure src dst ginv β P
    have hcomp := hmp.integral_comp (gaugeTransformEquiv src dst ginv).measurableEmbedding
      (fun U => F U * G (gaugeTransform src dst g U))
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [gaugeTransform_comp]
    have h1 : (fun v => g v * ginv v) = fun _ => (1 : SU2) := by
      funext v; exact mul_inv_cancel (g v)
    rw [h1, gaugeTransform_one]
  simp_rw [hchange]
  rw [integral_integral_swap hint₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have hinv := (measurePreserving_invProd (V := V)).integral_comp
    (invProdEquiv V).measurableEmbedding
    (fun g => F (gaugeTransform src dst g U) * G U)
  change ∫ g : V → SU2, F (gaugeTransform src dst (invProdEquiv V g) U) * G U ∂(prodHaar V) =
    gaugeAvg src dst F U * G U
  rw [hinv, integral_mul_const]
  rfl

/-- **General Elitzur-Type Vanishing Criterion on `wilsonMeasure (prodHaar L) β P`:**
    if a bounded measurable observable `F` has identically vanishing gauge-orbit average,
    then its physical Wilson expectation vanishes identically. -/
theorem wilsonExpect_eq_zero_of_gaugeAvg_eq_zero [Fintype L]
    (src dst : L → V) (β : ℝ) (P : Finset (Plaq src dst))
    (F : (L → SU2) → ℝ) (hF_meas : Measurable F)
    (hF_bd : ∃ C : ℝ, ∀ U : L → SU2, |F U| ≤ C)
    (havg : ∀ U : L → SU2, gaugeAvg src dst F U = 0) :
    wilsonExpect (prodHaar L) β P F = 0 := by
  rw [← wilsonExpect_gaugeAvg src dst β P F hF_meas hF_bd]
  have hzero : gaugeAvg src dst F = fun _ => 0 := funext havg
  rw [hzero]
  unfold wilsonExpect
  simp

/-- **Elitzur's Theorem for Any Open Link (`src l ≠ dst l`):**
    the gauge-orbit average of `U ↦ SU2.halfTr (U l)` vanishes identically, and hence
    `wilsonExpect (prodHaar L) β P (fun U => SU2.halfTr (U l)) = 0`. -/
theorem gaugeAvg_halfTr_link_eq_zero [DecidableEq V]
    (src dst : L → V) (l : L) (hne : src l ≠ dst l) (U : L → SU2) :
    gaugeAvg src dst (fun W => SU2.halfTr (W l)) U = 0 := by
  let gflip : V → SU2 := fun v => if v = src l then negOne else (1 : SU2)
  have hinv := gaugeAvg_gaugeTransform src dst (fun W => SU2.halfTr (W l)) gflip U
  have hneg : ∀ g : V → SU2,
      SU2.halfTr (gaugeTransform src dst g (gaugeTransform src dst gflip U) l) =
        -SU2.halfTr (gaugeTransform src dst g U l) := by
    intro g
    rw [gaugeTransform_comp]
    have hsrc : g (src l) * gflip (src l) = negOne * g (src l) := by
      simp only [gflip, ↓reduceIte]
      ext <;> simp [mul_def, SU2.mul, negOne]
    have hdst : g (dst l) * gflip (dst l) = g (dst l) := by
      simp [gflip, hne.symm]
    change SU2.halfTr ((g (src l) * gflip (src l)) * (U l * (g (dst l) * gflip (dst l))⁻¹)) =
      -SU2.halfTr (g (src l) * (U l * (g (dst l))⁻¹))
    rw [hsrc, hdst, mul_assoc]
    exact (negOne_mul_coords (g (src l) * (U l * (g (dst l))⁻¹))).1
  have h2 : gaugeAvg src dst (fun W => SU2.halfTr (W l)) (gaugeTransform src dst gflip U) =
      -gaugeAvg src dst (fun W => SU2.halfTr (W l)) U := by
    unfold gaugeAvg
    simp_rw [hneg]
    exact integral_neg _
  linarith

theorem wilsonExpect_halfTr_link_eq_zero [DecidableEq V] [Fintype L]
    (src dst : L → V) (β : ℝ) (P : Finset (Plaq src dst))
    (l : L) (hne : src l ≠ dst l) :
    wilsonExpect (prodHaar L) β P (fun U => SU2.halfTr (U l)) = 0 :=
  wilsonExpect_eq_zero_of_gaugeAvg_eq_zero src dst β P
    (fun U => SU2.halfTr (U l))
    (SU2.measurable_halfTr.comp (measurable_pi_apply l))
    ⟨1, fun U => SU2.abs_halfTr_le_one (U l)⟩
    (gaugeAvg_halfTr_link_eq_zero src dst l hne)

end GaugeOrbitAveraging

-- ============================================================================
-- Section 2: Exact Measure-Level Gauge Invariance of Blocked RG Pushforward Measures
-- ============================================================================

section GaugeCovariantRGPushforward

variable {V L V_c L_c : Type*} [Fintype L]

/-- **Actual Pushforward Blocked Physical Wilson Measure:**
    `μ_blocked = B_* (wilsonMeasure (prodHaar L) β P)`. -/
noncomputable def blockedWilsonMeasure {src dst : L → V}
    (B : (L → SU2) → (L_c → SU2)) (β : ℝ) (P : Finset (Plaq src dst)) :
    Measure (L_c → SU2) :=
  Measure.map B (wilsonMeasure (prodHaar L) β P)

/-- `blockedWilsonMeasure B β P` is a genuine probability measure on `L_c → SU2`. -/
theorem isProbabilityMeasure_blockedWilsonMeasure {src dst : L → V}
    (B : (L → SU2) → (L_c → SU2)) (hB : Measurable B)
    (β : ℝ) (P : Finset (Plaq src dst)) :
    IsProbabilityMeasure (blockedWilsonMeasure B β P) := by
  haveI : IsProbabilityMeasure (wilsonMeasure (prodHaar L) β P) :=
    isProbabilityMeasure_wilsonMeasure (prodHaar L) β P
  exact Measure.isProbabilityMeasure_map hB.aemeasurable

/-- **Exact Measure-Level Coarse Gauge Invariance of `blockedWilsonMeasure`:**
    if `B` intertwines a fine gauge transformation `g : V → SU2` with a coarse gauge
    transformation `g_coarse g : V_c → SU2`, then
    `Measure.map (gaugeTransform src_c dst_c (g_coarse g)) (blockedWilsonMeasure B β P) = blockedWilsonMeasure B β P`. -/
theorem blockedWilsonMeasure_map_gaugeTransform
    {src dst : L → V} {src_c dst_c : L_c → V_c}
    (B : (L → SU2) → (L_c → SU2)) (hB : Measurable B)
    (β : ℝ) (P : Finset (Plaq src dst))
    (g : V → SU2) (g_coarse : (V → SU2) → (V_c → SU2))
    (hcov : ∀ U : L → SU2,
      B (gaugeTransform src dst g U) = gaugeTransform src_c dst_c (g_coarse g) (B U)) :
    Measure.map (gaugeTransform src_c dst_c (g_coarse g)) (blockedWilsonMeasure B β P) =
      blockedWilsonMeasure B β P := by
  unfold blockedWilsonMeasure
  have hmeas_gc : Measurable (gaugeTransform src_c dst_c (g_coarse g)) :=
    (gaugeTransformEquiv src_c dst_c (g_coarse g)).measurable
  have hmeas_g : Measurable (gaugeTransform src dst g) :=
    (gaugeTransformEquiv src dst g).measurable
  rw [Measure.map_map hmeas_gc hB]
  have hcomp : gaugeTransform src_c dst_c (g_coarse g) ∘ B = B ∘ gaugeTransform src dst g := by
    funext U
    exact (hcov U).symm
  rw [hcomp, ← Measure.map_map hB hmeas_g, wilsonMeasure_map_gaugeTransform g β P]

/-- **Exact Coarse Expectation Invariance under `blockedWilsonMeasure`:** -/
theorem integral_blockedWilsonMeasure_gaugeTransform
    {src dst : L → V} {src_c dst_c : L_c → V_c}
    (B : (L → SU2) → (L_c → SU2)) (hB : Measurable B)
    (β : ℝ) (P : Finset (Plaq src dst))
    (g : V → SU2) (g_coarse : (V → SU2) → (V_c → SU2))
    (hcov : ∀ U : L → SU2,
      B (gaugeTransform src dst g U) = gaugeTransform src_c dst_c (g_coarse g) (B U))
    (F_c : (L_c → SU2) → ℝ) :
    ∫ U_c, F_c (gaugeTransform src_c dst_c (g_coarse g) U_c) ∂(blockedWilsonMeasure B β P) =
      ∫ U_c, F_c U_c ∂(blockedWilsonMeasure B β P) := by
  have hmp : MeasurePreserving (gaugeTransform src_c dst_c (g_coarse g))
      (blockedWilsonMeasure B β P) (blockedWilsonMeasure B β P) :=
    ⟨(gaugeTransformEquiv src_c dst_c (g_coarse g)).measurable,
      blockedWilsonMeasure_map_gaugeTransform B hB β P g g_coarse hcov⟩
  exact hmp.integral_comp (gaugeTransformEquiv src_c dst_c (g_coarse g)).measurableEmbedding F_c

/-- **Full Coarse Gauge Invariance & Coarse Elitzur Vanishing for Surjectively Intertwining
    RG Blocking Maps:**
    whenever every coarse gauge transformation `g_c` lifts to a fine gauge transformation `g_f`
    intertwined by `B`, the blocked Wilson measure preserves coarse gauge-orbit averages and
    assigns zero expectation to every coarse observable whose coarse `gaugeAvg` vanishes. -/
theorem integral_gaugeAvg_blockedWilsonMeasure [Fintype V_c]
    {src dst : L → V} {src_c dst_c : L_c → V_c}
    (B : (L → SU2) → (L_c → SU2)) (hB : Measurable B)
    (β : ℝ) (P : Finset (Plaq src dst))
    (hcov : ∀ g_c : V_c → SU2, ∃ g_f : V → SU2,
      ∀ U : L → SU2, B (gaugeTransform src dst g_f U) = gaugeTransform src_c dst_c g_c (B U))
    (F_c : (L_c → SU2) → ℝ) (hF_meas : Measurable F_c)
    (hF_bd : ∃ C : ℝ, ∀ U_c : L_c → SU2, |F_c U_c| ≤ C) :
    ∫ U_c, gaugeAvg src_c dst_c F_c U_c ∂(blockedWilsonMeasure B β P) =
      ∫ U_c, F_c U_c ∂(blockedWilsonMeasure B β P) := by
  haveI : IsProbabilityMeasure (blockedWilsonMeasure B β P) :=
    isProbabilityMeasure_blockedWilsonMeasure B hB β P
  refine integral_gaugeAvg_of_gaugeInvariant_measure src_c dst_c
    (blockedWilsonMeasure B β P) (fun g_c => ?_) F_c hF_meas hF_bd
  rcases hcov g_c with ⟨g_f, hgf⟩
  exact blockedWilsonMeasure_map_gaugeTransform B hB β P g_f (fun _ => g_c) hgf

theorem blockedWilsonMeasure_elitzur_of_gaugeAvg_eq_zero [Fintype V_c]
    {src dst : L → V} {src_c dst_c : L_c → V_c}
    (B : (L → SU2) → (L_c → SU2)) (hB : Measurable B)
    (β : ℝ) (P : Finset (Plaq src dst))
    (hcov : ∀ g_c : V_c → SU2, ∃ g_f : V → SU2,
      ∀ U : L → SU2, B (gaugeTransform src dst g_f U) = gaugeTransform src_c dst_c g_c (B U))
    (F_c : (L_c → SU2) → ℝ) (hF_meas : Measurable F_c)
    (hF_bd : ∃ C : ℝ, ∀ U_c : L_c → SU2, |F_c U_c| ≤ C)
    (havg : ∀ U_c : L_c → SU2, gaugeAvg src_c dst_c F_c U_c = 0) :
    ∫ U_c, F_c U_c ∂(blockedWilsonMeasure B β P) = 0 := by
  rw [← integral_gaugeAvg_blockedWilsonMeasure B hB β P hcov F_c hF_meas hF_bd]
  have hzero : gaugeAvg src_c dst_c F_c = fun _ => 0 := funext havg
  rw [hzero]
  simp

end GaugeCovariantRGPushforward

-- ============================================================================
-- Section 3: Unconditional Product-Haar Discharge of Maximal-Tree Gauge Fixing
--            and Gauge-Orbit Reduction
-- ============================================================================

section MaximalTreeProductHaarDischarge

variable {V L : Type*}

/-- Combine tree-link variables `U_T` and non-tree-link variables `U_C` into a full
    configuration `L → SU2`. -/
def combineTreeNonTree (isTree : L → Prop) [DecidablePred isTree]
    (U_T : { l : L // isTree l } → SU2)
    (U_C : { l : L // ¬ isTree l } → SU2) : L → SU2 :=
  fun l => if h : isTree l then U_T ⟨l, h⟩ else U_C ⟨l, h⟩

/-- A maximal-tree / axial gauge fixing on `(V, L, src, dst)`: a map from the tree link
    variables `U_T` alone to a local gauge transformation `g : V → SU2` sending every tree
    link to `1 : SU2`. -/
structure TreeGaugeFixing (src dst : L → V) (isTree : L → Prop) where
  gauge : ({ l : L // isTree l } → SU2) → (V → SU2)
  fixes_tree : ∀ (U_T : { l : L // isTree l } → SU2) (l : L) (hl : isTree l),
    gauge U_T (src l) * (U_T ⟨l, hl⟩ * (gauge U_T (dst l))⁻¹) = 1

/-- A rooted directed forest on `(V, L, src, dst)` with strictly increasing vertex depth
    along tree edges and at most one incoming tree edge per vertex. -/
structure RootedForest (src dst : L → V) (isTree : L → Prop) where
  depth : V → ℕ
  parentEdge : V → Option { l : L // isTree l }
  parentEdge_spec : ∀ (v : V) (l : { l : L // isTree l }),
    parentEdge v = some l ↔ dst l.1 = v
  depth_lt : ∀ (l : { l : L // isTree l }), depth (src l.1) < depth (dst l.1)

/-- Constructive tree-holonomy gauge transformation along a `RootedForest` by well-founded
    recursion on vertex depth: `g(root) = 1`, `g(dst l) = g(src l) * U_T(l)`. -/
def RootedForest.gaugeFun {src dst : L → V} {isTree : L → Prop}
    (F : RootedForest src dst isTree) (U_T : { l : L // isTree l } → SU2) : V → SU2 :=
  WellFounded.fix (InvImage.wf F.depth Nat.lt_wfRel.wf) fun v rec =>
    match h : F.parentEdge v with
    | none => 1
    | some l =>
      have hdst : dst l.1 = v := (F.parentEdge_spec v l).mp h
      have hlt : F.depth (src l.1) < F.depth v := hdst ▸ F.depth_lt l
      rec (src l.1) hlt * U_T l

lemma RootedForest.gaugeFun_dst {src dst : L → V} {isTree : L → Prop}
    (F : RootedForest src dst isTree) (U_T : { l : L // isTree l } → SU2)
    (l : { l : L // isTree l }) :
    F.gaugeFun U_T (dst l.1) = F.gaugeFun U_T (src l.1) * U_T l := by
  unfold RootedForest.gaugeFun
  rw [WellFounded.fix_eq]
  have hpe : F.parentEdge (dst l.1) = some l := (F.parentEdge_spec (dst l.1) l).mpr rfl
  split
  · next h => rw [hpe] at h; cases h
  · next l' h =>
    rw [hpe] at h
    injection h with heq
    subst heq
    rfl

/-- Every `RootedForest` constructively produces a `TreeGaugeFixing` sending all tree links to `1`. -/
def RootedForest.toTreeGaugeFixing {src dst : L → V} {isTree : L → Prop}
    (F : RootedForest src dst isTree) : TreeGaugeFixing src dst isTree where
  gauge := F.gaugeFun
  fixes_tree U_T l hl := by
    have h := F.gaugeFun_dst U_T ⟨l, hl⟩
    rw [h]
    group

/-- **Unconditional Pointwise Gauge-Fixing Preservation of `wilsonExpect (prodHaar L)`:**
    for any configuration-dependent gauge fixing `gaugeFix : (L → SU2) → (V → SU2)` and any
    gauge-invariant observable `F`, `wilsonExpect (prodHaar L) β P` is identically preserved. -/
theorem wilsonExpect_prodHaar_gaugeFix_eq [Fintype L]
    {src dst : L → V} (β : ℝ) (P : Finset (Plaq src dst))
    (gaugeFix : (L → SU2) → (V → SU2))
    (F : (L → SU2) → ℝ) (hF : IsGaugeInvariant src dst F) :
    wilsonExpect (prodHaar L) β P (fun U => F (gaugeTransform src dst (gaugeFix U) U)) =
      wilsonExpect (prodHaar L) β P F := by
  unfold wilsonExpect
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [hF (gaugeFix U) U]

/-- **Unconditional Product-Haar Maximal-Tree Integral Reduction:**
    for every bounded measurable gauge-invariant observable `H : (L → SU2) → ℝ` and every
    `TreeGaugeFixing src dst isTree`, integrating `H` against the authoritative product Haar
    measure `prodHaar L` reduces identically to integrating over the non-tree links
    `{ l : L // ¬ isTree l }` with all tree links fixed to `1 : SU2`. -/
theorem integral_prodHaar_maximalTree_reduction [Fintype L]
    {src dst : L → V} (isTree : L → Prop) [DecidablePred isTree]
    (T : TreeGaugeFixing src dst isTree)
    (H : (L → SU2) → ℝ) (hH_meas : Measurable H)
    (hH_bd : ∃ C : ℝ, ∀ U : L → SU2, |H U| ≤ C)
    (hH_inv : IsGaugeInvariant src dst H) :
    ∫ U, H U ∂(prodHaar L) =
      ∫ V : { l : L // ¬ isTree l } → SU2,
        H (combineTreeNonTree isTree (fun _ => 1) V)
        ∂(prodHaar { l : L // ¬ isTree l }) := by
  rcases hH_bd with ⟨C, hC⟩
  let μT : Measure ({ l : L // isTree l } → SU2) := prodHaar { l : L // isTree l }
  let μC : Measure ({ l : L // ¬ isTree l } → SU2) := prodHaar { l : L // ¬ isTree l }
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => SU2) isTree
  have hmp_split : MeasurePreserving eSplit (prodHaar L) (μT.prod μC) := by
    dsimp only [μT, μC, prodHaar]
    exact measurePreserving_piEquivPiSubtypeProd (fun _ : L => su2Haar) isTree
  have hmp_symm : MeasurePreserving eSplit.symm (μT.prod μC) (prodHaar L) :=
    hmp_split.symm
  have hsymm_eq : ∀ p : ({ l : L // isTree l } → SU2) × ({ l : L // ¬ isTree l } → SU2),
      eSplit.symm p = combineTreeNonTree isTree p.1 p.2 := by
    intro p
    funext l
    by_cases h : isTree l <;> simp [eSplit, combineTreeNonTree, h]
  have hstep1 :
      ∫ U, H U ∂(prodHaar L) =
        ∫ p, H (combineTreeNonTree isTree p.1 p.2) ∂(μT.prod μC) := by
    conv_lhs => rw [← hmp_symm.map_eq]
    rw [integral_map hmp_symm.measurable.aemeasurable hH_meas.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [hsymm_eq p]
  have hcomb_meas : Measurable (fun p : ({ l : L // isTree l } → SU2) ×
      ({ l : L // ¬ isTree l } → SU2) => combineTreeNonTree isTree p.1 p.2) := by
    have heq : (fun p : ({ l : L // isTree l } → SU2) × ({ l : L // ¬ isTree l } → SU2) =>
        combineTreeNonTree isTree p.1 p.2) = eSplit.symm := funext fun p => (hsymm_eq p).symm
    rw [heq]
    exact eSplit.symm.measurable
  have hint_prod : Integrable (fun p => H (combineTreeNonTree isTree p.1 p.2)) (μT.prod μC) :=
    integrable_of_bounded (μT.prod μC) (hH_meas.comp hcomb_meas) (fun p => hC _)
  rw [hstep1, integral_prod _ hint_prod]
  have hinner : ∀ U_T : { l : L // isTree l } → SU2,
      (∫ U_C, H (combineTreeNonTree isTree U_T U_C) ∂μC) =
        ∫ V, H (combineTreeNonTree isTree (fun _ => 1) V) ∂μC := by
    intro U_T
    let g : V → SU2 := T.gauge U_T
    let shiftEquiv : ({ l : L // ¬ isTree l } → SU2) ≃ᵐ ({ l : L // ¬ isTree l } → SU2) :=
      gaugeTransformEquiv (fun l : { l : L // ¬ isTree l } => src l.1)
        (fun l : { l : L // ¬ isTree l } => dst l.1) g
    have hmp_shift : MeasurePreserving shiftEquiv μC μC :=
      measurePreserving_gaugeTransform (src := fun l : { l : L // ¬ isTree l } => src l.1)
        (dst := fun l : { l : L // ¬ isTree l } => dst l.1) g
    have hfun : ∀ U_C : { l : L // ¬ isTree l } → SU2,
        H (combineTreeNonTree isTree U_T U_C) =
          H (combineTreeNonTree isTree (fun _ => 1) (shiftEquiv U_C)) := by
      intro U_C
      rw [← hH_inv g (combineTreeNonTree isTree U_T U_C)]
      congr 1
      funext l
      by_cases h : isTree l
      · simp only [gaugeTransform, combineTreeNonTree, h, ↓reduceDIte]
        exact T.fixes_tree U_T l h
      · simp only [gaugeTransform, combineTreeNonTree, shiftEquiv, gaugeTransformEquiv,
          h, ↓reduceDIte]
        rfl
    calc
      ∫ U_C, H (combineTreeNonTree isTree U_T U_C) ∂μC
        = ∫ U_C, H (combineTreeNonTree isTree (fun _ => 1) (shiftEquiv U_C)) ∂μC :=
            integral_congr_ae (Filter.Eventually.of_forall hfun)
      _ = ∫ V, H (combineTreeNonTree isTree (fun _ => 1) V) ∂μC :=
            hmp_shift.integral_comp shiftEquiv.measurableEmbedding
              (fun V => H (combineTreeNonTree isTree (fun _ => 1) V))
  simp_rw [hinner]
  simp only [integral_const, probReal_univ, one_smul]
  rfl

/-- **Unconditional Maximal-Tree Reduction of `wilsonZ (prodHaar L) β P`:** -/
theorem wilsonZ_prodHaar_maximalTree_reduction [Fintype L]
    {src dst : L → V} (β : ℝ) (P : Finset (Plaq src dst))
    (isTree : L → Prop) [DecidablePred isTree]
    (T : TreeGaugeFixing src dst isTree) :
    wilsonZ (prodHaar L) β P =
      ∫ V : { l : L // ¬ isTree l } → SU2,
        wilsonWeight β P (combineTreeNonTree isTree (fun _ => 1) V)
        ∂(prodHaar { l : L // ¬ isTree l }) :=
  integral_prodHaar_maximalTree_reduction isTree T (wilsonWeight β P)
    (measurable_wilsonWeight β P)
    ⟨Real.exp (|β| * (P.card : ℝ)), fun U => by
      rw [abs_of_pos (wilsonWeight_pos β P U)]
      exact (wilsonWeight_pos_and_bounded β P U).2⟩
    (fun g U => by unfold wilsonWeight; rw [wilsonAction_gaugeTransform])

/-- **Unconditional Maximal-Tree Reduction of `wilsonExpect (prodHaar L) β P`:**
    for every bounded measurable gauge-invariant observable `F`, `wilsonExpect (prodHaar L) β P F`
    reduces identically to the normalized expectation over the non-tree links
    `{ l : L // ¬ isTree l }` with all tree links fixed to `1 : SU2`. -/
theorem wilsonExpect_prodHaar_maximalTree_reduction [Fintype L]
    {src dst : L → V} (β : ℝ) (P : Finset (Plaq src dst))
    (isTree : L → Prop) [DecidablePred isTree]
    (T : TreeGaugeFixing src dst isTree)
    (F : (L → SU2) → ℝ) (hF_meas : Measurable F)
    (hF_bd : ∃ C : ℝ, ∀ U : L → SU2, |F U| ≤ C)
    (hF_inv : IsGaugeInvariant src dst F) :
    wilsonExpect (prodHaar L) β P F =
      (∫ V : { l : L // ¬ isTree l } → SU2,
        wilsonWeight β P (combineTreeNonTree isTree (fun _ => 1) V)
        ∂(prodHaar { l : L // ¬ isTree l }))⁻¹ *
      ∫ V : { l : L // ¬ isTree l } → SU2,
        F (combineTreeNonTree isTree (fun _ => 1) V) *
          wilsonWeight β P (combineTreeNonTree isTree (fun _ => 1) V)
        ∂(prodHaar { l : L // ¬ isTree l }) := by
  rcases hF_bd with ⟨C, hC⟩
  have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (hC (fun _ => 1))
  unfold wilsonExpect
  rw [wilsonZ_prodHaar_maximalTree_reduction β P isTree T]
  congr 1
  refine integral_prodHaar_maximalTree_reduction isTree T
    (fun U => F U * wilsonWeight β P U)
    (hF_meas.mul (measurable_wilsonWeight β P))
    ⟨C * Real.exp (|β| * (P.card : ℝ)), fun U => ?_⟩
    (fun g U => by
      dsimp only
      rw [hF_inv g U]
      unfold wilsonWeight
      rw [wilsonAction_gaugeTransform])
  rw [abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
  exact mul_le_mul (hC U) (wilsonWeight_pos_and_bounded β P U).2
    (wilsonWeight_pos β P U).le hC_nn

/-- **Authoritative Base-Measure & Gauge-Invariance Discharge Certificate:**
    packages the unconditional probability, bi-invariance, inversion-invariance, and
    measure-level local gauge-invariance obligations discharged by `su2Haar`, `prodHaar L`,
    and `wilsonMeasure (prodHaar L) β P`. -/
theorem prodHaar_discharges_base_and_gauge_obligations [Fintype L]
    (src dst : L → V) (β : ℝ) (P : Finset (Plaq src dst)) :
    IsProbabilityMeasure su2Haar ∧
    su2Haar.IsMulLeftInvariant ∧
    su2Haar.IsMulRightInvariant ∧
    su2Haar.IsInvInvariant ∧
    IsProbabilityMeasure (prodHaar L) ∧
    (∀ g : V → SU2, MeasurePreserving (gaugeTransform src dst g) (prodHaar L) (prodHaar L)) ∧
    (∀ g : V → SU2, MeasurePreserving (gaugeTransform src dst g)
      (wilsonMeasure (prodHaar L) β P) (wilsonMeasure (prodHaar L) β P)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
   fun g => measurePreserving_gaugeTransform (src := src) (dst := dst) g,
   fun g => measurePreserving_gaugeTransform_wilsonMeasure src dst g β P⟩

end MaximalTreeProductHaarDischarge

end MathIR.YM.SU2ProductHaarTransferAndGaugeFix

#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.integral_wilsonMeasure_eq_wilsonExpect
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.gaugeAvg_gaugeTransform
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.gaugeAvg_eq_self_of_isGaugeInvariant
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.gaugeAvg_idem
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.integral_gaugeAvg_wilsonMeasure
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.wilsonExpect_gaugeAvg
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.integral_mul_gaugeAvg_wilsonMeasure
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.wilsonExpect_eq_zero_of_gaugeAvg_eq_zero
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.wilsonExpect_halfTr_link_eq_zero
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.isProbabilityMeasure_blockedWilsonMeasure
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.blockedWilsonMeasure_map_gaugeTransform
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.integral_blockedWilsonMeasure_gaugeTransform
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.integral_gaugeAvg_blockedWilsonMeasure
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.blockedWilsonMeasure_elitzur_of_gaugeAvg_eq_zero
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.wilsonExpect_prodHaar_gaugeFix_eq
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.integral_prodHaar_maximalTree_reduction
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.wilsonZ_prodHaar_maximalTree_reduction
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.wilsonExpect_prodHaar_maximalTree_reduction
#print axioms MathIR.YM.SU2ProductHaarTransferAndGaugeFix.prodHaar_discharges_base_and_gauge_obligations
