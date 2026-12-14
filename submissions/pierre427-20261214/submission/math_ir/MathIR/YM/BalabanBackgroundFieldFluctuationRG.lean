/-
  MathIR/YM/BalabanBackgroundFieldFluctuationRG.lean
  --------------------------------------------------
  Non-Abelian `SU(2)` 2-Link Fiber Haar Disintegration, Actual Nonperturbative
  Blocked Effective Action `S_eff(V) = log ∫_{U₁ U₂ = V} exp(A(U₁, U₂)) dH(U₁)`,
  Exact Pushforward Identity `μ_coarse = block2_* μ_fine`, Coarse Gauge Invariance,
  Jensen & Perturbative Stability Bounds, and Exact `SU(2)` Chordal Curvature /
  Background-Field Fluctuation Expansion (`leanprover/lean4:v4.32.0`, Mathlib-backed,
  zero `sorry`, zero warnings, standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priority D — Nonperturbative
  Multiscale RG):
  Constructs actual nonperturbative renormalization-group blocking directly on the
  canonical compact Lie group `SU2` and bi-invariant Haar probability measure
  `su2Haar` imported from `MathIR.YM.SU2WilsonMeasureAndGaugeBridge` and
  `MathIR.YM.SU2ProductHaarWilsonMeasure`:

  1. **Exact Non-Abelian `SU(2)` 2-Link Fiber Haar Disintegration:**
     - Defines the 2-link axial blocking map `block2 (U₁, U₂) = U₁ * U₂`, the fiber
       parametrization `fiberParam (V, U₁) = (U₁, U₁⁻¹ * V)`, and its inverse
       `fiberUnparam (U₁, U₂) = (U₁ * U₂, U₁)`.
     - Proves `fiberParam_leftInverse`, `fiberParam_rightInverse`, continuity,
       measurability, and exact Haar measure preservation
       `Measure.map fiberParam (su2Haar.prod su2Haar) = su2Haar.prod su2Haar`.
     - Deduces the exact non-Abelian fiber integral identity:
       `∫ p, f p ∂(su2Haar.prod su2Haar) = ∫ V, (∫ U₁, f (U₁, U₁⁻¹ * V) ∂su2Haar) ∂su2Haar`.
  2. **Actual Nonperturbative Blocked Effective Action & Pushforward RG Measure:**
     - For any bounded measurable fine 2-link action `A : SU2 × SU2 → ℝ` (`|A p| ≤ M`),
       defines `blockedBoltzmann A V = ∫ U₁, exp(A (U₁, U₁⁻¹ * V)) ∂su2Haar` and
       `blockedEffAction A V = log (blockedBoltzmann A V)`.
     - Proves strict positivity and two-sided bounds (`blockedBoltzmann_pos_and_bounds`,
       `abs_blockedEffAction_le`), exact partition-function preservation
       (`blocked_partition_eq_fine`), exact pushforward of the fine Gibbs probability
       measure (`map_block2_fineGibbsMeasure_eq_blockedMeasure`), exact coarse gauge
       invariance (`blockedEffAction_gauge_invariant`), exact nonperturbative Jensen
       lower bound (`blockedEffAction_ge_fiber_avg`), and exact Lipschitz stability
       under fine-action perturbations (`abs_blockedEffAction_sub_le`).
  3. **Exact `SU(2)` Chordal Curvature & Background-Field Fluctuation Expansion:**
     - Defines `su2DistSq u v = ∑ i : Fin 4, (toVec4 u i - toVec4 v i) ^ 2`.
     - Proves the exact Wilson–chordal identity
       `su2DistSq u v = 2 * (1 - SU2.halfTr (u * v⁻¹))` (`su2_wilson_plaq_eq_half_chordal_sq`),
       exact bi-invariance `su2DistSq (g * u * h) (g * v * h) = su2DistSq u v`,
       Cauchy–Schwarz plaquette-curvature stability
       `|SU2.halfTr (u₀ * δ * w) - SU2.halfTr (u₀ * w)| ≤ ε` for `su2DistSq δ 1 ≤ ε²`,
       and the exact non-Abelian background-field expansion decomposing
       `SU2.halfTr (u₀ * δ * w)` into background, linear, and quadratic chordal terms.

  `what_it_does_not_establish`:
  - "Non-Abelian" names the group `SU(2)`; the fiber disintegration and blocked-action
    bounds use only Haar invariance and boundedness, so they hold verbatim for `U(1)`
    (cf. `proofs/audits/YM_U1_FILTER_AUDIT_2026_12_02.md`). No step here exploits
    non-commutativity.
  - Does not yet iterate the blocking map across a full 4D hypercubic lattice
    `Λ_k → Λ_{k+1}` with Balaban axial/Landau gauge fixing on `L^4` blocks, nor prove
    scale-uniform contraction `‖R_{k+1}‖_{k+1} ≤ q_k ‖R_k‖_k + ε_k` of irrelevant
    interactions or large-field Peierls suppression in 4D.
  - Does not establish reflection positivity, a uniform-in-volume lattice mass gap,
    or the continuum limit of 4D `SU(2)` Yang–Mills (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge
import MathIR.YM.SU2ProductHaarWilsonMeasure

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

namespace MathIR.YM.BalabanBackgroundFieldFluctuationRG

-- ============================================================================
-- Section 1: Exact Non-Abelian `SU(2)` 2-Link Fiber Haar Disintegration
-- ============================================================================

/-- Two-link axial blocking map `(U₁, U₂) ↦ U₁ * U₂` on `SU(2) × SU(2)`. -/
def block2 (p : SU2 × SU2) : SU2 :=
  p.1 * p.2

/-- Exact non-Abelian fiber parametrization `(V, U₁) ↦ (U₁, U₁⁻¹ * V)` satisfying
    `block2 (fiberParam (V, U₁)) = V`. -/
def fiberParam (p : SU2 × SU2) : SU2 × SU2 :=
  (p.2, p.2⁻¹ * p.1)

/-- Inverse fiber map `(U₁, U₂) ↦ (U₁ * U₂, U₁)` recovering the blocked link `V = U₁ * U₂`
    and the fiber variable `U₁`. -/
def fiberUnparam (p : SU2 × SU2) : SU2 × SU2 :=
  (p.1 * p.2, p.1)

theorem fiberParam_leftInverse : Function.LeftInverse fiberUnparam fiberParam := by
  rintro ⟨V, U₁⟩
  simp [fiberParam, fiberUnparam]

theorem fiberParam_rightInverse : Function.RightInverse fiberUnparam fiberParam := by
  rintro ⟨U₁, U₂⟩
  simp [fiberParam, fiberUnparam]

theorem block2_fiberParam (V U₁ : SU2) : block2 (fiberParam (V, U₁)) = V := by
  simp [block2, fiberParam]

lemma continuous_block2 : Continuous block2 :=
  continuous_fst.mul continuous_snd

lemma measurable_block2 : Measurable block2 :=
  continuous_block2.measurable

lemma continuous_fiberParam : Continuous fiberParam :=
  continuous_snd.prodMk (continuous_snd.inv.mul continuous_fst)

lemma continuous_fiberUnparam : Continuous fiberUnparam :=
  (continuous_fst.mul continuous_snd).prodMk continuous_fst

lemma measurable_fiberParam : Measurable fiberParam :=
  continuous_fiberParam.measurable

lemma measurable_fiberUnparam : Measurable fiberUnparam :=
  continuous_fiberUnparam.measurable

/-- `fiberParam` packaged as a measurable equivalence `(SU2 × SU2) ≃ᵐ (SU2 × SU2)`. -/
def fiberParamEquiv : (SU2 × SU2) ≃ᵐ (SU2 × SU2) where
  toFun := fiberParam
  invFun := fiberUnparam
  left_inv := fiberParam_leftInverse
  right_inv := fiberParam_rightInverse
  measurable_toFun := measurable_fiberParam
  measurable_invFun := measurable_fiberUnparam

/-- **Exact Non-Abelian `SU(2)` 2-Link Fiber Haar Disintegration:**
    pushing `su2Haar.prod su2Haar` forward along `(V, U₁) ↦ (U₁, U₁⁻¹ * V)` preserves
    the product Haar measure identically (`dH(V) dH(U₁) ↦ dH(U₁) dH(U₂)`). -/
theorem map_fiberParam_prod_su2Haar :
    Measure.map fiberParam (su2Haar.prod su2Haar) = su2Haar.prod su2Haar := by
  ext s hs
  rw [Measure.map_apply measurable_fiberParam hs]
  rw [Measure.prod_apply_symm (measurable_fiberParam hs), Measure.prod_apply hs]
  refine lintegral_congr fun U₁ => ?_
  have hpre :
      (fun V : SU2 => (V, U₁)) ⁻¹' (fiberParam ⁻¹' s) =
        (fun V : SU2 => U₁⁻¹ * V) ⁻¹' (Prod.mk U₁ ⁻¹' s) := by
    ext V
    rfl
  rw [hpre]
  have hslice : MeasurableSet (Prod.mk U₁ ⁻¹' s) := measurable_prodMk_left hs
  have hmap := map_mul_left_eq_self su2Haar U₁⁻¹
  calc
    su2Haar ((fun V : SU2 => U₁⁻¹ * V) ⁻¹' (Prod.mk U₁ ⁻¹' s))
      = Measure.map (fun V : SU2 => U₁⁻¹ * V) su2Haar (Prod.mk U₁ ⁻¹' s) :=
        (Measure.map_apply (continuous_const_mul U₁⁻¹).measurable hslice).symm
    _ = su2Haar (Prod.mk U₁ ⁻¹' s) := by rw [hmap]

/-- `fiberParam` is measure-preserving for `su2Haar.prod su2Haar`. -/
theorem measurePreserving_fiberParam :
    MeasurePreserving fiberParam (su2Haar.prod su2Haar) (su2Haar.prod su2Haar) :=
  ⟨measurable_fiberParam, map_fiberParam_prod_su2Haar⟩

/-- `fiberUnparam` is measure-preserving for `su2Haar.prod su2Haar`. -/
theorem measurePreserving_fiberUnparam :
    MeasurePreserving fiberUnparam (su2Haar.prod su2Haar) (su2Haar.prod su2Haar) :=
  measurePreserving_fiberParam.symm fiberParamEquiv

/-- **Exact Non-Abelian `SU(2)` Fiber Integral Identity (Integrable Form):**
    for any integrable `f : SU2 × SU2 → ℝ`,
    `∫ p, f p ∂(su2Haar.prod su2Haar) = ∫ V, (∫ U₁, f (U₁, U₁⁻¹ * V) ∂su2Haar) ∂su2Haar`. -/
theorem integral_prod_su2Haar_eq_fiber (f : SU2 × SU2 → ℝ)
    (hf : Integrable f (su2Haar.prod su2Haar)) :
    ∫ p, f p ∂(su2Haar.prod su2Haar) =
      ∫ V, (∫ U₁, f (U₁, U₁⁻¹ * V) ∂su2Haar) ∂su2Haar := by
  have hcomp :
      ∫ p, f (fiberParam p) ∂(su2Haar.prod su2Haar) =
        ∫ p, f p ∂(su2Haar.prod su2Haar) :=
    measurePreserving_fiberParam.integral_comp fiberParamEquiv.measurableEmbedding f
  have hf_comp : Integrable (fun p => f (fiberParam p)) (su2Haar.prod su2Haar) :=
    (measurePreserving_fiberParam.integrable_comp_emb fiberParamEquiv.measurableEmbedding).mpr hf
  rw [← hcomp, integral_prod _ hf_comp]
  rfl

/-- **Exact Non-Abelian `SU(2)` Fiber Integral Identity (Bounded Measurable Form):**
    for any bounded measurable `f : SU2 × SU2 → ℝ` (`|f p| ≤ M`),
    `∫ p, f p ∂(su2Haar.prod su2Haar) = ∫ V, (∫ U₁, f (U₁, U₁⁻¹ * V) ∂su2Haar) ∂su2Haar`. -/
theorem integral_prod_su2Haar_eq_fiber_of_bounded (f : SU2 × SU2 → ℝ) (M : ℝ)
    (hmeas : Measurable f) (hbound : ∀ p, |f p| ≤ M) :
    ∫ p, f p ∂(su2Haar.prod su2Haar) =
      ∫ V, (∫ U₁, f (U₁, U₁⁻¹ * V) ∂su2Haar) ∂su2Haar := by
  refine integral_prod_su2Haar_eq_fiber f ?_
  refine Integrable.of_bound hmeas.aestronglyMeasurable M (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact hbound p

-- ============================================================================
-- Section 2: Actual Nonperturbative Blocked Effective Action & Pushforward RG
-- ============================================================================

/-- **Actual Nonperturbative Blocked Boltzmann Weight:**
    `W_eff(V) = ∫_{SU(2)} exp(A(U₁, U₁⁻¹ * V)) dH(U₁)`. -/
noncomputable def blockedBoltzmann (A : SU2 × SU2 → ℝ) (V : SU2) : ℝ :=
  ∫ U₁, Real.exp (A (U₁, U₁⁻¹ * V)) ∂su2Haar

/-- **Actual Nonperturbative Blocked Effective Action:**
    `S_eff(V) = log ∫_{SU(2)} exp(A(U₁, U₁⁻¹ * V)) dH(U₁)`. -/
noncomputable def blockedEffAction (A : SU2 × SU2 → ℝ) (V : SU2) : ℝ :=
  Real.log (blockedBoltzmann A V)

lemma measurable_fiberSlice (A : SU2 × SU2 → ℝ) (hmeas : Measurable A) (V : SU2) :
    Measurable (fun U₁ : SU2 => A (U₁, U₁⁻¹ * V)) :=
  hmeas.comp (measurable_id.prodMk (continuous_inv.measurable.mul measurable_const))

lemma integrable_exp_fiberSlice (A : SU2 × SU2 → ℝ) (M : ℝ)
    (hmeas : Measurable A) (hbound : ∀ p, |A p| ≤ M) (V : SU2) :
    Integrable (fun U₁ : SU2 => Real.exp (A (U₁, U₁⁻¹ * V))) su2Haar := by
  refine Integrable.of_bound
    (Real.continuous_exp.measurable.comp (measurable_fiberSlice A hmeas V)).aestronglyMeasurable
    (Real.exp M) (Filter.Eventually.of_forall fun U₁ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (abs_le.mp (hbound (U₁, U₁⁻¹ * V))).2

lemma integrable_fiberSlice (A : SU2 × SU2 → ℝ) (M : ℝ)
    (hmeas : Measurable A) (hbound : ∀ p, |A p| ≤ M) (V : SU2) :
    Integrable (fun U₁ : SU2 => A (U₁, U₁⁻¹ * V)) su2Haar := by
  refine Integrable.of_bound
    (measurable_fiberSlice A hmeas V).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun U₁ => ?_)
  rw [Real.norm_eq_abs]
  exact hbound (U₁, U₁⁻¹ * V)

/-- **Strict Positivity and Two-Sided Uniform Bounds on `blockedBoltzmann A V`:**
    if `|A p| ≤ M` everywhere, then `exp(-M) ≤ blockedBoltzmann A V ≤ exp(M)` and
    `0 < blockedBoltzmann A V`. -/
theorem blockedBoltzmann_pos_and_bounds (A : SU2 × SU2 → ℝ) (M : ℝ)
    (hmeas : Measurable A) (hbound : ∀ p, |A p| ≤ M) (V : SU2) :
    Real.exp (-M) ≤ blockedBoltzmann A V ∧
      blockedBoltzmann A V ≤ Real.exp M ∧
      0 < blockedBoltzmann A V := by
  have hint := integrable_exp_fiberSlice A M hmeas hbound V
  have hlo : Real.exp (-M) ≤ blockedBoltzmann A V := by
    unfold blockedBoltzmann
    have hconst : ∫ _U₁, Real.exp (-M) ∂su2Haar = Real.exp (-M) := by simp
    rw [← hconst]
    refine integral_mono (integrable_const _) hint fun U₁ => ?_
    exact Real.exp_le_exp.mpr (abs_le.mp (hbound (U₁, U₁⁻¹ * V))).1
  have hhi : blockedBoltzmann A V ≤ Real.exp M := by
    unfold blockedBoltzmann
    have hconst : ∫ _U₁, Real.exp M ∂su2Haar = Real.exp M := by simp
    rw [← hconst]
    refine integral_mono hint (integrable_const _) fun U₁ => ?_
    exact Real.exp_le_exp.mpr (abs_le.mp (hbound (U₁, U₁⁻¹ * V))).2
  exact ⟨hlo, hhi, lt_of_lt_of_le (Real.exp_pos _) hlo⟩

/-- **Uniform Bound on the Nonperturbative Blocked Effective Action:**
    if `|A p| ≤ M` everywhere, then `|blockedEffAction A V| ≤ M` for every `V ∈ SU(2)`. -/
theorem abs_blockedEffAction_le (A : SU2 × SU2 → ℝ) (M : ℝ)
    (hmeas : Measurable A) (hbound : ∀ p, |A p| ≤ M) (V : SU2) :
    |blockedEffAction A V| ≤ M := by
  rcases blockedBoltzmann_pos_and_bounds A M hmeas hbound V with ⟨hlo, hhi, hpos⟩
  unfold blockedEffAction
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := Real.log_le_log (Real.exp_pos (-M)) hlo
    rwa [Real.log_exp] at this
  · have := Real.log_le_log hpos hhi
    rwa [Real.log_exp] at this

/-- Exact exponential recovery: `exp(blockedEffAction A V) = blockedBoltzmann A V`. -/
lemma exp_blockedEffAction_eq (A : SU2 × SU2 → ℝ) (M : ℝ)
    (hmeas : Measurable A) (hbound : ∀ p, |A p| ≤ M) (V : SU2) :
    Real.exp (blockedEffAction A V) = blockedBoltzmann A V :=
  Real.exp_log (blockedBoltzmann_pos_and_bounds A M hmeas hbound V).2.2

/-- **Exact Partition-Function Preservation under Nonperturbative Blocking:**
    `∫ V, exp(blockedEffAction A V) ∂su2Haar = ∫ p, exp(A p) ∂(su2Haar.prod su2Haar)`. -/
theorem blocked_partition_eq_fine (A : SU2 × SU2 → ℝ) (M : ℝ)
    (hmeas : Measurable A) (hbound : ∀ p, |A p| ≤ M) :
    ∫ V, Real.exp (blockedEffAction A V) ∂su2Haar =
      ∫ p, Real.exp (A p) ∂(su2Haar.prod su2Haar) := by
  have hfun : (fun V => Real.exp (blockedEffAction A V)) = blockedBoltzmann A :=
    funext fun V => exp_blockedEffAction_eq A M hmeas hbound V
  rw [hfun]
  have hmeas_exp : Measurable (fun p => Real.exp (A p)) :=
    Real.continuous_exp.measurable.comp hmeas
  have hbound_exp : ∀ p, |Real.exp (A p)| ≤ Real.exp M := fun p => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (abs_le.mp (hbound p)).2
  exact (integral_prod_su2Haar_eq_fiber_of_bounded (fun p => Real.exp (A p)) (Real.exp M)
    hmeas_exp hbound_exp).symm

/-- Fine 2-link partition function `Z_fine(A) = ∫ exp(A(U₁, U₂)) dH(U₁) dH(U₂)`. -/
noncomputable def fineZ (A : SU2 × SU2 → ℝ) : ℝ :=
  ∫ p, Real.exp (A p) ∂(su2Haar.prod su2Haar)

/-- Fine 2-link Gibbs probability measure `dμ_fine(U₁, U₂) = Z_fine(A)⁻¹ exp(A(U₁, U₂)) dH(U₁) dH(U₂)`. -/
noncomputable def fineGibbsMeasure (A : SU2 × SU2 → ℝ) : Measure (SU2 × SU2) :=
  (ENNReal.ofReal (fineZ A))⁻¹ •
    (su2Haar.prod su2Haar).withDensity (fun p => ENNReal.ofReal (Real.exp (A p)))

/-- Coarse blocked Gibbs probability measure `dμ_coarse(V) = Z_coarse⁻¹ exp(S_eff(V)) dH(V)`. -/
noncomputable def blockedGibbsMeasure (A : SU2 × SU2 → ℝ) : Measure SU2 :=
  (ENNReal.ofReal (∫ V, Real.exp (blockedEffAction A V) ∂su2Haar))⁻¹ •
    su2Haar.withDensity (fun V => ENNReal.ofReal (Real.exp (blockedEffAction A V)))

/-- **Actual Nonperturbative RG Measure Pushforward (`μ^{(k+1)} = B_{k*} μ^{(k)}`):**
    pushing the fine 2-link Gibbs measure `fineGibbsMeasure A` forward along `block2`
    recovers the coarse Gibbs measure `blockedGibbsMeasure A` with effective action
    `blockedEffAction A` identically. -/
theorem map_block2_fineGibbsMeasure_eq_blockedMeasure (A : SU2 × SU2 → ℝ) (M : ℝ)
    (hmeas : Measurable A) (hbound : ∀ p, |A p| ≤ M) :
    Measure.map block2 (fineGibbsMeasure A) = blockedGibbsMeasure A := by
  ext s hs
  rw [Measure.map_apply measurable_block2 hs]
  unfold fineGibbsMeasure blockedGibbsMeasure fineZ
  rw [blocked_partition_eq_fine A M hmeas hbound]
  simp only [Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [withDensity_apply _ (measurable_block2 hs), withDensity_apply _ hs]
  have hpull :
      ∫⁻ p in block2 ⁻¹' s, ENNReal.ofReal (Real.exp (A p)) ∂(su2Haar.prod su2Haar) =
      ∫⁻ p in fiberParam ⁻¹' (block2 ⁻¹' s),
        ENNReal.ofReal (Real.exp (A (fiberParam p))) ∂(su2Haar.prod su2Haar) := by
    exact (measurePreserving_fiberParam.setLIntegral_comp_preimage_emb
      fiberParamEquiv.measurableEmbedding
      (fun p => ENNReal.ofReal (Real.exp (A p))) (block2 ⁻¹' s)).symm
  rw [hpull]
  have hset : fiberParam ⁻¹' (block2 ⁻¹' s) = s ×ˢ Set.univ := by
    ext ⟨V, U₁⟩
    simp [block2_fiberParam]
  rw [hset]
  have hmeas_enn : Measurable (fun p : SU2 × SU2 => ENNReal.ofReal (Real.exp (A (fiberParam p)))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (hmeas.comp measurable_fiberParam))
  have hrestr :
      ∫⁻ p in s ×ˢ Set.univ, ENNReal.ofReal (Real.exp (A (fiberParam p))) ∂(su2Haar.prod su2Haar) =
      ∫⁻ V in s, (∫⁻ U₁, ENNReal.ofReal (Real.exp (A (U₁, U₁⁻¹ * V))) ∂su2Haar) ∂su2Haar := by
    have hprod_restr : (su2Haar.prod su2Haar).restrict (s ×ˢ Set.univ) =
        (su2Haar.restrict s).prod su2Haar := by
      rw [Measure.restrict_prod_eq_prod_univ]
    rw [hprod_restr, lintegral_prod _ hmeas_enn.aemeasurable]
    rfl
  rw [hrestr]
  refine setLIntegral_congr_fun hs fun V _ => ?_
  rw [exp_blockedEffAction_eq A M hmeas hbound V]
  unfold blockedBoltzmann
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_exp_fiberSlice A M hmeas hbound V)
    (Filter.Eventually.of_forall fun U₁ => (Real.exp_pos _).le)).symm

/-- **Exact Coarse Gauge Invariance of `blockedBoltzmann`:**
    if the fine 2-link action `A` is invariant under fine gauge transformations
    `(U₁, U₂) ↦ (g₀ * U₁ * g₁⁻¹, g₁ * U₂ * g₂⁻¹)`, then `blockedBoltzmann A` is
    strictly invariant under coarse gauge transformations `V ↦ g₀ * V * g₂⁻¹`. -/
theorem blockedBoltzmann_gauge_invariant (A : SU2 × SU2 → ℝ)
    (hgauge : ∀ g₀ g₁ g₂ U₁ U₂ : SU2,
      A (g₀ * U₁ * g₁⁻¹, g₁ * U₂ * g₂⁻¹) = A (U₁, U₂))
    (g₀ g₂ V : SU2) :
    blockedBoltzmann A (g₀ * V * g₂⁻¹) = blockedBoltzmann A V := by
  unfold blockedBoltzmann
  rw [← integral_mul_left_su2Haar g₀]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U₁ => ?_)
  have hpair :
      (g₀ * U₁, (g₀ * U₁)⁻¹ * (g₀ * V * g₂⁻¹)) =
        (g₀ * U₁ * (1 : SU2)⁻¹, (1 : SU2) * (U₁⁻¹ * V) * g₂⁻¹) := by
    ext <;> group
  dsimp only
  rw [hpair, hgauge g₀ 1 g₂ U₁ (U₁⁻¹ * V)]

/-- **Exact Coarse Gauge Invariance of `blockedEffAction`:**
    if the fine 2-link action `A` is invariant under fine gauge transformations
    `(U₁, U₂) ↦ (g₀ * U₁ * g₁⁻¹, g₁ * U₂ * g₂⁻¹)`, then `blockedEffAction A` is
    strictly invariant under coarse gauge transformations `V ↦ g₀ * V * g₂⁻¹`. -/
theorem blockedEffAction_gauge_invariant (A : SU2 × SU2 → ℝ)
    (hgauge : ∀ g₀ g₁ g₂ U₁ U₂ : SU2,
      A (g₀ * U₁ * g₁⁻¹, g₁ * U₂ * g₂⁻¹) = A (U₁, U₂))
    (g₀ g₂ V : SU2) :
    blockedEffAction A (g₀ * V * g₂⁻¹) = blockedEffAction A V := by
  unfold blockedEffAction
  rw [blockedBoltzmann_gauge_invariant A hgauge g₀ g₂ V]

/-- **Exact Nonperturbative Jensen Lower Bound:**
    the blocked effective action dominates the fiber Haar average of the fine action:
    `∫ U₁, A (U₁, U₁⁻¹ * V) ∂su2Haar ≤ blockedEffAction A V`. -/
theorem blockedEffAction_ge_fiber_avg (A : SU2 × SU2 → ℝ) (M : ℝ)
    (hmeas : Measurable A) (hbound : ∀ p, |A p| ≤ M) (V : SU2) :
    ∫ U₁, A (U₁, U₁⁻¹ * V) ∂su2Haar ≤ blockedEffAction A V := by
  set μ : ℝ := ∫ U₁, A (U₁, U₁⁻¹ * V) ∂su2Haar
  have hint_A := integrable_fiberSlice A M hmeas hbound V
  have hint_exp := integrable_exp_fiberSlice A M hmeas hbound V
  have hlin_int : Integrable (fun U₁ : SU2 => Real.exp μ * (A (U₁, U₁⁻¹ * V) - μ + 1)) su2Haar :=
    ((hint_A.sub (integrable_const μ)).add (integrable_const 1)).const_mul (Real.exp μ)
  have hpt : ∀ U₁ : SU2,
      Real.exp μ * (A (U₁, U₁⁻¹ * V) - μ + 1) ≤ Real.exp (A (U₁, U₁⁻¹ * V)) := fun U₁ => by
    have htan := Real.add_one_le_exp (A (U₁, U₁⁻¹ * V) - μ)
    calc
      Real.exp μ * (A (U₁, U₁⁻¹ * V) - μ + 1)
        ≤ Real.exp μ * Real.exp (A (U₁, U₁⁻¹ * V) - μ) :=
          mul_le_mul_of_nonneg_left htan (Real.exp_pos μ).le
      _ = Real.exp (μ + (A (U₁, U₁⁻¹ * V) - μ)) := (Real.exp_add _ _).symm
      _ = Real.exp (A (U₁, U₁⁻¹ * V)) := by ring_nf
  have h_exp_le : Real.exp μ ≤ blockedBoltzmann A V := by
    have hmono := integral_mono hlin_int hint_exp hpt
    have hsub : Integrable (fun U₁ : SU2 => A (U₁, U₁⁻¹ * V) - μ) su2Haar :=
      hint_A.sub (integrable_const μ)
    have hlhs :
        ∫ U₁, Real.exp μ * (A (U₁, U₁⁻¹ * V) - μ + 1) ∂su2Haar = Real.exp μ := by
      rw [integral_const_mul,
          integral_add hsub (integrable_const (1 : ℝ)),
          integral_sub hint_A (integrable_const μ)]
      simp [μ]
    rwa [hlhs] at hmono
  have hlog := Real.log_le_log (Real.exp_pos μ) h_exp_le
  rwa [Real.log_exp] at hlog

/-- **Exact Nonperturbative Lipschitz Stability of `blockedEffAction`:**
    perturbing the fine action `A` by any measurable `R` with `|R p| ≤ ε` shifts
    `blockedEffAction A V` by at most `ε` uniformly in `V ∈ SU(2)`. -/
theorem abs_blockedEffAction_sub_le (A R : SU2 × SU2 → ℝ) (M ε : ℝ)
    (hmeasA : Measurable A) (hboundA : ∀ p, |A p| ≤ M)
    (hmeasR : Measurable R) (hboundR : ∀ p, |R p| ≤ ε) (V : SU2) :
    |blockedEffAction (fun p => A p + R p) V - blockedEffAction A V| ≤ ε := by
  have hmeasAR : Measurable (fun p => A p + R p) := hmeasA.add hmeasR
  have hboundAR : ∀ p, |A p + R p| ≤ M + ε := fun p =>
    (abs_add_le (A p) (R p)).trans (add_le_add (hboundA p) (hboundR p))
  have hintA := integrable_exp_fiberSlice A M hmeasA hboundA V
  have hintAR := integrable_exp_fiberSlice (fun p => A p + R p) (M + ε) hmeasAR hboundAR V
  have hposA : 0 < blockedBoltzmann A V :=
    (blockedBoltzmann_pos_and_bounds A M hmeasA hboundA V).2.2
  have hposAR : 0 < blockedBoltzmann (fun p => A p + R p) V :=
    (blockedBoltzmann_pos_and_bounds (fun p => A p + R p) (M + ε) hmeasAR hboundAR V).2.2
  have hlo : Real.exp (-ε) * blockedBoltzmann A V ≤ blockedBoltzmann (fun p => A p + R p) V := by
    unfold blockedBoltzmann
    rw [← integral_const_mul]
    refine integral_mono (hintA.const_mul (Real.exp (-ε))) hintAR fun U₁ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hboundR (U₁, U₁⁻¹ * V))).1])
  have hhi : blockedBoltzmann (fun p => A p + R p) V ≤ Real.exp ε * blockedBoltzmann A V := by
    unfold blockedBoltzmann
    rw [← integral_const_mul]
    refine integral_mono hintAR (hintA.const_mul (Real.exp ε)) fun U₁ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hboundR (U₁, U₁⁻¹ * V))).2])
  unfold blockedEffAction
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hlog := Real.log_le_log (mul_pos (Real.exp_pos (-ε)) hposA) hlo
    rw [Real.log_mul (Real.exp_pos (-ε)).ne' hposA.ne', Real.log_exp] at hlog
    linarith
  · have hlog := Real.log_le_log hposAR hhi
    rw [Real.log_mul (Real.exp_pos ε).ne' hposA.ne', Real.log_exp] at hlog
    linarith

-- ============================================================================
-- Section 3: Exact `SU(2)` Chordal Curvature & Background-Field Expansion
-- ============================================================================

/-- Exact `SU(2)` chordal distance squared in `S³ ⊂ ℝ⁴`:
    `su2DistSq u v = ∑ i : Fin 4, (toVec4 u i - toVec4 v i) ^ 2`. -/
def su2DistSq (u v : SU2) : ℝ :=
  ∑ i : Fin 4, (SU2.toVec4 u i - SU2.toVec4 v i) ^ 2

theorem su2DistSq_nonneg (u v : SU2) : 0 ≤ su2DistSq u v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem su2DistSq_self (u : SU2) : su2DistSq u u = 0 := by
  simp [su2DistSq]

theorem su2DistSq_symm (u v : SU2) : su2DistSq u v = su2DistSq v u := by
  unfold su2DistSq
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Exact Wilson–Chordal Identity on `SU(2)`:**
    `su2DistSq u v = 2 * (1 - SU2.halfTr (u * v⁻¹))`. -/
theorem su2_wilson_plaq_eq_half_chordal_sq (u v : SU2) :
    su2DistSq u v = 2 * (1 - SU2.halfTr (u * v⁻¹)) := by
  unfold su2DistSq
  rw [Fin.sum_univ_four]
  simp only [SU2.toVec4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have htr : SU2.halfTr (u * v⁻¹) =
      u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3 :=
    SU2.halfTr_mul_inv u v
  rw [htr]
  have hu := u.norm_sq
  have hv := v.norm_sq
  linarith

/-- Equivalent form at the identity: `1 - SU2.halfTr δ = (1 / 2) * su2DistSq δ 1`. -/
theorem one_sub_halfTr_eq_half_su2DistSq (δ : SU2) :
    1 - SU2.halfTr δ = (1 / 2 : ℝ) * su2DistSq δ 1 := by
  have h := su2_wilson_plaq_eq_half_chordal_sq δ 1
  simp only [inv_one, mul_one] at h
  linarith

theorem su2DistSq_eq_zero_iff (u v : SU2) : su2DistSq u v = 0 ↔ u = v := by
  constructor
  · intro h
    unfold su2DistSq at h
    rw [Fin.sum_univ_four] at h
    simp only [SU2.toVec4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    have h0 : u.a0 - v.a0 = 0 := by
      nlinarith [sq_nonneg (u.a1 - v.a1), sq_nonneg (u.a2 - v.a2), sq_nonneg (u.a3 - v.a3)]
    have h1 : u.a1 - v.a1 = 0 := by
      nlinarith [sq_nonneg (u.a0 - v.a0), sq_nonneg (u.a2 - v.a2), sq_nonneg (u.a3 - v.a3)]
    have h2 : u.a2 - v.a2 = 0 := by
      nlinarith [sq_nonneg (u.a0 - v.a0), sq_nonneg (u.a1 - v.a1), sq_nonneg (u.a3 - v.a3)]
    have h3 : u.a3 - v.a3 = 0 := by
      nlinarith [sq_nonneg (u.a0 - v.a0), sq_nonneg (u.a1 - v.a1), sq_nonneg (u.a2 - v.a2)]
    ext <;> linarith
  · rintro rfl
    exact su2DistSq_self u

/-- **Exact Bi-Invariance of `SU(2)` Chordal Distance Squared:**
    `su2DistSq (g * u * h) (g * v * h) = su2DistSq u v`. -/
theorem su2DistSq_biinvariant (g h u v : SU2) :
    su2DistSq (g * u * h) (g * v * h) = su2DistSq u v := by
  rw [su2_wilson_plaq_eq_half_chordal_sq, su2_wilson_plaq_eq_half_chordal_sq]
  have hmul : (g * u * h) * (g * v * h)⁻¹ = g * (u * v⁻¹) * g⁻¹ := by
    group
  rw [hmul]
  have hconj : SU2.halfTr (g * (u * v⁻¹) * g⁻¹) = SU2.halfTr (u * v⁻¹) :=
    SU2.halfTr_conj g (u * v⁻¹)
  rw [hconj]

/-- **Cauchy–Schwarz Plaquette-Curvature Stability on `SU(2)`:**
    `(SU2.halfTr (u * w) - SU2.halfTr (v * w)) ^ 2 ≤ su2DistSq u v` for all `u, v, w ∈ SU(2)`. -/
theorem sq_halfTr_mul_sub_le_su2DistSq (u v w : SU2) :
    (SU2.halfTr (u * w) - SU2.halfTr (v * w)) ^ 2 ≤ su2DistSq u v := by
  have hdiff :
      SU2.halfTr (u * w) - SU2.halfTr (v * w) =
        (u.a0 - v.a0) * (w⁻¹).a0 + (u.a1 - v.a1) * (w⁻¹).a1 +
        (u.a2 - v.a2) * (w⁻¹).a2 + (u.a3 - v.a3) * (w⁻¹).a3 := by
    have hu := SU2.halfTr_mul_eq_inner4_inv u w
    have hv := SU2.halfTr_mul_eq_inner4_inv v w
    change SU2.halfTr (SU2.mul u w) - SU2.halfTr (SU2.mul v w) = _
    rw [hu, hv]
    simp [SU2.inner4, SU2.toVec4, inv_def]
    ring
  have hdist :
      su2DistSq u v =
        (u.a0 - v.a0) ^ 2 + (u.a1 - v.a1) ^ 2 + (u.a2 - v.a2) ^ 2 + (u.a3 - v.a3) ^ 2 := by
    unfold su2DistSq
    rw [Fin.sum_univ_four]
    simp [SU2.toVec4]
  rw [hdiff, hdist]
  set x0 := u.a0 - v.a0
  set x1 := u.a1 - v.a1
  set x2 := u.a2 - v.a2
  set x3 := u.a3 - v.a3
  set y0 := (w⁻¹).a0
  set y1 := (w⁻¹).a1
  set y2 := (w⁻¹).a2
  set y3 := (w⁻¹).a3
  have hy : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 = 1 := (w⁻¹).norm_sq
  have hlagrange :
      (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) -
        (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3) ^ 2 =
      (x0 * y1 - x1 * y0) ^ 2 + (x0 * y2 - x2 * y0) ^ 2 + (x0 * y3 - x3 * y0) ^ 2 +
      (x1 * y2 - x2 * y1) ^ 2 + (x1 * y3 - x3 * y1) ^ 2 + (x2 * y3 - x3 * y2) ^ 2 := by
    ring
  have hnonneg :
      0 ≤ (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) -
        (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3) ^ 2 := by
    rw [hlagrange]
    positivity
  rw [hy, mul_one] at hnonneg
  linarith

/-- **Non-Abelian Background-Field Plaquette Stability Bound:**
    if `u = u₀ * δ` with `su2DistSq δ 1 ≤ ε ^ 2` and `0 ≤ ε`, then for every staple `w ∈ SU(2)`,
    `|SU2.halfTr (u * w) - SU2.halfTr (u₀ * w)| ≤ ε`. -/
theorem abs_halfTr_background_fluctuation_le
    {u u₀ δ w : SU2} {ε : ℝ} (hε : 0 ≤ ε) (hu : u = u₀ * δ) (hδ : su2DistSq δ 1 ≤ ε ^ 2) :
    |SU2.halfTr (u * w) - SU2.halfTr (u₀ * w)| ≤ ε := by
  have hsq : (SU2.halfTr (u * w) - SU2.halfTr (u₀ * w)) ^ 2 ≤ ε ^ 2 := by
    calc
      (SU2.halfTr (u * w) - SU2.halfTr (u₀ * w)) ^ 2
        ≤ su2DistSq u u₀ := sq_halfTr_mul_sub_le_su2DistSq u u₀ w
      _ = su2DistSq (u₀ * δ * 1) (u₀ * 1 * 1) := by simp [hu]
      _ = su2DistSq δ 1 := su2DistSq_biinvariant u₀ 1 δ 1
      _ ≤ ε ^ 2 := hδ
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- **Exact Non-Abelian Background-Field Quadratic-Plus-Linear Decomposition:**
    for any background link `u₀`, fluctuation `δ`, and staple `w`, letting `B := w * u₀`,
    `SU2.halfTr ((u₀ * δ) * w)` splits identically into background `SU2.halfTr (u₀ * w)`,
    linear imaginary-Lie-algebra fluctuation `-(δ.a1 * B.a1 + δ.a2 * B.a2 + δ.a3 * B.a3)`,
    and exact quadratic chordal term `-(1 / 2) * su2DistSq δ 1 * SU2.halfTr (u₀ * w)`. -/
theorem halfTr_background_fluctuation_exact_expansion (u₀ δ w : SU2) :
    SU2.halfTr ((u₀ * δ) * w) =
      SU2.halfTr (u₀ * w) -
      (δ.a1 * (w * u₀).a1 + δ.a2 * (w * u₀).a2 + δ.a3 * (w * u₀).a3) -
      (1 / 2 : ℝ) * su2DistSq δ 1 * SU2.halfTr (u₀ * w) := by
  have hcyc1 : SU2.halfTr ((u₀ * δ) * w) = SU2.halfTr (δ * (w * u₀)) := by
    calc
      SU2.halfTr ((u₀ * δ) * w)
        = SU2.halfTr (w * (u₀ * δ)) := SU2.halfTr_mul_comm (u₀ * δ) w
      _ = SU2.halfTr ((w * u₀) * δ) := by rw [mul_assoc]
      _ = SU2.halfTr (δ * (w * u₀)) := SU2.halfTr_mul_comm (w * u₀) δ
  have hcyc2 : SU2.halfTr (u₀ * w) = (w * u₀).a0 := by
    change SU2.halfTr (SU2.mul u₀ w) = (SU2.mul w u₀).a0
    rw [SU2.halfTr_mul_comm u₀ w]
    rfl
  have ha0 : δ.a0 = 1 - (1 / 2 : ℝ) * su2DistSq δ 1 := by
    have h := one_sub_halfTr_eq_half_su2DistSq δ
    unfold SU2.halfTr at h
    linarith
  rw [hcyc1, hcyc2]
  change (SU2.mul δ (w * u₀)).a0 = _
  simp only [SU2.mul]
  rw [ha0]
  ring

end MathIR.YM.BalabanBackgroundFieldFluctuationRG

#print axioms MathIR.YM.BalabanBackgroundFieldFluctuationRG.map_fiberParam_prod_su2Haar
#print axioms MathIR.YM.BalabanBackgroundFieldFluctuationRG.integral_prod_su2Haar_eq_fiber
#print axioms MathIR.YM.BalabanBackgroundFieldFluctuationRG.integral_prod_su2Haar_eq_fiber_of_bounded
#print axioms MathIR.YM.BalabanBackgroundFieldFluctuationRG.blockedBoltzmann_pos_and_bounds
#print axioms MathIR.YM.BalabanBackgroundFieldFluctuationRG.abs_blockedEffAction_le
#print axioms MathIR.YM.BalabanBackgroundFieldFluctuationRG.blocked_partition_eq_fine
#print axioms MathIR.YM.BalabanBackgroundFieldFluctuationRG.map_block2_fineGibbsMeasure_eq_blockedMeasure
#print axioms MathIR.YM.BalabanBackgroundFieldFluctuationRG.blockedBoltzmann_gauge_invariant
#print axioms MathIR.YM.BalabanBackgroundFieldFluctuationRG.blockedEffAction_gauge_invariant
#print axioms MathIR.YM.BalabanBackgroundFieldFluctuationRG.blockedEffAction_ge_fiber_avg
#print axioms MathIR.YM.BalabanBackgroundFieldFluctuationRG.abs_blockedEffAction_sub_le
#print axioms MathIR.YM.BalabanBackgroundFieldFluctuationRG.su2_wilson_plaq_eq_half_chordal_sq
#print axioms MathIR.YM.BalabanBackgroundFieldFluctuationRG.su2DistSq_biinvariant
#print axioms MathIR.YM.BalabanBackgroundFieldFluctuationRG.sq_halfTr_mul_sub_le_su2DistSq
#print axioms MathIR.YM.BalabanBackgroundFieldFluctuationRG.abs_halfTr_background_fluctuation_le
#print axioms MathIR.YM.BalabanBackgroundFieldFluctuationRG.halfTr_background_fluctuation_exact_expansion
