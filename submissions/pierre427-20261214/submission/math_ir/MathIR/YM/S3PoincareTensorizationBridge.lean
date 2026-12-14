/-
  MathIR/YM/S3PoincareTensorizationBridge.lean
  --------------------------------------------
  Product-Measure Variance Tensorization (Efron–Stein / Dimension-Independent
  Product Poincaré), Single-Site Continuous Interval Poincaré Inequalities
  (including Uniform `[-1, 1]`, Uniform `[0, π]`, Bounded-Weight Perturbations,
  and the `SU(2)` Weyl Class-Function Measure), and Explicit Non-Perturbative
  Finite-Volume Wilson Coarse-Block Poincaré & Log-Sobolev Constants.

  Mathematical scope (exploratory_research — Yang–Mills `P0.4-coarse-block-boundary`):
    1. **Exact Two-Factor Variance Tensorization & Dimension-Independent Product Poincaré:**
       - `probVariance_nonneg`, `prob_integral_sq_le`: nonnegativity of variance and
         Jensen / Cauchy–Schwarz `(∫ g ∂μ)^2 ≤ ∫ g^2 ∂μ` on any probability space.
       - `probVariance_prod_eq_add`: exact Law of Total Variance for product probability
         measures `μ₁.prod μ₂`:
         `Var_{μ₁×μ₂}(f) = E_{μ₁}[Var_{μ₂}(f(x, ·))] + Var_{μ₁}(E_{μ₂}[f(·, y)])`.
       - `probVariance_prod_le_tensor`: exact Efron–Stein / two-factor variance tensorization:
         `Var_{μ₁×μ₂}(f) ≤ E_{μ₁}[Var_{μ₂}(f(x, ·))] + E_{μ₂}[Var_{μ₁}(f(·, y))]`.
       - `product_poincare_tensorization`: if `μ₁` satisfies PI(`C₁`) with `Γ₁` and `μ₂`
         satisfies PI(`C₂`) with `Γ₂`, then `μ₁.prod μ₂` satisfies PI(`max C₁ C₂`) with
         `Γ(x, y) = Γ₁(x, y) + Γ₂(x, y)` (dimension-independent when `C₁ = C₂ = C`).
       - `iterProd_poincare_tensorization`: `L`-fold iterated product tensorization showing
         that `L` independent copies of a probability measure satisfying PI(`C`) satisfy
         PI(`C`) with the same dimension-independent constant `C`.
    2. **Concrete Single-Site Continuous Poincaré Inequalities on Bounded Intervals:**
       - `probVariance_eq_half_double_integral`: exact double-integral variance identity
         `Var_μ(f) = (1 / 2) * ∫ x, (∫ y, (f x - f y)^2 ∂μ) ∂μ`.
       - `sq_intervalIntegral_le_mul_intervalIntegral_sq`, `sq_sub_le_mul_intervalIntegral_sq`:
         interval Cauchy–Schwarz and FTC bound `(f x - f y)^2 ≤ (b - a) * ∫ t in a..b, (f' t)^2`
         for `x, y ∈ [a, b]` and `C¹` functions `f` with derivative `f'`.
       - `probVariance_le_of_support_Icc`: universal Poincaré–Wirtinger bound
         `Var_μ(f) ≤ ((b - a) / 2) * ∫ t in a..b, (f' t)^2` for ANY probability measure `μ`
         supported on `[a, b]`.
       - `uniformIccMeasure`, `uniformIcc_poincare`: explicit uniform probability measure on
         `[a, b]` (`a < b`) with Poincaré constant `(b - a)^2 / 2`, specialized to `[-1, 1]`
         (`C = 2`, `uniform_neg_one_one_poincare`) and `[0, π]` (`C = π^2 / 2`,
         `uniform_zero_pi_poincare`).
       - `weightedIcc_poincare`: for any measurable weight `0 < w_min ≤ w x ≤ w_max` on
         `[a, b]`, the weighted Gibbs measure inherits the explicit Poincaré constant
         `(w_max / w_min) * ((b - a)^2 / 2)` via `CoarseBlockHolleyStroock.holley_stroock_poincare`.
       - `su2WeylMeasure`, `su2WeylMeasure_poincare_universal`: concrete `Measure ℝ`
         realization of `SU2WeylCharacter.su2WeylAvg` on `[0, π]` with `IsProbabilityMeasure`
         and universal bound `Var_{su2Weyl}(f) ≤ (π / 2) * ∫ t in 0..π, (f' t)^2`.
    3. **Explicit Non-Perturbative Finite-Volume Wilson Coarse-Block Poincaré & LSI Constants:**
       - `wilsonBlockAction`, `wilsonBlockAction_bounds`: for a block of `P` plaquettes with
         normalized traces `-1 ≤ trPlaq p U ≤ 1` and coupling `0 ≤ β`, the Wilson action
         `V_B(U) = -β * ∑ p : Fin P, trPlaq p U` satisfies `-β * P ≤ V_B(U) ≤ β * P`
         (oscillation `M - m = 2 * β * P`).
       - `wilson_coarse_block_poincare`, `wilson_coarse_block_lsi`: combining directly with
         `CoarseBlockHolleyStroock.holley_stroock_poincare` and `holley_stroock_lsi`, any free
         product measure `μ₀` satisfying PI(`C₀`) (resp. LSI(`C_LSI`)) yields an interacting
         Wilson coarse-block Gibbs measure satisfying PI(`C₀ * exp (2 * β * P)`) (resp.
         LSI(`C_LSI * exp (2 * β * P)`)).
       - `wilson_product_block_poincare`: end-to-end combination of `product_poincare_tensorization`
         with `wilson_coarse_block_poincare`.

  what_it_does_not_establish:
    - Does not construct the 3D Riemannian metric, Laplace–Beltrami operator, Ricci curvature
      bound (`Ric = 2 g`), or Bakry–Émery LSI/Poincaré constant on the full Lie group `S³ ≅ SU(2)`;
      the single-site continuous Poincaré bounds proved here are 1D interval bounds on `[a, b]`
      (including `[-1, 1]`, `[0, π]`, and the `SU(2)` Weyl class-function measure).
    - Does not prove the sharp Wirtinger constant `(b - a)^2 / π^2` on `[a, b]` (it proves the
      elementary Cauchy–Schwarz constant `(b - a)^2 / 2`, which suffices for finite-volume bounds).
    - Does not prove uniform-in-volume (`L, P → ∞`) Poincaré or LSI constants for 4D `SU(2)`
      Wilson lattice gauge theory: the Holley–Stroock factor `exp (2 * β * P)` grows
      exponentially in the number of plaquettes `P` inside a single block and is meant for
      fixed finite coarse blocks prior to multi-scale / Dobrushin renormalization.
    - Does not establish the continuum limit, OS reflection positivity, or the 4D Yang–Mills
      mass gap.
-/

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.CoarseBlockHolleyStroockBridge
import MathIR.YM.SU2WeylCharacterBridge

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.SU2WeylCharacter

namespace MathIR.YM.S3PoincareTensorization

-- ============================================================================
-- 1. Exact Two-Factor Variance Tensorization & Product Poincaré Inequality
-- ============================================================================

section VarianceTensorization

variable {Ω Ω₁ Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- Nonnegativity of `probVariance μ f` on any probability space. -/
theorem probVariance_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) :
    0 ≤ probVariance μ f :=
  integral_nonneg fun _ => sq_nonneg _

/-- **Jensen / Cauchy–Schwarz Inequality for Squares on a Probability Space:**
    `(∫ g ∂μ)^2 ≤ ∫ g^2 ∂μ`. -/
theorem prob_integral_sq_le (μ : Measure Ω) [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hg : Integrable g μ) (hg2 : Integrable (fun ω => (g ω) ^ 2) μ) :
    (∫ ω, g ω ∂μ) ^ 2 ≤ ∫ ω, (g ω) ^ 2 ∂μ := by
  have hbv := prob_bias_variance μ g 0 hg hg2
  simp only [sub_zero] at hbv
  linarith [probVariance_nonneg μ g]

/-- **Exact Variance-as-Second-Moment-Minus-Square-Mean Identity:**
    `Var_μ(f) = ∫ f^2 ∂μ - (∫ f ∂μ)^2`. -/
lemma probVariance_eq_integral_sq_sub_sq_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun ω => (f ω) ^ 2) μ) :
    probVariance μ f = (∫ ω, (f ω) ^ 2 ∂μ) - (∫ ω, f ω ∂μ) ^ 2 := by
  have hbv := prob_bias_variance μ f 0 hf hf2
  simp only [sub_zero] at hbv
  linarith

/-- Square-integrability of the conditional expectation `x ↦ ∫ y, f (x, y) ∂μ₂`. -/
lemma integrable_sq_integral_prod_left (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Ω₁ × Ω₂ → ℝ}
    (hf : Integrable f (μ₁.prod μ₂))
    (hf2 : Integrable (fun p => (f p) ^ 2) (μ₁.prod μ₂)) :
    Integrable (fun x => (∫ y, f (x, y) ∂μ₂) ^ 2) μ₁ := by
  have hdom : Integrable (fun x => ∫ y, (f (x, y)) ^ 2 ∂μ₂) μ₁ := hf2.integral_prod_left
  have hmeas : AEStronglyMeasurable (fun x => (∫ y, f (x, y) ∂μ₂) ^ 2) μ₁ :=
    hf.integral_prod_left.aestronglyMeasurable.pow 2
  have h_ae : ∀ᵐ x ∂μ₁, ‖(∫ y, f (x, y) ∂μ₂) ^ 2‖ ≤ ∫ y, (f (x, y)) ^ 2 ∂μ₂ := by
    filter_upwards [hf.prod_right_ae, hf2.prod_right_ae] with x hx1 hx2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact prob_integral_sq_le μ₂ hx1 hx2
  exact hdom.mono' hmeas h_ae

/-- Square-integrability of the conditional expectation `y ↦ ∫ x, f (x, y) ∂μ₁`. -/
lemma integrable_sq_integral_prod_right (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Ω₁ × Ω₂ → ℝ}
    (hf : Integrable f (μ₁.prod μ₂))
    (hf2 : Integrable (fun p => (f p) ^ 2) (μ₁.prod μ₂)) :
    Integrable (fun y => (∫ x, f (x, y) ∂μ₁) ^ 2) μ₂ := by
  have hdom : Integrable (fun y => ∫ x, (f (x, y)) ^ 2 ∂μ₁) μ₂ := hf2.integral_prod_right
  have hmeas : AEStronglyMeasurable (fun y => (∫ x, f (x, y) ∂μ₁) ^ 2) μ₂ :=
    hf.integral_prod_right.aestronglyMeasurable.pow 2
  have h_ae : ∀ᵐ y ∂μ₂, ‖(∫ x, f (x, y) ∂μ₁) ^ 2‖ ≤ ∫ x, (f (x, y)) ^ 2 ∂μ₁ := by
    filter_upwards [hf.prod_left_ae, hf2.prod_left_ae] with y hy1 hy2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact prob_integral_sq_le μ₁ hy1 hy2
  exact hdom.mono' hmeas h_ae

/-- **Exact Law of Total Variance for Product Measures:**
    `Var_{μ₁ × μ₂}(f) = E_{μ₁}[Var_{μ₂}(f(x, ·))] + Var_{μ₁}(E_{μ₂}[f(·, y)])`. -/
theorem probVariance_prod_eq_add (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Ω₁ × Ω₂ → ℝ}
    (hf : Integrable f (μ₁.prod μ₂))
    (hf2 : Integrable (fun p => (f p) ^ 2) (μ₁.prod μ₂)) :
    probVariance (μ₁.prod μ₂) f =
      (∫ x, probVariance μ₂ (fun y => f (x, y)) ∂μ₁) +
      probVariance μ₁ (fun x => ∫ y, f (x, y) ∂μ₂) := by
  let g : Ω₁ → ℝ := fun x => ∫ y, f (x, y) ∂μ₂
  have hg : Integrable g μ₁ := hf.integral_prod_left
  have hg2 : Integrable (fun x => (g x) ^ 2) μ₁ :=
    integrable_sq_integral_prod_left μ₁ μ₂ hf hf2
  have hdom : Integrable (fun x => ∫ y, (f (x, y)) ^ 2 ∂μ₂) μ₁ := hf2.integral_prod_left
  have hvar_ae : (fun x => probVariance μ₂ (fun y => f (x, y))) =ᵐ[μ₁]
      (fun x => (∫ y, (f (x, y)) ^ 2 ∂μ₂) - (g x) ^ 2) := by
    filter_upwards [hf.prod_right_ae, hf2.prod_right_ae] with x hx1 hx2
    exact probVariance_eq_integral_sq_sub_sq_integral μ₂ hx1 hx2
  have hmean : ∫ p, f p ∂(μ₁.prod μ₂) = ∫ x, g x ∂μ₁ := integral_prod f hf
  have hsq : ∫ p, (f p) ^ 2 ∂(μ₁.prod μ₂) = ∫ x, (∫ y, (f (x, y)) ^ 2 ∂μ₂) ∂μ₁ :=
    integral_prod (fun p => (f p) ^ 2) hf2
  rw [probVariance_eq_integral_sq_sub_sq_integral (μ₁.prod μ₂) hf hf2,
    probVariance_eq_integral_sq_sub_sq_integral μ₁ hg hg2,
    hmean, hsq, integral_congr_ae hvar_ae, integral_sub hdom hg2]
  ring

/-- **Exact Two-Factor Variance Tensorization (Efron–Stein Inequality):**
    For any probability spaces `(Ω₁, μ₁)` and `(Ω₂, μ₂)` and square-integrable
    `f : Ω₁ × Ω₂ → ℝ`:
    `Var_{μ₁ × μ₂}(f) ≤ E_{μ₁}[Var_{μ₂}(f(x, ·))] + E_{μ₂}[Var_{μ₁}(f(·, y))]`. -/
theorem probVariance_prod_le_tensor (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Ω₁ × Ω₂ → ℝ}
    (hf : Integrable f (μ₁.prod μ₂))
    (hf2 : Integrable (fun p => (f p) ^ 2) (μ₁.prod μ₂)) :
    probVariance (μ₁.prod μ₂) f ≤
      (∫ x, probVariance μ₂ (fun y => f (x, y)) ∂μ₁) +
      (∫ y, probVariance μ₁ (fun x => f (x, y)) ∂μ₂) := by
  rw [probVariance_prod_eq_add μ₁ μ₂ hf hf2]
  have hgoal : probVariance μ₁ (fun x => ∫ y, f (x, y) ∂μ₂) ≤
      ∫ y, probVariance μ₁ (fun x => f (x, y)) ∂μ₂ := by
    let g : Ω₁ → ℝ := fun x => ∫ y, f (x, y) ∂μ₂
    let h : Ω₂ → ℝ := fun y => ∫ x, f (x, y) ∂μ₁
    have hg : Integrable g μ₁ := hf.integral_prod_left
    have hg2 : Integrable (fun x => (g x) ^ 2) μ₁ :=
      integrable_sq_integral_prod_left μ₁ μ₂ hf hf2
    have hh : Integrable h μ₂ := hf.integral_prod_right
    have hh2 : Integrable (fun y => (h y) ^ 2) μ₂ :=
      integrable_sq_integral_prod_right μ₁ μ₂ hf hf2
    have hmean_eq : ∫ x, g x ∂μ₁ = ∫ y, h y ∂μ₂ := by
      rw [← integral_prod f hf, integral_prod_symm f hf]
    -- Integrability of `(f (x, y) - h y)^2` on `Ω₁ × Ω₂`
    have hh_prod : Integrable (fun p : Ω₁ × Ω₂ => h p.2) (μ₁.prod μ₂) :=
      hh.comp_snd μ₁
    have hh2_prod : Integrable (fun p : Ω₁ × Ω₂ => (h p.2) ^ 2) (μ₁.prod μ₂) :=
      hh2.comp_snd μ₁
    have hdiff_prod : Integrable (fun p : Ω₁ × Ω₂ => f p - h p.2) (μ₁.prod μ₂) :=
      hf.sub hh_prod
    have hdiff2_prod : Integrable (fun p : Ω₁ × Ω₂ => (f p - h p.2) ^ 2) (μ₁.prod μ₂) := by
      have hdom : Integrable (fun p : Ω₁ × Ω₂ => 2 * (f p) ^ 2 + 2 * (h p.2) ^ 2) (μ₁.prod μ₂) :=
        (hf2.const_mul 2).add (hh2_prod.const_mul 2)
      refine hdom.mono' (hdiff_prod.aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (f p + h p.2)]
    -- Integrability of `(g x - ∫ g ∂μ₁)^2` on `Ω₁`
    have hvar_g_int : Integrable (fun x => (g x - ∫ x', g x' ∂μ₁) ^ 2) μ₁ := by
      have hexp : (fun x => (g x - ∫ x', g x' ∂μ₁) ^ 2) =
          fun x => ((g x) ^ 2 - (2 * ∫ x', g x' ∂μ₁) * g x) + (∫ x', g x' ∂μ₁) ^ 2 := by
        funext x; ring
      rw [hexp]
      exact (hg2.sub (hg.const_mul _)).add (integrable_const _)
    -- Pointwise a.e. Jensen inequality: `(g x - E[g])^2 ≤ ∫ y, (f (x, y) - h y)^2 ∂μ₂`
    have hpt_ae : ∀ᵐ x ∂μ₁,
        (g x - ∫ x', g x' ∂μ₁) ^ 2 ≤ ∫ y, (f (x, y) - h y) ^ 2 ∂μ₂ := by
      filter_upwards [hf.prod_right_ae, hdiff_prod.prod_right_ae, hdiff2_prod.prod_right_ae]
        with x hx_f hx_d hx_d2
      have hsub : g x - ∫ x', g x' ∂μ₁ = ∫ y, (f (x, y) - h y) ∂μ₂ := by
        rw [hmean_eq]
        exact (integral_sub hx_f hh).symm
      rw [hsub]
      exact prob_integral_sq_le μ₂ hx_d hx_d2
    -- Integrate over `x` and apply Fubini to swap the order of integration
    calc
      probVariance μ₁ g
          = ∫ x, (g x - ∫ x', g x' ∂μ₁) ^ 2 ∂μ₁ := rfl
      _ ≤ ∫ x, (∫ y, (f (x, y) - h y) ^ 2 ∂μ₂) ∂μ₁ :=
            integral_mono_ae hvar_g_int hdiff2_prod.integral_prod_left hpt_ae
      _ = ∫ p, (f p - h p.2) ^ 2 ∂(μ₁.prod μ₂) :=
            (integral_prod (fun p => (f p - h p.2) ^ 2) hdiff2_prod).symm
      _ = ∫ y, (∫ x, (f (x, y) - h y) ^ 2 ∂μ₁) ∂μ₂ :=
            integral_prod_symm (fun p => (f p - h p.2) ^ 2) hdiff2_prod
      _ = ∫ y, probVariance μ₁ (fun x => f (x, y)) ∂μ₂ := rfl
  linarith

/-- **Dimension-Independent Two-Factor Product Poincaré Tensorization:**
    If `μ₁` satisfies PI(`C₁`) along the first coordinate with energy `Γ₁` and `μ₂`
    satisfies PI(`C₂`) along the second coordinate with energy `Γ₂`, then `μ₁.prod μ₂`
    satisfies PI(`max C₁ C₂`) with total Dirichlet energy `Γ₁ + Γ₂`. -/
theorem product_poincare_tensorization (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f Γ₁ Γ₂ : Ω₁ × Ω₂ → ℝ} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hf : Integrable f (μ₁.prod μ₂))
    (hf2 : Integrable (fun p => (f p) ^ 2) (μ₁.prod μ₂))
    (hΓ₁ : Integrable Γ₁ (μ₁.prod μ₂))
    (hΓ₂ : Integrable Γ₂ (μ₁.prod μ₂))
    (hΓ₁_nonneg : ∀ p, 0 ≤ Γ₁ p)
    (hΓ₂_nonneg : ∀ p, 0 ≤ Γ₂ p)
    (hPI₁ : ∀ᵐ y ∂μ₂, probVariance μ₁ (fun x => f (x, y)) ≤ C₁ * ∫ x, Γ₁ (x, y) ∂μ₁)
    (hPI₂ : ∀ᵐ x ∂μ₁, probVariance μ₂ (fun y => f (x, y)) ≤ C₂ * ∫ y, Γ₂ (x, y) ∂μ₂) :
    probVariance (μ₁.prod μ₂) f ≤
      max C₁ C₂ * ∫ p, (Γ₁ p + Γ₂ p) ∂(μ₁.prod μ₂) := by
  have hvar₁_int : Integrable (fun y => probVariance μ₁ (fun x => f (x, y))) μ₂ := by
    have hdom := hf2.integral_prod_right
    have hh2 := integrable_sq_integral_prod_right μ₁ μ₂ hf hf2
    have h_ae : (fun y => probVariance μ₁ (fun x => f (x, y))) =ᵐ[μ₂]
        (fun y => (∫ x, (f (x, y)) ^ 2 ∂μ₁) - (∫ x, f (x, y) ∂μ₁) ^ 2) := by
      filter_upwards [hf.prod_left_ae, hf2.prod_left_ae] with y hy1 hy2
      exact probVariance_eq_integral_sq_sub_sq_integral μ₁ hy1 hy2
    exact (hdom.sub hh2).congr h_ae.symm
  have hvar₂_int : Integrable (fun x => probVariance μ₂ (fun y => f (x, y))) μ₁ := by
    have hdom := hf2.integral_prod_left
    have hg2 := integrable_sq_integral_prod_left μ₁ μ₂ hf hf2
    have h_ae : (fun x => probVariance μ₂ (fun y => f (x, y))) =ᵐ[μ₁]
        (fun x => (∫ y, (f (x, y)) ^ 2 ∂μ₂) - (∫ y, f (x, y) ∂μ₂) ^ 2) := by
      filter_upwards [hf.prod_right_ae, hf2.prod_right_ae] with x hx1 hx2
      exact probVariance_eq_integral_sq_sub_sq_integral μ₂ hx1 hx2
    exact (hdom.sub hg2).congr h_ae.symm
  have h1 : ∫ y, probVariance μ₁ (fun x => f (x, y)) ∂μ₂ ≤ C₁ * ∫ p, Γ₁ p ∂(μ₁.prod μ₂) := by
    calc
      ∫ y, probVariance μ₁ (fun x => f (x, y)) ∂μ₂
          ≤ ∫ y, C₁ * (∫ x, Γ₁ (x, y) ∂μ₁) ∂μ₂ :=
            integral_mono_ae hvar₁_int (hΓ₁.integral_prod_right.const_mul C₁) hPI₁
      _ = C₁ * ∫ y, (∫ x, Γ₁ (x, y) ∂μ₁) ∂μ₂ := integral_const_mul _ _
      _ = C₁ * ∫ p, Γ₁ p ∂(μ₁.prod μ₂) := by rw [integral_prod_symm Γ₁ hΓ₁]
  have h2 : ∫ x, probVariance μ₂ (fun y => f (x, y)) ∂μ₁ ≤ C₂ * ∫ p, Γ₂ p ∂(μ₁.prod μ₂) := by
    calc
      ∫ x, probVariance μ₂ (fun y => f (x, y)) ∂μ₁
          ≤ ∫ x, C₂ * (∫ y, Γ₂ (x, y) ∂μ₂) ∂μ₁ :=
            integral_mono_ae hvar₂_int (hΓ₂.integral_prod_left.const_mul C₂) hPI₂
      _ = C₂ * ∫ x, (∫ y, Γ₂ (x, y) ∂μ₂) ∂μ₁ := integral_const_mul _ _
      _ = C₂ * ∫ p, Γ₂ p ∂(μ₁.prod μ₂) := by rw [integral_prod Γ₂ hΓ₂]
  have hI₁_nonneg : 0 ≤ ∫ p, Γ₁ p ∂(μ₁.prod μ₂) := integral_nonneg hΓ₁_nonneg
  have hI₂_nonneg : 0 ≤ ∫ p, Γ₂ p ∂(μ₁.prod μ₂) := integral_nonneg hΓ₂_nonneg
  have hten := probVariance_prod_le_tensor μ₁ μ₂ hf hf2
  rw [integral_add hΓ₁ hΓ₂]
  have hle1 : C₁ * ∫ p, Γ₁ p ∂(μ₁.prod μ₂) ≤ max C₁ C₂ * ∫ p, Γ₁ p ∂(μ₁.prod μ₂) :=
    mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hI₁_nonneg
  have hle2 : C₂ * ∫ p, Γ₂ p ∂(μ₁.prod μ₂) ≤ max C₁ C₂ * ∫ p, Γ₂ p ∂(μ₁.prod μ₂) :=
    mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hI₂_nonneg
  have _ := hC₁; have _ := hC₂
  linarith

/-- Equal-constant specialization of `product_poincare_tensorization`:
    `max C C = C` (strictly dimension-independent). -/
theorem product_poincare_tensorization_same (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f Γ₁ Γ₂ : Ω₁ × Ω₂ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : Integrable f (μ₁.prod μ₂))
    (hf2 : Integrable (fun p => (f p) ^ 2) (μ₁.prod μ₂))
    (hΓ₁ : Integrable Γ₁ (μ₁.prod μ₂))
    (hΓ₂ : Integrable Γ₂ (μ₁.prod μ₂))
    (hΓ₁_nonneg : ∀ p, 0 ≤ Γ₁ p)
    (hΓ₂_nonneg : ∀ p, 0 ≤ Γ₂ p)
    (hPI₁ : ∀ᵐ y ∂μ₂, probVariance μ₁ (fun x => f (x, y)) ≤ C * ∫ x, Γ₁ (x, y) ∂μ₁)
    (hPI₂ : ∀ᵐ x ∂μ₁, probVariance μ₂ (fun y => f (x, y)) ≤ C * ∫ y, Γ₂ (x, y) ∂μ₂) :
    probVariance (μ₁.prod μ₂) f ≤ C * ∫ p, (Γ₁ p + Γ₂ p) ∂(μ₁.prod μ₂) := by
  simpa [max_self] using
    product_poincare_tensorization μ₁ μ₂ hC hC hf hf2 hΓ₁ hΓ₂ hΓ₁_nonneg hΓ₂_nonneg hPI₁ hPI₂

end VarianceTensorization

-- ============================================================================
-- 2. Concrete Single-Site Continuous Poincaré Inequalities on Bounded Intervals
-- ============================================================================

section SingleSiteIntervalPoincare

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Exact Double-Integral Variance Identity:**
    On any probability space `(Ω, μ)`,
    `Var_μ(f) = (1 / 2) * ∫ x, (∫ y, (f x - f y)^2 ∂μ) ∂μ`. -/
theorem probVariance_eq_half_double_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun ω => (f ω) ^ 2) μ) :
    probVariance μ f = (1 / 2 : ℝ) * ∫ x, (∫ y, (f x - f y) ^ 2 ∂μ) ∂μ := by
  set m : ℝ := ∫ y, f y ∂μ
  set s2 : ℝ := ∫ y, (f y) ^ 2 ∂μ
  have hinner : ∀ x : Ω,
      ∫ y, (f x - f y) ^ 2 ∂μ = (f x) ^ 2 - (2 * m) * f x + s2 := by
    intro x
    have hexp : (fun y => (f x - f y) ^ 2) =
        fun y => ((f y) ^ 2 - (2 * f x) * f y) + (f x) ^ 2 := by
      funext y; ring
    rw [hexp]
    have h1 : Integrable (fun y => (2 * f x) * f y) μ := hf.const_mul (2 * f x)
    have h2 : Integrable (fun y => (f y) ^ 2 - (2 * f x) * f y) μ := hf2.sub h1
    rw [integral_add h2 (integrable_const ((f x) ^ 2)), integral_sub hf2 h1,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  simp_rw [hinner]
  have h1 : Integrable (fun x => (2 * m) * f x) μ := hf.const_mul (2 * m)
  have h2 : Integrable (fun x => (f x) ^ 2 - (2 * m) * f x) μ := hf2.sub h1
  rw [integral_add h2 (integrable_const s2), integral_sub hf2 h1,
    integral_const_mul, integral_const, probReal_univ, one_smul,
    probVariance_eq_integral_sq_sub_sq_integral μ hf hf2]
  ring

/-- **Elementary Interval Cauchy–Schwarz Inequality:**
    For `u ≤ v` and `g` continuous on `[u, v]`,
    `(∫ t in u..v, g t)^2 ≤ (v - u) * ∫ t in u..v, (g t)^2`. -/
theorem sq_intervalIntegral_le_mul_intervalIntegral_sq {u v : ℝ} (huv : u ≤ v)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc u v)) :
    (∫ t in u..v, g t) ^ 2 ≤ (v - u) * ∫ t in u..v, (g t) ^ 2 := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hpos : 0 < v - u := sub_pos.mpr hlt
    have hne : v - u ≠ 0 := ne_of_gt hpos
    set I : ℝ := ∫ t in u..v, g t
    set J : ℝ := ∫ t in u..v, (g t) ^ 2
    set c : ℝ := I / (v - u)
    have huIcc : Set.uIcc u v = Set.Icc u v := Set.uIcc_of_le huv
    have hint_g : IntervalIntegrable g volume u v := by
      rw [← huIcc] at hg
      exact hg.intervalIntegrable
    have hint_g2 : IntervalIntegrable (fun t => (g t) ^ 2) volume u v := by
      have hg2 : ContinuousOn (fun t => (g t) ^ 2) (Set.uIcc u v) := by
        rw [huIcc]; exact hg.pow 2
      exact hg2.intervalIntegrable
    have hnonneg : 0 ≤ ∫ t in u..v, (g t - c) ^ 2 :=
      intervalIntegral.integral_nonneg huv fun t _ => sq_nonneg _
    have hexp : (fun t => (g t - c) ^ 2) = fun t => ((g t) ^ 2 - (2 * c) * g t) + c ^ 2 := by
      funext t; ring
    rw [hexp] at hnonneg
    have h1 : IntervalIntegrable (fun t => (2 * c) * g t) volume u v := hint_g.const_mul (2 * c)
    have h2 : IntervalIntegrable (fun t => (g t) ^ 2 - (2 * c) * g t) volume u v := hint_g2.sub h1
    rw [intervalIntegral.integral_add h2 intervalIntegrable_const,
      intervalIntegral.integral_sub hint_g2 h1,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hnonneg
    have hquad : J - 2 * c * I + (v - u) * c ^ 2 = ((v - u) * J - I ^ 2) / (v - u) := by
      simp only [c]
      field_simp [hne]
      ring
    have hdiv : 0 ≤ ((v - u) * J - I ^ 2) / (v - u) := by
      linarith
    have hmul := (div_nonneg_iff.mp hdiv)
    rcases hmul with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Monotonicity of a nonnegative interval integral on subintervals `[u, v] ⊆ [a, b]`. -/
lemma intervalIntegral_subinterval_le {a b u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Icc a b))
    (hh_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ h t) :
    ∫ t in u..v, h t ≤ ∫ t in a..b, h t := by
  have hint_au : IntervalIntegrable h volume a u :=
    (hh_cont.mono (by
      rw [Set.uIcc_of_le hau]
      intro t ht; exact ⟨ht.1, le_trans ht.2 (le_trans huv hvb)⟩)).intervalIntegrable
  have hint_uv : IntervalIntegrable h volume u v :=
    (hh_cont.mono (by
      rw [Set.uIcc_of_le huv]
      intro t ht; exact ⟨le_trans hau ht.1, le_trans ht.2 hvb⟩)).intervalIntegrable
  have hint_vb : IntervalIntegrable h volume v b :=
    (hh_cont.mono (by
      rw [Set.uIcc_of_le hvb]
      intro t ht; exact ⟨le_trans hau (le_trans huv ht.1), ht.2⟩)).intervalIntegrable
  have hsplit : (∫ t in a..u, h t) + (∫ t in u..v, h t) + (∫ t in v..b, h t) = ∫ t in a..b, h t := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_au hint_uv,
      intervalIntegral.integral_add_adjacent_intervals (hint_au.trans hint_uv) hint_vb]
  have h1 : 0 ≤ ∫ t in a..u, h t :=
    intervalIntegral.integral_nonneg hau fun t ht =>
      hh_nonneg t ⟨ht.1, le_trans ht.2 (le_trans huv hvb)⟩
  have h3 : 0 ≤ ∫ t in v..b, h t :=
    intervalIntegral.integral_nonneg hvb fun t ht =>
      hh_nonneg t ⟨le_trans hau (le_trans huv ht.1), ht.2⟩
  linarith

/-- **FTC + Cauchy–Schwarz Difference Bound on `[a, b]`:**
    For any `C¹` function `f` on `[a, b]` with derivative `f'` continuous on `[a, b]`,
    and any `x, y ∈ [a, b]`,
    `(f x - f y)^2 ≤ |x - y| * ∫ t in a..b, (f' t)^2 ≤ (b - a) * ∫ t in a..b, (f' t)^2`. -/
theorem sq_sub_le_abs_sub_mul_intervalIntegral_sq {a b : ℝ}
    {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    (f x - f y) ^ 2 ≤ |x - y| * ∫ t in a..b, (f' t) ^ 2 := by
  have hordered : ∀ {u v : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      (f v - f u) ^ 2 ≤ (v - u) * ∫ t in a..b, (f' t) ^ 2 := by
    intro u v hu hv huv
    have hsub : Set.Icc u v ⊆ Set.Icc a b := fun t ht =>
      ⟨le_trans hu.1 ht.1, le_trans ht.2 hv.2⟩
    have hderiv_uv : ∀ t ∈ Set.uIcc u v, HasDerivAt f (f' t) t := by
      rw [Set.uIcc_of_le huv]
      exact fun t ht => hderiv t (hsub ht)
    have hint_uv : IntervalIntegrable f' volume u v := by
      have hc : ContinuousOn f' (Set.uIcc u v) := by
        rw [Set.uIcc_of_le huv]; exact hf'_cont.mono hsub
      exact hc.intervalIntegrable
    have hftc : ∫ t in u..v, f' t = f v - f u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_uv hint_uv
    rw [← hftc]
    calc
      (∫ t in u..v, f' t) ^ 2
          ≤ (v - u) * ∫ t in u..v, (f' t) ^ 2 :=
            sq_intervalIntegral_le_mul_intervalIntegral_sq huv (hf'_cont.mono hsub)
      _ ≤ (v - u) * ∫ t in a..b, (f' t) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral_subinterval_le hu.1 huv hv.2 (hf'_cont.pow 2)
                (fun _ _ => sq_nonneg _))
              (sub_nonneg.mpr huv)
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hordered hy hx hyx
  · have hsq_symm : (f x - f y) ^ 2 = (f y - f x) ^ 2 := by ring
    have habs_symm : |x - y| = y - x := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    rw [hsq_symm, habs_symm]
    exact hordered hx hy hxy

/-- Uniform interval difference bound: `(f x - f y)^2 ≤ (b - a) * ∫ t in a..b, (f' t)^2`. -/
theorem sq_sub_le_mul_intervalIntegral_sq {a b : ℝ} (hab : a ≤ b)
    {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    (f x - f y) ^ 2 ≤ (b - a) * ∫ t in a..b, (f' t) ^ 2 := by
  have h1 := sq_sub_le_abs_sub_mul_intervalIntegral_sq hderiv hf'_cont hx hy
  have hdist : |x - y| ≤ b - a := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hJ_nonneg : 0 ≤ ∫ t in a..b, (f' t) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  calc
    (f x - f y) ^ 2 ≤ |x - y| * ∫ t in a..b, (f' t) ^ 2 := h1
    _ ≤ (b - a) * ∫ t in a..b, (f' t) ^ 2 := mul_le_mul_of_nonneg_right hdist hJ_nonneg

/-- **Universal Continuous Poincaré–Wirtinger Bound on `[a, b]`:**
    For ANY probability measure `μ` on `ℝ` supported on `[a, b]` (`∀ᵐ x ∂μ, x ∈ Icc a b`)
    and any `C¹` function `f` on `[a, b]` with continuous derivative `f'`,
    `Var_μ(f) ≤ ((b - a) / 2) * ∫ t in a..b, (f' t)^2`. -/
theorem probVariance_le_of_support_Icc {a b : ℝ} (hab : a ≤ b)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b)
    {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf : Integrable f μ) (hf2 : Integrable (fun x => (f x) ^ 2) μ) :
    probVariance μ f ≤ ((b - a) / 2) * ∫ t in a..b, (f' t) ^ 2 := by
  set B : ℝ := (b - a) * ∫ t in a..b, (f' t) ^ 2
  have hinner_le : ∀ᵐ x ∂μ, ∫ y, (f x - f y) ^ 2 ∂μ ≤ B := by
    filter_upwards [hsupp] with x hx
    have hint_y : Integrable (fun y => (f x - f y) ^ 2) μ := by
      have hexp : (fun y => (f x - f y) ^ 2) =
          fun y => ((f y) ^ 2 - (2 * f x) * f y) + (f x) ^ 2 := by
        funext y; ring
      rw [hexp]
      exact (hf2.sub (hf.const_mul (2 * f x))).add (integrable_const _)
    have hpt : ∀ᵐ y ∂μ, (f x - f y) ^ 2 ≤ B := by
      filter_upwards [hsupp] with y hy
      exact sq_sub_le_mul_intervalIntegral_sq hab hderiv hf'_cont hx hy
    have hmono := integral_mono_ae hint_y (integrable_const B) hpt
    simpa [integral_const, probReal_univ] using hmono
  have hint_outer : Integrable (fun x => ∫ y, (f x - f y) ^ 2 ∂μ) μ := by
    set m : ℝ := ∫ y, f y ∂μ
    set s2 : ℝ := ∫ y, (f y) ^ 2 ∂μ
    have heq : (fun x => ∫ y, (f x - f y) ^ 2 ∂μ) =
        fun x => ((f x) ^ 2 - (2 * m) * f x) + s2 := by
      funext x
      have hexp : (fun y => (f x - f y) ^ 2) =
          fun y => ((f y) ^ 2 - (2 * f x) * f y) + (f x) ^ 2 := by
        funext y; ring
      rw [hexp]
      have h1 : Integrable (fun y => (2 * f x) * f y) μ := hf.const_mul (2 * f x)
      have h2 : Integrable (fun y => (f y) ^ 2 - (2 * f x) * f y) μ := hf2.sub h1
      rw [integral_add h2 (integrable_const ((f x) ^ 2)), integral_sub hf2 h1,
        integral_const_mul, integral_const, probReal_univ, one_smul]
      ring
    rw [heq]
    exact (hf2.sub (hf.const_mul (2 * m))).add (integrable_const s2)
  have houter := integral_mono_ae hint_outer (integrable_const B) hinner_le
  simp only [integral_const, probReal_univ, one_smul] at houter
  rw [probVariance_eq_half_double_integral μ hf hf2]
  have hhalf : (1 / 2 : ℝ) * ∫ x, (∫ y, (f x - f y) ^ 2 ∂μ) ∂μ ≤ (1 / 2 : ℝ) * B :=
    mul_le_mul_of_nonneg_left houter (by norm_num)
  simpa [B, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hhalf

-- ----------------------------------------------------------------------------
-- Uniform Probability Measure on `[a, b]` (`a < b`) and Concrete Constants
-- ----------------------------------------------------------------------------

/-- Uniform probability measure on the compact interval `[a, b]` (`a < b`). -/
noncomputable def uniformIccMeasure (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((b - a)⁻¹) • volume.restrict (Set.Icc a b)

/-- `uniformIccMeasure a b` is a probability measure whenever `a < b`. -/
lemma isProbabilityMeasure_uniformIcc {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformIccMeasure a b) := by
  constructor
  unfold uniformIccMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  have hpos : 0 < b - a := sub_pos.mpr hab
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ (ne_of_gt hpos),
    ENNReal.ofReal_one]

/-- `uniformIccMeasure a b` is supported on `Set.Icc a b`. -/
lemma uniformIccMeasure_ae_mem_Icc (a b : ℝ) :
    ∀ᵐ x ∂(uniformIccMeasure a b), x ∈ Set.Icc a b := by
  unfold uniformIccMeasure
  rw [ae_iff, Measure.smul_apply, smul_eq_mul]
  have h : (volume.restrict (Set.Icc a b)) {x | x ∉ Set.Icc a b} = 0 :=
    ae_iff.mp (ae_restrict_mem measurableSet_Icc)
  rw [h, mul_zero]

/-- Exact integration formula for `uniformIccMeasure a b`:
    `∫ x, g x ∂(uniformIccMeasure a b) = (b - a)⁻¹ * ∫ x in a..b, g x`. -/
theorem integral_uniformIccMeasure {a b : ℝ} (hab : a < b) (g : ℝ → ℝ) :
    ∫ x, g x ∂(uniformIccMeasure a b) = (b - a)⁻¹ * ∫ x in a..b, g x := by
  unfold uniformIccMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_pos.mpr hab).le),
    smul_eq_mul]
  congr 1
  rw [intervalIntegral.integral_of_le hab.le,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Any function continuous on `[a, b]` is integrable with respect to `uniformIccMeasure a b`. -/
lemma integrable_uniformIcc_of_continuousOn {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    Integrable g (uniformIccMeasure a b) := by
  unfold uniformIccMeasure
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  exact hg.integrableOn_Icc

/-- **Concrete Uniform-Interval Poincaré Inequality on `[a, b]` (`a < b`):**
    `Var_{unif[a,b]}(f) ≤ ((b - a)^2 / 2) * E_{unif[a,b]}[(f')^2]`. -/
theorem uniformIcc_poincare {a b : ℝ} (hab : a < b)
    {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc a b)) :
    letI : IsProbabilityMeasure (uniformIccMeasure a b) := isProbabilityMeasure_uniformIcc hab
    probVariance (uniformIccMeasure a b) f ≤
      ((b - a) ^ 2 / 2) * ∫ x, (f' x) ^ 2 ∂(uniformIccMeasure a b) := by
  letI : IsProbabilityMeasure (uniformIccMeasure a b) := isProbabilityMeasure_uniformIcc hab
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hf_int : Integrable f (uniformIccMeasure a b) :=
    integrable_uniformIcc_of_continuousOn hf_cont
  have hf2_int : Integrable (fun x => (f x) ^ 2) (uniformIccMeasure a b) :=
    integrable_uniformIcc_of_continuousOn (hf_cont.pow 2)
  have hbound := probVariance_le_of_support_Icc hab.le (uniformIccMeasure a b)
    (uniformIccMeasure_ae_mem_Icc a b) hderiv hf'_cont hf_int hf2_int
  rw [integral_uniformIccMeasure hab (fun x => (f' x) ^ 2)]
  have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hcoeff : ((b - a) ^ 2 / 2) * ((b - a)⁻¹ * ∫ x in a..b, (f' x) ^ 2) =
      ((b - a) / 2) * ∫ x in a..b, (f' x) ^ 2 := by
    field_simp [hne]
  rw [hcoeff]
  exact hbound

/-- **Concrete Specialization on `[-1, 1]`:** Poincaré constant `C = 2`. -/
theorem uniform_neg_one_one_poincare {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc (-1 : ℝ) 1)) :
    letI : IsProbabilityMeasure (uniformIccMeasure (-1) 1) :=
      isProbabilityMeasure_uniformIcc (by norm_num)
    probVariance (uniformIccMeasure (-1) 1) f ≤
      2 * ∫ x, (f' x) ^ 2 ∂(uniformIccMeasure (-1) 1) := by
  have h := uniformIcc_poincare (a := (-1 : ℝ)) (b := 1) (by norm_num) hderiv hf'_cont
  norm_num at h
  exact h

/-- **Concrete Specialization on `[0, π]`:** Poincaré constant `C = π^2 / 2`. -/
theorem uniform_zero_pi_poincare {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc (0 : ℝ) Real.pi)) :
    letI : IsProbabilityMeasure (uniformIccMeasure 0 Real.pi) :=
      isProbabilityMeasure_uniformIcc Real.pi_pos
    probVariance (uniformIccMeasure 0 Real.pi) f ≤
      (Real.pi ^ 2 / 2) * ∫ x, (f' x) ^ 2 ∂(uniformIccMeasure 0 Real.pi) := by
  have h := uniformIcc_poincare (a := (0 : ℝ)) (b := Real.pi) Real.pi_pos hderiv hf'_cont
  simpa using h

/-- **Weighted Interval Poincaré Inequality via Holley–Stroock:**
    For any positive measurable weight `0 < w_min ≤ w x ≤ w_max` on `ℝ`, the
    Gibbs-weighted measure on `[a, b]` with density proportional to `w` (i.e.
    potential `V x = -log (w x)`) satisfies the explicit Poincaré inequality with
    constant `(w_max / w_min) * ((b - a)^2 / 2)`. -/
theorem weightedIcc_poincare {a b w_min w_max : ℝ} (hab : a < b)
    (hw_min_pos : 0 < w_min)
    {w f f' : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (uniformIccMeasure a b))
    (hw_lo : ∀ x, w_min ≤ w x) (hw_hi : ∀ x, w x ≤ w_max)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc a b)) :
    letI : IsProbabilityMeasure (uniformIccMeasure a b) := isProbabilityMeasure_uniformIcc hab
    gibbsVariance (uniformIccMeasure a b) (fun x => -Real.log (w x)) f ≤
      ((w_max / w_min) * ((b - a) ^ 2 / 2)) *
        gibbsExpect (uniformIccMeasure a b) (fun x => -Real.log (w x)) (fun x => (f' x) ^ 2) := by
  letI : IsProbabilityMeasure (uniformIccMeasure a b) := isProbabilityMeasure_uniformIcc hab
  have hw_pos : ∀ x, 0 < w x := fun x => lt_of_lt_of_le hw_min_pos (hw_lo x)
  have hw_max_pos : 0 < w_max := lt_of_lt_of_le (hw_pos a) (hw_hi a)
  have hV_meas : AEStronglyMeasurable (fun x => -Real.log (w x)) (uniformIccMeasure a b) :=
    (Real.measurable_log.comp_aemeasurable hw_meas.aemeasurable).aestronglyMeasurable.neg
  have hV_lo : ∀ x, -Real.log w_max ≤ -Real.log (w x) := fun x =>
    neg_le_neg (Real.log_le_log (hw_pos x) (hw_hi x))
  have hV_hi : ∀ x, -Real.log (w x) ≤ -Real.log w_min := fun x =>
    neg_le_neg (Real.log_le_log hw_min_pos (hw_lo x))
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hf_int : Integrable f (uniformIccMeasure a b) :=
    integrable_uniformIcc_of_continuousOn hf_cont
  have hf2_int : Integrable (fun x => (f x) ^ 2) (uniformIccMeasure a b) :=
    integrable_uniformIcc_of_continuousOn (hf_cont.pow 2)
  have hΓ_int : Integrable (fun x => (f' x) ^ 2) (uniformIccMeasure a b) :=
    integrable_uniformIcc_of_continuousOn (hf'_cont.pow 2)
  have hC : 0 ≤ (b - a) ^ 2 / 2 := by positivity
  have hhs := holley_stroock_poincare (uniformIccMeasure a b)
    hV_meas hV_lo hV_hi hC hf_int hf2_int hΓ_int (fun _ => sq_nonneg _)
    (uniformIcc_poincare hab hderiv hf'_cont)
  have hexp_eq : Real.exp (-Real.log w_min - -Real.log w_max) = w_max / w_min := by
    have hsub : -Real.log w_min - -Real.log w_max = Real.log (w_max / w_min) := by
      rw [Real.log_div (ne_of_gt hw_max_pos) (ne_of_gt hw_min_pos)]
      ring
    rw [hsub, Real.exp_log (div_pos hw_max_pos hw_min_pos)]
  rw [hexp_eq] at hhs
  simpa [mul_comm] using hhs

-- ----------------------------------------------------------------------------
-- Concrete `SU(2)` Weyl Class-Function Measure on `[0, π]`
-- ----------------------------------------------------------------------------

/-- Concrete `Measure ℝ` realization of the `SU(2)` Weyl class-function measure
    `(2 / π) sin²(θ) dθ` on `[0, π]`. -/
noncomputable def su2WeylMeasure : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) Real.pi)).withDensity
    (fun θ => ENNReal.ofReal ((2 / Real.pi) * (Real.sin θ) ^ 2))

/-- `su2WeylMeasure` is a probability measure on `ℝ`. -/
lemma isProbabilityMeasure_su2WeylMeasure : IsProbabilityMeasure su2WeylMeasure := by
  constructor
  unfold su2WeylMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hcont : Continuous (fun θ => (2 / Real.pi) * (Real.sin θ) ^ 2) :=
    continuous_const.mul (Real.continuous_sin.pow 2)
  have hint : IntegrableOn (fun θ => (2 / Real.pi) * (Real.sin θ) ^ 2) (Set.Icc 0 Real.pi) volume :=
    hcont.continuousOn.integrableOn_Icc
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc 0 Real.pi)]
      (fun θ => (2 / Real.pi) * (Real.sin θ) ^ 2) :=
    Filter.Eventually.of_forall fun θ => mul_nonneg (by positivity) (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_const_mul, integral_sin_sq_zero_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [hpi]
  rw [h1, ENNReal.ofReal_one]

/-- `su2WeylMeasure` is supported on `[0, π]`. -/
lemma su2WeylMeasure_ae_mem_Icc : ∀ᵐ θ ∂su2WeylMeasure, θ ∈ Set.Icc (0 : ℝ) Real.pi := by
  unfold su2WeylMeasure
  exact ae_withDensity_iff (by
    exact (ENNReal.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_sin.pow 2))).measurable) |>.mpr
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ _
      exact hθ)

/-- Exact identification of `∫ f ∂su2WeylMeasure` with `SU2WeylCharacter.su2WeylAvg f`. -/
theorem integral_su2WeylMeasure_eq_su2WeylAvg (f : ℝ → ℝ) :
    ∫ θ, f θ ∂su2WeylMeasure = su2WeylAvg f := by
  unfold su2WeylMeasure su2WeylAvg
  have hmeas : Measurable (fun θ => ENNReal.ofReal ((2 / Real.pi) * (Real.sin θ) ^ 2)) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_sin.pow 2))).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hsimp : (fun θ => (ENNReal.ofReal ((2 / Real.pi) * (Real.sin θ) ^ 2)).toReal • f θ) =
      fun θ => (2 / Real.pi) * (f θ * (Real.sin θ) ^ 2) := by
    funext θ
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sq_nonneg _)), smul_eq_mul]
    ring
  rw [hsimp, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_const_mul]

/-- Universal Poincaré–Wirtinger bound for the `SU(2)` Weyl class-function measure on `[0, π]`:
    `Var_{su2Weyl}(f) ≤ (π / 2) * ∫ θ in 0..π, (f' θ)^2`. -/
theorem su2WeylMeasure_poincare_universal {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc (0 : ℝ) Real.pi)) :
    letI : IsProbabilityMeasure su2WeylMeasure := isProbabilityMeasure_su2WeylMeasure
    probVariance su2WeylMeasure f ≤ (Real.pi / 2) * ∫ θ in (0 : ℝ)..Real.pi, (f' θ) ^ 2 := by
  letI : IsProbabilityMeasure su2WeylMeasure := isProbabilityMeasure_su2WeylMeasure
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) Real.pi) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hint_of_cont : ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Icc (0 : ℝ) Real.pi) →
      Integrable g su2WeylMeasure := by
    intro g hg
    unfold su2WeylMeasure
    have hmeas : Measurable (fun θ => ENNReal.ofReal ((2 / Real.pi) * (Real.sin θ) ^ 2)) :=
      (ENNReal.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_sin.pow 2))).measurable
    rw [integrable_withDensity_iff hmeas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hcont_prod : ContinuousOn
        (fun θ => g θ * (ENNReal.ofReal ((2 / Real.pi) * (Real.sin θ) ^ 2)).toReal)
        (Set.Icc 0 Real.pi) := by
      have heq : (fun θ => g θ * (ENNReal.ofReal ((2 / Real.pi) * (Real.sin θ) ^ 2)).toReal) =
          fun θ => g θ * ((2 / Real.pi) * (Real.sin θ) ^ 2) := by
        funext θ
        rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sq_nonneg _))]
      rw [heq]
      exact hg.mul ((continuous_const.mul (Real.continuous_sin.pow 2)).continuousOn)
    exact hcont_prod.integrableOn_Icc
  have h := probVariance_le_of_support_Icc Real.pi_pos.le su2WeylMeasure
    su2WeylMeasure_ae_mem_Icc hderiv hf'_cont (hint_of_cont hf_cont)
    (hint_of_cont (hf_cont.pow 2))
  simpa using h

end SingleSiteIntervalPoincare

-- ============================================================================
-- 3. Explicit Non-Perturbative Finite-Volume Wilson Coarse-Block Poincaré & LSI
-- ============================================================================

section WilsonCoarseBlock

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite-volume Wilson coarse-block action with `P` plaquettes and coupling `β`:
    `V_B(U) = -β * ∑_{p : Fin P} trPlaq p U`. -/
def wilsonBlockAction {P : ℕ} (β : ℝ) (trPlaq : Fin P → Ω → ℝ) (U : Ω) : ℝ :=
  -β * ∑ p : Fin P, trPlaq p U

omit [MeasurableSpace Ω] in
/-- **Exact Oscillation Bounds for the Wilson Coarse-Block Action:**
    When `0 ≤ β` and each normalized plaquette trace satisfies `-1 ≤ trPlaq p U ≤ 1`,
    `-β * P ≤ V_B(U) ≤ β * P` (total oscillation `M - m = 2 * β * P`). -/
theorem wilsonBlockAction_bounds {P : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {trPlaq : Fin P → Ω → ℝ}
    (htr_lo : ∀ p U, -1 ≤ trPlaq p U) (htr_hi : ∀ p U, trPlaq p U ≤ 1) (U : Ω) :
    -(β * (P : ℝ)) ≤ wilsonBlockAction β trPlaq U ∧
      wilsonBlockAction β trPlaq U ≤ β * (P : ℝ) := by
  unfold wilsonBlockAction
  have hsum_lo : -(P : ℝ) ≤ ∑ p : Fin P, trPlaq p U := by
    calc
      -(P : ℝ) = ∑ _p : Fin P, (-1 : ℝ) := by simp
      _ ≤ ∑ p : Fin P, trPlaq p U := Finset.sum_le_sum fun p _ => htr_lo p U
  have hsum_hi : ∑ p : Fin P, trPlaq p U ≤ (P : ℝ) := by
    calc
      ∑ p : Fin P, trPlaq p U ≤ ∑ _p : Fin P, (1 : ℝ) := Finset.sum_le_sum fun p _ => htr_hi p U
      _ = (P : ℝ) := by simp
  constructor <;> nlinarith

/-- Measurability of `wilsonBlockAction` from measurability of each plaquette trace. -/
lemma wilsonBlockAction_aestronglyMeasurable (μ₀ : Measure Ω) {P : ℕ} (β : ℝ)
    {trPlaq : Fin P → Ω → ℝ}
    (hmeas : ∀ p, AEStronglyMeasurable (trPlaq p) μ₀) :
    AEStronglyMeasurable (wilsonBlockAction β trPlaq) μ₀ := by
  unfold wilsonBlockAction
  exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun p _ => hmeas p).const_mul (-β)

/-- **Non-Perturbative Finite-Volume Wilson Coarse-Block Poincaré Inequality:**
    Combining the exact Wilson oscillation bound `M - m = 2 * β * P` with
    `CoarseBlockHolleyStroock.holley_stroock_poincare`:
    if the free block measure `μ₀` satisfies PI(`C₀`), then the interacting Wilson
    Gibbs measure on block `B` satisfies PI(`C₀ * exp (2 * β * P)`). -/
theorem wilson_coarse_block_poincare (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀]
    {P : ℕ} {β C₀ : ℝ} {trPlaq : Fin P → Ω → ℝ} {f Γf : Ω → ℝ}
    (hβ : 0 ≤ β) (hC₀ : 0 ≤ C₀)
    (htr_meas : ∀ p, AEStronglyMeasurable (trPlaq p) μ₀)
    (htr_lo : ∀ p U, -1 ≤ trPlaq p U) (htr_hi : ∀ p U, trPlaq p U ≤ 1)
    (hf : Integrable f μ₀) (hf2 : Integrable (fun U => (f U) ^ 2) μ₀)
    (hΓ : Integrable Γf μ₀) (hΓ_nonneg : ∀ U, 0 ≤ Γf U)
    (hPoincare : probVariance μ₀ f ≤ C₀ * ∫ U, Γf U ∂μ₀) :
    gibbsVariance μ₀ (wilsonBlockAction β trPlaq) f ≤
      (C₀ * Real.exp (2 * β * (P : ℝ))) *
        gibbsExpect μ₀ (wilsonBlockAction β trPlaq) Γf := by
  have hV_meas := wilsonBlockAction_aestronglyMeasurable μ₀ β htr_meas
  have hV_lo : ∀ U, -(β * (P : ℝ)) ≤ wilsonBlockAction β trPlaq U :=
    fun U => (wilsonBlockAction_bounds hβ htr_lo htr_hi U).1
  have hV_hi : ∀ U, wilsonBlockAction β trPlaq U ≤ β * (P : ℝ) :=
    fun U => (wilsonBlockAction_bounds hβ htr_lo htr_hi U).2
  have hhs := holley_stroock_poincare μ₀ hV_meas hV_lo hV_hi hC₀ hf hf2 hΓ hΓ_nonneg hPoincare
  have hosc : β * (P : ℝ) - -(β * (P : ℝ)) = 2 * β * (P : ℝ) := by ring
  rwa [hosc] at hhs

/-- **Non-Perturbative Finite-Volume Wilson Coarse-Block Log-Sobolev Inequality:**
    Combining the exact Wilson oscillation bound `M - m = 2 * β * P` with
    `CoarseBlockHolleyStroock.holley_stroock_lsi`:
    if the free block measure `μ₀` satisfies LSI(`C_LSI`), then the interacting Wilson
    Gibbs measure on block `B` satisfies LSI(`C_LSI * exp (2 * β * P)`). -/
theorem wilson_coarse_block_lsi (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀]
    {P : ℕ} {β C_LSI : ℝ} {trPlaq : Fin P → Ω → ℝ} {g Γg : Ω → ℝ}
    (hβ : 0 ≤ β) (hC : 0 ≤ C_LSI)
    (htr_meas : ∀ p, AEStronglyMeasurable (trPlaq p) μ₀)
    (htr_lo : ∀ p U, -1 ≤ trPlaq p U) (htr_hi : ∀ p U, trPlaq p U ≤ 1)
    (hg_nonneg : ∀ U, 0 ≤ g U)
    (hg : Integrable g μ₀) (hglog : Integrable (fun U => g U * Real.log (g U)) μ₀)
    (hΓ : Integrable Γg μ₀) (hΓ_nonneg : ∀ U, 0 ≤ Γg U)
    (hLSI : relEntropy μ₀ g ≤ C_LSI * ∫ U, Γg U ∂μ₀) :
    gibbsRelEntropy μ₀ (wilsonBlockAction β trPlaq) g ≤
      (C_LSI * Real.exp (2 * β * (P : ℝ))) *
        gibbsExpect μ₀ (wilsonBlockAction β trPlaq) Γg := by
  have hV_meas := wilsonBlockAction_aestronglyMeasurable μ₀ β htr_meas
  have hV_lo : ∀ U, -(β * (P : ℝ)) ≤ wilsonBlockAction β trPlaq U :=
    fun U => (wilsonBlockAction_bounds hβ htr_lo htr_hi U).1
  have hV_hi : ∀ U, wilsonBlockAction β trPlaq U ≤ β * (P : ℝ) :=
    fun U => (wilsonBlockAction_bounds hβ htr_lo htr_hi U).2
  have hhs := holley_stroock_lsi μ₀ hV_meas hV_lo hV_hi hC hg_nonneg hg hglog hΓ hΓ_nonneg hLSI
  have hosc : β * (P : ℝ) - -(β * (P : ℝ)) = 2 * β * (P : ℝ) := by ring
  rwa [hosc] at hhs

/-- **End-to-End Product-Tensorized Wilson Coarse-Block Poincaré Inequality:**
    Combines two-factor dimension-independent variance tensorization
    (`product_poincare_tensorization`) directly with `wilson_coarse_block_poincare`:
    if `μ₁` satisfies PI(`C₁`) and `μ₂` satisfies PI(`C₂`), then the interacting
    Wilson Gibbs measure on `(Ω₁ × Ω₂, μ₁.prod μ₂)` with `P` plaquettes satisfies
    PI(`max C₁ C₂ * exp (2 * β * P)`). -/
theorem wilson_product_block_poincare {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {P : ℕ} {β C₁ C₂ : ℝ} {trPlaq : Fin P → Ω₁ × Ω₂ → ℝ}
    {f Γ₁ Γ₂ : Ω₁ × Ω₂ → ℝ}
    (hβ : 0 ≤ β) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (htr_meas : ∀ p, AEStronglyMeasurable (trPlaq p) (μ₁.prod μ₂))
    (htr_lo : ∀ p U, -1 ≤ trPlaq p U) (htr_hi : ∀ p U, trPlaq p U ≤ 1)
    (hf : Integrable f (μ₁.prod μ₂))
    (hf2 : Integrable (fun p => (f p) ^ 2) (μ₁.prod μ₂))
    (hΓ₁ : Integrable Γ₁ (μ₁.prod μ₂))
    (hΓ₂ : Integrable Γ₂ (μ₁.prod μ₂))
    (hΓ₁_nonneg : ∀ p, 0 ≤ Γ₁ p)
    (hΓ₂_nonneg : ∀ p, 0 ≤ Γ₂ p)
    (hPI₁ : ∀ᵐ y ∂μ₂, probVariance μ₁ (fun x => f (x, y)) ≤ C₁ * ∫ x, Γ₁ (x, y) ∂μ₁)
    (hPI₂ : ∀ᵐ x ∂μ₁, probVariance μ₂ (fun y => f (x, y)) ≤ C₂ * ∫ y, Γ₂ (x, y) ∂μ₂) :
    gibbsVariance (μ₁.prod μ₂) (wilsonBlockAction β trPlaq) f ≤
      (max C₁ C₂ * Real.exp (2 * β * (P : ℝ))) *
        gibbsExpect (μ₁.prod μ₂) (wilsonBlockAction β trPlaq) (fun p => Γ₁ p + Γ₂ p) := by
  refine wilson_coarse_block_poincare (μ₁.prod μ₂) hβ (le_trans hC₁ (le_max_left C₁ C₂))
    htr_meas htr_lo htr_hi hf hf2 (hΓ₁.add hΓ₂)
    (fun p => add_nonneg (hΓ₁_nonneg p) (hΓ₂_nonneg p)) ?_
  exact product_poincare_tensorization μ₁ μ₂ hC₁ hC₂ hf hf2 hΓ₁ hΓ₂
    hΓ₁_nonneg hΓ₂_nonneg hPI₁ hPI₂

end WilsonCoarseBlock

-- ============================================================================
-- 4. Iterated `L`-Link Free-Product Poincaré Tensorization
-- ============================================================================

section IteratedProductTensorization

/-- `L`-fold iterated product type `Ω × (Ω × ⋯ × PUnit)`. -/
def IterProd (Ω : Type*) : ℕ → Type _
  | 0 => PUnit
  | n + 1 => Ω × IterProd Ω n

instance instMeasurableSpaceIterProd (Ω : Type*) [MeasurableSpace Ω] :
    ∀ n : ℕ, MeasurableSpace (IterProd Ω n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n + 1 =>
      letI := instMeasurableSpaceIterProd Ω n
      inferInstanceAs (MeasurableSpace (Ω × IterProd Ω n))

/-- `L`-fold independent product measure on `IterProd Ω L`. -/
noncomputable def iterProdMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    (n : ℕ) → Measure (IterProd Ω n)
  | 0 => Measure.dirac PUnit.unit
  | n + 1 => μ.prod (iterProdMeasure μ n)

instance instIsProbabilityMeasureIterProd {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ n : ℕ, IsProbabilityMeasure (iterProdMeasure μ n)
  | 0 => Measure.dirac.isProbabilityMeasure
  | n + 1 =>
      letI := instIsProbabilityMeasureIterProd μ n
      Measure.prod.instIsProbabilityMeasure μ (iterProdMeasure μ n)

/-- On the 0-link trivial probability space `PUnit`, every function has zero variance. -/
lemma probVariance_iterProd_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : IterProd Ω 0 → ℝ) :
    probVariance (iterProdMeasure μ 0) f = 0 := by
  change ∫ ω : PUnit, (f ω - ∫ y : PUnit, f y ∂Measure.dirac PUnit.unit) ^ 2
      ∂Measure.dirac PUnit.unit = 0
  simp

/-- Recursive coordinate-wise single-site Poincaré hypothesis on `IterProd Ω L`:
    fixing all other coordinates, each single link `i : Fin L` satisfies the
    single-site Poincaré inequality with constant `C` and coordinate energy `Γ i`. -/
def CoordPoincare {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℝ) : (L : ℕ) → (IterProd Ω L → ℝ) → (Fin L → IterProd Ω L → ℝ) → Prop
  | 0, _, _ => True
  | n + 1, f, Γ =>
      (∀ᵐ rest ∂(iterProdMeasure μ n),
        probVariance μ (fun x => f (x, rest)) ≤ C * ∫ x, Γ 0 (x, rest) ∂μ) ∧
      (∀ᵐ x ∂μ,
        CoordPoincare μ C n (fun rest => f (x, rest)) (fun j rest => Γ j.succ (x, rest)))

/-- **Dimension-Independent `L`-Link Product Poincaré Tensorization:**
    By induction on `L`, if `μ` satisfies the coordinate-wise single-site Poincaré
    inequality with constant `C ≥ 0` (`CoordPoincare μ C L f Γ`), then the `L`-fold
    independent product measure `iterProdMeasure μ L` satisfies PI(`C`) — with the
    exact same dimension-independent constant `C` — for the total Dirichlet energy
    `∑ i : Fin L, Γ i`. -/
theorem iterProd_poincare_tensorization {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C) :
    ∀ (L : ℕ) (f : IterProd Ω L → ℝ) (Γ : Fin L → IterProd Ω L → ℝ),
      Integrable f (iterProdMeasure μ L) →
      Integrable (fun u => (f u) ^ 2) (iterProdMeasure μ L) →
      (∀ i, Integrable (Γ i) (iterProdMeasure μ L)) →
      (∀ i u, 0 ≤ Γ i u) →
      CoordPoincare μ C L f Γ →
      probVariance (iterProdMeasure μ L) f ≤
        C * ∫ u, (∑ i : Fin L, Γ i u) ∂(iterProdMeasure μ L)
  | 0, f, _, _, _, _, _, _ => by
      rw [probVariance_iterProd_zero]
      simp
  | n + 1, f, Γ, hf, hf2, hΓ, hΓ_nn, ⟨hhead, htail⟩ => by
      have hΓ_tail_ae : ∀ᵐ x ∂μ, ∀ j : Fin n,
          Integrable (fun rest => Γ j.succ (x, rest)) (iterProdMeasure μ n) :=
        Filter.eventually_all.mpr fun j => (hΓ j.succ).prod_right_ae
      have hPI_tail : ∀ᵐ x ∂μ,
          probVariance (iterProdMeasure μ n) (fun rest => f (x, rest)) ≤
            C * ∫ rest, (∑ j : Fin n, Γ j.succ (x, rest)) ∂(iterProdMeasure μ n) := by
        filter_upwards [hf.prod_right_ae, hf2.prod_right_ae, hΓ_tail_ae, htail]
          with x hx_f hx_f2 hx_Γ hx_cp
        exact iterProd_poincare_tensorization μ hC n
          (fun rest => f (x, rest)) (fun j rest => Γ j.succ (x, rest))
          hx_f hx_f2 hx_Γ (fun j rest => hΓ_nn j.succ (x, rest)) hx_cp
      have hsum_int : Integrable (fun p : Ω × IterProd Ω n => ∑ j : Fin n, Γ j.succ p)
          (μ.prod (iterProdMeasure μ n)) :=
        integrable_finsetSum Finset.univ fun j _ => hΓ j.succ
      have hsum_nn : ∀ p : Ω × IterProd Ω n, 0 ≤ ∑ j : Fin n, Γ j.succ p :=
        fun p => Finset.sum_nonneg fun j _ => hΓ_nn j.succ p
      have hprod := product_poincare_tensorization_same μ (iterProdMeasure μ n) hC
        hf hf2 (hΓ 0) hsum_int (hΓ_nn 0) hsum_nn hhead hPI_tail
      have hfin : (fun u : IterProd Ω (n + 1) => ∑ i : Fin (n + 1), Γ i u) =
          fun p : Ω × IterProd Ω n => Γ 0 p + ∑ j : Fin n, Γ j.succ p := by
        funext p
        exact Fin.sum_univ_succ fun i => Γ i p
      rw [hfin]
      exact hprod

/-- **End-to-End `L`-Link, `P`-Plaquette Wilson Coarse-Block Poincaré Inequality:**
    Combines `L`-link dimension-independent tensorization (`iterProd_poincare_tensorization`)
    with `wilson_coarse_block_poincare`: for ANY number of links `L` and plaquettes `P`,
    the interacting Wilson Gibbs measure on `IterProd Ω L` satisfies PI(`C * exp (2 * β * P)`). -/
theorem wilson_L_link_block_poincare {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L P : ℕ} {β C : ℝ}
    {trPlaq : Fin P → IterProd Ω L → ℝ}
    {f : IterProd Ω L → ℝ} {Γ : Fin L → IterProd Ω L → ℝ}
    (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (htr_meas : ∀ p, AEStronglyMeasurable (trPlaq p) (iterProdMeasure μ L))
    (htr_lo : ∀ p U, -1 ≤ trPlaq p U) (htr_hi : ∀ p U, trPlaq p U ≤ 1)
    (hf : Integrable f (iterProdMeasure μ L))
    (hf2 : Integrable (fun u => (f u) ^ 2) (iterProdMeasure μ L))
    (hΓ : ∀ i, Integrable (Γ i) (iterProdMeasure μ L))
    (hΓ_nn : ∀ i u, 0 ≤ Γ i u)
    (hcp : CoordPoincare μ C L f Γ) :
    gibbsVariance (iterProdMeasure μ L) (wilsonBlockAction β trPlaq) f ≤
      (C * Real.exp (2 * β * (P : ℝ))) *
        gibbsExpect (iterProdMeasure μ L) (wilsonBlockAction β trPlaq)
          (fun u => ∑ i : Fin L, Γ i u) := by
  refine wilson_coarse_block_poincare (iterProdMeasure μ L) hβ hC
    htr_meas htr_lo htr_hi hf hf2
    (integrable_finsetSum Finset.univ fun i _ => hΓ i)
    (fun u => Finset.sum_nonneg fun i _ => hΓ_nn i u) ?_
  exact iterProd_poincare_tensorization μ hC L f Γ hf hf2 hΓ hΓ_nn hcp

end IteratedProductTensorization

end MathIR.YM.S3PoincareTensorization
