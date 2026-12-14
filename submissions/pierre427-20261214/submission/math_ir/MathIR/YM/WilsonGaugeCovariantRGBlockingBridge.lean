/-
  MathIR/YM/WilsonGaugeCovariantRGBlockingBridge.lean
  ---------------------------------------------------
  Lean 4.32.0 + Mathlib constructive Yang-Mills RG blocking, pushforward
  measure, irrelevant-sector contraction, and continuous 1-loop/2-loop
  asymptotic-freedom dimensional-transmutation scaling bridge.

  Targets Categories C & D (Priorities D & E of `YM_CONSTRUCTIVE_DIRECTIVE.md`):

  1. Concrete Gauge-Covariant Blocking Map `B_k` & Pushforward Measure
     `μ^{(k+1)} = B_{k*} μ^{(k)}`:
     - Over any group `G` (instantiable on `SU(2)` / unit quaternions or
       `Matrix (Fin 2) (Fin 2) ℂ` unitary group), defines the fine-to-coarse
       2-link path-product blocking map
       `blockMap step1 step2 U c := U (step1 c) * U (step2 c)` and local
       lattice gauge transformations
       `fineGauge src dst g U e := g (src e) * U e * (g (dst e))⁻¹`.
     - `blockMap_gauge_covariant`: exact cancellation of the intermediate vertex
       gauge parameter `g(mid)` under ANY local fine-lattice gauge
       transformation `g : V_fine → G`.
     - `blockMap_gauge_equivariant` and `coarse_gauge_invariant_pullback`:
       exact intertwining of fine and coarse gauge actions and pullback of
       coarse gauge-invariant observables (e.g., coarse Wilson loops).
     - `measurable_blockMap`: measurability of `blockMap` on product spaces
       `(L_fine → G) → (L_coarse → G)` for any measurable group `G`.
     - `blockedMeasure B μ := Measure.map B μ`: actual Mathlib pushforward
       measure.
     - `blockedMeasure_isProbability_and_integral_pullback`:
       (a) probability preservation `IsProbabilityMeasure (blockedMeasure B μ)`,
       (b) exact expectation pullback `∫ V, F V ∂(blockedMeasure B μ) = ∫ U, F (B U) ∂μ`,
       (c) exact semigroup functoriality
           `blockedMeasure B₂ (blockedMeasure B₁ μ) = blockedMeasure (B₂ ∘ B₁) μ`.
     - `blockedMeasure_gauge_invariant`: gauge invariance of `μ` pushes forward
       to coarse gauge invariance of `blockedMeasure B μ`.

  2. Derived RG Irrelevant-Sector Contraction Recursion
     `‖R_{k+1}‖ ≤ q * ‖R_k‖ + ε_k`:
     - `rg_irrelevant_contraction_convolution`: exact geometric-convolution
       bound `R k ≤ q ^ k * R 0 + ∑ j ∈ Finset.range k, q ^ (k - 1 - j) * ε j`.
     - `rg_irrelevant_contraction_uniform_bound_general` &
       `rg_irrelevant_contraction_tendsto_zero`: scale-uniform bound
       `R k ≤ R 0 + ∑' j, ε j` and continuum vanishing `R k → 0` as `k → ∞`
       for any `0 ≤ q < 1` and `Summable ε`.
     - `rg_irrelevant_contraction_uniform_bound`: direct specialization to
       Balaban small-field + large-field errors `balabanErr C_pert C_lf c b₀ g₀Sq`
       reused from `MathIR.YM.BalabanSmallLargeFieldRGBridge`.
     - `migdal_kadanoff_pow_two_le`, `migdal_kadanoff_pow_two_tendsto_zero`, and
       `su2_wilsonCharRatio_migdal_kadanoff_tendsto_zero`: doubly-exponential
       1D-decimation / Migdal-Kadanoff character squaring contraction
       `u ^ (2 ^ k) ≤ u ^ k` and `u ^ (2 ^ k) → 0`, instantiated directly on
       `SU2WeylCharacter.wilsonCharRatio β n` for all `β : ℝ` and `n ≥ 1`.

  3. Continuous `HasDerivAt` 1-Loop & 2-Loop Asymptotic-Freedom
     Dimensional-Transmutation Scaling:
     - `Lambda1Loop b₀ a g := a⁻¹ * Real.exp (-(2 * b₀ * (g a) ^ 2)⁻¹)`.
     - `one_loop_rg_invariant_scale`: exact zero RG derivative
       `HasDerivAt (fun x => Lambda1Loop b₀ x g) 0 a` along any 1-loop
       Callan-Symanzik trajectory `a * g'(a) = b₀ * g(a)³`.
     - `logLambda2Loop`, `Lambda2Loop`, and `ymBeta1`:
       `logLambda2Loop b₀ b₁ a g := -Real.log a - (2 * b₀ * (g a) ^ 2)⁻¹ + (b₁ / (2 * b₀ ^ 2)) * Real.log ((b₀ + b₁ * (g a) ^ 2) / (g a) ^ 2)`.
     - `two_loop_log_rg_invariant_scale` & `two_loop_rg_invariant_scale`:
       exact zero RG derivative `HasDerivAt (fun x => Lambda2Loop b₀ b₁ x g) 0 a`
       along any 2-loop Callan-Symanzik trajectory
       `a * g'(a) = b₀ * g(a)³ + b₁ * g(a)⁵`, with 4D `SU(N)` specializations
       `suN_one_loop_rg_invariant_scale` and `suN_two_loop_rg_invariant_scale`
       reusing `ymBeta0 N`.

  what_it_does_not_establish:
  - Does NOT derive the effective action representation or small-field /
    large-field polymer decomposition of `blockedMeasure (blockMap step1 step2) μ`
    for the 4D `SU(2)` Wilson Gibbs measure, nor prove that the actual 4D
    irrelevant remainder `‖R_k‖` satisfies `‖R_{k+1}‖ ≤ q ‖R_k‖ + balabanErr ... k`.
  - Does NOT prove reflection positivity of `blockedMeasure` on a 4D hypercubic
    lattice or construct the continuum `SU(2)` Schwinger functions / OS Hilbert
    space.
  - Does NOT prove non-perturbatively that the physical lattice mass gap
    `m_lat(β(a))` of 4D `SU(2)` Yang-Mills tracks `a * Lambda2Loop` as `a → 0`.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.BalabanSmallLargeFieldRGBridge
import MathIR.YM.SU2WeylCharacterBridge

open Filter Topology MeasureTheory
open scoped BigOperators
open MathIR.YM.BalabanSmallLargeFieldRG
open MathIR.YM.SU2WeylCharacter

namespace MathIR.YM.WilsonGaugeCovariantRGBlocking

-- ============================================================================
-- Section 1: Concrete Gauge-Covariant Blocking Map B_k & Pushforward Measure
-- ============================================================================

/-- Local fine-lattice gauge transformation acting on link variables `U : L_fine → G`:
    `(fineGauge src dst g U) e = g (src e) * U e * (g (dst e))⁻¹`. -/
def fineGauge {V_fine L_fine G : Type*} [Group G]
    (src dst : L_fine → V_fine) (g : V_fine → G) (U : L_fine → G) : L_fine → G :=
  fun e => g (src e) * U e * (g (dst e))⁻¹

/-- Concrete fine-to-coarse 2-link path-product blocking map:
    each coarse link `c` is assigned the ordered product of two consecutive
    fine links `U (step1 c) * U (step2 c)`. -/
def blockMap {L_fine L_coarse G : Type*} [Mul G]
    (step1 step2 : L_coarse → L_fine) (U : L_fine → G) : L_coarse → G :=
  fun c => U (step1 c) * U (step2 c)

/-- **Theorem 1 (`blockMap_gauge_covariant`):**
    If each coarse link `c` traverses a contiguous 2-link path
    `src (step1 c) → mid(c) → dst (step2 c)` with `dst (step1 c) = src (step2 c)`,
    then under ANY local fine-lattice gauge transformation `g : V_fine → G`,
    the intermediate vertex gauge parameter `g (mid c)` cancels identically:
    `blockMap step1 step2 (fineGauge src dst g U) c =
      g (src (step1 c)) * blockMap step1 step2 U c * (g (dst (step2 c)))⁻¹`. -/
theorem blockMap_gauge_covariant {V_fine L_fine L_coarse G : Type*} [Group G]
    (src dst : L_fine → V_fine)
    (step1 step2 : L_coarse → L_fine)
    (hchain : ∀ c : L_coarse, dst (step1 c) = src (step2 c))
    (g : V_fine → G) (U : L_fine → G) (c : L_coarse) :
    blockMap step1 step2 (fineGauge src dst g U) c =
      g (src (step1 c)) * blockMap step1 step2 U c * (g (dst (step2 c)))⁻¹ := by
  unfold blockMap fineGauge
  rw [hchain c]
  calc
    (g (src (step1 c)) * U (step1 c) * (g (src (step2 c)))⁻¹) *
        (g (src (step2 c)) * U (step2 c) * (g (dst (step2 c)))⁻¹)
      = g (src (step1 c)) * U (step1 c) *
          ((g (src (step2 c)))⁻¹ * g (src (step2 c))) *
          U (step2 c) * (g (dst (step2 c)))⁻¹ := by
          simp only [mul_assoc]
    _ = g (src (step1 c)) * (U (step1 c) * U (step2 c)) * (g (dst (step2 c)))⁻¹ := by
          rw [inv_mul_cancel, mul_one]
          simp only [mul_assoc]

/-- Exact equivariance of `blockMap` intertwining fine and coarse lattice gauge
    transformations when coarse vertices embed into fine vertices via `embedV`. -/
theorem blockMap_gauge_equivariant {V_fine V_coarse L_fine L_coarse G : Type*} [Group G]
    (src dst : L_fine → V_fine)
    (src_c dst_c : L_coarse → V_coarse)
    (embedV : V_coarse → V_fine)
    (step1 step2 : L_coarse → L_fine)
    (hchain : ∀ c : L_coarse, dst (step1 c) = src (step2 c))
    (hsrc : ∀ c : L_coarse, src (step1 c) = embedV (src_c c))
    (hdst : ∀ c : L_coarse, dst (step2 c) = embedV (dst_c c))
    (g : V_fine → G) (U : L_fine → G) :
    blockMap step1 step2 (fineGauge src dst g U) =
      fineGauge src_c dst_c (g ∘ embedV) (blockMap step1 step2 U) := by
  funext c
  rw [blockMap_gauge_covariant src dst step1 step2 hchain g U c, hsrc c, hdst c]
  rfl

/-- Pullback of any coarse gauge-invariant observable (such as a coarse Wilson loop)
    along `blockMap` is automatically invariant under all fine-lattice gauge
    transformations. -/
theorem coarse_gauge_invariant_pullback {V_fine V_coarse L_fine L_coarse G α : Type*} [Group G]
    (src dst : L_fine → V_fine)
    (src_c dst_c : L_coarse → V_coarse)
    (embedV : V_coarse → V_fine)
    (step1 step2 : L_coarse → L_fine)
    (hchain : ∀ c : L_coarse, dst (step1 c) = src (step2 c))
    (hsrc : ∀ c : L_coarse, src (step1 c) = embedV (src_c c))
    (hdst : ∀ c : L_coarse, dst (step2 c) = embedV (dst_c c))
    (F : (L_coarse → G) → α)
    (hF_inv : ∀ (g_c : V_coarse → G) (V : L_coarse → G),
      F (fineGauge src_c dst_c g_c V) = F V)
    (g : V_fine → G) (U : L_fine → G) :
    F (blockMap step1 step2 (fineGauge src dst g U)) = F (blockMap step1 step2 U) := by
  rw [blockMap_gauge_equivariant src dst src_c dst_c embedV step1 step2 hchain hsrc hdst g U]
  exact hF_inv (g ∘ embedV) (blockMap step1 step2 U)

/-- Measurability of the concrete 2-link blocking map `blockMap` on product
    configuration spaces `(L_fine → G) → (L_coarse → G)` for any measurable group `G`. -/
theorem measurable_blockMap {L_fine L_coarse G : Type*}
    [Mul G] [MeasurableSpace G] [MeasurableMul₂ G]
    (step1 step2 : L_coarse → L_fine) :
    Measurable (blockMap step1 step2 : (L_fine → G) → (L_coarse → G)) := by
  unfold blockMap
  exact measurable_pi_lambda _ fun c =>
    (measurable_pi_apply (step1 c)).mul (measurable_pi_apply (step2 c))

/-- Concrete pushforward (blocked) measure `μ^{(k+1)} = B_{k*} μ^{(k)}`
    constructed directly via Mathlib `Measure.map`. -/
noncomputable def blockedMeasure {Ω_fine Ω_coarse : Type*}
    [MeasurableSpace Ω_fine] [MeasurableSpace Ω_coarse]
    (B : Ω_fine → Ω_coarse) (μ : Measure Ω_fine) : Measure Ω_coarse :=
  Measure.map B μ

/-- Pushing forward a probability measure along a measurable blocking map yields
    a probability measure. -/
theorem blockedMeasure_isProbability {Ω_fine Ω_coarse : Type*}
    [MeasurableSpace Ω_fine] [MeasurableSpace Ω_coarse]
    {B : Ω_fine → Ω_coarse} (hB : Measurable B)
    (μ : Measure Ω_fine) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (blockedMeasure B μ) :=
  Measure.isProbabilityMeasure_map hB.aemeasurable

/-- Exact expectation preservation (change of variables) for any measurable
    coarse observable `F : Ω_coarse → ℝ`. -/
theorem blockedMeasure_integral_pullback {Ω_fine Ω_coarse : Type*}
    [MeasurableSpace Ω_fine] [MeasurableSpace Ω_coarse]
    {B : Ω_fine → Ω_coarse} (hB : Measurable B)
    (μ : Measure Ω_fine) {F : Ω_coarse → ℝ} (hF : Measurable F) :
    ∫ V, F V ∂(blockedMeasure B μ) = ∫ U, F (B U) ∂μ :=
  MeasureTheory.integral_map hB.aemeasurable hF.aestronglyMeasurable

/-- Exact semigroup functoriality of RG blocking pushforwards:
    `B₂* (B₁* μ) = (B₂ ∘ B₁)* μ`. -/
theorem blockedMeasure_comp {Ω₁ Ω₂ Ω₃ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    {B₁ : Ω₁ → Ω₂} {B₂ : Ω₂ → Ω₃}
    (hB₁ : Measurable B₁) (hB₂ : Measurable B₂) (μ : Measure Ω₁) :
    blockedMeasure B₂ (blockedMeasure B₁ μ) = blockedMeasure (B₂ ∘ B₁) μ :=
  Measure.map_map hB₂ hB₁

/-- **Theorem 2 (`blockedMeasure_isProbability_and_integral_pullback`):**
    Combined pushforward measure theorem establishing:
    (a) `IsProbabilityMeasure (blockedMeasure B₁ μ)`,
    (b) exact expectation pullback for every measurable coarse observable `F`,
    (c) exact semigroup functoriality under composition of blocking maps. -/
theorem blockedMeasure_isProbability_and_integral_pullback
    {Ω₁ Ω₂ Ω₃ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    {B₁ : Ω₁ → Ω₂} {B₂ : Ω₂ → Ω₃}
    (hB₁ : Measurable B₁) (hB₂ : Measurable B₂)
    (μ : Measure Ω₁) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (blockedMeasure B₁ μ) ∧
    (∀ (F : Ω₂ → ℝ), Measurable F →
      ∫ V, F V ∂(blockedMeasure B₁ μ) = ∫ U, F (B₁ U) ∂μ) ∧
    blockedMeasure B₂ (blockedMeasure B₁ μ) = blockedMeasure (B₂ ∘ B₁) μ :=
  ⟨blockedMeasure_isProbability hB₁ μ,
   fun _ hF => blockedMeasure_integral_pullback hB₁ μ hF,
   blockedMeasure_comp hB₁ hB₂ μ⟩

/-- Gauge invariance of the pushforward blocked measure: if `μ` is invariant under
    a measurable fine gauge action `T_fine` and `B` intertwines `T_fine` with a
    measurable coarse gauge action `T_coarse` (`B ∘ T_fine = T_coarse ∘ B`), then
    `blockedMeasure B μ` is invariant under `T_coarse`. -/
theorem blockedMeasure_gauge_invariant {Ω_fine Ω_coarse : Type*}
    [MeasurableSpace Ω_fine] [MeasurableSpace Ω_coarse]
    {B : Ω_fine → Ω_coarse} {T_fine : Ω_fine → Ω_fine} {T_coarse : Ω_coarse → Ω_coarse}
    (hB : Measurable B) (hTf : Measurable T_fine) (hTc : Measurable T_coarse)
    (hequiv : B ∘ T_fine = T_coarse ∘ B)
    (μ : Measure Ω_fine) (hμ_inv : Measure.map T_fine μ = μ) :
    Measure.map T_coarse (blockedMeasure B μ) = blockedMeasure B μ := by
  unfold blockedMeasure
  rw [Measure.map_map hTc hB, ← hequiv, ← Measure.map_map hB hTf, hμ_inv]

-- ============================================================================
-- Section 2: Derived RG Irrelevant-Sector Contraction Recursion
-- ============================================================================

/-- Exact geometric-convolution unrolling of the RG irrelevant-sector recursion
    `R (k + 1) ≤ q * R k + ε k` (`q ≥ 0`). -/
theorem rg_irrelevant_contraction_convolution (R ε : ℕ → ℝ) {q : ℝ} (hq0 : 0 ≤ q)
    (hrec : ∀ k : ℕ, R (k + 1) ≤ q * R k + ε k) :
    ∀ k : ℕ, R k ≤ q ^ k * R 0 + ∑ j ∈ Finset.range k, q ^ (k - 1 - j) * ε j := by
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h1 : R (k + 1) ≤ q * (q ^ k * R 0 + ∑ j ∈ Finset.range k, q ^ (k - 1 - j) * ε j) + ε k := by
      have hmul := mul_le_mul_of_nonneg_left ih hq0
      linarith [hrec k]
    have hsum_eq :
        q * (∑ j ∈ Finset.range k, q ^ (k - 1 - j) * ε j) + ε k =
          ∑ j ∈ Finset.range (k + 1), q ^ (k - j) * ε j := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hexp : k - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    calc
      R (k + 1)
        ≤ q * (q ^ k * R 0 + ∑ j ∈ Finset.range k, q ^ (k - 1 - j) * ε j) + ε k := h1
      _ = q ^ (k + 1) * R 0 + (q * (∑ j ∈ Finset.range k, q ^ (k - 1 - j) * ε j) + ε k) := by
          rw [pow_succ']
          ring
      _ = q ^ (k + 1) * R 0 + ∑ j ∈ Finset.range (k + 1), q ^ (k - j) * ε j := by
          rw [hsum_eq]
      _ = q ^ (k + 1) * R 0 + ∑ j ∈ Finset.range (k + 1), q ^ ((k + 1) - 1 - j) * ε j := by
          simp

/-- Scale-uniform bound for any contracting irrelevant-sector recursion
    `R (k + 1) ≤ q * R k + ε k` with `0 ≤ q < 1` and `Summable ε`. -/
theorem rg_irrelevant_contraction_uniform_bound_general (R ε : ℕ → ℝ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hR0 : 0 ≤ R 0) (hε_nn : ∀ k : ℕ, 0 ≤ ε k) (hsum : Summable ε)
    (hrec : ∀ k : ℕ, R (k + 1) ≤ q * R k + ε k) :
    ∀ k : ℕ, R k ≤ R 0 + ∑' j, ε j := by
  intro k
  have hconv := rg_irrelevant_contraction_convolution R ε hq0 hrec k
  have hq_pow_le : q ^ k ≤ 1 := pow_le_one₀ hq0 (le_of_lt hq1)
  have h1 : q ^ k * R 0 ≤ R 0 := by
    calc
      q ^ k * R 0 ≤ 1 * R 0 := mul_le_mul_of_nonneg_right hq_pow_le hR0
      _ = R 0 := one_mul _
  have h2 : ∑ j ∈ Finset.range k, q ^ (k - 1 - j) * ε j ≤ ∑ j ∈ Finset.range k, ε j := by
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      q ^ (k - 1 - j) * ε j ≤ 1 * ε j :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 (le_of_lt hq1)) (hε_nn j)
      _ = ε j := one_mul _
  have h3 : ∑ j ∈ Finset.range k, ε j ≤ ∑' j, ε j :=
    hsum.sum_le_tsum (Finset.range k) (fun j _ => hε_nn j)
  linarith

/-- Continuum vanishing of the irrelevant RG remainder:
    if `0 ≤ R k`, `0 ≤ q < 1`, `0 ≤ ε k`, `Summable ε`, and
    `R (k + 1) ≤ q * R k + ε k`, then `R k → 0` as `k → ∞`. -/
theorem rg_irrelevant_contraction_tendsto_zero (R ε : ℕ → ℝ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hR_nn : ∀ k : ℕ, 0 ≤ R k) (hε_nn : ∀ k : ℕ, 0 ≤ ε k) (hsum : Summable ε)
    (hrec : ∀ k : ℕ, R (k + 1) ≤ q * R k + ε k) :
    Tendsto R atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set S : ℝ := ∑' j, ε j
  have hS_nn : 0 ≤ S := tsum_nonneg hε_nn
  -- Choose M so that the tail `S - ∑_{j < M} ε j < δ / 3`
  have hpartial : Tendsto (fun M : ℕ => ∑ j ∈ Finset.range M, ε j) atTop (𝓝 S) :=
    hsum.hasSum.tendsto_sum_nat
  have htail_ev : ∀ᶠ M in atTop, S - ∑ j ∈ Finset.range M, ε j < δ / 3 := by
    have hlt : S - δ / 3 < S := by linarith
    filter_upwards [hpartial.eventually (lt_mem_nhds hlt)] with M hM
    linarith
  rcases Filter.eventually_atTop.mp htail_ev with ⟨M, hM_tail⟩
  have hM_bound : S - ∑ j ∈ Finset.range M, ε j < δ / 3 := hM_tail M le_rfl
  -- Choose K₁ so that `q ^ k * R 0 < δ / 3` for all `k ≥ K₁`
  have hpow0 : Tendsto (fun k : ℕ => q ^ k * R 0) atTop (𝓝 0) := by
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (R 0)
  rcases Filter.eventually_atTop.mp
      (hpow0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 3))) with ⟨K₁, hK₁⟩
  -- Choose K₂ so that `q ^ n * S < δ / 3` for all `n ≥ K₂`
  have hpowS : Tendsto (fun n : ℕ => q ^ n * S) atTop (𝓝 0) := by
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const S
  rcases Filter.eventually_atTop.mp
      (hpowS.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 3))) with ⟨K₂, hK₂⟩
  refine ⟨max K₁ (M + K₂), fun k hk => ?_⟩
  have hkK₁ : K₁ ≤ k := le_trans (le_max_left _ _) hk
  have hkMK₂ : M + K₂ ≤ k := le_trans (le_max_right _ _) hk
  have hkM : M ≤ k := le_trans (Nat.le_add_right M K₂) hkMK₂
  have hconv := rg_irrelevant_contraction_convolution R ε hq0 hrec k
  -- Split `Finset.range k` into `Finset.range M` and `Finset.Ico M k`
  have hsplit :
      ∑ j ∈ Finset.range k, q ^ (k - 1 - j) * ε j =
        (∑ j ∈ Finset.range M, q ^ (k - 1 - j) * ε j) +
        (∑ j ∈ Finset.Ico M k, q ^ (k - 1 - j) * ε j) := by
    have hunion : Finset.range k = Finset.range M ∪ Finset.Ico M k := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range M) (Finset.Ico M k) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range] at hj1
      simp only [Finset.mem_Ico] at hj2
      omega
    rw [hunion, Finset.sum_union hdisj]
  -- Bound the head `j < M`: `k - 1 - j ≥ k - M`, so `q ^ (k - 1 - j) ≤ q ^ (k - M)`
  have hhead : ∑ j ∈ Finset.range M, q ^ (k - 1 - j) * ε j ≤ q ^ (k - M) * S := by
    have hstep1 :
        ∑ j ∈ Finset.range M, q ^ (k - 1 - j) * ε j ≤
          ∑ j ∈ Finset.range M, q ^ (k - M) * ε j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjM : j < M := Finset.mem_range.mp hj
      have hexp : k - M ≤ k - 1 - j := by omega
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 (le_of_lt hq1) hexp) (hε_nn j)
    have hstep2 : ∑ j ∈ Finset.range M, q ^ (k - M) * ε j = q ^ (k - M) * ∑ j ∈ Finset.range M, ε j :=
      (Finset.mul_sum _ _ _).symm
    have hstep3 : q ^ (k - M) * ∑ j ∈ Finset.range M, ε j ≤ q ^ (k - M) * S :=
      mul_le_mul_of_nonneg_left
        (hsum.sum_le_tsum (Finset.range M) (fun j _ => hε_nn j))
        (pow_nonneg hq0 _)
    linarith
  -- Bound the tail `M ≤ j < k`: `q ^ (k - 1 - j) ≤ 1`, sum bounded by `S - ∑_{j < M} ε j`
  have htail : ∑ j ∈ Finset.Ico M k, q ^ (k - 1 - j) * ε j ≤ S - ∑ j ∈ Finset.range M, ε j := by
    have hstep1 : ∑ j ∈ Finset.Ico M k, q ^ (k - 1 - j) * ε j ≤ ∑ j ∈ Finset.Ico M k, ε j := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc
        q ^ (k - 1 - j) * ε j ≤ 1 * ε j :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 (le_of_lt hq1)) (hε_nn j)
        _ = ε j := one_mul _
    have hIco_eq :
        (∑ j ∈ Finset.range M, ε j) + (∑ j ∈ Finset.Ico M k, ε j) =
          ∑ j ∈ Finset.range k, ε j := by
      have hunion : Finset.range k = Finset.range M ∪ Finset.Ico M k := by
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range M) (Finset.Ico M k) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_range] at hj1
        simp only [Finset.mem_Ico] at hj2
        omega
      rw [hunion, Finset.sum_union hdisj]
    have hle_S : ∑ j ∈ Finset.range k, ε j ≤ S :=
      hsum.sum_le_tsum (Finset.range k) (fun j _ => hε_nn j)
    linarith
  have hterm1 : q ^ k * R 0 < δ / 3 := hK₁ k hkK₁
  have hterm2 : q ^ (k - M) * S < δ / 3 := hK₂ (k - M) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hR_nn k)]
  linarith

/-- **Theorem 3 (`rg_irrelevant_contraction_uniform_bound`):**
    For any nonnegative RG irrelevant-sector norm sequence `R : ℕ → ℝ`
    satisfying `R (k + 1) ≤ q * R k + ε k` with contraction factor `0 ≤ q < 1`
    and Balaban small-field + large-field error envelope
    `0 ≤ ε k ≤ balabanErr C_pert C_lf c b₀ g₀Sq k`:
    (a) Exact geometric-convolution bound at every scale `k`,
    (b) Scale-uniform bound `R k ≤ R 0 + ∑' j, balabanErr C_pert C_lf c b₀ g₀Sq j`,
    (c) Continuum vanishing `Tendsto R atTop (𝓝 0)`. -/
theorem rg_irrelevant_contraction_uniform_bound
    {C_pert C_lf c b₀ g₀Sq q : ℝ}
    (hc : 0 < c) (hb : 0 < b₀) (hg : 0 < g₀Sq)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (R ε : ℕ → ℝ)
    (hR_nn : ∀ k : ℕ, 0 ≤ R k)
    (hε_nn : ∀ k : ℕ, 0 ≤ ε k)
    (hε_le : ∀ k : ℕ, ε k ≤ balabanErr C_pert C_lf c b₀ g₀Sq k)
    (hrec : ∀ k : ℕ, R (k + 1) ≤ q * R k + ε k) :
    (∀ k : ℕ, R k ≤ q ^ k * R 0 + ∑ j ∈ Finset.range k, q ^ (k - 1 - j) * ε j) ∧
    (∀ k : ℕ, R k ≤ R 0 + ∑' j, balabanErr C_pert C_lf c b₀ g₀Sq j) ∧
    Tendsto R atTop (𝓝 0) := by
  have hsum_bal : Summable (balabanErr C_pert C_lf c b₀ g₀Sq) :=
    summable_balabanErr hc hb hg
  have hsum_ε : Summable ε :=
    Summable.of_nonneg_of_le hε_nn hε_le hsum_bal
  refine ⟨rg_irrelevant_contraction_convolution R ε hq0 hrec, ?_, ?_⟩
  · intro k
    have hunif := rg_irrelevant_contraction_uniform_bound_general R ε hq0 hq1 (hR_nn 0) hε_nn hsum_ε hrec k
    have htsum_le : (∑' j, ε j) ≤ ∑' j, balabanErr C_pert C_lf c b₀ g₀Sq j :=
      hsum_ε.tsum_le_tsum hε_le hsum_bal
    linarith
  · exact rg_irrelevant_contraction_tendsto_zero R ε hq0 hq1 hR_nn hε_nn hsum_ε hrec

/-- **Migdal-Kadanoff / 1D-Decimation Character Squaring Contraction (Bound):**
    For `0 ≤ u < 1`, iterated character squaring `u ↦ u²` satisfies
    `u ^ (2 ^ k) ≤ u ^ k` for every blocking scale `k : ℕ`. -/
theorem migdal_kadanoff_pow_two_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (k : ℕ) :
    u ^ (2 ^ k) ≤ u ^ k :=
  pow_le_pow_of_le_one hu0 (le_of_lt hu1) (le_of_lt (Nat.lt_two_pow_self))

/-- **Migdal-Kadanoff / 1D-Decimation Character Squaring Contraction (Limit):**
    For `0 ≤ u < 1`, `u ^ (2 ^ k) → 0` doubly-exponentially as `k → ∞`. -/
theorem migdal_kadanoff_pow_two_tendsto_zero {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Tendsto (fun k : ℕ => u ^ (2 ^ k)) atTop (𝓝 0) :=
  squeeze_zero (fun k => pow_nonneg hu0 (2 ^ k))
    (fun k => migdal_kadanoff_pow_two_le hu0 hu1 k)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hu0 hu1)

/-- Direct `SU(2)` instantiation of Migdal-Kadanoff character squaring on the
    analytic Wilson character ratio `wilsonCharRatio β n` (`n ≥ 1`, any `β : ℝ`),
    reusing `SU2WeylCharacter.abs_wilsonCharRatio_lt_one`. -/
theorem su2_wilsonCharRatio_migdal_kadanoff_tendsto_zero (β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∀ k : ℕ, |wilsonCharRatio β n| ^ (2 ^ k) ≤ |wilsonCharRatio β n| ^ k) ∧
    Tendsto (fun k : ℕ => |wilsonCharRatio β n| ^ (2 ^ k)) atTop (𝓝 0) :=
  ⟨fun k => migdal_kadanoff_pow_two_le (abs_nonneg _) (abs_wilsonCharRatio_lt_one β hn) k,
   migdal_kadanoff_pow_two_tendsto_zero (abs_nonneg _) (abs_wilsonCharRatio_lt_one β hn)⟩

-- ============================================================================
-- Section 3: Continuous HasDerivAt 1-Loop & 2-Loop Asymptotic-Freedom Scaling
-- ============================================================================

/-- Exact 2-loop 4D `SU(N)` Yang-Mills beta-function coefficient
    `b₁ = 34 N² / (3 (16 π²)²)`. -/
noncomputable def ymBeta1 (N : ℕ) : ℝ :=
  (34 * (N : ℝ) ^ 2) / (3 * (16 * Real.pi ^ 2) ^ 2)

/-- For all `N ≥ 1`, `ymBeta1 N > 0`. -/
theorem ymBeta1_pos {N : ℕ} (hN : 1 ≤ N) : 0 < ymBeta1 N := by
  unfold ymBeta1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  positivity

/-- 1-loop dimensional-transmutation mass scale:
    `Λ₁(a, g(a)) = a⁻¹ * exp(-1 / (2 b₀ g(a)²))`. -/
noncomputable def Lambda1Loop (b₀ a : ℝ) (g : ℝ → ℝ) : ℝ :=
  a⁻¹ * Real.exp (-(2 * b₀ * (g a) ^ 2)⁻¹)

/-- **Theorem 4 (`one_loop_rg_invariant_scale`):**
    Along any continuous 1-loop Callan-Symanzik trajectory satisfying
    `a * g'(a) = b₀ * g(a)³` (`HasDerivAt g (b₀ * (g a) ^ 3 / a) a`),
    the dimensional-transmutation scale `Lambda1Loop b₀ a g` has EXACT ZERO
    RG derivative: `HasDerivAt (fun x => Lambda1Loop b₀ x g) 0 a`. -/
theorem one_loop_rg_invariant_scale {b₀ a : ℝ} {g : ℝ → ℝ}
    (hb₀ : 0 < b₀) (ha : 0 < a) (hg_pos : 0 < g a)
    (hg_deriv : HasDerivAt g (b₀ * (g a) ^ 3 / a) a) :
    HasDerivAt (fun x => Lambda1Loop b₀ x g) 0 a := by
  unfold Lambda1Loop
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb₀_ne : b₀ ≠ 0 := ne_of_gt hb₀
  have hg_ne : g a ≠ 0 := ne_of_gt hg_pos
  have hden_ne : 2 * b₀ * (g a) ^ 2 ≠ 0 := by positivity
  -- Derivative of `x ↦ x⁻¹`
  have hinv_a : HasDerivAt (fun x : ℝ => x⁻¹) (-(a ^ 2)⁻¹) a :=
    hasDerivAt_inv ha_ne
  -- Derivative of `x ↦ 2 * b₀ * (g x) ^ 2`
  have hsq : HasDerivAt (fun x => (g x) ^ 2)
      ((2 : ℕ) * (g a) ^ (2 - 1) * (b₀ * (g a) ^ 3 / a)) a :=
    hg_deriv.pow 2
  have hden : HasDerivAt (fun x => 2 * b₀ * (g x) ^ 2)
      (2 * b₀ * ((2 : ℕ) * (g a) ^ (2 - 1) * (b₀ * (g a) ^ 3 / a))) a :=
    hsq.const_mul (2 * b₀)
  -- Derivative of `x ↦ -(2 * b₀ * (g x) ^ 2)⁻¹`
  have harg : HasDerivAt (fun x => -(2 * b₀ * (g x) ^ 2)⁻¹)
      (-(-(2 * b₀ * ((2 : ℕ) * (g a) ^ (2 - 1) * (b₀ * (g a) ^ 3 / a))) /
        (2 * b₀ * (g a) ^ 2) ^ 2)) a :=
    (hden.inv hden_ne).neg
  have harg_val :
      -(-(2 * b₀ * ((2 : ℕ) * (g a) ^ (2 - 1) * (b₀ * (g a) ^ 3 / a))) /
        (2 * b₀ * (g a) ^ 2) ^ 2) = a⁻¹ := by
    norm_num
    field_simp [ha_ne, hb₀_ne, hg_ne]
  rw [harg_val] at harg
  -- Derivative of `x ↦ exp (-(2 * b₀ * (g x) ^ 2)⁻¹)`
  have hexp : HasDerivAt (fun x => Real.exp (-(2 * b₀ * (g x) ^ 2)⁻¹))
      (Real.exp (-(2 * b₀ * (g a) ^ 2)⁻¹) * a⁻¹) a :=
    harg.exp
  -- Product rule
  have hprod := hinv_a.mul hexp
  have hzero :
      -(a ^ 2)⁻¹ * Real.exp (-(2 * b₀ * (g a) ^ 2)⁻¹) +
        a⁻¹ * (Real.exp (-(2 * b₀ * (g a) ^ 2)⁻¹) * a⁻¹) = 0 := by
    field_simp [ha_ne]
    ring
  rwa [hzero] at hprod

/-- Logarithm of the exact 2-loop dimensional-transmutation mass scale:
    `log Λ₂(a, g(a)) = -log a - 1 / (2 b₀ g(a)²) + (b₁ / (2 b₀²)) log((b₀ + b₁ g(a)²) / g(a)²)`. -/
noncomputable def logLambda2Loop (b₀ b₁ a : ℝ) (g : ℝ → ℝ) : ℝ :=
  -Real.log a - (2 * b₀ * (g a) ^ 2)⁻¹ +
    (b₁ / (2 * b₀ ^ 2)) * Real.log ((b₀ + b₁ * (g a) ^ 2) / (g a) ^ 2)

/-- Exact 2-loop dimensional-transmutation mass scale:
    `Λ₂(a, g(a)) = exp(logLambda2Loop b₀ b₁ a g)`. -/
noncomputable def Lambda2Loop (b₀ b₁ a : ℝ) (g : ℝ → ℝ) : ℝ :=
  Real.exp (logLambda2Loop b₀ b₁ a g)

/-- Strict positivity of `Lambda2Loop` everywhere. -/
theorem Lambda2Loop_pos (b₀ b₁ a : ℝ) (g : ℝ → ℝ) :
    0 < Lambda2Loop b₀ b₁ a g :=
  Real.exp_pos _

/-- Consistency check: at `b₁ = 0`, `Lambda2Loop b₀ 0 a g` reduces identically
    to `Lambda1Loop b₀ a g` for `a > 0`. -/
theorem Lambda2Loop_zero_eq_Lambda1Loop {b₀ a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) :
    Lambda2Loop b₀ 0 a g = Lambda1Loop b₀ a g := by
  unfold Lambda2Loop logLambda2Loop Lambda1Loop
  simp only [zero_div, zero_mul, add_zero, sub_eq_add_neg]
  rw [Real.exp_add, Real.exp_neg, Real.exp_log ha]

/-- Exact zero RG derivative of `logLambda2Loop` along any continuous 2-loop
    Callan-Symanzik trajectory `a * g'(a) = b₀ * g(a)³ + b₁ * g(a)⁵`. -/
theorem two_loop_log_rg_invariant_scale {b₀ b₁ a : ℝ} {g : ℝ → ℝ}
    (hb₀ : 0 < b₀) (hcomb : 0 < b₀ + b₁ * (g a) ^ 2)
    (ha : 0 < a) (hg_pos : 0 < g a)
    (hg_deriv : HasDerivAt g ((b₀ * (g a) ^ 3 + b₁ * (g a) ^ 5) / a) a) :
    HasDerivAt (fun x => logLambda2Loop b₀ b₁ x g) 0 a := by
  unfold logLambda2Loop
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb₀_ne : b₀ ≠ 0 := ne_of_gt hb₀
  have hg_ne : g a ≠ 0 := ne_of_gt hg_pos
  have hgsq_ne : (g a) ^ 2 ≠ 0 := pow_ne_zero 2 hg_ne
  have hcomb_ne : b₀ + b₁ * (g a) ^ 2 ≠ 0 := ne_of_gt hcomb
  have hden_ne : 2 * b₀ * (g a) ^ 2 ≠ 0 := by positivity
  have hquot_ne : (b₀ + b₁ * (g a) ^ 2) / (g a) ^ 2 ≠ 0 := div_ne_zero hcomb_ne hgsq_ne
  -- Term 1: `x ↦ -Real.log x`
  have hterm1 : HasDerivAt (fun x : ℝ => -Real.log x) (-a⁻¹) a :=
    (Real.hasDerivAt_log ha_ne).neg
  -- Derivative of `u(x) = (g x) ^ 2`
  have hu : HasDerivAt (fun x => (g x) ^ 2)
      ((2 : ℕ) * (g a) ^ (2 - 1) * ((b₀ * (g a) ^ 3 + b₁ * (g a) ^ 5) / a)) a :=
    hg_deriv.pow 2
  set u' : ℝ := (2 : ℕ) * (g a) ^ (2 - 1) * ((b₀ * (g a) ^ 3 + b₁ * (g a) ^ 5) / a) with hu'_def
  -- Term 2: `x ↦ (2 * b₀ * (g x) ^ 2)⁻¹`
  have hden : HasDerivAt (fun x => 2 * b₀ * (g x) ^ 2) (2 * b₀ * u') a :=
    hu.const_mul (2 * b₀)
  have hterm2 : HasDerivAt (fun x => (2 * b₀ * (g x) ^ 2)⁻¹)
      (-(2 * b₀ * u') / (2 * b₀ * (g a) ^ 2) ^ 2) a :=
    hden.inv hden_ne
  -- Term 3: `x ↦ (b₁ / (2 * b₀ ^ 2)) * Real.log ((b₀ + b₁ * (g x) ^ 2) / (g x) ^ 2)`
  have hnum : HasDerivAt (fun x => b₀ + b₁ * (g x) ^ 2) (b₁ * u') a :=
    (hu.const_mul b₁).const_add b₀
  have hquot : HasDerivAt (fun x => (b₀ + b₁ * (g x) ^ 2) / (g x) ^ 2)
      ((b₁ * u' * (g a) ^ 2 - (b₀ + b₁ * (g a) ^ 2) * u') / ((g a) ^ 2) ^ 2) a :=
    hnum.div hu hgsq_ne
  have hlog_quot : HasDerivAt (fun x => Real.log ((b₀ + b₁ * (g x) ^ 2) / (g x) ^ 2))
      (((b₁ * u' * (g a) ^ 2 - (b₀ + b₁ * (g a) ^ 2) * u') / ((g a) ^ 2) ^ 2) /
        ((b₀ + b₁ * (g a) ^ 2) / (g a) ^ 2)) a :=
    hquot.log hquot_ne
  have hterm3 : HasDerivAt
      (fun x => (b₁ / (2 * b₀ ^ 2)) * Real.log ((b₀ + b₁ * (g x) ^ 2) / (g x) ^ 2))
      ((b₁ / (2 * b₀ ^ 2)) *
        (((b₁ * u' * (g a) ^ 2 - (b₀ + b₁ * (g a) ^ 2) * u') / ((g a) ^ 2) ^ 2) /
          ((b₀ + b₁ * (g a) ^ 2) / (g a) ^ 2))) a :=
    hlog_quot.const_mul (b₁ / (2 * b₀ ^ 2))
  -- Combine all 3 terms and verify exact cancellation to 0
  have htotal := (hterm1.sub hterm2).add hterm3
  have hzero :
      -a⁻¹ - -(2 * b₀ * u') / (2 * b₀ * (g a) ^ 2) ^ 2 +
        (b₁ / (2 * b₀ ^ 2)) *
          (((b₁ * u' * (g a) ^ 2 - (b₀ + b₁ * (g a) ^ 2) * u') / ((g a) ^ 2) ^ 2) /
            ((b₀ + b₁ * (g a) ^ 2) / (g a) ^ 2)) = 0 := by
    rw [hu'_def]
    have hcomb_ne' : b₀ + (g a) ^ 2 * b₁ ≠ 0 := by nlinarith
    norm_num
    field_simp [ha_ne, hb₀_ne, hg_ne, hcomb_ne, hcomb_ne']
    ring
  rwa [hzero] at htotal

/-- **Theorem 5 (`two_loop_rg_invariant_scale`):**
    Along any continuous 2-loop Callan-Symanzik trajectory satisfying
    `a * g'(a) = b₀ * g(a)³ + b₁ * g(a)⁵` (`b₀ > 0`, `b₁ ≥ 0`, `a > 0`, `g a > 0`),
    the 2-loop dimensional-transmutation mass scale `Lambda2Loop b₀ b₁ a g` has
    EXACT ZERO RG derivative: `HasDerivAt (fun x => Lambda2Loop b₀ b₁ x g) 0 a`. -/
theorem two_loop_rg_invariant_scale {b₀ b₁ a : ℝ} {g : ℝ → ℝ}
    (hb₀ : 0 < b₀) (hb₁ : 0 ≤ b₁) (ha : 0 < a) (hg_pos : 0 < g a)
    (hg_deriv : HasDerivAt g ((b₀ * (g a) ^ 3 + b₁ * (g a) ^ 5) / a) a) :
    HasDerivAt (fun x => Lambda2Loop b₀ b₁ x g) 0 a := by
  unfold Lambda2Loop
  have hcomb : 0 < b₀ + b₁ * (g a) ^ 2 := by
    have hnn : 0 ≤ b₁ * (g a) ^ 2 := mul_nonneg hb₁ (sq_nonneg _)
    linarith
  have hlog := two_loop_log_rg_invariant_scale hb₀ hcomb ha hg_pos hg_deriv
  simpa [mul_zero] using hlog.exp

/-- 4D `SU(N)` (`N ≥ 1`) specialization of 1-loop RG invariance of `Lambda1Loop`
    using `b₀ = ymBeta0 N = 11 N / (48 π²)`. -/
theorem suN_one_loop_rg_invariant_scale {N : ℕ} (hN : 1 ≤ N) {a : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hg_pos : 0 < g a)
    (hg_deriv : HasDerivAt g (ymBeta0 N * (g a) ^ 3 / a) a) :
    HasDerivAt (fun x => Lambda1Loop (ymBeta0 N) x g) 0 a :=
  one_loop_rg_invariant_scale (ymBeta0_pos hN) ha hg_pos hg_deriv

/-- 4D `SU(N)` (`N ≥ 1`) specialization of 2-loop RG invariance of `Lambda2Loop`
    using `b₀ = ymBeta0 N = 11 N / (48 π²)` and `b₁ = ymBeta1 N = 34 N² / (3 (16 π²)²)`. -/
theorem suN_two_loop_rg_invariant_scale {N : ℕ} (hN : 1 ≤ N) {a : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hg_pos : 0 < g a)
    (hg_deriv : HasDerivAt g ((ymBeta0 N * (g a) ^ 3 + ymBeta1 N * (g a) ^ 5) / a) a) :
    HasDerivAt (fun x => Lambda2Loop (ymBeta0 N) (ymBeta1 N) x g) 0 a :=
  two_loop_rg_invariant_scale (ymBeta0_pos hN) (le_of_lt (ymBeta1_pos hN)) ha hg_pos hg_deriv

end MathIR.YM.WilsonGaugeCovariantRGBlocking

-- ============================================================================
-- Axiom Audit for All Headline Theorems
-- ============================================================================

#print axioms MathIR.YM.WilsonGaugeCovariantRGBlocking.blockMap_gauge_covariant
#print axioms MathIR.YM.WilsonGaugeCovariantRGBlocking.blockMap_gauge_equivariant
#print axioms MathIR.YM.WilsonGaugeCovariantRGBlocking.coarse_gauge_invariant_pullback
#print axioms MathIR.YM.WilsonGaugeCovariantRGBlocking.measurable_blockMap
#print axioms MathIR.YM.WilsonGaugeCovariantRGBlocking.blockedMeasure_isProbability_and_integral_pullback
#print axioms MathIR.YM.WilsonGaugeCovariantRGBlocking.blockedMeasure_gauge_invariant
#print axioms MathIR.YM.WilsonGaugeCovariantRGBlocking.rg_irrelevant_contraction_uniform_bound
#print axioms MathIR.YM.WilsonGaugeCovariantRGBlocking.migdal_kadanoff_pow_two_le
#print axioms MathIR.YM.WilsonGaugeCovariantRGBlocking.migdal_kadanoff_pow_two_tendsto_zero
#print axioms MathIR.YM.WilsonGaugeCovariantRGBlocking.su2_wilsonCharRatio_migdal_kadanoff_tendsto_zero
#print axioms MathIR.YM.WilsonGaugeCovariantRGBlocking.one_loop_rg_invariant_scale
#print axioms MathIR.YM.WilsonGaugeCovariantRGBlocking.two_loop_log_rg_invariant_scale
#print axioms MathIR.YM.WilsonGaugeCovariantRGBlocking.two_loop_rg_invariant_scale
#print axioms MathIR.YM.WilsonGaugeCovariantRGBlocking.suN_one_loop_rg_invariant_scale
#print axioms MathIR.YM.WilsonGaugeCovariantRGBlocking.suN_two_loop_rg_invariant_scale
