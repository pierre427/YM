/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.Techniques.CoarseRicciGap
import MathIR.YM.SU2GoodBadEventBulkScreeningBridge
import MathIR.YM.SU2MartinelliBlockDynamicsPoincareBridge

/-!
# Wave 7 (Wall 2): Measurable Ollivier Coarse Ricci Curvature & Bubley–Dyer Path Coupling on Continuous `SU(2)` Lattice Configurations → Global `L²` Spectral Gap

This module mines `MathIR.Techniques.CoarseRicciGap` (`CoarseRicciLB`,
`lipContraction_of_coarseRicci`, `poincare_of_coarseRicci`, `poincare_of_pathCoupling`) and lifts
the Ollivier coarse Ricci curvature ⇒ Lipschitz contraction ⇒ `L²` variance contraction ⇒
reversible Dirichlet spectral gap pipeline AND the Bubley–Dyer path-coupling theorem from
finite-state matrices to **arbitrary measurable Markov kernels on uncountable Polish/measurable
spaces** (specifically continuous 4D `SU(2)` lattice configurations `Link d s N → SU2`, with NO
`Fintype Ω` required!), then wires them directly to `SU2GoodBadEventBulkScreeningBridge` and
`SU2MartinelliBlockDynamicsPoincareBridge`.

## What this module establishes

1. **Measurable Ollivier Coarse Ricci Curvature ⇒ Lipschitz Contraction ⇒ `L²(μ)` Spectral Gap
   (Section 1 — NO `Fintype Ω` required!):**
   - `IsMeasurableCoupling K x y π` & `MeasurableCoarseRicciLB K d κ`: coupling-form Ollivier
     coarse Ricci curvature `∫ z, d z.1 z.2 ∂π ≤ (1 - κ) * d x y` on arbitrary `(Ω, K)`.
   - `measurable_lipContraction_of_coarseRicci`: elementary Kantorovich–Rubinstein direction on
     general measurable `(Ω, K)`, proving `IsLip d ((1 - κ) * L) (kernelApply K f)`.
   - `measurable_lip_iter_of_lipContraction` & `measurable_l2_iter_diam_bound`: for any `d` with
     finite diameter `D`, `L`-Lipschitz mean-zero `g` satisfies
     `∫ (kernelIter K n g x)^2 ∂μ ≤ (r^2)^n * (L * D)^2`.
   - `measurable_l2_contraction_of_lipContraction` & `measurable_l2_iter_contraction_of_coarseRicci`:
     lifts `CoarseRicciGap`'s spectral-theorem-free log-convexity proof
     (`a (n + 1)^2 ≤ a n * a (n + 2)`) to general measurable `μ`-reversible Markov kernels, proving
     `∫ (kernelIter K n g x)^2 ∂μ ≤ ((1 - κ)^2)^n * ∫ (g x)^2 ∂μ` for every bounded `d`-Lipschitz
     mean-zero `g`.
   - `measurable_poincare_of_lipContraction` & `measurable_poincare_of_coarseRicci`:
     proves the reversible Dirichlet spectral gap **`κ * variance f μ ≤ dirichletForm K μ f`**
     for every bounded `d`-Lipschitz measurable observable `f : Ω → ℝ`.

2. **Measurable Bubley–Dyer Path Coupling on Continuous `SU(2)` Lattice Configurations (Section 2):**
   - `su2LatticeDist U V := ∑ e : Link d s N, qd (U e) (V e)`: exact `L¹`-quaternion metric on
     the uncountable configuration space `Link d s N → SU2`, with proved finite diameter
     `su2LatticeDist U V ≤ 2 * (Fintype.card (Link d s N) : ℝ)` (`su2LatticeDist_le_diam`).
   - `OneLinkAdj U V`: configurations differing on at most one link `e : Link d s N`.
   - `su2_bubley_dyer_lipContraction_of_oneLinkAdj` &
     `su2_bubley_dyer_path_coupling_spectral_gap`: by finite hybrid-path induction over the
     differing links, proves that **1-link adjacent `W₁` coupling contraction
     `∫ su2LatticeDist z.1 z.2 ∂π ≤ (1 - κ) * su2LatticeDist U V`** lifts to global Lipschitz
     contraction on ALL pairs `(U, V)` and hence to the **global `L²(μ)` spectral gap**
     `κ * variance f μ ≤ dirichletForm K μ f` on continuous `Link d s N → SU2`!

3. **Wall 2 Unified Wiring to Harris Bulk Screening & Martinelli Multiscale Poincaré (Section 3):**
   - `su2_coarseRicci_pathCoupling_harris_and_martinelli_bridge`: unifies:
     (a) our measurable `SU(2)` 1-link Bubley–Dyer path-coupling spectral gap on `Link d s N → SU2`,
     (b) `SU2GoodBadEventBulkScreeningBridge.good_exterior_mixture_dobrushin_lt_bulkThreshold`
         (Harris good-exterior contraction `< 1 / 24`),
     (c) `SU2MartinelliBlockDynamicsPoincareBridge.multiscale_uniform_poincare_measure`
         (measurable Martinelli multiscale uniform Poincaré gap `(c0 * exp Ssum)⁻¹ > 0`), and
     (d) `MathIR.Techniques.CoarseRicciGap.poincare_of_pathCoupling` (finite-state benchmark).

## `what_it_does_not_establish` (Gate-C Honesty)

- Like `CoarseRicciGap`, `HarrisWeightedContraction`, and `BlockDynamicsGap`, the measurable
  Ollivier coarse Ricci / Bubley–Dyer path-coupling engine proved here is **Abelian-blind**: it
  applies identically to continuous 4D `U(1)` and continuous 4D `SU(2)` lattice Markov kernels.
- Consequently, this module does **not** by itself derive a bare-measure adjacent-link `W₁`
  contraction `κ > 0` for the 4D `SU(2)` Wilson Gibbs measure across the intermediate-coupling
  canyon `β ∈ [1.5, 15]` (beating 4D `U(1)`'s Coulomb transition `β_c ≈ 1.01`).
- This module does not close Wall 1 or prove the 4D continuum Yang–Mills mass gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Matrix

namespace MathIR.YM.SU2CoarseRicciPathCouplingSpectralGapBridge

open MathIR.Techniques.CoarseRicciGap (IsLip)
open MathIR.Techniques.HarrisWeightedContraction
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanBulkExteriorScreeningBridge
open MathIR.YM.SU2GoodBadEventBulkScreeningBridge
open MathIR.YM.SU2MartinelliBlockDynamicsPoincareBridge

-- ============================================================================
-- Section 1: Measurable Ollivier Coarse Ricci ⇒ L² Contraction & Spectral Gap
-- ============================================================================

section MeasurableOllivier

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Action of a Markov kernel `K : Kernel Ω Ω` on a real observable `f : Ω → ℝ`:
    `(kernelApply K f) x = ∫ y, f y ∂(K x)`. -/
noncomputable def kernelApply (K : Kernel Ω Ω) (f : Ω → ℝ) (x : Ω) : ℝ :=
  ∫ y, f y ∂(K x)

/-- `n`-th iterate of `kernelApply K` on `f : Ω → ℝ`. -/
noncomputable def kernelIter (K : Kernel Ω Ω) : ℕ → (Ω → ℝ) → (Ω → ℝ)
  | 0, f => f
  | n + 1, f => kernelApply K (kernelIter K n f)

/-- Reversible Dirichlet form `ℰ_K(f, f) := ∫ x, f x * (f x - K f x) ∂μ`. -/
noncomputable def dirichletForm (K : Kernel Ω Ω) (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ x, f x * (f x - kernelApply K f x) ∂μ

/-- A bounded measurable observable on `Ω`. -/
def IsBoundedMeasurable (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M

/-- `μ`-reversibility (self-adjointness on bounded measurable observables) of a Markov kernel `K`. -/
def IsReversibleKernel (K : Kernel Ω Ω) (μ : Measure Ω) : Prop :=
  ∀ f g : Ω → ℝ, IsBoundedMeasurable f → IsBoundedMeasurable g →
    ∫ x, f x * kernelApply K g x ∂μ = ∫ x, kernelApply K f x * g x ∂μ

/-- A coupling `π` of `K x` and `K y` on `Ω × Ω`. -/
def IsMeasurableCoupling (K : Kernel Ω Ω) (x y : Ω) (π : Measure (Ω × Ω)) : Prop :=
  IsProbabilityMeasure π ∧ π.map Prod.fst = K x ∧ π.map Prod.snd = K y

/-- Measurable Ollivier coarse Ricci curvature lower bound `≥ κ` (coupling form):
    for every `x, y : Ω`, there exists a probability coupling `π` of `K x` and `K y` with
    `∫ z, d z.1 z.2 ∂π ≤ (1 - κ) * d x y`. -/
def MeasurableCoarseRicciLB (K : Kernel Ω Ω) (d : Ω → Ω → ℝ) (κ : ℝ) : Prop :=
  ∀ x y : Ω, ∃ π : Measure (Ω × Ω),
    IsMeasurableCoupling K x y π ∧
    Integrable (fun z : Ω × Ω => d z.1 z.2) π ∧
    ∫ z, d z.1 z.2 ∂π ≤ (1 - κ) * d x y

/-- Measurable Lipschitz-seminorm contraction: for every bounded measurable `L`-Lipschitz `f`
    (`0 ≤ L`), `kernelApply K f` is `(r * L)`-Lipschitz. -/
def MeasurableLipContraction (K : Kernel Ω Ω) (d : Ω → Ω → ℝ) (r : ℝ) : Prop :=
  ∀ (L : ℝ) (f : Ω → ℝ), 0 ≤ L → IsBoundedMeasurable f → IsLip d L f →
    IsLip d (r * L) (kernelApply K f)

/-- Elementary Kantorovich–Rubinstein direction on an arbitrary measurable space `(Ω, K)`:
    any coupling `π` of `K x` and `K y` gives
    `|K f x - K f y| ≤ L * ∫ z, d z.1 z.2 ∂π`. -/
theorem abs_kernelApply_sub_le_of_coupling (K : Kernel Ω Ω) (d : Ω → Ω → ℝ)
    {x y : Ω} {π : Measure (Ω × Ω)} (hπ : IsMeasurableCoupling K x y π)
    (hd_int : Integrable (fun z : Ω × Ω => d z.1 z.2) π)
    {L : ℝ} (_hL : 0 ≤ L) {f : Ω → ℝ} (hfb : IsBoundedMeasurable f) (hf : IsLip d L f) :
    |kernelApply K f x - kernelApply K f y| ≤ L * ∫ z, d z.1 z.2 ∂π := by
  obtain ⟨hprob, hfst, hsnd⟩ := hπ
  obtain ⟨hfm, M, hM⟩ := hfb
  haveI : IsProbabilityMeasure π := hprob
  have hf1_int : Integrable (fun z : Ω × Ω => f z.1) π :=
    Integrable.of_bound (hfm.comp measurable_fst).aestronglyMeasurable M
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hM z.1)
  have hf2_int : Integrable (fun z : Ω × Ω => f z.2) π :=
    Integrable.of_bound (hfm.comp measurable_snd).aestronglyMeasurable M
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hM z.2)
  have hx : kernelApply K f x = ∫ z, f z.1 ∂π := by
    unfold kernelApply
    rw [← hfst, integral_map measurable_fst.aemeasurable hfm.aestronglyMeasurable]
  have hy : kernelApply K f y = ∫ z, f z.2 ∂π := by
    unfold kernelApply
    rw [← hsnd, integral_map measurable_snd.aemeasurable hfm.aestronglyMeasurable]
  rw [hx, hy, ← integral_sub hf1_int hf2_int]
  calc
    |∫ z, (f z.1 - f z.2) ∂π|
        = ‖∫ z, (f z.1 - f z.2) ∂π‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, ‖f z.1 - f z.2‖ ∂π := norm_integral_le_integral_norm _
    _ ≤ ∫ z, L * d z.1 z.2 ∂π := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (hd_int.const_mul L) (ae_of_all _ fun z => ?_)
        dsimp only
        rw [Real.norm_eq_abs]
        exact hf z.1 z.2
    _ = L * ∫ z, d z.1 z.2 ∂π := integral_const_mul _ _

/-- **Measurable Ollivier Coupling ⇒ Lipschitz Contraction:**
    `MeasurableCoarseRicciLB K d κ` implies `MeasurableLipContraction K d (1 - κ)` on arbitrary
    measurable `(Ω, K)` (no `Fintype Ω` required). -/
theorem measurable_lipContraction_of_coarseRicci (K : Kernel Ω Ω) (d : Ω → Ω → ℝ) {κ : ℝ}
    (h : MeasurableCoarseRicciLB K d κ) :
    MeasurableLipContraction K d (1 - κ) := by
  intro L f hL hfb hf x y
  obtain ⟨π, hπ, hd_int, hcd⟩ := h x y
  calc
    |kernelApply K f x - kernelApply K f y|
        ≤ L * ∫ z, d z.1 z.2 ∂π := abs_kernelApply_sub_le_of_coupling K d hπ hd_int hL hfb hf
    _ ≤ L * ((1 - κ) * d x y) := mul_le_mul_of_nonneg_left hcd hL
    _ = (1 - κ) * L * d x y := by ring

/-- Every Markov kernel fixes constant functions: `kernelApply K (fun _ => c) x = c`. -/
theorem kernelApply_const (K : Kernel Ω Ω) [IsMarkovKernel K] (c : ℝ) (x : Ω) :
    kernelApply K (fun _ => c) x = c := by
  unfold kernelApply
  simp [integral_const, probReal_univ]

/-- Every Markov kernel preserves bounded measurability (`|K f x| ≤ max M 0`). -/
theorem isBoundedMeasurable_kernelApply (K : Kernel Ω Ω) [IsMarkovKernel K]
    {f : Ω → ℝ} (hfb : IsBoundedMeasurable f) :
    IsBoundedMeasurable (kernelApply K f) := by
  obtain ⟨hfm, M, hM⟩ := hfb
  have hmeas : Measurable (kernelApply K f) := by
    have hcomp : StronglyMeasurable (fun p : Ω × Ω => f p.2) :=
      (hfm.comp measurable_snd).stronglyMeasurable
    exact (hcomp.integral_kernel_prod_right' (κ := K)).measurable
  refine ⟨hmeas, max M 0, fun x => ?_⟩
  unfold kernelApply
  calc
    |∫ y, f y ∂(K x)| = ‖∫ y, f y ∂(K x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖f y‖ ∂(K x) := norm_integral_le_integral_norm _
    _ ≤ ∫ _y, max M 0 ∂(K x) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (integrable_const _) (ae_of_all _ fun y => ?_)
        dsimp only
        rw [Real.norm_eq_abs]
        exact (hM y).trans (le_max_left _ _)
    _ = max M 0 := by simp [integral_const, probReal_univ]

/-- Iterating `kernelIter K n` preserves bounded measurability. -/
theorem isBoundedMeasurable_kernelIter (K : Kernel Ω Ω) [IsMarkovKernel K]
    (n : ℕ) {f : Ω → ℝ} (hfb : IsBoundedMeasurable f) :
    IsBoundedMeasurable (kernelIter K n f) := by
  induction n with
  | zero => exact hfb
  | succ n ih => exact isBoundedMeasurable_kernelApply K ih

/-- Subtraction of a constant preserves bounded measurability. -/
theorem isBoundedMeasurable_sub_const {f : Ω → ℝ} (hfb : IsBoundedMeasurable f) (c : ℝ) :
    IsBoundedMeasurable (fun x => f x - c) := by
  obtain ⟨hfm, M, hM⟩ := hfb
  refine ⟨hfm.sub measurable_const, M + |c|, fun x => ?_⟩
  exact (abs_sub (f x) c).trans (add_le_add (hM x) le_rfl)

/-- A `μ`-reversible Markov kernel preserves `μ`-expectations (`∫ K f ∂μ = ∫ f ∂μ`). -/
theorem integral_kernelApply_eq_of_reversible (K : Kernel Ω Ω) [IsMarkovKernel K]
    {μ : Measure Ω} (hrev : IsReversibleKernel K μ)
    {f : Ω → ℝ} (hfb : IsBoundedMeasurable f) :
    ∫ x, kernelApply K f x ∂μ = ∫ x, f x ∂μ := by
  have h1 : IsBoundedMeasurable (fun _ : Ω => (1 : ℝ)) :=
    ⟨measurable_const, 1, fun _ => by simp⟩
  have h := hrev (fun _ => 1) f h1 hfb
  simpa [kernelApply_const] using h

/-- Iterating a `μ`-reversible Markov kernel preserves `μ`-expectations. -/
theorem integral_kernelIter_eq_of_reversible (K : Kernel Ω Ω) [IsMarkovKernel K]
    {μ : Measure Ω} (hrev : IsReversibleKernel K μ)
    (n : ℕ) {f : Ω → ℝ} (hfb : IsBoundedMeasurable f) :
    ∫ x, kernelIter K n f x ∂μ = ∫ x, f x ∂μ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kernelIter, integral_kernelApply_eq_of_reversible K hrev
      (isBoundedMeasurable_kernelIter K n hfb), ih]

/-- Iterated Lipschitz contraction: `IsLip d (r ^ n * L) (kernelIter K n f)` (`0 ≤ r`). -/
theorem measurable_lip_iter_of_lipContraction (K : Kernel Ω Ω) [IsMarkovKernel K]
    {d : Ω → Ω → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : MeasurableLipContraction K d r)
    (n : ℕ) {L : ℝ} (hL : 0 ≤ L) {f : Ω → ℝ} (hfb : IsBoundedMeasurable f) (hf : IsLip d L f) :
    IsLip d (r ^ n * L) (kernelIter K n f) := by
  induction n with
  | zero => simpa [kernelIter] using hf
  | succ n ih =>
    have h1 := h (r ^ n * L) (kernelIter K n f) (mul_nonneg (pow_nonneg hr n) hL)
      (isBoundedMeasurable_kernelIter K n hfb) ih
    intro x y
    calc
      |kernelIter K (n + 1) f x - kernelIter K (n + 1) f y|
          ≤ r * (r ^ n * L) * d x y := h1 x y
      _ = r ^ (n + 1) * L * d x y := by ring

/-- Bounded measurable functions are in `L²(μ)` for any probability measure `μ`. -/
private theorem memLp_two_of_isBoundedMeasurable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hfb : IsBoundedMeasurable f) : MemLp f 2 μ := by
  obtain ⟨hfm, M, hM⟩ := hfb
  exact MemLp.of_bound hfm.aestronglyMeasurable M
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hM x)

/-- Cauchy–Schwarz for bounded measurable functions on a probability space `(Ω, μ)`:
    `(∫ f * g ∂μ)^2 ≤ (∫ f^2 ∂μ) * (∫ g^2 ∂μ)`. -/
private theorem integral_mul_sq_le_of_bounded {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hf2 : Integrable (fun x => f x ^ 2) μ := (memLp_two_of_isBoundedMeasurable hf).integrable_sq
  have hg2 : Integrable (fun x => g x ^ 2) μ := (memLp_two_of_isBoundedMeasurable hg).integrable_sq
  have hfg : Integrable (fun x => f x * g x) μ :=
    (memLp_two_of_isBoundedMeasurable hf).integrable_mul (memLp_two_of_isBoundedMeasurable hg)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x, f x ^ 2 ∂μ) +
      2 * t * (∫ x, f x * g x ∂μ) + (∫ x, g x ^ 2 ∂μ) := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hpt : (fun x => (t * f x + g x) ^ 2) =
        fun x => (t ^ 2 * f x ^ 2 + (2 * t) * (f x * g x)) + g x ^ 2 := by
      funext x; ring
    have h1 : Integrable (fun x => t ^ 2 * f x ^ 2) μ := hf2.const_mul (t ^ 2)
    have h2 : Integrable (fun x => (2 * t) * (f x * g x)) μ := hfg.const_mul (2 * t)
    have h12 : Integrable (fun x => t ^ 2 * f x ^ 2 + (2 * t) * (f x * g x)) μ := h1.add h2
    rw [hpt, integral_add h12 hg2, integral_add h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hA : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  by_cases hA0 : ∫ x, f x ^ 2 ∂μ = 0
  · by_contra hgt
    push Not at hgt
    rw [hA0, zero_mul] at hgt
    have hBne : ∫ x, f x * g x ∂μ ≠ 0 := fun h0 => by rw [h0] at hgt; norm_num at hgt
    have hq := hquad (-(∫ x, g x ^ 2 ∂μ + 1) / (2 * ∫ x, f x * g x ∂μ))
    rw [hA0, mul_zero, zero_add] at hq
    have hsimp : 2 * (-(∫ x, g x ^ 2 ∂μ + 1) / (2 * ∫ x, f x * g x ∂μ)) *
        (∫ x, f x * g x ∂μ) = -(∫ x, g x ^ 2 ∂μ + 1) := by
      field_simp [hBne]
    rw [hsimp] at hq
    linarith
  · have hApos : 0 < ∫ x, f x ^ 2 ∂μ := lt_of_le_of_ne hA (Ne.symm hA0)
    have hq := hquad (-(∫ x, f x * g x ∂μ) / (∫ x, f x ^ 2 ∂μ))
    have hmul := mul_nonneg hApos.le hq
    have hsimp : (∫ x, f x ^ 2 ∂μ) *
        ((-(∫ x, f x * g x ∂μ) / (∫ x, f x ^ 2 ∂μ)) ^ 2 * (∫ x, f x ^ 2 ∂μ) +
          2 * (-(∫ x, f x * g x ∂μ) / (∫ x, f x ^ 2 ∂μ)) * (∫ x, f x * g x ∂μ) +
          (∫ x, g x ^ 2 ∂μ)) =
        (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) - (∫ x, f x * g x ∂μ) ^ 2 := by
      field_simp [hApos.ne']
      ring
    linarith

/-- Real log-convexity ratio lemma (lifted cleanly from `CoarseRicciGap` without `Fintype`):
    if `0 ≤ a n`, `a (n + 1)^2 ≤ a n * a (n + 2)` for all `n`, and `a n ≤ (r^2)^n * C` (`0 ≤ C`),
    then `a 1 ≤ r^2 * a 0`. -/
private theorem seq_ratio_le_of_log_convex {a : ℕ → ℝ} {r C : ℝ}
    (ha0 : ∀ n, 0 ≤ a n) (hlog : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2))
    (hub : ∀ n, a n ≤ (r ^ 2) ^ n * C) (hC : 0 ≤ C) :
    a 1 ≤ r ^ 2 * a 0 := by
  by_contra hlt
  push Not at hlt
  have ha0_pos : 0 < a 0 := by
    by_contra hle
    have h0 : a 0 = 0 := le_antisymm (not_lt.mp hle) (ha0 0)
    have h1 : a 1 ^ 2 ≤ 0 := by have := hlog 0; rw [h0, zero_mul] at this; exact this
    have h1eq : a 1 = 0 := sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
    rw [h0, h1eq, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  set q : ℝ := a 1 / a 0
  have hq_gt : r ^ 2 < q := (lt_div_iff₀ ha0_pos).mpr hlt
  have hq_pos : 0 < q := lt_of_le_of_lt (sq_nonneg r) hq_gt
  have hstep : ∀ n, q * a n ≤ a (n + 1) ∧ 0 < a n := by
    intro n
    induction n with
    | zero => exact ⟨by dsimp [q]; rw [div_mul_cancel₀ _ ha0_pos.ne'], ha0_pos⟩
    | succ n ih =>
      have ha_succ_pos : 0 < a (n + 1) := lt_of_lt_of_le (mul_pos hq_pos ih.2) ih.1
      refine ⟨?_, ha_succ_pos⟩
      have h1 : q * a n * a (n + 1) ≤ a (n + 1) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right ih.1 (ha0 _)
      have h2 : q * a n * a (n + 1) ≤ a n * a (n + 2) := h1.trans (hlog n)
      exact le_of_mul_le_mul_left (by linarith : a n * (q * a (n + 1)) ≤ a n * a (n + 2)) ih.2
  have hpow : ∀ n, q ^ n * a 0 ≤ a n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        q ^ (n + 1) * a 0 = q * (q ^ n * a 0) := by rw [pow_succ']; ring
        _ ≤ q * a n := mul_le_mul_of_nonneg_left ih hq_pos.le
        _ ≤ a (n + 1) := (hstep n).1
  set ρ : ℝ := r ^ 2 / q
  have hρ0 : 0 ≤ ρ := div_nonneg (sq_nonneg r) hq_pos.le
  have hρ1 : ρ < 1 := (div_lt_one hq_pos).mpr hq_gt
  have htend : Tendsto (fun n => ρ ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hev : ∀ᶠ n in atTop, ρ ^ n < a 0 / (C + 1) :=
    htend.eventually (gt_mem_nhds (div_pos ha0_pos (by linarith)))
  obtain ⟨n, hn'⟩ := hev.exists
  have h1 : q ^ n * a 0 ≤ q ^ n * (ρ ^ n * C) := by
    have he : (r ^ 2) ^ n = q ^ n * ρ ^ n := by
      rw [← mul_pow]; dsimp [ρ]; rw [mul_div_cancel₀ _ hq_pos.ne']
    calc
      q ^ n * a 0 ≤ a n := hpow n
      _ ≤ (r ^ 2) ^ n * C := hub n
      _ = q ^ n * (ρ ^ n * C) := by rw [he]; ring
  have h2 : a 0 ≤ ρ ^ n * C := le_of_mul_le_mul_left h1 (pow_pos hq_pos n)
  have h3 : ρ ^ n * C ≤ ρ ^ n * (C + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hρ0 n)
  have h4 : ρ ^ n * (C + 1) < a 0 := (lt_div_iff₀ (by linarith : (0 : ℝ) < C + 1)).mp hn'
  linarith

/-- For any bounded `L`-Lipschitz mean-zero `g`, finite diameter `D` (`∀ x y, d x y ≤ D`) gives
    `∫ (kernelIter K n g x)^2 ∂μ ≤ (r^2)^n * (L * D)^2`. -/
theorem measurable_l2_iter_diam_bound (K : Kernel Ω Ω) [IsMarkovKernel K]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hrev : IsReversibleKernel K μ)
    {d : Ω → Ω → ℝ} {D : ℝ} (_hD0 : 0 ≤ D) (hd_diam : ∀ x y, d x y ≤ D)
    {r : ℝ} (hr : 0 ≤ r) (h : MeasurableLipContraction K d r)
    (n : ℕ) {L : ℝ} (hL : 0 ≤ L) {g : Ω → ℝ}
    (hgb : IsBoundedMeasurable g) (hg_lip : IsLip d L g) (hg0 : ∫ x, g x ∂μ = 0) :
    ∫ x, (kernelIter K n g x) ^ 2 ∂μ ≤ (r ^ 2) ^ n * (L * D) ^ 2 := by
  have hlip_n := measurable_lip_iter_of_lipContraction K hr h n hL hgb hg_lip
  have hgb_n := isBoundedMeasurable_kernelIter K n hgb
  have hmean_n : ∫ y, kernelIter K n g y ∂μ = 0 := by
    rw [integral_kernelIter_eq_of_reversible K hrev n hgb, hg0]
  have hpt : ∀ x : Ω, |kernelIter K n g x| ≤ r ^ n * L * D := by
    intro x
    have hint_n : Integrable (kernelIter K n g) μ :=
      (memLp_two_of_isBoundedMeasurable hgb_n).integrable one_le_two
    have heq : kernelIter K n g x = ∫ y, (kernelIter K n g x - kernelIter K n g y) ∂μ := by
      rw [integral_sub (integrable_const _) hint_n, integral_const, probReal_univ, one_smul,
        hmean_n, sub_zero]
    rw [heq]
    calc
      |∫ y, (kernelIter K n g x - kernelIter K n g y) ∂μ|
          = ‖∫ y, (kernelIter K n g x - kernelIter K n g y) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖kernelIter K n g x - kernelIter K n g y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _y, r ^ n * L * D ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const _) (ae_of_all _ fun y => ?_)
          dsimp only
          rw [Real.norm_eq_abs]
          exact (hlip_n x y).trans
            (mul_le_mul_of_nonneg_left (hd_diam x y) (mul_nonneg (pow_nonneg hr n) hL))
      _ = r ^ n * L * D := by simp [integral_const, probReal_univ]
  have hsq : ∀ x : Ω, (kernelIter K n g x) ^ 2 ≤ (r ^ n * L * D) ^ 2 := fun x => by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2
    simpa [sq_abs] using h1
  calc
    ∫ x, (kernelIter K n g x) ^ 2 ∂μ
        ≤ ∫ _x, (r ^ n * L * D) ^ 2 ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
            (ae_of_all _ hsq)
    _ = (r ^ n * L * D) ^ 2 := by simp [integral_const, probReal_univ]
    _ = (r ^ 2) ^ n * (L * D) ^ 2 := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_pow]; ring

/-- **Measurable `L²(μ)` Contraction from Lipschitz Contraction (Log-Convexity, NO `Fintype Ω`!):**
    For any `μ`-reversible Markov kernel `K` on an arbitrary measurable probability space `(Ω, μ)`,
    any pseudometric `d` with finite diameter `D`, and any `MeasurableLipContraction K d r` (`0 ≤ r`),
    every bounded `L`-Lipschitz mean-zero observable `g` satisfies
      `∫ x, (kernelApply K g x)^2 ∂μ ≤ r^2 * ∫ x, (g x)^2 ∂μ`. -/
theorem measurable_l2_contraction_of_lipContraction (K : Kernel Ω Ω) [IsMarkovKernel K]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hrev : IsReversibleKernel K μ)
    {d : Ω → Ω → ℝ} {D : ℝ} (hD0 : 0 ≤ D) (hd_diam : ∀ x y, d x y ≤ D)
    {r : ℝ} (hr : 0 ≤ r) (h : MeasurableLipContraction K d r)
    {L : ℝ} (hL : 0 ≤ L) {g : Ω → ℝ}
    (hgb : IsBoundedMeasurable g) (hg_lip : IsLip d L g) (hg0 : ∫ x, g x ∂μ = 0) :
    ∫ x, (kernelApply K g x) ^ 2 ∂μ ≤ r ^ 2 * ∫ x, (g x) ^ 2 ∂μ := by
  let a : ℕ → ℝ := fun n => ∫ x, (kernelIter K n g x) ^ 2 ∂μ
  have ha0 : ∀ n, 0 ≤ a n := fun n => integral_nonneg fun _ => sq_nonneg _
  have hlog : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2) := by
    intro n
    have hgn := isBoundedMeasurable_kernelIter K n hgb
    have hgn1 := isBoundedMeasurable_kernelIter K (n + 1) hgb
    have hgn2 := isBoundedMeasurable_kernelIter K (n + 2) hgb
    have heq : a (n + 1) = ∫ x, kernelIter K n g x * kernelIter K (n + 2) g x ∂μ := by
      dsimp only [a]
      have hsq : (fun x => (kernelIter K (n + 1) g x) ^ 2) =
          fun x => kernelApply K (kernelIter K n g) x * kernelIter K (n + 1) g x := by
        funext x; rw [sq]; rfl
      rw [hsq, ← hrev (kernelIter K n g) (kernelIter K (n + 1) g) hgn hgn1]
      rfl
    rw [heq]
    exact integral_mul_sq_le_of_bounded hgn hgn2
  have hub : ∀ n, a n ≤ (r ^ 2) ^ n * (L * D) ^ 2 := fun n =>
    measurable_l2_iter_diam_bound K hrev hD0 hd_diam hr h n hL hgb hg_lip hg0
  exact seq_ratio_le_of_log_convex ha0 hlog hub (sq_nonneg _)

/-- **Iterated `L²(μ)` Variance Contraction Under Measurable Ollivier Coarse Ricci Curvature:**
    If `MeasurableCoarseRicciLB K d κ` (`κ ≤ 1`), then for every `n : ℕ` and every bounded
    `L`-Lipschitz mean-zero `g`:
      `∫ x, (kernelIter K n g x)^2 ∂μ ≤ ((1 - κ)^2)^n * ∫ x, (g x)^2 ∂μ`. -/
theorem measurable_l2_iter_contraction_of_coarseRicci (K : Kernel Ω Ω) [IsMarkovKernel K]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hrev : IsReversibleKernel K μ)
    {d : Ω → Ω → ℝ} {D : ℝ} (hD0 : 0 ≤ D) (hd_diam : ∀ x y, d x y ≤ D)
    {κ : ℝ} (hκ1 : κ ≤ 1) (hricci : MeasurableCoarseRicciLB K d κ)
    (n : ℕ) {L : ℝ} (hL : 0 ≤ L) {g : Ω → ℝ}
    (hgb : IsBoundedMeasurable g) (hg_lip : IsLip d L g) (hg0 : ∫ x, g x ∂μ = 0) :
    ∫ x, (kernelIter K n g x) ^ 2 ∂μ ≤ ((1 - κ) ^ 2) ^ n * ∫ x, (g x) ^ 2 ∂μ := by
  have hlip := measurable_lipContraction_of_coarseRicci K d hricci
  have hr : 0 ≤ 1 - κ := by linarith
  induction n with
  | zero => simp [kernelIter]
  | succ n ih =>
    have hgn := isBoundedMeasurable_kernelIter K n hgb
    have hgn_lip := measurable_lip_iter_of_lipContraction K hr hlip n hL hgb hg_lip
    have hgn0 : ∫ x, kernelIter K n g x ∂μ = 0 := by
      rw [integral_kernelIter_eq_of_reversible K hrev n hgb, hg0]
    have hstep := measurable_l2_contraction_of_lipContraction K hrev hD0 hd_diam hr hlip
      (mul_nonneg (pow_nonneg hr n) hL) hgn hgn_lip hgn0
    calc
      ∫ x, (kernelIter K (n + 1) g x) ^ 2 ∂μ
          ≤ (1 - κ) ^ 2 * ∫ x, (kernelIter K n g x) ^ 2 ∂μ := hstep
      _ ≤ (1 - κ) ^ 2 * (((1 - κ) ^ 2) ^ n * ∫ x, (g x) ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = ((1 - κ) ^ 2) ^ (n + 1) * ∫ x, (g x) ^ 2 ∂μ := by rw [pow_succ']; ring

/-- Shift invariance of `dirichletForm K μ` for any `μ`-reversible Markov kernel `K`. -/
theorem dirichletForm_sub_const (K : Kernel Ω Ω) [IsMarkovKernel K]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hrev : IsReversibleKernel K μ)
    {f : Ω → ℝ} (hfb : IsBoundedMeasurable f) (c : ℝ) :
    dirichletForm K μ (fun x => f x - c) = dirichletForm K μ f := by
  unfold dirichletForm
  have hKf : IsBoundedMeasurable (kernelApply K f) := isBoundedMeasurable_kernelApply K hfb
  have hf_int : Integrable f μ := (memLp_two_of_isBoundedMeasurable hfb).integrable one_le_two
  have hKf_int : Integrable (kernelApply K f) μ :=
    (memLp_two_of_isBoundedMeasurable hKf).integrable one_le_two
  have hKsub : ∀ x, kernelApply K (fun y => f y - c) x = kernelApply K f x - c := by
    intro x
    unfold kernelApply
    have hint_x : Integrable f (K x) := by
      obtain ⟨hfm, M, hM⟩ := hfb
      exact Integrable.of_bound hfm.aestronglyMeasurable M
        (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hM y)
    rw [integral_sub hint_x (integrable_const c), integral_const, probReal_univ, one_smul]
  simp_rw [hKsub, sub_sub_sub_cancel_right]
  have h1 : Integrable (fun x => f x * (f x - kernelApply K f x)) μ :=
    (memLp_two_of_isBoundedMeasurable hfb).integrable_mul
      ((memLp_two_of_isBoundedMeasurable hfb).sub (memLp_two_of_isBoundedMeasurable hKf))
  have h2 : Integrable (fun x => c * (f x - kernelApply K f x)) μ :=
    (hf_int.sub hKf_int).const_mul c
  have hpt : (fun x => (f x - c) * (f x - kernelApply K f x)) =
      fun x => f x * (f x - kernelApply K f x) - c * (f x - kernelApply K f x) := by
    funext x; ring
  rw [hpt, integral_sub h1 h2, integral_const_mul, integral_sub hf_int hKf_int,
    integral_kernelApply_eq_of_reversible K hrev hfb, sub_self, mul_zero, sub_zero]

/-- **Measurable Poincaré / Reversible Dirichlet Spectral Gap from Lipschitz Contraction:**
    `(1 - r) * variance f μ ≤ dirichletForm K μ f` for every bounded `d`-Lipschitz measurable `f`. -/
theorem measurable_poincare_of_lipContraction (K : Kernel Ω Ω) [IsMarkovKernel K]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hrev : IsReversibleKernel K μ)
    {d : Ω → Ω → ℝ} {D : ℝ} (hD0 : 0 ≤ D) (hd_diam : ∀ x y, d x y ≤ D)
    {r : ℝ} (hr : 0 ≤ r) (h : MeasurableLipContraction K d r)
    {L : ℝ} (hL : 0 ≤ L) {f : Ω → ℝ} (hfb : IsBoundedMeasurable f) (hf_lip : IsLip d L f) :
    (1 - r) * variance f μ ≤ dirichletForm K μ f := by
  set m : ℝ := ∫ x, f x ∂μ
  set g : Ω → ℝ := fun x => f x - m
  have hgb : IsBoundedMeasurable g := isBoundedMeasurable_sub_const hfb m
  have hg_lip : IsLip d L g := fun x y => by
    simpa [g, sub_sub_sub_cancel_right] using hf_lip x y
  have hf_int : Integrable f μ := (memLp_two_of_isBoundedMeasurable hfb).integrable one_le_two
  have hg0 : ∫ x, g x ∂μ = 0 := by
    dsimp only [g]
    rw [integral_sub hf_int (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  have hvar : variance f μ = ∫ x, g x ^ 2 ∂μ := by
    have h1 := variance_eq_sub (μ := μ) (memLp_two_of_isBoundedMeasurable hfb)
    have hf2 : Integrable (fun x => f x ^ 2) μ := (memLp_two_of_isBoundedMeasurable hfb).integrable_sq
    have hpt : (fun x => (f x - m) ^ 2) = fun x => (f x ^ 2 - (2 * m) * f x) + m ^ 2 := by
      funext x; ring
    have h12 : Integrable (fun x => f x ^ 2 - (2 * m) * f x) μ :=
      hf2.sub (hf_int.const_mul (2 * m))
    dsimp only [g]
    rw [h1, hpt, integral_add h12 (integrable_const (m ^ 2)),
      integral_sub hf2 (hf_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ x, f x ^ 2 ∂μ) - m ^ 2 = (∫ x, f x ^ 2 ∂μ) - 2 * m * m + m ^ 2
    ring
  have hKg : IsBoundedMeasurable (kernelApply K g) := isBoundedMeasurable_kernelApply K hgb
  have hdir : dirichletForm K μ f =
      (∫ x, g x ^ 2 ∂μ) - ∫ x, g x * kernelApply K g x ∂μ := by
    rw [← dirichletForm_sub_const K hrev hfb m]
    unfold dirichletForm
    have hg2 : Integrable (fun x => g x ^ 2) μ := (memLp_two_of_isBoundedMeasurable hgb).integrable_sq
    have hgKg : Integrable (fun x => g x * kernelApply K g x) μ :=
      (memLp_two_of_isBoundedMeasurable hgb).integrable_mul (memLp_two_of_isBoundedMeasurable hKg)
    have hpt : (fun x => g x * (g x - kernelApply K g x)) =
        fun x => g x ^ 2 - g x * kernelApply K g x := by funext x; ring
    rw [hpt, integral_sub hg2 hgKg]
  rw [hvar, hdir]
  have hl2 := measurable_l2_contraction_of_lipContraction K hrev hD0 hd_diam hr h hL hgb hg_lip hg0
  have hcs := integral_mul_sq_le_of_bounded (μ := μ) hgb hKg
  have hA : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hX : ∫ x, g x * kernelApply K g x ∂μ ≤ r * ∫ x, g x ^ 2 ∂μ := by
    have hsq : (∫ x, g x * kernelApply K g x ∂μ) ^ 2 ≤ (r * ∫ x, g x ^ 2 ∂μ) ^ 2 := by
      calc
        (∫ x, g x * kernelApply K g x ∂μ) ^ 2
            ≤ (∫ x, g x ^ 2 ∂μ) * (∫ x, kernelApply K g x ^ 2 ∂μ) := hcs
        _ ≤ (∫ x, g x ^ 2 ∂μ) * (r ^ 2 * ∫ x, g x ^ 2 ∂μ) := mul_le_mul_of_nonneg_left hl2 hA
        _ = (r * ∫ x, g x ^ 2 ∂μ) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hr hA)).2
  linarith

/-- **Measurable Ollivier Coarse Ricci Spectral Gap (`κ * variance f μ ≤ dirichletForm K μ f`):**
    On ANY measurable probability space `(Ω, μ)` (NO `Fintype Ω` required!), `MeasurableCoarseRicciLB K d κ`
    (`κ ≤ 1`) on a finite-diameter metric `d` yields the exact reversible Dirichlet spectral gap
    `κ * variance f μ ≤ dirichletForm K μ f` for every bounded `d`-Lipschitz measurable `f`. -/
theorem measurable_poincare_of_coarseRicci (K : Kernel Ω Ω) [IsMarkovKernel K]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hrev : IsReversibleKernel K μ)
    {d : Ω → Ω → ℝ} {D : ℝ} (hD0 : 0 ≤ D) (hd_diam : ∀ x y, d x y ≤ D)
    {κ : ℝ} (hκ1 : κ ≤ 1) (hricci : MeasurableCoarseRicciLB K d κ)
    {L : ℝ} (hL : 0 ≤ L) {f : Ω → ℝ} (hfb : IsBoundedMeasurable f) (hf_lip : IsLip d L f) :
    κ * variance f μ ≤ dirichletForm K μ f := by
  have h := measurable_poincare_of_lipContraction K hrev hD0 hd_diam (by linarith : 0 ≤ 1 - κ)
    (measurable_lipContraction_of_coarseRicci K d hricci) hL hfb hf_lip
  simpa using h

end MeasurableOllivier

-- ============================================================================
-- Section 2: Measurable Bubley–Dyer Path Coupling on Continuous SU(2) Lattices
-- ============================================================================

section SU2PathCoupling

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-- Quaternion Euclidean distance on `SU2` is bounded by `2`: `qd u v ≤ 2`. -/
theorem qd_le_two (u v : SU2) : qd u v ≤ 2 := by
  have hsq : qd u v ^ 2 ≤ 4 := by
    rw [qd_sq]
    have h1 : (u.a0 - v.a0) ^ 2 ≤ 2 * (u.a0 ^ 2 + v.a0 ^ 2) := by nlinarith [sq_nonneg (u.a0 + v.a0)]
    have h2 : (u.a1 - v.a1) ^ 2 ≤ 2 * (u.a1 ^ 2 + v.a1 ^ 2) := by nlinarith [sq_nonneg (u.a1 + v.a1)]
    have h3 : (u.a2 - v.a2) ^ 2 ≤ 2 * (u.a2 ^ 2 + v.a2 ^ 2) := by nlinarith [sq_nonneg (u.a2 + v.a2)]
    have h4 : (u.a3 - v.a3) ^ 2 ≤ 2 * (u.a3 ^ 2 + v.a3 ^ 2) := by nlinarith [sq_nonneg (u.a3 + v.a3)]
    linarith [u.norm_sq, v.norm_sq]
  nlinarith [qd_nonneg u v]

/-- Exact `L¹`-quaternion metric on continuous `SU(2)` lattice configurations `Link d s N → SU2`:
    `su2LatticeDist U V := ∑ e : Link d s N, qd (U e) (V e)`. -/
noncomputable def su2LatticeDist (U V : Link d s N → SU2) : ℝ :=
  ∑ e : Link d s N, qd (U e) (V e)

theorem su2LatticeDist_nonneg (U V : Link d s N → SU2) : 0 ≤ su2LatticeDist U V :=
  Finset.sum_nonneg fun _ _ => qd_nonneg _ _

theorem su2LatticeDist_self (U : Link d s N → SU2) : su2LatticeDist U U = 0 := by
  unfold su2LatticeDist
  exact Finset.sum_eq_zero fun _ _ => qd_self _

theorem su2LatticeDist_le_diam (U V : Link d s N → SU2) :
    su2LatticeDist U V ≤ 2 * (Fintype.card (Link d s N) : ℝ) := by
  unfold su2LatticeDist
  calc
    ∑ e : Link d s N, qd (U e) (V e)
        ≤ ∑ _e : Link d s N, (2 : ℝ) := Finset.sum_le_sum fun e _ => qd_le_two (U e) (V e)
    _ = 2 * (Fintype.card (Link d s N) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- 1-link adjacency on continuous `SU(2)` lattice configurations: `U` and `V` differ on at most
    one link `e : Link d s N`. -/
def OneLinkAdj (U V : Link d s N → SU2) : Prop :=
  ∃ e : Link d s N, ∀ e' : Link d s N, e' ≠ e → U e' = V e'

/-- For configurations differing only at link `e`, `su2LatticeDist U V = qd (U e) (V e)`. -/
theorem su2LatticeDist_update (U : Link d s N → SU2) (e : Link d s N) (g : SU2) :
    su2LatticeDist U (Function.update U e g) = qd (U e) g := by
  unfold su2LatticeDist
  rw [Finset.sum_eq_single e]
  · simp [Function.update_self]
  · intro e' _ hne
    simp [Function.update_of_ne hne, qd_self]
  · intro h; exact absurd (Finset.mem_univ e) h

/-- **Measurable Bubley–Dyer Path Coupling on Continuous `SU(2)` Lattice Configurations:**
    If a Markov kernel `K` on `Link d s N → SU2` satisfies the Lipschitz contraction
    `|K f U - K f V| ≤ r * L * su2LatticeDist U V` ONLY on 1-link adjacent pairs `OneLinkAdj U V`,
    then by hybrid-path telescoping over the finite link set `Link d s N`, `K` satisfies the
    GLOBAL `MeasurableLipContraction K su2LatticeDist r` on ALL pairs `(U, V)`! -/
theorem su2_bubley_dyer_lipContraction_of_oneLinkAdj
    (K : Kernel (Link d s N → SU2) (Link d s N → SU2)) {r : ℝ}
    (hadj : ∀ U V : Link d s N → SU2, OneLinkAdj U V →
      ∀ (L : ℝ) (f : (Link d s N → SU2) → ℝ), 0 ≤ L → IsBoundedMeasurable f →
        IsLip su2LatticeDist L f →
        |kernelApply K f U - kernelApply K f V| ≤ r * L * su2LatticeDist U V) :
    MeasurableLipContraction K su2LatticeDist r := by
  classical
  intro L f hL hfb hf U V
  -- Hybrid configuration `hybrid S` equals `V` on `S` and `U` outside `S`.
  let hybrid : Finset (Link d s N) → (Link d s N → SU2) :=
    fun S e => if e ∈ S then V e else U e
  have hstep : ∀ S : Finset (Link d s N),
      |kernelApply K f U - kernelApply K f (hybrid S)| ≤
        r * L * ∑ e ∈ S, qd (U e) (V e) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : hybrid ∅ = U := by funext e; simp [hybrid]
      rw [h0, sub_self, abs_zero, Finset.sum_empty, mul_zero]
    | @insert e₀ S' he₀ ih =>
      have hupd : hybrid (insert e₀ S') = Function.update (hybrid S') e₀ (V e₀) := by
        funext e
        by_cases he : e = e₀
        · subst he; simp [hybrid, Function.update_self]
        · simp [hybrid, he]
      have hadj_step : OneLinkAdj (hybrid S') (hybrid (insert e₀ S')) := by
        refine ⟨e₀, fun e' hne => ?_⟩
        rw [hupd, Function.update_of_ne hne]
      have hdist_step : su2LatticeDist (hybrid S') (hybrid (insert e₀ S')) = qd (U e₀) (V e₀) := by
        rw [hupd, su2LatticeDist_update]
        simp [hybrid, he₀]
      have hone := hadj (hybrid S') (hybrid (insert e₀ S')) hadj_step L f hL hfb hf
      rw [hdist_step] at hone
      have htri : |kernelApply K f U - kernelApply K f (hybrid (insert e₀ S'))| ≤
          |kernelApply K f U - kernelApply K f (hybrid S')| +
          |kernelApply K f (hybrid S') - kernelApply K f (hybrid (insert e₀ S'))| := by
        have hsplit : kernelApply K f U - kernelApply K f (hybrid (insert e₀ S')) =
            (kernelApply K f U - kernelApply K f (hybrid S')) +
            (kernelApply K f (hybrid S') - kernelApply K f (hybrid (insert e₀ S'))) := by ring
        rw [hsplit]
        exact abs_add_le _ _
      rw [Finset.sum_insert he₀, mul_add]
      linarith
  have huniv : hybrid Finset.univ = V := by funext e; simp [hybrid]
  simpa [huniv, su2LatticeDist] using hstep Finset.univ

/-- Adjacent-pair 1-link measurable coupling contraction (Bubley–Dyer hypothesis on `Link d s N → SU2`). -/
def SU2OneLinkPathCouplingLB
    (K : Kernel (Link d s N → SU2) (Link d s N → SU2)) (κ : ℝ) : Prop :=
  ∀ U V : Link d s N → SU2, OneLinkAdj U V →
    ∃ π : Measure ((Link d s N → SU2) × (Link d s N → SU2)),
      IsMeasurableCoupling K U V π ∧
      Integrable (fun z => su2LatticeDist z.1 z.2) π ∧
      ∫ z, su2LatticeDist z.1 z.2 ∂π ≤ (1 - κ) * su2LatticeDist U V

/-- **Measurable Bubley–Dyer Path Coupling ⇒ Global `L²(μ)` Spectral Gap on Continuous `SU(2)` Lattices:**
    If a `μ`-reversible Markov kernel `K` on `Link d s N → SU2` satisfies 1-link adjacent `W₁`
    contraction `SU2OneLinkPathCouplingLB K κ` (`κ ≤ 1`), then `K` satisfies:
    1. Global Lipschitz contraction `MeasurableLipContraction K su2LatticeDist (1 - κ)` on ALL pairs,
    2. Global reversible Dirichlet spectral gap `κ * variance f μ ≤ dirichletForm K μ f` for every
       bounded `su2LatticeDist`-Lipschitz measurable observable `f`! -/
theorem su2_bubley_dyer_path_coupling_spectral_gap
    (K : Kernel (Link d s N → SU2) (Link d s N → SU2)) [IsMarkovKernel K]
    {μ : Measure (Link d s N → SU2)} [IsProbabilityMeasure μ]
    (hrev : IsReversibleKernel K μ)
    {κ : ℝ} (hκ1 : κ ≤ 1) (hpc : SU2OneLinkPathCouplingLB K κ) :
    MeasurableLipContraction K su2LatticeDist (1 - κ) ∧
    ∀ {L : ℝ} {f : (Link d s N → SU2) → ℝ}, 0 ≤ L →
      IsBoundedMeasurable f → IsLip su2LatticeDist L f →
      κ * variance f μ ≤ dirichletForm K μ f := by
  have hlip : MeasurableLipContraction K su2LatticeDist (1 - κ) := by
    refine su2_bubley_dyer_lipContraction_of_oneLinkAdj K fun U V hadj L f hL hfb hf => ?_
    obtain ⟨π, hπ, hd_int, hcd⟩ := hpc U V hadj
    calc
      |kernelApply K f U - kernelApply K f V|
          ≤ L * ∫ z, su2LatticeDist z.1 z.2 ∂π :=
            abs_kernelApply_sub_le_of_coupling K su2LatticeDist hπ hd_int hL hfb hf
      _ ≤ L * ((1 - κ) * su2LatticeDist U V) := mul_le_mul_of_nonneg_left hcd hL
      _ = (1 - κ) * L * su2LatticeDist U V := by ring
  refine ⟨hlip, fun {L f} hL hfb hf => ?_⟩
  have hpoinc := measurable_poincare_of_lipContraction K hrev
    (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card (Link d s N) : ℝ))
    su2LatticeDist_le_diam (by linarith : 0 ≤ 1 - κ) hlip hL hfb hf
  simpa using hpoinc

end SU2PathCoupling

-- ============================================================================
-- Section 3: Wall 2 Unified Bridge (Path Coupling + Harris + Martinelli)
-- ============================================================================

section Wall2Unified

/-- **Wall 2 Unified Contraction-to-Gap Bridge:**
    Simultaneously packages:
    1. Measurable Bubley–Dyer 1-link path coupling ⇒ global `L²(μ)` spectral gap
       `κ * variance f μ ≤ dirichletForm K μ f` on continuous `SU(2)` lattice configurations
       `Link d s N → SU2`,
    2. Harris good-exterior shell mixture TV contraction `< bulkScreeningThreshold = 1 / 24`
       (`good_exterior_mixture_dobrushin_lt_bulkThreshold`), and
    3. Measurable Martinelli multiscale uniform Poincaré gap `(c0 * exp Ssum)⁻¹ > 0`
       (`multiscale_uniform_poincare_measure`). -/
theorem su2_coarseRicci_pathCoupling_harris_and_martinelli_bridge
    {d s N : ℕ} [NeZero s] [NeZero N]
    (K : Kernel (Link d s N → SU2) (Link d s N → SU2)) [IsMarkovKernel K]
    {μ : Measure (Link d s N → SU2)} [IsProbabilityMeasure μ]
    (hrev : IsReversibleKernel K μ)
    {κ : ℝ} (hκ1 : κ ≤ 1) (hpc : SU2OneLinkPathCouplingLB K κ)
    {Ξ S_fin : Type*} [Fintype Ξ] [Fintype S_fin] [DecidableEq S_fin]
    (ρ : Ξ → ℝ) (hρ0 : ∀ ξ, 0 ≤ ρ ξ) (hρ1 : ∑ ξ, ρ ξ = 1)
    (Q : Ξ → Matrix S_fin S_fin ℝ) (hQ : ∀ ξ, Q ξ ∈ Matrix.rowStochastic ℝ S_fin)
    (G_ext : Finset Ξ) (p α : ℝ) (hα : 0 ≤ α) (hp : p ≤ ∑ ξ ∈ G_ext, ρ ξ)
    (ν : Ξ → S_fin → ℝ) (hν1 : ∀ ξ, ∑ y, ν ξ y = 1)
    (hmin : ∀ ξ ∈ G_ext, ∀ x y, α * ν ξ y ≤ Q ξ x y)
    (hpa : 23 / 24 < p * α)
    {ι Ω_m : Type*} [DecidableEq ι]
    (S_m : MeasurableBlockVarianceSystem ι Ω_m)
    (Level : ℕ → Finset ι → Prop) {c0 : ℝ} (hc0 : 0 < c0)
    {ε : ℕ → ℝ} {k : ℕ → ℕ} (hε0 : ∀ n, 0 ≤ ε n) (hε : ∀ n, ε n ≤ 1 / 2) (hk : ∀ n, 0 < k n)
    {Ssum : ℝ} (hsum : ∀ n, ∑ m ∈ Finset.range n, (2 * ε m + 1 / (k m : ℝ)) ≤ Ssum)
    (hbase : ∀ W, Level 0 W → UnifPoincareMeas S_m W c0)
    (hstep : ∀ n W, Level (n + 1) W → GoodSplitMeas S_m (Level n) W (k n) (ε n)) :
    (∀ {L : ℝ} {f : (Link d s N → SU2) → ℝ}, 0 ≤ L →
      IsBoundedMeasurable f → IsLip su2LatticeDist L f →
      κ * variance f μ ≤ dirichletForm K μ f) ∧
    (∀ x x' : S_fin,
      (1 / 2 : ℝ) * ∑ w, |mixture ρ Q x w - mixture ρ Q x' w| < bulkScreeningThreshold) ∧
    (0 < (c0 * Real.exp Ssum)⁻¹ ∧
      ∀ n W, Level n W → UnifPoincareMeas S_m W (c0 * Real.exp Ssum)) :=
  ⟨(su2_bubley_dyer_path_coupling_spectral_gap K hrev hκ1 hpc).2,
   fun x x' => good_exterior_mixture_dobrushin_lt_bulkThreshold ρ hρ0 hρ1 Q hQ G_ext p α hα hp
     ν hν1 hmin hpa x x',
   multiscale_uniform_poincare_measure S_m Level hc0 hε0 hε hk hsum hbase hstep⟩

end Wall2Unified

#print axioms abs_kernelApply_sub_le_of_coupling
#print axioms measurable_lipContraction_of_coarseRicci
#print axioms measurable_l2_contraction_of_lipContraction
#print axioms measurable_l2_iter_contraction_of_coarseRicci
#print axioms measurable_poincare_of_lipContraction
#print axioms measurable_poincare_of_coarseRicci
#print axioms qd_le_two
#print axioms su2LatticeDist_le_diam
#print axioms su2_bubley_dyer_lipContraction_of_oneLinkAdj
#print axioms su2_bubley_dyer_path_coupling_spectral_gap
#print axioms su2_coarseRicci_pathCoupling_harris_and_martinelli_bridge

end MathIR.YM.SU2CoarseRicciPathCouplingSpectralGapBridge
