/-
  MathIR/YM/SU2WilsonConditionalExpectationOperator.lean
  ------------------------------------------------------
  Actual Single-Link Conditional Expectation Operators `E_i`, Exact DLR Tower Law,
  Self-Adjoint Projection, Law of Total Variance, and Unconditional Single-Link
  Oscillation Dobrushin Contraction on the Canonical 4D `SU(2)` Wilson Probability
  Space (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero warnings,
  standard axioms only).

  Constructive Yang–Mills Stage 1A (Categories C & D, Priorities B & C of
  `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`):
  Directly constructs the actual single-link conditional expectation operators `E_i`
  on the canonical product-Haar `SU(2)` Wilson measure
  `wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)` from
  `MathIR.YM.SU2PhysicalWilsonMeasure`, reusing the sharp tilted-measure total-variation
  inequality `abs_tiltedExpect_sub_le_quarter_osc` / `abs_tiltedExpect_sub_le_tanh` from
  `MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap` with zero duplication:

  1. **Actual Single-Link Conditional Expectation Operator `condExpectLink β L i f` (`E_i f`):**
     - `condZLink β L i U := ∫ u, wilsonBoltzmann β L (Function.update U i u) ∂canonicalHaarSU2`
     - `condExpectLink β L i f U := (∫ u, f (Function.update U i u) * wilsonBoltzmann β L (Function.update U i u) ∂canonicalHaarSU2) / condZLink β L i U`
     - Proved unconditionally:
       * `condZLink_bounds` (`exp(-|β| * L.P) ≤ condZLink ≤ exp(|β| * L.P)`) and `condZLink_pos`
       * `condExpectLink_update_self` (exact independence of link `i`)
       * `condExpectLink_idempotent` (`E_i (E_i f) = E_i f`)
       * `condExpectLink_continuous` (`Continuous f → Continuous (E_i f)`)
       * `condExpectLink_bounds` (`a ≤ f ≤ b → a ≤ E_i f ≤ b`)
       * `condExpectLink_const` (`E_i c = c`)
       * `condExpectLink_mul_indep` (`g` independent of `i` → `E_i (g * f) = g * E_i f`)
  2. **Exact DLR Tower Law, Self-Adjoint Projection & Law of Total Variance:**
     - Derived directly via `MeasurableEquiv.piFinSuccAbove`, `measurePreserving_piFinSuccAbove`,
       and `integral_prod` (Fubini on `prodHaarMeasure L.E canonicalHaarSU2`) for all continuous
       `f, g : GaugeConfig L.E → ℝ`:
       * `wilsonExpect_condExpectLink` & `integral_wilsonMeasure_condExpectLink` (Exact DLR Tower Law)
       * `wilsonExpect_mul_condExpectLink` (Exact Projection / Self-Adjointness)
       * `wilsonCovCan_condExpectLink_left` (`Cov(E_i f, g) = Cov(f, g)` for `i`-independent `g`)
       * `wilson_law_of_total_variance` (`Var(f) = Var(E_i f) + E[Var_i(f)]`)
  3. **Exact Single-Link Oscillation & Unconditional Dobrushin Contraction on `E_i`:**
     - `plaqUsesLink`, `sharedPlaqCount`, and exact single-link oscillation `linkOsc f j`.
     - `linkOsc_condExpectLink_self`: `linkOsc (E_i f) i = 0`.
     - `linkOsc_condExpectLink_ne_tanh` & `linkOsc_condExpectLink_ne` (UNCONDITIONAL):
       for every continuous `f` and `i ≠ j`,
         `linkOsc (E_i f) j ≤ linkOsc f j + Real.tanh (|β| * sharedPlaqCount L i j) * linkOsc f i`
         `                  ≤ linkOsc f j + (|β| * sharedPlaqCount L i j) * linkOsc f i`.

  `what_it_does_not_establish`:
  - Establishes the single-link conditional expectation operator algebra, exact DLR tower/variance
    identities, and single-step oscillation contraction on finite lattices `L : FiniteLattice`;
    does NOT yet iterate the sweep `E_{i₁} ∘ ⋯ ∘ E_{i_m}` into global covariance decay,
    infinite-volume uniqueness, or continuum mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap

namespace MathIR.YM.SU2WilsonConditionalExpectationOperator

noncomputable section

-- ============================================================================
-- Section 0: Basic Continuity, Compactness & Integrability Helpers on `GaugeConfig`
-- ============================================================================

lemma continuous_update_prod {E : ℕ} (i : Fin E) :
    Continuous (fun p : GaugeConfig E × SU2 => Function.update p.1 i p.2) := by
  rw [continuous_pi_iff]
  intro k
  by_cases hk : k = i
  · subst hk
    simpa [Function.update_self] using (continuous_snd : Continuous fun p : GaugeConfig E × SU2 => p.2)
  · have hfun : (fun p : GaugeConfig E × SU2 => Function.update p.1 i p.2 k) =
        (fun U : GaugeConfig E => U k) ∘ Prod.fst := by
      funext p
      simp [Function.update_of_ne hk]
    rw [hfun]
    exact (continuous_apply k).comp continuous_fst

lemma continuous_update_link {E : ℕ} (i : Fin E) (U : GaugeConfig E) :
    Continuous (fun u : SU2 => Function.update U i u) :=
  (continuous_update_prod i).comp (continuous_const.prodMk continuous_id)

lemma continuous_update_config {E : ℕ} (i : Fin E) (u : SU2) :
    Continuous (fun U : GaugeConfig E => Function.update U i u) :=
  (continuous_update_prod i).comp (continuous_id.prodMk continuous_const)

lemma exists_bound_of_continuous_config {E : ℕ} {f : GaugeConfig E → ℝ} (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ U : GaugeConfig E, |f U| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun U => ?_⟩
  have hU : |f U| ≤ C := by
    simpa [Real.norm_eq_abs] using hC U (Set.mem_univ U)
  exact le_trans hU (le_max_left _ _)

lemma integrable_of_continuous_config {E : ℕ} (μ : Measure (GaugeConfig E))
    [IsProbabilityMeasure μ] {f : GaugeConfig E → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨M, _, hM⟩ := exists_bound_of_continuous_config hf
  refine Integrable.of_bound hf.measurable.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun U => ?_)
  simpa [Real.norm_eq_abs] using hM U

lemma integrable_of_continuous_su2 (μ : Measure SU2) [IsProbabilityMeasure μ]
    {g : SU2 → ℝ} (hg : Continuous g) :
    Integrable g μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun u => hC u (Set.mem_univ u))

lemma continuous_integral_of_continuous_prod {E : ℕ}
    {F : GaugeConfig E → SU2 → ℝ}
    (hF : Continuous (fun p : GaugeConfig E × SU2 => F p.1 p.2)) :
    Continuous (fun U : GaugeConfig E => ∫ u, F U u ∂canonicalHaarSU2) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  refine MeasureTheory.continuous_of_dominated
    (bound := fun _ : SU2 => C)
    (fun U => (hF.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable)
    (fun U => Filter.Eventually.of_forall fun u => hC (U, u) (Set.mem_univ _))
    (integrable_const C)
    (Filter.Eventually.of_forall fun u => hF.comp (continuous_id.prodMk continuous_const))

-- ============================================================================
-- Section 1: Actual Single-Link Conditional Expectation Operator `condExpectLink`
-- ============================================================================

/-- Single-link conditional partition function
    `Z_i(U) = ∫ exp(S_W(β, U[i ↦ u])) dH(u)` on the canonical bi-invariant Haar measure. -/
def condZLink (β : ℝ) (L : FiniteLattice) (i : Fin L.E) (U : GaugeConfig L.E) : ℝ :=
  ∫ u, wilsonBoltzmann β L (Function.update U i u) ∂canonicalHaarSU2

/-- Actual single-link conditional expectation operator `E_i f` on the canonical
    finite-volume `SU(2)` Wilson probability space:
    `(E_i f)(U) = (∫ f(U[i ↦ u]) exp(S_W(β, U[i ↦ u])) dH(u)) / Z_i(U)`. -/
def condExpectLink (β : ℝ) (L : FiniteLattice) (i : Fin L.E)
    (f : GaugeConfig L.E → ℝ) (U : GaugeConfig L.E) : ℝ :=
  (∫ u, f (Function.update U i u) * wilsonBoltzmann β L (Function.update U i u) ∂canonicalHaarSU2) /
    condZLink β L i U

lemma integrable_boltzmann_update (β : ℝ) (L : FiniteLattice) (i : Fin L.E) (U : GaugeConfig L.E) :
    Integrable (fun u : SU2 => wilsonBoltzmann β L (Function.update U i u)) canonicalHaarSU2 :=
  integrable_of_continuous_su2 canonicalHaarSU2
    ((continuous_wilsonBoltzmann β L).comp (continuous_update_link i U))

/-- Explicit uniform two-sided bounds on the single-link conditional partition function:
    `exp(-|β| * L.P) ≤ condZLink β L i U ≤ exp(|β| * L.P)`. -/
theorem condZLink_bounds (β : ℝ) (L : FiniteLattice) (i : Fin L.E) (U : GaugeConfig L.E) :
    Real.exp (-|β| * (L.P : ℝ)) ≤ condZLink β L i U ∧
      condZLink β L i U ≤ Real.exp (|β| * (L.P : ℝ)) := by
  have hint := integrable_boltzmann_update β L i U
  constructor
  · have hconst : ∫ _u, Real.exp (-|β| * (L.P : ℝ)) ∂canonicalHaarSU2 =
        Real.exp (-|β| * (L.P : ℝ)) := by simp
    rw [← hconst]
    exact integral_mono (integrable_const _) hint
      (fun u => (wilsonBoltzmann_bounds β L (Function.update U i u)).1)
  · have hconst : ∫ _u, Real.exp (|β| * (L.P : ℝ)) ∂canonicalHaarSU2 =
        Real.exp (|β| * (L.P : ℝ)) := by simp
    rw [← hconst]
    exact integral_mono hint (integrable_const _)
      (fun u => (wilsonBoltzmann_bounds β L (Function.update U i u)).2)

/-- Strict positivity of the single-link conditional partition function `condZLink β L i U > 0`. -/
theorem condZLink_pos (β : ℝ) (L : FiniteLattice) (i : Fin L.E) (U : GaugeConfig L.E) :
    0 < condZLink β L i U :=
  lt_of_lt_of_le (Real.exp_pos _) (condZLink_bounds β L i U).1

lemma condZLink_update_self (β : ℝ) (L : FiniteLattice) (i : Fin L.E)
    (U : GaugeConfig L.E) (u : SU2) :
    condZLink β L i (Function.update U i u) = condZLink β L i U := by
  unfold condZLink
  congr 1
  funext w
  rw [Function.update_idem]

/-- Exact independence of `condExpectLink β L i f` from link `i`. -/
theorem condExpectLink_update_self (β : ℝ) (L : FiniteLattice) (i : Fin L.E)
    (f : GaugeConfig L.E → ℝ) (U : GaugeConfig L.E) (u : SU2) :
    condExpectLink β L i f (Function.update U i u) = condExpectLink β L i f U := by
  unfold condExpectLink
  rw [condZLink_update_self]
  congr 2
  funext w
  rw [Function.update_idem]

/-- `condExpectLink` preserves constants: `E_i (fun _ => c) U = c`. -/
theorem condExpectLink_const (β : ℝ) (L : FiniteLattice) (i : Fin L.E)
    (c : ℝ) (U : GaugeConfig L.E) :
    condExpectLink β L i (fun _ => c) U = c := by
  unfold condExpectLink
  rw [integral_const_mul]
  change (c * condZLink β L i U) / condZLink β L i U = c
  exact mul_div_cancel_right₀ c (condZLink_pos β L i U).ne'

/-- Pull-out property for `i`-independent factors:
    if `g` is independent of link `i`, then `E_i (g * f) U = g U * E_i f U`. -/
theorem condExpectLink_mul_indep (β : ℝ) (L : FiniteLattice) (i : Fin L.E)
    {g f : GaugeConfig L.E → ℝ}
    (hg : ∀ U u, g (Function.update U i u) = g U) (U : GaugeConfig L.E) :
    condExpectLink β L i (fun V => g V * f V) U = g U * condExpectLink β L i f U := by
  unfold condExpectLink
  have hrew :
      (fun u : SU2 =>
        (g (Function.update U i u) * f (Function.update U i u)) *
          wilsonBoltzmann β L (Function.update U i u)) =
      fun u : SU2 =>
        g U * (f (Function.update U i u) * wilsonBoltzmann β L (Function.update U i u)) := by
    funext u
    rw [hg U u, mul_assoc]
  rw [hrew, integral_const_mul, mul_div_assoc]

/-- Exact idempotence of the single-link conditional expectation operator:
    `E_i (E_i f) U = E_i f U`. -/
theorem condExpectLink_idempotent (β : ℝ) (L : FiniteLattice) (i : Fin L.E)
    (f : GaugeConfig L.E → ℝ) (U : GaugeConfig L.E) :
    condExpectLink β L i (condExpectLink β L i f) U = condExpectLink β L i f U := by
  have hmul := condExpectLink_mul_indep β L i (g := condExpectLink β L i f) (f := fun _ => 1)
    (fun V u => condExpectLink_update_self β L i f V u) U
  simpa [condExpectLink_const] using hmul

/-- Continuity of `condZLink β L i` on the compact configuration space `GaugeConfig L.E`. -/
theorem condZLink_continuous (β : ℝ) (L : FiniteLattice) (i : Fin L.E) :
    Continuous (condZLink β L i) :=
  continuous_integral_of_continuous_prod
    ((continuous_wilsonBoltzmann β L).comp (continuous_update_prod i))

/-- Continuity preservation: `E_i` maps `C(GaugeConfig L.E, ℝ)` into itself. -/
theorem condExpectLink_continuous (β : ℝ) (L : FiniteLattice) (i : Fin L.E)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    Continuous (condExpectLink β L i f) := by
  unfold condExpectLink
  have hnum : Continuous (fun U : GaugeConfig L.E =>
      ∫ u, f (Function.update U i u) * wilsonBoltzmann β L (Function.update U i u)
        ∂canonicalHaarSU2) :=
    continuous_integral_of_continuous_prod
      ((hf.comp (continuous_update_prod i)).mul
        ((continuous_wilsonBoltzmann β L).comp (continuous_update_prod i)))
  exact hnum.div (condZLink_continuous β L i) (fun U => (condZLink_pos β L i U).ne')

/-- Order/range preservation of `condExpectLink`: if `f` is measurable and `a ≤ f ≤ b`
    everywhere, then `a ≤ E_i f ≤ b` everywhere. -/
theorem condExpectLink_bounds (β : ℝ) (L : FiniteLattice) (i : Fin L.E)
    {f : GaugeConfig L.E → ℝ} {a b : ℝ}
    (hf : Measurable f) (hbd : ∀ U, a ≤ f U ∧ f U ≤ b) (U : GaugeConfig L.E) :
    a ≤ condExpectLink β L i f U ∧ condExpectLink β L i f U ≤ b := by
  have hZpos : 0 < condZLink β L i U := condZLink_pos β L i U
  have hint_w := integrable_boltzmann_update β L i U
  have hint_fw : Integrable
      (fun u : SU2 => f (Function.update U i u) * wilsonBoltzmann β L (Function.update U i u))
      canonicalHaarSU2 := by
    have hmeas : Measurable
        (fun u : SU2 => f (Function.update U i u) * wilsonBoltzmann β L (Function.update U i u)) :=
      (hf.comp (continuous_update_link i U).measurable).mul
        ((continuous_wilsonBoltzmann β L).comp (continuous_update_link i U)).measurable
    set M : ℝ := max |a| |b|
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (M * Real.exp (|β| * (L.P : ℝ))) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann_pos β L _)]
    have hf_abs : |f (Function.update U i u)| ≤ M := by
      have hlu := hbd (Function.update U i u)
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 : -|a| ≤ a := neg_abs_le a
        have h2 : |a| ≤ M := le_max_left _ _
        linarith
      · have h1 : b ≤ |b| := le_abs_self b
        have h2 : |b| ≤ M := le_max_right _ _
        linarith
    exact mul_le_mul hf_abs (wilsonBoltzmann_bounds β L _).2 (wilsonBoltzmann_pos β L _).le hM_nn
  unfold condExpectLink
  constructor
  · rw [le_div_iff₀ hZpos]
    have hlhs : a * condZLink β L i U =
        ∫ u, a * wilsonBoltzmann β L (Function.update U i u) ∂canonicalHaarSU2 := by
      unfold condZLink
      rw [integral_const_mul]
    rw [hlhs]
    exact integral_mono (hint_w.const_mul a) hint_fw fun u =>
      mul_le_mul_of_nonneg_right (hbd (Function.update U i u)).1 (wilsonBoltzmann_pos β L _).le
  · rw [div_le_iff₀ hZpos]
    have hrhs : b * condZLink β L i U =
        ∫ u, b * wilsonBoltzmann β L (Function.update U i u) ∂canonicalHaarSU2 := by
      unfold condZLink
      rw [integral_const_mul]
    rw [hrhs]
    exact integral_mono hint_fw (hint_w.const_mul b) fun u =>
      mul_le_mul_of_nonneg_right (hbd (Function.update U i u)).2 (wilsonBoltzmann_pos β L _).le

-- ============================================================================
-- Section 2: Exact DLR Tower Law, Self-Adjoint Projection & Law of Total Variance
-- ============================================================================

/-- Fubini/disintegration identity on `prodHaarMeasure E canonicalHaarSU2` via
    `MeasurableEquiv.piFinSuccAbove`: for every continuous `F : GaugeConfig E → ℝ` and
    every link `i : Fin E`, integrating `F` over `prodHaarMeasure E canonicalHaarSU2` equals
    first integrating out link `i` against `canonicalHaarSU2` and then integrating over
    `prodHaarMeasure E canonicalHaarSU2`. -/
private lemma integral_prodHaar_eq_integral_update_succ (n : ℕ) (i : Fin (n + 1))
    {F : GaugeConfig (n + 1) → ℝ} (hF : Continuous F) :
    ∫ U, F U ∂(prodHaarMeasure (n + 1) canonicalHaarSU2) =
      ∫ U, (∫ u, F (Function.update U i u) ∂canonicalHaarSU2)
        ∂(prodHaarMeasure (n + 1) canonicalHaarSU2) := by
  let e : GaugeConfig (n + 1) ≃ᵐ SU2 × GaugeConfig n :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => SU2) i
  have hmp : MeasurePreserving e
      (prodHaarMeasure (n + 1) canonicalHaarSU2)
      (canonicalHaarSU2.prod (prodHaarMeasure n canonicalHaarSU2)) := by
    unfold prodHaarMeasure
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => canonicalHaarSU2) i
  have hmp_symm : MeasurePreserving e.symm
      (canonicalHaarSU2.prod (prodHaarMeasure n canonicalHaarSU2))
      (prodHaarMeasure (n + 1) canonicalHaarSU2) :=
    hmp.symm e
  have hcont_symm : Continuous (e.symm : SU2 × GaugeConfig n → GaugeConfig (n + 1)) := by
    rw [continuous_pi_iff]
    intro k
    change Continuous (fun p : SU2 × GaugeConfig n =>
      Fin.insertNth (α := fun _ => SU2) i p.1 p.2 k)
    by_cases hk : k = i
    · subst hk
      simpa [Fin.insertNth_apply_same] using
        (continuous_fst : Continuous fun p : SU2 × GaugeConfig n => p.1)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      have hfun : (fun p : SU2 × GaugeConfig n =>
            Fin.insertNth (α := fun _ => SU2) i p.1 p.2 (i.succAbove j)) =
          (fun V : GaugeConfig n => V j) ∘ Prod.snd := by
        funext p
        simp [Fin.insertNth_apply_succAbove]
      rw [hfun]
      exact (continuous_apply j).comp continuous_snd
  have hF_pull :
      ∫ U, F U ∂(prodHaarMeasure (n + 1) canonicalHaarSU2) =
        ∫ p : SU2 × GaugeConfig n, F (e.symm p)
          ∂(canonicalHaarSU2.prod (prodHaarMeasure n canonicalHaarSU2)) := by
    conv_lhs => rw [← hmp_symm.map_eq]
    exact integral_map hmp_symm.measurable.aemeasurable hF.measurable.aestronglyMeasurable
  have hF_prod_int : Integrable (fun p : SU2 × GaugeConfig n => F (e.symm p))
      (canonicalHaarSU2.prod (prodHaarMeasure n canonicalHaarSU2)) := by
    obtain ⟨M, _, hM⟩ := exists_bound_of_continuous_config hF
    refine Integrable.of_bound (hF.comp hcont_symm).measurable.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p => ?_)
    simpa [Real.norm_eq_abs] using hM (e.symm p)
  set G : GaugeConfig (n + 1) → ℝ := fun U => ∫ u, F (Function.update U i u) ∂canonicalHaarSU2
  have hG_cont : Continuous G :=
    continuous_integral_of_continuous_prod (hF.comp (continuous_update_prod i))
  have hG_pull :
      ∫ U, G U ∂(prodHaarMeasure (n + 1) canonicalHaarSU2) =
        ∫ p : SU2 × GaugeConfig n, G (e.symm p)
          ∂(canonicalHaarSU2.prod (prodHaarMeasure n canonicalHaarSU2)) := by
    conv_lhs => rw [← hmp_symm.map_eq]
    exact integral_map hmp_symm.measurable.aemeasurable hG_cont.measurable.aestronglyMeasurable
  have hG_prod_int : Integrable (fun p : SU2 × GaugeConfig n => G (e.symm p))
      (canonicalHaarSU2.prod (prodHaarMeasure n canonicalHaarSU2)) := by
    obtain ⟨M, _, hM⟩ := exists_bound_of_continuous_config hG_cont
    refine Integrable.of_bound (hG_cont.comp hcont_symm).measurable.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p => ?_)
    simpa [Real.norm_eq_abs] using hM (e.symm p)
  have hupdate_symm : ∀ (v u : SU2) (V : GaugeConfig n),
      Function.update (e.symm (v, V)) i u = e.symm (u, V) := by
    intro v u V
    funext k
    change Function.update (Fin.insertNth (α := fun _ => SU2) i v V) i u k =
      Fin.insertNth (α := fun _ => SU2) i u V k
    by_cases hk : k = i
    · subst hk
      simp [Function.update_self, Fin.insertNth_apply_same]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simp [Fin.insertNth_apply_succAbove]
  rw [hF_pull, hG_pull, integral_prod_symm _ hF_prod_int, integral_prod_symm _ hG_prod_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  have hG_const : ∀ v : SU2, G (e.symm (v, V)) = ∫ u, F (e.symm (u, V)) ∂canonicalHaarSU2 := by
    intro v
    dsimp [G]
    congr 1
    funext u
    rw [hupdate_symm v u V]
  simp_rw [hG_const]
  simp [integral_const, probReal_univ]

/-- General Fubini/disintegration identity on `prodHaarMeasure E canonicalHaarSU2`
    for arbitrary `E : ℕ` and `i : Fin E`. -/
theorem integral_prodHaar_eq_integral_update {E : ℕ} (i : Fin E)
    {F : GaugeConfig E → ℝ} (hF : Continuous F) :
    ∫ U, F U ∂(prodHaarMeasure E canonicalHaarSU2) =
      ∫ U, (∫ u, F (Function.update U i u) ∂canonicalHaarSU2)
        ∂(prodHaarMeasure E canonicalHaarSU2) := by
  cases E with
  | zero => exact Fin.elim0 i
  | succ n => exact integral_prodHaar_eq_integral_update_succ n i hF

/-- **Exact DLR Tower Property on the Canonical `SU(2)` Wilson Measure (`wilsonExpect` form):**
    For every continuous observable `f : GaugeConfig L.E → ℝ` and every link `i : Fin L.E`,
    `⟨E_i f⟩_{β,L} = ⟨f⟩_{β,L}`. -/
theorem wilsonExpect_condExpectLink (β : ℝ) (L : FiniteLattice) (i : Fin L.E)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    wilsonExpect β L (prodHaarMeasure L.E canonicalHaarSU2) (condExpectLink β L i f) =
      wilsonExpect β L (prodHaarMeasure L.E canonicalHaarSU2) f := by
  unfold wilsonExpect
  congr 1
  have hcont_lhs : Continuous (fun U : GaugeConfig L.E =>
      condExpectLink β L i f U * wilsonBoltzmann β L U) :=
    (condExpectLink_continuous β L i hf).mul (continuous_wilsonBoltzmann β L)
  have hcont_rhs : Continuous (fun U : GaugeConfig L.E =>
      f U * wilsonBoltzmann β L U) :=
    hf.mul (continuous_wilsonBoltzmann β L)
  rw [integral_prodHaar_eq_integral_update i hcont_lhs,
      integral_prodHaar_eq_integral_update i hcont_rhs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  have hrew :
      (fun u : SU2 =>
        condExpectLink β L i f (Function.update U i u) *
          wilsonBoltzmann β L (Function.update U i u)) =
      fun u : SU2 =>
        condExpectLink β L i f U * wilsonBoltzmann β L (Function.update U i u) := by
    funext u
    rw [condExpectLink_update_self]
  rw [hrew, integral_const_mul]
  change condExpectLink β L i f U * condZLink β L i U = _
  unfold condExpectLink
  exact div_mul_cancel₀ _ (condZLink_pos β L i U).ne'

/-- **Exact DLR Tower Property in Measure-Integral Form:**
    `∫ U, condExpectLink β L i f U ∂(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2))`
      `= ∫ U, f U ∂(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2))`. -/
theorem integral_wilsonMeasure_condExpectLink (β : ℝ) (L : FiniteLattice) (i : Fin L.E)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    ∫ U, condExpectLink β L i f U ∂(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)) =
      ∫ U, f U ∂(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)) := by
  rw [integral_wilsonMeasure_eq_wilsonExpect, integral_wilsonMeasure_eq_wilsonExpect]
  exact wilsonExpect_condExpectLink β L i hf

/-- **Exact Projection / Self-Adjointness of `E_i` on the Canonical Wilson Measure:**
    If `g` is continuous and independent of link `i`, then
    `⟨(E_i f) * g⟩_{β,L} = ⟨f * g⟩_{β,L}`. -/
theorem wilsonExpect_mul_condExpectLink (β : ℝ) (L : FiniteLattice) (i : Fin L.E)
    {f g : GaugeConfig L.E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hg_indep : ∀ U u, g (Function.update U i u) = g U) :
    wilsonExpect β L (prodHaarMeasure L.E canonicalHaarSU2)
        (fun U => condExpectLink β L i f U * g U) =
      wilsonExpect β L (prodHaarMeasure L.E canonicalHaarSU2) (fun U => f U * g U) := by
  have h1 : (fun U => condExpectLink β L i f U * g U) =
      condExpectLink β L i (fun V => g V * f V) := by
    funext U
    rw [mul_comm, condExpectLink_mul_indep β L i hg_indep U]
  have h2 : (fun U => g U * f U) = (fun U => f U * g U) := by
    funext U; ring
  have hgf_cont : Continuous (fun V => g V * f V) := hg.mul hf
  rw [h1, wilsonExpect_condExpectLink β L i hgf_cont, h2]

/-- Canonical finite-volume Wilson covariance
    `Cov_{β,L}(f, g) = ⟨f * g⟩_{β,L} - ⟨f⟩_{β,L} * ⟨g⟩_{β,L}`. -/
def wilsonCovCan (β : ℝ) (L : FiniteLattice) (f g : GaugeConfig L.E → ℝ) : ℝ :=
  wilsonExpect β L (prodHaarMeasure L.E canonicalHaarSU2) (fun U => f U * g U) -
    wilsonExpect β L (prodHaarMeasure L.E canonicalHaarSU2) f *
      wilsonExpect β L (prodHaarMeasure L.E canonicalHaarSU2) g

/-- **Exact Covariance Projection Property:**
    If `g` is continuous and independent of link `i`, then `Cov(E_i f, g) = Cov(f, g)`. -/
theorem wilsonCovCan_condExpectLink_left (β : ℝ) (L : FiniteLattice) (i : Fin L.E)
    {f g : GaugeConfig L.E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hg_indep : ∀ U u, g (Function.update U i u) = g U) :
    wilsonCovCan β L (condExpectLink β L i f) g = wilsonCovCan β L f g := by
  unfold wilsonCovCan
  rw [wilsonExpect_mul_condExpectLink β L i hf hg hg_indep,
      wilsonExpect_condExpectLink β L i hf]

/-- Conditional variance at link `i`:
    `Var_i(f)(U) = E_i((f - E_i f)^2)(U)`. -/
def condVarLink (β : ℝ) (L : FiniteLattice) (i : Fin L.E)
    (f : GaugeConfig L.E → ℝ) (U : GaugeConfig L.E) : ℝ :=
  condExpectLink β L i (fun V => (f V - condExpectLink β L i f V) ^ 2) U

/-- **Exact Law of Total Variance on the Canonical `SU(2)` Wilson Probability Space:**
    For every continuous observable `f : GaugeConfig L.E → ℝ` and every link `i : Fin L.E`,
    `Var_{β,L}(f) = Var_{β,L}(E_i f) + ⟨Var_i(f)⟩_{β,L}`. -/
theorem wilson_law_of_total_variance (β : ℝ) (L : FiniteLattice) (i : Fin L.E)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    wilsonCovCan β L f f =
      wilsonCovCan β L (condExpectLink β L i f) (condExpectLink β L i f) +
        wilsonExpect β L (prodHaarMeasure L.E canonicalHaarSU2) (condVarLink β L i f) := by
  set π := prodHaarMeasure L.E canonicalHaarSU2
  set Ef := condExpectLink β L i f
  have hEf_cont : Continuous Ef := condExpectLink_continuous β L i hf
  have hEf_indep : ∀ U u, Ef (Function.update U i u) = Ef U :=
    fun U u => condExpectLink_update_self β L i f U u
  have htower_var :
      wilsonExpect β L π (condVarLink β L i f) =
        wilsonExpect β L π (fun U => (f U - Ef U) ^ 2) :=
    wilsonExpect_condExpectLink β L i ((hf.sub hEf_cont).pow 2)
  have hcross :
      wilsonExpect β L π (fun U => f U * Ef U) =
        wilsonExpect β L π (fun U => Ef U * Ef U) :=
    (wilsonExpect_mul_condExpectLink β L i hf hEf_cont hEf_indep).symm
  have hEf_mean : wilsonExpect β L π Ef = wilsonExpect β L π f :=
    wilsonExpect_condExpectLink β L i hf
  -- Expand `wilsonExpect β L π (fun U => (f U - Ef U)^2)` by linearity of the Bochner integral.
  have h_ff_int : Integrable (fun U => (f U * f U) * wilsonBoltzmann β L U) π :=
    integrable_of_continuous_config π ((hf.mul hf).mul (continuous_wilsonBoltzmann β L))
  have h_fEf_int : Integrable (fun U => (2 * (f U * Ef U)) * wilsonBoltzmann β L U) π :=
    integrable_of_continuous_config π
      ((continuous_const.mul (hf.mul hEf_cont)).mul (continuous_wilsonBoltzmann β L))
  have h_EfEf_int : Integrable (fun U => (Ef U * Ef U) * wilsonBoltzmann β L U) π :=
    integrable_of_continuous_config π ((hEf_cont.mul hEf_cont).mul (continuous_wilsonBoltzmann β L))
  have hexpand :
      wilsonExpect β L π (fun U => (f U - Ef U) ^ 2) =
        wilsonExpect β L π (fun U => f U * f U) -
          2 * wilsonExpect β L π (fun U => f U * Ef U) +
          wilsonExpect β L π (fun U => Ef U * Ef U) := by
    unfold wilsonExpect
    have hfun :
        (fun U => (f U - Ef U) ^ 2 * wilsonBoltzmann β L U) =
        fun U =>
          ((f U * f U) * wilsonBoltzmann β L U -
            (2 * (f U * Ef U)) * wilsonBoltzmann β L U) +
            (Ef U * Ef U) * wilsonBoltzmann β L U := by
      funext U; ring
    have h2 :
        (fun U => (2 * (f U * Ef U)) * wilsonBoltzmann β L U) =
        fun U => 2 * ((f U * Ef U) * wilsonBoltzmann β L U) := by
      funext U; ring
    have h_sub_int :
        Integrable (fun U => (f U * f U) * wilsonBoltzmann β L U -
          (2 * (f U * Ef U)) * wilsonBoltzmann β L U) π :=
      h_ff_int.sub h_fEf_int
    rw [hfun, integral_add h_sub_int h_EfEf_int,
        integral_sub h_ff_int h_fEf_int, h2, integral_const_mul]
    ring
  unfold wilsonCovCan
  change wilsonExpect β L π (fun U => f U * f U) - wilsonExpect β L π f * wilsonExpect β L π f =
    (wilsonExpect β L π (fun U => Ef U * Ef U) - wilsonExpect β L π Ef * wilsonExpect β L π Ef) +
      wilsonExpect β L π (condVarLink β L i f)
  rw [htower_var, hexpand, hcross, hEf_mean]
  ring

-- ============================================================================
-- Section 3: Exact Single-Link Oscillation & Unconditional Dobrushin Contraction
-- ============================================================================

/-- Boolean incidence predicate: does plaquette `p` use link `i` on any of its four edges? -/
def plaqUsesLink (L : FiniteLattice) (p : Fin L.P) (i : Fin L.E) : Bool :=
  (L.plaqEdges p 0 == i) || (L.plaqEdges p 1 == i) ||
    (L.plaqEdges p 2 == i) || (L.plaqEdges p 3 == i)

/-- Number of plaquettes in `L` containing both link `i` and link `j`. -/
def sharedPlaqCount (L : FiniteLattice) (i j : Fin L.E) : ℕ :=
  (Finset.univ.filter (fun p : Fin L.P => plaqUsesLink L p i && plaqUsesLink L p j)).card

lemma plaqUsesLink_eq_false_iff (L : FiniteLattice) (p : Fin L.P) (i : Fin L.E) :
    plaqUsesLink L p i = false ↔
      L.plaqEdges p 0 ≠ i ∧ L.plaqEdges p 1 ≠ i ∧
        L.plaqEdges p 2 ≠ i ∧ L.plaqEdges p 3 ≠ i := by
  unfold plaqUsesLink
  simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne, and_assoc]

/-- Exact single-link oscillation of `f : GaugeConfig E → ℝ` at link `j : Fin E`:
    `δ_j(f) = sup_{U, u, v} |f(U[j ↦ u]) - f(U[j ↦ v])|`. -/
def linkOsc {E : ℕ} (f : GaugeConfig E → ℝ) (j : Fin E) : ℝ :=
  sSup (Set.range (fun p : GaugeConfig E × SU2 × SU2 =>
    |f (Function.update p.1 j p.2.1) - f (Function.update p.1 j p.2.2)|))

lemma linkOsc_bddAbove {E : ℕ} {f : GaugeConfig E → ℝ} (hf : Continuous f) (j : Fin E) :
    BddAbove (Set.range (fun p : GaugeConfig E × SU2 × SU2 =>
      |f (Function.update p.1 j p.2.1) - f (Function.update p.1 j p.2.2)|)) := by
  obtain ⟨M, _, hM⟩ := exists_bound_of_continuous_config hf
  refine ⟨2 * M, ?_⟩
  rintro _ ⟨p, rfl⟩
  calc
    |f (Function.update p.1 j p.2.1) - f (Function.update p.1 j p.2.2)|
      ≤ |f (Function.update p.1 j p.2.1)| + |f (Function.update p.1 j p.2.2)| := abs_sub _ _
    _ ≤ M + M := add_le_add (hM _) (hM _)
    _ = 2 * M := by ring

lemma linkOsc_nonneg {E : ℕ} {f : GaugeConfig E → ℝ} (hf : Continuous f) (j : Fin E) :
    0 ≤ linkOsc f j := by
  unfold linkOsc
  have hmem : (0 : ℝ) ∈ Set.range (fun p : GaugeConfig E × SU2 × SU2 =>
      |f (Function.update p.1 j p.2.1) - f (Function.update p.1 j p.2.2)|) := by
    refine ⟨((fun _ => (1 : SU2)), (1 : SU2), (1 : SU2)), ?_⟩
    simp
  exact le_csSup (linkOsc_bddAbove hf j) hmem

/-- Exact pointwise oscillation bound:
    `|f(U[j ↦ u]) - f(U[j ↦ v])| ≤ linkOsc f j` for every continuous `f`. -/
theorem abs_sub_update_le_linkOsc {E : ℕ} {f : GaugeConfig E → ℝ} (hf : Continuous f)
    (j : Fin E) (U : GaugeConfig E) (u v : SU2) :
    |f (Function.update U j u) - f (Function.update U j v)| ≤ linkOsc f j := by
  unfold linkOsc
  exact le_csSup (linkOsc_bddAbove hf j) ⟨(U, u, v), rfl⟩

lemma linkOsc_le_of_forall {E : ℕ} {f : GaugeConfig E → ℝ} (j : Fin E) {C : ℝ}
    (hC : ∀ U u v, |f (Function.update U j u) - f (Function.update U j v)| ≤ C) :
    linkOsc f j ≤ C := by
  unfold linkOsc
  refine csSup_le ?_ ?_
  · exact ⟨_, ⟨((fun _ => (1 : SU2)), (1 : SU2), (1 : SU2)), rfl⟩⟩
  · rintro _ ⟨p, rfl⟩
    exact hC p.1 p.2.1 p.2.2

/-- Exact vanishing of self-oscillation under `E_i`: `linkOsc (E_i f) i = 0`. -/
theorem linkOsc_condExpectLink_self (β : ℝ) (L : FiniteLattice) (i : Fin L.E)
    (f : GaugeConfig L.E → ℝ) :
    linkOsc (condExpectLink β L i f) i = 0 := by
  have hle : linkOsc (condExpectLink β L i f) i ≤ 0 := by
    refine linkOsc_le_of_forall i fun U u v => ?_
    rw [condExpectLink_update_self, condExpectLink_update_self, sub_self, abs_zero]
  have hge : 0 ≤ linkOsc (condExpectLink β L i f) i := by
    unfold linkOsc
    have hbdd : BddAbove (Set.range (fun p : GaugeConfig L.E × SU2 × SU2 =>
        |condExpectLink β L i f (Function.update p.1 i p.2.1) -
          condExpectLink β L i f (Function.update p.1 i p.2.2)|)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [condExpectLink_update_self, condExpectLink_update_self, sub_self, abs_zero]
    exact le_csSup hbdd ⟨((fun _ => (1 : SU2)), (1 : SU2), (1 : SU2)), by simp⟩
  exact le_antisymm hle hge

/-- Single-link conditional probability measure `κ_i(· | U)` on `SU2` induced by `condExpectLink`. -/
private def condMeasureLink (β : ℝ) (L : FiniteLattice) (i : Fin L.E) (U : GaugeConfig L.E) :
    Measure SU2 :=
  (ENNReal.ofReal (condZLink β L i U))⁻¹ •
    canonicalHaarSU2.withDensity
      (fun w => ENNReal.ofReal (wilsonBoltzmann β L (Function.update U i w)))

private lemma isProbabilityMeasure_condMeasureLink (β : ℝ) (L : FiniteLattice)
    (i : Fin L.E) (U : GaugeConfig L.E) :
    IsProbabilityMeasure (condMeasureLink β L i U) := by
  constructor
  unfold condMeasureLink
  simp only [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hlint :
      ∫⁻ w, ENNReal.ofReal (wilsonBoltzmann β L (Function.update U i w)) ∂canonicalHaarSU2 =
        ENNReal.ofReal (condZLink β L i U) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_boltzmann_update β L i U)
      (Filter.Eventually.of_forall fun w => (wilsonBoltzmann_pos β L _).le)]
    rfl
  rw [hlint]
  have hZpos : 0 < condZLink β L i U := condZLink_pos β L i U
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZpos).ne' ENNReal.ofReal_ne_top

private lemma integral_condMeasureLink_eq (β : ℝ) (L : FiniteLattice)
    (i : Fin L.E) (U : GaugeConfig L.E) (g : SU2 → ℝ) :
    ∫ w, g w ∂(condMeasureLink β L i U) =
      (∫ w, g w * wilsonBoltzmann β L (Function.update U i w) ∂canonicalHaarSU2) /
        condZLink β L i U := by
  unfold condMeasureLink
  rw [integral_smul_measure]
  have hmeas_w : Measurable (fun w : SU2 =>
      ENNReal.ofReal (wilsonBoltzmann β L (Function.update U i w))) :=
    ((continuous_wilsonBoltzmann β L).comp (continuous_update_link i U)).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_w
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hZpos : 0 < condZLink β L i U := condZLink_pos β L i U
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le, smul_eq_mul]
  have hfun :
      (fun w : SU2 =>
        (ENNReal.ofReal (wilsonBoltzmann β L (Function.update U i w))).toReal * g w) =
      fun w : SU2 => g w * wilsonBoltzmann β L (Function.update U i w) := by
    funext w
    rw [ENNReal.toReal_ofReal (wilsonBoltzmann_pos β L _).le, mul_comm]
  rw [hfun, div_eq_inv_mul]

private lemma plaqHolonomy_update_of_not_uses (L : FiniteLattice) (p : Fin L.P) (i : Fin L.E)
    (hno : plaqUsesLink L p i = false) (U : GaugeConfig L.E) (w : SU2) :
    plaqHolonomy L (Function.update U i w) p = plaqHolonomy L U p := by
  rcases (plaqUsesLink_eq_false_iff L p i).mp hno with ⟨h0, h1, h2, h3⟩
  unfold plaqHolonomy orientedLink
  simp [Function.update_of_ne h0, Function.update_of_ne h1,
    Function.update_of_ne h2, Function.update_of_ne h3]

private lemma plaqHolonomy_update_agree_of_not_uses (L : FiniteLattice) (p : Fin L.P)
    {i j : Fin L.E} (hno : plaqUsesLink L p j = false)
    (U : GaugeConfig L.E) (u v w : SU2) :
    plaqHolonomy L (Function.update (Function.update U j u) i w) p =
      plaqHolonomy L (Function.update (Function.update U j v) i w) p := by
  rcases (plaqUsesLink_eq_false_iff L p j).mp hno with ⟨h0, h1, h2, h3⟩
  have hlink : ∀ (e : Fin L.E), e ≠ j →
      Function.update (Function.update U j u) i w e =
        Function.update (Function.update U j v) i w e := by
    intro e he
    by_cases hei : e = i
    · simp [hei]
    · simp [Function.update_of_ne hei, Function.update_of_ne he]
  unfold plaqHolonomy orientedLink
  simp only [hlink _ h0, hlink _ h1, hlink _ h2, hlink _ h3]

/-- Exact action-difference decomposition between `U₁ = U[j ↦ u]` and `U₂ = U[j ↦ v]`
    as a `w`-independent constant `c` plus a `w`-dependent shift `Δ_shared w` summing ONLY
    over plaquettes containing BOTH `i` and `j`. -/
private lemma wilsonAction_sub_decompose (β : ℝ) (L : FiniteLattice) (i j : Fin L.E)
    (U : GaugeConfig L.E) (u v w : SU2) :
    wilsonAction β L (Function.update (Function.update U j u) i w) -
        wilsonAction β L (Function.update (Function.update U j v) i w) =
      (β * ∑ p ∈ Finset.univ.filter (fun p : Fin L.P => !plaqUsesLink L p i),
          (halfTr (plaqHolonomy L (Function.update U j u) p) -
            halfTr (plaqHolonomy L (Function.update U j v) p))) +
        (β * ∑ p ∈ Finset.univ.filter (fun p : Fin L.P => plaqUsesLink L p i && plaqUsesLink L p j),
          (halfTr (plaqHolonomy L (Function.update (Function.update U j u) i w) p) -
            halfTr (plaqHolonomy L (Function.update (Function.update U j v) i w) p))) := by
  set U₁ := Function.update U j u
  set U₂ := Function.update U j v
  unfold wilsonAction
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin L.P)))
    (p := fun p => plaqUsesLink L p i = true)
    (f := fun p => halfTr (plaqHolonomy L (Function.update U₁ i w) p) -
      halfTr (plaqHolonomy L (Function.update U₂ i w) p))).symm
  rw [hsplit, mul_add, add_comm]
  congr 1
  · congr 1
    have hfilt :
        Finset.univ.filter (fun p : Fin L.P => ¬plaqUsesLink L p i = true) =
          Finset.univ.filter (fun p : Fin L.P => !plaqUsesLink L p i) := by
      ext p; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hfalse : plaqUsesLink L p i = false := by
      simpa using (Finset.mem_filter.mp hp).2
    rw [plaqHolonomy_update_of_not_uses L p i hfalse U₁ w,
        plaqHolonomy_update_of_not_uses L p i hfalse U₂ w]
  · congr 1
    have hfilt :
        Finset.univ.filter (fun p : Fin L.P => plaqUsesLink L p i && plaqUsesLink L p j) =
          (Finset.univ.filter (fun p : Fin L.P => plaqUsesLink L p i = true)).filter
            (fun p : Fin L.P => plaqUsesLink L p j = true) := by
      ext p; simp [Bool.and_eq_true]
    rw [hfilt]
    symm
    refine Finset.sum_filter_of_ne fun p _ hne => ?_
    by_contra hnot
    have hfalse : plaqUsesLink L p j = false := Bool.eq_false_iff.mpr hnot
    have heq := plaqHolonomy_update_agree_of_not_uses L p (i := i) hfalse U u v w
    exact hne (sub_eq_zero.mpr (congrArg halfTr heq))

/-- **UNCONDITIONAL SHARP SINGLE-LINK OSCILLATION DOBRUSHIN CONTRACTION (`tanh` FORM):**
    For every continuous observable `f : GaugeConfig L.E → ℝ`, every coupling `β : ℝ`,
    and every pair of distinct links `i ≠ j`:
      `linkOsc (E_i f) j ≤ linkOsc f j + Real.tanh (|β| * sharedPlaqCount L i j) * linkOsc f i`. -/
theorem linkOsc_condExpectLink_ne_tanh (β : ℝ) (L : FiniteLattice) {i j : Fin L.E}
    (hij : i ≠ j) {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    linkOsc (condExpectLink β L i f) j ≤
      linkOsc f j + Real.tanh (|β| * (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
  refine linkOsc_le_of_forall j fun U u v => ?_
  set U₁ := Function.update U j u
  set U₂ := Function.update U j v
  set h₁ : SU2 → ℝ := fun w => f (Function.update U₁ i w)
  set h₂ : SU2 → ℝ := fun w => f (Function.update U₂ i w)
  have hh₁_cont : Continuous h₁ := hf.comp (continuous_update_link i U₁)
  have hh₂_cont : Continuous h₂ := hf.comp (continuous_update_link i U₂)
  set κ₁ : Measure SU2 := condMeasureLink β L i U₁
  set κ₂ : Measure SU2 := condMeasureLink β L i U₂
  haveI : IsProbabilityMeasure κ₁ := isProbabilityMeasure_condMeasureLink β L i U₁
  haveI : IsProbabilityMeasure κ₂ := isProbabilityMeasure_condMeasureLink β L i U₂
  have hE1 : condExpectLink β L i f U₁ = ∫ w, h₁ w ∂κ₁ :=
    (integral_condMeasureLink_eq β L i U₁ h₁).symm
  have hE2 : condExpectLink β L i f U₂ = ∫ w, h₂ w ∂κ₂ :=
    (integral_condMeasureLink_eq β L i U₂ h₂).symm
  rw [hE1, hE2]
  -- Triangle split: `|∫ h₁ dκ₁ - ∫ h₂ dκ₂| ≤ |∫ h₁ dκ₁ - ∫ h₂ dκ₁| + |∫ h₂ dκ₁ - ∫ h₂ dκ₂|`.
  have htri :
      |∫ w, h₁ w ∂κ₁ - ∫ w, h₂ w ∂κ₂| ≤
        |∫ w, h₁ w ∂κ₁ - ∫ w, h₂ w ∂κ₁| + |∫ w, h₂ w ∂κ₁ - ∫ w, h₂ w ∂κ₂| := by
    have hsplit : (∫ w, h₁ w ∂κ₁) - (∫ w, h₂ w ∂κ₂) =
        ((∫ w, h₁ w ∂κ₁) - (∫ w, h₂ w ∂κ₁)) + ((∫ w, h₂ w ∂κ₁) - (∫ w, h₂ w ∂κ₂)) := by ring
    rw [hsplit]
    exact abs_add_le _ _
  -- Term 1: `|∫ h₁ dκ₁ - ∫ h₂ dκ₁| ≤ linkOsc f j`.
  have hterm1 : |∫ w, h₁ w ∂κ₁ - ∫ w, h₂ w ∂κ₁| ≤ linkOsc f j := by
    have hint1 : Integrable h₁ κ₁ := integrable_of_continuous_su2 κ₁ hh₁_cont
    have hint2 : Integrable h₂ κ₁ := integrable_of_continuous_su2 κ₁ hh₂_cont
    rw [← integral_sub hint1 hint2]
    calc
      |∫ w, (h₁ w - h₂ w) ∂κ₁|
        ≤ ∫ w, |h₁ w - h₂ w| ∂κ₁ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun w => h₁ w - h₂ w)
      _ ≤ ∫ _w, linkOsc f j ∂κ₁ := by
          refine integral_mono (hint1.sub hint2).abs (integrable_const _) fun w => ?_
          dsimp [h₁, h₂, U₁, U₂]
          rw [Function.update_comm hij.symm, Function.update_comm hij.symm]
          exact abs_sub_update_le_linkOsc hf j (Function.update U i w) u v
      _ = linkOsc f j := by simp
  -- Term 2: express `∫ g dκ₁` as `tiltedExpect κ₂ Δ_shared g` where `Δ_shared` only sums over
  -- plaquettes containing BOTH `i` and `j`, cancelling the `w`-independent factor `exp(c)`.
  set c : ℝ :=
    β * ∑ p ∈ Finset.univ.filter (fun p : Fin L.P => !plaqUsesLink L p i),
      (halfTr (plaqHolonomy L U₁ p) - halfTr (plaqHolonomy L U₂ p))
  set Δ : SU2 → ℝ := fun w =>
    β * ∑ p ∈ Finset.univ.filter (fun p : Fin L.P => plaqUsesLink L p i && plaqUsesLink L p j),
      (halfTr (plaqHolonomy L (Function.update U₁ i w) p) -
        halfTr (plaqHolonomy L (Function.update U₂ i w) p))
  have hΔ_cont : Continuous Δ := by
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    exact (continuous_halfTr.comp ((continuous_plaqHolonomy L p).comp (continuous_update_link i U₁))).sub
      (continuous_halfTr.comp ((continuous_plaqHolonomy L p).comp (continuous_update_link i U₂)))
  have hΔ_meas : Measurable Δ := hΔ_cont.measurable
  have hwt_rel : ∀ w : SU2,
      wilsonBoltzmann β L (Function.update U₁ i w) =
        Real.exp c * (wilsonBoltzmann β L (Function.update U₂ i w) * Real.exp (Δ w)) := by
    intro w
    unfold wilsonBoltzmann
    have hact := wilsonAction_sub_decompose β L i j U u v w
    have hsum : wilsonAction β L (Function.update U₁ i w) =
        c + (wilsonAction β L (Function.update U₂ i w) + Δ w) := by
      dsimp [c, Δ, U₁, U₂] at hact ⊢
      linarith
    rw [hsum, Real.exp_add, Real.exp_add]
  have htilted_rep : ∀ g : SU2 → ℝ, ∫ w, g w ∂κ₁ = tiltedExpect κ₂ Δ g := by
    intro g
    rw [integral_condMeasureLink_eq]
    unfold tiltedExpect tiltedZ
    rw [integral_condMeasureLink_eq, integral_condMeasureLink_eq]
    have hZ2_pos : 0 < condZLink β L i U₂ := condZLink_pos β L i U₂
    rw [div_div_div_cancel_right₀ hZ2_pos.ne']
    have hnum_eq :
        (fun w : SU2 => g w * wilsonBoltzmann β L (Function.update U₁ i w)) =
        fun w : SU2 =>
          Real.exp c * (g w * Real.exp (Δ w) * wilsonBoltzmann β L (Function.update U₂ i w)) := by
      funext w
      rw [hwt_rel w]
      ring
    have hden_eq :
        condZLink β L i U₁ =
          Real.exp c *
            ∫ w, Real.exp (Δ w) * wilsonBoltzmann β L (Function.update U₂ i w)
              ∂canonicalHaarSU2 := by
      unfold condZLink
      have hfn :
          (fun w : SU2 => wilsonBoltzmann β L (Function.update U₁ i w)) =
          fun w : SU2 =>
            Real.exp c * (Real.exp (Δ w) * wilsonBoltzmann β L (Function.update U₂ i w)) := by
        funext w
        rw [hwt_rel w]
        ring
      rw [hfn, integral_const_mul]
    rw [hnum_eq, integral_const_mul, hden_eq]
    exact mul_div_mul_left _ _ (Real.exp_pos c).ne'
  -- Bound `|Δ w| ≤ 2 * |β| * sharedPlaqCount L i j`.
  set B : ℝ := 2 * |β| * (sharedPlaqCount L i j : ℝ)
  have hΔ_abs : ∀ w : SU2, |Δ w| ≤ B := by
    intro w
    dsimp [Δ, B, sharedPlaqCount]
    rw [abs_mul]
    have hsum :
        |∑ p ∈ Finset.univ.filter (fun p : Fin L.P => plaqUsesLink L p i && plaqUsesLink L p j),
            (halfTr (plaqHolonomy L (Function.update U₁ i w) p) -
              halfTr (plaqHolonomy L (Function.update U₂ i w) p))| ≤
          2 * ((Finset.univ.filter (fun p : Fin L.P =>
            plaqUsesLink L p i && plaqUsesLink L p j)).card : ℝ) := by
      calc
        |∑ p ∈ Finset.univ.filter (fun p : Fin L.P => plaqUsesLink L p i && plaqUsesLink L p j),
            (halfTr (plaqHolonomy L (Function.update U₁ i w) p) -
              halfTr (plaqHolonomy L (Function.update U₂ i w) p))|
          ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin L.P => plaqUsesLink L p i && plaqUsesLink L p j),
              |halfTr (plaqHolonomy L (Function.update U₁ i w) p) -
                halfTr (plaqHolonomy L (Function.update U₂ i w) p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin L.P => plaqUsesLink L p i && plaqUsesLink L p j),
              (2 : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have h1 := abs_le.mpr (halfTr_mem_Icc (plaqHolonomy L (Function.update U₁ i w) p))
            have h2 := abs_le.mpr (halfTr_mem_Icc (plaqHolonomy L (Function.update U₂ i w) p))
            calc
              |halfTr (plaqHolonomy L (Function.update U₁ i w) p) -
                  halfTr (plaqHolonomy L (Function.update U₂ i w) p)|
                ≤ |halfTr (plaqHolonomy L (Function.update U₁ i w) p)| +
                    |halfTr (plaqHolonomy L (Function.update U₂ i w) p)| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add h1 h2
              _ = 2 := by norm_num
        _ = 2 * ((Finset.univ.filter (fun p : Fin L.P =>
              plaqUsesLink L p i && plaqUsesLink L p j)).card : ℝ) := by simp [mul_comm]
    calc
      |β| * |∑ p ∈ Finset.univ.filter (fun p : Fin L.P => plaqUsesLink L p i && plaqUsesLink L p j),
            (halfTr (plaqHolonomy L (Function.update U₁ i w) p) -
              halfTr (plaqHolonomy L (Function.update U₂ i w) p))|
        ≤ |β| * (2 * ((Finset.univ.filter (fun p : Fin L.P =>
            plaqUsesLink L p i && plaqUsesLink L p j)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg β)
      _ = 2 * |β| * ((Finset.univ.filter (fun p : Fin L.P =>
            plaqUsesLink L p i && plaqUsesLink L p j)).card : ℝ) := by ring
  have hΔ_lo : ∀ w, -B ≤ Δ w := fun w => (abs_le.mp (hΔ_abs w)).1
  have hΔ_hi : ∀ w, Δ w ≤ B := fun w => (abs_le.mp (hΔ_abs w)).2
  -- Term 2: `|∫ h₂ dκ₁ - ∫ h₂ dκ₂| ≤ Real.tanh (|β| * sharedPlaqCount L i j) * linkOsc f i`.
  set D : ℝ := linkOsc f i
  have hD_nn : 0 ≤ D := linkOsc_nonneg hf i
  have hterm2 :
      |∫ w, h₂ w ∂κ₁ - ∫ w, h₂ w ∂κ₂| ≤
        Real.tanh (|β| * (sharedPlaqCount L i j : ℝ)) * D := by
    by_cases hD0 : D = 0
    · -- If `linkOsc f i = 0`, then `h₂` is constant, so both expectations equal `h₂ 1`.
      have hh₂_const : ∀ w : SU2, h₂ w = h₂ 1 := by
        intro w
        have hle : |h₂ w - h₂ 1| ≤ 0 := by
          rw [← hD0]
          exact abs_sub_update_le_linkOsc hf i U₂ w 1
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
      have hI1 : ∫ w, h₂ w ∂κ₁ = h₂ 1 := by simp [hh₂_const]
      have hI2 : ∫ w, h₂ w ∂κ₂ = h₂ 1 := by simp [hh₂_const]
      rw [hI1, hI2, sub_self, abs_zero, hD0, mul_zero]
    · have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
      -- Attain the minimum `h₂ w₀` on compact `SU2`, then rescale `g(w) = (h₂ w - h₂ w₀) / D ∈ [0, 1]`.
      obtain ⟨w₀, _, hw₀⟩ := isCompact_univ.exists_isMinOn ⟨(1 : SU2), Set.mem_univ _⟩
        hh₂_cont.continuousOn
      set g : SU2 → ℝ := fun w => (h₂ w - h₂ w₀) / D
      have hg_cont : Continuous g := (hh₂_cont.sub continuous_const).div_const D
      have hg_lo : ∀ w, 0 ≤ g w := fun w => by
        have hmin : h₂ w₀ ≤ h₂ w := hw₀ (Set.mem_univ w)
        exact div_nonneg (sub_nonneg.mpr hmin) hD_pos.le
      have hg_hi : ∀ w, g w ≤ 1 := fun w => by
        rw [div_le_one hD_pos]
        have hmin : 0 ≤ h₂ w - h₂ w₀ := sub_nonneg.mpr (hw₀ (Set.mem_univ w))
        have hosc : |h₂ w - h₂ w₀| ≤ D := abs_sub_update_le_linkOsc hf i U₂ w w₀
        rwa [abs_of_nonneg hmin] at hosc
      have hh₂_eq : ∀ w, h₂ w = h₂ w₀ + D * g w := by
        intro w
        dsimp [g]
        field_simp [hD_pos.ne']
        ring
      have hdiff_eq :
          (∫ w, h₂ w ∂κ₁) - (∫ w, h₂ w ∂κ₂) =
            D * ((∫ w, g w ∂κ₁) - (∫ w, g w ∂κ₂)) := by
        have h1 : ∫ w, h₂ w ∂κ₁ = h₂ w₀ + D * ∫ w, g w ∂κ₁ := by
          have hfn : h₂ = fun w => h₂ w₀ + D * g w := funext hh₂_eq
          conv_lhs => rw [hfn]
          rw [integral_add (integrable_const _) ((integrable_of_continuous_su2 κ₁ hg_cont).const_mul D),
              integral_const_mul]
          simp
        have h2 : ∫ w, h₂ w ∂κ₂ = h₂ w₀ + D * ∫ w, g w ∂κ₂ := by
          have hfn : h₂ = fun w => h₂ w₀ + D * g w := funext hh₂_eq
          conv_lhs => rw [hfn]
          rw [integral_add (integrable_const _) ((integrable_of_continuous_su2 κ₂ hg_cont).const_mul D),
              integral_const_mul]
          simp
        rw [h1, h2]
        ring
      rw [hdiff_eq, abs_mul, abs_of_pos hD_pos, htilted_rep g]
      have hbound := abs_tiltedExpect_sub_le_tanh κ₂ hΔ_meas hg_cont.measurable
        hΔ_lo hΔ_hi hg_lo hg_hi
      have harg : (B - -B) / 4 = |β| * (sharedPlaqCount L i j : ℝ) := by
        dsimp [B]; ring
      rw [harg] at hbound
      have hmul := mul_le_mul_of_nonneg_left hbound hD_pos.le
      linarith
  linarith

/-- **UNCONDITIONAL LINEAR SINGLE-LINK OSCILLATION DOBRUSHIN CONTRACTION:**
    For every continuous observable `f : GaugeConfig L.E → ℝ`, every coupling `β : ℝ`,
    and every pair of distinct links `i ≠ j`:
      `linkOsc (E_i f) j ≤ linkOsc f j + (|β| * sharedPlaqCount L i j) * linkOsc f i`. -/
theorem linkOsc_condExpectLink_ne (β : ℝ) (L : FiniteLattice) {i j : Fin L.E}
    (hij : i ≠ j) {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    linkOsc (condExpectLink β L i f) j ≤
      linkOsc f j + (|β| * (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
  have htanh := linkOsc_condExpectLink_ne_tanh β L hij hf
  have hlin : Real.tanh (|β| * (sharedPlaqCount L i j : ℝ)) ≤
      |β| * (sharedPlaqCount L i j : ℝ) :=
    tanh_le_self (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hlin (linkOsc_nonneg hf i)
  linarith

end

end MathIR.YM.SU2WilsonConditionalExpectationOperator

#print axioms MathIR.YM.SU2WilsonConditionalExpectationOperator.condZLink_bounds
#print axioms MathIR.YM.SU2WilsonConditionalExpectationOperator.condZLink_pos
#print axioms MathIR.YM.SU2WilsonConditionalExpectationOperator.condExpectLink_update_self
#print axioms MathIR.YM.SU2WilsonConditionalExpectationOperator.condExpectLink_idempotent
#print axioms MathIR.YM.SU2WilsonConditionalExpectationOperator.condExpectLink_continuous
#print axioms MathIR.YM.SU2WilsonConditionalExpectationOperator.condExpectLink_bounds
#print axioms MathIR.YM.SU2WilsonConditionalExpectationOperator.condExpectLink_const
#print axioms MathIR.YM.SU2WilsonConditionalExpectationOperator.condExpectLink_mul_indep
#print axioms MathIR.YM.SU2WilsonConditionalExpectationOperator.wilsonExpect_condExpectLink
#print axioms MathIR.YM.SU2WilsonConditionalExpectationOperator.integral_wilsonMeasure_condExpectLink
#print axioms MathIR.YM.SU2WilsonConditionalExpectationOperator.wilsonExpect_mul_condExpectLink
#print axioms MathIR.YM.SU2WilsonConditionalExpectationOperator.wilsonCovCan_condExpectLink_left
#print axioms MathIR.YM.SU2WilsonConditionalExpectationOperator.wilson_law_of_total_variance
#print axioms MathIR.YM.SU2WilsonConditionalExpectationOperator.linkOsc_condExpectLink_self
#print axioms MathIR.YM.SU2WilsonConditionalExpectationOperator.linkOsc_condExpectLink_ne_tanh
#print axioms MathIR.YM.SU2WilsonConditionalExpectationOperator.linkOsc_condExpectLink_ne
