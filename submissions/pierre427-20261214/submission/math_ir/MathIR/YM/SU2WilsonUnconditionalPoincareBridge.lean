/-
  MathIR/YM/SU2WilsonUnconditionalPoincareBridge.lean
  ---------------------------------------------------
  Completely Unconditional Interacting Variance Decomposition & Global `ℓ²`
  Interacting Efron–Stein / Poincaré Inequality on the Canonical 4D `SU(2)` Wilson
  Probability Space (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`,
  zero custom axioms, zero warnings, standard axioms only).

  Constructive Yang–Mills Stage 2B (Categories C & D, Priorities B & C of
  `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`):
  Iterates the actual single-link conditional expectation operators `condExpectLink`
  from `MathIR.YM.SU2WilsonConditionalExpectationOperator` across full systematic-scan
  sweeps over all links of any finite lattice `L : FiniteLattice` (and concretely on
  the actual 4D periodic hypercubic lattice `torus4D N hN` for all `N ≥ 3` from
  `MathIR.YM.SU2Wilson4DLatticeGraphDistanceBridge`) to prove, with **ZERO** global
  oscillation, variance decomposition, or energy domination hypotheses:

  1. **Exact Finite-Sweep & `N`-Sweep Interacting Variance Decomposition:**
     - `fullSweep β L f` applying `condExpectLink β L i` across all
       `i ∈ (Finset.univ : Finset (Fin L.E)).toList`.
     - `wilson_fullSweep_variance_decomp`:
       `wilsonCovCan β L f f = sweepCondVarSum β L f + wilsonCovCan β L (fullSweep β L f) (fullSweep β L f)`.
     - `wilson_fullSweep_iterate_variance_decomp`:
       `wilsonCovCan β L f f = (∑ n ∈ Finset.range N, sweepCondVarSum β L ((fullSweep β L)^[n] f)) + wilsonCovCan β L ((fullSweep β L)^[N] f) ((fullSweep β L)^[N] f)`.
  2. **Unconditional Total-Oscillation Contraction & Remainder Vanishing:**
     - `totalOsc f := ∑ j : Fin L.E, linkOsc f j`.
     - `totalOsc_condExpectLink_contraction`:
       `totalOsc (condExpectLink β L i f) + (1 - ρ) * linkOsc f i ≤ totalOsc f`.
     - `totalOsc_fullSweep_contraction` and `totalOsc_fullSweep_le_mul_sweepDrop`:
       `totalOsc (fullSweep β L f) + (1 - ρ) * sweepDrop β L f ≤ totalOsc f`
       and `totalOsc (fullSweep β L f) ≤ ρ * sweepDrop β L f`.
     - `sum_sweepDrop_le`:
       `∑ n ∈ Finset.range N, sweepDrop β L ((fullSweep β L)^[n] f) ≤ (1 / (1 - ρ)) * totalOsc f`.
     - `wilson_fullSweep_var_tendsto_zero`:
       `Filter.Tendsto (fun N => wilsonCovCan β L ((fullSweep β L)^[N] f) ((fullSweep β L)^[N] f)) Filter.atTop (nhds 0)`.
  3. **Unconditional Single-Link Conditional Variance Bound, Schur `ℓ²` Contraction &
     True `ℓ²` Interacting Efron–Stein / Poincaré Inequality:**
     - `condVarLink_le_quarter_linkOsc_sq`:
       `condVarLink β L i h U ≤ (1 / 4) * (linkOsc h i)^2` (Popoviciu on the single-link
       conditional probability measure).
     - `schur_l2_contraction`:
       `∑ i, (∑ j, dobMatrix β L i j * x j)^2 ≤ ρ^2 * ∑ j, (x j)^2`.
     - `sweepCondVarSum_le_sum_sq`:
       `sweepCondVarSum β L h ≤ (1 / 4) * ∑ j, (sweepDropVec β L h j)^2`.
     - `wilson_unconditional_interacting_variance_bound`:
       `wilsonCovCan β L f f ≤ (1 / (4 * (1 - ρ)^2)) * ∑ j : Fin L.E, (linkOsc f j)^2`.
     - `wilson_4d_torus_unconditional_interacting_variance_bound`:
       For all `N ≥ 3`, all `β : ℝ` with `18 * |β| < 1`, and all continuous
       `f : GaugeConfig (torus4D N hN).E → ℝ`,
       `wilsonCovCan β (torus4D N hN) f f ≤ (1 / (4 * (1 - 18 * |β|)^2)) * ∑ j : Fin (torus4D N hN).E, (linkOsc f j)^2`,
       strictly uniform in the 4D lattice size `N` (beating global Popoviciu by a factor of
       `4 N⁴` on extensive observables), with zero global hypotheses.

  `what_it_does_not_establish`:
  - Restricted to the strong-coupling Dobrushin regime `|β| < 1 / 18` on `torus4D N hN`;
    intermediate and weak coupling (`|β| ≥ 1 / 18`), continuum scaling, and replacing the
    sup-norm single-link oscillation `(linkOsc f j)^2` by the `L²` Riemannian gradient
    energy `∫ ‖∇_j f‖² dμ` (continuous-group spectral gap / Log-Sobolev inequality) remain
    open (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2WilsonConditionalExpectationOperator
import MathIR.YM.SU2Wilson4DLatticeGraphDistanceBridge

open scoped BigOperators
open MeasureTheory Set
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2WilsonConditionalExpectationOperator
open MathIR.YM.SU2Wilson4DLatticeGraphDistanceBridge (torus4D torus4D_sum_sharedPlaqCount_le_18)

namespace MathIR.YM.SU2WilsonUnconditionalPoincareBridge

noncomputable section

-- ============================================================================
-- Section 1: Systematic-Scan Sweep & Exact Interacting Variance Decomposition
-- ============================================================================

/-- Apply single-link conditional expectation operators `E_i` sequentially along a list `l`
    of links of `L`. -/
def sweepList (β : ℝ) (L : FiniteLattice) :
    List (Fin L.E) → (GaugeConfig L.E → ℝ) → (GaugeConfig L.E → ℝ)
  | [], f => f
  | i :: is, f => sweepList β L is (condExpectLink β L i f)

/-- Accumulated Wilson-expected single-link conditional variances along a list `l` of links. -/
def sweepCondVarList (β : ℝ) (L : FiniteLattice) :
    List (Fin L.E) → (GaugeConfig L.E → ℝ) → ℝ
  | [], _ => 0
  | i :: is, f =>
      wilsonExpect β L (prodHaarMeasure L.E canonicalHaarSU2) (condVarLink β L i f) +
        sweepCondVarList β L is (condExpectLink β L i f)

/-- Accumulated single-link oscillation drops along a list `l` of links. -/
def sweepDropList (β : ℝ) (L : FiniteLattice) :
    List (Fin L.E) → (GaugeConfig L.E → ℝ) → ℝ
  | [], _ => 0
  | i :: is, f =>
      linkOsc f i + sweepDropList β L is (condExpectLink β L i f)

/-- Full systematic-scan sweep over all links `i ∈ (Finset.univ : Finset (Fin L.E)).toList`. -/
def fullSweep (β : ℝ) (L : FiniteLattice) (f : GaugeConfig L.E → ℝ) : GaugeConfig L.E → ℝ :=
  sweepList β L (Finset.univ : Finset (Fin L.E)).toList f

/-- Sum of expected single-link conditional variances across one full systematic-scan sweep. -/
def sweepCondVarSum (β : ℝ) (L : FiniteLattice) (f : GaugeConfig L.E → ℝ) : ℝ :=
  sweepCondVarList β L (Finset.univ : Finset (Fin L.E)).toList f

/-- Sum of single-link oscillation drops across one full systematic-scan sweep. -/
def sweepDrop (β : ℝ) (L : FiniteLattice) (f : GaugeConfig L.E → ℝ) : ℝ :=
  sweepDropList β L (Finset.univ : Finset (Fin L.E)).toList f

lemma sweepList_continuous (β : ℝ) (L : FiniteLattice) :
    ∀ (l : List (Fin L.E)) {f : GaugeConfig L.E → ℝ},
      Continuous f → Continuous (sweepList β L l f)
  | [], _, hf => hf
  | i :: is, _, hf => sweepList_continuous β L is (condExpectLink_continuous β L i hf)

theorem fullSweep_continuous (β : ℝ) (L : FiniteLattice)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    Continuous (fullSweep β L f) :=
  sweepList_continuous β L _ hf

theorem fullSweep_iterate_continuous (β : ℝ) (L : FiniteLattice)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    ∀ n : ℕ, Continuous ((fullSweep β L)^[n] f)
  | 0 => hf
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact fullSweep_continuous β L (fullSweep_iterate_continuous β L hf n)

lemma sweepDropList_nonneg (β : ℝ) (L : FiniteLattice) :
    ∀ (l : List (Fin L.E)) {f : GaugeConfig L.E → ℝ},
      Continuous f → 0 ≤ sweepDropList β L l f
  | [], _, _ => le_rfl
  | i :: is, _, hf =>
      add_nonneg (linkOsc_nonneg hf i)
        (sweepDropList_nonneg β L is (condExpectLink_continuous β L i hf))

lemma sweepDrop_nonneg (β : ℝ) (L : FiniteLattice)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    0 ≤ sweepDrop β L f :=
  sweepDropList_nonneg β L _ hf

/-- Exact finite-list interacting variance decomposition obtained by telescoping
    `wilson_law_of_total_variance` along any list `l` of links. -/
lemma wilson_sweepList_variance_decomp (β : ℝ) (L : FiniteLattice) :
    ∀ (l : List (Fin L.E)) {f : GaugeConfig L.E → ℝ}, Continuous f →
      wilsonCovCan β L f f =
        sweepCondVarList β L l f +
          wilsonCovCan β L (sweepList β L l f) (sweepList β L l f)
  | [], _, _ => by simp [sweepList, sweepCondVarList]
  | i :: is, _, hf => by
      have h1 := wilson_law_of_total_variance β L i hf
      have h2 := wilson_sweepList_variance_decomp β L is (condExpectLink_continuous β L i hf)
      dsimp only [sweepList, sweepCondVarList]
      linarith

/-- **Exact Single-Sweep Interacting Variance Decomposition:**
    `Var_{β,L}(f) = sweepCondVarSum β L f + Var_{β,L}(fullSweep β L f)`. -/
theorem wilson_fullSweep_variance_decomp (β : ℝ) (L : FiniteLattice)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    wilsonCovCan β L f f =
      sweepCondVarSum β L f +
        wilsonCovCan β L (fullSweep β L f) (fullSweep β L f) :=
  wilson_sweepList_variance_decomp β L _ hf

/-- **Exact `N`-Sweep Interacting Variance Decomposition:**
    `Var_{β,L}(f) = (∑ n < N, sweepCondVarSum β L ((fullSweep β L)^[n] f)) + Var_{β,L}((fullSweep β L)^[N] f)`. -/
theorem wilson_fullSweep_iterate_variance_decomp (β : ℝ) (L : FiniteLattice)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    ∀ N : ℕ,
      wilsonCovCan β L f f =
        (∑ n ∈ Finset.range N, sweepCondVarSum β L ((fullSweep β L)^[n] f)) +
          wilsonCovCan β L ((fullSweep β L)^[N] f) ((fullSweep β L)^[N] f)
  | 0 => by simp
  | N + 1 => by
      have ih := wilson_fullSweep_iterate_variance_decomp β L hf N
      have hstep := wilson_fullSweep_variance_decomp β L (fullSweep_iterate_continuous β L hf N)
      rw [Finset.sum_range_succ, Function.iterate_succ_apply']
      linarith

-- ============================================================================
-- Section 2: Unconditional Total-Oscillation Contraction & Remainder Vanishing
-- ============================================================================

/-- Total `ℓ¹` single-link oscillation `∑_j linkOsc f j` of an observable `f`. -/
def totalOsc {E : ℕ} (f : GaugeConfig E → ℝ) : ℝ :=
  ∑ j : Fin E, linkOsc f j

lemma totalOsc_nonneg {E : ℕ} {f : GaugeConfig E → ℝ} (hf : Continuous f) :
    0 ≤ totalOsc f :=
  Finset.sum_nonneg fun j _ => linkOsc_nonneg hf j

/-- **One-Step Total-Oscillation Contraction:**
    Under the Dobrushin row-sum bound `|β| * ∑_{j ≠ i} sharedPlaqCount L i j ≤ ρ`,
    applying `E_i` satisfies `totalOsc (E_i f) + (1 - ρ) * linkOsc f i ≤ totalOsc f`. -/
theorem totalOsc_condExpectLink_contraction (β : ℝ) (L : FiniteLattice) (ρ : ℝ)
    (i : Fin L.E) {f : GaugeConfig L.E → ℝ} (hf : Continuous f)
    (hρ : |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ) :
    totalOsc (condExpectLink β L i f) + (1 - ρ) * linkOsc f i ≤ totalOsc f := by
  have hsplit_Ef : totalOsc (condExpectLink β L i f) =
      linkOsc (condExpectLink β L i f) i +
        ∑ j ∈ Finset.univ.erase i, linkOsc (condExpectLink β L i f) j := by
    unfold totalOsc
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hsplit_f : totalOsc f =
      linkOsc f i + ∑ j ∈ Finset.univ.erase i, linkOsc f j := by
    unfold totalOsc
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hsum :
      ∑ j ∈ Finset.univ.erase i, linkOsc (condExpectLink β L i f) j ≤
        (∑ j ∈ Finset.univ.erase i, linkOsc f j) +
          (|β| * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
    calc
      ∑ j ∈ Finset.univ.erase i, linkOsc (condExpectLink β L i f) j
        ≤ ∑ j ∈ Finset.univ.erase i,
            (linkOsc f j + (|β| * (sharedPlaqCount L i j : ℝ)) * linkOsc f i) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          exact linkOsc_condExpectLink_ne β L hji.symm hf
      _ = (∑ j ∈ Finset.univ.erase i, linkOsc f j) +
            ∑ j ∈ Finset.univ.erase i, (|β| * (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
          rw [Finset.sum_add_distrib]
      _ = (∑ j ∈ Finset.univ.erase i, linkOsc f j) +
            (|β| * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hρ_mul :
      (|β| * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) * linkOsc f i ≤
        ρ * linkOsc f i :=
    mul_le_mul_of_nonneg_right hρ (linkOsc_nonneg hf i)
  rw [hsplit_Ef, linkOsc_condExpectLink_self, zero_add, hsplit_f]
  linarith

lemma totalOsc_sweepList_contraction (β : ℝ) (L : FiniteLattice) (ρ : ℝ)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ) :
    ∀ (l : List (Fin L.E)) {f : GaugeConfig L.E → ℝ}, Continuous f →
      totalOsc (sweepList β L l f) + (1 - ρ) * sweepDropList β L l f ≤ totalOsc f
  | [], f, _ => by simp [sweepList, sweepDropList]
  | i :: is, _, hf => by
      have h1 := totalOsc_condExpectLink_contraction β L ρ i hf (hρ i)
      have h2 := totalOsc_sweepList_contraction β L ρ hρ is (condExpectLink_continuous β L i hf)
      dsimp only [sweepList, sweepDropList]
      linarith

/-- **Full-Sweep Total-Oscillation Drop Contraction:**
    `totalOsc (fullSweep β L f) + (1 - ρ) * sweepDrop β L f ≤ totalOsc f`. -/
theorem totalOsc_fullSweep_contraction (β : ℝ) (L : FiniteLattice) (ρ : ℝ)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    totalOsc (fullSweep β L f) + (1 - ρ) * sweepDrop β L f ≤ totalOsc f :=
  totalOsc_sweepList_contraction β L ρ hρ _ hf

/-- Oscillation inflow into link `j` accumulated along a sweep list `l`. -/
private def sweepInflowList (β : ℝ) (L : FiniteLattice) (j : Fin L.E) :
    List (Fin L.E) → (GaugeConfig L.E → ℝ) → ℝ
  | [], _ => 0
  | i :: is, f =>
      (if i = j then 0 else (|β| * (sharedPlaqCount L i j : ℝ)) * linkOsc f i) +
        sweepInflowList β L j is (condExpectLink β L i f)

private lemma linkOsc_sweepList_le_add_inflow (β : ℝ) (L : FiniteLattice) (j : Fin L.E) :
    ∀ (l : List (Fin L.E)) {f : GaugeConfig L.E → ℝ}, Continuous f →
      linkOsc (sweepList β L l f) j ≤ linkOsc f j + sweepInflowList β L j l f
  | [], _, _ => by simp [sweepList, sweepInflowList]
  | i :: is, f, hf => by
      have ih := linkOsc_sweepList_le_add_inflow β L j is (condExpectLink_continuous β L i hf)
      dsimp only [sweepList, sweepInflowList]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        rw [linkOsc_condExpectLink_self] at ih
        have hnn : 0 ≤ linkOsc f i := linkOsc_nonneg hf i
        linarith
      · rw [if_neg hij]
        have hstep := linkOsc_condExpectLink_ne β L hij hf
        linarith

private lemma linkOsc_sweepList_le_inflow_of_mem (β : ℝ) (L : FiniteLattice) (j : Fin L.E) :
    ∀ (l : List (Fin L.E)), j ∈ l → ∀ {f : GaugeConfig L.E → ℝ}, Continuous f →
      linkOsc (sweepList β L l f) j ≤ sweepInflowList β L j l f
  | [], hmem, _, _ => absurd hmem (List.not_mem_nil)
  | i :: is, hmem, f, hf => by
      dsimp only [sweepList, sweepInflowList]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, zero_add]
        have h := linkOsc_sweepList_le_add_inflow β L i is (condExpectLink_continuous β L i hf)
        rw [linkOsc_condExpectLink_self, zero_add] at h
        exact h
      · rw [if_neg hij]
        have hmem_is : j ∈ is := by
          rcases List.mem_cons.mp hmem with rfl | htail
          · exact absurd rfl hij
          · exact htail
        have ih := linkOsc_sweepList_le_inflow_of_mem β L j is hmem_is
          (condExpectLink_continuous β L i hf)
        have hnn : 0 ≤ (|β| * (sharedPlaqCount L i j : ℝ)) * linkOsc f i :=
          mul_nonneg (by positivity) (linkOsc_nonneg hf i)
        linarith

private lemma sum_sweepInflowList_le (β : ℝ) (L : FiniteLattice) (ρ : ℝ)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ) :
    ∀ (l : List (Fin L.E)) {f : GaugeConfig L.E → ℝ}, Continuous f →
      ∑ j : Fin L.E, sweepInflowList β L j l f ≤ ρ * sweepDropList β L l f
  | [], _, _ => by simp [sweepInflowList, sweepDropList]
  | i :: is, f, hf => by
      have ih := sum_sweepInflowList_le β L ρ hρ is (condExpectLink_continuous β L i hf)
      dsimp only [sweepInflowList, sweepDropList]
      rw [Finset.sum_add_distrib]
      have hhead :
          (∑ j : Fin L.E,
            if i = j then (0 : ℝ) else (|β| * (sharedPlaqCount L i j : ℝ)) * linkOsc f i) ≤
            ρ * linkOsc f i := by
        have hsplit := (Finset.add_sum_erase Finset.univ
          (fun j : Fin L.E =>
            if i = j then (0 : ℝ) else (|β| * (sharedPlaqCount L i j : ℝ)) * linkOsc f i)
          (Finset.mem_univ i)).symm
        rw [hsplit, if_pos rfl, zero_add]
        have herase :
            (∑ j ∈ Finset.univ.erase i,
              if i = j then (0 : ℝ) else (|β| * (sharedPlaqCount L i j : ℝ)) * linkOsc f i) =
              (|β| * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
          have hcongr :
              ∑ j ∈ Finset.univ.erase i,
                (if i = j then (0 : ℝ) else (|β| * (sharedPlaqCount L i j : ℝ)) * linkOsc f i) =
              ∑ j ∈ Finset.univ.erase i, (|β| * (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            rw [if_neg hji.symm]
          rw [hcongr, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [herase]
        exact mul_le_mul_of_nonneg_right (hρ i) (linkOsc_nonneg hf i)
      linarith

/-- **Full-Sweep Inflow Bound:**
    `totalOsc (fullSweep β L f) ≤ ρ * sweepDrop β L f`. -/
theorem totalOsc_fullSweep_le_mul_sweepDrop (β : ℝ) (L : FiniteLattice) (ρ : ℝ)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    totalOsc (fullSweep β L f) ≤ ρ * sweepDrop β L f := by
  calc
    totalOsc (fullSweep β L f)
      = ∑ j : Fin L.E, linkOsc (sweepList β L (Finset.univ : Finset (Fin L.E)).toList f) j := rfl
    _ ≤ ∑ j : Fin L.E, sweepInflowList β L j (Finset.univ : Finset (Fin L.E)).toList f := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact linkOsc_sweepList_le_inflow_of_mem β L j _
          (Finset.mem_toList.mpr (Finset.mem_univ j)) hf
    _ ≤ ρ * sweepDrop β L f := sum_sweepInflowList_le β L ρ hρ _ hf

/-- **Geometric Full-Sweep Contraction of Total Oscillation:**
    When `0 ≤ ρ < 1`, `totalOsc (fullSweep β L f) ≤ ρ * totalOsc f`. -/
theorem totalOsc_fullSweep_le_mul (β : ℝ) (L : FiniteLattice) (ρ : ℝ)
    (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    totalOsc (fullSweep β L f) ≤ ρ * totalOsc f := by
  have h1 := totalOsc_fullSweep_contraction β L ρ hρ hf
  have h2 := totalOsc_fullSweep_le_mul_sweepDrop β L ρ hρ hf
  nlinarith

/-- Iterated geometric contraction: `totalOsc ((fullSweep β L)^[N] f) ≤ ρ^N * totalOsc f`. -/
theorem totalOsc_fullSweep_iterate_le (β : ℝ) (L : FiniteLattice) (ρ : ℝ)
    (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    ∀ N : ℕ, totalOsc ((fullSweep β L)^[N] f) ≤ ρ ^ N * totalOsc f
  | 0 => by simp
  | N + 1 => by
      have ih := totalOsc_fullSweep_iterate_le β L ρ hρ_nn hρ_lt hρ hf N
      have hstep := totalOsc_fullSweep_le_mul β L ρ hρ_nn hρ_lt hρ
        (fullSweep_iterate_continuous β L hf N)
      rw [Function.iterate_succ_apply', pow_succ']
      calc
        totalOsc (fullSweep β L ((fullSweep β L)^[N] f))
          ≤ ρ * totalOsc ((fullSweep β L)^[N] f) := hstep
        _ ≤ ρ * (ρ ^ N * totalOsc f) := mul_le_mul_of_nonneg_left ih hρ_nn
        _ = (ρ * ρ ^ N) * totalOsc f := by ring

/-- Telescoped drop bound across `N` sweeps:
    `totalOsc ((fullSweep β L)^[N] f) + (1 - ρ) * ∑ n < N, sweepDrop β L ((fullSweep β L)^[n] f) ≤ totalOsc f`. -/
lemma totalOsc_add_sum_sweepDrop_le (β : ℝ) (L : FiniteLattice) (ρ : ℝ)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    ∀ N : ℕ,
      totalOsc ((fullSweep β L)^[N] f) +
          (1 - ρ) * (∑ n ∈ Finset.range N, sweepDrop β L ((fullSweep β L)^[n] f)) ≤
        totalOsc f
  | 0 => by simp
  | N + 1 => by
      have ih := totalOsc_add_sum_sweepDrop_le β L ρ hρ hf N
      have hstep := totalOsc_fullSweep_contraction β L ρ hρ
        (fullSweep_iterate_continuous β L hf N)
      rw [Finset.sum_range_succ, Function.iterate_succ_apply']
      linarith

/-- **Uniform Telescoped Drop Bound:**
    `∑ n ∈ Finset.range N, sweepDrop β L ((fullSweep β L)^[n] f) ≤ (1 / (1 - ρ)) * totalOsc f`. -/
theorem sum_sweepDrop_le (β : ℝ) (L : FiniteLattice) (ρ : ℝ) (hρ_lt : ρ < 1)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) (N : ℕ) :
    ∑ n ∈ Finset.range N, sweepDrop β L ((fullSweep β L)^[n] f) ≤
      (1 / (1 - ρ)) * totalOsc f := by
  have htel := totalOsc_add_sum_sweepDrop_le β L ρ hρ hf N
  have hnn : 0 ≤ totalOsc ((fullSweep β L)^[N] f) :=
    totalOsc_nonneg (fullSweep_iterate_continuous β L hf N)
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hmul : (1 - ρ) * (∑ n ∈ Finset.range N, sweepDrop β L ((fullSweep β L)^[n] f)) ≤
      totalOsc f := by linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h1mρ]
  linarith

-- ============================================================================
-- Section 3: Pointwise Oscillation Bound, Popoviciu Inequalities & Remainder Vanishing
-- ============================================================================

/-- Interpolating configuration between `V` (at `k = 0`) and `U` (at `k = E`). -/
private def interpConfig {E : ℕ} (U V : GaugeConfig E) (k : ℕ) : GaugeConfig E :=
  fun j => if j.val < k then U j else V j

/-- Global oscillation bound: for every continuous `h : GaugeConfig E → ℝ` and all `U, V`,
    `|h U - h V| ≤ totalOsc h`. -/
theorem abs_sub_le_totalOsc {E : ℕ} {h : GaugeConfig E → ℝ} (hh : Continuous h)
    (U V : GaugeConfig E) :
    |h U - h V| ≤ totalOsc h := by
  let g : ℕ → ℝ := fun m => if hm : m < E then linkOsc h ⟨m, hm⟩ else 0
  have hstep : ∀ k : ℕ, k ≤ E →
      |h (interpConfig U V k) - h V| ≤ ∑ m ∈ Finset.range k, g m := by
    intro k
    induction k with
    | zero =>
        intro _
        have h0 : interpConfig U V 0 = V := by
          funext j; simp [interpConfig]
        rw [h0, sub_self, abs_zero]
        simp
    | succ k ih =>
        intro hk
        have hkE : k < E := Nat.lt_of_succ_le hk
        let jk : Fin E := ⟨k, hkE⟩
        have hupd1 : interpConfig U V (k + 1) =
            Function.update (interpConfig U V k) jk (U jk) := by
          funext j
          by_cases hj : j = jk
          · subst hj
            simp [interpConfig, jk]
          · have hne : j.val ≠ k := fun heq => hj (Fin.ext heq)
            simp only [Function.update_of_ne hj, interpConfig]
            have hiff : (j.val < k + 1) ↔ (j.val < k) := by omega
            simp [hiff]
        have hupd0 : interpConfig U V k =
            Function.update (interpConfig U V k) jk (V jk) := by
          funext j
          by_cases hj : j = jk
          · subst hj
            simp [interpConfig, jk]
          · simp [Function.update_of_ne hj]
        have hdiff : |h (interpConfig U V (k + 1)) - h (interpConfig U V k)| ≤ linkOsc h jk := by
          have h0 := abs_sub_update_le_linkOsc hh jk (interpConfig U V k) (U jk) (V jk)
          rwa [← hupd1, ← hupd0] at h0
        have htri : |h (interpConfig U V (k + 1)) - h V| ≤
            |h (interpConfig U V (k + 1)) - h (interpConfig U V k)| +
              |h (interpConfig U V k) - h V| := by
          have heq : h (interpConfig U V (k + 1)) - h V =
              (h (interpConfig U V (k + 1)) - h (interpConfig U V k)) +
                (h (interpConfig U V k) - h V) := by ring
          rw [heq]
          exact abs_add_le _ _
        have hih := ih (Nat.le_of_succ_le hk)
        rw [Finset.sum_range_succ]
        have hgk : g k = linkOsc h jk := by simp [g, hkE, jk]
        linarith
  have hE : interpConfig U V E = U := by
    funext j
    simp [interpConfig, j.isLt]
  have hsum_eq : ∑ m ∈ Finset.range E, g m = totalOsc h := by
    unfold totalOsc
    rw [← Fin.sum_univ_eq_sum_range (fun m => g m)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [g, j.isLt]
  have hbound := hstep E le_rfl
  rwa [hE, hsum_eq] at hbound

/-- Nonnegativity of `wilsonCovCan β L h h` and exact centered-square representation. -/
lemma wilsonCovCan_eq_integral_sq_sub (β : ℝ) (L : FiniteLattice)
    {h : GaugeConfig L.E → ℝ} (hh : Continuous h) :
    wilsonCovCan β L h h =
      ∫ U, (h U - wilsonExpect β L (prodHaarMeasure L.E canonicalHaarSU2) h) ^ 2
        ∂(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)) := by
  set π := prodHaarMeasure L.E canonicalHaarSU2
  set μ := wilsonMeasure β L π
  set m := wilsonExpect β L π h
  have hhh : Integrable (fun U => h U * h U) μ := integrable_of_continuous_config μ (hh.mul hh)
  have hhm : Integrable (fun U => 2 * m * h U) μ :=
    integrable_of_continuous_config μ (continuous_const.mul hh)
  have hsub : Integrable (fun U => h U * h U - 2 * m * h U) μ := hhh.sub hhm
  have hmm : Integrable (fun _ : GaugeConfig L.E => m ^ 2) μ := integrable_const _
  have hfun : (fun U => (h U - m) ^ 2) = fun U => (h U * h U - 2 * m * h U) + m ^ 2 := by
    funext U; ring
  rw [hfun, integral_add hsub hmm, integral_sub hhh hhm, integral_const_mul,
      integral_const, probReal_univ, one_smul]
  rw [integral_wilsonMeasure_eq_wilsonExpect, integral_wilsonMeasure_eq_wilsonExpect]
  unfold wilsonCovCan
  change wilsonExpect β L π (fun U => h U * h U) - m * m = _
  ring

lemma wilsonCovCan_nonneg (β : ℝ) (L : FiniteLattice)
    {h : GaugeConfig L.E → ℝ} (hh : Continuous h) :
    0 ≤ wilsonCovCan β L h h := by
  rw [wilsonCovCan_eq_integral_sq_sub β L hh]
  exact integral_nonneg fun U => sq_nonneg _

/-- **Global Popoviciu Variance Bound:**
    `wilsonCovCan β L h h ≤ (1 / 4) * (totalOsc h)^2`. -/
theorem wilsonCovCan_le_quarter_totalOsc_sq (β : ℝ) (L : FiniteLattice)
    {h : GaugeConfig L.E → ℝ} (hh : Continuous h) :
    wilsonCovCan β L h h ≤ (1 / 4 : ℝ) * (totalOsc h) ^ 2 := by
  set π := prodHaarMeasure L.E canonicalHaarSU2
  set μ := wilsonMeasure β L π
  set m := wilsonExpect β L π h
  obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn
    ⟨(fun _ => (1 : SU2)), Set.mem_univ _⟩ hh.continuousOn
  set a : ℝ := h U₀
  set D : ℝ := totalOsc h
  set c : ℝ := a + (1 / 2 : ℝ) * D
  have hsq_le : ∀ U : GaugeConfig L.E, (h U - c) ^ 2 ≤ (1 / 4 : ℝ) * D ^ 2 := by
    intro U
    have hlo : a ≤ h U := hU₀ (Set.mem_univ U)
    have hhi : h U ≤ a + D := by
      have hosc : |h U - a| ≤ D := abs_sub_le_totalOsc hh U U₀
      have hsub : 0 ≤ h U - a := sub_nonneg.mpr hlo
      rw [abs_of_nonneg hsub] at hosc
      linarith
    have habs : -(1 / 2 : ℝ) * D ≤ h U - c ∧ h U - c ≤ (1 / 2 : ℝ) * D := by
      constructor <;> dsimp [c] <;> linarith
    nlinarith
  have hshift :
      ∫ U, (h U - c) ^ 2 ∂μ = wilsonCovCan β L h h + (m - c) ^ 2 := by
    rw [wilsonCovCan_eq_integral_sq_sub β L hh]
    have h1 : Integrable (fun U => (h U - m) ^ 2) μ :=
      integrable_of_continuous_config μ ((hh.sub continuous_const).pow 2)
    have h2 : Integrable (fun U => 2 * (m - c) * (h U - m)) μ :=
      integrable_of_continuous_config μ (continuous_const.mul (hh.sub continuous_const))
    have h12 : Integrable (fun U => (h U - m) ^ 2 + 2 * (m - c) * (h U - m)) μ := h1.add h2
    have h3 : Integrable (fun _ : GaugeConfig L.E => (m - c) ^ 2) μ := integrable_const _
    have hexp : (fun U => (h U - c) ^ 2) =
        fun U => ((h U - m) ^ 2 + 2 * (m - c) * (h U - m)) + (m - c) ^ 2 := by
      funext U; ring
    have hzero : ∫ U, (h U - m) ∂μ = 0 := by
      rw [integral_sub (integrable_of_continuous_config μ hh) (integrable_const m),
          integral_wilsonMeasure_eq_wilsonExpect, integral_const, probReal_univ, one_smul]
      change m - m = 0
      ring
    rw [hexp, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
        hzero, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  have hint_c : Integrable (fun U => (h U - c) ^ 2) μ :=
    integrable_of_continuous_config μ ((hh.sub continuous_const).pow 2)
  have hmono : ∫ U, (h U - c) ^ 2 ∂μ ≤ (1 / 4 : ℝ) * D ^ 2 := by
    have h := integral_mono hint_c (integrable_const ((1 / 4 : ℝ) * D ^ 2)) hsq_le
    simpa [integral_const, probReal_univ] using h
  have hsq_nn : 0 ≤ (m - c) ^ 2 := sq_nonneg _
  linarith

/-- **Unconditional Remainder Vanishing:**
    Under the Dobrushin row-sum condition `ρ < 1`, the residual variance
    `wilsonCovCan β L ((fullSweep β L)^[N] f) ((fullSweep β L)^[N] f)` tends to `0` as `N → ∞`. -/
theorem wilson_fullSweep_var_tendsto_zero (β : ℝ) (L : FiniteLattice) (ρ : ℝ)
    (hρ_lt : ρ < 1)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    Filter.Tendsto
      (fun N : ℕ => wilsonCovCan β L ((fullSweep β L)^[N] f) ((fullSweep β L)^[N] f))
      Filter.atTop (nhds 0) := by
  by_cases hE : L.E = 0
  · have hzero : ∀ N : ℕ,
        wilsonCovCan β L ((fullSweep β L)^[N] f) ((fullSweep β L)^[N] f) = 0 := by
      intro N
      have hle := wilsonCovCan_le_quarter_totalOsc_sq β L (fullSweep_iterate_continuous β L hf N)
      have hge := wilsonCovCan_nonneg β L (fullSweep_iterate_continuous β L hf N)
      have hosc : totalOsc ((fullSweep β L)^[N] f) = 0 := by
        unfold totalOsc
        haveI : IsEmpty (Fin L.E) := by rw [hE]; infer_instance
        simp
      rw [hosc] at hle
      nlinarith
    simp_rw [hzero]
    exact tendsto_const_nhds
  · have hE_pos : 0 < L.E := Nat.pos_of_ne_zero hE
    have hρ_nn : 0 ≤ ρ := by
      have h0 := hρ ⟨0, hE_pos⟩
      have hsum_nn : 0 ≤ |β| * (∑ j ∈ Finset.univ.erase (⟨0, hE_pos⟩ : Fin L.E),
          (sharedPlaqCount L ⟨0, hE_pos⟩ j : ℝ)) := by positivity
      linarith
    refine squeeze_zero
      (g := fun N : ℕ => (1 / 4 : ℝ) * (ρ ^ N * totalOsc f) ^ 2)
      (fun N => wilsonCovCan_nonneg β L (fullSweep_iterate_continuous β L hf N))
      (fun N => ?_)
      ?_
    · exact le_trans
        (wilsonCovCan_le_quarter_totalOsc_sq β L (fullSweep_iterate_continuous β L hf N))
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (totalOsc_nonneg (fullSweep_iterate_continuous β L hf N))
            (totalOsc_fullSweep_iterate_le β L ρ hρ_nn hρ_lt hρ hf N) 2)
          (by positivity))
    · have hpow : Filter.Tendsto (fun N : ℕ => ρ ^ N) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt
      have hlim : Filter.Tendsto
          (fun N : ℕ => (1 / 4 : ℝ) * (ρ ^ N * totalOsc f) ^ 2) Filter.atTop
          (nhds ((1 / 4 : ℝ) * (0 * totalOsc f) ^ 2)) :=
        ((hpow.mul_const (totalOsc f)).pow 2).const_mul (1 / 4 : ℝ)
      simpa using hlim

-- ============================================================================
-- Section 4: Single-Link Conditional Popoviciu Bound & Global Interacting Variance Bound
-- ============================================================================

/-- **Unconditional Single-Link Conditional Popoviciu Bound:**
    For every continuous observable `h`, every link `i`, and every configuration `U`,
    `condVarLink β L i h U ≤ (1 / 4) * (linkOsc h i)^2`. -/
theorem condVarLink_le_quarter_linkOsc_sq (β : ℝ) (L : FiniteLattice) (i : Fin L.E)
    {h : GaugeConfig L.E → ℝ} (hh : Continuous h) (U : GaugeConfig L.E) :
    condVarLink β L i h U ≤ (1 / 4 : ℝ) * (linkOsc h i) ^ 2 := by
  set hU : SU2 → ℝ := fun w => h (Function.update U i w)
  have hhU_cont : Continuous hU := hh.comp (continuous_update_link i U)
  set wt : SU2 → ℝ := fun w => wilsonBoltzmann β L (Function.update U i w)
  have hwt_cont : Continuous wt := (continuous_wilsonBoltzmann β L).comp (continuous_update_link i U)
  have hwt_pos : ∀ w : SU2, 0 < wt w := fun w => wilsonBoltzmann_pos β L _
  set Z : ℝ := condZLink β L i U
  have hZ_pos : 0 < Z := condZLink_pos β L i U
  set m : ℝ := condExpectLink β L i h U
  obtain ⟨w₀, _, hw₀⟩ := isCompact_univ.exists_isMinOn ⟨(1 : SU2), Set.mem_univ _⟩
    hhU_cont.continuousOn
  set a : ℝ := hU w₀
  set D : ℝ := linkOsc h i
  set c : ℝ := a + (1 / 2 : ℝ) * D
  have hsq_le : ∀ w : SU2, (hU w - c) ^ 2 ≤ (1 / 4 : ℝ) * D ^ 2 := by
    intro w
    have hlo : a ≤ hU w := hw₀ (Set.mem_univ w)
    have hhi : hU w ≤ a + D := by
      have hosc : |hU w - a| ≤ D := abs_sub_update_le_linkOsc hh i U w w₀
      have hsub : 0 ≤ hU w - a := sub_nonneg.mpr hlo
      rw [abs_of_nonneg hsub] at hosc
      linarith
    have habs : -(1 / 2 : ℝ) * D ≤ hU w - c ∧ hU w - c ≤ (1 / 2 : ℝ) * D := by
      constructor <;> dsimp [c] <;> linarith
    nlinarith
  have hvar_eq :
      condVarLink β L i h U = (∫ w, (hU w - m) ^ 2 * wt w ∂canonicalHaarSU2) / Z := by
    change (∫ w, (h (Function.update U i w) - condExpectLink β L i h (Function.update U i w)) ^ 2 *
        wilsonBoltzmann β L (Function.update U i w) ∂canonicalHaarSU2) / Z = _
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only [hU, wt, m]
    rw [condExpectLink_update_self]
  have hint_wt : Integrable wt canonicalHaarSU2 := integrable_of_continuous_su2 _ hwt_cont
  have hint_hwt : Integrable (fun w => hU w * wt w) canonicalHaarSU2 :=
    integrable_of_continuous_su2 _ (hhU_cont.mul hwt_cont)
  have hint_1 : Integrable (fun w => (hU w - m) ^ 2 * wt w) canonicalHaarSU2 :=
    integrable_of_continuous_su2 _ (((hhU_cont.sub continuous_const).pow 2).mul hwt_cont)
  have hint_2 : Integrable (fun w => 2 * (m - c) * ((hU w - m) * wt w)) canonicalHaarSU2 :=
    integrable_of_continuous_su2 _
      (continuous_const.mul ((hhU_cont.sub continuous_const).mul hwt_cont))
  have hint_12 : Integrable (fun w => (hU w - m) ^ 2 * wt w + 2 * (m - c) * ((hU w - m) * wt w))
      canonicalHaarSU2 := hint_1.add hint_2
  have hint_3 : Integrable (fun w => (m - c) ^ 2 * wt w) canonicalHaarSU2 :=
    integrable_of_continuous_su2 _ (continuous_const.mul hwt_cont)
  have hcross_zero : ∫ w, (hU w - m) * wt w ∂canonicalHaarSU2 = 0 := by
    have hsub : (fun w => (hU w - m) * wt w) = fun w => hU w * wt w - m * wt w := by
      funext w; ring
    rw [hsub, integral_sub hint_hwt (hint_wt.const_mul m), integral_const_mul]
    have hmZ : m * Z = ∫ w, hU w * wt w ∂canonicalHaarSU2 := by
      dsimp only [m, Z, hU, wt]
      unfold condExpectLink
      exact div_mul_cancel₀ _ hZ_pos.ne'
    change (∫ w, hU w * wt w ∂canonicalHaarSU2) - m * Z = 0
    linarith
  have hshift_int :
      ∫ w, (hU w - c) ^ 2 * wt w ∂canonicalHaarSU2 =
        (∫ w, (hU w - m) ^ 2 * wt w ∂canonicalHaarSU2) + (m - c) ^ 2 * Z := by
    have hexp : (fun w => (hU w - c) ^ 2 * wt w) =
        fun w => ((hU w - m) ^ 2 * wt w + 2 * (m - c) * ((hU w - m) * wt w)) +
          (m - c) ^ 2 * wt w := by
      funext w; ring
    rw [hexp, integral_add hint_12 hint_3, integral_add hint_1 hint_2,
        integral_const_mul, hcross_zero, mul_zero, add_zero, integral_const_mul]
    rfl
  have hint_c : Integrable (fun w => (hU w - c) ^ 2 * wt w) canonicalHaarSU2 :=
    integrable_of_continuous_su2 _ (((hhU_cont.sub continuous_const).pow 2).mul hwt_cont)
  have hmono :
      ∫ w, (hU w - c) ^ 2 * wt w ∂canonicalHaarSU2 ≤ ((1 / 4 : ℝ) * D ^ 2) * Z := by
    have h := integral_mono hint_c (hint_wt.const_mul ((1 / 4 : ℝ) * D ^ 2))
      (fun w => mul_le_mul_of_nonneg_right (hsq_le w) (hwt_pos w).le)
    rw [integral_const_mul] at h
    exact h
  have hnum_le :
      ∫ w, (hU w - m) ^ 2 * wt w ∂canonicalHaarSU2 ≤ ((1 / 4 : ℝ) * D ^ 2) * Z := by
    have hnn : 0 ≤ (m - c) ^ 2 * Z := mul_nonneg (sq_nonneg _) hZ_pos.le
    linarith
  rw [hvar_eq, div_le_iff₀ hZ_pos]
  exact hnum_le

lemma wilsonExpect_condVarLink_le (β : ℝ) (L : FiniteLattice) (i : Fin L.E)
    {h : GaugeConfig L.E → ℝ} (hh : Continuous h) :
    wilsonExpect β L (prodHaarMeasure L.E canonicalHaarSU2) (condVarLink β L i h) ≤
      (1 / 4 : ℝ) * (linkOsc h i) ^ 2 := by
  set π := prodHaarMeasure L.E canonicalHaarSU2
  set μ := wilsonMeasure β L π
  rw [← integral_wilsonMeasure_eq_wilsonExpect]
  have hcont : Continuous (condVarLink β L i h) :=
    condExpectLink_continuous β L i ((hh.sub (condExpectLink_continuous β L i hh)).pow 2)
  have h := integral_mono (integrable_of_continuous_config μ hcont)
    (integrable_const ((1 / 4 : ℝ) * (linkOsc h i) ^ 2))
    (fun U => condVarLink_le_quarter_linkOsc_sq β L i hh U)
  simpa [integral_const, probReal_univ] using h

lemma sweepCondVarList_le (β : ℝ) (L : FiniteLattice) :
    ∀ (l : List (Fin L.E)) {h : GaugeConfig L.E → ℝ}, Continuous h →
      sweepCondVarList β L l h ≤ (1 / 4 : ℝ) * (sweepDropList β L l h) ^ 2
  | [], _, _ => by simp [sweepCondVarList, sweepDropList]
  | i :: is, h, hh => by
      have h1 := wilsonExpect_condVarLink_le β L i hh
      have h2 := sweepCondVarList_le β L is (condExpectLink_continuous β L i hh)
      have hx : 0 ≤ linkOsc h i := linkOsc_nonneg hh i
      have hy : 0 ≤ sweepDropList β L is (condExpectLink β L i h) :=
        sweepDropList_nonneg β L is (condExpectLink_continuous β L i hh)
      dsimp only [sweepCondVarList, sweepDropList]
      nlinarith

/-- **Single-Sweep Conditional Variance Bound:**
    `sweepCondVarSum β L h ≤ (1 / 4) * (sweepDrop β L h)^2`. -/
theorem sweepCondVarSum_le (β : ℝ) (L : FiniteLattice)
    {h : GaugeConfig L.E → ℝ} (hh : Continuous h) :
    sweepCondVarSum β L h ≤ (1 / 4 : ℝ) * (sweepDrop β L h) ^ 2 :=
  sweepCondVarList_le β L _ hh

private lemma sum_sq_le_sq_sum_range (N : ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    ∑ n ∈ Finset.range N, (a n) ^ 2 ≤ (∑ n ∈ Finset.range N, a n) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsum_nn : 0 ≤ ∑ n ∈ Finset.range N, a n := Finset.sum_nonneg fun n _ => ha n
      have haN : 0 ≤ a N := ha N
      nlinarith

-- ============================================================================
-- Section 5: Schur `ℓ²` Contraction, Per-Link Drop Vector & True `ℓ²`
--            Interacting Efron–Stein / Poincaré Inequality
-- ============================================================================

/-- Symmetric Dobrushin interaction matrix
    `C_{ij} = 0` for `i = j` and `C_{ij} = |β| * sharedPlaqCount L i j` for `i ≠ j`. -/
def dobMatrix (β : ℝ) (L : FiniteLattice) (i j : Fin L.E) : ℝ :=
  if i = j then 0 else |β| * (sharedPlaqCount L i j : ℝ)

lemma dobMatrix_nonneg (β : ℝ) (L : FiniteLattice) (i j : Fin L.E) :
    0 ≤ dobMatrix β L i j := by
  unfold dobMatrix
  split_ifs
  · exact le_rfl
  · positivity

lemma dobMatrix_self (β : ℝ) (L : FiniteLattice) (i : Fin L.E) :
    dobMatrix β L i i = 0 := by
  simp [dobMatrix]

lemma dobMatrix_symm (β : ℝ) (L : FiniteLattice) (i j : Fin L.E) :
    dobMatrix β L i j = dobMatrix β L j i := by
  unfold dobMatrix
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    rw [if_neg hij, if_neg hji]
    congr 2
    unfold sharedPlaqCount
    congr 1
    ext p
    simp [Bool.and_comm]

lemma sum_dobMatrix_row_le (β : ℝ) (L : FiniteLattice) (ρ : ℝ) (i : Fin L.E)
    (hρ : |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ) :
    ∑ j : Fin L.E, dobMatrix β L i j ≤ ρ := by
  have hsplit := (Finset.add_sum_erase Finset.univ (fun j => dobMatrix β L i j)
    (Finset.mem_univ i)).symm
  rw [hsplit, dobMatrix_self, zero_add]
  have herase :
      ∑ j ∈ Finset.univ.erase i, dobMatrix β L i j =
        |β| * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [dobMatrix, hji.symm]
  rw [herase]
  exact hρ

lemma sum_dobMatrix_col_le (β : ℝ) (L : FiniteLattice) (ρ : ℝ) (j : Fin L.E)
    (hρ : |β| * (∑ i ∈ Finset.univ.erase j, (sharedPlaqCount L j i : ℝ)) ≤ ρ) :
    ∑ i : Fin L.E, dobMatrix β L i j ≤ ρ := by
  have hsymm : (∑ i : Fin L.E, dobMatrix β L i j) = ∑ i : Fin L.E, dobMatrix β L j i :=
    Finset.sum_congr rfl fun i _ => dobMatrix_symm β L i j
  rw [hsymm]
  exact sum_dobMatrix_row_le β L ρ j hρ

/-- Elementary finite-sum Cauchy–Schwarz inequality via Lagrange's identity. -/
private lemma fin_sum_mul_sq_le {n : ℕ} (u v : Fin n → ℝ) :
    (∑ j : Fin n, u j * v j) ^ 2 ≤ (∑ j : Fin n, (u j) ^ 2) * (∑ j : Fin n, (v j) ^ 2) := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hid :
      ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 =
        2 * ((∑ i : Fin n, (u i) ^ 2) * (∑ j : Fin n, (v j) ^ 2) -
          (∑ i : Fin n, u i * v i) ^ 2) := by
    have hexp : ∀ i : Fin n,
        ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 =
          (u i) ^ 2 * (∑ j : Fin n, (v j) ^ 2) -
            2 * (u i * v i) * (∑ j : Fin n, u j * v j) +
            (v i) ^ 2 * (∑ j : Fin n, (u j) ^ 2) := by
      intro i
      have hterm : ∀ j : Fin n, (u i * v j - u j * v i) ^ 2 =
          ((u i) ^ 2 * (v j) ^ 2 - (2 * (u i * v i)) * (u j * v j)) + (v i) ^ 2 * (u j) ^ 2 := by
        intro j; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hmul : ∑ i : Fin n, 2 * (u i * v i) = 2 * ∑ i : Fin n, u i * v i := by
      rw [← Finset.mul_sum]
    rw [hmul]
    ring
  linarith

/-- Elementary `ℓ²` Minkowski / triangle inequality for nonnegative vectors. -/
private lemma sqrt_sum_sq_le_add_sqrt_sum_sq {n : ℕ} (s a b : Fin n → ℝ)
    (hs_nn : ∀ j, 0 ≤ s j) (ha_nn : ∀ j, 0 ≤ a j) (hb_nn : ∀ j, 0 ≤ b j)
    (hle : ∀ j, s j ≤ a j + b j) :
    Real.sqrt (∑ j : Fin n, (s j) ^ 2) ≤
      Real.sqrt (∑ j : Fin n, (a j) ^ 2) + Real.sqrt (∑ j : Fin n, (b j) ^ 2) := by
  have hA_nn : 0 ≤ ∑ j : Fin n, (a j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hB_nn : 0 ≤ ∑ j : Fin n, (b j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hCS := fin_sum_mul_sq_le a b
  have hcross_nn : 0 ≤ ∑ j : Fin n, a j * b j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (ha_nn j) (hb_nn j)
  have hcross_le : ∑ j : Fin n, a j * b j ≤
      Real.sqrt (∑ j : Fin n, (a j) ^ 2) * Real.sqrt (∑ j : Fin n, (b j) ^ 2) := by
    rw [← Real.sqrt_mul hA_nn]
    exact Real.le_sqrt_of_sq_le hCS
  have hsum_le :
      ∑ j : Fin n, (s j) ^ 2 ≤
        (Real.sqrt (∑ j : Fin n, (a j) ^ 2) + Real.sqrt (∑ j : Fin n, (b j) ^ 2)) ^ 2 := by
    calc
      ∑ j : Fin n, (s j) ^ 2
        ≤ ∑ j : Fin n, (a j + b j) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hs_nn j) (hle j) 2
      _ = (∑ j : Fin n, (a j) ^ 2) + 2 * (∑ j : Fin n, a j * b j) +
            (∑ j : Fin n, (b j) ^ 2) := by
          have hexp : ∀ j : Fin n, (a j + b j) ^ 2 = ((a j) ^ 2 + 2 * (a j * b j)) + (b j) ^ 2 :=
            fun j => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (∑ j : Fin n, (a j) ^ 2) +
            2 * (Real.sqrt (∑ j : Fin n, (a j) ^ 2) * Real.sqrt (∑ j : Fin n, (b j) ^ 2)) +
            (∑ j : Fin n, (b j) ^ 2) := by linarith
      _ = (Real.sqrt (∑ j : Fin n, (a j) ^ 2) + Real.sqrt (∑ j : Fin n, (b j) ^ 2)) ^ 2 := by
          have hsqA : (Real.sqrt (∑ j : Fin n, (a j) ^ 2)) ^ 2 = ∑ j : Fin n, (a j) ^ 2 :=
            Real.sq_sqrt hA_nn
          have hsqB : (Real.sqrt (∑ j : Fin n, (b j) ^ 2)) ^ 2 = ∑ j : Fin n, (b j) ^ 2 :=
            Real.sq_sqrt hB_nn
          nlinarith
  have hrhs_nn : 0 ≤ Real.sqrt (∑ j : Fin n, (a j) ^ 2) + Real.sqrt (∑ j : Fin n, (b j) ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨hrhs_nn, hsum_le⟩

/-- **Schur's Test in `ℓ²` for the Symmetric Dobrushin Matrix `dobMatrix`:**
    Under `∀ i, |β| * ∑_{j ≠ i} sharedPlaqCount L i j ≤ ρ` with `0 ≤ ρ`,
    `∑ i, (∑ j, dobMatrix β L i j * x j)^2 ≤ ρ^2 * ∑ j, (x j)^2`. -/
theorem schur_l2_contraction (β : ℝ) (L : FiniteLattice) (ρ : ℝ) (hρ_nn : 0 ≤ ρ)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    (x : Fin L.E → ℝ) :
    ∑ i : Fin L.E, (∑ j : Fin L.E, dobMatrix β L i j * x j) ^ 2 ≤
      ρ ^ 2 * ∑ j : Fin L.E, (x j) ^ 2 := by
  have hrow : ∀ i : Fin L.E,
      (∑ j : Fin L.E, dobMatrix β L i j * x j) ^ 2 ≤
        ρ * ∑ j : Fin L.E, dobMatrix β L i j * (x j) ^ 2 := by
    intro i
    let u : Fin L.E → ℝ := fun j => Real.sqrt (dobMatrix β L i j)
    let v : Fin L.E → ℝ := fun j => Real.sqrt (dobMatrix β L i j) * x j
    have hCS := fin_sum_mul_sq_le u v
    have huv : ∀ j : Fin L.E, u j * v j = dobMatrix β L i j * x j := by
      intro j
      dsimp only [u, v]
      rw [← mul_assoc, Real.mul_self_sqrt (dobMatrix_nonneg β L i j)]
    have hu2 : ∀ j : Fin L.E, (u j) ^ 2 = dobMatrix β L i j := fun j =>
      Real.sq_sqrt (dobMatrix_nonneg β L i j)
    have hv2 : ∀ j : Fin L.E, (v j) ^ 2 = dobMatrix β L i j * (x j) ^ 2 := by
      intro j
      dsimp only [v]
      rw [mul_pow, Real.sq_sqrt (dobMatrix_nonneg β L i j)]
    simp_rw [huv, hu2, hv2] at hCS
    have hsum_v_nn : 0 ≤ ∑ j : Fin L.E, dobMatrix β L i j * (x j) ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (dobMatrix_nonneg β L i j) (sq_nonneg _)
    exact le_trans hCS (mul_le_mul_of_nonneg_right (sum_dobMatrix_row_le β L ρ i (hρ i)) hsum_v_nn)
  calc
    ∑ i : Fin L.E, (∑ j : Fin L.E, dobMatrix β L i j * x j) ^ 2
      ≤ ∑ i : Fin L.E, ρ * ∑ j : Fin L.E, dobMatrix β L i j * (x j) ^ 2 :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = ρ * ∑ i : Fin L.E, ∑ j : Fin L.E, dobMatrix β L i j * (x j) ^ 2 := by
        rw [← Finset.mul_sum]
    _ = ρ * ∑ j : Fin L.E, (∑ i : Fin L.E, dobMatrix β L i j) * (x j) ^ 2 := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
    _ ≤ ρ * ∑ j : Fin L.E, ρ * (x j) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hρ_nn
        exact mul_le_mul_of_nonneg_right (sum_dobMatrix_col_le β L ρ j (hρ j)) (sq_nonneg _)
    _ = ρ ^ 2 * ∑ j : Fin L.E, (x j) ^ 2 := by
        rw [← Finset.mul_sum]
        ring

/-- Per-link oscillation drop vector along a sweep list `l`: records `linkOsc h_before_i i`
    at the step where link `i` is updated. -/
def sweepDropVecList (β : ℝ) (L : FiniteLattice) :
    List (Fin L.E) → (GaugeConfig L.E → ℝ) → Fin L.E → ℝ
  | [], _, _ => 0
  | i :: is, f, j =>
      (if j = i then linkOsc f i else 0) +
        sweepDropVecList β L is (condExpectLink β L i f) j

/-- Per-link oscillation drop vector across one full systematic-scan sweep. -/
def sweepDropVec (β : ℝ) (L : FiniteLattice) (f : GaugeConfig L.E → ℝ) : Fin L.E → ℝ :=
  sweepDropVecList β L (Finset.univ : Finset (Fin L.E)).toList f

lemma sweepDropVecList_nonneg (β : ℝ) (L : FiniteLattice) :
    ∀ (l : List (Fin L.E)) {f : GaugeConfig L.E → ℝ}, Continuous f →
      ∀ j : Fin L.E, 0 ≤ sweepDropVecList β L l f j
  | [], _, _, _ => le_rfl
  | i :: is, _, hf, j => by
      dsimp only [sweepDropVecList]
      refine add_nonneg ?_ (sweepDropVecList_nonneg β L is (condExpectLink_continuous β L i hf) j)
      split_ifs
      · exact linkOsc_nonneg hf i
      · exact le_rfl

lemma sweepDropVec_nonneg (β : ℝ) (L : FiniteLattice)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) (j : Fin L.E) :
    0 ≤ sweepDropVec β L f j :=
  sweepDropVecList_nonneg β L _ hf j

private lemma sweepDropVecList_eq_zero_of_not_mem (β : ℝ) (L : FiniteLattice) :
    ∀ (l : List (Fin L.E)) (f : GaugeConfig L.E → ℝ) {j : Fin L.E},
      j ∉ l → sweepDropVecList β L l f j = 0
  | [], _, _, _ => rfl
  | i :: is, f, j, hmem => by
      have hji : j ≠ i := fun h => hmem (by simp [h])
      have hnot : j ∉ is := fun h => hmem (List.mem_cons_of_mem i h)
      simp [sweepDropVecList, hji, sweepDropVecList_eq_zero_of_not_mem β L is _ hnot]

/-- **Per-Link `ℓ²` Single-Sweep Conditional Variance Bound:**
    for any duplicate-free list `l`,
    `sweepCondVarList β L l h ≤ (1 / 4) * ∑ j, (sweepDropVecList β L l h j)^2`. -/
lemma sweepCondVarList_le_sum_sq (β : ℝ) (L : FiniteLattice) :
    ∀ (l : List (Fin L.E)), l.Nodup → ∀ {h : GaugeConfig L.E → ℝ}, Continuous h →
      sweepCondVarList β L l h ≤
        (1 / 4 : ℝ) * ∑ j : Fin L.E, (sweepDropVecList β L l h j) ^ 2
  | [], _, _, _ => by simp [sweepCondVarList, sweepDropVecList]
  | i :: is, hnodup, h, hh => by
      rcases List.nodup_cons.mp hnodup with ⟨hi_notin, his_nodup⟩
      have h1 := wilsonExpect_condVarLink_le β L i hh
      have h2 := sweepCondVarList_le_sum_sq β L is his_nodup (condExpectLink_continuous β L i hh)
      have hdi : sweepDropVecList β L is (condExpectLink β L i h) i = 0 :=
        sweepDropVecList_eq_zero_of_not_mem β L is _ hi_notin
      have hsq_split :
          ∑ j : Fin L.E, (sweepDropVecList β L (i :: is) h j) ^ 2 =
            (linkOsc h i) ^ 2 +
              ∑ j : Fin L.E, (sweepDropVecList β L is (condExpectLink β L i h) j) ^ 2 := by
        have hpt : ∀ j : Fin L.E,
            (sweepDropVecList β L (i :: is) h j) ^ 2 =
              (if j = i then (linkOsc h i) ^ 2 else 0) +
                (sweepDropVecList β L is (condExpectLink β L i h) j) ^ 2 := by
          intro j
          dsimp only [sweepDropVecList]
          by_cases hji : j = i
          · subst hji
            simp [hdi]
          · simp [hji]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp
      dsimp only [sweepCondVarList]
      rw [hsq_split]
      linarith

/-- **Full-Sweep `ℓ²` Conditional Variance Bound:**
    `sweepCondVarSum β L h ≤ (1 / 4) * ∑ j, (sweepDropVec β L h j)^2`. -/
theorem sweepCondVarSum_le_sum_sq (β : ℝ) (L : FiniteLattice)
    {h : GaugeConfig L.E → ℝ} (hh : Continuous h) :
    sweepCondVarSum β L h ≤ (1 / 4 : ℝ) * ∑ j : Fin L.E, (sweepDropVec β L h j) ^ 2 :=
  sweepCondVarList_le_sum_sq β L _ (Finset.nodup_toList _) hh

/-- **Coupled Before/After Oscillation-Drop Inequality along any Duplicate-Free List `l`:**
    for every `j : Fin L.E`,
    `sweepDropVecList β L l f j + linkOsc (sweepList β L l f) j ≤ linkOsc f j + ∑ i, dobMatrix β L i j * sweepDropVecList β L l f i`. -/
lemma sweepDropVecList_add_linkOsc_le (β : ℝ) (L : FiniteLattice) :
    ∀ (l : List (Fin L.E)), l.Nodup → ∀ {f : GaugeConfig L.E → ℝ}, Continuous f →
      ∀ j : Fin L.E,
        sweepDropVecList β L l f j + linkOsc (sweepList β L l f) j ≤
          linkOsc f j + ∑ i : Fin L.E, dobMatrix β L i j * sweepDropVecList β L l f i
  | [], _, f, _, j => by simp [sweepDropVecList, sweepList]
  | k :: is, hnodup, f, hf, j => by
      rcases List.nodup_cons.mp hnodup with ⟨hk_notin, his_nodup⟩
      have ih := sweepDropVecList_add_linkOsc_le β L is his_nodup
        (condExpectLink_continuous β L k hf) j
      have hdk : sweepDropVecList β L is (condExpectLink β L k f) k = 0 :=
        sweepDropVecList_eq_zero_of_not_mem β L is _ hk_notin
      have hsum_rhs :
          ∑ i : Fin L.E, dobMatrix β L i j * sweepDropVecList β L (k :: is) f i =
            dobMatrix β L k j * linkOsc f k +
              ∑ i : Fin L.E,
                dobMatrix β L i j * sweepDropVecList β L is (condExpectLink β L k f) i := by
        have hpt : ∀ i : Fin L.E,
            dobMatrix β L i j * sweepDropVecList β L (k :: is) f i =
              (if i = k then dobMatrix β L k j * linkOsc f k else 0) +
                dobMatrix β L i j * sweepDropVecList β L is (condExpectLink β L k f) i := by
          intro i
          dsimp only [sweepDropVecList]
          by_cases hik : i = k
          · subst hik; simp [mul_add]
          · simp [hik]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp
      dsimp only [sweepList]
      rw [hsum_rhs]
      by_cases hjk : j = k
      · subst hjk
        have hdrop_j : sweepDropVecList β L (j :: is) f j = linkOsc f j := by
          simp [sweepDropVecList, hdk]
        rw [hdrop_j, dobMatrix_self, zero_mul, zero_add]
        rw [hdk, zero_add, linkOsc_condExpectLink_self] at ih
        linarith
      · have hdrop_j : sweepDropVecList β L (k :: is) f j =
            sweepDropVecList β L is (condExpectLink β L k f) j := by
          simp [sweepDropVecList, hjk]
        rw [hdrop_j]
        have hstep : linkOsc (condExpectLink β L k f) j ≤
            linkOsc f j + dobMatrix β L k j * linkOsc f k := by
          have hkj : k ≠ j := Ne.symm hjk
          simpa [dobMatrix, hkj] using linkOsc_condExpectLink_ne β L hkj hf
        linarith

/-- Cumulative per-link oscillation drop over the first `N` full sweeps. -/
def cumDrop (β : ℝ) (L : FiniteLattice) (f : GaugeConfig L.E → ℝ) (N : ℕ) (j : Fin L.E) : ℝ :=
  ∑ n ∈ Finset.range N, sweepDropVec β L ((fullSweep β L)^[n] f) j

lemma cumDrop_nonneg (β : ℝ) (L : FiniteLattice) {f : GaugeConfig L.E → ℝ} (hf : Continuous f)
    (N : ℕ) (j : Fin L.E) :
    0 ≤ cumDrop β L f N j :=
  Finset.sum_nonneg fun n _ => sweepDropVec_nonneg β L (fullSweep_iterate_continuous β L hf n) j

/-- Telescoped per-link inequality over `N` sweeps:
    `cumDrop β L f N j + linkOsc ((fullSweep β L)^[N] f) j ≤ linkOsc f j + ∑ i, dobMatrix β L i j * cumDrop β L f N i`. -/
lemma cumDrop_add_linkOsc_le (β : ℝ) (L : FiniteLattice)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    ∀ (N : ℕ) (j : Fin L.E),
      cumDrop β L f N j + linkOsc ((fullSweep β L)^[N] f) j ≤
        linkOsc f j + ∑ i : Fin L.E, dobMatrix β L i j * cumDrop β L f N i
  | 0, j => by simp [cumDrop]
  | N + 1, j => by
      have ih := cumDrop_add_linkOsc_le β L hf N j
      have hstep := sweepDropVecList_add_linkOsc_le β L
        (Finset.univ : Finset (Fin L.E)).toList (Finset.nodup_toList _)
        (fullSweep_iterate_continuous β L hf N) j
      have hcum : cumDrop β L f (N + 1) j =
          cumDrop β L f N j + sweepDropVec β L ((fullSweep β L)^[N] f) j := by
        unfold cumDrop
        rw [Finset.sum_range_succ]
      have hsum_rhs :
          ∑ i : Fin L.E, dobMatrix β L i j * cumDrop β L f (N + 1) i =
            (∑ i : Fin L.E, dobMatrix β L i j * cumDrop β L f N i) +
              ∑ i : Fin L.E, dobMatrix β L i j * sweepDropVec β L ((fullSweep β L)^[N] f) i := by
        have hpt : ∀ i : Fin L.E,
            dobMatrix β L i j * cumDrop β L f (N + 1) i =
              dobMatrix β L i j * cumDrop β L f N i +
                dobMatrix β L i j * sweepDropVec β L ((fullSweep β L)^[N] f) i := by
          intro i
          unfold cumDrop
          rw [Finset.sum_range_succ, mul_add]
        simp_rw [hpt, Finset.sum_add_distrib]
      rw [hcum, hsum_rhs, Function.iterate_succ_apply']
      change (cumDrop β L f N j + sweepDropVec β L ((fullSweep β L)^[N] f) j) +
          linkOsc (fullSweep β L ((fullSweep β L)^[N] f)) j ≤ _
      change sweepDropVec β L ((fullSweep β L)^[N] f) j +
          linkOsc (fullSweep β L ((fullSweep β L)^[N] f)) j ≤
          linkOsc ((fullSweep β L)^[N] f) j +
            ∑ i : Fin L.E, dobMatrix β L i j * sweepDropVec β L ((fullSweep β L)^[N] f) i at hstep
      linarith

/-- **Uniform `ℓ²` Bound on Cumulative Per-Link Drops:**
    `∑ j, (cumDrop β L f N j)^2 ≤ (1 / (1 - ρ)^2) * ∑ j, (linkOsc f j)^2`. -/
theorem sum_sq_cumDrop_le (β : ℝ) (L : FiniteLattice) (ρ : ℝ)
    (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) (N : ℕ) :
    ∑ j : Fin L.E, (cumDrop β L f N j) ^ 2 ≤
      (1 / (1 - ρ) ^ 2) * ∑ j : Fin L.E, (linkOsc f j) ^ 2 := by
  set s : Fin L.E → ℝ := cumDrop β L f N
  set a : Fin L.E → ℝ := linkOsc f
  set b : Fin L.E → ℝ := fun j => ∑ i : Fin L.E, dobMatrix β L i j * s i
  have hs_nn : ∀ j, 0 ≤ s j := fun j => cumDrop_nonneg β L hf N j
  have ha_nn : ∀ j, 0 ≤ a j := fun j => linkOsc_nonneg hf j
  have hb_nn : ∀ j, 0 ≤ b j := fun j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (dobMatrix_nonneg β L i j) (hs_nn i)
  have hle : ∀ j, s j ≤ a j + b j := by
    intro j
    have htel := cumDrop_add_linkOsc_le β L hf N j
    have hrem : 0 ≤ linkOsc ((fullSweep β L)^[N] f) j :=
      linkOsc_nonneg (fullSweep_iterate_continuous β L hf N) j
    linarith
  have htri := sqrt_sum_sq_le_add_sqrt_sum_sq s a b hs_nn ha_nn hb_nn hle
  have hschur : ∑ j : Fin L.E, (b j) ^ 2 ≤ ρ ^ 2 * ∑ j : Fin L.E, (s j) ^ 2 := by
    have hsymm : ∀ j : Fin L.E, b j = ∑ i : Fin L.E, dobMatrix β L j i * s i := fun j =>
      Finset.sum_congr rfl fun i _ => by rw [dobMatrix_symm]
    simp_rw [hsymm]
    exact schur_l2_contraction β L ρ hρ_nn hρ s
  have hS_nn : 0 ≤ ∑ j : Fin L.E, (s j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hA_nn : 0 ≤ ∑ j : Fin L.E, (a j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsqrt_b : Real.sqrt (∑ j : Fin L.E, (b j) ^ 2) ≤ ρ * Real.sqrt (∑ j : Fin L.E, (s j) ^ 2) := by
    calc
      Real.sqrt (∑ j : Fin L.E, (b j) ^ 2)
        ≤ Real.sqrt (ρ ^ 2 * ∑ j : Fin L.E, (s j) ^ 2) := Real.sqrt_le_sqrt hschur
      _ = Real.sqrt (ρ ^ 2) * Real.sqrt (∑ j : Fin L.E, (s j) ^ 2) :=
          Real.sqrt_mul (sq_nonneg ρ) _
      _ = ρ * Real.sqrt (∑ j : Fin L.E, (s j) ^ 2) := by rw [Real.sqrt_sq hρ_nn]
  have h1mρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hlin : (1 - ρ) * Real.sqrt (∑ j : Fin L.E, (s j) ^ 2) ≤
      Real.sqrt (∑ j : Fin L.E, (a j) ^ 2) := by linarith
  have hsq : ((1 - ρ) * Real.sqrt (∑ j : Fin L.E, (s j) ^ 2)) ^ 2 ≤
      (Real.sqrt (∑ j : Fin L.E, (a j) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h1mρ_pos.le (Real.sqrt_nonneg _)) hlin 2
  rw [mul_pow, Real.sq_sqrt hS_nn, Real.sq_sqrt hA_nn] at hsq
  have hpos_sq : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos h1mρ_pos
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos_sq]
  linarith

/-- **COMPLETELY UNCONDITIONAL `ℓ²` INTERACTING EFRON–STEIN / POINCARÉ INEQUALITY
    ON THE CANONICAL `SU(2)` WILSON MEASURE (ZERO GLOBAL HYPOTHESES):**
    For any finite lattice `L : FiniteLattice`, coupling `β : ℝ`, contraction parameter
    `ρ < 1` satisfying the Dobrushin row-sum condition
    `∀ i, |β| * ∑_{j ≠ i} sharedPlaqCount L i j ≤ ρ`, and every continuous observable
    `f : GaugeConfig L.E → ℝ`:
      `wilsonCovCan β L f f ≤ (1 / (4 * (1 - ρ)^2)) * ∑ j : Fin L.E, (linkOsc f j)^2`. -/
theorem wilson_unconditional_interacting_variance_bound (β : ℝ) (L : FiniteLattice) (ρ : ℝ)
    (hρ_lt : ρ < 1)
    (hρ : ∀ i : Fin L.E, |β| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    wilsonCovCan β L f f ≤
      (1 / (4 * (1 - ρ) ^ 2)) * ∑ j : Fin L.E, (linkOsc f j) ^ 2 := by
  by_cases hE : L.E = 0
  · haveI : IsEmpty (Fin L.E) := by rw [hE]; infer_instance
    have hle := wilsonCovCan_le_quarter_totalOsc_sq β L hf
    have hosc : totalOsc f = 0 := by unfold totalOsc; simp
    rw [hosc] at hle
    simpa using hle
  · have hE_pos : 0 < L.E := Nat.pos_of_ne_zero hE
    have hρ_nn : 0 ≤ ρ := by
      have h0 := hρ ⟨0, hE_pos⟩
      have hsum_nn : 0 ≤ |β| * (∑ j ∈ Finset.univ.erase (⟨0, hE_pos⟩ : Fin L.E),
          (sharedPlaqCount L ⟨0, hE_pos⟩ j : ℝ)) := by positivity
      linarith
    have h1mρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
    have hfinite : ∀ N : ℕ,
        wilsonCovCan β L f f ≤
          (1 / (4 * (1 - ρ) ^ 2)) * (∑ j : Fin L.E, (linkOsc f j) ^ 2) +
            wilsonCovCan β L ((fullSweep β L)^[N] f) ((fullSweep β L)^[N] f) := by
      intro N
      have hdecomp := wilson_fullSweep_iterate_variance_decomp β L hf N
      have hsum_var :
          ∑ n ∈ Finset.range N, sweepCondVarSum β L ((fullSweep β L)^[n] f) ≤
            (1 / 4 : ℝ) * ∑ j : Fin L.E, (cumDrop β L f N j) ^ 2 := by
        calc
          ∑ n ∈ Finset.range N, sweepCondVarSum β L ((fullSweep β L)^[n] f)
            ≤ ∑ n ∈ Finset.range N,
                (1 / 4 : ℝ) * ∑ j : Fin L.E, (sweepDropVec β L ((fullSweep β L)^[n] f) j) ^ 2 := by
              refine Finset.sum_le_sum fun n _ => ?_
              exact sweepCondVarSum_le_sum_sq β L (fullSweep_iterate_continuous β L hf n)
          _ = (1 / 4 : ℝ) *
                ∑ n ∈ Finset.range N,
                  ∑ j : Fin L.E, (sweepDropVec β L ((fullSweep β L)^[n] f) j) ^ 2 := by
              rw [← Finset.mul_sum]
          _ = (1 / 4 : ℝ) *
                ∑ j : Fin L.E,
                  ∑ n ∈ Finset.range N, (sweepDropVec β L ((fullSweep β L)^[n] f) j) ^ 2 := by
              rw [Finset.sum_comm]
          _ ≤ (1 / 4 : ℝ) * ∑ j : Fin L.E, (cumDrop β L f N j) ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
              exact sum_sq_le_sq_sum_range N
                (fun n => sweepDropVec β L ((fullSweep β L)^[n] f) j)
                (fun n => sweepDropVec_nonneg β L (fullSweep_iterate_continuous β L hf n) j)
      have hcum_l2 := sum_sq_cumDrop_le β L ρ hρ_nn hρ_lt hρ hf N
      have hcomb :
          (1 / 4 : ℝ) * ((1 / (1 - ρ) ^ 2) * ∑ j : Fin L.E, (linkOsc f j) ^ 2) =
            (1 / (4 * (1 - ρ) ^ 2)) * ∑ j : Fin L.E, (linkOsc f j) ^ 2 := by
        field_simp [h1mρ_pos.ne']
      have hbound_var :
          ∑ n ∈ Finset.range N, sweepCondVarSum β L ((fullSweep β L)^[n] f) ≤
            (1 / (4 * (1 - ρ) ^ 2)) * ∑ j : Fin L.E, (linkOsc f j) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hcum_l2 (by positivity : (0 : ℝ) ≤ 1 / 4)
        linarith
      linarith
    have htend := wilson_fullSweep_var_tendsto_zero β L ρ hρ_lt hρ hf
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev := (Metric.tendsto_atTop.mp htend) ε hε
    rcases hev with ⟨N, hN⟩
    have hdist : dist (wilsonCovCan β L ((fullSweep β L)^[N] f) ((fullSweep β L)^[N] f)) 0 < ε :=
      hN N le_rfl
    rw [Real.dist_eq, sub_zero] at hdist
    have hrem_lt : wilsonCovCan β L ((fullSweep β L)^[N] f) ((fullSweep β L)^[N] f) < ε :=
      lt_of_le_of_lt (le_abs_self _) hdist
    have hfin := hfinite N
    linarith

/-- **COMPLETELY UNCONDITIONAL UNIFORM-IN-VOLUME 4D TORUS `ℓ²` INTERACTING
    EFRON–STEIN / POINCARÉ INEQUALITY:**
    For ALL `N ≥ 3`, ALL `β : ℝ` with `18 * |β| < 1`, and ALL continuous observables
    `f : GaugeConfig (torus4D N hN).E → ℝ` on the actual 4D periodic hypercubic `SU(2)`
    Wilson probability space:
      `wilsonCovCan β (torus4D N hN) f f ≤ (1 / (4 * (1 - 18 * |β|)^2)) * ∑ j, (linkOsc f j)^2`
    — strictly uniform in the 4D lattice size `N` (beating global Popoviciu by a factor of
    `4 N⁴` on extensive observables), with ZERO global oscillation, variance decomposition,
    or energy domination hypotheses. -/
theorem wilson_4d_torus_unconditional_interacting_variance_bound
    (N : ℕ) (hN : 3 ≤ N) (β : ℝ) (hβ : 18 * |β| < 1)
    {f : GaugeConfig (torus4D N hN).E → ℝ} (hf : Continuous f) :
    wilsonCovCan β (torus4D N hN) f f ≤
      (1 / (4 * (1 - 18 * |β|) ^ 2)) * ∑ j : Fin (torus4D N hN).E, (linkOsc f j) ^ 2 := by
  refine wilson_unconditional_interacting_variance_bound β (torus4D N hN) (18 * |β|) hβ ?_ hf
  intro i
  have hnat : ∑ j ∈ Finset.univ.erase i,
      sharedPlaqCount (torus4D N hN) i j ≤ 18 :=
    torus4D_sum_sharedPlaqCount_le_18 N hN i
  have hreal : (∑ j ∈ Finset.univ.erase i,
      (sharedPlaqCount (torus4D N hN) i j : ℝ)) ≤ 18 := by
    exact_mod_cast hnat
  calc
    |β| * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount (torus4D N hN) i j : ℝ)
      ≤ |β| * 18 := mul_le_mul_of_nonneg_left hreal (abs_nonneg β)
    _ = 18 * |β| := by ring

end

end MathIR.YM.SU2WilsonUnconditionalPoincareBridge

#print axioms MathIR.YM.SU2WilsonUnconditionalPoincareBridge.wilson_fullSweep_variance_decomp
#print axioms MathIR.YM.SU2WilsonUnconditionalPoincareBridge.wilson_fullSweep_iterate_variance_decomp
#print axioms MathIR.YM.SU2WilsonUnconditionalPoincareBridge.totalOsc_condExpectLink_contraction
#print axioms MathIR.YM.SU2WilsonUnconditionalPoincareBridge.totalOsc_fullSweep_contraction
#print axioms MathIR.YM.SU2WilsonUnconditionalPoincareBridge.totalOsc_fullSweep_le_mul_sweepDrop
#print axioms MathIR.YM.SU2WilsonUnconditionalPoincareBridge.sum_sweepDrop_le
#print axioms MathIR.YM.SU2WilsonUnconditionalPoincareBridge.wilson_fullSweep_var_tendsto_zero
#print axioms MathIR.YM.SU2WilsonUnconditionalPoincareBridge.condVarLink_le_quarter_linkOsc_sq
#print axioms MathIR.YM.SU2WilsonUnconditionalPoincareBridge.sweepCondVarSum_le
#print axioms MathIR.YM.SU2WilsonUnconditionalPoincareBridge.schur_l2_contraction
#print axioms MathIR.YM.SU2WilsonUnconditionalPoincareBridge.sweepCondVarSum_le_sum_sq
#print axioms MathIR.YM.SU2WilsonUnconditionalPoincareBridge.sum_sq_cumDrop_le
#print axioms MathIR.YM.SU2WilsonUnconditionalPoincareBridge.wilson_unconditional_interacting_variance_bound
#print axioms MathIR.YM.SU2WilsonUnconditionalPoincareBridge.wilson_4d_torus_unconditional_interacting_variance_bound
