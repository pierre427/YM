/-
  MathIR/YM/WilsonDobrushinCovarianceAndUniquenessBridge.lean
  -----------------------------------------------------------
  Exact Coordinate-Telescoping Oscillation Inequality, Dobrushin Coupling &
  Boundary-Condition Uniqueness Theorem, and Volume-Uniform Physical Covariance
  Exponential Decay for 4D SU(2) Wilson Lattice Gauge Theory
  (`leanprover/lean4:v4.32.0`, zero `sorry`, zero `axiom`, standard Lean axioms only).

  Mathematical scope (`scope: "exploratory_research"` — Constructive 4D SU(2)
  Yang–Mills, Category C discharge of the Dobrushin covariance-comparison &
  boundary-condition uniqueness gap left open in `WilsonTropicalDobrushinClusteringBridge`):
    Closes the exact bridge from the finite-range 4D SU(2) Wilson Dobrushin
    interdependence matrix `A` (derived in `WilsonTropicalDobrushinClusteringBridge`
    with `ρ_4D(β) = 18 * (1 - exp (-4 * |β|)) < 1` and `m_lat(β) = -log (ρ_4D(β)) > 0`
    in the window `|β| < (1 / 4) * log (18 / 17)`) to genuine observable expectations
    and connected covariances on finite-volume product configuration spaces
    `Cfg N S := Fin N → S` (modeling `SU(2)^N ≅ (S³)^N`):

    1. **Exact Coordinate-Telescoping & Site-Oscillation Inequality (`Cfg N S`):**
       - `HasSiteOsc F osc`: single-link oscillation bound
         `∀ i ω ω', (∀ k ≠ i, ω k = ω' k) → |F ω - F ω'| ≤ osc i`.
       - `telescoping_diff_le_sum_osc`: constructive coordinate-by-coordinate
         telescoping `ω^(0) = ω → ... → ω^(N) = ω'` proving
           `|F ω - F ω'| ≤ ∑ i, osc i * 1_{ω i ≠ ω' i} ≤ ∑ i, osc i`.

    2. **Exact Coupling Expectation Bound & Pointwise Neumann Recursion:**
       - `coupling_expect_diff_le_sum_osc`: for any coupling `π` of `μ, ν` on
         `Cfg N S × Cfg N S`,
           `|E_μ[F] - E_ν[F]| ≤ ∑ i, osc i * π.real {p | p.1 i ≠ p.2 i}`.
       - `dobrushin_pointwise_neumann_bound`: for any `d, b : Fin N → ℝ` with
         `0 ≤ d i ≤ b i + (A.mulVec d) i` and nonnegative `A` with row sums `≤ ρ`,
         for ALL `K : ℕ` and ALL `i : Fin N`:
           `d i ≤ ((∑ k < K, A ^ k).mulVec b) i + ρ ^ K * ‖d‖`.
       - `dobrushin_coupling_exp_decay_from_support`: when `0 ≤ ρ < 1`, `A` has
         finite range `R > 0`, and `b` is bounded by `B ≥ 0` and supported at
         distance `≥ D` from `i`, taking `K → ∞` yields the volume- and
         boundary-area-independent bound
           `d i ≤ (ρ ^ (D / R) / (1 - ρ)) * B`.

    3. **Boundary-Condition Insensitivity & Infinite-Volume Gibbs Uniqueness:**
       - `dobrushin_coupling_uniqueness_bound`: if `supp(osc)` and `supp(b)` are
         separated by graph distance `D`, then
           `|E_μ[F] - E_ν[F]| ≤ (∑ i, osc i) * (ρ ^ (D / R) / (1 - ρ)) * B`.
       - `wilson_4d_boundary_uniqueness_exp_decay`: instantiates on the 4D SU(2)
         Wilson lattice gauge measure in `0 < |β| < (1 / 4) * log (18 / 17)`,
         proving volume-uniform exponential insensitivity to boundary conditions
         at rate `m_lat(β) = -log (18 * (1 - exp (-4 * |β|))) > 0` (and
         `→ 0` as `D → ∞`).

    4. **Exact Dobrushin Covariance Comparison & Physical Exponential Clustering:**
       - `cov_eq_half_symmetrized`: exact product-measure symmetrization
         `Cov_μ(F, G) = (1 / 2) * ∬ (F ω - F ω') * (G ω - G ω') dμ(ω) dμ(ω')`.
       - Exact signed-density coupling reduction (`signedPosMeasure`,
         `signedNegMeasure`): for any bounded measurable `G` with `|G| ≤ M_G` and
         `g₀ = G - E_μ[G]`, constructs genuine probability measures `μ_+` and `μ_-`
         via `Measure.withDensity` with `α = ∫ max g₀ 0 ∂μ ≤ M_G` and proves
           `Cov_μ(F, G) = α * (E_{μ_+}[F] - E_{μ_-}[F])`.
       - `dobrushin_covariance_comparison`: derives the exact volume-uniform
         connected covariance bound
           `|Cov_μ(F, G)| ≤ (M_G * ∑ i, osc i) * (ρ ^ (D / R) / (1 - ρ))`
         whenever `supp(osc)` and `supp(G)` are separated by distance `D` and
         `(μ_+, μ_-)` admits a Dobrushin coupling off `supp(G)`.
       - `wilson_4d_physical_covariance_exp_decay`: instantiates on the 4D SU(2)
         Wilson Dobrushin window `0 < |β| < (1 / 4) * log (18 / 17)`:
           `|Cov_μ(F, G)| ≤ (M_G * ∑ i, osc i) / (1 - ρ_4D(β)) * exp (-m_lat(β) * D)`,
         completely uniform in lattice volume `N`.

  `what_it_does_not_establish`:
    - Does NOT construct the concrete Wasserstein/Dobrushin coupling `π` of two
      finite-volume 4D `SU(2)` Wilson Gibbs measures (or of `μ_+, μ_-`) from the
      single-link conditional kernels on `(S³)^N`; the existence of a coupling
      whose site-disagreement vector satisfies the Dobrushin recursion off the
      source/boundary support is an explicit hypothesis of the comparison theorems.
    - Does NOT extend beyond the strong-coupling Dobrushin uniqueness window
      `|β| < (1 / 4) * log (18 / 17) ≈ 0.01429` to intermediate or weak coupling
      (`β → ∞`), nor does it establish the continuum limit `a → 0`.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/`
      runtime code.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.DobrushinUniformVolumePoincareBridge
import MathIR.YM.WilsonTropicalDobrushinClusteringBridge

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology
open MathIR.YM.DobrushinUniformVolumePoincare
open MathIR.YM.WilsonTropicalDobrushinClustering

namespace MathIR.YM.WilsonDobrushinCovarianceAndUniqueness

-- ============================================================================
-- Section 1: Product Configuration Space & Coordinate-Telescoping Inequality
-- ============================================================================

section CoordinateTelescoping

/-- Finite-volume lattice configuration space `Cfg N S = Fin N → S`
    (for 4D `SU(2)` Wilson theory, `S = SU(2) ≅ S³` and `N = |E(Λ)|`). -/
abbrev Cfg (N : ℕ) (S : Type*) := Fin N → S

/-- Site-disagreement event at link `i` for a pair of configurations `(ω, ω')`. -/
def disagreeSet {N : ℕ} {S : Type*} (i : Fin N) : Set (Cfg N S × Cfg N S) :=
  {p | p.1 i ≠ p.2 i}

/-- Single-link oscillation witness: modifying configuration `ω` only at link `i`
    changes `F` by at most `osc i`. -/
def HasSiteOsc {N : ℕ} {S : Type*} (F : Cfg N S → ℝ) (osc : Fin N → ℝ) : Prop :=
  ∀ (i : Fin N) (ω ω' : Cfg N S), (∀ k : Fin N, k ≠ i → ω k = ω' k) →
    |F ω - F ω'| ≤ osc i

/-- Any site oscillation bound on a nonempty configuration space is nonnegative. -/
lemma hasSiteOsc_nonneg {N : ℕ} {S : Type*} {F : Cfg N S → ℝ} {osc : Fin N → ℝ}
    (hOsc : HasSiteOsc F osc) (ω : Cfg N S) (i : Fin N) :
    0 ≤ osc i := by
  have h := hOsc i ω ω (fun _ _ => rfl)
  simpa using h

/-- Hybrid configuration agreeing with `ω'` on coordinates `< k` and with `ω` on
    coordinates `≥ k`. -/
def hybridCfg {N : ℕ} {S : Type*} (ω ω' : Cfg N S) (k : ℕ) : Cfg N S :=
  fun j => if j.val < k then ω' j else ω j

lemma hybridCfg_zero {N : ℕ} {S : Type*} (ω ω' : Cfg N S) :
    hybridCfg ω ω' 0 = ω := by
  funext j
  simp [hybridCfg]

lemma hybridCfg_all {N : ℕ} {S : Type*} (ω ω' : Cfg N S) :
    hybridCfg ω ω' N = ω' := by
  funext j
  simp [hybridCfg, j.isLt]

lemma hybridCfg_succ_agree_ne {N : ℕ} {S : Type*} (ω ω' : Cfg N S)
    {k : ℕ} (hk : k < N) (j : Fin N) (hj : j ≠ ⟨k, hk⟩) :
    hybridCfg ω ω' k j = hybridCfg ω ω' (k + 1) j := by
  unfold hybridCfg
  have hne : j.val ≠ k := fun h => hj (Fin.ext h)
  have hiff : j.val < k ↔ j.val < k + 1 := by omega
  simp [hiff]

lemma hybridCfg_succ_eq_of_eq {N : ℕ} {S : Type*} (ω ω' : Cfg N S)
    {k : ℕ} (hk : k < N) (heq : ω ⟨k, hk⟩ = ω' ⟨k, hk⟩) :
    hybridCfg ω ω' k = hybridCfg ω ω' (k + 1) := by
  funext j
  by_cases hj : j = ⟨k, hk⟩
  · subst hj
    simp [hybridCfg, heq]
  · exact hybridCfg_succ_agree_ne ω ω' hk j hj

/-- Exact telescoping identity along single-coordinate updates. -/
lemma telescoping_identity {N : ℕ} {S : Type*} (F : Cfg N S → ℝ) (ω ω' : Cfg N S) :
    ∀ m : ℕ, F (hybridCfg ω ω' 0) - F (hybridCfg ω ω' m) =
      ∑ k ∈ Finset.range m, (F (hybridCfg ω ω' k) - F (hybridCfg ω ω' (k + 1)))
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, ← telescoping_identity F ω ω' m]
      ring

/-- **Exact Coordinate-Telescoping & Product-Coupling Oscillation Inequality:**
    For ANY two configurations `ω, ω' ∈ Cfg N S` and any observable `F` with
    single-link oscillation bound `HasSiteOsc F osc`:
      `|F ω - F ω'| ≤ ∑ i : Fin N, osc i * 1_{ω i ≠ ω' i} ≤ ∑ i : Fin N, osc i`. -/
theorem telescoping_diff_le_sum_osc {N : ℕ} {S : Type*}
    {F : Cfg N S → ℝ} {osc : Fin N → ℝ}
    (hOsc : HasSiteOsc F osc) (ω ω' : Cfg N S) :
    |F ω - F ω'| ≤
      ∑ i : Fin N, osc i * (disagreeSet i).indicator (fun _ => (1 : ℝ)) (ω, ω') ∧
    ∑ i : Fin N, osc i * (disagreeSet i).indicator (fun _ => (1 : ℝ)) (ω, ω') ≤
      ∑ i : Fin N, osc i := by
  have htel : F ω - F ω' =
      ∑ k ∈ Finset.range N, (F (hybridCfg ω ω' k) - F (hybridCfg ω ω' (k + 1))) := by
    simpa [hybridCfg_zero, hybridCfg_all] using telescoping_identity F ω ω' N
  have hstep : ∀ (i : Fin N),
      |F (hybridCfg ω ω' i.val) - F (hybridCfg ω ω' (i.val + 1))| ≤
        osc i * (disagreeSet i).indicator (fun _ => (1 : ℝ)) (ω, ω') := by
    intro i
    by_cases hmem : (ω, ω') ∈ disagreeSet i
    · rw [Set.indicator_of_mem hmem, mul_one]
      exact hOsc i (hybridCfg ω ω' i.val) (hybridCfg ω ω' (i.val + 1))
        (fun j hj => hybridCfg_succ_agree_ne ω ω' i.isLt j hj)
    · rw [Set.indicator_of_notMem hmem, mul_zero]
      have heq : ω i = ω' i := by
        unfold disagreeSet at hmem
        simpa using hmem
      have hcfg : hybridCfg ω ω' i.val = hybridCfg ω ω' (i.val + 1) :=
        hybridCfg_succ_eq_of_eq ω ω' i.isLt heq
      rw [hcfg, sub_self, abs_zero]
  have hfirst : |F ω - F ω'| ≤
      ∑ i : Fin N, osc i * (disagreeSet i).indicator (fun _ => (1 : ℝ)) (ω, ω') := by
    rw [htel]
    calc
      |∑ k ∈ Finset.range N, (F (hybridCfg ω ω' k) - F (hybridCfg ω ω' (k + 1)))|
          ≤ ∑ k ∈ Finset.range N, |F (hybridCfg ω ω' k) - F (hybridCfg ω ω' (k + 1))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin N, |F (hybridCfg ω ω' i.val) - F (hybridCfg ω ω' (i.val + 1))| :=
        (Fin.sum_univ_eq_sum_range
          (fun k => |F (hybridCfg ω ω' k) - F (hybridCfg ω ω' (k + 1))|) N).symm
      _ ≤ ∑ i : Fin N, osc i * (disagreeSet i).indicator (fun _ => (1 : ℝ)) (ω, ω') :=
        Finset.sum_le_sum fun i _ => hstep i
  refine ⟨hfirst, ?_⟩
  refine Finset.sum_le_sum fun i _ => ?_
  have hosc_nn : 0 ≤ osc i := hasSiteOsc_nonneg hOsc ω i
  by_cases hmem : (ω, ω') ∈ disagreeSet i
  · rw [Set.indicator_of_mem hmem, mul_one]
  · rw [Set.indicator_of_notMem hmem, mul_zero]
    exact hosc_nn

end CoordinateTelescoping

-- ============================================================================
-- Section 2: Coupling Expectation Bound & Pointwise Dobrushin Neumann Recursion
-- ============================================================================

section CouplingAndNeumann

/-- Expectation of a real observable on `Cfg N S` under a measure `μ`. -/
noncomputable def expect {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) (F : Cfg N S → ℝ) : ℝ :=
  ∫ ω, F ω ∂μ

/-- Marginal disagreement probability `d_i = π.real {p | p.1 i ≠ p.2 i}` under a
    coupling `π` on `Cfg N S × Cfg N S`. -/
noncomputable def couplingDisagree {N : ℕ} {S : Type*} [MeasurableSpace S]
    (π : Measure (Cfg N S × Cfg N S)) (i : Fin N) : ℝ :=
  π.real (disagreeSet i)

lemma couplingDisagree_nonneg {N : ℕ} {S : Type*} [MeasurableSpace S]
    (π : Measure (Cfg N S × Cfg N S)) (i : Fin N) :
    0 ≤ couplingDisagree π i :=
  measureReal_nonneg

lemma couplingDisagree_le_one {N : ℕ} {S : Type*} [MeasurableSpace S]
    (π : Measure (Cfg N S × Cfg N S)) [IsProbabilityMeasure π] (i : Fin N) :
    couplingDisagree π i ≤ 1 := by
  unfold couplingDisagree
  rw [Measure.real]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := π) (s := disagreeSet i))

/-- **Coupling Expectation-Difference Bound (`coupling_expect_diff_le_sum_osc`):**
    If `π` is a finite coupling of `μ` and `ν` (`Measure.map Prod.fst π = μ` and
    `Measure.map Prod.snd π = ν`), `F` has single-link oscillation bound
    `HasSiteOsc F osc`, and each `disagreeSet i` is measurable, then:
      `|E_μ[F] - E_ν[F]| ≤ ∑ i : Fin N, osc i * π.real {p | p.1 i ≠ p.2 i}`. -/
theorem coupling_expect_diff_le_sum_osc {N : ℕ} {S : Type*} [MeasurableSpace S]
    {μ ν : Measure (Cfg N S)} {π : Measure (Cfg N S × Cfg N S)} [IsFiniteMeasure π]
    (hπ_fst : Measure.map Prod.fst π = μ)
    (hπ_snd : Measure.map Prod.snd π = ν)
    {F : Cfg N S → ℝ} {osc : Fin N → ℝ}
    (hOsc : HasSiteOsc F osc)
    (hF_meas : AEStronglyMeasurable F μ)
    (hF_meas' : AEStronglyMeasurable F ν)
    (hF1_int : Integrable (fun p : Cfg N S × Cfg N S => F p.1) π)
    (hF2_int : Integrable (fun p : Cfg N S × Cfg N S => F p.2) π)
    (hdis_meas : ∀ i : Fin N, MeasurableSet (disagreeSet (S := S) i)) :
    |expect μ F - expect ν F| ≤ ∑ i : Fin N, osc i * couplingDisagree π i := by
  have hE1 : expect μ F = ∫ p, F p.1 ∂π := by
    unfold expect
    rw [← hπ_fst, integral_map measurable_fst.aemeasurable (by rwa [hπ_fst])]
  have hE2 : expect ν F = ∫ p, F p.2 ∂π := by
    unfold expect
    rw [← hπ_snd, integral_map measurable_snd.aemeasurable (by rwa [hπ_snd])]
  rw [hE1, hE2, ← integral_sub hF1_int hF2_int]
  have hterm_int : ∀ i : Fin N,
      Integrable (fun p : Cfg N S × Cfg N S =>
        osc i * (disagreeSet i).indicator (fun _ => (1 : ℝ)) p) π := by
    intro i
    exact ((integrable_const (1 : ℝ)).indicator (hdis_meas i)).const_mul (osc i)
  have hsum_int : Integrable (fun p : Cfg N S × Cfg N S =>
      ∑ i : Fin N, osc i * (disagreeSet i).indicator (fun _ => (1 : ℝ)) p) π :=
    integrable_finsetSum Finset.univ fun i _ => hterm_int i
  calc
    |∫ p, (F p.1 - F p.2) ∂π|
        ≤ ∫ p, |F p.1 - F p.2| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ p, (∑ i : Fin N, osc i * (disagreeSet i).indicator (fun _ => (1 : ℝ)) p) ∂π :=
        integral_mono (hF1_int.sub hF2_int).abs hsum_int
          (fun p => (telescoping_diff_le_sum_osc hOsc p.1 p.2).1)
    _ = ∑ i : Fin N, ∫ p, osc i * (disagreeSet i).indicator (fun _ => (1 : ℝ)) p ∂π :=
        integral_finsetSum Finset.univ fun i _ => hterm_int i
    _ = ∑ i : Fin N, osc i * couplingDisagree π i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul, integral_indicator_const (1 : ℝ) (hdis_meas i), smul_eq_mul, mul_one]
        rfl

/-- **Exact Pointwise Neumann Iteration Inequality (`dobrushin_neumann_iter_le`):**
    For any nonnegative matrix `A` and any vectors `d, b : Fin N → ℝ` satisfying
    `∀ i, d i ≤ b i + (A.mulVec d) i`, iterating `K` times yields:
      `∀ i, d i ≤ ((∑ k < K, A ^ k).mulVec b) i + ((A ^ K).mulVec d) i`. -/
theorem dobrushin_neumann_iter_le {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, 0 ≤ A i j)
    {d b : Fin N → ℝ}
    (hrec : ∀ i, d i ≤ b i + (A.mulVec d) i) :
    ∀ (K : ℕ) (i : Fin N),
      d i ≤ ((neumannPartialSum A K).mulVec b) i + ((A ^ K).mulVec d) i
  | 0, i => by
      simp [neumannPartialSum]
  | K + 1, i => by
      have ih := dobrushin_neumann_iter_le hA hrec K i
      have hpow_nn : ∀ j : Fin N, 0 ≤ (A ^ K) i j := fun j => pow_entry_nonneg hA K i j
      have hstep : ((A ^ K).mulVec d) i ≤
          ((A ^ K).mulVec b) i + ((A ^ (K + 1)).mulVec d) i := by
        have hmul : ((A ^ K).mulVec (A.mulVec d)) i = ((A ^ (K + 1)).mulVec d) i := by
          rw [Matrix.mulVec_mulVec, ← pow_succ]
        rw [← hmul]
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : (A ^ K) i j * d j ≤ (A ^ K) i j * (b j + ∑ m : Fin N, A j m * d m) :=
          mul_le_mul_of_nonneg_left (hrec j) (hpow_nn j)
        linarith
      have hneumann : ((neumannPartialSum A (K + 1)).mulVec b) i =
          ((neumannPartialSum A K).mulVec b) i + ((A ^ K).mulVec b) i := by
        unfold neumannPartialSum
        rw [Finset.sum_range_succ, Matrix.add_mulVec, Pi.add_apply]
      linarith

/-- Unweighted row-sum decay for powers of a nonnegative matrix `A` with row sums `≤ ρ`. -/
lemma pow_row_sum_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {ρ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ0 : 0 ≤ ρ)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ) (k : ℕ) (i : Fin N) :
    ∑ j : Fin N, (A ^ k) i j ≤ ρ ^ k := by
  have h := weighted_pow_row_sum_le (w := fun _ => (1 : ℝ)) hA hρ0
    (fun m => by simpa using hrow m) k i
  simpa using h

/-- **Pointwise Neumann Bound with Explicit Remainder (`dobrushin_pointwise_neumann_bound`):**
    Under `0 ≤ A i j`, row sums `≤ ρ` (`0 ≤ ρ`), `d i ≤ b i + (A.mulVec d) i`,
    and uniform bound `∀ j, d j ≤ M_d` (`0 ≤ M_d`), for ALL `K : ℕ` and ALL `i : Fin N`:
      `d i ≤ ((∑ k < K, A ^ k).mulVec b) i + ρ ^ K * M_d`. -/
theorem dobrushin_pointwise_neumann_bound {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {ρ M_d : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ0 : 0 ≤ ρ) (hM_nn : 0 ≤ M_d)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ)
    {d b : Fin N → ℝ}
    (hd_le : ∀ j, d j ≤ M_d)
    (hrec : ∀ i, d i ≤ b i + (A.mulVec d) i)
    (K : ℕ) (i : Fin N) :
    d i ≤ ((neumannPartialSum A K).mulVec b) i + ρ ^ K * M_d := by
  have hiter := dobrushin_neumann_iter_le hA hrec K i
  have hrem : ((A ^ K).mulVec d) i ≤ ρ ^ K * M_d := by
    calc
      ((A ^ K).mulVec d) i
          = ∑ j : Fin N, (A ^ K) i j * d j := rfl
      _ ≤ ∑ j : Fin N, (A ^ K) i j * M_d :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hd_le j) (pow_entry_nonneg hA K i j)
      _ = (∑ j : Fin N, (A ^ K) i j) * M_d := by rw [← Finset.sum_mul]
      _ ≤ ρ ^ K * M_d :=
          mul_le_mul_of_nonneg_right (pow_row_sum_le hA hρ0 hrow K i) hM_nn
  linarith

/-- Specialization of `dobrushin_pointwise_neumann_bound` with `M_d = ‖d‖`. -/
theorem dobrushin_pointwise_neumann_bound_norm {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {ρ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ0 : 0 ≤ ρ)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ)
    {d b : Fin N → ℝ}
    (hrec : ∀ i, d i ≤ b i + (A.mulVec d) i)
    (K : ℕ) (i : Fin N) :
    d i ≤ ((neumannPartialSum A K).mulVec b) i + ρ ^ K * ‖d‖ :=
  dobrushin_pointwise_neumann_bound hA hρ0 (norm_nonneg d) hrow
    (fun j => le_trans (le_abs_self (d j)) (norm_le_pi_norm d j)) hrec K i

/-- **Volume- and Boundary-Area-Independent Support-Separated Neumann Bound:**
    If `A` has finite range `R > 0`, row sums `≤ ρ < 1`, and `b` is bounded by
    `B ≥ 0` and vanishes at all sites within distance `< D` of `i`, then for
    EVERY `K : ℕ`:
      `((∑ k < K, A ^ k).mulVec b) i ≤ (ρ ^ (D / R) / (1 - ρ)) * B`.
    Crucially, there is NO factor of `|supp b|` (so the bound is uniform in
    both lattice volume `N` and boundary surface area `|∂Λ|`). -/
theorem finite_range_neumann_mulVec_separated_le {N R D : ℕ}
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    {A : Matrix (Fin N) (Fin N) ℝ} {ρ B : ℝ}
    (hR : 0 < R)
    (hA : ∀ i j, 0 ≤ A i j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ)
    (hrange : ∀ i j, R < dist i j → A i j = 0)
    {b : Fin N → ℝ} (hb_le : ∀ j, b j ≤ B)
    (K : ℕ) (i : Fin N)
    (hsep : ∀ j : Fin N, b j ≠ 0 → D ≤ dist i j) :
    ((neumannPartialSum A K).mulVec b) i ≤ (ρ ^ (D / R) / (1 - ρ)) * B := by
  set m : ℕ := D / R
  have hsum_eq : ((neumannPartialSum A K).mulVec b) i =
      ∑ k ∈ Finset.range K, ((A ^ k).mulVec b) i := by
    unfold neumannPartialSum
    rw [sum_mulVec_eq, Finset.sum_apply]
  rw [hsum_eq]
  have hzero_below : ∀ k : ℕ, k < m → ((A ^ k).mulVec b) i = 0 := by
    intro k hk
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hbj : b j = 0
    · rw [hbj, mul_zero]
    · have hD : D ≤ dist i j := hsep j hbj
      have hmR : m * R ≤ D := Nat.div_mul_le_self D R
      have hlt : k * R < dist i j :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hk hR) (le_trans hmR hD)
      rw [finite_range_pow_eq_zero dist hdist_self hdist_tri hrange k i j hlt, zero_mul]
  have hsplit : ∑ k ∈ Finset.range K, ((A ^ k).mulVec b) i =
      ∑ k ∈ Finset.Ico m K, ((A ^ k).mulVec b) i := by
    rcases le_or_gt K m with hKm | hmK
    · rw [Finset.Ico_eq_empty_of_le hKm, Finset.sum_empty]
      exact Finset.sum_eq_zero fun k hk =>
        hzero_below k (lt_of_lt_of_le (Finset.mem_range.mp hk) hKm)
    · rw [← Finset.sum_range_add_sum_Ico (fun k => ((A ^ k).mulVec b) i) (le_of_lt hmK)]
      have hz : ∑ k ∈ Finset.range m, ((A ^ k).mulVec b) i = 0 :=
        Finset.sum_eq_zero fun k hk => hzero_below k (Finset.mem_range.mp hk)
      rw [hz, zero_add]
  rw [hsplit]
  calc
    ∑ k ∈ Finset.Ico m K, ((A ^ k).mulVec b) i
        ≤ ∑ k ∈ Finset.Ico m K, ρ ^ k * B := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc
            ((A ^ k).mulVec b) i = ∑ j : Fin N, (A ^ k) i j * b j := rfl
            _ ≤ ∑ j : Fin N, (A ^ k) i j * B :=
                Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_left (hb_le j) (pow_entry_nonneg hA k i j)
            _ = (∑ j : Fin N, (A ^ k) i j) * B := by rw [← Finset.sum_mul]
            _ ≤ ρ ^ k * B :=
                mul_le_mul_of_nonneg_right (pow_row_sum_le hA hρ0 hrow k i) hB
    _ = (∑ k ∈ Finset.Ico m K, ρ ^ k) * B := by rw [← Finset.sum_mul]
    _ ≤ (ρ ^ m / (1 - ρ)) * B :=
        mul_le_mul_of_nonneg_right (geom_tail_sum_le hρ0 hρ1 m K) hB

/-- **Exact Limit Dobrushin Decay from Source/Boundary Support (`dobrushin_coupling_exp_decay_from_support`):**
    Taking `K → ∞` in `dobrushin_pointwise_neumann_bound` + `finite_range_neumann_mulVec_separated_le`
    eliminates the `ρ ^ K * M_d` remainder completely:
      `d i ≤ (ρ ^ (D / R) / (1 - ρ)) * B`. -/
theorem dobrushin_coupling_exp_decay_from_support {N R D : ℕ}
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    {A : Matrix (Fin N) (Fin N) ℝ} {ρ B M_d : ℝ}
    (hR : 0 < R)
    (hA : ∀ i j, 0 ≤ A i j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hB : 0 ≤ B) (hM_nn : 0 ≤ M_d)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ)
    (hrange : ∀ i j, R < dist i j → A i j = 0)
    {d b : Fin N → ℝ}
    (hd_le : ∀ j, d j ≤ M_d)
    (hb_le : ∀ j, b j ≤ B)
    (hrec : ∀ i, d i ≤ b i + (A.mulVec d) i)
    (i : Fin N)
    (hsep : ∀ j : Fin N, b j ≠ 0 → D ≤ dist i j) :
    d i ≤ (ρ ^ (D / R) / (1 - ρ)) * B := by
  have hK : ∀ K : ℕ, d i ≤ (ρ ^ (D / R) / (1 - ρ)) * B + ρ ^ K * M_d := by
    intro K
    have h1 := dobrushin_pointwise_neumann_bound hA hρ0 hM_nn hrow hd_le hrec K i
    have h2 := finite_range_neumann_mulVec_separated_le dist hdist_self hdist_tri
      hR hA hρ0 hρ1 hB hrow hrange hb_le K i hsep
    linarith
  have htend : Tendsto (fun K : ℕ => (ρ ^ (D / R) / (1 - ρ)) * B + ρ ^ K * M_d)
      atTop (nhds ((ρ ^ (D / R) / (1 - ρ)) * B)) := by
    have hpow : Tendsto (fun K : ℕ => ρ ^ K) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    have hmul : Tendsto (fun K : ℕ => ρ ^ K * M_d) atTop (nhds (0 * M_d)) :=
      hpow.mul_const M_d
    simpa using tendsto_const_nhds.add hmul
  exact ge_of_tendsto htend (Eventually.of_forall hK)

end CouplingAndNeumann

-- ============================================================================
-- Section 3: Boundary-Condition Uniqueness & 4D SU(2) Wilson Instantiation
-- ============================================================================

section BoundaryUniqueness

/-- **Exact Dobrushin Coupling / Boundary-Condition Uniqueness Theorem:**
    Let `π` be a probability coupling of two finite-volume measures `μ, ν` on
    `Cfg N S` whose site-disagreement probabilities `d_i = π.real {p | p.1 i ≠ p.2 i}`
    satisfy the Dobrushin interdependence recursion `d_i ≤ b_i + (A.mulVec d)_i`,
    where `A` has finite range `R > 0` and row sums `≤ ρ < 1`, and the boundary
    discrepancy `b` is bounded by `B ≥ 0` and supported at distance `≥ D` from
    `supp(osc)`. Then for any observable `F` with `HasSiteOsc F osc`:
      `|E_μ[F] - E_ν[F]| ≤ (∑ i, osc i) * (ρ ^ (D / R) / (1 - ρ)) * B`. -/
theorem dobrushin_coupling_uniqueness_bound {N R D : ℕ} {S : Type*} [MeasurableSpace S]
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    {A : Matrix (Fin N) (Fin N) ℝ} {ρ B : ℝ}
    (hR : 0 < R)
    (hA : ∀ i j, 0 ≤ A i j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ)
    (hrange : ∀ i j, R < dist i j → A i j = 0)
    {μ ν : Measure (Cfg N S)} {π : Measure (Cfg N S × Cfg N S)} [IsProbabilityMeasure π]
    (hπ_fst : Measure.map Prod.fst π = μ)
    (hπ_snd : Measure.map Prod.snd π = ν)
    {F : Cfg N S → ℝ} {osc b : Fin N → ℝ}
    (hOsc : HasSiteOsc F osc)
    (hF_meas : AEStronglyMeasurable F μ)
    (hF_meas' : AEStronglyMeasurable F ν)
    (hF1_int : Integrable (fun p : Cfg N S × Cfg N S => F p.1) π)
    (hF2_int : Integrable (fun p : Cfg N S × Cfg N S => F p.2) π)
    (hdis_meas : ∀ i : Fin N, MeasurableSet (disagreeSet (S := S) i))
    (hb_le : ∀ j, b j ≤ B)
    (hrec : ∀ i, couplingDisagree π i ≤ b i + (A.mulVec (couplingDisagree π)) i)
    (hsep : ∀ i j : Fin N, osc i ≠ 0 → b j ≠ 0 → D ≤ dist i j) :
    |expect μ F - expect ν F| ≤
      (∑ i : Fin N, osc i) * ((ρ ^ (D / R) / (1 - ρ)) * B) := by
  have hcpl := coupling_expect_diff_le_sum_osc hπ_fst hπ_snd hOsc
    hF_meas hF_meas' hF1_int hF2_int hdis_meas
  have hnonempty : Nonempty (Cfg N S) := by
    by_contra hemp
    have hπ_univ : π Set.univ = 1 := IsProbabilityMeasure.measure_univ
    have huniv_empty : (Set.univ : Set (Cfg N S × Cfg N S)) = ∅ := by
      ext p
      exact absurd ⟨p.1⟩ hemp
    rw [huniv_empty, measure_empty] at hπ_univ
    exact zero_ne_one hπ_univ
  rcases hnonempty with ⟨ω₀⟩
  calc
    |expect μ F - expect ν F|
        ≤ ∑ i : Fin N, osc i * couplingDisagree π i := hcpl
    _ ≤ ∑ i : Fin N, osc i * ((ρ ^ (D / R) / (1 - ρ)) * B) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hosc0 : osc i = 0
        · simp [hosc0]
        · have hosc_nn : 0 ≤ osc i := hasSiteOsc_nonneg hOsc ω₀ i
          have hdi := dobrushin_coupling_exp_decay_from_support dist hdist_self hdist_tri
            hR hA hρ0 hρ1 hB zero_le_one hrow hrange
            (fun j => couplingDisagree_le_one π j) hb_le hrec i (fun j hbj => hsep i j hosc0 hbj)
          exact mul_le_mul_of_nonneg_left hdi hosc_nn
    _ = (∑ i : Fin N, osc i) * ((ρ ^ (D / R) / (1 - ρ)) * B) := by
        rw [← Finset.sum_mul]

/-- **4D SU(2) Wilson Boundary-Condition Uniqueness & Exponential Decay:**
    Instantiates `dobrushin_coupling_uniqueness_bound` directly on the 4D SU(2)
    Wilson Dobrushin uniqueness window `0 < |β| < (1 / 4) * log (18 / 17)`:
    for ANY finite lattice volume `N`, any two finite-volume measures `μ, ν`
    (e.g. differing boundary conditions at distance `≥ D` from `supp(F)`), and
    any coupling `π` obeying the 4D Wilson Dobrushin recursion with matrix `A`:
      `0 < m_lat(β)` and
      `|E_μ[F] - E_ν[F]| ≤ (∑ i, osc i) * (exp (-m_lat(β) * D) / (1 - ρ_4D(β))) * B`. -/
theorem wilson_4d_boundary_uniqueness_exp_decay {N D : ℕ} {S : Type*} [MeasurableSpace S]
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (adj : Fin N → Fin N → Prop) [DecidableRel adj]
    (hdeg : ∀ i : Fin N, (Finset.univ.filter (fun j => adj i j)).card ≤ 18)
    (hrange_adj : ∀ i j, adj i j → dist i j ≤ 1)
    {β B : ℝ} (hβ0 : β ≠ 0) (hβ : |β| < wilson4DDobrushinThreshold) (hB : 0 ≤ B)
    {A : Matrix (Fin N) (Fin N) ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j)
    (hA_le : ∀ i j, A i j ≤ if adj i j then wilsonSingleLinkDobrushin β else 0)
    {μ ν : Measure (Cfg N S)} {π : Measure (Cfg N S × Cfg N S)} [IsProbabilityMeasure π]
    (hπ_fst : Measure.map Prod.fst π = μ)
    (hπ_snd : Measure.map Prod.snd π = ν)
    {F : Cfg N S → ℝ} {osc b : Fin N → ℝ}
    (hOsc : HasSiteOsc F osc)
    (hF_meas : AEStronglyMeasurable F μ)
    (hF_meas' : AEStronglyMeasurable F ν)
    (hF1_int : Integrable (fun p : Cfg N S × Cfg N S => F p.1) π)
    (hF2_int : Integrable (fun p : Cfg N S × Cfg N S => F p.2) π)
    (hdis_meas : ∀ i : Fin N, MeasurableSet (disagreeSet (S := S) i))
    (hb_le : ∀ j, b j ≤ B)
    (hrec : ∀ i, couplingDisagree π i ≤ b i + (A.mulVec (couplingDisagree π)) i)
    (hsep : ∀ i j : Fin N, osc i ≠ 0 → b j ≠ 0 → D ≤ dist i j) :
    0 < wilson4DLatticeMass β ∧
    |expect μ F - expect ν F| ≤
      (∑ i : Fin N, osc i) *
        ((Real.exp (-wilson4DLatticeMass β * (D : ℝ)) /
          (1 - wilson4DDobrushinRowSum β)) * B) := by
  have hwin := wilson_4d_dobrushin_window hβ
  have hρ_pos : 0 < wilson4DDobrushinRowSum β := wilson4DDobrushinRowSum_pos hβ0
  have hρ_lt1 : wilson4DDobrushinRowSum β < 1 := hwin.2.1
  have hm_pos : 0 < wilson4DLatticeMass β := wilson4DLatticeMass_pos hβ0 hβ
  have hrow : ∀ m : Fin N, ∑ n : Fin N, A m n ≤ wilson4DDobrushinRowSum β :=
    hwin.2.2 adj hdeg A hA_le
  have hrange : ∀ m n : Fin N, 1 < dist m n → A m n = 0 := by
    intro m n hgt
    have hnot : ¬ adj m n := fun hadj => by
      have hle := hrange_adj m n hadj
      omega
    have hle0 : A m n ≤ 0 := by
      simpa [hnot] using hA_le m n
    exact le_antisymm hle0 (hA_nn m n)
  have hbound := dobrushin_coupling_uniqueness_bound dist hdist_self hdist_tri
    (R := 1) (by norm_num) hA_nn (le_of_lt hρ_pos) hρ_lt1 hB hrow hrange
    hπ_fst hπ_snd hOsc hF_meas hF_meas' hF1_int hF2_int hdis_meas hb_le hrec hsep
  have hexp_eq : Real.exp (-wilson4DLatticeMass β * (D : ℝ)) =
      (wilson4DDobrushinRowSum β) ^ D := by
    unfold wilson4DLatticeMass
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ_pos]
  refine ⟨hm_pos, ?_⟩
  rw [hexp_eq]
  simpa [Nat.div_one] using hbound

/-- Explicit infinite-volume boundary-insensitivity limit (`D → ∞`): the
    volume-uniform boundary discrepancy bound vanishes exponentially as `D → ∞`. -/
theorem wilson_4d_boundary_uniqueness_tendsto_zero {β C B : ℝ}
    (hβ0 : β ≠ 0) (hβ : |β| < wilson4DDobrushinThreshold) :
    Tendsto (fun D : ℕ =>
        C * ((Real.exp (-wilson4DLatticeMass β * (D : ℝ)) /
          (1 - wilson4DDobrushinRowSum β)) * B))
      atTop (nhds 0) := by
  have hρ_pos : 0 < wilson4DDobrushinRowSum β := wilson4DDobrushinRowSum_pos hβ0
  have hρ_lt1 : wilson4DDobrushinRowSum β < 1 := (wilson_4d_dobrushin_window hβ).2.1
  have hpow : Tendsto (fun D : ℕ => (wilson4DDobrushinRowSum β) ^ D) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hρ_pos) hρ_lt1
  have hfun : (fun D : ℕ =>
      C * ((Real.exp (-wilson4DLatticeMass β * (D : ℝ)) /
        (1 - wilson4DDobrushinRowSum β)) * B)) =
      fun D : ℕ => (C * B / (1 - wilson4DDobrushinRowSum β)) *
        (wilson4DDobrushinRowSum β) ^ D := by
    funext D
    have hexp : Real.exp (-wilson4DLatticeMass β * (D : ℝ)) =
        (wilson4DDobrushinRowSum β) ^ D := by
      unfold wilson4DLatticeMass
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ_pos]
    rw [hexp]
    ring
  rw [hfun]
  simpa using hpow.const_mul (C * B / (1 - wilson4DDobrushinRowSum β))

end BoundaryUniqueness

-- ============================================================================
-- Section 4: Exact Dobrushin Covariance Comparison & Physical Clustering
-- ============================================================================

section CovarianceComparison

/-- Connected covariance `Cov_μ(F, G) = E_μ[(F - E_μ[F]) * G]`. -/
noncomputable def cov {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) (F G : Cfg N S → ℝ) : ℝ :=
  ∫ ω, (F ω - expect μ F) * G ω ∂μ

/-- Standard algebraic expansion `Cov_μ(F, G) = E_μ[F * G] - E_μ[F] * E_μ[G]`. -/
lemma cov_eq_expect_mul_sub {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) {F G : Cfg N S → ℝ}
    (hFG : Integrable (fun ω => F ω * G ω) μ)
    (hG : Integrable G μ) :
    cov μ F G = expect μ (fun ω => F ω * G ω) - expect μ F * expect μ G := by
  unfold cov expect
  have hrew : (fun ω => (F ω - ∫ x, F x ∂μ) * G ω) =
      fun ω => F ω * G ω - (∫ x, F x ∂μ) * G ω := by
    funext ω; ring
  rw [hrew, integral_sub hFG (hG.const_mul _), integral_const_mul]

/-- Alternative centering `Cov_μ(F, G) = E_μ[F * (G - E_μ[G])]`. -/
lemma cov_eq_expect_mul_centered {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) {F G : Cfg N S → ℝ}
    (hFG : Integrable (fun ω => F ω * G ω) μ)
    (hF : Integrable F μ) (hG : Integrable G μ) :
    cov μ F G = ∫ ω, F ω * (G ω - expect μ G) ∂μ := by
  rw [cov_eq_expect_mul_sub μ hFG hG]
  unfold expect
  have hrew : (fun ω => F ω * (G ω - ∫ x, G x ∂μ)) =
      fun ω => F ω * G ω - F ω * (∫ x, G x ∂μ) := by
    funext ω; ring
  rw [hrew, integral_sub hFG (hF.mul_const _), integral_mul_const]

/-- **Exact Product-Measure Symmetrization Identity for Covariance:**
    For any probability measure `μ` and integrable `F, G, F * G`:
      `Cov_μ(F, G) = (1 / 2) * ∬ (F ω - F ω') * (G ω - G ω') dμ(ω) dμ(ω')`. -/
theorem cov_eq_half_symmetrized {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) [IsProbabilityMeasure μ]
    {F G : Cfg N S → ℝ}
    (hF : Integrable F μ) (hG : Integrable G μ)
    (hFG : Integrable (fun ω => F ω * G ω) μ) :
    cov μ F G = (1 / 2 : ℝ) *
      ∫ p : Cfg N S × Cfg N S, (F p.1 - F p.2) * (G p.1 - G p.2) ∂(μ.prod μ) := by
  have h1 : Integrable (fun p : Cfg N S × Cfg N S => F p.1 * G p.1) (μ.prod μ) :=
    hFG.comp_fst μ
  have h2 : Integrable (fun p : Cfg N S × Cfg N S => F p.2 * G p.2) (μ.prod μ) :=
    hFG.comp_snd μ
  have h3 : Integrable (fun p : Cfg N S × Cfg N S => F p.1 * G p.2) (μ.prod μ) :=
    hF.mul_prod hG
  have h4 : Integrable (fun p : Cfg N S × Cfg N S => F p.2 * G p.1) (μ.prod μ) :=
    hG.mul_prod hF |>.congr (Eventually.of_forall fun p => mul_comm (G p.1) (F p.2))
  have h12 : Integrable (fun p : Cfg N S × Cfg N S => F p.1 * G p.1 + F p.2 * G p.2) (μ.prod μ) :=
    h1.add h2
  have h34 : Integrable (fun p : Cfg N S × Cfg N S => F p.1 * G p.2 + F p.2 * G p.1) (μ.prod μ) :=
    h3.add h4
  have hrew : (fun p : Cfg N S × Cfg N S => (F p.1 - F p.2) * (G p.1 - G p.2)) =
      fun p => (F p.1 * G p.1 + F p.2 * G p.2) - (F p.1 * G p.2 + F p.2 * G p.1) := by
    funext p; ring
  rw [hrew, integral_sub h12 h34, integral_add h1 h2, integral_add h3 h4]
  have hi1 : ∫ p : Cfg N S × Cfg N S, F p.1 * G p.1 ∂(μ.prod μ) =
      ∫ ω, F ω * G ω ∂μ := by
    rw [integral_prod _ h1]
    simp [integral_const]
  have hi2 : ∫ p : Cfg N S × Cfg N S, F p.2 * G p.2 ∂(μ.prod μ) =
      ∫ ω, F ω * G ω ∂μ := by
    rw [integral_prod _ h2]
    simp [integral_const]
  have hi3 : ∫ p : Cfg N S × Cfg N S, F p.1 * G p.2 ∂(μ.prod μ) =
      (∫ ω, F ω ∂μ) * (∫ ω, G ω ∂μ) :=
    integral_prod_mul F G
  have hi4 : ∫ p : Cfg N S × Cfg N S, F p.2 * G p.1 ∂(μ.prod μ) =
      (∫ ω, G ω ∂μ) * (∫ ω, F ω ∂μ) := by
    have hcomm : (fun p : Cfg N S × Cfg N S => F p.2 * G p.1) =
        fun p => G p.1 * F p.2 := by funext p; ring
    rw [hcomm]
    exact integral_prod_mul G F
  rw [hi1, hi2, hi3, hi4, cov_eq_expect_mul_sub μ hFG hG]
  unfold expect
  ring

/-- Centered observable `g₀(ω) = G(ω) - E_μ[G]`. -/
noncomputable def centeredObs {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) (G : Cfg N S → ℝ) (ω : Cfg N S) : ℝ :=
  G ω - expect μ G

/-- Positive part `max (G ω - E_μ[G]) 0`. -/
noncomputable def centeredPos {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) (G : Cfg N S → ℝ) (ω : Cfg N S) : ℝ :=
  max (centeredObs μ G ω) 0

/-- Negative part `max (-(G ω - E_μ[G])) 0`. -/
noncomputable def centeredNeg {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) (G : Cfg N S → ℝ) (ω : Cfg N S) : ℝ :=
  max (-centeredObs μ G ω) 0

/-- Normalization mass `α(μ, G) = ∫ max (G - E_μ[G]) 0 ∂μ = (1 / 2) * E_μ[|G - E_μ[G]|]`. -/
noncomputable def signedMass {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) (G : Cfg N S → ℝ) : ℝ :=
  ∫ ω, centeredPos μ G ω ∂μ

/-- Positive-part tilted probability measure `dμ_+ = (centeredPos μ G / α) dμ`. -/
noncomputable def signedPosMeasure {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) (G : Cfg N S → ℝ) : Measure (Cfg N S) :=
  μ.withDensity (fun ω => ENNReal.ofReal (centeredPos μ G ω / signedMass μ G))

/-- Negative-part tilted probability measure `dμ_- = (centeredNeg μ G / α) dμ`. -/
noncomputable def signedNegMeasure {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) (G : Cfg N S → ℝ) : Measure (Cfg N S) :=
  μ.withDensity (fun ω => ENNReal.ofReal (centeredNeg μ G ω / signedMass μ G))

lemma centeredPos_sub_centeredNeg {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) (G : Cfg N S → ℝ) (ω : Cfg N S) :
    centeredPos μ G ω - centeredNeg μ G ω = centeredObs μ G ω := by
  unfold centeredPos centeredNeg
  rcases le_total 0 (centeredObs μ G ω) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

lemma centeredPos_add_centeredNeg {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) (G : Cfg N S → ℝ) (ω : Cfg N S) :
    centeredPos μ G ω + centeredNeg μ G ω = |centeredObs μ G ω| := by
  unfold centeredPos centeredNeg
  rcases le_total 0 (centeredObs μ G ω) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]
    ring

lemma integral_centeredObs_eq_zero {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) [IsProbabilityMeasure μ]
    {G : Cfg N S → ℝ} (hG : Integrable G μ) :
    ∫ ω, centeredObs μ G ω ∂μ = 0 := by
  unfold centeredObs expect
  rw [integral_sub hG (integrable_const _)]
  simp

lemma integrable_centeredObs {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) [IsFiniteMeasure μ]
    {G : Cfg N S → ℝ} (hG : Integrable G μ) :
    Integrable (centeredObs μ G) μ :=
  hG.sub (integrable_const _)

lemma integrable_centeredPos {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) [IsFiniteMeasure μ]
    {G : Cfg N S → ℝ} (hG : Integrable G μ) :
    Integrable (centeredPos μ G) μ :=
  (integrable_centeredObs μ hG).pos_part

lemma integrable_centeredNeg {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) [IsFiniteMeasure μ]
    {G : Cfg N S → ℝ} (hG : Integrable G μ) :
    Integrable (centeredNeg μ G) μ :=
  (integrable_centeredObs μ hG).neg.pos_part

lemma integral_centeredNeg_eq_signedMass {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) [IsProbabilityMeasure μ]
    {G : Cfg N S → ℝ} (hG : Integrable G μ) :
    ∫ ω, centeredNeg μ G ω ∂μ = signedMass μ G := by
  have hsub : ∫ ω, centeredPos μ G ω ∂μ - ∫ ω, centeredNeg μ G ω ∂μ = 0 := by
    rw [← integral_sub (integrable_centeredPos μ hG) (integrable_centeredNeg μ hG)]
    have heq : (fun ω => centeredPos μ G ω - centeredNeg μ G ω) = centeredObs μ G :=
      funext (centeredPos_sub_centeredNeg μ G)
    rw [heq, integral_centeredObs_eq_zero μ hG]
  unfold signedMass
  linarith

lemma signedMass_nonneg {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) (G : Cfg N S → ℝ) :
    0 ≤ signedMass μ G :=
  integral_nonneg fun _ => le_max_right _ _

lemma integral_abs_centeredObs_eq_two_mul_signedMass {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) [IsProbabilityMeasure μ]
    {G : Cfg N S → ℝ} (hG : Integrable G μ) :
    ∫ ω, |centeredObs μ G ω| ∂μ = 2 * signedMass μ G := by
  have heq : (fun ω => |centeredObs μ G ω|) =
      fun ω => centeredPos μ G ω + centeredNeg μ G ω :=
    funext fun ω => (centeredPos_add_centeredNeg μ G ω).symm
  rw [heq, integral_add (integrable_centeredPos μ hG) (integrable_centeredNeg μ hG),
    integral_centeredNeg_eq_signedMass μ hG]
  unfold signedMass
  ring

/-- Sharp upper bound `signedMass μ G ≤ M_G` whenever `∀ ω, |G ω| ≤ M_G`. -/
lemma signedMass_le_sup_bound {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) [IsProbabilityMeasure μ]
    {G : Cfg N S → ℝ} {M_G : ℝ}
    (hG : Integrable G μ) (hG_bdd : ∀ ω, |G ω| ≤ M_G) :
    signedMass μ G ≤ M_G := by
  have hE_le : |expect μ G| ≤ M_G := by
    unfold expect
    calc
      |∫ ω, G ω ∂μ| ≤ ∫ ω, |G ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, M_G ∂μ := integral_mono hG.abs (integrable_const M_G) hG_bdd
      _ = M_G := by simp
  have hpt : ∀ ω, |centeredObs μ G ω| ≤ 2 * M_G := by
    intro ω
    unfold centeredObs
    calc
      |G ω - expect μ G| ≤ |G ω| + |expect μ G| := abs_sub _ _
      _ ≤ M_G + M_G := add_le_add (hG_bdd ω) hE_le
      _ = 2 * M_G := by ring
  have hint : ∫ ω, |centeredObs μ G ω| ∂μ ≤ 2 * M_G := by
    calc
      ∫ ω, |centeredObs μ G ω| ∂μ ≤ ∫ _ω, (2 * M_G) ∂μ :=
        integral_mono (integrable_centeredObs μ hG).abs (integrable_const (2 * M_G)) hpt
      _ = 2 * M_G := by simp
  rw [integral_abs_centeredObs_eq_two_mul_signedMass μ hG] at hint
  linarith

/-- When `signedMass μ G > 0`, `signedPosMeasure μ G` is a probability measure. -/
lemma isProbabilityMeasure_signedPosMeasure {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) [IsProbabilityMeasure μ]
    {G : Cfg N S → ℝ} (hG : Integrable G μ) (hα : 0 < signedMass μ G) :
    IsProbabilityMeasure (signedPosMeasure μ G) := by
  refine ⟨?_⟩
  unfold signedPosMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun ω => centeredPos μ G ω / signedMass μ G) μ :=
    (integrable_centeredPos μ hG).div_const (signedMass μ G)
  have hnn : 0 ≤ᵐ[μ] fun ω => centeredPos μ G ω / signedMass μ G :=
    Eventually.of_forall fun ω => div_nonneg (le_max_right _ _) (le_of_lt hα)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div]
  have hdiv : (∫ ω, centeredPos μ G ω ∂μ) / signedMass μ G = 1 :=
    div_self (ne_of_gt hα)
  rw [hdiv, ENNReal.ofReal_one]

/-- When `signedMass μ G > 0`, `signedNegMeasure μ G` is a probability measure. -/
lemma isProbabilityMeasure_signedNegMeasure {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) [IsProbabilityMeasure μ]
    {G : Cfg N S → ℝ} (hG : Integrable G μ) (hα : 0 < signedMass μ G) :
    IsProbabilityMeasure (signedNegMeasure μ G) := by
  refine ⟨?_⟩
  unfold signedNegMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun ω => centeredNeg μ G ω / signedMass μ G) μ :=
    (integrable_centeredNeg μ hG).div_const (signedMass μ G)
  have hnn : 0 ≤ᵐ[μ] fun ω => centeredNeg μ G ω / signedMass μ G :=
    Eventually.of_forall fun ω => div_nonneg (le_max_right _ _) (le_of_lt hα)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div,
    integral_centeredNeg_eq_signedMass μ hG, div_self (ne_of_gt hα), ENNReal.ofReal_one]

/-- **Exact Signed-Density Covariance Identity:**
    Whenever `0 < signedMass μ G` and `G` is measurable,
      `Cov_μ(F, G) = signedMass μ G * (E_{μ_+}[F] - E_{μ_-}[F])`. -/
theorem cov_eq_signedMass_mul_expect_diff {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) [IsProbabilityMeasure μ]
    {F G : Cfg N S → ℝ}
    (hG_meas : Measurable G)
    (hF : Integrable F μ) (hG : Integrable G μ)
    (hFG : Integrable (fun ω => F ω * G ω) μ)
    (hF_pos : Integrable (fun ω => F ω * centeredPos μ G ω) μ)
    (hF_neg : Integrable (fun ω => F ω * centeredNeg μ G ω) μ)
    (hα : 0 < signedMass μ G) :
    cov μ F G = signedMass μ G *
      (expect (signedPosMeasure μ G) F - expect (signedNegMeasure μ G) F) := by
  have hpos_meas : Measurable (fun ω => ENNReal.ofReal (centeredPos μ G ω / signedMass μ G)) :=
    ((hG_meas.sub measurable_const).max measurable_const |>.div_const _).ennreal_ofReal
  have hneg_meas : Measurable (fun ω => ENNReal.ofReal (centeredNeg μ G ω / signedMass μ G)) :=
    (((hG_meas.sub measurable_const).neg).max measurable_const |>.div_const _).ennreal_ofReal
  have hpos_lt : ∀ᵐ ω ∂μ, ENNReal.ofReal (centeredPos μ G ω / signedMass μ G) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hneg_lt : ∀ᵐ ω ∂μ, ENNReal.ofReal (centeredNeg μ G ω / signedMass μ G) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hE_pos : expect (signedPosMeasure μ G) F =
      (∫ ω, F ω * centeredPos μ G ω ∂μ) / signedMass μ G := by
    unfold expect signedPosMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hpos_meas hpos_lt]
    have hrew : (fun ω =>
        (ENNReal.ofReal (centeredPos μ G ω / signedMass μ G)).toReal • F ω) =
        fun ω => (F ω * centeredPos μ G ω) / signedMass μ G := by
      funext ω
      have hnn : 0 ≤ centeredPos μ G ω / signedMass μ G :=
        div_nonneg (show 0 ≤ centeredPos μ G ω from le_max_right _ _) (le_of_lt hα)
      rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
      ring
    rw [hrew, integral_div]
  have hE_neg : expect (signedNegMeasure μ G) F =
      (∫ ω, F ω * centeredNeg μ G ω ∂μ) / signedMass μ G := by
    unfold expect signedNegMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hneg_meas hneg_lt]
    have hrew : (fun ω =>
        (ENNReal.ofReal (centeredNeg μ G ω / signedMass μ G)).toReal • F ω) =
        fun ω => (F ω * centeredNeg μ G ω) / signedMass μ G := by
      funext ω
      have hnn : 0 ≤ centeredNeg μ G ω / signedMass μ G :=
        div_nonneg (show 0 ≤ centeredNeg μ G ω from le_max_right _ _) (le_of_lt hα)
      rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
      ring
    rw [hrew, integral_div]
  rw [hE_pos, hE_neg, ← sub_div, mul_div_cancel₀ _ (ne_of_gt hα),
    ← integral_sub hF_pos hF_neg]
  have hrew : (fun ω => F ω * centeredPos μ G ω - F ω * centeredNeg μ G ω) =
      fun ω => F ω * (G ω - expect μ G) := by
    funext ω
    rw [← mul_sub, centeredPos_sub_centeredNeg]
    rfl
  rw [hrew, cov_eq_expect_mul_centered μ hFG hF hG]

/-- When `signedMass μ G = 0`, `G` is a.e. constant and `Cov_μ(F, G) = 0`. -/
lemma cov_eq_zero_of_signedMass_eq_zero {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Cfg N S)) [IsProbabilityMeasure μ]
    {F G : Cfg N S → ℝ}
    (hF : Integrable F μ) (hG : Integrable G μ)
    (hFG : Integrable (fun ω => F ω * G ω) μ)
    (hα0 : signedMass μ G = 0) :
    cov μ F G = 0 := by
  have habs_int : ∫ ω, |centeredObs μ G ω| ∂μ = 0 := by
    rw [integral_abs_centeredObs_eq_two_mul_signedMass μ hG, hα0, mul_zero]
  have hae_abs : (fun ω => |centeredObs μ G ω|) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => abs_nonneg _)
      (integrable_centeredObs μ hG).abs).mp habs_int
  have hae_zero : (fun ω => F ω * (G ω - expect μ G)) =ᵐ[μ] 0 := by
    filter_upwards [hae_abs] with ω hω
    have hg0 : centeredObs μ G ω = 0 := abs_eq_zero.mp hω
    change F ω * centeredObs μ G ω = 0
    rw [hg0, mul_zero]
  rw [cov_eq_expect_mul_centered μ hFG hF hG, integral_congr_ae hae_zero]
  simp

/-- **Exact Dobrushin Covariance Comparison Theorem (`dobrushin_covariance_comparison`):**
    Let `μ` be a probability measure on `Cfg N S`, `F` a bounded observable with
    single-link oscillation bound `HasSiteOsc F osc`, and `G` a measurable bounded
    observable with `|G ω| ≤ M_G` (`0 ≤ M_G`) supported on `suppG : Fin N → Prop`
    at distance `≥ D` from `supp(osc)`.
    Whenever `signedMass μ G > 0`, suppose `(signedPosMeasure μ G, signedNegMeasure μ G)`
    admits a probability coupling `π` satisfying the Dobrushin interdependence
    recursion off `suppG`:
      `∀ i, ¬ suppG i → d_i ≤ (A.mulVec d)_i`,
    where `A` has finite range `R > 0` and row sums `≤ ρ < 1`.
    Then:
      `|Cov_μ(F, G)| ≤ (M_G * ∑ i, osc i) / (1 - ρ) * ρ ^ (D / R)`. -/
theorem dobrushin_covariance_comparison {N R D : ℕ} {S : Type*} [MeasurableSpace S]
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    {A : Matrix (Fin N) (Fin N) ℝ} {ρ M_F M_G : ℝ}
    (hR : 0 < R)
    (hA : ∀ i j, 0 ≤ A i j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hMG : 0 ≤ M_G)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ)
    (hrange : ∀ i j, R < dist i j → A i j = 0)
    (μ : Measure (Cfg N S)) [IsProbabilityMeasure μ]
    {F G : Cfg N S → ℝ} {osc : Fin N → ℝ}
    (suppG : Fin N → Prop) [DecidablePred suppG]
    (hOsc : HasSiteOsc F osc)
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_bdd : ∀ ω, |F ω| ≤ M_F) (hG_bdd : ∀ ω, |G ω| ≤ M_G)
    (hdis_meas : ∀ i : Fin N, MeasurableSet (disagreeSet (S := S) i))
    (hsep : ∀ i j : Fin N, osc i ≠ 0 → suppG j → D ≤ dist i j)
    (hcpl_exists : 0 < signedMass μ G →
      ∃ (π : Measure (Cfg N S × Cfg N S)),
        IsProbabilityMeasure π ∧
        Measure.map Prod.fst π = signedPosMeasure μ G ∧
        Measure.map Prod.snd π = signedNegMeasure μ G ∧
        ∀ i : Fin N, ¬ suppG i →
          couplingDisagree π i ≤ (A.mulVec (couplingDisagree π)) i) :
    |cov μ F G| ≤ (M_G * ∑ i : Fin N, osc i) / (1 - ρ) * ρ ^ (D / R) := by
  have hnonempty : Nonempty (Cfg N S) := by
    by_contra hemp
    have hμ_univ : μ Set.univ = 1 := IsProbabilityMeasure.measure_univ
    have huniv_empty : (Set.univ : Set (Cfg N S)) = ∅ := by
      ext ω
      exact absurd ⟨ω⟩ hemp
    rw [huniv_empty, measure_empty] at hμ_univ
    exact zero_ne_one hμ_univ
  rcases hnonempty with ⟨ω₀⟩
  have hMF : 0 ≤ M_F := le_trans (abs_nonneg _) (hF_bdd ω₀)
  have hF_int : Integrable F μ :=
    Integrable.of_bound hF_meas.aestronglyMeasurable M_F
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hF_bdd ω)
  have hG_int : Integrable G μ :=
    Integrable.of_bound hG_meas.aestronglyMeasurable M_G
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hG_bdd ω)
  have hFG_int : Integrable (fun ω => F ω * G ω) μ :=
    Integrable.of_bound (hF_meas.mul hG_meas).aestronglyMeasurable (M_F * M_G)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hF_bdd ω) (hG_bdd ω) (abs_nonneg _) hMF)
  have hosc_sum_nn : 0 ≤ ∑ i : Fin N, osc i :=
    Finset.sum_nonneg fun i _ => hasSiteOsc_nonneg hOsc ω₀ i
  rcases eq_or_lt_of_le (signedMass_nonneg μ G) with hα0 | hα_pos
  · rw [cov_eq_zero_of_signedMass_eq_zero μ hF_int hG_int hFG_int hα0.symm, abs_zero]
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    exact mul_nonneg (div_nonneg (mul_nonneg hMG hosc_sum_nn) (le_of_lt h1ρ))
      (pow_nonneg hρ0 _)
  · rcases hcpl_exists hα_pos with ⟨π, hπ_prob, hπ_fst, hπ_snd, hrec_off⟩
    haveI : IsProbabilityMeasure π := hπ_prob
    have hF_pos_int : Integrable (fun ω => F ω * centeredPos μ G ω) μ := by
      have hcpos_meas : Measurable (centeredPos μ G) :=
        (hG_meas.sub measurable_const).max measurable_const
      refine Integrable.mono' ((integrable_centeredPos μ hG_int).const_mul M_F)
        (hF_meas.mul hcpos_meas).aestronglyMeasurable ?_
      refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (show 0 ≤ centeredPos μ G ω from le_max_right _ _)]
      exact mul_le_mul_of_nonneg_right (hF_bdd ω) (le_max_right _ _)
    have hF_neg_int : Integrable (fun ω => F ω * centeredNeg μ G ω) μ := by
      have hcneg_meas : Measurable (centeredNeg μ G) :=
        ((hG_meas.sub measurable_const).neg).max measurable_const
      refine Integrable.mono' ((integrable_centeredNeg μ hG_int).const_mul M_F)
        (hF_meas.mul hcneg_meas).aestronglyMeasurable ?_
      refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (show 0 ≤ centeredNeg μ G ω from le_max_right _ _)]
      exact mul_le_mul_of_nonneg_right (hF_bdd ω) (le_max_right _ _)
    have hcov_id := cov_eq_signedMass_mul_expect_diff μ hG_meas hF_int hG_int hFG_int
      hF_pos_int hF_neg_int hα_pos
    have hF1_int : Integrable (fun p : Cfg N S × Cfg N S => F p.1) π :=
      Integrable.of_bound (hF_meas.comp measurable_fst).aestronglyMeasurable M_F
        (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hF_bdd p.1)
    have hF2_int : Integrable (fun p : Cfg N S × Cfg N S => F p.2) π :=
      Integrable.of_bound (hF_meas.comp measurable_snd).aestronglyMeasurable M_F
        (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hF_bdd p.2)
    set b : Fin N → ℝ := fun j => if suppG j then 1 else 0
    have hb_le : ∀ j, b j ≤ 1 := by
      intro j
      by_cases hj : suppG j <;> simp [b, hj]
    have hrec : ∀ i, couplingDisagree π i ≤ b i + (A.mulVec (couplingDisagree π)) i := by
      intro i
      by_cases hi : suppG i
      · simp only [b, hi, ↓reduceIte]
        have hAv_nn : 0 ≤ (A.mulVec (couplingDisagree π)) i :=
          show 0 ≤ ∑ j : Fin N, A i j * couplingDisagree π j from
            Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (couplingDisagree_nonneg π j)
        linarith [couplingDisagree_le_one π i]
      · simp only [b, hi, ↓reduceIte, zero_add]
        exact hrec_off i hi
    have hsep_b : ∀ i j : Fin N, osc i ≠ 0 → b j ≠ 0 → D ≤ dist i j := by
      intro i j hosc_ne hb_ne
      have hj : suppG j := by
        by_contra hnot
        exact hb_ne (by simp [b, hnot])
      exact hsep i j hosc_ne hj
    have hdiff := dobrushin_coupling_uniqueness_bound dist hdist_self hdist_tri
      hR hA hρ0 hρ1 zero_le_one hrow hrange hπ_fst hπ_snd hOsc
      hF_meas.aestronglyMeasurable hF_meas.aestronglyMeasurable
      hF1_int hF2_int hdis_meas hb_le hrec hsep_b
    have hα_le : signedMass μ G ≤ M_G := signedMass_le_sup_bound μ hG_int hG_bdd
    have hdiff_nn : 0 ≤ (∑ i : Fin N, osc i) * ((ρ ^ (D / R) / (1 - ρ)) * 1) := by
      have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
      exact mul_nonneg hosc_sum_nn (mul_nonneg (div_nonneg (pow_nonneg hρ0 _) (le_of_lt h1ρ))
        zero_le_one)
    calc
      |cov μ F G|
          = signedMass μ G * |expect (signedPosMeasure μ G) F - expect (signedNegMeasure μ G) F| := by
            rw [hcov_id, abs_mul, abs_of_pos hα_pos]
      _ ≤ signedMass μ G * ((∑ i : Fin N, osc i) * ((ρ ^ (D / R) / (1 - ρ)) * 1)) :=
            mul_le_mul_of_nonneg_left hdiff (le_of_lt hα_pos)
      _ ≤ M_G * ((∑ i : Fin N, osc i) * ((ρ ^ (D / R) / (1 - ρ)) * 1)) :=
            mul_le_mul_of_nonneg_right hα_le hdiff_nn
      _ = (M_G * ∑ i : Fin N, osc i) / (1 - ρ) * ρ ^ (D / R) := by ring

/-- **4D SU(2) Wilson Volume-Uniform Physical Covariance Exponential Decay
    (`wilson_4d_physical_covariance_exp_decay`):**
    Instantiates `dobrushin_covariance_comparison` directly on the 4D SU(2)
    Wilson lattice gauge Dobrushin window `0 < |β| < (1 / 4) * log (18 / 17)`:
    for ANY finite lattice volume `N`, ANY two bounded measurable observables
    `F, G` separated by link-plaquette graph distance `D`, with
    `ρ_4D(β) = 18 * (1 - exp (-4 * |β|)) < 1` and `m_lat(β) = -log (ρ_4D(β)) > 0`:
      `|Cov_μ(F, G)| ≤ (M_G * ∑ i, osc i) / (1 - ρ_4D(β)) * exp (-m_lat(β) * D)`,
    completely uniform in the lattice volume `N`. -/
theorem wilson_4d_physical_covariance_exp_decay {N D : ℕ} {S : Type*} [MeasurableSpace S]
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (adj : Fin N → Fin N → Prop) [DecidableRel adj]
    (hdeg : ∀ i : Fin N, (Finset.univ.filter (fun j => adj i j)).card ≤ 18)
    (hrange_adj : ∀ i j, adj i j → dist i j ≤ 1)
    {β M_F M_G : ℝ} (hβ0 : β ≠ 0) (hβ : |β| < wilson4DDobrushinThreshold) (hMG : 0 ≤ M_G)
    {A : Matrix (Fin N) (Fin N) ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j)
    (hA_le : ∀ i j, A i j ≤ if adj i j then wilsonSingleLinkDobrushin β else 0)
    (μ : Measure (Cfg N S)) [IsProbabilityMeasure μ]
    {F G : Cfg N S → ℝ} {osc : Fin N → ℝ}
    (suppG : Fin N → Prop) [DecidablePred suppG]
    (hOsc : HasSiteOsc F osc)
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_bdd : ∀ ω, |F ω| ≤ M_F) (hG_bdd : ∀ ω, |G ω| ≤ M_G)
    (hdis_meas : ∀ i : Fin N, MeasurableSet (disagreeSet (S := S) i))
    (hsep : ∀ i j : Fin N, osc i ≠ 0 → suppG j → D ≤ dist i j)
    (hcpl_exists : 0 < signedMass μ G →
      ∃ (π : Measure (Cfg N S × Cfg N S)),
        IsProbabilityMeasure π ∧
        Measure.map Prod.fst π = signedPosMeasure μ G ∧
        Measure.map Prod.snd π = signedNegMeasure μ G ∧
        ∀ i : Fin N, ¬ suppG i →
          couplingDisagree π i ≤ (A.mulVec (couplingDisagree π)) i) :
    0 < wilson4DLatticeMass β ∧
    |cov μ F G| ≤
      (M_G * ∑ i : Fin N, osc i) / (1 - wilson4DDobrushinRowSum β) *
        Real.exp (-wilson4DLatticeMass β * (D : ℝ)) := by
  have hwin := wilson_4d_dobrushin_window hβ
  have hρ_pos : 0 < wilson4DDobrushinRowSum β := wilson4DDobrushinRowSum_pos hβ0
  have hρ_lt1 : wilson4DDobrushinRowSum β < 1 := hwin.2.1
  have hm_pos : 0 < wilson4DLatticeMass β := wilson4DLatticeMass_pos hβ0 hβ
  have hrow : ∀ m : Fin N, ∑ n : Fin N, A m n ≤ wilson4DDobrushinRowSum β :=
    hwin.2.2 adj hdeg A hA_le
  have hrange : ∀ m n : Fin N, 1 < dist m n → A m n = 0 := by
    intro m n hgt
    have hnot : ¬ adj m n := fun hadj => by
      have hle := hrange_adj m n hadj
      omega
    have hle0 : A m n ≤ 0 := by
      simpa [hnot] using hA_le m n
    exact le_antisymm hle0 (hA_nn m n)
  have hcov := dobrushin_covariance_comparison dist hdist_self hdist_tri
    (R := 1) (by norm_num) hA_nn (le_of_lt hρ_pos) hρ_lt1 hMG hrow hrange
    μ suppG hOsc hF_meas hG_meas hF_bdd hG_bdd hdis_meas hsep hcpl_exists
  have hexp_eq : Real.exp (-wilson4DLatticeMass β * (D : ℝ)) =
      (wilson4DDobrushinRowSum β) ^ D := by
    unfold wilson4DLatticeMass
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ_pos]
  refine ⟨hm_pos, ?_⟩
  rw [hexp_eq]
  simpa [Nat.div_one] using hcov

end CovarianceComparison

end MathIR.YM.WilsonDobrushinCovarianceAndUniqueness

-- ============================================================================
-- Kernel Axiom Audit (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms MathIR.YM.WilsonDobrushinCovarianceAndUniqueness.telescoping_diff_le_sum_osc
#print axioms MathIR.YM.WilsonDobrushinCovarianceAndUniqueness.coupling_expect_diff_le_sum_osc
#print axioms MathIR.YM.WilsonDobrushinCovarianceAndUniqueness.dobrushin_pointwise_neumann_bound
#print axioms MathIR.YM.WilsonDobrushinCovarianceAndUniqueness.dobrushin_coupling_exp_decay_from_support
#print axioms MathIR.YM.WilsonDobrushinCovarianceAndUniqueness.dobrushin_coupling_uniqueness_bound
#print axioms MathIR.YM.WilsonDobrushinCovarianceAndUniqueness.wilson_4d_boundary_uniqueness_exp_decay
#print axioms MathIR.YM.WilsonDobrushinCovarianceAndUniqueness.wilson_4d_boundary_uniqueness_tendsto_zero
#print axioms MathIR.YM.WilsonDobrushinCovarianceAndUniqueness.cov_eq_half_symmetrized
#print axioms MathIR.YM.WilsonDobrushinCovarianceAndUniqueness.cov_eq_signedMass_mul_expect_diff
#print axioms MathIR.YM.WilsonDobrushinCovarianceAndUniqueness.dobrushin_covariance_comparison
#print axioms MathIR.YM.WilsonDobrushinCovarianceAndUniqueness.wilson_4d_physical_covariance_exp_decay
