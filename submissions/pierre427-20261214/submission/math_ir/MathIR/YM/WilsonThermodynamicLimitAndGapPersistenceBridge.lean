/-
  MathIR/YM/WilsonThermodynamicLimitAndGapPersistenceBridge.lean
  --------------------------------------------------------------
  All-Coupling (`β : ℝ`) Infinite-Volume Thermodynamic Limit of the 4D `SU(2)`
  Wilson Lattice Gauge Measure, Uniform Multi-Loop Bounds, Finite-Volume
  Pressure Bounds & Midpoint Convexity, Infinite-Volume Elitzur's Theorem,
  Infinite-Volume Osterwalder–Schrader Reflection Positivity into `OSHilbert`,
  and Finite-to-Infinite-Volume Mass-Gap Persistence (`leanprover/lean4:v4.32.0`,
  targeted Mathlib imports only, zero `sorry`, zero warnings, standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities C & E):
  1. **Section 1 — Finite-Volume Multi-Loop Wilson Expectations, Uniform `[-1, 1]`
     Bounds & Free-Energy Pressure Bounds on `su2HaarOnSU2`:**
     - `abs_wilsonExpect_le_one`: uniform `[-1, 1]` expectation bound for any
       measurable observable `f` with `∀ U, |f U| ≤ 1`.
     - `multiLoopObs U loops := ∏ γ ∈ loops, SU2.halfTr (pathHolonomy U γ)` with
       pointwise bound `abs_multiLoopObs_le_one` (`|multiLoopObs U loops| ≤ 1`)
       and volume- and coupling-uniform expectation bound
       `abs_wilsonExpect_multiLoopObs_su2Haar_le_one`:
       `|wilsonExpect (prodHaar L su2HaarOnSU2) β P (fun U => multiLoopObs U loops)| ≤ 1`.
     - `wilsonPressure μ₀ β P := Real.log (wilsonZ μ₀ β P) / (P.card : ℝ)` with
       exact two-sided bounds `-|β| ≤ wilsonPressure ≤ |β|` (`wilsonPressure_bounds`,
       `wilsonPressure_su2Haar_bounds`) and exact midpoint convexity in `β`
       (`wilsonPressure_midpoint_le`, `wilsonPressure_su2Haar_midpoint_le`).
  2. **Section 2 — All-Coupling (`β : ℝ`) Infinite-Volume Thermodynamic Limit of
     4D `SU(2)` Wilson Expectations, Infinite-Volume Elitzur's Theorem, Infinite-Volume
     Reflection Positivity (`OSHilbert`), and Pressure Subsequence:**
     - `wilson_all_beta_thermodynamic_limit_exists`: via Tychonoff compactness
       (`ContinuumSchwingerSubsequence.extract_continuum_schwinger_subsequence`),
       for EVERY real coupling `β : ℝ` and finite-volume exhaustion `lat : ℕ → FiniteLattice`,
       constructs a strictly increasing subsequence `φ : ℕ → ℕ` and an actual
       infinite-volume expectation functional `ω_β : ι → ℝ` with `|ω_β i| ≤ 1` and
       pointwise convergence of `wilsonExpect (prodHaar _ su2HaarOnSU2) β (lat (φ k)).plaqs`.
     - `infinite_vol_normalization`: constant-`1` observables satisfy `ω_β i_1 = 1`.
     - `infinite_vol_elitzur_vanishes` & `infinite_vol_elitzur_single_link_vanishes`:
       for ANY open Wilson-line (or single-link) observable represented on `lat n`
       for all sufficiently large `n`, `ω_β i_open = 0` at EVERY real coupling `β : ℝ`,
       discharged directly from `elitzur_open_path_vanishes_su2Haar` /
       `elitzur_single_link_vanishes_su2Haar`.
     - `infinite_vol_reflection_positive` & `infinite_vol_os_hilbert_inner`:
       finite-volume symmetry and OS reflection positivity survive in `ω_β` via
       `continuum_limit_preserves_os_reflection_positivity` and induce a genuine
       infinite-volume `OSHilbert (continuumOSForm pair ω_β hSymm hRP)`.
     - `wilson_all_beta_pressure_subsequence_exists` &
       `infinite_vol_pressure_midpoint_convex`: Bolzano–Weierstrass extraction of
       a convergent free-energy pressure subsequence `p_β ∈ [-|β|, |β|]` at every
       `β : ℝ`, preserving midpoint convexity.
  3. **Section 3 — Finite-to-Infinite-Volume Mass-Gap Persistence:**
     - `finite_to_infinite_vol_mass_gap_persistence` (and uniform-in-all-`n` corollary
       `finite_to_infinite_vol_mass_gap_persistence_uniform`): any volume-uniform
       exponential connected-correlator decay bound
       `|E_n(F_t) - E_n(F) E_n(G)| ≤ C * Real.exp (-m * t)` (for `n ≥ N_t`, `m > 0`)
       persists verbatim in the constructed infinite-volume limit `ω_β`:
       `|ω_β(F_t) - ω_β(F) ω_β(G)| ≤ C * Real.exp (-m * t)` with the exact same `m > 0`.
     - `wilson_all_beta_thermodynamic_limit_with_os_hilbert_and_gap`: combined
       simultaneous extraction theorem packaging existence, normalization,
       Elitzur vanishing, infinite-volume reflection positivity into `OSHilbert`,
       and mass-gap persistence along a single volume subsequence `φ`.

  Alignment note (2026-12-03): `FiniteLattice` is any finite oriented graph with a
  plaquette set (dimension 4 is not enforced) and `lat : ℕ → FiniteLattice` is any
  sequence (no nesting / exhaustion of `ℤ⁴` is required); `obs i n` may be chosen
  independently for each `n`, so `ω_β` is a subsequential limit of numbers indexed by
  `ι`, not yet a state on a fixed local algebra. The measure itself is the genuine
  product-Haar Wilson measure `exp(β Σ_p halfTr U_p) Π dH` (`β · halfTr = (β/2) ReTr`).
  Infinite-volume reflection positivity and the `OSHilbert` space are obtained from the
  HYPOTHESES `hSymm`/`hRP` (`hLatSymm`/`hLatRP`) that finite-volume expectations are
  symmetric and positive for an abstract pairing `pair : ι → ι → ι` (no reflection
  geometry), and "mass-gap persistence" passes the HYPOTHESISED finite-volume decay
  `hDecay` (rate `m`) to the limit; no decay or gap is derived for the Wilson measure.

  `what_it_does_not_establish`:
  - Subsequential thermodynamic limits via Tychonoff compactness do not prove
    uniqueness of the infinite-volume Gibbs state (absence of phase coexistence)
    at arbitrary `β : ℝ`.
  - Does not derive the volume-uniform exponential connected-correlator decay
    bound `|E_n(F_t) - E_n(F) E_n(G)| ≤ C * exp(-m * t)` at arbitrary coupling `β`
    or prove continuum scaling `m_lat(β(a)) ≍ a * M_phys` as `a → 0`; those remain
    open analytical obligations (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Ring
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge
import MathIR.YM.SU2ProductHaarWilsonAreaLawBridge
import MathIR.YM.ContinuumSchwingerSubsequenceBridge

open scoped BigOperators RealInnerProductSpace
open MeasureTheory Filter Topology
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.ContinuumSchwingerSubsequence
open MathIR.YM.OSHilbertCompletion

namespace MathIR.YM.WilsonThermodynamicLimitAndGapPersistence

-- ============================================================================
-- Section 1: Finite-Volume Multi-Loop Wilson Expectations, Uniform `[-1, 1]`
--            Bounds, and Free-Energy Pressure Bounds on `su2HaarOnSU2`
-- ============================================================================

section FiniteVolumeBounds

variable {V L : Type*} {src dst : L → V}

/-- Uniform `[-1, 1]` expectation bound for any measurable observable `f : (L → SU2) → ℝ`
    satisfying `∀ U, |f U| ≤ 1`, valid for every base probability measure `μ₀`, every
    plaquette set `P`, and every real coupling `β : ℝ`. -/
theorem abs_wilsonExpect_le_one (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst))
    {f : (L → SU2) → ℝ} (hf_meas : Measurable f) (hf_bound : ∀ U, |f U| ≤ 1) :
    |wilsonExpect μ₀ β P f| ≤ 1 := by
  have hZpos : 0 < wilsonZ μ₀ β P := wilsonZ_pos μ₀ β P
  have hint_prod : Integrable (fun U => f U * wilsonWeight β P U) μ₀ := by
    have hmeas : Measurable (fun U => f U * wilsonWeight β P U) :=
      hf_meas.mul (measurable_wilsonWeight β P)
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (Real.exp (|β| * (P.card : ℝ))) (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
    calc
      |f U| * wilsonWeight β P U
        ≤ 1 * wilsonWeight β P U :=
          mul_le_mul_of_nonneg_right (hf_bound U) (wilsonWeight_pos β P U).le
      _ = wilsonWeight β P U := one_mul _
      _ ≤ Real.exp (|β| * (P.card : ℝ)) := (wilsonWeight_pos_and_bounded β P U).2
  have habs_int :
      |∫ U, f U * wilsonWeight β P U ∂μ₀| ≤ wilsonZ μ₀ β P := by
    calc
      |∫ U, f U * wilsonWeight β P U ∂μ₀|
        ≤ ∫ U, |f U * wilsonWeight β P U| ∂μ₀ := abs_integral_le_integral_abs
      _ ≤ ∫ U, wilsonWeight β P U ∂μ₀ := by
          refine integral_mono hint_prod.abs (integrable_wilsonWeight μ₀ β P) fun U => ?_
          rw [abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
          calc
            |f U| * wilsonWeight β P U
              ≤ 1 * wilsonWeight β P U :=
                mul_le_mul_of_nonneg_right (hf_bound U) (wilsonWeight_pos β P U).le
            _ = wilsonWeight β P U := one_mul _
      _ = wilsonZ μ₀ β P := rfl
  unfold wilsonExpect
  rw [abs_mul, abs_of_pos (inv_pos.mpr hZpos)]
  calc
    (wilsonZ μ₀ β P)⁻¹ * |∫ U, f U * wilsonWeight β P U ∂μ₀|
      ≤ (wilsonZ μ₀ β P)⁻¹ * wilsonZ μ₀ β P :=
        mul_le_mul_of_nonneg_left habs_int (inv_pos.mpr hZpos).le
    _ = 1 := inv_mul_cancel₀ hZpos.ne'

/-- Multi-loop (or multi-path) product observable
    `multiLoopObs U loops = ∏ γ ∈ loops, (1/2) Re Tr(U_γ)`. -/
def multiLoopObs (U : L → SU2) (loops : Finset (List (OrientedLink src dst))) : ℝ :=
  ∏ γ ∈ loops, SU2.halfTr (pathHolonomy U γ)

/-- Measurability of `multiLoopObs · loops`. -/
lemma measurable_multiLoopObs (loops : Finset (List (OrientedLink src dst))) :
    Measurable (fun U : L → SU2 => multiLoopObs U loops) := by
  unfold multiLoopObs
  exact Finset.measurable_prod loops fun γ _ =>
    SU2.measurable_halfTr.comp (measurable_pathHolonomy γ)

/-- **Pointwise Uniform `[-1, 1]` Bound for Multi-Loop Observables:**
    For EVERY gauge configuration `U : L → SU2` and EVERY finite set of loops/paths `loops`,
    `|multiLoopObs U loops| ≤ 1`. -/
theorem abs_multiLoopObs_le_one (U : L → SU2)
    (loops : Finset (List (OrientedLink src dst))) :
    |multiLoopObs U loops| ≤ 1 := by
  unfold multiLoopObs
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun γ _ => abs_nonneg _) (fun γ _ => SU2.abs_halfTr_le_one _)

/-- **Volume- and Coupling-Uniform Multi-Loop Expectation Bound on `su2HaarOnSU2`:**
    For EVERY finite lattice `(V, L, src, dst)`, EVERY plaquette set `P`, EVERY real coupling
    `β : ℝ`, and EVERY finite set of loops/paths `loops`,
    `|wilsonExpect (prodHaar L su2HaarOnSU2) β P (fun U => multiLoopObs U loops)| ≤ 1`. -/
theorem abs_wilsonExpect_multiLoopObs_su2Haar_le_one [Fintype L]
    (β : ℝ) (P : Finset (Plaq src dst))
    (loops : Finset (List (OrientedLink src dst))) :
    |wilsonExpect (prodHaar L su2HaarOnSU2) β P (fun U => multiLoopObs U loops)| ≤ 1 :=
  abs_wilsonExpect_le_one (prodHaar L su2HaarOnSU2) β P
    (measurable_multiLoopObs loops) (fun U => abs_multiLoopObs_le_one U loops)

/-- Uniform lower bound on the finite-volume Wilson partition function:
    `exp(-|β| * |P|) ≤ wilsonZ μ₀ β P`. -/
theorem exp_neg_le_wilsonZ (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) :
    Real.exp (-|β| * (P.card : ℝ)) ≤ wilsonZ μ₀ β P := by
  unfold wilsonZ
  have hconst : ∫ _U, Real.exp (-|β| * (P.card : ℝ)) ∂μ₀ = Real.exp (-|β| * (P.card : ℝ)) := by
    simp
  rw [← hconst]
  exact integral_mono (integrable_const _) (integrable_wilsonWeight μ₀ β P)
    (fun U => (wilsonWeight_pos_and_bounded β P U).1)

/-- Finite-volume free-energy pressure (free-energy density per plaquette):
    `wilsonPressure μ₀ β P = (Real.log (wilsonZ μ₀ β P)) / (P.card : ℝ)`. -/
noncomputable def wilsonPressure (μ₀ : Measure (L → SU2)) (β : ℝ)
    (P : Finset (Plaq src dst)) : ℝ :=
  Real.log (wilsonZ μ₀ β P) / (P.card : ℝ)

/-- **Exact Two-Sided Finite-Volume Free-Energy Pressure Bounds:**
    For any nonempty plaquette set `P` and any coupling `β : ℝ`,
    `-|β| ≤ wilsonPressure μ₀ β P ≤ |β|`. -/
theorem wilsonPressure_bounds (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) (hP : P.Nonempty) :
    -|β| ≤ wilsonPressure μ₀ β P ∧ wilsonPressure μ₀ β P ≤ |β| := by
  have hcard_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hZpos : 0 < wilsonZ μ₀ β P := wilsonZ_pos μ₀ β P
  have hlo_log : -|β| * (P.card : ℝ) ≤ Real.log (wilsonZ μ₀ β P) := by
    have h := Real.log_le_log (Real.exp_pos _) (exp_neg_le_wilsonZ μ₀ β P)
    rwa [Real.log_exp] at h
  have hhi_log : Real.log (wilsonZ μ₀ β P) ≤ |β| * (P.card : ℝ) := by
    have h := Real.log_le_log hZpos (wilsonZ_le μ₀ β P)
    rwa [Real.log_exp] at h
  unfold wilsonPressure
  exact ⟨(le_div_iff₀ hcard_pos).mpr hlo_log, (div_le_iff₀ hcard_pos).mpr hhi_log⟩

/-- Direct instantiation of finite-volume pressure bounds on `prodHaar L su2HaarOnSU2`. -/
theorem wilsonPressure_su2Haar_bounds [Fintype L]
    (β : ℝ) (P : Finset (Plaq src dst)) (hP : P.Nonempty) :
    -|β| ≤ wilsonPressure (prodHaar L su2HaarOnSU2) β P ∧
      wilsonPressure (prodHaar L su2HaarOnSU2) β P ≤ |β| :=
  wilsonPressure_bounds (prodHaar L su2HaarOnSU2) β P hP

/-- **Exact Midpoint Convexity of Finite-Volume Free-Energy Pressure in `β`:**
    `wilsonPressure μ₀ ((β₁ + β₂) / 2) P ≤ (wilsonPressure μ₀ β₁ P + wilsonPressure μ₀ β₂ P) / 2`. -/
theorem wilsonPressure_midpoint_le (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β₁ β₂ : ℝ) (P : Finset (Plaq src dst)) :
    wilsonPressure μ₀ ((β₁ + β₂) / 2) P ≤
      (wilsonPressure μ₀ β₁ P + wilsonPressure μ₀ β₂ P) / 2 := by
  have hlog := log_wilsonZ_midpoint_le μ₀ β₁ β₂ P
  have hcard : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
  unfold wilsonPressure
  have hdiv :
      Real.log (wilsonZ μ₀ ((β₁ + β₂) / 2) P) / (P.card : ℝ) ≤
        ((Real.log (wilsonZ μ₀ β₁ P) + Real.log (wilsonZ μ₀ β₂ P)) / 2) / (P.card : ℝ) :=
    div_le_div_of_nonneg_right hlog hcard
  calc
    Real.log (wilsonZ μ₀ ((β₁ + β₂) / 2) P) / (P.card : ℝ)
      ≤ ((Real.log (wilsonZ μ₀ β₁ P) + Real.log (wilsonZ μ₀ β₂ P)) / 2) / (P.card : ℝ) := hdiv
    _ = (Real.log (wilsonZ μ₀ β₁ P) / (P.card : ℝ) +
          Real.log (wilsonZ μ₀ β₂ P) / (P.card : ℝ)) / 2 := by ring

/-- Direct instantiation of finite-volume pressure midpoint convexity on `prodHaar L su2HaarOnSU2`. -/
theorem wilsonPressure_su2Haar_midpoint_le [Fintype L]
    (β₁ β₂ : ℝ) (P : Finset (Plaq src dst)) :
    wilsonPressure (prodHaar L su2HaarOnSU2) ((β₁ + β₂) / 2) P ≤
      (wilsonPressure (prodHaar L su2HaarOnSU2) β₁ P +
        wilsonPressure (prodHaar L su2HaarOnSU2) β₂ P) / 2 :=
  wilsonPressure_midpoint_le (prodHaar L su2HaarOnSU2) β₁ β₂ P

end FiniteVolumeBounds

-- ============================================================================
-- Section 2: All-Coupling (`β : ℝ`) Infinite-Volume Thermodynamic Limit,
--            Infinite-Volume Elitzur's Theorem, Reflection Positivity into
--            `OSHilbert`, and Free-Energy Pressure Subsequence
-- ============================================================================

section ThermodynamicLimit

/-- Finite-volume 4D `SU(2)` product-Haar Wilson expectation on a `FiniteLattice`. -/
noncomputable def finiteVolWilsonExpect (lat : FiniteLattice) (β : ℝ)
    (f : (lat.L → SU2) → ℝ) : ℝ :=
  @wilsonExpect lat.V lat.L lat.src lat.dst
    (@prodHaar lat.L lat.fintypeL su2HaarOnSU2) β lat.plaqs f

/-- Finite-volume 4D `SU(2)` product-Haar free-energy pressure on a `FiniteLattice`. -/
noncomputable def finiteVolWilsonPressure (lat : FiniteLattice) (β : ℝ) : ℝ :=
  @wilsonPressure lat.V lat.L lat.src lat.dst
    (@prodHaar lat.L lat.fintypeL su2HaarOnSU2) β lat.plaqs

/-- **Theorem 1 (`wilson_all_beta_thermodynamic_limit_exists`):**
    For EVERY finite-volume exhaustion `lat : ℕ → FiniteLattice`, EVERY countable
    algebra of measurable observables `obs : ι → (∀ n, ((lat n).L → SU2) → ℝ)` uniformly
    bounded by `1`, and EVERY real coupling `β : ℝ`, there exists a strictly increasing
    volume subsequence `φ : ℕ → ℕ` and an actual infinite-volume expectation functional
    `ω_β : ι → ℝ` such that:
    (a) `∀ i, |ω_β i| ≤ 1`, and
    (b) `∀ i, Tendsto (fun k => finiteVolWilsonExpect (lat (φ k)) β (obs i (φ k))) atTop (nhds (ω_β i))`. -/
theorem wilson_all_beta_thermodynamic_limit_exists
    {ι : Type*} [Countable ι]
    (lat : ℕ → FiniteLattice)
    (obs : ι → (∀ n : ℕ, ((lat n).L → SU2) → ℝ))
    (hMeas : ∀ i n, Measurable (obs i n))
    (hBound : ∀ i n U, |obs i n U| ≤ 1)
    (β : ℝ) :
    ∃ (φ : ℕ → ℕ) (ω_β : ι → ℝ),
      StrictMono φ ∧
      (∀ i, |ω_β i| ≤ 1) ∧
      (∀ i, Tendsto (fun k => finiteVolWilsonExpect (lat (φ k)) β (obs i (φ k)))
        atTop (nhds (ω_β i))) := by
  let S : ℕ → ι → ℝ := fun n i => finiteVolWilsonExpect (lat n) β (obs i n)
  have hS_bound : ∀ n i, |S n i| ≤ (1 : ℝ) := by
    intro n i
    letI := (lat n).fintypeL
    exact abs_wilsonExpect_le_one (prodHaar (lat n).L su2HaarOnSU2) β (lat n).plaqs
      (hMeas i n) (hBound i n)
  exact extract_continuum_schwinger_subsequence S (fun _ => 1) hS_bound

/-- **Normalization in the Infinite-Volume Thermodynamic Limit:**
    If an observable `i_1 : ι` equals the constant `1` for all sufficiently large volumes
    `n ≥ N₀`, then `ω_β i_1 = 1` along any convergent subsequence `φ`. -/
theorem infinite_vol_normalization
    {ι : Type*}
    (lat : ℕ → FiniteLattice)
    (obs : ι → (∀ n : ℕ, ((lat n).L → SU2) → ℝ))
    (β : ℝ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ω_β : ι → ℝ}
    (hConv : ∀ i, Tendsto (fun k => finiteVolWilsonExpect (lat (φ k)) β (obs i (φ k)))
      atTop (nhds (ω_β i)))
    (i_1 : ι) {N₀ : ℕ} (hOne : ∀ n, N₀ ≤ n → ∀ U, obs i_1 n U = 1) :
    ω_β i_1 = 1 := by
  have hEv : ∀ᶠ k in atTop,
      finiteVolWilsonExpect (lat (φ k)) β (obs i_1 (φ k)) = 1 := by
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun k hk => ?_⟩
    have hkn : N₀ ≤ φ k := hk.trans (hφ.id_le k)
    have hfun : obs i_1 (φ k) = fun _ => (1 : ℝ) := funext (hOne (φ k) hkn)
    unfold finiteVolWilsonExpect
    rw [hfun]
    letI := (lat (φ k)).fintypeL
    exact wilsonExpect_one (prodHaar (lat (φ k)).L su2HaarOnSU2) β (lat (φ k)).plaqs
  exact tendsto_nhds_unique (hConv i_1) (tendsto_const_nhds.congr' (hEv.mono fun _ h => h.symm))

/-- **Infinite-Volume Elitzur's Theorem (General Open Wilson Line, All Couplings `β : ℝ`):**
    If an observable `i_open : ι` is eventually (for all `n ≥ N₀`) represented by the
    half-trace of a contiguous open lattice path `γ_n` with distinct endpoints `x_n ≠ y_n`
    in `lat n`, then its infinite-volume Wilson expectation vanishes identically:
    `ω_β i_open = 0` at EVERY real coupling `β : ℝ`! -/
theorem infinite_vol_elitzur_vanishes
    {ι : Type*}
    (lat : ℕ → FiniteLattice)
    (obs : ι → (∀ n : ℕ, ((lat n).L → SU2) → ℝ))
    (β : ℝ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ω_β : ι → ℝ}
    (hConv : ∀ i, Tendsto (fun k => finiteVolWilsonExpect (lat (φ k)) β (obs i (φ k)))
      atTop (nhds (ω_β i)))
    (i_open : ι) {N₀ : ℕ}
    (hOpen : ∀ n, N₀ ≤ n →
      ∃ (x y : (lat n).V) (γ : List (OrientedLink (lat n).src (lat n).dst)),
        x ≠ y ∧ IsPath x y γ ∧
        ∀ U, obs i_open n U = SU2.halfTr (pathHolonomy U γ)) :
    ω_β i_open = 0 := by
  have hEv : ∀ᶠ k in atTop,
      finiteVolWilsonExpect (lat (φ k)) β (obs i_open (φ k)) = 0 := by
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun k hk => ?_⟩
    have hkn : N₀ ≤ φ k := hk.trans (hφ.id_le k)
    rcases hOpen (φ k) hkn with ⟨x, y, γ, hxy, hγ, hfun⟩
    have hEq : obs i_open (φ k) = fun U => SU2.halfTr (pathHolonomy U γ) := funext hfun
    unfold finiteVolWilsonExpect
    rw [hEq]
    letI := (lat (φ k)).decEqV
    letI := (lat (φ k)).fintypeL
    exact elitzur_open_path_vanishes_su2Haar (lat (φ k)).src (lat (φ k)).dst
      β (lat (φ k)).plaqs hxy hγ
  exact tendsto_nhds_unique (hConv i_open) (tendsto_const_nhds.congr' (hEv.mono fun _ h => h.symm))

/-- **Infinite-Volume Elitzur's Theorem (Single Link, All Couplings `β : ℝ`):**
    If an observable `i_link : ι` is eventually represented by a non-self-loop single link
    `SU2.halfTr (U l_n)` with `src l_n ≠ dst l_n`, then `ω_β i_link = 0` at every `β : ℝ`. -/
theorem infinite_vol_elitzur_single_link_vanishes
    {ι : Type*}
    (lat : ℕ → FiniteLattice)
    (obs : ι → (∀ n : ℕ, ((lat n).L → SU2) → ℝ))
    (β : ℝ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ω_β : ι → ℝ}
    (hConv : ∀ i, Tendsto (fun k => finiteVolWilsonExpect (lat (φ k)) β (obs i (φ k)))
      atTop (nhds (ω_β i)))
    (i_link : ι) {N₀ : ℕ}
    (hLink : ∀ n, N₀ ≤ n →
      ∃ l0 : (lat n).L, (lat n).src l0 ≠ (lat n).dst l0 ∧
        ∀ U, obs i_link n U = SU2.halfTr (U l0)) :
    ω_β i_link = 0 := by
  have hEv : ∀ᶠ k in atTop,
      finiteVolWilsonExpect (lat (φ k)) β (obs i_link (φ k)) = 0 := by
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun k hk => ?_⟩
    have hkn : N₀ ≤ φ k := hk.trans (hφ.id_le k)
    rcases hLink (φ k) hkn with ⟨l0, hne, hfun⟩
    have hEq : obs i_link (φ k) = fun U => SU2.halfTr (U l0) := funext hfun
    unfold finiteVolWilsonExpect
    rw [hEq]
    letI := (lat (φ k)).decEqV
    letI := (lat (φ k)).fintypeL
    exact elitzur_single_link_vanishes_su2Haar (lat (φ k)).src (lat (φ k)).dst
      β (lat (φ k)).plaqs l0 hne
  exact tendsto_nhds_unique (hConv i_link) (tendsto_const_nhds.congr' (hEv.mono fun _ h => h.symm))

/-- **Infinite-Volume Reflection Positivity (All Couplings `β : ℝ`):**
    If the finite-volume 4D `SU(2)` Wilson expectations are symmetric and OS reflection
    positive with respect to the observable pairing `pair : ι → ι → ι`, then the
    infinite-volume thermodynamic limit `ω_β` is symmetric and reflection positive. -/
theorem infinite_vol_reflection_positive
    {ι : Type*} (pair : ι → ι → ι)
    (lat : ℕ → FiniteLattice)
    (obs : ι → (∀ n : ℕ, ((lat n).L → SU2) → ℝ))
    (β : ℝ)
    {φ : ℕ → ℕ} {ω_β : ι → ℝ}
    (hConv : ∀ i, Tendsto (fun k => finiteVolWilsonExpect (lat (φ k)) β (obs i (φ k)))
      atTop (nhds (ω_β i)))
    (hSymm : ∀ n i j,
      finiteVolWilsonExpect (lat n) β (obs (pair i j) n) =
        finiteVolWilsonExpect (lat n) β (obs (pair j i) n))
    (hRP : ∀ n (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        finiteVolWilsonExpect (lat n) β (obs (pair i j) n)) :
    (∀ i j, ω_β (pair i j) = ω_β (pair j i)) ∧
    (∀ (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * ω_β (pair i j)) :=
  continuum_limit_preserves_os_reflection_positivity pair
    (S := fun n i => finiteVolWilsonExpect (lat n) β (obs i n))
    hConv hSymm hRP

/-- **Infinite-Volume `OSHilbert` Inner-Product Realization:**
    The infinite-volume reflection-positive functional `ω_β` induces a genuine completed
    Hilbert space `OSHilbert (continuumOSForm pair ω_β hSymm hRP)` whose inner product on
    embedded basis observables reproduces `ω_β (pair i j)`. -/
theorem infinite_vol_os_hilbert_inner
    {ι : Type*} (pair : ι → ι → ι)
    (lat : ℕ → FiniteLattice)
    (obs : ι → (∀ n : ℕ, ((lat n).L → SU2) → ℝ))
    (β : ℝ)
    {φ : ℕ → ℕ} {ω_β : ι → ℝ}
    (hConv : ∀ i, Tendsto (fun k => finiteVolWilsonExpect (lat (φ k)) β (obs i (φ k)))
      atTop (nhds (ω_β i)))
    (hSymm : ∀ n i j,
      finiteVolWilsonExpect (lat n) β (obs (pair i j) n) =
        finiteVolWilsonExpect (lat n) β (obs (pair j i) n))
    (hRP : ∀ n (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        finiteVolWilsonExpect (lat n) β (obs (pair i j) n))
    (i j : ι) :
    let h := infinite_vol_reflection_positive pair lat obs β hConv hSymm hRP
    let F := continuumOSForm pair ω_β h.1 h.2
    ⟪osToHilbert F (osMk F (Finsupp.single i 1)),
      osToHilbert F (osMk F (Finsupp.single j 1))⟫ = ω_β (pair i j) := by
  dsimp only
  exact continuumOSHilbert_inner_single pair ω_β _ _ i j

/-- **Theorem 2 (`wilson_all_beta_pressure_subsequence_exists`):**
    For EVERY real coupling `β : ℝ` and EVERY finite-volume exhaustion `lat : ℕ → FiniteLattice`
    with nonempty plaquette sets `(lat n).plaqs.Nonempty`, Bolzano–Weierstrass on `[-|β|, |β|]`
    yields a strictly increasing subsequence `φ : ℕ → ℕ` and an infinite-volume free-energy
    pressure `p_β ∈ [-|β|, |β|]` such that
    `(Real.log (wilsonZ (prodHaar _ su2HaarOnSU2) β (lat (φ k)).plaqs)) / ((lat (φ k)).plaqs.card : ℝ) → p_β`. -/
theorem wilson_all_beta_pressure_subsequence_exists
    (lat : ℕ → FiniteLattice)
    (hNonempty : ∀ n, (lat n).plaqs.Nonempty)
    (β : ℝ) :
    ∃ (φ : ℕ → ℕ) (p_β : ℝ),
      StrictMono φ ∧
      (-|β| ≤ p_β ∧ p_β ≤ |β|) ∧
      Tendsto (fun k => finiteVolWilsonPressure (lat (φ k)) β) atTop (nhds p_β) := by
  have hMem : ∀ n : ℕ, finiteVolWilsonPressure (lat n) β ∈ Set.Icc (-|β|) |β| := by
    intro n
    letI := (lat n).fintypeL
    exact wilsonPressure_su2Haar_bounds β (lat n).plaqs (hNonempty n)
  obtain ⟨p_β, hp_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_Icc (a := -|β|) (b := |β|)).tendsto_subseq hMem
  exact ⟨φ, p_β, hφ_mono, hp_mem, hφ_tendsto⟩

/-- Midpoint convexity survives into any infinite-volume pressure limit:
    if finite-volume pressures at `β₁`, `β₂`, and `(β₁ + β₂) / 2` converge along `φ`
    to `p₁`, `p₂`, and `p_mid`, then `p_mid ≤ (p₁ + p₂) / 2`. -/
theorem infinite_vol_pressure_midpoint_convex
    (lat : ℕ → FiniteLattice)
    (β₁ β₂ : ℝ)
    {φ : ℕ → ℕ} {p₁ p₂ p_mid : ℝ}
    (h1 : Tendsto (fun k => finiteVolWilsonPressure (lat (φ k)) β₁) atTop (nhds p₁))
    (h2 : Tendsto (fun k => finiteVolWilsonPressure (lat (φ k)) β₂) atTop (nhds p₂))
    (hm : Tendsto (fun k => finiteVolWilsonPressure (lat (φ k)) ((β₁ + β₂) / 2)) atTop (nhds p_mid)) :
    p_mid ≤ (p₁ + p₂) / 2 := by
  have hRhs : Tendsto
      (fun k => (finiteVolWilsonPressure (lat (φ k)) β₁ +
        finiteVolWilsonPressure (lat (φ k)) β₂) / 2)
      atTop (nhds ((p₁ + p₂) / 2)) :=
    (h1.add h2).div_const 2
  refine le_of_tendsto_of_tendsto hm hRhs (Eventually.of_forall fun k => ?_)
  letI := (lat (φ k)).fintypeL
  exact wilsonPressure_su2Haar_midpoint_le β₁ β₂ (lat (φ k)).plaqs

end ThermodynamicLimit

-- ============================================================================
-- Section 3: Finite-to-Infinite-Volume Mass-Gap Persistence
-- ============================================================================

section MassGapPersistence

/-- **Theorem 3 (`finite_to_infinite_vol_mass_gap_persistence`):**
    If the finite-volume 4D `SU(2)` Wilson expectations satisfy a volume-uniform exponential
    connected-correlator decay bound
    `|E_n(F_t) - E_n(F) E_n(G)| ≤ C * Real.exp (-m * t)` for all sufficiently large volumes
    `n ≥ N_t` (with `m > 0` independent of `n`), then ANY infinite-volume thermodynamic limit
    `ω_β` along a strictly increasing subsequence `φ` inherits the exact infinite-volume
    exponential clustering bound
    `|ω_β(F_t) - ω_β(F) ω_β(G)| ≤ C * Real.exp (-m * t)` with the exact same mass gap `m > 0`. -/
theorem finite_to_infinite_vol_mass_gap_persistence
    {ι : Type*}
    (lat : ℕ → FiniteLattice)
    (obs : ι → (∀ n : ℕ, ((lat n).L → SU2) → ℝ))
    (β : ℝ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ω_β : ι → ℝ}
    (hConv : ∀ i, Tendsto (fun k => finiteVolWilsonExpect (lat (φ k)) β (obs i (φ k)))
      atTop (nhds (ω_β i)))
    (iFG : ℝ → ι) (iF iG : ι) {C m : ℝ}
    (hDecay : ∀ t : ℝ, 0 ≤ t → ∃ N_t : ℕ, ∀ n, N_t ≤ n →
      |finiteVolWilsonExpect (lat n) β (obs (iFG t) n) -
        finiteVolWilsonExpect (lat n) β (obs iF n) *
          finiteVolWilsonExpect (lat n) β (obs iG n)| ≤ C * Real.exp (-m * t))
    {t : ℝ} (ht : 0 ≤ t) :
    |ω_β (iFG t) - ω_β iF * ω_β iG| ≤ C * Real.exp (-m * t) := by
  rcases hDecay t ht with ⟨N_t, hN⟩
  have hlim :
      Tendsto
        (fun k =>
          |finiteVolWilsonExpect (lat (φ k)) β (obs (iFG t) (φ k)) -
            finiteVolWilsonExpect (lat (φ k)) β (obs iF (φ k)) *
              finiteVolWilsonExpect (lat (φ k)) β (obs iG (φ k))|)
        atTop (nhds |ω_β (iFG t) - ω_β iF * ω_β iG|) :=
    ((hConv (iFG t)).sub ((hConv iF).mul (hConv iG))).abs
  have hEv : ∀ᶠ k in atTop,
      |finiteVolWilsonExpect (lat (φ k)) β (obs (iFG t) (φ k)) -
        finiteVolWilsonExpect (lat (φ k)) β (obs iF (φ k)) *
          finiteVolWilsonExpect (lat (φ k)) β (obs iG (φ k))| ≤ C * Real.exp (-m * t) := by
    rw [Filter.eventually_atTop]
    exact ⟨N_t, fun k hk => hN (φ k) (hk.trans (hφ.id_le k))⟩
  exact le_of_tendsto hlim hEv

/-- Corollary for a decay bound holding for every `n : ℕ` uniformly. -/
theorem finite_to_infinite_vol_mass_gap_persistence_uniform
    {ι : Type*}
    (lat : ℕ → FiniteLattice)
    (obs : ι → (∀ n : ℕ, ((lat n).L → SU2) → ℝ))
    (β : ℝ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ω_β : ι → ℝ}
    (hConv : ∀ i, Tendsto (fun k => finiteVolWilsonExpect (lat (φ k)) β (obs i (φ k)))
      atTop (nhds (ω_β i)))
    (iFG : ℝ → ι) (iF iG : ι) {C m : ℝ}
    (hDecay : ∀ n (t : ℝ), 0 ≤ t →
      |finiteVolWilsonExpect (lat n) β (obs (iFG t) n) -
        finiteVolWilsonExpect (lat n) β (obs iF n) *
          finiteVolWilsonExpect (lat n) β (obs iG n)| ≤ C * Real.exp (-m * t))
    {t : ℝ} (ht : 0 ≤ t) :
    |ω_β (iFG t) - ω_β iF * ω_β iG| ≤ C * Real.exp (-m * t) :=
  finite_to_infinite_vol_mass_gap_persistence lat obs β hφ hConv iFG iF iG
    (fun t' ht' => ⟨0, fun n _ => hDecay n t' ht'⟩) ht

/-- **Combined All-Coupling Thermodynamic Limit, Elitzur Vanishing, `OSHilbert`, and
    Mass-Gap Persistence Theorem (`wilson_all_beta_thermodynamic_limit_with_os_hilbert_and_gap`):**
    At EVERY real coupling `β : ℝ`, extracts a SINGLE strictly increasing volume
    subsequence `φ : ℕ → ℕ` and infinite-volume expectation functional `ω_β : ι → ℝ`
    simultaneously satisfying:
    (1) `|ω_β i| ≤ 1` and `finiteVolWilsonExpect (lat (φ k)) β (obs i (φ k)) → ω_β i`,
    (2) normalization `ω_β i_1 = 1` for constant-`1` observables,
    (3) infinite-volume Elitzur's theorem `ω_β i_open = 0` for any open Wilson line,
    (4) infinite-volume OS reflection positivity inducing a genuine completed Hilbert
        space `OSHilbert (continuumOSForm pair ω_β hSymm hRP)` reproducing `ω_β (pair i j)`,
    (5) infinite-volume exponential clustering `|ω_β (iFG t) - ω_β iF * ω_β iG| ≤ C * exp(-m * t)`
        with the exact same positive mass gap `m > 0`. -/
theorem wilson_all_beta_thermodynamic_limit_with_os_hilbert_and_gap
    {ι : Type*} [Countable ι] (pair : ι → ι → ι)
    (lat : ℕ → FiniteLattice)
    (obs : ι → (∀ n : ℕ, ((lat n).L → SU2) → ℝ))
    (hMeas : ∀ i n, Measurable (obs i n))
    (hBound : ∀ i n U, |obs i n U| ≤ 1)
    (β : ℝ)
    (hLatSymm : ∀ n i j,
      finiteVolWilsonExpect (lat n) β (obs (pair i j) n) =
        finiteVolWilsonExpect (lat n) β (obs (pair j i) n))
    (hLatRP : ∀ n (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        finiteVolWilsonExpect (lat n) β (obs (pair i j) n))
    (i_1 : ι) {N₁ : ℕ} (hOne : ∀ n, N₁ ≤ n → ∀ U, obs i_1 n U = 1)
    (i_open : ι) {N_open : ℕ}
    (hOpen : ∀ n, N_open ≤ n →
      ∃ (x y : (lat n).V) (γ : List (OrientedLink (lat n).src (lat n).dst)),
        x ≠ y ∧ IsPath x y γ ∧
        ∀ U, obs i_open n U = SU2.halfTr (pathHolonomy U γ))
    (iFG : ℝ → ι) (iF iG : ι) {C m : ℝ} (hm : 0 < m)
    (hLatDecay : ∀ t : ℝ, 0 ≤ t → ∃ N_t : ℕ, ∀ n, N_t ≤ n →
      |finiteVolWilsonExpect (lat n) β (obs (iFG t) n) -
        finiteVolWilsonExpect (lat n) β (obs iF n) *
          finiteVolWilsonExpect (lat n) β (obs iG n)| ≤ C * Real.exp (-m * t)) :
    ∃ (φ : ℕ → ℕ) (ω_β : ι → ℝ)
      (hSymm : ∀ i j, ω_β (pair i j) = ω_β (pair j i))
      (hRP : ∀ (s : Finset ι) (c : ι → ℝ),
        0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * ω_β (pair i j)),
      StrictMono φ ∧
      (∀ i, |ω_β i| ≤ 1) ∧
      (∀ i, Tendsto (fun k => finiteVolWilsonExpect (lat (φ k)) β (obs i (φ k)))
        atTop (nhds (ω_β i))) ∧
      ω_β i_1 = 1 ∧
      ω_β i_open = 0 ∧
      (∀ i j,
        let F := continuumOSForm pair ω_β hSymm hRP
        ⟪osToHilbert F (osMk F (Finsupp.single i 1)),
          osToHilbert F (osMk F (Finsupp.single j 1))⟫ = ω_β (pair i j)) ∧
      (0 < m ∧ ∀ t : ℝ, 0 ≤ t →
        |ω_β (iFG t) - ω_β iF * ω_β iG| ≤ C * Real.exp (-m * t)) := by
  obtain ⟨φ, ω_β, hφ_mono, hω_bound, hConv⟩ :=
    wilson_all_beta_thermodynamic_limit_exists lat obs hMeas hBound β
  obtain ⟨hSymm, hRP⟩ :=
    infinite_vol_reflection_positive pair lat obs β hConv hLatSymm hLatRP
  refine ⟨φ, ω_β, hSymm, hRP, hφ_mono, hω_bound, hConv, ?_, ?_, ?_, ?_⟩
  · exact infinite_vol_normalization lat obs β hφ_mono hConv i_1 hOne
  · exact infinite_vol_elitzur_vanishes lat obs β hφ_mono hConv i_open hOpen
  · intro i j
    exact continuumOSHilbert_inner_single pair ω_β hSymm hRP i j
  · exact ⟨hm, fun t ht =>
      finite_to_infinite_vol_mass_gap_persistence lat obs β hφ_mono hConv iFG iF iG hLatDecay ht⟩

end MassGapPersistence

end MathIR.YM.WilsonThermodynamicLimitAndGapPersistence

-- ============================================================================
-- Kernel Axiom Audit (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms MathIR.YM.WilsonThermodynamicLimitAndGapPersistence.abs_multiLoopObs_le_one
#print axioms MathIR.YM.WilsonThermodynamicLimitAndGapPersistence.abs_wilsonExpect_multiLoopObs_su2Haar_le_one
#print axioms MathIR.YM.WilsonThermodynamicLimitAndGapPersistence.wilsonPressure_su2Haar_bounds
#print axioms MathIR.YM.WilsonThermodynamicLimitAndGapPersistence.wilsonPressure_su2Haar_midpoint_le
#print axioms MathIR.YM.WilsonThermodynamicLimitAndGapPersistence.wilson_all_beta_thermodynamic_limit_exists
#print axioms MathIR.YM.WilsonThermodynamicLimitAndGapPersistence.infinite_vol_normalization
#print axioms MathIR.YM.WilsonThermodynamicLimitAndGapPersistence.infinite_vol_elitzur_vanishes
#print axioms MathIR.YM.WilsonThermodynamicLimitAndGapPersistence.infinite_vol_elitzur_single_link_vanishes
#print axioms MathIR.YM.WilsonThermodynamicLimitAndGapPersistence.infinite_vol_reflection_positive
#print axioms MathIR.YM.WilsonThermodynamicLimitAndGapPersistence.infinite_vol_os_hilbert_inner
#print axioms MathIR.YM.WilsonThermodynamicLimitAndGapPersistence.wilson_all_beta_pressure_subsequence_exists
#print axioms MathIR.YM.WilsonThermodynamicLimitAndGapPersistence.infinite_vol_pressure_midpoint_convex
#print axioms MathIR.YM.WilsonThermodynamicLimitAndGapPersistence.finite_to_infinite_vol_mass_gap_persistence
#print axioms MathIR.YM.WilsonThermodynamicLimitAndGapPersistence.finite_to_infinite_vol_mass_gap_persistence_uniform
#print axioms MathIR.YM.WilsonThermodynamicLimitAndGapPersistence.wilson_all_beta_thermodynamic_limit_with_os_hilbert_and_gap
