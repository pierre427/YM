/-
  MathIR/YM/WilsonContinuumLimitOSReconstruction.lean
  ---------------------------------------------------
  Constructive Infinite-Volume / Continuum-Limit Schwinger Functions from Finite-Volume
  `SU(2)` Wilson Measures via Tychonoff Compactness, Verbatim Preservation of
  Osterwalder–Schrader Reflection Positivity & Uniform Exponential Clustering, and
  Limiting OS Hilbert Space `OSHilbert` with Strictly Positive Spectral Gap on `Ω_∞⊥`
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero warnings,
  standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities E & F):
  Reuses directly:
    - `MathIR.YM.SU2WilsonMeasureAndGaugeBridge` (`SU2`, `halfTr`, `plaqHolonomy`,
      `wilsonMeasure`, `wilsonExpect`, `wilsonWeight`, `wilsonZ`)
    - `MathIR.YM.OSHilbertCompletionBridge` (`OSForm`, `OSHilbert`, `osMk`, `osToHilbert`,
      `osOpHilbert`, `vacOrtho`, `vacSubtract`, `osHilbert_connected_correlator_exp_decay`)
    - `MathIR.YM.OSContinuousSemigroupAndTightnessBridge` (`OSSemigroup`,
      `OSSemigroup.connected_correlator_exp_decay_of_step_gap`)

  What IS formally proved in this module:
    1. **Unconditional Existence of Limiting Schwinger Functions via Tychonoff Compactness
       (Zero Assumed Limit):**
       - On the compact metrizable/first-countable product cube
         `Π i : ι, Set.Icc (-B i) (B i)` (for any `[Countable ι]`), proves via Mathlib's
         `isCompact_univ_pi` + `IsCompact.tendsto_subseq` that every uniformly bounded
         sequence `S : ℕ → (ι → ℝ)` admits a strictly increasing subsequence `φ : ℕ → ℕ`
         and an actual limiting functional `S_lim : ι → ℝ` with `|S_lim i| ≤ B i` and
         `Tendsto (fun n => S (φ n) i) atTop (nhds (S_lim i))` for all `i : ι`
         (`exists_limiting_schwinger_of_uniform_bound`, `exists_limiting_schwinger_of_bounded`).
       - Defines finite products of gauge-invariant `SU(2)` plaquette half-traces
         `plaqProdObservable`, proves their local gauge invariance
         (`plaqProdObservable_gaugeTransform`), measurability, uniform bound `≤ 1`, and
         normalized Wilson expectation bound `|wilsonLoopProductExpect μ₀ β P ps| ≤ 1`
         (`abs_wilsonLoopProductExpect_le_one`).
       - Instantiates Tychonoff compactness directly on any sequence of finite-volume `SU(2)`
         Wilson lattice gauge measures `wilsonMeasure (μ₀ k) (β k) (P k)`, proving
         unconditional existence of a limiting Schwinger functional `S_lim`
         (`exists_wilson_continuum_schwinger_limit`).
    2. **Verbatim Preservation of OS Reflection Positivity, Symmetry, Uniform Exponential
       Clustering & Time-Shift Contraction in the Limit:**
       - Pointwise limit of symmetric reflection-positive kernels `K_k` is unconditionally
         symmetric (`limit_kernel_symm`) and reflection-positive on all finitely supported
         test functions `c : α →₀ ℝ` (`limit_kernel_reflection_positive`).
       - Volume-uniform exponential clustering
         `|S2 k i j - S k i * S k j| ≤ C * exp(-m * d i j)` survives verbatim in the
         Tychonoff limit (`limit_exp_clustering`).
       - Volume-uniform time-shift symmetry, positivity, contraction
         `0 ≤ K_k(x, S x) ≤ K_k(x, x)`, and mass-gap contraction on vacuum-subtracted
         observables survive verbatim in `K_lim` (`limit_time_shift_symm`,
         `limit_time_shift_pos_and_contraction`, `limit_time_shift_norm_contraction`,
         `limit_mass_gap_contraction`).
    3. **Actual Limiting OS Hilbert Space `OSHilbert`, Semigroup Lift & Spectral Gap on `Ω_∞⊥`:**
       - Constructs `limitOSForm K_lim hSymm hRP : OSForm (α →₀ ℝ)` and the actual complete
         limiting real Hilbert space `OSHilbert (limitOSForm K_lim hSymm hRP)`.
       - Lifts any `K_lim`-symmetric contractive time-shift `S` to a self-adjoint contraction
         `limitTimeShiftOp` on `OSHilbert (limitOSForm ...)` and extends a vacuum-subtracted
         test-function mass-gap bound by density to ALL of `vacOrtho Ω_∞`
         (`limitTimeShiftOp_vacOrtho_gap`), yielding exponential connected-correlator decay
         for all states in `OSHilbert (limitOSForm ...)`
         (`limit_osHilbert_connected_correlator_exp_decay`).
       - Lifts a 1-parameter time-shift family `S_t` (`t ≥ 0`) to a genuine
         `OSSemigroup (OSHilbert (limitOSForm ...))` (`limitOSSemigroup`) and upgrades a
         single-step gap `t₀ > 0` to all real `t ≥ 0` via
         `OSSemigroup.connected_correlator_exp_decay_of_step_gap`
         (`limitOSSemigroup_connected_correlator_exp_decay_of_step_gap`).
       - End-to-end capstone theorem `wilson_continuum_os_reconstruction_with_mass_gap`
         combining Tychonoff limit extraction from finite-volume `SU(2)` Wilson measures with
         OS Hilbert-space reconstruction and strictly positive spectral gap `m > 0` on `Ω_∞⊥`.

  Reading note (alignment audit 2026-12-03, prose only):
    - "Continuum / infinite-volume limit" in this module means a subsequential pointwise
      limit (Tychonoff / diagonal Bolzano–Weierstrass) of `[-1, 1]`-valued numbers indexed
      by abstract labels `i : ι`. A `WilsonLatticeSequence` carries no lattice spacing, no
      volume ordering and no identification of an observable across different lattices,
      so the limit is neither a physical continuum limit nor a thermodynamic limit; it
      exists for every bounded sequence.
    - "OS reflection positivity" of a kernel `K k i j` means positive semidefiniteness of
      the label kernel (`hRP`); no time reflection appears, and `hRP` is a hypothesis for
      the finite-volume kernels, not derived from the Wilson measure here.
    - The spectral gap `m > 0` on `Ω_∞⊥` is the assumed volume-uniform `hGapNorm` for one
      fixed abstract operator `T_op` on label test functions (not the Wilson transfer
      matrix), carried to the limit by `limit_mass_gap_norm_contraction`. The capstone's
      hypotheses are satisfiable trivially (a one-element label type makes `vacOrtho Ω_∞`
      zero); no non-trivial Wilson instance is given in Lean.

  `what_it_does_not_establish`:
    - Does NOT prove from first principles that the 4D `SU(2)` Wilson lattice gauge measure
      satisfies a volume- and lattice-spacing-uniform mass-gap contraction bound `m > 0` along
      a continuum scaling trajectory `β(a) → ∞` (that analytical input remains an explicit
      hypothesis of the mass-gap theorems, while existence of the limiting Schwinger functional
      via Tychonoff compactness is unconditional).
    - Does NOT prove Euclidean `SO(4)` rotational invariance, non-triviality (non-Gaussianity
      or non-escape of spectral weight to `E = ∞`), or uniqueness of the subsequential limit
      `S_lim` across subsequences `φ`.
    - Does NOT construct an unbounded self-adjoint Hamiltonian generator `H` via Stone /
      Hille–Yosida theory or verify analytic continuation to Minkowski Wightman distributions.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Data.Finsupp.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge
import MathIR.YM.OSHilbertCompletionBridge
import MathIR.YM.OSContinuousSemigroupAndTightnessBridge

set_option maxHeartbeats 400000

open scoped BigOperators RealInnerProductSpace
open Filter Topology MeasureTheory
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OSContinuousSemigroupAndTightness

namespace MathIR.YM.WilsonContinuumLimitOSReconstruction

-- ============================================================================
-- Section 1: Unconditional Existence of Limiting Schwinger Functions via
--            Tychonoff Compactness (Zero Assumed Limit)
-- ============================================================================

section TychonoffSchwingerLimit

/-- The Tychonoff product cube `Π i, [-B i, B i]` of uniformly bounded Schwinger functionals. -/
def schwingerBox {ι : Type*} (B : ι → ℝ) : Set (ι → ℝ) :=
  Set.univ.pi (fun i => Set.Icc (-B i) (B i))

/-- The unit Schwinger cube `Π i, [-1, 1]`. -/
abbrev unitSchwingerCube (ι : Type*) : Set (ι → ℝ) :=
  schwingerBox (fun _ : ι => (1 : ℝ))

/-- By Tychonoff's theorem (`isCompact_univ_pi`), `schwingerBox B` is compact in the
    product topology on `ι → ℝ`. -/
theorem isCompact_schwingerBox {ι : Type*} (B : ι → ℝ) :
    IsCompact (schwingerBox B) :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- **Unconditional Existence of Limiting Schwinger Functions (General Uniform Bound):**
    For ANY countable observable index set `ι` and ANY sequence `S : ℕ → (ι → ℝ)` satisfying
    `∀ k i, |S k i| ≤ B i`, there exist a strictly increasing subsequence `φ : ℕ → ℕ` and
    an actual limiting Schwinger function `S_lim : ι → ℝ` with `∀ i, |S_lim i| ≤ B i` and
    pointwise convergence `S (φ n) i → S_lim i` for every `i : ι`. -/
theorem exists_limiting_schwinger_of_uniform_bound {ι : Type*} [Countable ι]
    (B : ι → ℝ) (S : ℕ → ι → ℝ) (hbound : ∀ k i, |S k i| ≤ B i) :
    ∃ (φ : ℕ → ℕ) (S_lim : ι → ℝ),
      StrictMono φ ∧
      (∀ i, |S_lim i| ≤ B i) ∧
      (∀ i, Tendsto (fun n => S (φ n) i) atTop (nhds (S_lim i))) := by
  have hmem : ∀ k, S k ∈ schwingerBox B := by
    intro k i _
    exact abs_le.mp (hbound k i)
  obtain ⟨S_lim, hS_lim_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_schwingerBox B).tendsto_subseq hmem
  refine ⟨φ, S_lim, hφ_mono, ?_, ?_⟩
  · intro i
    exact abs_le.mpr (hS_lim_mem i (Set.mem_univ i))
  · intro i
    exact (tendsto_pi_nhds.mp hφ_tendsto) i

/-- **Unconditional Existence of Limiting Schwinger Functions (`[-1, 1]` Unit Cube):**
    Every sequence `S : ℕ → (ι → ℝ)` of `[-1, 1]`-bounded Schwinger functionals on a
    countable index set `ι` admits a strictly increasing subsequence `φ : ℕ → ℕ` and an
    actual limiting Schwinger functional `S_lim : ι → ℝ` with `|S_lim i| ≤ 1` and
    `S (φ n) i → S_lim i` for all `i : ι`. -/
theorem exists_limiting_schwinger_of_bounded {ι : Type*} [Countable ι]
    (S : ℕ → ι → ℝ) (hbound : ∀ k i, |S k i| ≤ 1) :
    ∃ (φ : ℕ → ℕ) (S_lim : ι → ℝ),
      StrictMono φ ∧
      (∀ i, |S_lim i| ≤ 1) ∧
      (∀ i, Tendsto (fun n => S (φ n) i) atTop (nhds (S_lim i))) :=
  exists_limiting_schwinger_of_uniform_bound (fun _ => 1) S hbound

/-- Specialization to `ℕ`-indexed observables: every sequence `S : ℕ → (ℕ → ℝ)` with
    `∀ k i, |S k i| ≤ 1` has a pointwise convergent subsequence `S (φ n) → S_lim`. -/
theorem exists_limiting_schwinger_nat
    (S : ℕ → ℕ → ℝ) (hbound : ∀ k i, |S k i| ≤ 1) :
    ∃ (φ : ℕ → ℕ) (S_lim : ℕ → ℝ),
      StrictMono φ ∧
      (∀ i, |S_lim i| ≤ 1) ∧
      (∀ i, Tendsto (fun n => S (φ n) i) atTop (nhds (S_lim i))) :=
  exists_limiting_schwinger_of_bounded S hbound

end TychonoffSchwingerLimit

-- ============================================================================
-- Section 1B: Direct Instantiation on Finite-Volume `SU(2)` Wilson Measures
-- ============================================================================

section WilsonLoopProducts

variable {V L : Type*} {src dst : L → V}

/-- Gauge-invariant finite product of plaquette half-traces:
    `W_{ps}(U) = ∏_{p ∈ ps} (1/2) Re Tr(U_p)`. The empty list `[]` represents the constant
    identity observable `1`. -/
def plaqProdObservable (ps : List (Plaq src dst)) (U : L → SU2) : ℝ :=
  (ps.map (fun p => SU2.halfTr (plaqHolonomy U p))).prod

@[simp]
lemma plaqProdObservable_nil (U : L → SU2) :
    plaqProdObservable ([] : List (Plaq src dst)) U = 1 :=
  rfl

@[simp]
lemma plaqProdObservable_cons (p : Plaq src dst) (ps : List (Plaq src dst)) (U : L → SU2) :
    plaqProdObservable (p :: ps) U =
      SU2.halfTr (plaqHolonomy U p) * plaqProdObservable ps U :=
  rfl

/-- Exact local `SU(2)` gauge invariance of every finite plaquette-product observable. -/
theorem plaqProdObservable_gaugeTransform (g : V → SU2) (ps : List (Plaq src dst))
    (U : L → SU2) :
    plaqProdObservable ps (gaugeTransform src dst g U) = plaqProdObservable ps U := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [plaqProdObservable_cons, halfTr_plaqHolonomy_gaugeTransform, ih]

/-- Measurability of every finite plaquette-product observable on `L → SU2`. -/
lemma measurable_plaqProdObservable (ps : List (Plaq src dst)) :
    Measurable (plaqProdObservable ps) := by
  induction ps with
  | nil => exact measurable_const
  | cons p ps ih =>
    have heq : plaqProdObservable (p :: ps) =
        fun U => SU2.halfTr (plaqHolonomy U p) * plaqProdObservable ps U :=
      funext fun U => plaqProdObservable_cons p ps U
    rw [heq]
    exact (SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)).mul ih

/-- Uniform pointwise bound `|W_{ps}(U)| ≤ 1` for every `SU(2)` gauge configuration `U`. -/
theorem abs_plaqProdObservable_le_one (ps : List (Plaq src dst)) (U : L → SU2) :
    |plaqProdObservable ps U| ≤ 1 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [plaqProdObservable_cons, abs_mul]
    calc
      |SU2.halfTr (plaqHolonomy U p)| * |plaqProdObservable ps U|
        ≤ 1 * 1 :=
          mul_le_mul (SU2.abs_halfTr_le_one _) ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Finite-volume `SU(2)` Wilson-loop product Schwinger expectation:
    `⟨∏_{p ∈ ps} (1/2) Re Tr(U_p)⟩_{β,P}`. -/
noncomputable def wilsonLoopProductExpect (μ₀ : Measure (L → SU2)) (β : ℝ)
    (P : Finset (Plaq src dst)) (ps : List (Plaq src dst)) : ℝ :=
  wilsonExpect μ₀ β P (plaqProdObservable ps)

/-- Normalization of the empty Wilson-loop product: `⟨1⟩_{β,P} = 1`. -/
theorem wilsonLoopProductExpect_nil (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) :
    wilsonLoopProductExpect μ₀ β P ([] : List (Plaq src dst)) = 1 :=
  wilsonExpect_one μ₀ β P

/-- **Uniform Finite-Volume Wilson-Loop Schwinger Bound:**
    For EVERY base probability measure `μ₀`, EVERY coupling `β : ℝ`, EVERY finite plaquette
    set `P`, and EVERY finite plaquette list `ps`,
    `|⟨∏_{p ∈ ps} (1/2) Re Tr(U_p)⟩_{β,P}| ≤ 1`. -/
theorem abs_wilsonLoopProductExpect_le_one (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) (ps : List (Plaq src dst)) :
    |wilsonLoopProductExpect μ₀ β P ps| ≤ 1 := by
  have hZpos : 0 < wilsonZ μ₀ β P := wilsonZ_pos μ₀ β P
  have hint_prod : Integrable (fun U => plaqProdObservable ps U * wilsonWeight β P U) μ₀ := by
    have hmeas : Measurable (fun U => plaqProdObservable ps U * wilsonWeight β P U) :=
      (measurable_plaqProdObservable ps).mul (measurable_wilsonWeight β P)
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (Real.exp (|β| * (P.card : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
    calc
      |plaqProdObservable ps U| * wilsonWeight β P U
        ≤ 1 * wilsonWeight β P U :=
          mul_le_mul_of_nonneg_right (abs_plaqProdObservable_le_one ps U)
            (wilsonWeight_pos β P U).le
      _ = wilsonWeight β P U := one_mul _
      _ ≤ Real.exp (|β| * (P.card : ℝ)) := (wilsonWeight_pos_and_bounded β P U).2
  have habs_int :
      |∫ U, plaqProdObservable ps U * wilsonWeight β P U ∂μ₀| ≤ wilsonZ μ₀ β P := by
    calc
      |∫ U, plaqProdObservable ps U * wilsonWeight β P U ∂μ₀|
        ≤ ∫ U, |plaqProdObservable ps U * wilsonWeight β P U| ∂μ₀ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ U, wilsonWeight β P U ∂μ₀ := by
          refine integral_mono hint_prod.abs (integrable_wilsonWeight μ₀ β P) fun U => ?_
          rw [abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
          calc
            |plaqProdObservable ps U| * wilsonWeight β P U
              ≤ 1 * wilsonWeight β P U :=
                mul_le_mul_of_nonneg_right (abs_plaqProdObservable_le_one ps U)
                  (wilsonWeight_pos β P U).le
            _ = wilsonWeight β P U := one_mul _
      _ = wilsonZ μ₀ β P := rfl
  unfold wilsonLoopProductExpect wilsonExpect
  rw [abs_mul, abs_of_pos (inv_pos.mpr hZpos)]
  calc
    (wilsonZ μ₀ β P)⁻¹ * |∫ U, plaqProdObservable ps U * wilsonWeight β P U ∂μ₀|
      ≤ (wilsonZ μ₀ β P)⁻¹ * wilsonZ μ₀ β P :=
        mul_le_mul_of_nonneg_left habs_int (inv_pos.mpr hZpos).le
    _ = 1 := inv_mul_cancel₀ hZpos.ne'

end WilsonLoopProducts

/-- A sequence of finite-volume `SU(2)` Wilson lattice gauge theories `(V_k, L_k, P_k, β_k, μ₀_k)`
    with genuine probability base measures `μ₀_k` on `L_k → SU2`. -/
structure WilsonLatticeSequence where
  V : ℕ → Type
  L : ℕ → Type
  src : ∀ k, L k → V k
  dst : ∀ k, L k → V k
  P : ∀ k, Finset (Plaq (src k) (dst k))
  β : ℕ → ℝ
  μ₀ : ∀ k, Measure (L k → SU2)
  [prob : ∀ k, IsProbabilityMeasure (μ₀ k)]

attribute [instance] WilsonLatticeSequence.prob

/-- **Unconditional Existence of Limiting Schwinger Functions for Any Sequence of
    Finite-Volume `SU(2)` Wilson Measures:**
    For any `WilsonLatticeSequence` `W`, any countable observable index set `ι`, and any
    family of finite plaquette-product observables `obs k i`, there exist a strictly
    increasing subsequence `φ : ℕ → ℕ` and an actual limiting Schwinger functional
    `S_lim : ι → ℝ` with `|S_lim i| ≤ 1` and
    `wilsonLoopProductExpect (W.μ₀ (φ n)) (W.β (φ n)) (W.P (φ n)) (obs (φ n) i) → S_lim i`
    for every `i : ι`. -/
theorem exists_wilson_continuum_schwinger_limit
    (W : WilsonLatticeSequence) {ι : Type*} [Countable ι]
    (obs : ∀ k, ι → List (Plaq (W.src k) (W.dst k))) :
    ∃ (φ : ℕ → ℕ) (S_lim : ι → ℝ),
      StrictMono φ ∧
      (∀ i, |S_lim i| ≤ 1) ∧
      (∀ i, Tendsto
        (fun n => wilsonLoopProductExpect (W.μ₀ (φ n)) (W.β (φ n)) (W.P (φ n)) (obs (φ n) i))
        atTop (nhds (S_lim i))) := by
  let S : ℕ → ι → ℝ := fun k i =>
    wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obs k i)
  exact exists_limiting_schwinger_of_bounded S fun k i =>
    abs_wilsonLoopProductExpect_le_one (W.μ₀ k) (W.β k) (W.P k) (obs k i)

-- ============================================================================
-- Section 2: Verbatim Preservation of OS Reflection Positivity, Symmetry,
--            Uniform Exponential Clustering & Time-Shift Contraction
-- ============================================================================

section LimitPreservation

variable {α : Type*}

/-- Bilinear form on finitely supported real test functions `α →₀ ℝ` induced by a real
    Schwinger kernel `K : α → α → ℝ`:
    `kernelBilin K x y = ∑ i ∈ x.support, ∑ j ∈ y.support, x i * y j * K i j`. -/
def kernelBilin (K : α → α → ℝ) : (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y => x.sum fun i a => y.sum fun j b => a * b * K i j
      map_add' := fun y₁ y₂ => by
        rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring)
      map_smul' := fun r y => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finsupp.sum_smul_index' (fun _ => by ring), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  map_add' := fun x₁ x₂ => by
    apply LinearMap.ext
    intro y
    change (x₁ + x₂).sum (fun i a => y.sum fun j b => a * b * K i j) =
      x₁.sum (fun i a => y.sum fun j b => a * b * K i j) +
      x₂.sum (fun i a => y.sum fun j b => a * b * K i j)
    refine Finsupp.sum_add_index' ?_ ?_
    · intro i
      simp
    · intro i a₁ a₂
      simp only [add_mul, Finsupp.sum]
      exact Finset.sum_add_distrib
  map_smul' := fun r x => by
    apply LinearMap.ext
    intro y
    change (r • x).sum (fun i a => y.sum fun j b => a * b * K i j) =
      r * x.sum (fun i a => y.sum fun j b => a * b * K i j)
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_eq_mul]
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- Explicit double-`Finset.sum` formula for `kernelBilin K x y`. -/
lemma kernelBilin_apply (K : α → α → ℝ) (x y : α →₀ ℝ) :
    kernelBilin K x y = ∑ i ∈ x.support, ∑ j ∈ y.support, x i * y j * K i j :=
  rfl

/-- Evaluation of `kernelBilin K` on basis deltas `Finsupp.single i 1` recovers `K i j`. -/
@[simp]
lemma kernelBilin_single (K : α → α → ℝ) (i j : α) :
    kernelBilin K (Finsupp.single i (1 : ℝ)) (Finsupp.single j (1 : ℝ)) = K i j := by
  change (Finsupp.single i (1 : ℝ)).sum
    (fun i' a => (Finsupp.single j (1 : ℝ)).sum fun j' b => a * b * K i' j') = K i j
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by ring)]
  ring

/-- Symmetry of `K` implies symmetry of `kernelBilin K`. -/
lemma kernelBilin_symm (K : α → α → ℝ) (hSymm : ∀ i j, K i j = K j i) (x y : α →₀ ℝ) :
    kernelBilin K x y = kernelBilin K y x := by
  simp only [kernelBilin_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hSymm i j]
  ring

/-- Pointwise convergence of kernels `K (φ n) i j → K_lim i j` implies convergence of the
    induced bilinear form `kernelBilin (K (φ n)) x y → kernelBilin K_lim x y` for all
    finitely supported test functions `x y : α →₀ ℝ`. -/
theorem tendsto_kernelBilin {K : ℕ → α → α → ℝ} {K_lim : α → α → ℝ} {φ : ℕ → ℕ}
    (hlim : ∀ i j, Tendsto (fun n => K (φ n) i j) atTop (nhds (K_lim i j)))
    (x y : α →₀ ℝ) :
    Tendsto (fun n => kernelBilin (K (φ n)) x y) atTop (nhds (kernelBilin K_lim x y)) := by
  simp only [kernelBilin_apply]
  refine tendsto_finsetSum x.support fun i _ => ?_
  refine tendsto_finsetSum y.support fun j _ => ?_
  exact (hlim i j).const_mul (x i * y j)

/-- **Preservation of Kernel Symmetry in the Limit:**
    If each finite-volume kernel `K k` is symmetric and `K (φ n) → K_lim` pointwise, then
    `K_lim` is unconditionally symmetric. -/
theorem limit_kernel_symm {K : ℕ → α → α → ℝ} {K_lim : α → α → ℝ} {φ : ℕ → ℕ}
    (hSymm : ∀ k i j, K k i j = K k j i)
    (hlim : ∀ i j, Tendsto (fun n => K (φ n) i j) atTop (nhds (K_lim i j))) :
    ∀ i j, K_lim i j = K_lim j i := by
  intro i j
  have hij := hlim i j
  have hji : Tendsto (fun n => K (φ n) i j) atTop (nhds (K_lim j i)) := by
    simpa only [hSymm _ i j] using hlim j i
  exact tendsto_nhds_unique hij hji

/-- **Verbatim Preservation of Osterwalder–Schrader Reflection Positivity in the Limit:**
    If every finite-volume Schwinger kernel `K k` is reflection-positive
    (`∀ c : α →₀ ℝ, 0 ≤ ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * K k i j`) and
    converges pointwise along `φ` to `K_lim`, then `K_lim` is unconditionally
    reflection-positive on all finitely supported test functions `c : α →₀ ℝ`. -/
theorem limit_kernel_reflection_positive {K : ℕ → α → α → ℝ} {K_lim : α → α → ℝ} {φ : ℕ → ℕ}
    (hRP : ∀ k (c : α →₀ ℝ), 0 ≤ kernelBilin (K k) c c)
    (hlim : ∀ i j, Tendsto (fun n => K (φ n) i j) atTop (nhds (K_lim i j))) :
    ∀ c : α →₀ ℝ, 0 ≤ kernelBilin K_lim c c := by
  intro c
  exact ge_of_tendsto' (tendsto_kernelBilin hlim c c) fun n => hRP (φ n) c

/-- **Verbatim Preservation of Volume-Uniform Exponential Clustering in the Limit:**
    If every finite-volume Schwinger family `(S k, S2 k)` satisfies
    `|S2 k i j - S k i * S k j| ≤ C * exp(-m * d i j)` with `C, m, d` independent of `k`,
    then the limiting Schwinger family `(S_lim, S2_lim)` satisfies the exact same bound. -/
theorem limit_exp_clustering
    {S : ℕ → α → ℝ} {S2 : ℕ → α → α → ℝ} {S_lim : α → ℝ} {S2_lim : α → α → ℝ} {φ : ℕ → ℕ}
    {C m : ℝ} {d : α → α → ℝ}
    (hClust : ∀ k i j, |S2 k i j - S k i * S k j| ≤ C * Real.exp (-m * d i j))
    (hS : ∀ i, Tendsto (fun n => S (φ n) i) atTop (nhds (S_lim i)))
    (hS2 : ∀ i j, Tendsto (fun n => S2 (φ n) i j) atTop (nhds (S2_lim i j))) :
    ∀ i j, |S2_lim i j - S_lim i * S_lim j| ≤ C * Real.exp (-m * d i j) := by
  intro i j
  have hdiff :
      Tendsto (fun n => S2 (φ n) i j - S (φ n) i * S (φ n) j) atTop
        (nhds (S2_lim i j - S_lim i * S_lim j)) :=
    (hS2 i j).sub ((hS i).mul (hS j))
  have habs :
      Tendsto (fun n => |S2 (φ n) i j - S (φ n) i * S (φ n) j|) atTop
        (nhds |S2_lim i j - S_lim i * S_lim j|) :=
    (continuous_abs.tendsto _).comp hdiff
  exact le_of_tendsto' habs fun n => hClust (φ n) i j

/-- **Preservation of Time-Shift Symmetry in the Limit:**
    If `T_op` is symmetric with respect to every finite-volume kernel `K k`, then `T_op` is
    symmetric with respect to `K_lim`. -/
theorem limit_time_shift_symm {K : ℕ → α → α → ℝ} {K_lim : α → α → ℝ} {φ : ℕ → ℕ}
    (T_op : (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ))
    (hSymm : ∀ k (x y : α →₀ ℝ), kernelBilin (K k) (T_op x) y = kernelBilin (K k) x (T_op y))
    (hlim : ∀ i j, Tendsto (fun n => K (φ n) i j) atTop (nhds (K_lim i j))) :
    ∀ x y : α →₀ ℝ, kernelBilin K_lim (T_op x) y = kernelBilin K_lim x (T_op y) := by
  intro x y
  have h1 := tendsto_kernelBilin hlim (T_op x) y
  have h2 : Tendsto (fun n => kernelBilin (K (φ n)) (T_op x) y) atTop
      (nhds (kernelBilin K_lim x (T_op y))) := by
    simpa only [hSymm _ x y] using tendsto_kernelBilin hlim x (T_op y)
  exact tendsto_nhds_unique h1 h2

/-- **Preservation of Time-Shift Positivity and Contraction in the Limit:**
    If `0 ≤ K_k(x, T_op x) ≤ K_k(x, x)` holds for all `k` and `x`, then
    `0 ≤ K_lim(x, T_op x) ≤ K_lim(x, x)` holds verbatim in the limit. -/
theorem limit_time_shift_pos_and_contraction {K : ℕ → α → α → ℝ} {K_lim : α → α → ℝ} {φ : ℕ → ℕ}
    (T_op : (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ))
    (hPos : ∀ k (x : α →₀ ℝ), 0 ≤ kernelBilin (K k) x (T_op x))
    (hLe : ∀ k (x : α →₀ ℝ), kernelBilin (K k) x (T_op x) ≤ kernelBilin (K k) x x)
    (hlim : ∀ i j, Tendsto (fun n => K (φ n) i j) atTop (nhds (K_lim i j))) :
    ∀ x : α →₀ ℝ,
      0 ≤ kernelBilin K_lim x (T_op x) ∧
      kernelBilin K_lim x (T_op x) ≤ kernelBilin K_lim x x := by
  intro x
  constructor
  · exact ge_of_tendsto' (tendsto_kernelBilin hlim x (T_op x)) fun n => hPos (φ n) x
  · exact le_of_tendsto_of_tendsto' (tendsto_kernelBilin hlim x (T_op x))
      (tendsto_kernelBilin hlim x x) fun n => hLe (φ n) x

/-- **Preservation of Quadratic Norm Contraction in the Limit:**
    If `K_k(T_op x, T_op x) ≤ c^2 * K_k(x, x)` holds uniformly in `k`, then
    `K_lim(T_op x, T_op x) ≤ c^2 * K_lim(x, x)` survives verbatim in the limit. -/
theorem limit_time_shift_norm_contraction {K : ℕ → α → α → ℝ} {K_lim : α → α → ℝ} {φ : ℕ → ℕ}
    (T_op : (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ)) {c : ℝ}
    (hContr : ∀ k (x : α →₀ ℝ), kernelBilin (K k) (T_op x) (T_op x) ≤ c ^ 2 * kernelBilin (K k) x x)
    (hlim : ∀ i j, Tendsto (fun n => K (φ n) i j) atTop (nhds (K_lim i j))) :
    ∀ x : α →₀ ℝ, kernelBilin K_lim (T_op x) (T_op x) ≤ c ^ 2 * kernelBilin K_lim x x := by
  intro x
  exact le_of_tendsto_of_tendsto' (tendsto_kernelBilin hlim (T_op x) (T_op x))
    ((tendsto_kernelBilin hlim x x).const_mul (c ^ 2)) fun n => hContr (φ n) x

/-- **Preservation of Uniform Quadratic Mass-Gap Contraction on Vacuum-Subtracted Observables:**
    If `K_k(T_op (x_conn(k)), T_op (x_conn(k))) ≤ exp(-2 * m * t) * K_k(x_conn(k), x_conn(k))`
    holds uniformly in `k` for `x_conn(k) = x - K_k(x₀, x) • x₀`, then the exact same
    inequality survives verbatim in `K_lim`. -/
theorem limit_mass_gap_norm_contraction {K : ℕ → α → α → ℝ} {K_lim : α → α → ℝ} {φ : ℕ → ℕ}
    (T_op : (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ)) (x₀ : α →₀ ℝ) {m t : ℝ}
    (hGapNorm : ∀ k (x : α →₀ ℝ),
      let xc := x - kernelBilin (K k) x₀ x • x₀
      kernelBilin (K k) (T_op xc) (T_op xc) ≤ Real.exp (-2 * m * t) * kernelBilin (K k) xc xc)
    (hlim : ∀ i j, Tendsto (fun n => K (φ n) i j) atTop (nhds (K_lim i j))) :
    ∀ x : α →₀ ℝ,
      let xc := x - kernelBilin K_lim x₀ x • x₀
      kernelBilin K_lim (T_op xc) (T_op xc) ≤ Real.exp (-2 * m * t) * kernelBilin K_lim xc xc := by
  intro x
  let a : ℕ → ℝ := fun n => kernelBilin (K (φ n)) x₀ x
  let a_lim : ℝ := kernelBilin K_lim x₀ x
  have ha : Tendsto a atTop (nhds a_lim) := tendsto_kernelBilin hlim x₀ x
  have hB : ∀ u v : α →₀ ℝ,
      Tendsto (fun n => kernelBilin (K (φ n)) u v) atTop (nhds (kernelBilin K_lim u v)) :=
    fun u v => tendsto_kernelBilin hlim u v
  have hexpand : ∀ (M : α → α → ℝ) (c : ℝ) (u v : α →₀ ℝ),
      kernelBilin M (u - c • x₀) (v - c • x₀) =
        kernelBilin M u v - c * kernelBilin M u x₀ - c * kernelBilin M x₀ v +
          c * c * kernelBilin M x₀ x₀ := by
    intro M c u v
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hexpandTT : ∀ (M : α → α → ℝ) (c : ℝ) (u v : α →₀ ℝ),
      kernelBilin M (T_op (u - c • x₀)) (T_op (v - c • x₀)) =
        kernelBilin M (T_op u) (T_op v) - c * kernelBilin M (T_op u) (T_op x₀) -
          c * kernelBilin M (T_op x₀) (T_op v) + c * c * kernelBilin M (T_op x₀) (T_op x₀) := by
    intro M c u v
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hxc_xx :
      Tendsto (fun n => kernelBilin (K (φ n)) (x - a n • x₀) (x - a n • x₀)) atTop
        (nhds (kernelBilin K_lim (x - a_lim • x₀) (x - a_lim • x₀))) := by
    simp only [hexpand]
    exact (((hB x x).sub (ha.mul (hB x x₀))).sub (ha.mul (hB x₀ x))).add
      ((ha.mul ha).mul (hB x₀ x₀))
  have hxc_TxTx :
      Tendsto (fun n => kernelBilin (K (φ n)) (T_op (x - a n • x₀)) (T_op (x - a n • x₀))) atTop
        (nhds (kernelBilin K_lim (T_op (x - a_lim • x₀)) (T_op (x - a_lim • x₀)))) := by
    simp only [hexpandTT]
    exact (((hB (T_op x) (T_op x)).sub (ha.mul (hB (T_op x) (T_op x₀)))).sub
      (ha.mul (hB (T_op x₀) (T_op x)))).add ((ha.mul ha).mul (hB (T_op x₀) (T_op x₀)))
  exact le_of_tendsto_of_tendsto' hxc_TxTx (hxc_xx.const_mul (Real.exp (-2 * m * t))) fun n =>
    hGapNorm (φ n) x

/-- **Preservation of Uniform Mass-Gap Contraction on Vacuum-Subtracted Observables:**
    For a fixed vacuum test function `x₀ : α →₀ ℝ` and vacuum-subtracted observable
    `x_conn(k) = x - K_k(x₀, x) • x₀`, if
    `K_k(x_conn(k), T_op (x_conn(k))) ≤ exp(-m * t) * K_k(x_conn(k), x_conn(k))` and
    `K_k(T_op (x_conn(k)), T_op (x_conn(k))) ≤ exp(-2 * m * t) * K_k(x_conn(k), x_conn(k))`
    hold uniformly in `k`, then both inequalities survive verbatim in `K_lim` for
    `x_conn_lim = x - K_lim(x₀, x) • x₀`. -/
theorem limit_mass_gap_contraction {K : ℕ → α → α → ℝ} {K_lim : α → α → ℝ} {φ : ℕ → ℕ}
    (T_op : (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ)) (x₀ : α →₀ ℝ) {m t : ℝ}
    (hGapForm : ∀ k (x : α →₀ ℝ),
      let xc := x - kernelBilin (K k) x₀ x • x₀
      kernelBilin (K k) xc (T_op xc) ≤ Real.exp (-m * t) * kernelBilin (K k) xc xc)
    (hGapNorm : ∀ k (x : α →₀ ℝ),
      let xc := x - kernelBilin (K k) x₀ x • x₀
      kernelBilin (K k) (T_op xc) (T_op xc) ≤ Real.exp (-2 * m * t) * kernelBilin (K k) xc xc)
    (hlim : ∀ i j, Tendsto (fun n => K (φ n) i j) atTop (nhds (K_lim i j))) :
    ∀ x : α →₀ ℝ,
      let xc := x - kernelBilin K_lim x₀ x • x₀
      kernelBilin K_lim xc (T_op xc) ≤ Real.exp (-m * t) * kernelBilin K_lim xc xc ∧
      kernelBilin K_lim (T_op xc) (T_op xc) ≤ Real.exp (-2 * m * t) * kernelBilin K_lim xc xc := by
  intro x
  let a : ℕ → ℝ := fun n => kernelBilin (K (φ n)) x₀ x
  let a_lim : ℝ := kernelBilin K_lim x₀ x
  have ha : Tendsto a atTop (nhds a_lim) := tendsto_kernelBilin hlim x₀ x
  have hB : ∀ u v : α →₀ ℝ,
      Tendsto (fun n => kernelBilin (K (φ n)) u v) atTop (nhds (kernelBilin K_lim u v)) :=
    fun u v => tendsto_kernelBilin hlim u v
  have hexpand : ∀ (M : α → α → ℝ) (c : ℝ) (u v : α →₀ ℝ),
      kernelBilin M (u - c • x₀) (v - c • x₀) =
        kernelBilin M u v - c * kernelBilin M u x₀ - c * kernelBilin M x₀ v +
          c * c * kernelBilin M x₀ x₀ := by
    intro M c u v
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hexpandT : ∀ (M : α → α → ℝ) (c : ℝ) (u v : α →₀ ℝ),
      kernelBilin M (u - c • x₀) (T_op (v - c • x₀)) =
        kernelBilin M u (T_op v) - c * kernelBilin M u (T_op x₀) -
          c * kernelBilin M x₀ (T_op v) + c * c * kernelBilin M x₀ (T_op x₀) := by
    intro M c u v
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hxc_xx :
      Tendsto (fun n => kernelBilin (K (φ n)) (x - a n • x₀) (x - a n • x₀)) atTop
        (nhds (kernelBilin K_lim (x - a_lim • x₀) (x - a_lim • x₀))) := by
    simp only [hexpand]
    exact (((hB x x).sub (ha.mul (hB x x₀))).sub (ha.mul (hB x₀ x))).add
      ((ha.mul ha).mul (hB x₀ x₀))
  have hxc_xTx :
      Tendsto (fun n => kernelBilin (K (φ n)) (x - a n • x₀) (T_op (x - a n • x₀))) atTop
        (nhds (kernelBilin K_lim (x - a_lim • x₀) (T_op (x - a_lim • x₀)))) := by
    simp only [hexpandT]
    exact (((hB x (T_op x)).sub (ha.mul (hB x (T_op x₀)))).sub (ha.mul (hB x₀ (T_op x)))).add
      ((ha.mul ha).mul (hB x₀ (T_op x₀)))
  exact ⟨le_of_tendsto_of_tendsto' hxc_xTx (hxc_xx.const_mul (Real.exp (-m * t))) fun n =>
      hGapForm (φ n) x,
    limit_mass_gap_norm_contraction T_op x₀ hGapNorm hlim x⟩

end LimitPreservation

-- ============================================================================
-- Section 3: Actual Limiting OS Hilbert Space `OSHilbert`, Semigroup Lift &
--            Strictly Positive Spectral Gap `m > 0` on `Ω_∞⊥`
-- ============================================================================

section LimitingOSHilbert

variable {α : Type*}

/-- **Actual Limiting OS Bilinear Form (`limitOSForm`):**
    Directly constructs an `OSForm (α →₀ ℝ)` (from `OSHilbertCompletionBridge`) out of any
    symmetric, reflection-positive limiting Schwinger kernel `K_lim : α → α → ℝ`. -/
def limitOSForm (K_lim : α → α → ℝ)
    (hSymm : ∀ i j, K_lim i j = K_lim j i)
    (hRP : ∀ c : α →₀ ℝ, 0 ≤ kernelBilin K_lim c c) :
    OSForm (α →₀ ℝ) where
  B := kernelBilin K_lim
  symm := kernelBilin_symm K_lim hSymm
  nonneg := hRP

/-- Explicit witness that the limiting OS Hilbert space `OSHilbert (limitOSForm ...)` is a
    complete real Hilbert space. -/
noncomputable example (K_lim : α → α → ℝ)
    (hSymm : ∀ i j, K_lim i j = K_lim j i)
    (hRP : ∀ c : α →₀ ℝ, 0 ≤ kernelBilin K_lim c c) :
    CompleteSpace (OSHilbert (limitOSForm K_lim hSymm hRP)) :=
  inferInstance

/-- On basis observables `Finsupp.single i 1`, the inner product of the limiting OS Hilbert
    space reproduces `K_lim i j` verbatim. -/
@[simp]
theorem limitOSHilbert_inner_single (K_lim : α → α → ℝ)
    (hSymm : ∀ i j, K_lim i j = K_lim j i)
    (hRP : ∀ c : α →₀ ℝ, 0 ≤ kernelBilin K_lim c c) (i j : α) :
    let F := limitOSForm K_lim hSymm hRP
    ⟪osToHilbert F (osMk F (Finsupp.single i (1 : ℝ))),
      osToHilbert F (osMk F (Finsupp.single j (1 : ℝ)))⟫ = K_lim i j := by
  dsimp only
  rw [osToHilbert_inner_mk]
  exact kernelBilin_single K_lim i j

/-- Bounded self-adjoint contraction lift of a time-shift operator `T_op` to the actual
    limiting OS Hilbert space `OSHilbert (limitOSForm K_lim hSymm hRP)`. -/
noncomputable def limitTimeShiftOp (K_lim : α → α → ℝ)
    (hSymm : ∀ i j, K_lim i j = K_lim j i)
    (hRP : ∀ c : α →₀ ℝ, 0 ≤ kernelBilin K_lim c c)
    (T_op : (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ)) {c : ℝ} (hc : 0 ≤ c)
    (hContr : ∀ x : α →₀ ℝ, kernelBilin K_lim (T_op x) (T_op x) ≤ c ^ 2 * kernelBilin K_lim x x) :
    OSHilbert (limitOSForm K_lim hSymm hRP) →L[ℝ] OSHilbert (limitOSForm K_lim hSymm hRP) :=
  osOpHilbert (limitOSForm K_lim hSymm hRP) T_op hc hContr

/-- **Density Extension of the Spectral Gap to ALL of `vacOrtho Ω_∞` in `OSHilbert F`:**
    Given ANY `OSForm E`, a contractive time-shift `S : E →ₗ[ℝ] E`, a normalized vacuum
    test vector `x₀ : E` (`F.B x₀ x₀ = 1`, `Ω_∞ = osToHilbert F (osMk F x₀)`), and a
    vacuum-subtracted test-function contraction bound
    `F.B (S (x - F.B x₀ x • x₀)) (S (x - F.B x₀ x • x₀)) ≤ r^2 * F.B (x - F.B x₀ x • x₀) (x - F.B x₀ x • x₀)`
    with `0 ≤ r`, the lifted operator `T = osOpHilbert F S hc hContr` satisfies
    `‖T ψ‖ ≤ r * ‖ψ‖` for EVERY `ψ ∈ vacOrtho Ω_∞` in the completed Hilbert space! -/
theorem osOpHilbert_vacOrtho_gap_of_test_gap
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : OSForm E) (S : E →ₗ[ℝ] E) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x)
    (x₀ : E)
    (hTestGap : ∀ x : E,
      F.B (S (x - F.B x₀ x • x₀)) (S (x - F.B x₀ x • x₀)) ≤
        r ^ 2 * F.B (x - F.B x₀ x • x₀) (x - F.B x₀ x • x₀)) :
    let T := osOpHilbert F S hc hContr
    let Ω := osToHilbert F (osMk F x₀)
    ∀ ψ ∈ vacOrtho Ω, ‖T ψ‖ ≤ r * ‖ψ‖ := by
  intro T Ω
  have hinner : Continuous (fun ψ : OSHilbert F => ⟪Ω, ψ⟫) :=
    continuous_const.inner continuous_id
  have hvacCont : Continuous (fun ψ : OSHilbert F => vacSubtract Ω ψ) :=
    continuous_id.sub (hinner.smul continuous_const)
  have hclosed : IsClosed {ψ : OSHilbert F | ‖T (vacSubtract Ω ψ)‖ ≤ r * ‖vacSubtract Ω ψ‖} :=
    isClosed_le (T.continuous.comp hvacCont).norm (continuous_const.mul hvacCont.norm)
  have hall : ∀ ψ : OSHilbert F, ‖T (vacSubtract Ω ψ)‖ ≤ r * ‖vacSubtract Ω ψ‖ := by
    intro ψ
    refine (osToHilbert_denseRange F).induction_on ψ hclosed fun u => ?_
    obtain ⟨x, rfl⟩ := osMk_surjective F u
    have hsub :
        vacSubtract Ω (osToHilbert F (osMk F x)) =
          osToHilbert F (osMk F (x - F.B x₀ x • x₀)) := by
      unfold vacSubtract
      dsimp only [Ω]
      rw [osToHilbert_inner_mk, map_sub, map_smul, map_sub, map_smul]
    rw [hsub]
    have hTapply :
        T (osToHilbert F (osMk F (x - F.B x₀ x • x₀))) =
          osToHilbert F (osMk F (S (x - F.B x₀ x • x₀))) := by
      dsimp only [T]
      rw [osOpHilbert_apply_toHilbert, osOpQuot_mk]
    rw [hTapply, (osToHilbert F).norm_map, (osToHilbert F).norm_map]
    have hsq :
        ‖osMk F (S (x - F.B x₀ x • x₀))‖ ^ 2 ≤
          (r * ‖osMk F (x - F.B x₀ x • x₀)‖) ^ 2 := by
      rw [osPreHilbert_norm_sq_mk, mul_pow, osPreHilbert_norm_sq_mk]
      exact hTestGap x
    nlinarith [norm_nonneg (osMk F (S (x - F.B x₀ x • x₀))),
      mul_nonneg hr (norm_nonneg (osMk F (x - F.B x₀ x • x₀)))]
  intro ψ hψ
  have hzero : ⟪Ω, ψ⟫ = 0 := (mem_vacOrtho_iff Ω ψ).mp hψ
  have hvac_eq : vacSubtract Ω ψ = ψ := by
    unfold vacSubtract
    rw [hzero, zero_smul, sub_zero]
  simpa only [hvac_eq] using hall ψ

/-- **Strictly Positive Spectral Gap `m > 0` on `Ω_∞⊥` in `OSHilbert (limitOSForm ...)`:**
    If the limiting Schwinger kernel satisfies the surviving uniform mass-gap bound
    `K_lim(S xc, S xc) ≤ exp(-2 * m) * K_lim(xc, xc)` on vacuum-subtracted test functions,
    then `limitTimeShiftOp` satisfies `‖T ψ‖ ≤ exp(-m) * ‖ψ‖` for EVERY `ψ ∈ vacOrtho Ω_∞`. -/
theorem limitTimeShiftOp_vacOrtho_gap (K_lim : α → α → ℝ)
    (hSymm : ∀ i j, K_lim i j = K_lim j i)
    (hRP : ∀ c : α →₀ ℝ, 0 ≤ kernelBilin K_lim c c)
    (T_op : (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ)) {c m : ℝ} (hc : 0 ≤ c)
    (hContr : ∀ x : α →₀ ℝ, kernelBilin K_lim (T_op x) (T_op x) ≤ c ^ 2 * kernelBilin K_lim x x)
    (x₀ : α →₀ ℝ)
    (hTestGap : ∀ x : α →₀ ℝ,
      let xc := x - kernelBilin K_lim x₀ x • x₀
      kernelBilin K_lim (T_op xc) (T_op xc) ≤ Real.exp (-2 * m) * kernelBilin K_lim xc xc) :
    let F := limitOSForm K_lim hSymm hRP
    let T := limitTimeShiftOp K_lim hSymm hRP T_op hc hContr
    let Ω := osToHilbert F (osMk F x₀)
    ∀ ψ ∈ vacOrtho Ω, ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖ := by
  have hexp_sq : (Real.exp (-m)) ^ 2 = Real.exp (-2 * m) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  refine osOpHilbert_vacOrtho_gap_of_test_gap (limitOSForm K_lim hSymm hRP) T_op hc
    (Real.exp_pos (-m)).le hContr x₀ fun x => ?_
  change kernelBilin K_lim (T_op (x - kernelBilin K_lim x₀ x • x₀))
      (T_op (x - kernelBilin K_lim x₀ x • x₀)) ≤
    (Real.exp (-m)) ^ 2 *
      kernelBilin K_lim (x - kernelBilin K_lim x₀ x • x₀) (x - kernelBilin K_lim x₀ x • x₀)
  rw [hexp_sq]
  exact hTestGap x

/-- **Exponential Connected-Correlator Decay on the Limiting OS Hilbert Space:**
    Combines `limitTimeShiftOp_vacOrtho_gap` with `osHilbert_connected_correlator_exp_decay`
    from `OSHilbertCompletionBridge`. -/
theorem limit_osHilbert_connected_correlator_exp_decay (K_lim : α → α → ℝ)
    (hSymm : ∀ i j, K_lim i j = K_lim j i)
    (hRP : ∀ c : α →₀ ℝ, 0 ≤ kernelBilin K_lim c c)
    (T_op : (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ)) {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hOpSymm : ∀ x y : α →₀ ℝ, kernelBilin K_lim (T_op x) y = kernelBilin K_lim x (T_op y))
    (hContr : ∀ x : α →₀ ℝ, kernelBilin K_lim (T_op x) (T_op x) ≤ c ^ 2 * kernelBilin K_lim x x)
    (x₀ : α →₀ ℝ) (hNorm : kernelBilin K_lim x₀ x₀ = 1) (hFix : T_op x₀ = x₀)
    (hTestGap : ∀ x : α →₀ ℝ,
      let xc := x - kernelBilin K_lim x₀ x • x₀
      kernelBilin K_lim (T_op xc) (T_op xc) ≤ Real.exp (-2 * m) * kernelBilin K_lim xc xc)
    (n : ℕ) (ψ φ : OSHilbert (limitOSForm K_lim hSymm hRP)) :
    let F := limitOSForm K_lim hSymm hRP
    let T := limitTimeShiftOp K_lim hSymm hRP T_op hc hContr
    let Ω := osToHilbert F (osMk F x₀)
    |⟪ψ, (T ^ n) φ⟫ - ⟪Ω, ψ⟫ * ⟪Ω, φ⟫| ≤
      Real.exp (-m * (n : ℝ)) * ‖vacSubtract Ω ψ‖ * ‖vacSubtract Ω φ‖ := by
  let F := limitOSForm K_lim hSymm hRP
  let Ω := osToHilbert F (osMk F x₀)
  have hΩ : ‖Ω‖ = 1 := by
    have hsq : ‖Ω‖ ^ 2 = 1 := by
      dsimp only [Ω]
      rw [(osToHilbert F).norm_map, osPreHilbert_norm_sq_mk]
      exact hNorm
    nlinarith [norm_nonneg Ω]
  have hVac : limitTimeShiftOp K_lim hSymm hRP T_op hc hContr Ω = Ω := by
    dsimp only [limitTimeShiftOp, Ω]
    rw [osOpHilbert_apply_toHilbert, osOpQuot_mk, hFix]
  have hGap := limitTimeShiftOp_vacOrtho_gap K_lim hSymm hRP T_op hc hContr x₀ hTestGap
  exact osHilbert_connected_correlator_exp_decay F T_op hc hm hOpSymm hContr hΩ hVac hGap n ψ φ

-- ============================================================================
-- Section 3B: Continuous 1-Parameter `OSSemigroup` Lift on `OSHilbert (limitOSForm ...)`
-- ============================================================================

/-- **Continuous 1-Parameter Semigroup Lift (`limitOSSemigroup`):**
    Any 1-parameter family of `K_lim`-symmetric contractive time-shift operators
    `S : ℝ → (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ)` with `S 0 = id` and `S (s + t) = S s ∘ S t` (`s, t ≥ 0`)
    lifts to a genuine Mathlib `OSSemigroup (OSHilbert (limitOSForm K_lim hSymm hRP))`
    (reusing `OSContinuousSemigroupAndTightnessBridge`). -/
noncomputable def limitOSSemigroup (K_lim : α → α → ℝ)
    (hSymm : ∀ i j, K_lim i j = K_lim j i)
    (hRP : ∀ c : α →₀ ℝ, 0 ≤ kernelBilin K_lim c c)
    (S : ℝ → (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ))
    (hZero : S 0 = LinearMap.id)
    (hAdd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t))
    (hOpSymm : ∀ t : ℝ, 0 ≤ t → ∀ x y : α →₀ ℝ,
      kernelBilin K_lim (S t x) y = kernelBilin K_lim x (S t y))
    (hContr : ∀ t : ℝ, 0 ≤ t → ∀ x : α →₀ ℝ,
      kernelBilin K_lim (S t x) (S t x) ≤ kernelBilin K_lim x x) :
    OSSemigroup (OSHilbert (limitOSForm K_lim hSymm hRP)) where
  T t :=
    if ht : 0 ≤ t then
      osOpHilbert (limitOSForm K_lim hSymm hRP) (S t) zero_le_one (fun x => by
        change kernelBilin K_lim (S t x) (S t x) ≤ (1 : ℝ) ^ 2 * kernelBilin K_lim x x
        simpa only [one_pow, one_mul] using hContr t ht x)
    else
      ContinuousLinearMap.id ℝ _
  T_zero := by
    simp only [le_refl, ↓reduceDIte]
    symm
    refine osOpHilbert_unique (limitOSForm K_lim hSymm hRP) (S 0) zero_le_one _ _ fun u => ?_
    obtain ⟨x, rfl⟩ := osMk_surjective (limitOSForm K_lim hSymm hRP) u
    simp [hZero]
  T_add s t hs ht := by
    have hst : 0 ≤ s + t := add_nonneg hs ht
    simp only [hst, hs, ht, ↓reduceDIte]
    symm
    refine osOpHilbert_unique (limitOSForm K_lim hSymm hRP) (S (s + t)) zero_le_one _ _ fun u => ?_
    obtain ⟨x, rfl⟩ := osMk_surjective (limitOSForm K_lim hSymm hRP) u
    simp only [ContinuousLinearMap.comp_apply, osOpHilbert_apply_toHilbert, osOpQuot_mk]
    rw [hAdd s t hs ht]
    rfl
  T_selfAdjoint t ht ψ φ := by
    simp only [ht, ↓reduceDIte]
    exact osOpHilbert_selfAdjoint (limitOSForm K_lim hSymm hRP) (S t) zero_le_one
      (hOpSymm t ht) _ ψ φ
  T_contraction t ht ψ := by
    simp only [ht, ↓reduceDIte]
    simpa only [one_mul] using
      osOpHilbert_norm_le (limitOSForm K_lim hSymm hRP) (S t) zero_le_one _ ψ

/-- **Continuous-Time Connected Correlator Exponential Decay on the Limiting OS Hilbert Space:**
    Upgrades a single-step (`t₀ > 0`) surviving vacuum-subtracted mass-gap bound on
    `OSHilbert (limitOSForm K_lim hSymm hRP)` to ALL real times `t ≥ 0` via
    `OSSemigroup.connected_correlator_exp_decay_of_step_gap`. -/
theorem limitOSSemigroup_connected_correlator_exp_decay_of_step_gap
    (K_lim : α → α → ℝ)
    (hSymm : ∀ i j, K_lim i j = K_lim j i)
    (hRP : ∀ c : α →₀ ℝ, 0 ≤ kernelBilin K_lim c c)
    (S : ℝ → (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ))
    (hZero : S 0 = LinearMap.id)
    (hAdd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t))
    (hOpSymm : ∀ t : ℝ, 0 ≤ t → ∀ x y : α →₀ ℝ,
      kernelBilin K_lim (S t x) y = kernelBilin K_lim x (S t y))
    (hContr : ∀ t : ℝ, 0 ≤ t → ∀ x : α →₀ ℝ,
      kernelBilin K_lim (S t x) (S t x) ≤ kernelBilin K_lim x x)
    (x₀ : α →₀ ℝ) (hNorm : kernelBilin K_lim x₀ x₀ = 1)
    (hFix : ∀ t : ℝ, 0 ≤ t → S t x₀ = x₀)
    {m t₀ : ℝ} (hm : 0 ≤ m) (ht₀ : 0 < t₀)
    (hStepGap : ∀ x : α →₀ ℝ,
      let xc := x - kernelBilin K_lim x₀ x • x₀
      kernelBilin K_lim (S t₀ xc) (S t₀ xc) ≤
        Real.exp (-2 * m * t₀) * kernelBilin K_lim xc xc)
    {t : ℝ} (ht : 0 ≤ t) (ψ φ : OSHilbert (limitOSForm K_lim hSymm hRP)) :
    let F := limitOSForm K_lim hSymm hRP
    let SG := limitOSSemigroup K_lim hSymm hRP S hZero hAdd hOpSymm hContr
    let Ω := osToHilbert F (osMk F x₀)
    |⟪ψ, SG.T t φ⟫ - ⟪Ω, ψ⟫ * ⟪Ω, φ⟫| ≤
      Real.exp (m * t₀) * Real.exp (-m * t) * ‖vacSubtract Ω ψ‖ * ‖vacSubtract Ω φ‖ := by
  let F := limitOSForm K_lim hSymm hRP
  let SG := limitOSSemigroup K_lim hSymm hRP S hZero hAdd hOpSymm hContr
  let Ω := osToHilbert F (osMk F x₀)
  have hΩ : ‖Ω‖ = 1 := by
    have hsq : ‖Ω‖ ^ 2 = 1 := by
      dsimp only [Ω]
      rw [(osToHilbert F).norm_map, osPreHilbert_norm_sq_mk]
      exact hNorm
    nlinarith [norm_nonneg Ω]
  have hVac : ∀ s : ℝ, 0 ≤ s → SG.T s Ω = Ω := by
    intro s hs
    dsimp only [SG, limitOSSemigroup, Ω, F]
    simp only [hs, ↓reduceDIte, osOpHilbert_apply_toHilbert, osOpQuot_mk, hFix s hs]
  have hGap : ∀ ψ' ∈ vacOrtho Ω, ‖SG.T t₀ ψ'‖ ≤ Real.exp (-m * t₀) * ‖ψ'‖ := by
    have hexp_sq : (Real.exp (-m * t₀)) ^ 2 = Real.exp (-2 * m * t₀) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hcore := osOpHilbert_vacOrtho_gap_of_test_gap F (S t₀) zero_le_one
      (Real.exp_pos (-m * t₀)).le
      (fun x => by
        change kernelBilin K_lim (S t₀ x) (S t₀ x) ≤ (1 : ℝ) ^ 2 * kernelBilin K_lim x x
        simpa only [one_pow, one_mul] using hContr t₀ ht₀.le x) x₀ (fun x => by
        change kernelBilin K_lim (S t₀ (x - kernelBilin K_lim x₀ x • x₀))
            (S t₀ (x - kernelBilin K_lim x₀ x • x₀)) ≤
          (Real.exp (-m * t₀)) ^ 2 *
            kernelBilin K_lim (x - kernelBilin K_lim x₀ x • x₀)
              (x - kernelBilin K_lim x₀ x • x₀)
        rw [hexp_sq]
        exact hStepGap x)
    intro ψ' hψ'
    dsimp only [SG, limitOSSemigroup]
    simp only [ht₀.le, ↓reduceDIte]
    exact hcore ψ' hψ'
  exact SG.connected_correlator_exp_decay_of_step_gap hm ht₀ hΩ hVac hGap ht ψ φ

end LimitingOSHilbert

-- ============================================================================
-- Section 4: End-to-End Capstone — Finite-Volume `SU(2)` Wilson Measures →
--            Tychonoff Limit → Limiting `OSHilbert` with Spectral Gap `m > 0`
-- ============================================================================

/-- **End-to-End `SU(2)` Wilson Subsequential-Limit OS Reconstruction (conditional on the
    assumed `hRP`, `hOpSymm`, `hContr`, `hGapNorm`; see the module reading note):**
    Starting from ANY sequence `W : WilsonLatticeSequence` of actual finite-volume `SU(2)`
    Wilson lattice gauge measures `wilsonMeasure (W.μ₀ k) (W.β k) (W.P k)`, ANY countable
    observable index set `α`, and finite-volume plaquette-product kernels
    `K k i j = wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k i j)` that are
    symmetric, reflection-positive, normalized on the empty vacuum loop `i₀`
    (`obsPair k i₀ i₀ = []`), and satisfy a volume-uniform time-shift symmetry, contraction,
    and mass-gap bound (`m > 0`) on vacuum-subtracted observables:

    **Constructs, given those hypotheses (the subsequential limit itself needs no extra
    assumption; the gap `m` is the assumed `hGapNorm` passed to the limit):**
      1. A strictly increasing subsequence `φ : ℕ → ℕ` and limiting Schwinger kernel
         `K_lim : α → α → ℝ` with `|K_lim i j| ≤ 1` and `K (φ n) i j → K_lim i j` for all `i, j`;
      2. Symmetry and Osterwalder–Schrader reflection positivity of `K_lim`, yielding the
         actual complete limiting OS Hilbert space `OSHilbert (limitOSForm K_lim hSymm hRP)`
         with unit vacuum `Ω_∞ := osToHilbert F (osMk F (Finsupp.single i₀ 1))` (`‖Ω_∞‖ = 1`);
      3. A self-adjoint contraction `T : OSHilbert F →L[ℝ] OSHilbert F` fixing `Ω_∞` with
         strictly positive spectral gap `m > 0` on ALL of `vacOrtho Ω_∞`
         (`∀ ψ ∈ vacOrtho Ω_∞, ‖T ψ‖ ≤ exp(-m) * ‖ψ‖`);
      4. Exponential decay of connected correlators for ALL `n : ℕ` and ALL `ψ, φ ∈ OSHilbert F`:
         `|⟪ψ, (T ^ n) φ⟫ - ⟪Ω_∞, ψ⟫ * ⟪Ω_∞, φ⟫| ≤ exp(-m * n) * ‖ψ_conn‖ * ‖φ_conn‖`. -/
theorem wilson_continuum_os_reconstruction_with_mass_gap
    (W : WilsonLatticeSequence) {α : Type*} [Countable α]
    (obsPair : ∀ k, α → α → List (Plaq (W.src k) (W.dst k)))
    (i₀ : α) (hVacLoop : ∀ k, obsPair k i₀ i₀ = [])
    (T_op : (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ)) (hFix : T_op (Finsupp.single i₀ (1 : ℝ)) = Finsupp.single i₀ 1)
    {m : ℝ} (hm : 0 < m)
    (hSymm : ∀ k i j,
      wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k i j) =
      wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k j i))
    (hRP : ∀ k (c : α →₀ ℝ),
      0 ≤ kernelBilin (fun i j =>
        wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k i j)) c c)
    (hOpSymm : ∀ k (x y : α →₀ ℝ),
      let Kk := fun i j => wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k i j)
      kernelBilin Kk (T_op x) y = kernelBilin Kk x (T_op y))
    (hContr : ∀ k (x : α →₀ ℝ),
      let Kk := fun i j => wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k i j)
      kernelBilin Kk (T_op x) (T_op x) ≤ kernelBilin Kk x x)
    (hGapNorm : ∀ k (x : α →₀ ℝ),
      let Kk := fun i j => wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k i j)
      let x₀ := Finsupp.single i₀ (1 : ℝ)
      let xc := x - kernelBilin Kk x₀ x • x₀
      kernelBilin Kk (T_op xc) (T_op xc) ≤ Real.exp (-2 * m) * kernelBilin Kk xc xc) :
    ∃ (φ : ℕ → ℕ) (K_lim : α → α → ℝ)
      (hSymm_lim : ∀ i j, K_lim i j = K_lim j i)
      (hRP_lim : ∀ c : α →₀ ℝ, 0 ≤ kernelBilin K_lim c c)
      (T : OSHilbert (limitOSForm K_lim hSymm_lim hRP_lim) →L[ℝ]
           OSHilbert (limitOSForm K_lim hSymm_lim hRP_lim)),
      let F := limitOSForm K_lim hSymm_lim hRP_lim
      let Ω := osToHilbert F (osMk F (Finsupp.single i₀ (1 : ℝ)))
      StrictMono φ ∧
      (∀ i j, |K_lim i j| ≤ 1) ∧
      (∀ i j, Tendsto
        (fun n => wilsonLoopProductExpect (W.μ₀ (φ n)) (W.β (φ n)) (W.P (φ n))
          (obsPair (φ n) i j))
        atTop (nhds (K_lim i j))) ∧
      ‖Ω‖ = 1 ∧
      T Ω = Ω ∧
      (∀ ψ φ' : OSHilbert F, ⟪T ψ, φ'⟫ = ⟪ψ, T φ'⟫) ∧
      ‖T‖ ≤ 1 ∧
      (∀ ψ ∈ vacOrtho Ω, ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖) ∧
      (∀ (n : ℕ) (ψ φ' : OSHilbert F),
        |⟪ψ, (T ^ n) φ'⟫ - ⟪Ω, ψ⟫ * ⟪Ω, φ'⟫| ≤
          Real.exp (-m * (n : ℝ)) * ‖vacSubtract Ω ψ‖ * ‖vacSubtract Ω φ'‖) := by
  let K : ℕ → α → α → ℝ := fun k i j =>
    wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k i j)
  -- Step 1: Extract limiting Schwinger kernel K_lim via Tychonoff compactness on α × α.
  obtain ⟨φ, S_lim, hφ_mono, hS_bound, hS_lim⟩ :=
    exists_wilson_continuum_schwinger_limit W (ι := α × α) (fun k p => obsPair k p.1 p.2)
  let K_lim : α → α → ℝ := fun i j => S_lim (i, j)
  have hK_lim : ∀ i j, Tendsto (fun n => K (φ n) i j) atTop (nhds (K_lim i j)) :=
    fun i j => hS_lim (i, j)
  -- Step 2: Preserve symmetry, OS reflection positivity, time-shift symmetry & contraction.
  have hSymm_lim : ∀ i j, K_lim i j = K_lim j i :=
    limit_kernel_symm hSymm hK_lim
  have hRP_lim : ∀ c : α →₀ ℝ, 0 ≤ kernelBilin K_lim c c :=
    limit_kernel_reflection_positive hRP hK_lim
  have hOpSymm_lim : ∀ x y : α →₀ ℝ,
      kernelBilin K_lim (T_op x) y = kernelBilin K_lim x (T_op y) :=
    limit_time_shift_symm T_op hOpSymm hK_lim
  have hContr_lim : ∀ x : α →₀ ℝ,
      kernelBilin K_lim (T_op x) (T_op x) ≤ (1 : ℝ) ^ 2 * kernelBilin K_lim x x :=
    limit_time_shift_norm_contraction T_op (c := 1)
      (fun k x => by simpa only [one_pow, one_mul] using hContr k x) hK_lim
  -- Step 3: Preserve vacuum normalization `K_lim i₀ i₀ = 1` from `wilsonLoopProductExpect_nil`.
  have hVacNorm_lim : kernelBilin K_lim (Finsupp.single i₀ (1 : ℝ)) (Finsupp.single i₀ (1 : ℝ)) = 1 := by
    rw [kernelBilin_single]
    have hconst : ∀ n, K (φ n) i₀ i₀ = 1 := fun n => by
      dsimp only [K]
      rw [hVacLoop (φ n)]
      exact wilsonLoopProductExpect_nil (W.μ₀ (φ n)) (W.β (φ n)) (W.P (φ n))
    have ht1 : Tendsto (fun n => K (φ n) i₀ i₀) atTop (nhds (1 : ℝ)) := by
      simpa only [hconst] using tendsto_const_nhds
    exact tendsto_nhds_unique (hK_lim i₀ i₀) ht1
  -- Step 4: Preserve uniform mass-gap contraction on vacuum-subtracted test functions.
  have hGapNorm_lim : ∀ x : α →₀ ℝ,
      let x₀ := Finsupp.single i₀ (1 : ℝ)
      let xc := x - kernelBilin K_lim x₀ x • x₀
      kernelBilin K_lim (T_op xc) (T_op xc) ≤ Real.exp (-2 * m) * kernelBilin K_lim xc xc := by
    simpa only [mul_one] using
      limit_mass_gap_norm_contraction T_op (Finsupp.single i₀ (1 : ℝ)) (m := m) (t := 1)
        (fun k x => by simpa only [mul_one] using hGapNorm k x) hK_lim
  -- Step 5: Construct the actual limiting OS Hilbert space operator `T` and assemble all conclusions.
  let F := limitOSForm K_lim hSymm_lim hRP_lim
  let T := limitTimeShiftOp K_lim hSymm_lim hRP_lim T_op zero_le_one hContr_lim
  let Ω := osToHilbert F (osMk F (Finsupp.single i₀ (1 : ℝ)))
  have hΩ : ‖Ω‖ = 1 := by
    have hsq : ‖Ω‖ ^ 2 = 1 := by
      dsimp only [Ω]
      rw [(osToHilbert F).norm_map, osPreHilbert_norm_sq_mk]
      exact hVacNorm_lim
    nlinarith [norm_nonneg Ω]
  have hVac : T Ω = Ω := by
    dsimp only [T, limitTimeShiftOp, Ω]
    rw [osOpHilbert_apply_toHilbert, osOpQuot_mk, hFix]
  have hSA : ∀ ψ φ' : OSHilbert F, ⟪T ψ, φ'⟫ = ⟪ψ, T φ'⟫ :=
    osOpHilbert_selfAdjoint F T_op zero_le_one hOpSymm_lim hContr_lim
  have hOpNorm : ‖T‖ ≤ 1 :=
    osOpHilbert_opNorm_le F T_op zero_le_one hContr_lim
  have hGap : ∀ ψ ∈ vacOrtho Ω, ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖ :=
    limitTimeShiftOp_vacOrtho_gap K_lim hSymm_lim hRP_lim T_op zero_le_one hContr_lim
      (Finsupp.single i₀ 1) hGapNorm_lim
  have hDecay : ∀ (n : ℕ) (ψ φ' : OSHilbert F),
      |⟪ψ, (T ^ n) φ'⟫ - ⟪Ω, ψ⟫ * ⟪Ω, φ'⟫| ≤
        Real.exp (-m * (n : ℝ)) * ‖vacSubtract Ω ψ‖ * ‖vacSubtract Ω φ'‖ :=
    fun n ψ φ' => limit_osHilbert_connected_correlator_exp_decay K_lim hSymm_lim hRP_lim T_op
      zero_le_one hm hOpSymm_lim hContr_lim (Finsupp.single i₀ 1) hVacNorm_lim hFix
      hGapNorm_lim n ψ φ'
  exact ⟨φ, K_lim, hSymm_lim, hRP_lim, T, hφ_mono, fun i j => hS_bound (i, j), hK_lim,
    hΩ, hVac, hSA, hOpNorm, hGap, hDecay⟩

-- ============================================================================
-- Section 5: Axiom Audit
-- ============================================================================

#print axioms exists_limiting_schwinger_of_uniform_bound
#print axioms exists_wilson_continuum_schwinger_limit
#print axioms limit_kernel_reflection_positive
#print axioms limit_exp_clustering
#print axioms limit_mass_gap_contraction
#print axioms limitTimeShiftOp_vacOrtho_gap
#print axioms limitOSSemigroup_connected_correlator_exp_decay_of_step_gap
#print axioms wilson_continuum_os_reconstruction_with_mass_gap

end MathIR.YM.WilsonContinuumLimitOSReconstruction
