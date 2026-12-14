/-
  MathIR/YM/SU2AsymptoticFreedomMassScalingBridge.lean
  ----------------------------------------------------
  Exact 4D `SU(2)` 2-Loop Asymptotic-Freedom Lattice Spacing Trajectory `a(β)`,
  Dyadic Backward RG Mass-Gap Transport under Balaban Summable Errors, and
  Replacement of the Continuum Mass-Gap Scaling Floor (`M_phys * a k ≤ m_lat k`) by
  explicit backward-transport and IR-matching hypotheses (conditional; see below)
  in `WilsonThermodynamicAndContinuumCriticalPathBridge`
  (`leanprover/lean4:v4.32.0`, zero `sorry`, zero `axiom`, standard Lean axioms only).

  Mathematical scope (`scope: "exploratory_research"` — Constructive 4D `SU(2)`
  Yang–Mills, Categories C & D):
    1. **Part A — Exact 4D `SU(2)` 2-Loop Asymptotic-Freedom Lattice Spacing `a(β)`:**
       - `b0_SU2 := 11 / (24 * π²)` (proved equal to `BalabanSmallLargeFieldRG.ymBeta0 2`)
         and `b1_SU2 := 17 / (96 * π⁴)` (exact 2-loop Casimir coefficient
         `(34 / 3) * (2 / (16 * π²))²`), with `b0_SU2_pos`, `b1_SU2_pos`, and the
         exact universal 2-loop exponent cancellation `b1_SU2 / (2 * b0_SU2²) = 51 / 121`.
       - `latSpacing2Loop Λ_lat β := (1 / Λ_lat) * ((4 / (b0_SU2 * β)) ^ (-b1_SU2 / (2 * b0_SU2²))) * exp (-β / (8 * b0_SU2))`.
       - `latSpacing2Loop_pos`: `0 < latSpacing2Loop Λ_lat β` for all `Λ_lat > 0, β > 0`.
       - `latSpacing2Loop_ratio_le`: explicit quantitative exponential domination
         `latSpacing2Loop Λ_lat β ≤ ((4 * b0_SU2²) / Λ_lat) * exp (-β / (16 * b0_SU2))`
         for all `β ≥ 4 / b0_SU2`.
       - `latSpacing2Loop_tendsto_zero`: exact continuum limit `a(β) → 0` as `β → ∞`.

    2. **Part B — Dyadic Backward RG Transport & Continuum Mass-Gap Scaling Floor:**
       - `dyadic_rg_backward_prod_le` and `dyadic_rg_backward_mass_transport`:
         transports an IR lattice mass `m n ≥ 0` backward through `n` dyadic blocking
         steps satisfying `(1 - ε j) * m (j + 1) ≤ 2 * m j` (`0 ≤ ε j ≤ 1 / 2`,
         `Summable ε`) to the UV lattice mass `m 0`:
           `(m n / 2 ^ n) * exp (-2 * ∑' j, ε j) ≤ m 0`.
       - `dyadic_rg_backward_mass_transport_balaban`: discharges summability and
         `ε j ≤ 1 / 2` from the 4D `SU(2)` Balaban small/large-field error bound
         `balabanErr C_pert C_lf c b0_SU2 g₀Sq j`.
       - `ir_matching_implies_continuum_mass_gap_floor`: given bounded physical
         IR matching length `2 ^ (n k) * a k ≤ L_max` and IR mass `m_IR > 0`,
         proves the strictly positive continuum scaling floor
           `((m_IR * exp (-2 * Σ)) / L_max) * a k ≤ m_lat k` for all `k`.
       - `ir_matching_balaban_implies_continuum_mass_gap_floor`: combines the exact
         2-loop trajectory `a k = latSpacing2Loop Λ_lat (β k)` with Balaban backward
         RG transport to produce a `k`-independent physical mass floor `M_phys > 0`.

    3. **Part C — End-to-End Plug-In to `WilsonThermodynamicAndContinuumCriticalPathBridge`:**
       - `su2_2loop_ir_matching_continuum_os_and_mass_gap`: plugs directly into
         `wilson_loop_continuum_os_and_mass_gap_unconditional_os0`, discharging
         `ha_pos`, `ha_lim`, and `hscale` (`M_phys * a k ≤ m_lat k`) from the 2-loop
         asymptotic-freedom trajectory + IR matching + Balaban error summability.
       - `su2_dobrushin_ir_matching_continuum_os_and_mass_gap`: specializes `m_IR`
         directly to the proved 4D `SU(2)` Wilson Dobrushin lattice mass gap
         `wilson4DLatticeMass β_IR > 0` in `0 < |β_IR| < (1 / 4) * log (18 / 17)`.

  `what_it_does_not_establish`:
    - Does NOT derive the dyadic backward RG mass-gap transport inequality
      `(1 - ε k j) * m_tower k (j + 1) ≤ 2 * m_tower k j` or the physical IR-matching
      length bound `2 ^ (n k) * a k ≤ L_max` directly from the 4D `SU(2)` Wilson
      measure across the weak-to-strong coupling crossover; both are explicit
      hypotheses that replace the previous unanalyzed scaling floor `M_phys * a k ≤ m_lat k`.
    - Does NOT prove that the interacting 4D `SU(2)` Wilson theory follows the
      perturbative 2-loop trajectory `latSpacing2Loop Λ_lat β` non-perturbatively,
      nor does it discharge the uniform non-Gaussianity lower bound `c₀ ≤ |U4 k|`
      or full 4D `SO(4)` rotational invariance.
    - (Alignment note 2026-12-03.) In the Part C theorems the measures `μ k` are
      arbitrary probability measures on `GaugeCfg (G k)`, not tied to the Wilson measure
      or to `β k`; reflection positivity (`hK_RP`), clustering at rate `m_lat k` in
      physical units (`hdecay`) and the non-Gaussianity floor (`hU_lower`) are all
      hypotheses. The conclusion is subsequence compactness (from `|·| ≤ 1`, `|·| ≤ 2`)
      plus inheritance of those hypotheses to the limit. `wilson4DLatticeMass β_IR`
      enters only as a positive number in `hIR`; nothing links `μ k` to the Dobrushin
      regime. So "continuum OS and mass gap" names a conditional implication, not a
      Category C/D estimate on the Wilson measure.
    - (Convention.) `latSpacing2Loop` uses `(4 / (b0 β))^(-b1/(2 b0²)) = (b0 β / 4)^(b1/(2 b0²))`,
      whereas the standard two-loop form with `g² = 4/β` is `(b0 g²)^(-b1/(2 b0²)) =
      (β / (4 b0))^(b1/(2 b0²))`. They differ by the constant factor `b0^(-b1/b0²)`, which
      is absorbed into `Λ_lat`; the `β`-dependence and the exponent `51/121` agree.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/`
      runtime code.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.ContinuumRGAndKPBridge
import MathIR.YM.BalabanSmallLargeFieldRGBridge
import MathIR.YM.WilsonThermodynamicAndContinuumCriticalPathBridge

open scoped BigOperators
open MeasureTheory Filter Topology
open MathIR.YM.ContinuumRGAndKP
open MathIR.YM.BalabanSmallLargeFieldRG
open MathIR.YM.GaugeCovariantBlockingMeasure
open MathIR.YM.SU2ContinuumSubsequence
open MathIR.YM.WilsonTropicalDobrushinClustering
open MathIR.YM.WilsonThermodynamicAndContinuumCriticalPath

namespace MathIR.YM.SU2AsymptoticFreedomMassScaling

-- ============================================================================
-- Part A: Exact 4D SU(2) 2-Loop Beta-Function Coefficients & Lattice Spacing
-- ============================================================================

section TwoLoopAsymptoticFreedom

/-- Exact 4D `SU(2)` 1-loop beta-function coefficient `b₀ = 11 / (24 π²)`. -/
noncomputable def b0_SU2 : ℝ :=
  11 / (24 * Real.pi ^ 2)

/-- Exact 4D `SU(2)` 2-loop beta-function coefficient
    `b₁ = (34 / 3) * (2 / (16 π²))² = 17 / (96 π⁴)`. -/
noncomputable def b1_SU2 : ℝ :=
  17 / (96 * Real.pi ^ 4)

/-- Strict positivity of the 4D `SU(2)` 1-loop beta coefficient `b₀`. -/
theorem b0_SU2_pos : 0 < b0_SU2 := by
  unfold b0_SU2
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Strict positivity of the 4D `SU(2)` 2-loop beta coefficient `b₁`. -/
theorem b1_SU2_pos : 0 < b1_SU2 := by
  unfold b1_SU2
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Exact identity matching `b0_SU2` with `BalabanSmallLargeFieldRG.ymBeta0 2`. -/
theorem b0_SU2_eq_ymBeta0_two : b0_SU2 = ymBeta0 2 := by
  unfold b0_SU2 ymBeta0
  ring

/-- Exact 2-loop Casimir identity `b₁ = (34 / 3) * (N / (16 π²))²` at `N = 2`. -/
theorem b1_SU2_eq_casimir :
    b1_SU2 = (34 / 3 : ℝ) * (2 / (16 * Real.pi ^ 2)) ^ 2 := by
  unfold b1_SU2
  ring

/-- Exact cancellation of `π⁴` in the 4D `SU(2)` 2-loop universal exponent:
    `b₁ / (2 b₀²) = 51 / 121`. -/
theorem twoLoopExponent_eq : b1_SU2 / (2 * b0_SU2 ^ 2) = 51 / 121 := by
  unfold b0_SU2 b1_SU2
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  ring

/-- Signed 2-loop exponent `-b₁ / (2 b₀²) = -(51 / 121)`. -/
theorem neg_twoLoopExponent_eq : -b1_SU2 / (2 * b0_SU2 ^ 2) = -(51 / 121 : ℝ) := by
  rw [neg_div, twoLoopExponent_eq]

/-- Exact 4D `SU(2)` 2-loop asymptotic-freedom lattice spacing trajectory:
    `a(β) = Λ_lat⁻¹ * (4 / (b₀ β))^(-b₁ / (2 b₀²)) * exp(-β / (8 b₀))`. -/
noncomputable def latSpacing2Loop (Λ_lat β : ℝ) : ℝ :=
  (1 / Λ_lat) * ((4 / (b0_SU2 * β)) ^ (-b1_SU2 / (2 * b0_SU2 ^ 2))) *
    Real.exp (-β / (8 * b0_SU2))

/-- Strict positivity of the 2-loop lattice spacing for all `Λ_lat > 0, β > 0`. -/
theorem latSpacing2Loop_pos {Λ_lat β : ℝ} (hΛ : 0 < Λ_lat) (hβ : 0 < β) :
    0 < latSpacing2Loop Λ_lat β := by
  unfold latSpacing2Loop
  have hb0 : 0 < b0_SU2 := b0_SU2_pos
  have hbase : 0 < 4 / (b0_SU2 * β) := by positivity
  have hrpow : 0 < (4 / (b0_SU2 * β)) ^ (-b1_SU2 / (2 * b0_SU2 ^ 2)) :=
    Real.rpow_pos_of_pos hbase _
  have hexp : 0 < Real.exp (-β / (8 * b0_SU2)) := Real.exp_pos _
  positivity

/-- Positive-exponent rewrite of `latSpacing2Loop` for `β > 0`:
    `a(β) = Λ_lat⁻¹ * ((b₀ β) / 4)^(51 / 121) * exp(-β / (8 b₀))`. -/
theorem latSpacing2Loop_eq_pos_rpow {Λ_lat β : ℝ} (hβ : 0 < β) :
    latSpacing2Loop Λ_lat β =
      (1 / Λ_lat) * (((b0_SU2 * β) / 4) ^ (51 / 121 : ℝ)) *
        Real.exp (-β / (8 * b0_SU2)) := by
  unfold latSpacing2Loop
  have hb0 : 0 < b0_SU2 := b0_SU2_pos
  have hbase_nn : 0 ≤ 4 / (b0_SU2 * β) := by positivity
  rw [neg_twoLoopExponent_eq, Real.rpow_neg hbase_nn, ← Real.inv_rpow hbase_nn, inv_div]

/-- **Quantitative Exponential Decay Domination:**
    For all `Λ_lat > 0` and all `β ≥ 4 / b0_SU2`, the 2-loop prefactor
    `((b₀ β) / 4)^(51 / 121)` is dominated by `exp(β / (16 b₀))`, yielding the
    explicit closed-form bound
      `latSpacing2Loop Λ_lat β ≤ ((4 * b0_SU2²) / Λ_lat) * exp(-β / (16 * b0_SU2))`. -/
theorem latSpacing2Loop_ratio_le {Λ_lat β : ℝ}
    (hΛ : 0 < Λ_lat) (hβ : 4 / b0_SU2 ≤ β) :
    latSpacing2Loop Λ_lat β ≤
      ((4 * b0_SU2 ^ 2) / Λ_lat) * Real.exp (-β / (16 * b0_SU2)) := by
  have hb0 : 0 < b0_SU2 := b0_SU2_pos
  have hb0_ne : b0_SU2 ≠ 0 := ne_of_gt hb0
  have hΛ_ne : Λ_lat ≠ 0 := ne_of_gt hΛ
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  rw [latSpacing2Loop_eq_pos_rpow hβ_pos]
  have hx_ge : (1 : ℝ) ≤ (b0_SU2 * β) / 4 := by
    have h4 : 4 ≤ b0_SU2 * β := by
      have := mul_le_mul_of_nonneg_left hβ (le_of_lt hb0)
      have hcancel : b0_SU2 * (4 / b0_SU2) = 4 := by field_simp [hb0_ne]
      linarith
    linarith
  have hrpow_le : ((b0_SU2 * β) / 4) ^ (51 / 121 : ℝ) ≤ (b0_SU2 * β) / 4 := by
    calc
      ((b0_SU2 * β) / 4) ^ (51 / 121 : ℝ)
          ≤ ((b0_SU2 * β) / 4) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx_ge (by norm_num)
      _ = (b0_SU2 * β) / 4 := Real.rpow_one _
  have hexp_split :
      Real.exp (-β / (8 * b0_SU2)) =
        Real.exp (-β / (16 * b0_SU2)) * Real.exp (-β / (16 * b0_SU2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hu_bound :
      (β / (16 * b0_SU2)) * Real.exp (-β / (16 * b0_SU2)) ≤ 1 := by
    have h1 : β / (16 * b0_SU2) ≤ Real.exp (β / (16 * b0_SU2)) := by
      linarith [Real.add_one_le_exp (β / (16 * b0_SU2))]
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-β / (16 * b0_SU2))))
    have hcancel : Real.exp (β / (16 * b0_SU2)) * Real.exp (-β / (16 * b0_SU2)) = 1 := by
      rw [← Real.exp_add]
      have hzero : β / (16 * b0_SU2) + -β / (16 * b0_SU2) = 0 := by ring
      rw [hzero, Real.exp_zero]
    linarith
  have hpref_nn : 0 ≤ (1 / Λ_lat) * Real.exp (-β / (8 * b0_SU2)) := by positivity
  have hstep1 :
      (1 / Λ_lat) * (((b0_SU2 * β) / 4) ^ (51 / 121 : ℝ)) * Real.exp (-β / (8 * b0_SU2)) ≤
        (1 / Λ_lat) * ((b0_SU2 * β) / 4) * Real.exp (-β / (8 * b0_SU2)) := by
    have hmul := mul_le_mul_of_nonneg_right hrpow_le hpref_nn
    linarith
  have halg :
      (1 / Λ_lat) * ((b0_SU2 * β) / 4) * Real.exp (-β / (8 * b0_SU2)) =
        ((4 * b0_SU2 ^ 2) / Λ_lat) *
          ((β / (16 * b0_SU2)) * Real.exp (-β / (16 * b0_SU2))) *
          Real.exp (-β / (16 * b0_SU2)) := by
    rw [hexp_split]
    field_simp [hb0_ne, hΛ_ne]
    ring
  have hcoef_nn : 0 ≤ ((4 * b0_SU2 ^ 2) / Λ_lat) * Real.exp (-β / (16 * b0_SU2)) := by
    positivity
  calc
    (1 / Λ_lat) * (((b0_SU2 * β) / 4) ^ (51 / 121 : ℝ)) * Real.exp (-β / (8 * b0_SU2))
        ≤ (1 / Λ_lat) * ((b0_SU2 * β) / 4) * Real.exp (-β / (8 * b0_SU2)) := hstep1
    _ = ((4 * b0_SU2 ^ 2) / Λ_lat) *
          ((β / (16 * b0_SU2)) * Real.exp (-β / (16 * b0_SU2))) *
          Real.exp (-β / (16 * b0_SU2)) := halg
    _ = ((β / (16 * b0_SU2)) * Real.exp (-β / (16 * b0_SU2))) *
          (((4 * b0_SU2 ^ 2) / Λ_lat) * Real.exp (-β / (16 * b0_SU2))) := by ring
    _ ≤ 1 * (((4 * b0_SU2 ^ 2) / Λ_lat) * Real.exp (-β / (16 * b0_SU2))) :=
          mul_le_mul_of_nonneg_right hu_bound hcoef_nn
    _ = ((4 * b0_SU2 ^ 2) / Λ_lat) * Real.exp (-β / (16 * b0_SU2)) := one_mul _

/-- **Exact Continuum Limit (`a(β) ↓ 0` as `β → ∞`):**
    For every `Λ_lat > 0`, the 4D `SU(2)` 2-loop lattice spacing converges to `0`
    in the weak-coupling limit `β → ∞`. -/
theorem latSpacing2Loop_tendsto_zero {Λ_lat : ℝ} (hΛ : 0 < Λ_lat) :
    Tendsto (latSpacing2Loop Λ_lat) atTop (𝓝 0) := by
  have hb0 : 0 < b0_SU2 := b0_SU2_pos
  have hden : 0 < 16 * b0_SU2 := by positivity
  have harg : Tendsto (fun β : ℝ => -β / (16 * b0_SU2)) atTop atBot := by
    have hdiv : Tendsto (fun β : ℝ => β / (16 * b0_SU2)) atTop atTop :=
      Filter.Tendsto.atTop_div_const hden tendsto_id
    have hneg : Tendsto (fun β : ℝ => -(β / (16 * b0_SU2))) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hdiv
    simpa [neg_div] using hneg
  have hexp : Tendsto (fun β : ℝ => Real.exp (-β / (16 * b0_SU2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp harg
  have hupper :
      Tendsto (fun β : ℝ => ((4 * b0_SU2 ^ 2) / Λ_lat) * Real.exp (-β / (16 * b0_SU2)))
        atTop (𝓝 0) := by
    simpa [mul_zero] using hexp.const_mul ((4 * b0_SU2 ^ 2) / Λ_lat)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (4 / b0_SU2)] with β hβ
    have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
    exact le_of_lt (latSpacing2Loop_pos hΛ hβ_pos)
  · filter_upwards [eventually_ge_atTop (4 / b0_SU2)] with β hβ
    exact latSpacing2Loop_ratio_le hΛ hβ

/-- Continuum limit along any divergent weak-coupling sequence `β k → ∞`. -/
theorem latSpacing2Loop_comp_tendsto_zero {Λ_lat : ℝ} (hΛ : 0 < Λ_lat)
    {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop) :
    Tendsto (fun k : ℕ => latSpacing2Loop Λ_lat (β k)) atTop (𝓝 0) :=
  (latSpacing2Loop_tendsto_zero hΛ).comp hβ

end TwoLoopAsymptoticFreedom

-- ============================================================================
-- Part B: Dyadic Backward RG Transport & Continuum Mass-Gap Scaling Floor
-- ============================================================================

section IRMatchingScalingFloor

/-- **Finite Dyadic Backward RG Product Transport:**
    If a dyadic RG mass tower `m : ℕ → ℝ` (at lattice spacings `2^j * a`) satisfies
    the per-step backward transport inequality `(1 - ε j) * m (j + 1) ≤ 2 * m j`
    with `ε j ≤ 1` for all `j < n`, then
      `(∏ j < n, (1 - ε j)) * (m n / 2^n) ≤ m 0`. -/
theorem dyadic_rg_backward_prod_le (n : ℕ) (m ε : ℕ → ℝ)
    (hε : ∀ j < n, ε j ≤ 1)
    (hstep : ∀ j < n, (1 - ε j) * m (j + 1) ≤ 2 * m j) :
    (∏ j ∈ Finset.range n, (1 - ε j)) * (m n / (2 : ℝ) ^ n) ≤ m 0 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hε_prev : ∀ j < n, ε j ≤ 1 := fun j hj => hε j (Nat.lt_succ_of_lt hj)
      have hstep_prev : ∀ j < n, (1 - ε j) * m (j + 1) ≤ 2 * m j :=
        fun j hj => hstep j (Nat.lt_succ_of_lt hj)
      have hIH := ih hε_prev hstep_prev
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.range n, (1 - ε j) :=
        Finset.prod_nonneg fun j hj => by linarith [hε_prev j (Finset.mem_range.mp hj)]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have hstep_n : (1 - ε n) * (m (n + 1) / (2 : ℝ) ^ (n + 1)) ≤ m n / (2 : ℝ) ^ n := by
        have hdiv := div_le_div_of_nonneg_right (hstep n (Nat.lt_succ_self n)) (le_of_lt hpow_pos)
        have hlhs : (1 - ε n) * m (n + 1) / (2 : ℝ) ^ (n + 1) =
            (1 - ε n) * (m (n + 1) / (2 : ℝ) ^ (n + 1)) := by ring
        have hrhs : 2 * m n / (2 : ℝ) ^ (n + 1) = m n / (2 : ℝ) ^ n := by
          rw [pow_succ']
          have h2 : (2 : ℝ) ≠ 0 := by norm_num
          have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h2, hp]
        linarith
      rw [Finset.prod_range_succ]
      calc
        (∏ j ∈ Finset.range n, (1 - ε j)) * (1 - ε n) * (m (n + 1) / (2 : ℝ) ^ (n + 1))
            = (∏ j ∈ Finset.range n, (1 - ε j)) *
                ((1 - ε n) * (m (n + 1) / (2 : ℝ) ^ (n + 1))) := by ring
        _ ≤ (∏ j ∈ Finset.range n, (1 - ε j)) * (m n / (2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left hstep_n hprod_nn
        _ ≤ m 0 := hIH

/-- **Summable Dyadic Backward RG Mass-Gap Transport:**
    Plugging `ContinuumRGAndKP.summable_rg_prod_exp_lower_bound` into
    `dyadic_rg_backward_prod_le`, for any summable per-scale error `0 ≤ ε j ≤ 1 / 2`
    and nonnegative IR mass `m n ≥ 0`:
      `(m n / 2^n) * exp(-2 * ∑' j, ε j) ≤ m 0`. -/
theorem dyadic_rg_backward_mass_transport (n : ℕ) (m ε : ℕ → ℝ)
    (hmn : 0 ≤ m n)
    (hε : ∀ j : ℕ, 0 ≤ ε j ∧ ε j ≤ 1 / 2)
    (hsum : Summable ε)
    (hstep : ∀ j < n, (1 - ε j) * m (j + 1) ≤ 2 * m j) :
    (m n / (2 : ℝ) ^ n) * Real.exp (-2 * ∑' j, ε j) ≤ m 0 := by
  have hprod := summable_rg_prod_exp_lower_bound ε hε hsum n
  have hmn_div_nn : 0 ≤ m n / (2 : ℝ) ^ n := div_nonneg hmn (by positivity)
  have hle1 : ∀ j < n, ε j ≤ 1 := fun j _ => by linarith [(hε j).2]
  calc
    (m n / (2 : ℝ) ^ n) * Real.exp (-2 * ∑' j, ε j)
        = Real.exp (-2 * ∑' j, ε j) * (m n / (2 : ℝ) ^ n) := by ring
    _ ≤ (∏ j ∈ Finset.range n, (1 - ε j)) * (m n / (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right hprod hmn_div_nn
    _ ≤ m 0 := dyadic_rg_backward_prod_le n m ε hle1 hstep

/-- **4D `SU(2)` Balaban Dyadic Backward RG Transport:**
    Discharges `Summable ε` and `ε j ≤ 1 / 2` directly from
    `BalabanSmallLargeFieldRG.summable_balabanErr` and `balabanErr_antitone` at
    `b₀ = b0_SU2` (`= ymBeta0 2`), yielding a bound in terms of the fixed
    `ε`-independent total Balaban sum `∑' j, balabanErr C_pert C_lf c b0_SU2 g₀Sq j`. -/
theorem dyadic_rg_backward_mass_transport_balaban
    {C_pert C_lf c g₀Sq : ℝ}
    (hCp : 0 ≤ C_pert) (hClf : 0 ≤ C_lf) (hc : 0 < c) (hg : 0 < g₀Sq)
    (h0_le : balabanErr C_pert C_lf c b0_SU2 g₀Sq 0 ≤ 1 / 2)
    (n : ℕ) (m ε : ℕ → ℝ)
    (hmn : 0 ≤ m n)
    (hε_nn : ∀ j : ℕ, 0 ≤ ε j)
    (hε_le : ∀ j : ℕ, ε j ≤ balabanErr C_pert C_lf c b0_SU2 g₀Sq j)
    (hstep : ∀ j < n, (1 - ε j) * m (j + 1) ≤ 2 * m j) :
    (m n / (2 : ℝ) ^ n) *
      Real.exp (-2 * ∑' j, balabanErr C_pert C_lf c b0_SU2 g₀Sq j) ≤ m 0 := by
  have hb0 : 0 < b0_SU2 := b0_SU2_pos
  have hsum_bal : Summable (balabanErr C_pert C_lf c b0_SU2 g₀Sq) :=
    summable_balabanErr hc hb0 hg
  have hsum_ε : Summable ε :=
    Summable.of_nonneg_of_le hε_nn hε_le hsum_bal
  have hε_bounds : ∀ j : ℕ, 0 ≤ ε j ∧ ε j ≤ 1 / 2 := fun j =>
    ⟨hε_nn j, le_trans (hε_le j)
      (le_trans (balabanErr_antitone hCp hClf hc hb0 hg (Nat.zero_le j)) h0_le)⟩
  have htsum_le : (∑' j, ε j) ≤ ∑' j, balabanErr C_pert C_lf c b0_SU2 g₀Sq j :=
    hsum_ε.tsum_le_tsum hε_le hsum_bal
  have hexp_mono :
      Real.exp (-2 * ∑' j, balabanErr C_pert C_lf c b0_SU2 g₀Sq j) ≤
        Real.exp (-2 * ∑' j, ε j) :=
    Real.exp_le_exp.mpr (by linarith)
  have hmn_div_nn : 0 ≤ m n / (2 : ℝ) ^ n := div_nonneg hmn (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_left hexp_mono hmn_div_nn)
    (dyadic_rg_backward_mass_transport n m ε hmn hε_bounds hsum_ε hstep)

/-- **IR-Matching-Scale Theorem Discharging the Continuum Mass-Gap Scaling Floor:**
    If at each UV index `k` with lattice spacing `a k > 0` there is a dyadic blocking
    depth `n k : ℕ` such that:
    1. Physical matching length stays bounded: `2 ^ (n k) * a k ≤ L_max` (`L_max > 0`),
    2. Dyadic RG transport from IR mass `m_IR > 0` gives
       `(m_IR / 2 ^ (n k)) * exp(-2 * Σ) ≤ m_lat k`,
    then with strictly positive physical mass
      `M_phys := (m_IR * exp(-2 * Σ)) / L_max > 0`,
    the continuum mass-gap scaling floor holds for ALL `k`:
      `M_phys * a k ≤ m_lat k`. -/
theorem ir_matching_implies_continuum_mass_gap_floor
    {m_IR L_max E_tot : ℝ} (hm_IR : 0 < m_IR) (hL_max : 0 < L_max)
    (a m_lat : ℕ → ℝ)
    (n : ℕ → ℕ)
    (hL : ∀ k : ℕ, (2 : ℝ) ^ (n k) * a k ≤ L_max)
    (hm : ∀ k : ℕ, (m_IR / (2 : ℝ) ^ (n k)) * Real.exp (-2 * E_tot) ≤ m_lat k) :
    0 < (m_IR * Real.exp (-2 * E_tot)) / L_max ∧
    ∀ k : ℕ, ((m_IR * Real.exp (-2 * E_tot)) / L_max) * a k ≤ m_lat k := by
  have hexp_pos : 0 < Real.exp (-2 * E_tot) := Real.exp_pos _
  refine ⟨by positivity, ?_⟩
  intro k
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n k) := by positivity
  have hratio : a k / L_max ≤ 1 / (2 : ℝ) ^ (n k) := by
    rw [div_le_div_iff₀ hL_max hpow_pos]
    linarith [hL k]
  have hnum_pos : 0 < m_IR * Real.exp (-2 * E_tot) := mul_pos hm_IR hexp_pos
  calc
    ((m_IR * Real.exp (-2 * E_tot)) / L_max) * a k
        = (m_IR * Real.exp (-2 * E_tot)) * (a k / L_max) := by ring
    _ ≤ (m_IR * Real.exp (-2 * E_tot)) * (1 / (2 : ℝ) ^ (n k)) :=
          mul_le_mul_of_nonneg_left hratio (le_of_lt hnum_pos)
    _ = (m_IR / (2 : ℝ) ^ (n k)) * Real.exp (-2 * E_tot) := by ring
    _ ≤ m_lat k := hm k

/-- **2-Loop Asymptotic-Freedom + Balaban IR-Matching Continuum Mass-Gap Floor:**
    Combines the exact 4D `SU(2)` 2-loop lattice spacing `a k = latSpacing2Loop Λ_lat (β k)`
    with Balaban dyadic backward RG transport from an IR matching scale `m_IR > 0`
    at bounded physical length `2 ^ (n k) * a k ≤ L_max`, discharging the uniform
    continuum mass-gap scaling floor `M_phys * a k ≤ m_lat k` with explicit strictly
    positive physical mass
      `M_phys = (m_IR * exp(-2 * ∑' j, balabanErr C_pert C_lf c b0_SU2 g₀Sq j)) / L_max`. -/
theorem ir_matching_balaban_implies_continuum_mass_gap_floor
    {Λ_lat m_IR L_max C_pert C_lf c g₀Sq : ℝ}
    (hm_IR : 0 < m_IR) (hL_max : 0 < L_max)
    (hCp : 0 ≤ C_pert) (hClf : 0 ≤ C_lf) (hc : 0 < c) (hg : 0 < g₀Sq)
    (h0_le : balabanErr C_pert C_lf c b0_SU2 g₀Sq 0 ≤ 1 / 2)
    (β m_lat : ℕ → ℝ)
    (n : ℕ → ℕ)
    (m_tower ε : ℕ → ℕ → ℝ)
    (hL : ∀ k : ℕ, (2 : ℝ) ^ (n k) * latSpacing2Loop Λ_lat (β k) ≤ L_max)
    (hUV : ∀ k : ℕ, m_tower k 0 = m_lat k)
    (hIR : ∀ k : ℕ, m_IR ≤ m_tower k (n k))
    (hε_nn : ∀ k j : ℕ, 0 ≤ ε k j)
    (hε_le : ∀ k j : ℕ, ε k j ≤ balabanErr C_pert C_lf c b0_SU2 g₀Sq j)
    (hstep : ∀ k : ℕ, ∀ j < n k, (1 - ε k j) * m_tower k (j + 1) ≤ 2 * m_tower k j) :
    0 < (m_IR * Real.exp (-2 * ∑' j, balabanErr C_pert C_lf c b0_SU2 g₀Sq j)) / L_max ∧
    ∀ k : ℕ,
      ((m_IR * Real.exp (-2 * ∑' j, balabanErr C_pert C_lf c b0_SU2 g₀Sq j)) / L_max) *
        latSpacing2Loop Λ_lat (β k) ≤ m_lat k := by
  refine ir_matching_implies_continuum_mass_gap_floor hm_IR hL_max
    (fun k => latSpacing2Loop Λ_lat (β k)) m_lat n hL ?_
  intro k
  have htrans :=
    dyadic_rg_backward_mass_transport_balaban hCp hClf hc hg h0_le
      (n k) (m_tower k) (ε k) (le_trans (le_of_lt hm_IR) (hIR k))
      (hε_nn k) (hε_le k) (hstep k)
  rw [hUV k] at htrans
  have hdiv_le : m_IR / (2 : ℝ) ^ (n k) ≤ m_tower k (n k) / (2 : ℝ) ^ (n k) :=
    div_le_div_of_nonneg_right (hIR k) (by positivity)
  have hexp_nn : 0 ≤ Real.exp (-2 * ∑' j, balabanErr C_pert C_lf c b0_SU2 g₀Sq j) :=
    le_of_lt (Real.exp_pos _)
  exact le_trans (mul_le_mul_of_nonneg_right hdiv_le hexp_nn) htrans

end IRMatchingScalingFloor

-- ============================================================================
-- Part C: Direct Plug-In to WilsonThermodynamicAndContinuumCriticalPathBridge
-- ============================================================================

section EndToEndContinuumPlugIn

/-- **End-to-End 4D `SU(2)` 2-Loop Asymptotic-Freedom + Balaban IR-Matching Continuum
    OS-Hilbert & Mass-Gap Theorem:**
    Plugs directly into
    `WilsonThermodynamicAndContinuumCriticalPath.wilson_loop_continuum_os_and_mass_gap_unconditional_os0`,
    discharging:
    - `ha_pos` and `ha_lim` from the exact 4D `SU(2)` 2-loop trajectory
      `a k = latSpacing2Loop Λ_lat (β k)` (`β k → ∞`),
    - `hscale` (`M_phys * a k ≤ m_lat k`) from IR matching at `m_IR > 0` + Balaban
      dyadic backward RG transport, with explicit strictly positive physical mass
        `M_phys = (m_IR * exp(-2 * ∑' j, balabanErr C_pert C_lf c b0_SU2 g₀Sq j)) / L_max`,
    - all OS-0 uniform bounds (`M_K = 1`, `M_G = 2`, `M_U = 1`) unconditionally. -/
theorem su2_2loop_ir_matching_continuum_os_and_mass_gap
    {ι τ : Type*} [Countable ι] [Countable τ]
    (t_val : τ → ℝ) (ht_nn : ∀ p : τ, 0 ≤ t_val p)
    {Λ_lat m_IR L_max C_pert C_lf c g₀Sq : ℝ}
    (hΛ : 0 < Λ_lat) (hm_IR : 0 < m_IR) (hL_max : 0 < L_max)
    (hCp : 0 ≤ C_pert) (hClf : 0 ≤ C_lf) (hc : 0 < c) (hg : 0 < g₀Sq)
    (h0_le : balabanErr C_pert C_lf c b0_SU2 g₀Sq 0 ≤ 1 / 2)
    (β m_lat : ℕ → ℝ) (hβ_pos : ∀ k : ℕ, 0 < β k) (hβ_lim : Tendsto β atTop atTop)
    (n : ℕ → ℕ)
    (m_tower ε : ℕ → ℕ → ℝ)
    (hL : ∀ k : ℕ, (2 : ℝ) ^ (n k) * latSpacing2Loop Λ_lat (β k) ≤ L_max)
    (hUV : ∀ k : ℕ, m_tower k 0 = m_lat k)
    (hIR : ∀ k : ℕ, m_IR ≤ m_tower k (n k))
    (hε_nn : ∀ k j : ℕ, 0 ≤ ε k j)
    (hε_le : ∀ k j : ℕ, ε k j ≤ balabanErr C_pert C_lf c b0_SU2 g₀Sq j)
    (hstep : ∀ k : ℕ, ∀ j < n k, (1 - ε k j) * m_tower k (j + 1) ≤ 2 * m_tower k j)
    (G : ℕ → LatticeGraph)
    (μ : ∀ k : ℕ, Measure (GaugeCfg (G k)))
    [∀ k, IsProbabilityMeasure (μ k)]
    (osLoops : ∀ k : ℕ, ι → ι → List (List (OrientedEdge (G k))))
    (hK_RP : ∀ k : ℕ, IsOSKernelRP (fun i j => wilsonLoopSchwinger (G k) (μ k) (osLoops k i j)))
    (corrA corrB : ∀ k : ℕ, τ → List (List (OrientedEdge (G k))))
    {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ k : ℕ, ∀ p : τ,
      |wilsonLoopConnectedTwoPoint (G k) (μ k) (corrA k p) (corrB k p)| ≤
        C * Real.exp (-m_lat k * (t_val p / latSpacing2Loop Λ_lat (β k))))
    (L4 L12 L34 L13 L24 L14 L23 : ∀ k : ℕ, List (List (OrientedEdge (G k))))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hU_lower : ∃ k₁ : ℕ, ∀ k ≥ k₁,
      c₀ ≤ |ursell4R
        (wilsonLoopSchwinger (G k) (μ k) (L4 k))
        (wilsonLoopSchwinger (G k) (μ k) (L12 k))
        (wilsonLoopSchwinger (G k) (μ k) (L34 k))
        (wilsonLoopSchwinger (G k) (μ k) (L13 k))
        (wilsonLoopSchwinger (G k) (μ k) (L24 k))
        (wilsonLoopSchwinger (G k) (μ k) (L14 k))
        (wilsonLoopSchwinger (G k) (μ k) (L23 k))|) :
    let M_phys :=
      (m_IR * Real.exp (-2 * ∑' j, balabanErr C_pert C_lf c b0_SU2 g₀Sq j)) / L_max
    0 < M_phys ∧
    ∃ (φ : ℕ → ℕ)
      (K_inf : ι → ι → ℝ)
      (G_inf : τ → ℝ)
      (S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf : ℝ),
      StrictMono φ ∧
      Tendsto (fun k => latSpacing2Loop Λ_lat (β (φ k))) atTop (𝓝 0) ∧
      (∀ i j : ι,
        Tendsto (fun k => wilsonLoopSchwinger (G (φ k)) (μ (φ k)) (osLoops (φ k) i j))
          atTop (𝓝 (K_inf i j))) ∧
      (∀ i j : ι, |K_inf i j| ≤ 1) ∧
      IsOSKernelRP K_inf ∧
      (∀ p : τ,
        Tendsto (fun k =>
          wilsonLoopConnectedTwoPoint (G (φ k)) (μ (φ k)) (corrA (φ k) p) (corrB (φ k) p))
          atTop (𝓝 (G_inf p))) ∧
      (∀ p : τ, |G_inf p| ≤ 2) ∧
      (∀ p : τ, |G_inf p| ≤ C * Real.exp (-M_phys * t_val p)) ∧
      Tendsto
        (fun k => ursell4R
          (wilsonLoopSchwinger (G (φ k)) (μ (φ k)) (L4 (φ k)))
          (wilsonLoopSchwinger (G (φ k)) (μ (φ k)) (L12 (φ k)))
          (wilsonLoopSchwinger (G (φ k)) (μ (φ k)) (L34 (φ k)))
          (wilsonLoopSchwinger (G (φ k)) (μ (φ k)) (L13 (φ k)))
          (wilsonLoopSchwinger (G (φ k)) (μ (φ k)) (L24 (φ k)))
          (wilsonLoopSchwinger (G (φ k)) (μ (φ k)) (L14 (φ k)))
          (wilsonLoopSchwinger (G (φ k)) (μ (φ k)) (L23 (φ k))))
        atTop (𝓝 (ursell4R S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf)) ∧
      c₀ ≤ |ursell4R S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf| ∧
      ursell4R S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf ≠ 0 := by
  dsimp only
  have hfloor :=
    ir_matching_balaban_implies_continuum_mass_gap_floor
      hm_IR hL_max hCp hClf hc hg h0_le β m_lat n m_tower ε
      hL hUV hIR hε_nn hε_le hstep
  refine ⟨hfloor.1, ?_⟩
  exact wilson_loop_continuum_os_and_mass_gap_unconditional_os0
    t_val ht_nn
    (fun k => latSpacing2Loop Λ_lat (β k)) m_lat
    (fun k => latSpacing2Loop_pos hΛ (hβ_pos k))
    (latSpacing2Loop_comp_tendsto_zero hΛ hβ_lim)
    G μ osLoops hK_RP corrA corrB hC
    ⟨0, fun k _ => hfloor.2 k⟩
    hdecay L4 L12 L34 L13 L24 L14 L23 hc₀ hU_lower

/-- **4D `SU(2)` Dobrushin IR-Matching Specialization:**
    Instantiates `su2_2loop_ir_matching_continuum_os_and_mass_gap` with the proved
    4D `SU(2)` Wilson Dobrushin lattice mass gap `m_IR := wilson4DLatticeMass β_IR > 0`
    at any IR matching coupling `0 < |β_IR| < (1 / 4) * log (18 / 17)`, discharging
    positivity of the IR mass gap directly from `wilson4DLatticeMass_pos`. -/
theorem su2_dobrushin_ir_matching_continuum_os_and_mass_gap
    {ι τ : Type*} [Countable ι] [Countable τ]
    (t_val : τ → ℝ) (ht_nn : ∀ p : τ, 0 ≤ t_val p)
    {β_IR Λ_lat L_max C_pert C_lf c g₀Sq : ℝ}
    (hβ_IR_ne : β_IR ≠ 0) (hβ_IR_lt : |β_IR| < wilson4DDobrushinThreshold)
    (hΛ : 0 < Λ_lat) (hL_max : 0 < L_max)
    (hCp : 0 ≤ C_pert) (hClf : 0 ≤ C_lf) (hc : 0 < c) (hg : 0 < g₀Sq)
    (h0_le : balabanErr C_pert C_lf c b0_SU2 g₀Sq 0 ≤ 1 / 2)
    (β m_lat : ℕ → ℝ) (hβ_pos : ∀ k : ℕ, 0 < β k) (hβ_lim : Tendsto β atTop atTop)
    (n : ℕ → ℕ)
    (m_tower ε : ℕ → ℕ → ℝ)
    (hL : ∀ k : ℕ, (2 : ℝ) ^ (n k) * latSpacing2Loop Λ_lat (β k) ≤ L_max)
    (hUV : ∀ k : ℕ, m_tower k 0 = m_lat k)
    (hIR : ∀ k : ℕ, wilson4DLatticeMass β_IR ≤ m_tower k (n k))
    (hε_nn : ∀ k j : ℕ, 0 ≤ ε k j)
    (hε_le : ∀ k j : ℕ, ε k j ≤ balabanErr C_pert C_lf c b0_SU2 g₀Sq j)
    (hstep : ∀ k : ℕ, ∀ j < n k, (1 - ε k j) * m_tower k (j + 1) ≤ 2 * m_tower k j)
    (G : ℕ → LatticeGraph)
    (μ : ∀ k : ℕ, Measure (GaugeCfg (G k)))
    [∀ k, IsProbabilityMeasure (μ k)]
    (osLoops : ∀ k : ℕ, ι → ι → List (List (OrientedEdge (G k))))
    (hK_RP : ∀ k : ℕ, IsOSKernelRP (fun i j => wilsonLoopSchwinger (G k) (μ k) (osLoops k i j)))
    (corrA corrB : ∀ k : ℕ, τ → List (List (OrientedEdge (G k))))
    {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ k : ℕ, ∀ p : τ,
      |wilsonLoopConnectedTwoPoint (G k) (μ k) (corrA k p) (corrB k p)| ≤
        C * Real.exp (-m_lat k * (t_val p / latSpacing2Loop Λ_lat (β k))))
    (L4 L12 L34 L13 L24 L14 L23 : ∀ k : ℕ, List (List (OrientedEdge (G k))))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hU_lower : ∃ k₁ : ℕ, ∀ k ≥ k₁,
      c₀ ≤ |ursell4R
        (wilsonLoopSchwinger (G k) (μ k) (L4 k))
        (wilsonLoopSchwinger (G k) (μ k) (L12 k))
        (wilsonLoopSchwinger (G k) (μ k) (L34 k))
        (wilsonLoopSchwinger (G k) (μ k) (L13 k))
        (wilsonLoopSchwinger (G k) (μ k) (L24 k))
        (wilsonLoopSchwinger (G k) (μ k) (L14 k))
        (wilsonLoopSchwinger (G k) (μ k) (L23 k))|) :
    let M_phys :=
      (wilson4DLatticeMass β_IR *
        Real.exp (-2 * ∑' j, balabanErr C_pert C_lf c b0_SU2 g₀Sq j)) / L_max
    0 < M_phys ∧
    ∃ (φ : ℕ → ℕ)
      (K_inf : ι → ι → ℝ)
      (G_inf : τ → ℝ)
      (S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf : ℝ),
      StrictMono φ ∧
      Tendsto (fun k => latSpacing2Loop Λ_lat (β (φ k))) atTop (𝓝 0) ∧
      (∀ i j : ι,
        Tendsto (fun k => wilsonLoopSchwinger (G (φ k)) (μ (φ k)) (osLoops (φ k) i j))
          atTop (𝓝 (K_inf i j))) ∧
      (∀ i j : ι, |K_inf i j| ≤ 1) ∧
      IsOSKernelRP K_inf ∧
      (∀ p : τ,
        Tendsto (fun k =>
          wilsonLoopConnectedTwoPoint (G (φ k)) (μ (φ k)) (corrA (φ k) p) (corrB (φ k) p))
          atTop (𝓝 (G_inf p))) ∧
      (∀ p : τ, |G_inf p| ≤ 2) ∧
      (∀ p : τ, |G_inf p| ≤ C * Real.exp (-M_phys * t_val p)) ∧
      Tendsto
        (fun k => ursell4R
          (wilsonLoopSchwinger (G (φ k)) (μ (φ k)) (L4 (φ k)))
          (wilsonLoopSchwinger (G (φ k)) (μ (φ k)) (L12 (φ k)))
          (wilsonLoopSchwinger (G (φ k)) (μ (φ k)) (L34 (φ k)))
          (wilsonLoopSchwinger (G (φ k)) (μ (φ k)) (L13 (φ k)))
          (wilsonLoopSchwinger (G (φ k)) (μ (φ k)) (L24 (φ k)))
          (wilsonLoopSchwinger (G (φ k)) (μ (φ k)) (L14 (φ k)))
          (wilsonLoopSchwinger (G (φ k)) (μ (φ k)) (L23 (φ k))))
        atTop (𝓝 (ursell4R S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf)) ∧
      c₀ ≤ |ursell4R S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf| ∧
      ursell4R S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf ≠ 0 :=
  su2_2loop_ir_matching_continuum_os_and_mass_gap
    t_val ht_nn hΛ (wilson4DLatticeMass_pos hβ_IR_ne hβ_IR_lt) hL_max
    hCp hClf hc hg h0_le β m_lat hβ_pos hβ_lim n m_tower ε
    hL hUV hIR hε_nn hε_le hstep G μ osLoops hK_RP corrA corrB hC hdecay
    L4 L12 L34 L13 L24 L14 L23 hc₀ hU_lower

end EndToEndContinuumPlugIn

end MathIR.YM.SU2AsymptoticFreedomMassScaling

-- ============================================================================
-- Kernel Axiom Audit (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms MathIR.YM.SU2AsymptoticFreedomMassScaling.b0_SU2_pos
#print axioms MathIR.YM.SU2AsymptoticFreedomMassScaling.b1_SU2_pos
#print axioms MathIR.YM.SU2AsymptoticFreedomMassScaling.b0_SU2_eq_ymBeta0_two
#print axioms MathIR.YM.SU2AsymptoticFreedomMassScaling.twoLoopExponent_eq
#print axioms MathIR.YM.SU2AsymptoticFreedomMassScaling.latSpacing2Loop_pos
#print axioms MathIR.YM.SU2AsymptoticFreedomMassScaling.latSpacing2Loop_ratio_le
#print axioms MathIR.YM.SU2AsymptoticFreedomMassScaling.latSpacing2Loop_tendsto_zero
#print axioms MathIR.YM.SU2AsymptoticFreedomMassScaling.dyadic_rg_backward_mass_transport
#print axioms MathIR.YM.SU2AsymptoticFreedomMassScaling.dyadic_rg_backward_mass_transport_balaban
#print axioms MathIR.YM.SU2AsymptoticFreedomMassScaling.ir_matching_implies_continuum_mass_gap_floor
#print axioms MathIR.YM.SU2AsymptoticFreedomMassScaling.ir_matching_balaban_implies_continuum_mass_gap_floor
#print axioms MathIR.YM.SU2AsymptoticFreedomMassScaling.su2_2loop_ir_matching_continuum_os_and_mass_gap
#print axioms MathIR.YM.SU2AsymptoticFreedomMassScaling.su2_dobrushin_ir_matching_continuum_os_and_mass_gap
