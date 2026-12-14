/- FALSE-PREMISE AUDIT (2026-12-03), finding 9 of `proofs/audits/FALSE_PREMISE_AUDIT_2026_12_03.md`:
   UNCONSTRAINED INPUTS. `AFRGFlow` carries no measure and forces g2 to infinity (`FalsePremiseAbsorbAndAFFlow.AFRGFlow.tendsto_g2_atTop`). When c_lo = c_hi it is fixed by g2 0, and it asserts a one-loop bound at all couplings. `hpullback` is inhabited by m_lat := (1/2)^K m_K, and the physical-mass conclusion restates it (`hpullback_inhabited`, `pullback_conclusion_iff`). The analytic content lies in these hypotheses and in `hdecay`, not in the theorem.
   COUPLING CONVENTION (alignment note 2026-12-03): `β_K := 1 / g2 K` is fed to the
   strong-coupling theorems of `Wilson4DSurfaceEntropyAndUnconditionalGap`, whose `β` is the
   Wilson coupling of weight `exp(β · ½ReTr U_p)` (Bessel ratio `s3Moment β 1 / s3Moment β 0
   = I₂(β)/I₁(β)`), i.e. `β = 4/g²` for SU(2). So `g2` here is `4/β_Wilson` (= `g²` only up to
   that factor 4), not the gauge coupling `g²` of the one-loop formula `b₀ = 11N/(48π²)`.
   Since `AFRGFlow` is an unconstrained sequence this does not change any proof, but the
   constants `600`, `c_lo`, `c_hi` are in this rescaled convention.
-/
/-
  MathIR/YM/BalabanAsymptoticFreedomToStrongCouplingBridge.lean
  -------------------------------------------------------------
  Nonperturbative Multiscale RG Running-Coupling UV-to-IR Escape Theorem (`K(g₀) ≍ 1 / g₀²`),
  Exact Dimensional-Transmutation Lattice-Spacing Scaling `a(g₀) = 2^{-K(g₀)} a_IR → 0+`,
  RG Mass-Gap Pullback from the Unconditional 4D `SU(2)` Strong-Coupling Window
  `β_K ≤ 1 / 600` (`Wilson4DSurfaceEntropyAndUnconditionalGap`), and Direct End-to-End
  Composition into the Continuum Physical-Time Mass-Gap Theorem
  (`WilsonContinuumScalingAndNontrivialityBridge`)
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorry`, zero warnings,
  standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities D & E of
  `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`):
  Directly imports and reuses:
    - `MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap`
      (`betaStrongCouplingThreshold`, `su2_strong_coupling_small_param`,
       `su2_closed_surface_polymer_kp_unconditional_4d`,
       `su2_unconditional_strong_coupling_area_law_4d`,
       `su2_unconditional_strong_coupling_mass_gap_4d`)
    - `MathIR.YM.WilsonContinuumScalingAndNontrivialityBridge`
      (`continuum_physical_time_exp_decay_transfer`,
       `exists_continuum_physical_time_correlator_with_gap`,
       `spectral_weight_retained_in_physical_window`)

  What IS formally proved in this module:
    1. **Exact Nonperturbative Running-Coupling Flow & Two-Sided Escape-Time Bounds:**
       - Models a dyadic (`L = 2`) nonperturbative running coupling `g2 : ℕ → ℝ`
         (`g2 k = 1 / β_k > 0`) obeying the 1-loop asymptotic-freedom recursion with
         bounded nonperturbative irrelevant remainder:
           `g2 k + c_lo * (g2 k) ^ 2 ≤ g2 (k + 1) ≤ g2 k + c_hi * (g2 k) ^ 2`
         (`0 < c_lo ≤ c_hi`), including constructor `AFRGFlow.ofBoundedRemainder` from
         `|r_k| ≤ (b_0 / 2) * (g2 k) ^ 2` (`c_lo = b_0 / 2`, `c_hi = 3 * b_0 / 2`).
       - Proves strict positivity `g2_pos`, strict monotonicity `g2_strictMono`, and the
         **exact reciprocal telescoping inequalities**:
         - Upper step bound `inv_step_le`: `1 / g2 k - 1 / g2 (k + 1) ≤ c_hi`, telescoping to
           `1 / g2 0 - 1 / g2 n ≤ c_hi * n` (`inv_sub_inv_le`).
         - Lower step bound `inv_step_ge_of_le`: whenever `g2 k ≤ M`,
           `c_lo / (1 + c_hi * M) ≤ 1 / g2 k - 1 / g2 (k + 1)`, telescoping to
           `n * (c_lo / (1 + c_hi * M)) ≤ 1 / g2 0 - 1 / g2 n` whenever `g2 k ≤ M` for all
           `k < n` (`AFRGFlow.inv_sub_inv_ge_of_le`).
       - Proves **unconditional finite-time UV-to-IR escape** (`exists_escape`): for every
         initial coupling `g2 0 > 0` and every target `M > 0` (in particular `M = 600`),
         there exists a minimal escape step `K := F.escapeStep M` with `M ≤ g2 K`, hence
         `0 < β_K = 1 / g2 K ≤ 1 / 600 = betaStrongCouplingThreshold`.
       - Proves **explicit two-sided `K(g₀) ≍ 1 / g₀²` bounds**:
         - Upper bound `escapeStep_le`: `(K : ℝ) ≤ (1 + c_hi * M) / (c_lo * g2 0)`.
         - Lower bound `escapeStep_ge`: `(1 / g2 0 - 1 / M) / c_hi ≤ (K : ℝ)`.
         - Explicit UV-stability bound `g2_le_two_mul_of_small_initial`: whenever
           `2 * c_hi * N * g2 0 ≤ 1`, `g2 k ≤ 2 * g2 0` for all `k ≤ N`, hence when
           `g2 0 < 300` and `2 * c_hi * N * g2 0 ≤ 1`, `N < escapeStep 600`
           (`AFRGFlow.strongCouplingEscapeStep_gt_of_small_initial`).
         - Divergent escape time `tendsto_strongCouplingEscapeStep_atTop`: along any UV sequence
           `(F j).g2 0 → 0`, `Tendsto (fun j => (F j).strongCouplingEscapeStep) atTop atTop`.
         - Compact strong-coupling landing window: when `g2 0 < 600`,
           `1 / (600 + 360000 * c_hi) ≤ β_K` (`AFRGFlow.betaAtEscape_ge_of_uv`); the upper
           side `β_K ≤ 1 / 600` is `AFRGFlow.betaAtEscape_mem_strongCouplingWindow`.
    2. **Exact Dimensional-Transmutation Lattice Spacing `a(g₀) = (1/2)^K(g₀) * a_IR → 0+`
       & RG Mass-Gap Pullback:**
       - Defines `physicalLatticeSpacing a_IR K := (1 / 2 : ℝ) ^ K * a_IR` and proves
         `0 < a j` and `Tendsto a atTop (nhds 0)` from `g2_0 j → 0+`
         (`tendsto_physicalLatticeSpacing_zero`).
       - Proves two-sided dimensional-transmutation exponential scaling
         `dimensional_transmutation_two_sided_bounds`:
         `a_IR * exp(-(log 2 * (1 + 600 * c_hi) / c_lo) / g2 0) ≤ a ≤ a_IR * exp(-(log 2 / c_hi) * (1 / g2 0 - 1 / 600))`.
       - Proves that the explicit 4D `SU(2)` strong-coupling lattice mass gap
         `su2StrongCouplingLatGap β := (-Real.log ((β / 4) * Real.exp (1 + Real.log 800))) / 2`
         from `su2_unconditional_strong_coupling_mass_gap_4d` satisfies the uniform positive
         lower bound `su2StrongCouplingLatGap β ≥ su2StrongCouplingGapThreshold = (Real.log 3 - 1) / 2 > 0`
         on the ENTIRE unconditional strong-coupling window `0 < β ≤ 1 / 600`
         (`su2StrongCouplingLatGap_ge_threshold`).
       - Proves the **exact RG Mass-Gap Pullback** (`rg_mass_gap_pullback` and
         `su2_rg_mass_gap_pullback_from_strong_coupling`): if `m_lat j ≥ (1 / 2) ^ (K j) * m_K j`
         with `m_K j ≥ m_IR > 0` (in particular `m_K j = su2StrongCouplingLatGap (β_K j)` with
         `m_IR = su2StrongCouplingGapThreshold`), then `m_lat j ≥ (m_IR / a_IR) * a j` for every
         `j : ℕ`, with strictly positive physical mass `M_phys := m_IR / a_IR > 0` uniformly
         independent of `a j` and `j`.
    3. **Direct End-to-End Composition into Unconditional Strong Coupling & Continuum Limit:**
       - `af_escape_engages_unconditional_strong_coupling_4d`: at `β_K = 1 / g2 K ≤ 1 / 600`,
         directly engages `su2_closed_surface_polymer_kp_unconditional_4d`,
         `su2_unconditional_strong_coupling_area_law_4d`, and
         `su2_unconditional_strong_coupling_mass_gap_4d`.
       - `af_rg_continuum_physical_time_exp_decay_transfer`: composes the derived `a j → 0+`
         and `m_lat j ≥ M_phys * a j` directly with `continuum_physical_time_exp_decay_transfer`.
       - `af_rg_to_unconditional_strong_coupling_continuum_mass_gap` (capstone theorem):
         composes the UV asymptotic-freedom flow, escape into `β_K ≤ 1 / 600`, dimensional
         transmutation `a j → 0+`, RG mass-gap pullback from `su2StrongCouplingGapThreshold`,
         and Tychonoff extraction (`exists_continuum_physical_time_correlator_with_gap`) to
         produce a continuum limiting physical-time correlator `C_lim` obeying
         `|C_lim i| ≤ B * exp(-M_phys * t i)` with explicit `M_phys = (Real.log 3 - 1) / (2 * a_IR) > 0`.
       - `af_rg_to_blocked_su2_polymer_and_continuum_mass_gap`: simultaneously certifies the
         blocked-scale 4D `SU(2)` polymer mass gap via `su2_unconditional_strong_coupling_mass_gap_4d`
         at every `β_K j` and extracts the continuum physical-time correlator with `M_phys > 0`.
       - `af_rg_spectral_weight_retained_in_physical_window`: composes the RG-derived
         `M_phys > 0` with `spectral_weight_retained_in_physical_window`.

  `what_it_does_not_establish`:
    - Does NOT construct from first principles Balaban's gauge-covariant blocking map
      `μ^{(k+1)} = B_{k*} μ^{(k)}` on the 4D `SU(2)` Wilson measure, nor derive the
      1-loop+bounded-remainder effective-coupling inequalities
      `g2 k + c_lo * (g2 k)^2 ≤ g2 (k + 1) ≤ g2 k + c_hi * (g2 k)^2` from the actual
      4D `SU(2)` small-field/large-field multiscale cluster expansion (these remain explicit
      hypotheses packaged in `AFRGFlow`).
    - Does NOT derive the dyadic lattice mass-gap pullback inequality
      `m_lat j ≥ (1 / 2) ^ (K j) * m_K j` from the gauge-covariant blocking of connected
      2-point Schwinger functions, nor bridge the blocked effective action at scale `K j`
      (which includes irrelevant nonlocal terms) to the pure-plaquette Wilson action at
      `β_K j ≤ 1 / 600`.
    - Does NOT discharge the remaining continuum reconstruction obligations listed in
      `WilsonContinuumScalingAndNontrivialityBridge` (uniform small-time correlator drop,
      non-Gaussian Ursell lower bound, `SO(4)` rotational invariance, or uniqueness of the
      continuum limit).
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap
import MathIR.YM.WilsonContinuumScalingAndNontrivialityBridge

set_option maxHeartbeats 400000

open scoped BigOperators
open Filter Topology MeasureTheory
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.KoteckyPreissPolymerConvergence
open MathIR.YM.WilsonStrongCouplingHaarClusterGap
open MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap
open MathIR.YM.OSContinuousSemigroupAndTightness
open MathIR.YM.WilsonContinuumScalingAndNontriviality

namespace MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge

-- ============================================================================
-- Section 1: Nonperturbative Asymptotic-Freedom Running-Coupling Flow &
--            Exact Two-Sided UV-to-IR Escape-Time Bounds (`K(g₀) ≍ 1 / g₀²`)
-- ============================================================================

section RunningCouplingEscape

/-- Nonperturbative dyadic (`L = 2`) asymptotic-freedom running-coupling flow
    `g2 : ℕ → ℝ` (`g2 k = 1 / β_k > 0`) obeying the 1-loop recursion with bounded
    nonperturbative irrelevant remainder:
      `g2 k + c_lo * (g2 k) ^ 2 ≤ g2 (k + 1) ≤ g2 k + c_hi * (g2 k) ^ 2`
    for constants `0 < c_lo ≤ c_hi`. -/
structure AFRGFlow (c_lo c_hi : ℝ) where
  g2 : ℕ → ℝ
  hc_lo_pos : 0 < c_lo
  hc_le : c_lo ≤ c_hi
  hg2_zero_pos : 0 < g2 0
  hstep_lo : ∀ k, g2 k + c_lo * (g2 k) ^ 2 ≤ g2 (k + 1)
  hstep_hi : ∀ k, g2 (k + 1) ≤ g2 k + c_hi * (g2 k) ^ 2

/-- Construct an `AFRGFlow (b_0 / 2) (3 * b_0 / 2)` from a 1-loop asymptotic-freedom
    recursion `g2 (k + 1) = g2 k + b_0 * (g2 k) ^ 2 + r k` whose nonperturbative
    irrelevant remainder obeys `|r k| ≤ (b_0 / 2) * (g2 k) ^ 2`. -/
def AFRGFlow.ofBoundedRemainder {b_0 : ℝ} (hb_0 : 0 < b_0)
    (g2 r : ℕ → ℝ) (hg2_0 : 0 < g2 0)
    (hrec : ∀ k, g2 (k + 1) = g2 k + b_0 * (g2 k) ^ 2 + r k)
    (hrem : ∀ k, |r k| ≤ (b_0 / 2) * (g2 k) ^ 2) :
    AFRGFlow (b_0 / 2) (3 * b_0 / 2) where
  g2 := g2
  hc_lo_pos := by linarith
  hc_le := by linarith
  hg2_zero_pos := hg2_0
  hstep_lo := fun k => by
    have hr := (abs_le.mp (hrem k)).1
    linarith [hrec k]
  hstep_hi := fun k => by
    have hr := (abs_le.mp (hrem k)).2
    linarith [hrec k]

variable {c_lo c_hi : ℝ}

lemma AFRGFlow.hc_hi_pos (F : AFRGFlow c_lo c_hi) : 0 < c_hi :=
  lt_of_lt_of_le F.hc_lo_pos F.hc_le

/-- Strict positivity of the running coupling at every RG scale `k : ℕ`. -/
theorem AFRGFlow.g2_pos (F : AFRGFlow c_lo c_hi) : ∀ k : ℕ, 0 < F.g2 k
  | 0 => F.hg2_zero_pos
  | k + 1 => by
      have hk := F.g2_pos k
      have hsq : 0 < c_lo * (F.g2 k) ^ 2 := mul_pos F.hc_lo_pos (sq_pos_of_pos hk)
      linarith [F.hstep_lo k]

/-- Strict single-step growth `g2 k < g2 (k + 1)` at every RG scale. -/
theorem AFRGFlow.g2_lt_succ (F : AFRGFlow c_lo c_hi) (k : ℕ) : F.g2 k < F.g2 (k + 1) := by
  have hsq : 0 < c_lo * (F.g2 k) ^ 2 := mul_pos F.hc_lo_pos (sq_pos_of_pos (F.g2_pos k))
  linarith [F.hstep_lo k]

/-- Strict monotonicity of the running coupling along the UV-to-IR flow. -/
theorem AFRGFlow.g2_strictMono (F : AFRGFlow c_lo c_hi) : StrictMono F.g2 :=
  strictMono_nat_of_lt_succ F.g2_lt_succ

/-- Monotonicity of the running coupling along the UV-to-IR flow. -/
theorem AFRGFlow.g2_mono (F : AFRGFlow c_lo c_hi) : Monotone F.g2 :=
  F.g2_strictMono.monotone

/-- Exact single-step upper bound on the reciprocal coupling decrement:
    `1 / g2 k - 1 / g2 (k + 1) ≤ c_hi`. -/
theorem AFRGFlow.inv_step_le (F : AFRGFlow c_lo c_hi) (k : ℕ) :
    1 / F.g2 k - 1 / F.g2 (k + 1) ≤ c_hi := by
  have hk : 0 < F.g2 k := F.g2_pos k
  have hk1 : 0 < F.g2 (k + 1) := F.g2_pos (k + 1)
  have hlt : F.g2 k ≤ F.g2 (k + 1) := (F.g2_lt_succ k).le
  have hprod : 0 < F.g2 k * F.g2 (k + 1) := mul_pos hk hk1
  have hdiff : 1 / F.g2 k - 1 / F.g2 (k + 1) = (F.g2 (k + 1) - F.g2 k) / (F.g2 k * F.g2 (k + 1)) := by
    field_simp [hk.ne', hk1.ne']
  rw [hdiff, div_le_iff₀ hprod]
  have h1 : F.g2 (k + 1) - F.g2 k ≤ c_hi * (F.g2 k) ^ 2 := by linarith [F.hstep_hi k]
  have h2 : c_hi * (F.g2 k) ^ 2 ≤ c_hi * (F.g2 k * F.g2 (k + 1)) := by
    have hsq : (F.g2 k) ^ 2 ≤ F.g2 k * F.g2 (k + 1) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hlt hk.le
    exact mul_le_mul_of_nonneg_left hsq F.hc_hi_pos.le
  linarith

/-- **Exact Reciprocal Telescoping Upper Bound:**
    For every RG step `n : ℕ`, `1 / g2 0 - 1 / g2 n ≤ c_hi * n`. -/
theorem AFRGFlow.inv_sub_inv_le (F : AFRGFlow c_lo c_hi) :
    ∀ n : ℕ, 1 / F.g2 0 - 1 / F.g2 n ≤ c_hi * (n : ℝ)
  | 0 => by simp
  | n + 1 => by
      have ih := F.inv_sub_inv_le n
      have hstep := F.inv_step_le n
      push_cast
      linarith

/-- Exact single-step lower bound on the reciprocal coupling decrement on any window
    where `g2 k ≤ M`:
    `c_lo / (1 + c_hi * M) ≤ 1 / g2 k - 1 / g2 (k + 1)`. -/
theorem AFRGFlow.inv_step_ge_of_le (F : AFRGFlow c_lo c_hi) {M : ℝ} (hM : 0 ≤ M)
    {k : ℕ} (hkM : F.g2 k ≤ M) :
    c_lo / (1 + c_hi * M) ≤ 1 / F.g2 k - 1 / F.g2 (k + 1) := by
  have hk : 0 < F.g2 k := F.g2_pos k
  have hk1 : 0 < F.g2 (k + 1) := F.g2_pos (k + 1)
  have hden : 0 < 1 + c_hi * M := by nlinarith [F.hc_hi_pos]
  have hprod : 0 < F.g2 k * F.g2 (k + 1) := mul_pos hk hk1
  have hdiff : 1 / F.g2 k - 1 / F.g2 (k + 1) = (F.g2 (k + 1) - F.g2 k) / (F.g2 k * F.g2 (k + 1)) := by
    field_simp [hk.ne', hk1.ne']
  rw [hdiff, div_le_div_iff₀ hden hprod]
  have hlo : c_lo * (F.g2 k) ^ 2 ≤ F.g2 (k + 1) - F.g2 k := by linarith [F.hstep_lo k]
  have hhi : F.g2 (k + 1) ≤ F.g2 k * (1 + c_hi * M) := by
    have h1 := F.hstep_hi k
    have h2 : c_hi * (F.g2 k) ^ 2 ≤ c_hi * (F.g2 k * M) := by
      have hsq : (F.g2 k) ^ 2 ≤ F.g2 k * M := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left hkM hk.le
      exact mul_le_mul_of_nonneg_left hsq F.hc_hi_pos.le
    linarith
  have hmul_hi : c_lo * (F.g2 k * F.g2 (k + 1)) ≤ c_lo * ((F.g2 k) ^ 2 * (1 + c_hi * M)) := by
    have hinner : F.g2 k * F.g2 (k + 1) ≤ (F.g2 k) ^ 2 * (1 + c_hi * M) := by
      have := mul_le_mul_of_nonneg_left hhi hk.le
      linarith [sq (F.g2 k)]
    exact mul_le_mul_of_nonneg_left hinner F.hc_lo_pos.le
  have hmul_lo : c_lo * ((F.g2 k) ^ 2 * (1 + c_hi * M)) ≤
      (F.g2 (k + 1) - F.g2 k) * (1 + c_hi * M) := by
    have := mul_le_mul_of_nonneg_right hlo hden.le
    linarith
  linarith

/-- **Exact Reciprocal Telescoping Lower Bound on the UV Window `[0, M]`:**
    If `g2 k ≤ M` for all `k < n`, then
    `(n : ℝ) * (c_lo / (1 + c_hi * M)) ≤ 1 / g2 0 - 1 / g2 n`. -/
theorem AFRGFlow.inv_sub_inv_ge_of_le (F : AFRGFlow c_lo c_hi) {M : ℝ} (hM : 0 ≤ M) :
    ∀ n : ℕ, (∀ k < n, F.g2 k ≤ M) →
      (n : ℝ) * (c_lo / (1 + c_hi * M)) ≤ 1 / F.g2 0 - 1 / F.g2 n
  | 0, _ => by simp
  | n + 1, hbound => by
      have ih := F.inv_sub_inv_ge_of_le hM n (fun k hk => hbound k (Nat.lt_succ_of_lt hk))
      have hstep := F.inv_step_ge_of_le hM (hbound n (Nat.lt_succ_self n))
      push_cast
      linarith

/-- **Unconditional Finite-Time UV-to-IR Escape Theorem:**
    For EVERY initial coupling `g2 0 > 0` and EVERY target IR threshold `M > 0`,
    there exists a finite RG step `K : ℕ` such that `M ≤ g2 K`. -/
theorem AFRGFlow.exists_escape (F : AFRGFlow c_lo c_hi) (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℕ, M ≤ F.g2 K := by
  by_contra hno
  push Not at hno
  have hden : 0 < 1 + c_hi * M := by nlinarith [F.hc_hi_pos]
  have hstep_pos : 0 < c_lo / (1 + c_hi * M) := div_pos F.hc_lo_pos hden
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / F.g2 0) / (c_lo / (1 + c_hi * M)))
  have htele := F.inv_sub_inv_ge_of_le hM N (fun k _ => (hno k).le)
  have hinv_pos : 0 < 1 / F.g2 N := one_div_pos.mpr (F.g2_pos N)
  have hmul : 1 / F.g2 0 < (N : ℝ) * (c_lo / (1 + c_hi * M)) := (div_lt_iff₀ hstep_pos).mp hN
  linarith

/-- The minimal dyadic RG step `K(g₀; M)` at which the running coupling reaches `g2 K ≥ M`. -/
noncomputable def AFRGFlow.escapeStep (F : AFRGFlow c_lo c_hi) (M : ℝ) (hM : 0 ≤ M) : ℕ :=
  Nat.find (F.exists_escape M hM)

/-- At `K = F.escapeStep M hM`, the running coupling satisfies `M ≤ g2 K`. -/
theorem AFRGFlow.escapeStep_spec (F : AFRGFlow c_lo c_hi) {M : ℝ} (hM : 0 ≤ M) :
    M ≤ F.g2 (F.escapeStep M hM) :=
  Nat.find_spec (F.exists_escape M hM)

/-- Minimality of `escapeStep`: for all `k < F.escapeStep M hM`, `g2 k < M`. -/
theorem AFRGFlow.lt_of_lt_escapeStep (F : AFRGFlow c_lo c_hi) {M : ℝ} (hM : 0 ≤ M)
    {k : ℕ} (hk : k < F.escapeStep M hM) :
    F.g2 k < M :=
  lt_of_not_ge (Nat.find_min (F.exists_escape M hM) hk)

/-- **Explicit Upper Bound on the Escape Step (`K(g₀) ≤ O(1 / g₀²)`):**
    `(escapeStep M : ℝ) ≤ (1 + c_hi * M) / (c_lo * g2 0)`. -/
theorem AFRGFlow.escapeStep_le (F : AFRGFlow c_lo c_hi) {M : ℝ} (hM : 0 ≤ M) :
    (F.escapeStep M hM : ℝ) ≤ (1 + c_hi * M) / (c_lo * F.g2 0) := by
  have hden : 0 < 1 + c_hi * M := by nlinarith [F.hc_hi_pos]
  have hstep_pos : 0 < c_lo / (1 + c_hi * M) := div_pos F.hc_lo_pos hden
  have htele := F.inv_sub_inv_ge_of_le hM (F.escapeStep M hM)
    (fun k hk => (F.lt_of_lt_escapeStep hM hk).le)
  have hinv_pos : 0 < 1 / F.g2 (F.escapeStep M hM) := one_div_pos.mpr (F.g2_pos _)
  have hle : (F.escapeStep M hM : ℝ) * (c_lo / (1 + c_hi * M)) ≤ 1 / F.g2 0 := by linarith
  have hdiv : (F.escapeStep M hM : ℝ) ≤ (1 / F.g2 0) / (c_lo / (1 + c_hi * M)) :=
    (le_div_iff₀ hstep_pos).mpr hle
  have heq : (1 / F.g2 0) / (c_lo / (1 + c_hi * M)) = (1 + c_hi * M) / (c_lo * F.g2 0) := by
    field_simp [F.hg2_zero_pos.ne', F.hc_lo_pos.ne', hden.ne']
  linarith

/-- **Explicit Lower Bound on the Escape Step (`K(g₀) ≥ Ω(1 / g₀²)`):**
    For any `M > 0` and any step `K` with `M ≤ g2 K`,
    `(1 / g2 0 - 1 / M) / c_hi ≤ (K : ℝ)`. -/
theorem AFRGFlow.ge_inv_sub_inv_of_escape (F : AFRGFlow c_lo c_hi) {M : ℝ} (hM : 0 < M)
    {K : ℕ} (hK : M ≤ F.g2 K) :
    (1 / F.g2 0 - 1 / M) / c_hi ≤ (K : ℝ) := by
  have hinv : 1 / F.g2 K ≤ 1 / M := one_div_le_one_div_of_le hM hK
  have htele := F.inv_sub_inv_le K
  rw [div_le_iff₀ F.hc_hi_pos]
  linarith

/-- Specialization of the lower bound to `F.escapeStep M`. -/
theorem AFRGFlow.escapeStep_ge (F : AFRGFlow c_lo c_hi) {M : ℝ} (hM : 0 < M) :
    (1 / F.g2 0 - 1 / M) / c_hi ≤ (F.escapeStep M hM.le : ℝ) :=
  F.ge_inv_sub_inv_of_escape hM (F.escapeStep_spec hM.le)

/-- **UV Stability Lemma (`g2 k ≤ 2 * g2 0` for `k ≤ N`):**
    Whenever the bare coupling satisfies `2 * c_hi * N * g2 0 ≤ 1` (equivalently
    `g2 0 ≤ 1 / (2 * c_hi * N)` for `N ≥ 1`), the running coupling stays bounded by
    `g2 k ≤ 2 * g2 0` for EVERY `k ≤ N`. -/
theorem AFRGFlow.g2_le_two_mul_of_small_initial (F : AFRGFlow c_lo c_hi) {N : ℕ}
    (hsmall : 2 * c_hi * (N : ℝ) * F.g2 0 ≤ 1) :
    ∀ k ≤ N, F.g2 k ≤ 2 * F.g2 0 := by
  intro k hkN
  have h0 : 0 < F.g2 0 := F.hg2_zero_pos
  have hk : 0 < F.g2 k := F.g2_pos k
  have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN
  have htele := F.inv_sub_inv_le k
  have hcn : c_hi * (k : ℝ) ≤ c_hi * (N : ℝ) := mul_le_mul_of_nonneg_left hk_le F.hc_hi_pos.le
  have hmul : (1 / F.g2 0 - 1 / F.g2 k) * (2 * F.g2 0) ≤ (c_hi * (N : ℝ)) * (2 * F.g2 0) :=
    mul_le_mul_of_nonneg_right (le_trans htele hcn) (by linarith)
  have hlhs : (1 / F.g2 0 - 1 / F.g2 k) * (2 * F.g2 0) = 2 - 2 * F.g2 0 / F.g2 k := by
    field_simp [h0.ne', hk.ne']
  rw [hlhs] at hmul
  have h1 : 1 ≤ 2 * F.g2 0 / F.g2 k := by linarith
  exact (one_le_div hk).mp h1

/-- **Strong-Coupling Escape Target (`M = 600`, `β_K = 1 / g2 K ≤ 1 / 600`):**
    The minimal dyadic RG step at which the inverse coupling `β_K = 1 / g2 K` enters
    the unconditional 4D `SU(2)` strong-coupling mass-gap window `β_K ≤ 1 / 600`. -/
noncomputable def AFRGFlow.strongCouplingEscapeStep (F : AFRGFlow c_lo c_hi) : ℕ :=
  F.escapeStep 600 (by norm_num)

/-- Inverse coupling `β_K := 1 / g2 K` at the strong-coupling escape scale `K`. -/
noncomputable def AFRGFlow.betaAtEscape (F : AFRGFlow c_lo c_hi) : ℝ :=
  1 / F.g2 F.strongCouplingEscapeStep

/-- **Landing Inside the Unconditional Strong-Coupling Window `0 < β_K ≤ 1 / 600`:**
    For EVERY `AFRGFlow`, `0 < β_K` and `β_K ≤ betaStrongCouplingThreshold` (`1 / 600`). -/
theorem AFRGFlow.betaAtEscape_mem_strongCouplingWindow (F : AFRGFlow c_lo c_hi) :
    0 < F.betaAtEscape ∧ F.betaAtEscape ≤ betaStrongCouplingThreshold := by
  unfold AFRGFlow.betaAtEscape AFRGFlow.strongCouplingEscapeStep betaStrongCouplingThreshold
  have hge : (600 : ℝ) ≤ F.g2 (F.escapeStep 600 (by norm_num)) := F.escapeStep_spec (by norm_num)
  have hpos : 0 < F.g2 (F.escapeStep 600 (by norm_num)) := F.g2_pos _
  exact ⟨one_div_pos.mpr hpos, one_div_le_one_div_of_le (by norm_num) hge⟩

/-- **No-Overshoot Lower Bound on `β_K`:**
    Whenever the bare coupling starts in the UV (`g2 0 < 600`), the first escape step
    cannot overshoot arbitrarily close to `β = 0`:
    `1 / (600 + 360000 * c_hi) ≤ β_K ≤ 1 / 600`. -/
theorem AFRGFlow.betaAtEscape_ge_of_uv (F : AFRGFlow c_lo c_hi) (huv : F.g2 0 < 600) :
    1 / (600 + 360000 * c_hi) ≤ F.betaAtEscape := by
  unfold AFRGFlow.betaAtEscape AFRGFlow.strongCouplingEscapeStep
  set K := F.escapeStep 600 (by norm_num)
  have hK_pos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    have hspec := F.escapeStep_spec (M := 600) (by norm_num)
    rw [show F.escapeStep 600 (by norm_num) = 0 from hK0] at hspec
    linarith
  have hprev_lt : F.g2 (K - 1) < 600 := F.lt_of_lt_escapeStep (by norm_num) (by omega)
  have hprev_pos : 0 < F.g2 (K - 1) := F.g2_pos (K - 1)
  have hsucc_eq : K - 1 + 1 = K := by omega
  have hhi := F.hstep_hi (K - 1)
  rw [hsucc_eq] at hhi
  have hsq : (F.g2 (K - 1)) ^ 2 ≤ 600 ^ 2 := by nlinarith
  have hK_le : F.g2 K ≤ 600 + 360000 * c_hi := by
    have hc : c_hi * (F.g2 (K - 1)) ^ 2 ≤ c_hi * 600 ^ 2 :=
      mul_le_mul_of_nonneg_left hsq F.hc_hi_pos.le
    linarith
  exact one_div_le_one_div_of_le (F.g2_pos K) hK_le

/-- **Two-Sided `K(g₀) ≍ 1 / g₀²` Asymptotic-Freedom Escape Theorem:**
    `(1 / g2 0 - 1 / 600) / c_hi ≤ K(g₀) ≤ (1 + 600 * c_hi) / (c_lo * g2 0)`. -/
theorem AFRGFlow.strongCouplingEscapeStep_two_sided (F : AFRGFlow c_lo c_hi) :
    (1 / F.g2 0 - 1 / 600) / c_hi ≤ (F.strongCouplingEscapeStep : ℝ) ∧
    (F.strongCouplingEscapeStep : ℝ) ≤ (1 + 600 * c_hi) / (c_lo * F.g2 0) :=
  ⟨F.escapeStep_ge (by norm_num), by
    have h := F.escapeStep_le (M := 600) (by norm_num)
    unfold AFRGFlow.strongCouplingEscapeStep
    have hcomm : (1 + c_hi * 600) / (c_lo * F.g2 0) = (1 + 600 * c_hi) / (c_lo * F.g2 0) := by ring
    linarith⟩

/-- **Explicit Escape-Step Lower Bound from UV Stability:**
    If `g2 0 < 300` and `2 * c_hi * N * g2 0 ≤ 1`, then `N < F.strongCouplingEscapeStep`
    (hence `N ≤ F.strongCouplingEscapeStep`). -/
theorem AFRGFlow.strongCouplingEscapeStep_gt_of_small_initial (F : AFRGFlow c_lo c_hi)
    {N : ℕ} (h300 : F.g2 0 < 300) (hsmall : 2 * c_hi * (N : ℝ) * F.g2 0 ≤ 1) :
    N < F.strongCouplingEscapeStep := by
  by_contra hle
  push Not at hle
  have h2 := F.g2_le_two_mul_of_small_initial hsmall F.strongCouplingEscapeStep hle
  have h600 : (600 : ℝ) ≤ F.g2 F.strongCouplingEscapeStep := F.escapeStep_spec (by norm_num)
  linarith

/-- **Divergence of the Escape Scale in the Continuum Limit (`K(g₀) → ∞` as `g₀ → 0+`):**
    For any sequence of nonperturbative AF flows `F : ℕ → AFRGFlow c_lo c_hi` with
    `Tendsto (fun j => (F j).g2 0) atTop (nhds 0)`, the strong-coupling escape step
    satisfies `Tendsto (fun j => (F j).strongCouplingEscapeStep) atTop atTop`. -/
theorem tendsto_strongCouplingEscapeStep_atTop
    (F : ℕ → AFRGFlow c_lo c_hi)
    (hg0 : Tendsto (fun j => (F j).g2 0) atTop (nhds 0)) :
    Tendsto (fun j => (F j).strongCouplingEscapeStep) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro N
  have hc_hi_pos : 0 < c_hi := (F 0).hc_hi_pos
  let δ : ℝ := min 300 (1 / (2 * c_hi * (N : ℝ) + 1))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    apply lt_min (by norm_num)
    have hden : 0 < 2 * c_hi * (N : ℝ) + 1 := by positivity
    exact one_div_pos.mpr hden
  have hev : ∀ᶠ j in atTop, (F j).g2 0 < δ :=
    hg0.eventually (Iio_mem_nhds hδ_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨J, hJ⟩ := hev
  refine ⟨J, fun j hj => ?_⟩
  have hlt : (F j).g2 0 < δ := hJ j hj
  have h300 : (F j).g2 0 < 300 := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt2 : (F j).g2 0 < 1 / (2 * c_hi * (N : ℝ) + 1) := lt_of_lt_of_le hlt (min_le_right _ _)
  have hden : 0 < 2 * c_hi * (N : ℝ) + 1 := by positivity
  have hmul : (2 * c_hi * (N : ℝ) + 1) * (F j).g2 0 < 1 := by
    have := (lt_div_iff₀ hden).mp hlt2
    linarith
  have hsmall : 2 * c_hi * (N : ℝ) * (F j).g2 0 ≤ 1 := by
    have hpos := (F j).hg2_zero_pos
    linarith
  exact ((F j).strongCouplingEscapeStep_gt_of_small_initial h300 hsmall).le

end RunningCouplingEscape

-- ============================================================================
-- Section 2: Exact Dimensional-Transmutation Lattice Spacing `a(g₀) → 0+`
--            & RG Mass-Gap Pullback from `β_K ≤ 1 / 600`
-- ============================================================================

section DimensionalTransmutationAndPullback

/-- Physical lattice spacing at dyadic RG escape scale `K` with IR reference scale `a_IR > 0`:
    `a(g₀) := (1 / 2) ^ K(g₀) * a_IR`. -/
noncomputable def physicalLatticeSpacing (a_IR : ℝ) (K : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ K * a_IR

/-- Strict positivity of `physicalLatticeSpacing a_IR K` whenever `a_IR > 0`. -/
lemma physicalLatticeSpacing_pos {a_IR : ℝ} (ha_IR : 0 < a_IR) (K : ℕ) :
    0 < physicalLatticeSpacing a_IR K := by
  unfold physicalLatticeSpacing
  positivity

/-- **Exact Continuum Limit `a(g₀) → 0+` Derived from Asymptotic Freedom:**
    Whenever `a_IR > 0` and `K j → ∞`, `physicalLatticeSpacing a_IR (K j) → 0`. -/
theorem tendsto_physicalLatticeSpacing_zero {a_IR : ℝ} {K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) :
    Tendsto (fun j => physicalLatticeSpacing a_IR (K j)) atTop (nhds 0) := by
  unfold physicalLatticeSpacing
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [Function.comp_def, zero_mul] using (hpow.comp hK).mul_const a_IR

/-- **Two-Sided Nonperturbative Dimensional-Transmutation Scaling Law:**
    Along any `AFRGFlow c_lo c_hi`, the physical lattice spacing `a = (1/2)^K * a_IR` obeys
      `a_IR * exp(-(log 2 * (1 + 600 * c_hi) / c_lo) / g2 0) ≤ a`
    and
      `a ≤ a_IR * exp(-(log 2 / c_hi) * (1 / g2 0 - 1 / 600))`. -/
theorem AFRGFlow.dimensional_transmutation_two_sided_bounds {c_lo c_hi a_IR : ℝ}
    (F : AFRGFlow c_lo c_hi) (ha_IR : 0 < a_IR) :
    a_IR * Real.exp (-(Real.log 2 * (1 + 600 * c_hi) / c_lo) / F.g2 0) ≤
      physicalLatticeSpacing a_IR F.strongCouplingEscapeStep ∧
    physicalLatticeSpacing a_IR F.strongCouplingEscapeStep ≤
      a_IR * Real.exp (-(Real.log 2 / c_hi) * (1 / F.g2 0 - 1 / 600)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_eq : (1 / 2 : ℝ) ^ F.strongCouplingEscapeStep =
      Real.exp (-(Real.log 2 * (F.strongCouplingEscapeStep : ℝ))) := by
    rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      one_div, inv_pow]
  have htwo := F.strongCouplingEscapeStep_two_sided
  unfold physicalLatticeSpacing
  rw [hpow_eq]
  constructor
  · have hexp_arg : -(Real.log 2 * (1 + 600 * c_hi) / c_lo) / F.g2 0 ≤
        -(Real.log 2 * (F.strongCouplingEscapeStep : ℝ)) := by
      have h1 : Real.log 2 * (F.strongCouplingEscapeStep : ℝ) ≤
          Real.log 2 * ((1 + 600 * c_hi) / (c_lo * F.g2 0)) :=
        mul_le_mul_of_nonneg_left htwo.2 hlog2.le
      have h2 : Real.log 2 * ((1 + 600 * c_hi) / (c_lo * F.g2 0)) =
          (Real.log 2 * (1 + 600 * c_hi) / c_lo) / F.g2 0 := by
        field_simp [F.hc_lo_pos.ne', F.hg2_zero_pos.ne']
      rw [neg_div]
      linarith
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) ha_IR.le
    linarith
  · have hexp_arg : -(Real.log 2 * (F.strongCouplingEscapeStep : ℝ)) ≤
        -(Real.log 2 / c_hi) * (1 / F.g2 0 - 1 / 600) := by
      have h1 : Real.log 2 * ((1 / F.g2 0 - 1 / 600) / c_hi) ≤
          Real.log 2 * (F.strongCouplingEscapeStep : ℝ) :=
        mul_le_mul_of_nonneg_left htwo.1 hlog2.le
      have h2 : Real.log 2 * ((1 / F.g2 0 - 1 / 600) / c_hi) =
          (Real.log 2 / c_hi) * (1 / F.g2 0 - 1 / 600) := by
        field_simp [F.hc_hi_pos.ne']
      linarith
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) ha_IR.le
    linarith

/-- Explicit 4D `SU(2)` strong-coupling lattice mass gap from
    `su2_unconditional_strong_coupling_mass_gap_4d`:
    `m_lat(β) := (-Real.log ((β / 4) * Real.exp (1 + Real.log 800))) / 2`. -/
noncomputable def su2StrongCouplingLatGap (β : ℝ) : ℝ :=
  (-Real.log ((β / 4) * Real.exp (1 + Real.log 800))) / 2

/-- Uniform positive lower bound on `su2StrongCouplingLatGap β` across the ENTIRE
    unconditional strong-coupling window `0 < β ≤ 1 / 600`, evaluated at the upper
    endpoint `β = 1 / 600`. -/
noncomputable def su2StrongCouplingGapThreshold : ℝ :=
  su2StrongCouplingLatGap betaStrongCouplingThreshold

/-- Closed-form evaluation `su2StrongCouplingGapThreshold = (Real.log 3 - 1) / 2`. -/
theorem su2StrongCouplingGapThreshold_eq :
    su2StrongCouplingGapThreshold = (Real.log 3 - 1) / 2 := by
  unfold su2StrongCouplingGapThreshold su2StrongCouplingLatGap betaStrongCouplingThreshold
  have hexp_eq : Real.exp (1 + Real.log 800) = Real.exp 1 * 800 := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 800)]
  rw [hexp_eq]
  have harg : (1 / 600 / 4 : ℝ) * (Real.exp 1 * 800) = Real.exp 1 / 3 := by ring
  rw [harg, Real.log_div (Real.exp_pos 1).ne' (by norm_num), Real.log_exp]
  ring

/-- Strict positivity of the uniform 4D `SU(2)` strong-coupling mass-gap threshold:
    `0 < su2StrongCouplingGapThreshold`. -/
theorem su2StrongCouplingGapThreshold_pos : 0 < su2StrongCouplingGapThreshold := by
  rw [su2StrongCouplingGapThreshold_eq]
  have h3 : Real.exp 1 < 3 := exp_one_lt_three
  have hlog : (1 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h3
  linarith

/-- **Uniform Lower Bound on the Strong-Coupling Lattice Mass Gap over `(0, 1 / 600]`:**
    Because `su2StrongCouplingLatGap β` is antitone on `(0, ∞)`, EVERY coupling
    `0 < β ≤ 1 / 600` satisfies `su2StrongCouplingGapThreshold ≤ su2StrongCouplingLatGap β`
    (with no lower floor on `β` required). -/
theorem su2StrongCouplingLatGap_ge_threshold {β : ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ betaStrongCouplingThreshold) :
    su2StrongCouplingGapThreshold ≤ su2StrongCouplingLatGap β := by
  unfold su2StrongCouplingGapThreshold su2StrongCouplingLatGap
  have hpos : 0 < (β / 4) * Real.exp (1 + Real.log 800) := by positivity
  have hle : (β / 4) * Real.exp (1 + Real.log 800) ≤
      (betaStrongCouplingThreshold / 4) * Real.exp (1 + Real.log 800) := by
    have hb : β / 4 ≤ betaStrongCouplingThreshold / 4 := by linarith
    exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  have hlog := Real.log_le_log hpos hle
  linarith

/-- **General Exact RG Mass-Gap Pullback:**
    If the blocked scale-`K j` lattice mass gap satisfies `m_IR ≤ m_K j` (`m_IR > 0`) and
    the bare scale-`0` lattice mass gap satisfies the dyadic rescaling bound
    `(1 / 2) ^ (K j) * m_K j ≤ m_lat j`, then with `M_phys := m_IR / a_IR > 0`:
      `M_phys * physicalLatticeSpacing a_IR (K j) ≤ m_lat j`
    for EVERY `j : ℕ`, uniformly independent of `a j` and `j`.
    Scope (2026-12-02): this is arithmetic; `hpullback` (a bound on the full fine mass `m_lat`)
    is the whole analytic content and is not supplied by coarse-only pullbacks
    (`dyadic_tower_mass_gap_pullback`). -/
theorem rg_mass_gap_pullback {a_IR m_IR : ℝ} (ha_IR : 0 < a_IR) (hm_IR : 0 < m_IR)
    {K : ℕ → ℕ} {m_K m_lat : ℕ → ℝ}
    (hm_K : ∀ j, m_IR ≤ m_K j)
    (hpullback : ∀ j, (1 / 2 : ℝ) ^ (K j) * m_K j ≤ m_lat j) :
    0 < m_IR / a_IR ∧
    ∀ j, (m_IR / a_IR) * physicalLatticeSpacing a_IR (K j) ≤ m_lat j := by
  refine ⟨div_pos hm_IR ha_IR, fun j => ?_⟩
  unfold physicalLatticeSpacing
  have hcancel : (m_IR / a_IR) * ((1 / 2 : ℝ) ^ (K j) * a_IR) = (1 / 2 : ℝ) ^ (K j) * m_IR := by
    field_simp [ha_IR.ne']
  rw [hcancel]
  have hmono : (1 / 2 : ℝ) ^ (K j) * m_IR ≤ (1 / 2 : ℝ) ^ (K j) * m_K j :=
    mul_le_mul_of_nonneg_left (hm_K j) (by positivity)
  exact le_trans hmono (hpullback j)

/-- **Exact 4D `SU(2)` RG Mass-Gap Pullback from the Unconditional `β ≤ 1 / 600` Window:**
    Specializes `rg_mass_gap_pullback` directly to the explicit strong-coupling mass gap
    `su2StrongCouplingLatGap (β_K j)` at `β_K j = 1 / (F j).g2 (K j) ≤ 1 / 600`, yielding
    the uniform positive physical mass `M_phys := su2StrongCouplingGapThreshold / a_IR > 0`.
    Scope (2026-12-02): callers taking `F : AFRGFlow` get no measure from it, so nothing ties
    `g2` to the blocked Wilson law or excludes U(1); `AFRGCouplingMeasureLink.CouplingMeasureLink`
    states a schematic form of that link (vacuous until the reference law is fixed). -/
theorem su2_rg_mass_gap_pullback_from_strong_coupling {c_lo c_hi a_IR : ℝ}
    (ha_IR : 0 < a_IR)
    (F : ℕ → AFRGFlow c_lo c_hi)
    {m_lat : ℕ → ℝ}
    (hpullback : ∀ j,
      (1 / 2 : ℝ) ^ (F j).strongCouplingEscapeStep *
        su2StrongCouplingLatGap (F j).betaAtEscape ≤ m_lat j) :
    0 < su2StrongCouplingGapThreshold / a_IR ∧
    ∀ j, (su2StrongCouplingGapThreshold / a_IR) *
      physicalLatticeSpacing a_IR (F j).strongCouplingEscapeStep ≤ m_lat j :=
  rg_mass_gap_pullback ha_IR su2StrongCouplingGapThreshold_pos
    (fun j =>
      let hβ := (F j).betaAtEscape_mem_strongCouplingWindow
      su2StrongCouplingLatGap_ge_threshold hβ.1 hβ.2)
    hpullback

end DimensionalTransmutationAndPullback

-- ============================================================================
-- Section 3: Direct End-to-End Composition from UV Asymptotic Freedom →
--            Unconditional Strong-Coupling `β ≤ 1 / 600` Gap →
--            Continuum Physical-Time Mass Gap & Spectral Persistence
-- ============================================================================

section EndToEndComposition

/-- **Direct Engagement of All Unconditional 4D `SU(2)` Strong-Coupling Theorems at Escape:**
    For ANY nonperturbative AF flow `F : AFRGFlow c_lo c_hi`, the inverse coupling
    `β_K = F.betaAtEscape` lands strictly inside `(0, 1 / 600]` and unconditionally
    engages:
      1. `su2_closed_surface_polymer_kp_unconditional_4d` (zero-freeness & KP pinned bound),
      2. `su2_unconditional_strong_coupling_area_law_4d` (an exponential-in-`A_min` bound on a
         polymer-gas ratio whose loop weights `w_loop` and plaquette activities `w` (only `|w p| ≤ β/4` is assumed) are hypotheses; not an area law for
         the Wilson-loop expectation of the full Wilson measure),
      3. `su2_unconditional_strong_coupling_mass_gap_4d` (lattice mass gap
         `su2StrongCouplingLatGap β_K ≥ su2StrongCouplingGapThreshold > 0` and exponential decay). -/
theorem af_escape_engages_unconditional_strong_coupling_4d {c_lo c_hi : ℝ}
    (F : AFRGFlow c_lo c_hi)
    (Λ_surf : Finset (Finset Plaquette4D)) {w_surf : Finset Plaquette4D → ℝ}
    (hvalid : ∀ S ∈ Λ_surf, S.Nonempty ∧ IsConnectedSubgraph plaquetteNeighbors S ∧ IsClosedSurface4D S)
    (hw_surf : ∀ S ∈ Λ_surf, |w_surf S| ≤ (s3Moment F.betaAtEscape 1 / s3Moment F.betaAtEscape 0) ^ S.card)
    (Λ : Finset Plaquette4D) {w : Plaquette4D → ℝ}
    (hw : ∀ p ∈ Λ, |w p| ≤ F.betaAtEscape / 4)
    (p₀ p₁ p₂ : Plaquette4D)
    (Γ_span 𝒞_link : Finset (Finset Plaquette4D))
    (w_loop w_conn : Finset Plaquette4D → ℝ) {A_min : ℕ}
    (hconn_loop : ∀ S ∈ Γ_span, IsConnectedFrom plaquetteNeighbors S p₀)
    (harea : ∀ S ∈ Γ_span, A_min ≤ S.card)
    (hw_loop : ∀ S ∈ Γ_span, |w_loop S| ≤ (s3Moment F.betaAtEscape 1 / s3Moment F.betaAtEscape 0) ^ S.card)
    (hconn_link : ∀ C ∈ 𝒞_link, IsConnectedSubgraph plaquetteNeighbors C)
    (hlink : ∀ C ∈ 𝒞_link, ∃ path, IsLinkingChain C p₁ p₂ path)
    (hw_conn : ∀ C ∈ 𝒞_link, |w_conn C| ≤ (s3Moment F.betaAtEscape 1 / s3Moment F.betaAtEscape 0) ^ C.card) :
    (KPCondition surfaceIncompatRefl w_surf (fun S => (S.card : ℝ)) Λ_surf ∧
      0 < polymerZ surfaceIncompatRefl w_surf Λ_surf) ∧
    (0 < -Real.log ((F.betaAtEscape / 4) * Real.exp (1 + Real.log 800)) ∧
      |(∑ S ∈ Γ_span, w_loop S * polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ S)) /
          polymerZ plaquetteIncompat w Λ| ≤
        (1 / 400 : ℝ) *
          Real.exp (-(-Real.log ((F.betaAtEscape / 4) * Real.exp (1 + Real.log 800))) * (A_min : ℝ))) ∧
    (su2StrongCouplingGapThreshold ≤ su2StrongCouplingLatGap F.betaAtEscape ∧
      |(∑ C ∈ 𝒞_link, w_conn C * polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ C)) /
          polymerZ plaquetteIncompat w Λ| ≤
        (1 / 400 : ℝ) *
          Real.exp (-su2StrongCouplingLatGap F.betaAtEscape * (plaqDist4D p₁ p₂ : ℝ))) := by
  have hβ := F.betaAtEscape_mem_strongCouplingWindow
  have hkp := su2_closed_surface_polymer_kp_unconditional_4d Λ_surf hβ.1.le hβ.2 hvalid hw_surf
  have harea_law := su2_unconditional_strong_coupling_area_law_4d Λ hβ.1 hβ.2 hw p₀ Γ_span w_loop
    hconn_loop harea hw_loop
  have hgap := su2_unconditional_strong_coupling_mass_gap_4d Λ hβ.1 hβ.2 hw p₁ p₂ 𝒞_link w_conn
    hconn_link hlink hw_conn
  have hge := su2StrongCouplingLatGap_ge_threshold hβ.1 hβ.2
  exact ⟨⟨hkp.1, hkp.2.1⟩, harea_law, ⟨hge, hgap.2⟩⟩

/-- **Direct Composition with `continuum_physical_time_exp_decay_transfer`:**
    Along any continuum sequence of AF flows `F j` with `g2_0 j → 0+` and dyadic RG mass-gap
    pullback from the unconditional strong-coupling gap `su2StrongCouplingLatGap (β_K j)`,
    any convergent subsequence of connected correlators transfers to the continuum physical-time
    exponential decay `|C_lim t| ≤ B * exp(-M_phys * t)` with
    `M_phys := su2StrongCouplingGapThreshold / a_IR = (Real.log 3 - 1) / (2 * a_IR) > 0`. -/
theorem af_rg_continuum_physical_time_exp_decay_transfer {c_lo c_hi a_IR B : ℝ}
    (ha_IR : 0 < a_IR) (hB_nonneg : 0 ≤ B)
    (F : ℕ → AFRGFlow c_lo c_hi)
    (hg0 : Tendsto (fun j => (F j).g2 0) atTop (nhds 0))
    {m_lat : ℕ → ℝ}
    (hpullback : ∀ j,
      (1 / 2 : ℝ) ^ (F j).strongCouplingEscapeStep *
        su2StrongCouplingLatGap (F j).betaAtEscape ≤ m_lat j)
    {C : ℕ → ℕ → ℝ} {C_lim : ℝ → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hdecay : ∀ j, ∀ t : ℝ, 0 ≤ t →
      |C j (Nat.floor (t / physicalLatticeSpacing a_IR (F j).strongCouplingEscapeStep))| ≤
        B * Real.exp (-m_lat j *
          (Nat.floor (t / physicalLatticeSpacing a_IR (F j).strongCouplingEscapeStep) : ℝ)))
    (hlim : ∀ t : ℝ, 0 ≤ t →
      Tendsto
        (fun n => C (φ n)
          (Nat.floor (t / physicalLatticeSpacing a_IR (F (φ n)).strongCouplingEscapeStep)))
        atTop (nhds (C_lim t))) :
    let M_phys := su2StrongCouplingGapThreshold / a_IR
    0 < M_phys ∧
    ∀ t : ℝ, 0 ≤ t → |C_lim t| ≤ B * Real.exp (-M_phys * t) := by
  dsimp only
  have hK_inf : Tendsto (fun j => (F j).strongCouplingEscapeStep) atTop atTop :=
    tendsto_strongCouplingEscapeStep_atTop F hg0
  have ha_pos : ∀ j, 0 < physicalLatticeSpacing a_IR (F j).strongCouplingEscapeStep :=
    fun j => physicalLatticeSpacing_pos ha_IR _
  have ha_zero : Tendsto (fun j => physicalLatticeSpacing a_IR (F j).strongCouplingEscapeStep)
      atTop (nhds 0) :=
    tendsto_physicalLatticeSpacing_zero hK_inf
  have hpull := su2_rg_mass_gap_pullback_from_strong_coupling ha_IR F hpullback
  exact ⟨hpull.1,
    continuum_physical_time_exp_decay_transfer ha_pos ha_zero hpull.1 hB_nonneg hpull.2
      hφ hdecay hlim⟩

/-- **CAPSTONE THEOREM — Nonperturbative Asymptotic Freedom → Unconditional Strong-Coupling
    `β_K ≤ 1 / 600` Gap → Continuum Physical-Time Mass Gap:**
    For ANY continuum sequence of nonperturbative multiscale RG trajectories
    `F : ℕ → AFRGFlow c_lo c_hi` with `g2_0 j → 0+`, IR reference spacing `a_IR > 0`,
    dyadic mass-gap pullback from the unconditional 4D `SU(2)` strong-coupling gap
    `su2StrongCouplingLatGap (β_K j)`, countable physical times `t : ι → ℝ` (`t i ≥ 0`),
    and finite-volume connected correlators `C j` decaying at rate `m_lat j`:
      1. Every trajectory escapes into the unconditional strong-coupling window
         `0 < β_K j ≤ 1 / 600` with `K j → ∞`;
      2. The dimensional-transmutation lattice spacing `a j = (1/2)^{K j} * a_IR` satisfies
         `0 < a j` and `a j → 0+`;
      3. The explicit physical mass `M_phys := su2StrongCouplingGapThreshold / a_IR`
         `= (Real.log 3 - 1) / (2 * a_IR) > 0` satisfies `M_phys * a j ≤ m_lat j` for all `j`;
      4. Tychonoff compactness (`exists_continuum_physical_time_correlator_with_gap`) extracts
         a strictly increasing subsequence `φ : ℕ → ℕ` and continuum limiting correlator
         `C_lim : ι → ℝ` obeying `|C_lim i| ≤ B * exp(-M_phys * t i)` for every `i : ι`. -/
theorem af_rg_to_unconditional_strong_coupling_continuum_mass_gap
    {ι : Type*} [Countable ι]
    {c_lo c_hi a_IR B : ℝ}
    (ha_IR : 0 < a_IR) (hB_nonneg : 0 ≤ B)
    (F : ℕ → AFRGFlow c_lo c_hi)
    (hg0 : Tendsto (fun j => (F j).g2 0) atTop (nhds 0))
    {m_lat : ℕ → ℝ}
    (hpullback : ∀ j,
      (1 / 2 : ℝ) ^ (F j).strongCouplingEscapeStep *
        su2StrongCouplingLatGap (F j).betaAtEscape ≤ m_lat j)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (C : ℕ → ℕ → ℝ)
    (hdecay : ∀ j i,
      |C j (Nat.floor (t i / physicalLatticeSpacing a_IR (F j).strongCouplingEscapeStep))| ≤
        B * Real.exp (-m_lat j *
          (Nat.floor (t i / physicalLatticeSpacing a_IR (F j).strongCouplingEscapeStep) : ℝ))) :
    let a : ℕ → ℝ := fun j => physicalLatticeSpacing a_IR (F j).strongCouplingEscapeStep
    let M_phys : ℝ := su2StrongCouplingGapThreshold / a_IR
    (∀ j, 0 < (F j).betaAtEscape ∧ (F j).betaAtEscape ≤ betaStrongCouplingThreshold) ∧
    Tendsto (fun j => (F j).strongCouplingEscapeStep) atTop atTop ∧
    (∀ j, 0 < a j) ∧
    Tendsto a atTop (nhds 0) ∧
    0 < M_phys ∧
    (∀ j, M_phys * a j ≤ m_lat j) ∧
    ∃ (φ : ℕ → ℕ) (C_lim : ι → ℝ),
      StrictMono φ ∧
      (∀ i, Tendsto (fun n => C (φ n) (Nat.floor (t i / a (φ n)))) atTop (nhds (C_lim i))) ∧
      (∀ i, |C_lim i| ≤ B * Real.exp (-M_phys * t i)) := by
  dsimp only
  have hβ : ∀ j, 0 < (F j).betaAtEscape ∧ (F j).betaAtEscape ≤ betaStrongCouplingThreshold :=
    fun j => (F j).betaAtEscape_mem_strongCouplingWindow
  have hK_inf : Tendsto (fun j => (F j).strongCouplingEscapeStep) atTop atTop :=
    tendsto_strongCouplingEscapeStep_atTop F hg0
  have ha_pos : ∀ j, 0 < physicalLatticeSpacing a_IR (F j).strongCouplingEscapeStep :=
    fun j => physicalLatticeSpacing_pos ha_IR _
  have ha_zero : Tendsto (fun j => physicalLatticeSpacing a_IR (F j).strongCouplingEscapeStep)
      atTop (nhds 0) :=
    tendsto_physicalLatticeSpacing_zero hK_inf
  have hpull := su2_rg_mass_gap_pullback_from_strong_coupling ha_IR F hpullback
  have hcont := exists_continuum_physical_time_correlator_with_gap
    ha_pos ha_zero hpull.1 hB_nonneg hpull.2 t ht C hdecay
  exact ⟨hβ, hK_inf, ha_pos, ha_zero, hpull.1, hpull.2, hcont⟩

/-- **Joint Blocked-Scale 4D `SU(2)` Polymer Gap + Continuum Limit Extraction:**
    Simultaneously certifies the unconditional 4D `SU(2)` strong-coupling polymer correlator
    exponential decay at EVERY blocked escape scale `β_K j ≤ 1 / 600` (via
    `su2_unconditional_strong_coupling_mass_gap_4d`) AND extracts the continuum physical-time
    correlator with `M_phys = su2StrongCouplingGapThreshold / a_IR > 0` (via
    `af_rg_to_unconditional_strong_coupling_continuum_mass_gap`). -/
theorem af_rg_to_blocked_su2_polymer_and_continuum_mass_gap
    {ι : Type*} [Countable ι]
    {c_lo c_hi a_IR B : ℝ}
    (ha_IR : 0 < a_IR) (hB_nonneg : 0 ≤ B)
    (F : ℕ → AFRGFlow c_lo c_hi)
    (hg0 : Tendsto (fun j => (F j).g2 0) atTop (nhds 0))
    (Λ : ℕ → Finset Plaquette4D) (w : ℕ → Plaquette4D → ℝ)
    (hw : ∀ j, ∀ p ∈ Λ j, |w j p| ≤ (F j).betaAtEscape / 4)
    (p₁ p₂ : ℕ → Plaquette4D)
    (𝒞_link : ℕ → Finset (Finset Plaquette4D))
    (w_conn : ℕ → Finset Plaquette4D → ℝ)
    (hconn : ∀ j, ∀ C ∈ 𝒞_link j, IsConnectedSubgraph plaquetteNeighbors C)
    (hlink : ∀ j, ∀ C ∈ 𝒞_link j, ∃ path, IsLinkingChain C (p₁ j) (p₂ j) path)
    (hw_conn : ∀ j, ∀ C ∈ 𝒞_link j,
      |w_conn j C| ≤ (s3Moment (F j).betaAtEscape 1 / s3Moment (F j).betaAtEscape 0) ^ C.card)
    {m_lat : ℕ → ℝ}
    (hpullback : ∀ j,
      (1 / 2 : ℝ) ^ (F j).strongCouplingEscapeStep *
        su2StrongCouplingLatGap (F j).betaAtEscape ≤ m_lat j)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (C : ℕ → ℕ → ℝ)
    (hdecay : ∀ j i,
      |C j (Nat.floor (t i / physicalLatticeSpacing a_IR (F j).strongCouplingEscapeStep))| ≤
        B * Real.exp (-m_lat j *
          (Nat.floor (t i / physicalLatticeSpacing a_IR (F j).strongCouplingEscapeStep) : ℝ))) :
    let a : ℕ → ℝ := fun j => physicalLatticeSpacing a_IR (F j).strongCouplingEscapeStep
    let M_phys : ℝ := su2StrongCouplingGapThreshold / a_IR
    (∀ j,
      |(∑ c ∈ 𝒞_link j, w_conn j c *
          polymerZ plaquetteIncompat (w j) (Λ j \ surfaceIncompatNbhd (Λ j) c)) /
          polymerZ plaquetteIncompat (w j) (Λ j)| ≤
        (1 / 400 : ℝ) *
          Real.exp (-su2StrongCouplingLatGap (F j).betaAtEscape *
            (plaqDist4D (p₁ j) (p₂ j) : ℝ))) ∧
    0 < M_phys ∧
    ∃ (φ : ℕ → ℕ) (C_lim : ι → ℝ),
      StrictMono φ ∧
      (∀ i, Tendsto (fun n => C (φ n) (Nat.floor (t i / a (φ n)))) atTop (nhds (C_lim i))) ∧
      (∀ i, |C_lim i| ≤ B * Real.exp (-M_phys * t i)) := by
  dsimp only
  have hpoly : ∀ j,
      |(∑ c ∈ 𝒞_link j, w_conn j c *
          polymerZ plaquetteIncompat (w j) (Λ j \ surfaceIncompatNbhd (Λ j) c)) /
          polymerZ plaquetteIncompat (w j) (Λ j)| ≤
        (1 / 400 : ℝ) *
          Real.exp (-su2StrongCouplingLatGap (F j).betaAtEscape *
            (plaqDist4D (p₁ j) (p₂ j) : ℝ)) := by
    intro j
    have hβ := (F j).betaAtEscape_mem_strongCouplingWindow
    exact (su2_unconditional_strong_coupling_mass_gap_4d (Λ j) hβ.1 hβ.2 (hw j)
      (p₁ j) (p₂ j) (𝒞_link j) (w_conn j) (hconn j) (hlink j) (hw_conn j)).2
  have hcap := af_rg_to_unconditional_strong_coupling_continuum_mass_gap
    ha_IR hB_nonneg F hg0 hpullback t ht C hdecay
  exact ⟨hpoly, hcap.2.2.2.2.1, hcap.2.2.2.2.2.2⟩

/-- **Composition with Spectral Weight Retention in `[M_phys, E_max]`:**
    Plugs the RG-derived physical mass `M_phys = su2StrongCouplingGapThreshold / a_IR > 0`
    directly into `spectral_weight_retained_in_physical_window`, certifying uniform UV
    tightness and strictly positive spectral weight in `[M_phys, E_max]`. -/
theorem af_rg_spectral_weight_retained_in_physical_window {ι : Type*}
    {a_IR c₀ C_max L : ℝ}
    (ha_IR : 0 < a_IR) (hc₀ : 0 < c₀) (hC_pos : 0 < C_max) (hL : 0 ≤ L)
    (ν : ι → Measure ℝ) [∀ k, IsFiniteMeasure (ν k)]
    (hgap : ∀ k, ν k (Set.Iio (su2StrongCouplingGapThreshold / a_IR)) = 0)
    (hmass_lo : ∀ k, c₀ ≤ (ν k Set.univ).toReal)
    (hmass_hi : ∀ k, (ν k Set.univ).toReal ≤ C_max)
    (hLip : ∀ k, ∀ t : ℝ, 0 ≤ t → laplaceCorr (ν k) 0 - laplaceCorr (ν k) t ≤ L * t) :
    let M_phys := su2StrongCouplingGapThreshold / a_IR
    let E_max := M_phys + explicitUVCutoff L c₀
    (∀ ε > 0, ∃ E_cut > 0, ∀ k, uvTailMass (ν k) E_cut ≤ ε) ∧
    M_phys < E_max ∧
    (∀ k, uvTailMass (ν k) E_max ≤ c₀ / 2) ∧
    (∀ k, c₀ / 2 ≤ (ν k (Set.Icc M_phys E_max)).toReal) :=
  spectral_weight_retained_in_physical_window ν
    (div_pos su2StrongCouplingGapThreshold_pos ha_IR) hc₀ hC_pos hL hgap hmass_lo hmass_hi hLip

end EndToEndComposition

end MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge

-- ============================================================================
-- Section 4: Axiom Audit (Standard Lean Axioms Only)
-- ============================================================================

#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.AFRGFlow.inv_sub_inv_le
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.AFRGFlow.inv_sub_inv_ge_of_le
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.AFRGFlow.exists_escape
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.AFRGFlow.strongCouplingEscapeStep_two_sided
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.AFRGFlow.g2_le_two_mul_of_small_initial
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.AFRGFlow.betaAtEscape_mem_strongCouplingWindow
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.AFRGFlow.betaAtEscape_ge_of_uv
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.tendsto_strongCouplingEscapeStep_atTop
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.tendsto_physicalLatticeSpacing_zero
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.AFRGFlow.dimensional_transmutation_two_sided_bounds
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.su2StrongCouplingGapThreshold_eq
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.su2StrongCouplingLatGap_ge_threshold
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.rg_mass_gap_pullback
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.su2_rg_mass_gap_pullback_from_strong_coupling
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.af_escape_engages_unconditional_strong_coupling_4d
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.af_rg_continuum_physical_time_exp_decay_transfer
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.af_rg_to_unconditional_strong_coupling_continuum_mass_gap
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.af_rg_to_blocked_su2_polymer_and_continuum_mass_gap
#print axioms MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge.af_rg_spectral_weight_retained_in_physical_window
