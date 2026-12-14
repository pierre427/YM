/-
  MathIR/YM/SU2WilsonCharacterPolymerExpansionBridge.lean
  -------------------------------------------------------
  Sharp Continuous `SU(2)` (`S³`) Character-Expansion Activity Enclosures,
  All-Irrep Super-Exponential Bessel Decay, and Conditional Numerical KP
  Certificates (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`,
  zero warnings, standard axioms only, `scope: "exploratory_research"`).

  Reuses directly with zero duplication:
    - `MathIR.YM.ContinuousS3IntegralBridge`: `s3Moment`, `s3Moment_zero_pos`.
    - `MathIR.YM.ContinuousS3BesselCFBridge`: `besselRatio`, `besselRatio_zero`,
      `besselRatio_pos`, `besselRatio_eq_cfStep`, `cfStep`, `cfEval`, `cfLower`,
      `cfUpper`, `cfLower_lt_s3Moment_ratio`, `s3Moment_ratio_lt_cfUpper`.
    - `MathIR.YM.SU2WilsonInformationGeometryBridge`: `s3_variance_pos`,
      `s3_var_eq_sd_closed_form`, `s3_mean_strictMono`.
    - `MathIR.YM.SU2StrongCouplingKPBridge`: `kpFugacity`,
      `kp_criterion_satisfied_of_fugacity_bound`, `kp_tail_le_of_fugacity_le_min`,
      `kp_connected_two_point_exp_decay`, `exp_le_inv_one_sub`.
    - `MathIR.YM.KoteckyPreissPolymerConvergenceBridge`: `Plaquette4D`,
      `plaquetteIncompat`, `KPCondition`, `polymerZ`,
      `plaquette_kp_zero_free_and_log_bound`.

  Mathematical scope (what IS proved in Lean 4.32.0 + Mathlib):
    1. **Sharp Continuous `SU(2)` Fundamental Character Activity Enclosures
       (`su2Activity β := s3Moment β 1 / s3Moment β 0`, corresponding to `I₂(β) / I₁(β)`):**
       - `su2Activity_pos`, `su2Activity_lt_one`: `0 < su2Activity β < 1` for all `0 < β`.
       - `su2Activity_strictMono`: `StrictMono su2Activity` on `ℝ`.
       - `su2Activity_lt_div_four` (depth-1 CF upper bound):
         `su2Activity β < β / 4` for all `0 < β`.
       - `su2Activity_gt_depth2` (depth-2 CF lower bound):
         `6 * β / (24 + β ^ 2) < su2Activity β` for all `0 < β`.
       - `su2Activity_lt_depth3` (depth-3 CF upper bound):
         `su2Activity β < β * (48 + β ^ 2) / (192 + 12 * β ^ 2)` for all `0 < β`,
         strictly tighter than `β / 4` (`depth3_lt_div_four`).
    2. **All-Irrep Continuous `SU(2)` Bessel Ratio Super-Exponential Decay:**
       - `besselRatio_lt_div`: for every `m : ℕ` and `0 < β`,
         `besselRatio m β < β / (2 * m + 4)`.
       - `su2_higher_irrep_bessel_decay`: for every spin `j ≥ 1` and `0 < β`,
         the `2j`-step continuous Bessel product `su2CharRatioProduct (2 * j) β`
         (representing `I_{2j+1}(β) / I_1(β)`) satisfies both
         `su2CharRatioProduct (2 * j) β < ∏ r ∈ Finset.range (2 * j), (β / (2 * r + 4))`
         and the exact factorial super-exponential decay bound
         `su2CharRatioProduct (2 * j) β < (β / 2) ^ (2 * j) / ((2 * j + 1).factorial : ℝ)`.
    3. **Conditional Numerical KP Certificate & Plaquette-Graph Zero-Free Window:**
       - `dobrushinThreshold_lt_inv_68`: `β_D := (1 / 4) * Real.log (18 / 17) < 1 / 68`.
       - `su2_continuous_kp_certified_window_half` (**conditional numerical certificate — NOT
         an unconditional physical 4D Wilson convergence result**): under two undischarged
         hypotheses — (i) a supplied closed-surface entropy bound
         `N_inc (6 + n) ≤ (1 / μ) * μ ^ (6 + n)` with `μ = 27 / 7` (whose unrestricted
         physical 4D applicability is unresolved), and (ii) a fundamental-character-only
         activity `su2Activity β ^ (6 + n)` (omitting arbitrary higher-representation labels
         and higher-valence Haar contractions) — verifies the numerical KP inequality on
         `0 < β ≤ 1 / 2` (`34 * dobrushinThreshold < 1 / 2`) and the corresponding
         fundamental-only lower bound `Real.log (56 / 27) < su2StringTensionLB (27 / 7) β`.
         For unconditional 4D plaquette-animal counting (`μ = 80`) and full all-representation
         non-Abelian activity bounds, see `Wilson4DPlaquetteAnimalEntropyBridge` and
         `SU2NonAbelianHigherValencePolymerBridge`.
       - `su2_plaquette_4d_kp_zero_free_window`: finite-volume 4D plaquette-graph KP
         zero-freeness and `|log Z(Λ)|` bound (using the proved `≤ 21` 4D plaquette
         incidence bound from `KoteckyPreissPolymerConvergenceBridge`, for single-plaquette
         fundamental activity `su2Activity β`) on `0 < β ≤ 1 / 16`.

  Scope note (2026-12-03 audit): `su2StringTensionLB C β` is the defined number
  `-log (C * su2Activity β)`; it is not computed from any Wilson-loop expectation, and
  `su2StringTensionLB_area_law` (`(C * su2Activity β) ^ A = exp (-σ * A)`) holds by that
  definition. `su2Activity_two_point_exp_decay` (via `kp_connected_two_point_exp_decay`)
  bounds a scalar geometric series in `μ * su2Activity β`, not a correlation function of the
  Wilson measure. Neither is a physical string tension or area law.

  `what_it_does_not_establish`:
    - **Actual 4D Wilson convergence to `β = 1 / 2` is NOT established.**
      `su2_continuous_kp_certified_window_half` is strictly a conditional numerical
      certificate identifying what would follow if BOTH (a) the global 4D physical
      closed-surface counting bound `0 ≤ N_inc (6 + n) ≤ (1 / μ) * μ ^ (6 + n)` at
      `μ = 27 / 7` AND (b) reduction of the full non-Abelian all-representation,
      higher-valence Haar-contracted cluster activity to powers of the fundamental
      character ratio `su2Activity β` were discharged.
    - Does NOT construct the full multi-plaquette 4D lattice `SU(2)` Wilson Haar partition
      function, prove the infinite-volume Ursell cluster expansion of `log Z(Λ)`, or establish
      the continuum limit (`β → ∞`) or 4D continuum Yang–Mills mass gap
      (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.ContinuousS3BesselCFBridge
import MathIR.YM.SU2WilsonInformationGeometryBridge
import MathIR.YM.SU2StrongCouplingKPBridge
import MathIR.YM.KoteckyPreissPolymerConvergenceBridge

open Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.ContinuousS3BesselCFBridge
open MathIR.YM.SU2WilsonInformationGeometryBridge
open MathIR.YM.SU2StrongCouplingKP
open MathIR.YM.KoteckyPreissPolymerConvergence

namespace MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge

-- ============================================================================
-- Section 1: Sharp Continuous `SU(2)` Fundamental Character Activity Enclosures
-- ============================================================================

/-- Continuous `SU(2)` (`S³`) fundamental character activity
    `u(β) = s3Moment β 1 / s3Moment β 0` (equal to `I₂(β) / I₁(β)`). -/
noncomputable def su2Activity (β : ℝ) : ℝ :=
  s3Moment β 1 / s3Moment β 0

/-- Exact identification of `su2Activity β` with `besselRatio 0 β`. -/
theorem su2Activity_eq_besselRatio_zero (β : ℝ) :
    su2Activity β = besselRatio 0 β :=
  (besselRatio_zero β).symm

/-- Strict positivity of the continuous `SU(2)` character activity for all `0 < β`. -/
theorem su2Activity_pos {β : ℝ} (hβ : 0 < β) : 0 < su2Activity β := by
  rw [su2Activity_eq_besselRatio_zero]
  exact besselRatio_pos 0 hβ

/-- Strict upper bound `su2Activity β < 1` for all `0 < β`, derived directly from
    the continuous `S³` Fisher susceptibility positivity and Schwinger–Dyson identity. -/
theorem su2Activity_lt_one {β : ℝ} (hβ : 0 < β) : su2Activity β < 1 := by
  have hvar := s3_variance_pos β
  rw [s3_var_eq_sd_closed_form (ne_of_gt hβ)] at hvar
  have hu : 0 < su2Activity β := su2Activity_pos hβ
  have hterm : 0 < (3 / β) * su2Activity β := mul_pos (div_pos (by norm_num) hβ) hu
  change 0 < 1 - (3 / β) * su2Activity β - (su2Activity β) ^ 2 at hvar
  nlinarith

/-- Strict monotonicity of the continuous `SU(2)` character activity on `ℝ`,
    directly from `SU2WilsonInformationGeometryBridge.s3_mean_strictMono`. -/
theorem su2Activity_strictMono : StrictMono su2Activity :=
  s3_mean_strictMono

/-- Exact rational evaluation of the depth-1 Gauss CF upper convergent: `cfUpper 0 β = β / 4`. -/
lemma cfUpper_zero_eq (β : ℝ) : cfUpper 0 β = β / 4 := by
  simp [cfUpper, cfEval, cfStep]

/-- **Exact Depth-1 Continuous `SU(2)` Activity Upper Bound:**
    For ALL `0 < β`, `su2Activity β < β / 4`. -/
theorem su2Activity_lt_div_four {β : ℝ} (hβ : 0 < β) :
    su2Activity β < β / 4 := by
  rw [← cfUpper_zero_eq β]
  exact s3Moment_ratio_lt_cfUpper 0 hβ

/-- Exact rational evaluation of the depth-2 Gauss CF lower convergent:
    `cfLower 1 β = 6 * β / (24 + β ^ 2)`. -/
lemma cfLower_one_eq (β : ℝ) :
    cfLower 1 β = 6 * β / (24 + β ^ 2) := by
  have hden : (24 + β ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [cfLower, cfEval, cfStep]
  norm_num
  field_simp [hden]
  ring

/-- **Exact Depth-2 Continuous `SU(2)` Activity Lower Bound:**
    For ALL `0 < β`, `6 * β / (24 + β ^ 2) < su2Activity β`. -/
theorem su2Activity_gt_depth2 {β : ℝ} (hβ : 0 < β) :
    6 * β / (24 + β ^ 2) < su2Activity β := by
  rw [← cfLower_one_eq β]
  exact cfLower_lt_s3Moment_ratio 1 hβ

/-- Exact rational evaluation of the depth-3 Gauss CF upper convergent:
    `cfUpper 1 β = β * (48 + β ^ 2) / (192 + 12 * β ^ 2)`. -/
lemma cfUpper_one_eq (β : ℝ) :
    cfUpper 1 β = β * (48 + β ^ 2) / (192 + 12 * β ^ 2) := by
  have hden1 : (48 + β ^ 2 : ℝ) ≠ 0 := by positivity
  have hden2 : (192 + 12 * β ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [cfUpper, cfEval, cfStep]
  norm_num
  field_simp [hden1, hden2]
  ring

/-- **Exact Depth-3 Continuous `SU(2)` Activity Upper Bound:**
    For ALL `0 < β`, `su2Activity β < β * (48 + β ^ 2) / (192 + 12 * β ^ 2)`. -/
theorem su2Activity_lt_depth3 {β : ℝ} (hβ : 0 < β) :
    su2Activity β < β * (48 + β ^ 2) / (192 + 12 * β ^ 2) := by
  rw [← cfUpper_one_eq β]
  exact s3Moment_ratio_lt_cfUpper 1 hβ

/-- The depth-3 rational upper bound is strictly tighter than `β / 4` for all `0 < β`. -/
theorem depth3_lt_div_four {β : ℝ} (hβ : 0 < β) :
    β * (48 + β ^ 2) / (192 + 12 * β ^ 2) < β / 4 := by
  have hden : 0 < 192 + 12 * β ^ 2 := by positivity
  rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
  nlinarith [sq_pos_of_pos hβ]

/-- Combined certified depth-2 / depth-3 rational enclosure for `su2Activity β` (`0 < β`). -/
theorem su2Activity_enclosure_depth2_depth3 {β : ℝ} (hβ : 0 < β) :
    6 * β / (24 + β ^ 2) < su2Activity β ∧
    su2Activity β < β * (48 + β ^ 2) / (192 + 12 * β ^ 2) :=
  ⟨su2Activity_gt_depth2 hβ, su2Activity_lt_depth3 hβ⟩

-- ============================================================================
-- Section 2: All-Irrep Continuous `SU(2)` Bessel Ratio Super-Exponential Decay
-- ============================================================================

/-- **All-Order Single-Step Modified-Bessel Ratio Decay (`m : ℕ`, `0 < β`):**
    `besselRatio m β < β / (2 * m + 4)` directly from the exact Gauss CF functional
    equation `besselRatio m β = β / ((2 * m + 4) + β * besselRatio (m + 1) β)`. -/
theorem besselRatio_lt_div (m : ℕ) {β : ℝ} (hβ : 0 < β) :
    besselRatio m β < β / (2 * (m : ℝ) + 4) := by
  rw [besselRatio_eq_cfStep m hβ]
  unfold cfStep
  have hden : 0 < 2 * (m : ℝ) + 4 := by positivity
  have htail : 0 < β * besselRatio (m + 1) β := mul_pos hβ (besselRatio_pos (m + 1) hβ)
  exact div_lt_div_of_pos_left hβ hden (by linarith)

/-- `k`-step continuous modified-Bessel ratio product
    `∏_{r=0}^{k-1} besselRatio r β`, representing the normalized `SU(2)` character ratio
    `I_{k+1}(β) / I_1(β)` (so `k = 2 * j` gives the spin-`j` character ratio `I_{2j+1}(β) / I_1(β)`). -/
noncomputable def su2CharRatioProduct (k : ℕ) (β : ℝ) : ℝ :=
  ∏ r ∈ Finset.range k, besselRatio r β

/-- Strict positivity of `su2CharRatioProduct k β` for all `k : ℕ` and `0 < β`. -/
theorem su2CharRatioProduct_pos (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < su2CharRatioProduct k β := by
  unfold su2CharRatioProduct
  exact Finset.prod_pos fun r _ => besselRatio_pos r hβ

/-- Strict product decay bound: for all `k ≥ 1` and `0 < β`,
    `su2CharRatioProduct k β < ∏ r ∈ Finset.range k, (β / (2 * r + 4))`. -/
theorem su2CharRatioProduct_lt_prod {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ : 0 < β) :
    su2CharRatioProduct k β < ∏ r ∈ Finset.range k, (β / (2 * (r : ℝ) + 4)) := by
  unfold su2CharRatioProduct
  refine Finset.prod_lt_prod_of_nonempty
    (fun r _ => besselRatio_pos r hβ)
    (fun r _ => besselRatio_lt_div r hβ)
    ⟨0, Finset.mem_range.mpr (by omega)⟩

/-- Exact closed-form factorial identity for the `k`-step denominator product:
    `∏_{r=0}^{k-1} (β / (2 * r + 4)) = (β / 2) ^ k / (k + 1)!`. -/
theorem prod_div_two_mul_add_four_eq (k : ℕ) (β : ℝ) :
    (∏ r ∈ Finset.range k, (β / (2 * (r : ℝ) + 4))) =
      (β / 2) ^ k / ((k + 1).factorial : ℝ) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, pow_succ]
    have hfac_succ : ((k + 1 + 1).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (k + 1)
    rw [hfac_succ]
    have hfac : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have hden : (2 * (k : ℝ) + 4) ≠ 0 := by positivity
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hfac, hden, hk2]
    ring

/-- **All-Irrep Continuous `SU(2)` Super-Exponential Character Ratio Decay:**
    For every nontrivial `SU(2)` spin `j ≥ 1` (`2j` steps) and every `0 < β`:
      1. `su2CharRatioProduct (2 * j) β < ∏ r ∈ Finset.range (2 * j), (β / (2 * r + 4))`, and
      2. `su2CharRatioProduct (2 * j) β < (β / 2) ^ (2 * j) / ((2 * j + 1).factorial : ℝ)`. -/
theorem su2_higher_irrep_bessel_decay {j : ℕ} (hj : 1 ≤ j) {β : ℝ} (hβ : 0 < β) :
    su2CharRatioProduct (2 * j) β <
      ∏ r ∈ Finset.range (2 * j), (β / (2 * (r : ℝ) + 4)) ∧
    su2CharRatioProduct (2 * j) β <
      (β / 2) ^ (2 * j) / ((2 * j + 1).factorial : ℝ) := by
  have hprod := su2CharRatioProduct_lt_prod (k := 2 * j) (by omega) hβ
  refine ⟨hprod, ?_⟩
  rwa [prod_div_two_mul_add_four_eq (2 * j) β] at hprod

-- ============================================================================
-- Section 3: Uniform-in-Volume 4D `SU(2)` KP Series Bounds (scalar series only)
-- ============================================================================

/-- Naive single-link Dobrushin threshold `β_D = (1 / 4) * log (18 / 17) ≈ 0.01429`. -/
noncomputable def dobrushinThreshold : ℝ :=
  (1 / 4 : ℝ) * Real.log (18 / 17)

theorem dobrushinThreshold_pos : 0 < dobrushinThreshold := by
  unfold dobrushinThreshold
  have hlog : 0 < Real.log (18 / 17 : ℝ) := Real.log_pos (by norm_num)
  positivity

/-- Sharp rational upper bound on the naive single-link Dobrushin threshold:
    `β_D = (1 / 4) * log (18 / 17) < 1 / 68` (since `log x < x - 1` for `x ≠ 1`). -/
theorem dobrushinThreshold_lt_inv_68 : dobrushinThreshold < 1 / 68 := by
  unfold dobrushinThreshold
  have hlog : Real.log (18 / 17 : ℝ) < (18 / 17 : ℝ) - 1 :=
    Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  linarith

/-- Explicit general KP threshold for the true continuous `SU(2)` activity `su2Activity β < β / 4`:
    `su2ActivityBetaKP μ c_inc a = 4 * min (1 / 2) (a * μ / (2 * c_inc)) / (μ * exp a)`. -/
noncomputable def su2ActivityBetaKP (μ c_inc a : ℝ) : ℝ :=
  4 * min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) / (μ * Real.exp a)

theorem su2ActivityBetaKP_pos {μ c_inc a : ℝ} (hμ : 1 < μ) (hc : 0 < c_inc) (ha : 0 < a) :
    0 < su2ActivityBetaKP μ c_inc a := by
  unfold su2ActivityBetaKP
  have hμ_pos : 0 < μ := by linarith
  have hmin : 0 < min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) :=
    lt_min (by norm_num) (by positivity)
  positivity

/-- On `0 < β ≤ su2ActivityBetaKP μ c_inc a`, the continuous `SU(2)` activity `su2Activity β`
    satisfies both the `< 1` KP fugacity contraction and the 3-cube KP tail inequality `≤ a`. -/
theorem su2Activity_kp_bounds {μ c_inc a β : ℝ}
    (hμ : 1 < μ) (hc : 0 < c_inc) (ha : 0 < a)
    (hβ0 : 0 < β) (hβle : β ≤ su2ActivityBetaKP μ c_inc a) :
    kpFugacity μ (su2Activity β) a < 1 ∧
    c_inc * (1 / μ) * (kpFugacity μ (su2Activity β) a) ^ 6 /
      (1 - kpFugacity μ (su2Activity β) a) ≤ a := by
  have hμ_pos : 0 < μ := by linarith
  have hact_lt : su2Activity β < β / 4 := su2Activity_lt_div_four hβ0
  have hq_nn : 0 ≤ kpFugacity μ (su2Activity β) a := by
    unfold kpFugacity
    exact mul_nonneg (mul_nonneg hμ_pos.le (su2Activity_pos hβ0).le) (Real.exp_pos a).le
  have hq_le : kpFugacity μ (su2Activity β) a ≤ min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) := by
    unfold kpFugacity
    have h1 : μ * su2Activity β * Real.exp a ≤ μ * (β / 4) * Real.exp a := by
      have hpos : 0 < μ * Real.exp a := mul_pos hμ_pos (Real.exp_pos a)
      nlinarith
    have h2 : μ * (β / 4) * Real.exp a ≤
        μ * (su2ActivityBetaKP μ c_inc a / 4) * Real.exp a := by
      have hpos : 0 < μ * Real.exp a := mul_pos hμ_pos (Real.exp_pos a)
      nlinarith
    have h3 : μ * (su2ActivityBetaKP μ c_inc a / 4) * Real.exp a =
        min (1 / 2 : ℝ) (a * μ / (2 * c_inc)) := by
      unfold su2ActivityBetaKP
      have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
      have hexp_ne : Real.exp a ≠ 0 := ne_of_gt (Real.exp_pos a)
      field_simp [hμ_ne, hexp_ne]
    linarith
  exact kp_tail_le_of_fugacity_le_min hμ hc ha hq_nn hq_le

/-- **General Uniform-in-Volume Area-Stratified 4D KP Criterion for `su2Activity β`:**
    Reuses `SU2StrongCouplingKP.kp_criterion_satisfied_of_fugacity_bound` directly. -/
theorem su2Activity_kp_criterion
    {μ c_inc a β : ℝ} {N_inc : ℕ → ℝ} {A_min : ℕ}
    (hμ : 1 < μ) (hc : 0 < c_inc) (ha : 0 < a) (hAmin : 1 ≤ A_min)
    (hβ0 : 0 < β) (hβle : β ≤ su2ActivityBetaKP μ c_inc a)
    (hN_nn : ∀ n : ℕ, 0 ≤ N_inc (6 + n))
    (hN_bound : ∀ n : ℕ, N_inc (6 + n) ≤ c_inc * (1 / μ) * μ ^ (6 + n)) :
    Summable (fun n : ℕ =>
      N_inc (6 + n) * (su2Activity β) ^ (6 + n) * Real.exp (a * ((6 + n : ℕ) : ℝ))) ∧
    (∑' (n : ℕ),
      N_inc (6 + n) * (su2Activity β) ^ (6 + n) * Real.exp (a * ((6 + n : ℕ) : ℝ))) ≤
      a * (A_min : ℝ) := by
  have ⟨hq, hkp⟩ := su2Activity_kp_bounds hμ hc ha hβ0 hβle
  exact kp_criterion_satisfied_of_fugacity_bound hμ (su2Activity_pos hβ0) ha hAmin
    hN_nn hN_bound hq hkp

/-- **Exponential bound on the KP tail series for `su2Activity β`:**
    `∑ₙ c_inc * ((1 / μ) * (μ * su2Activity β) ^ (d + n)) ≤ a * exp (-a * d)` for `d ≥ 6`.
    Reuses `SU2StrongCouplingKP.kp_connected_two_point_exp_decay` directly. Name is
    historical: this bounds a scalar series, not a two-point correlation of the Wilson
    measure. -/
theorem su2Activity_two_point_exp_decay {μ c_inc a β : ℝ}
    (hμ : 1 < μ) (hc : 0 < c_inc) (ha : 0 < a)
    (hβ0 : 0 < β) (hβle : β ≤ su2ActivityBetaKP μ c_inc a)
    {d : ℕ} (hd : 6 ≤ d) :
    (∑' (n : ℕ), c_inc * ((1 / μ) * (μ * su2Activity β) ^ (d + n))) ≤
      a * Real.exp (-a * (d : ℝ)) := by
  have ⟨hq, hkp⟩ := su2Activity_kp_bounds hμ hc ha hβ0 hβle
  exact kp_connected_two_point_exp_decay hμ (su2Activity_pos hβ0) ha hc hq hkp hd

-- ============================================================================
-- Section 4: The defined number `su2StringTensionLB` (not computed from `⟨W(C)⟩`)
-- ============================================================================

/-- The number `σ_lb(C_geom, β) = -Real.log (C_geom * su2Activity β)`, built from the
    continuous `SU(2)` character activity `su2Activity β = I₂(β) / I₁(β)`. Name is historical:
    it is a defined function of the activity, not derived from any Wilson-loop expectation;
    it would be a lower bound on the physical string tension only given a cluster expansion
    of `⟨W(C)⟩` with geometric constant `C_geom` (not formalized here). -/
noncomputable def su2StringTensionLB (C_geom β : ℝ) : ℝ :=
  -Real.log (C_geom * su2Activity β)

/-- **Strict Anti-Monotonicity of `su2StringTensionLB` in `β`:**
    For any `C_geom > 0`, `β ↦ su2StringTensionLB C_geom β` is strictly decreasing on `(0, ∞)`,
    directly from `su2Activity_strictMono`. -/
theorem su2StringTensionLB_strictAntiOn {C_geom : ℝ} (hC : 0 < C_geom) :
    StrictAntiOn (su2StringTensionLB C_geom) (Ioi (0 : ℝ)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  unfold su2StringTensionLB
  have h1 : 0 < C_geom * su2Activity β₁ := mul_pos hC (su2Activity_pos hβ₁)
  have h2 : C_geom * su2Activity β₁ < C_geom * su2Activity β₂ :=
    mul_lt_mul_of_pos_left (su2Activity_strictMono hlt) hC
  linarith [Real.log_lt_log h1 h2]

/-- **Strict Positivity & Depth-1 / Depth-3 Lower Bounds on `su2StringTensionLB`:**
    Whenever `0 < C_geom`, `0 < β`, and `C_geom * (β / 4) ≤ 1`:
      1. `0 < su2StringTensionLB C_geom β`,
      2. `-Real.log (C_geom * (β / 4)) < su2StringTensionLB C_geom β`, and
      3. `-Real.log (C_geom * (β * (48 + β ^ 2) / (192 + 12 * β ^ 2))) < su2StringTensionLB C_geom β`. -/
theorem su2StringTensionLB_pos_and_bounds {C_geom β : ℝ}
    (hC : 0 < C_geom) (hβ : 0 < β) (hCB : C_geom * (β / 4) ≤ 1) :
    0 < su2StringTensionLB C_geom β ∧
    -Real.log (C_geom * (β / 4)) < su2StringTensionLB C_geom β ∧
    -Real.log (C_geom * (β * (48 + β ^ 2) / (192 + 12 * β ^ 2))) <
      su2StringTensionLB C_geom β := by
  have hpos : 0 < C_geom * su2Activity β := mul_pos hC (su2Activity_pos hβ)
  have hd1 : C_geom * su2Activity β < C_geom * (β / 4) :=
    mul_lt_mul_of_pos_left (su2Activity_lt_div_four hβ) hC
  have hd3 : C_geom * su2Activity β <
      C_geom * (β * (48 + β ^ 2) / (192 + 12 * β ^ 2)) :=
    mul_lt_mul_of_pos_left (su2Activity_lt_depth3 hβ) hC
  have hlt1 : C_geom * su2Activity β < 1 := lt_of_lt_of_le hd1 hCB
  unfold su2StringTensionLB
  refine ⟨?_, ?_, ?_⟩
  · linarith [Real.log_neg hpos hlt1]
  · linarith [Real.log_lt_log hpos hd1]
  · linarith [Real.log_lt_log hpos hd3]

/-- **Definitional exponential identity for `su2StringTensionLB`:**
    For every `C_geom > 0`, `β > 0`, and `A : ℕ`,
    `(C_geom * su2Activity β) ^ A = Real.exp (-su2StringTensionLB C_geom β * (A : ℝ))`.
    Name is historical: this is `exp (A * log x) = x ^ A` with `x = C_geom * su2Activity β`;
    it involves no Wilson-loop expectation and is not an area law for `⟨W(C)⟩`. -/
theorem su2StringTensionLB_area_law {C_geom β : ℝ} (hC : 0 < C_geom) (hβ : 0 < β) (A : ℕ) :
    (C_geom * su2Activity β) ^ A = Real.exp (-su2StringTensionLB C_geom β * (A : ℝ)) := by
  have hpos : 0 < C_geom * su2Activity β := mul_pos hC (su2Activity_pos hβ)
  unfold su2StringTensionLB
  rw [neg_neg, mul_comm (Real.log _) (A : ℝ), Real.exp_nat_mul, Real.exp_log hpos]

-- ============================================================================
-- Section 5: Conditional Numerical KP Certificate & Plaquette-Graph Window
-- ============================================================================

/-- **Conditional Numerical Certificate (`su2_continuous_kp_certified_window_half`):**
    **Note (downgraded scope):** This is a *conditional numerical certificate*, NOT an
    unconditional physical 4D `SU(2)` Wilson convergence result. It assumes both:
    (a) a supplied entropy constant `μ = 27 / 7` (`N_inc (6 + n) ≤ (1 / μ) * μ ^ (6 + n)`),
    whose unrestricted physical 4D applicability is not established, and
    (b) fundamental-character-only activity `su2Activity β ^ (6 + n)` (omitting arbitrary
    representation labels and higher-valence Haar contractions).
    Under those supplied hypotheses, plugging the proved continuous `S³` bound
    `su2Activity β < β / 4` into the KP inequality (`μ = 27 / 7`, `c_inc = 1`, `a = 1 / 4`)
    verifies numerically on `0 < β ≤ 1 / 2`:
      1. `34 * dobrushinThreshold < 1 / 2` (arithmetic comparison of the conditional
         cutoff `1 / 2` against `β_D = (1/4) log(18/17) ≈ 0.0143`),
      2. For EVERY `0 < β ≤ 1 / 2`:
         - `kpFugacity (27 / 7) (su2Activity β) (1 / 4) < 9 / 14` (hence `< 1`),
         - `(1 / (27 / 7)) * q^6 / (1 - q) ≤ 1 / 4`,
         - for any supplied sequence `0 ≤ N_inc (6 + n) ≤ (1 / μ) * μ ^ (6 + n)`
           and `1 ≤ A_min`, the fundamental-only KP series converges and is `≤ (1 / 4) * A_min`,
         - the corresponding fundamental-only surface tail decays as `(1 / 4) * exp (-(1 / 4) * d)`,
         - `Real.log (56 / 27) < su2StringTensionLB (27 / 7) β`,
      3. `β ↦ su2StringTensionLB (27 / 7) β` is strictly decreasing on `(0, ∞)`. -/
theorem su2_continuous_kp_certified_window_half :
    let μ : ℝ := 27 / 7
    let a : ℝ := 1 / 4
    let β_KP : ℝ := 1 / 2
    34 * dobrushinThreshold < β_KP ∧
    (∀ β : ℝ, 0 < β → β ≤ β_KP →
      kpFugacity μ (su2Activity β) a < 9 / 14 ∧
      1 * (1 / μ) * (kpFugacity μ (su2Activity β) a) ^ 6 /
        (1 - kpFugacity μ (su2Activity β) a) ≤ a ∧
      (∀ (N_inc : ℕ → ℝ) (A_min : ℕ), 1 ≤ A_min →
        (∀ n : ℕ, 0 ≤ N_inc (6 + n)) →
        (∀ n : ℕ, N_inc (6 + n) ≤ 1 * (1 / μ) * μ ^ (6 + n)) →
        Summable (fun n : ℕ =>
          N_inc (6 + n) * (su2Activity β) ^ (6 + n) * Real.exp (a * ((6 + n : ℕ) : ℝ))) ∧
        (∑' (n : ℕ),
          N_inc (6 + n) * (su2Activity β) ^ (6 + n) * Real.exp (a * ((6 + n : ℕ) : ℝ))) ≤
          a * (A_min : ℝ)) ∧
      (∀ d : ℕ, 6 ≤ d →
        (∑' (n : ℕ), 1 * ((1 / μ) * (μ * su2Activity β) ^ (d + n))) ≤
          a * Real.exp (-a * (d : ℝ))) ∧
      Real.log (56 / 27 : ℝ) < su2StringTensionLB μ β) ∧
    StrictAntiOn (su2StringTensionLB μ) (Ioi (0 : ℝ)) := by
  dsimp only
  have hμ1 : (1 : ℝ) < 27 / 7 := by norm_num
  have hμ_pos : (0 : ℝ) < 27 / 7 := by norm_num
  have ha : (0 : ℝ) < 1 / 4 := by norm_num
  have hc : (0 : ℝ) < 1 := by norm_num
  have hbeat : 34 * dobrushinThreshold < (1 / 2 : ℝ) := by
    have hD := dobrushinThreshold_lt_inv_68
    linarith
  have hexp_a : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have h := exp_le_inv_one_sub (x := (1 / 4 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  refine ⟨hbeat, ?_, su2StringTensionLB_strictAntiOn hμ_pos⟩
  intro β hβ0 hβle
  set q : ℝ := kpFugacity (27 / 7) (su2Activity β) (1 / 4)
  have hact_pos : 0 < su2Activity β := su2Activity_pos hβ0
  have hact_lt : su2Activity β < β / 4 := su2Activity_lt_div_four hβ0
  have hq_nn : 0 ≤ q := by
    change 0 ≤ (27 / 7 : ℝ) * su2Activity β * Real.exp (1 / 4)
    positivity
  have hq_lt : q < 9 / 14 := by
    change (27 / 7 : ℝ) * su2Activity β * Real.exp (1 / 4) < 9 / 14
    have h1 : (27 / 7 : ℝ) * su2Activity β < (27 / 7 : ℝ) * (β / 4) :=
      mul_lt_mul_of_pos_left hact_lt hμ_pos
    have h2 : (27 / 7 : ℝ) * (β / 4) ≤ 27 / 56 := by linarith
    have h3 : (27 / 7 : ℝ) * su2Activity β < 27 / 56 := lt_of_lt_of_le h1 h2
    calc
      (27 / 7 : ℝ) * su2Activity β * Real.exp (1 / 4)
          < (27 / 56 : ℝ) * Real.exp (1 / 4) :=
            mul_lt_mul_of_pos_right h3 (Real.exp_pos _)
      _ ≤ (27 / 56 : ℝ) * (4 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hexp_a (by norm_num)
      _ = 9 / 14 := by norm_num
  have hq_lt1 : q < 1 := by linarith
  have hkp : 1 * (1 / (27 / 7 : ℝ)) * q ^ 6 / (1 - q) ≤ 1 / 4 := by
    have hq6 : q ^ 6 ≤ (9 / 14 : ℝ) ^ 6 := pow_le_pow_left₀ hq_nn hq_lt.le 6
    have hden_ge : (5 / 14 : ℝ) ≤ 1 - q := by linarith
    have hden_pos : 0 < 1 - q := by linarith
    calc
      1 * (1 / (27 / 7 : ℝ)) * q ^ 6 / (1 - q)
          ≤ 1 * (1 / (27 / 7 : ℝ)) * (9 / 14 : ℝ) ^ 6 / (1 - q) := by
            apply div_le_div_of_nonneg_right _ hden_pos.le
            exact mul_le_mul_of_nonneg_left hq6 (by norm_num)
      _ ≤ 1 * (1 / (27 / 7 : ℝ)) * (9 / 14 : ℝ) ^ 6 / (5 / 14 : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
      _ ≤ 1 / 4 := by norm_num
  have hσ_gt : Real.log (56 / 27 : ℝ) < su2StringTensionLB (27 / 7) β := by
    have hσ1 := (su2StringTensionLB_pos_and_bounds hμ_pos hβ0 (by linarith)).2.1
    have hinv : Real.log (56 / 27 : ℝ) ≤ -Real.log ((27 / 7 : ℝ) * (β / 4)) := by
      have harg : (27 / 7 : ℝ) * (β / 4) ≤ 27 / 56 := by linarith
      have hlog_le : Real.log ((27 / 7 : ℝ) * (β / 4)) ≤ Real.log (27 / 56 : ℝ) :=
        Real.log_le_log (by positivity) harg
      have hneg_log : Real.log (56 / 27 : ℝ) = -Real.log (27 / 56 : ℝ) := by
        rw [← Real.log_inv]
        norm_num
      linarith
    linarith
  refine ⟨hq_lt, hkp, ?_, ?_, hσ_gt⟩
  · intro N_inc A_min hAmin hN_nn hN_bound
    exact kp_criterion_satisfied_of_fugacity_bound hμ1 hact_pos ha hAmin
      hN_nn hN_bound hq_lt1 hkp
  · intro d hd
    exact kp_connected_two_point_exp_decay hμ1 hact_pos ha hc hq_lt1 hkp hd

/-- **Headline Theorem 2 (`su2_plaquette_4d_kp_zero_free_window`):**
    Unconditional uniform-in-volume 4D plaquette-graph KP zero-freeness and free-energy
    bound (zero external combinatorial hypotheses, reusing `plaquette_kp_zero_free_and_log_bound`
    from `KoteckyPreissPolymerConvergenceBridge` with the proved `≤ 21` 4D incidence count):
      1. `4 * dobrushinThreshold < 1 / 16` (>4× above `β_D`), and
      2. For EVERY `0 < β ≤ 1 / 16`, EVERY finite 4D plaquette lattice `Λ : Finset Plaquette4D`,
         and EVERY plaquette activity `w` with `∀ p ∈ Λ, |w p| ≤ su2Activity β`:
           `KPCondition plaquetteIncompat w (fun _ => 1) Λ`,
           `0 < polymerZ plaquetteIncompat w Λ`, and
           `|Real.log (polymerZ plaquetteIncompat w Λ)| ≤ Λ.card * (su2Activity β * Real.exp 1)`. -/
theorem su2_plaquette_4d_kp_zero_free_window :
    4 * dobrushinThreshold < (1 / 16 : ℝ) ∧
    ∀ (β : ℝ), 0 < β → β ≤ 1 / 16 →
      ∀ (Λ : Finset Plaquette4D) (w : Plaquette4D → ℝ),
        (∀ p ∈ Λ, |w p| ≤ su2Activity β) →
        KPCondition plaquetteIncompat w (fun _ => 1) Λ ∧
        0 < polymerZ plaquetteIncompat w Λ ∧
        |Real.log (polymerZ plaquetteIncompat w Λ)| ≤
          (Λ.card : ℝ) * (su2Activity β * Real.exp 1) := by
  have hbeat : 4 * dobrushinThreshold < (1 / 16 : ℝ) := by
    have hD := dobrushinThreshold_lt_inv_68
    linarith
  have hexp1 : Real.exp 1 ≤ (10 / 9 : ℝ) ^ 10 := by
    have h10 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
      have h := exp_le_inv_one_sub (x := (1 / 10 : ℝ)) (by norm_num)
      norm_num at h
      exact h
    have hpow : (Real.exp (1 / 10 : ℝ)) ^ 10 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [← hpow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h10 10
  refine ⟨hbeat, ?_⟩
  intro β hβ0 hβle Λ w hw
  have hact_pos : 0 < su2Activity β := su2Activity_pos hβ0
  have hact_lt : su2Activity β < β / 4 := su2Activity_lt_div_four hβ0
  have hkp21 : 21 * su2Activity β * Real.exp 1 ≤ 1 := by
    have h1 : 21 * su2Activity β ≤ 21 / 64 := by linarith
    calc
      21 * su2Activity β * Real.exp 1
          ≤ (21 / 64 : ℝ) * (10 / 9 : ℝ) ^ 10 :=
            mul_le_mul h1 hexp1 (Real.exp_pos _).le (by norm_num)
      _ ≤ 1 := by norm_num
  exact plaquette_kp_zero_free_and_log_bound Λ hact_pos.le hw hkp21

end MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge

-- Axiom audit for headline theorems (standard Lean axioms only):
#print axioms MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge.su2Activity_pos
#print axioms MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge.su2Activity_lt_one
#print axioms MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge.su2Activity_strictMono
#print axioms MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge.su2Activity_lt_div_four
#print axioms MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge.su2Activity_gt_depth2
#print axioms MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge.su2Activity_lt_depth3
#print axioms MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge.besselRatio_lt_div
#print axioms MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge.su2_higher_irrep_bessel_decay
#print axioms MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge.su2Activity_kp_criterion
#print axioms MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge.su2StringTensionLB_strictAntiOn
#print axioms MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge.su2StringTensionLB_pos_and_bounds
#print axioms MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge.su2_continuous_kp_certified_window_half
#print axioms MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge.su2_plaquette_4d_kp_zero_free_window
