/-
  MathIR/YM/SU24DBlockOneLoopRGFlowDerivation.lean
  ------------------------------------------------
  Track 1: 4D `SU(2)` Dyadic 1-Loop Running-Coupling Derivation from Small-Field
  Fluctuations + Volume-Uniform 4D Chessboard Large-Field Tail, Explicit `AFRGFlow`
  Construction, and Composition into the (conditional) AF-to-Strong-Coupling Capstone
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorry`, zero warnings,
  standard axioms only).

  Directly reuses and wires together:
    - `MathIR.YM.SU2AsymptoticFreedomMassScalingBridge` (`b0_SU2`, `b0_SU2_pos`,
      `b1_SU2`, `latSpacing2Loop`)
    - `MathIR.YM.SU24DTorusReflectionPositivityAndLargeField`
      (`torus_weak_coupling_large_field_nonpercolation`, `largeFieldInd`)
    - `MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge`
      (`AFRGFlow`, `af_rg_to_unconditional_strong_coupling_continuum_mass_gap`,
      `physicalLatticeSpacing`, `su2StrongCouplingGapThreshold`)

  What IS formally proved in this module:
    1. **Dyadic 4D `SU(2)` one-loop decrements:**
       - `b0LatDyadic = 4 * b0_SU2 * Real.log 2` in half-Wilson units and
         `b0LatDyadicWilson = 8 * b0_SU2 * Real.log 2` in Wilson units.
    2. **Exact Nonperturbative Reciprocal-Coupling Step Inequality (`derived_g2_step_bounds`):**
       - For a positive decrement `d`, a step `β_{k+1} = β_k - d + δ_k` with
         `|δ_k| ≤ d / 4` and `β_k ≥ 3 * d` gives reciprocal-coupling increments
         between `(3 / 4) * d * (1 / β_k)^2` and `(5 / 2) * d * (1 / β_k)^2`.
         The argument bounds the exact denominator.
    3. **Volume-Uniform 4D Large-Field Cluster Sum Tail (`largeFieldClusterTail_le`):**
       - Sums the volume-uniform 4D chessboard non-percolation bound
         `torus_weak_coupling_large_field_nonpercolation` over all cluster sizes `k ≥ 1`:
         for every `β ≥ 2 ^ 6 = 64` and every torus size `2 * N`, the geometric series
         `∑' k : ℕ, (β ^ (-(1 / 6 : ℝ))) ^ (k + 1) = β ^ (-(1 / 6 : ℝ)) / (1 - β ^ (-(1 / 6 : ℝ))) ≤ 2 * β ^ (-(1 / 6 : ℝ))`,
         completely independent of `N`!
    4. **Explicit Volume-Uniform UV Threshold for Small-Field + Large-Field Remainder Control
       (`exists_uv_beta_threshold_for_one_loop_step`):**
       - Given any small-field non-Gaussian remainder bound `|Δ_fluct β| ≤ C_fluct / β`
         and large-field coupling factor `C_LF ≥ 0`, derives an explicit `β_UV ≥ max 64 (3 * b0LatDyadic)`
         (completely independent of `N`) such that for all `β ≥ β_UV`:
           `|Δ_fluct β| + C_LF * (∑' k, (β ^ (-(1 / 6 : ℝ))) ^ (k + 1)) ≤ b0LatDyadic / 4`.
    5. **Wilson-normalized `AFRGFlow` and conditional continuum decay
       (`mkDerivedAFRGFlow` & `derived_one_loop_rg_continuum_mass_gap`):**
       - Constructs an `AFRGFlow` with the Wilson decrement from the supplied UV
         step and IR bounds. It reaches the Wilson window `β_K ≤ 1 / 600`, where
         `af_rg_to_unconditional_strong_coupling_continuum_mass_gap` uses the
         separately supplied gap pullback and lattice correlator bound.

  `what_it_does_not_establish`:
    - The Wilson decrement `b0LatDyadicWilson = 11 * log 2 / (3 * π^2)` and
      the small-field remainder bound enter as inputs to the UV step equation.
      Deriving that equation from the `2^4` block-spin fiber integral
      `latticeBlockedEffAction` remains open.
    - The composed capstone `af_rg_to_unconditional_strong_coupling_continuum_mass_gap`
      is conditional despite its name: `proofs/audits/FALSE_PREMISE_AUDIT_2026_12_03.md`
      row 9 (`FalsePremiseAbsorbAndAFFlow`: `hpullback_inhabited`,
      `pullback_conclusion_iff`) shows `AFRGFlow` is not tied to any measure, the
      pullback hypothesis is inhabited by `m_lat := (1/2)^K m_K`, and the "physical
      mass" conclusion restates it; the analytic content sits in `hdecay`. So
      `derived_one_loop_rg_continuum_mass_gap` does not prove a continuum mass gap.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2AsymptoticFreedomMassScalingBridge
import MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
import MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge

set_option maxHeartbeats 400000

open scoped BigOperators
open Filter Topology
open MathIR.YM.SU2AsymptoticFreedomMassScaling
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
open MathIR.YM.BalabanAsymptoticFreedomToStrongCouplingBridge
open MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap
open MathIR.YM.WilsonContinuumScalingAndNontriviality

namespace MathIR.YM.SU24DBlockOneLoopRGFlowDerivation

-- ============================================================================
-- Section 1: Exact 4D `SU(2)` Dyadic 1-Loop Shift Constant
-- ============================================================================

/-- Positive one-loop dyadic decrement in half-Wilson units, `β = 2 / g²`.
    The inverse squared coupling decreases by `2 b₀ log 2` per dyadic step.
    The step lemmas below use `1 / β` as the normalized running variable. -/
noncomputable def b0LatDyadic : ℝ :=
  4 * b0_SU2 * Real.log 2

theorem b0LatDyadic_pos : 0 < b0LatDyadic := by
  unfold b0LatDyadic
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb0 := b0_SU2_pos
  positivity

theorem b0LatDyadic_eq : b0LatDyadic = 11 * Real.log 2 / (6 * Real.pi ^ 2) := by
  unfold b0LatDyadic b0_SU2
  ring

/-- Positive one-loop dyadic decrement for the Wilson action normalized with
    `β_W = 4 / g²` and plaquette action `1 - ReTr(Uₚ) / 2`. -/
noncomputable def b0LatDyadicWilson : ℝ :=
  8 * b0_SU2 * Real.log 2

theorem b0LatDyadicWilson_eq_twice : b0LatDyadicWilson = 2 * b0LatDyadic := by
  unfold b0LatDyadicWilson b0LatDyadic
  ring

theorem b0LatDyadicWilson_pos : 0 < b0LatDyadicWilson := by
  rw [b0LatDyadicWilson_eq_twice]
  exact mul_pos (by norm_num) b0LatDyadic_pos

-- ============================================================================
-- Section 2: Exact Nonperturbative Reciprocal-Coupling Step Inequalities
-- ============================================================================

/-- **Exact reciprocal-coupling step bounds.**
    If `β' = β - b₀ + δ`, `0 < b₀`, `3 * b₀ ≤ β`, and `|δ| ≤ b₀ / 4`,
    then `β' > 0` and the increment of `1 / β` is bounded on both sides. -/
theorem derived_g2_step_bounds {b₀ β β' δ : ℝ}
    (hb₀ : 0 < b₀) (hβ : 3 * b₀ ≤ β) (hδ : |δ| ≤ b₀ / 4)
    (hstep : β' = β - b₀ + δ) :
    0 < β' ∧
    (1 / β) + (3 / 4) * b₀ * (1 / β) ^ 2 ≤ 1 / β' ∧
    1 / β' ≤ (1 / β) + (5 / 2) * b₀ * (1 / β) ^ 2 := by
  have hδ_lo : -(b₀ / 4) ≤ δ := neg_le_of_abs_le hδ
  have hδ_hi : δ ≤ b₀ / 4 := le_of_abs_le hδ
  have hβ_pos : 0 < β := by linarith
  have hβ'_ge_half : β / 2 ≤ β' := by linarith
  have hβ'_pos : 0 < β' := by linarith
  have hβ'_le : β' ≤ β := by linarith
  have hdiff : 1 / β' - 1 / β = (b₀ - δ) / (β * β') := by
    field_simp [ne_of_gt hβ_pos, ne_of_gt hβ'_pos]
    linarith
  have hnum_lo : (3 / 4) * b₀ ≤ b₀ - δ := by linarith
  have hnum_hi : b₀ - δ ≤ (5 / 4) * b₀ := by linarith
  refine ⟨hβ'_pos, ?_, ?_⟩
  · -- Lower bound: `(b₀ - δ) / (β * β') ≥ (3/4) * b₀ / β²` since `β' ≤ β`
    have h1 : (3 / 4) * b₀ / β ^ 2 ≤ (b₀ - δ) / (β * β') := by
      have hden : β * β' ≤ β ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hβ'_le hβ_pos.le
      calc (3 / 4) * b₀ / β ^ 2
          ≤ (3 / 4) * b₀ / (β * β') :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hβ_pos hβ'_pos) hden
        _ ≤ (b₀ - δ) / (β * β') :=
            div_le_div_of_nonneg_right hnum_lo (mul_pos hβ_pos hβ'_pos).le
    have hsq : (3 / 4) * b₀ * (1 / β) ^ 2 = (3 / 4) * b₀ / β ^ 2 := by ring
    linarith
  · -- Upper bound: `(b₀ - δ) / (β * β') ≤ (5/4) * b₀ / (β * (β/2)) = (5/2) * b₀ / β²`
    have h1 : (b₀ - δ) / (β * β') ≤ (5 / 2) * b₀ / β ^ 2 := by
      have hden : β * (β / 2) ≤ β * β' := mul_le_mul_of_nonneg_left hβ'_ge_half hβ_pos.le
      calc (b₀ - δ) / (β * β')
          ≤ (5 / 4) * b₀ / (β * β') :=
            div_le_div_of_nonneg_right hnum_hi (mul_pos hβ_pos hβ'_pos).le
        _ ≤ (5 / 4) * b₀ / (β * (β / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (5 / 2) * b₀ / β ^ 2 := by
            field_simp [ne_of_gt hβ_pos]; ring
    have hsq : (5 / 2) * b₀ * (1 / β) ^ 2 = (5 / 2) * b₀ / β ^ 2 := by ring
    linarith

-- ============================================================================
-- Section 3: Volume-Uniform 4D Large-Field Cluster Sum Tail
-- ============================================================================

/-- Geometric sum of the volume-uniform 4D large-field non-percolation envelope
    `∑' k : ℕ, (β ^ (-(1 / 6 : ℝ))) ^ (k + 1)`. -/
noncomputable def largeFieldClusterTail (β : ℝ) : ℝ :=
  ∑' k : ℕ, (β ^ (-(1 / 6 : ℝ))) ^ (k + 1)

lemma rpow_neg_one_sixth_le_half {β : ℝ} (hβ : 64 ≤ β) :
    β ^ (-(1 / 6 : ℝ)) ≤ 1 / 2 := by
  have hβ_pos : 0 < β := by linarith
  have h64 : (64 : ℝ) ^ (-(1 / 6 : ℝ)) = 1 / 2 := by
    have h2 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by norm_num
    rw [h2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  calc β ^ (-(1 / 6 : ℝ))
      ≤ (64 : ℝ) ^ (-(1 / 6 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hβ (by norm_num)
    _ = 1 / 2 := h64

/-- **Volume-Uniform 4D Large-Field Cluster Tail Bound:**
    For every `β ≥ 64`, the summed large-field cluster tail over all sizes `k ≥ 1`
    converges and satisfies `largeFieldClusterTail β ≤ 2 * β ^ (-(1 / 6 : ℝ))`,
    completely independent of the 4D torus size `2 * N`! -/
theorem largeFieldClusterTail_le {β : ℝ} (hβ : 64 ≤ β) :
    0 ≤ largeFieldClusterTail β ∧
    largeFieldClusterTail β ≤ 2 * β ^ (-(1 / 6 : ℝ)) := by
  have hβ_pos : 0 < β := by linarith
  set r : ℝ := β ^ (-(1 / 6 : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hβ_pos _
  have hr_le : r ≤ 1 / 2 := rpow_neg_one_sixth_le_half hβ
  have hr_lt1 : r < 1 := by linarith
  have hsum : largeFieldClusterTail β = r * (1 - r)⁻¹ := by
    unfold largeFieldClusterTail
    have hshift : (fun k : ℕ => r ^ (k + 1)) = fun k : ℕ => r * r ^ k := by
      funext k; rw [pow_succ']
    rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
  rw [hsum]
  refine ⟨by positivity, ?_⟩
  have hinv_le : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc r * (1 - r)⁻¹ ≤ r * 2 := mul_le_mul_of_nonneg_left hinv_le hr_pos.le
    _ = 2 * r := by ring

/-- Every finite cluster `Ω` of size `k = Ω.card ≥ 1` on ANY 4D torus `(ZMod (2 * N))^4`
    has its animal-entropy-weighted large-field probability bounded by a single term of
    `largeFieldClusterTail β`, uniformly in `N`. -/
theorem torus_cluster_prob_le_tail_term (N : ℕ) [NeZero (2 * N)]
    {β : ℝ} (hβ : 64 ≤ β) (Ω : Finset (TorusPlaq N)) (hΩ : 1 ≤ Ω.card) :
    (400 : ℝ) ^ Ω.card *
        torusWilsonExpect N β (largeFieldInd N ((124 + 9 * Real.log β) / β) Ω) ≤
      largeFieldClusterTail β := by
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hnp := torus_weak_coupling_large_field_nonpercolation N hβ1 Ω
  set r : ℝ := β ^ (-(1 / 6 : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hβ_pos _
  have hr_lt1 : r < 1 := lt_of_le_of_lt (rpow_neg_one_sixth_le_half hβ) (by norm_num)
  have hsumm : Summable (fun k : ℕ => r ^ (k + 1)) := by
    have h1 : Summable (fun k : ℕ => r * r ^ k) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left r
    simpa [pow_succ'] using h1
  have hterm : r ^ Ω.card ≤ largeFieldClusterTail β := by
    have hk : Ω.card = (Ω.card - 1) + 1 := by omega
    rw [hk]
    exact hsumm.le_tsum (Ω.card - 1) (fun j _ => pow_nonneg hr_pos.le _)
  exact hnp.trans hterm

-- ============================================================================
-- Section 4: Explicit Volume-Uniform UV Threshold & `AFRGFlow` Construction
-- ============================================================================

/-- **Explicit Volume-Uniform UV Threshold for 1-Loop + Small/Large-Field Remainder Control:**
    For any small-field quartic/sextic remainder constant `C_fluct ≥ 0` and large-field
    coupling constant `C_LF ≥ 0`, there exists an explicit `β_UV ≥ max 64 (3 * b0LatDyadic)`
    (completely independent of the torus size `N`) such that for ALL `β ≥ β_UV`:
      `C_fluct / β + C_LF * largeFieldClusterTail β ≤ b0LatDyadic / 4`. -/
theorem exists_uv_beta_threshold_for_one_loop_step
    {C_fluct C_LF : ℝ} (_hCf : 0 ≤ C_fluct) (hCLF : 0 ≤ C_LF) :
    ∃ β_UV : ℝ, max 64 (3 * b0LatDyadic) ≤ β_UV ∧
      ∀ β : ℝ, β_UV ≤ β →
        C_fluct / β + C_LF * largeFieldClusterTail β ≤ b0LatDyadic / 4 := by
  have hb0 := b0LatDyadic_pos
  set B1 : ℝ := 8 * C_fluct / b0LatDyadic
  set B2 : ℝ := (16 * C_LF / b0LatDyadic) ^ 6
  refine ⟨max (max 64 (3 * b0LatDyadic)) (max B1 B2), le_max_left _ _, ?_⟩
  intro β hβ
  have h64 : 64 ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ)
  have hB1 : B1 ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβ)
  have hB2 : B2 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ)
  have hβ_pos : 0 < β := by linarith
  have hpart1 : C_fluct / β ≤ b0LatDyadic / 8 := by
    rw [div_le_iff₀ hβ_pos]
    have h1 : 8 * C_fluct ≤ b0LatDyadic * β := by
      have := mul_le_mul_of_nonneg_left hB1 hb0.le
      dsimp only [B1] at this
      rwa [mul_div_cancel₀ _ (ne_of_gt hb0)] at this
    linarith
  have hpart2 : C_LF * largeFieldClusterTail β ≤ b0LatDyadic / 8 := by
    have htail := (largeFieldClusterTail_le h64).2
    have hr_bound : (16 * C_LF / b0LatDyadic) * β ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have hbase_nn : 0 ≤ 16 * C_LF / b0LatDyadic := by positivity
      have hpow : (16 * C_LF / b0LatDyadic) ≤ β ^ (1 / 6 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hB2 (by norm_num : (0 : ℝ) ≤ 1 / 6)
        dsimp only [B2] at h1
        rw [← Real.rpow_natCast (16 * C_LF / b0LatDyadic) 6,
            ← Real.rpow_mul hbase_nn] at h1
        norm_num at h1
        exact h1
      calc (16 * C_LF / b0LatDyadic) * β ^ (-(1 / 6 : ℝ))
          ≤ β ^ (1 / 6 : ℝ) * β ^ (-(1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos hβ_pos _).le
        _ = β ^ ((1 / 6 : ℝ) + (-(1 / 6 : ℝ))) := (Real.rpow_add hβ_pos _ _).symm
        _ = 1 := by norm_num
    calc C_LF * largeFieldClusterTail β
        ≤ C_LF * (2 * β ^ (-(1 / 6 : ℝ))) := mul_le_mul_of_nonneg_left htail hCLF
      _ = (b0LatDyadic / 8) * ((16 * C_LF / b0LatDyadic) * β ^ (-(1 / 6 : ℝ))) := by
            field_simp [ne_of_gt hb0]; ring
      _ ≤ (b0LatDyadic / 8) * 1 := mul_le_mul_of_nonneg_left hr_bound (by positivity)
      _ = b0LatDyadic / 8 := mul_one _
  linarith

/-- **Constructive `AFRGFlow` from Derived 1-Loop + Small/Large-Field Step:**
    Given a Wilson coupling sequence `β : ℕ → ℝ` with `β 0 > 0` whose UV steps
    (`β k ≥ β_UV`) obey `β (k + 1) = β k - b0LatDyadicWilson + δ k` with
    `|δ k| ≤ C_fluct / β k + C_LF * largeFieldClusterTail (β k)` (and whose IR steps
    below `β_UV` satisfy the same two-sided step bracket), constructs an explicit
    `AFRGFlow ((3 / 4) * b0LatDyadicWilson) ((5 / 2) * b0LatDyadicWilson)`. -/
noncomputable def mkDerivedAFRGFlow
    (β : ℕ → ℝ) (δ : ℕ → ℝ) {C_fluct C_LF β_UV : ℝ}
    (hβ0 : 0 < β 0)
    (hβ_UV_min : max 64 (3 * b0LatDyadicWilson) ≤ β_UV)
    (hrem_uv : ∀ b : ℝ, β_UV ≤ b →
      C_fluct / b + C_LF * largeFieldClusterTail b ≤ b0LatDyadicWilson / 4)
    (hstep_uv : ∀ k, β_UV ≤ β k →
      β (k + 1) = β k - b0LatDyadicWilson + δ k ∧
      |δ k| ≤ C_fluct / β k + C_LF * largeFieldClusterTail (β k))
    (hstep_ir : ∀ k, β k < β_UV →
      (1 / β k) + (3 / 4) * b0LatDyadicWilson * (1 / β k) ^ 2 ≤ 1 / β (k + 1) ∧
      1 / β (k + 1) ≤ (1 / β k) + (5 / 2) * b0LatDyadicWilson * (1 / β k) ^ 2) :
    AFRGFlow ((3 / 4) * b0LatDyadicWilson) ((5 / 2) * b0LatDyadicWilson) where
  g2 k := 1 / β k
  hc_lo_pos := by have := b0LatDyadicWilson_pos; positivity
  hc_le := by have := b0LatDyadicWilson_pos; linarith
  hg2_zero_pos := one_div_pos.mpr hβ0
  hstep_lo k := by
    by_cases huv : β_UV ≤ β k
    · rcases hstep_uv k huv with ⟨heq, hδ⟩
      have h3b : 3 * b0LatDyadicWilson ≤ β k :=
        le_trans (le_max_right _ _) (le_trans hβ_UV_min huv)
      have hδ' : |δ k| ≤ b0LatDyadicWilson / 4 := hδ.trans (hrem_uv (β k) huv)
      exact (derived_g2_step_bounds b0LatDyadicWilson_pos h3b hδ' heq).2.1
    · push Not at huv
      exact (hstep_ir k huv).1
  hstep_hi k := by
    by_cases huv : β_UV ≤ β k
    · rcases hstep_uv k huv with ⟨heq, hδ⟩
      have h3b : 3 * b0LatDyadicWilson ≤ β k :=
        le_trans (le_max_right _ _) (le_trans hβ_UV_min huv)
      have hδ' : |δ k| ≤ b0LatDyadicWilson / 4 := hδ.trans (hrem_uv (β k) huv)
      exact (derived_g2_step_bounds b0LatDyadicWilson_pos h3b hδ' heq).2.2
    · push Not at huv
      exact (hstep_ir k huv).2

/-- Wilson-normalized RG escape to `0 < β_K ≤ 1 / 600` gives a vanishing dyadic
    spacing. The supplied pullback and lattice decay bounds then give a subsequential
    physical-time correlator with decay rate `(Real.log 3 - 1) / (2 * a_IR) > 0`. -/
theorem derived_one_loop_rg_continuum_mass_gap
    {ι : Type*} [Countable ι]
    (F : ℕ → AFRGFlow ((3 / 4) * b0LatDyadicWilson) ((5 / 2) * b0LatDyadicWilson))
    (hg0 : Tendsto (fun j => (F j).g2 0) atTop (nhds 0))
    {a_IR B : ℝ} (ha_IR : 0 < a_IR) (hB_nonneg : 0 ≤ B)
    (m_lat : ℕ → ℝ)
    (hpullback : ∀ j,
      (1 / 2 : ℝ) ^ (F j).strongCouplingEscapeStep *
        su2StrongCouplingLatGap (F j).betaAtEscape ≤ m_lat j)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (C : ℕ → ℕ → ℝ)
    (hdecay : ∀ j n, |C j n| ≤ B * Real.exp (-m_lat j * (n : ℝ))) :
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
      (∀ i, |C_lim i| ≤ B * Real.exp (-M_phys * t i)) :=
  af_rg_to_unconditional_strong_coupling_continuum_mass_gap
    ha_IR hB_nonneg F hg0 hpullback t ht C (fun j _ => hdecay j _)

end MathIR.YM.SU24DBlockOneLoopRGFlowDerivation

#print axioms MathIR.YM.SU24DBlockOneLoopRGFlowDerivation.b0LatDyadic_pos
#print axioms MathIR.YM.SU24DBlockOneLoopRGFlowDerivation.b0LatDyadic_eq
#print axioms MathIR.YM.SU24DBlockOneLoopRGFlowDerivation.derived_g2_step_bounds
#print axioms MathIR.YM.SU24DBlockOneLoopRGFlowDerivation.largeFieldClusterTail_le
#print axioms MathIR.YM.SU24DBlockOneLoopRGFlowDerivation.torus_cluster_prob_le_tail_term
#print axioms MathIR.YM.SU24DBlockOneLoopRGFlowDerivation.exists_uv_beta_threshold_for_one_loop_step
#print axioms MathIR.YM.SU24DBlockOneLoopRGFlowDerivation.mkDerivedAFRGFlow
#print axioms MathIR.YM.SU24DBlockOneLoopRGFlowDerivation.derived_one_loop_rg_continuum_mass_gap
