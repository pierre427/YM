/-
  MathIR/YM/BalabanSmallLargeFieldRGBridge.lean
  ---------------------------------------------
  4D Asymptotic-Freedom Running Coupling & Balaban Small/Large-Field RG Error
  Summability Bridge, plugging directly into
  `MathIR.YM.ContinuumRGAndKP.continuum_mass_gap_uniform_lower_bound`:

  1. 4D `SU(N)` 1-Loop Asymptotic-Freedom Dyadic Running Coupling:
     - `ymBeta0 N := (11 * N) / (48 * π²)`: exact 1-loop 4D `SU(N)` beta-function
       coefficient, strictly positive for all `N ≥ 1` (`ymBeta0_pos`).
     - `gSq b₀ g₀Sq k := g₀Sq / (1 + 2 * b₀ * log 2 * g₀Sq * k)`: dyadic-scale
       1-loop running coupling `g_k²`.
     - Exact properties for `b₀ > 0`, `g₀Sq > 0`:
       `gSq_zero`, `gSq_pos`, `gSq_strictAnti`, `gSq_antitone`,
       `gSq_inv_step` (`g_{k+1}^{-2} - g_k^{-2} = 2 b₀ log 2`),
       `gSq_le_inv_scale` (`g_k² ≤ 1 / (2 b₀ log 2 · k)` for `k ≥ 1`), and
       `gSq_tendsto_zero` (`g_k² → 0` as `k → ∞`, UV asymptotic freedom).

  2. Summability of Perturbative `O(g_k^{2p})` (`p ≥ 2`) & Non-Perturbative
     Large-Field `O(exp(-c / g_k²))` Balaban RG Errors:
     - `summable_gSq_sq`: `Summable (fun k => (gSq b₀ g₀Sq k) ^ 2)` via comparison
       with `C / k²` (`Real.summable_one_div_nat_pow`).
     - `summable_gSq_pow`: `Summable (fun k => (gSq b₀ g₀Sq k) ^ p)` for all `p ≥ 2`.
     - `not_summable_gSq`: negative control proving `¬ Summable (gSq b₀ g₀Sq)` via
       comparison with the harmonic series (`Real.not_summable_one_div_natCast`),
       showing rigorously why 1-loop `O(g_k²)` errors must cancel via RG counterterms
       while 2-loop `O(g_k⁴)` errors are summable.
     - `largeFieldErr_eq_geom`: exact algebraic reduction
       `exp(-c / g_k²) = exp(-c / g₀²) * (exp(-2 c b₀ log 2)) ^ k`.
     - `summable_largeFieldErr` and `tsum_largeFieldErr`: summability and exact
       closed-form geometric sum
       `∑' k, exp(-c / g_k²) = exp(-c / g₀²) / (1 - exp(-2 c b₀ log 2))`.

  3. Direct Plug-In to `ContinuumRGAndKPBridge`:
     - `balabanErr C_pert C_lf c b₀ g₀Sq k := C_pert * (g_k²)² + C_lf * exp(-c / g_k²)`.
     - `summable_balabanErr`, `balabanErr_antitone`, `balabanErr_tendsto_zero`.
     - `balaban_continuum_mass_gap_survival`: plugging directly into
       `ContinuumRGAndKP.continuum_mass_gap_uniform_lower_bound`, any multiscale
       mass-gap sequence `m` with `m 0 > 0`, `(1 - ε k) * m k ≤ m (k + 1)`,
       `0 ≤ ε k ≤ balabanErr ... k`, and `balabanErr ... 0 ≤ 1/2` satisfies the
       explicit strictly positive uniform lower bound
       `∀ k, m 0 * exp(-2 * ∑' j, ε j) ≤ m k`.
     - `balaban_continuum_mass_gap_survival_from_scale`: tail-start version without
       assuming `balabanErr ... 0 ≤ 1/2`; since `balabanErr → 0`, there exists a UV
       scale `k₀` beyond which `balabanErr ... k ≤ 1/2` and `m k₀ > 0` implies
       `∀ k ≥ k₀, m k₀ * exp(-2 * ∑' j, ε (k₀ + j)) ≤ m k`.
     - `suN_balaban_continuum_mass_gap_survival`: specialization to 4D `SU(N)`
       with `b₀ = ymBeta0 N` (`N ≥ 1`).

  what_it_does_not_establish:
  - Does NOT construct 4D lattice or continuum `SU(N)` Yang-Mills measures, Balaban's
    axial-gauge / Landau-gauge block-spin effective actions, or his small-field /
    large-field polymer decompositions.
  - Does NOT prove that the actual per-scale mass-gap loss `ε k` of 4D `SU(N)` lattice
    Yang-Mills obeys the Balaban error bound `ε k ≤ C_pert * g_k⁴ + C_lf * exp(-c / g_k²)`
    or that the running coupling `g_k²` of the interacting 4D theory matches the exact
    1-loop dyadic formula `gSq (ymBeta0 N) g₀Sq k` beyond leading logarithmic order.
  - Does NOT derive `m k₀ > 0` at a starting IR/UV scale `k₀` from the lattice Wilson
    action; positivity at the initial scale and the per-step inequality
    `(1 - ε k) * m k ≤ m (k + 1)` are explicit hypotheses.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.ContinuumRGAndKPBridge

open Filter Topology
open MathIR.YM.ContinuumRGAndKP

namespace MathIR.YM.BalabanSmallLargeFieldRG

-- ============================================================================
-- Section 1: 4D SU(N) 1-Loop Asymptotic-Freedom Dyadic Running Coupling
-- ============================================================================

/-- Exact 1-loop 4D `SU(N)` Yang-Mills beta-function coefficient `b₀ = 11 N / (48 π²)`. -/
noncomputable def ymBeta0 (N : ℕ) : ℝ :=
  (11 * (N : ℝ)) / (48 * Real.pi ^ 2)

/-- For all `N ≥ 1` (in particular `SU(2)` and `SU(3)`), `ymBeta0 N > 0`. -/
theorem ymBeta0_pos {N : ℕ} (hN : 1 ≤ N) : 0 < ymBeta0 N := by
  unfold ymBeta0
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  positivity

theorem ymBeta0_two_pos : 0 < ymBeta0 2 := ymBeta0_pos (by decide)

theorem ymBeta0_three_pos : 0 < ymBeta0 3 := ymBeta0_pos (by decide)

/-- Dyadic-scale 1-loop running coupling squared:
    `g_k² = g₀² / (1 + 2 b₀ (log 2) g₀² k)`. -/
noncomputable def gSq (b₀ g₀Sq : ℝ) (k : ℕ) : ℝ :=
  g₀Sq / (1 + 2 * b₀ * Real.log 2 * g₀Sq * (k : ℝ))

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma gSq_denom_pos {b₀ g₀Sq : ℝ} (hb : 0 < b₀) (hg : 0 < g₀Sq) (k : ℕ) :
    0 < 1 + 2 * b₀ * Real.log 2 * g₀Sq * (k : ℝ) := by
  have hlog : 0 < Real.log 2 := log_two_pos
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  positivity

/-- Initial scale `k = 0`: `g_0² = g₀²`. -/
theorem gSq_zero (b₀ g₀Sq : ℝ) : gSq b₀ g₀Sq 0 = g₀Sq := by
  simp [gSq]

/-- Strict positivity of the running coupling at every dyadic scale `k`. -/
theorem gSq_pos {b₀ g₀Sq : ℝ} (hb : 0 < b₀) (hg : 0 < g₀Sq) (k : ℕ) :
    0 < gSq b₀ g₀Sq k :=
  div_pos hg (gSq_denom_pos hb hg k)

/-- Asymptotic freedom (strict monotonicity): `g_k²` strictly decreases toward the UV. -/
theorem gSq_strictAnti {b₀ g₀Sq : ℝ} (hb : 0 < b₀) (hg : 0 < g₀Sq) :
    StrictAnti (gSq b₀ g₀Sq) := by
  intro i j hij
  unfold gSq
  have hlog : 0 < Real.log 2 := log_two_pos
  have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hden_i : 0 < 1 + 2 * b₀ * Real.log 2 * g₀Sq * (i : ℝ) := gSq_denom_pos hb hg i
  have hcoef : 0 < 2 * b₀ * Real.log 2 * g₀Sq := by positivity
  have hden_lt :
      1 + 2 * b₀ * Real.log 2 * g₀Sq * (i : ℝ) <
        1 + 2 * b₀ * Real.log 2 * g₀Sq * (j : ℝ) := by
    nlinarith
  exact div_lt_div_of_pos_left hg hden_i hden_lt

/-- Asymptotic freedom: `g_k²` is antitone in the dyadic UV scale `k`. -/
theorem gSq_antitone {b₀ g₀Sq : ℝ} (hb : 0 < b₀) (hg : 0 < g₀Sq) :
    Antitone (gSq b₀ g₀Sq) :=
  (gSq_strictAnti hb hg).antitone

/-- Exact 1-loop RG step in inverse coupling:
    `(g_{k+1}²)⁻¹ - (g_k²)⁻¹ = 2 b₀ log 2`. -/
theorem gSq_inv_step {b₀ g₀Sq : ℝ} (hb : 0 < b₀) (hg : 0 < g₀Sq) (k : ℕ) :
    (gSq b₀ g₀Sq (k + 1))⁻¹ - (gSq b₀ g₀Sq k)⁻¹ = 2 * b₀ * Real.log 2 := by
  unfold gSq
  have hg_ne : g₀Sq ≠ 0 := ne_of_gt hg
  have hden_k : 1 + 2 * b₀ * Real.log 2 * g₀Sq * (k : ℝ) ≠ 0 :=
    ne_of_gt (gSq_denom_pos hb hg k)
  have hden_k1 : 1 + 2 * b₀ * Real.log 2 * g₀Sq * ((k + 1 : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (gSq_denom_pos hb hg (k + 1))
  rw [inv_div, inv_div]
  push_cast
  field_simp [hg_ne]
  ring

/-- Inverse-scale upper bound for `k ≥ 1`:
    `g_k² ≤ 1 / (2 b₀ (log 2) k)`. -/
theorem gSq_le_inv_scale {b₀ g₀Sq : ℝ} (hb : 0 < b₀) (hg : 0 < g₀Sq)
    {k : ℕ} (hk : 1 ≤ k) :
    gSq b₀ g₀Sq k ≤ 1 / (2 * b₀ * Real.log 2 * (k : ℝ)) := by
  unfold gSq
  have hlog : 0 < Real.log 2 := log_two_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hden_pos : 0 < 1 + 2 * b₀ * Real.log 2 * g₀Sq * (k : ℝ) := gSq_denom_pos hb hg k
  have hrhs_den_pos : 0 < 2 * b₀ * Real.log 2 * (k : ℝ) := by positivity
  rw [div_le_div_iff₀ hden_pos hrhs_den_pos]
  nlinarith

/-- Exact UV asymptotic freedom: `g_k² → 0` as `k → ∞`. -/
theorem gSq_tendsto_zero {b₀ g₀Sq : ℝ} (hb : 0 < b₀) (hg : 0 < g₀Sq) :
    Tendsto (gSq b₀ g₀Sq) atTop (𝓝 0) := by
  have hlog : 0 < Real.log 2 := log_two_pos
  have hc_pos : 0 < 2 * b₀ * Real.log 2 := by positivity
  have hupper : Tendsto (fun k : ℕ => (1 / (2 * b₀ * Real.log 2)) * ((k : ℝ)⁻¹)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [mul_zero] using hinv.const_mul (1 / (2 * b₀ * Real.log 2))
  refine squeeze_zero' (Eventually.of_forall fun k => le_of_lt (gSq_pos hb hg k)) ?_ hupper
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  calc
    gSq b₀ g₀Sq k ≤ 1 / (2 * b₀ * Real.log 2 * (k : ℝ)) := gSq_le_inv_scale hb hg hk
    _ = (1 / (2 * b₀ * Real.log 2)) * ((k : ℝ)⁻¹) := by
        rw [one_div, one_div, mul_inv]

-- ============================================================================
-- Section 2: Summability of Perturbative O(g_k^{2p}) & Large-Field RG Errors
-- ============================================================================

/-- **Perturbative `O(g_k⁴)` Summability:**
    For `b₀ > 0`, `g₀Sq > 0`, the 2-loop perturbative RG error `(g_k²)²` is summable. -/
theorem summable_gSq_sq {b₀ g₀Sq : ℝ} (hb : 0 < b₀) (hg : 0 < g₀Sq) :
    Summable (fun k : ℕ => (gSq b₀ g₀Sq k) ^ 2) := by
  have hlog : 0 < Real.log 2 := log_two_pos
  have hp2 : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hdom : Summable (fun k : ℕ =>
      (1 / (2 * b₀ * Real.log 2)) ^ 2 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    have hshift : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr hp2
    exact hshift.mul_left ((1 / (2 * b₀ * Real.log 2)) ^ 2)
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) ?_ hdom
  intro k
  have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hle : gSq b₀ g₀Sq (k + 1) ≤ 1 / (2 * b₀ * Real.log 2 * ((k + 1 : ℕ) : ℝ)) :=
    gSq_le_inv_scale hb hg hk1
  have hsq : (gSq b₀ g₀Sq (k + 1)) ^ 2 ≤ (1 / (2 * b₀ * Real.log 2 * ((k + 1 : ℕ) : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt (gSq_pos hb hg (k + 1))) hle 2
  calc
    (gSq b₀ g₀Sq (k + 1)) ^ 2
        ≤ (1 / (2 * b₀ * Real.log 2 * ((k + 1 : ℕ) : ℝ))) ^ 2 := hsq
    _ = (1 / (2 * b₀ * Real.log 2)) ^ 2 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
        ring

/-- **Higher-Loop `O(g_k^{2p})` (`p ≥ 2`) Summability:**
    For every `p ≥ 2`, `(g_k²)^p` is summable. -/
theorem summable_gSq_pow {b₀ g₀Sq : ℝ} (hb : 0 < b₀) (hg : 0 < g₀Sq)
    {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun k : ℕ => (gSq b₀ g₀Sq k) ^ p) := by
  have hdom : Summable (fun k : ℕ => g₀Sq ^ (p - 2) * (gSq b₀ g₀Sq k) ^ 2) :=
    (summable_gSq_sq hb hg).mul_left (g₀Sq ^ (p - 2))
  refine Summable.of_nonneg_of_le
    (fun k => pow_nonneg (le_of_lt (gSq_pos hb hg k)) p) ?_ hdom
  intro k
  have hle0 : gSq b₀ g₀Sq k ≤ g₀Sq := by
    simpa [gSq_zero] using gSq_antitone hb hg (Nat.zero_le k)
  have hsplit : p = (p - 2) + 2 := (Nat.sub_add_cancel hp).symm
  conv_lhs => rw [hsplit, pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (le_of_lt (gSq_pos hb hg k)) hle0 (p - 2))
    (sq_nonneg _)

/-- **Negative Control (1-Loop `O(g_k²)` Non-Summability):**
    The bare 1-loop running coupling `g_k²` is NOT summable (harmonic divergence),
    showing rigorously why 1-loop `O(g_k²)` terms must cancel via RG counterterms
    while 2-loop `O(g_k⁴)` terms are summable. -/
theorem not_summable_gSq {b₀ g₀Sq : ℝ} (hb : 0 < b₀) (hg : 0 < g₀Sq) :
    ¬ Summable (fun k : ℕ => gSq b₀ g₀Sq k) := by
  intro hsum
  have hlog : 0 < Real.log 2 := log_two_pos
  set A : ℝ := 2 * b₀ * Real.log 2 * g₀Sq with hA_def
  have hA_pos : 0 < A := by positivity
  set c : ℝ := g₀Sq / (1 + A) with hc_def
  have hc_pos : 0 < c := div_pos hg (by linarith)
  have hbound : ∀ k : ℕ, c * ((1 : ℝ) / (k : ℝ)) ≤ gSq b₀ g₀Sq k := by
    intro k
    cases k with
    | zero =>
      simp only [Nat.cast_zero, div_zero, mul_zero]
      exact le_of_lt (gSq_pos hb hg 0)
    | succ n =>
      have hk1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have hk_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
      have hden_pos : 0 < 1 + A * ((n + 1 : ℕ) : ℝ) := by positivity
      have hden_le : 1 + A * ((n + 1 : ℕ) : ℝ) ≤ (1 + A) * ((n + 1 : ℕ) : ℝ) := by
        nlinarith
      unfold gSq
      rw [← hA_def, hc_def]
      have hrew : g₀Sq / (1 + A) * (1 / ((n + 1 : ℕ) : ℝ)) =
          g₀Sq / ((1 + A) * ((n + 1 : ℕ) : ℝ)) := by
        rw [div_mul_div_comm, mul_one]
      rw [hrew]
      exact div_le_div_of_nonneg_left (le_of_lt hg) hden_pos hden_le
  have hsum_c : Summable (fun k : ℕ => c * ((1 : ℝ) / (k : ℝ))) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (le_of_lt hc_pos) (div_nonneg zero_le_one (Nat.cast_nonneg k)))
      hbound hsum
  have hsum_harm : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ)) := by
    have h := hsum_c.mul_left c⁻¹
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    simpa [inv_mul_cancel_left₀ hc_ne] using h
  exact Real.not_summable_one_div_natCast hsum_harm

/-- **Exact Geometric Reduction of Non-Perturbative Large-Field Errors:**
    `exp(-c / g_k²) = exp(-c / g₀²) * (exp(-2 c b₀ log 2)) ^ k`. -/
theorem largeFieldErr_eq_geom {c b₀ g₀Sq : ℝ} (hb : 0 < b₀) (hg : 0 < g₀Sq) (k : ℕ) :
    Real.exp (-c / gSq b₀ g₀Sq k) =
      Real.exp (-c / g₀Sq) * (Real.exp (-2 * c * b₀ * Real.log 2)) ^ k := by
  unfold gSq
  have hg_ne : g₀Sq ≠ 0 := ne_of_gt hg
  have hden_ne : 1 + 2 * b₀ * Real.log 2 * g₀Sq * (k : ℝ) ≠ 0 :=
    ne_of_gt (gSq_denom_pos hb hg k)
  have hexp_arg :
      -c / (g₀Sq / (1 + 2 * b₀ * Real.log 2 * g₀Sq * (k : ℝ))) =
        (-c / g₀Sq) + (k : ℝ) * (-2 * c * b₀ * Real.log 2) := by
    field_simp [hg_ne, hden_ne]
    ring
  rw [hexp_arg, Real.exp_add, Real.exp_nat_mul]

/-- **Summability of Non-Perturbative Large-Field Errors `O(exp(-c / g_k²))`:**
    For any `c > 0`, `b₀ > 0`, `g₀Sq > 0`, `exp(-c / g_k²)` is summable. -/
theorem summable_largeFieldErr {c b₀ g₀Sq : ℝ}
    (hc : 0 < c) (hb : 0 < b₀) (hg : 0 < g₀Sq) :
    Summable (fun k : ℕ => Real.exp (-c / gSq b₀ g₀Sq k)) := by
  have hlog : 0 < Real.log 2 := log_two_pos
  have hr_nn : 0 ≤ Real.exp (-2 * c * b₀ * Real.log 2) := le_of_lt (Real.exp_pos _)
  have hr_lt : Real.exp (-2 * c * b₀ * Real.log 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith [mul_pos (mul_pos hc hb) hlog]
  have hgeom : Summable (fun k : ℕ => (Real.exp (-2 * c * b₀ * Real.log 2)) ^ k) :=
    summable_geometric_of_lt_one hr_nn hr_lt
  have hrew : (fun k : ℕ => Real.exp (-c / gSq b₀ g₀Sq k)) =
      (fun k : ℕ => Real.exp (-c / g₀Sq) * (Real.exp (-2 * c * b₀ * Real.log 2)) ^ k) := by
    ext k
    exact largeFieldErr_eq_geom hb hg k
  rw [hrew]
  exact hgeom.mul_left (Real.exp (-c / g₀Sq))

/-- **Exact Closed-Form Sum of Non-Perturbative Large-Field Errors:**
    `∑' k, exp(-c / g_k²) = exp(-c / g₀²) / (1 - exp(-2 c b₀ log 2))`. -/
theorem tsum_largeFieldErr {c b₀ g₀Sq : ℝ}
    (hc : 0 < c) (hb : 0 < b₀) (hg : 0 < g₀Sq) :
    (∑' k : ℕ, Real.exp (-c / gSq b₀ g₀Sq k)) =
      Real.exp (-c / g₀Sq) / (1 - Real.exp (-2 * c * b₀ * Real.log 2)) := by
  have hlog : 0 < Real.log 2 := log_two_pos
  have hr_nn : 0 ≤ Real.exp (-2 * c * b₀ * Real.log 2) := le_of_lt (Real.exp_pos _)
  have hr_lt : Real.exp (-2 * c * b₀ * Real.log 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith [mul_pos (mul_pos hc hb) hlog]
  have hrew : (fun k : ℕ => Real.exp (-c / gSq b₀ g₀Sq k)) =
      (fun k : ℕ => Real.exp (-c / g₀Sq) * (Real.exp (-2 * c * b₀ * Real.log 2)) ^ k) := by
    ext k
    exact largeFieldErr_eq_geom hb hg k
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, ← div_eq_mul_inv]

-- ============================================================================
-- Section 3: Direct Plug-In to ContinuumRGAndKPBridge (Mass-Gap Survival)
-- ============================================================================

/-- Combined Balaban per-scale RG error:
    2-loop perturbative small-field `C_pert * (g_k²)²` plus
    non-perturbative large-field `C_lf * exp(-c / g_k²)`. -/
noncomputable def balabanErr (C_pert C_lf c b₀ g₀Sq : ℝ) (k : ℕ) : ℝ :=
  C_pert * (gSq b₀ g₀Sq k) ^ 2 + C_lf * Real.exp (-c / gSq b₀ g₀Sq k)

theorem balabanErr_nonneg {C_pert C_lf c b₀ g₀Sq : ℝ}
    (hCp : 0 ≤ C_pert) (hClf : 0 ≤ C_lf) (k : ℕ) :
    0 ≤ balabanErr C_pert C_lf c b₀ g₀Sq k := by
  unfold balabanErr
  have h1 : 0 ≤ C_pert * (gSq b₀ g₀Sq k) ^ 2 := mul_nonneg hCp (sq_nonneg _)
  have h2 : 0 ≤ C_lf * Real.exp (-c / gSq b₀ g₀Sq k) := mul_nonneg hClf (le_of_lt (Real.exp_pos _))
  linarith

/-- `balabanErr` is antitone in the UV scale `k` (both small-field and large-field
    errors decrease monotonically toward the UV). -/
theorem balabanErr_antitone {C_pert C_lf c b₀ g₀Sq : ℝ}
    (hCp : 0 ≤ C_pert) (hClf : 0 ≤ C_lf) (hc : 0 < c) (hb : 0 < b₀) (hg : 0 < g₀Sq) :
    Antitone (balabanErr C_pert C_lf c b₀ g₀Sq) := by
  intro i j hij
  unfold balabanErr
  have hg_le : gSq b₀ g₀Sq j ≤ gSq b₀ g₀Sq i := gSq_antitone hb hg hij
  have hgj_pos : 0 < gSq b₀ g₀Sq j := gSq_pos hb hg j
  have hsq_le : (gSq b₀ g₀Sq j) ^ 2 ≤ (gSq b₀ g₀Sq i) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hgj_pos) hg_le 2
  have h1 : C_pert * (gSq b₀ g₀Sq j) ^ 2 ≤ C_pert * (gSq b₀ g₀Sq i) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq_le hCp
  have hdiv_le : c / gSq b₀ g₀Sq i ≤ c / gSq b₀ g₀Sq j :=
    div_le_div_of_nonneg_left (le_of_lt hc) hgj_pos hg_le
  have hexp_le : Real.exp (-c / gSq b₀ g₀Sq j) ≤ Real.exp (-c / gSq b₀ g₀Sq i) := by
    apply Real.exp_le_exp.mpr
    have hneg_i : -c / gSq b₀ g₀Sq i = -(c / gSq b₀ g₀Sq i) := neg_div _ _
    have hneg_j : -c / gSq b₀ g₀Sq j = -(c / gSq b₀ g₀Sq j) := neg_div _ _
    linarith
  have h2 : C_lf * Real.exp (-c / gSq b₀ g₀Sq j) ≤ C_lf * Real.exp (-c / gSq b₀ g₀Sq i) :=
    mul_le_mul_of_nonneg_left hexp_le hClf
  linarith

/-- **Summability of the Combined Balaban Small + Large-Field RG Error:**
    For `C_pert ≥ 0`, `C_lf ≥ 0`, `c > 0`, `b₀ > 0`, `g₀Sq > 0`,
    `∑_k (C_pert * g_k⁴ + C_lf * exp(-c / g_k²)) < ∞`. -/
theorem summable_balabanErr {C_pert C_lf c b₀ g₀Sq : ℝ}
    (hc : 0 < c) (hb : 0 < b₀) (hg : 0 < g₀Sq) :
    Summable (balabanErr C_pert C_lf c b₀ g₀Sq) := by
  unfold balabanErr
  exact ((summable_gSq_sq hb hg).mul_left C_pert).add
    ((summable_largeFieldErr hc hb hg).mul_left C_lf)

/-- The combined Balaban per-scale RG error tends to `0` in the UV limit `k → ∞`. -/
theorem balabanErr_tendsto_zero {C_pert C_lf c b₀ g₀Sq : ℝ}
    (hc : 0 < c) (hb : 0 < b₀) (hg : 0 < g₀Sq) :
    Tendsto (balabanErr C_pert C_lf c b₀ g₀Sq) atTop (𝓝 0) :=
  (summable_balabanErr hc hb hg).tendsto_atTop_zero

/-- **Continuum Mass-Gap Survival under Balaban Small + Large-Field Bounds:**
    Plugs directly into `ContinuumRGAndKP.continuum_mass_gap_uniform_lower_bound`.
    If `m 0 > 0`, `(1 - ε k) * m k ≤ m (k + 1)`, `0 ≤ ε k ≤ balabanErr ... k`,
    and `balabanErr ... 0 ≤ 1 / 2`, then `m k` is bounded below uniformly in `k`
    by the explicit strictly positive constant `m 0 * exp(-2 * ∑' j, ε j)`. -/
theorem balaban_continuum_mass_gap_survival
    {C_pert C_lf c b₀ g₀Sq : ℝ}
    (hCp : 0 ≤ C_pert) (hClf : 0 ≤ C_lf) (hc : 0 < c) (hb : 0 < b₀) (hg : 0 < g₀Sq)
    (h0_le : balabanErr C_pert C_lf c b₀ g₀Sq 0 ≤ 1 / 2)
    (m ε : ℕ → ℝ)
    (hm0 : 0 < m 0)
    (hε_nn : ∀ k : ℕ, 0 ≤ ε k)
    (hε_le : ∀ k : ℕ, ε k ≤ balabanErr C_pert C_lf c b₀ g₀Sq k)
    (hstep : ∀ k : ℕ, (1 - ε k) * m k ≤ m (k + 1)) :
    0 < m 0 * Real.exp (-2 * ∑' j, ε j) ∧
    ∀ k : ℕ, m 0 * Real.exp (-2 * ∑' j, ε j) ≤ m k := by
  have hsum_ε : Summable ε :=
    Summable.of_nonneg_of_le hε_nn hε_le (summable_balabanErr hc hb hg)
  have hε_bounds : ∀ k : ℕ, 0 ≤ ε k ∧ ε k ≤ 1 / 2 := by
    intro k
    refine ⟨hε_nn k, ?_⟩
    exact le_trans (hε_le k)
      (le_trans (balabanErr_antitone hCp hClf hc hb hg (Nat.zero_le k)) h0_le)
  exact continuum_mass_gap_uniform_lower_bound m ε hm0 hε_bounds hsum_ε hstep

/-- Existential form of `balaban_continuum_mass_gap_survival`. -/
theorem balaban_continuum_mass_gap_survival_exists
    {C_pert C_lf c b₀ g₀Sq : ℝ}
    (hCp : 0 ≤ C_pert) (hClf : 0 ≤ C_lf) (hc : 0 < c) (hb : 0 < b₀) (hg : 0 < g₀Sq)
    (h0_le : balabanErr C_pert C_lf c b₀ g₀Sq 0 ≤ 1 / 2)
    (m ε : ℕ → ℝ)
    (hm0 : 0 < m 0)
    (hε_nn : ∀ k : ℕ, 0 ≤ ε k)
    (hε_le : ∀ k : ℕ, ε k ≤ balabanErr C_pert C_lf c b₀ g₀Sq k)
    (hstep : ∀ k : ℕ, (1 - ε k) * m k ≤ m (k + 1)) :
    ∃ m_inf > 0, ∀ k : ℕ, m_inf ≤ m k := by
  have h := balaban_continuum_mass_gap_survival hCp hClf hc hb hg h0_le m ε hm0 hε_nn hε_le hstep
  exact ⟨m 0 * Real.exp (-2 * ∑' j, ε j), h.1, h.2⟩

/-- **Tail-Start UV Scale Existence:**
    Even without assuming `balabanErr ... 0 ≤ 1/2`, asymptotic freedom forces
    `balabanErr ... k ≤ 1/2` for all sufficiently large UV scales `k ≥ k₀`. -/
theorem exists_uv_scale_balabanErr_le_half
    {C_pert C_lf c b₀ g₀Sq : ℝ}
    (hc : 0 < c) (hb : 0 < b₀) (hg : 0 < g₀Sq) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, balabanErr C_pert C_lf c b₀ g₀Sq k ≤ 1 / 2 := by
  have htend : Tendsto (balabanErr C_pert C_lf c b₀ g₀Sq) atTop (𝓝 0) :=
    balabanErr_tendsto_zero hc hb hg
  have hev : ∀ᶠ k in atTop, balabanErr C_pert C_lf c b₀ g₀Sq k < 1 / 2 :=
    htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rcases Filter.eventually_atTop.mp hev with ⟨k₀, hk₀⟩
  exact ⟨k₀, fun k hk => le_of_lt (hk₀ k hk)⟩

/-- **Tail-Start Continuum Mass-Gap Survival (No Smallness Hypothesis at `k = 0`):**
    Without assuming `balabanErr ... 0 ≤ 1 / 2`, there exists a UV scale `k₀ : ℕ`
    such that `balabanErr ... k ≤ 1 / 2` for all `k ≥ k₀`, and for any multiscale
    mass-gap sequence `m` with `m k₀ > 0` and `(1 - ε k) * m k ≤ m (k + 1)`
    (`0 ≤ ε k ≤ balabanErr ... k`), `m k` is bounded below uniformly for all `k ≥ k₀`
    by the strictly positive constant `m k₀ * exp(-2 * ∑' j, ε (k₀ + j))`. -/
theorem balaban_continuum_mass_gap_survival_from_scale
    {C_pert C_lf c b₀ g₀Sq : ℝ}
    (hc : 0 < c) (hb : 0 < b₀) (hg : 0 < g₀Sq) :
    ∃ k₀ : ℕ,
      (∀ k ≥ k₀, balabanErr C_pert C_lf c b₀ g₀Sq k ≤ 1 / 2) ∧
      ∀ (m ε : ℕ → ℝ),
        0 < m k₀ →
        (∀ k : ℕ, 0 ≤ ε k) →
        (∀ k : ℕ, ε k ≤ balabanErr C_pert C_lf c b₀ g₀Sq k) →
        (∀ k : ℕ, (1 - ε k) * m k ≤ m (k + 1)) →
        0 < m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ∧
        ∀ k ≥ k₀, m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ≤ m k := by
  rcases exists_uv_scale_balabanErr_le_half (C_pert := C_pert) (C_lf := C_lf) hc hb hg with ⟨k₀, hk₀⟩
  refine ⟨k₀, hk₀, ?_⟩
  intro m ε hmk₀ hε_nn hε_le hstep
  have hsum_ε : Summable ε :=
    Summable.of_nonneg_of_le hε_nn hε_le (summable_balabanErr hc hb hg)
  have hsum_shift : Summable (fun j : ℕ => ε (k₀ + j)) := by
    have h := (summable_nat_add_iff k₀).mpr hsum_ε
    simpa [Nat.add_comm] using h
  have hε_shift_bounds : ∀ j : ℕ, 0 ≤ ε (k₀ + j) ∧ ε (k₀ + j) ≤ 1 / 2 := by
    intro j
    refine ⟨hε_nn (k₀ + j), ?_⟩
    exact le_trans (hε_le (k₀ + j)) (hk₀ (k₀ + j) (Nat.le_add_right k₀ j))
  have hstep_shift : ∀ j : ℕ, (1 - ε (k₀ + j)) * m (k₀ + j) ≤ m (k₀ + (j + 1)) := by
    intro j
    simpa [Nat.add_assoc] using hstep (k₀ + j)
  have hbase :=
    continuum_mass_gap_uniform_lower_bound
      (fun j => m (k₀ + j)) (fun j => ε (k₀ + j))
      (by simpa using hmk₀) hε_shift_bounds hsum_shift hstep_shift
  refine ⟨by simpa using hbase.1, ?_⟩
  intro k hk
  have hrew : k₀ + (k - k₀) = k := Nat.add_sub_of_le hk
  have hbound := hbase.2 (k - k₀)
  simpa [hrew] using hbound

/-- **4D `SU(N)` Specialization (`N ≥ 1`, `b₀ = 11 N / (48 π²)`):**
    Tail-start continuum mass-gap survival using the exact 1-loop 4D `SU(N)`
    asymptotic-freedom coefficient `ymBeta0 N`. -/
theorem suN_balaban_continuum_mass_gap_survival
    {N : ℕ} (hN : 1 ≤ N) {C_pert C_lf c g₀Sq : ℝ}
    (hc : 0 < c) (hg : 0 < g₀Sq) :
    ∃ k₀ : ℕ,
      (∀ k ≥ k₀, balabanErr C_pert C_lf c (ymBeta0 N) g₀Sq k ≤ 1 / 2) ∧
      ∀ (m ε : ℕ → ℝ),
        0 < m k₀ →
        (∀ k : ℕ, 0 ≤ ε k) →
        (∀ k : ℕ, ε k ≤ balabanErr C_pert C_lf c (ymBeta0 N) g₀Sq k) →
        (∀ k : ℕ, (1 - ε k) * m k ≤ m (k + 1)) →
        0 < m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ∧
        ∀ k ≥ k₀, m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ≤ m k :=
  balaban_continuum_mass_gap_survival_from_scale hc (ymBeta0_pos hN) hg

end MathIR.YM.BalabanSmallLargeFieldRG
