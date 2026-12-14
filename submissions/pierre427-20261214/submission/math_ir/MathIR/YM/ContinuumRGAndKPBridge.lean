/-
  MathIR/YM/ContinuumRGAndKPBridge.lean
  -------------------------------------
  Continuous real-analysis lift of Yang-Mills Walls 1-2 and Kotecky-Preiss (KP)
  cluster-tail geometry into Mathlib + MathIR (`ℝ`, infinite products, geometric
  series `tsum`, and continuous `intervalIntegral` Ursell functions):

  1. Wall 1 — Continuous Multiscale Block-Spin RG Preservation of OS Reflection
     Positivity (as formalized: preservation of real PSD matrices under the
     congruence `K * W * Kᵀ`; no OS form or block-spin measure is built here):
     - `IsRealPSD`: symmetric real matrices with nonnegative quadratic form
       `∀ v, 0 ≤ dotProduct v (W.mulVec v)`.
     - `rgStep K W := K * W * Kᵀ` and iterated multiscale flow `rgIterate d K W₀ k`.
     - `rgIterate_preserves_isRealPSD`: every RG iterate `W_k` is symmetric real PSD.
     - `checkLDLCert_sound_rgIterate_isRealPSD`: bridges House `RatMat` + `LDLCert`
       (`MathIR.Bridge.MatrixPSD.checkLDLCert_sound_real_psd`) to all multiscale
       real RG iterates `W_k`.

  2. Continuous Infinite Weierstrass RG Persistence:
     - `weierstrass_prod_lower_bound`: for `0 ≤ ε_k ≤ 1`,
       `1 - ∑_{k < N} ε_k ≤ ∏_{k < N} (1 - ε_k)`.
     - `exp_neg_two_mul_le_one_sub`: elementary bound `exp(-2 x) ≤ 1 - x` on `[0, 1/2]`.
     - `summable_rg_prod_exp_lower_bound`: for any summable `ε : ℕ → ℝ` with
       `0 ≤ ε k ≤ 1/2`, `∀ N, exp(-2 * ∑' k, ε k) ≤ ∏ k ∈ Finset.range N, (1 - ε k)`.
     - `continuum_mass_gap_uniform_lower_bound`: if `m 0 > 0` and
       `m (k + 1) ≥ (1 - ε k) * m k` with `0 ≤ ε k ≤ 1/2` and `Summable ε`, then
       `∀ k, m 0 * exp(-2 * ∑' j, ε j) ≤ m k` (strictly positive uniform lower bound).
       Despite the name, `m` and `ε` are arbitrary real sequences: this is a
       product inequality, not a statement about a Yang–Mills mass gap.
     - `fixed_loss_mass_gap_tendsto_zero`: negative control showing that a fixed
       fractional loss `m (k + 1) ≤ (1 - c) * m k` (`0 < c < 1`) drives `m k → 0`.

  3. Exact `1 / μ` Continuous KP Geometric Cluster-Tail Sum (`P0.3-tail-prefactor-inv-mu`):
     - `kp_cluster_tail_tsum_eq`: for `μ > 1`, `ρ > 0`, `μ * ρ < 1`, and `A₀ : ℕ`,
       `∑' n, (1 / μ) * (μ * ρ) ^ (A₀ + n) = (1 / μ) * (μ * ρ) ^ A₀ / (1 - μ * ρ)`.
     - `kp_tail_one_fifth_strictly_underestimates`: for `1 < μ < 5`, replacing `1 / μ`
       with `1 / 5` strictly underestimates the true infinite tail
       (`REFUTED-tail-prefactor-one-fifth`).

  4. Wall 2 — Continuous Real 4-Point Ursell Function & Interacting Non-Triviality:
     - `ursell4R`: connected 4-point Ursell function on `ℝ`.
     - `ursell4R_gaussian_wick_zero`: Gaussian Wick factorization forces `ursell4R = 0`.
     - `orthogonal4_preserves_dotProduct`: `O(4)` / `SO(4)` invariance of Euclidean
       inner products in `ℝ^4`.
     - `unifExpect` via Mathlib `intervalIntegral` on `[-1, 1]`, with exact moments
       `E[1] = 1`, `E[X] = 0`, `E[X^2] = 1/3`, `E[X^4] = 1/5`, yielding
       `ursell4R = -2/15 < 0` (`≠ 0`), rigorously separating continuous bounded-spin
       distributions from Gaussian free fields.

  what_it_does_not_establish:
  - Does NOT construct 4D continuum SU(N) Yang-Mills measure, Balaban's small/large
    field effective actions, or verify that actual 4D lattice gauge RG losses `ε_k`
    are summable (`Summable ε` is an explicit hypothesis here).
  - Does NOT prove the Kotecky-Preiss cluster expansion convergence condition or
    animal-counting bound `N(A) ≤ (1/μ) μ^A` for 4D lattice polymers; it proves the
    exact geometric tail identity and `1/5` refutation given `(μ, ρ, A₀)`.
  - Does NOT construct full 4D interacting Schwinger functions satisfying all
    Osterwalder-Schrader axioms; the `intervalIntegral` Ursell witness establishes
    continuous non-Gaussianity (`U_4 = -2/15 ≠ 0`) for a 1D bounded continuous law
    and `O(4)` invariance of the `ℝ^4` Euclidean quadratic form.
-/

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.Bridge.MatrixPSDBridge

open scoped BigOperators Matrix
open Filter Topology
open MathIR.Core
open MathIR.Bridge.MatrixPSD

namespace MathIR.YM.ContinuumRGAndKP

-- ============================================================================
-- Section 1: Wall 1 — Continuous Multiscale Block-Spin RG & OS Positivity
-- ============================================================================

/-- A real `d × d` matrix `W` is symmetric positive semidefinite (`IsRealPSD`)
    if `Wᵀ = W` and `vᵀ W v ≥ 0` for all `v : Fin d → ℝ`. -/
def IsRealPSD {d : Nat} (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  W.IsSymm ∧ ∀ v : Fin d → ℝ, 0 ≤ dotProduct v (W.mulVec v)

/-- Explicit double-sum formula for the real quadratic form `vᵀ W v`. -/
lemma dotProduct_mulVec_eq_double_sum {d : Nat} (W : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    dotProduct v (W.mulVec v) = ∑ i : Fin d, ∑ j : Fin d, v i * W i j * v j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- One block-spin RG coarsening step `W ↦ K * W * Kᵀ`. -/
def rgStep {d_fine d_coarse : Nat}
    (K : Matrix (Fin d_coarse) (Fin d_fine) ℝ)
    (W : Matrix (Fin d_fine) (Fin d_fine) ℝ) :
    Matrix (Fin d_coarse) (Fin d_coarse) ℝ :=
  K * W * Kᵀ

/-- Congruence identity for one block-spin RG step:
    `vᵀ (K W Kᵀ) v = (Kᵀ v)ᵀ W (Kᵀ v)`. -/
theorem rgStep_quadForm {d_fine d_coarse : Nat}
    (K : Matrix (Fin d_coarse) (Fin d_fine) ℝ)
    (W : Matrix (Fin d_fine) (Fin d_fine) ℝ)
    (v : Fin d_coarse → ℝ) :
    dotProduct v ((rgStep K W).mulVec v) =
      dotProduct (Kᵀ.mulVec v) (W.mulVec (Kᵀ.mulVec v)) := by
  unfold rgStep
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- One block-spin RG step preserves symmetry and real positive semidefiniteness. -/
theorem rgStep_preserves_isRealPSD {d_fine d_coarse : Nat}
    (K : Matrix (Fin d_coarse) (Fin d_fine) ℝ)
    (W : Matrix (Fin d_fine) (Fin d_fine) ℝ)
    (hW : IsRealPSD W) :
    IsRealPSD (rgStep K W) := by
  refine ⟨?_, ?_⟩
  · unfold rgStep Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hW.1.eq, Matrix.mul_assoc]
  · intro v
    rw [rgStep_quadForm]
    exact hW.2 (Kᵀ.mulVec v)

/-- Multiscale iterated block-spin RG flow `W_{k+1} = K_k * W_k * K_kᵀ`. -/
def rgIterate (d : ℕ → ℕ)
    (K : ∀ k : ℕ, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (W₀ : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) :
    ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d k)) ℝ
  | 0 => W₀
  | k + 1 => rgStep (K k) (rgIterate d K W₀ k)

/-- **Wall 1 Multiscale Preservation Theorem:**
    If the initial OS kernel `W₀` is symmetric real PSD, then every multiscale
    block-spin RG iterate `W_k` (`k : ℕ`) is symmetric real PSD. -/
theorem rgIterate_preserves_isRealPSD (d : ℕ → ℕ)
    (K : ∀ k : ℕ, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (W₀ : Matrix (Fin (d 0)) (Fin (d 0)) ℝ)
    (hW₀ : IsRealPSD W₀) :
    ∀ k : ℕ, IsRealPSD (rgIterate d K W₀ k) := by
  intro k
  induction k with
  | zero => exact hW₀
  | succ k ih => exact rgStep_preserves_isRealPSD (K k) (rgIterate d K W₀ k) ih

/-- An accepted `LDLCert` also certifies symmetry of `interpR A`. -/
theorem checkLDLCert_sound_real_symm {n : Nat} (A : RatMat n n) (cert : LDLCert n)
    (hok : checkLDLCert A cert = true) :
    (interpR A).IsSymm := by
  unfold checkLDLCert at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at hok
  rcases hok with ⟨_, hEq⟩
  ext i j
  simp only [Matrix.transpose_apply, interpR]
  have hden_ne : (A.den : ℝ) ≠ 0 := ratMat_den_ne_zero_R A
  have hsc_pos : (0 : ℝ) < (cert.scale : ℝ) := by exact_mod_cast cert.scale_pos
  have hsc_ne : (cert.scale : ℝ) ≠ 0 := ne_of_gt hsc_pos
  have hji : (cert.scale : ℝ) * (A.entries j i : ℝ) =
      ∑ k : Fin n, (cert.L j k : ℝ) * (cert.D k : ℝ) * (cert.L i k : ℝ) := by
    have h := hEq j i
    rw [finSumInt_eq_finset_sum] at h
    exact_mod_cast h
  have hij : (cert.scale : ℝ) * (A.entries i j : ℝ) =
      ∑ k : Fin n, (cert.L i k : ℝ) * (cert.D k : ℝ) * (cert.L j k : ℝ) := by
    have h := hEq i j
    rw [finSumInt_eq_finset_sum] at h
    exact_mod_cast h
  have hsum_eq :
      ∑ k : Fin n, (cert.L j k : ℝ) * (cert.D k : ℝ) * (cert.L i k : ℝ) =
        ∑ k : Fin n, (cert.L i k : ℝ) * (cert.D k : ℝ) * (cert.L j k : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => by ring
  have hentry : (A.entries j i : ℝ) = (A.entries i j : ℝ) :=
    mul_left_cancel₀ hsc_ne (by linarith)
  rw [hentry]

/-- Any House `RatMat` accepted by `checkLDLCert` lowers to a symmetric real PSD matrix. -/
theorem checkLDLCert_sound_isRealPSD {n : Nat} (A : RatMat n n) (cert : LDLCert n)
    (hok : checkLDLCert A cert = true) :
    IsRealPSD (interpR A) := by
  refine ⟨checkLDLCert_sound_real_symm A cert hok, ?_⟩
  intro v
  rw [dotProduct_mulVec_eq_double_sum]
  exact checkLDLCert_sound_real_psd A cert hok v

/-- **House-to-Mathlib Multiscale RG Bridge:**
    If `W₀_rat : RatMat (d 0) (d 0)` is certified by `checkLDLCert W₀_rat cert = true`,
    then every multiscale real RG iterate `rgIterate d K (interpR W₀_rat) k` is
    symmetric real PSD for all `k : ℕ`. -/
theorem checkLDLCert_sound_rgIterate_isRealPSD (d : ℕ → ℕ)
    (K : ∀ k : ℕ, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (W₀_rat : RatMat (d 0) (d 0)) (cert : LDLCert (d 0))
    (hok : checkLDLCert W₀_rat cert = true) :
    ∀ k : ℕ, IsRealPSD (rgIterate d K (interpR W₀_rat) k) :=
  rgIterate_preserves_isRealPSD d K (interpR W₀_rat)
    (checkLDLCert_sound_isRealPSD W₀_rat cert hok)

-- ============================================================================
-- Section 2: Continuous Infinite Weierstrass RG Persistence
-- ============================================================================

/-- **(a) Real Weierstrass Product Lower Bound:**
    For `0 ≤ ε k ≤ 1` (`k < N`), `1 - ∑_{k < N} ε k ≤ ∏_{k < N} (1 - ε k)`. -/
theorem weierstrass_prod_lower_bound (ε : ℕ → ℝ) (N : ℕ)
    (hε : ∀ k < N, 0 ≤ ε k ∧ ε k ≤ 1) :
    1 - ∑ k ∈ Finset.range N, ε k ≤ ∏ k ∈ Finset.range N, (1 - ε k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hprev : ∀ k < N, 0 ≤ ε k ∧ ε k ≤ 1 := fun k hk => hε k (Nat.lt_succ_of_lt hk)
    have hIH := ih hprev
    have hN := hε N (Nat.lt_succ_self N)
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, ε k :=
      Finset.sum_nonneg fun k hk => (hprev k (Finset.mem_range.mp hk)).1
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hmul : (1 - ∑ k ∈ Finset.range N, ε k) * (1 - ε N) ≤
        (∏ k ∈ Finset.range N, (1 - ε k)) * (1 - ε N) :=
      mul_le_mul_of_nonneg_right hIH (by linarith [hN.2])
    have hquad : 1 - (∑ k ∈ Finset.range N, ε k + ε N) ≤
        (1 - ∑ k ∈ Finset.range N, ε k) * (1 - ε N) := by
      have hprod_nn : 0 ≤ (∑ k ∈ Finset.range N, ε k) * ε N :=
        mul_nonneg hsum_nonneg hN.1
      nlinarith
    linarith

/-- **(b1) Elementary Exponential-vs-Linear Bound:**
    For `0 ≤ x ≤ 1/2`, `exp(-2 x) ≤ 1 - x`.
    Proof uses only `1 + 2x ≤ exp(2x)` and `(1 - x)(1 + 2x) = 1 + x(1 - 2x) ≥ 1`. -/
theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have h := Real.add_one_le_exp (2 * x)
    linarith
  have h2 : 1 ≤ (1 - x) * (1 + 2 * x) := by
    nlinarith
  have h3 : (1 - x) * (1 + 2 * x) ≤ (1 - x) * Real.exp (2 * x) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : 1 ≤ (1 - x) * Real.exp (2 * x) := le_trans h2 h3
  have hexp_pos : 0 < Real.exp (-2 * x) := Real.exp_pos (-2 * x)
  have h5 := mul_le_mul_of_nonneg_right h4 (le_of_lt hexp_pos)
  have hcancel : Real.exp (2 * x) * Real.exp (-2 * x) = 1 := by
    rw [← Real.exp_add]
    have : 2 * x + -2 * x = 0 := by ring
    rw [this, Real.exp_zero]
  calc
    Real.exp (-2 * x) = 1 * Real.exp (-2 * x) := (one_mul _).symm
    _ ≤ (1 - x) * Real.exp (2 * x) * Real.exp (-2 * x) := h5
    _ = (1 - x) * (Real.exp (2 * x) * Real.exp (-2 * x)) := by ring
    _ = 1 - x := by rw [hcancel, mul_one]

/-- Finite exponential lower bound for products `∏_{k < N} (1 - ε k)`. -/
theorem finite_rg_prod_exp_lower_bound (ε : ℕ → ℝ) (N : ℕ)
    (hε : ∀ k < N, 0 ≤ ε k ∧ ε k ≤ 1 / 2) :
    Real.exp (-2 * ∑ k ∈ Finset.range N, ε k) ≤ ∏ k ∈ Finset.range N, (1 - ε k) := by
  have hexp_eq :
      Real.exp (-2 * ∑ k ∈ Finset.range N, ε k) =
        ∏ k ∈ Finset.range N, Real.exp (-2 * ε k) := by
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hexp_eq]
  refine Finset.prod_le_prod (fun k _ => le_of_lt (Real.exp_pos _)) ?_
  intro k hk
  have hkN : k < N := Finset.mem_range.mp hk
  exact exp_neg_two_mul_le_one_sub (hε k hkN).1 (hε k hkN).2

/-- **(b2) Infinite Summable RG Product Persistence:**
    If `ε : ℕ → ℝ` satisfies `0 ≤ ε k ≤ 1/2` and `Summable ε`, then every partial
    product `∏_{k < N} (1 - ε k)` is uniformly bounded below by the strictly positive
    constant `exp(-2 * ∑' k, ε k)`. -/
theorem summable_rg_prod_exp_lower_bound (ε : ℕ → ℝ)
    (hε : ∀ k : ℕ, 0 ≤ ε k ∧ ε k ≤ 1 / 2) (hsum : Summable ε) (N : ℕ) :
    Real.exp (-2 * ∑' k, ε k) ≤ ∏ k ∈ Finset.range N, (1 - ε k) := by
  have hle_tsum : ∑ k ∈ Finset.range N, ε k ≤ ∑' k, ε k :=
    hsum.sum_le_tsum (Finset.range N) (fun k _ => (hε k).1)
  have hexp_mono :
      Real.exp (-2 * ∑' k, ε k) ≤ Real.exp (-2 * ∑ k ∈ Finset.range N, ε k) :=
    Real.exp_le_exp.mpr (by linarith)
  exact le_trans hexp_mono (finite_rg_prod_exp_lower_bound ε N (fun k _ => hε k))

/-- **(c) Uniform Continuum Mass-Gap Survival:**
    If a multiscale gap sequence `m : ℕ → ℝ` satisfies `m 0 > 0` and
    `m (k + 1) ≥ (1 - ε k) * m k` with `0 ≤ ε k ≤ 1/2` and `Summable ε`, then
    `m k` is bounded below uniformly in `k` by the strictly positive continuum floor
    `m 0 * exp(-2 * ∑' j, ε j)`. -/
theorem continuum_mass_gap_uniform_lower_bound (m ε : ℕ → ℝ)
    (hm0 : 0 < m 0)
    (hε : ∀ k : ℕ, 0 ≤ ε k ∧ ε k ≤ 1 / 2)
    (hsum : Summable ε)
    (hstep : ∀ k : ℕ, (1 - ε k) * m k ≤ m (k + 1)) :
    0 < m 0 * Real.exp (-2 * ∑' j, ε j) ∧
    ∀ k : ℕ, m 0 * Real.exp (-2 * ∑' j, ε j) ≤ m k := by
  refine ⟨mul_pos hm0 (Real.exp_pos _), ?_⟩
  have hprod_le : ∀ k : ℕ, (∏ j ∈ Finset.range k, (1 - ε j)) * m 0 ≤ m k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      have h1 : 0 ≤ 1 - ε k := by linarith [(hε k).2]
      calc
        (∏ j ∈ Finset.range k, (1 - ε j)) * (1 - ε k) * m 0
            = (1 - ε k) * ((∏ j ∈ Finset.range k, (1 - ε j)) * m 0) := by ring
        _ ≤ (1 - ε k) * m k := mul_le_mul_of_nonneg_left ih h1
        _ ≤ m (k + 1) := hstep k
  intro k
  have hfloor := summable_rg_prod_exp_lower_bound ε hε hsum k
  calc
    m 0 * Real.exp (-2 * ∑' j, ε j)
        = Real.exp (-2 * ∑' j, ε j) * m 0 := by ring
    _ ≤ (∏ j ∈ Finset.range k, (1 - ε j)) * m 0 :=
        mul_le_mul_of_nonneg_right hfloor (le_of_lt hm0)
    _ ≤ m k := hprod_le k

/-- **(d) Negative Control (Non-Summable Fixed Fractional Loss):**
    If `0 ≤ m k` and `m (k + 1) ≤ (1 - c) * m k` for a fixed `0 < c < 1`,
    then `m k → 0` as `k → ∞` (the continuum mass gap collapses). -/
theorem fixed_loss_mass_gap_tendsto_zero (m : ℕ → ℝ) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1)
    (hnn : ∀ k : ℕ, 0 ≤ m k)
    (hstep : ∀ k : ℕ, m (k + 1) ≤ (1 - c) * m k) :
    Tendsto m atTop (𝓝 0) := by
  have hbound : ∀ k : ℕ, m k ≤ (1 - c) ^ k * m 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        m (k + 1) ≤ (1 - c) * m k := hstep k
        _ ≤ (1 - c) * ((1 - c) ^ k * m 0) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - c) ^ (k + 1) * m 0 := by rw [pow_succ']; ring
  have hpow : Tendsto (fun k : ℕ => (1 - c) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hupper : Tendsto (fun k : ℕ => (1 - c) ^ k * m 0) atTop (𝓝 0) := by
    simpa [zero_mul] using hpow.mul_const (m 0)
  exact squeeze_zero hnn hbound hupper

-- ============================================================================
-- Section 3: Exact `1 / μ` Continuous KP Geometric Cluster-Tail Sum
-- ============================================================================

/-- Summability of the infinite KP polymer cluster tail from area `A₀`. -/
theorem kp_cluster_tail_summable {μ ρ : ℝ} (hμ : 1 < μ) (hρ : 0 < ρ)
    (hμρ : μ * ρ < 1) (A₀ : ℕ) :
    Summable (fun n : ℕ => (1 / μ) * (μ * ρ) ^ (A₀ + n)) := by
  have hgeom : Summable (fun n : ℕ => (μ * ρ) ^ n) :=
    summable_geometric_of_lt_one (by positivity) hμρ
  have hrew : (fun n : ℕ => (1 / μ) * (μ * ρ) ^ (A₀ + n)) =
      (fun n : ℕ => ((1 / μ) * (μ * ρ) ^ A₀) * (μ * ρ) ^ n) := by
    ext n
    rw [pow_add]
    ring
  rw [hrew]
  exact hgeom.mul_left ((1 / μ) * (μ * ρ) ^ A₀)

/-- **Exact `1 / μ` Continuous KP Geometric Tail Identity (`P0.3-tail-prefactor-inv-mu`):**
    For `μ > 1`, `ρ > 0`, `μ * ρ < 1`, and any starting area `A₀ : ℕ`:
      `∑' n : ℕ, (1 / μ) * (μ * ρ) ^ (A₀ + n) = (1 / μ) * (μ * ρ) ^ A₀ / (1 - μ * ρ)`. -/
theorem kp_cluster_tail_tsum_eq {μ ρ : ℝ} (hμ : 1 < μ) (hρ : 0 < ρ)
    (hμρ : μ * ρ < 1) (A₀ : ℕ) :
    (∑' (n : ℕ), (1 / μ) * (μ * ρ) ^ (A₀ + n)) =
      (1 / μ) * (μ * ρ) ^ A₀ / (1 - μ * ρ) := by
  have hrew : (fun n : ℕ => (1 / μ) * (μ * ρ) ^ (A₀ + n)) =
      (fun n : ℕ => ((1 / μ) * (μ * ρ) ^ A₀) * (μ * ρ) ^ n) := by
    ext n
    rw [pow_add]
    ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hμρ]
  ring

/-- **Refutation of the `1 / 5` Prefactor (`REFUTED-tail-prefactor-one-fifth`):**
    Whenever `1 < μ < 5` (with `ρ > 0` and `μ * ρ < 1`), replacing the exact prefactor
    `1 / μ` with `1 / 5` strictly underestimates the infinite KP cluster tail. -/
theorem kp_tail_one_fifth_strictly_underestimates {μ ρ : ℝ}
    (hμ1 : 1 < μ) (hμ5 : μ < 5) (hρ : 0 < ρ) (hμρ : μ * ρ < 1) (A₀ : ℕ) :
    (∑' (n : ℕ), (1 / 5 : ℝ) * (μ * ρ) ^ (A₀ + n)) <
      (∑' (n : ℕ), (1 / μ) * (μ * ρ) ^ (A₀ + n)) := by
  have hrew5 : (fun n : ℕ => (1 / 5 : ℝ) * (μ * ρ) ^ (A₀ + n)) =
      (fun n : ℕ => ((1 / 5 : ℝ) * (μ * ρ) ^ A₀) * (μ * ρ) ^ n) := by
    ext n
    rw [pow_add]
    ring
  rw [hrew5, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hμρ,
    kp_cluster_tail_tsum_eq hμ1 hρ hμρ A₀]
  have hinv : (1 / 5 : ℝ) < 1 / μ := by
    rw [one_div_lt_one_div (by norm_num) (by linarith)]
    exact hμ5
  have hpow_pos : 0 < (μ * ρ) ^ A₀ := pow_pos (mul_pos (by linarith) hρ) A₀
  have hden_pos : 0 < 1 - μ * ρ := by linarith
  have hnum : (1 / 5 : ℝ) * (μ * ρ) ^ A₀ < (1 / μ) * (μ * ρ) ^ A₀ :=
    mul_lt_mul_of_pos_right hinv hpow_pos
  calc
    (1 / 5 : ℝ) * (μ * ρ) ^ A₀ * (1 - μ * ρ)⁻¹
        = (1 / 5 : ℝ) * (μ * ρ) ^ A₀ / (1 - μ * ρ) := by ring
    _ < (1 / μ) * (μ * ρ) ^ A₀ / (1 - μ * ρ) :=
        div_lt_div_of_pos_right hnum hden_pos

-- ============================================================================
-- Section 4: Wall 2 — Continuous Real 4-Point Ursell Function & Non-Triviality
-- ============================================================================

/-- Real connected 4-point Ursell function (truncated 4-point Schwinger function):
    `U_4 = S_4 - (S_12 S_34 + S_13 S_24 + S_14 S_23)`. -/
def ursell4R (S4 S12 S34 S13 S24 S14 S23 : ℝ) : ℝ :=
  S4 - (S12 * S34 + S13 * S24 + S14 * S23)

/-- Gaussian Wick factorization forces the connected 4-point Ursell function to vanish. -/
theorem ursell4R_gaussian_wick_zero {S4 S12 S34 S13 S24 S14 S23 : ℝ}
    (hwick : S4 = S12 * S34 + S13 * S24 + S14 * S23) :
    ursell4R S4 S12 S34 S13 S24 S14 S23 = 0 := by
  unfold ursell4R
  linarith

/-- Coincident-point Ursell function reduces to the excess-kurtosis numerator `S4 - 3 S2²`. -/
theorem ursell4R_coincident (S4 S2 : ℝ) :
    ursell4R S4 S2 S2 S2 S2 S2 S2 = S4 - 3 * S2 ^ 2 := by
  unfold ursell4R
  ring

/-- `O(4)` / `SO(4)` invariance of the Euclidean inner product in `ℝ^4`:
    if `Oᵀ * O = 1`, then `(O x) · (O y) = x · y`. -/
theorem orthogonal4_preserves_dotProduct (O : Matrix (Fin 4) (Fin 4) ℝ)
    (hO : Oᵀ * O = 1) (x y : Fin 4 → ℝ) :
    dotProduct (O.mulVec x) (O.mulVec y) = dotProduct x y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO,
    Matrix.one_mulVec]

/-- Continuous uniform probability expectation on `[-1, 1]` via Mathlib `intervalIntegral`:
    `E[f(X)] = (1 / 2) ∫_{-1}^{1} f(x) dx`. -/
noncomputable def unifExpect (f : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..(1 : ℝ), f x

/-- Probability normalization: `E[1] = 1`. -/
theorem unifExpect_one : unifExpect (fun _ => 1) = 1 := by
  unfold unifExpect
  rw [intervalIntegral.integral_const]
  norm_num

/-- Centeredness (`ℤ₂` symmetry): `E[X] = 0`. -/
theorem unifExpect_id : unifExpect (fun x => x) = 0 := by
  unfold unifExpect
  have h : (fun x : ℝ => x) = (fun x : ℝ => x ^ (1 : ℕ)) := by
    ext x
    simp
  rw [h, integral_pow]
  norm_num

/-- Second moment of the continuous uniform distribution on `[-1, 1]`: `E[X²] = 1/3`. -/
theorem unifExpect_sq : unifExpect (fun x => x ^ 2) = 1 / 3 := by
  unfold unifExpect
  rw [integral_pow]
  norm_num

/-- Fourth moment of the continuous uniform distribution on `[-1, 1]`: `E[X⁴] = 1/5`. -/
theorem unifExpect_pow_four : unifExpect (fun x => x ^ 4) = 1 / 5 := by
  unfold unifExpect
  rw [integral_pow]
  norm_num

/-- **Continuous Bounded-Spin Interacting Non-Triviality Witness:**
    For the continuous uniform law on `[-1, 1]`, the connected 4-point Ursell function
    evaluates exactly to `U_4 = 1/5 - 3 * (1/3)² = -2/15 < 0` (hence `≠ 0`),
    rigorously separating bounded continuous spins from Gaussian free fields. -/
theorem unifExpect_ursell4R_eq :
    let S2 := unifExpect (fun x => x ^ 2)
    let S4 := unifExpect (fun x => x ^ 4)
    ursell4R S4 S2 S2 S2 S2 S2 S2 = -2 / 15 := by
  dsimp only
  rw [ursell4R_coincident, unifExpect_sq, unifExpect_pow_four]
  norm_num

theorem unifExpect_ursell4R_ne_zero :
    let S2 := unifExpect (fun x => x ^ 2)
    let S4 := unifExpect (fun x => x ^ 4)
    ursell4R S4 S2 S2 S2 S2 S2 S2 ≠ 0 := by
  dsimp only
  rw [unifExpect_ursell4R_eq]
  norm_num

theorem unifExpect_ursell4R_neg :
    let S2 := unifExpect (fun x => x ^ 2)
    let S4 := unifExpect (fun x => x ^ 4)
    ursell4R S4 S2 S2 S2 S2 S2 S2 < 0 := by
  dsimp only
  rw [unifExpect_ursell4R_eq]
  norm_num

end MathIR.YM.ContinuumRGAndKP
