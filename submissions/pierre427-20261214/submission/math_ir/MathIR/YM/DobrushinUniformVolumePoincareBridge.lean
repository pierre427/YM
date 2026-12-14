/-
  MathIR/YM/DobrushinUniformVolumePoincareBridge.lean
  ---------------------------------------------------
  Uniform-in-Volume Poincaré Inequality, Spectral Gap, and Exponential Spatial
  Decay of Correlations under Coarse-Block Dobrushin Contraction.

  Mathematical scope (exploratory_research — Yang–Mills P0.4 foundations):
    Overcomes the single-block Holley–Stroock `exp (2 * β * P)` volume wall in
    `S3PoincareTensorizationBridge` by proving that fixed-size coarse blocks
    with local Poincaré constant `C_blk = C₀ * exp (2 * β * P)` coupled via a
    volume-independent Dobrushin contraction `0 ≤ ρ < 1` yield:
      (i)   a volume-independent Poincaré constant `C_unif = C_blk / (1 - ρ)^2`
            and strictly positive volume-independent spectral gap
            `γ_unif = (1 - ρ)^2 / C_blk`,
      (ii)  exact equivalence between Hilbert-space spectral contraction on `1⊥`
            and the discrete Dirichlet-form Poincaré inequality, and
      (iii) volume-independent Neumann influence bounds (unweighted, weighted,
            and two-zone boundary-aware) and volume-independent exponential
            spatial decay of block-to-block influence for finite-range
            interactions.

    1. **Hilbert-Space Spectral-Gap ↔ Poincaré Equivalence:**
       - `varH`, `dirForm`: variance `‖f - ⟪u, f⟫ • u‖²` and Dirichlet form
         `⟪f, f - P f⟫` on a real inner product space `H` with unit vector `u`.
       - `dirForm_centerH`: invariance `dirForm P f = dirForm P (f - ⟪u, f⟫ • u)`
         for symmetric `P` fixing `u` (`P u = u`).
       - `poincare_of_spectral_contraction`: if `∀ g ∈ u⊥, ‖P g‖ ≤ (1 - γ) * ‖g‖`,
         then `γ * varH u f ≤ dirForm P f` (and `varH u f ≤ (1 / γ) * dirForm P f`
         for `0 < γ`).
       - `spectral_contraction_of_poincare_pos`: conversely, if `P` is symmetric,
         positive semidefinite (`∀ x, 0 ≤ ⟪x, P x⟫`), `P u = u`, `0 ≤ γ ≤ 1`,
         and `∀ f, γ * varH u f ≤ dirForm P f`, then `‖P g‖ ≤ (1 - γ) * ‖g‖`
         for all `g ∈ u⊥` (proved via the positive-semidefinite Cauchy–Schwarz
         inequality `⟪x, P y⟫² ≤ ⟪x, P x⟫ * ⟪y, P y⟫`).
       - `varH_pow_le`: iterative variance decay
         `varH u ((P ^ k) f) ≤ (1 - γ)^(2k) * varH u f`.

    2. **Uniform-in-Volume Dobrushin Neumann Bounds (Unweighted, Weighted, Two-Zone):**
       - `dobrushin_uniform_osc_decay`: `‖(A ^ k).mulVec δ‖ ≤ ρ ^ k * ‖δ‖`
         (uniform in block count `N`).
       - `weighted_dobrushin_neumann_uniform_bound`:
         `‖(∑ k < K, A ^ k).mulVec δ‖_w ≤ (1 / (1 - ρ)) * ‖δ‖_w` for any
         positive weight `w` with `∑ j, A i j * w j ≤ ρ * w i` (`0 ≤ ρ < 1`).
       - `dobrushin_neumann_uniform_bound`: unweighted specialization
         `‖(∑ k < K, A ^ k).mulVec δ‖ ≤ (1 / (1 - ρ)) * ‖δ‖` (independent of
         both `N` and `K`).
       - `twoZone_dobrushin_neumann_uniform_bound`: two-zone boundary-aware
         upgrade via `CoarseBlockHolleyStroock.twoZoneWeight`.

    3. **Schur Test, `ℓ²` Dobrushin–Marton Recursion & Volume-Independent Spectral Gap:**
       - `schur_l2_contraction`: for nonnegative `A : Matrix (Fin N) (Fin N) ℝ`
         with row sums `≤ ρ_r` and column sums `≤ ρ_c`,
         `∑ i, ((A.mulVec x) i)^2 ≤ ρ_r * ρ_c * ∑ j, (x j)^2`.
       - `dobrushin_l2_osc_recursion_bound`: if `0 ≤ d i ≤ g i + (A.mulVec d) i`
         and `A` has row & column sums `≤ ρ` (`0 ≤ ρ < 1`), then
         `∑ i, (d i)^2 ≤ (1 / (1 - ρ)^2) * ∑ i, (g i)^2` (independent of `N`).
       - `dobrushin_l2_uniform_poincare_constant`: under local block Poincaré
         constant `C_blk > 0` and Dobrushin recursion with `0 ≤ ρ < 1`,
         `Var(f) ≤ (C_blk / (1 - ρ)^2) * ∑ i, E[Γ_i f]`.
       - `wilson_uniform_volume_poincare_and_gap`: combines the fixed-block
         Wilson Holley–Stroock constant `C_blk = C₀ * exp (2 * β * P)` from
         `S3PoincareTensorization` with `0 ≤ ρ < 1` to yield a strictly positive,
         `N`-independent spectral gap
         `γ_unif = (1 - ρ)^2 / (C₀ * exp (2 * β * P)) > 0`.

    4. **Finite-Range Block Influence → Exponential Spatial Decay of Correlations:**
       - `finite_range_pow_eq_zero`: if `A i j = 0` whenever `dist i j > R`,
         then `(A ^ k) i j = 0` whenever `dist i j > k * R`.
       - `weighted_finite_range_neumann_exp_decay` &
         `finite_range_neumann_exp_decay`: for `0 < R` and `0 ≤ ρ < 1`,
         `(∑ k < K, A ^ k) i j ≤ ρ ^ (dist i j / R) / (1 - ρ)` (and weighted
         factor `w i / w j`), completely independent of `N` and `K`.
       - `finite_range_neumann_exp_rate`: for `0 < ρ < 1`, explicit exponential
         decay `exp (- Real.log (1 / ρ) * (dist i j / R : ℕ)) / (1 - ρ)` with
         strictly positive spatial decay rate `Real.log (1 / ρ) > 0`.

  what_it_does_not_establish:
    - Does not construct the 4D `SU(2)` Wilson lattice gauge measure on a
      lattice of `N` coarse blocks or verify that the concrete block-to-block
      Dobrushin interdependence matrix `A` of 4D `SU(2)` Wilson gauge theory
      satisfies `ρ < 1` at arbitrary coupling `β > 0` (in particular, it does
      not discharge the weak-coupling / small-`a` renormalization group step).
    - Does not derive the block-oscillation recursion `d i ≤ g i + (A.mulVec d) i`
      from conditional expectations of a concrete infinite-volume Gibbs
      specification on `(S³)^{|E|}`.
    - Does not establish the continuum limit (`a → 0`), Osterwalder–Schrader
      reflection positivity, or the 4D Yang–Mills mass gap.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.CoarseBlockHolleyStroockBridge
import MathIR.YM.S3PoincareTensorizationBridge

open scoped BigOperators InnerProductSpace
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.S3PoincareTensorization

namespace MathIR.YM.DobrushinUniformVolumePoincare

-- ============================================================================
-- 1. Discrete Spectral-Gap ↔ Poincaré Equivalence on a Real Inner Product Space
-- ============================================================================

section HilbertSpectralGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Centered projection orthogonal to a unit constant vector `u`:
    `centerH u f = f - ⟪u, f⟫_ℝ • u`. -/
def centerH (u f : H) : H :=
  f - ⟪u, f⟫_ℝ • u

/-- Hilbert-space variance with respect to a unit constant vector `u`:
    `varH u f = ‖f - ⟪u, f⟫_ℝ • u‖²`. -/
def varH (u f : H) : ℝ :=
  ‖centerH u f‖ ^ 2

/-- Discrete Dirichlet form associated to a bounded linear Markov operator `P`:
    `dirForm P f = ⟪f, f - P f⟫_ℝ`. -/
def dirForm (P : H →L[ℝ] H) (f : H) : ℝ :=
  ⟪f, f - P f⟫_ℝ

lemma inner_self_eq_one_of_norm_eq_one {u : H} (hu : ‖u‖ = 1) :
    ⟪u, u⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hu]
  norm_num

/-- `centerH u f` is orthogonal to `u` whenever `‖u‖ = 1`. -/
lemma inner_centerH_eq_zero {u : H} (hu : ‖u‖ = 1) (f : H) :
    ⟪u, centerH u f⟫_ℝ = 0 := by
  unfold centerH
  rw [inner_sub_right, inner_smul_right, inner_self_eq_one_of_norm_eq_one hu, mul_one, sub_self]

lemma varH_eq_norm_sq_of_orth {u g : H} (hg : ⟪u, g⟫_ℝ = 0) :
    varH u g = ‖g‖ ^ 2 := by
  unfold varH centerH
  rw [hg, zero_smul, sub_zero]

/-- **Dirichlet Form Centering Identity:**
    If `P` is symmetric (`∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫`) and preserves the
    constant vector `u` (`P u = u`), then
    `dirForm P f = dirForm P (f - ⟪u, f⟫ • u)`. -/
theorem dirForm_centerH {P : H →L[ℝ] H} {u : H}
    (hPu : P u = u) (hPsym : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) (f : H) :
    dirForm P f = dirForm P (centerH u f) := by
  unfold dirForm centerH
  set c : ℝ := ⟪u, f⟫_ℝ
  set g : H := f - c • u
  have hf_eq : f = g + c • u := by
    simp [g]
  have hP_diff : f - P f = g - P g := by
    rw [hf_eq, map_add, map_smul, hPu]
    abel
  have hu_orth : ⟪u, g - P g⟫_ℝ = 0 := by
    rw [inner_sub_right, ← hPsym u g, hPu, sub_self]
  rw [hP_diff, hf_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real, hu_orth, mul_zero,
    add_zero]

/-- **Spectral Contraction on `u⊥` Implies Poincaré Inequality:**
    If `‖u‖ = 1`, `P u = u`, `P` is symmetric, and `‖P g‖ ≤ (1 - γ) * ‖g‖` for
    all `g ⊥ u`, then `γ * varH u f ≤ dirForm P f` for all `f : H`. -/
theorem poincare_of_spectral_contraction {P : H →L[ℝ] H} {u : H} {γ : ℝ}
    (hu : ‖u‖ = 1) (hPu : P u = u) (hPsym : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hcontract : ∀ g : H, ⟪u, g⟫_ℝ = 0 → ‖P g‖ ≤ (1 - γ) * ‖g‖)
    (f : H) :
    γ * varH u f ≤ dirForm P f := by
  rw [dirForm_centerH hPu hPsym f]
  set g : H := centerH u f
  have hg_orth : ⟪u, g⟫_ℝ = 0 := inner_centerH_eq_zero hu f
  have hPg : ‖P g‖ ≤ (1 - γ) * ‖g‖ := hcontract g hg_orth
  have hcs : ⟪g, P g⟫_ℝ ≤ ‖g‖ * ‖P g‖ := real_inner_le_norm g (P g)
  have hbound : ⟪g, P g⟫_ℝ ≤ (1 - γ) * ‖g‖ ^ 2 := by
    calc
      ⟪g, P g⟫_ℝ ≤ ‖g‖ * ‖P g‖ := hcs
      _ ≤ ‖g‖ * ((1 - γ) * ‖g‖) := mul_le_mul_of_nonneg_left hPg (norm_nonneg g)
      _ = (1 - γ) * ‖g‖ ^ 2 := by ring
  unfold dirForm varH
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- Explicit `1 / γ` Poincaré form when `0 < γ`. -/
theorem poincare_inv_of_spectral_contraction {P : H →L[ℝ] H} {u : H} {γ : ℝ}
    (hu : ‖u‖ = 1) (hPu : P u = u) (hPsym : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hγ : 0 < γ)
    (hcontract : ∀ g : H, ⟪u, g⟫_ℝ = 0 → ‖P g‖ ≤ (1 - γ) * ‖g‖)
    (f : H) :
    varH u f ≤ (1 / γ) * dirForm P f := by
  have h := poincare_of_spectral_contraction hu hPu hPsym hcontract f
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hγ]
  linarith

/-- Elementary Cauchy–Schwarz inequality for a positive-semidefinite symmetric
    operator `P` on a real inner product space:
    `⟪x, P y⟫² ≤ ⟪x, P x⟫ * ⟪y, P y⟫`. -/
lemma psd_inner_sq_le {P : H →L[ℝ] H}
    (hPsym : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hPpsd : ∀ x, 0 ≤ ⟪x, P x⟫_ℝ) (x y : H) :
    ⟪x, P y⟫_ℝ ^ 2 ≤ ⟪x, P x⟫_ℝ * ⟪y, P y⟫_ℝ := by
  have hquad : ∀ t : ℝ, 0 ≤ ⟪x, P x⟫_ℝ + 2 * t * ⟪x, P y⟫_ℝ + t ^ 2 * ⟪y, P y⟫_ℝ := by
    intro t
    have h0 : 0 ≤ ⟪x + t • y, P (x + t • y)⟫_ℝ := hPpsd (x + t • y)
    have hexp : ⟪x + t • y, P (x + t • y)⟫_ℝ =
        ⟪x, P x⟫_ℝ + 2 * t * ⟪x, P y⟫_ℝ + t ^ 2 * ⟪y, P y⟫_ℝ := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
      have hsym_xy : ⟪y, P x⟫_ℝ = ⟪x, P y⟫_ℝ := by
        rw [real_inner_comm, hPsym]
      rw [hsym_xy]
      ring
    linarith
  set a : ℝ := ⟪x, P x⟫_ℝ
  set b : ℝ := ⟪x, P y⟫_ℝ
  set d : ℝ := ⟪y, P y⟫_ℝ
  have hd_nn : 0 ≤ d := hPpsd y
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · -- If d = 0, then a + 2 * t * b ≥ 0 for all t implies b = 0.
    have hb0 : b = 0 := by
      by_contra hne
      have ht := hquad (-(a + 1) / (2 * b))
      rw [← hd0, mul_zero, add_zero] at ht
      have hcancel : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by
        field_simp [hne]
      linarith
    rw [hb0, ← hd0]
    norm_num
  · -- Evaluate the quadratic at t = -b / d.
    have ht := hquad (-b / d)
    have hsimp : a + 2 * (-b / d) * b + (-b / d) ^ 2 * d = (a * d - b ^ 2) / d := by
      field_simp [ne_of_gt hd_pos]
      ring
    rw [hsimp] at ht
    have hnum : 0 ≤ a * d - b ^ 2 := by
      have hmul := mul_nonneg ht (le_of_lt hd_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hd_pos)] at hmul
    linarith

/-- **Converse: Poincaré Inequality + Positivity Implies Spectral Contraction on `u⊥`:**
    If `‖u‖ = 1`, `P u = u`, `P` is symmetric and positive semidefinite
    (`∀ x, 0 ≤ ⟪x, P x⟫`), `γ ≤ 1`, and `∀ f, γ * varH u f ≤ dirForm P f`,
    then `‖P g‖ ≤ (1 - γ) * ‖g‖` for all `g ⊥ u`. -/
theorem spectral_contraction_of_poincare_pos {P : H →L[ℝ] H} {u : H} {γ : ℝ}
    (hPu : P u = u) (hPsym : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hPpsd : ∀ x, 0 ≤ ⟪x, P x⟫_ℝ)
    (hγ1 : γ ≤ 1)
    (hPoincare : ∀ f : H, γ * varH u f ≤ dirForm P f)
    {g : H} (hg : ⟪u, g⟫_ℝ = 0) :
    ‖P g‖ ≤ (1 - γ) * ‖g‖ := by
  have h1γ_nn : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hrayleigh : ∀ x : H, ⟪u, x⟫_ℝ = 0 → ⟪x, P x⟫_ℝ ≤ (1 - γ) * ‖x‖ ^ 2 := by
    intro x hx
    have hpx := hPoincare x
    rw [varH_eq_norm_sq_of_orth hx] at hpx
    unfold dirForm at hpx
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hpx
    linarith
  have hPg_orth : ⟪u, P g⟫_ℝ = 0 := by
    rw [← hPsym u g, hPu, hg]
  have hcs := psd_inner_sq_le hPsym hPpsd (P g) g
  have h1 : ⟪P g, P (P g)⟫_ℝ ≤ (1 - γ) * ‖P g‖ ^ 2 := hrayleigh (P g) hPg_orth
  have h2 : ⟪g, P g⟫_ℝ ≤ (1 - γ) * ‖g‖ ^ 2 := hrayleigh g hg
  have hnorm_sq : ⟪P g, P g⟫_ℝ = ‖P g‖ ^ 2 := real_inner_self_eq_norm_sq (P g)
  rw [hnorm_sq] at hcs
  have hpow4 : (‖P g‖ ^ 2) ^ 2 ≤ ((1 - γ) * ‖P g‖ ^ 2) * ((1 - γ) * ‖g‖ ^ 2) := by
    calc
      (‖P g‖ ^ 2) ^ 2 ≤ ⟪P g, P (P g)⟫_ℝ * ⟪g, P g⟫_ℝ := hcs
      _ ≤ ((1 - γ) * ‖P g‖ ^ 2) * ((1 - γ) * ‖g‖ ^ 2) :=
            mul_le_mul h1 h2 (hPpsd g) (mul_nonneg h1γ_nn (sq_nonneg _))
  rcases eq_or_lt_of_le (norm_nonneg (P g)) with h0 | hpos
  · rw [← h0]
    exact mul_nonneg h1γ_nn (norm_nonneg g)
  · have hsq_pos : 0 < ‖P g‖ ^ 2 := sq_pos_of_pos hpos
    have hsq_le : ‖P g‖ ^ 2 ≤ ((1 - γ) * ‖g‖) ^ 2 := by
      have hmul : ‖P g‖ ^ 2 * ‖P g‖ ^ 2 ≤ ‖P g‖ ^ 2 * ((1 - γ) * ‖g‖) ^ 2 := by
        linarith
      exact le_of_mul_le_mul_left hmul hsq_pos
    nlinarith [norm_nonneg (P g), mul_nonneg h1γ_nn (norm_nonneg g)]

/-- Iterative norm contraction on `u⊥` under powers of `P`. -/
lemma norm_pow_centerH_le {P : H →L[ℝ] H} {u : H} {γ : ℝ}
    (hPu : P u = u) (hPsym : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hγ1 : γ ≤ 1)
    (hcontract : ∀ g : H, ⟪u, g⟫_ℝ = 0 → ‖P g‖ ≤ (1 - γ) * ‖g‖) :
    ∀ (k : ℕ) (g : H), ⟪u, g⟫_ℝ = 0 →
      ⟪u, (P ^ k) g⟫_ℝ = 0 ∧ ‖(P ^ k) g‖ ≤ (1 - γ) ^ k * ‖g‖
  | 0, g, hg => by
      simp [hg]
  | k + 1, g, hg => by
      have ⟨horth_k, hnorm_k⟩ := norm_pow_centerH_le hPu hPsym hγ1 hcontract k g hg
      have hsucc : (P ^ (k + 1)) g = P ((P ^ k) g) := by
        rw [pow_succ']
        rfl
      rw [hsucc]
      constructor
      · rw [← hPsym u ((P ^ k) g), hPu, horth_k]
      · calc
          ‖P ((P ^ k) g)‖ ≤ (1 - γ) * ‖(P ^ k) g‖ := hcontract _ horth_k
          _ ≤ (1 - γ) * ((1 - γ) ^ k * ‖g‖) :=
                mul_le_mul_of_nonneg_left hnorm_k (sub_nonneg.mpr hγ1)
          _ = (1 - γ) ^ (k + 1) * ‖g‖ := by rw [pow_succ']; ring

/-- **Discrete-Time Exponential Variance Decay:**
    Under spectral contraction `1 - γ` on `u⊥`,
    `varH u ((P ^ k) f) ≤ (1 - γ) ^ (2 * k) * varH u f`. -/
theorem varH_pow_le {P : H →L[ℝ] H} {u : H} {γ : ℝ}
    (hu : ‖u‖ = 1) (hPu : P u = u) (hPsym : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hγ1 : γ ≤ 1)
    (hcontract : ∀ g : H, ⟪u, g⟫_ℝ = 0 → ‖P g‖ ≤ (1 - γ) * ‖g‖)
    (k : ℕ) (f : H) :
    varH u ((P ^ k) f) ≤ (1 - γ) ^ (2 * k) * varH u f := by
  have hPku : (P ^ k) u = u := by
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [pow_succ']
        change P ((P ^ k) u) = u
        rw [ih, hPu]
  have hcenter : centerH u ((P ^ k) f) = (P ^ k) (centerH u f) := by
    unfold centerH
    have hinner_eq : ⟪u, (P ^ k) f⟫_ℝ = ⟪u, f⟫_ℝ := by
      have hstep : ∀ m : ℕ, ⟪u, (P ^ m) f⟫_ℝ = ⟪u, f⟫_ℝ := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
            rw [pow_succ']
            change ⟪u, P ((P ^ m) f)⟫_ℝ = ⟪u, f⟫_ℝ
            rw [← hPsym u ((P ^ m) f), hPu, ih]
      exact hstep k
    rw [hinner_eq, map_sub, map_smul, hPku]
  have ⟨_, hnorm⟩ := norm_pow_centerH_le hPu hPsym hγ1 hcontract k (centerH u f)
    (inner_centerH_eq_zero hu f)
  unfold varH
  rw [hcenter]
  have h1γ_nn : 0 ≤ (1 - γ) ^ k := pow_nonneg (sub_nonneg.mpr hγ1) k
  have hsq : ‖(P ^ k) (centerH u f)‖ ^ 2 ≤ ((1 - γ) ^ k * ‖centerH u f‖) ^ 2 := by
    nlinarith [norm_nonneg ((P ^ k) (centerH u f)), mul_nonneg h1γ_nn (norm_nonneg (centerH u f))]
  calc
    ‖(P ^ k) (centerH u f)‖ ^ 2 ≤ ((1 - γ) ^ k * ‖centerH u f‖) ^ 2 := hsq
    _ = ((1 - γ) ^ k) ^ 2 * ‖centerH u f‖ ^ 2 := by ring
    _ = (1 - γ) ^ (2 * k) * ‖centerH u f‖ ^ 2 := by rw [← pow_mul, mul_comm k 2]

end HilbertSpectralGap

-- ============================================================================
-- 2. Uniform-in-Volume Dobrushin Neumann Bounds (Unweighted, Weighted, Two-Zone)
-- ============================================================================

section DobrushinNeumann

/-- `K`-term partial Neumann influence-propagation matrix `M_K = ∑_{k=0}^{K-1} A^k`. -/
def neumannPartialSum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (K : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ∑ k ∈ Finset.range K, A ^ k

/-- Linearity of `mulVec` over finite sums of matrices. -/
lemma sum_mulVec_eq {N : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    (∑ k ∈ s, M k).mulVec v = ∑ k ∈ s, (M k).mulVec v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Triangle inequality for the weighted `ℓ^∞` norm `weightedLinfNorm w`. -/
lemma weightedLinfNorm_sum_le {N : ℕ} {ι : Type*} (s : Finset ι)
    (w : Fin N → ℝ) (f : ι → Fin N → ℝ) :
    weightedLinfNorm w (∑ k ∈ s, f k) ≤ ∑ k ∈ s, weightedLinfNorm w (f k) := by
  unfold weightedLinfNorm
  have hfun : (fun i => (∑ k ∈ s, f k) i / w i) = ∑ k ∈ s, (fun i => f k i / w i) := by
    ext i
    simp [Finset.sum_apply, Finset.sum_div]
  rw [hfun]
  exact norm_sum_le s (fun k => fun i => f k i / w i)

/-- Elementary geometric partial sum upper bound for `0 ≤ ρ < 1`:
    `∑ k ∈ Finset.range K, ρ ^ k ≤ 1 / (1 - ρ)`. -/
lemma geom_sum_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, ρ ^ k ≤ 1 / (1 - ρ) := by
  have hne : ρ ≠ 1 := ne_of_lt hρ1
  have hpos : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [geom_sum_eq hne]
  have hrew : (ρ ^ K - 1) / (ρ - 1) = (1 - ρ ^ K) / (1 - ρ) := by
    have h1 : ρ - 1 = -(1 - ρ) := by ring
    have h2 : ρ ^ K - 1 = -(1 - ρ ^ K) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0 K]) (le_of_lt hpos)

/-- **Uniform-in-Volume Block-Oscillation Decay:**
    Direct `N`-independent `ℓ^∞` contraction `‖(A ^ k).mulVec δ‖ ≤ ρ ^ k * ‖δ‖`
    for any nonnegative `N × N` Dobrushin matrix with row sums `≤ ρ`. -/
theorem dobrushin_uniform_osc_decay {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {ρ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ : 0 ≤ ρ)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ)
    (k : ℕ) (δ : Fin N → ℝ) :
    ‖(A ^ k).mulVec δ‖ ≤ ρ ^ k * ‖δ‖ :=
  dobrushin_pow_linf_contraction hA hρ hrow k δ

/-- **Weighted Uniform-in-Volume Dobrushin Neumann Bound:**
    For ANY number of blocks `N`, ANY truncation `K`, and ANY positive weight `w`
    satisfying `∑ j, A i j * w j ≤ ρ * w i` (`0 ≤ ρ < 1`),
    `‖(∑ k < K, A ^ k).mulVec δ‖_w ≤ (1 / (1 - ρ)) * ‖δ‖_w`
    — completely independent of `N` and `K`. -/
theorem weighted_dobrushin_neumann_uniform_bound {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {w : Fin N → ℝ} {ρ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hw : ∀ i, 0 < w i)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i, ∑ j : Fin N, A i j * w j ≤ ρ * w i)
    (K : ℕ) (δ : Fin N → ℝ) :
    weightedLinfNorm w ((neumannPartialSum A K).mulVec δ) ≤
      (1 / (1 - ρ)) * weightedLinfNorm w δ := by
  unfold neumannPartialSum
  rw [sum_mulVec_eq]
  calc
    weightedLinfNorm w (∑ k ∈ Finset.range K, (A ^ k).mulVec δ)
        ≤ ∑ k ∈ Finset.range K, weightedLinfNorm w ((A ^ k).mulVec δ) :=
          weightedLinfNorm_sum_le (Finset.range K) w (fun k => (A ^ k).mulVec δ)
    _ ≤ ∑ k ∈ Finset.range K, ρ ^ k * weightedLinfNorm w δ :=
          Finset.sum_le_sum fun k _ =>
            weighted_dobrushin_pow_contraction hA hw hρ0 hrow k δ
    _ = (∑ k ∈ Finset.range K, ρ ^ k) * weightedLinfNorm w δ := by
          rw [Finset.sum_mul]
    _ ≤ (1 / (1 - ρ)) * weightedLinfNorm w δ :=
          mul_le_mul_of_nonneg_right (geom_sum_le_inv_one_sub hρ0 hρ1 K)
            (weightedLinfNorm_nonneg w δ)

/-- **Unweighted Uniform-in-Volume Dobrushin Neumann Bound:**
    For ANY `N, K : ℕ`, if `0 ≤ A i j` and `∑ j, A i j ≤ ρ` (`0 ≤ ρ < 1`), then
    `‖(∑ k < K, A ^ k).mulVec δ‖ ≤ (1 / (1 - ρ)) * ‖δ‖` — independent of `N` and `K`. -/
theorem dobrushin_neumann_uniform_bound {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {ρ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ)
    (K : ℕ) (δ : Fin N → ℝ) :
    ‖(neumannPartialSum A K).mulVec δ‖ ≤ (1 / (1 - ρ)) * ‖δ‖ := by
  have h := weighted_dobrushin_neumann_uniform_bound (w := fun _ => (1 : ℝ)) hA
    (fun _ => zero_lt_one) hρ0 hρ1 (fun i => by simpa using hrow i) K δ
  simpa [weightedLinfNorm_ones] using h

/-- **Two-Zone Boundary-Aware Uniform-in-Volume Neumann Bound:**
    Under interior/boundary weights `(wInt, wBdy)` satisfying the two-zone
    Dobrushin row-sum bounds with `0 ≤ ρ < 1`, the Neumann influence series is
    uniformly bounded by `(1 / (1 - ρ)) * ‖δ‖_w`, independent of `N` and `K`. -/
theorem twoZone_dobrushin_neumann_uniform_bound {N : ℕ}
    (isBoundary : Fin N → Bool) {wInt wBdy ρ : ℝ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hwInt : 0 < wInt) (hwBdy : 0 < wBdy)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hInt : ∀ i, isBoundary i = false →
      ∑ j : Fin N, A i j * twoZoneWeight isBoundary wInt wBdy j ≤ ρ * wInt)
    (hBdy : ∀ i, isBoundary i = true →
      ∑ j : Fin N, A i j * twoZoneWeight isBoundary wInt wBdy j ≤ ρ * wBdy)
    (K : ℕ) (δ : Fin N → ℝ) :
    weightedLinfNorm (twoZoneWeight isBoundary wInt wBdy) ((neumannPartialSum A K).mulVec δ) ≤
      (1 / (1 - ρ)) * weightedLinfNorm (twoZoneWeight isBoundary wInt wBdy) δ := by
  refine weighted_dobrushin_neumann_uniform_bound hA
    (twoZoneWeight_pos isBoundary hwInt hwBdy) hρ0 hρ1 ?_ K δ
  intro i
  cases hb : isBoundary i
  · change _ ≤ ρ * (if isBoundary i then wBdy else wInt)
    rw [hb]
    simpa using hInt i hb
  · change _ ≤ ρ * (if isBoundary i then wBdy else wInt)
    rw [hb]
    simpa using hBdy i hb

end DobrushinNeumann

-- ============================================================================
-- 3. Schur Test, `ℓ²` Dobrushin–Marton Recursion & Volume-Independent Spectral Gap
-- ============================================================================

section UniformVolumePoincare

/-- Volume-independent coarse-block Poincaré constant `C_unif = C_blk / (1 - ρ)²`. -/
noncomputable def uniformPoincareConst (C_blk ρ : ℝ) : ℝ :=
  C_blk / (1 - ρ) ^ 2

/-- Volume-independent coarse-block spectral gap `γ_unif = (1 - ρ)² / C_blk`. -/
noncomputable def uniformSpectralGap (C_blk ρ : ℝ) : ℝ :=
  (1 - ρ) ^ 2 / C_blk

theorem uniformPoincareConst_pos {C_blk ρ : ℝ} (hC : 0 < C_blk) (hρ1 : ρ < 1) :
    0 < uniformPoincareConst C_blk ρ := by
  unfold uniformPoincareConst
  have h1 : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hρ1)
  exact div_pos hC h1

theorem uniformSpectralGap_pos {C_blk ρ : ℝ} (hC : 0 < C_blk) (hρ1 : ρ < 1) :
    0 < uniformSpectralGap C_blk ρ := by
  unfold uniformSpectralGap
  have h1 : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hρ1)
  exact div_pos h1 hC

theorem uniformSpectralGap_eq_inv (C_blk ρ : ℝ) :
    uniformSpectralGap C_blk ρ = (uniformPoincareConst C_blk ρ)⁻¹ := by
  unfold uniformSpectralGap uniformPoincareConst
  rw [inv_div]

/-- **Schur's Test for Nonnegative Real Matrices in `ℓ²`:**
    If `0 ≤ A i j`, row sums are `≤ ρ_r`, and column sums are `≤ ρ_c`, then
    `∑ i, ((A.mulVec x) i)^2 ≤ ρ_r * ρ_c * ∑ j, (x j)^2` (independent of `N`). -/
theorem schur_l2_contraction {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {ρ_r ρ_c : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρr : 0 ≤ ρ_r)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ_r)
    (hcol : ∀ j, ∑ i : Fin N, A i j ≤ ρ_c)
    (x : Fin N → ℝ) :
    ∑ i : Fin N, ((A.mulVec x) i) ^ 2 ≤ ρ_r * ρ_c * ∑ j : Fin N, (x j) ^ 2 := by
  have hrow_cs : ∀ i : Fin N,
      ((A.mulVec x) i) ^ 2 ≤ ρ_r * ∑ j : Fin N, A i j * (x j) ^ 2 := by
    intro i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun j => Real.sqrt (A i j)) (fun j => Real.sqrt (A i j) * x j)
    have hlhs : (∑ j : Fin N, Real.sqrt (A i j) * (Real.sqrt (A i j) * x j)) =
        (A.mulVec x) i := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hA i j)]
    have hrhs1 : (∑ j : Fin N, (Real.sqrt (A i j)) ^ 2) = ∑ j : Fin N, A i j := by
      refine Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hA i j)
    have hrhs2 : (∑ j : Fin N, (Real.sqrt (A i j) * x j) ^ 2) =
        ∑ j : Fin N, A i j * (x j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (hA i j)]
    rw [hlhs, hrhs1, hrhs2] at hcs
    have hsum_nn : 0 ≤ ∑ j : Fin N, A i j * (x j) ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (sq_nonneg (x j))
    exact le_trans hcs (mul_le_mul_of_nonneg_right (hrow i) hsum_nn)
  calc
    ∑ i : Fin N, ((A.mulVec x) i) ^ 2
        ≤ ∑ i : Fin N, ρ_r * ∑ j : Fin N, A i j * (x j) ^ 2 :=
          Finset.sum_le_sum fun i _ => hrow_cs i
    _ = ρ_r * ∑ i : Fin N, ∑ j : Fin N, A i j * (x j) ^ 2 := by
          rw [Finset.mul_sum]
    _ = ρ_r * ∑ j : Fin N, ∑ i : Fin N, A i j * (x j) ^ 2 := by
          rw [Finset.sum_comm]
    _ = ρ_r * ∑ j : Fin N, (∑ i : Fin N, A i j) * (x j) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
    _ ≤ ρ_r * ∑ j : Fin N, ρ_c * (x j) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hρr
          exact Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg (x j))
    _ = ρ_r * ρ_c * ∑ j : Fin N, (x j) ^ 2 := by
          rw [← Finset.mul_sum, mul_assoc]

/-- Symmetric-bound specialization of Schur's test (`ρ_r = ρ_c = ρ`). -/
lemma schur_l2_contraction_symm {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {ρ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ : 0 ≤ ρ)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ)
    (hcol : ∀ j, ∑ i : Fin N, A i j ≤ ρ)
    (x : Fin N → ℝ) :
    ∑ i : Fin N, ((A.mulVec x) i) ^ 2 ≤ ρ ^ 2 * ∑ j : Fin N, (x j) ^ 2 := by
  simpa [sq] using schur_l2_contraction hA hρ hrow hcol x

/-- Euclidean `ℓ²` triangle inequality on `Fin N → ℝ`:
    `√(∑ i, (u i + v i)^2) ≤ √(∑ i, (u i)^2) + √(∑ i, (v i)^2)`. -/
lemma sqrt_sum_sq_add_le {N : ℕ} (u v : Fin N → ℝ) :
    Real.sqrt (∑ i : Fin N, (u i + v i) ^ 2) ≤
      Real.sqrt (∑ i : Fin N, (u i) ^ 2) + Real.sqrt (∑ i : Fin N, (v i) ^ 2) := by
  have hu : 0 ≤ ∑ i : Fin N, (u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hv : 0 ≤ ∑ i : Fin N, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : (∑ i : Fin N, u i * v i) ^ 2 ≤
      (∑ i : Fin N, (u i) ^ 2) * (∑ i : Fin N, (v i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have huv_le : ∑ i : Fin N, u i * v i ≤
      Real.sqrt (∑ i : Fin N, (u i) ^ 2) * Real.sqrt (∑ i : Fin N, (v i) ^ 2) := by
    rw [← Real.sqrt_mul hu]
    exact Real.le_sqrt_of_sq_le hcs
  have hsum_exp : ∑ i : Fin N, (u i + v i) ^ 2 =
      (∑ i : Fin N, (u i) ^ 2) + 2 * (∑ i : Fin N, u i * v i) + (∑ i : Fin N, (v i) ^ 2) := by
    have hpt : ∀ i : Fin N, (u i + v i) ^ 2 = (u i) ^ 2 + 2 * (u i * v i) + (v i) ^ 2 :=
      fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs_nn : 0 ≤ Real.sqrt (∑ i : Fin N, (u i) ^ 2) + Real.sqrt (∑ i : Fin N, (v i) ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine Real.sqrt_le_iff.mpr ⟨hrhs_nn, ?_⟩
  rw [hsum_exp]
  have hsq_rhs : (Real.sqrt (∑ i : Fin N, (u i) ^ 2) + Real.sqrt (∑ i : Fin N, (v i) ^ 2)) ^ 2 =
      (∑ i : Fin N, (u i) ^ 2) +
        2 * (Real.sqrt (∑ i : Fin N, (u i) ^ 2) * Real.sqrt (∑ i : Fin N, (v i) ^ 2)) +
      (∑ i : Fin N, (v i) ^ 2) := by
    have h1 : (Real.sqrt (∑ i : Fin N, (u i) ^ 2)) ^ 2 = ∑ i : Fin N, (u i) ^ 2 :=
      Real.sq_sqrt hu
    have h2 : (Real.sqrt (∑ i : Fin N, (v i) ^ 2)) ^ 2 = ∑ i : Fin N, (v i) ^ 2 :=
      Real.sq_sqrt hv
    nlinarith
  linarith

/-- **Uniform-in-Volume `ℓ²` Dobrushin–Marton Oscillation Recursion Bound:**
    If nonnegative block-oscillation norms `d : Fin N → ℝ` satisfy the
    Dobrushin–Marton recursion `d i ≤ g i + (A.mulVec d) i` with `0 ≤ g i` and
    a nonnegative influence matrix `A` having row and column sums `≤ ρ`
    (`0 ≤ ρ < 1`), then
    `∑ i, (d i)^2 ≤ (1 / (1 - ρ)^2) * ∑ i, (g i)^2` — completely independent of `N`. -/
theorem dobrushin_l2_osc_recursion_bound {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {ρ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ)
    (hcol : ∀ j, ∑ i : Fin N, A i j ≤ ρ)
    {d g : Fin N → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + (A.mulVec d) i) :
    ∑ i : Fin N, (d i) ^ 2 ≤ (1 / (1 - ρ) ^ 2) * ∑ i : Fin N, (g i) ^ 2 := by
  have hd_sq_le : ∑ i : Fin N, (d i) ^ 2 ≤ ∑ i : Fin N, (g i + (A.mulVec d) i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hrec i
    nlinarith [hd_nn i]
  have hnorm_le : Real.sqrt (∑ i : Fin N, (d i) ^ 2) ≤
      Real.sqrt (∑ i : Fin N, (g i) ^ 2) + Real.sqrt (∑ i : Fin N, ((A.mulVec d) i) ^ 2) :=
    le_trans (Real.sqrt_le_sqrt hd_sq_le) (sqrt_sum_sq_add_le g (A.mulVec d))
  have hschur : Real.sqrt (∑ i : Fin N, ((A.mulVec d) i) ^ 2) ≤
      ρ * Real.sqrt (∑ i : Fin N, (d i) ^ 2) := by
    have h1 := schur_l2_contraction_symm hA hρ0 hrow hcol d
    have h2 : Real.sqrt (ρ ^ 2 * ∑ i : Fin N, (d i) ^ 2) =
        ρ * Real.sqrt (∑ i : Fin N, (d i) ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ0]
    rw [← h2]
    exact Real.sqrt_le_sqrt h1
  have hlin : (1 - ρ) * Real.sqrt (∑ i : Fin N, (d i) ^ 2) ≤
      Real.sqrt (∑ i : Fin N, (g i) ^ 2) := by
    linarith
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hsq : ((1 - ρ) * Real.sqrt (∑ i : Fin N, (d i) ^ 2)) ^ 2 ≤
      (Real.sqrt (∑ i : Fin N, (g i) ^ 2)) ^ 2 := by
    have hnn : 0 ≤ (1 - ρ) * Real.sqrt (∑ i : Fin N, (d i) ^ 2) :=
      mul_nonneg (le_of_lt h1ρ_pos) (Real.sqrt_nonneg _)
    nlinarith [Real.sqrt_nonneg (∑ i : Fin N, (g i) ^ 2)]
  have hd_sum_nn : 0 ≤ ∑ i : Fin N, (d i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hg_sum_nn : 0 ≤ ∑ i : Fin N, (g i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [mul_pow, Real.sq_sqrt hd_sum_nn, Real.sq_sqrt hg_sum_nn] at hsq
  have hden_pos : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos h1ρ_pos
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hden_pos]
  linarith

/-- **Uniform-in-Volume Coarse-Block Poincaré Inequality (`dobrushin_l2_uniform_poincare_constant`):**
    If an `N`-block system has local block conditional Poincaré constant `C_blk ≥ 0`
    (independent of `N`), total variance controlled by the block oscillations
    `Var ≤ C_blk * ∑ i, (d i)^2`, local Dirichlet energies `∑ i, (g i)^2 ≤ ∑ i, E_Γ i`,
    and Dobrushin oscillation recursion `d i ≤ g i + (A.mulVec d) i` with row & column
    sums `≤ ρ < 1` (independent of `N`), then
    `Var ≤ uniformPoincareConst C_blk ρ * ∑ i, E_Γ i`. -/
theorem dobrushin_l2_uniform_poincare_constant {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {C_blk ρ Var : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hC : 0 ≤ C_blk) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ)
    (hcol : ∀ j, ∑ i : Fin N, A i j ≤ ρ)
    {d g E_Γ : Fin N → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + (A.mulVec d) i)
    (hvar : Var ≤ C_blk * ∑ i : Fin N, (d i) ^ 2)
    (henergy : ∑ i : Fin N, (g i) ^ 2 ≤ ∑ i : Fin N, E_Γ i) :
    Var ≤ uniformPoincareConst C_blk ρ * ∑ i : Fin N, E_Γ i := by
  have hosc := dobrushin_l2_osc_recursion_bound hA hρ0 hρ1 hrow hcol hd_nn hrec
  have hden_nn : 0 ≤ 1 / (1 - ρ) ^ 2 := by positivity
  unfold uniformPoincareConst
  calc
    Var ≤ C_blk * ∑ i : Fin N, (d i) ^ 2 := hvar
    _ ≤ C_blk * ((1 / (1 - ρ) ^ 2) * ∑ i : Fin N, (g i) ^ 2) :=
          mul_le_mul_of_nonneg_left hosc hC
    _ ≤ C_blk * ((1 / (1 - ρ) ^ 2) * ∑ i : Fin N, E_Γ i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left henergy hden_nn) hC
    _ = (C_blk / (1 - ρ) ^ 2) * ∑ i : Fin N, E_Γ i := by ring

/-- **End-to-End Wilson Coarse-Block + Dobrushin Uniform-in-Volume Poincaré & Spectral Gap:**
    Combines the single-block Holley–Stroock constant `C_blk = C₀ * exp (2 * β * P)`
    (matching `S3PoincareTensorization.wilson_L_link_block_poincare`) with a
    volume-independent Dobrushin contraction `0 ≤ ρ < 1` across `N` coarse blocks:
    yields BOTH the `N`-independent Poincaré inequality and the strictly positive,
    `N`-independent spectral gap `γ_unif = (1 - ρ)^2 / (C₀ * exp (2 * β * P)) > 0`. -/
theorem wilson_uniform_volume_poincare_and_gap {N P : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {β C₀ ρ Var : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hC₀ : 0 < C₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ)
    (hcol : ∀ j, ∑ i : Fin N, A i j ≤ ρ)
    {d g E_Γ : Fin N → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + (A.mulVec d) i)
    (hvar : Var ≤ (C₀ * Real.exp (2 * β * (P : ℝ))) * ∑ i : Fin N, (d i) ^ 2)
    (henergy : ∑ i : Fin N, (g i) ^ 2 ≤ ∑ i : Fin N, E_Γ i) :
    let C_blk : ℝ := C₀ * Real.exp (2 * β * (P : ℝ))
    Var ≤ uniformPoincareConst C_blk ρ * ∑ i : Fin N, E_Γ i ∧
      0 < uniformSpectralGap C_blk ρ ∧
      uniformSpectralGap C_blk ρ * Var ≤ ∑ i : Fin N, E_Γ i := by
  intro C_blk
  have hC_pos : 0 < C_blk := mul_pos hC₀ (Real.exp_pos _)
  have hPI := dobrushin_l2_uniform_poincare_constant hA (le_of_lt hC_pos) hρ0 hρ1
    hrow hcol hd_nn hrec hvar henergy
  have hgap_pos : 0 < uniformSpectralGap C_blk ρ := uniformSpectralGap_pos hC_pos hρ1
  refine ⟨hPI, hgap_pos, ?_⟩
  have hCunif_pos : 0 < uniformPoincareConst C_blk ρ := uniformPoincareConst_pos hC_pos hρ1
  have hmul : uniformSpectralGap C_blk ρ * Var ≤
      uniformSpectralGap C_blk ρ * (uniformPoincareConst C_blk ρ * ∑ i : Fin N, E_Γ i) :=
    mul_le_mul_of_nonneg_left hPI (le_of_lt hgap_pos)
  have hcancel : uniformSpectralGap C_blk ρ * (uniformPoincareConst C_blk ρ * ∑ i : Fin N, E_Γ i) =
      ∑ i : Fin N, E_Γ i := by
    rw [uniformSpectralGap_eq_inv, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hCunif_pos), one_mul]
  linarith

end UniformVolumePoincare

-- ============================================================================
-- 4. Finite-Range Block Influence → Exponential Spatial Decay of Correlations
-- ============================================================================

section FiniteRangeExponentialDecay

/-- **Finite-Range Support Propagation:**
    If `dist : Fin N → Fin N → ℕ` satisfies `dist i i = 0` and the triangle
    inequality `dist i k ≤ dist i j + dist j k`, and `A` has finite range `R`
    (`R < dist i j → A i j = 0`), then `(A ^ k) i j = 0` whenever `k * R < dist i j`. -/
theorem finite_range_pow_eq_zero {N R : ℕ}
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    {A : Matrix (Fin N) (Fin N) ℝ}
    (hrange : ∀ i j, R < dist i j → A i j = 0) :
    ∀ (k : ℕ) (i j : Fin N), k * R < dist i j → (A ^ k) i j = 0
  | 0, i, j, hlt => by
      have hne : i ≠ j := by
        intro heq
        subst heq
        simp [hdist_self] at hlt
      simp [hne]
  | k + 1, i, j, hlt => by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      have htri : dist i j ≤ dist i m + dist m j := hdist_tri i m j
      by_cases h1 : k * R < dist i m
      · rw [finite_range_pow_eq_zero dist hdist_self hdist_tri hrange k i m h1, zero_mul]
      · have h2 : R < dist m j := by
          have hk : dist i m ≤ k * R := Nat.not_lt.mp h1
          have hadd : (k + 1) * R = k * R + R := by ring
          omega
        rw [hrange m j h2, mul_zero]

/-- Nonnegativity of all entries of `A ^ k` for a nonnegative matrix `A`. -/
lemma pow_entry_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    ∀ (k : ℕ) (i j : Fin N), 0 ≤ (A ^ k) i j
  | 0, i, j => by
      by_cases h : i = j <;> simp [h]
  | k + 1, i, j => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ =>
        mul_nonneg (pow_entry_nonneg hA k i m) (hA m j)

/-- Weighted row-sum decay for powers of `A`:
    `∑ j, (A ^ k) i j * w j ≤ ρ ^ k * w i`. -/
lemma weighted_pow_row_sum_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {w : Fin N → ℝ} {ρ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ : 0 ≤ ρ)
    (hrow : ∀ i, ∑ j : Fin N, A i j * w j ≤ ρ * w i) :
    ∀ (k : ℕ) (i : Fin N), ∑ j : Fin N, (A ^ k) i j * w j ≤ ρ ^ k * w i
  | 0, i => by
      simp [Matrix.one_apply]
  | k + 1, i => by
      have hstep : ∑ j : Fin N, (A ^ (k + 1)) i j * w j =
          ∑ m : Fin N, (A ^ k) i m * (∑ j : Fin N, A m j * w j) := by
        simp_rw [pow_succ, Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hstep]
      calc
        ∑ m : Fin N, (A ^ k) i m * (∑ j : Fin N, A m j * w j)
            ≤ ∑ m : Fin N, (A ^ k) i m * (ρ * w m) :=
              Finset.sum_le_sum fun m _ =>
                mul_le_mul_of_nonneg_left (hrow m) (pow_entry_nonneg hA k i m)
        _ = ρ * ∑ m : Fin N, (A ^ k) i m * w m := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ ρ * (ρ ^ k * w i) :=
              mul_le_mul_of_nonneg_left (weighted_pow_row_sum_le hA hρ hrow k i) hρ
        _ = ρ ^ (k + 1) * w i := by rw [pow_succ']; ring

/-- Entrywise weighted power bound:
    `(A ^ k) i j ≤ (w i / w j) * ρ ^ k`. -/
lemma weighted_pow_entry_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {w : Fin N → ℝ} {ρ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hw : ∀ i, 0 < w i) (hρ : 0 ≤ ρ)
    (hrow : ∀ i, ∑ j : Fin N, A i j * w j ≤ ρ * w i)
    (k : ℕ) (i j : Fin N) :
    (A ^ k) i j ≤ (w i / w j) * ρ ^ k := by
  have hsingle : (A ^ k) i j * w j ≤ ∑ m : Fin N, (A ^ k) i m * w m :=
    Finset.single_le_sum
      (fun m _ => mul_nonneg (pow_entry_nonneg hA k i m) (le_of_lt (hw m)))
      (Finset.mem_univ j)
  have hle : (A ^ k) i j * w j ≤ ρ ^ k * w i :=
    le_trans hsingle (weighted_pow_row_sum_le hA hρ hrow k i)
  have hdiv := (le_div_iff₀ (hw j)).mpr hle
  calc
    (A ^ k) i j ≤ ρ ^ k * w i / w j := hdiv
    _ = (w i / w j) * ρ ^ k := by ring

/-- Tail geometric sum bound for `0 ≤ ρ < 1`:
    `∑ k ∈ Finset.Ico m K, ρ ^ k ≤ ρ ^ m / (1 - ρ)`. -/
lemma geom_tail_sum_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m K : ℕ) :
    ∑ k ∈ Finset.Ico m K, ρ ^ k ≤ ρ ^ m / (1 - ρ) := by
  rcases le_or_gt K m with hKm | hmK
  · have hemp : Finset.Ico m K = ∅ := Finset.Ico_eq_empty_of_le hKm
    rw [hemp, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hρ0 m) (le_of_lt (sub_pos.mpr hρ1))
  · have hshift : ∑ k ∈ Finset.Ico m K, ρ ^ k =
        ρ ^ m * ∑ r ∈ Finset.range (K - m), ρ ^ r := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_add]
    rw [hshift]
    calc
      ρ ^ m * ∑ r ∈ Finset.range (K - m), ρ ^ r
          ≤ ρ ^ m * (1 / (1 - ρ)) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hρ0 hρ1 (K - m))
              (pow_nonneg hρ0 m)
      _ = ρ ^ m / (1 - ρ) := by ring

/-- **Weighted Volume-Independent Exponential Spatial Decay of Block Influence:**
    If `A` is nonnegative with finite range `R > 0` (`R < dist i j → A i j = 0`)
    and satisfies the weighted Dobrushin contraction `∑ m, A i m * w m ≤ ρ * w i`
    (`0 ≤ ρ < 1`), then for ALL `N, K : ℕ` and ALL blocks `i, j : Fin N`,
    `(∑ k < K, A ^ k) i j ≤ (w i / w j) * (ρ ^ (dist i j / R) / (1 - ρ))`. -/
theorem weighted_finite_range_neumann_exp_decay {N R : ℕ}
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    {A : Matrix (Fin N) (Fin N) ℝ} {w : Fin N → ℝ} {ρ : ℝ}
    (hR : 0 < R)
    (hA : ∀ i j, 0 ≤ A i j) (hw : ∀ i, 0 < w i)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i, ∑ j : Fin N, A i j * w j ≤ ρ * w i)
    (hrange : ∀ i j, R < dist i j → A i j = 0)
    (K : ℕ) (i j : Fin N) :
    (neumannPartialSum A K) i j ≤
      (w i / w j) * (ρ ^ (dist i j / R) / (1 - ρ)) := by
  set m : ℕ := dist i j / R
  have hzero_below : ∀ k : ℕ, k < m → (A ^ k) i j = 0 := by
    intro k hk
    refine finite_range_pow_eq_zero dist hdist_self hdist_tri hrange k i j ?_
    have hmR : m * R ≤ dist i j := Nat.div_mul_le_self (dist i j) R
    have hlt : k * R < m * R := Nat.mul_lt_mul_of_pos_right hk hR
    exact lt_of_lt_of_le hlt hmR
  have hsum_entry : (neumannPartialSum A K) i j = ∑ k ∈ Finset.range K, (A ^ k) i j := by
    unfold neumannPartialSum
    simp [Matrix.sum_apply]
  rw [hsum_entry]
  have hsplit : ∑ k ∈ Finset.range K, (A ^ k) i j =
      ∑ k ∈ Finset.Ico m K, (A ^ k) i j := by
    rcases le_or_gt K m with hKm | hmK
    · have hemp : Finset.Ico m K = ∅ := Finset.Ico_eq_empty_of_le hKm
      rw [hemp, Finset.sum_empty]
      exact Finset.sum_eq_zero fun k hk => hzero_below k (lt_of_lt_of_le (Finset.mem_range.mp hk) hKm)
    · have hdecomp := (Finset.sum_range_add_sum_Ico (fun k => (A ^ k) i j) (le_of_lt hmK)).symm
      rw [hdecomp]
      have hz : ∑ k ∈ Finset.range m, (A ^ k) i j = 0 :=
        Finset.sum_eq_zero fun k hk => hzero_below k (Finset.mem_range.mp hk)
      rw [hz, zero_add]
  rw [hsplit]
  have hw_ratio_nn : 0 ≤ w i / w j := div_nonneg (le_of_lt (hw i)) (le_of_lt (hw j))
  calc
    ∑ k ∈ Finset.Ico m K, (A ^ k) i j
        ≤ ∑ k ∈ Finset.Ico m K, (w i / w j) * ρ ^ k :=
          Finset.sum_le_sum fun k _ => weighted_pow_entry_le hA hw hρ0 hrow k i j
    _ = (w i / w j) * ∑ k ∈ Finset.Ico m K, ρ ^ k := by
          rw [← Finset.mul_sum]
    _ ≤ (w i / w j) * (ρ ^ m / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left (geom_tail_sum_le hρ0 hρ1 m K) hw_ratio_nn

/-- **Unweighted Volume-Independent Exponential Spatial Decay of Block Influence:**
    For any `N, K : ℕ`, finite range `R > 0`, and `0 ≤ ρ < 1` (row sums `≤ ρ`):
    `(∑ k < K, A ^ k) i j ≤ ρ ^ (dist i j / R) / (1 - ρ)` — completely
    independent of `N` and `K`. -/
theorem finite_range_neumann_exp_decay {N R : ℕ}
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    {A : Matrix (Fin N) (Fin N) ℝ} {ρ : ℝ}
    (hR : 0 < R)
    (hA : ∀ i j, 0 ≤ A i j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ)
    (hrange : ∀ i j, R < dist i j → A i j = 0)
    (K : ℕ) (i j : Fin N) :
    (neumannPartialSum A K) i j ≤ ρ ^ (dist i j / R) / (1 - ρ) := by
  have h := weighted_finite_range_neumann_exp_decay dist hdist_self hdist_tri
    (w := fun _ => (1 : ℝ)) hR hA (fun _ => zero_lt_one) hρ0 hρ1
    (fun idx => by simpa using hrow idx) hrange K i j
  simpa using h

/-- **Explicit Exponential-Rate Form (`0 < ρ < 1`):**
    Rewrites `ρ ^ (dist i j / R)` as `exp (- m_corr * (dist i j / R))` with
    strictly positive spatial decay mass `m_corr = Real.log (1 / ρ) > 0`. -/
theorem finite_range_neumann_exp_rate {N R : ℕ}
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    {A : Matrix (Fin N) (Fin N) ℝ} {ρ : ℝ}
    (hR : 0 < R)
    (hA : ∀ i j, 0 ≤ A i j) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ ρ)
    (hrange : ∀ i j, R < dist i j → A i j = 0)
    (K : ℕ) (i j : Fin N) :
    0 < Real.log (1 / ρ) ∧
    (neumannPartialSum A K) i j ≤
      Real.exp (-Real.log (1 / ρ) * ((dist i j / R : ℕ) : ℝ)) / (1 - ρ) := by
  have hinv_gt : 1 < 1 / ρ := (one_lt_div hρ0).mpr hρ1
  have hm_pos : 0 < Real.log (1 / ρ) := Real.log_pos hinv_gt
  refine ⟨hm_pos, ?_⟩
  have hbound := finite_range_neumann_exp_decay dist hdist_self hdist_tri hR hA
    (le_of_lt hρ0) hρ1 hrow hrange K i j
  have hexp_eq : Real.exp (-Real.log (1 / ρ) * ((dist i j / R : ℕ) : ℝ)) =
      ρ ^ (dist i j / R) := by
    have hlog_inv : -Real.log (1 / ρ) = Real.log ρ := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [hlog_inv, mul_comm, Real.exp_nat_mul, Real.exp_log hρ0]
  rwa [hexp_eq]

end FiniteRangeExponentialDecay

end MathIR.YM.DobrushinUniformVolumePoincare
