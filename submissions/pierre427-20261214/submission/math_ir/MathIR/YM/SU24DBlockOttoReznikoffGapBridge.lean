/-
  MathIR/YM/SU24DBlockOttoReznikoffGapBridge.lean
  -----------------------------------------------
  Exact Otto–Reznikoff Matrix Coercivity, Weighted Lyapunov Diagonal Dominance,
  and 4D `SU(2)` Axial-Gauge Block Linear-in-`β` Spectral Gap Bridge
  (`leanprover/lean4:v4.32.0`, targeted Mathlib, zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Directive Classification: **Category C / D** (Priority B/C).
  Bridges the exact full 3-dimensional (non-class-function) single-link tilted
  `S³ ≅ SU(2)` linear-in-`|z|` spectral gap from
  `MathIR.YM.SU2Full3DTiltedS3LinearSpectralGap` (`λ₁^{full 3D}(μ_z) ≥ max 3 (|z| - 4)`)
  to interacting multi-link 4D `SU(2)` blocks via the Otto–Reznikoff spectral-gap
  criterion and uniform-in-volume Dobrushin tensorization
  (`MathIR.YM.DobrushinUniformVolumePoincareBridge`).

  Key Results:
  1. **Part A — Exact Otto–Reznikoff & Weighted Lyapunov Quadratic Coercivity:**
     - `ottoReznikoffMatrix lam κ`: symmetric `N × N` interaction matrix with
       diagonal `lam i` and off-diagonal `-κ i j` (`κ i i = 0`, `κ i j = κ j i ≥ 0`).
     - `weighted_otto_reznikoff_coercivity`: for any positive Lyapunov weights
       `w : Fin N → ℝ` (`0 < w i`) satisfying `∀ i, γ * w i ≤ lam i * w i - ∑ j, κ i j * w j`,
       every `v : Fin N → ℝ` obeys `γ * ∑ i, (v i)² ≤ ∑ i, ∑ j, v i * M i j * v j`.
     - `otto_reznikoff_quadratic_coercivity`: unweighted Gershgorin diagonal-dominance
       specialization (`w ≡ 1`): `∀ i, γ ≤ lam i - ∑ j, κ i j` implies
       `γ * ∑ i, (v i)² ≤ ∑ i, ∑ j, v i * M i j * v j`.
     - `weighted_otto_reznikoff_interacting_poincare` &
       `otto_reznikoff_interacting_poincare`: deduces the global interacting-block
       Poincaré inequality `γ * Var ≤ Energy` from the Otto–Reznikoff conditional-covariance
       inequality `∑ i, lam i * (v i)² ≤ ∑ i, ∑ j, v i * κ i j * v j + Energy`
       and variance control `Var ≤ ∑ i, (v i)²`.
  2. **Part B — Direct Instantiation with the Proved Full-3D Tilted `S³` Linear Gap:**
     - `su2Full3DGap z := max 3 (|z| - 4)`, directly tied to the continuous tilted
       `S³ ≅ SU(2)` measure via `su2_full_3d_tilted_s3_linear_spectral_gap`.
     - `su2_4d_axial_block_linear_in_beta_gap`: in the 4D `SU(2)` small-field sector
       (`∀ i, 5 * β ≤ z i`, `β ≥ 2`) with off-diagonal Hessian row-sum bound
       `∑ j, κ i j ≤ α * β` (`0 ≤ α < 5`), the Otto–Reznikoff block gap satisfies
       `γ(β) = (5 - α) * β - 4 > 0` for all `β > 4 / (5 - α)`, growing linearly in `β`
       as `β → ∞`, with both quadratic coercivity and global interacting-block Poincaré
       inequality.
     - `su2_4d_block_gap_all_beta_of_small_hessian`: strong-to-intermediate stability —
       whenever `∑ j, κ i j ≤ 3 - γ₀` (`0 < γ₀`), `max 3 (|z i| - 4) - ∑ j, κ i j ≥ γ₀ > 0`
       uniformly for ALL `β ≥ 0` and ALL staple configurations `z : Fin N → ℝ`.
     - `su2_4d_block_otto_reznikoff_uniform_volume_gap`: plugs the Otto–Reznikoff
       block Poincaré constant `C_blk = 1 / ((5 - α) * β - 4)` into
       `DobrushinUniformVolumePoincare.dobrushin_l2_uniform_poincare_constant`,
       replacing the `exp(2 β P)` Holley–Stroock wall with a uniform-in-volume gap
       `γ_unif(β) = (1 - ρ)² * ((5 - α) * β - 4)` growing linearly in `β`.

  `what_it_does_not_establish`:
  - Does not derive the multi-link conditional-covariance inequality
    `∑ i, lam i * (v i)² ≤ ∑ i, ∑ j, v i * κ i j * v j + E_μ[|∇ F|²]` from the
    concrete 4D `SU(2)` Wilson Gibbs measure on `(S³)^{|E|}` (which requires the
    full Otto–Reznikoff Marton/Efron–Stein conditional-expectation differentiation
    on product manifolds).
  - Does not verify that the actual 4D axial-gauge-fixed Wilson Hessian row-sum
    satisfies `α < 5` across all small-field configurations or control the large-field
    complement where `‖S_ℓ‖ < 5`.
  - Does not establish the 4D continuum Yang–Mills mass gap (`scope: "exploratory_research"`).

  Wave 28-A non-convex Otto–Reznikoff coercivity adaptation credited to 0x90, Forgejo 0x90/yangs-mills-proof,
  PR 5 revision 4ce1f2882ed58b1d956431219c0a975b21993316 (Apache-2.0).
  Sources: continuum-gap/lean/NonConvexOttoReznikoffAndWannierInterlacing.lean,
  continuum-gap/audits/w28a-nonconvex-otto-reznikoff-and-wannier-lean.md,
  and continuum-gap/audits/w29a-blind-referee.md.
-/

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2Full3DTiltedS3LinearSpectralGap
import MathIR.YM.DobrushinUniformVolumePoincareBridge

open scoped BigOperators
open MeasureTheory Set
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.SU2TiltedS3AllCouplingSpectralGap
open MathIR.YM.SU2Full3DTiltedS3LinearSpectralGap
open MathIR.YM.DobrushinUniformVolumePoincare

namespace MathIR.YM.SU24DBlockOttoReznikoffGapBridge

-- ============================================================================
-- Section 1: Part A — Exact Otto–Reznikoff & Weighted Lyapunov Coercivity
-- ============================================================================

/-- The `N × N` Otto–Reznikoff interaction matrix `M` for an interacting `N`-link block
    with single-link spectral gaps `lam : Fin N → ℝ` and off-diagonal Hessian interaction
    bounds `κ : Fin N → Fin N → ℝ`: `M i j = lam i` if `i = j`, else `-κ i j`. -/
def ottoReznikoffMatrix {N : ℕ} (lam : Fin N → ℝ) (κ : Fin N → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if i = j then lam i else -κ i j

/-- Expansion of the Otto–Reznikoff quadratic form into its diagonal gap sum minus
    the off-diagonal interaction bilinear form (using `κ i i = 0`). -/
lemma ottoReznikoff_quadForm_eq {N : ℕ} (lam : Fin N → ℝ) (κ : Fin N → Fin N → ℝ)
    (hκ_diag : ∀ i, κ i i = 0) (v : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, v i * ottoReznikoffMatrix lam κ i j * v j =
      (∑ i : Fin N, lam i * (v i) ^ 2) - ∑ i : Fin N, ∑ j : Fin N, v i * κ i j * v j := by
  have hinner : ∀ i : Fin N,
      ∑ j : Fin N, v i * ottoReznikoffMatrix lam κ i j * v j =
        lam i * (v i) ^ 2 - ∑ j : Fin N, v i * κ i j * v j := by
    intro i
    have hsplit : ∀ j : Fin N,
        v i * ottoReznikoffMatrix lam κ i j * v j =
          (if i = j then lam i * (v i) ^ 2 else 0) - v i * κ i j * v j := by
      intro j
      unfold ottoReznikoffMatrix
      by_cases h : i = j
      · subst h
        simp [hκ_diag i]
        ring
      · simp [h]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [hinner, Finset.sum_sub_distrib]

/-- Weighted Young inequality without square roots: for `0 < w_i`, `0 < w_j`, and any `a, b : ℝ`,
    `2 * |a * b| ≤ (w_j / w_i) * a² + (w_i / w_j) * b²`. -/
lemma weighted_two_mul_abs_le {wi wj a b : ℝ} (hwi : 0 < wi) (hwj : 0 < wj) :
    2 * |a * b| ≤ (wj / wi) * a ^ 2 + (wi / wj) * b ^ 2 := by
  have hsq : 0 ≤ (wj * |a| - wi * |b|) ^ 2 := sq_nonneg _
  have hprod_pos : 0 < wi * wj := mul_pos hwi hwj
  have hdiv : 0 ≤ (wj * |a| - wi * |b|) ^ 2 / (wi * wj) := div_nonneg hsq hprod_pos.le
  have hrew : (wj * |a| - wi * |b|) ^ 2 / (wi * wj) =
      (wj / wi) * a ^ 2 + (wi / wj) * b ^ 2 - 2 * |a * b| := by
    rw [abs_mul]
    have hwi_ne : wi ≠ 0 := ne_of_gt hwi
    have hwj_ne : wj ≠ 0 := ne_of_gt hwj
    have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
    have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
    field_simp [hwi_ne, hwj_ne]
    nlinarith [ha2, hb2]
  linarith

/-- Symmetric weighted bilinear upper bound for a nonnegative symmetric interaction kernel `κ`:
    `∑ i, ∑ j, v i * κ i j * v j ≤ ∑ i, ((∑ j, κ i j * w j) / w i) * (v i)²`. -/
lemma weighted_interaction_bilinear_le {N : ℕ} {κ : Fin N → Fin N → ℝ} {w : Fin N → ℝ}
    (hκ_sym : ∀ i j, κ i j = κ j i)
    (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hw_pos : ∀ i, 0 < w i)
    (v : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, v i * κ i j * v j ≤
      ∑ i : Fin N, ((∑ j : Fin N, κ i j * w j) / w i) * (v i) ^ 2 := by
  have h2 :
      2 * (∑ i : Fin N, ∑ j : Fin N, v i * κ i j * v j) ≤
        ∑ i : Fin N, ∑ j : Fin N,
          κ i j * ((w j / w i) * (v i) ^ 2 + (w i / w j) * (v j) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : 2 * (v i * v j) ≤ 2 * |v i * v j| := by
      linarith [le_abs_self (v i * v j)]
    have h2' : 2 * |v i * v j| ≤ (w j / w i) * (v i) ^ 2 + (w i / w j) * (v j) ^ 2 :=
      weighted_two_mul_abs_le (hw_pos i) (hw_pos j)
    have h3 : 2 * (v i * v j) ≤ (w j / w i) * (v i) ^ 2 + (w i / w j) * (v j) ^ 2 :=
      le_trans h1 h2'
    have hmul := mul_le_mul_of_nonneg_left h3 (hκ_nn i j)
    linarith
  have hsplit :
      (∑ i : Fin N, ∑ j : Fin N,
          κ i j * ((w j / w i) * (v i) ^ 2 + (w i / w j) * (v j) ^ 2)) =
        (∑ i : Fin N, ∑ j : Fin N, κ i j * ((w j / w i) * (v i) ^ 2)) +
        (∑ i : Fin N, ∑ j : Fin N, κ i j * ((w i / w j) * (v j) ^ 2)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hsym_sum :
      (∑ i : Fin N, ∑ j : Fin N, κ i j * ((w i / w j) * (v j) ^ 2)) =
        ∑ i : Fin N, ∑ j : Fin N, κ i j * ((w j / w i) * (v i) ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hκ_sym j i]
  have hfactor :
      (∑ i : Fin N, ∑ j : Fin N, κ i j * ((w j / w i) * (v i) ^ 2)) =
        ∑ i : Fin N, ((∑ j : Fin N, κ i j * w j) / w i) * (v i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- **Theorem 1 (`weighted_otto_reznikoff_coercivity`):**
    Weighted Lyapunov Otto–Reznikoff quadratic-form coercivity.
    If `κ` is symmetric nonnegative with zero diagonal, `w : Fin N → ℝ` is strictly positive,
    and `∀ i, γ * w i ≤ lam i * w i - ∑ j, κ i j * w j`, then for EVERY `v : Fin N → ℝ`,
    `γ * ∑ i, (v i)² ≤ ∑ i, ∑ j, v i * ottoReznikoffMatrix lam κ i j * v j`. -/
theorem weighted_otto_reznikoff_coercivity {N : ℕ}
    {lam w : Fin N → ℝ} {κ : Fin N → Fin N → ℝ} {γ : ℝ}
    (hκ_diag : ∀ i, κ i i = 0)
    (hκ_sym : ∀ i j, κ i j = κ j i)
    (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hw_pos : ∀ i, 0 < w i)
    (hdom : ∀ i, γ * w i ≤ lam i * w i - ∑ j : Fin N, κ i j * w j)
    (v : Fin N → ℝ) :
    γ * ∑ i : Fin N, (v i) ^ 2 ≤
      ∑ i : Fin N, ∑ j : Fin N, v i * ottoReznikoffMatrix lam κ i j * v j := by
  rw [ottoReznikoff_quadForm_eq lam κ hκ_diag v]
  have hbil := weighted_interaction_bilinear_le hκ_sym hκ_nn hw_pos v
  have hdiag :
      γ * ∑ i : Fin N, (v i) ^ 2 ≤
        (∑ i : Fin N, lam i * (v i) ^ 2) -
          ∑ i : Fin N, ((∑ j : Fin N, κ i j * w j) / w i) * (v i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : γ ≤ lam i - (∑ j : Fin N, κ i j * w j) / w i := by
      have hwi := hw_pos i
      have hwi_ne : w i ≠ 0 := ne_of_gt hwi
      have hdiv := div_le_div_of_nonneg_right (hdom i) hwi.le
      have h1 : (γ * w i) / w i = γ := by field_simp [hwi_ne]
      have h2 : (lam i * w i - ∑ j : Fin N, κ i j * w j) / w i =
          lam i - (∑ j : Fin N, κ i j * w j) / w i := by field_simp [hwi_ne]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hi (sq_nonneg (v i))
    linarith
  linarith

/-- **Theorem 2 (`otto_reznikoff_quadratic_coercivity`):**
    Exact unweighted Otto–Reznikoff / Gershgorin diagonal-dominance coercivity.
    If `κ` is symmetric nonnegative with zero diagonal and `∀ i, γ ≤ lam i - ∑ j, κ i j`,
    then for EVERY `v : Fin N → ℝ`,
    `γ * ∑ i, (v i)² ≤ ∑ i, ∑ j, v i * ottoReznikoffMatrix lam κ i j * v j`. -/
theorem otto_reznikoff_quadratic_coercivity {N : ℕ}
    {lam : Fin N → ℝ} {κ : Fin N → Fin N → ℝ} {γ : ℝ}
    (hκ_diag : ∀ i, κ i i = 0)
    (hκ_sym : ∀ i j, κ i j = κ j i)
    (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hdom : ∀ i, γ ≤ lam i - ∑ j : Fin N, κ i j)
    (v : Fin N → ℝ) :
    γ * ∑ i : Fin N, (v i) ^ 2 ≤
      ∑ i : Fin N, ∑ j : Fin N, v i * ottoReznikoffMatrix lam κ i j * v j := by
  refine weighted_otto_reznikoff_coercivity (w := fun _ => (1 : ℝ))
    hκ_diag hκ_sym hκ_nn (fun _ => by norm_num) ?_ v
  intro i
  simpa using hdom i

/-- The same summed local Poincaré and cross-covariance comparison accepts
    a quadratic-form certificate on the native interaction matrix. -/
theorem otto_reznikoff_interacting_poincare_of_coercivity {N : ℕ}
    {lam v : Fin N → ℝ} {κ : Fin N → Fin N → ℝ} {γ VarF EnergyF : ℝ}
    (hκ_diag : ∀ i, κ i i = 0) (hγ : 0 ≤ γ)
    (hcoerc : γ * (∑ i, (v i) ^ 2) ≤
      ∑ i, ∑ j, v i * ottoReznikoffMatrix lam κ i j * v j)
    (hvar : VarF ≤ ∑ i : Fin N, (v i) ^ 2)
    (hOR : ∑ i : Fin N, lam i * (v i) ^ 2 ≤
      (∑ i : Fin N, ∑ j : Fin N, v i * κ i j * v j) + EnergyF) :
    γ * VarF ≤ EnergyF := by
  rw [ottoReznikoff_quadForm_eq lam κ hκ_diag v] at hcoerc
  linarith only [hcoerc, hOR, mul_le_mul_of_nonneg_left hvar hγ]

/-- **Theorem 3 (`weighted_otto_reznikoff_interacting_poincare`):**
    Weighted Lyapunov Otto–Reznikoff Interacting-Block Poincaré Theorem.
    For any interacting probability measure on an `N`-link block satisfying the
    Otto–Reznikoff conditional-covariance inequality
    `∑ i, lam i * (v i)² ≤ ∑ i, ∑ j, v i * κ i j * v j + EnergyF`
    with variance control `VarF ≤ ∑ i, (v i)²`, weighted diagonal dominance with
    `0 ≤ γ` yields the global interacting-block Poincaré inequality
    `γ * VarF ≤ EnergyF`. -/
theorem weighted_otto_reznikoff_interacting_poincare {N : ℕ}
    {lam w v : Fin N → ℝ} {κ : Fin N → Fin N → ℝ} {γ VarF EnergyF : ℝ}
    (hκ_diag : ∀ i, κ i i = 0)
    (hκ_sym : ∀ i j, κ i j = κ j i)
    (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hw_pos : ∀ i, 0 < w i)
    (hγ_nn : 0 ≤ γ)
    (hdom : ∀ i, γ * w i ≤ lam i * w i - ∑ j : Fin N, κ i j * w j)
    (hvar : VarF ≤ ∑ i : Fin N, (v i) ^ 2)
    (hOR : ∑ i : Fin N, lam i * (v i) ^ 2 ≤
      (∑ i : Fin N, ∑ j : Fin N, v i * κ i j * v j) + EnergyF) :
    γ * VarF ≤ EnergyF := by
  exact otto_reznikoff_interacting_poincare_of_coercivity hκ_diag hγ_nn
    (weighted_otto_reznikoff_coercivity hκ_diag hκ_sym hκ_nn hw_pos hdom v) hvar hOR

/-- **Theorem 4 (`otto_reznikoff_interacting_poincare`):**
    Unweighted Otto–Reznikoff Interacting-Block Poincaré Theorem.
    Under strict Gershgorin diagonal dominance `∀ i, γ ≤ lam i - ∑ j, κ i j` (`0 ≤ γ`),
    `VarF ≤ ∑ i, (v i)²`, and `∑ i, lam i * (v i)² ≤ ∑ i, ∑ j, v i * κ i j * v j + EnergyF`,
    deduces the global interacting-block Poincaré inequality `γ * VarF ≤ EnergyF`. -/
theorem otto_reznikoff_interacting_poincare {N : ℕ}
    {lam v : Fin N → ℝ} {κ : Fin N → Fin N → ℝ} {γ VarF EnergyF : ℝ}
    (hκ_diag : ∀ i, κ i i = 0)
    (hκ_sym : ∀ i j, κ i j = κ j i)
    (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hγ_nn : 0 ≤ γ)
    (hdom : ∀ i, γ ≤ lam i - ∑ j : Fin N, κ i j)
    (hvar : VarF ≤ ∑ i : Fin N, (v i) ^ 2)
    (hOR : ∑ i : Fin N, lam i * (v i) ^ 2 ≤
      (∑ i : Fin N, ∑ j : Fin N, v i * κ i j * v j) + EnergyF) :
    γ * VarF ≤ EnergyF := by
  refine weighted_otto_reznikoff_interacting_poincare (w := fun _ => (1 : ℝ))
    hκ_diag hκ_sym hκ_nn (fun _ => by norm_num) hγ_nn ?_ hvar hOR
  intro i
  simpa using hdom i

/-- Measure-theoretic packaging of `otto_reznikoff_interacting_poincare` for a concrete
    probability measure `μ` on a finite-link block configuration space `Ω`, observable
    `F : Ω → ℝ`, and squared gradient `gradSq : Ω → ℝ`. -/
theorem otto_reznikoff_probMeasure_poincare {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω)
    {F gradSq : Ω → ℝ}
    {lam v : Fin N → ℝ} {κ : Fin N → Fin N → ℝ} {γ : ℝ}
    (hκ_diag : ∀ i, κ i i = 0)
    (hκ_sym : ∀ i j, κ i j = κ j i)
    (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hγ_nn : 0 ≤ γ)
    (hdom : ∀ i, γ ≤ lam i - ∑ j : Fin N, κ i j)
    (hvar : probVariance μ F ≤ ∑ i : Fin N, (v i) ^ 2)
    (hOR : ∑ i : Fin N, lam i * (v i) ^ 2 ≤
      (∑ i : Fin N, ∑ j : Fin N, v i * κ i j * v j) + ∫ ω, gradSq ω ∂μ) :
    γ * probVariance μ F ≤ ∫ ω, gradSq ω ∂μ :=
  otto_reznikoff_interacting_poincare hκ_diag hκ_sym hκ_nn hγ_nn hdom hvar hOR

-- ============================================================================
-- Section 2: Part B — Direct Instantiation with the Proved Full-3D Tilted S³ Gap
-- ============================================================================

/-- Exact full-3D tilted `S³ ≅ SU(2)` single-link spectral gap lower bound
    `su2Full3DGap z = max 3 (|z| - 4)`, proved in
    `SU2Full3DTiltedS3LinearSpectralGap.su2_full_3d_tilted_s3_linear_spectral_gap`. -/
noncomputable def su2Full3DGap (z : ℝ) : ℝ :=
  max 3 (|z| - 4)

lemma su2Full3DGap_pos (z : ℝ) : 0 < su2Full3DGap z := by
  unfold su2Full3DGap
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (le_max_left 3 _)

lemma su2Full3DGap_ge_three (z : ℝ) : 3 ≤ su2Full3DGap z :=
  le_max_left 3 (|z| - 4)

lemma su2Full3DGap_ge_abs_sub_four (z : ℝ) : |z| - 4 ≤ su2Full3DGap z :=
  le_max_right 3 (|z| - 4)

/-- Direct bridge confirming that `su2Full3DGap (z i)` is a verified single-link
    full-3D spectral gap on the continuous tilted `S³ ≅ SU(2)` measure
    `(s3TiltedMeasure (z i)).prod μ_S2` for every link `i : Fin N`. -/
theorem su2_full_3d_link_gap_certificate {Ω₂ : Type*} [MeasurableSpace Ω₂] {N : ℕ}
    (z : Fin N → ℝ) (μ_S2 : Measure Ω₂) [IsProbabilityMeasure μ_S2]
    (i : Fin N) {F Fx Γ_S2 : ℝ × Ω₂ → ℝ}
    (hF_int : Integrable F ((s3TiltedMeasure (z i)).prod μ_S2))
    (hF2_int : Integrable (fun p => (F p) ^ 2) ((s3TiltedMeasure (z i)).prod μ_S2))
    (hFx_meas : AEStronglyMeasurable Fx ((s3TiltedMeasure (z i)).prod μ_S2))
    (hF_deriv : ∀ᵐ ω ∂μ_S2, ∀ x ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun t => F (t, ω)) (Fx (x, ω)) x)
    (hFx_cont : ∀ᵐ ω ∂μ_S2, ContinuousOn (fun x => Fx (x, ω)) (Icc (-1 : ℝ) 1))
    (hFbar_deriv : ∀ x ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun t => ∫ ω, F (t, ω) ∂μ_S2) (∫ ω, Fx (x, ω) ∂μ_S2) x)
    (hFbar'_cont : ContinuousOn (fun x => ∫ ω, Fx (x, ω) ∂μ_S2) (Icc (-1 : ℝ) 1))
    (hFx_int_slice : ∀ x ∈ Icc (-1 : ℝ) 1, Integrable (fun ω => Fx (x, ω)) μ_S2)
    (hFx2_int_slice : ∀ x ∈ Icc (-1 : ℝ) 1, Integrable (fun ω => (Fx (x, ω)) ^ 2) μ_S2)
    (hRad_int : Integrable (fun p : ℝ × Ω₂ => (1 - p.1 ^ 2) * (Fx p) ^ 2)
      ((s3TiltedMeasure (z i)).prod μ_S2))
    (hAngMetric_int : Integrable (fun p : ℝ × Ω₂ => Γ_S2 p / (1 - p.1 ^ 2))
      ((s3TiltedMeasure (z i)).prod μ_S2))
    (hΓ_nonneg : ∀ p, 0 ≤ Γ_S2 p)
    (hS2_poincare : ∀ x ∈ Icc (-1 : ℝ) 1,
      probVariance μ_S2 (fun ω => F (x, ω)) ≤ (1 / 2 : ℝ) * ∫ ω, Γ_S2 (x, ω) ∂μ_S2) :
    su2Full3DGap (z i) * probVariance ((s3TiltedMeasure (z i)).prod μ_S2) F ≤
      ∫ p, ((1 - p.1 ^ 2) * (Fx p) ^ 2 + Γ_S2 p / (1 - p.1 ^ 2))
        ∂((s3TiltedMeasure (z i)).prod μ_S2) :=
  su2_full_3d_tilted_s3_linear_spectral_gap (z i) μ_S2
    hF_int hF2_int hFx_meas hF_deriv hFx_cont hFbar_deriv hFbar'_cont
    hFx_int_slice hFx2_int_slice hRad_int hAngMetric_int hΓ_nonneg hS2_poincare

/-- **Theorem 5 (`su2_4d_axial_block_linear_in_beta_gap`):**
    **4D `SU(2)` Axial-Gauge Block Weak-Coupling Linear-in-`β` Spectral Gap:**
    In the 4D `SU(2)` small-field sector (`∀ i, 5 * β ≤ z i`, `β ≥ 2`) where each free link
    has off-diagonal Hessian row-sum `∑ j, κ i j ≤ α * β` with `0 ≤ α < 5`, the
    Otto–Reznikoff matrix built from the proved full-3D tilted `S³` single-link spectral
    gaps `su2Full3DGap (z i) = max 3 (|z i| - 4)` has diagonal-dominance margin
    `γ(β) = (5 - α) * β - 4`:
    1. `0 < (5 - α) * β - 4` for all `β > 4 / (5 - α)` (strictly positive and growing
       linearly in `β` as `β → ∞`),
    2. exact quadratic-form coercivity for every `v : Fin N → ℝ`,
    3. global interacting-block Poincaré inequality `((5 - α) * β - 4) * VarF ≤ EnergyF`
       whenever `VarF ≤ ∑ i, (v i)²` and the Otto–Reznikoff conditional-covariance
       inequality holds, and
    4. uniform weak-coupling Hessian-to-gap ratio bound `(α * β) / su2Full3DGap (z i) ≤ α / 3`
       from `su2_4d_weak_coupling_hessian_ratio_bounded`. -/
theorem su2_4d_axial_block_linear_in_beta_gap {N : ℕ}
    {z : Fin N → ℝ} {κ : Fin N → Fin N → ℝ} {β α : ℝ}
    (hκ_diag : ∀ i, κ i i = 0)
    (hκ_sym : ∀ i j, κ i j = κ j i)
    (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hβ : 2 ≤ β)
    (hα0 : 0 ≤ α)
    (hα5 : α < 5)
    (hz : ∀ i, 5 * β ≤ z i)
    (hrow : ∀ i, ∑ j : Fin N, κ i j ≤ α * β)
    (hβ_thresh : 4 / (5 - α) < β) :
    let γ : ℝ := (5 - α) * β - 4
    0 < γ ∧
    (∀ v : Fin N → ℝ,
      γ * ∑ i : Fin N, (v i) ^ 2 ≤
        ∑ i : Fin N, ∑ j : Fin N,
          v i * ottoReznikoffMatrix (fun k => su2Full3DGap (z k)) κ i j * v j) ∧
    (∀ (v : Fin N → ℝ) (VarF EnergyF : ℝ),
      VarF ≤ ∑ i : Fin N, (v i) ^ 2 →
      ∑ i : Fin N, su2Full3DGap (z i) * (v i) ^ 2 ≤
        (∑ i : Fin N, ∑ j : Fin N, v i * κ i j * v j) + EnergyF →
      γ * VarF ≤ EnergyF) ∧
    (∀ i : Fin N, (α * β) / su2Full3DGap (z i) ≤ α / 3) := by
  intro γ
  have h5mα : 0 < 5 - α := sub_pos.mpr hα5
  have hγ_pos : 0 < γ := by
    have hmul := (div_lt_iff₀ h5mα).mp hβ_thresh
    dsimp only [γ]
    linarith
  have hdom : ∀ i : Fin N, γ ≤ su2Full3DGap (z i) - ∑ j : Fin N, κ i j := by
    intro i
    have hzi_nn : 0 ≤ z i := by linarith [hz i]
    have hgap_ge : 5 * β - 4 ≤ su2Full3DGap (z i) := by
      have h1 : 5 * β - 4 ≤ |z i| - 4 := by
        rw [abs_of_nonneg hzi_nn]
        linarith [hz i]
      exact le_trans h1 (su2Full3DGap_ge_abs_sub_four (z i))
    have hri := hrow i
    dsimp only [γ]
    linarith
  refine ⟨hγ_pos, ?_, ?_, ?_⟩
  · intro v
    exact otto_reznikoff_quadratic_coercivity hκ_diag hκ_sym hκ_nn hdom v
  · intro v VarF EnergyF hvar hOR
    exact otto_reznikoff_interacting_poincare hκ_diag hκ_sym hκ_nn hγ_pos.le hdom hvar hOR
  · intro i
    exact (su2_4d_weak_coupling_hessian_ratio_bounded hβ (hz i) hα0).2

/-- **Theorem 6 (`su2_4d_block_gap_all_beta_of_small_hessian`):**
    **Strong-to-Intermediate Gap Stability Uniformly in All Couplings `β ≥ 0`:**
    Whenever the off-diagonal Hessian row-sums satisfy `∑ j, κ i j ≤ 3 - γ₀` with `0 < γ₀`,
    the Otto–Reznikoff matrix built from `su2Full3DGap (z i) = max 3 (|z i| - 4)` satisfies
    `γ₀ ≤ su2Full3DGap (z i) - ∑ j, κ i j` uniformly for ALL staple field strengths
    `z : Fin N → ℝ` (including `z i = 0`, hence uniformly across all `β ≥ 0` and all
    field configurations), yielding both quadratic coercivity and the interacting-block
    Poincaré inequality with uniform gap `γ₀ > 0`. -/
theorem su2_4d_block_gap_all_beta_of_small_hessian {N : ℕ}
    {z : Fin N → ℝ} {κ : Fin N → Fin N → ℝ} {γ₀ : ℝ}
    (hκ_diag : ∀ i, κ i i = 0)
    (hκ_sym : ∀ i j, κ i j = κ j i)
    (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hγ₀_pos : 0 < γ₀)
    (hrow : ∀ i, ∑ j : Fin N, κ i j ≤ 3 - γ₀) :
    (∀ i : Fin N, γ₀ ≤ su2Full3DGap (z i) - ∑ j : Fin N, κ i j) ∧
    (∀ v : Fin N → ℝ,
      γ₀ * ∑ i : Fin N, (v i) ^ 2 ≤
        ∑ i : Fin N, ∑ j : Fin N,
          v i * ottoReznikoffMatrix (fun k => su2Full3DGap (z k)) κ i j * v j) ∧
    (∀ (v : Fin N → ℝ) (VarF EnergyF : ℝ),
      VarF ≤ ∑ i : Fin N, (v i) ^ 2 →
      ∑ i : Fin N, su2Full3DGap (z i) * (v i) ^ 2 ≤
        (∑ i : Fin N, ∑ j : Fin N, v i * κ i j * v j) + EnergyF →
      γ₀ * VarF ≤ EnergyF) := by
  have hdom : ∀ i : Fin N, γ₀ ≤ su2Full3DGap (z i) - ∑ j : Fin N, κ i j := by
    intro i
    linarith [su2Full3DGap_ge_three (z i), hrow i]
  refine ⟨hdom, ?_, ?_⟩
  · intro v
    exact otto_reznikoff_quadratic_coercivity hκ_diag hκ_sym hκ_nn hdom v
  · intro v VarF EnergyF hvar hOR
    exact otto_reznikoff_interacting_poincare hκ_diag hκ_sym hκ_nn hγ₀_pos.le hdom hvar hOR

-- ============================================================================
-- Section 3: Uniform-in-Volume Dobrushin Composition (Bypassing Holley–Stroock)
-- ============================================================================

/-- **Theorem 7 (`su2_4d_block_otto_reznikoff_uniform_volume_gap`):**
    Plugs the Otto–Reznikoff axial-block weak-coupling gap `γ(β) = (5 - α) * β - 4`
    (with block Poincaré constant `C_blk = 1 / γ(β)`, replacing the `exp(2 β P)`
    Holley–Stroock wall in `DobrushinUniformVolumePoincare.wilson_uniform_volume_poincare_and_gap`)
    into `dobrushin_l2_uniform_poincare_constant` across `M` coarse blocks with
    volume-independent Dobrushin contraction `0 ≤ ρ < 1`.
    Yields a volume-independent spectral gap
    `γ_unif(β) = (1 - ρ)² * ((5 - α) * β - 4) > 0`
    that **grows linearly in `β`** as `β → ∞`. -/
theorem su2_4d_block_otto_reznikoff_uniform_volume_gap {M : ℕ}
    {A : Matrix (Fin M) (Fin M) ℝ} {β α ρ Var : ℝ}
    (hA : ∀ i j, 0 ≤ A i j)
    (hα5 : α < 5)
    (hβ_thresh : 4 / (5 - α) < β)
    (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1)
    (hrow : ∀ i, ∑ j : Fin M, A i j ≤ ρ)
    (hcol : ∀ j, ∑ i : Fin M, A i j ≤ ρ)
    {d g E_Γ : Fin M → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + (A.mulVec d) i)
    (hvar : Var ≤ (1 / ((5 - α) * β - 4)) * ∑ i : Fin M, (d i) ^ 2)
    (henergy : ∑ i : Fin M, (g i) ^ 2 ≤ ∑ i : Fin M, E_Γ i) :
    let γ_blk : ℝ := (5 - α) * β - 4
    let C_blk : ℝ := 1 / γ_blk
    Var ≤ uniformPoincareConst C_blk ρ * ∑ i : Fin M, E_Γ i ∧
    0 < uniformSpectralGap C_blk ρ ∧
    uniformSpectralGap C_blk ρ = (1 - ρ) ^ 2 * γ_blk ∧
    ((1 - ρ) ^ 2 * γ_blk) * Var ≤ ∑ i : Fin M, E_Γ i := by
  intro γ_blk C_blk
  have h5mα : 0 < 5 - α := sub_pos.mpr hα5
  have hγ_pos : 0 < γ_blk := by
    have hmul := (div_lt_iff₀ h5mα).mp hβ_thresh
    dsimp only [γ_blk]
    linarith
  have hC_pos : 0 < C_blk := one_div_pos.mpr hγ_pos
  have hPI := dobrushin_l2_uniform_poincare_constant hA hC_pos.le hρ0 hρ1
    hrow hcol hd_nn hrec hvar henergy
  have hgap_pos : 0 < uniformSpectralGap C_blk ρ := uniformSpectralGap_pos hC_pos hρ1
  have hgap_eq : uniformSpectralGap C_blk ρ = (1 - ρ) ^ 2 * γ_blk := by
    unfold uniformSpectralGap
    dsimp only [C_blk]
    field_simp [ne_of_gt hγ_pos]
  have hCunif_pos : 0 < uniformPoincareConst C_blk ρ := uniformPoincareConst_pos hC_pos hρ1
  have hmul : uniformSpectralGap C_blk ρ * Var ≤
      uniformSpectralGap C_blk ρ * (uniformPoincareConst C_blk ρ * ∑ i : Fin M, E_Γ i) :=
    mul_le_mul_of_nonneg_left hPI hgap_pos.le
  have hcancel : uniformSpectralGap C_blk ρ * (uniformPoincareConst C_blk ρ * ∑ i : Fin M, E_Γ i) =
      ∑ i : Fin M, E_Γ i := by
    rw [uniformSpectralGap_eq_inv, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hCunif_pos), one_mul]
  refine ⟨hPI, hgap_pos, hgap_eq, ?_⟩
  rw [← hgap_eq]
  linarith

-- ============================================================================
-- Section 4: Explicit Axiom Audit
-- ============================================================================

#print axioms weighted_otto_reznikoff_coercivity
#print axioms otto_reznikoff_quadratic_coercivity
#print axioms weighted_otto_reznikoff_interacting_poincare
#print axioms otto_reznikoff_interacting_poincare
#print axioms otto_reznikoff_probMeasure_poincare
#print axioms su2_full_3d_link_gap_certificate
#print axioms su2_4d_axial_block_linear_in_beta_gap
#print axioms su2_4d_block_gap_all_beta_of_small_hessian
#print axioms su2_4d_block_otto_reznikoff_uniform_volume_gap

end MathIR.YM.SU24DBlockOttoReznikoffGapBridge

#print axioms MathIR.YM.SU24DBlockOttoReznikoffGapBridge.otto_reznikoff_interacting_poincare_of_coercivity
