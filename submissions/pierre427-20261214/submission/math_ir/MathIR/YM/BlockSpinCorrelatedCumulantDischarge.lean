/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import Mathlib.Analysis.Matrix.Spectrum
import MathIR.YM.BlockSpinCorrelatedGaussianTail

/-!
# 4D SU(2) 2^4-Block-Spin RG (Track B3, Phase 7): Spectral-Floor `hRow` & 2-Loop `h_u2` Discharge

Closes the two remaining algebraic/analytic premises on the correlated 135-dim
single-cell fluctuation Gaussian integral:

1. **Spectral-floor `hRow` discharge (`invSqrtHessian`):**
   For any real symmetric fluctuation Hessian `H : Matrix (Fin 135) (Fin 135) ℝ`
   (`hH : H.IsHermitian`) with uniform spectral lower bound
     `∀ x : Fin 135 → ℝ, λ_min * (∑ p, x p ^ 2) ≤ ∑ p, x p * (H.mulVec x p)` (`λ_min > 0`),
   constructs `A := invSqrtHessian hH β` via `Matrix.IsHermitian.spectral_theorem` and
   proves unconditionally for all `β > 0`:
   - `invSqrtHessian_eigenvalues_ge`: `∀ k, λ_min ≤ hH.eigenvalues k`,
   - `invSqrtHessian_mul_transpose_mul_smul`: `(A * Aᵀ) * (β • H) = 1` and
     `(β • H) * (A * Aᵀ) = 1` (hence `A * Aᵀ = (β • H)⁻¹`),
   - `invSqrtHessian_row_sum_sq_le`: `∀ p, ∑ q, (A p q)^2 ≤ (1 / √λ_min)^2 / β`,
     **discharging `hRow` directly with `C_op = 1 / √λ_min`!**

2. **Concrete `h_u2` discharge (`correlatedCellGaussian_twoLoopCumulant_le`):**
   On `correlatedCellGaussian A` under `hRow` and true Wilson scaling
   (`|V_even a| ≤ (k4 * β) ∑ ‖a_i‖^4 + (1/10) ∑ ‖a_i‖^2`,
    `|V_odd a| ≤ (k3 * β) ∑ ‖a_i‖^3`),
   proves unconditionally for all `β ≥ 1` directly from the 2nd, 4th, 6th, and 8th
   Gaussian MGF moments (`n = 2, 4, 6, 8`):
     `|cellTwoLoopCumulant (correlatedCellGaussian A) δ R_act V_even| ≤ corrTwoLoopConst C_op k3 k4 / β`,
   **discharging `h_u2` with an explicit `β`-independent constant!**

3. **End-to-end Hessian-Driven Correlated Polymer Extraction (`hessianFluctuation_log_polymer_bound`)
   + Non-Vacuity Witness (`hessianFluctuation_nonvacuity_large_beta`):**
   Given ONLY a symmetric `H ≥ λ_min I` (`λ_min > 0`) and a Wilson-scaled remainder
   splitting `V_tot = V_odd + V_even`, discharges **`hEven`, `hRow`, `h_tail`, `h_cub`,
   `hCap`, `h_u2`, AND `hSmallZ` all at once**, and proves explicit non-vacuity for all
   sufficiently large `β ≥ β₀(λ_min, k3, k4)`.
-/

open scoped BigOperators NNReal Matrix
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BlockSpinCorrelatedCumulantDischarge

open MathIR.YM.BlockSpinSmallFieldGaussian
open MathIR.YM.BlockSpinSmallFieldExtraction
open MathIR.YM.BlockSpinSmearedExtraction
open MathIR.YM.BlockSpinSingleCellFluctuationIntegral
open MathIR.YM.BlockSpinConcreteGaussianTail
open MathIR.YM.BlockSpinCorrelatedGaussianTail

-- ============================================================================
-- Section 1: Spectral-Floor Inverse Square Root `A = (β H)^{-1/2}` & `hRow`
-- ============================================================================

/-- Spectral lower bound on every eigenvalue of a real symmetric matrix `H`
    satisfying `∀ x, λ_min * ∑ p, (x p)^2 ≤ ∑ p, x p * (H *ᵥ x) p`. -/
theorem hermitian_eigenvalues_ge_of_quadForm_ge
    {H : Matrix (Fin 135) (Fin 135) ℝ} (hH : H.IsHermitian) {lam_min : ℝ}
    (hSpec : ∀ x : Fin 135 → ℝ, lam_min * (∑ p : Fin 135, x p ^ 2) ≤
      ∑ p : Fin 135, x p * (H.mulVec x p))
    (k : Fin 135) :
    lam_min ≤ hH.eigenvalues k := by
  set v : Fin 135 → ℝ := ⇑(hH.eigenvectorBasis k)
  have hv_norm : ∑ p : Fin 135, v p ^ 2 = 1 := by
    have hn : ‖hH.eigenvectorBasis k‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
    have hsq : ‖hH.eigenvectorBasis k‖ ^ 2 = ∑ p : Fin 135, ‖v p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    rw [hn, one_pow] at hsq
    exact hsq.symm
  have heig : hH.eigenvalues k = ∑ p : Fin 135, v p * (H.mulVec v p) := by
    have h1 := hH.eigenvalues_eq k
    simpa only [RCLike.re_to_real, dotProduct, star_trivial] using h1
  have hq := hSpec v
  rw [hv_norm, mul_one, ← heig] at hq
  exact hq

/-- Concrete inverse square root `A = (β H)^{-1/2}` constructed via the orthogonal
    spectral diagonalization `H = U diag(λ_k) Uᵀ`. -/
noncomputable def invSqrtHessian
    {H : Matrix (Fin 135) (Fin 135) ℝ} (hH : H.IsHermitian) (β : ℝ) :
    Matrix (Fin 135) (Fin 135) ℝ :=
  (hH.eigenvectorUnitary : Matrix (Fin 135) (Fin 135) ℝ) *
    Matrix.diagonal (fun k => (Real.sqrt (β * hH.eigenvalues k))⁻¹) *
    (hH.eigenvectorUnitary : Matrix (Fin 135) (Fin 135) ℝ)ᵀ

/-- `invSqrtHessian hH β` is symmetric (`Aᵀ = A`). -/
theorem invSqrtHessian_transpose
    {H : Matrix (Fin 135) (Fin 135) ℝ} (hH : H.IsHermitian) (β : ℝ) :
    (invSqrtHessian hH β)ᵀ = invSqrtHessian hH β := by
  unfold invSqrtHessian
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

/-- Exact covariance identity: `A * Aᵀ = U diag((β λ_k)⁻¹) Uᵀ`. -/
theorem invSqrtHessian_mul_transpose
    {H : Matrix (Fin 135) (Fin 135) ℝ} (hH : H.IsHermitian) {lam_min β : ℝ}
    (hlam : 0 < lam_min) (hβ : 0 < β)
    (hSpec : ∀ x : Fin 135 → ℝ, lam_min * (∑ p : Fin 135, x p ^ 2) ≤
      ∑ p : Fin 135, x p * (H.mulVec x p)) :
    invSqrtHessian hH β * (invSqrtHessian hH β)ᵀ =
      (hH.eigenvectorUnitary : Matrix (Fin 135) (Fin 135) ℝ) *
        Matrix.diagonal (fun k => (β * hH.eigenvalues k)⁻¹) *
        (hH.eigenvectorUnitary : Matrix (Fin 135) (Fin 135) ℝ)ᵀ := by
  rw [invSqrtHessian_transpose]
  unfold invSqrtHessian
  set U : Matrix (Fin 135) (Fin 135) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 135) (Fin 135) ℝ)
  set D : Matrix (Fin 135) (Fin 135) ℝ :=
    Matrix.diagonal (fun k => (Real.sqrt (β * hH.eigenvalues k))⁻¹)
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  calc (U * D * Uᵀ) * (U * D * Uᵀ)
      = U * D * (Uᵀ * U) * D * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (D * D) * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun k => (β * hH.eigenvalues k)⁻¹) * Uᵀ := by
        congr 2
        dsimp only [D]
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext k
        have hk : 0 < β * hH.eigenvalues k :=
          mul_pos hβ (lt_of_lt_of_le hlam (hermitian_eigenvalues_ge_of_quadForm_ge hH hSpec k))
        rw [← mul_inv, Real.mul_self_sqrt hk.le]

/-- Exact inverse identity: `(A * Aᵀ) * (β • H) = 1` and `(β • H) * (A * Aᵀ) = 1`,
    proving `A * Aᵀ = (β • H)⁻¹`. -/
theorem invSqrtHessian_mul_transpose_eq_inv
    {H : Matrix (Fin 135) (Fin 135) ℝ} (hH : H.IsHermitian) {lam_min β : ℝ}
    (hlam : 0 < lam_min) (hβ : 0 < β)
    (hSpec : ∀ x : Fin 135 → ℝ, lam_min * (∑ p : Fin 135, x p ^ 2) ≤
      ∑ p : Fin 135, x p * (H.mulVec x p)) :
    (invSqrtHessian hH β * (invSqrtHessian hH β)ᵀ) * (β • H) = 1 ∧
    (β • H) * (invSqrtHessian hH β * (invSqrtHessian hH β)ᵀ) = 1 ∧
    invSqrtHessian hH β * (invSqrtHessian hH β)ᵀ = (β • H)⁻¹ := by
  set U : Matrix (Fin 135) (Fin 135) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 135) (Fin 135) ℝ)
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUUt : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hH_diag : β • H = U * Matrix.diagonal (fun k => β * hH.eigenvalues k) * Uᵀ := by
    have hst := hH.spectral_theorem
    have hH_eq : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hst
    conv_lhs => rw [hH_eq]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  have hcov := invSqrtHessian_mul_transpose hH hlam hβ hSpec
  have hne : ∀ k : Fin 135, β * hH.eigenvalues k ≠ 0 := fun k =>
    (mul_pos hβ (lt_of_lt_of_le hlam (hermitian_eigenvalues_ge_of_quadForm_ge hH hSpec k))).ne'
  have hleft : (invSqrtHessian hH β * (invSqrtHessian hH β)ᵀ) * (β • H) = 1 := by
    rw [hcov, hH_diag]
    calc (U * Matrix.diagonal (fun k => (β * hH.eigenvalues k)⁻¹) * Uᵀ) *
          (U * Matrix.diagonal (fun k => β * hH.eigenvalues k) * Uᵀ)
        = U * Matrix.diagonal (fun k => (β * hH.eigenvalues k)⁻¹) * (Uᵀ * U) *
            Matrix.diagonal (fun k => β * hH.eigenvalues k) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => (β * hH.eigenvalues k)⁻¹) *
            Matrix.diagonal (fun k => β * hH.eigenvalues k)) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun k => (β * hH.eigenvalues k)⁻¹ * (β * hH.eigenvalues k)) = fun _ => 1 := by
            funext k; exact inv_mul_cancel₀ (hne k)
          rw [h1, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hUUt]
  have hright : (β • H) * (invSqrtHessian hH β * (invSqrtHessian hH β)ᵀ) = 1 :=
    mul_eq_one_comm.mp hleft
  exact ⟨hleft, hright, (Matrix.inv_eq_left_inv hleft).symm⟩

/-- **Unconditional Spectral-Floor `hRow` Discharge (`C_op = 1 / √lam_min`):**
    For any real symmetric `H ≥ lam_min I` (`lam_min > 0`) and `β > 0`, every row `p`
    of `A := invSqrtHessian hH β` satisfies:
      `∑ q : Fin 135, (A p q)^2 ≤ (1 / Real.sqrt lam_min)^2 / β`. -/
theorem invSqrtHessian_row_sum_sq_le
    {H : Matrix (Fin 135) (Fin 135) ℝ} (hH : H.IsHermitian) {lam_min β : ℝ}
    (hlam : 0 < lam_min) (hβ : 0 < β)
    (hSpec : ∀ x : Fin 135 → ℝ, lam_min * (∑ p : Fin 135, x p ^ 2) ≤
      ∑ p : Fin 135, x p * (H.mulVec x p))
    (p : Fin 135) :
    ∑ q : Fin 135, (invSqrtHessian hH β p q) ^ 2 ≤ (1 / Real.sqrt lam_min) ^ 2 / β := by
  set U : Matrix (Fin 135) (Fin 135) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 135) (Fin 135) ℝ)
  have hUUt : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hrow_eq : ∑ q : Fin 135, (invSqrtHessian hH β p q) ^ 2 =
      (invSqrtHessian hH β * (invSqrtHessian hH β)ᵀ) p p := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.transpose_apply, sq]
  rw [hrow_eq, invSqrtHessian_mul_transpose hH hlam hβ hSpec]
  have hdiag_entry :
      (U * Matrix.diagonal (fun k => (β * hH.eigenvalues k)⁻¹) * Uᵀ) p p =
        ∑ k : Fin 135, U p k ^ 2 * (β * hH.eigenvalues k)⁻¹ := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  rw [hdiag_entry]
  have hU_row_sq : ∑ k : Fin 135, U p k ^ 2 = 1 := by
    have hpp := congrFun (congrFun hUUt p) p
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hpp
    simpa only [Matrix.transpose_apply, sq] using hpp
  have hbound_eq : (1 / Real.sqrt lam_min) ^ 2 / β = (β * lam_min)⁻¹ := by
    rw [div_pow, one_pow, Real.sq_sqrt hlam.le]
    field_simp
  rw [hbound_eq]
  calc ∑ k : Fin 135, U p k ^ 2 * (β * hH.eigenvalues k)⁻¹
      ≤ ∑ k : Fin 135, U p k ^ 2 * (β * lam_min)⁻¹ := by
        apply Finset.sum_le_sum
        intro k _
        have hk := hermitian_eigenvalues_ge_of_quadForm_ge hH hSpec k
        have hinv : (β * hH.eigenvalues k)⁻¹ ≤ (β * lam_min)⁻¹ :=
          inv_anti₀ (mul_pos hβ hlam) (mul_le_mul_of_nonneg_left hk hβ.le)
        exact mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
    _ = (∑ k : Fin 135, U p k ^ 2) * (β * lam_min)⁻¹ := (Finset.sum_mul _ _ _).symm
    _ = (β * lam_min)⁻¹ := by rw [hU_row_sq, one_mul]

-- ============================================================================
-- Section 2: Concrete `h_u2` Discharge via 2nd, 4th, 6th, 8th MGF Moments
-- ============================================================================

/-- Explicit `β`-independent 2-loop cumulant constant `C_2(C_op, k3, k4)` derived
    directly from the 2nd, 4th, 6th, and 8th Gaussian MGF moments on `correlatedCellGaussian A`. -/
noncomputable def corrTwoLoopConst (C_op k3 k4 : ℝ) : ℝ :=
  (k4 * (45 * 3 * (3 * (4 * (Nat.factorial 4 : ℝ) * C_op ^ 4))) +
    (1 / 10 : ℝ) * (45 * 3 * (4 * (Nat.factorial 2 : ℝ) * C_op ^ 2))) +
  (k3 ^ 2 * (45 * 9 * (45 * 3 * (4 * (Nat.factorial 6 : ℝ) * C_op ^ 6))) +
    2 * k4 ^ 2 * (45 * 27 * (45 * 3 * (4 * (Nat.factorial 8 : ℝ) * C_op ^ 8))) +
    (2 / 100 : ℝ) * (45 * 3 * (45 * 3 * (4 * (Nat.factorial 4 : ℝ) * C_op ^ 4))))

theorem corrTwoLoopConst_nonneg {C_op k3 k4 : ℝ} (_hCop : 0 ≤ C_op) (_hk3 : 0 ≤ k3) (hk4 : 0 ≤ k4) :
    0 ≤ corrTwoLoopConst C_op k3 k4 := by
  unfold corrTwoLoopConst
  positivity

/-- Helper: sum of `n`-th coordinate absolute moments on `correlatedCellGaussian A`. -/
theorem correlatedCellGaussian_sum_abs_pow_le
    (A : Matrix (Fin 135) (Fin 135) ℝ) (n : ℕ) (hn : 1 ≤ n)
    {v_max : ℝ} (hv_max : 0 < v_max)
    (hRow : ∀ p : Fin 135, ∑ q : Fin 135, (A p q) ^ 2 ≤ v_max) :
    Integrable (fun a : CellFluct => ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ n)
      (correlatedCellGaussian A) ∧
    (∫ a : CellFluct, (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ n) ∂(correlatedCellGaussian A)) ≤
      45 * 3 * (4 * (n.factorial : ℝ) * (Real.sqrt v_max) ^ n) := by
  have hint : Integrable (fun a : CellFluct => ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ n)
      (correlatedCellGaussian A) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => (correlatedCellGaussian_integral_coord_abs_pow_le A n hn hv_max hRow i j).1))
  refine ⟨hint, ?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (correlatedCellGaussian_integral_coord_abs_pow_le A n hn hv_max hRow i j).1))]
  calc ∑ i : Fin 45, ∫ a : CellFluct, (∑ j : Fin 3, |a i j| ^ n) ∂(correlatedCellGaussian A)
      ≤ ∑ _i : Fin 45, (3 * (4 * (n.factorial : ℝ) * (Real.sqrt v_max) ^ n)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_finsetSum _ (fun j _ =>
          (correlatedCellGaussian_integral_coord_abs_pow_le A n hn hv_max hRow i j).1)]
        calc ∑ j : Fin 3, ∫ a : CellFluct, |a i j| ^ n ∂(correlatedCellGaussian A)
            ≤ ∑ _j : Fin 3, (4 * (n.factorial : ℝ) * (Real.sqrt v_max) ^ n) :=
              Finset.sum_le_sum (fun j _ =>
                (correlatedCellGaussian_integral_coord_abs_pow_le A n hn hv_max hRow i j).2)
          _ = 3 * (4 * (n.factorial : ℝ) * (Real.sqrt v_max) ^ n) := by simp
    _ = 45 * 3 * (4 * (n.factorial : ℝ) * (Real.sqrt v_max) ^ n) := by simp [mul_assoc]

/-- **Unconditional Concrete `h_u2` Discharge on `correlatedCellGaussian A`:**
    Under `hRow` (`∀ p, ∑ q, (A p q)^2 ≤ C_op^2 / β`) and true Wilson scaling
    on `Ω_sf(δ)`:
    - `|V_even a| ≤ (k4 * β) ∑ ‖a_i‖^4 + (1/10) ∑ ‖a_i‖^2`,
    - `|V_odd a| ≤ (k3 * β) ∑ ‖a_i‖^3`,
    proves unconditionally for all `β ≥ 1`:
      `|cellTwoLoopCumulant (correlatedCellGaussian A) δ R_act V_even| ≤ corrTwoLoopConst C_op k3 k4 / β`. -/
theorem correlatedCellGaussian_twoLoopCumulant_le
    (A : Matrix (Fin 135) (Fin 135) ℝ) {β δ C_op k3 k4 : ℝ}
    (hβ : 1 ≤ β) (hCop : 0 < C_op) (_hk3 : 0 ≤ k3) (hk4 : 0 ≤ k4)
    (hRow : ∀ p : Fin 135, ∑ q : Fin 135, (A p q) ^ 2 ≤ C_op ^ 2 / β)
    (R_act V_odd V_even : CellFluct → ℝ)
    (hSplit : ∀ a ∈ cellSmallFieldDomain δ, cellTotalNonGauss R_act a = V_odd a + V_even a)
    (hEvenBound : ∀ a ∈ cellSmallFieldDomain δ,
      |V_even a| ≤ (k4 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4) +
        (1 / 10 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 2))
    (hOddBound : ∀ a ∈ cellSmallFieldDomain δ,
      |V_odd a| ≤ (k3 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 3))
    (hIntEven : IntegrableOn V_even (cellSmallFieldDomain δ) (correlatedCellGaussian A))
    (hIntSq : IntegrableOn (fun a => cellTotalNonGauss R_act a ^ 2)
      (cellSmallFieldDomain δ) (correlatedCellGaussian A)) :
    |cellTwoLoopCumulant (correlatedCellGaussian A) δ R_act V_even| ≤
      corrTwoLoopConst C_op k3 k4 / β := by
  have hβpos : 0 < β := by linarith
  have hv_max : 0 < C_op ^ 2 / β := by positivity
  set Ω := cellSmallFieldDomain δ
  have hΩm : MeasurableSet Ω := measurableSet_cellSmallFieldDomain δ
  set μ := correlatedCellGaussian A
  -- Moment bounds for `n = 2, 4, 6, 8`
  have hM2 := correlatedCellGaussian_sum_abs_pow_le A 2 (by omega) hv_max hRow
  have hM4 := correlatedCellGaussian_sum_abs_pow_le A 4 (by omega) hv_max hRow
  have hM6 := correlatedCellGaussian_sum_abs_pow_le A 6 (by omega) hv_max hRow
  have hM8 := correlatedCellGaussian_sum_abs_pow_le A 8 (by omega) hv_max hRow
  -- Power evaluations of `√(C_op^2 / β)`
  have hrt_sq : (Real.sqrt (C_op ^ 2 / β)) ^ 2 = C_op ^ 2 / β := Real.sq_sqrt hv_max.le
  have hrt4 : (Real.sqrt (C_op ^ 2 / β)) ^ 4 = C_op ^ 4 / β ^ 2 := by
    calc (Real.sqrt (C_op ^ 2 / β)) ^ 4 = ((Real.sqrt (C_op ^ 2 / β)) ^ 2) ^ 2 := by ring
      _ = (C_op ^ 2 / β) ^ 2 := by rw [hrt_sq]
      _ = C_op ^ 4 / β ^ 2 := by ring
  have hrt6 : (Real.sqrt (C_op ^ 2 / β)) ^ 6 = C_op ^ 6 / β ^ 3 := by
    calc (Real.sqrt (C_op ^ 2 / β)) ^ 6 = ((Real.sqrt (C_op ^ 2 / β)) ^ 2) ^ 3 := by ring
      _ = (C_op ^ 2 / β) ^ 3 := by rw [hrt_sq]
      _ = C_op ^ 6 / β ^ 3 := by ring
  have hrt8 : (Real.sqrt (C_op ^ 2 / β)) ^ 8 = C_op ^ 8 / β ^ 4 := by
    calc (Real.sqrt (C_op ^ 2 / β)) ^ 8 = ((Real.sqrt (C_op ^ 2 / β)) ^ 2) ^ 4 := by ring
      _ = (C_op ^ 2 / β) ^ 4 := by rw [hrt_sq]
      _ = C_op ^ 8 / β ^ 4 := by ring
  -- Pointwise norm-power-to-coordinate bounds
  have hL2 : ∀ a : CellFluct,
      (∑ i : Fin 45, linkNorm (a i) ^ 2) = ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 2 := by
    intro a; refine Finset.sum_congr rfl fun i _ => ?_
    rw [linkNorm_sq_eq, Fin.sum_univ_three]; simp only [sq_abs]
  have hL4 : ∀ a : CellFluct,
      (∑ i : Fin 45, linkNorm (a i) ^ 4) ≤ 3 * ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 4 := by
    intro a; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    have hsq : linkNorm (a i) ^ 4 = (∑ j : Fin 3, |a i j| ^ 2) ^ 2 := by
      have : linkNorm (a i) ^ 2 = ∑ j : Fin 3, |a i j| ^ 2 := by
        rw [linkNorm_sq_eq, Fin.sum_univ_three]; simp only [sq_abs]
      rw [← this]; ring
    rw [hsq]
    have hj := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 3)))
      (f := fun j => |a i j| ^ 2) (fun j _ => sq_nonneg _) 1
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, pow_one] at hj
    have h4 : (∑ j : Fin 3, (|a i j| ^ 2) ^ 2) = ∑ j : Fin 3, |a i j| ^ 4 :=
      Finset.sum_congr rfl fun j _ => by ring
    rwa [h4] at hj
  have hL6 : ∀ a : CellFluct,
      (∑ i : Fin 45, linkNorm (a i) ^ 6) ≤ 9 * ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6 := by
    intro a; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    have hsq : linkNorm (a i) ^ 6 = (∑ j : Fin 3, |a i j| ^ 2) ^ 3 := by
      have : linkNorm (a i) ^ 2 = ∑ j : Fin 3, |a i j| ^ 2 := by
        rw [linkNorm_sq_eq, Fin.sum_univ_three]; simp only [sq_abs]
      rw [← this]; ring
    rw [hsq]
    have hj := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 3)))
      (f := fun j => |a i j| ^ 2) (fun j _ => sq_nonneg _) 2
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hj
    have h6 : (∑ j : Fin 3, (|a i j| ^ 2) ^ 3) = ∑ j : Fin 3, |a i j| ^ 6 :=
      Finset.sum_congr rfl fun j _ => by ring
    have h32 : (3 : ℝ) ^ 2 = 9 := by norm_num
    rw [h6, h32] at hj
    exact hj
  have hL8 : ∀ a : CellFluct,
      (∑ i : Fin 45, linkNorm (a i) ^ 8) ≤ 27 * ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 8 := by
    intro a; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    have hsq : linkNorm (a i) ^ 8 = (∑ j : Fin 3, |a i j| ^ 2) ^ 4 := by
      have : linkNorm (a i) ^ 2 = ∑ j : Fin 3, |a i j| ^ 2 := by
        rw [linkNorm_sq_eq, Fin.sum_univ_three]; simp only [sq_abs]
      rw [← this]; ring
    rw [hsq]
    have hj := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 3)))
      (f := fun j => |a i j| ^ 2) (fun j _ => sq_nonneg _) 3
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hj
    have h8 : (∑ j : Fin 3, (|a i j| ^ 2) ^ 4) = ∑ j : Fin 3, |a i j| ^ 8 :=
      Finset.sum_congr rfl fun j _ => by ring
    have h33 : (3 : ℝ) ^ 3 = 27 := by norm_num
    rw [h8, h33] at hj
    exact hj
  -- Part A: Bound `|∫_{Ω} V_even ∂μ|`
  have hPartA : |∫ a in Ω, V_even a ∂μ| ≤
      (k4 * (45 * 3 * (3 * (4 * (Nat.factorial 4 : ℝ) * C_op ^ 4))) +
        (1 / 10 : ℝ) * (45 * 3 * (4 * (Nat.factorial 2 : ℝ) * C_op ^ 2))) / β := by
    set MajA : CellFluct → ℝ := fun a =>
      (3 * k4 * β) * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 4) +
      (1 / 10 : ℝ) * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 2)
    have hIntMajA : Integrable MajA μ :=
      (hM4.1.const_mul (3 * k4 * β)).add (hM2.1.const_mul (1 / 10 : ℝ))
    have hMajA_nn : ∀ a, 0 ≤ MajA a := by
      intro a
      have h1 : 0 ≤ ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 4 :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) 4))
      have h2 : 0 ≤ ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 2 :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      exact add_nonneg (mul_nonneg (by positivity) h1) (mul_nonneg (by norm_num) h2)
    have hptA : ∀ a ∈ Ω, |V_even a| ≤ MajA a := by
      intro a ha
      have h1 := hEvenBound a ha
      have h4 := mul_le_mul_of_nonneg_left (hL4 a) (show 0 ≤ k4 * β by positivity)
      rw [hL2 a] at h1
      dsimp only [MajA]
      linarith
    calc |∫ a in Ω, V_even a ∂μ|
        ≤ ∫ a in Ω, |V_even a| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ a in Ω, MajA a ∂μ :=
          setIntegral_mono_on hIntEven.abs hIntMajA.integrableOn hΩm hptA
      _ ≤ ∫ a : CellFluct, MajA a ∂μ :=
          setIntegral_le_integral hIntMajA (Filter.Eventually.of_forall hMajA_nn)
      _ = (3 * k4 * β) * (∫ a, (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 4) ∂μ) +
          (1 / 10 : ℝ) * (∫ a, (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 2) ∂μ) := by
          dsimp only [MajA]
          rw [integral_add (hM4.1.const_mul _) (hM2.1.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (3 * k4 * β) * (45 * 3 * (4 * (Nat.factorial 4 : ℝ) * (Real.sqrt (C_op ^ 2 / β)) ^ 4)) +
          (1 / 10 : ℝ) * (45 * 3 * (4 * (Nat.factorial 2 : ℝ) * (Real.sqrt (C_op ^ 2 / β)) ^ 2)) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hM4.2 (by positivity)
          · exact mul_le_mul_of_nonneg_left hM2.2 (by norm_num)
      _ = (k4 * (45 * 3 * (3 * (4 * (Nat.factorial 4 : ℝ) * C_op ^ 4))) +
            (1 / 10 : ℝ) * (45 * 3 * (4 * (Nat.factorial 2 : ℝ) * C_op ^ 2))) / β := by
          rw [hrt4, hrt_sq]
          field_simp
  -- Part B: Bound `(1/2) * ∫_{Ω} (V_tot a)^2 ∂μ`
  have hPartB : (1 / 2 : ℝ) * (∫ a in Ω, cellTotalNonGauss R_act a ^ 2 ∂μ) ≤
      (k3 ^ 2 * (45 * 9 * (45 * 3 * (4 * (Nat.factorial 6 : ℝ) * C_op ^ 6))) +
        2 * k4 ^ 2 * (45 * 27 * (45 * 3 * (4 * (Nat.factorial 8 : ℝ) * C_op ^ 8))) +
        (2 / 100 : ℝ) * (45 * 3 * (45 * 3 * (4 * (Nat.factorial 4 : ℝ) * C_op ^ 4)))) / β := by
    set c6 : ℝ := k3 ^ 2 * β ^ 2 * 45 * 9
    set c8 : ℝ := 2 * k4 ^ 2 * β ^ 2 * 45 * 27
    set c4 : ℝ := (2 / 100 : ℝ) * 45 * 3
    set MajB : CellFluct → ℝ := fun a =>
      c6 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6) +
      c8 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 8) +
      c4 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 4)
    have h6i : Integrable (fun a : CellFluct => c6 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6)) μ :=
      hM6.1.const_mul c6
    have h8i : Integrable (fun a : CellFluct => c8 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 8)) μ :=
      hM8.1.const_mul c8
    have h4i : Integrable (fun a : CellFluct => c4 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 4)) μ :=
      hM4.1.const_mul c4
    have h68i : Integrable (fun a : CellFluct =>
        c6 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6) +
        c8 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 8)) μ := h6i.add h8i
    have hIntMajB : Integrable MajB μ := h68i.add h4i
    have hMajB_nn : ∀ a, 0 ≤ MajB a := by
      intro a
      have h6 : 0 ≤ ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6 :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) 6))
      have h8 : 0 ≤ ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 8 :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) 8))
      have h4 : 0 ≤ ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 4 :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) 4))
      have hc6 : 0 ≤ c6 := by dsimp only [c6]; positivity
      have hc8 : 0 ≤ c8 := by dsimp only [c8]; positivity
      have hc4 : 0 ≤ c4 := by dsimp only [c4]; norm_num
      exact add_nonneg (add_nonneg (mul_nonneg hc6 h6) (mul_nonneg hc8 h8)) (mul_nonneg hc4 h4)
    have hptB : ∀ a ∈ Ω, (1 / 2 : ℝ) * cellTotalNonGauss R_act a ^ 2 ≤ MajB a := by
      intro a ha
      have hsp := hSplit a ha
      have hsq_split : (1 / 2 : ℝ) * cellTotalNonGauss R_act a ^ 2 ≤ V_odd a ^ 2 + V_even a ^ 2 := by
        rw [hsp]; nlinarith [sq_nonneg (V_odd a - V_even a)]
      -- Odd squared
      have hodd_sq : V_odd a ^ 2 ≤ c6 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6) := by
        have ho := hOddBound a ha
        have h1 : V_odd a ^ 2 ≤ ((k3 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 3)) ^ 2 := by
          rw [← sq_abs (V_odd a)]
          exact pow_le_pow_left₀ (abs_nonneg _) ho 2
        have hj := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 45)))
          (f := fun i => linkNorm (a i) ^ 3) (fun i _ => pow_nonneg (linkNorm_nonneg _) 3) 1
        simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, pow_one] at hj
        have h6eq : (∑ i : Fin 45, (linkNorm (a i) ^ 3) ^ 2) = ∑ i : Fin 45, linkNorm (a i) ^ 6 :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [h6eq] at hj
        have h2 := le_trans hj (mul_le_mul_of_nonneg_left (hL6 a) (by norm_num))
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (k3 * β) ^ 2 by positivity)
        dsimp only [c6]
        calc V_odd a ^ 2
            ≤ ((k3 * β) * ∑ i : Fin 45, linkNorm (a i) ^ 3) ^ 2 := h1
          _ = (k3 * β) ^ 2 * (∑ i : Fin 45, linkNorm (a i) ^ 3) ^ (1 + 1) := by ring
          _ ≤ (k3 * β) ^ 2 * (45 * (9 * ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6)) := h3
          _ = k3 ^ 2 * β ^ 2 * 45 * 9 * ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6 := by ring
      -- Even squared
      have heven_sq : V_even a ^ 2 ≤
          c8 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 8) +
          c4 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 4) := by
        have he := hEvenBound a ha
        have h1 : V_even a ^ 2 ≤
            2 * ((k4 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4)) ^ 2 +
            2 * ((1 / 10 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 2)) ^ 2 := by
          have hsq1 : V_even a ^ 2 ≤
              ((k4 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4) +
                (1 / 10 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 2)) ^ 2 := by
            rw [← sq_abs (V_even a)]
            exact pow_le_pow_left₀ (abs_nonneg _) he 2
          nlinarith [sq_nonneg ((k4 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4) -
            (1 / 10 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 2))]
        have hj4 := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 45)))
          (f := fun i => linkNorm (a i) ^ 4) (fun i _ => pow_nonneg (linkNorm_nonneg _) 4) 1
        simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, pow_one] at hj4
        have h8eq : (∑ i : Fin 45, (linkNorm (a i) ^ 4) ^ 2) = ∑ i : Fin 45, linkNorm (a i) ^ 8 :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [h8eq] at hj4
        have h4b := le_trans hj4 (mul_le_mul_of_nonneg_left (hL8 a) (by norm_num))
        have hj2 := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 45)))
          (f := fun i => linkNorm (a i) ^ 2) (fun i _ => sq_nonneg _) 1
        simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, pow_one] at hj2
        have h4eq : (∑ i : Fin 45, (linkNorm (a i) ^ 2) ^ 2) = ∑ i : Fin 45, linkNorm (a i) ^ 4 :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [h4eq] at hj2
        have h2b := le_trans hj2 (mul_le_mul_of_nonneg_left (hL4 a) (by norm_num))
        have hm1 := mul_le_mul_of_nonneg_left h4b (show 0 ≤ 2 * (k4 * β) ^ 2 by positivity)
        have hm2 := mul_le_mul_of_nonneg_left h2b (by norm_num : (0 : ℝ) ≤ 2 / 100)
        dsimp only [c8, c4]
        calc V_even a ^ 2
            ≤ 2 * ((k4 * β) * ∑ i : Fin 45, linkNorm (a i) ^ 4) ^ 2 +
                2 * ((1 / 10 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2) ^ 2 := h1
          _ = 2 * (k4 * β) ^ 2 * (∑ i : Fin 45, linkNorm (a i) ^ 4) ^ (1 + 1) +
                (2 / 100 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 2) ^ (1 + 1) := by ring
          _ ≤ 2 * (k4 * β) ^ 2 * (45 * (27 * ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 8)) +
                (2 / 100 : ℝ) * (45 * (3 * ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 4)) :=
              add_le_add hm1 hm2
          _ = 2 * k4 ^ 2 * β ^ 2 * 45 * 27 * ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 8 +
                (2 / 100 : ℝ) * 45 * 3 * ∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 4 := by ring
      dsimp only [MajB]
      calc (1 / 2 : ℝ) * cellTotalNonGauss R_act a ^ 2
          ≤ V_odd a ^ 2 + V_even a ^ 2 := hsq_split
        _ ≤ c6 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6) +
              (c8 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 8) +
               c4 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 4)) := add_le_add hodd_sq heven_sq
        _ = c6 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6) +
            c8 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 8) +
            c4 * (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 4) := by ring
    have hβ_le_sq : β ≤ β ^ 2 := by nlinarith
    have hβ2_inv : 1 / β ^ 2 ≤ 1 / β :=
      div_le_div_of_nonneg_left (by norm_num) hβpos hβ_le_sq
    calc (1 / 2 : ℝ) * (∫ a in Ω, cellTotalNonGauss R_act a ^ 2 ∂μ)
        = ∫ a in Ω, (1 / 2 : ℝ) * cellTotalNonGauss R_act a ^ 2 ∂μ := by rw [integral_const_mul]
      _ ≤ ∫ a in Ω, MajB a ∂μ :=
          setIntegral_mono_on (hIntSq.const_mul (1 / 2 : ℝ)) hIntMajB.integrableOn hΩm hptB
      _ ≤ ∫ a : CellFluct, MajB a ∂μ :=
          setIntegral_le_integral hIntMajB (Filter.Eventually.of_forall hMajB_nn)
      _ = c6 * (∫ a, (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 6) ∂μ) +
          c8 * (∫ a, (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 8) ∂μ) +
          c4 * (∫ a, (∑ i : Fin 45, ∑ j : Fin 3, |a i j| ^ 4) ∂μ) := by
          dsimp only [MajB]
          rw [integral_add h68i h4i, integral_add h6i h8i,
            integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ c6 * (45 * 3 * (4 * (Nat.factorial 6 : ℝ) * (Real.sqrt (C_op ^ 2 / β)) ^ 6)) +
          c8 * (45 * 3 * (4 * (Nat.factorial 8 : ℝ) * (Real.sqrt (C_op ^ 2 / β)) ^ 8)) +
          c4 * (45 * 3 * (4 * (Nat.factorial 4 : ℝ) * (Real.sqrt (C_op ^ 2 / β)) ^ 4)) := by
          apply add_le_add
          · apply add_le_add
            · exact mul_le_mul_of_nonneg_left hM6.2 (by dsimp only [c6]; positivity)
            · exact mul_le_mul_of_nonneg_left hM8.2 (by dsimp only [c8]; positivity)
          · exact mul_le_mul_of_nonneg_left hM4.2 (by dsimp only [c4]; positivity)
      _ = (k3 ^ 2 * (45 * 9 * (45 * 3 * (4 * (Nat.factorial 6 : ℝ) * C_op ^ 6)))) * (1 / β) +
          (2 * k4 ^ 2 * (45 * 27 * (45 * 3 * (4 * (Nat.factorial 8 : ℝ) * C_op ^ 8))) +
            (2 / 100 : ℝ) * (45 * 3 * (45 * 3 * (4 * (Nat.factorial 4 : ℝ) * C_op ^ 4)))) *
            (1 / β ^ 2) := by
          rw [hrt6, hrt8, hrt4]; dsimp only [c6, c8, c4]
          field_simp; ring
      _ ≤ (k3 ^ 2 * (45 * 9 * (45 * 3 * (4 * (Nat.factorial 6 : ℝ) * C_op ^ 6)))) * (1 / β) +
          (2 * k4 ^ 2 * (45 * 27 * (45 * 3 * (4 * (Nat.factorial 8 : ℝ) * C_op ^ 8))) +
            (2 / 100 : ℝ) * (45 * 3 * (45 * 3 * (4 * (Nat.factorial 4 : ℝ) * C_op ^ 4)))) *
            (1 / β) := by
          apply add_le_add le_rfl
          exact mul_le_mul_of_nonneg_left hβ2_inv (by positivity)
      _ = (k3 ^ 2 * (45 * 9 * (45 * 3 * (4 * (Nat.factorial 6 : ℝ) * C_op ^ 6))) +
            2 * k4 ^ 2 * (45 * 27 * (45 * 3 * (4 * (Nat.factorial 8 : ℝ) * C_op ^ 8))) +
            (2 / 100 : ℝ) * (45 * 3 * (45 * 3 * (4 * (Nat.factorial 4 : ℝ) * C_op ^ 4)))) / β := by
          ring
  -- Combine Part A and Part B
  have hsq_nn : 0 ≤ (1 / 2 : ℝ) * (∫ a in Ω, cellTotalNonGauss R_act a ^ 2 ∂μ) :=
    mul_nonneg (by norm_num) (setIntegral_nonneg hΩm (fun _ _ => sq_nonneg _))
  unfold cellTwoLoopCumulant
  calc |-(∫ a in Ω, V_even a ∂μ) + (1 / 2 : ℝ) * (∫ a in Ω, cellTotalNonGauss R_act a ^ 2 ∂μ)|
      ≤ |-(∫ a in Ω, V_even a ∂μ)| + |(1 / 2 : ℝ) * (∫ a in Ω, cellTotalNonGauss R_act a ^ 2 ∂μ)| :=
        abs_add_le _ _
    _ = |∫ a in Ω, V_even a ∂μ| + (1 / 2 : ℝ) * (∫ a in Ω, cellTotalNonGauss R_act a ^ 2 ∂μ) := by
        rw [abs_neg, abs_of_nonneg hsq_nn]
    _ ≤ corrTwoLoopConst C_op k3 k4 / β := by
        unfold corrTwoLoopConst
        rw [add_div]
        exact add_le_add hPartA hPartB

-- ============================================================================
-- Section 3: End-to-End Hessian-Driven Polymer Extraction & Non-Vacuity
-- ============================================================================

/-- **Headline End-to-End Hessian-Driven Single-Cell Polymer Extraction:**
    Given ANY real symmetric fluctuation Hessian `H : Matrix (Fin 135) (Fin 135) ℝ`
    with spectral floor `H ≥ λ_min I` (`λ_min > 0`), sets `A := invSqrtHessian hH β`
    (so `A * Aᵀ = (β • H)⁻¹` and `C_op = 1 / √λ_min`) and discharges
    **`hEven`, `hRow`, `h_tail`, `h_cub`, `hCap`, `h_u2`, AND `hSmallZ` all at once**! -/
theorem hessianFluctuation_log_polymer_bound
    {H : Matrix (Fin 135) (Fin 135) ℝ} (hH : H.IsHermitian)
    {lam_min β M_cell k3 k4 : ℝ}
    (hlam : 0 < lam_min)
    (hSpec : ∀ x : Fin 135 → ℝ, lam_min * (∑ p : Fin 135, x p ^ 2) ≤
      ∑ p : Fin 135, x p * (H.mulVec x p))
    (hβ_lo : 324 ≤ β) (hβ_k : (180 * (k3 + k4)) ^ 8 ≤ β)
    (hk3 : 0 ≤ k3) (hk4 : 0 ≤ k4)
    (hβ_smallZ :
      let C_op := 1 / Real.sqrt lam_min
      let C_2 := corrTwoLoopConst C_op k3 k4
      let C_tail := 50960793600 * C_op ^ 12
      let C_cub := corrWilsonCubicConst * (k3 + k4) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6
      2 * (C_2 + (C_tail + C_cub / 3)) ≤ β)
    (R_act V_odd V_even : CellFluct → ℝ)
    (hSplit : ∀ a ∈ cellSmallFieldDomain (shrinkingCutoff β),
      cellTotalNonGauss R_act a = V_odd a + V_even a)
    (hOdd : ∀ a, V_odd (-a) = -V_odd a)
    (hPoly : ∀ a ∈ cellSmallFieldDomain (shrinkingCutoff β),
      |R_act a| ≤ (k3 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 3) +
        (k4 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4))
    (hEvenBound : ∀ a ∈ cellSmallFieldDomain (shrinkingCutoff β),
      |V_even a| ≤ (k4 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4) +
        (1 / 10 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 2))
    (hOddBound : ∀ a ∈ cellSmallFieldDomain (shrinkingCutoff β),
      |V_odd a| ≤ (k3 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 3))
    (hIntExp : IntegrableOn (fun a => Real.exp (-(cellTotalNonGauss R_act a)))
      (cellSmallFieldDomain (shrinkingCutoff β)) (correlatedCellGaussian (invSqrtHessian hH β)))
    (hIntOdd : IntegrableOn V_odd (cellSmallFieldDomain (shrinkingCutoff β))
      (correlatedCellGaussian (invSqrtHessian hH β)))
    (hIntEven : IntegrableOn V_even (cellSmallFieldDomain (shrinkingCutoff β))
      (correlatedCellGaussian (invSqrtHessian hH β)))
    (hIntSq : IntegrableOn (fun a => cellTotalNonGauss R_act a ^ 2)
      (cellSmallFieldDomain (shrinkingCutoff β)) (correlatedCellGaussian (invSqrtHessian hH β)))
    (hIntCub : IntegrableOn (fun a => |cellTotalNonGauss R_act a| ^ 3)
      (cellSmallFieldDomain (shrinkingCutoff β)) (correlatedCellGaussian (invSqrtHessian hH β)))
    (hM : let C_op := 1 / Real.sqrt lam_min
          let C_2 := corrTwoLoopConst C_op k3 k4
          let C_tail := 50960793600 * C_op ^ 12
          let C_cub := corrWilsonCubicConst * (k3 + k4) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6
          let C_err := C_tail + C_cub / 3
          C_err + (C_2 + C_err) ^ 2 / Real.sqrt β ≤ M_cell) :
    |Real.log (cellRelFluctIntegral (correlatedCellGaussian (invSqrtHessian hH β))
        (shrinkingCutoff β) R_act) -
        cellTwoLoopCumulant (correlatedCellGaussian (invSqrtHessian hH β))
          (shrinkingCutoff β) R_act V_even| ≤
      M_cell / β ^ (3 / 2 : ℝ) := by
  have hβ1 : 1 ≤ β := by linarith
  have hβpos : 0 < β := by linarith
  set C_op : ℝ := 1 / Real.sqrt lam_min
  have hCop : 0 < C_op := by dsimp only [C_op]; positivity
  have hC2_nn : 0 ≤ corrTwoLoopConst C_op k3 k4 := corrTwoLoopConst_nonneg hCop.le hk3 hk4
  have hRow : ∀ p : Fin 135, ∑ q : Fin 135, (invSqrtHessian hH β p q) ^ 2 ≤ C_op ^ 2 / β :=
    invSqrtHessian_row_sum_sq_le hH hlam hβpos hSpec
  have h_u2 : |cellTwoLoopCumulant (correlatedCellGaussian (invSqrtHessian hH β))
        (shrinkingCutoff β) R_act V_even| ≤ corrTwoLoopConst C_op k3 k4 / β :=
    correlatedCellGaussian_twoLoopCumulant_le (invSqrtHessian hH β) hβ1 hCop hk3 hk4 hRow
      R_act V_odd V_even hSplit hEvenBound hOddBound hIntEven hIntSq
  exact correlatedGaussian_log_polymer_bound (invSqrtHessian hH β) hβ_lo hβ_k hCop hC2_nn hk3 hk4
    hRow hβ_smallZ R_act V_odd V_even hSplit hOdd hPoly hIntExp hIntOdd hIntEven hIntSq hIntCub
    h_u2 hM

/-- **Explicit Non-Vacuity Witness for Hessian-Driven Extraction (`β → ∞`):**
    For any spectral floor `lam_min > 0` and Wilson remainder constants `k3, k4 ≥ 0`,
    there exist explicit `β₀ ≥ 1` and `β`-independent `M_cell > 0` satisfying ALL side
    conditions of `hessianFluctuation_log_polymer_bound` for every `β ≥ β₀`! -/
theorem hessianFluctuation_nonvacuity_large_beta
    {lam_min k3 k4 : ℝ} (hlam : 0 < lam_min) (hk3 : 0 ≤ k3) (hk4 : 0 ≤ k4) :
    ∃ (β₀ M_cell : ℝ), 1 ≤ β₀ ∧ 0 < M_cell ∧
      ∀ β : ℝ, β₀ ≤ β →
        324 ≤ β ∧
        (180 * (k3 + k4)) ^ 8 ≤ β ∧
        (let C_op := 1 / Real.sqrt lam_min
         let C_2 := corrTwoLoopConst C_op k3 k4
         let C_tail := 50960793600 * C_op ^ 12
         let C_cub := corrWilsonCubicConst * (k3 + k4) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6
         2 * (C_2 + (C_tail + C_cub / 3)) ≤ β) ∧
        (let C_op := 1 / Real.sqrt lam_min
         let C_2 := corrTwoLoopConst C_op k3 k4
         let C_tail := 50960793600 * C_op ^ 12
         let C_cub := corrWilsonCubicConst * (k3 + k4) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6
         let C_err := C_tail + C_cub / 3
         C_err + (C_2 + C_err) ^ 2 / Real.sqrt β ≤ M_cell) := by
  have hCop : 0 < 1 / Real.sqrt lam_min := by positivity
  exact correlatedGaussian_nonvacuity_large_beta hCop
    (corrTwoLoopConst_nonneg hCop.le hk3 hk4) hk3 hk4

end MathIR.YM.BlockSpinCorrelatedCumulantDischarge
