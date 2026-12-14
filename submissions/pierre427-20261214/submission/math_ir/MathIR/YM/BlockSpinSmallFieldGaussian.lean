/-
  MathIR/YM/BlockSpinSmallFieldGaussian.lean
  ------------------------------------------
  Track B3: Exact 1-Loop / Small-Field Gaussian Integration, Extensive Vacuum
  Cancellation, SU(2) Haar Jacobian & Quartic Wilson Remainder Sandwich, and
  Exact 8x8 T^1/T^2 Paramagnetic Plaquette Hessian for 4D 2^4-Cell Block-Spin RG
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorry`, zero warnings,
  standard axioms only).

  What this module establishes:
  1. **Section 1 — Massive Quadratic Fluctuation Splitting, Schur Complement &
     Gaussian Integral:**
     - `schurEff`: exact Schur complement `H_AA - H_fAᵀ * H_inv * H_fA`.
     - `quadratic_split_schur`: exact completing-the-square identity for the
       coupled `(φ, A)` quadratic form.
     - `schurEff_isSymm`, `schurEff_posSemidef`, `schurEff_coarse_gauge_invariant`:
       symmetry, positive-semidefiniteness from fine nonnegativity, and exact
       coarse gauge invariance `M_eff *ᵥ ω = 0` for any lifted fine zero mode.
     - `gaussian_fluctuation_integral_eq`: exact Lebesgue integral over `Fin m → ℝ`
       for a massive diagonalized fluctuation quadratic form `∑ λ_i (φ_i - μ_i)^2`
       using Mathlib's `integral_gaussian` and Fubini product integration.
  2. **Section 2 — Extensive 1-Loop Vacuum Constant & Cube-Deficit Cancellation:**
     - `blockSpinVacConst`: per-`2^4`-cell 1-loop Gaussian vacuum constant.
     - `cubeDeficit_gaussian_step_cancellation`: exact cancellation of the
       extensive `N^4` vacuum constant in `16 log Z(2N) - log Z(4N)`.
     - `abs_cubeDeficit_step_sub_le`, `abs_cubeDeficit_of_combesThomas_vac`:
       explicit 1-step error bound matching
       `HistoryFreeEnergyComparison.abs_cubeDeficit_sub_le_of_vacuum_cauchy`.
  3. **Section 3 — Small-Field SU(2) Haar Jacobian & Quartic Wilson Remainder:**
     - `su2HaarJacobian`: exact `SU(2)` exponential-chart Haar density
       `(sin (r / 2) / (r / 2))^2`.
     - `su2HaarJacobian_pos`, `su2HaarJacobian_le_one`,
       `su2HaarJacobian_two_sided_bounds`: exact 1-loop sandwich
       `1 - r^2 / 12 ≤ su2HaarJacobian r ≤ 1 - r^2 / 12 + r^4 / 360` for `|r| ≤ 1`,
       plus `smallField_product_jacobian_sandwich` over `M` fluctuation links.
     - `wilson_cosine_quartic_sandwich`: exact `|(1 - cos θ) - θ^2 / 2| ≤ θ^4 / 24`
       for all `θ : ℝ`, and `smallField_action_remainder_le` summed over `P` faces.
  4. **Section 4 — Exact 8x8 T^1/T^2 Paramagnetic Plaquette Hessian & EOM Shift:**
     - `paramagPlaqHessian`: exact `8 × 8` real symmetric `T^1/T^2` plaquette
       Hessian `H_{jk} = Re(c_j^* c_k e^{i F_p / 2})` in a Cartan-`T^3` background.
     - `paramagPlaqHessian_isSymm`, `paramagPlaqHessian_zero_eq_abelian`,
       `paramagPlaqHessian_nonzero_flux_witness`: symmetry, exact zero-flux
       reduction to the Abelian plaquette Hessian, and strict separation between
       `U(1)` (zero paramagnetic `x-y` block) and `SU(2)` (`F_p = π / 2`).
     - `eom_shift_eliminates_cEOM`: exact EOM field-redefinition elimination
       `c_EOM + 2 * c_0 * α_EOM = 0` at `α_EOM = -c_EOM / (2 * c_0)`.

  `what_it_does_not_establish`:
  - Does NOT establish the full multi-step iterated 4D Balaban RG convergence or
    the infrared mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section

open scoped BigOperators Matrix
open MeasureTheory

namespace MathIR.YM.BlockSpinSmallFieldGaussian

-- ============================================================================
-- Section 1: Massive Quadratic Fluctuation Splitting, Schur Complement &
--            Exact Gaussian Fluctuation Integral
-- ============================================================================

/-- Exact tree-level Schur complement `M_eff = H_AA - H_fAᵀ * H_inv * H_fA`. -/
def schurEff {m n : ℕ}
    (H_AA : Matrix (Fin n) (Fin n) ℝ)
    (H_fA : Matrix (Fin m) (Fin n) ℝ)
    (H_inv : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  H_AA - H_fAᵀ * H_inv * H_fA

/-- Coupled quadratic form `Q(φ, A) = φᵀ H_ff φ + 2 φᵀ H_fA A + Aᵀ H_AA A`. -/
def coupledQuad {m n : ℕ}
    (H_ff : Matrix (Fin m) (Fin m) ℝ)
    (H_fA : Matrix (Fin m) (Fin n) ℝ)
    (H_AA : Matrix (Fin n) (Fin n) ℝ)
    (φ : Fin m → ℝ) (A : Fin n → ℝ) : ℝ :=
  dotProduct φ (H_ff *ᵥ φ) + 2 * dotProduct φ (H_fA *ᵥ A) + dotProduct A (H_AA *ᵥ A)

/-- Symmetry of the Schur complement `M_eff` when `H_AA` and `H_inv` are symmetric. -/
theorem schurEff_isSymm {m n : ℕ}
    {H_AA : Matrix (Fin n) (Fin n) ℝ}
    {H_fA : Matrix (Fin m) (Fin n) ℝ}
    {H_inv : Matrix (Fin m) (Fin m) ℝ}
    (hAA : H_AA.IsSymm) (hInv : H_inv.IsSymm) :
    (schurEff H_AA H_fA H_inv).IsSymm := by
  unfold schurEff Matrix.IsSymm at *
  rw [Matrix.transpose_sub, hAA, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hInv, Matrix.mul_assoc]

/-- Exact completing-the-square identity for the coupled fluctuation-coarse quadratic form:
    `Q(φ, A) = (φ + H_inv *ᵥ H_fA *ᵥ A)ᵀ H_ff (φ + H_inv *ᵥ H_fA *ᵥ A) + Aᵀ M_eff A`. -/
theorem quadratic_split_schur {m n : ℕ}
    {H_ff H_inv : Matrix (Fin m) (Fin m) ℝ}
    {H_fA : Matrix (Fin m) (Fin n) ℝ}
    {H_AA : Matrix (Fin n) (Fin n) ℝ}
    (hSym : H_ff.IsSymm)
    (hMul : H_ff * H_inv = 1)
    (φ : Fin m → ℝ) (A : Fin n → ℝ) :
    coupledQuad H_ff H_fA H_AA φ A =
      dotProduct (φ + H_inv *ᵥ (H_fA *ᵥ A)) (H_ff *ᵥ (φ + H_inv *ᵥ (H_fA *ᵥ A))) +
        dotProduct A ((schurEff H_AA H_fA H_inv) *ᵥ A) := by
  set ψ : Fin m → ℝ := H_inv *ᵥ (H_fA *ᵥ A)
  have hHψ : H_ff *ᵥ ψ = H_fA *ᵥ A := by
    dsimp only [ψ]
    rw [Matrix.mulVec_mulVec, hMul, Matrix.one_mulVec]
  have hcross : dotProduct ψ (H_ff *ᵥ φ) = dotProduct φ (H_fA *ᵥ A) := by
    calc dotProduct ψ (H_ff *ᵥ φ)
        = dotProduct (H_ffᵀ *ᵥ ψ) φ := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct (H_ff *ᵥ ψ) φ := by rw [hSym]
      _ = dotProduct (H_fA *ᵥ A) φ := by rw [hHψ]
      _ = dotProduct φ (H_fA *ᵥ A) := dotProduct_comm _ _
  have hψquad : dotProduct ψ (H_ff *ᵥ ψ) = dotProduct A ((H_fAᵀ * H_inv * H_fA) *ᵥ A) := by
    calc dotProduct ψ (H_ff *ᵥ ψ)
        = dotProduct ψ (H_fA *ᵥ A) := by rw [hHψ]
      _ = dotProduct (H_fAᵀ *ᵥ ψ) A := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct A (H_fAᵀ *ᵥ ψ) := dotProduct_comm _ _
      _ = dotProduct A ((H_fAᵀ * H_inv * H_fA) *ᵥ A) := by
          dsimp only [ψ]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hshift :
      dotProduct (φ + ψ) (H_ff *ᵥ (φ + ψ)) =
        dotProduct φ (H_ff *ᵥ φ) + 2 * dotProduct φ (H_fA *ᵥ A) +
          dotProduct A ((H_fAᵀ * H_inv * H_fA) *ᵥ A) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hψquad, hHψ, hcross]
    ring
  have hschur :
      dotProduct A ((schurEff H_AA H_fA H_inv) *ᵥ A) =
        dotProduct A (H_AA *ᵥ A) - dotProduct A ((H_fAᵀ * H_inv * H_fA) *ᵥ A) := by
    unfold schurEff
    rw [Matrix.sub_mulVec, dotProduct_sub]
  unfold coupledQuad
  rw [hshift, hschur]
  ring

/-- Positive-semidefiniteness of the Schur complement `M_eff` whenever the fine
    coupled quadratic form `Q(φ, A)` is nonnegative everywhere. -/
theorem schurEff_posSemidef {m n : ℕ}
    {H_ff H_inv : Matrix (Fin m) (Fin m) ℝ}
    {H_fA : Matrix (Fin m) (Fin n) ℝ}
    {H_AA : Matrix (Fin n) (Fin n) ℝ}
    (hSym : H_ff.IsSymm)
    (hMul : H_ff * H_inv = 1)
    (hNonneg : ∀ φ A, 0 ≤ coupledQuad H_ff H_fA H_AA φ A)
    (A : Fin n → ℝ) :
    0 ≤ dotProduct A ((schurEff H_AA H_fA H_inv) *ᵥ A) := by
  have h := hNonneg (-(H_inv *ᵥ (H_fA *ᵥ A))) A
  rw [quadratic_split_schur hSym hMul] at h
  simp only [neg_add_cancel, Matrix.mulVec_zero, dotProduct_zero, zero_add] at h
  exact h

/-- **Exact coarse gauge invariance of `M_eff`:**
    Any coarse gauge mode `ω : Fin n → ℝ` that lifts to a zero mode `(φ_ω, ω)`
    of the fine block Hessian satisfies `(schurEff H_AA H_fA H_inv) *ᵥ ω = 0`. -/
theorem schurEff_coarse_gauge_invariant {m n : ℕ}
    {H_ff H_inv : Matrix (Fin m) (Fin m) ℝ}
    {H_fA : Matrix (Fin m) (Fin n) ℝ}
    {H_AA : Matrix (Fin n) (Fin n) ℝ}
    (hInvLeft : H_inv * H_ff = 1)
    {φ_ω : Fin m → ℝ} {ω : Fin n → ℝ}
    (hTop : H_ff *ᵥ φ_ω + H_fA *ᵥ ω = 0)
    (hBot : H_fAᵀ *ᵥ φ_ω + H_AA *ᵥ ω = 0) :
    (schurEff H_AA H_fA H_inv) *ᵥ ω = 0 := by
  have hφ : H_inv *ᵥ (H_fA *ᵥ ω) = -φ_ω := by
    have h1 : H_fA *ᵥ ω = -(H_ff *ᵥ φ_ω) := eq_neg_of_add_eq_zero_right hTop
    rw [h1, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hInvLeft, Matrix.one_mulVec]
  unfold schurEff
  rw [Matrix.sub_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hφ, Matrix.mulVec_neg, sub_neg_eq_add, add_comm]
  exact hBot

/-- **Exact 1D shifted Gaussian integral** for `β > 0`, `λ > 0`, and shift `μ : ℝ`:
    `∫ x : ℝ, exp (-(β / 2) * (λ * (x - μ)^2)) = √(2 * π / (β * λ))`. -/
theorem integral_shifted_gaussian_1d {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (μ : ℝ) :
    (∫ x : ℝ, Real.exp (-(β / 2) * (lam * (x - μ) ^ 2))) =
      Real.sqrt (2 * Real.pi / (β * lam)) := by
  have hshift :
      (∫ x : ℝ, Real.exp (-(β / 2) * (lam * (x - μ) ^ 2))) =
        ∫ x : ℝ, Real.exp (-(β * lam / 2) * x ^ 2) := by
    rw [integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(β / 2) * (lam * x ^ 2))) μ]
    congr 1; ext x; ring_nf
  rw [hshift, integral_gaussian (β * lam / 2)]
  congr 1
  field_simp

/-- **Exact multi-dimensional massive fluctuation Gaussian integral** on `Fin m → ℝ`:
    integrating out `m` independent eigenmodes with masses `λ i > 0` and shifts `μ i`
    around a coarse effective action `Q_eff` produces `(∏ i, √(2π / (β λ_i))) * exp(-(β/2) Q_eff)`. -/
theorem gaussian_fluctuation_integral_eq {m : ℕ}
    {β : ℝ} (hβ : 0 < β)
    (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i)
    (μ : Fin m → ℝ) (Q_eff : ℝ) :
    (∫ φ : Fin m → ℝ,
        Real.exp (-(β / 2) * ((∑ i : Fin m, lam i * (φ i - μ i) ^ 2) + Q_eff))) =
      (∏ i : Fin m, Real.sqrt (2 * Real.pi / (β * lam i))) *
        Real.exp (-(β / 2) * Q_eff) := by
  have hrew :
      (fun φ : Fin m → ℝ =>
          Real.exp (-(β / 2) * ((∑ i : Fin m, lam i * (φ i - μ i) ^ 2) + Q_eff))) =
        fun φ : Fin m → ℝ =>
          (∏ i : Fin m, Real.exp (-(β / 2) * (lam i * (φ i - μ i) ^ 2))) *
            Real.exp (-(β / 2) * Q_eff) := by
    ext φ
    rw [mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
  rw [hrew, integral_mul_const]
  congr 1
  rw [show (volume : Measure (Fin m → ℝ)) = Measure.pi (fun _ : Fin m => (volume : Measure ℝ)) from rfl]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun i x => Real.exp (-(β / 2) * (lam i * (x - μ i) ^ 2)))]
  apply Finset.prod_congr rfl
  intro i _
  exact integral_shifted_gaussian_1d hβ (hlam i) (μ i)

-- ============================================================================
-- Section 2: Extensive 1-Loop Vacuum Constant & Exact Cube-Deficit Cancellation
-- ============================================================================

/-- Extensive 1-loop Gaussian vacuum constant per `2^4` cell (with `3 * 45 = 135`
    massive fluctuation modes per cell). -/
def blockSpinVacConst (N : ℕ) (β logDetH : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (45 * Real.log (β / (2 * Real.pi)) + logDetH / (N : ℝ) ^ 4)

/-- **Exact vacuum-constant doubling cancellation** in the 4D cube deficit
    `16 log Z(2N) - log Z(4N)`: when `log Z_fine(2N) = -N^4 v(N) + log Z_eff(N)`
    and `log Z_fine(4N) = -(2N)^4 v(2N) + log Z_eff(2N)`, the extensive `16 N^4`
    bulk constant cancels identically up to the vacuum mismatch `v(2N) - v(N)`. -/
theorem cubeDeficit_gaussian_step_cancellation
    (N : ℕ) (vN v2N logZeffN logZeff2N : ℝ) :
    let logZfine2N := -((N : ℝ) ^ 4) * vN + logZeffN
    let logZfine4N := -(((2 * N : ℕ) : ℝ) ^ 4) * v2N + logZeff2N
    16 * logZfine2N - logZfine4N =
      (16 * logZeffN - logZeff2N) + 16 * (N : ℝ) ^ 4 * (v2N - vN) := by
  dsimp only
  push_cast
  ring

/-- **One-step S2 comparison bound** matching
    `HistoryFreeEnergyComparison.abs_cubeDeficit_sub_le_of_vacuum_cauchy`:
    combines a vacuum-mismatch bound `|v(2N) - v(N)| ≤ ε_vac` with a residual
    contrast comparison `|(16 log Z_eff(N) - log Z_eff(2N)) - D_coarse| ≤ ε_rem`. -/
theorem abs_cubeDeficit_step_sub_le
    (N : ℕ) (vN v2N logZeffN logZeff2N D_coarse ε_vac ε_rem : ℝ)
    (hVac : |v2N - vN| ≤ ε_vac)
    (hRem : |(16 * logZeffN - logZeff2N) - D_coarse| ≤ ε_rem) :
    let logZfine2N := -((N : ℝ) ^ 4) * vN + logZeffN
    let logZfine4N := -(((2 * N : ℕ) : ℝ) ^ 4) * v2N + logZeff2N
    |(16 * logZfine2N - logZfine4N) - D_coarse| ≤ 16 * (N : ℝ) ^ 4 * ε_vac + ε_rem := by
  dsimp only
  have hcan := cubeDeficit_gaussian_step_cancellation N vN v2N logZeffN logZeff2N
  dsimp only at hcan
  rw [hcan]
  have hrearr :
      (16 * logZeffN - logZeff2N) + 16 * (N : ℝ) ^ 4 * (v2N - vN) - D_coarse =
        ((16 * logZeffN - logZeff2N) - D_coarse) + 16 * (N : ℝ) ^ 4 * (v2N - vN) := by ring
  rw [hrearr]
  calc |((16 * logZeffN - logZeff2N) - D_coarse) + 16 * (N : ℝ) ^ 4 * (v2N - vN)|
      ≤ |(16 * logZeffN - logZeff2N) - D_coarse| + |16 * (N : ℝ) ^ 4 * (v2N - vN)| :=
        abs_add_le _ _
    _ = |(16 * logZeffN - logZeff2N) - D_coarse| + 16 * (N : ℝ) ^ 4 * |v2N - vN| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 16 * (N : ℝ) ^ 4)]
    _ ≤ ε_rem + 16 * (N : ℝ) ^ 4 * ε_vac := by
        have hN : 0 ≤ 16 * (N : ℝ) ^ 4 := by positivity
        linarith [mul_le_mul_of_nonneg_left hVac hN]
    _ = 16 * (N : ℝ) ^ 4 * ε_vac + ε_rem := by ring

/-- Specialization to Combes–Thomas exponential vacuum-constant decay
    `|v(2N) - v(N)| ≤ C_v * exp(-m_CT * N)` and small-field non-Gaussian
    remainder `C_NG * N^4 / β`. Explicitly carries the `(2 * N)^4 = 16 * N^4`
    volume factor (dropping below `1/200` for `N ≳ 8`, not `N ≤ 5`). -/
theorem abs_cubeDeficit_of_combesThomas_vac
    (N : ℕ) (β vN v2N logZeffN logZeff2N D_coarse C_v m_CT C_NG : ℝ)
    (hVac : |v2N - vN| ≤ C_v * Real.exp (-(m_CT * (N : ℝ))))
    (hRem : |(16 * logZeffN - logZeff2N) - D_coarse| ≤ C_NG * (N : ℝ) ^ 4 / β) :
    let logZfine2N := -((N : ℝ) ^ 4) * vN + logZeffN
    let logZfine4N := -(((2 * N : ℕ) : ℝ) ^ 4) * v2N + logZeff2N
    |(16 * logZfine2N - logZfine4N) - D_coarse| ≤
      (((2 * N : ℕ) : ℝ) ^ 4) * (C_v * Real.exp (-(m_CT * (N : ℝ)))) + C_NG * (N : ℝ) ^ 4 / β := by
  dsimp only
  have h := abs_cubeDeficit_step_sub_le N vN v2N logZeffN logZeff2N D_coarse _ _ hVac hRem
  dsimp only at h
  have h16 : (((2 * N : ℕ) : ℝ) ^ 4) = 16 * (N : ℝ) ^ 4 := by push_cast; ring
  calc |16 * (-((N : ℝ) ^ 4) * vN + logZeffN) - (-(((2 * N : ℕ) : ℝ) ^ 4) * v2N + logZeff2N) - D_coarse|
      ≤ 16 * (N : ℝ) ^ 4 * (C_v * Real.exp (-(m_CT * (N : ℝ)))) + C_NG * (N : ℝ) ^ 4 / β := h
    _ = (((2 * N : ℕ) : ℝ) ^ 4) * (C_v * Real.exp (-(m_CT * (N : ℝ)))) + C_NG * (N : ℝ) ^ 4 / β := by
        rw [h16]

-- ============================================================================
-- Section 3: Small-Field SU(2) Haar Jacobian & Quartic Wilson Remainder
-- ============================================================================

/-- Exact `SU(2)` exponential-chart Haar Jacobian density on `su(2) ≅ ℝ³`
    in **left-translated coordinates** `U_e = exp(i δ_e · σ / 2) U_{*,e}` around
    the background saddle `U_*` (by left Haar invariance, the Jacobian depends
    only on the fluctuation norm `r = |δ_e|` with zero spurious `O(1)` background
    dependence): `J_Haar(r) = (sin (r / 2) / (r / 2))^2` for `r ≠ 0`, and `1` at `r = 0`. -/
def su2HaarJacobian (r : ℝ) : ℝ :=
  if r = 0 then 1 else (Real.sin (r / 2) / (r / 2)) ^ 2

theorem su2HaarJacobian_even (r : ℝ) : su2HaarJacobian (-r) = su2HaarJacobian r := by
  unfold su2HaarJacobian
  by_cases hr : r = 0
  · simp [hr]
  · have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
    simp only [hr, hnr, ↓reduceIte]
    rw [neg_div, Real.sin_neg, neg_div_neg_eq]

theorem su2HaarJacobian_le_one (r : ℝ) : su2HaarJacobian r ≤ 1 := by
  unfold su2HaarJacobian
  split_ifs with hr
  · exact le_rfl
  · have hhalf : r / 2 ≠ 0 := div_ne_zero hr two_ne_zero
    have hsin : |Real.sin (r / 2)| ≤ |r / 2| := Real.abs_sin_le_abs
    have hdiv : |Real.sin (r / 2) / (r / 2)| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr hhalf)]
      exact hsin
    nlinarith [sq_abs (Real.sin (r / 2) / (r / 2)), abs_nonneg (Real.sin (r / 2) / (r / 2))]

theorem su2HaarJacobian_pos {r : ℝ} (hr : |r| < 2 * Real.pi) : 0 < su2HaarJacobian r := by
  unfold su2HaarJacobian
  split_ifs with h0
  · norm_num
  · apply sq_pos_of_ne_zero
    have hhalf : r / 2 ≠ 0 := div_ne_zero h0 two_ne_zero
    apply div_ne_zero _ hhalf
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have h1 : -Real.pi < r / 2 := by
        have := (abs_lt.mp hr).1; linarith
      have h2 : r / 2 < 0 := by linarith
      have hsin : Real.sin (-(r / 2)) > 0 := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hsin
      linarith
    · have h1 : 0 < r / 2 := by linarith
      have h2 : r / 2 < Real.pi := by
        have := (abs_lt.mp hr).2; linarith
      exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'

/-- Elementary Taylor upper bound `sin x ≤ x - x^3 / 6 + x^5 / 120` for `0 ≤ x ≤ 1`. -/
private lemma sin_le_taylor5 {x : ℝ} (hx0 : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  -- Use Mathlib's `Real.sin_bound` on `|x| ≤ 1`:
  -- `|sin x - (x - x^3 / 6)| ≤ |x|^4 * (5 / 96)` is too loose for `x^5 / 120`;
  -- prove directly via monotonicity of `f(t) = t - t^3/6 + t^5/120 - sin t`!
  -- Even simpler: `f'''(t) = -1 + t^2/2 + cos t >= 0` for all `t` since `cos t >= 1 - t^2/2`!
  have hcos : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t _
    exact Real.one_sub_sq_div_two_le_cos
  -- Wait: `f0(t) = cos t - (1 - t^2/2) ≥ 0`
  -- Integrate 3 times using `monotoneOn_of_deriv_nonneg` on `Icc 0 x`!
  have hf1 : ∀ t ∈ Set.Icc (0 : ℝ) x, 0 ≤ Real.sin t - (t - t ^ 3 / 6) := by
    intro t ht
    have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun s => Real.sin s - (s - s ^ 3 / 6)) (Real.cos u - (1 - u ^ 2 / 2)) u := by
      intro u _
      have h1 := Real.hasDerivAt_sin u
      have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - u ^ 2 / 2) u :=
        ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).congr_deriv (by norm_num; ring)
      exact h1.sub h2
    have hmono : MonotoneOn (fun s => Real.sin s - (s - s ^ 3 / 6)) (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hderiv u (interior_subset hu)).deriv]
          linarith [Real.one_sub_sq_div_two_le_cos (x := u)])
    have h0 := hmono (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
    simpa using h0
  have hf2 : ∀ t ∈ Set.Icc (0 : ℝ) x, 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := by
    intro t ht
    have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
          (Real.sin u - (u - u ^ 3 / 6)) u := by
      intro u _
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24) (-u + u ^ 3 / 6) u :=
        (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).congr_deriv (by norm_num; ring)
      exact (h1.sub (Real.hasDerivAt_cos u)).congr_deriv (by ring)
    have hmono : MonotoneOn (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hderiv u (interior_subset hu)).deriv]
          have hu' := interior_subset hu
          exact hf1 u ⟨hu'.1, le_trans hu'.2 ht.2⟩)
    have h0 := hmono (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
    simpa using h0
  have hderiv3 : ∀ u ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
        ((1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120)
        (1 - u ^ 2 / 2 + u ^ 4 / 24) u :=
      (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).congr_deriv (by norm_num; ring)
    exact h1.sub (Real.hasDerivAt_sin u)
  have hmono3 : MonotoneOn (fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s) (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun u hu => (hderiv3 u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv3 u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hderiv3 u (interior_subset hu)).deriv]
        exact hf2 u (interior_subset hu))
  have h0 := hmono3 (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  simp only [zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 5 ≠ 0),
    zero_div, sub_zero, add_zero, Real.sin_zero] at h0
  linarith

/-- **Exact two-sided 1-loop `SU(2)` Haar Jacobian sandwich** on the small-field ball `|r| ≤ 1`:
    `1 - r^2 / 12 ≤ su2HaarJacobian r ≤ 1 - r^2 / 12 + r^4 / 360`. -/
theorem su2HaarJacobian_two_sided_bounds {r : ℝ} (hr : |r| ≤ 1) :
    1 - r ^ 2 / 12 ≤ su2HaarJacobian r ∧ su2HaarJacobian r ≤ 1 - r ^ 2 / 12 + r ^ 4 / 360 := by
  -- Reduce to `0 ≤ r ≤ 1` by evenness
  wlog hr0 : 0 ≤ r generalizing r
  · have h := this (r := -r) (by simpa [abs_neg] using hr) (by linarith)
    rw [su2HaarJacobian_even] at h
    have h4 : (-r) ^ 4 = r ^ 4 := by ring
    simpa [neg_sq, h4] using h
  have hr1 : r ≤ 1 := (abs_le.mp hr).2
  by_cases h0 : r = 0
  · subst h0; unfold su2HaarJacobian; norm_num
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
    set x : ℝ := r / 2
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 / 2 := by dsimp [x]; linarith
    have hlow_sin : x - x ^ 3 / 6 ≤ Real.sin x := (Real.sin_gt_sub_cube hx0).le
    have hhigh_sin : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 :=
      sin_le_taylor5 hx0.le
    have hlow_q : 1 - x ^ 2 / 6 ≤ Real.sin x / x := by
      rw [le_div_iff₀ hx0]; linarith
    have hhigh_q : Real.sin x / x ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 := by
      rw [div_le_iff₀ hx0]; linarith
    have hnonneg_low : 0 ≤ 1 - x ^ 2 / 6 := by nlinarith
    have hjac : su2HaarJacobian r = (Real.sin x / x) ^ 2 := by
      unfold su2HaarJacobian; simp [h0, x]
    rw [hjac]
    constructor
    · have hsq : (1 - x ^ 2 / 6) ^ 2 ≤ (Real.sin x / x) ^ 2 :=
        pow_le_pow_left₀ hnonneg_low hlow_q 2
      have hident : (1 - x ^ 2 / 6) ^ 2 = 1 - r ^ 2 / 12 + r ^ 4 / 576 := by
        dsimp [x]; ring
      nlinarith [sq_nonneg (r ^ 2)]
    · have hnonneg_q : 0 ≤ Real.sin x / x := le_trans hnonneg_low hlow_q
      have hsq : (Real.sin x / x) ^ 2 ≤ (1 - x ^ 2 / 6 + x ^ 4 / 120) ^ 2 :=
        pow_le_pow_left₀ hnonneg_q hhigh_q 2
      -- `(1 - x^2/6 + x^4/120)^2 = 1 - x^2/3 + (2/45) x^4 - x^6/360 + x^8/14400`
      -- Since `x ≤ 1/2`, `x^8 / 14400 ≤ x^6 / 360`!
      have hrem : (1 - x ^ 2 / 6 + x ^ 4 / 120) ^ 2 ≤ 1 - r ^ 2 / 12 + r ^ 4 / 360 := by
        have hpol : (1 - x ^ 2 / 6 + x ^ 4 / 120) ^ 2 - (1 - r ^ 2 / 12 + r ^ 4 / 360) =
            -(x ^ 6) * (1 / 360 - x ^ 2 / 14400) := by
          dsimp [x]; ring
        have hpos6 : 0 ≤ x ^ 6 := by positivity
        have hpos_br : 0 ≤ 1 / 360 - x ^ 2 / 14400 := by nlinarith
        nlinarith [mul_nonneg hpos6 hpos_br]
      exact le_trans hsq hrem

/-- Product `SU(2)` Haar Jacobian sandwich over `M` fluctuation links on the
    small-field box `|r i| ≤ δ ≤ 1`:
    `(1 - δ^2 / 12) ^ M ≤ ∏ i : Fin M, su2HaarJacobian (r i) ≤ 1`. -/
theorem smallField_product_jacobian_sandwich {M : ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (r : Fin M → ℝ) (hr : ∀ i, |r i| ≤ δ) :
    (1 - δ ^ 2 / 12) ^ M ≤ (∏ i : Fin M, su2HaarJacobian (r i)) ∧
      (∏ i : Fin M, su2HaarJacobian (r i)) ≤ 1 := by
  constructor
  · have hnonneg : 0 ≤ 1 - δ ^ 2 / 12 := by nlinarith
    calc (1 - δ ^ 2 / 12) ^ M
        = ∏ _i : Fin M, (1 - δ ^ 2 / 12) := by simp
      _ ≤ ∏ i : Fin M, su2HaarJacobian (r i) := by
          apply Finset.prod_le_prod (fun _ _ => hnonneg)
          intro i _
          have hi : |r i| ≤ 1 := le_trans (hr i) hδ1
          have hlow := (su2HaarJacobian_two_sided_bounds hi).1
          have hsq : (r i) ^ 2 ≤ δ ^ 2 := by
            have habs : |r i| ≤ δ := hr i
            nlinarith [sq_abs (r i), abs_nonneg (r i)]
          linarith
  · calc (∏ i : Fin M, su2HaarJacobian (r i))
        ≤ ∏ _i : Fin M, (1 : ℝ) := by
          apply Finset.prod_le_prod
          · intro i _
            have hi : |r i| ≤ 1 := le_trans (hr i) hδ1
            have hlow := (su2HaarJacobian_two_sided_bounds hi).1
            nlinarith [sq_abs (r i), abs_nonneg (r i)]
          · intro i _; exact su2HaarJacobian_le_one (r i)
      _ = 1 := by simp

/-- **Exact quartic Wilson cosine remainder bound** for ALL `θ : ℝ`:
    `0 ≤ θ^2 / 2 - (1 - cos θ) ≤ θ^4 / 24`, hence `|(1 - cos θ) - θ^2 / 2| ≤ θ^4 / 24`. -/
theorem wilson_cosine_quartic_sandwich (θ : ℝ) :
    |(1 - Real.cos θ) - θ ^ 2 / 2| ≤ θ ^ 4 / 24 := by
  -- Reduce to `0 ≤ θ` by evenness of `cos` and powers
  wlog hθ : 0 ≤ θ generalizing θ
  · have h := this (θ := -θ) (by linarith)
    simpa [Real.cos_neg, neg_sq, (by ring : (-θ) ^ 4 = θ ^ 4)] using h
  have hlow : 0 ≤ θ ^ 2 / 2 - (1 - Real.cos θ) := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hhigh : θ ^ 2 / 2 - (1 - Real.cos θ) ≤ θ ^ 4 / 24 := by
    -- Integrate `cos u - (1 - u^2/2) ≥ 0` twice on `[0, θ]`!
    have hf1 : ∀ t ∈ Set.Icc (0 : ℝ) θ, 0 ≤ Real.sin t - (t - t ^ 3 / 6) := by
      intro t ht
      have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t,
          HasDerivAt (fun s => Real.sin s - (s - s ^ 3 / 6)) (Real.cos u - (1 - u ^ 2 / 2)) u := by
        intro u _
        have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - u ^ 2 / 2) u :=
          ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).congr_deriv (by norm_num; ring)
        exact (Real.hasDerivAt_sin u).sub h2
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hderiv u (interior_subset hu)).deriv]
          linarith [Real.one_sub_sq_div_two_le_cos (x := u)])
      have h0 := hmono (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
      simpa using h0
    have hderiv2 : ∀ u ∈ Set.Icc (0 : ℝ) θ,
        HasDerivAt (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
          (Real.sin u - (u - u ^ 3 / 6)) u := by
      intro u _
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24) (-u + u ^ 3 / 6) u :=
        (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).congr_deriv (by norm_num; ring)
      exact (h1.sub (Real.hasDerivAt_cos u)).congr_deriv (by ring)
    have hmono2 := monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
      (fun u hu => (hderiv2 u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv2 u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hderiv2 u (interior_subset hu)).deriv]
        exact hf1 u (interior_subset hu))
    have h0 := hmono2 (Set.left_mem_Icc.mpr hθ) (Set.right_mem_Icc.mpr hθ) hθ
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
      zero_div, sub_zero, add_zero, Real.cos_zero, sub_self] at h0
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Summed small-field Wilson action remainder over `P` plaquettes with `|θ p| ≤ δ`:
    `|β * ∑ p, (1 - cos (θ p)) - β * ∑ p, (θ p)^2 / 2| ≤ β * P * δ^4 / 24`. -/
theorem smallField_action_remainder_le {P : ℕ} {β δ : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (θ : Fin P → ℝ) (hθ : ∀ p, |θ p| ≤ δ) :
    |β * (∑ p : Fin P, (1 - Real.cos (θ p))) - β * (∑ p : Fin P, (θ p) ^ 2 / 2)| ≤
      β * (P : ℝ) * δ ^ 4 / 24 := by
  have hfact :
      β * (∑ p : Fin P, (1 - Real.cos (θ p))) - β * (∑ p : Fin P, (θ p) ^ 2 / 2) =
        β * ∑ p : Fin P, ((1 - Real.cos (θ p)) - (θ p) ^ 2 / 2) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [hfact, abs_mul, abs_of_nonneg hβ]
  have hsum :
      |∑ p : Fin P, ((1 - Real.cos (θ p)) - (θ p) ^ 2 / 2)| ≤ (P : ℝ) * (δ ^ 4 / 24) := by
    calc |∑ p : Fin P, ((1 - Real.cos (θ p)) - (θ p) ^ 2 / 2)|
        ≤ ∑ p : Fin P, |(1 - Real.cos (θ p)) - (θ p) ^ 2 / 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Fin P, (δ ^ 4 / 24) := by
          apply Finset.sum_le_sum
          intro p _
          have h1 := wilson_cosine_quartic_sandwich (θ p)
          have h2 : (θ p) ^ 4 ≤ δ ^ 4 := by
            have hsq : (θ p) ^ 2 ≤ δ ^ 2 := by
              rw [← sq_abs (θ p)]
              exact sq_le_sq' (by linarith [abs_nonneg (θ p)]) (hθ p)
            have h4 : ((θ p) ^ 2) ^ 2 ≤ (δ ^ 2) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) hsq 2
            linarith [show ((θ p) ^ 2) ^ 2 = (θ p) ^ 4 by ring,
                      show (δ ^ 2) ^ 2 = δ ^ 4 by ring]
          linarith
      _ = (P : ℝ) * (δ ^ 4 / 24) := by simp
  have hmul := mul_le_mul_of_nonneg_left hsum hβ
  linarith

-- ============================================================================
-- Section 4: Exact 8x8 T^1/T^2 Paramagnetic Plaquette Hessian & EOM Shift
-- ============================================================================

/-- Plaquette orientation signs `[+1, +1, -1, -1]` for the 4 links of a plaquette. -/
def plaqSign (k : Fin 4) : ℝ :=
  if k.val < 2 then 1 else -1

/-- Cumulative Cartan-`T^3` parallel-transport phases along a plaquette with
    background link angles `a : Fin 4 → ℝ`. -/
def plaqPhase (a : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  match k.val with
  | 0 => 0
  | 1 => -a 0
  | 2 => -(a 0 + a 1 - a 2)
  | _ => -(a 0 + a 1 - a 2 - a 3)

/-- Plaquette background flux `F_p = a₀ + a₁ - a₂ - a₃`. -/
def plaqFlux (a : Fin 4 → ℝ) : ℝ :=
  a 0 + a 1 - a 2 - a 3

/-- Real part `Re(c_j^* c_k e^{i F_p / 2})` for ordered link pair `j < k`. -/
def paramagReal (a : Fin 4 → ℝ) (j k : Fin 4) : ℝ :=
  plaqSign j * plaqSign k * Real.cos (plaqPhase a k - plaqPhase a j + plaqFlux a / 2)

/-- Imaginary part `Im(c_j^* c_k e^{i F_p / 2})` for ordered link pair `j < k`
    (the exact spin-1 paramagnetic coupling driving 4D `SU(2)` asymptotic freedom!). -/
def paramagImag (a : Fin 4 → ℝ) (j k : Fin 4) : ℝ :=
  plaqSign j * plaqSign k * Real.sin (plaqPhase a k - plaqPhase a j + plaqFlux a / 2)

/-- Exact `8 × 8` real `T^1/T^2` paramagnetic plaquette Hessian on `(x_0..x_3, y_0..y_3)`
    in a Cartan-`T^3` background `a : Fin 4 → ℝ`. -/
def paramagPlaqHessian (a : Fin 4 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  fun r c =>
    let j : Fin 4 := ⟨r.val % 4, Nat.mod_lt _ (by norm_num)⟩
    let k : Fin 4 := ⟨c.val % 4, Nat.mod_lt _ (by norm_num)⟩
    let br : Bool := decide (4 ≤ r.val)
    let bc : Bool := decide (4 ≤ c.val)
    if br = bc then
      -- Diagonal (x-x or y-y) block
      if j = k then Real.cos (plaqFlux a / 2)
      else if j.val < k.val then paramagReal a j k
      else paramagReal a k j
    else if br && !bc then
      -- Lower-left (y-x) block: +Im(z_{jk}) for j < k, -Im(z_{kj}) for k < j
      if j = k then 0
      else if j.val < k.val then paramagImag a j k
      else -paramagImag a k j
    else
      -- Upper-right (x-y) block: -Im(z_{jk}) for j < k, +Im(z_{kj}) for k < j
      if j = k then 0
      else if j.val < k.val then -paramagImag a j k
      else paramagImag a k j

/-- Symmetry of the exact `8 × 8` `T^1/T^2` paramagnetic plaquette Hessian for ALL
    background angles `a : Fin 4 → ℝ`. -/
theorem paramagPlaqHessian_isSymm (a : Fin 4 → ℝ) :
    (paramagPlaqHessian a).IsSymm := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [Matrix.transpose_apply, paramagPlaqHessian]

/-- At zero background (`a = 0`), the off-diagonal `x-y` paramagnetic block vanishes
    identically (`0`) and the diagonal `x-x`/`y-y` blocks reduce to the exact
    Abelian plaquette Hessian `plaqSign j * plaqSign k`. -/
theorem paramagPlaqHessian_zero_eq_abelian (r c : Fin 8) :
    let j : Fin 4 := ⟨r.val % 4, Nat.mod_lt _ (by norm_num)⟩
    let k : Fin 4 := ⟨c.val % 4, Nat.mod_lt _ (by norm_num)⟩
    paramagPlaqHessian (fun _ => 0) r c =
      if decide (4 ≤ r.val) = decide (4 ≤ c.val) then plaqSign j * plaqSign k else 0 := by
  dsimp only [paramagPlaqHessian, paramagReal, paramagImag, plaqFlux]
  have hph : ∀ i : Fin 4, plaqPhase (fun _ => 0) i = 0 := by
    intro i; fin_cases i <;> simp [plaqPhase]
  simp only [hph, sub_self, zero_add, zero_div, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
    neg_zero]
  set j : Fin 4 := ⟨r.val % 4, Nat.mod_lt _ (by norm_num)⟩
  set k : Fin 4 := ⟨c.val % 4, Nat.mod_lt _ (by norm_num)⟩
  have hsq : plaqSign j * plaqSign j = 1 := by
    unfold plaqSign; split_ifs <;> norm_num
  cases hbr : decide (4 ≤ r.val) <;> cases hbc : decide (4 ≤ c.val) <;> simp
  · by_cases hjk : j = k
    · rw [hjk]; simp [hjk ▸ hsq]
    · split_ifs <;> simp [mul_comm]
  · by_cases hjk : j = k
    · rw [hjk]; simp [hjk ▸ hsq]
    · split_ifs <;> simp [mul_comm]

/-- **Explicit `SU(2)` vs. `U(1)` paramagnetic separation witness:**
    In a Cartan-`T^3` background `a = (0, 0, 0, -π/2)` with flux `F_p = π/2`,
    the off-diagonal paramagnetic entry `(0, 5)` (coupling `x_0` to `y_1`) equals
    `-sin(π/4) = -√2 / 2 ≠ 0` (whereas in `U(1)` the off-diagonal block is identically `0`). -/
theorem paramagPlaqHessian_nonzero_flux_witness :
    let a : Fin 4 → ℝ := fun k => if k.val = 3 then -(Real.pi / 2) else 0
    paramagPlaqHessian a ⟨0, by norm_num⟩ ⟨5, by norm_num⟩ = -Real.sin (Real.pi / 4) ∧
      paramagPlaqHessian a ⟨0, by norm_num⟩ ⟨5, by norm_num⟩ ≠ 0 := by
  dsimp only
  have hval :
      paramagPlaqHessian (fun k : Fin 4 => if k.val = 3 then -(Real.pi / 2) else 0)
        ⟨0, by norm_num⟩ ⟨5, by norm_num⟩ = -Real.sin (Real.pi / 4) := by
    simp [paramagPlaqHessian, paramagImag, plaqSign, plaqPhase, plaqFlux]
    rw [div_div, show (2 : ℝ) * 2 = 4 by norm_num, Real.sin_pi_div_four]
  refine ⟨hval, ?_⟩
  rw [hval]
  have hpos : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

/-- **Exact EOM field-redefinition elimination of `O_EOM` / `O_rot`:**
    Under `A_μ ↦ A_μ + α (d^* F)_μ`, the isotropic dimension-6 coefficient shifts
    by `c_EOM ↦ c_EOM + 2 * c_0 * α`. Choosing `α_EOM = -c_EOM / (2 * c_0)`
    eliminates `c_EOM` identically. -/
theorem eom_shift_eliminates_cEOM {c_0 : ℝ} (hc0 : c_0 ≠ 0) (c_EOM : ℝ) :
    let α_EOM := -c_EOM / (2 * c_0)
    c_EOM + 2 * c_0 * α_EOM = 0 := by
  dsimp only
  field_simp
  ring

end MathIR.YM.BlockSpinSmallFieldGaussian
