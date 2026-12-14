/-
  MathIR/YM/BalabanCombesThomasPropagatorAndSchurDetBridge.lean
  -------------------------------------------------------------
  Wave 30-A quadratic-form proof adapted from 0x90, Forgejo
  0x90/yangs-mills-proof, PR 5 revision 95f9e1298fb43590ff2d09f605ef4dc0607ee53e,
  Apache-2.0. Sources: continuum-gap/lean/PerforatedSpacetimePolymerAndCoshCT.lean,
  continuum-gap/audits/w30a-perforated-spacetime-polymer-and-cosh-ct-lean.md,
  and continuum-gap/audits/w31a-blind-referee.md.

  Wall I (Multi-Block 4D Balaban Combes–Thomas Exponential Propagator Decay,
  Constructive Multi-Variable Reflection-Invariant Gaussian Measure on ℝⁿ &
  51D Hypercube Plug-In, and Exact Multi-Variable Matrix Schur Complement +
  1-Loop Log-Determinant Perturbation Bound)
  (`leanprover/lean4:v4.32.0`, targeted `Mathlib.<Submodule>` imports only,
  `scope: "exploratory_research"`, zero `sorry`, zero custom axioms, zero
  `native_decide`).

  Discharges three constructive breakthroughs on the Wall I critical path:
    1. **Unconditional Finite-Volume Combes–Thomas Exponential Propagator Decay
       (Uniform in `|Λ| = Fintype.card ι`):**
       - For ANY finite index type `ι` (`[Fintype ι] [DecidableEq ι]`), any
         symmetric distance `d : ι → ι → ℝ` with `d x x = 0` and reverse
         triangle inequality `|d x z - d y z| ≤ d x y`, any symmetric real
         matrix `H : Matrix ι ι ℝ` with uniform coercivity
         `m₀^2 * ∑ x, (u x)^2 ≤ ∑ x, u x * (H.mulVec u) x` (`m₀ > 0`), and any
         decay rate `η ≥ 0` satisfying the finite-range hopping bound
         `∀ x, ∑ y ∈ univ.erase x, |H x y| * (exp (η * d x y) - 1) ≤ m₀^2 / 2`:
         - Defines the exponentially tilted operator
           `H_η(x, y) := exp (η * d x z₀) * H x y * exp (-η * d y z₀)`.
         - Proves **strict accretivity of `H_η`**:
           `(m₀^2 / 2) * ∑ x, (u x)^2 ≤ ∑ x, u x * (H_η.mulVec u) x`.
         - Deduces invertibility `IsUnit H.det` and `IsUnit H_η.det`, the L2
           resolvent bound `∑ x, (H_η⁻¹.mulVec v x)^2 ≤ (2 / m₀^2)^2 * ∑ x, (v x)^2`,
           and **EXACT UNIFORM-IN-VOLUME EXPONENTIAL PROPAGATOR DECAY**:
           `|(H⁻¹) x y| ≤ (2 / m₀^2) * Real.exp (-η * d x y)` for all `x, y : ι`,
           completely independent of `Fintype.card ι`.
       - **Direct 4D Instantiation:** Instantiates `m₀ = 1/2` (`m₀^2 = 1/4`, matching
         `SU24DHypercubeCoercivityAndCubicCancellationRG.hypercube4D_gauge_fixed_coercivity`)
         with degree `D = 6`, hopping `J = 1`, range `r_max = 1`, and explicit
         positive decay rate `η₀ := Real.log (49 / 48) > 0`, yielding
         `|(H⁻¹) x y| ≤ 8 * Real.exp (-Real.log (49 / 48) * d x y)` uniformly in `|Λ|`.
       - **Second-order (cosh) budget, after 0x90 Wave 30-A:**
         `combes_thomas_cosh_sinh_propagator_decay` (nonsymmetric, exact cosh/sinh
         shift), `combes_thomas_cosh_propagator_decay` (symmetric cosh budget) and
         `combes_thomas_4d_block_spin_cosh_decay` (same abstract class, symmetry of
         `d` dropped) give prefactor `20/3` and rate `Real.log (6 / 5)`.
         `D = 6` is a supplied hypothesis, not the degree of the 4D hypercubic
         lattice (8); the cosh budget would also fit `D = 8` (8/60 < 1/4).
    2. **Constructive Multi-Variable Reflection-Invariant Gaussian Measure on
       `Fin n → ℝ` & Direct 51D Hypercube Plug-In:**
       - Constructs the 1D centered Gaussian probability measure `gauss1D a`
         (`a > 0`), proves `isProbabilityMeasure_gauss1D` and exact reflection
         invariance `Measure.map Neg.neg (gauss1D a) = gauss1D a`.
       - Constructs the product Gaussian measure `gaussProd d : Measure (Fin n → ℝ)`
         for any positive precision vector `d : Fin n → ℝ`, and the general
         linear-pushforward centered Gaussian `gaussLin L d := Measure.map L.mulVec (gaussProd d)`,
         proving `isProbabilityMeasure_gaussLin` and exact reflection invariance
         `Measure.map Neg.neg (gaussLin L d) = gaussLin L d`.
       - Constructs the explicit 51-dimensional 4D-hypercube Gaussian measure
         `gaussLin51` on `Config4D := Fin 17 → Fin 3 → ℝ` using the exact `LDLᵀ`
         data (`L_mat`, `D_vec`) from `SU24DHypercubeCoercivityAndCubicCancellationRGBridge`,
         and instantiates `su2_4d_hypercube_cubic_cancelled_eff_action_bound` directly
         on `gaussLin51` — discharging the abstract `γ` and `hγ_sym` hypotheses.
    3. **Exact Multi-Variable Matrix Schur Complement & 1-Loop Log-Determinant
       Perturbation Bound:**
       - For any block symmetric matrix `M = fromBlocks A B Bᵀ C` with `Cᵀ = C`
         and `IsUnit C.det`, proves the exact multi-variable quadratic completion
         `xᵀ A x + 2 xᵀ B y + yᵀ C y = xᵀ S x + (y + C⁻¹ Bᵀ x)ᵀ C (y + C⁻¹ Bᵀ x)`
         where `S = A - B C⁻¹ Bᵀ`, the exact block-determinant factorization
         `M.det = C.det * S.det`, and the exact 1-loop log-det shift
         `(1/2) log (det M) = (1/2) log (det C) + (1/2) log (det S)`.
       - Proves the sharp scalar log-perturbation inequality
         `|Real.log (1 + λ) - λ| ≤ λ^2` for all `|λ| ≤ 1/2`, and lifts it via
         the spectral theorem for real symmetric matrices `Δ : Matrix (Fin n) (Fin n) ℝ`
         (`Δ.IsHermitian`, all eigenvalues `|λ_i| ≤ 1/2`) to the exact 1-loop
         log-determinant stability bound:
         `|Real.log (1 + Δ).det - Matrix.trace Δ| ≤ ∑ i, (λ_i)^2 = Matrix.trace (Δ * Δ)`.

  `what_it_does_not_establish`:
  - Establishes uniform-in-volume finite-volume Combes–Thomas exponential decay
    for any coercive finite-range symmetric lattice operator (with explicit 4D
    instantiation at `m₀^2 = 1/4`), constructive multi-variable reflection-invariant
    Gaussian measures on `ℝⁿ` and `Config4D ≅ ℝ⁵¹` plugged into the 4D hypercube
    cubic-cancellation theorem, exact multi-variable Schur-complement quadratic
    completion and determinant factorization, and the 1-loop log-det perturbation
    bound `|log det (I + Δ) - Tr Δ| ≤ Tr(Δ²)`.
  - Does NOT yet construct the full multi-scale Balaban covariant block-spin
    averaging operator on arbitrarily large 4D `SU(2)` lattices, prove uniform
    background-field coercivity across arbitrarily many coupled hypercubes,
    perform the large-field polymer cluster expansion, or construct the 4D
    continuum `SU(2)` Yang–Mills mass gap.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.FiniteMatrixTiltForm
import MathIR.YM.SU24DHypercubeCoercivityAndCubicCancellationRGBridge

set_option maxHeartbeats 800000

open scoped BigOperators Matrix
open MeasureTheory Set Filter Topology
open MathIR.YM.FiniteMatrixTiltForm
open MathIR.YM.SU24DHypercubeCoercivityAndCubicCancellationRG

namespace MathIR.YM.BalabanCombesThomasPropagatorAndSchurDet

-- ============================================================================
-- Section 1: Unconditional Finite-Volume Combes–Thomas Exponential Decay
--            (Uniform in |Λ| = Fintype.card ι)
-- ============================================================================

section CombesThomas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Elementary exponential tilt bound: for `|t| ≤ R` (`R ≥ 0`),
    `|exp t - 1| ≤ exp R - 1`. -/
theorem abs_exp_sub_one_le {t R : ℝ} (ht : |t| ≤ R) :
    |Real.exp t - 1| ≤ Real.exp R - 1 := by
  have ht_lo : -R ≤ t := (abs_le.mp ht).1
  have ht_hi : t ≤ R := (abs_le.mp ht).2
  have h1 : Real.exp t - 1 ≤ Real.exp R - 1 := by
    linarith [Real.exp_le_exp.mpr ht_hi]
  have h2 : 1 - Real.exp t ≤ Real.exp R - 1 := by
    have hexp_neg : Real.exp (-R) ≤ Real.exp t := Real.exp_le_exp.mpr ht_lo
    have hamgm : (2 : ℝ) ≤ Real.exp R + Real.exp (-R) := by
      have hsq : 0 ≤ (Real.exp (R / 2) - Real.exp (-(R / 2))) ^ 2 := sq_nonneg _
      have he1 : Real.exp (R / 2) ^ 2 = Real.exp R := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(R / 2)) ^ 2 = Real.exp (-R) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have he3 : Real.exp (R / 2) * Real.exp (-(R / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Diagonal exponential weight matrix `D_η(z₀) = diag(exp(η * d x z₀))`. -/
noncomputable def expWeightDiag (d : ι → ι → ℝ) (η : ℝ) (z₀ : ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun x => Real.exp (η * d x z₀)

/-- Inverse diagonal exponential weight matrix `D_{-η}(z₀) = diag(exp(-η * d x z₀))`. -/
noncomputable def expWeightDiagInv (d : ι → ι → ℝ) (η : ℝ) (z₀ : ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun x => Real.exp (-(η * d x z₀))

lemma expWeightDiag_mul_inv (d : ι → ι → ℝ) (η : ℝ) (z₀ : ι) :
    expWeightDiag d η z₀ * expWeightDiagInv d η z₀ = 1 := by
  unfold expWeightDiag expWeightDiagInv
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with x
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

lemma expWeightDiagInv_mul (d : ι → ι → ℝ) (η : ℝ) (z₀ : ι) :
    expWeightDiagInv d η z₀ * expWeightDiag d η z₀ = 1 := by
  unfold expWeightDiag expWeightDiagInv
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with x
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Exponentially tilted Combes–Thomas operator:
    `H_η(x, y) := exp(η * d x z₀) * H x y * exp(-η * d y z₀)`. -/
noncomputable def tiltedOp (H : Matrix ι ι ℝ) (d : ι → ι → ℝ) (η : ℝ) (z₀ : ι) :
    Matrix ι ι ℝ :=
  expWeightDiag d η z₀ * H * expWeightDiagInv d η z₀

theorem tiltedOp_apply (H : Matrix ι ι ℝ) (d : ι → ι → ℝ) (η : ℝ) (z₀ x y : ι) :
    tiltedOp H d η z₀ x y =
      Real.exp (η * (d x z₀ - d y z₀)) * H x y := by
  unfold tiltedOp expWeightDiag expWeightDiagInv
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  calc Real.exp (η * d x z₀) * H x y * Real.exp (-(η * d y z₀))
      = (Real.exp (η * d x z₀) * Real.exp (-(η * d y z₀))) * H x y := by ring
    _ = Real.exp (η * d x z₀ + -(η * d y z₀)) * H x y := by rw [← Real.exp_add]
    _ = Real.exp (η * (d x z₀ - d y z₀)) * H x y := by congr 2; ring

/-- Strict accretivity of a real matrix `A` with coercivity constant `c > 0`
    implies injectivity of `A.mulVec`, nonsingularity `IsUnit A.det`, the L2
    resolvent bound, and the uniform entrywise inverse bound `|(A⁻¹) x y| ≤ 1 / c`. -/
theorem accretive_isUnit_det {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hacc : ∀ u : ι → ℝ, c * ∑ x, (u x) ^ 2 ≤ ∑ x, u x * (A.mulVec u) x) :
    IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have h0 : A.mulVec (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hle := hacc (u - v)
  rw [h0] at hle
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hle
  have hsum_le : ∑ x, ((u - v) x) ^ 2 ≤ 0 := by nlinarith
  have hsum_ge : 0 ≤ ∑ x, ((u - v) x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hsum_eq : ∑ x, ((u - v) x) ^ 2 = 0 := le_antisymm hsum_le hsum_ge
  ext x
  have hx : ((u - v) x) ^ 2 = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg ((u - v) y))).mp hsum_eq x (Finset.mem_univ x)
    exact this
  have hsub : u x - v x = 0 := sq_eq_zero_iff.mp hx
  linarith

/-- L2 resolvent bound for any strictly accretive finite-dimensional operator `A`:
    if `c * ∑ x, (u x)^2 ≤ ∑ x, u x * (A.mulVec u) x` (`c > 0`), then
    `∑ x, (A⁻¹.mulVec v x)^2 ≤ (1 / c)^2 * ∑ x, (v x)^2`. -/
theorem accretive_inv_l2_sq_bound {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hacc : ∀ u : ι → ℝ, c * ∑ x, (u x) ^ 2 ≤ ∑ x, u x * (A.mulVec u) x)
    (v : ι → ℝ) :
    ∑ x, (A⁻¹.mulVec v x) ^ 2 ≤ (1 / c) ^ 2 * ∑ x, (v x) ^ 2 := by
  have hunit : IsUnit A.det := accretive_isUnit_det hc hacc
  set u : ι → ℝ := A⁻¹.mulVec v with hu_def
  have hAu : A.mulVec u = v := by
    rw [hu_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
  have hle : c * ∑ x, (u x) ^ 2 ≤ ∑ x, u x * v x := by
    simpa [hAu] using hacc u
  have hcs : (∑ x, u x * v x) ^ 2 ≤ (∑ x, (u x) ^ 2) * (∑ x, (v x) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hu_nn : 0 ≤ ∑ x, (u x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hv_nn : 0 ≤ ∑ x, (v x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  by_cases hu0 : ∑ x, (u x) ^ 2 = 0
  · rw [hu0]; positivity
  · have hu_pos : 0 < ∑ x, (u x) ^ 2 := lt_of_le_of_ne hu_nn (Ne.symm hu0)
    have hc_sq : (c * ∑ x, (u x) ^ 2) ^ 2 ≤ (∑ x, (u x) ^ 2) * (∑ x, (v x) ^ 2) := by
      have hnonneg : 0 ≤ c * ∑ x, (u x) ^ 2 := by positivity
      calc (c * ∑ x, (u x) ^ 2) ^ 2 ≤ (∑ x, u x * v x) ^ 2 :=
            sq_le_sq' (by linarith) hle
        _ ≤ (∑ x, (u x) ^ 2) * (∑ x, (v x) ^ 2) := hcs
    have hmul : c ^ 2 * ∑ x, (u x) ^ 2 ≤ ∑ x, (v x) ^ 2 := by
      nlinarith
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have : (1 / c) ^ 2 * (c ^ 2 * ∑ x, (u x) ^ 2) ≤ (1 / c) ^ 2 * ∑ x, (v x) ^ 2 :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    have hcancel : (1 / c) ^ 2 * (c ^ 2 * ∑ x, (u x) ^ 2) = ∑ x, (u x) ^ 2 := by
      field_simp [hc_ne]
    linarith

/-- Uniform entrywise bound on the inverse of any strictly accretive operator:
    `|(A⁻¹) x y| ≤ 1 / c`. -/
theorem accretive_inv_entry_abs_le {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hacc : ∀ u : ι → ℝ, c * ∑ x, (u x) ^ 2 ≤ ∑ x, u x * (A.mulVec u) x)
    (x y : ι) :
    |A⁻¹ x y| ≤ 1 / c := by
  let e : ι → ℝ := Pi.single y (1 : ℝ)
  have hl2 := accretive_inv_l2_sq_bound hc hacc e
  have he_sum : ∑ z, (e z) ^ 2 = 1 := by
    rw [Finset.sum_eq_single y]
    · simp [e]
    · intro z _ hz; simp [e, Pi.single_eq_of_ne hz]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hux : A⁻¹.mulVec e x = A⁻¹ x y := by
    simp only [Matrix.mulVec, dotProduct, e]
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hz; simp [Pi.single_eq_of_ne hz]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hsingle : (A⁻¹ x y) ^ 2 ≤ ∑ z, (A⁻¹.mulVec e z) ^ 2 := by
    rw [← hux]
    exact Finset.single_le_sum (fun z _ => sq_nonneg _) (Finset.mem_univ x)
  rw [he_sum, mul_one] at hl2
  have hsq : (A⁻¹ x y) ^ 2 ≤ (1 / c) ^ 2 := le_trans hsingle hl2
  have h1c_nn : 0 ≤ 1 / c := by positivity
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (A⁻¹ x y)]

private theorem tiltFormShift_linear_row_bound
    (H : Matrix ι ι ℝ) (d : ι → ι → ℝ) {b η : ℝ} (hη : 0 ≤ η) (z : ι)
    (hH : ∀ x y, H x y = H y x)
    (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, |d x z - d y z| ≤ d x y)
    (hhop : ∀ x, ∑ y ∈ Finset.univ.erase x, |H x y| * (Real.exp (η * d x y) - 1) ≤ b) :
    ∀ x, ∑ y, |tiltFormShift H (fun i => η * d i z) x y| ≤ b := by
  intro x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  simp only [tiltFormShift_apply_exp _ _ x x, sub_self, Real.exp_zero, zero_mul, add_zero,
    zero_div, abs_zero, zero_add]
  refine (Finset.sum_le_sum fun y _ => ?_).trans (hhop x)
  rw [tiltFormShift_apply_exp, ← mul_sub, ← mul_sub, ← neg_sub (d x z) (d y z),
    mul_neg, ← hH x y, ← add_mul, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have ht : |η * (d x z - d y z)| ≤ η * d x y := by
    rw [abs_mul, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left (hd_tri x y z) hη
  have ht' : |-(η * (d x z - d y z))| ≤ η * d x y := by
    rw [← mul_neg, neg_sub, abs_mul, abs_of_nonneg hη, hd_symm x y]
    exact mul_le_mul_of_nonneg_left (hd_tri y x z) hη
  have hsum := (abs_add_le _ _).trans (add_le_add (abs_exp_sub_one_le ht) (abs_exp_sub_one_le ht'))
  linarith [mul_le_mul_of_nonneg_right hsum (abs_nonneg (H x y))]

-- The diagonal shift vanishes for any distance function. Keep the original
-- named diagonal hypothesis for callers of this public theorem.
set_option linter.unusedVariables false in
/-- **Combes–Thomas Perturbation Schur-Test Bound:**
    Under symmetric `H`, symmetric metric `d` with `d x x = 0` and
    `|d x z₀ - d y z₀| ≤ d x y`, and off-diagonal hopping bound
    `∀ x, ∑ y ∈ univ.erase x, |H x y| * (exp(η * d x y) - 1) ≤ m₀² / 2`,
    the perturbation `H_η - H` satisfies
    `|∑ x, u x * ((H_η - H).mulVec u) x| ≤ (m₀² / 2) * ∑ x, (u x)²`. -/
theorem combes_thomas_tilt_perturbation_bound
    (H : Matrix ι ι ℝ) (d : ι → ι → ℝ) {m₀ η : ℝ} (hη : 0 ≤ η) (z₀ : ι)
    (hH_symm : ∀ x y, H x y = H y x)
    (hd_self : ∀ x, d x x = 0)
    (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, |d x z - d y z| ≤ d x y)
    (hhop : ∀ x, ∑ y ∈ Finset.univ.erase x, |H x y| * (Real.exp (η * d x y) - 1) ≤ m₀ ^ 2 / 2)
    (u : ι → ℝ) :
    |∑ x, u x * ((tiltedOp H d η z₀ - H).mulVec u) x| ≤
      (m₀ ^ 2 / 2) * ∑ x, (u x) ^ 2 := by
  have htilt : ∀ x y, tiltedOp H d η z₀ x y =
      Real.exp (η * d x z₀ - η * d y z₀) * H x y := by
    intro x y
    rw [tiltedOp_apply, mul_sub]
  change |dotProduct u ((tiltedOp H d η z₀ - H).mulVec u)| ≤ _
  rw [weighted_quad_eq_cosh_sinh_shift H _ (fun x => η * d x z₀) u htilt]
  exact abs_quadratic_le_of_symmetric_row_sum _ (tiltFormShift_symm _ _)
    (tiltFormShift_linear_row_bound H d hη z₀ hH_symm hd_symm hd_tri hhop) u

/-- **Strict Accretivity of the Exponentially Tilted Operator `H_η`:**
    `(m₀² / 2) * ∑ x, (u x)² ≤ ∑ x, u x * (H_η.mulVec u) x`. -/
theorem combes_thomas_tilted_accretive
    (H : Matrix ι ι ℝ) (d : ι → ι → ℝ) {m₀ η : ℝ} (hη : 0 ≤ η) (z₀ : ι)
    (hH_symm : ∀ x y, H x y = H y x)
    (hH_coerc : ∀ u : ι → ℝ, m₀ ^ 2 * ∑ x, (u x) ^ 2 ≤ ∑ x, u x * (H.mulVec u) x)
    (hd_self : ∀ x, d x x = 0)
    (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, |d x z - d y z| ≤ d x y)
    (hhop : ∀ x, ∑ y ∈ Finset.univ.erase x, |H x y| * (Real.exp (η * d x y) - 1) ≤ m₀ ^ 2 / 2)
    (u : ι → ℝ) :
    (m₀ ^ 2 / 2) * ∑ x, (u x) ^ 2 ≤ ∑ x, u x * ((tiltedOp H d η z₀).mulVec u) x := by
  have hpert := combes_thomas_tilt_perturbation_bound H d hη z₀ hH_symm hd_self hd_symm hd_tri hhop u
  have hdecomp :
      ∑ x, u x * ((tiltedOp H d η z₀).mulVec u) x =
        (∑ x, u x * (H.mulVec u) x) +
        (∑ x, u x * ((tiltedOp H d η z₀ - H).mulVec u) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.sub_mulVec, Pi.sub_apply]
    ring
  have hlo := (abs_le.mp hpert).1
  linarith [hH_coerc u]

private theorem inverse_entry_of_tilted_accretive
    (H : Matrix ι ι ℝ) (d : ι → ι → ℝ) (η : ℝ) (x y : ι)
    (hH_unit : IsUnit H.det) (hdy : d y y = 0) {c : ℝ} (hc : 0 < c)
    (hacc : ∀ u : ι → ℝ, c * ∑ z, (u z) ^ 2 ≤
      dotProduct u ((tiltedOp H d η y).mulVec u)) :
    |H⁻¹ x y| ≤ (1 / c) * Real.exp (-(η * d x y)) := by
  have hinv_eq :
      (tiltedOp H d η y)⁻¹ = expWeightDiag d η y * H⁻¹ * expWeightDiagInv d η y := by
    apply Matrix.inv_eq_right_inv
    unfold tiltedOp
    calc (expWeightDiag d η y * H * expWeightDiagInv d η y) *
          (expWeightDiag d η y * H⁻¹ * expWeightDiagInv d η y)
        = expWeightDiag d η y * H * (expWeightDiagInv d η y * expWeightDiag d η y) *
            H⁻¹ * expWeightDiagInv d η y := by simp only [Matrix.mul_assoc]
      _ = expWeightDiag d η y * (H * H⁻¹) * expWeightDiagInv d η y := by
            rw [expWeightDiagInv_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = expWeightDiag d η y * expWeightDiagInv d η y := by
            rw [Matrix.mul_nonsing_inv H hH_unit, Matrix.mul_one]
      _ = 1 := expWeightDiag_mul_inv d η y
  have hentry : |(tiltedOp H d η y)⁻¹ x y| ≤ 1 / c :=
    accretive_inv_entry_abs_le hc hacc x y
  have hentry_eval : (tiltedOp H d η y)⁻¹ x y = Real.exp (η * d x y) * H⁻¹ x y := by
    rw [hinv_eq]
    unfold expWeightDiag expWeightDiagInv
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hdy]
    simp
  rw [hentry_eval, abs_mul, abs_of_pos (Real.exp_pos _)] at hentry
  calc |H⁻¹ x y|
      = Real.exp (-(η * d x y)) * (Real.exp (η * d x y) * |H⁻¹ x y|) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(η * d x y)) * (1 / c) :=
        mul_le_mul_of_nonneg_left hentry (le_of_lt (Real.exp_pos _))
    _ = _ := mul_comm _ _

/-- Finite real Combes–Thomas estimate with the exact quadratic-form shift.
The input may be nonsymmetric. Its symmetric hopping contributes at second
order in the tilt and its skew hopping contributes through `sinh`. -/
theorem combes_thomas_cosh_sinh_propagator_decay
    (H : Matrix ι ι ℝ) (d : ι → ι → ℝ) {c b η : ℝ} (hc : 0 < c) (hb : b < c)
    (hH : ∀ u : ι → ℝ, c * ∑ x, (u x) ^ 2 ≤ dotProduct u (H.mulVec u))
    (hd_self : ∀ x, d x x = 0)
    (hrow : ∀ z x, ∑ y, |tiltFormShift H (fun i => η * d i z) x y| ≤ b) :
    IsUnit H.det ∧
      ∀ x y, |H⁻¹ x y| ≤ (1 / (c - b)) * Real.exp (-(η * d x y)) := by
  have hunit := accretive_isUnit_det hc hH
  refine ⟨hunit, fun x y => inverse_entry_of_tilted_accretive H d η x y hunit
    (hd_self y) (sub_pos.mpr hb) ?_⟩
  intro u
  have htilt : ∀ i j, tiltedOp H d η y i j =
      Real.exp (η * d i y - η * d j y) * H i j := by
    intro i j
    rw [tiltedOp_apply, mul_sub]
  have hshift := weighted_quad_eq_cosh_sinh_shift H _ (fun i => η * d i y) u htilt
  have hform := abs_quadratic_le_of_symmetric_row_sum _ (tiltFormShift_symm _ _) (hrow y) u
  rw [← hshift, Matrix.sub_mulVec, dotProduct_sub] at hform
  linarith [(abs_le.mp hform).1, hH u]

/-- For symmetric hopping the skew term vanishes. An off-diagonal
`cosh (η * d x y) - 1` budget leaves coercivity `c - b` after tilting. -/
theorem combes_thomas_cosh_propagator_decay
    (H : Matrix ι ι ℝ) (d : ι → ι → ℝ) {c b η : ℝ} (hc : 0 < c) (hb : b < c)
    (hη : 0 ≤ η) (hH_symm : ∀ x y, H x y = H y x)
    (hH : ∀ u : ι → ℝ, c * ∑ x, (u x) ^ 2 ≤ dotProduct u (H.mulVec u))
    (hd_self : ∀ x, d x x = 0)
    (hd_tri : ∀ x y z, |d x z - d y z| ≤ d x y)
    (hhop : ∀ x, ∑ y ∈ Finset.univ.erase x, |H x y| * (Real.cosh (η * d x y) - 1) ≤ b) :
    IsUnit H.det ∧
      ∀ x y, |H⁻¹ x y| ≤ (1 / (c - b)) * Real.exp (-(η * d x y)) := by
  apply combes_thomas_cosh_sinh_propagator_decay H d hc hb hH hd_self
  intro z x
  have hentry (y : ι) :
      |tiltFormShift H (fun i => η * d i z) x y| =
        |H x y| * (Real.cosh (η * (d x z - d y z)) - 1) := by
    change |(Real.cosh (η * d x z - η * d y z) - 1) * ((H x y + H y x) / 2) +
      Real.sinh (η * d x z - η * d y z) * ((H x y - H y x) / 2)| = _
    rw [← hH_symm x y, sub_self, zero_div, mul_zero, add_zero, ← two_mul, mul_div_cancel_left₀
      _ (by norm_num : (2 : ℝ) ≠ 0), ← mul_sub, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)), mul_comm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hentry x]
  simp only [sub_self, mul_zero, Real.cosh_zero, zero_add]
  refine (Finset.sum_le_sum fun y _ => ?_).trans (hhop x)
  rw [hentry]
  have hd_nonneg : 0 ≤ d x y := (abs_nonneg _).trans (hd_tri x y z)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply sub_le_sub_right
  apply Real.cosh_le_cosh.mpr
  rw [abs_mul, abs_of_nonneg hη, abs_of_nonneg (mul_nonneg hη hd_nonneg)]
  exact mul_le_mul_of_nonneg_left (hd_tri x y z) hη

/-- **Unconditional Finite-Volume Combes–Thomas Exponential Propagator Decay
    (Uniform in `|Λ| = Fintype.card ι`):**
    For ANY finite index set `ι`, symmetric coercive operator `H` (`m₀ > 0`),
    symmetric distance `d`, and decay rate `η ≥ 0` satisfying the off-diagonal
    hopping bound `≤ m₀² / 2`:
    1. `H` is invertible (`IsUnit H.det`),
    2. For every `x, y : ι`:
       `|(H⁻¹) x y| ≤ (2 / m₀²) * Real.exp (-η * d x y)`,
       completely independent of `Fintype.card ι`. -/
theorem combes_thomas_propagator_decay
    (H : Matrix ι ι ℝ) (d : ι → ι → ℝ) {m₀ η : ℝ} (hm₀ : 0 < m₀) (hη : 0 ≤ η)
    (hH_symm : ∀ x y, H x y = H y x)
    (hH_coerc : ∀ u : ι → ℝ, m₀ ^ 2 * ∑ x, (u x) ^ 2 ≤ ∑ x, u x * (H.mulVec u) x)
    (hd_self : ∀ x, d x x = 0)
    (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, |d x z - d y z| ≤ d x y)
    (hhop : ∀ x, ∑ y ∈ Finset.univ.erase x, |H x y| * (Real.exp (η * d x y) - 1) ≤ m₀ ^ 2 / 2) :
    IsUnit H.det ∧
    ∀ x y : ι, |H⁻¹ x y| ≤ (2 / m₀ ^ 2) * Real.exp (-(η * d x y)) := by
  have hpos : 0 < m₀ ^ 2 := by positivity
  have hres := combes_thomas_cosh_sinh_propagator_decay H d hpos
    (show m₀ ^ 2 / 2 < m₀ ^ 2 by linarith) hH_coerc hd_self
    (fun z => tiltFormShift_linear_row_bound H d hη z hH_symm hd_symm hd_tri hhop)
  have hcoef : 1 / (m₀ ^ 2 - m₀ ^ 2 / 2) = 2 / m₀ ^ 2 := by ring
  rw [hcoef] at hres
  exact hres

#print axioms combes_thomas_cosh_sinh_propagator_decay
#print axioms combes_thomas_cosh_propagator_decay

private theorem hopping_row_bound_of_degree
    (H : Matrix ι ι ℝ) (g : ι → ι → ℝ) {J G : ℝ} {D : ℕ}
    (hJ : 0 ≤ J) (hG : 0 ≤ G)
    (hdeg : ∀ x, ((Finset.univ.erase x).filter fun y => H x y ≠ 0).card ≤ D)
    (hH : ∀ x y, y ≠ x → |H x y| ≤ J)
    (hg : ∀ x y, H x y ≠ 0 → 0 ≤ g x y ∧ g x y ≤ G) (x : ι) :
    ∑ y ∈ Finset.univ.erase x, |H x y| * g x y ≤ (D : ℝ) * J * G := by
  let S := (Finset.univ.erase x).filter fun y => H x y ≠ 0
  have hsum : ∑ y ∈ S, |H x y| * g x y = ∑ y ∈ Finset.univ.erase x, |H x y| * g x y := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : H x y = 0 <;> simp [hy]
  rw [← hsum]
  calc ∑ y ∈ S, |H x y| * g x y ≤ ∑ _y ∈ S, J * G := by
        refine Finset.sum_le_sum fun y hy => ?_
        obtain ⟨hyx, hyH⟩ := Finset.mem_filter.mp hy
        exact mul_le_mul (hH x y (Finset.ne_of_mem_erase hyx)) (hg x y hyH).2
          (hg x y hyH).1 hJ
    _ = (S.card : ℝ) * (J * G) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D : ℝ) * (J * G) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg x)) (mul_nonneg hJ hG)
    _ = _ := by ring

/-- **Finite-Range Degree/Hopping Corollary:**
    If every site `x` has at most `D` off-diagonal neighbors with `H x y ≠ 0`,
    all off-diagonal entries satisfy `|H x y| ≤ J` and range `d x y ≤ r_max`,
    and `(D : ℝ) * J * (exp(η * r_max) - 1) ≤ m₀² / 2`, then the Combes–Thomas
    hopping condition holds uniformly in `|Λ|`. -/
theorem combes_thomas_of_degree_hopping
    (H : Matrix ι ι ℝ) (d : ι → ι → ℝ) {m₀ η J r_max : ℝ} {D : ℕ}
    (hm₀ : 0 < m₀) (hη : 0 ≤ η) (hJ : 0 ≤ J) (hr : 0 ≤ r_max)
    (hH_symm : ∀ x y, H x y = H y x)
    (hH_coerc : ∀ u : ι → ℝ, m₀ ^ 2 * ∑ x, (u x) ^ 2 ≤ ∑ x, u x * (H.mulVec u) x)
    (hd_self : ∀ x, d x x = 0)
    (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, |d x z - d y z| ≤ d x y)
    (hdeg : ∀ x, ((Finset.univ.erase x).filter fun y => H x y ≠ 0).card ≤ D)
    (hJ_bd : ∀ x y, y ≠ x → |H x y| ≤ J)
    (hr_bd : ∀ x y, H x y ≠ 0 → d x y ≤ r_max)
    (hcond : (D : ℝ) * J * (Real.exp (η * r_max) - 1) ≤ m₀ ^ 2 / 2) :
    IsUnit H.det ∧
    ∀ x y : ι, |H⁻¹ x y| ≤ (2 / m₀ ^ 2) * Real.exp (-(η * d x y)) := by
  apply combes_thomas_propagator_decay H d hm₀ hη hH_symm hH_coerc hd_self hd_symm hd_tri
  intro x
  have hG : 0 ≤ Real.exp (η * r_max) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hη hr))
  refine (hopping_row_bound_of_degree H (fun i j => Real.exp (η * d i j) - 1)
    hJ hG hdeg hJ_bd (fun i j hij => ?_) x).trans hcond
  have hd_nn : 0 ≤ d i j := (abs_nonneg _).trans (hd_tri i j i)
  exact ⟨sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hη hd_nn)),
    sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hr_bd i j hij) hη)) _⟩

/-- Explicit positive Combes–Thomas decay rate `η₀ = log (49 / 48) > 0` for the
    4D gauge-fixed block-spin lattice operator (`m₀² = 1/4`, `D = 6`, `J = 1`, `r_max = 1`). -/
noncomputable def eta4DBlockSpin : ℝ := Real.log (49 / 48)

theorem eta4DBlockSpin_pos : 0 < eta4DBlockSpin := by
  unfold eta4DBlockSpin
  exact Real.log_pos (by norm_num)

/-- **Direct 4D Gauge-Fixed Block-Spin Lattice Instantiation (`m₀² = 1/4`, `D = 6`,
    `J = 1`, `r_max = 1`, `η₀ = log (49 / 48) > 0`):**
    For EVERY finite 4D gauge-fixed block-spin lattice operator `H` with
    hypercube coercivity `m₀² = 1/4` (from `SU24DHypercubeCoercivityAndCubicCancellationRG`)
    and nearest-neighbor hopping `(D = 6, J = 1, r_max = 1)`:
    `|(H⁻¹) x y| ≤ 8 * Real.exp (-eta4DBlockSpin * d x y)` uniformly in `|Λ|`. -/
theorem combes_thomas_4d_block_spin_decay
    (H : Matrix ι ι ℝ) (d : ι → ι → ℝ)
    (hH_symm : ∀ x y, H x y = H y x)
    (hH_coerc : ∀ u : ι → ℝ, (1 / 4 : ℝ) * ∑ x, (u x) ^ 2 ≤ ∑ x, u x * (H.mulVec u) x)
    (hd_self : ∀ x, d x x = 0)
    (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, |d x z - d y z| ≤ d x y)
    (hdeg : ∀ x, ((Finset.univ.erase x).filter fun y => H x y ≠ 0).card ≤ 6)
    (hJ_bd : ∀ x y, y ≠ x → |H x y| ≤ 1)
    (hr_bd : ∀ x y, H x y ≠ 0 → d x y ≤ 1) :
    IsUnit H.det ∧
    ∀ x y : ι, |H⁻¹ x y| ≤ 8 * Real.exp (-(eta4DBlockSpin * d x y)) := by
  have hm₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hη : 0 ≤ eta4DBlockSpin := le_of_lt eta4DBlockSpin_pos
  have hcoerc' : ∀ u : ι → ℝ, (1 / 2 : ℝ) ^ 2 * ∑ x, (u x) ^ 2 ≤ ∑ x, u x * (H.mulVec u) x := by
    intro u
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    exact hH_coerc u
  have hcond : ((6 : ℕ) : ℝ) * 1 * (Real.exp (eta4DBlockSpin * 1) - 1) ≤ (1 / 2 : ℝ) ^ 2 / 2 := by
    simp only [eta4DBlockSpin, mul_one, Real.exp_log (by norm_num : (0 : ℝ) < 49 / 48)]
    norm_num
  have hres := combes_thomas_of_degree_hopping H d hm₀ hη (by norm_num) (by norm_num)
    hH_symm hcoerc' hd_self hd_symm hd_tri hdeg hJ_bd hr_bd hcond
  have h8 : (2 : ℝ) / (1 / 2 : ℝ) ^ 2 = 8 := by norm_num
  rw [h8] at hres
  exact hres

/-- The cosh budget with the same abstract block-spin hypotheses as
`combes_thomas_4d_block_spin_decay` allows the larger rate `log (6 / 5)`.
This estimate uses the supplied matrix and hopping bounds. The degree
`D = 6` is a supplied hypothesis, not the 4D hypercubic lattice degree. -/
theorem combes_thomas_4d_block_spin_cosh_decay
    (H : Matrix ι ι ℝ) (d : ι → ι → ℝ)
    (hH_symm : ∀ x y, H x y = H y x)
    (hH_coerc : ∀ u : ι → ℝ, (1 / 4 : ℝ) * ∑ x, (u x) ^ 2 ≤ dotProduct u (H.mulVec u))
    (hd_self : ∀ x, d x x = 0)
    (hd_tri : ∀ x y z, |d x z - d y z| ≤ d x y)
    (hdeg : ∀ x, ((Finset.univ.erase x).filter fun y => H x y ≠ 0).card ≤ 6)
    (hJ_bd : ∀ x y, y ≠ x → |H x y| ≤ 1)
    (hr_bd : ∀ x y, H x y ≠ 0 → d x y ≤ 1) :
    IsUnit H.det ∧ ∀ x y, |H⁻¹ x y| ≤ (20 / 3) * Real.exp (-(Real.log (6 / 5) * d x y)) := by
  let η := Real.log (6 / 5)
  have hη : 0 ≤ η := (Real.log_pos (by norm_num : (1 : ℝ) < 6 / 5)).le
  have hcosh : Real.cosh η - 1 = 1 / 60 := by
    rw [Real.cosh_eq, Real.exp_neg]
    change (Real.exp (Real.log (6 / 5)) + (Real.exp (Real.log (6 / 5)))⁻¹) / 2 - 1 = _
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 6 / 5)]
    norm_num
  have hrow : ∀ x, ∑ y ∈ Finset.univ.erase x,
      |H x y| * (Real.cosh (η * d x y) - 1) ≤ 1 / 10 := by
    intro x
    have hbound := hopping_row_bound_of_degree H (fun i j => Real.cosh (η * d i j) - 1)
      (by norm_num) (show 0 ≤ (1 / 60 : ℝ) by norm_num) hdeg hJ_bd (fun i j hij => ?_) x
    · norm_num at hbound ⊢
      exact hbound
    · refine ⟨sub_nonneg.mpr (Real.one_le_cosh _), ?_⟩
      rw [← hcosh]
      apply sub_le_sub_right
      apply Real.cosh_le_cosh.mpr
      have hd_nn : 0 ≤ d i j := (abs_nonneg _).trans (hd_tri i j i)
      rw [abs_of_nonneg (mul_nonneg hη hd_nn), abs_of_nonneg hη]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hr_bd i j hij) hη
  have hres := combes_thomas_cosh_propagator_decay H d
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 10 : ℝ) < 1 / 4)
    hη hH_symm hH_coerc hd_self hd_tri hrow
  have hcoef : (1 : ℝ) / (1 / 4 - 1 / 10) = 20 / 3 := by norm_num
  rw [hcoef] at hres
  exact hres

#print axioms combes_thomas_4d_block_spin_cosh_decay

end CombesThomas

-- ============================================================================
-- Section 2: Constructive Multi-Variable Reflection-Invariant Gaussian Measure
--            on `Fin n → ℝ` & Direct 51D Hypercube Plug-In
-- ============================================================================

section ConstructiveGaussian

/-- 1D centered Gaussian probability density with precision `a > 0`:
    `ρ_a(x) = √(a / (2π)) * exp(-(a / 2) * x²)`. -/
noncomputable def gaussDensity1D (a : ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (a / (2 * Real.pi)) * Real.exp (-(a / 2) * x ^ 2)

lemma gaussDensity1D_nonneg (a : ℝ) (x : ℝ) : 0 ≤ gaussDensity1D a x :=
  mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (Real.exp_pos _))

lemma gaussDensity1D_neg (a : ℝ) (x : ℝ) : gaussDensity1D a (-x) = gaussDensity1D a x := by
  unfold gaussDensity1D; ring_nf

lemma continuous_gaussDensity1D (a : ℝ) : Continuous (gaussDensity1D a) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))

lemma integrable_gaussDensity1D {a : ℝ} (ha : 0 < a) :
    Integrable (gaussDensity1D a) volume :=
  (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul _

lemma integral_gaussDensity1D {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, gaussDensity1D a x = 1 := by
  unfold gaussDensity1D
  rw [integral_const_mul, integral_gaussian (a / 2)]
  rw [← Real.sqrt_mul (by positivity [Real.pi_pos])]
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have h1 : a / (2 * Real.pi) * (Real.pi / (a / 2)) = 1 := by
    field_simp [ha_ne, hpi_ne]
  rw [h1, Real.sqrt_one]

/-- Constructive 1D centered Gaussian probability measure on `ℝ` with precision `a > 0`. -/
noncomputable def gauss1D (a : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (gaussDensity1D a x)

theorem isProbabilityMeasure_gauss1D {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (gauss1D a) := by
  constructor
  unfold gauss1D
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussDensity1D ha)
    (Eventually.of_forall (gaussDensity1D_nonneg a))]
  rw [integral_gaussDensity1D ha, ENNReal.ofReal_one]

/-- Exact reflection invariance of the 1D centered Gaussian measure `gauss1D a`. -/
theorem gauss1D_map_neg (a : ℝ) :
    Measure.map (fun x : ℝ => -x) (gauss1D a) = gauss1D a := by
  ext s hs
  rw [Measure.map_apply continuous_neg.measurable hs]
  unfold gauss1D
  rw [withDensity_apply _ (continuous_neg.measurable hs), withDensity_apply _ hs]
  have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have h1 :
      ∫⁻ x in (fun x : ℝ => -x) ⁻¹' s, ENNReal.ofReal (gaussDensity1D a x) ∂volume =
      ∫⁻ x, (s.indicator (fun y => ENNReal.ofReal (gaussDensity1D a y))) (-x) ∂volume := by
    rw [← lintegral_indicator (continuous_neg.measurable hs)]
    refine lintegral_congr fun x => ?_
    by_cases hx : -x ∈ s
    · simp [Set.indicator, hx, gaussDensity1D_neg]
    · simp [Set.indicator, hx]
  rw [h1, hmp.lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding, lintegral_indicator hs]

/-- Constructive `n`-dimensional diagonal centered Gaussian probability measure
    on `Fin n → ℝ` with positive diagonal precisions `d : Fin n → ℝ`. -/
noncomputable def gaussProd {n : ℕ} (d : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => gauss1D (d i)

theorem isProbabilityMeasure_gaussProd {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    IsProbabilityMeasure (gaussProd d) := by
  haveI : ∀ i, IsProbabilityMeasure (gauss1D (d i)) := fun i =>
    isProbabilityMeasure_gauss1D (hd i)
  unfold gaussProd
  infer_instance

/-- Exact reflection invariance of `gaussProd d` on `Fin n → ℝ`. -/
theorem gaussProd_map_neg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    Measure.map (fun x : Fin n → ℝ => -x) (gaussProd d) = gaussProd d := by
  haveI : ∀ i, IsProbabilityMeasure (gauss1D (d i)) := fun i =>
    isProbabilityMeasure_gauss1D (hd i)
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply continuous_neg.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : Fin n → ℝ => -x) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => (fun y : ℝ => -y) ⁻¹' s i := by
    ext x; simp
  rw [hpre]
  unfold gaussProd
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hneg := gauss1D_map_neg (d i)
  rw [← Measure.map_apply continuous_neg.measurable (hs i), hneg]

/-- Constructive general centered multi-variable Gaussian probability measure on
    `Fin m → ℝ` obtained by linear pushforward `L.mulVec` of `gaussProd d`
    (with covariance `Σ = L D⁻¹ Lᵀ`). -/
noncomputable def gaussLin {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ) :
    Measure (Fin m → ℝ) :=
  Measure.map L.mulVec (gaussProd d)

lemma continuous_mulVec {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (L.mulVec : (Fin n → ℝ) → (Fin m → ℝ)) := by
  rw [continuous_pi_iff]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

theorem isProbabilityMeasure_gaussLin {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    IsProbabilityMeasure (gaussLin L d) := by
  haveI := isProbabilityMeasure_gaussProd hd
  exact Measure.isProbabilityMeasure_map (continuous_mulVec L).measurable.aemeasurable

/-- **Exact Reflection Invariance of ANY Centered Multi-Variable Gaussian Measure
    `gaussLin L d` on `Fin m → ℝ`:** -/
theorem gaussLin_map_neg {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℝ)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    Measure.map (fun x : Fin m → ℝ => -x) (gaussLin L d) = gaussLin L d := by
  unfold gaussLin
  rw [Measure.map_map continuous_neg.measurable (continuous_mulVec L).measurable]
  have hcomm : (fun x : Fin m → ℝ => -x) ∘ L.mulVec = L.mulVec ∘ (fun y : Fin n → ℝ => -y) := by
    ext y i
    simp [Matrix.mulVec_neg]
  rw [hcomm, ← Measure.map_map (continuous_mulVec L).measurable continuous_neg.measurable]
  rw [gaussProd_map_neg hd]

/-- Constructive 51-dimensional centered Gaussian probability measure on
    `Config4D := Fin 17 → Fin 3 → ℝ` built from the exact `LDLᵀ` factorization
    (`L_mat`, `D_vec`) of the 4D unit hypercube `{0,1}⁴` from
    `SU24DHypercubeCoercivityAndCubicCancellationRGBridge` (independent copies
    across the 3 `su(2)` color components, pushed forward by `L_mat` and
    `flip : (Fin 3 → Fin 17 → ℝ) → Config4D`). -/
noncomputable def L_mat_real : Matrix (Fin 17) (Fin 17) ℝ :=
  fun i j => (L_mat i j : ℝ)

noncomputable def D_vec_real : Fin 17 → ℝ :=
  fun k => (D_vec k : ℝ)

lemma D_vec_real_pos : ∀ k : Fin 17, 0 < D_vec_real k := fun k => by
  unfold D_vec_real
  exact_mod_cast D_vec_pos k

noncomputable def gaussLin51 : Measure Config4D :=
  Measure.map (fun f : Fin 3 → Fin 17 → ℝ => fun e c => f c e)
    (Measure.pi fun _ : Fin 3 => gaussLin L_mat_real D_vec_real)

lemma continuous_flip4D : Continuous (fun f : Fin 3 → Fin 17 → ℝ => (fun e c => f c e : Config4D)) := by
  rw [continuous_pi_iff]
  intro e
  rw [continuous_pi_iff]
  intro c
  exact (continuous_apply e).comp (continuous_apply c)

theorem isProbabilityMeasure_gaussLin51 : IsProbabilityMeasure gaussLin51 := by
  haveI : IsProbabilityMeasure (gaussLin L_mat_real D_vec_real) :=
    isProbabilityMeasure_gaussLin L_mat_real D_vec_real_pos
  haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin 3 => gaussLin L_mat_real D_vec_real) :=
    inferInstance
  exact Measure.isProbabilityMeasure_map continuous_flip4D.measurable.aemeasurable

theorem gaussLin51_map_neg :
    Measure.map (fun A : Config4D => -A) gaussLin51 = gaussLin51 := by
  haveI : IsProbabilityMeasure (gaussLin L_mat_real D_vec_real) :=
    isProbabilityMeasure_gaussLin L_mat_real D_vec_real_pos
  unfold gaussLin51
  rw [Measure.map_map continuous_neg.measurable continuous_flip4D.measurable]
  have hcomm :
      (fun A : Config4D => -A) ∘ (fun f : Fin 3 → Fin 17 → ℝ => fun e c => f c e) =
      (fun f : Fin 3 → Fin 17 → ℝ => fun e c => f c e) ∘ (fun f : Fin 3 → Fin 17 → ℝ => -f) := by
    ext f e c; rfl
  rw [hcomm, ← Measure.map_map continuous_flip4D.measurable continuous_neg.measurable]
  congr 1
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply continuous_neg.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (fun f : Fin 3 → Fin 17 → ℝ => -f) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun c => (fun v : Fin 17 → ℝ => -v) ⁻¹' s c := by
    ext f; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← Measure.map_apply continuous_neg.measurable (hs c),
    gaussLin_map_neg L_mat_real D_vec_real_pos]

/-- **Direct Plug-In Discharging the Abstract `γ` / `hγ_sym` Hypotheses of
    `SU24DHypercubeCoercivityAndCubicCancellationRGBridge`:**
    Instantiates `su2_4d_hypercube_cubic_cancelled_eff_action_bound` directly on
    the explicitly constructed 51-dimensional Gaussian measure `gaussLin51`. -/
theorem su2_4d_hypercube_cubic_cancelled_eff_action_bound_on_gaussLin51
    {g M : ℝ} (hg : 0 < g) (hM : 0 ≤ M) (hgM : g * M ≤ 1 / 4)
    (hP3_meas : Measurable (smallFieldCut4D M (hypercubeOddPert g)))
    (hP4_meas : Measurable (smallFieldCut4D M (hypercubeEvenPert g))) :
    |-Real.log (∫ A : Config4D,
        Real.exp (-smallFieldCut4D M (hypercubeOddPert g) A -
                  smallFieldCut4D M (hypercubeEvenPert g) A) ∂gaussLin51)|
      ≤ hypercube4DEffConst M * (g ^ 2) ^ 2 := by
  haveI : IsProbabilityMeasure gaussLin51 := isProbabilityMeasure_gaussLin51
  exact su2_4d_hypercube_cubic_cancelled_eff_action_bound
    gaussLin51 gaussLin51_map_neg hg hM hgM hP3_meas hP4_meas

end ConstructiveGaussian

-- ============================================================================
-- Section 3: Exact Multi-Variable Matrix Schur Complement & 1-Loop
--            Log-Determinant Perturbation Bound
-- ============================================================================

section SchurComplementAndLogDet

/-- **Exact Multi-Variable Quadratic Completion (Matrix Schur Complement):**
    For any matrices `A : Matrix m m ℝ`, `B : Matrix m n ℝ`, symmetric invertible
    `C : Matrix n n ℝ` (`Cᵀ = C`, `IsUnit C.det`), and Schur complement
    `S := A - B * C⁻¹ * Bᵀ`:
    `xᵀ A x + 2 xᵀ B y + yᵀ C y = xᵀ S x + (y + C⁻¹ Bᵀ x)ᵀ C (y + C⁻¹ Bᵀ x)`. -/
theorem matrix_schur_quadratic_completion
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ)
    (hC_symm : Cᵀ = C) (hC_unit : IsUnit C.det)
    (x : m → ℝ) (y : n → ℝ) :
    dotProduct x (A.mulVec x) + 2 * dotProduct x (B.mulVec y) + dotProduct y (C.mulVec y) =
      dotProduct x ((A - B * C⁻¹ * Bᵀ).mulVec x) +
      dotProduct (y + (C⁻¹ * Bᵀ).mulVec x) (C.mulVec (y + (C⁻¹ * Bᵀ).mulVec x)) := by
  set w : n → ℝ := (C⁻¹ * Bᵀ).mulVec x with hw_def
  have hCw : C.mulVec w = Bᵀ.mulVec x := by
    rw [hw_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv C hC_unit, Matrix.one_mul]
  have hyCw : dotProduct y (C.mulVec w) = dotProduct x (B.mulVec y) := by
    rw [hCw, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hwCy : dotProduct w (C.mulVec y) = dotProduct x (B.mulVec y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hC_symm, hCw,
      dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hwCw : dotProduct w (C.mulVec w) = dotProduct x ((B * C⁻¹ * Bᵀ).mulVec x) := by
    rw [hCw, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
      hw_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hsub :
      dotProduct x ((A - B * C⁻¹ * Bᵀ).mulVec x) =
        dotProduct x (A.mulVec x) - dotProduct x ((B * C⁻¹ * Bᵀ).mulVec x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  have hexp :
      dotProduct (y + w) (C.mulVec (y + w)) =
        dotProduct y (C.mulVec y) + dotProduct y (C.mulVec w) +
        dotProduct w (C.mulVec y) + dotProduct w (C.mulVec w) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    ring
  rw [hsub, hexp, hyCw, hwCy, hwCw]
  ring

/-- The error of a trial interior solve in the coarse quadratic form lies between
zero and the squared residual divided by any certified interior coercivity bound. -/
theorem matrix_schur_trial_energy_bounds
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ)
    (hC_symm : Cᵀ = C) {c : ℝ} (hc : 0 < c)
    (hC : ∀ u : n → ℝ, c * ∑ i, (u i) ^ 2 ≤ dotProduct u (C.mulVec u))
    (x : m → ℝ) (y : n → ℝ) :
    let e := dotProduct x (A.mulVec x) + 2 * dotProduct x (B.mulVec y) +
      dotProduct y (C.mulVec y) - dotProduct x ((A - B * C⁻¹ * Bᵀ).mulVec x)
    let r := C.mulVec y + Bᵀ.mulVec x
    0 ≤ e ∧ e ≤ (∑ i, (r i) ^ 2) / c := by
  dsimp only
  have hacc : ∀ u : n → ℝ, c * ∑ i, (u i) ^ 2 ≤ ∑ i, u i * (C.mulVec u) i := hC
  have hunit := accretive_isUnit_det hc hacc
  rw [matrix_schur_quadratic_completion A B C hC_symm hunit, add_sub_cancel_left]
  let t := y + (C⁻¹ * Bᵀ).mulVec x
  change 0 ≤ dotProduct t (C.mulVec t) ∧
    dotProduct t (C.mulVec t) ≤ (∑ i, ((C.mulVec y + Bᵀ.mulVec x) i) ^ 2) / c
  have hr : C.mulVec t = C.mulVec y + Bᵀ.mulVec x := by
    rw [show t = y + (C⁻¹ * Bᵀ).mulVec x from rfl, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv C hunit, Matrix.one_mul]
  rw [← hr]
  refine ⟨le_trans (by positivity) (hC t), (le_div_iff₀ hc).2 ?_⟩
  have hs : 0 ≤ ∑ i : n, ((C.mulVec t) i - c * t i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexpand : (∑ i : n, ((C.mulVec t) i - c * t i) ^ 2) =
      (∑ i, ((C.mulVec t) i) ^ 2) - 2 * c * dotProduct t (C.mulVec t) +
        c ^ 2 * ∑ i, (t i) ^ 2 := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexpand] at hs
  nlinarith [mul_le_mul_of_nonneg_left (hC t) hc.le]

/-- **Exact Block-Matrix Determinant Factorization (`det M = det C * det S`):** -/
theorem matrix_block_det_schur
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ)
    (hC_unit : IsUnit C.det) :
    (Matrix.fromBlocks A B Bᵀ C).det = C.det * (A - B * C⁻¹ * Bᵀ).det := by
  letI : Invertible C := Matrix.invertibleOfIsUnitDet C hC_unit
  simpa [Matrix.invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₂₂ A B Bᵀ C

/-- **Exact 1-Loop Log-Determinant Shift under Block Schur Complement:**
    `(1/2) log det M = (1/2) log det C + (1/2) log det (A - B C⁻¹ Bᵀ)`
    whenever `det C > 0` and `det (A - B C⁻¹ Bᵀ) > 0`. -/
theorem matrix_block_half_log_det_schur
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ)
    (hC_pos : 0 < C.det) (hS_pos : 0 < (A - B * C⁻¹ * Bᵀ).det) :
    (1 / 2 : ℝ) * Real.log (Matrix.fromBlocks A B Bᵀ C).det =
      (1 / 2 : ℝ) * Real.log C.det + (1 / 2 : ℝ) * Real.log (A - B * C⁻¹ * Bᵀ).det := by
  have hC_unit : IsUnit C.det := isUnit_iff_ne_zero.mpr (ne_of_gt hC_pos)
  rw [matrix_block_det_schur A B C hC_unit,
    Real.log_mul (ne_of_gt hC_pos) (ne_of_gt hS_pos)]
  ring

/-- **Sharp Scalar 1-Loop Log-Perturbation Bound:**
    For every `t : ℝ` with `|t| ≤ 1 / 2`, `|Real.log (1 + t) - t| ≤ t ^ 2`. -/
theorem abs_log_one_add_sub_le_sq {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - t| ≤ t ^ 2 := by
  have ht_lo : -(1 / 2 : ℝ) ≤ t := (abs_le.mp ht).1
  have hpos : 0 < 1 + t := by linarith
  have hupper : Real.log (1 + t) - t ≤ 0 := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  -- Prove `0 ≤ Real.log (1 + t) - t + t^2` via monotonicity on `[0, ∞)` and antitonicity on `[-1/2, 0]`.
  set f : ℝ → ℝ := fun x => Real.log (1 + x) - x + x ^ 2
  have hderiv : ∀ x : ℝ, -(1 / 2 : ℝ) ≤ x →
      HasDerivAt f (x * (1 + 2 * x) / (1 + x)) x := by
    intro x hx
    have hx_ne : 1 + x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      simpa using hlin.log hx_ne
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hsum := (h1.sub (hasDerivAt_id x)).add h2
    have hval : 1 / (1 + x) - 1 + 2 * x = x * (1 + 2 * x) / (1 + x) := by
      field_simp [hx_ne]
      ring
    rw [← hval]
    exact hsum
  have hlower : 0 ≤ f t := by
    rcases le_total 0 t with h0t | ht0
    · have hmono : MonotoneOn f (Ici (0 : ℝ)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun x hx => (hderiv x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
        · exact fun x hx => (hderiv x (by linarith [Set.mem_Ici.mp (interior_subset hx)])).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          rw [(hderiv x (by linarith)).deriv]
          exact div_nonneg (mul_nonneg hx0 (by linarith)) (by linarith)
      have hf0 : f 0 = 0 := by simp [f]
      rw [← hf0]
      exact hmono Set.self_mem_Ici h0t h0t
    · have hanti : AntitoneOn f (Icc (-(1 / 2 : ℝ)) 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt
        · exact fun x hx => (hderiv x (interior_subset hx).1).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : -(1 / 2 : ℝ) < x ∧ x < 0 := by simpa [interior_Icc] using hx
          rw [(hderiv x (le_of_lt hx'.1)).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hx'.2) (by linarith)) (by linarith)
      have hf0 : f 0 = 0 := by simp [f]
      rw [← hf0]
      exact hanti ⟨ht_lo, ht0⟩ ⟨by norm_num, le_refl 0⟩ ht0
  rw [abs_le]
  constructor
  · dsimp only [f] at hlower; linarith
  · linarith [sq_nonneg t]

/-- **Exact 1-Loop Log-Determinant Perturbation Bound for Symmetric Matrices:**
    For any real symmetric matrix `Δ : Matrix (Fin n) (Fin n) ℝ` (`hΔ : Δ.IsHermitian`)
    whose eigenvalues `λ_i := hΔ.eigenvalues i` satisfy `∀ i, |λ_i| ≤ 1 / 2`:
    1. `(1 + Δ).det = ∏ i, (1 + λ_i) > 0`,
    2. `|Real.log (1 + Δ).det - Matrix.trace Δ| ≤ ∑ i, (λ_i) ^ 2 = Matrix.trace (Δ * Δ)`. -/
theorem one_loop_log_det_perturbation_bound {n : ℕ}
    {Δ : Matrix (Fin n) (Fin n) ℝ} (hΔ : Δ.IsHermitian)
    (heig : ∀ i : Fin n, |hΔ.eigenvalues i| ≤ 1 / 2) :
    0 < (1 + Δ).det ∧
    |Real.log (1 + Δ).det - Matrix.trace Δ| ≤ ∑ i : Fin n, (hΔ.eigenvalues i) ^ 2 ∧
    ∑ i : Fin n, (hΔ.eigenvalues i) ^ 2 = Matrix.trace (Δ * Δ) := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hΔ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul_star : U * star U = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hΔ.eigenvectorUnitary.prop
  have hstar_mul_U : star U * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hΔ.eigenvectorUnitary.prop
  have hspec : Δ = U * Matrix.diagonal hΔ.eigenvalues * star U := by
    have h := hΔ.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using h
  have h1add : 1 + Δ = U * Matrix.diagonal (fun i => 1 + hΔ.eigenvalues i) * star U := by
    calc 1 + Δ
        = U * 1 * star U + U * Matrix.diagonal hΔ.eigenvalues * star U := by
          rw [Matrix.mul_one, hU_mul_star, ← hspec]
      _ = U * (1 + Matrix.diagonal hΔ.eigenvalues) * star U := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal (fun i => 1 + hΔ.eigenvalues i) * star U := by
          congr 2
          rw [← Matrix.diagonal_one, ← Matrix.diagonal_add]
  have hdet_U : U.det * (star U).det = 1 := by
    rw [← Matrix.det_mul, hU_mul_star, Matrix.det_one]
  have hdet_eq : (1 + Δ).det = ∏ i : Fin n, (1 + hΔ.eigenvalues i) := by
    rw [h1add, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc U.det * (∏ i, (1 + hΔ.eigenvalues i)) * (star U).det
        = (U.det * (star U).det) * ∏ i, (1 + hΔ.eigenvalues i) := by ring
      _ = ∏ i, (1 + hΔ.eigenvalues i) := by rw [hdet_U, one_mul]
  have hfac_pos : ∀ i : Fin n, 0 < 1 + hΔ.eigenvalues i := fun i => by
    linarith [(abs_le.mp (heig i)).1]
  have hdet_pos : 0 < (1 + Δ).det := by
    rw [hdet_eq]
    exact Finset.prod_pos fun i _ => hfac_pos i
  have htr_eq : Matrix.trace Δ = ∑ i : Fin n, hΔ.eigenvalues i := by
    calc Matrix.trace Δ
        = Matrix.trace (U * Matrix.diagonal hΔ.eigenvalues * star U) := by rw [← hspec]
      _ = Matrix.trace (star U * U * Matrix.diagonal hΔ.eigenvalues) := by
          rw [Matrix.trace_mul_cycle]
      _ = ∑ i : Fin n, hΔ.eigenvalues i := by
          rw [hstar_mul_U, Matrix.one_mul, Matrix.trace_diagonal]
  have htr_sq : ∑ i : Fin n, (hΔ.eigenvalues i) ^ 2 = Matrix.trace (Δ * Δ) := by
    have hΔ2 : Δ * Δ = U * Matrix.diagonal (fun i => (hΔ.eigenvalues i) ^ 2) * star U := by
      calc Δ * Δ
          = (U * Matrix.diagonal hΔ.eigenvalues * star U) *
              (U * Matrix.diagonal hΔ.eigenvalues * star U) := by rw [← hspec]
        _ = U * Matrix.diagonal hΔ.eigenvalues * (star U * U) *
              Matrix.diagonal hΔ.eigenvalues * star U := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal hΔ.eigenvalues * Matrix.diagonal hΔ.eigenvalues) * star U := by
              rw [hstar_mul_U, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (hΔ.eigenvalues i) ^ 2) * star U := by
              rw [Matrix.diagonal_mul_diagonal]
              simp only [← sq]
    calc ∑ i : Fin n, (hΔ.eigenvalues i) ^ 2
        = Matrix.trace (star U * U * Matrix.diagonal (fun i => (hΔ.eigenvalues i) ^ 2)) := by
          rw [hstar_mul_U, Matrix.one_mul, Matrix.trace_diagonal]
      _ = Matrix.trace (U * Matrix.diagonal (fun i => (hΔ.eigenvalues i) ^ 2) * star U) := by
          rw [← Matrix.trace_mul_cycle]
      _ = Matrix.trace (Δ * Δ) := by rw [← hΔ2]
  refine ⟨hdet_pos, ?_, htr_sq⟩
  have hlog_eq : Real.log (1 + Δ).det = ∑ i : Fin n, Real.log (1 + hΔ.eigenvalues i) := by
    rw [hdet_eq, Real.log_prod fun i _ => ne_of_gt (hfac_pos i)]
  rw [hlog_eq, htr_eq, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin n, (Real.log (1 + hΔ.eigenvalues i) - hΔ.eigenvalues i)|
      ≤ ∑ i : Fin n, |Real.log (1 + hΔ.eigenvalues i) - hΔ.eigenvalues i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, (hΔ.eigenvalues i) ^ 2 :=
        Finset.sum_le_sum fun i _ => abs_log_one_add_sub_le_sq (heig i)

end SchurComplementAndLogDet

-- ============================================================================
-- Section 4: Axiom Audit
-- ============================================================================

#print axioms combes_thomas_tilted_accretive
#print axioms combes_thomas_propagator_decay
#print axioms combes_thomas_of_degree_hopping
#print axioms combes_thomas_4d_block_spin_decay
#print axioms isProbabilityMeasure_gauss1D
#print axioms gauss1D_map_neg
#print axioms isProbabilityMeasure_gaussProd
#print axioms gaussProd_map_neg
#print axioms isProbabilityMeasure_gaussLin
#print axioms gaussLin_map_neg
#print axioms isProbabilityMeasure_gaussLin51
#print axioms gaussLin51_map_neg
#print axioms su2_4d_hypercube_cubic_cancelled_eff_action_bound_on_gaussLin51
#print axioms matrix_schur_quadratic_completion
#print axioms matrix_schur_trial_energy_bounds
#print axioms matrix_block_det_schur
#print axioms matrix_block_half_log_det_schur
#print axioms abs_log_one_add_sub_le_sq
#print axioms one_loop_log_det_perturbation_bound

end MathIR.YM.BalabanCombesThomasPropagatorAndSchurDet
