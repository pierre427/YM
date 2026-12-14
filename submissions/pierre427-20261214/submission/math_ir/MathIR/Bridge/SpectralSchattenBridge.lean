/-
  MathIR/Bridge/SpectralSchattenBridge.lean
  -----------------------------------------
  Phase 6 Reverse-Lifting & Real Spectral Theorem Bridge:
  Connects Mathlib's real symmetric spectral theorem (`Matrix.IsHermitian`) to
  Schatten-2 spectral variance rigidity, positive-semidefinite eigenvalue
  positivity, the trace-determinant AM-GM inequality, and `MathIR.Core.Schema`'s
  executable `checkLDLCert` certificate checker.

  Main theorems (all kernel-checked, zero `sorry`, zero custom axioms):
    1. `hermitian_trace_eq_sum_eigenvalues`:
       `Matrix.trace A = ∑ i, hA.eigenvalues i`
    2. `hermitian_trace_sq_eq_sum_sq_eigenvalues`:
       `Matrix.trace (A * A) = ∑ i, (hA.eigenvalues i) ^ 2`
    3. `spectral_schatten2_variance_identity`:
       `(n : ℝ) * Matrix.trace (A * A) - (Matrix.trace A) ^ 2 =
         (1 / 2 : ℝ) * ∑ i, ∑ j, (hA.eigenvalues i - hA.eigenvalues j) ^ 2`
    4. `spectral_schatten2_variance_nonneg`:
       `(Matrix.trace A) ^ 2 ≤ (n : ℝ) * Matrix.trace (A * A)`
    5. `spectral_schatten2_equality_iff_const_eigenvalues`:
       `(Matrix.trace A) ^ 2 = (n : ℝ) * Matrix.trace (A * A) ↔
         ∀ i j, hA.eigenvalues i = hA.eigenvalues j`
    6. `hermitian_psd_iff_eigenvalues_nonneg`:
       `(∀ x : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, x i * A i j * x j) ↔
         ∀ i : Fin n, 0 ≤ hA.eigenvalues i`
    7. `checkLDLCert_isHermitian` & `checkLDLCert_eigenvalues_nonneg`:
       every `RatMat` accepted by `checkLDLCert` is real symmetric and has
       nonnegative real eigenvalues.
    8. `hermitian_psd_det_le_trace_div_pow` & `checkLDLCert_det_le_trace_div_pow`:
       for real symmetric PSD `A` with `n > 0`, `Matrix.det A ≤ (Matrix.trace A / n) ^ n`.
-/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.Core.Schema
import MathIR.Bridge.MatrixPSDBridge

open scoped BigOperators Matrix
open MathIR.Core
open MathIR.Bridge.MatrixPSD

namespace MathIR.Bridge.SpectralSchatten

-- ============================================================================
-- 1. Real Symmetric Spectral Trace & Schatten-2 Identities
-- ============================================================================

/-- Trace of a real symmetric matrix equals the sum of its real eigenvalues. -/
theorem hermitian_trace_eq_sum_eigenvalues {n : Nat}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Matrix.trace A = ∑ i : Fin n, hA.eigenvalues i := by
  simpa using hA.trace_eq_sum_eigenvalues

/-- Frobenius / Schatten-2 identity: for any real symmetric matrix `A`,
    `Tr(A^2) = ∑_i λ_i(A)^2`. -/
theorem hermitian_trace_sq_eq_sum_sq_eigenvalues {n : Nat}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Matrix.trace (A * A) = ∑ i : Fin n, (hA.eigenvalues i) ^ 2 := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hA.eigenvalues
  have hspec : A = U * D * star U := by
    have h := hA.spectral_theorem
    simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def] using h
  have hU_mul : star U * U = 1 := by
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAsq : A * A = U * (D * D) * star U := by
    rw [hspec]
    calc
      U * D * star U * (U * D * star U)
          = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * D * 1 * D * star U := by rw [hU_mul]
      _ = U * (D * D) * star U := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hAsq, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]

-- ============================================================================
-- 2. Real Spectral Variance & Degeneracy Rigidity Theorem
-- ============================================================================

/-- Exact spectral variance identity:
    `n * Tr(A^2) - (Tr A)^2 = (1/2) * ∑_i ∑_j (λ_i - λ_j)^2`. -/
theorem spectral_schatten2_variance_identity {n : Nat}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (n : ℝ) * Matrix.trace (A * A) - (Matrix.trace A) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (hA.eigenvalues i - hA.eigenvalues j) ^ 2 := by
  have hlag := real_finset_lagrange_cauchy (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) hA.eigenvalues
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_mul] at hlag
  rw [hermitian_trace_eq_sum_eigenvalues hA, hermitian_trace_sq_eq_sum_sq_eigenvalues hA]
  linarith

/-- Spectral Cauchy–Schwarz / Schatten-2 lower bound:
    `(Tr A)^2 ≤ n * Tr(A^2)` for every real symmetric `n × n` matrix `A`. -/
theorem spectral_schatten2_variance_nonneg {n : Nat}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (Matrix.trace A) ^ 2 ≤ (n : ℝ) * Matrix.trace (A * A) := by
  have hid := spectral_schatten2_variance_identity hA
  have hsum_nonneg :
      (0 : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, (hA.eigenvalues i - hA.eigenvalues j) ^ 2 := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-- Spectral degeneracy rigidity: equality `(Tr A)^2 = n * Tr(A^2)` holds if and
    only if all eigenvalues of `A` are equal. -/
theorem spectral_schatten2_equality_iff_const_eigenvalues {n : Nat}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (Matrix.trace A) ^ 2 = (n : ℝ) * Matrix.trace (A * A) ↔
      ∀ i j : Fin n, hA.eigenvalues i = hA.eigenvalues j := by
  have hid := spectral_schatten2_variance_identity hA
  constructor
  · intro heq
    have hsum_zero :
        ∑ i : Fin n, ∑ j : Fin n, (hA.eigenvalues i - hA.eigenvalues j) ^ 2 = 0 := by
      linarith
    have hi_zero :
        ∀ i ∈ (Finset.univ : Finset (Fin n)),
          ∑ j : Fin n, (hA.eigenvalues i - hA.eigenvalues j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg _)).mp hsum_zero
    intro i j
    have hj_zero :
        (hA.eigenvalues i - hA.eigenvalues j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp
        (hi_zero i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hdiff : hA.eigenvalues i - hA.eigenvalues j = 0 := sq_eq_zero_iff.mp hj_zero
    linarith
  · intro hconst
    have hsum_zero :
        ∑ i : Fin n, ∑ j : Fin n, (hA.eigenvalues i - hA.eigenvalues j) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [hconst i j, sub_self]
      norm_num
    linarith

-- ============================================================================
-- 3. Rayleigh–Ritz / Eigenvalue Positivity Bridge to `MathIR.Core.Schema`
-- ============================================================================

private lemma dotProduct_mulVec_eq_double_sum {n : Nat}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    star x ⬝ᵥ A.mulVec x = ∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Rayleigh–Ritz positivity equivalence: a real symmetric matrix `A` has
    nonnegative quadratic form `xᵀ A x ≥ 0` for all `x ∈ ℝⁿ` if and only if
    all of its real eigenvalues are nonnegative. -/
theorem hermitian_psd_iff_eigenvalues_nonneg {n : Nat}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (∀ x : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j) ↔
      ∀ i : Fin n, 0 ≤ hA.eigenvalues i := by
  have h1 : A.PosSemidef ↔ ∀ i : Fin n, 0 ≤ hA.eigenvalues i := by
    simpa [Pi.le_def] using hA.posSemidef_iff_eigenvalues_nonneg
  rw [← h1, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hquad
    refine ⟨hA, fun x => ?_⟩
    rw [dotProduct_mulVec_eq_double_sum]
    exact hquad x
  · intro hpsd x
    rw [← dotProduct_mulVec_eq_double_sum]
    exact hpsd.2 x

/-- Any rational matrix `A` accepted by the executable integer checker
    `checkLDLCert` is automatically real symmetric (`(interpR A).IsHermitian`). -/
theorem checkLDLCert_isHermitian {n : Nat} (A : RatMat n n) (cert : LDLCert n)
    (hok : checkLDLCert A cert = true) :
    (interpR A).IsHermitian := by
  unfold checkLDLCert at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at hok
  rcases hok with ⟨_, hEq⟩
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, interpR]
  have hij := hEq i j
  have hji := hEq j i
  rw [finSumInt_eq_finset_sum] at hij hji
  have hsum_symm :
      (∑ k : Fin n, cert.L j k * cert.D k * cert.L i k) =
        ∑ k : Fin n, cert.L i k * cert.D k * cert.L j k := by
    refine Finset.sum_congr rfl fun k _ => by ring
  have hscaled : (cert.scale : Int) * A.entries j i = (cert.scale : Int) * A.entries i j := by
    rw [hji, hsum_symm, ← hij]
  have hsc_ne : (cert.scale : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt cert.scale_pos)
  have hentry : A.entries j i = A.entries i j := mul_left_cancel₀ hsc_ne hscaled
  rw [hentry]

/-- **Phase 6 Bridge Theorem (`checkLDLCert_eigenvalues_nonneg`):**
    If the executable integer checker `checkLDLCert A cert = true` accepts a
    certificate for `A : RatMat n n` and `hA : (interpR A).IsHermitian`, then
    every real eigenvalue of `interpR A` is nonnegative. -/
theorem checkLDLCert_eigenvalues_nonneg {n : Nat} (A : RatMat n n) (cert : LDLCert n)
    (hok : checkLDLCert A cert = true) (hA : (interpR A).IsHermitian) :
    ∀ i : Fin n, 0 ≤ hA.eigenvalues i := by
  rw [← hermitian_psd_iff_eigenvalues_nonneg hA]
  exact checkLDLCert_sound_real_psd A cert hok

-- ============================================================================
-- 4. Positive-Semidefinite Trace–Determinant AM-GM Inequality
-- ============================================================================

/-- Trace–determinant AM-GM inequality for real symmetric positive-semidefinite
    matrices: if `n > 0` and all eigenvalues of `A` are nonnegative, then
    `det A ≤ (Tr A / n)^n`. -/
theorem hermitian_psd_det_le_trace_div_pow {n : Nat} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hnonneg : ∀ i : Fin n, 0 ≤ hA.eigenvalues i) :
    Matrix.det A ≤ (Matrix.trace A / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
    intro _ _
    positivity
  have hw' : ∑ _i ∈ (Finset.univ : Finset (Fin n)), ((1 : ℝ) / (n : ℝ)) = 1 := by
    simp [hn_ne]
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ hA.eigenvalues i := fun i _ => hnonneg i
  have hamgm := Real.geom_mean_le_arith_mean_weighted
    (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ) / (n : ℝ)) hA.eigenvalues hw hw' hz
  have hrhs :
      ∑ i : Fin n, ((1 : ℝ) / (n : ℝ)) * hA.eigenvalues i = Matrix.trace A / (n : ℝ) := by
    rw [← Finset.mul_sum, hermitian_trace_eq_sum_eigenvalues hA]
    ring
  rw [hrhs] at hamgm
  have hlhs_nonneg :
      (0 : ℝ) ≤ ∏ i : Fin n, hA.eigenvalues i ^ ((1 : ℝ) / (n : ℝ)) := by
    refine Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hnonneg i) _
  have hpow :
      (∏ i : Fin n, hA.eigenvalues i ^ ((1 : ℝ) / (n : ℝ))) ^ n ≤
        (Matrix.trace A / (n : ℝ)) ^ n :=
    pow_le_pow_left₀ hlhs_nonneg hamgm n
  have hlhs_eq :
      (∏ i : Fin n, hA.eigenvalues i ^ ((1 : ℝ) / (n : ℝ))) ^ n = Matrix.det A := by
    rw [← Finset.prod_pow]
    have hprod :
        ∏ i : Fin n, (hA.eigenvalues i ^ ((1 : ℝ) / (n : ℝ))) ^ n =
          ∏ i : Fin n, hA.eigenvalues i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hnonneg i)]
      have hmul : ((1 : ℝ) / (n : ℝ)) * (n : ℝ) = 1 := by field_simp [hn_ne]
      rw [hmul, Real.rpow_one]
    rw [hprod]
    simpa using hA.det_eq_prod_eigenvalues.symm
  rwa [hlhs_eq] at hpow

/-- Certificate-driven trace–determinant AM-GM inequality: any `RatMat n n`
    (`n > 0`) accepted by `checkLDLCert` satisfies
    `det (interpR A) ≤ (Tr (interpR A) / n)^n`. -/
theorem checkLDLCert_det_le_trace_div_pow {n : Nat} (hn : 0 < n)
    (A : RatMat n n) (cert : LDLCert n) (hok : checkLDLCert A cert = true) :
    Matrix.det (interpR A) ≤ (Matrix.trace (interpR A) / (n : ℝ)) ^ n := by
  have hA := checkLDLCert_isHermitian A cert hok
  have hnonneg := checkLDLCert_eigenvalues_nonneg A cert hok hA
  exact hermitian_psd_det_le_trace_div_pow hn hA hnonneg

end MathIR.Bridge.SpectralSchatten
