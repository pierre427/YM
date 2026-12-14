/-
  MathIR/Bridge/MatrixPSDBridge.lean
  ----------------------------------
  Phase 4 Pilot A & Phase 6 Reverse Lifting:
  Finite-dimensional rational matrices (`MathIR.Core.RatMat`) lowered/lifted to
  Mathlib `Matrix (Fin m) (Fin n) ℚ` and `Matrix (Fin m) (Fin n) ℝ`, with:
    1. Exact interpretation homomorphisms (`interpR_add`, `interpR_mul`,
       `interpR_transpose`, `interpR_trace`).
    2. Real PSD certificate soundness (`checkLDLCert_sound_real_psd`): any matrix
       and permuted/singular `LDLCert` accepted by `checkLDLCert` satisfies
       `∀ x : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, x i * interpR A i j * x j`.
    3. Non-normal negative control (`nonnormal_spectral_radius_vs_norm_counterexample`):
       nilpotent `[[0, 2], [0, 0]]` has `A^2 = 0` yet `‖A e₂‖² = 4 > 1 = ‖e₂‖²`.
    4. Phase 6 Reverse Lifting: lifts integer Lagrange–Cauchy to general finite
       real sums (`real_finset_lagrange_cauchy`) and recovers the integer specialization.
-/

import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.Core.Schema

open scoped BigOperators Matrix
open MathIR.Core

namespace MathIR.Bridge.MatrixPSD

/-- Interpret `RatMat m n` into Mathlib `Matrix (Fin m) (Fin n) ℚ`. -/
def interpQ {m n : Nat} (A : RatMat m n) : Matrix (Fin m) (Fin n) ℚ :=
  fun i j => (A.entries i j : ℚ) / (A.den : ℚ)

/-- Interpret `RatMat m n` into Mathlib `Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def interpR {m n : Nat} (A : RatMat m n) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (A.entries i j : ℝ) / (A.den : ℝ)

lemma foldl_add_eq_sum {α : Type} (l : List α) (f : α → Int) (init : Int) :
    (l.map f).foldl (· + ·) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.foldl_cons, List.sum_cons, ih]
    ring

lemma finSumInt_eq_finset_sum {n : Nat} (f : Fin n → Int) :
    finSumInt f = ∑ i : Fin n, f i := by
  unfold finSumInt
  rw [foldl_add_eq_sum, zero_add]
  simp [Fin.sum_univ_def]

lemma ratMat_den_pos_R {m n : Nat} (A : RatMat m n) : (0 : ℝ) < (A.den : ℝ) := by
  exact_mod_cast A.den_pos

lemma ratMat_den_ne_zero_R {m n : Nat} (A : RatMat m n) : (A.den : ℝ) ≠ 0 :=
  ne_of_gt (ratMat_den_pos_R A)

/-- Exact addition homomorphism into Mathlib real matrices. -/
theorem interpR_add {m n : Nat} (A B : RatMat m n) :
    interpR (RatMat.add A B) = interpR A + interpR B := by
  ext i j
  simp only [interpR, RatMat.add, Matrix.add_apply]
  have hA : (A.den : ℝ) ≠ 0 := ratMat_den_ne_zero_R A
  have hB : (B.den : ℝ) ≠ 0 := ratMat_den_ne_zero_R B
  push_cast
  field_simp [hA, hB]

/-- Exact multiplication homomorphism into Mathlib real matrices. -/
theorem interpR_mul {m k n : Nat} (A : RatMat m k) (B : RatMat k n) :
    interpR (RatMat.mul A B) = interpR A * interpR B := by
  ext i j
  simp only [interpR, RatMat.mul, Matrix.mul_apply]
  rw [finSumInt_eq_finset_sum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- Exact transpose homomorphism into Mathlib real matrices. -/
theorem interpR_transpose {m n : Nat} (A : RatMat m n) :
    interpR (RatMat.transpose A) = (interpR A)ᵀ := by
  ext i j
  rfl

/-- Exact trace homomorphism into Mathlib `Matrix.trace`. -/
theorem interpR_trace {n : Nat} (A : RatMat n n) :
    (RatMat.traceNum A : ℝ) / (A.den : ℝ) = Matrix.trace (interpR A) := by
  simp only [RatMat.traceNum, Matrix.trace, Matrix.diag, interpR]
  rw [finSumInt_eq_finset_sum]
  push_cast
  rw [Finset.sum_div]

/-- **Pilot A Headline Soundness Theorem (`checkLDLCert_sound_real_psd`):**
    If the executable integer checker `checkLDLCert A cert = true` accepts a
    certificate `(scale > 0, L, D ≥ 0)`, then the interpreted real matrix `interpR A`
    is positive semidefinite over ALL real vectors `x : Fin n → ℝ`:
      `0 ≤ ∑ i, ∑ j, x i * interpR A i j * x j`.
    Handles singular PSD matrices (`D k = 0`), permutations (absorbed into `L`),
    and strictly positive denominators explicitly. -/
theorem checkLDLCert_sound_real_psd {n : Nat} (A : RatMat n n) (cert : LDLCert n)
    (hok : checkLDLCert A cert = true) (x : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * interpR A i j * x j := by
  unfold checkLDLCert at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at hok
  rcases hok with ⟨hD, hEq⟩
  have hden : (0 : ℝ) < (A.den : ℝ) := ratMat_den_pos_R A
  have hsc : (0 : ℝ) < (cert.scale : ℝ) := by exact_mod_cast cert.scale_pos
  have hdenom : (0 : ℝ) < (cert.scale : ℝ) * (A.den : ℝ) := mul_pos hsc hden
  -- Clear positive denominator `scale * A.den`
  suffices hnum :
      0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        x i * ((cert.scale : ℝ) * (A.entries i j : ℝ)) * x j by
    have hfactor :
        ∑ i : Fin n, ∑ j : Fin n, x i * interpR A i j * x j =
          (∑ i : Fin n, ∑ j : Fin n, x i * ((cert.scale : ℝ) * (A.entries i j : ℝ)) * x j) /
            ((cert.scale : ℝ) * (A.den : ℝ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [interpR]
      have hsc_ne : (cert.scale : ℝ) ≠ 0 := ne_of_gt hsc
      have hden_ne : (A.den : ℝ) ≠ 0 := ne_of_gt hden
      field_simp [hsc_ne, hden_ne]
    rw [hfactor]
    exact div_nonneg hnum (le_of_lt hdenom)
  -- Rewrite each entry using `hEq i j` and exchange sums to get `∑_k D_k * (∑_i L_{i,k} x_i)^2 ≥ 0`
  have hrew :
      ∑ i : Fin n, ∑ j : Fin n, x i * ((cert.scale : ℝ) * (A.entries i j : ℝ)) * x j =
        ∑ k : Fin n, (cert.D k : ℝ) * (∑ i : Fin n, (cert.L i k : ℝ) * x i) ^ 2 := by
    have hentry : ∀ i j : Fin n,
        (cert.scale : ℝ) * (A.entries i j : ℝ) =
          ∑ k : Fin n, (cert.L i k : ℝ) * (cert.D k : ℝ) * (cert.L j k : ℝ) := by
      intro i j
      have h := hEq i j
      rw [finSumInt_eq_finset_sum] at h
      exact_mod_cast h
    calc
      ∑ i : Fin n, ∑ j : Fin n, x i * ((cert.scale : ℝ) * (A.entries i j : ℝ)) * x j
          = ∑ i : Fin n, ∑ j : Fin n,
              ∑ k : Fin n, (cert.D k : ℝ) * ((cert.L i k : ℝ) * x i) * ((cert.L j k : ℝ) * x j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hentry i j, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            (cert.D k : ℝ) * ((cert.L i k : ℝ) * x i) * ((cert.L j k : ℝ) * x j) := by
            calc
              ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
                  (cert.D k : ℝ) * ((cert.L i k : ℝ) * x i) * ((cert.L j k : ℝ) * x j)
                = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
                    (cert.D k : ℝ) * ((cert.L i k : ℝ) * x i) * ((cert.L j k : ℝ) * x j) := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
                    (cert.D k : ℝ) * ((cert.L i k : ℝ) * x i) * ((cert.L j k : ℝ) * x j) :=
                  Finset.sum_comm
      _ = ∑ k : Fin n, (cert.D k : ℝ) * (∑ i : Fin n, (cert.L i k : ℝ) * x i) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  refine Finset.sum_nonneg fun k _ => ?_
  have hDk : (0 : ℝ) ≤ (cert.D k : ℝ) := by exact_mod_cast hD k
  exact mul_nonneg hDk (sq_nonneg _)

/-- **Negative Control (Non-Normal Transient Growth):**
    `N = [[0, 2], [0, 0]]` is nilpotent (`N^2 = 0`, so spectral radius is `0 < 1`),
    yet `‖N e₂‖² = 4 > 1 = ‖e₂‖²`, proving spectral radius alone does not certify
    1-step Euclidean norm contraction. -/
def nilpotentNonNormal : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 2; 0, 0]

theorem nonnormal_spectral_radius_vs_norm_counterexample :
    nilpotentNonNormal * nilpotentNonNormal = 0 ∧
    let e2 : Fin 2 → ℝ := ![0, 1]
    (∑ i : Fin 2, (nilpotentNonNormal.mulVec e2 i) ^ 2) = 4 ∧
    (∑ i : Fin 2, (e2 i) ^ 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [nilpotentNonNormal, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [nilpotentNonNormal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  · simp [Fin.sum_univ_two]

-- ============================================================================
-- Phase 6 Reverse Lifting: General Real Finite Lagrange–Cauchy & Int Specialization
-- ============================================================================

/-- **Reverse-Lifted General Real Theorem:**
    For ANY finite index type `ι`, ANY real weights `w : ι → ℝ`, and ANY real values `a : ι → ℝ`:
      `2 * ((∑ i, w i) * (∑ i, w i * a i ^ 2) - (∑ i, w i * a i) ^ 2) =
         ∑ i, ∑ j, w i * w j * (a i - a j) ^ 2`.
    When `∀ i, 0 ≤ w i`, this yields weighted real Cauchy–Schwarz immediately. -/
theorem real_finset_lagrange_cauchy {ι : Type*} (s : Finset ι) (w a : ι → ℝ) :
    2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * a i ^ 2) - (∑ i ∈ s, w i * a i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i - a j) ^ 2 := by
  have h1 :
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i - a j) ^ 2 =
        (∑ i ∈ s, ∑ j ∈ s, w i * w j * a i ^ 2)
        - 2 * (∑ i ∈ s, ∑ j ∈ s, (w i * a i) * (w j * a j))
        + (∑ i ∈ s, ∑ j ∈ s, w i * w j * a j ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have hA : ∑ i ∈ s, ∑ j ∈ s, w i * w j * a i ^ 2 = (∑ i ∈ s, w i * a i ^ 2) * (∑ j ∈ s, w j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hB : ∑ i ∈ s, ∑ j ∈ s, w i * w j * a j ^ 2 = (∑ i ∈ s, w i) * (∑ j ∈ s, w j * a j ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hC : ∑ i ∈ s, ∑ j ∈ s, (w i * a i) * (w j * a j) = (∑ i ∈ s, w i * a i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  rw [hA, hB, hC]
  ring

/-- Checked specialization recovering the exact integer two-level Lagrange–Cauchy identity
    used across MLX2's Schatten modules. -/
theorem int_two_level_lagrange_cauchy_specialization (g1 g2 E1 E2 : Int) :
    (g1 + g2) * (g1 * E1 ^ 2 + g2 * E2 ^ 2) - (g1 * E1 + g2 * E2) ^ 2 =
      g1 * g2 * (E1 - E2) ^ 2 := by
  have h := real_finset_lagrange_cauchy (Finset.univ : Finset (Fin 2))
    (![(g1 : ℝ), (g2 : ℝ)]) (![(E1 : ℝ), (E2 : ℝ)])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hR : ((g1 + g2 : Int) : ℝ) * ((g1 * E1 ^ 2 + g2 * E2 ^ 2 : Int) : ℝ) -
      ((g1 * E1 + g2 * E2 : Int) : ℝ) ^ 2 =
      ((g1 * g2 * (E1 - E2) ^ 2 : Int) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hR

end MathIR.Bridge.MatrixPSD
