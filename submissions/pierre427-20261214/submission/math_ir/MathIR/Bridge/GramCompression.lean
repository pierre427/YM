import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Notation
import MathIR.Bridge.GramSecondMomentRank

/-!
# Approximate compression of finite word moments

A finite word Gram matrix close to a scaled identity cannot also be close to
a Gram matrix with fewer feature rows unless the two error budgets cover the
missing dimensions. The test scale is arbitrary.
-/

open scoped Matrix Matrix.Norms.Frobenius
open MathIR.Bridge.GramSecondMomentRank
open MathIR.Bridge.OperatorWordGramAndCHSH

namespace MathIR.Bridge.GramCompression

private theorem frobenius_sq_eq_trace {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsHermitian) : ‖A‖ ^ 2 = (A * A).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Matrix.trace, Matrix.diag,
    Matrix.mul_apply]
  have hsymm (i j : Fin k) : A j i = A i j := by
    simpa using congrFun (congrFun hA.eq i) j
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hsymm i j, sq]

/-- Expansion of the squared Frobenius distance from a scaled identity, in
terms of the first two traces. -/
theorem frobenius_sq_sub_smul_one {k : ℕ} {G : Matrix (Fin k) (Fin k) ℝ}
    (hG : G.IsHermitian) (s : ℝ) :
    ‖G - s • (1 : Matrix (Fin k) (Fin k) ℝ)‖ ^ 2 =
      (G * G).trace - 2 * s * G.trace + (k : ℝ) * s ^ 2 := by
  have hsub : (G - s • (1 : Matrix (Fin k) (Fin k) ℝ)).IsHermitian :=
    hG.sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
  rw [frobenius_sq_eq_trace hsub, sub_mul, mul_sub, mul_sub]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  ring

/-- Any matrix with at most d independent rows must stay a Frobenius distance
of at least s times the square root of the missing dimension from s times
the identity. -/
theorem scaled_identity_frobenius_lower_bound {k d : ℕ}
    {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsHermitian) (hRank : H.rank ≤ d)
    (hdk : d ≤ k) {s : ℝ} (hs : 0 ≤ s) :
    s * Real.sqrt ((k : ℝ) - d) ≤ ‖H - s • (1 : Matrix (Fin k) (Fin k) ℝ)‖ := by
  have hDim : (d : ℝ) ≤ k := by exact_mod_cast hdk
  have hRank' : (H.rank : ℝ) ≤ d := by exact_mod_cast hRank
  have hTraceSq := trace_sq_le_rank_mul_trace_square hH
  rw [← frobenius_sq_eq_trace hH] at hTraceSq
  have hTrace : H.trace ≤ Real.sqrt (d : ℝ) * ‖H‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hTraceSq.trans (mul_le_mul_of_nonneg_right hRank' (sq_nonneg _))
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hDim), frobenius_sq_sub_smul_one hH,
    ← frobenius_sq_eq_trace hH]
  have hWeighted := mul_le_mul_of_nonneg_left hTrace (show 0 ≤ 2 * s by positivity)
  have hSquare := sq_nonneg (‖H‖ - s * Real.sqrt (d : ℝ))
  have hSquareRoot : (Real.sqrt (d : ℝ)) ^ 2 = d := Real.sq_sqrt (by positivity)
  have hMul := congrArg (fun z : ℝ => s ^ 2 * z) hSquareRoot
  nlinarith only [hWeighted, hSquare, hMul]

/-- Every competing real feature encoding of the same ordered words must pay
a Frobenius error controlled by the reference Gram's distance to a scaled
identity. No entrywise equality or preservation of the trace is assumed. -/
theorem word_gram_frobenius_compression_bound {α : Type*} {n k d : ℕ}
    (operators : α → Matrix (Fin n) (Fin n) ℝ)
    (words : Fin k → List α) (v : Fin n → ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (hdk : d ≤ k) {s : ℝ} (hs : 0 ≤ s) :
    let W := wordVectors operators words v
    let G := Wᴴ * W
    s * Real.sqrt ((k : ℝ) - d) ≤
      ‖G - Bᴴ * B‖ + ‖G - s • (1 : Matrix (Fin k) (Fin k) ℝ)‖ := by
  dsimp only
  let G := (wordVectors operators words v)ᴴ * wordVectors operators words v
  let H := Bᴴ * B
  have hRank : H.rank ≤ d := by
    rw [Matrix.rank_conjTranspose_mul_self]
    simpa using B.rank_le_card_height
  refine (scaled_identity_frobenius_lower_bound
    (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian hRank hdk hs).trans ?_
  rw [show H - s • (1 : Matrix (Fin k) (Fin k) ℝ) =
    (H - G) + (G - s • (1 : Matrix (Fin k) (Fin k) ℝ)) by abel]
  simpa only [norm_sub_rev H G] using
    (norm_add_le (H - G) (G - s • (1 : Matrix (Fin k) (Fin k) ℝ)))

private def pauliXZ (z : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  if z then !![1, 0; 0, -1] else !![0, 1; 1, 0]

/-- The two ordered words `X` and `ZX` on (2,1) give a Gram matrix with an
exactly attainable one-feature error of 2. -/
theorem pauli_two_word_frobenius_error_sharp :
    let W := wordVectors pauliXZ ![[false], [true, false]] ![2, 1]
    let G := Wᴴ * W
    (∀ B : Matrix (Fin 1) (Fin 2) ℝ, 2 ≤ ‖G - Bᴴ * B‖) ∧
      ∃ B : Matrix (Fin 1) (Fin 2) ℝ, ‖G - Bᴴ * B‖ = 2 := by
  let words : Fin 2 → List Bool := ![[false], [true, false]]
  let v : Fin 2 → ℝ := ![2, 1]
  let W := wordVectors pauliXZ words v
  let G := Wᴴ * W
  have hW : W = !![1, 1; 2, -2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [W, wordVectors, evalWord, pauliXZ, words, v, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hG : G = !![5, -3; -3, 5] := by
    dsimp only [G]
    rw [hW]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hNear : ‖G - (8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 6 := by
    rw [hG, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    norm_num [Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Real.rpow_two]
    exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)
  change (∀ B : Matrix (Fin 1) (Fin 2) ℝ, 2 ≤ ‖G - Bᴴ * B‖) ∧ _
  constructor
  · intro B
    have h := word_gram_frobenius_compression_bound pauliXZ words v B (by decide) (s := 8) (by norm_num)
    change (8 : ℝ) * Real.sqrt (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) ≤ ‖G - Bᴴ * B‖ +
      ‖G - (8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ at h
    rw [hNear] at h
    norm_num at h
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    linarith
  · let B : Matrix (Fin 1) (Fin 2) ℝ := !![2, -2]
    refine ⟨B, ?_⟩
    change ‖G - Bᴴ * B‖ = 2
    rw [hG, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    norm_num [B, Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Real.rpow_two]
    exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)

end MathIR.Bridge.GramCompression

#print axioms MathIR.Bridge.GramCompression.frobenius_sq_sub_smul_one
#print axioms MathIR.Bridge.GramCompression.scaled_identity_frobenius_lower_bound
#print axioms MathIR.Bridge.GramCompression.word_gram_frobenius_compression_bound
#print axioms MathIR.Bridge.GramCompression.pauli_two_word_frobenius_error_sharp
