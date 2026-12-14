import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import MathIR.Bridge.OperatorWordGramAndCHSH
import MathIR.Bridge.SpectralSchattenBridge

/-!
# Rank from a Gram second moment

The rank estimate is the classical Cauchy–Schwarz argument on the nonzero
spectrum. The application uses the actual ordered-word moment matrix, so a
trace and second moment can set a lower bound on the dimension of any real
matrix realization of that moment matrix.
-/

namespace MathIR.Bridge.GramSecondMomentRank

open scoped Matrix
open MathIR.Bridge.OperatorWordGramAndCHSH
open MathIR.Bridge.SpectralSchatten

/-- Restricting Cauchy–Schwarz to the nonzero spectrum replaces the ambient
dimension in the trace-square bound by the exact rank. -/
theorem trace_sq_le_rank_mul_trace_square {k : ℕ} {G : Matrix (Fin k) (Fin k) ℝ}
    (hG : G.IsHermitian) :
    G.trace ^ 2 ≤ (G.rank : ℝ) * (G * G).trace := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter fun i => hG.eigenvalues i ≠ 0
  have hcard : S.card = G.rank := by
    rw [hG.rank_eq_card_non_zero_eigs]
    simp [S, Fintype.card_subtype]
  have hsum : ∑ i ∈ S, hG.eigenvalues i = ∑ i, hG.eigenvalues i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simpa [S] using hi
  have hsquare : ∑ i ∈ S, hG.eigenvalues i ^ 2 = ∑ i, hG.eigenvalues i ^ 2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hz : hG.eigenvalues i = 0 := by simpa [S] using hi
    simp [hz]
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) hG.eigenvalues
  rw [hermitian_trace_eq_sum_eigenvalues hG, hermitian_trace_sq_eq_sum_sq_eigenvalues hG]
  simpa [hsum, hsquare, hcard] using h

/-- A lower bound on the dimension of the span of the evaluated words, in
terms of the observed first and second traces of their moment matrix. -/
theorem word_trace_sq_le_span_rank_mul_trace_square {α : Type*} {n k : ℕ}
    (operators : α → Matrix (Fin n) (Fin n) ℝ)
    (words : Fin k → List α) (v : Fin n → ℝ) :
    let W := wordVectors operators words v
    let G := Wᴴ * W
    G.trace ^ 2 ≤ (W.rank : ℝ) * (G * G).trace := by
  dsimp only
  have h := trace_sq_le_rank_mul_trace_square (wordMoment_posSemidef operators words v).isHermitian
  rwa [Matrix.rank_conjTranspose_mul_self] at h

/-- A realization preserving the first two traces of the word moment matrix
must have enough rows to satisfy the second-moment rank bound. The candidate
columns need not come from words or preserve every Gram entry. -/
theorem word_moments_dimension_obstruction {α : Type*} {n k d : ℕ}
    (operators : α → Matrix (Fin n) (Fin n) ℝ)
    (words : Fin k → List α) (v : Fin n → ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) :
    let G := (wordVectors operators words v)ᴴ * wordVectors operators words v
    let H := Bᴴ * B
    H.trace = G.trace → (H * H).trace = (G * G).trace →
      G.trace ^ 2 ≤ (d : ℝ) * (G * G).trace := by
  dsimp only
  intro htrace hsecond
  rw [← htrace, ← hsecond]
  have h := trace_sq_le_rank_mul_trace_square (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian
  rw [Matrix.rank_conjTranspose_mul_self] at h
  have hRank : B.rank ≤ d := by simpa using B.rank_le_card_height
  have hSquare : 0 ≤ Matrix.trace ((Bᴴ * B) * (Bᴴ * B)) := by
    rw [hermitian_trace_sq_eq_sum_sq_eigenvalues (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hRank) hSquare)

end MathIR.Bridge.GramSecondMomentRank

#print axioms MathIR.Bridge.GramSecondMomentRank.trace_sq_le_rank_mul_trace_square
#print axioms MathIR.Bridge.GramSecondMomentRank.word_trace_sq_le_span_rank_mul_trace_square
#print axioms MathIR.Bridge.GramSecondMomentRank.word_moments_dimension_obstruction
