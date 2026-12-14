import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NoncommRing

/- Operator-word moment positivity and a rational-coefficient CHSH certificate. -/

namespace MathIR.Bridge.OperatorWordGramAndCHSH

open scoped Matrix

/-- Evaluating a word preserves multiplication order. -/
def evalWord {α R : Type*} [Monoid R] (operators : α → R) (word : List α) : R :=
  (word.map operators).prod

theorem evalWord_append {α R : Type*} [Monoid R] (operators : α → R)
    (first second : List α) :
    evalWord operators (first ++ second) =
      evalWord operators first * evalWord operators second := by
  simp [evalWord, List.prod_append]

/-- Same-vector moments of the ordered words come from a rectangular matrix
whose columns are the evaluated word vectors. -/
def wordVectors {α n κ : Type*} [Fintype n] [DecidableEq n]
    (operators : α → Matrix n n ℝ) (words : κ → List α) (v : n → ℝ) :
    Matrix n κ ℝ :=
  fun i w => (evalWord operators (words w) *ᵥ v) i

theorem wordMoment_posSemidef {α n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (operators : α → Matrix n n ℝ) (words : κ → List α) (v : n → ℝ) :
    ((wordVectors operators words v)ᴴ * wordVectors operators words v).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

/-- The squared CHSH bound has an exact single-square certificate. -/
theorem chsh_squared_sos {R : Type*} [Ring R] (a0 a1 b0 b1 : R)
    (ha0 : a0 * a0 = 1) (ha1 : a1 * a1 = 1)
    (hb0 : b0 * b0 = 1) (hb1 : b1 * b1 = 1)
    (h00 : Commute a0 b0) (h01 : Commute a0 b1)
    (h10 : Commute a1 b0) (h11 : Commute a1 b1) :
    let u := a0 * (b0 + b1)
    let v := a1 * (b0 - b1)
    8 - (u + v) * (u + v) = (u - v) * (u - v) := by
  dsimp only
  set u := a0 * (b0 + b1) with hu
  set v := a1 * (b0 - b1) with hv
  have hplus : Commute a0 (b0 + b1) := h00.add_right h01
  have hminus : Commute a1 (b0 - b1) := h10.sub_right h11
  have hu2 : u * u = (b0 + b1) * (b0 + b1) := by
    simpa [pow_two, hu, ha0] using hplus.mul_pow 2
  have hv2 : v * v = (b0 - b1) * (b0 - b1) := by
    simpa [pow_two, hv, ha1] using hminus.mul_pow 2
  calc
    8 - (u + v) * (u + v) =
        (u - v) * (u - v) + (8 - 2 * (u * u + v * v)) := by noncomm_ring
    _ = (u - v) * (u - v) := by
      rw [hu2, hv2]
      have hcancel : (b0 + b1) * (b0 + b1) + (b0 - b1) * (b0 - b1) =
          2 * (b0 * b0 + b1 * b1) := by noncomm_ring
      rw [hcancel, hb0, hb1]
      norm_num

/-- For real symmetric involutions and cross-party commutation, the
    square identity certifies the matrix order behind the CHSH bound. -/
theorem chsh_squared_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (a0 a1 b0 b1 : Matrix n n ℝ)
    (ha0 : a0 * a0 = 1) (ha1 : a1 * a1 = 1)
    (hb0 : b0 * b0 = 1) (hb1 : b1 * b1 = 1)
    (sa0 : a0ᴴ = a0) (sa1 : a1ᴴ = a1) (sb0 : b0ᴴ = b0) (sb1 : b1ᴴ = b1)
    (h00 : Commute a0 b0) (h01 : Commute a0 b1)
    (h10 : Commute a1 b0) (h11 : Commute a1 b1) :
    let s := a0 * (b0 + b1) + a1 * (b0 - b1)
    (8 - s * s).PosSemidef := by
  dsimp only
  rw [chsh_squared_sos a0 a1 b0 b1 ha0 ha1 hb0 hb1 h00 h01 h10 h11]
  set t := a0 * (b0 + b1) - a1 * (b0 - b1) with ht
  have hs : tᴴ = t := by
    rw [ht, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_add, Matrix.conjTranspose_sub, sa0, sa1, sb0, sb1,
      ← (h00.add_right h01).eq, ← (h10.sub_right h11).eq]
  simpa only [hs] using Matrix.posSemidef_conjTranspose_mul_self t

/-- A square certificate for the nested-projector case used by the
commuting three-bond benchmark: H = Q + P and H² - H = 2 P* P. -/
theorem nested_projector_gap_square {n : Type*} [Fintype n] [DecidableEq n]
    (p q : Matrix n n ℝ) (hp : pᴴ = p) (hpp : p * p = p) (hqq : q * q = q)
    (hpq : p * q = p) (hqp : q * p = p) :
    ((q + p) * (q + p) - (q + p)).PosSemidef := by
  have hform : (q + p) * (q + p) - (q + p) = pᴴ * p + pᴴ * p := by
    simp only [Matrix.add_mul, Matrix.mul_add, hp, hpp, hqq, hpq, hqp]
    abel
  rw [hform]
  exact (Matrix.posSemidef_conjTranspose_mul_self p).add
    (Matrix.posSemidef_conjTranspose_mul_self p)

private def pauli (flip : Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    if flip then (if i = j then 0 else 1)
    else if i = j then (if i = 0 then 1 else -1) else 0

theorem pauli_order_control :
    evalWord pauli [true, false, true, false] = -(1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
    evalWord pauli [true, true, false, false] = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

end MathIR.Bridge.OperatorWordGramAndCHSH

#print axioms MathIR.Bridge.OperatorWordGramAndCHSH.wordMoment_posSemidef
#print axioms MathIR.Bridge.OperatorWordGramAndCHSH.chsh_squared_sos

#print axioms MathIR.Bridge.OperatorWordGramAndCHSH.chsh_squared_posSemidef
#print axioms MathIR.Bridge.OperatorWordGramAndCHSH.pauli_order_control

#print axioms MathIR.Bridge.OperatorWordGramAndCHSH.nested_projector_gap_square
