/-
  Native adaptation of Wave 30-A by 0x90, Forgejo 0x90/yangs-mills-proof,
  PR 5 revision 95f9e1298fb43590ff2d09f605ef4dc0607ee53e, Apache-2.0.
  Sources: continuum-gap/lean/PerforatedSpacetimePolymerAndCoshCT.lean,
  continuum-gap/audits/w30a-perforated-spacetime-polymer-and-cosh-ct-lean.md,
  and continuum-gap/audits/w31a-blind-referee.md.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathIR.YM.FiniteMatrixTiltForm

open scoped Matrix

variable {ι : Type*}

/-- Symmetric quadratic-form perturbation of a real matrix under conjugation
by the diagonal weights `exp (p x)`. The skew part of the input contributes
with an odd `sinh` factor. -/
noncomputable def tiltFormShift (A : Matrix ι ι ℝ) (p : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun x y =>
    (Real.cosh (p x - p y) - 1) * ((A x y + A y x) / 2) +
      Real.sinh (p x - p y) * ((A x y - A y x) / 2)

theorem tiltFormShift_apply_exp (A : Matrix ι ι ℝ) (p : ι → ℝ) (x y : ι) :
    tiltFormShift A p x y =
      ((Real.exp (p x - p y) - 1) * A x y +
        (Real.exp (p y - p x) - 1) * A y x) / 2 := by
  change (Real.cosh (p x - p y) - 1) * ((A x y + A y x) / 2) +
      Real.sinh (p x - p y) * ((A x y - A y x) / 2) = _
  rw [Real.cosh_eq, Real.sinh_eq, neg_sub]
  ring

theorem tiltFormShift_symm (A : Matrix ι ι ℝ) (p : ι → ℝ) (x y : ι) :
    tiltFormShift A p x y = tiltFormShift A p y x := by
  simp only [tiltFormShift_apply_exp, add_comm]

variable [Fintype ι]

/-- The exponentially tilted difference and its symmetric part have the same
real quadratic form. This applies to arbitrary real input matrices. -/
theorem weighted_quad_eq_cosh_sinh_shift (A B : Matrix ι ι ℝ) (p u : ι → ℝ)
    (hB : ∀ x y, B x y = Real.exp (p x - p y) * A x y) :
    dotProduct u ((B - A).mulVec u) = dotProduct u ((tiltFormShift A p).mulVec u) := by
  have hshift : tiltFormShift A p = (1 / 2 : ℝ) • ((B - A) + (B - A)ᵀ) := by
    ext x y
    rw [tiltFormShift_apply_exp]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.sub_apply,
      smul_eq_mul, hB]
    ring
  rw [hshift, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    Matrix.dotProduct_transpose_mulVec, smul_eq_mul]
  ring

/-- Symmetric Schur row-sum estimate for the absolute value of a real
quadratic form. -/
theorem abs_quadratic_le_of_symmetric_row_sum (K : Matrix ι ι ℝ) {b : ℝ}
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, ∑ y, |K x y| ≤ b) (u : ι → ℝ) :
    |dotProduct u (K.mulVec u)| ≤ b * ∑ x, (u x) ^ 2 := by
  have hcol : ∑ x, ∑ y, |K x y| * (u y) ^ 2 =
      ∑ x, ∑ y, |K x y| * (u x) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => by rw [hsym y x]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc
    |∑ x, ∑ y, u x * (K x y * u y)| ≤ ∑ x, ∑ y, |u x * (K x y * u y)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x, ∑ y, (|K x y| * (u x) ^ 2 + |K x y| * (u y) ^ 2) / 2 := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      have hyoung : |u x| * |u y| ≤ ((u x) ^ 2 + (u y) ^ 2) / 2 := by
        nlinarith [sq_nonneg (|u x| - |u y|), sq_abs (u x), sq_abs (u y)]
      simp only [abs_mul]
      calc
        |u x| * (|K x y| * |u y|) = |K x y| * (|u x| * |u y|) := by ring
        _ ≤ |K x y| * (((u x) ^ 2 + (u y) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hyoung (abs_nonneg _)
        _ = _ := by ring
    _ = ∑ x, ∑ y, |K x y| * (u x) ^ 2 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hcol]
      ring
    _ = ∑ x, (∑ y, |K x y|) * (u x) ^ 2 := by simp only [Finset.sum_mul]
    _ ≤ ∑ x, b * (u x) ^ 2 :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hrow x) (sq_nonneg _)
    _ = _ := rfl

#print axioms weighted_quad_eq_cosh_sinh_shift
#print axioms abs_quadratic_le_of_symmetric_row_sum

end MathIR.YM.FiniteMatrixTiltForm
