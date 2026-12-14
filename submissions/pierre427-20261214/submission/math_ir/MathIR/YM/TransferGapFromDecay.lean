/-
  MathIR/YM/TransferGapFromDecay.lean
  -----------------------------------
  Prefactor-free contraction from decay of diagonal matrix elements, for a self-adjoint
  linear map on bounded measurable observables with the `L²(μ)` pairing
  (`leanprover/lean4:v4.32.0`, Mathlib).

  Main result (`l2Norm_apply_le_of_even_moment_decay`).  If `A` is self-adjoint for
  `l2Inner μ` and a vector `φ` satisfies `⟨φ, A^{2n} φ⟩ ≤ C ρ^{2n}` for every `n ≥ 1`, with
  `0 ≤ ρ`, then `‖A φ‖₂ ≤ ρ ‖φ‖₂`.  The prefactor `C` disappears.

  Proof.  `a_k = ‖A^k φ‖₂` is log-convex (`a_{k+1}² = ⟨A^k φ, A^{k+2} φ⟩ ≤ a_k a_{k+2}` by
  Cauchy–Schwarz and self-adjointness), so `a₁ a_k ≤ a₀ a_{k+1}` and `a₁ⁿ a₀ ≤ a₀ⁿ aₙ`.
  With `aₙ ≤ √C ρⁿ`, a ratio `a₁ / (a₀ ρ) > 1` would grow geometrically, a contradiction.

  Classification: Category A (standard log-convexity argument), formalized for the
  repository's `BoundedMeasurableObs` / `l2Inner` setting used by the transfer operator.

  what_it_does_not_establish:
  - Nothing about any specific operator; it converts a decay estimate into an operator-norm
    bound on the vectors where the estimate holds.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathIR.YM.PhysicalWilsonTransferOperatorBridge

set_option autoImplicit false

open MeasureTheory Filter

namespace MathIR.YM.TransferGapFromDecay

open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  (A : BoundedMeasurableObs Ω →ₗ[ℝ] BoundedMeasurableObs Ω)

/-- Self-adjointness for the `L²(μ)` pairing. -/
def IsL2SelfAdjoint : Prop := ∀ f g, l2Inner μ f (A g) = l2Inner μ (A f) g

omit [IsFiniteMeasure μ] in
lemma l2Inner_self_eq_sq (f : BoundedMeasurableObs Ω) :
    l2Inner μ f f = (l2Norm μ f) ^ 2 := by
  rw [l2Inner_self_eq_l2NormSq, l2Norm_sq]


lemma pow_succ_apply (k : ℕ) (f : BoundedMeasurableObs Ω) :
    (A ^ (k + 1)) f = A ((A ^ k) f) := by
  rw [pow_succ']; rfl

lemma pow_succ_apply' (k : ℕ) (f : BoundedMeasurableObs Ω) :
    (A ^ (k + 1)) f = (A ^ k) (A f) := by
  rw [pow_succ]; rfl

lemma pow_add_apply (j k : ℕ) (f : BoundedMeasurableObs Ω) :
    (A ^ (j + k)) f = (A ^ j) ((A ^ k) f) := by
  rw [pow_add]; rfl

variable {μ A}

omit [IsFiniteMeasure μ] in
/-- Moving powers across the pairing. -/
lemma l2Inner_pow_left (hA : IsL2SelfAdjoint μ A) :
    ∀ (k : ℕ) (f g : BoundedMeasurableObs Ω),
      l2Inner μ ((A ^ k) f) g = l2Inner μ f ((A ^ k) g)
  | 0, f, g => by simp
  | k + 1, f, g => by
    rw [pow_succ_apply, ← hA, l2Inner_pow_left hA k, pow_succ_apply']

omit [IsFiniteMeasure μ] in
/-- `‖A^k φ‖² = ⟨φ, A^{2k} φ⟩`. -/
lemma l2Norm_pow_sq (hA : IsL2SelfAdjoint μ A) (k : ℕ) (φ : BoundedMeasurableObs Ω) :
    (l2Norm μ ((A ^ k) φ)) ^ 2 = l2Inner μ φ ((A ^ (2 * k)) φ) := by
  rw [← l2Inner_self_eq_sq, l2Inner_pow_left hA, two_mul, pow_add_apply]

/-- Log-convexity: `a_{k+1}² ≤ a_k a_{k+2}`. -/
lemma l2Norm_pow_log_convex (hA : IsL2SelfAdjoint μ A) (k : ℕ) (φ : BoundedMeasurableObs Ω) :
    (l2Norm μ ((A ^ (k + 1)) φ)) ^ 2 ≤
      l2Norm μ ((A ^ k) φ) * l2Norm μ ((A ^ (k + 2)) φ) := by
  rw [← l2Inner_self_eq_sq]
  have h : l2Inner μ ((A ^ (k + 1)) φ) ((A ^ (k + 1)) φ) =
      l2Inner μ ((A ^ k) φ) ((A ^ (k + 2)) φ) := by
    rw [pow_succ_apply A k φ, ← hA, ← pow_succ_apply, ← pow_succ_apply]
  rw [h]
  exact (le_abs_self _).trans (abs_l2Inner_le μ _ _)

/-- **Prefactor-free contraction from even-moment decay.** -/
theorem l2Norm_apply_le_of_even_moment_decay (hA : IsL2SelfAdjoint μ A)
    {φ : BoundedMeasurableObs Ω} {C ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ n : ℕ, 1 ≤ n → l2Inner μ φ ((A ^ (2 * n)) φ) ≤ C * ρ ^ (2 * n)) :
    l2Norm μ (A φ) ≤ ρ * l2Norm μ φ := by
  set a : ℕ → ℝ := fun k => l2Norm μ ((A ^ k) φ) with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k => l2Norm_nonneg μ _
  have hconv : ∀ k, a (k + 1) ^ 2 ≤ a k * a (k + 2) := fun k => l2Norm_pow_log_convex hA k φ
  have hP : ∀ k, a 1 * a k ≤ a 0 * a (k + 1) := by
    intro k
    induction k with
    | zero => simp [mul_comm]
    | succ k ih =>
      have h1 : a 1 * a (k + 1) ^ 2 ≤ a 0 * a (k + 1) * a (k + 2) := by
        calc a 1 * a (k + 1) ^ 2 ≤ a 1 * (a k * a (k + 2)) :=
              mul_le_mul_of_nonneg_left (hconv k) (ha0 1)
          _ = (a 1 * a k) * a (k + 2) := by ring
          _ ≤ (a 0 * a (k + 1)) * a (k + 2) := mul_le_mul_of_nonneg_right ih (ha0 _)
      rcases (ha0 (k + 1)).lt_or_eq with hpos | hzero
      · have : a 1 * a (k + 1) * a (k + 1) ≤ a 0 * a (k + 2) * a (k + 1) := by nlinarith
        exact le_of_mul_le_mul_right this hpos
      · rw [← hzero, mul_zero]; exact mul_nonneg (ha0 0) (ha0 _)
  have hQ : ∀ n, a 1 ^ n * a 0 ≤ a 0 ^ n * a n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc a 1 ^ (n + 1) * a 0 = a 1 * (a 1 ^ n * a 0) := by ring
        _ ≤ a 1 * (a 0 ^ n * a n) := mul_le_mul_of_nonneg_left ih (ha0 1)
        _ = a 0 ^ n * (a 1 * a n) := by ring
        _ ≤ a 0 ^ n * (a 0 * a (n + 1)) :=
            mul_le_mul_of_nonneg_left (hP n) (pow_nonneg (ha0 0) n)
        _ = a 0 ^ (n + 1) * a (n + 1) := by ring
  set D := Real.sqrt (max C 0)
  have hdec : ∀ n, 1 ≤ n → a n ≤ D * ρ ^ n := by
    intro n hn
    have hsq : a n ^ 2 ≤ max C 0 * (ρ ^ n) ^ 2 := by
      have := h n hn
      rw [← l2Norm_pow_sq hA n φ] at this
      calc a n ^ 2 ≤ C * ρ ^ (2 * n) := this
        _ ≤ max C 0 * ρ ^ (2 * n) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ _)
        _ = max C 0 * (ρ ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2 n]
    have := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (ha0 n), Real.sqrt_mul (le_max_right _ _),
      Real.sqrt_sq (pow_nonneg hρ n)] at this
    exact this
  change a 1 ≤ ρ * a 0
  by_contra hcon
  rw [not_le] at hcon
  rcases (ha0 0).lt_or_eq with h0 | h0
  · set y := ρ * a 0
    have hy0 : 0 ≤ y := mul_nonneg hρ (ha0 0)
    have hgrow : ∀ n, 1 ≤ n → a 1 ^ n * a 0 ≤ D * y ^ n := by
      intro n hn
      calc a 1 ^ n * a 0 ≤ a 0 ^ n * a n := hQ n
        _ ≤ a 0 ^ n * (D * ρ ^ n) :=
            mul_le_mul_of_nonneg_left (hdec n hn) (pow_nonneg (ha0 0) n)
        _ = D * y ^ n := by simp only [y]; rw [mul_pow]; ring
    rcases hy0.lt_or_eq with hy | hy
    · have hratio : 1 < a 1 / y := (one_lt_div hy).mpr hcon
      obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hratio).eventually
        (eventually_gt_atTop (D / a 0))).exists_forall_of_atTop
      have hn' := hn (n + 1) (by omega)
      have hg := hgrow (n + 1) (by omega)
      have hypow : 0 < y ^ (n + 1) := pow_pos hy _
      rw [div_pow, lt_div_iff₀ hypow, div_mul_eq_mul_div, div_lt_iff₀ h0] at hn'
      linarith
    · have hg := hgrow 1 le_rfl
      rw [← hy, pow_one, pow_one, mul_zero] at hg
      have : 0 < a 1 := lt_of_le_of_lt hy0 hcon
      nlinarith
  · have hp := hP 1
    rw [← h0, zero_mul] at hp
    have h1 : 0 < a 1 := by rw [← h0, mul_zero] at hcon; exact hcon
    nlinarith

end

end MathIR.YM.TransferGapFromDecay

#print axioms MathIR.YM.TransferGapFromDecay.l2Norm_apply_le_of_even_moment_decay
