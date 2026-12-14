import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting defects in a family of fixed-output Wilson patches

A distinct elementary mark is charged at most its halo incidence. Joint
endpoint bounds on marked subsets then give a finite moment estimate and a
large-deviation bound with no volume loss in the exponential coefficient.
-/

set_option autoImplicit false

open scoped BigOperators

namespace MathIR.YM.SU2PolarPatchDefectDensity

/-- Counting a witness once per failed patch costs at most the largest
overlap of the patch halos at any possible witness. -/
theorem failed_card_le_witness_card_mul {Patch Mark : Type*} [DecidableEq Mark]
    (failed : Finset Patch) (seen : Finset Mark) (witness : Patch → Mark) (d : ℕ)
    (hseen : (failed : Set Patch).MapsTo witness seen)
    (hocc : ∀ t ∈ seen, (failed.filter (fun j => witness j = t)).card ≤ d) :
    failed.card ≤ d * seen.card := by
  calc
    _ = ∑ t ∈ seen, (failed.filter (fun j => witness j = t)).card :=
      Finset.card_eq_sum_card_fiberwise hseen
    _ ≤ ∑ _t ∈ seen, d := Finset.sum_le_sum hocc
    _ = _ := by simp [Nat.mul_comm]

/-- Summing all joint marked endpoint moments gives a binomial bound when
each extra distinct mark costs a factor `p`. -/
theorem subset_moment_sum_le {Mark : Type*} [DecidableEq Mark]
    (marks : Finset Mark) (moment : Finset Mark → ℝ) (p K : ℝ)
    (hbound : ∀ s ∈ marks.powerset, moment s ≤ p ^ s.card * K) :
    (∑ s ∈ marks.powerset, moment s) ≤ (1 + p) ^ marks.card * K := by
  calc
    _ ≤ ∑ s ∈ marks.powerset, p ^ s.card * K := Finset.sum_le_sum hbound
    _ = _ := by
      rw [← Finset.sum_mul]
      have h := Finset.prod_one_add (f := fun _ : Mark => p) marks
      apply congrArg (fun x : ℝ => x * K)
      simpa using h.symm

/-- The moment with weight two per observed mark gives an exponential
tail once the number of required marks exceeds four times the moment scale. -/
theorem binary_moment_tail_le_exp (p : ℝ) (hpos : 0 ≤ p) (M k : ℕ)
    (hscale : (M : ℝ) * p ≤ (k : ℝ) / 4) :
    (1 + p) ^ M / (2 : ℝ) ^ k ≤ Real.exp (-(k : ℝ) / 4) := by
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hbase : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    calc
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hlog
      _ = _ := Real.exp_log (by norm_num)
  have hpow : Real.exp ((k : ℝ) / 2) ≤ (2 : ℝ) ^ k := by
    rw [show (k : ℝ) / 2 = (k : ℝ) * (1 / 2) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hbase _
  apply (div_le_iff₀ (by positivity)).2
  calc
    (1 + p) ^ M ≤ (Real.exp p) ^ M := by
      apply pow_le_pow_left₀ (by linarith)
      simpa [add_comm] using Real.add_one_le_exp p
    _ = Real.exp ((M : ℝ) * p) := (Real.exp_nat_mul p M).symm
    _ ≤ Real.exp ((k : ℝ) / 4) := Real.exp_le_exp.mpr hscale
    _ = Real.exp (-(k : ℝ) / 4) * Real.exp ((k : ℝ) / 2) := by
      rw [← Real.exp_add]
      congr 1
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le

/-- Padding moves both predictors four shifts from the central window. -/
theorem four_shift_sq_le (f₀ f₁ f₂ f₃ f₄ : ℝ) :
    (f₀ - f₄) ^ 2 ≤ 4 * ((f₀ - f₁) ^ 2 + (f₁ - f₂) ^ 2 +
      (f₂ - f₃) ^ 2 + (f₃ - f₄) ^ 2) := by
  nlinarith [sq_nonneg ((f₀ - f₁) - (f₁ - f₂)),
    sq_nonneg ((f₂ - f₃) - (f₃ - f₄)), sq_nonneg ((f₀ - f₂) - (f₂ - f₄))]

/-- On a low physical energy band the one-step form is smaller than
the many-step form by the length of the observation interval, up to
the spectral lower endpoint raised to that length. -/
theorem spectral_one_step_le_many {r x : ℝ} (hr : 0 ≤ r)
    (hrx : r ≤ x) (hx : x ≤ 1) (k : ℕ) :
    (k : ℝ) * r ^ k * (1 - x) ≤ 1 - x ^ k := by
  have hx0 : 0 ≤ x := hr.trans hrx
  have hsum : (k : ℝ) * r ^ k ≤ ∑ j ∈ Finset.range k, x ^ j := by
    calc
      (k : ℝ) * r ^ k = ∑ _j ∈ Finset.range k, r ^ k := by simp
      _ ≤ _ := Finset.sum_le_sum fun j hj =>
        (pow_le_pow_left₀ hr hrx k).trans
          (pow_le_pow_of_le_one hx0 hx (Finset.mem_range.mp hj).le)
  calc
    _ ≤ (∑ j ∈ Finset.range k, x ^ j) * (1 - x) :=
      mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hx)
    _ = _ := geom_sum_mul_of_le_one hx k

#print axioms spectral_one_step_le_many

end MathIR.YM.SU2PolarPatchDefectDensity
