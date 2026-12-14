import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Elementary order facts for the real hyperbolic tangent

Shared Mathlib-level lemmas: `tanh` is strictly increasing, positive on `(0, ∞)`,
nonnegative on `[0, ∞)`, and bounded by the identity there. The pinned Mathlib does not
provide these under `Real`, so they live in the `MathIR.RealTanh` namespace to avoid a
future clash with upstream names.

classification: derived_lemma
scope: shared_foundation
verification_level: 2
-/

set_option autoImplicit false

namespace MathIR.RealTanh

open Real Set

theorem tanh_strictMono : StrictMono Real.tanh := by
  intro x y hxy
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos x) (Real.cosh_pos y)]
  have h : Real.sinh (x - y) < 0 := by
    rw [Real.sinh_neg_iff]; linarith
  rw [Real.sinh_sub] at h
  nlinarith [h]

theorem tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  have := tanh_strictMono hx
  rwa [Real.tanh_zero] at this

theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [Real.tanh_zero]
  · exact (tanh_pos hx).le

/-- `tanh x < x` for `x > 0`, from `sinh x < x cosh x`: the function `t cosh t - sinh t`
has derivative `t sinh t > 0` on `(0, ∞)`. -/
theorem tanh_lt_self {x : ℝ} (hx : 0 < x) : Real.tanh x < x := by
  have hD : StrictMonoOn (fun t => t * Real.cosh t - Real.sinh t) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact (continuous_id.mul Real.continuous_cosh |>.sub Real.continuous_sinh).continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      have ht' : 0 < t := ht
      have h : HasDerivAt (fun t => t * Real.cosh t - Real.sinh t)
          (1 * Real.cosh t + t * Real.sinh t - Real.cosh t) t :=
        ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
      rw [h.deriv]
      have : 0 < t * Real.sinh t := mul_pos ht' (Real.sinh_pos_iff.2 ht')
      linarith
  have h0 := hD self_mem_Ici (le_of_lt hx : (0 : ℝ) ≤ x) hx
  simp only [zero_mul, Real.sinh_zero, sub_zero] at h0
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos x)]
  linarith

theorem tanh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [Real.tanh_zero]
  · exact (tanh_lt_self hx).le

/-- `tanh(K/4) ≤ 1 - e^{-K}` for nonnegative `K`. -/
theorem tanh_quarter_le_one_sub_exp {K : ℝ} (hK : 0 ≤ K) :
    Real.tanh (K / 4) ≤ 1 - Real.exp (-K) := by
  have e : Real.tanh (K / 4) = (1 - Real.exp (-K/2)) / (1 + Real.exp (-K/2)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h1 : Real.exp (K/4) ≠ 0 := (Real.exp_pos _).ne'
    have hx : Real.exp (-K/2) = Real.exp (-(K/4)) / Real.exp (K/4) := by
      rw [← Real.exp_sub]; ring_nf
    rw [hx]; field_simp
  have hx : Real.exp (-K) = Real.exp (-K/2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  set x := Real.exp (-K/2)
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [e, hx, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx1) hx0.le,
    mul_nonneg (sub_nonneg.mpr hx1) (mul_nonneg hx0.le hx0.le)]

end MathIR.RealTanh

#print axioms MathIR.RealTanh.tanh_le_self
#print axioms MathIR.RealTanh.tanh_strictMono

#print axioms MathIR.RealTanh.tanh_quarter_le_one_sub_exp
