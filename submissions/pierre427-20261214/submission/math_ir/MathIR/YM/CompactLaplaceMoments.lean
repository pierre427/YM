import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
set_option maxHeartbeats 900000

open MeasureTheory Filter Set Metric
open scoped Topology

namespace MathIR.YM.CompactLaplaceMoments
noncomputable section

theorem hasDerivAt_integral_weight_mul_exp {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (H A : X → ℝ) (hH : Continuous H) (hA : Continuous A) (β : ℝ) :
    HasDerivAt (fun b : ℝ => ∫ x, H x * Real.exp (b*A x) ∂μ)
      (∫ x, H x * (Real.exp (β*A x)*A x) ∂μ) β := by
  let F (b : ℝ) (x : X) := H x * Real.exp (b*A x)
  let F' (b : ℝ) (x : X) := H x * (Real.exp (b*A x)*A x)
  have hF (b : ℝ) : Continuous (F b) := hH.mul (Real.continuous_exp.comp (continuous_const.mul hA))
  have hF' : Continuous (Function.uncurry F') := (hH.comp continuous_snd).mul
    ((Real.continuous_exp.comp (continuous_fst.mul (hA.comp continuous_snd))).mul
      (hA.comp continuous_snd))
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := β-1) (b := β+1) |>.prod
    (isCompact_univ : IsCompact (Set.univ : Set X))).exists_bound_of_continuousOn hF'.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := Set.Icc (β-1) (β+1)) (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun b => (hF b).aestronglyMeasurable)
    ((hF β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun x b hb => hM (b,x) ⟨hb,Set.mem_univ x⟩)
    (integrable_const M) ?_).2
  apply ae_of_all
  intro x b _
  simpa only [F,F',id_eq,one_mul] using
    (((hasDerivAt_id b).mul_const (A x)).exp).const_mul (H x)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Successive real derivatives of a compact finite Laplace integral
insert successive powers of the same source. -/
theorem iteratedDeriv_integral_weight_mul_exp (μ : Measure X) [IsFiniteMeasure μ]
    (H A : X → ℝ) (hH : Continuous H) (hA : Continuous A) (n : ℕ) (β : ℝ) :
    iteratedDeriv n (fun b : ℝ => ∫ x, H x * Real.exp (b*A x) ∂μ) β =
      ∫ x, (H x * A x ^ n) * Real.exp (β*A x) ∂μ := by
  induction n generalizing β with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    rw [(hasDerivAt_integral_weight_mul_exp μ (fun x => H x * A x ^ n) A
      (hH.mul (hA.pow n)) hA β).deriv]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    rw [pow_succ]
    ring

theorem contDiff_integral_weight_mul_exp (μ : Measure X) [IsFiniteMeasure μ]
    (H A : X → ℝ) (hH : Continuous H) (hA : Continuous A) (n : ℕ) :
    ContDiff ℝ n (fun b : ℝ => ∫ x, H x * Real.exp (b*A x) ∂μ) := by
  induction n generalizing H with
  | zero =>
    have hd : Differentiable ℝ (fun b : ℝ => ∫ x, H x * Real.exp (b*A x) ∂μ) :=
      fun b => (hasDerivAt_integral_weight_mul_exp μ H A hH hA b).differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun b => (hasDerivAt_integral_weight_mul_exp μ H A hH hA b).differentiableAt,
      by simp, ?_⟩
    have hd : deriv (fun b : ℝ => ∫ x, H x * Real.exp (b*A x) ∂μ) =
        (fun b : ℝ => ∫ x, (H x * A x) * Real.exp (b*A x) ∂μ) := by
      funext b
      rw [(hasDerivAt_integral_weight_mul_exp μ H A hH hA b).deriv]
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    rw [hd]
    exact ih _ (hH.mul hA)

theorem iteratedDeriv_div_eq_of_zeros_below {F Z : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hF : ContDiff ℝ n F) (hZ : ContDiff ℝ n Z) (hNZ : ∀ y, Z y ≠ 0)
    (hzero : ∀ j < n, iteratedDeriv j F x = 0) :
    iteratedDeriv n (F / Z) x = iteratedDeriv n F x / Z x := by
  let G := F / Z
  have hG : ContDiff ℝ n G := hF.div hZ hNZ
  have hprod : G * Z = F := by
    funext y
    exact div_mul_cancel₀ (F y) (hNZ y)
  have hall : ∀ k ≤ n, iteratedDeriv k G x = iteratedDeriv k F x / Z x := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hd := iteratedDeriv_mul (hG.of_le (by exact_mod_cast hk)).contDiffAt
        (hZ.of_le (by exact_mod_cast hk)).contDiffAt (x := x)
      rw [hprod, Finset.sum_eq_single k] at hd
      · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero] at hd
        exact (eq_div_iff (hNZ x)).2 hd.symm
      · intro j hj hne
        have hjk : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
        rw [ih j hjk (hjk.le.trans hk), hzero j (hjk.trans_le hk), zero_div, mul_zero, zero_mul]
      · simp
  exact hall n le_rfl

#print axioms iteratedDeriv_integral_weight_mul_exp
#print axioms contDiff_integral_weight_mul_exp
#print axioms iteratedDeriv_div_eq_of_zeros_below
end
end MathIR.YM.CompactLaplaceMoments
