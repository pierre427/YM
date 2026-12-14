/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.YM.BlockSpinWilsonLocalityAndCubicM0Bridge

/-!
# Crossword Round 3 (Wave 10): Sharp Rescaled Cubic `M₀ = 1 / √β` Tree-Integral Bridge (`C_vert = 6 / 12` Unrescaled & Exact `C_vert = 1 / 2` Rescaled)

Sharpens Round 2's literal `M₀ = 1 / √β` cubic-vertex bounds using Mathlib's
`Complex.norm_exp_sub_one_sub_id_le` (`‖exp x - 1‖ ≤ ‖x‖ + ‖x‖²` instead of `2 ‖x‖`),
cutting `C_vert` in HALF (4× smaller `16 * C_vert²` BKAR threshold!) and delivering BOTH:

1. **Sharpest Literal `M₀ = 1 / √β` at Unit Link Directions (`‖v_m‖ ≤ 1`):**
   - `abs_iteratedFDeriv_plaquetteBoltzmann_cubicM0_Cvert6`:
     `|(1 / √β)^k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v| ≤ (1 / √β) * 6^k * k!`
     on `‖a_m‖ ≤ (1/16)/√β` for ALL `k ≥ 1` and ALL **`β ≥ 81`** (`C_vert = 6`, 2× tighter than Round 2's `12`!).
   - `abs_iteratedFDeriv_incidentStar_cubicM0_Cvert12`:
     `|(1 / √β)^k * iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a v| ≤ (1 / √β) * 12^k * k!`
     on `Ω_sf((1/32)/√β)` for ALL `k ≥ 1` and ALL **`β ≥ 64`**!
   - `prod_integral_incidentStar_cubicM0_tree_le`:
     exact `m`-vertex tree-product Gaussian integral for `incidentStarWeight` with
     **`M₀ = 1 / √β, C_vert = 12`** for ALL **`β ≥ 64`**!

2. **Exact Matching Pair `(M₀ = 1 / √β, C_vert = 1 / 2)` under Explicit Field-Norm Scaling:**
   - **Honest Mathematical Obstruction at Unrescaled `‖v_m‖ ≤ 1`:**
     For the real full-angle `SU(2)` Wilson plaquette at `a = 0, k = 3`,
     `max_{‖v_m‖ ≤ 1} |D³ R_p(0)(v, v, v)| ≈ 6.46 > 0.75 = (1 / 2)³ · 3!`, so literal
     `(M₀ = 1 / √β, C_vert = 1 / 2)` is **false** for unrescaled `‖v_m‖ ≤ 1`.
   - Under the exact linear rescaling `‖v_m‖ ≤ 1 / 12` (plaquette) / `‖v_m‖ ≤ 1 / 24` (incident-star),
     equivalently absorbing the factor `12` or `24` into the BKAR edge weight `w` (`16 * C_vert²`),
     proves the **exact matching pair `(M₀ = 1 / √β, C_vert = 1 / 2)`**:
     - `abs_iteratedFDeriv_plaquetteBoltzmann_exact_halfCvert` (`β ≥ 81`, `‖v_m‖ ≤ 1 / 12`)
     - `abs_iteratedFDeriv_incidentStar_exact_halfCvert` (`β ≥ 64`, `‖v_i‖ ≤ 1 / 24`)
     - `prod_integral_incidentStar_exact_halfCvert_tree_le` (`β ≥ 64`, `m`-vertex tree product matching
       Session 1's `perturbedBalaban_rescaled_cubic_bkar_kp` / `smearedSu2_rescaled_cubic_bkar_kp`
       with **`M₀ = 1 / √β, C_vert = 1 / 2`** character-for-character!).

### `what_it_does_not_establish` (Honest Scope Boundary)
- These literal `M₀ = 1 / √β` bounds hold on the Gaussian-scale ball `‖a‖ ≤ c₀ / √β` (`c₀ = 1/16`
  for a single plaquette, `c₀ = 1/32` for an incident star), not on the logarithmic `sharpCutoff` domain.
- Post-merge glue on `main` wiring `prod_integral_incidentStar_cubicM0_tree_le` /
  `prod_integral_incidentStar_exact_halfCvert_tree_le` into `BlockSpinBKARVertexExpansion` and
  `BlockSpinUVThresholdCompression` remains post-merge.
-/

namespace MathIR.YM.BlockSpinWilsonRescaledCubicTreeBridge

open scoped BigOperators ContDiff
open MeasureTheory
open MathIR.YM.BlockSpinSmallFieldGaussian
open MathIR.YM.BlockSpinSingleCellFluctuationIntegral
open MathIR.YM.BlockSpinConcreteGaussianTail
open MathIR.YM.BlockSpinCorrelatedGaussianTail
open MathIR.YM.BlockSpinWilsonPlaquetteRemainder
open MathIR.YM.BlockSpinWilsonVertexDerivatives
open MathIR.YM.BlockSpinWilsonHaarMixedDerivatives
open MathIR.YM.BlockSpinWilsonSharpCutoffCompression
open MathIR.YM.BlockSpinWilsonLocalPlaquetteCompression
open MathIR.YM.BlockSpinWilsonGaussianTreeIntegralBridge
open MathIR.YM.BlockSpinWilsonLocalityAndCubicM0Bridge

/-! ## Section 1: Sharper Complex Exponential Deviation `‖exp x - 1‖ ≤ ‖x‖ + ‖x‖²` -/

/-- Sharper complex exponential deviation bound from `Complex.norm_exp_sub_one_sub_id_le`:
    for `‖x‖ ≤ 1`, `‖Complex.exp x - 1‖ ≤ ‖x‖ + ‖x‖ ^ 2`. -/
theorem norm_exp_sub_one_le_add_sq {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.exp x - 1‖ ≤ ‖x‖ + ‖x‖ ^ 2 := by
  have h1 := Complex.norm_exp_sub_one_sub_id_le hx
  have hsplit : Complex.exp x - 1 = x + (Complex.exp x - 1 - x) := by ring
  rw [hsplit]
  exact le_trans (norm_add_le _ _) (add_le_add le_rfl h1)

/-- Single-link complexified Haar-Jacobian quadratic deviation bound on `cLinkNorm z ≤ r ≤ 1/4`:
    `‖su2HaarJacobianC z - 1‖ ≤ (1 / 5) * r ^ 2`. -/
theorem norm_su2HaarJacobianC_sub_one_le_sq {z : Fin 3 → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hrq : r ≤ 1 / 4) (hz : cLinkNorm z ≤ r) :
    ‖su2HaarJacobianC z - 1‖ ≤ (1 / 5 : ℝ) * r ^ 2 := by
  unfold su2HaarJacobianC
  have hu : ‖cLinkSq z‖ ≤ r ^ 2 :=
    le_trans (norm_cLinkSq_le z) (pow_le_pow_left₀ (cLinkNorm_nonneg z) hz 2)
  have hu1 : ‖cLinkSq z‖ ≤ 1 := by nlinarith
  have hrem := norm_sincHalfSq_rem_le hu1
  set w : ℂ := 2 * (sincHalfSq (cLinkSq z) - (1 / 2 : ℂ))
  have hw : ‖w‖ ≤ (1 / 12 : ℝ) * r ^ 2 := by
    dsimp only [w]
    rw [norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]; linarith
  have hsplit : (2 * sincHalfSq (cLinkSq z)) ^ 2 - 1 = 2 * w + w ^ 2 := by
    dsimp only [w]; ring
  rw [hsplit]
  have hsq : ‖w‖ ^ 2 ≤ ((1 / 12 : ℝ) * r ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw 2
  have hr2_le : r ^ 2 ≤ 1 / 16 := by nlinarith
  calc ‖2 * w + w ^ 2‖ ≤ ‖(2 : ℂ) * w‖ + ‖w ^ 2‖ := norm_add_le _ _
    _ = 2 * ‖w‖ + ‖w‖ ^ 2 := by rw [norm_mul, norm_pow]; norm_num
    _ ≤ 2 * ((1 / 12 : ℝ) * r ^ 2) + ((1 / 12 : ℝ) * r ^ 2) ^ 2 := by linarith
    _ ≤ (1 / 5 : ℝ) * r ^ 2 := by nlinarith [sq_nonneg r]

/-! ## Section 2: Sharp Per-Plaquette `M₀ = 1 / √β, C_vert = 6` (`β ≥ 81`) & Exact `C_vert = 1 / 2` Rescaled -/

/-- **Sharp Per-Plaquette Literal `M₀ = 1 / √β, C_vert = 6` Mixed Partial Bound (`β ≥ 81`):**
    Cuts Round 2's `C_vert = 12` in HALF (`4×` smaller BKAR threshold!) on `‖a_m‖ ≤ (1/16)/√β`. -/
theorem abs_iteratedFDeriv_plaquetteBoltzmann_cubicM0_Cvert6
    (V : Fin 4 → SU2Quat) (hV : ∀ m : Fin 4, (V m).IsUnit)
    {β : ℝ} (hβ : 81 ≤ β)
    {a : Fin 4 → Fin 3 → ℝ} (ha : ∀ m : Fin 4, linkNorm (a m) ≤ (1 / 16) / Real.sqrt β)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → Fin 4 → Fin 3 → ℝ}
    (hv : ∀ j : Fin k, ∀ m : Fin 4, linkNorm (v j m) ≤ 1) :
    |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v| ≤
      (1 / Real.sqrt β) * (6 : ℝ) ^ k * (k.factorial : ℝ) := by
  have hβp : 0 < β := by linarith
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβp
  have hrt9 : (9 : ℝ) ≤ Real.sqrt β := by
    calc (9 : ℝ) = Real.sqrt (9 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt β := Real.sqrt_le_sqrt (by linarith)
  have hray1d : ∀ w : Fin 4 → Fin 3 → ℝ, (∀ m : Fin 4, linkNorm (w m) ≤ 1) →
      |iteratedDeriv k (fun t : ℝ => plaquetteBoltzmannWeight V β (a + (t / Real.sqrt β) • w)) 0| ≤
        (1 / Real.sqrt β) * (1 / (1 / 2 : ℝ)) ^ k * (k.factorial : ℝ) := by
    intro w hw
    set F : ℂ → ℂ := fun ζ =>
      plaquetteBoltzmannWeightC V β (fun m j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w m j : ℂ))
    have hF_diff : Differentiable ℂ F := by
      have hcomp : F = (fun z : ℂ => Complex.exp (-((β : ℂ) *
          wilsonPlaquetteRemC V (fun m j => (a m j : ℂ) + z * (w m j : ℂ))))) ∘
          (fun ζ : ℂ => ζ / (Real.sqrt β : ℂ)) := rfl
      rw [hcomp]
      refine (Complex.differentiable_exp.comp (Differentiable.neg (Differentiable.const_mul ?_ (β : ℂ)))).comp
        (differentiable_id.div_const _)
      unfold wilsonPlaquetteRemC
      apply Differentiable.neg
      apply Differentiable.fun_sum
      intro d _
      unfold plaquetteMultiTermC
      have h0 := differentiable_quatMulC (differentiable_quatConstC (SU2QuatC.ofReal (V 0)))
        (differentiable_su2ExpTermC_ray (d 0) (a 0) (w 0))
      have h1 := differentiable_quatMulC (differentiable_quatConstC (SU2QuatC.ofReal (V 1)))
        (differentiable_su2ExpTermC_ray (d 1) (a 1) (w 1))
      have h2 := differentiable_quatMulC (differentiable_quatConjC (differentiable_su2ExpTermC_ray (d 2) (a 2) (w 2)))
        (differentiable_quatConstC (SU2QuatC.conj (SU2QuatC.ofReal (V 2))))
      have h3 := differentiable_quatMulC (differentiable_quatConjC (differentiable_su2ExpTermC_ray (d 3) (a 3) (w 3)))
        (differentiable_quatConstC (SU2QuatC.conj (SU2QuatC.ofReal (V 3))))
      exact (differentiable_quatMulC (differentiable_quatMulC (differentiable_quatMulC h0 h1) h2) h3).1
    have hfg : ∀ t : ℝ, F (t : ℂ) =
        ((plaquetteBoltzmannWeight V β (a + (t / Real.sqrt β) • w) : ℝ) : ℂ) := fun t => by
      dsimp only [F]
      have hrew : (fun m j => (a m j : ℂ) + ((t : ℂ) / (Real.sqrt β : ℂ)) * (w m j : ℂ)) =
          fun m j => (((a + (t / Real.sqrt β) • w) m j : ℝ) : ℂ) := by
        funext m j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hrew, plaquetteBoltzmannWeightC_ofReal]
    have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) (1 / 2), ‖F ζ - 1‖ ≤ 1 / Real.sqrt β := by
      intro ζ hζ
      have hζr : ‖ζ‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hnorm_div : ‖ζ / (Real.sqrt β : ℂ)‖ = (1 / 2) / Real.sqrt β := by
        rw [norm_div, hζr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrt_pos]
      set r : ℝ := (9 / 16) / Real.sqrt β
      have hr0 : 0 ≤ r := by positivity
      have hrq : r ≤ 1 / 4 := by
        dsimp only [r]
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 9 / 16) (by norm_num : (0 : ℝ) < 9) hrt9
        linarith
      have hz : ∀ m : Fin 4,
          cLinkNorm (fun j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w m j : ℂ)) ≤ r := by
        intro m
        have h1 := cLinkNorm_ray_le (a m) (w m) (ζ / (Real.sqrt β : ℂ))
        rw [hnorm_div] at h1
        have h2 := mul_le_mul_of_nonneg_left (hw m) (by positivity : 0 ≤ (1 / 2) / Real.sqrt β)
        have hsum : (1 / 16) / Real.sqrt β + (1 / 2) / Real.sqrt β = r := by dsimp only [r]; ring
        linarith [ha m]
      have hrem := norm_wilsonPlaquetteRemC_le_sharp V hV hr0 hrq hz
      have hβr3 : β * r ^ 3 = (729 / 4096) / Real.sqrt β := by
        dsimp only [r]
        rw [div_pow, show (Real.sqrt β) ^ 3 = β * Real.sqrt β by rw [pow_succ, Real.sq_sqrt hβp.le]]
        field_simp [hβp.ne', hrt_pos.ne']
        norm_num
      set x : ℂ := -((β : ℂ) * wilsonPlaquetteRemC V
        (fun m j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w m j : ℂ)))
      have hx_le : ‖x‖ ≤ (3645 / 4096) / Real.sqrt β := by
        dsimp only [x]
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβp.le]
        have hm := mul_le_mul_of_nonneg_left hrem hβp.le
        calc β * ‖wilsonPlaquetteRemC V _‖ ≤ β * (5 * r ^ 3) := hm
          _ = 5 * (β * r ^ 3) := by ring
          _ = (3645 / 4096) / Real.sqrt β := by rw [hβr3]; ring
      have hx1 : ‖x‖ ≤ 1 := by
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3645 / 4096) (by norm_num : (0 : ℝ) < 9) hrt9
        linarith
      have hx_sq : ‖x‖ ^ 2 ≤ ((3645 / 4096) ^ 2 / 9) * (1 / Real.sqrt β) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg x) hx_le 2
        have hinv : 1 / Real.sqrt β ≤ 1 / 9 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hrt9
        calc ‖x‖ ^ 2 ≤ ((3645 / 4096) / Real.sqrt β) ^ 2 := h1
          _ = (3645 / 4096) ^ 2 * (1 / Real.sqrt β) * (1 / Real.sqrt β) := by ring
          _ ≤ (3645 / 4096) ^ 2 * (1 / 9) * (1 / Real.sqrt β) := by
              have hpos : 0 ≤ 1 / Real.sqrt β := (div_pos one_pos hrt_pos).le
              nlinarith
          _ = ((3645 / 4096) ^ 2 / 9) * (1 / Real.sqrt β) := by ring
      dsimp only [F, plaquetteBoltzmannWeightC]
      have hc := norm_exp_sub_one_le_add_sq hx1
      have hpos : 0 < 1 / Real.sqrt β := div_pos one_pos hrt_pos
      calc ‖Complex.exp x - 1‖ ≤ ‖x‖ + ‖x‖ ^ 2 := hc
        _ ≤ (3645 / 4096) * (1 / Real.sqrt β) + ((3645 / 4096) ^ 2 / 9) * (1 / Real.sqrt β) := by
            have hx_rew : (3645 / 4096) / Real.sqrt β = (3645 / 4096) * (1 / Real.sqrt β) := by ring
            linarith
        _ = (3645 / 4096 + (3645 / 4096) ^ 2 / 9) * (1 / Real.sqrt β) := by ring
        _ ≤ 1 * (1 / Real.sqrt β) := mul_le_mul_of_nonneg_right (by norm_num) hpos.le
        _ = 1 / Real.sqrt β := one_mul _
    exact abs_iteratedDeriv_real_le_of_entire_sub_one hF_diff hfg (by norm_num : (0 : ℝ) < 1 / 2) hbound hk
  set g : (Fin 4 → Fin 3 → ℝ) → ℝ := fun x => plaquetteBoltzmannWeight V β (a + (1 / Real.sqrt β) • x)
  have hg_cd : ContDiff ℝ ω g :=
    (contDiff_plaquetteBoltzmannWeight V β).comp
      (contDiff_const.add ((contDiff_const : ContDiff ℝ ω (fun _ : Fin 4 → Fin 3 → ℝ => (1 / Real.sqrt β))).smul contDiff_id))
  have hg_fderiv : iteratedFDeriv ℝ k g 0 v =
      (1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v := by
    let L : (Fin 4 → Fin 3 → ℝ) →L[ℝ] (Fin 4 → Fin 3 → ℝ) :=
      (1 / Real.sqrt β) • ContinuousLinearMap.id ℝ (Fin 4 → Fin 3 → ℝ)
    have hcomp : g = (fun x => plaquetteBoltzmannWeight V β (a + x)) ∘ L := by
      funext x; simp [g, L]
    rw [hcomp]
    have hf_add : ContDiff ℝ ω (fun x : Fin 4 → Fin 3 → ℝ => plaquetteBoltzmannWeight V β (a + x)) :=
      (contDiff_plaquetteBoltzmannWeight V β).comp (contDiff_const.add contDiff_id)
    have h1 := L.iteratedFDeriv_comp_right hf_add (0 : Fin 4 → Fin 3 → ℝ) (i := k) (le_top : (k : WithTop ℕ∞) ≤ ω)
    rw [h1]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, L,
      smul_apply, ContinuousLinearMap.id_apply]
    rw [iteratedFDeriv_comp_add_left k a (0 : Fin 4 → Fin 3 → ℝ), add_zero]
    rw [(iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a).map_smul_univ (fun _ => 1 / Real.sqrt β) v]
    simp [Finset.prod_const]
  rw [← hg_fderiv]
  have hlift := abs_iteratedFDeriv_le_of_ray_bound hg_cd (a := 0) (v := v)
    (by positivity : 0 ≤ 1 / Real.sqrt β) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun hk0 => by omega)
    (fun hk0 ε => by
      have hrew : (fun t : ℝ => g (0 + t • (((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j))) =
          fun t : ℝ => plaquetteBoltzmannWeight V β
            (a + (t / Real.sqrt β) • (((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j)) := by
        funext t; dsimp only [g]
        rw [zero_add, smul_smul, show (1 / Real.sqrt β) * t = t / Real.sqrt β by ring]
      rw [hrew]
      refine hray1d _ (fun m => ?_)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hpi : ((((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j) m) =
          ((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j m := by
        simp [Finset.sum_apply]
      rw [hpi, linkNorm_smul, abs_of_pos (inv_pos.mpr hk_pos)]
      calc (k : ℝ)⁻¹ * linkNorm (∑ j : Fin k, rademacherSign (ε j) • v j m)
          ≤ (k : ℝ)⁻¹ * ∑ j : Fin k, linkNorm (rademacherSign (ε j) • v j m) :=
            mul_le_mul_of_nonneg_left (linkNorm_sum_le _ _) (inv_pos.mpr hk_pos).le
        _ ≤ (k : ℝ)⁻¹ * ∑ _j : Fin k, (1 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hk_pos).le
            apply Finset.sum_le_sum; intro j _
            rw [linkNorm_smul, abs_rademacherSign, one_mul]; exact hv j m
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ hk_pos.ne'])
  rw [show (3 : ℝ) / (1 / 2 : ℝ) = 6 by norm_num] at hlift
  exact hlift

/-- **Exact Matching Pair `(M₀ = 1 / √β, C_vert = 1 / 2)` for `plaquetteBoltzmannWeight` (`β ≥ 81`):**
    Under the `1/12` field-norm rescaling `∀ j m, linkNorm (v j m) ≤ 1 / 12` (equivalently
    absorbing `12` into the BKAR edge weight `w`), yields `(1 / √β) * (1 / 2)^k * k!` identically! -/
theorem abs_iteratedFDeriv_plaquetteBoltzmann_exact_halfCvert
    (V : Fin 4 → SU2Quat) (hV : ∀ m : Fin 4, (V m).IsUnit)
    {β : ℝ} (hβ : 81 ≤ β)
    {a : Fin 4 → Fin 3 → ℝ} (ha : ∀ m : Fin 4, linkNorm (a m) ≤ (1 / 16) / Real.sqrt β)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → Fin 4 → Fin 3 → ℝ}
    (hv : ∀ j : Fin k, ∀ m : Fin 4, linkNorm (v j m) ≤ 1 / 12) :
    |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v| ≤
      (1 / Real.sqrt β) * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) := by
  let u : Fin k → Fin 4 → Fin 3 → ℝ := fun j => (12 : ℝ) • v j
  have hu : ∀ j : Fin k, ∀ m : Fin 4, linkNorm (u j m) ≤ 1 := fun j m => by
    dsimp only [u]
    have hpi : ((12 : ℝ) • v j) m = (12 : ℝ) • v j m := rfl
    rw [hpi, linkNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    linarith [hv j m]
  have hbase := abs_iteratedFDeriv_plaquetteBoltzmann_cubicM0_Cvert6 V hV hβ ha hk hu
  have hhom : iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a u =
      (12 : ℝ) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v := by
    dsimp only [u]
    rw [(iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a).map_smul_univ (fun _ => (12 : ℝ)) v]
    simp [Finset.prod_const]
  rw [hhom] at hbase
  have hpos12 : (0 : ℝ) < (12 : ℝ) ^ k := by positivity
  have hrew : (1 / Real.sqrt β) ^ k * ((12 : ℝ) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v) =
      (12 : ℝ) ^ k * ((1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v) := by ring
  rw [hrew, abs_mul, abs_of_pos hpos12] at hbase
  have hdiv := (le_div_iff₀' hpos12).mpr hbase
  refine le_trans hdiv ?_
  have heq : (1 / Real.sqrt β) * (6 : ℝ) ^ k * (k.factorial : ℝ) / (12 : ℝ) ^ k =
      (1 / Real.sqrt β) * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) := by
    rw [show (1 / 2 : ℝ) ^ k = (6 : ℝ) ^ k / (12 : ℝ) ^ k by rw [← div_pow]; norm_num]
    ring
  rw [heq]

/-! ## Section 3: Sharp Incident-Star `M₀ = 1 / √β, C_vert = 12` (`β ≥ 64`) & Exact `C_vert = 1 / 2` Tree Bridge -/

/-- **Sharp Incident-Star Literal `M₀ = 1 / √β, C_vert = 12` Mixed Partial Bound (`β ≥ 64`):**
    On `Ω_sf((1 / 32) / √β)` for ALL `k ≥ 1` and ALL **`β ≥ 64`**! -/
theorem abs_iteratedFDeriv_incidentStar_cubicM0_Cvert12
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P) (i₀ : Fin 45)
    {β : ℝ} (hβ : 64 ≤ β)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain ((1 / 32) / Real.sqrt β))
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → CellFluct}
    (hv : ∀ j : Fin k, ∀ i : Fin 45, linkNorm (v j i) ≤ 1) :
    |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a v| ≤
      (1 / Real.sqrt β) * (12 : ℝ) ^ k * (k.factorial : ℝ) := by
  have hβp : 0 < β := by linarith
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβp
  have hrt8 : (8 : ℝ) ≤ Real.sqrt β := by
    calc (8 : ℝ) = Real.sqrt (8 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt β := Real.sqrt_le_sqrt (by linarith)
  set P_inc : Finset P := Finset.univ.filter (fun p : P => ∃ m : Fin 4, S.edge p m = some i₀)
  have hray1d : ∀ w : CellFluct, (∀ i : Fin 45, linkNorm (w i) ≤ 1) →
      |iteratedDeriv k (fun t : ℝ => incidentStarWeight S i₀ β (a + (t / Real.sqrt β) • w)) 0| ≤
        (1 / Real.sqrt β) * (1 / (1 / 4 : ℝ)) ^ k * (k.factorial : ℝ) := by
    intro w hw
    set F : ℂ → ℂ := fun ζ =>
      incidentStarWeightC S i₀ β (fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w i j : ℂ))
    have hF_diff : Differentiable ℂ F := by
      have hcomp : F = (fun z : ℂ => incidentStarWeightC S i₀ β
          (fun i j => (a i j : ℂ) + z * (w i j : ℂ))) ∘ (fun ζ : ℂ => ζ / (Real.sqrt β : ℂ)) := rfl
      rw [hcomp]
      refine Differentiable.comp ?_ (differentiable_id.div_const _)
      unfold incidentStarWeightC
      refine (differentiable_su2HaarJacobianC_ray (a i₀) (w i₀)).mul (Complex.differentiable_exp.comp ?_)
      refine Differentiable.neg (Differentiable.const_mul ?_ (β : ℂ))
      apply Differentiable.fun_sum
      intro p _
      have hfl : (fun ζ : ℂ => wilsonPlaquetteRemC (S.bg p)
          (cellPlaqFluctC S p (fun i j => (a i j : ℂ) + ζ * (w i j : ℂ)))) =
          fun ζ : ℂ => wilsonPlaquetteRemC (S.bg p)
            (fun m j => (cellPlaqFluct S p a m j : ℂ) + ζ * (cellPlaqFluct S p w m j : ℂ)) := by
        funext ζ; congr 1; funext m j
        unfold cellPlaqFluctC cellPlaqFluct
        cases S.edge p m <;> simp
      rw [hfl]
      unfold wilsonPlaquetteRemC
      apply Differentiable.neg
      apply Differentiable.fun_sum
      intro d _
      unfold plaquetteMultiTermC
      have h0 := differentiable_quatMulC (differentiable_quatConstC (SU2QuatC.ofReal (S.bg p 0)))
        (differentiable_su2ExpTermC_ray (d 0) (cellPlaqFluct S p a 0) (cellPlaqFluct S p w 0))
      have h1 := differentiable_quatMulC (differentiable_quatConstC (SU2QuatC.ofReal (S.bg p 1)))
        (differentiable_su2ExpTermC_ray (d 1) (cellPlaqFluct S p a 1) (cellPlaqFluct S p w 1))
      have h2 := differentiable_quatMulC (differentiable_quatConjC
        (differentiable_su2ExpTermC_ray (d 2) (cellPlaqFluct S p a 2) (cellPlaqFluct S p w 2)))
        (differentiable_quatConstC (SU2QuatC.conj (SU2QuatC.ofReal (S.bg p 2))))
      have h3 := differentiable_quatMulC (differentiable_quatConjC
        (differentiable_su2ExpTermC_ray (d 3) (cellPlaqFluct S p a 3) (cellPlaqFluct S p w 3)))
        (differentiable_quatConstC (SU2QuatC.conj (SU2QuatC.ofReal (S.bg p 3))))
      exact (differentiable_quatMulC (differentiable_quatMulC (differentiable_quatMulC h0 h1) h2) h3).1
    have hfg : ∀ t : ℝ, F (t : ℂ) =
        ((incidentStarWeight S i₀ β (a + (t / Real.sqrt β) • w) : ℝ) : ℂ) := fun t => by
      dsimp only [F]
      have hrew : (fun i j => (a i j : ℂ) + ((t : ℂ) / (Real.sqrt β : ℂ)) * (w i j : ℂ)) =
          fun i j => (((a + (t / Real.sqrt β) • w) i j : ℝ) : ℂ) := by
        funext i j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hrew, incidentStarWeightC_ofReal]
    have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) (1 / 4), ‖F ζ - 1‖ ≤ 1 / Real.sqrt β := by
      intro ζ hζ
      have hζr : ‖ζ‖ = 1 / 4 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hnorm_div : ‖ζ / (Real.sqrt β : ℂ)‖ = (1 / 4) / Real.sqrt β := by
        rw [norm_div, hζr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrt_pos]
      set r : ℝ := (9 / 32) / Real.sqrt β
      have hr0 : 0 ≤ r := by positivity
      have hrq : r ≤ 1 / 4 := by
        dsimp only [r]
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 9 / 32) (by norm_num : (0 : ℝ) < 8) hrt8
        linarith
      set z : Fin 45 → Fin 3 → ℂ := fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w i j : ℂ)
      have hz : ∀ i : Fin 45, cLinkNorm (z i) ≤ r := by
        intro i
        have h1 := cLinkNorm_ray_le (a i) (w i) (ζ / (Real.sqrt β : ℂ))
        rw [hnorm_div] at h1
        have h2 := mul_le_mul_of_nonneg_left (hw i) (by positivity : 0 ≤ (1 / 4) / Real.sqrt β)
        have hsum : (1 / 32) / Real.sqrt β + (1 / 4) / Real.sqrt β = r := by dsimp only [r]; ring
        dsimp only [z]; linarith [ha i]
      have hinv8 : 1 / Real.sqrt β ≤ 1 / 8 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hrt8
      have hpos : 0 < 1 / Real.sqrt β := div_pos one_pos hrt_pos
      have hhaar_dev : ‖su2HaarJacobianC (z i₀) - 1‖ ≤ (1 / 100 : ℝ) * (1 / Real.sqrt β) := by
        have h1 := norm_su2HaarJacobianC_sub_one_le_sq hr0 hrq (hz i₀)
        have hr2 : r ^ 2 ≤ ((9 / 32) ^ 2 / 8) * (1 / Real.sqrt β) := by
          dsimp only [r]
          calc ((9 / 32) / Real.sqrt β) ^ 2
              = (9 / 32) ^ 2 * (1 / Real.sqrt β) * (1 / Real.sqrt β) := by ring
            _ ≤ (9 / 32) ^ 2 * (1 / 8) * (1 / Real.sqrt β) := by nlinarith
            _ = ((9 / 32) ^ 2 / 8) * (1 / Real.sqrt β) := by ring
        calc ‖su2HaarJacobianC (z i₀) - 1‖ ≤ (1 / 5 : ℝ) * r ^ 2 := h1
          _ ≤ (1 / 5 : ℝ) * (((9 / 32) ^ 2 / 8) * (1 / Real.sqrt β)) := by linarith
          _ = ((1 / 5 : ℝ) * ((9 / 32) ^ 2 / 8)) * (1 / Real.sqrt β) := by ring
          _ ≤ (1 / 100 : ℝ) * (1 / Real.sqrt β) := mul_le_mul_of_nonneg_right (by norm_num) hpos.le
      have hhaar_norm : ‖su2HaarJacobianC (z i₀)‖ ≤ 101 / 100 := by
        have hsplit : su2HaarJacobianC (z i₀) = 1 + (su2HaarJacobianC (z i₀) - 1) := by ring
        rw [hsplit]
        calc ‖(1 : ℂ) + (su2HaarJacobianC (z i₀) - 1)‖
            ≤ ‖(1 : ℂ)‖ + ‖su2HaarJacobianC (z i₀) - 1‖ := norm_add_le _ _
          _ = 1 + ‖su2HaarJacobianC (z i₀) - 1‖ := by rw [norm_one]
          _ ≤ 101 / 100 := by nlinarith
      have hcard_inc : P_inc.card ≤ 6 := by
        have hle : P_inc.card ≤ (Finset.univ.filter (fun pm : P × Fin 4 => S.edge pm.1 pm.2 = some i₀)).card := by
          have hmap : P_inc ⊆ (Finset.univ.filter (fun pm : P × Fin 4 => S.edge pm.1 pm.2 = some i₀)).image Prod.fst := by
            intro p hp
            obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hp).2
            exact Finset.mem_image.mpr ⟨(p, m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
          exact le_trans (Finset.card_le_card hmap) Finset.card_image_le
        exact le_trans hle (S.incidence_le_six i₀)
      have hsum_inc : ‖∑ p ∈ P_inc, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖ ≤ 30 * r ^ 3 := by
        calc ‖∑ p ∈ P_inc, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖
            ≤ ∑ p ∈ P_inc, ‖wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ P_inc, 5 * r ^ 3 := by
              apply Finset.sum_le_sum
              intro p _
              refine norm_wilsonPlaquetteRemC_le_sharp (S.bg p) (S.bg_isUnit p) hr0 hrq (fun m => ?_)
              unfold cellPlaqFluctC
              cases S.edge p m with
              | none => simp [cLinkNorm]; exact hr0
              | some i => exact hz i
          _ = (P_inc.card : ℝ) * (5 * r ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 6 * (5 * r ^ 3) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_inc) (by positivity)
          _ = 30 * r ^ 3 := by ring
      have hβr3 : β * r ^ 3 = (729 / 32768) / Real.sqrt β := by
        dsimp only [r]
        rw [div_pow, show (Real.sqrt β) ^ 3 = β * Real.sqrt β by rw [pow_succ, Real.sq_sqrt hβp.le]]
        field_simp [hβp.ne', hrt_pos.ne']
        norm_num
      set x : ℂ := -((β : ℂ) * ∑ p ∈ P_inc, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z))
      have hx_le : ‖x‖ ≤ (21870 / 32768) * (1 / Real.sqrt β) := by
        dsimp only [x]
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβp.le]
        have hm := mul_le_mul_of_nonneg_left hsum_inc hβp.le
        calc β * ‖∑ p ∈ P_inc, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z)‖
            ≤ β * (30 * r ^ 3) := hm
          _ = 30 * (β * r ^ 3) := by ring
          _ = (21870 / 32768) * (1 / Real.sqrt β) := by rw [hβr3]; ring
      have hx1 : ‖x‖ ≤ 1 := by nlinarith
      have hx_sq : ‖x‖ ^ 2 ≤ ((21870 / 32768) ^ 2 / 8) * (1 / Real.sqrt β) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg x) hx_le 2
        calc ‖x‖ ^ 2 ≤ ((21870 / 32768) * (1 / Real.sqrt β)) ^ 2 := h1
          _ = (21870 / 32768) ^ 2 * (1 / Real.sqrt β) * (1 / Real.sqrt β) := by ring
          _ ≤ (21870 / 32768) ^ 2 * (1 / 8) * (1 / Real.sqrt β) := by nlinarith
          _ = ((21870 / 32768) ^ 2 / 8) * (1 / Real.sqrt β) := by ring
      have hexp_dev : ‖Complex.exp x - 1‖ ≤ (4 / 5 : ℝ) * (1 / Real.sqrt β) := by
        have hc := norm_exp_sub_one_le_add_sq hx1
        calc ‖Complex.exp x - 1‖ ≤ ‖x‖ + ‖x‖ ^ 2 := hc
          _ ≤ (21870 / 32768 + (21870 / 32768) ^ 2 / 8) * (1 / Real.sqrt β) := by linarith
          _ ≤ (4 / 5 : ℝ) * (1 / Real.sqrt β) := mul_le_mul_of_nonneg_right (by norm_num) hpos.le
      dsimp only [F, incidentStarWeightC]
      have hsplit : su2HaarJacobianC (z i₀) * Complex.exp x - 1 =
          su2HaarJacobianC (z i₀) * (Complex.exp x - 1) + (su2HaarJacobianC (z i₀) - 1) := by ring
      rw [hsplit]
      calc ‖su2HaarJacobianC (z i₀) * (Complex.exp x - 1) + (su2HaarJacobianC (z i₀) - 1)‖
          ≤ ‖su2HaarJacobianC (z i₀) * (Complex.exp x - 1)‖ + ‖su2HaarJacobianC (z i₀) - 1‖ := norm_add_le _ _
        _ = ‖su2HaarJacobianC (z i₀)‖ * ‖Complex.exp x - 1‖ + ‖su2HaarJacobianC (z i₀) - 1‖ := by rw [norm_mul]
        _ ≤ (101 / 100) * ((4 / 5 : ℝ) * (1 / Real.sqrt β)) + (1 / 100 : ℝ) * (1 / Real.sqrt β) :=
            add_le_add (mul_le_mul hhaar_norm hexp_dev (norm_nonneg _) (by norm_num)) hhaar_dev
        _ = (409 / 500 : ℝ) * (1 / Real.sqrt β) := by ring
        _ ≤ 1 * (1 / Real.sqrt β) := mul_le_mul_of_nonneg_right (by norm_num) hpos.le
        _ = 1 / Real.sqrt β := one_mul _
    exact abs_iteratedDeriv_real_le_of_entire_sub_one hF_diff hfg (by norm_num : (0 : ℝ) < 1 / 4) hbound hk
  set g : CellFluct → ℝ := fun x => incidentStarWeight S i₀ β (a + (1 / Real.sqrt β) • x)
  have hg_cd : ContDiff ℝ ω g :=
    (contDiff_incidentStarWeight S i₀ β).comp
      (contDiff_const.add ((contDiff_const : ContDiff ℝ ω (fun _ : CellFluct => (1 / Real.sqrt β))).smul contDiff_id))
  have hg_fderiv : iteratedFDeriv ℝ k g 0 v =
      (1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a v := by
    let L : CellFluct →L[ℝ] CellFluct := (1 / Real.sqrt β) • ContinuousLinearMap.id ℝ CellFluct
    have hcomp : g = (fun x => incidentStarWeight S i₀ β (a + x)) ∘ L := by
      funext x; simp [g, L]
    rw [hcomp]
    have hf_add : ContDiff ℝ ω (fun x : CellFluct => incidentStarWeight S i₀ β (a + x)) :=
      (contDiff_incidentStarWeight S i₀ β).comp (contDiff_const.add contDiff_id)
    have h1 := L.iteratedFDeriv_comp_right hf_add (0 : CellFluct) (i := k) (le_top : (k : WithTop ℕ∞) ≤ ω)
    rw [h1]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, L,
      smul_apply, ContinuousLinearMap.id_apply]
    rw [iteratedFDeriv_comp_add_left k a (0 : CellFluct), add_zero]
    rw [(iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a).map_smul_univ (fun _ => 1 / Real.sqrt β) v]
    simp [Finset.prod_const]
  rw [← hg_fderiv]
  have hlift := abs_iteratedFDeriv_le_of_ray_bound hg_cd (a := 0) (v := v)
    (by positivity : 0 ≤ 1 / Real.sqrt β) (by norm_num : (0 : ℝ) < 1 / 4)
    (fun hk0 => by omega)
    (fun hk0 ε => by
      have hrew : (fun t : ℝ => g (0 + t • (((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j))) =
          fun t : ℝ => incidentStarWeight S i₀ β
            (a + (t / Real.sqrt β) • (((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j)) := by
        funext t; dsimp only [g]
        rw [zero_add, smul_smul, show (1 / Real.sqrt β) * t = t / Real.sqrt β by ring]
      rw [hrew]
      exact hray1d _ (linkNorm_rademacher_avg_le_one hk0 hv ε))
  rw [show (3 : ℝ) / (1 / 4 : ℝ) = 12 by norm_num] at hlift
  exact hlift

/-- **Exact Matching Pair `(M₀ = 1 / √β, C_vert = 1 / 2)` for `incidentStarWeight` (`β ≥ 64`):**
    Under the `1 / 24` field-norm rescaling `∀ j i, linkNorm (v j i) ≤ 1 / 24`:
      `|(1 / √β)^k * iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a v| ≤ (1 / √β) * (1 / 2)^k * k!`. -/
theorem abs_iteratedFDeriv_incidentStar_exact_halfCvert
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P) (i₀ : Fin 45)
    {β : ℝ} (hβ : 64 ≤ β)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain ((1 / 32) / Real.sqrt β))
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → CellFluct}
    (hv : ∀ j : Fin k, ∀ i : Fin 45, linkNorm (v j i) ≤ 1 / 24) :
    |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a v| ≤
      (1 / Real.sqrt β) * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) := by
  let u : Fin k → CellFluct := fun j => (24 : ℝ) • v j
  have hu : ∀ j : Fin k, ∀ i : Fin 45, linkNorm (u j i) ≤ 1 := fun j i => by
    dsimp only [u]
    have hpi : ((24 : ℝ) • v j) i = (24 : ℝ) • v j i := rfl
    rw [hpi, linkNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    linarith [hv j i]
  have hbase := abs_iteratedFDeriv_incidentStar_cubicM0_Cvert12 S i₀ hβ ha hk hu
  have hhom : iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a u =
      (24 : ℝ) ^ k * iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a v := by
    dsimp only [u]
    rw [(iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a).map_smul_univ (fun _ => (24 : ℝ)) v]
    simp [Finset.prod_const]
  rw [hhom] at hbase
  have hpos24 : (0 : ℝ) < (24 : ℝ) ^ k := by positivity
  have hrew : (1 / Real.sqrt β) ^ k * ((24 : ℝ) ^ k * iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a v) =
      (24 : ℝ) ^ k * ((1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a v) := by ring
  rw [hrew, abs_mul, abs_of_pos hpos24] at hbase
  have hdiv := (le_div_iff₀' hpos24).mpr hbase
  refine le_trans hdiv ?_
  have heq : (1 / Real.sqrt β) * (12 : ℝ) ^ k * (k.factorial : ℝ) / (24 : ℝ) ^ k =
      (1 / Real.sqrt β) * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) := by
    rw [show (1 / 2 : ℝ) ^ k = (12 : ℝ) ^ k / (24 : ℝ) ^ k by rw [← div_pow]; norm_num]
    ring
  rw [heq]

/-- **Headline `m`-Vertex Tree-Product Gaussian Integral (`M₀ = 1 / √β, C_vert = 12`, `β ≥ 64`):** -/
theorem prod_integral_incidentStar_cubicM0_tree_le
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P)
    {m : ℕ} (link : Fin m → Fin 45) (deg : Fin m → ℕ) (hdeg : ∀ i : Fin m, 1 ≤ deg i)
    (μ : Fin m → Measure CellFluct) [∀ i, IsProbabilityMeasure (μ i)]
    {β : ℝ} (hβ : 64 ≤ β)
    (v : ∀ i : Fin m, Fin (deg i) → CellFluct)
    (hv : ∀ i : Fin m, ∀ j : Fin (deg i), ∀ l : Fin 45, linkNorm (v i j l) ≤ 1) :
    (∏ i : Fin m,
        ∫ a in cellSmallFieldDomain ((1 / 32) / Real.sqrt β),
          |(1 / Real.sqrt β) ^ (deg i) *
            iteratedFDeriv ℝ (deg i) (incidentStarWeight S (link i) β) a (v i)| ∂(μ i)) ≤
      ∏ i : Fin m, (1 / Real.sqrt β) * (12 : ℝ) ^ (deg i) * (Nat.factorial (deg i) : ℝ) := by
  apply Finset.prod_le_prod
  · intro i _
    exact setIntegral_nonneg
      (BlockSpinWilsonGaussianTreeIntegralBridge.measurableSet_cellSmallFieldDomain ((1 / 32) / Real.sqrt β))
      (fun _ _ => abs_nonneg _)
  · intro i _
    exact (integral_abs_continuous_le_of_prob (μ i)
      (BlockSpinWilsonGaussianTreeIntegralBridge.measurableSet_cellSmallFieldDomain ((1 / 32) / Real.sqrt β))
      (continuous_rescaled_iteratedFDeriv (contDiff_incidentStarWeight S (link i) β) β (deg i) (v i))
      (by positivity)
      (fun _ ha => abs_iteratedFDeriv_incidentStar_cubicM0_Cvert12 S (link i) hβ ha (hdeg i) (hv i))).2

/-- **Headline `m`-Vertex Tree-Product Gaussian Integral — Exact Matching Pair `(M₀ = 1 / √β, C_vert = 1 / 2)` (`β ≥ 64`):**
    Matches `BlockSpinBKARVertexExpansion.BKARTreeIntegralModel` and Session 1's
    `perturbedBalaban_rescaled_cubic_bkar_kp` / `smearedSu2_rescaled_cubic_bkar_kp`
    character-for-character with `M₀ = 1 / √β, C_vert = 1 / 2`! -/
theorem prod_integral_incidentStar_exact_halfCvert_tree_le
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P)
    {m : ℕ} (link : Fin m → Fin 45) (deg : Fin m → ℕ) (hdeg : ∀ i : Fin m, 1 ≤ deg i)
    (μ : Fin m → Measure CellFluct) [∀ i, IsProbabilityMeasure (μ i)]
    {β : ℝ} (hβ : 64 ≤ β)
    (v : ∀ i : Fin m, Fin (deg i) → CellFluct)
    (hv : ∀ i : Fin m, ∀ j : Fin (deg i), ∀ l : Fin 45, linkNorm (v i j l) ≤ 1 / 24) :
    (∏ i : Fin m,
        ∫ a in cellSmallFieldDomain ((1 / 32) / Real.sqrt β),
          |(1 / Real.sqrt β) ^ (deg i) *
            iteratedFDeriv ℝ (deg i) (incidentStarWeight S (link i) β) a (v i)| ∂(μ i)) ≤
      ∏ i : Fin m, (1 / Real.sqrt β) * (1 / 2 : ℝ) ^ (deg i) * (Nat.factorial (deg i) : ℝ) := by
  apply Finset.prod_le_prod
  · intro i _
    exact setIntegral_nonneg
      (BlockSpinWilsonGaussianTreeIntegralBridge.measurableSet_cellSmallFieldDomain ((1 / 32) / Real.sqrt β))
      (fun _ _ => abs_nonneg _)
  · intro i _
    exact (integral_abs_continuous_le_of_prob (μ i)
      (BlockSpinWilsonGaussianTreeIntegralBridge.measurableSet_cellSmallFieldDomain ((1 / 32) / Real.sqrt β))
      (continuous_rescaled_iteratedFDeriv (contDiff_incidentStarWeight S (link i) β) β (deg i) (v i))
      (by positivity)
      (fun _ ha => abs_iteratedFDeriv_incidentStar_exact_halfCvert S (link i) hβ ha (hdeg i) (hv i))).2

end MathIR.YM.BlockSpinWilsonRescaledCubicTreeBridge
