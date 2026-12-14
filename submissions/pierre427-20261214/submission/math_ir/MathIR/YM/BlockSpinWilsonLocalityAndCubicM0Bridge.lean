/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.YM.BlockSpinWilsonGaussianTreeIntegralBridge

/-!
# Crossword Round 2 (Wave 9): Local Incident-Star `M₀ = 1` Mixed-Derivative Compression & Explicit `M₀ = 1 / √β` Cubic-Vertex Bridge

Advances the `S3 → S1` BKAR Gaussian-integral bridge in two complementary directions:

1. **Explicit `M₀ = 1 / √β` Cubic-Vertex Amplitude (Snapping into S1's `rescaled_cubic_bkar_kp`):**
   - On the Gaussian-scale ball `∀ m, linkNorm (a m) ≤ (1 / 8) / √β` (`β ≥ 4`), proves
     `‖plaquetteBoltzmannWeightC V β z - 1‖ ≤ 1 / √β` on `Metric.sphere 0 (1 / 4)`, yielding
     the **exact literal `M₀ = 1 / √β` cubic-vertex derivative & Gaussian-integral bounds**:
     - `abs_iteratedFDeriv_plaquetteBoltzmann_cubicM0_gaussBall`:
       `|(1 / √β)^k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v| ≤ (1 / √β) * 12^k * k!`
       for ALL `k ≥ 1` and ALL **`β ≥ 4`**!
     - `integral_abs_iteratedFDeriv_plaquetteBoltzmann_cubicM0_gaussBall`:
       same bound integrated over ANY probability measure `μ` on the Gaussian ball!

2. **Local Incident-Star & Per-Plaquette `M₀ = 1` Compression on `sharpCutoff (1/4) β`:**
   - Proves `contDiff_incidentStarWeight : ContDiff ℝ ω (incidentStarWeight S i₀ β)` (real-analyticity
     of the local `≤ 6`-plaquette + single-link Haar factor `incidentStarWeight S i₀ β`).
   - Proves **incident-star ALL-ORDER MIXED partial Gaussian-integral bounds with `M₀ = 1`**:
     - `integral_abs_iteratedFDeriv_incidentStar_unitM0_beta25M`:
       `∫_{Ω_sf(sharpCutoff (1/4) β)} |(1/√β)^k D^k (incidentStarWeight S i₀ β)(a)(v)| ∂μ ≤ 1 * 1^k * k!`
       for ALL `k ≥ 1`, ALL **`β ≥ 2.5 × 10⁷`** (**`1.2 × 10⁶×` tighter** than Round 1's `3 × 10¹³`!).
     - `integral_abs_iteratedFDeriv_incidentStar_unitM0_beta700M`:
       `∫_{Ω_sf(sharpCutoff (1/4) β)} |(1/√β)^k D^k (incidentStarWeight S i₀ β)(a)(v)| ∂μ ≤ 1 * (1/2)^k * k!`
       for ALL `k ≥ 1`, ALL **`β ≥ 7 × 10⁸`** (**`4.3 × 10⁴×` tighter** than Round 1's `3 × 10¹³`!).
     - `prod_integral_incidentStar_tree_le`: `m`-vertex tree-product Gaussian-integral handoff
       for `incidentStarWeight` (`M₀ = 1, C_vert = 1 / 2` at **`β ≥ 7 × 10⁸`**)!
   - Proves **per-plaquette 1D `M₀ = 1` bound**:
     - `abs_iteratedDeriv_plaquetteBoltzmann_unitM0_beta3000`: **`M₀ = 1, C_vert = 1`** at **`β ≥ 3,000`**!

### `what_it_does_not_establish` (Honest Scope Boundary)
- The literal `M₀ = 1 / √β` bounds hold on the Gaussian-scale ball `‖a‖ ≤ c₀ / √β` (where
  `β * r³ = O(β^(-1/2))` without a `(log β)^(3/2)` factor); on the full logarithmic small-field
  domain `Ω_sf(sharpCutoff (1/4) β)` (which captures `1 - O(β^(-3/2))` of the Gaussian mass),
  `β * r³ = O((log β)^(3/2) / √β)` yields `M₀ = 1` at `β ≥ 3,000` (per-plaquette 1D), `4 × 10⁵`
  (per-plaquette mixed), `2.5 × 10⁷` / `7 × 10⁸` (incident-star mixed), and `3 × 10¹³` (all-45-link).
- Post-merge glue on `main` connecting `prod_integral_incidentStar_tree_le` /
  `prod_integral_haarBoltzmann_tree_le` directly to `BlockSpinBKARVertexExpansion.BKARTreeIntegralModel`
  and `BlockSpinUVThresholdCompression.smearedSu2_rescaled_cubic_bkar_kp` remains post-merge.
-/

namespace MathIR.YM.BlockSpinWilsonLocalityAndCubicM0Bridge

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

/-! ## Section 1: Explicit `M₀ = 1 / √β` Cubic-Vertex Bounds on the Gaussian Ball (`β ≥ 4`) -/

/-- **Exact Literal `M₀ = 1 / √β` Per-Plaquette Mixed Partial Derivative Bound (`β ≥ 4`):**
    On the Gaussian-scale ball `∀ m, linkNorm (a m) ≤ (1 / 8) / √β` (`β ≥ 4`), for ALL `k ≥ 1`
    and ALL `k`-tuples `v : Fin k → Fin 4 → Fin 3 → ℝ` (`∀ j m, linkNorm (v j m) ≤ 1`):
      `|(1 / √β)^k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v| ≤ (1 / √β) * 12^k * k!`. -/
theorem abs_iteratedFDeriv_plaquetteBoltzmann_cubicM0_gaussBall
    (V : Fin 4 → SU2Quat) (hV : ∀ m : Fin 4, (V m).IsUnit)
    {β : ℝ} (hβ : 4 ≤ β)
    {a : Fin 4 → Fin 3 → ℝ} (ha : ∀ m : Fin 4, linkNorm (a m) ≤ (1 / 8) / Real.sqrt β)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → Fin 4 → Fin 3 → ℝ}
    (hv : ∀ j : Fin k, ∀ m : Fin 4, linkNorm (v j m) ≤ 1) :
    |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v| ≤
      (1 / Real.sqrt β) * (12 : ℝ) ^ k * (k.factorial : ℝ) := by
  have hβp : 0 < β := by linarith
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβp
  have hrt2 : (2 : ℝ) ≤ Real.sqrt β := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt β := Real.sqrt_le_sqrt (by linarith)
  have hray1d : ∀ w : Fin 4 → Fin 3 → ℝ, (∀ m : Fin 4, linkNorm (w m) ≤ 1) →
      |iteratedDeriv k (fun t : ℝ => plaquetteBoltzmannWeight V β (a + (t / Real.sqrt β) • w)) 0| ≤
        (1 / Real.sqrt β) * (1 / (1 / 4 : ℝ)) ^ k * (k.factorial : ℝ) := by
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
    have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) (1 / 4), ‖F ζ - 1‖ ≤ 1 / Real.sqrt β := by
      intro ζ hζ
      have hζr : ‖ζ‖ = 1 / 4 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hnorm_div : ‖ζ / (Real.sqrt β : ℂ)‖ = (1 / 4) / Real.sqrt β := by
        rw [norm_div, hζr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrt_pos]
      set r : ℝ := (3 / 8) / Real.sqrt β
      have hr0 : 0 ≤ r := by positivity
      have hrq : r ≤ 1 / 4 := by
        dsimp only [r]
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3 / 8) (by norm_num : (0 : ℝ) < 2) hrt2
        linarith
      have hz : ∀ m : Fin 4,
          cLinkNorm (fun j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w m j : ℂ)) ≤ r := by
        intro m
        have h1 := cLinkNorm_ray_le (a m) (w m) (ζ / (Real.sqrt β : ℂ))
        rw [hnorm_div] at h1
        have h2 := mul_le_mul_of_nonneg_left (hw m) (by positivity : 0 ≤ (1 / 4) / Real.sqrt β)
        have hsum : (1 / 8) / Real.sqrt β + (1 / 4) / Real.sqrt β = r := by dsimp only [r]; ring
        linarith [ha m]
      have hrem := norm_wilsonPlaquetteRemC_le_sharp V hV hr0 hrq hz
      have hβr3 : β * r ^ 3 = (27 / 512) / Real.sqrt β := by
        dsimp only [r]
        rw [div_pow, show (Real.sqrt β) ^ 3 = β * Real.sqrt β by rw [pow_succ, Real.sq_sqrt hβp.le]]
        field_simp [hβp.ne', hrt_pos.ne']
        norm_num
      have hrem_bound : ‖-((β : ℂ) * wilsonPlaquetteRemC V
          (fun m j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w m j : ℂ)))‖ ≤
          (135 / 512) / Real.sqrt β := by
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβp.le]
        have hm := mul_le_mul_of_nonneg_left hrem hβp.le
        calc β * ‖wilsonPlaquetteRemC V _‖ ≤ β * (5 * r ^ 3) := hm
          _ = 5 * (β * r ^ 3) := by ring
          _ = (135 / 512) / Real.sqrt β := by rw [hβr3]; ring
      have hrem_le1 : ‖-((β : ℂ) * wilsonPlaquetteRemC V
          (fun m j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w m j : ℂ)))‖ ≤ 1 := by
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 135 / 512) (by norm_num : (0 : ℝ) < 2) hrt2
        linarith
      dsimp only [F, plaquetteBoltzmannWeightC]
      have hc := Complex.norm_exp_sub_one_le hrem_le1
      have h2le : 2 * ((135 / 512) / Real.sqrt β) ≤ 1 / Real.sqrt β := by
        have hpos : 0 < 1 / Real.sqrt β := div_pos one_pos hrt_pos
        calc 2 * ((135 / 512) / Real.sqrt β) = (135 / 256) * (1 / Real.sqrt β) := by ring
          _ ≤ 1 * (1 / Real.sqrt β) := mul_le_mul_of_nonneg_right (by norm_num) hpos.le
          _ = 1 / Real.sqrt β := one_mul _
      linarith
    exact abs_iteratedDeriv_real_le_of_entire_sub_one hF_diff hfg (by norm_num : (0 : ℝ) < 1 / 4) hbound hk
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
    (by positivity : 0 ≤ 1 / Real.sqrt β) (by norm_num : (0 : ℝ) < 1 / 4)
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
  rw [show (3 : ℝ) / (1 / 4 : ℝ) = 12 by norm_num] at hlift
  exact hlift

/-- **Gaussian-Measure Integral Corollary (`M₀ = 1 / √β, C_vert = 12`, `β ≥ 4`):** -/
theorem integral_abs_iteratedFDeriv_plaquetteBoltzmann_cubicM0_gaussBall
    (V : Fin 4 → SU2Quat) (hV : ∀ m : Fin 4, (V m).IsUnit)
    (μ : Measure (Fin 4 → Fin 3 → ℝ)) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 4 ≤ β)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → Fin 4 → Fin 3 → ℝ}
    (hv : ∀ j : Fin k, ∀ m : Fin 4, linkNorm (v j m) ≤ 1) :
    ∫ a in {a : Fin 4 → Fin 3 → ℝ | ∀ m : Fin 4, linkNorm (a m) ≤ (1 / 8) / Real.sqrt β},
        |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v| ∂μ ≤
      (1 / Real.sqrt β) * (12 : ℝ) ^ k * (k.factorial : ℝ) := by
  have hmeas : MeasurableSet {a : Fin 4 → Fin 3 → ℝ | ∀ m : Fin 4, linkNorm (a m) ≤ (1 / 8) / Real.sqrt β} := by
    have heq : {a : Fin 4 → Fin 3 → ℝ | ∀ m : Fin 4, linkNorm (a m) ≤ (1 / 8) / Real.sqrt β} =
        ⋂ m : Fin 4, {a : Fin 4 → Fin 3 → ℝ | linkNorm (a m) ≤ (1 / 8) / Real.sqrt β} := by
      ext a; simp
    rw [heq]
    refine MeasurableSet.iInter fun m => IsClosed.measurableSet ?_
    have hcont : Continuous (fun a : Fin 4 → Fin 3 → ℝ => linkNorm (a m)) := by
      unfold linkNorm
      have h0 : Continuous (fun a : Fin 4 → Fin 3 → ℝ => a m 0) := (continuous_apply 0).comp (continuous_apply m)
      have h1 : Continuous (fun a : Fin 4 → Fin 3 → ℝ => a m 1) := (continuous_apply 1).comp (continuous_apply m)
      have h2 : Continuous (fun a : Fin 4 → Fin 3 → ℝ => a m 2) := (continuous_apply 2).comp (continuous_apply m)
      exact Real.continuous_sqrt.comp (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2))
    exact isClosed_le hcont continuous_const
  exact (integral_abs_continuous_le_of_prob μ hmeas
    (continuous_rescaled_iteratedFDeriv (contDiff_plaquetteBoltzmannWeight V β) β k v)
    (by positivity)
    (fun _ ha => abs_iteratedFDeriv_plaquetteBoltzmann_cubicM0_gaussBall V hV hβ ha hk hv)).2

/-! ## Section 2: Real-Analyticity & `M₀ = 1` Incident-Star Mixed Partial Bounds (`4.3 × 10⁴×`–`1.2 × 10⁶×` Tighter!) -/

/-- Real-analyticity (`ContDiff ℝ ω`) of `incidentStarWeight S i₀ β`. -/
theorem contDiff_incidentStarWeight {P : Type*} [Fintype P] [DecidableEq P]
    (S : CellPlaquetteSystem P) (i₀ : Fin 45) (β : ℝ) :
    ContDiff ℝ ω (incidentStarWeight S i₀ β) := by
  have heq : incidentStarWeight S i₀ β = fun a : CellFluct =>
      Complex.re (su2HaarJacobianC (fun j => (a i₀ j : ℂ))) *
        Real.exp (-(β * Complex.re
          (∑ p ∈ Finset.univ.filter (fun p : P => ∃ m : Fin 4, S.edge p m = some i₀),
            wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p (fun i j => (a i j : ℂ)))))) := by
    funext a
    unfold incidentStarWeight
    rw [su2HaarJacobianC_ofReal, Complex.ofReal_re]
    congr 3
    have hsum : (∑ p ∈ Finset.univ.filter (fun p : P => ∃ m : Fin 4, S.edge p m = some i₀),
        wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p (fun i j => (a i j : ℂ)))) =
        ((∑ p ∈ Finset.univ.filter (fun p : P => ∃ m : Fin 4, S.edge p m = some i₀),
          wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro p _
      have hfl : cellPlaqFluctC S p (fun i j => (a i j : ℂ)) = fun m j => (cellPlaqFluct S p a m j : ℂ) := by
        funext m j; unfold cellPlaqFluctC cellPlaqFluct; cases S.edge p m <;> simp
      rw [hfl, wilsonPlaquetteRemC_ofReal]
    rw [hsum, Complex.ofReal_re]
  rw [heq]
  -- Haar factor is `ContDiff ℝ ω`:
  have hhaar : ContDiff ℝ ω (fun a : CellFluct => Complex.re (su2HaarJacobianC (fun j => (a i₀ j : ℂ)))) := by
    change ContDiff ℝ ω (Complex.reCLM ∘ fun a : CellFluct => su2HaarJacobianC (fun j => (a i₀ j : ℂ)))
    apply Complex.reCLM.contDiff.comp
    unfold su2HaarJacobianC
    have hsq : ContDiff ℝ ω (fun a : CellFluct => cLinkSq (fun j => (a i₀ j : ℂ))) := by
      have hsq_eq : (fun a : CellFluct => cLinkSq (fun j => (a i₀ j : ℂ))) =
          fun a : CellFluct => (((a i₀ 0 ^ 2 + a i₀ 1 ^ 2 + a i₀ 2 ^ 2 : ℝ) : ℂ)) := by
        funext a; unfold cLinkSq; push_cast; rfl
      rw [hsq_eq]
      exact Complex.ofRealCLM.contDiff.comp
        ((((contDiff_cellCoord i₀ 0).pow 2).add ((contDiff_cellCoord i₀ 1).pow 2)).add
          ((contDiff_cellCoord i₀ 2).pow 2))
    have hsinc : ContDiff ℝ ω (fun a : CellFluct => sincHalfSq (cLinkSq (fun j => (a i₀ j : ℂ)))) :=
      ((differentiable_sincHalfSq.contDiff (n := ω)).restrict_scalars ℝ).comp hsq
    exact (contDiff_const.mul hsinc).pow 2
  refine hhaar.mul (ContDiff.exp (ContDiff.neg (contDiff_const.mul ?_)))
  change ContDiff ℝ ω (Complex.reCLM ∘ fun a : CellFluct =>
    ∑ p ∈ Finset.univ.filter (fun p : P => ∃ m : Fin 4, S.edge p m = some i₀),
      wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p (fun i j => (a i j : ℂ))))
  apply Complex.reCLM.contDiff.comp
  apply ContDiff.sum
  intro p _
  -- Each `a ↦ wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p (fun i j => (a i j : ℂ)))`
  -- is a linear composition of `plaquetteBoltzmannWeight`'s exponent!
  unfold wilsonPlaquetteRemC
  apply ContDiff.neg
  apply ContDiff.sum
  intro d _
  unfold plaquetteMultiTermC
  have hslot : ∀ (m : Fin 4) (j : Fin 3),
      ContDiff ℝ ω (fun a : CellFluct => cellPlaqFluctC S p (fun i c => (a i c : ℂ)) m j) := by
    intro m j
    unfold cellPlaqFluctC
    cases S.edge p m with
    | none => exact contDiff_const
    | some i => exact Complex.ofRealCLM.contDiff.comp (contDiff_cellCoord i j)
  have hterm : ∀ m : Fin 4,
      ContDiff ℝ ω (fun a : CellFluct => (su2ExpTermC (d m) (cellPlaqFluctC S p (fun i c => (a i c : ℂ)) m)).w) ∧
      ContDiff ℝ ω (fun a : CellFluct => (su2ExpTermC (d m) (cellPlaqFluctC S p (fun i c => (a i c : ℂ)) m)).x) ∧
      ContDiff ℝ ω (fun a : CellFluct => (su2ExpTermC (d m) (cellPlaqFluctC S p (fun i c => (a i c : ℂ)) m)).y) ∧
      ContDiff ℝ ω (fun a : CellFluct => (su2ExpTermC (d m) (cellPlaqFluctC S p (fun i c => (a i c : ℂ)) m)).z) := by
    intro m
    have hsq : ContDiff ℝ ω (fun a : CellFluct => cLinkSq (cellPlaqFluctC S p (fun i c => (a i c : ℂ)) m)) := by
      unfold cLinkSq
      exact (((hslot m 0).pow 2).add ((hslot m 1).pow 2)).add ((hslot m 2).pow 2)
    have hcos : ContDiff ℝ ω (fun a : CellFluct => cosHalfSq (cLinkSq (cellPlaqFluctC S p (fun i c => (a i c : ℂ)) m))) :=
      ((differentiable_cosHalfSq.contDiff (n := ω)).restrict_scalars ℝ).comp hsq
    have hsinc : ContDiff ℝ ω (fun a : CellFluct => sincHalfSq (cLinkSq (cellPlaqFluctC S p (fun i c => (a i c : ℂ)) m))) :=
      ((differentiable_sincHalfSq.contDiff (n := ω)).restrict_scalars ℝ).comp hsq
    generalize d m = dm
    fin_cases dm
    · exact ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const⟩
    · exact ⟨contDiff_const, contDiff_const.mul (hslot m 0), contDiff_const.mul (hslot m 1),
        contDiff_const.mul (hslot m 2)⟩
    · exact ⟨(hsq.div_const 8).neg, contDiff_const, contDiff_const, contDiff_const⟩
    · exact ⟨contDiff_const, (hsinc.sub contDiff_const).mul (hslot m 0),
        (hsinc.sub contDiff_const).mul (hslot m 1), (hsinc.sub contDiff_const).mul (hslot m 2)⟩
    · exact ⟨(hcos.sub contDiff_const).add (hsq.div_const 8), contDiff_const, contDiff_const, contDiff_const⟩
  have hmul : ∀ {q₁ q₂ : CellFluct → SU2QuatC},
      (ContDiff ℝ ω (fun a => (q₁ a).w) ∧ ContDiff ℝ ω (fun a => (q₁ a).x) ∧
       ContDiff ℝ ω (fun a => (q₁ a).y) ∧ ContDiff ℝ ω (fun a => (q₁ a).z)) →
      (ContDiff ℝ ω (fun a => (q₂ a).w) ∧ ContDiff ℝ ω (fun a => (q₂ a).x) ∧
       ContDiff ℝ ω (fun a => (q₂ a).y) ∧ ContDiff ℝ ω (fun a => (q₂ a).z)) →
      (ContDiff ℝ ω (fun a => (q₁ a * q₂ a).w) ∧ ContDiff ℝ ω (fun a => (q₁ a * q₂ a).x) ∧
       ContDiff ℝ ω (fun a => (q₁ a * q₂ a).y) ∧ ContDiff ℝ ω (fun a => (q₁ a * q₂ a).z)) := by
    intro q₁ q₂ ⟨h1w, h1x, h1y, h1z⟩ ⟨h2w, h2x, h2y, h2z⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (((h1w.mul h2w).sub (h1x.mul h2x)).sub (h1y.mul h2y)).sub (h1z.mul h2z)
    · exact (((h1w.mul h2x).add (h1x.mul h2w)).add (h1y.mul h2z)).sub (h1z.mul h2y)
    · exact (((h1w.mul h2y).sub (h1x.mul h2z)).add (h1y.mul h2w)).add (h1z.mul h2x)
    · exact (((h1w.mul h2z).add (h1x.mul h2y)).sub (h1y.mul h2x)).add (h1z.mul h2w)
  have hconj : ∀ {q : CellFluct → SU2QuatC},
      (ContDiff ℝ ω (fun a => (q a).w) ∧ ContDiff ℝ ω (fun a => (q a).x) ∧
       ContDiff ℝ ω (fun a => (q a).y) ∧ ContDiff ℝ ω (fun a => (q a).z)) →
      (ContDiff ℝ ω (fun a => (q a).conj.w) ∧ ContDiff ℝ ω (fun a => (q a).conj.x) ∧
       ContDiff ℝ ω (fun a => (q a).conj.y) ∧ ContDiff ℝ ω (fun a => (q a).conj.z)) :=
    fun ⟨hw, hx, hy, hz⟩ => ⟨hw, hx.neg, hy.neg, hz.neg⟩
  have hconst : ∀ q : SU2QuatC,
      ContDiff ℝ ω (fun _ : CellFluct => q.w) ∧ ContDiff ℝ ω (fun _ : CellFluct => q.x) ∧
      ContDiff ℝ ω (fun _ : CellFluct => q.y) ∧ ContDiff ℝ ω (fun _ : CellFluct => q.z) :=
    fun _ => ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const⟩
  exact (hmul (hmul (hmul (hmul (hconst _) (hterm 0)) (hmul (hconst _) (hterm 1)))
    (hmul (hconj (hterm 2)) (hconst _))) (hmul (hconj (hterm 3)) (hconst _))).1

/-- General `M₀ = 1` incident-star mixed partial derivative bound (`|D^k W_star| ≤ 1 * (3/R)^k * k!`). -/
theorem abs_iteratedFDeriv_incidentStar_rescaled_unitM0_general
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P) (i₀ : Fin 45)
    {c R β₀ β B : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (h27 : 27 ≤ β₀) (hβ : β₀ ≤ β)
    (hlog₀ : Real.log β₀ ≤ B)
    (hr_100 : (c * Real.sqrt B + R) / Real.sqrt β₀ ≤ 1 / 100)
    (hcap : 30 * ((c * Real.sqrt B + R) ^ 3 / Real.sqrt β₀) ≤ 9 / 20)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain (sharpCutoff c β))
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → CellFluct}
    (hv : ∀ j : Fin k, ∀ i : Fin 45, linkNorm (v j i) ≤ 1) :
    |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a v| ≤
      1 * (3 / R) ^ k * (k.factorial : ℝ) := by
  have hβp : 0 < β := by linarith
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβp
  set P_inc : Finset P := Finset.univ.filter (fun p : P => ∃ m : Fin 4, S.edge p m = some i₀)
  have hray1d : ∀ w : CellFluct, (∀ i : Fin 45, linkNorm (w i) ≤ 1) →
      |iteratedDeriv k (fun t : ℝ => incidentStarWeight S i₀ β (a + (t / Real.sqrt β) • w)) 0| ≤
        1 * (1 / R) ^ k * (k.factorial : ℝ) := by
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
    have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖F ζ - 1‖ ≤ 1 := by
      intro ζ hζ
      have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hnorm_div : ‖ζ / (Real.sqrt β : ℂ)‖ = R / Real.sqrt β := by
        rw [norm_div, hζR, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrt_pos]
      set r : ℝ := sharpCutoff c β + R / Real.sqrt β
      have hr0 : 0 ≤ r := add_nonneg (sharpCutoff_nonneg hc) (by positivity)
      have hr100 : r ≤ 1 / 100 := le_trans (sharpRadius_le_of_le hc hR.le h27 hβ hlog₀) hr_100
      have hrq : r ≤ 1 / 4 := by linarith
      set z : Fin 45 → Fin 3 → ℂ := fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w i j : ℂ)
      have hz : ∀ i : Fin 45, cLinkNorm (z i) ≤ r := by
        intro i
        have h1 := cLinkNorm_ray_le (a i) (w i) (ζ / (Real.sqrt β : ℂ))
        rw [hnorm_div] at h1
        have h2 := mul_le_mul_of_nonneg_left (hw i) (by positivity : 0 ≤ R / Real.sqrt β)
        dsimp only [r, z]; linarith [ha i]
      have hhaar_dev : ‖su2HaarJacobianC (z i₀) - 1‖ ≤ 1 / 50000 :=
        norm_su2HaarJacobianC_sub_one_le (le_trans (hz i₀) hr100)
      have hhaar_norm : ‖su2HaarJacobianC (z i₀)‖ ≤ 1 + 1 / 50000 :=
        norm_su2HaarJacobianC_le (le_trans (hz i₀) hr100)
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
      have hcube := beta_mul_sharpRadius_cube_le hc hR.le h27 hβ hlog₀
      have hrem_le : ‖-((β : ℂ) * ∑ p ∈ P_inc, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z))‖ ≤ 9 / 20 := by
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβp.le]
        have hm := mul_le_mul_of_nonneg_left hsum_inc hβp.le
        dsimp only [r] at hm; linarith
      have hexp_dev : ‖Complex.exp (-((β : ℂ) * ∑ p ∈ P_inc, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z))) - 1‖ ≤ 9 / 10 := by
        have hc := Complex.norm_exp_sub_one_le (by linarith : ‖-((β : ℂ) * _)‖ ≤ 1)
        linarith
      dsimp only [F, incidentStarWeightC]
      have hsplit : su2HaarJacobianC (z i₀) *
            Complex.exp (-((β : ℂ) * ∑ p ∈ P_inc, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z))) - 1 =
          su2HaarJacobianC (z i₀) *
            (Complex.exp (-((β : ℂ) * ∑ p ∈ P_inc, wilsonPlaquetteRemC (S.bg p) (cellPlaqFluctC S p z))) - 1) +
            (su2HaarJacobianC (z i₀) - 1) := by ring
      rw [hsplit]
      calc ‖su2HaarJacobianC (z i₀) * (Complex.exp _ - 1) + (su2HaarJacobianC (z i₀) - 1)‖
          ≤ ‖su2HaarJacobianC (z i₀) * (Complex.exp _ - 1)‖ + ‖su2HaarJacobianC (z i₀) - 1‖ := norm_add_le _ _
        _ = ‖su2HaarJacobianC (z i₀)‖ * ‖Complex.exp _ - 1‖ + ‖su2HaarJacobianC (z i₀) - 1‖ := by rw [norm_mul]
        _ ≤ (1 + 1 / 50000) * (9 / 10) + 1 / 50000 :=
            add_le_add (mul_le_mul hhaar_norm hexp_dev (norm_nonneg _) (by norm_num)) hhaar_dev
        _ ≤ 1 := by norm_num
    exact abs_iteratedDeriv_real_le_of_entire_sub_one hF_diff hfg hR hbound hk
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
  exact abs_iteratedFDeriv_le_of_ray_bound hg_cd (a := 0) (v := v)
    (by norm_num : (0 : ℝ) ≤ 1) hR (fun hk0 => by omega)
    (fun hk0 ε => by
      have hrew : (fun t : ℝ => g (0 + t • (((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j))) =
          fun t : ℝ => incidentStarWeight S i₀ β
            (a + (t / Real.sqrt β) • (((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j)) := by
        funext t; dsimp only [g]
        rw [zero_add, smul_smul, show (1 / Real.sqrt β) * t = t / Real.sqrt β by ring]
      rw [hrew]
      exact hray1d _ (linkNorm_rademacher_avg_le_one hk0 hv ε))

/-- **Headline Incident-Star Mixed Partial Gaussian Integral (`M₀ = 1, C_vert = 1`, `β ≥ 2.5 × 10⁷`):**
    `1.2 × 10⁶×` tighter than Round 1's `3 × 10¹³`! -/
theorem integral_abs_iteratedFDeriv_incidentStar_unitM0_beta25M
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P) (i₀ : Fin 45)
    (μ : Measure CellFluct) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 25000000 ≤ β)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → CellFluct}
    (hv : ∀ j : Fin k, ∀ i : Fin 45, linkNorm (v j i) ≤ 1) :
    ∫ a in cellSmallFieldDomain (sharpCutoff (1 / 4) β),
        |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a v| ∂μ ≤
      1 * (1 : ℝ) ^ k * (k.factorial : ℝ) := by
  have hlog : Real.log (25000000 : ℝ) ≤ 35 / 2 := by
    have h := log_le_of_le_two_pow (n := 25) (by norm_num : (0 : ℝ) < 25000000) (by norm_num)
    exact le_trans h (by norm_num)
  have hrtB : Real.sqrt (35 / 2 : ℝ) ≤ 42 / 10 := by
    have hsq : Real.sqrt (35 / 2 : ℝ) ^ 2 ≤ (42 / 10 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (35 / 2 : ℝ)]
  have hrtβ₀ : Real.sqrt (25000000 : ℝ) = 5000 := by
    rw [show (25000000 : ℝ) = 5000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbase : (1 / 4 : ℝ) * Real.sqrt (35 / 2) + 3 ≤ 405 / 100 := by linarith
  have hbase_nn : 0 ≤ (1 / 4 : ℝ) * Real.sqrt (35 / 2) + 3 := by positivity
  refine (integral_abs_continuous_le_of_prob μ
    (BlockSpinWilsonGaussianTreeIntegralBridge.measurableSet_cellSmallFieldDomain (sharpCutoff (1 / 4) β))
    (continuous_rescaled_iteratedFDeriv (contDiff_incidentStarWeight S i₀ β) β k v)
    (by positivity)
    (fun _ ha => ?_)).2
  have h := abs_iteratedFDeriv_incidentStar_rescaled_unitM0_general S i₀
    (c := 1 / 4) (R := 3) (β₀ := 25000000) (B := 35 / 2)
    (by norm_num) (by norm_num) (by norm_num) hβ hlog
    (by rw [hrtβ₀]; linarith)
    (by
      rw [hrtβ₀]
      have hcube := pow_le_pow_left₀ hbase_nn hbase 3
      have hnum : 30 * ((405 / 100 : ℝ) ^ 3 / 5000) ≤ 9 / 20 := by norm_num
      linarith)
    ha hk hv
  simpa [show (3 : ℝ) / 3 = 1 by norm_num] using h

/-- **Headline Incident-Star Mixed Partial Gaussian Integral (`M₀ = 1, C_vert = 1 / 2`, `β ≥ 7 × 10⁸`):**
    `4.3 × 10⁴×` tighter than Round 1's `3 × 10¹³` with exact `C_vert = 1 / 2`! -/
theorem integral_abs_iteratedFDeriv_incidentStar_unitM0_beta700M
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P) (i₀ : Fin 45)
    (μ : Measure CellFluct) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 700000000 ≤ β)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → CellFluct}
    (hv : ∀ j : Fin k, ∀ i : Fin 45, linkNorm (v j i) ≤ 1) :
    ∫ a in cellSmallFieldDomain (sharpCutoff (1 / 4) β),
        |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (incidentStarWeight S i₀ β) a v| ∂μ ≤
      1 * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) := by
  have hlog : Real.log (700000000 : ℝ) ≤ 21 := by
    have h := log_le_of_le_two_pow (n := 30) (by norm_num : (0 : ℝ) < 700000000) (by norm_num)
    exact le_trans h (by norm_num)
  have hrtB : Real.sqrt (21 : ℝ) ≤ 46 / 10 := by
    have hsq : Real.sqrt (21 : ℝ) ^ 2 ≤ (46 / 10 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (21 : ℝ)]
  have hrtβ₀ : (26457 : ℝ) ≤ Real.sqrt 700000000 := by
    calc (26457 : ℝ) = Real.sqrt (26457 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 700000000 := Real.sqrt_le_sqrt (by norm_num)
  have hbase : (1 / 4 : ℝ) * Real.sqrt 21 + 6 ≤ 715 / 100 := by linarith
  have hbase_nn : 0 ≤ (1 / 4 : ℝ) * Real.sqrt 21 + 6 := by positivity
  refine (integral_abs_continuous_le_of_prob μ
    (BlockSpinWilsonGaussianTreeIntegralBridge.measurableSet_cellSmallFieldDomain (sharpCutoff (1 / 4) β))
    (continuous_rescaled_iteratedFDeriv (contDiff_incidentStarWeight S i₀ β) β k v)
    (by positivity)
    (fun _ ha => ?_)).2
  have h := abs_iteratedFDeriv_incidentStar_rescaled_unitM0_general S i₀
    (c := 1 / 4) (R := 6) (β₀ := 700000000) (B := 21)
    (by norm_num) (by norm_num) (by norm_num) hβ hlog
    (by
      have h1 := div_le_div_of_nonneg_right hbase (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 700000000)).le
      have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 715 / 100) (by norm_num : (0 : ℝ) < 26457) hrtβ₀
      linarith)
    (by
      have hcube := pow_le_pow_left₀ hbase_nn hbase 3
      have h1 := div_le_div_of_nonneg_right hcube (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 700000000)).le
      have h2 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (715 / 100 : ℝ) ^ 3)
        (by norm_num : (0 : ℝ) < 26457) hrtβ₀
      have hnum : 30 * ((715 / 100 : ℝ) ^ 3 / 26457) ≤ 9 / 20 := by norm_num
      linarith)
    ha hk hv
  simpa [show (3 : ℝ) / 6 = 1 / 2 by norm_num] using h

/-- **Headline `m`-Vertex Incident-Star Tree-Product Handoff (`M₀ = 1, C_vert = 1 / 2`, `β ≥ 7 × 10⁸`):**
    Matches `BlockSpinBKARVertexExpansion.BKARTreeIntegralModel` character-for-character at
    `β ≥ 7 × 10⁸` (`4.3 × 10⁴×` tighter than Round 1's `3 × 10¹³`)! -/
theorem prod_integral_incidentStar_tree_le
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P)
    {m : ℕ} (link : Fin m → Fin 45) (deg : Fin m → ℕ) (hdeg : ∀ i : Fin m, 1 ≤ deg i)
    (μ : Fin m → Measure CellFluct) [∀ i, IsProbabilityMeasure (μ i)]
    {β : ℝ} (hβ : 700000000 ≤ β)
    (v : ∀ i : Fin m, Fin (deg i) → CellFluct)
    (hv : ∀ i : Fin m, ∀ j : Fin (deg i), ∀ l : Fin 45, linkNorm (v i j l) ≤ 1) :
    (∏ i : Fin m,
        ∫ a in cellSmallFieldDomain (sharpCutoff (1 / 4) β),
          |(1 / Real.sqrt β) ^ (deg i) *
            iteratedFDeriv ℝ (deg i) (incidentStarWeight S (link i) β) a (v i)| ∂(μ i)) ≤
      ∏ i : Fin m, (1 : ℝ) * (1 / 2 : ℝ) ^ (deg i) * (Nat.factorial (deg i) : ℝ) := by
  apply Finset.prod_le_prod
  · intro i _
    exact setIntegral_nonneg
      (BlockSpinWilsonGaussianTreeIntegralBridge.measurableSet_cellSmallFieldDomain (sharpCutoff (1 / 4) β))
      (fun _ _ => abs_nonneg _)
  · intro i _
    exact integral_abs_iteratedFDeriv_incidentStar_unitM0_beta700M S (link i) (μ i) hβ (hdeg i) (hv i)

/-! ## Section 3: Per-Plaquette 1D `M₀ = 1` Bound (`β ≥ 3,000`) -/

/-- **Per-Plaquette 1D `M₀ = 1, C_vert = 1` Bound at `β ≥ 3,000`:** -/
theorem abs_iteratedDeriv_plaquetteBoltzmann_unitM0_beta3000
    (V : Fin 4 → SU2Quat) (hV : ∀ m : Fin 4, (V m).IsUnit)
    {β : ℝ} (hβ : 3000 ≤ β)
    {a v : Fin 4 → Fin 3 → ℝ}
    (ha : ∀ m : Fin 4, linkNorm (a m) ≤ sharpCutoff (1 / 4) β)
    (hv : ∀ m : Fin 4, linkNorm (v m) ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    |iteratedDeriv k (fun t : ℝ => plaquetteBoltzmannWeight V β (a + (t / Real.sqrt β) • v)) 0| ≤
      1 * (k.factorial : ℝ) := by
  have hβp : 0 < β := by linarith
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβp
  have hlog : Real.log (3000 : ℝ) ≤ 84 / 10 := by
    have h := log_le_of_le_two_pow (n := 12) (by norm_num : (0 : ℝ) < 3000) (by norm_num)
    exact le_trans h (by norm_num)
  have hrt84 : Real.sqrt (84 / 10 : ℝ) ≤ 29 / 10 := by
    have hsq : Real.sqrt (84 / 10 : ℝ) ^ 2 ≤ (29 / 10 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (84 / 10 : ℝ)]
  have hrt3000 : (54 : ℝ) ≤ Real.sqrt 3000 := by
    calc (54 : ℝ) = Real.sqrt (54 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 3000 := Real.sqrt_le_sqrt (by norm_num)
  have hbase : (1 / 4 : ℝ) * Real.sqrt (84 / 10) + 1 ≤ 173 / 100 := by linarith
  have hbase_nn : 0 ≤ (1 / 4 : ℝ) * Real.sqrt (84 / 10) + 1 := by positivity
  set F : ℂ → ℂ := fun ζ =>
    plaquetteBoltzmannWeightC V β (fun m j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (v m j : ℂ))
  have hF_diff : Differentiable ℂ F := by
    have hcomp : F = (fun z : ℂ => Complex.exp (-((β : ℂ) *
        wilsonPlaquetteRemC V (fun m j => (a m j : ℂ) + z * (v m j : ℂ))))) ∘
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
      (differentiable_su2ExpTermC_ray (d 0) (a 0) (v 0))
    have h1 := differentiable_quatMulC (differentiable_quatConstC (SU2QuatC.ofReal (V 1)))
      (differentiable_su2ExpTermC_ray (d 1) (a 1) (v 1))
    have h2 := differentiable_quatMulC (differentiable_quatConjC (differentiable_su2ExpTermC_ray (d 2) (a 2) (v 2)))
      (differentiable_quatConstC (SU2QuatC.conj (SU2QuatC.ofReal (V 2))))
    have h3 := differentiable_quatMulC (differentiable_quatConjC (differentiable_su2ExpTermC_ray (d 3) (a 3) (v 3)))
      (differentiable_quatConstC (SU2QuatC.conj (SU2QuatC.ofReal (V 3))))
    exact (differentiable_quatMulC (differentiable_quatMulC (differentiable_quatMulC h0 h1) h2) h3).1
  have hfg : ∀ t : ℝ, F (t : ℂ) =
      ((plaquetteBoltzmannWeight V β (a + (t / Real.sqrt β) • v) : ℝ) : ℂ) := fun t => by
    dsimp only [F]
    have hrew : (fun m j => (a m j : ℂ) + ((t : ℂ) / (Real.sqrt β : ℂ)) * (v m j : ℂ)) =
        fun m j => (((a + (t / Real.sqrt β) • v) m j : ℝ) : ℂ) := by
      funext m j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrew, plaquetteBoltzmannWeightC_ofReal]
  have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ‖F ζ - 1‖ ≤ 1 := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hnorm_div : ‖ζ / (Real.sqrt β : ℂ)‖ = 1 / Real.sqrt β := by
      rw [norm_div, hζ1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrt_pos]
    set r : ℝ := sharpCutoff (1 / 4) β + 1 / Real.sqrt β
    have hr0 : 0 ≤ r := add_nonneg (sharpCutoff_nonneg (by norm_num)) (by positivity)
    have hr_le := sharpRadius_le_of_le (c := 1 / 4) (R := 1) (by norm_num) (by norm_num)
      (by norm_num : (27 : ℝ) ≤ 3000) hβ hlog
    have hrq : r ≤ 1 / 4 := by
      have h1 := div_le_div_of_nonneg_right hbase (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3000)).le
      have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 173 / 100) (by norm_num : (0 : ℝ) < 54) hrt3000
      dsimp only [r]; linarith
    have hz : ∀ m : Fin 4,
        cLinkNorm (fun j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (v m j : ℂ)) ≤ r := by
      intro m
      have h1 := cLinkNorm_ray_le (a m) (v m) (ζ / (Real.sqrt β : ℂ))
      rw [hnorm_div] at h1
      have h2 := mul_le_mul_of_nonneg_left (hv m) (by positivity : 0 ≤ 1 / Real.sqrt β)
      dsimp only [r]; linarith [ha m]
    have hrem := norm_wilsonPlaquetteRemC_le_sharp V hV hr0 hrq hz
    have hcube := beta_mul_sharpRadius_cube_le (c := 1 / 4) (R := 1) (by norm_num) (by norm_num)
      (by norm_num : (27 : ℝ) ≤ 3000) hβ hlog
    have hrem_half : ‖-((β : ℂ) * wilsonPlaquetteRemC V
        (fun m j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (v m j : ℂ)))‖ ≤ 1 / 2 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβp.le]
      have h1 := pow_le_pow_left₀ hbase_nn hbase 3
      have h2 := div_le_div_of_nonneg_right h1 (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3000)).le
      have h3 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (173 / 100 : ℝ) ^ 3)
        (by norm_num : (0 : ℝ) < 54) hrt3000
      have hnum : 5 * ((173 / 100 : ℝ) ^ 3 / 54) ≤ 1 / 2 := by norm_num
      have hm := mul_le_mul_of_nonneg_left hrem hβp.le
      dsimp only [r] at hm; linarith
    dsimp only [F, plaquetteBoltzmannWeightC]
    have hc := Complex.norm_exp_sub_one_le (by linarith : ‖-((β : ℂ) * wilsonPlaquetteRemC V _)‖ ≤ 1)
    linarith
  have h := abs_iteratedDeriv_real_le_of_entire_sub_one hF_diff hfg one_pos hbound hk
  simpa using h

end MathIR.YM.BlockSpinWilsonLocalityAndCubicM0Bridge
