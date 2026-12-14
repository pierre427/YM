/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.YM.BlockSpinWilsonVertexDerivatives
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-!
# Wave 5: Complexified Haar Jacobian & All-Order Mixed Partial Derivative Bounds on the Full `SU(2)` Wilson Small-Field Vertex

Completes the single-cell analytic side of the 4D `2⁴`-block-spin BKAR handoff by extending
`BlockSpinWilsonVertexDerivatives` in two directions:

1. **Entire Complexified `SU(2)` Haar Jacobian (`su2HaarJacobianC`, `cellHaarJacobianC`):**
   - `su2HaarJacobianC (z : Fin 3 → ℂ) := (2 * sincHalfSq (cLinkSq z)) ^ 2`
   - `cellHaarJacobianC (z : Fin 45 → Fin 3 → ℂ) := ∏ i : Fin 45, su2HaarJacobianC (z i)`
   - Exact real-axis agreement (`cellHaarJacobianC_ofReal`) with `cellHaarJacobian`,
     holomorphicity along every complex ray (`differentiable_cellHaarJacobianC_ray`), and
     uniform small-field complex-strip bound `‖cellHaarJacobianC z‖ ≤ 2` whenever
     `∀ i, cLinkNorm (z i) ≤ 1 / 100` (`norm_cellHaarJacobianC_le`).

2. **Real-Analyticity (`ContDiff ℝ ω`) of the Full Haar-Weighted Vertex (`contDiff_cellWilsonHaarWeight`):**
   - Using `Differentiable.contDiff (n := ω)` and `ContDiff.restrict_scalars ℝ` on `cosHalfSq`
     and `sincHalfSq`, proves unconditionally that the full real small-field vertex weight
       `cellWilsonHaarWeight S β a := cellHaarJacobian a * Real.exp (-cellWilsonActionRem S β a)`
     is `ContDiff ℝ ω`, so its `k`-th Fréchet derivative `iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a`
     is symmetric for all `k : ℕ`.

3. **Exact Polarization Identity for Symmetric `k`-Linear Forms (`polarization_symmetric_multilinear`):**
   - Proves for every symmetric `k`-linear map `T` over `ℝ`:
       `(2 ^ k * k!) * T v = ∑ ε : Fin k → Bool, (∏ j, s(ε j)) * T (fun _ => ∑ j, s(ε j) • v j)`
     where `s(true) = 1, s(false) = -1`.
   - Combined with the ray identity `iteratedDeriv k (fun t => f (a + t • w)) 0 = iteratedFDeriv ℝ k f a (fun _ => w)`
     and `k ^ k ≤ e ^ k * k!`, lifts 1D Cauchy ray bounds `M * (1 / R)^k * k!` directly to
     **all-order mixed partial derivative bounds** `M * (3 / R)^k * k!` for arbitrary `k`-tuples
     of directions `v : Fin k → CellFluct`.

4. **Headline Full Haar-Weighted Mixed Partial Derivative Bounds:**
   For any `CellPlaquetteSystem P` (45 internal links, arbitrary `SU(2)` background, incidence `≤ 6`),
   `a ∈ cellSmallFieldDomain (shrinkingCutoff β)`, ALL `k : ℕ`, ALL `k`-tuples of unit-link
   directions `v : Fin k → CellFluct` (`∀ j i, linkNorm (v j i) ≤ 1`), and ALL `β ≥ (1350000 : ℝ) ^ 8`:
   - **Unrescaled (`abs_iteratedFDeriv_haarBoltzmann_le`):**
       `|iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v| ≤ 6 * (3 * β ^ (3 / 8 : ℝ)) ^ k * k!`.
   - **Gaussian-rescaled (`abs_iteratedFDeriv_haarBoltzmann_rescaled_le`):**
       `|(1 / √β) ^ k * iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v|`
       `  ≤ 6 * (3 * β ^ (-(1 / 8 : ℝ))) ^ k * k! ≤ 6 * (1 / 2 : ℝ) ^ k * k!`,
     yielding concrete `β`-independent BKAR vertex constants **`M_full = 6, C_full = 1 / 2`**
     for all mixed directional and coordinate partial derivatives (`abs_iteratedFDeriv_haarBoltzmann_coord_rescaled_le`).

### `what_it_does_not_establish` (Honest Scope Boundary)
- These are **pointwise** all-order mixed Fréchet / coordinate partial derivative bounds on
  `Ω_sf(β^(-3/8))` for a single `2⁴` cell's full Haar-weighted Wilson vertex
  `cellHaarJacobian a * exp(-cellWilsonActionRem S β a)`.
- Post-merge (once `coord/s1` and `coord/s3` land on `main`), integrating these pointwise
  mixed-derivative bounds over the weakened BKAR Gaussian measure `dμ_{C(s)}` on `Ω_sf` and
  instantiating Session 1's `BKARTreeIntegralModel` / `su2_bare_bkar_vertex_kp_convergence`
  remains the integration-stage bridge.
-/

namespace MathIR.YM.BlockSpinWilsonHaarMixedDerivatives

open scoped BigOperators ContDiff
open MathIR.YM.BlockSpinSmallFieldGaussian
open MathIR.YM.BlockSpinSingleCellFluctuationIntegral
open MathIR.YM.BlockSpinConcreteGaussianTail
open MathIR.YM.BlockSpinWilsonPlaquetteRemainder
open MathIR.YM.BlockSpinWilsonVertexDerivatives

/-! ## Section 1: Exact Polarization Identity & Symmetric Multilinear Bound -/

/-- Rademacher sign `±1` associated with a boolean. -/
def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem rademacherSign_true : rademacherSign true = 1 := rfl
@[simp] theorem rademacherSign_false : rademacherSign false = -1 := rfl

theorem abs_rademacherSign (b : Bool) : |rademacherSign b| = 1 := by
  cases b <;> norm_num [rademacherSign]

theorem rademacherSign_sq (b : Bool) : rademacherSign b ^ 2 = 1 := by
  cases b <;> norm_num [rademacherSign]

theorem sum_rademacherSign_pow (n : ℕ) :
    (∑ b : Bool, rademacherSign b ^ n) = if Even n then 2 else 0 := by
  rw [Fintype.sum_bool]
  simp only [rademacherSign_true, rademacherSign_false, one_pow]
  split_ifs with h
  · rw [h.neg_one_pow]; norm_num
  · rw [Nat.not_even_iff_odd] at h
    rw [h.neg_one_pow]; norm_num

/-- **Exact Polarization Identity for Symmetric `k`-Linear Forms:**
    For any symmetric `k`-linear map `T : MultilinearMap ℝ (fun _ : Fin k => E) ℝ`:
      `(2 ^ k * k!) * T v = ∑ ε : Fin k → Bool, (∏ j, s(ε j)) * T (fun _ => ∑ j, s(ε j) • v j)`. -/
theorem polarization_symmetric_multilinear
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (T : MultilinearMap ℝ (fun _ : Fin k => E) ℝ)
    (hT : ∀ (v : Fin k → E) (σ : Equiv.Perm (Fin k)), T (v ∘ σ) = T v)
    (v : Fin k → E) :
    (2 ^ k * (k.factorial : ℝ)) * T v =
      ∑ ε : Fin k → Bool,
        (∏ j : Fin k, rademacherSign (ε j)) *
          T (fun _ => ∑ j : Fin k, rademacherSign (ε j) • v j) := by
  -- Step 1: Expand each `T (fun _ => ∑ j, s(ε j) • v j)` by multilinearity.
  have hexpand : ∀ ε : Fin k → Bool,
      T (fun _ => ∑ j : Fin k, rademacherSign (ε j) • v j) =
        ∑ f : Fin k → Fin k,
          (∏ i : Fin k, rademacherSign (ε (f i))) * T (fun i => v (f i)) := by
    intro ε
    rw [T.map_sum_finset (fun _ j => rademacherSign (ε j) • v j) (fun _ => Finset.univ)]
    rw [Fintype.piFinset_univ]
    apply Finset.sum_congr rfl
    intro f _
    exact T.map_smul_univ (fun i => rademacherSign (ε (f i))) (fun i => v (f i))
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  -- Step 2: For each `f : Fin k → Fin k`, evaluate the sum over `ε : Fin k → Bool`.
  have hcoeff : ∀ f : Fin k → Fin k,
      (∑ ε : Fin k → Bool,
          (∏ j : Fin k, rademacherSign (ε j)) *
            ((∏ i : Fin k, rademacherSign (ε (f i))) * T (fun i => v (f i)))) =
        (if Function.Bijective f then (2 : ℝ) ^ k else 0) * T (fun i => v (f i)) := by
    intro f
    have hfactor : ∀ ε : Fin k → Bool,
        (∏ j : Fin k, rademacherSign (ε j)) *
          ((∏ i : Fin k, rademacherSign (ε (f i))) * T (fun i => v (f i))) =
        (∏ j : Fin k, rademacherSign (ε j) ^ (1 + (Finset.univ.filter (fun i : Fin k => f i = j)).card)) *
          T (fun i => v (f i)) := by
      intro ε
      rw [← mul_assoc]
      congr 1
      have hfib : (∏ i : Fin k, rademacherSign (ε (f i))) =
          ∏ j : Fin k, rademacherSign (ε j) ^ (Finset.univ.filter (fun i : Fin k => f i = j)).card := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        apply Finset.prod_congr rfl
        intro j _
        rw [Finset.prod_congr rfl (fun i hi => by
          rw [(Finset.mem_filter.mp hi).2])]
        rw [Finset.prod_const]
      rw [hfib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [pow_add, pow_one]
    simp_rw [hfactor, ← Finset.sum_mul]
    congr 1
    -- Apply `Fintype.prod_sum` to factor `∑ ε, ∏ j, ... = ∏ j, ∑ b, ...`.
    rw [← Fintype.prod_sum (fun (j : Fin k) (b : Bool) =>
      rademacherSign b ^ (1 + (Finset.univ.filter (fun i : Fin k => f i = j)).card))]
    simp_rw [sum_rademacherSign_pow]
    by_cases hbij : Function.Bijective f
    · rw [if_pos hbij]
      have hcard1 : ∀ j : Fin k, (Finset.univ.filter (fun i : Fin k => f i = j)).card = 1 := by
        intro j
        obtain ⟨i₀, hi₀⟩ := hbij.2 j
        have heq : Finset.univ.filter (fun i : Fin k => f i = j) = {i₀} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => hbij.1 (h.trans hi₀.symm), fun h => h ▸ hi₀⟩
        rw [heq, Finset.card_singleton]
      simp_rw [hcard1]
      have hev : Even (1 + 1) := ⟨1, rfl⟩
      simp [hev]
    · rw [if_neg hbij]
      have hnot_surj : ¬ Function.Surjective f := fun hs =>
        hbij ⟨(Finite.injective_iff_surjective).mpr hs, hs⟩
      rw [Function.Surjective] at hnot_surj
      push Not at hnot_surj
      obtain ⟨j₀, hj₀⟩ := hnot_surj
      apply Finset.prod_eq_zero (Finset.mem_univ j₀)
      have hcard0 : (Finset.univ.filter (fun i : Fin k => f i = j₀)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; exact hj₀ i
      rw [hcard0]
      norm_num
  simp_rw [hcoeff]
  -- Step 3: Restrict the sum to bijective `f : Fin k → Fin k`, i.e., `Equiv.Perm (Fin k)`.
  rw [show (∑ f : Fin k → Fin k,
        (if Function.Bijective f then (2 : ℝ) ^ k else 0) * T (fun i => v (f i))) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin k => Function.Bijective f),
        (2 : ℝ) ^ k * T (fun i => v (f i)) by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    split_ifs <;> simp]
  -- Every bijective `f` is a permutation `σ`, so `T (fun i => v (f i)) = T v`.
  have hval : ∀ f ∈ Finset.univ.filter (fun f : Fin k → Fin k => Function.Bijective f),
      (2 : ℝ) ^ k * T (fun i => v (f i)) = (2 : ℝ) ^ k * T v := by
    intro f hf
    have hbij : Function.Bijective f := (Finset.mem_filter.mp hf).2
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f hbij
    have hcomp : (fun i => v (f i)) = v ∘ σ := rfl
    rw [hcomp, hT v σ]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  -- Count the number of bijections `Fin k → Fin k` = `k!`.
  have hcard : (Finset.univ.filter (fun f : Fin k → Fin k => Function.Bijective f)).card = k.factorial := by
    have heq : (Finset.univ.filter (fun f : Fin k → Fin k => Function.Bijective f)).card =
        Fintype.card (Equiv.Perm (Fin k)) := by
      refine Finset.card_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro f₁ _ f₂ _ h
        exact funext fun i => congr_fun (congr_arg DFunLike.coe h) i
      · intro σ _
        exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, Equiv.ext fun _ => rfl⟩
    rw [heq, Fintype.card_perm, Fintype.card_fin]
  rw [hcard]
  ring

/-- Elementary Stirling/Taylor bound: `k ^ k ≤ exp k * k!` for all `k : ℕ`. -/
theorem pow_self_le_exp_mul_factorial (k : ℕ) :
    (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) := by
  have hsum : (∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ)) ≤ Real.exp (k : ℝ) :=
    Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
  have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := le_trans hterm hsum
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  exact (div_le_iff₀ hfact_pos).mp hle

/-- Elementary rational upper bound `Real.exp 1 ≤ 3`. -/
theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h16 := Real.add_one_le_exp (-(1 / 6 : ℝ))
  rw [Real.exp_neg] at h16
  have hp6 : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
  have h6 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    have := mul_le_mul_of_nonneg_right h16 hp6.le
    rw [inv_mul_cancel₀ hp6.ne'] at this; linarith
  have h6pow : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h6pow]
  linarith [pow_le_pow_left₀ hp6.le h6 6, show (6 / 5 : ℝ) ^ 6 = 46656 / 15625 by norm_num]

/-- Ray derivative identity: for `ContDiff ℝ ω f`, the `k`-th 1D derivative along `t ↦ a + t • w`
    equals `iteratedFDeriv ℝ k f a (fun _ => w)`. -/
theorem iteratedDeriv_ray_eq_iteratedFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ω f) (a w : E) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => f (a + t • w)) 0 = iteratedFDeriv ℝ k f a (fun _ : Fin k => w) := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) w
  have hcomp : (fun t : ℝ => f (a + t • w)) = (fun x => f (a + x)) ∘ L := by
    funext t; simp [L]
  rw [hcomp, iteratedDeriv_eq_iteratedFDeriv]
  have hf_add : ContDiff ℝ ω (fun x : E => f (a + x)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have h1 := L.iteratedFDeriv_comp_right hf_add (0 : ℝ) (i := k) (le_top : (k : WithTop ℕ∞) ≤ ω)
  rw [h1]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, L,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
  rw [iteratedFDeriv_comp_add_left k a (0 : E), add_zero]

/-- **Polarization Lifting Theorem (1D Ray Cauchy Bound ⇒ All-Order Mixed Fréchet Derivative Bound):**
    If `f : E → ℝ` is `ContDiff ℝ ω`, `M ≥ 0`, `R > 0`, and for every Rademacher average
    `w_ε = (1 / k) • ∑ j, s(ε j) • v j` (or `|f a| ≤ M` when `k = 0`) the 1D ray derivative satisfies
    `|iteratedDeriv k (fun t => f (a + t • w_ε)) 0| ≤ M * (1 / R) ^ k * k!`, then:
      `|iteratedFDeriv ℝ k f a v| ≤ M * (3 / R) ^ k * k!`. -/
theorem abs_iteratedFDeriv_le_of_ray_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ω f)
    {a : E} {k : ℕ} {v : Fin k → E}
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R)
    (h0 : k = 0 → |f a| ≤ M)
    (hray : k ≠ 0 → ∀ ε : Fin k → Bool,
      |iteratedDeriv k
        (fun t : ℝ => f (a + t • (((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j))) 0| ≤
        M * (1 / R) ^ k * (k.factorial : ℝ)) :
    |iteratedFDeriv ℝ k f a v| ≤ M * (3 / R) ^ k * (k.factorial : ℝ) := by
  by_cases hk : k = 0
  · subst hk
    simp only [iteratedFDeriv_zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    exact h0 rfl
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let T := (iteratedFDeriv ℝ k f a).toMultilinearMap
    have hsymm : ∀ (u : Fin k → E) (σ : Equiv.Perm (Fin k)), T (u ∘ σ) = T u :=
      fun u σ => hf.contDiffAt.iteratedFDeriv_comp_perm u σ
    have hpol := polarization_symmetric_multilinear T hsymm v
    have hpos_lhs : (0 : ℝ) < 2 ^ k * (k.factorial : ℝ) := by
      have := Nat.factorial_pos k; positivity
    have habs : (2 ^ k * (k.factorial : ℝ)) * |T v| ≤
        ∑ ε : Fin k → Bool,
          |(∏ j : Fin k, rademacherSign (ε j)) *
            T (fun _ => ∑ j : Fin k, rademacherSign (ε j) • v j)| := by
      rw [← abs_of_pos hpos_lhs, ← abs_mul, hpol]
      exact Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ ε : Fin k → Bool,
        |(∏ j : Fin k, rademacherSign (ε j)) *
          T (fun _ => ∑ j : Fin k, rademacherSign (ε j) • v j)| ≤
          (k : ℝ) ^ k * (M * (1 / R) ^ k * (k.factorial : ℝ)) := by
      intro ε
      rw [abs_mul, Finset.abs_prod]
      have hprod1 : (∏ j : Fin k, |rademacherSign (ε j)|) = 1 := by
        simp [abs_rademacherSign]
      rw [hprod1, one_mul]
      set w : E := ((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j
      have hsum_eq : (∑ j : Fin k, rademacherSign (ε j) • v j) = (k : ℝ) • w := by
        dsimp only [w]
        rw [smul_smul, mul_inv_cancel₀ hk_pos.ne', one_smul]
      have hhom : T (fun _ => ∑ j : Fin k, rademacherSign (ε j) • v j) =
          (k : ℝ) ^ k * T (fun _ => w) := by
        simp_rw [hsum_eq]
        rw [T.map_smul_univ (fun _ => (k : ℝ)) (fun _ => w)]
        simp [Finset.prod_const]
      rw [hhom, abs_mul, abs_of_pos (pow_pos hk_pos k)]
      have hTw : T (fun _ => w) = iteratedDeriv k (fun t : ℝ => f (a + t • w)) 0 :=
        (iteratedDeriv_ray_eq_iteratedFDeriv hf a w k).symm
      rw [hTw]
      exact mul_le_mul_of_nonneg_left (hray hk ε) (pow_pos hk_pos k).le
    have hsum_le : (2 ^ k * (k.factorial : ℝ)) * |T v| ≤
        (2 ^ k * (k.factorial : ℝ)) * (M * ((k : ℝ) / R) ^ k) := by
      calc (2 ^ k * (k.factorial : ℝ)) * |T v|
          ≤ ∑ _ε : Fin k → Bool, (k : ℝ) ^ k * (M * (1 / R) ^ k * (k.factorial : ℝ)) :=
            le_trans habs (Finset.sum_le_sum fun ε _ => hterm ε)
        _ = (Fintype.card (Fin k → Bool) : ℝ) * ((k : ℝ) ^ k * (M * (1 / R) ^ k * (k.factorial : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (2 : ℝ) ^ k * ((k : ℝ) ^ k * (M * (1 / R) ^ k * (k.factorial : ℝ))) := by
            simp [Fintype.card_bool, Fintype.card_fin]
        _ = (2 ^ k * (k.factorial : ℝ)) * (M * ((k : ℝ) / R) ^ k) := by
            rw [div_pow, div_pow, one_pow]; ring
    have hTv_le : |T v| ≤ M * ((k : ℝ) / R) ^ k :=
      le_of_mul_le_mul_left hsum_le hpos_lhs
    have hstirl : ((k : ℝ) / R) ^ k ≤ (3 / R) ^ k * (k.factorial : ℝ) := by
      rw [div_pow, div_pow, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (pow_pos hR k).le
      have hexp : Real.exp (k : ℝ) ≤ (3 : ℝ) ^ k := by
        rw [← mul_one (k : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_three k
      exact le_trans (pow_self_le_exp_mul_factorial k)
        (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _))
    exact le_trans hTv_le (by
      calc M * ((k : ℝ) / R) ^ k
          ≤ M * ((3 / R) ^ k * (k.factorial : ℝ)) := mul_le_mul_of_nonneg_left hstirl hM
        _ = M * (3 / R) ^ k * (k.factorial : ℝ) := by ring)

/-! ## Section 2: Entire Complexified `SU(2)` Haar Jacobian `cellHaarJacobianC` -/

/-- Entire complexification of the single-link `SU(2)` Haar Jacobian
    `J_Haar(r) = (sin (r / 2) / (r / 2)) ^ 2 = (2 * sincHalfSq (r ^ 2)) ^ 2`. -/
noncomputable def su2HaarJacobianC (z : Fin 3 → ℂ) : ℂ :=
  (2 * sincHalfSq (cLinkSq z)) ^ 2

/-- Entire complexification of the 45-link cell Haar Jacobian `cellHaarJacobian`. -/
noncomputable def cellHaarJacobianC (z : Fin 45 → Fin 3 → ℂ) : ℂ :=
  ∏ i : Fin 45, su2HaarJacobianC (z i)

theorem su2HaarJacobianC_ofReal (a : Fin 3 → ℝ) :
    su2HaarJacobianC (fun j => (a j : ℂ)) = ((su2HaarJacobian (linkNorm a) : ℝ) : ℂ) := by
  unfold su2HaarJacobianC su2HaarJacobian
  have hsq : cLinkSq (fun j => (a j : ℂ)) = ((linkNorm a : ℝ) : ℂ) ^ 2 := by
    unfold cLinkSq; dsimp only
    have h := linkNorm_sq_eq a
    exact_mod_cast h.symm
  rw [hsq, sincHalfSq_ofReal_sq]
  unfold sincHalf
  split_ifs with hr
  · norm_num
  · push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr]

theorem cellHaarJacobianC_ofReal (a : CellFluct) :
    cellHaarJacobianC (fun i j => (a i j : ℂ)) = ((cellHaarJacobian a : ℝ) : ℂ) := by
  unfold cellHaarJacobianC cellHaarJacobian
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact su2HaarJacobianC_ofReal (a i)

theorem differentiable_su2HaarJacobianC_ray (a v : Fin 3 → ℝ) :
    Differentiable ℂ (fun ζ : ℂ => su2HaarJacobianC (fun j => (a j : ℂ) + ζ * (v j : ℂ))) := by
  unfold su2HaarJacobianC
  have hsq : Differentiable ℂ (fun ζ : ℂ => cLinkSq (fun j => (a j : ℂ) + ζ * (v j : ℂ))) := by
    unfold cLinkSq
    fun_prop
  exact ((differentiable_sincHalfSq.comp hsq).const_mul 2).pow 2

theorem differentiable_cellHaarJacobianC_ray (a v : CellFluct) :
    Differentiable ℂ (fun ζ : ℂ => cellHaarJacobianC (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ))) := by
  unfold cellHaarJacobianC
  exact Differentiable.fun_finsetProd fun i _ => differentiable_su2HaarJacobianC_ray (a i) (v i)

/-- Single-link complexified Haar Jacobian bound on the small-field strip `cLinkNorm z ≤ 1 / 100`. -/
theorem norm_su2HaarJacobianC_le {z : Fin 3 → ℂ} (hz : cLinkNorm z ≤ 1 / 100) :
    ‖su2HaarJacobianC z‖ ≤ 1 + 1 / 50000 := by
  unfold su2HaarJacobianC
  have hu_le : ‖cLinkSq z‖ ≤ 1 / 10000 := by
    calc ‖cLinkSq z‖ ≤ cLinkNorm z ^ 2 := norm_cLinkSq_le z
      _ ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ (cLinkNorm_nonneg z) hz 2
      _ = 1 / 10000 := by norm_num
  have hrem := norm_sincHalfSq_rem_le (by linarith : ‖cLinkSq z‖ ≤ 1)
  have h2s : ‖(2 : ℂ) * sincHalfSq (cLinkSq z)‖ ≤ 1 + 1 / 120000 := by
    have hsplit : (2 : ℂ) * sincHalfSq (cLinkSq z) =
        1 + 2 * (sincHalfSq (cLinkSq z) - (1 / 2 : ℂ)) := by ring
    rw [hsplit]
    calc ‖(1 : ℂ) + 2 * (sincHalfSq (cLinkSq z) - (1 / 2 : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ) * (sincHalfSq (cLinkSq z) - (1 / 2 : ℂ))‖ := norm_add_le _ _
      _ = 1 + 2 * ‖sincHalfSq (cLinkSq z) - (1 / 2 : ℂ)‖ := by rw [norm_one, norm_mul]; norm_num
      _ ≤ 1 + 2 * ((1 / 24) * ‖cLinkSq z‖) := by linarith
      _ ≤ 1 + 2 * ((1 / 24) * (1 / 10000)) := by linarith
      _ = 1 + 1 / 120000 := by norm_num
  rw [norm_pow]
  calc ‖(2 : ℂ) * sincHalfSq (cLinkSq z)‖ ^ 2
      ≤ (1 + 1 / 120000) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2s 2
    _ ≤ 1 + 1 / 50000 := by norm_num

/-- 45-link cell complexified Haar Jacobian bound `‖cellHaarJacobianC z‖ ≤ 2` on
    `∀ i, cLinkNorm (z i) ≤ 1 / 100`. -/
theorem norm_cellHaarJacobianC_le {z : Fin 45 → Fin 3 → ℂ}
    (hz : ∀ i : Fin 45, cLinkNorm (z i) ≤ 1 / 100) :
    ‖cellHaarJacobianC z‖ ≤ 2 := by
  unfold cellHaarJacobianC
  rw [norm_prod]
  have hprod : (∏ i : Fin 45, ‖su2HaarJacobianC (z i)‖) ≤ (1 + 1 / 50000 : ℝ) ^ 45 := by
    calc (∏ i : Fin 45, ‖su2HaarJacobianC (z i)‖)
        ≤ ∏ _i : Fin 45, (1 + 1 / 50000 : ℝ) :=
          Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => norm_su2HaarJacobianC_le (hz i))
      _ = (1 + 1 / 50000 : ℝ) ^ 45 := by simp
  have hexp_bound : (1 + 1 / 50000 : ℝ) ^ 45 ≤ 2 := by
    have h1 : (1 + 1 / 50000 : ℝ) ≤ Real.exp (1 / 50000 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 50000 : ℝ)]
    have h2 : (1 + 1 / 50000 : ℝ) ^ 45 ≤ Real.exp (45 / 50000 : ℝ) := by
      calc (1 + 1 / 50000 : ℝ) ^ 45
          ≤ (Real.exp (1 / 50000 : ℝ)) ^ 45 := pow_le_pow_left₀ (by positivity) h1 45
        _ = Real.exp ((45 : ℕ) * (1 / 50000 : ℝ)) := (Real.exp_nat_mul _ 45).symm
        _ = Real.exp (45 / 50000 : ℝ) := by norm_num
    have h3 : Real.exp (45 / 50000 : ℝ) ≤ Real.exp (1 / 2 : ℝ) :=
      Real.exp_le_exp.mpr (by norm_num)
    have h4 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hneg := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg] at hneg
      have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have := mul_le_mul_of_nonneg_right hneg hp.le
      rw [inv_mul_cancel₀ hp.ne'] at this
      linarith
    exact le_trans h2 (le_trans h3 h4)
  exact le_trans hprod hexp_bound

/-! ## Section 3: Real-Analyticity (`ContDiff ℝ ω`) of `cellWilsonHaarWeight` -/

/-- Full real small-field single-cell vertex weight combining the 45-link `SU(2)` Haar Jacobian
    and the non-Gaussian Wilson remainder Boltzmann factor:
      `cellWilsonHaarWeight S β a = cellHaarJacobian a * exp(-cellWilsonActionRem S β a)`. -/
noncomputable def cellWilsonHaarWeight {P : Type*} [Fintype P]
    (S : CellPlaquetteSystem P) (β : ℝ) (a : CellFluct) : ℝ :=
  cellHaarJacobian a * Real.exp (-(cellWilsonActionRem S β a))

/-- Entire complexification of `cellWilsonHaarWeight S β`. -/
noncomputable def cellWilsonHaarWeightC {P : Type*} [Fintype P]
    (S : CellPlaquetteSystem P) (β : ℝ) (z : Fin 45 → Fin 3 → ℂ) : ℂ :=
  cellHaarJacobianC z * Complex.exp (-(cellWilsonActionRemC S β z))

theorem cellWilsonHaarWeightC_ofReal {P : Type*} [Fintype P]
    (S : CellPlaquetteSystem P) (β : ℝ) (a : CellFluct) :
    cellWilsonHaarWeightC S β (fun i j => (a i j : ℂ)) = ((cellWilsonHaarWeight S β a : ℝ) : ℂ) := by
  unfold cellWilsonHaarWeightC cellWilsonHaarWeight
  rw [cellHaarJacobianC_ofReal, cellWilsonActionRemC_ofReal, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul]

theorem differentiable_cellWilsonHaarWeightC_ray {P : Type*} [Fintype P]
    (S : CellPlaquetteSystem P) (β : ℝ) (a v : CellFluct) :
    Differentiable ℂ (fun ζ : ℂ =>
      cellWilsonHaarWeightC S β (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ))) := by
  unfold cellWilsonHaarWeightC
  exact (differentiable_cellHaarJacobianC_ray a v).mul
    (Complex.differentiable_exp.comp (differentiable_cellWilsonActionRemC_ray S β a v).neg)

/-- `cosHalfSq` restricted to `ℝ` is `ContDiff ℝ ω`. -/
theorem contDiff_cosHalfSq_real :
    ContDiff ℝ ω (fun u : ℝ => cosHalfSq (u : ℂ)) :=
  (differentiable_cosHalfSq.contDiff (n := ω)).restrict_scalars ℝ |>.comp Complex.ofRealCLM.contDiff

/-- `sincHalfSq` restricted to `ℝ` is `ContDiff ℝ ω`. -/
theorem contDiff_sincHalfSq_real :
    ContDiff ℝ ω (fun u : ℝ => sincHalfSq (u : ℂ)) :=
  (differentiable_sincHalfSq.contDiff (n := ω)).restrict_scalars ℝ |>.comp Complex.ofRealCLM.contDiff

/-- Coordinate projection `a ↦ a i j` on `CellFluct` is `ContDiff ℝ ω`. -/
theorem contDiff_cellCoord (i : Fin 45) (j : Fin 3) :
    ContDiff ℝ ω (fun a : CellFluct => a i j) :=
  (contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Fin 3 → ℝ) i)

/-- Finite product of `ContDiff ℝ ω` complex-valued functions is `ContDiff ℝ ω`. -/
private theorem contDiff_finset_prod_complex {ι : Type*} (s : Finset ι)
    (f : ι → CellFluct → ℂ) (hf : ∀ i ∈ s, ContDiff ℝ ω (f i)) :
    ContDiff ℝ ω (fun a => ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ ω (fun _ : CellFluct => (1 : ℂ)))
  | insert i s hi ih =>
    have heq : (fun a => ∏ j ∈ insert i s, f j a) = fun a => f i a * ∏ j ∈ s, f j a := by
      funext a; exact Finset.prod_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- Real-analyticity (`ContDiff ℝ ω`) of `cellHaarJacobian`. -/
theorem contDiff_cellHaarJacobian : ContDiff ℝ ω cellHaarJacobian := by
  have heq : cellHaarJacobian =
      fun a : CellFluct => Complex.re (cellHaarJacobianC (fun i j => (a i j : ℂ))) := by
    funext a
    rw [cellHaarJacobianC_ofReal, Complex.ofReal_re]
  rw [heq]
  change ContDiff ℝ ω (Complex.reCLM ∘ fun a : CellFluct => cellHaarJacobianC (fun i j => (a i j : ℂ)))
  apply Complex.reCLM.contDiff.comp
  unfold cellHaarJacobianC
  apply contDiff_finset_prod_complex
  intro i _
  unfold su2HaarJacobianC
  have hsq : ContDiff ℝ ω (fun a : CellFluct => cLinkSq (fun j => (a i j : ℂ))) := by
    have hsq_eq : (fun a : CellFluct => cLinkSq (fun j => (a i j : ℂ))) =
        fun a : CellFluct => (((a i 0 ^ 2 + a i 1 ^ 2 + a i 2 ^ 2 : ℝ) : ℂ)) := by
      funext a; unfold cLinkSq; push_cast; rfl
    rw [hsq_eq]
    exact Complex.ofRealCLM.contDiff.comp
      ((((contDiff_cellCoord i 0).pow 2).add ((contDiff_cellCoord i 1).pow 2)).add
        ((contDiff_cellCoord i 2).pow 2))
  have hsinc : ContDiff ℝ ω (fun a : CellFluct => sincHalfSq (cLinkSq (fun j => (a i j : ℂ)))) :=
    ((differentiable_sincHalfSq.contDiff (n := ω)).restrict_scalars ℝ).comp hsq
  exact (contDiff_const.mul hsinc).pow 2

/-- Real-analyticity (`ContDiff ℝ ω`) of `su2ExpC` components along a cell link `i`. -/
theorem contDiff_su2ExpC_components (i : Fin 45) :
    ContDiff ℝ ω (fun a : CellFluct => (su2ExpC (fun j => (a i j : ℂ))).w) ∧
    ContDiff ℝ ω (fun a : CellFluct => (su2ExpC (fun j => (a i j : ℂ))).x) ∧
    ContDiff ℝ ω (fun a : CellFluct => (su2ExpC (fun j => (a i j : ℂ))).y) ∧
    ContDiff ℝ ω (fun a : CellFluct => (su2ExpC (fun j => (a i j : ℂ))).z) := by
  have hsq : ContDiff ℝ ω (fun a : CellFluct => cLinkSq (fun j => (a i j : ℂ))) := by
    have hsq_eq : (fun a : CellFluct => cLinkSq (fun j => (a i j : ℂ))) =
        fun a : CellFluct => (((a i 0 ^ 2 + a i 1 ^ 2 + a i 2 ^ 2 : ℝ) : ℂ)) := by
      funext a; unfold cLinkSq; push_cast; rfl
    rw [hsq_eq]
    exact Complex.ofRealCLM.contDiff.comp
      ((((contDiff_cellCoord i 0).pow 2).add ((contDiff_cellCoord i 1).pow 2)).add
        ((contDiff_cellCoord i 2).pow 2))
  have hcos : ContDiff ℝ ω (fun a : CellFluct => cosHalfSq (cLinkSq (fun j => (a i j : ℂ)))) :=
    ((differentiable_cosHalfSq.contDiff (n := ω)).restrict_scalars ℝ).comp hsq
  have hsinc : ContDiff ℝ ω (fun a : CellFluct => sincHalfSq (cLinkSq (fun j => (a i j : ℂ)))) :=
    ((differentiable_sincHalfSq.contDiff (n := ω)).restrict_scalars ℝ).comp hsq
  have hc0 : ContDiff ℝ ω (fun a : CellFluct => (a i 0 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_cellCoord i 0)
  have hc1 : ContDiff ℝ ω (fun a : CellFluct => (a i 1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_cellCoord i 1)
  have hc2 : ContDiff ℝ ω (fun a : CellFluct => (a i 2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_cellCoord i 2)
  exact ⟨hcos, hsinc.mul hc0, hsinc.mul hc1, hsinc.mul hc2⟩

private theorem contDiff_quatC_mul {q₁ q₂ : CellFluct → SU2QuatC}
    (h1 : ContDiff ℝ ω (fun a => (q₁ a).w) ∧ ContDiff ℝ ω (fun a => (q₁ a).x) ∧
          ContDiff ℝ ω (fun a => (q₁ a).y) ∧ ContDiff ℝ ω (fun a => (q₁ a).z))
    (h2 : ContDiff ℝ ω (fun a => (q₂ a).w) ∧ ContDiff ℝ ω (fun a => (q₂ a).x) ∧
          ContDiff ℝ ω (fun a => (q₂ a).y) ∧ ContDiff ℝ ω (fun a => (q₂ a).z)) :
    ContDiff ℝ ω (fun a => ((q₁ a).mul (q₂ a)).w) ∧
    ContDiff ℝ ω (fun a => ((q₁ a).mul (q₂ a)).x) ∧
    ContDiff ℝ ω (fun a => ((q₁ a).mul (q₂ a)).y) ∧
    ContDiff ℝ ω (fun a => ((q₁ a).mul (q₂ a)).z) := by
  obtain ⟨h1w, h1x, h1y, h1z⟩ := h1
  obtain ⟨h2w, h2x, h2y, h2z⟩ := h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((h1w.mul h2w).sub (h1x.mul h2x)).sub (h1y.mul h2y)).sub (h1z.mul h2z)
  · exact (((h1w.mul h2x).add (h1x.mul h2w)).add (h1y.mul h2z)).sub (h1z.mul h2y)
  · exact (((h1w.mul h2y).sub (h1x.mul h2z)).add (h1y.mul h2w)).add (h1z.mul h2x)
  · exact (((h1w.mul h2z).add (h1x.mul h2y)).sub (h1y.mul h2x)).add (h1z.mul h2w)

private theorem contDiff_quatC_conj {q : CellFluct → SU2QuatC}
    (h : ContDiff ℝ ω (fun a => (q a).w) ∧ ContDiff ℝ ω (fun a => (q a).x) ∧
         ContDiff ℝ ω (fun a => (q a).y) ∧ ContDiff ℝ ω (fun a => (q a).z)) :
    ContDiff ℝ ω (fun a => (q a).conj.w) ∧ ContDiff ℝ ω (fun a => (q a).conj.x) ∧
    ContDiff ℝ ω (fun a => (q a).conj.y) ∧ ContDiff ℝ ω (fun a => (q a).conj.z) :=
  ⟨h.1, h.2.1.neg, h.2.2.1.neg, h.2.2.2.neg⟩

private theorem contDiff_quatC_const (q : SU2QuatC) :
    ContDiff ℝ ω (fun _ : CellFluct => q.w) ∧ ContDiff ℝ ω (fun _ : CellFluct => q.x) ∧
    ContDiff ℝ ω (fun _ : CellFluct => q.y) ∧ ContDiff ℝ ω (fun _ : CellFluct => q.z) :=
  ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const⟩

private theorem contDiff_su2ExpTermC (d : Fin 5) (f : CellFluct → Fin 3 → ℂ)
    (hf : ∀ j : Fin 3, ContDiff ℝ ω (fun a => f a j)) :
    ContDiff ℝ ω (fun a => (su2ExpTermC d (f a)).w) ∧
    ContDiff ℝ ω (fun a => (su2ExpTermC d (f a)).x) ∧
    ContDiff ℝ ω (fun a => (su2ExpTermC d (f a)).y) ∧
    ContDiff ℝ ω (fun a => (su2ExpTermC d (f a)).z) := by
  have hsq : ContDiff ℝ ω (fun a => cLinkSq (f a)) := by
    unfold cLinkSq
    exact (((hf 0).pow 2).add ((hf 1).pow 2)).add ((hf 2).pow 2)
  have hcos : ContDiff ℝ ω (fun a => cosHalfSq (cLinkSq (f a))) :=
    ((differentiable_cosHalfSq.contDiff (n := ω)).restrict_scalars ℝ).comp hsq
  have hsinc : ContDiff ℝ ω (fun a => sincHalfSq (cLinkSq (f a))) :=
    ((differentiable_sincHalfSq.contDiff (n := ω)).restrict_scalars ℝ).comp hsq
  fin_cases d
  · exact ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const⟩
  · exact ⟨contDiff_const, contDiff_const.mul (hf 0), contDiff_const.mul (hf 1),
      contDiff_const.mul (hf 2)⟩
  · exact ⟨(hsq.div_const 8).neg, contDiff_const, contDiff_const, contDiff_const⟩
  · exact ⟨contDiff_const, (hsinc.sub contDiff_const).mul (hf 0),
      (hsinc.sub contDiff_const).mul (hf 1), (hsinc.sub contDiff_const).mul (hf 2)⟩
  · exact ⟨(hcos.sub contDiff_const).add (hsq.div_const 8),
      contDiff_const, contDiff_const, contDiff_const⟩

/-- Real-analyticity (`ContDiff ℝ ω`) of `cellWilsonActionRem S β`. -/
theorem contDiff_cellWilsonActionRem {P : Type*} [Fintype P]
    (S : CellPlaquetteSystem P) (β : ℝ) :
    ContDiff ℝ ω (cellWilsonActionRem S β) := by
  have heq : cellWilsonActionRem S β =
      fun a : CellFluct => Complex.re (cellWilsonActionRemC S β (fun i j => (a i j : ℂ))) := by
    funext a
    rw [cellWilsonActionRemC_ofReal, Complex.ofReal_re]
  rw [heq]
  change ContDiff ℝ ω (Complex.reCLM ∘ fun a : CellFluct => cellWilsonActionRemC S β (fun i j => (a i j : ℂ)))
  apply Complex.reCLM.contDiff.comp
  unfold cellWilsonActionRemC
  apply contDiff_const.mul
  apply ContDiff.sum
  intro p _
  unfold wilsonPlaquetteRemC
  apply ContDiff.neg
  apply ContDiff.sum
  intro d _
  unfold plaquetteMultiTermC
  have hslot : ∀ m : Fin 4, ∀ j : Fin 3,
      ContDiff ℝ ω (fun a : CellFluct => cellPlaqFluctC S p (fun i c => (a i c : ℂ)) m j) := by
    intro m j
    unfold cellPlaqFluctC
    cases S.edge p m with
    | none => exact contDiff_const
    | some i => exact Complex.ofRealCLM.contDiff.comp (contDiff_cellCoord i j)
  have ht : ∀ m : Fin 4,
      ContDiff ℝ ω (fun a : CellFluct => (su2ExpTermC (d m) (cellPlaqFluctC S p (fun i c => (a i c : ℂ)) m)).w) ∧
      ContDiff ℝ ω (fun a : CellFluct => (su2ExpTermC (d m) (cellPlaqFluctC S p (fun i c => (a i c : ℂ)) m)).x) ∧
      ContDiff ℝ ω (fun a : CellFluct => (su2ExpTermC (d m) (cellPlaqFluctC S p (fun i c => (a i c : ℂ)) m)).y) ∧
      ContDiff ℝ ω (fun a : CellFluct => (su2ExpTermC (d m) (cellPlaqFluctC S p (fun i c => (a i c : ℂ)) m)).z) :=
    fun m => contDiff_su2ExpTermC (d m) _ (hslot m)
  exact (contDiff_quatC_mul
    (contDiff_quatC_mul
      (contDiff_quatC_mul
        (contDiff_quatC_mul (contDiff_quatC_const _) (ht 0))
        (contDiff_quatC_mul (contDiff_quatC_const _) (ht 1)))
      (contDiff_quatC_mul (contDiff_quatC_conj (ht 2)) (contDiff_quatC_const _)))
    (contDiff_quatC_mul (contDiff_quatC_conj (ht 3)) (contDiff_quatC_const _))).1

/-- Real-analyticity (`ContDiff ℝ ω`) of the full Haar-weighted Wilson small-field vertex
    `cellWilsonHaarWeight S β`. -/
theorem contDiff_cellWilsonHaarWeight {P : Type*} [Fintype P]
    (S : CellPlaquetteSystem P) (β : ℝ) :
    ContDiff ℝ ω (cellWilsonHaarWeight S β) :=
  contDiff_cellHaarJacobian.mul (contDiff_cellWilsonActionRem S β).neg.exp

/-! ## Section 4: Concrete All-Order Mixed Partial Derivative Bounds (Unrescaled & Gaussian-Rescaled) -/

/-- Triangle inequality for `linkNorm` on `Fin 3 → ℝ`. -/
theorem linkNorm_add_le (u v : Fin 3 → ℝ) :
    linkNorm (u + v) ≤ linkNorm u + linkNorm v := by
  have hcs : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 ≤ linkNorm u * linkNorm v := by
    have hsq : (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 ≤ linkNorm u ^ 2 * linkNorm v ^ 2 := by
      rw [linkNorm_sq_eq, linkNorm_sq_eq]
      nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
        sq_nonneg (u 0 * v 2 - u 2 * v 0),
        sq_nonneg (u 1 * v 2 - u 2 * v 1)]
    have hnn : 0 ≤ linkNorm u * linkNorm v := mul_nonneg (linkNorm_nonneg u) (linkNorm_nonneg v)
    nlinarith [show linkNorm u ^ 2 * linkNorm v ^ 2 = (linkNorm u * linkNorm v) ^ 2 by ring]
  have hsq : linkNorm (u + v) ^ 2 ≤ (linkNorm u + linkNorm v) ^ 2 := by
    rw [linkNorm_sq_eq]
    have hu := linkNorm_sq_eq u
    have hv := linkNorm_sq_eq v
    simp only [Pi.add_apply]
    nlinarith
  have hnn_l : 0 ≤ linkNorm (u + v) := linkNorm_nonneg _
  have hnn_r : 0 ≤ linkNorm u + linkNorm v := add_nonneg (linkNorm_nonneg u) (linkNorm_nonneg v)
  nlinarith

/-- Positive homogeneity of `linkNorm` on `Fin 3 → ℝ`. -/
theorem linkNorm_smul (c : ℝ) (u : Fin 3 → ℝ) :
    linkNorm (c • u) = |c| * linkNorm u := by
  unfold linkNorm
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show (c * u 0) ^ 2 + (c * u 1) ^ 2 + (c * u 2) ^ 2 =
      c ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Finite-sum triangle inequality for `linkNorm`. -/
theorem linkNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Fin 3 → ℝ) :
    linkNorm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, linkNorm (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linkNorm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (linkNorm_add_le _ _) (add_le_add le_rfl ih)

/-- Every Rademacher average of `k ≥ 1` unit-link directions `v : Fin k → CellFluct` is again
    a unit-link direction (`∀ i, linkNorm (w i) ≤ 1`). -/
theorem linkNorm_rademacher_avg_le_one {k : ℕ} (hk : k ≠ 0)
    {v : Fin k → CellFluct} (hv : ∀ j i, linkNorm (v j i) ≤ 1)
    (ε : Fin k → Bool) (i : Fin 45) :
    linkNorm ((((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j) i) ≤ 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hpi : ((((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j) i) =
      ((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j i := by
    simp [Finset.sum_apply]
  rw [hpi, linkNorm_smul, abs_of_pos (inv_pos.mpr hk_pos)]
  calc (k : ℝ)⁻¹ * linkNorm (∑ j : Fin k, rademacherSign (ε j) • v j i)
      ≤ (k : ℝ)⁻¹ * ∑ j : Fin k, linkNorm (rademacherSign (ε j) • v j i) :=
        mul_le_mul_of_nonneg_left (linkNorm_sum_le _ _) (inv_pos.mpr hk_pos).le
    _ ≤ (k : ℝ)⁻¹ * ∑ _j : Fin k, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hk_pos).le
        apply Finset.sum_le_sum
        intro j _
        rw [linkNorm_smul, abs_rademacherSign, one_mul]
        exact hv j i
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ hk_pos.ne']

/-- Helper: on `Ω_sf(β^(-3/8))` with `β ≥ 1350000^8`, `2 * shrinkingCutoff β ≤ 1 / 100`. -/
theorem two_mul_shrinkingCutoff_le_one_div_hundred {β : ℝ} (hβ : (1350000 : ℝ) ^ 8 ≤ β) :
    2 * shrinkingCutoff β ≤ 1 / 100 := by
  have hβpos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hpow8 : (1350000 : ℝ) ≤ β ^ (1 / 8 : ℝ) := by
    have hle := Real.rpow_le_rpow (by positivity) hβ (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast (1350000 : ℝ) 8, ← Real.rpow_mul (by norm_num)] at hle
    norm_num at hle; exact hle
  have hpow38 : (1350000 : ℝ) ≤ β ^ (3 / 8 : ℝ) := by
    have h1 : (1 : ℝ) ≤ β ^ (1 / 8 : ℝ) := by linarith
    have h3 : (β ^ (1 / 8 : ℝ)) ^ 3 = β ^ (3 / 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hβpos.le]; norm_num
    rw [← h3]
    calc (1350000 : ℝ) ≤ β ^ (1 / 8 : ℝ) := hpow8
      _ = β ^ (1 / 8 : ℝ) * 1 * 1 := by ring
      _ ≤ β ^ (1 / 8 : ℝ) * β ^ (1 / 8 : ℝ) * β ^ (1 / 8 : ℝ) := by nlinarith
      _ = (β ^ (1 / 8 : ℝ)) ^ 3 := by ring
  unfold shrinkingCutoff
  rw [Real.rpow_neg hβpos.le, ← div_eq_mul_inv]
  have hdiv : (2 : ℝ) / β ^ (3 / 8 : ℝ) ≤ 2 / 1350000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow38
  linarith

/-- **1D Ray Derivative Bound for the Full Haar-Weighted Vertex (`M_full = 6`):**
    On `Ω_sf(β^(-3/8))` with `β ≥ 1350000^8` and `∀ i, linkNorm (v i) ≤ 1`:
      `|iteratedDeriv k (fun t => cellWilsonHaarWeight S β (a + t • v)) 0| ≤ 6 * (β ^ (3 / 8 : ℝ)) ^ k * k!`. -/
theorem abs_iteratedDeriv_haarBoltzmann_le
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β : ℝ} (hβ : (1350000 : ℝ) ^ 8 ≤ β)
    {a v : CellFluct}
    (ha : a ∈ cellSmallFieldDomain (shrinkingCutoff β))
    (hv : ∀ i : Fin 45, linkNorm (v i) ≤ 1)
    (k : ℕ) :
    |iteratedDeriv k (fun t : ℝ => cellWilsonHaarWeight S β (a + t • v)) 0| ≤
      6 * (β ^ (3 / 8 : ℝ)) ^ k * (k.factorial : ℝ) := by
  have hβ324 : 324 ≤ β := le_trans (by norm_num) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβpos : 0 < β := by linarith
  set R : ℝ := shrinkingCutoff β
  have hR_pos : 0 < R := shrinkingCutoff_pos hβ1
  have h2R_100 : 2 * R ≤ 1 / 100 := two_mul_shrinkingCutoff_le_one_div_hundred hβ
  have hR_q : R ≤ 1 / 4 := by linarith
  set F : ℂ → ℂ := fun ζ =>
    cellWilsonHaarWeightC S β (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ))
  have hF_diff : Differentiable ℂ F := differentiable_cellWilsonHaarWeightC_ray S β a v
  have hfg : ∀ t : ℝ, F (t : ℂ) = ((cellWilsonHaarWeight S β (a + t • v) : ℝ) : ℂ) := fun t => by
    dsimp only [F]
    have hrew : (fun i j => (a i j : ℂ) + (t : ℂ) * (v i j : ℂ)) =
        fun i j => (((a + t • v) i j : ℝ) : ℂ) := by
      funext i j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrew, cellWilsonHaarWeightC_ofReal]
  have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖F ζ‖ ≤ 6 := by
    intro ζ hζ
    have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hz : ∀ i : Fin 45, cLinkNorm (fun j => (a i j : ℂ) + ζ * (v i j : ℂ)) ≤ 2 * R := by
      intro i
      have h1 := cLinkNorm_ray_le (a i) (v i) ζ
      rw [hζR] at h1
      have h2 := mul_le_mul_of_nonneg_left (hv i) hR_pos.le
      linarith [ha i]
    have hhaar : ‖cellHaarJacobianC (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ))‖ ≤ 2 :=
      norm_cellHaarJacobianC_le (fun i => le_trans (hz i) h2R_100)
    have hrem := norm_cellWilsonActionRemC_le S hβpos.le (by positivity) (by linarith)
      (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ)) hz
    have hβR3 : β * R ^ 3 = (β ^ (1 / 8 : ℝ))⁻¹ := by
      dsimp only [R, shrinkingCutoff]
      rw [← Real.rpow_natCast (β ^ (-(3 / 8 : ℝ))) 3, ← Real.rpow_mul hβpos.le]
      have h1eq : β * β ^ (-(3 / 8 : ℝ) * (3 : ℕ)) = β ^ (1 : ℝ) * β ^ (-(9 / 8 : ℝ)) := by
        rw [Real.rpow_one]; norm_num
      rw [h1eq, ← Real.rpow_add hβpos, show (1 : ℝ) + -(9 / 8 : ℝ) = -(1 / 8 : ℝ) by norm_num,
        Real.rpow_neg hβpos.le]
    have hrem_le1 : ‖cellWilsonActionRemC S β (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ))‖ ≤ 1 := by
      have hpow8 : (1350000 : ℝ) ≤ β ^ (1 / 8 : ℝ) := by
        have hle := Real.rpow_le_rpow (by positivity) hβ (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [← Real.rpow_natCast (1350000 : ℝ) 8, ← Real.rpow_mul (by norm_num)] at hle
        norm_num at hle; exact hle
      have hpos8 : 0 < β ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hβpos _
      calc ‖cellWilsonActionRemC S β (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ))‖
          ≤ 168750 * β * (2 * R) ^ 3 := hrem
        _ = 1350000 * (β * R ^ 3) := by ring
        _ = 1350000 / β ^ (1 / 8 : ℝ) := by rw [hβR3, ← div_eq_mul_inv]
        _ ≤ 1 := by rw [div_le_one hpos8]; exact hpow8
    have hexp : ‖Complex.exp (-(cellWilsonActionRemC S β (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ))))‖ ≤ 3 := by
      rw [Complex.norm_exp]
      have hre : (-(cellWilsonActionRemC S β (fun i j => (a i j : ℂ) + ζ * (v i j : ℂ)))).re ≤ 1 :=
        le_trans (Complex.re_le_norm _) (by rw [norm_neg]; exact hrem_le1)
      exact le_trans (Real.exp_le_exp.mpr hre) exp_one_le_three
    dsimp only [F, cellWilsonHaarWeightC]
    rw [norm_mul]
    calc ‖cellHaarJacobianC _‖ * ‖Complex.exp _‖
        ≤ 2 * 3 := mul_le_mul hhaar hexp (norm_nonneg _) (by norm_num)
      _ = 6 := by norm_num
  have hc := abs_iteratedDeriv_real_le_of_entire hF_diff hfg hR_pos hbound k
  have hinvR : 1 / R = β ^ (3 / 8 : ℝ) := by
    dsimp only [R, shrinkingCutoff]
    rw [Real.rpow_neg hβpos.le, one_div, inv_inv]
  rwa [hinvR] at hc

/-- **Headline Unrescaled All-Order Mixed Partial Derivative Bound (`M_full = 6`):**
    For ALL `k : ℕ`, ALL `k`-tuples of unit-link directions `v : Fin k → CellFluct`
    (`∀ j i, linkNorm (v j i) ≤ 1`), `a ∈ cellSmallFieldDomain (shrinkingCutoff β)`, and
    `β ≥ (1350000 : ℝ) ^ 8`:
      `|iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v| ≤ 6 * (3 * β ^ (3 / 8 : ℝ)) ^ k * k!`. -/
theorem abs_iteratedFDeriv_haarBoltzmann_le
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β : ℝ} (hβ : (1350000 : ℝ) ^ 8 ≤ β)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain (shrinkingCutoff β))
    {k : ℕ} {v : Fin k → CellFluct}
    (hv : ∀ j : Fin k, ∀ i : Fin 45, linkNorm (v j i) ≤ 1) :
    |iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v| ≤
      6 * (3 * β ^ (3 / 8 : ℝ)) ^ k * (k.factorial : ℝ) := by
  have hβ1 : 1 ≤ β := le_trans (by norm_num) hβ
  have hβpos : 0 < β := by linarith
  set R : ℝ := shrinkingCutoff β
  have hR_pos : 0 < R := shrinkingCutoff_pos hβ1
  have hinvR : 1 / R = β ^ (3 / 8 : ℝ) := by
    dsimp only [R, shrinkingCutoff]
    rw [Real.rpow_neg hβpos.le, one_div, inv_inv]
  have h3R : 3 / R = 3 * β ^ (3 / 8 : ℝ) := by
    rw [div_eq_mul_one_div, hinvR]
  rw [← h3R]
  refine abs_iteratedFDeriv_le_of_ray_bound (contDiff_cellWilsonHaarWeight S β)
    (by norm_num : (0 : ℝ) ≤ 6) hR_pos ?_ ?_
  · intro _
    have h0 := abs_iteratedDeriv_haarBoltzmann_le S hβ ha (v := 0) (fun _ => by simp [linkNorm]) 0
    simpa [iteratedDeriv_zero] using h0
  · intro hk ε
    rw [hinvR]
    exact abs_iteratedDeriv_haarBoltzmann_le S hβ ha (linkNorm_rademacher_avg_le_one hk hv ε) k

/-- **Headline Gaussian-Rescaled All-Order Mixed Partial Derivative Bound (`M_full = 6, C_full = 1 / 2`):**
    In standard Gaussian coordinates `a + (1 / √β) • x` (matching `correlatedCellGaussian` and
    Session 1's `BlockSpinBKARVertexExpansion`), for ALL `k : ℕ`, ALL `k`-tuples of unit-link
    directions `v : Fin k → CellFluct`, `a ∈ cellSmallFieldDomain (shrinkingCutoff β)`, and
    `β ≥ (1350000 : ℝ) ^ 8`:
      `|(1 / √β) ^ k * iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v|`
      `  ≤ 6 * (3 * β ^ (-(1 / 8 : ℝ))) ^ k * k! ≤ 6 * (1 / 2 : ℝ) ^ k * k!`. -/
theorem abs_iteratedFDeriv_haarBoltzmann_rescaled_le
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β : ℝ} (hβ : (1350000 : ℝ) ^ 8 ≤ β)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain (shrinkingCutoff β))
    {k : ℕ} {v : Fin k → CellFluct}
    (hv : ∀ j : Fin k, ∀ i : Fin 45, linkNorm (v j i) ≤ 1) :
    |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v| ≤
      6 * (3 * β ^ (-(1 / 8 : ℝ))) ^ k * (k.factorial : ℝ) ∧
    |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v| ≤
      6 * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) := by
  have hβpos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβpos
  have hunr := abs_iteratedFDeriv_haarBoltzmann_le S hβ ha hv
  have hscale : (1 / Real.sqrt β) * (3 * β ^ (3 / 8 : ℝ)) = 3 * β ^ (-(1 / 8 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hβpos.le]
    have hmul : β ^ (-(1 / 2 : ℝ)) * β ^ (3 / 8 : ℝ) = β ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_add hβpos]; norm_num
    calc β ^ (-(1 / 2 : ℝ)) * (3 * β ^ (3 / 8 : ℝ))
        = 3 * (β ^ (-(1 / 2 : ℝ)) * β ^ (3 / 8 : ℝ)) := by ring
      _ = 3 * β ^ (-(1 / 8 : ℝ)) := by rw [hmul]
  have hmain : |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v| ≤
      6 * (3 * β ^ (-(1 / 8 : ℝ))) ^ k * (k.factorial : ℝ) := by
    rw [abs_mul, abs_of_pos (pow_pos (div_pos one_pos hrt_pos) k)]
    calc (1 / Real.sqrt β) ^ k * |iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v|
        ≤ (1 / Real.sqrt β) ^ k * (6 * (3 * β ^ (3 / 8 : ℝ)) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hunr (pow_pos (div_pos one_pos hrt_pos) k).le
      _ = 6 * ((1 / Real.sqrt β) * (3 * β ^ (3 / 8 : ℝ))) ^ k * (k.factorial : ℝ) := by
          rw [mul_pow]; ring
      _ = 6 * (3 * β ^ (-(1 / 8 : ℝ))) ^ k * (k.factorial : ℝ) := by rw [hscale]
  refine ⟨hmain, le_trans hmain ?_⟩
  have hdecay : 3 * β ^ (-(1 / 8 : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg hβpos.le, ← div_eq_mul_inv]
    have hpow8 : (6 : ℝ) ≤ β ^ (1 / 8 : ℝ) := by
      have h68 : (6 : ℝ) ^ 8 ≤ β := le_trans (by norm_num) hβ
      have hle := Real.rpow_le_rpow (by positivity) h68 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast (6 : ℝ) 8, ← Real.rpow_mul (by norm_num)] at hle
      norm_num at hle; exact hle
    have hdiv : (3 : ℝ) / β ^ (1 / 8 : ℝ) ≤ 3 / 6 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow8
    linarith
  have hpow := pow_le_pow_left₀ (by positivity) hdecay k
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
    (Nat.cast_nonneg _)

/-- Standard coordinate basis vector `e_{i, c} ∈ CellFluct` (1 at link `i`, color `c`, 0 elsewhere). -/
def cellCoordBasis (ic : Fin 45 × Fin 3) : CellFluct :=
  fun i j => if i = ic.1 ∧ j = ic.2 then 1 else 0

theorem linkNorm_cellCoordBasis_le_one (ic : Fin 45 × Fin 3) (i : Fin 45) :
    linkNorm (cellCoordBasis ic i) ≤ 1 := by
  obtain ⟨i0, c0⟩ := ic
  unfold linkNorm cellCoordBasis
  by_cases hi : i = i0
  · subst hi
    fin_cases c0 <;> simp
  · simp [hi]

/-- **Coordinate Multi-Index Corollary:**
    Every `k`-th order Gaussian-rescaled coordinate partial derivative of the full Haar-weighted
    `SU(2)` Wilson cell vertex satisfies the concrete `β`-independent BKAR bound `6 * (1 / 2) ^ k * k!`. -/
theorem abs_iteratedFDeriv_haarBoltzmann_coord_rescaled_le
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β : ℝ} (hβ : (1350000 : ℝ) ^ 8 ≤ β)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain (shrinkingCutoff β))
    {k : ℕ} (idx : Fin k → Fin 45 × Fin 3) :
    |(1 / Real.sqrt β) ^ k *
      iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a (fun j => cellCoordBasis (idx j))| ≤
      6 * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) :=
  (abs_iteratedFDeriv_haarBoltzmann_rescaled_le S hβ ha
    (fun j i => linkNorm_cellCoordBasis_le_one (idx j) i)).2

end MathIR.YM.BlockSpinWilsonHaarMixedDerivatives
